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
