//! Planted bugs for `blaze-sim` negative controls (D165, rule 78).
//!
//! Shipped entry points pass [`blaze_own::planted::NoPlant`], so every [`Planted::has`] branch
//! compiles away to constant `false`.

#![blaze::sans_io]

use blaze_own::planted::Plants;

/// Faults planted on purpose in tests to prove the DST and verification oracles catch real bugs.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum FormalPlant {
    /// Clean implementation with no bug planted.
    None,
    /// Skips the tight-closure strengthening pass (`m[r, c] = min(m[r, c], (m[r, bar(r)] + m[bar(c), c]) / 2)`)
    /// in [`crate::octagon::Octagon::close_planted`].
    SkipOctagonStrengthening,
    /// Skips checking transitive idempotent cycles (`G ; G == G`) in
    /// [`crate::sct::verify_termination_planted`], only inspecting direct 1-step self-loops.
    SkipSctIdempotentCheck,
    /// Skips the UB-refinement check (`target_ub <= source_ub`) in
    /// [`crate::tv::validate_transform_planted`], allowing passes that introduce new UB.
    SkipTvUbRefinementCheck,
    /// Skips the mutual interference check (`forall i != j: guarantee_i <= rely_j`) in
    /// [`crate::rely_guarantee::verify_rely_guarantee_planted`].
    SkipRelyGuaranteeInclusion,
}

impl Plants for FormalPlant {}
