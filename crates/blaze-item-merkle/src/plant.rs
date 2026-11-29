//! Planted bugs for `blaze-sim` negative controls (D165, rule 78).
//!
//! Shipped entry points pass [`blaze_own::planted::NoPlant`], so every [`Planted::has`] branch
//! compiles away to constant `false`.

#![blaze::sans_io]

use blaze_own::planted::Plants;

/// Faults that `sim_tests` plants on purpose to prove the DST oracle catches real bugs.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum MerklePlant {
    /// Clean implementation with no bug planted.
    None,
    /// Omits `surface_digest` when computing [`crate::NodeDigest`]: a surface-only edit then
    /// collides with the previous node digest and escapes diff detection.
    OmitSurfaceDigest,
    /// Treats body-only edits as surface edits during invalidation, over-invalidating dependents.
    PropagateBodyOnly,
}

impl Plants for MerklePlant {}
