//! Typed planted-bug seam for `blaze-sim` capability-sandbox oracle controls (Rule 53).
//!
//! Shipped entry points pass [`CapPlant::None`] (or call the non-planted wrappers).
//! Simulation controls activate individual [`CapPlant`] variants to prove the oracle catches every
//! security-critical bug class.

#![blaze::sans_io]

use blaze_own::planted::Plants;

/// Planted bugs for verifying the capability sandbox security oracle.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum CapPlant {
    /// Normal behavior — no planted bug.
    None,
    /// Broken attenuation: returns the union of allow rules instead of the intersection.
    AttenuateUnionInsteadOfIntersection,
    /// Broken path prefix check: uses raw `starts_with` without enforcing `/` segment boundaries
    /// (allowing `/app/data` to match `/app/data-secret` and `/app/data2`).
    FsPrefixWithoutSegmentBoundary,
    /// Skips built-in cloud metadata IP/host denial (`169.254.169.254`, `fd00:ec2::254`,
    /// `metadata.google.internal`).
    SkipMetadataIpDeny,
    /// Skips BLAKE3 trailer verification in `.blzcap` manifest decoding.
    SkipManifestTrailerVerify,
}

impl Plants for CapPlant {}
