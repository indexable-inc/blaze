//! Typed planted-bug controls for `blaze-code-db` deterministic simulation tests (Rule 43).
//!
//! Each non-`None` variant disables exactly one safety invariant so the `blaze-sim` DST suite
//! proves its oracle catches every safeguard's removal.

#![blaze::sans_io]

use blaze_own::planted::Plants;

/// Planted fault controls for `blaze-code-db` DST negative controls.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum CodeDbPlant {
    /// Production behavior: every invariant enforced.
    None,
    /// Omit flushing the slab tail page before flipping the alternating superblock:
    /// a power cut after commit can leave newly referenced records missing or torn on disk.
    SkipPreFlipFlush,
    /// Skip Ed25519 signature verification when opening a `BZAT01` attestation record:
    /// a tampered attestation passes verification instead of failing loudly.
    SkipAttestationVerify,
    /// Skip replaying committed WAL records on reopen: durable WAL-only entries vanish after crash.
    SkipWalReplay,
    /// Commit a `DbRefactor` transaction even when `UnresolvedHole`s remain: breaks the atomic
    /// two-phase `CommitIfClean` invariant.
    SkipRefactorHoleCheck,
    /// Skip Ed25519 signature verification when receiving a `SignedPeerRef` during decentralized
    /// Merkle sync: a forged peer ref passes verification instead of being rejected.
    SkipPeerRefVerify,
    /// Hash raw bound variable / parameter / type-parameter identifier strings instead of De Bruijn
    /// `(depth, slot)` indices when computing [`crate::semantic_id::SemanticItemId`]: breaks
    /// alpha-equivalence under local/parameter/type-variable renaming.
    HashRawIdentifiers,
    /// Hash source spans, file paths, module paths, and human item names into
    /// [`crate::semantic_id::SemanticItemId`]: breaks move-invariance and rename-invariance.
    HashSourceSpans,
    /// Omit canonical sorted effect rows when computing [`crate::semantic_id::SemanticItemId`]:
    /// breaks semantic sensitivity to effect-row changes.
    SkipEffectRowHash,
}

impl Plants for CodeDbPlant {}
