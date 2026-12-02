//! Planted-bug controls for `blaze-state` deterministic simulation tests (rule 43 `dst-not-review`).
//!
//! Shipped code passes [`blaze_own::planted::NoPlant`], so every branch compiles away to nothing.
//! Under `blaze_sim::controls`, each variant plants one deliberate bug that must trip its exact
//! oracle invariant.

#![blaze::sans_io]

use blaze_own::planted::Plants;

/// Deliberate bugs planted into `blaze-state` engines to prove DST oracle sensitivity.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum StatePlant {
    /// Code as shipped (clean control run).
    None,
    /// `VfsTxGate` emits `AtomicCommitAndFlipVfs` before `blaze check` and migration verification
    /// have both completed.
    FlipVfsBeforeCheck,
    /// `ReloadHost` enters `Migrating` and emits `ExecuteMigration` while `in_flight > 0`.
    SwapBeforeQuiesce,
    /// `ReloadHost` drops a buffered event when draining queued events after `CommitSwap`.
    DropQueuedEventOnReload,
    /// `ReloadHost` mutates generation / commits swap instead of rolling back when migration or
    /// invariant verification fails.
    SkipRollbackOnMigrateErr,
    /// `diff_schemas` classifies a narrowing scalar conversion (`u64 -> u32`, `f64 -> f32`, etc.)
    /// as `AutoMigratable` instead of `NeedsSynthesizedMigration`.
    AllowNarrowingAsAuto,
    /// `migrate_auto` omits removed fields from `preserved_unknown` even when
    /// `preserve_in_unknown = true`.
    SkipUnknownPreserve,
    /// `verify_synthesized_migration` skips the double-execution & canonical CBOR determinism check.
    SkipCborDeterminismCheck,
    /// `ReloadHost` accepts a `VfsFlipped` event whose `target.generation <= current.generation`.
    IgnoreStaleVfsGeneration,
    /// `ReloadHost` fails to stamp the new real Git commit provenance (`commit_b3`, `commit_oid`)
    /// onto the committed swap and snapshot.
    SkipCommitProvenance,
}

impl Plants for StatePlant {}

/// Deliberate bugs planted into the comptime raw-layout migration engine (`layout.rs`) and
/// atomic slot-patch session (`patch.rs`) to prove 256-seed DST oracle sensitivity (rule 43).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum HotPatchPlant {
    /// Code as shipped (clean control run).
    None,
    /// `HotPatchSession` skips `FnSigHash` ABI verification and swaps an incompatible signature.
    SkipFnSigCheck,
    /// `migrate_raw_layout` skips calling `drop_removed` for removed `NEEDS_DROP` fields.
    SkipDropRemoved,
    /// `migrate_raw_layout` drops removed fields BEFORE init/convert hooks complete, breaking
    /// atomic rollback when an init hook fails.
    DropRemovedBeforeInit,
    /// `diff_raw_layout` permits relocating an `IMMOVABLE` struct or field.
    AllowImmovableMigration,
    /// `diff_raw_layout` silently zero-inits an added non-zeroable field that lacks `HAS_DEFAULT`.
    ZeroInitNonZeroable,
    /// `HotPatchSession` emits `RetireCodePage` for a code page with `active_callers > 0`.
    RetireActiveCodePage,
    /// `HotPatchSession` swaps an edited callee without requiring its inlining caller to be updated.
    SkipInlinedCallerCheck,
    /// `HotPatchSession::plan_reload` mutates live slot table entries even when a subsequent
    /// state migration validation fails.
    MutateSlotsOnFailedReload,
}

impl Plants for HotPatchPlant {}
