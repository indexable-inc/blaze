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
