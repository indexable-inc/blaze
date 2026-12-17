//! Explicit queryable schema state roots, iterative typed schema diffing & deterministic
//! auto-migration, LLM migration prompt & verification hooks, commit-per-transaction
//! [`vfs_tx::VfsTxGate`], and quiescent turn-boundary dual-version JIT [`reload::ReloadHost`].
//!
//! This `no_std` crate forbids unsafe code. Each core module is marked sans-IO.
//! The crate builds on Blaze's data, CBOR, TAB, schema-hash, and sans-IO machine crates
//! (`blaze-data`, `blaze-cbor`, `blaze-tab`, `blaze-format-core`, `blaze-ids`, `blaze-machine`,
//! `blaze-own`).

#![no_std]
#![feature(allocator_api, register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![deny(blaze::sans_io_core)]
#![deny(blaze::std_use)]
#![deny(blaze::implicit_allocator)]
#![deny(blaze::process_static)]
#![forbid(unsafe_code)]

pub mod diff;
pub mod layout;
#[cfg(not(blaze_stage0_rustc))]
pub mod migrate;
pub mod patch;
pub mod plant;
#[cfg(not(blaze_stage0_rustc))]
pub mod reload;
#[cfg(not(blaze_stage0_rustc))]
pub mod root;
pub mod schema;
#[cfg(not(blaze_stage0_rustc))]
pub mod vfs_tx;

#[cfg(all(test, not(blaze_stage0_rustc)))]
mod tests;

use core::alloc::Allocator;
use core::fmt;

use blaze_format_core::SchemaHash;
use blaze_ids::ContentId;
use blaze_own::{Alloc, AllocFailure, DropWith, LinearGuard, TextHead, cap};

fn scratch<'a, T>(alloc: Alloc<'a>) -> LinearGuard<cap::Vec<T>, impl FnOnce(cap::Vec<T>) + 'a> {
    LinearGuard::new(cap::Vec::new(), move |v| v.drop_with(alloc))
}

fn push_scratch<T>(storage: Alloc<'_>, items: &mut cap::Vec<T>, item: T) -> Result<(), StateError> {
    with alloc = storage { items.try_push(item) }.map_err(|refused| StateError::Alloc(refused.why))
}

pub use diff::{
    AutoOp, AutoPlan, BreakingDelta, MAX_SCHEMA_WALK, MigrationPlan, MigrationPromptSpec,
    RenameConflict, SchemaDiffReport, WideningCast, diff_schemas, diff_schemas_planted,
};
pub use layout::{
    AlignmentPolicy, ConverterEntry, ConverterRegistry, ConverterSlice, FieldFlags,
    HotReloadRefused, HotState, HotStateSlot, LayoutFieldDesc, LayoutFlags, MAX_LAYOUT_FIELDS,
    MAX_LAYOUT_VARIANTS, NoConverters, PodOnlyHooks, RAW_PLAN_DOMAIN, RawFieldOp,
    RawMigrationHooks, RawMigrationPlan, RawMigrationReport, RawStructLayout,
    ReflectedFieldInfo, TYPE_LAYOUT_DOMAIN, TypeLayoutId, VerifiedRawBuf,
    VerifiedRawBufMut,
    compute_raw_layout_id, diff_raw_layout, diff_raw_layout_planted, diff_raw_layout_strict,
    migrate_raw_layout, migrate_raw_layout_planted, migrate_raw_layout_verified,
    migrate_raw_layout_verified_planted,
};
#[cfg(not(blaze_stage0_rustc))]
pub use layout::{RawEnumLayout, RawVariantLayout, RawVariantSpec};
#[cfg(not(blaze_stage0_rustc))]
pub use migrate::{
    MigratedSnapshot, VerifiedMigration, build_migration_prompt_tab, migrate_auto,
    migrate_auto_planted, verify_synthesized_migration, verify_synthesized_migration_planted,
};
pub use patch::{
    AssetEntry, AssetId, BlobUpdate, CallerFrameToken, CodePageMeta, CodePageState, FN_SIG_DOMAIN,
    FnPatch, FnSigHash, GenEpoch, HotPatchBatch, HotPatchLimits, HotPatchPlan, HotPatchSession,
    LiveStateEntry, PageId, PatchAction, ReloadDelta, ReloadTelemetry, SlotEntry, SlotGuard,
    SlotId, StagedReload, StateId, StateLayoutUpdate,
};
pub use plant::{HotPatchPlant, StatePlant};
#[cfg(not(blaze_stage0_rustc))]
pub use reload::{
    FinishedTurn, ReloadBatch, ReloadEffect, ReloadError, ReloadEvent, ReloadHost, ReloadLimits, ReloadPhase,
    StagedJitToken, TurnPermit,
};
#[cfg(not(blaze_stage0_rustc))]
pub use root::{
    SNAPSHOT_DOMAIN, StateQuery, StateRoot, StateSnapshot, ValueDiffEntry, ValueDiffKind,
    diff_state_values, diff_state_values_tab,
};
pub use schema::{
    ComponentSchemas, EnumDesc, EnumVariantDesc, FIELD_ID_DOMAIN, FieldDesc, FieldId, NestedType,
    PrimTy, ReflectedSchemaField,
    SchemaDesc, StateBytes, StateFieldType, StateSchema, StateValueCodec, TypeDesc,
};
#[cfg(not(blaze_stage0_rustc))]
pub use vfs_tx::{
    CommittedGen, TxLease, VfsGeneration, VfsTxEffect, VfsTxEvent, VfsTxGate, VfsTxPhase,
};

/// Typed error for all `blaze-state` schema, query, snapshot, migration, transaction-gate,
/// and hot-reload operations.
///
/// Carries fixed inline diagnostic text (`TextHead<96>`) so errors never allocate and never
/// silently swallow causes (rule 3 `no-fallback`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum StateError {
    /// Caller's allocator refused an allocation.
    Alloc(AllocFailure),
    /// Deterministic CBOR encoding or decoding failed.
    Cbor(blaze_cbor::Error),
    /// RFC 6901 JSON Pointer or bounded JSONPath query failed.
    #[cfg(not(blaze_stage0_rustc))]
    Pointer(blaze_data::pointer::PointerError),
    /// `blaze-tab` writer rejected the value (e.g. exceeded nesting depth).
    TabWrite { path: TextHead<96>, what: blaze_tab::WriteWhat },
    /// Strict `blaze_data::Cursor` decoding rejected a value shape.
    Shape { path: TextHead<96>, shape: blaze_data::Shape, note: TextHead<96> },
    /// Snapshot or target schema hash did not match expected schema hash.
    SchemaMismatch { found: SchemaHash, wanted: SchemaHash },
    /// Snapshot content digest did not match expected BLAKE3 digest.
    DigestMismatch { found: ContentId, wanted: ContentId },
    /// Query path did not resolve to any value in the state root.
    NotFound { path: TextHead<96> },
    /// Domain invariant check (`StateSchema::check_invariants`) failed.
    InvariantViolation { detail: TextHead<96> },
    /// Iterative schema or value walk exceeded bounded work cap (rule 18).
    WalkLimitExceeded { limit: usize },
    /// State value diff exceeded caller's `max_entries` cap (rule 18).
    DiffLimitExceeded { limit: usize },
    /// Snapshot CBOR payload exceeded `max_snapshot_bytes`.
    SnapshotTooLarge { len: usize, limit: usize },
    /// Synthesized migration was non-deterministic or emitted non-canonical CBOR.
    NonDeterministicMigration { detail: TextHead<96> },
    /// Automatic migration could not apply an operation to the runtime snapshot value.
    MigrationFailed { path: TextHead<96>, detail: TextHead<96> },
    /// `blaze check` failed while verifying a staged VFS transaction.
    CodeCheckFailed { detail: TextHead<96> },
    /// Dual-version JIT staging (`blaze_launch::Launch::stage`) failed.
    JitStageFailed { detail: TextHead<96> },
    /// Observed committed VFS generation was not strictly newer than the active generation.
    StaleGeneration { current: u64, observed: u64 },
    /// Buffered event queue reached `max_queued_events` during quiescing (rule 18).
    EventQueueFull { limit: usize },
    /// In-flight turns failed to drain within `quiesce_timeout_ns` (rule 18).
    QuiesceTimeout { in_flight: u32, elapsed_ns: u64, timeout_ns: u64 },
    /// Event or operation is invalid in the current sans-IO machine phase.
    InvalidPhase { detail: TextHead<96> },
    /// Committed transaction provenance (`commit_b3`, `commit_oid`, or generation) was invalid.
    InvalidCommitProvenance { detail: TextHead<96> },
}

impl StateError {
    /// Construct an [`StateError::InvariantViolation`] with inline diagnostic text.
    #[inline]
    pub fn invariant(detail: &str) -> Self {
        Self::InvariantViolation { detail: TextHead::of(detail) }
    }

    /// Construct a [`StateError::MigrationFailed`] naming the path and reason.
    #[inline]
    pub fn migration_failed(path: &str, detail: &str) -> Self {
        Self::MigrationFailed { path: TextHead::of(path), detail: TextHead::of(detail) }
    }

    /// Construct a [`StateError::NonDeterministicMigration`] naming the reason.
    #[inline]
    pub fn non_deterministic(detail: &str) -> Self {
        Self::NonDeterministicMigration { detail: TextHead::of(detail) }
    }

    /// Construct a [`StateError::CodeCheckFailed`] naming the reason.
    #[inline]
    pub fn code_check_failed(detail: &str) -> Self {
        Self::CodeCheckFailed { detail: TextHead::of(detail) }
    }

    /// Construct a [`StateError::JitStageFailed`] naming the reason.
    #[inline]
    pub fn jit_stage_failed(detail: &str) -> Self {
        Self::JitStageFailed { detail: TextHead::of(detail) }
    }

    /// Construct a [`StateError::InvalidPhase`] naming the reason.
    #[inline]
    pub fn invalid_phase(detail: &str) -> Self {
        Self::InvalidPhase { detail: TextHead::of(detail) }
    }

    /// Construct a [`StateError::InvalidCommitProvenance`] naming the reason.
    #[inline]
    pub fn invalid_provenance(detail: &str) -> Self {
        Self::InvalidCommitProvenance { detail: TextHead::of(detail) }
    }

    /// Convert a [`blaze_data::ShapeError`] into a zero-alloc [`StateError::Shape`].
    #[inline]
    pub fn from_shape<A: Allocator>(err: &blaze_data::ShapeError<A>) -> Self {
        Self::Shape {
            path: TextHead::of(err.path.as_str()),
            shape: err.shape,
            note: TextHead::of(err.note.as_str()),
        }
    }

    /// Convert a [`blaze_tab::WriteError`] into a zero-alloc [`StateError::TabWrite`].
    #[inline]
    pub fn from_tab_write<A: Allocator>(err: &blaze_tab::WriteError<A>) -> Self {
        Self::TabWrite { path: TextHead::of(err.path()), what: err.what }
    }
}

impl From<AllocFailure> for StateError {
    #[inline]
    fn from(err: AllocFailure) -> Self {
        Self::Alloc(err)
    }
}

impl From<blaze_cbor::Error> for StateError {
    #[inline]
    fn from(err: blaze_cbor::Error) -> Self {
        Self::Cbor(err)
    }
}

#[cfg(not(blaze_stage0_rustc))]
impl From<blaze_data::pointer::PointerError> for StateError {
    #[inline]
    fn from(err: blaze_data::pointer::PointerError) -> Self {
        Self::Pointer(err)
    }
}

impl<A: Allocator> From<blaze_data::ShapeError<A>> for StateError {
    #[inline]
    fn from(err: blaze_data::ShapeError<A>) -> Self {
        Self::from_shape(&err)
    }
}

impl fmt::Display for StateError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            StateError::Alloc(err) => write!(f, "blaze-state: allocation failed ({err})"),
            StateError::Cbor(err) => write!(f, "blaze-state: CBOR error ({err})"),
            #[cfg(not(blaze_stage0_rustc))]
            StateError::Pointer(err) => write!(f, "blaze-state: query error ({err})"),
            StateError::TabWrite { path, what } => {
                write!(f, "blaze-state: tab write failed at {path}: {what:?}")
            }
            StateError::Shape { path, shape, note } => {
                if note.kept().is_empty() {
                    write!(f, "blaze-state: shape error at {path}: {shape:?}")
                } else {
                    write!(f, "blaze-state: shape error at {path}: {shape:?} ({note})")
                }
            }
            StateError::SchemaMismatch { found, wanted } => {
                write!(
                    f,
                    "blaze-state: schema hash mismatch (found {}, wanted {})",
                    found.0, wanted.0
                )
            }
            StateError::DigestMismatch { found, wanted } => {
                write!(
                    f,
                    "blaze-state: snapshot digest mismatch (found {found}, wanted {wanted})"
                )
            }
            StateError::NotFound { path } => {
                write!(f, "blaze-state: query path `{path}` did not resolve")
            }
            StateError::InvariantViolation { detail } => {
                write!(f, "blaze-state: invariant violation: {detail}")
            }
            StateError::WalkLimitExceeded { limit } => {
                write!(f, "blaze-state: iterative walk exceeded bounded limit of {limit}")
            }
            StateError::DiffLimitExceeded { limit } => {
                write!(f, "blaze-state: state value diff exceeded limit of {limit} entries")
            }
            StateError::SnapshotTooLarge { len, limit } => {
                write!(f, "blaze-state: snapshot is {len} bytes, past limit of {limit}")
            }
            StateError::NonDeterministicMigration { detail } => {
                write!(f, "blaze-state: non-deterministic migration: {detail}")
            }
            StateError::MigrationFailed { path, detail } => {
                write!(f, "blaze-state: migration failed at `{path}`: {detail}")
            }
            StateError::CodeCheckFailed { detail } => {
                write!(f, "blaze-state: code verification failed: {detail}")
            }
            StateError::JitStageFailed { detail } => {
                write!(f, "blaze-state: dual-version JIT staging failed: {detail}")
            }
            StateError::StaleGeneration { current, observed } => {
                write!(
                    f,
                    "blaze-state: stale VFS generation {observed} (current generation is {current})"
                )
            }
            StateError::EventQueueFull { limit } => {
                write!(f, "blaze-state: reload event queue reached limit of {limit}")
            }
            StateError::QuiesceTimeout { in_flight, elapsed_ns, timeout_ns } => {
                write!(
                    f,
                    "blaze-state: quiesce timed out after {elapsed_ns}ns (limit {timeout_ns}ns) with {in_flight} turn(s) still in flight"
                )
            }
            StateError::InvalidPhase { detail } => {
                write!(f, "blaze-state: invalid state-machine phase: {detail}")
            }
            StateError::InvalidCommitProvenance { detail } => {
                write!(f, "blaze-state: invalid Git commit provenance: {detail}")
            }
        }
    }
}

impl core::error::Error for StateError {}
