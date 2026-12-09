//! Pure `#![no_std]`, `#![blaze::sans_io]`, `#![forbid(unsafe_code)]` transactional item-Merkle
//! code database (`blaze-code-db`) with **zero stored allocators**. Internal capability
//! containers use `using alloc`, with contextual teardown via `DropWith`.
//!
//! Built directly on [`bstd::block`] (TigerBeetle fixed-offset alternating superblock + ring WAL
//! + append-only slab), [`blaze_item_merkle`] (`BZMN01` / `BZMT01`), [`blaze_zir`],
//! [`blaze_git`] (`ssh_sign` + `pack_write`), [`blaze_codemod`], and [`blaze_world::Tree`]:
//!
//! - [`format`]: 8-byte-aligned, verify-once (Rule 74) immutable records (`BZDB01`, `BZMD01`,
//!   `BZSN01`, `BZAT01`, `BZIX01`, `BZRF01`, `BZBL01`).
//! - [`store`]: Transactional [`CodeDb`] + linear [`CodeDbTx`], WAL->slab compaction, branch/ref
//!   table, and O(1) snapshot switching / undo.
//! - [`ingest`]: Streaming Rust workspace ingest + Git PACK v2 export/import with
//!   `Blaze-Snapshot:` / `Blaze-Attestation:` commit trailers.
//! - [`world_tree`]: [`CodeDbTree`] implementing [`blaze_world::Tree`] over committed snapshots
//!   or uncommitted in-memory [`CodeDbTx`] overlays (zero disk writes).
//! - [`query`]: [`TypedSnapshot`], [`TypedSemanticDiff`], and IDE graph queries (`usages`,
//!   `deps`, `impls_of`, `call_paths`, `blast_radius`, `search_by_signature`, `context_slice`).
//! - [`refactor`]: Atomic two-phase [`execute_refactor`] (`DryRun` / `CommitIfClean`) with all 8
//!   structural refactoring operations and structured [`UnresolvedHole`] reporting.
//! - [`semantic_id`]: Alpha-equivalent De Bruijn canonical [`SemanticItemId`] and zero-invalidation
//!   [`RenamePreservationIndex`].
//! - [`nbe`]: Pure `#![no_std]`, zero-unsafe bounded-fuel Normalization-by-Evaluation ([`NbeEngine`])
//!   canonicalizer for `#[comptime]` values and type-level constants.
//! - [`plant`]: Typed [`CodeDbPlant`] controls for `blaze-sim` DST negative controls.

#![no_std]
#![feature(register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![blaze::sans_io]
#![deny(blaze::sans_io_core)]
#![deny(blaze::std_use)]
#![deny(blaze::implicit_allocator)]
#![deny(blaze::process_static)]
#![forbid(unsafe_code)]

pub mod datalog;
pub mod diff_overlay;
pub mod fm_index;
pub mod format;
pub mod fst;
pub mod ingest;
pub mod nbe;
pub mod plant;
pub mod query;
pub mod refactor;
pub mod semantic_id;
pub mod store;
pub mod sync;
pub mod world_tree;

#[cfg(test)]
mod diff_overlay_tests;
#[cfg(test)]
mod semantic_nbe_tests;
#[cfg(test)]
mod sim_tests;

pub use datalog::{
    Atom, ColFilter, DatalogLimits, DatalogResult, EDB_ATTESTATION, EDB_EDGE, EDB_FIELD, EDB_IMPL,
    EDB_ITEM, EDB_ITEM_PUB, EDB_PARAM, EDB_PARAM_TY, FIRST_USER_PRED, FilterOp, PredId,
    RelationMeta, Row, Rule, SelectSpec, SnapshotColumns, SortDir, StrId, StrInterner, Term,
    Val as DatalogVal, evaluate_datalog,
};
pub use diff_overlay::{
    BaseTree, DeltaKind, DiffOverlay, FileContribution, FileDelta, ItemDelta, ItemDigest, LtHash,
    OverlayStats, RustFile, WorkspaceOverlay, file_contribution,
};
pub use format::{
    ATTESTATION_HEADER_SIZE, ATTESTATION_MAGIC, ATTESTATION_NAMESPACE, ATTESTATION_VERSION,
    AttestationDigest, AttestationInput, BLOB_HEADER_SIZE, BLOB_MAGIC, BLOB_VERSION, CodeDbError,
    CommandVerdict, INDEX_HEADER_SIZE, INDEX_MAGIC, INDEX_ROW_SIZE, INDEX_VERSION, IndexRow,
    MODULE_HEADER_SIZE, MODULE_MAGIC, MODULE_VERSION, ModuleDigest, ModuleRecordInput, NO_OFFSET,
    REFS_HEADER_SIZE, REFS_MAGIC, REFS_VERSION, RecordKind, RefRow, SNAPSHOT_HEADER_SIZE,
    SNAPSHOT_MAGIC, SNAPSHOT_VERSION, SUPERBLOCK_MAGIC, SUPERBLOCK_PAYLOAD_LEN, SUPERBLOCK_VERSION,
    SandboxPolicy, SnapshotAssetRow, SnapshotCrateRow, SnapshotDigest, SnapshotInput,
    SnapshotModuleRow, SnapshotOriginRow, SuperblockPayload, VerifiedAttestation,
    VerifiedBlobRecord, VerifiedIndexRecord, VerifiedModuleRecord, VerifiedRefsRecord,
    VerifiedSnapshot, blob_content_id, encode_attestation_record, encode_blob_record,
    encode_index_record, encode_module_record, encode_refs_record, encode_snapshot_record,
    validate_ref_name, validate_rel_path,
};
pub use ingest::{
    ExportedGitPack, ImportedModule, IngestOpts, ItemMeta, ParsedCommitTrailers, WorkspaceFile,
    derive_item_key, export_snapshot_to_git_pack, format_commit_trailers, import_git_pack_into_tx,
    import_rust_file, import_workspace, parse_commit_trailers, render_module_source,
};
pub use nbe::{
    DOMAIN_NBE_NORMAL_TERM, DOMAIN_NBE_TYPE, EnvId, FieldTag, NbeArena, NbeEngine, NbeError,
    NbeLimits, NbeTerm, NbeTermField, NbeType, NbeTypeField, NbeTypeId, Neu, NeuId, NormalField,
    NormalId, NormalTerm, TermId, Val as NbeVal, ValField, ValId,
};
pub use plant::CodeDbPlant;
pub use query::{
    AttestationDelta, AttestationSummary, BlastRadius, CallPathsResult, ContextSlice, GraphEdge,
    IndexedItem, MovedItem, RelocatedItem, RenamedItem, SnapshotEntryMeta, TypedSemanticDiff,
    TypedSnapshot, UsageHit, semantic_diff,
};
pub use refactor::{
    DbRefactorOutcome, ParamFillStrategy, RefactorMode, RefactorOp, TypedBinding, UnresolvedHole,
    execute_refactor, execute_refactor_planted, extract_in_scope_bindings,
};
pub use semantic_id::{
    AlphaDuplicateGroup, AlphaDuplicates, BinOp, BlzPgoKey, DOMAIN_SEMANTIC_EXPR,
    DOMAIN_SEMANTIC_ITEM_ID, DOMAIN_SEMANTIC_REFINEMENT, DOMAIN_SEMANTIC_TYPE, EffectAtom, ExprId,
    ExprNode, IntKind, ItemId, MAX_SEMANTIC_DEPTH, NameId, Param, ProofCertDigest, RecordExprField,
    RecordTyField, RefactorProofReport, RefinementClause, RenamePreservationIndex, SemExpr,
    SemType, SemanticArena, SemanticBindingView, SemanticError, SemanticItemDesc, SemanticItemId,
    SemanticItemKind, SourceOrigin, Span, TyId, UnOp, WarmCodeKey,
};
pub use store::{
    CodeDb, CodeDbConfig, CodeDbTx, StagedAsset, StagedItemOp, StagedRecord, StoredRef,
    read_asset_bytes,
};
pub use sync::{
    AttestationBundleData, MergeOutcome, RecordChunkData, RecordChunkHeader, SIGNED_REF_MAGIC,
    SIGNED_REF_NAMESPACE, SYNC_MSG_MAGIC, SemanticConflict, SignedPeerRef, SyncLimits, SyncMsg,
    SyncPeer, SyncRejectReason, SyncStep, TrustPolicy, VerifiedPeerRef, decode_sync_msg,
    encode_sync_msg, merge_snapshots, sign_peer_ref, verify_peer_ref, verify_peer_ref_planted,
};
pub use world_tree::CodeDbTree;
