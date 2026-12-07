//! IDE-Grade LLM Semantic Context & Diff Engine over `blaze-code-db` (zero `rg`, zero stored
//! allocators).
//!
//! - [`TypedSnapshot<'id>`]: Indexed read-only semantic snapshot loaded from a `BZSN01` snapshot
//!   (or uncommitted [`CodeDbTx`] overlay) with flat verified `BZMN01` nodes, a unified `BZMT01`
//!   tree, sorted forward & reverse [`MerkleEdge`] adjacency tables, and verified `BZAT01`
//!   attestations.
//! - [`TypedSemanticDiff<'id>`]: Reuses [`blaze_item_merkle::diff_trees`] and
//!   [`blaze_item_merkle::TransitiveInvalidation`] to classify every delta as `Unchanged`,
//!   `Moved`, `Renamed`, `BodyOnlyChanged`, `SurfaceChanged`, `Added`, `Removed`, plus
//!   [`AttestationDelta`].
//! - IDE graph queries over `MerkleEdge`s (iterative, zero recursion):
//!   [`TypedSnapshot::usages`], [`TypedSnapshot::deps`], [`TypedSnapshot::impls_of`],
//!   [`TypedSnapshot::call_paths`], [`TypedSnapshot::blast_radius`],
//!   [`TypedSnapshot::search_by_signature`], and [`TypedSnapshot::context_slice`].

#![blaze::sans_io]

use core::alloc::Allocator;

use blaze_id::{ContentId, ItemKey};
use blaze_item_merkle::{
    BodyDigest, EdgeKind, ItemKind, ModuleTreeRecord, NodeDigest, SurfaceDigest,
    TransitiveInvalidation, TreeDigest, TreeEntry, VerifiedItemNode, VerifiedModuleTree,
    diff_trees,
};
use blaze_own::cap::CompactVec;
use blaze_own::planted::Planted;
use blaze_own::{Alloc, BrandedAlloc, DropWith, Erased, LinearGuard, UnmanagedString, UnmanagedVec};
use bstd::block::BlockIoExt;
use bstd::brand::{BucketCounts, UnmanagedBuckets};

use crate::format::{
    AttestationDigest, CodeDbError, CommandVerdict, ModuleDigest, RecordKind, SandboxPolicy,
    SnapshotDigest, VerifiedModuleRecord, VerifiedSnapshot, alloc_vec,
};
use crate::fst::{FstBuilder, FstView, build_fst};
use crate::ingest::{ItemMeta, push_hex32};
use crate::plant::CodeDbPlant;
use crate::store::{CodeDb, CodeDbTx, read_asset_bytes};

/// One indexed item inside a [`TypedSnapshot`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct IndexedItem {
    pub key: ItemKey,
    pub node_digest: NodeDigest,
    pub surface_digest: SurfaceDigest,
    pub body_digest: BodyDigest,
    pub kind: ItemKind,
    pub node_offset: u32,
    pub node_len: u32,
}

/// Directed edge between item indices inside a [`TypedSnapshot`].
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub struct GraphEdge {
    pub from_idx: u32,
    pub to_idx: u32,
    pub edge_kind: EdgeKind,
}

/// Compact summary of one verified `BZAT01` attestation covering nodes in a [`TypedSnapshot`].
///
/// Verified ONCE during [`TypedSnapshot::load`] (Rule 74); `cmd_*` and `nodes_*` point directly
/// into the verified `att_arena` so queries never re-run Ed25519 verification.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct AttestationSummary {
    pub attestation_digest: AttestationDigest,
    pub snapshot_digest: SnapshotDigest,
    pub signer_pubkey: [u8; 32],
    pub verdict: CommandVerdict,
    pub sandbox_policy: SandboxPolicy,
    pub timestamp_ns: u64,
    pub raw_offset: u32,
    pub raw_len: u32,
    pub cmd_offset: u32,
    pub cmd_len: u32,
    pub nodes_offset: u32,
    pub nodes_count: u32,
}

/// Compact metadata row inside [`TypedSnapshot`]'s single packed `extra_entries` table
/// (covers modules `BZMD01`, non-Rust assets `BZBL01`, and `--preserve-untouched` origin blobs
/// with zero per-entry heap allocations).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct SnapshotEntryMeta {
    pub digest_a: [u8; 32],
    pub digest_b: [u8; 32],
    pub path_off: u32,
    pub path_len: u32,
    pub data_off: u32,
    pub data_len: u32,
}

/// Indexed semantic view over a `BZSN01` snapshot (committed or uncommitted `CodeDbTx` overlay).
///
/// Stores **no allocator** and packs modules, non-Rust assets, and `--preserve-untouched` origin
/// blobs into one contiguous `extra_entries` + `extra_arena` pair (with `[u32; 4]` section
/// boundaries). Tears down via [`TypedSnapshot::free`] / [`DropWith`].
#[blaze::linear]
pub struct TypedSnapshot<'id> {
    snapshot_digest: SnapshotDigest,
    attestation_digest: Option<AttestationDigest>,
    items: CompactVec<IndexedItem>,
    node_to_item: CompactVec<(NodeDigest, u32)>,
    nodes_arena: CompactVec<u8>,
    // Own the record buffer returned by the Merkle encoder directly.
    combined_tree: UnmanagedVec<'id, u8>,
    fwd_edges: CompactVec<GraphEdge>,
    rev_edges: CompactVec<GraphEdge>,
    attestations: CompactVec<AttestationSummary>,
    att_arena: CompactVec<u8>,
    /// Packed metadata rows: `[0..b1]` modules, `[b1..b2]` assets, `[b2..b3]` origin blobs.
    extra_entries: CompactVec<SnapshotEntryMeta>,
    extra_bounds: [u32; 4],
    /// Single contiguous arena backing `BZMD01` bytes, asset paths/bytes, and origin bytes.
    extra_arena: CompactVec<u8>,
    origin_paths: CompactVec<u8>,
    symbol_names: CompactVec<u8>,
    symbol_items: CompactVec<u32>,
}

impl core::fmt::Debug for TypedSnapshot<'_> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("TypedSnapshot")
            .field("snapshot_digest", &self.snapshot_digest)
            .field("attestation_digest", &self.attestation_digest)
            .field("items", &self.items.as_slice())
            .field("node_to_item", &self.node_to_item.as_slice())
            .field("nodes_arena", &self.nodes_arena.as_slice())
            .field("combined_tree", &self.combined_tree)
            .field("fwd_edges", &self.fwd_edges.as_slice())
            .field("rev_edges", &self.rev_edges.as_slice())
            .field("attestations", &self.attestations.as_slice())
            .field("att_arena", &self.att_arena.as_slice())
            .field("extra_entries", &self.extra_entries.as_slice())
            .field("extra_bounds", &self.extra_bounds)
            .field("extra_arena", &self.extra_arena.as_slice())
            .finish()
    }
}

/// One usage or dependency hit returned by [`TypedSnapshot::usages`] / [`TypedSnapshot::deps`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct UsageHit {
    pub key: ItemKey,
    pub node_digest: NodeDigest,
    pub edge_kind: EdgeKind,
    pub depth: u32,
}

/// Flattened list of call paths returned by [`TypedSnapshot::call_paths`] (CSR representation,
/// zero stored allocator).
#[blaze::linear]
#[derive(Debug)]
pub struct CallPathsResult<'id> {
    /// Concatenated [`ItemKey`]s across all discovered paths.
    pub nodes: UnmanagedVec<'id, ItemKey>,
    /// Exclusive end offset in `nodes` for each path (`path_count = ends.len()`).
    pub ends: UnmanagedVec<'id, u32>,
}

impl<'id> CallPathsResult<'id> {
    #[inline]
    pub fn path_count(&self) -> usize {
        self.ends.len()
    }

    pub fn path(&self, idx: usize) -> Option<&[ItemKey]> {
        let end = *self.ends.as_slice().get(idx)? as usize;
        let start = if idx == 0 { 0 } else { *self.ends.as_slice().get(idx - 1)? as usize };
        self.nodes.as_slice().get(start..end)
    }

    #[inline]
    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        let CallPathsResult { nodes, ends } = self;
        let _g = LinearGuard::new(ends, move |v| v.free(alloc));
        nodes.free(alloc);
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for CallPathsResult<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

/// Blast radius computed for a set of edited items (zero stored allocator).
#[blaze::linear]
#[derive(Debug)]
pub struct BlastRadius<'id> {
    pub edited_items: UnmanagedVec<'id, ItemKey>,
    pub direct_callers: UnmanagedVec<'id, ItemKey>,
    pub transitive_items: UnmanagedVec<'id, ItemKey>,
    pub crates_touched: u32,
}

impl<'id> BlastRadius<'id> {
    #[inline]
    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        let BlastRadius { edited_items, direct_callers, transitive_items, crates_touched: _ } =
            self;
        let _g1 = LinearGuard::new(transitive_items, move |v| v.free(alloc));
        let _g2 = LinearGuard::new(direct_callers, move |v| v.free(alloc));
        edited_items.free(alloc);
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for BlastRadius<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

/// Budget-packed LLM context slice returned by [`TypedSnapshot::context_slice`] (zero stored
/// allocator).
#[blaze::linear]
#[derive(Debug)]
pub struct ContextSlice<'id> {
    pub target: ItemKey,
    pub estimated_tokens: usize,
    pub token_budget: usize,
    pub included_callees: u32,
    pub included_callers: u32,
    pub included_attestations: u32,
    pub text: UnmanagedString<'id>,
}

impl<'id> ContextSlice<'id> {
    #[inline]
    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        self.text.free(alloc);
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for ContextSlice<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

/// Item moved across modules or renamed in place (`64` bytes, zero allocator).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct RelocatedItem {
    pub old_key: ItemKey,
    pub new_key: ItemKey,
}

/// Alias for a moved item entry inside [`TypedSemanticDiff::moved`].
pub type MovedItem = RelocatedItem;

/// Alias for a renamed item entry inside [`TypedSemanticDiff::renamed`].
pub type RenamedItem = RelocatedItem;

/// Change in snapshot-level `BZAT01` attestation between two snapshots.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum AttestationDelta {
    Unchanged(Option<AttestationDigest>),
    Added(AttestationDigest),
    Removed(AttestationDigest),
    Changed { old: AttestationDigest, new: AttestationDigest },
}

/// Packed-slice / SoA item-grained semantic diff between two [`TypedSnapshot`]s (reusing
/// `blaze_item_merkle` and [`bstd::brand::UnmanagedBuckets`], zero stored allocators).
///
/// Stores all 5 [`ItemKey`] buckets (`body_only_changed`, `surface_changed`, `added`, `removed`,
/// `invalidated_dependents`) in **one [`UnmanagedBuckets<'id, ItemKey, 5>`]** (each accessor is an
/// O(1) zero-copy `&[ItemKey]` slice!), and packs `moved` + `renamed` into **one side-table** that
/// performs **zero allocations** in the common case (0 moves/renames).
#[blaze::linear]
pub struct TypedSemanticDiff<'id> {
    pub unchanged: usize,
    /// Single-allocation 5-bucket table: `[0]` body_only, `[1]` surface_changed,
    /// `[2]` added, `[3]` removed, `[4]` invalidated_dependents.
    keys: UnmanagedBuckets<'id, ItemKey, 5>,
    /// Single contiguous side-table: `[0..moved_end]` moved, `[moved_end..]` renamed.
    /// Allocates 0 bytes when there are no moves or renames.
    relocated: CompactVec<RelocatedItem>,
    moved_end: u32,
    pub attestation_delta: AttestationDelta,
}

impl core::fmt::Debug for TypedSemanticDiff<'_> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("TypedSemanticDiff")
            .field("unchanged", &self.unchanged)
            .field("keys", &self.keys)
            .field("relocated", &self.relocated.as_slice())
            .field("moved_end", &self.moved_end)
            .field("attestation_delta", &self.attestation_delta)
            .finish()
    }
}

impl<'id> TypedSemanticDiff<'id> {
    /// Items whose body changed while their surface digest stayed bit-identical (0 caller invalidation).
    #[inline]
    pub fn body_only_changed(&self) -> &[ItemKey] {
        self.keys.bucket(0)
    }

    /// Items whose public/typed surface changed.
    #[inline]
    pub fn surface_changed(&self) -> &[ItemKey] {
        self.keys.bucket(1)
    }

    /// Newly added items (excluding moves/renames).
    #[inline]
    pub fn added(&self) -> &[ItemKey] {
        self.keys.bucket(2)
    }

    /// Removed items (excluding moves/renames).
    #[inline]
    pub fn removed(&self) -> &[ItemKey] {
        self.keys.bucket(3)
    }

    /// Transitive dependents invalidated by `surface_changed` / `removed` items.
    #[inline]
    pub fn invalidated_dependents(&self) -> &[ItemKey] {
        self.keys.bucket(4)
    }

    /// Items moved across modules keeping name, kind, and surface digest.
    #[inline]
    pub fn moved(&self) -> &[RelocatedItem] {
        let end = self.moved_end as usize;
        self.relocated.as_slice().get(..end).unwrap_or(&[])
    }

    /// Items renamed in place within the same module.
    #[inline]
    pub fn renamed(&self) -> &[RelocatedItem] {
        let start = self.moved_end as usize;
        self.relocated.as_slice().get(start..).unwrap_or(&[])
    }

    /// Returns `true` when zero items changed, moved, were renamed, added, or removed.
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.relocated.is_empty() && self.keys.ends()[3] == 0
    }

    /// Frees all owned buffers in `alloc` (at most 2 buffers; 1 when no moves/renames).
    #[inline]
    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        let TypedSemanticDiff {
            unchanged: _,
            keys,
            relocated,
            moved_end: _,
            attestation_delta: _,
        } = self;
        let erased = Erased::new(alloc.alloc());
        let alloc_cap = erased.handle();
        let _g = LinearGuard::new(relocated, move |v| v.drop_with(alloc_cap));
        keys.free(alloc);
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for TypedSemanticDiff<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

impl<'id> TypedSnapshot<'id> {
    /// Loads a [`TypedSnapshot`] from a committed `snapshot` (or uncommitted `tx` overlay) in `db`.
    pub fn load<B: BlockIoExt, P: Planted<CodeDbPlant>, A: Allocator>(
        db: &mut CodeDb<'id, B, P>,
        tx: Option<&CodeDbTx<'id>>,
        snapshot: SnapshotDigest,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<TypedSnapshot<'id>, CodeDbError> {
        let branded_alloc = alloc;
        let erased = Erased::new(branded_alloc.alloc());
        with alloc = erased.handle() {
            Self::load_in(db, tx, snapshot, branded_alloc)
        }
    }

    fn load_in<B: BlockIoExt, P: Planted<CodeDbPlant>, A: Allocator>(
        db: &mut CodeDb<'id, B, P>,
        tx: Option<&CodeDbTx<'id>>,
        snapshot: SnapshotDigest,
        branded_alloc: &BrandedAlloc<'id, A>,
    ) -> Result<TypedSnapshot<'id>, CodeDbError> using alloc: Alloc<'_> {
        let mut items = LinearGuard::new(
            CompactVec::new(),
            move |v: CompactVec<IndexedItem>| v.drop_with(alloc),
        );
        let mut node_to_item = LinearGuard::new(
            CompactVec::new(),
            move |v: CompactVec<(NodeDigest, u32)>| v.drop_with(alloc),
        );
        let mut nodes_arena = LinearGuard::new(
            CompactVec::new(),
            move |v: CompactVec<u8>| v.drop_with(alloc),
        );
        let mut tree_entries = LinearGuard::new(
            CompactVec::new(),
            move |v: CompactVec<TreeEntry>| v.drop_with(alloc),
        );
        let mut attestations = LinearGuard::new(
            CompactVec::new(),
            move |v: CompactVec<AttestationSummary>| v.drop_with(alloc),
        );
        let mut att_arena = LinearGuard::new(
            CompactVec::new(),
            move |v: CompactVec<u8>| v.drop_with(alloc),
        );
        let mut extra_entries = LinearGuard::new(
            CompactVec::new(),
            move |v: CompactVec<SnapshotEntryMeta>| v.drop_with(alloc),
        );
        let mut extra_arena = LinearGuard::new(
            CompactVec::new(),
            move |v: CompactVec<u8>| v.drop_with(alloc),
        );
        let mut extra_bounds = [0u32; 4];

        let mut attestation_digest = None;

        if !snapshot.is_empty() {
            let snap_bytes = LinearGuard::new(
                db.read_record_with_tx(tx, RecordKind::Snapshot, snapshot.as_bytes(), branded_alloc)?,
                move |v: UnmanagedVec<'id, u8>| v.free(branded_alloc),
            );
            let sv = VerifiedSnapshot::open(snap_bytes.as_slice())?;
            attestation_digest = sv.attestation_digest();

            // Section 0 of `extra_entries`: BZMD01 logical modules (with verified record bytes).
            for m in sv.modules() {
                let mod_bytes = LinearGuard::new(
                    db.read_record_with_tx(
                        tx,
                        RecordKind::Module,
                        m.module_digest.as_bytes(),
                        branded_alloc,
                    )?,
                    move |v: UnmanagedVec<'id, u8>| v.free(branded_alloc),
                );
                let _mv = VerifiedModuleRecord::open(mod_bytes.as_slice())?;
                let path_off = u32::try_from(extra_arena.len())
                    .map_err(|_| CodeDbError::LengthOverflow)?;
                let path_len =
                    u32::try_from(m.rel_path.len()).map_err(|_| CodeDbError::LengthOverflow)?;
                extra_arena
                    .try_extend_from_slice(m.rel_path.as_bytes())
                    .map_err(|_| CodeDbError::AllocFailure)?;
                let data_off = u32::try_from(extra_arena.len())
                    .map_err(|_| CodeDbError::LengthOverflow)?;
                let data_len =
                    u32::try_from(mod_bytes.len()).map_err(|_| CodeDbError::LengthOverflow)?;
                extra_arena
                    .try_extend_from_slice(mod_bytes.as_slice())
                    .map_err(|_| CodeDbError::AllocFailure)?;
                extra_entries
                    .try_push(
                        SnapshotEntryMeta {
                            digest_a: m.module_digest.0,
                            digest_b: m.tree_digest.0,
                            path_off,
                            path_len,
                            data_off,
                            data_len,
                        },
                    )
                    .map_err(|_| CodeDbError::AllocFailure)?;

                let tree_bytes = LinearGuard::new(
                    db.read_record_with_tx(
                        tx,
                        RecordKind::ModuleTree,
                        m.tree_digest.as_bytes(),
                        branded_alloc,
                    )?,
                    move |v: UnmanagedVec<'id, u8>| v.free(branded_alloc),
                );
                let tv = VerifiedModuleTree::open(tree_bytes.as_slice())?;
                for entry in tv.iter() {
                    let nbytes = LinearGuard::new(
                        db.read_record_with_tx(
                            tx,
                            RecordKind::ItemNode,
                            entry.node_digest.as_bytes(),
                            branded_alloc,
                        )?,
                        move |v: UnmanagedVec<'id, u8>| v.free(branded_alloc),
                    );
                    let nv = VerifiedItemNode::open(nbytes.as_slice())?;
                    let off = u32::try_from(nodes_arena.len())
                        .map_err(|_| CodeDbError::LengthOverflow)?;
                    let len = u32::try_from(nbytes.len())
                        .map_err(|_| CodeDbError::LengthOverflow)?;
                    nodes_arena
                        .try_extend_from_slice(nbytes.as_slice())
                        .map_err(|_| CodeDbError::AllocFailure)?;
                    items
                        .try_push(
                            IndexedItem {
                                key: entry.key,
                                node_digest: entry.node_digest,
                                surface_digest: entry.surface_digest,
                                body_digest: entry.body_digest,
                                kind: nv.kind(),
                                node_offset: off,
                                node_len: len,
                            },
                        )
                        .map_err(|_| CodeDbError::AllocFailure)?;
                    tree_entries.try_push(entry).map_err(|_| CodeDbError::AllocFailure)?;
                }
            }
            extra_bounds[1] =
                u32::try_from(extra_entries.len()).map_err(|_| CodeDbError::LengthOverflow)?;

            // Section 1 of `extra_entries`: non-Rust assets (verbatim decoded BZBL01 payload).
            for a in sv.assets() {
                let raw = LinearGuard::new(
                    read_asset_bytes(db, tx, a.content_id, branded_alloc)?,
                    move |v: UnmanagedVec<'id, u8>| v.free(branded_alloc),
                );
                let path_off = u32::try_from(extra_arena.len())
                    .map_err(|_| CodeDbError::LengthOverflow)?;
                let path_len =
                    u32::try_from(a.rel_path.len()).map_err(|_| CodeDbError::LengthOverflow)?;
                extra_arena
                    .try_extend_from_slice(a.rel_path.as_bytes())
                    .map_err(|_| CodeDbError::AllocFailure)?;
                let data_off = u32::try_from(extra_arena.len())
                    .map_err(|_| CodeDbError::LengthOverflow)?;
                let data_len =
                    u32::try_from(raw.len()).map_err(|_| CodeDbError::LengthOverflow)?;
                extra_arena
                    .try_extend_from_slice(raw.as_slice())
                    .map_err(|_| CodeDbError::AllocFailure)?;
                extra_entries
                    .try_push(
                        SnapshotEntryMeta {
                            digest_a: a.content_id.0,
                            digest_b: [0u8; 32],
                            path_off,
                            path_len,
                            data_off,
                            data_len,
                        },
                    )
                    .map_err(|_| CodeDbError::AllocFailure)?;
            }
            extra_bounds[2] =
                u32::try_from(extra_entries.len()).map_err(|_| CodeDbError::LengthOverflow)?;

            // Section 2 of `extra_entries`: `--preserve-untouched` origin blobs (if present).
            for o in sv.origin_map() {
                if let Ok(raw) = read_asset_bytes(db, tx, o.original_bytes_id, branded_alloc) {
                    let raw = LinearGuard::new(raw, move |v: UnmanagedVec<'id, u8>| v.free(branded_alloc));
                    let path_off = u32::try_from(extra_arena.len())
                        .map_err(|_| CodeDbError::LengthOverflow)?;
                    let path_len =
                        u32::try_from(o.rel_path.len()).map_err(|_| CodeDbError::LengthOverflow)?;
                    extra_arena
                        .try_extend_from_slice(o.rel_path.as_bytes())
                        .map_err(|_| CodeDbError::AllocFailure)?;
                    let data_off = u32::try_from(extra_arena.len())
                        .map_err(|_| CodeDbError::LengthOverflow)?;
                    let data_len =
                        u32::try_from(raw.len()).map_err(|_| CodeDbError::LengthOverflow)?;
                    extra_arena
                        .try_extend_from_slice(raw.as_slice())
                        .map_err(|_| CodeDbError::AllocFailure)?;
                    extra_entries
                        .try_push(
                            SnapshotEntryMeta {
                                digest_a: o.original_bytes_id.0,
                                digest_b: [0u8; 32],
                                path_off,
                                path_len,
                                data_off,
                                data_len,
                            },
                        )
                        .map_err(|_| CodeDbError::AllocFailure)?;
                }
            }
            extra_bounds[3] =
                u32::try_from(extra_entries.len()).map_err(|_| CodeDbError::LengthOverflow)?;

            // Load all verified BZAT01 attestations targeting this snapshot (or linked from it).
            let att_digests = LinearGuard::new(
                db.list_digests_of_kind(RecordKind::Attestation, branded_alloc)?,
                move |v: UnmanagedVec<'id, [u8; 32]>| v.free(branded_alloc),
            );
            for raw_dig in att_digests.as_slice() {
                let abytes = LinearGuard::new(
                    db.read_record_with_tx(tx, RecordKind::Attestation, raw_dig, branded_alloc)?,
                    move |v: UnmanagedVec<'id, u8>| v.free(branded_alloc),
                );
                let av = db.verify_attestation_bytes(abytes.as_slice(), branded_alloc)?;
                if av.snapshot_digest() == snapshot
                    || attestation_digest == Some(av.attestation_digest())
                {
                    let off = u32::try_from(att_arena.len())
                        .map_err(|_| CodeDbError::LengthOverflow)?;
                    let len = u32::try_from(abytes.len())
                        .map_err(|_| CodeDbError::LengthOverflow)?;
                    let cmd_start = crate::format::ATTESTATION_HEADER_SIZE;
                    let cmd_len = av.command().len();
                    let nodes_start = crate::format::align_up_8(cmd_start + cmd_len)?;
                    att_arena
                        .try_extend_from_slice(abytes.as_slice())
                        .map_err(|_| CodeDbError::AllocFailure)?;
                    attestations
                        .try_push(
                            AttestationSummary {
                                attestation_digest: av.attestation_digest(),
                                snapshot_digest: av.snapshot_digest(),
                                signer_pubkey: *av.signer_pubkey(),
                                verdict: av.verdict(),
                                sandbox_policy: av.sandbox_policy(),
                                timestamp_ns: av.timestamp_ns(),
                                raw_offset: off,
                                raw_len: len,
                                cmd_offset: off + cmd_start as u32,
                                cmd_len: cmd_len as u32,
                                nodes_offset: off + nodes_start as u32,
                                nodes_count: av.tested_node_count() as u32,
                            },
                        )
                        .map_err(|_| CodeDbError::AllocFailure)?;
                }
            }
        }

        // Sort items strictly by `ItemKey` for O(log N) lookup.
        items.sort_unstable_by(|a, b| a.key.cmp(&b.key));
        for (idx, it) in items.as_slice().iter().enumerate() {
            let idx_u32 = u32::try_from(idx).map_err(|_| CodeDbError::LengthOverflow)?;
            node_to_item
                .try_push((it.node_digest, idx_u32))
                .map_err(|_| CodeDbError::AllocFailure)?;
        }
        node_to_item.sort_unstable();

        // Build unified BZMT01 module tree across all items in the snapshot.
        let combined_tree = LinearGuard::new(
            ModuleTreeRecord::encode_in(tree_entries.as_slice(), branded_alloc)?,
            move |v: UnmanagedVec<'id, u8>| v.free(branded_alloc),
        );

        // Build sorted forward and reverse edge tables directly from verified BZMN01 edges.
        let mut fwd_edges = LinearGuard::new(
            CompactVec::new(),
            move |v: CompactVec<GraphEdge>| v.drop_with(alloc),
        );
        let mut rev_edges = LinearGuard::new(
            CompactVec::new(),
            move |v: CompactVec<GraphEdge>| v.drop_with(alloc),
        );

        for (from_idx, it) in items.as_slice().iter().enumerate() {
            let from_u32 = u32::try_from(from_idx).map_err(|_| CodeDbError::LengthOverflow)?;
            let start = it.node_offset as usize;
            let end = start + it.node_len as usize;
            let nslice = nodes_arena.as_slice().get(start..end).ok_or(CodeDbError::Truncated)?;
            let nv = VerifiedItemNode::open(nslice)?;
            for edge in nv.edges().iter() {
                let pos = node_to_item.as_slice().partition_point(|&(nd, _)| nd < edge.target);
                for &(nd, to_u32) in node_to_item.as_slice().get(pos..).unwrap_or(&[]) {
                    if nd != edge.target {
                        break;
                    }
                    let ge = GraphEdge { from_idx: from_u32, to_idx: to_u32, edge_kind: edge.edge_kind };
                    fwd_edges.try_push(ge).map_err(|_| CodeDbError::AllocFailure)?;
                    rev_edges.try_push(ge).map_err(|_| CodeDbError::AllocFailure)?;
                }
            }
        }

        fwd_edges.sort_unstable_by(|a, b| {
            a.from_idx.cmp(&b.from_idx).then(a.to_idx.cmp(&b.to_idx)).then(a.edge_kind.cmp(&b.edge_kind))
        });
        dedup_graph_edges(&mut fwd_edges);

        rev_edges.sort_unstable_by(|a, b| {
            a.to_idx.cmp(&b.to_idx).then(a.from_idx.cmp(&b.from_idx)).then(a.edge_kind.cmp(&b.edge_kind))
        });
        dedup_graph_edges(&mut rev_edges);

        let origins = &extra_entries.as_slice()[extra_bounds[2] as usize..extra_bounds[3] as usize];
        let origin_paths = LinearGuard::new(
            build_fst(origins.iter().enumerate().map(|(idx, meta)| {
                let start = meta.path_off as usize;
                let end = start + meta.path_len as usize;
                (&extra_arena.as_slice()[start..end], idx as u64)
            }))?,
            move |v: CompactVec<u8>| v.drop_with(alloc),
        );
        let mut names = LinearGuard::new(
            CompactVec::new(),
            move |v: CompactVec<(&str, u32)>| v.drop_with(alloc),
        );
        for (idx, item) in items.as_slice().iter().enumerate() {
            if let Some(meta) = indexed_item_meta(item, nodes_arena.as_slice()) {
                names.try_push((meta.item_name, idx as u32)).map_err(|_| CodeDbError::AllocFailure)?;
            }
        }
        names.as_mut_slice().sort_unstable();
        let mut symbols = LinearGuard::new(FstBuilder::new()?, move |v: FstBuilder| v.drop_with(alloc));
        let mut symbol_items = LinearGuard::new(
            CompactVec::new(),
            move |v: CompactVec<u32>| v.drop_with(alloc),
        );
        for group in names.as_slice().chunk_by(|a, b| a.0 == b.0) {
            let start = symbol_items.len() as u64;
            for &(_, idx) in group {
                symbol_items.try_push(idx).map_err(|_| CodeDbError::AllocFailure)?;
            }
            let end = symbol_items.len() as u64;
            symbols.push(group[0].0.as_bytes(), (start << 32) | end)?;
        }
        let symbol_names = LinearGuard::dismiss(symbols).finish()?;
        drop(names);

        Ok(TypedSnapshot {
            snapshot_digest: snapshot,
            attestation_digest,
            items: LinearGuard::dismiss(items),
            node_to_item: LinearGuard::dismiss(node_to_item),
            nodes_arena: LinearGuard::dismiss(nodes_arena),
            combined_tree: LinearGuard::dismiss(combined_tree),
            fwd_edges: LinearGuard::dismiss(fwd_edges),
            rev_edges: LinearGuard::dismiss(rev_edges),
            attestations: LinearGuard::dismiss(attestations),
            att_arena: LinearGuard::dismiss(att_arena),
            extra_entries: LinearGuard::dismiss(extra_entries),
            extra_bounds,
            extra_arena: LinearGuard::dismiss(extra_arena),
            origin_paths: LinearGuard::dismiss(origin_paths),
            symbol_names,
            symbol_items: LinearGuard::dismiss(symbol_items),
        })
    }

    #[inline]
    pub const fn snapshot_digest(&self) -> SnapshotDigest {
        self.snapshot_digest
    }

    #[inline]
    pub const fn attestation_digest(&self) -> Option<AttestationDigest> {
        self.attestation_digest
    }

    /// Zero-copy sorted forward edge slice `(from_idx, to_idx, edge_kind)`.
    #[inline]
    pub fn fwd_edges(&self) -> &[GraphEdge] {
        self.fwd_edges.as_slice()
    }

    /// Zero-copy sorted reverse edge slice `(to_idx, from_idx, edge_kind)`.
    #[inline]
    pub fn rev_edges(&self) -> &[GraphEdge] {
        self.rev_edges.as_slice()
    }

    /// Packed metadata rows for all Rust modules in this snapshot (sorted by `rel_path`).
    #[inline]
    pub fn module_entries(&self) -> &[SnapshotEntryMeta] {
        let s = self.extra_bounds[0] as usize;
        let e = self.extra_bounds[1] as usize;
        self.extra_entries.as_slice().get(s..e).unwrap_or(&[])
    }

    /// Number of Rust modules in this snapshot.
    #[inline]
    pub fn module_count(&self) -> usize {
        self.module_entries().len()
    }

    /// Relative path, `(ModuleDigest, TreeDigest)`, and zero-copy `VerifiedModuleRecord` for module `idx`.
    pub fn verified_module(
        &self,
        idx: usize,
    ) -> Option<(&str, ModuleDigest, TreeDigest, VerifiedModuleRecord<'_>)> {
        let meta = self.module_entries().get(idx)?;
        let pstart = meta.path_off as usize;
        let pend = pstart.checked_add(meta.path_len as usize)?;
        let path = core::str::from_utf8(self.extra_arena.as_slice().get(pstart..pend)?).ok()?;
        let dstart = meta.data_off as usize;
        let dend = dstart.checked_add(meta.data_len as usize)?;
        let mv = VerifiedModuleRecord::open(self.extra_arena.as_slice().get(dstart..dend)?).ok()?;
        Some((path, ModuleDigest(meta.digest_a), TreeDigest(meta.digest_b), mv))
    }

    /// Packed metadata rows for all non-Rust assets in this snapshot (sorted by `rel_path`).
    #[inline]
    pub fn asset_entries(&self) -> &[SnapshotEntryMeta] {
        let s = self.extra_bounds[1] as usize;
        let e = self.extra_bounds[2] as usize;
        self.extra_entries.as_slice().get(s..e).unwrap_or(&[])
    }

    /// Number of non-Rust assets in this snapshot.
    #[inline]
    pub fn asset_count(&self) -> usize {
        self.asset_entries().len()
    }

    /// Zero-copy `(rel_path, ContentId, raw_bytes)` for non-Rust asset `idx`.
    pub fn asset_entry(&self, idx: usize) -> Option<(&str, ContentId, &[u8])> {
        let meta = self.asset_entries().get(idx)?;
        let pstart = meta.path_off as usize;
        let pend = pstart.checked_add(meta.path_len as usize)?;
        let path = core::str::from_utf8(self.extra_arena.as_slice().get(pstart..pend)?).ok()?;
        let dstart = meta.data_off as usize;
        let dend = dstart.checked_add(meta.data_len as usize)?;
        let data = self.extra_arena.as_slice().get(dstart..dend)?;
        Some((path, ContentId(meta.digest_a), data))
    }

    /// Packed metadata rows for `--preserve-untouched` origin blobs (sorted by `rel_path`).
    #[inline]
    pub fn origin_entries(&self) -> &[SnapshotEntryMeta] {
        let s = self.extra_bounds[2] as usize;
        let e = self.extra_bounds[3] as usize;
        self.extra_entries.as_slice().get(s..e).unwrap_or(&[])
    }

    /// Looks up the verbatim original bytes for an untouched `rel_path`.
    pub fn origin_bytes_for(&self, rel_path: &str) -> Option<&[u8]> {
        let paths = FstView::from_built_bytes(self.origin_paths.as_slice()).ok()?;
        let idx = usize::try_from(paths.get(rel_path.as_bytes())?).ok()?;
        let arena = self.extra_arena.as_slice();
        let meta = self.origin_entries().get(idx)?;
        let dstart = meta.data_off as usize;
        let dend = dstart.checked_add(meta.data_len as usize)?;
        arena.get(dstart..dend)
    }

    /// Zero-copy command string for verified attestation `idx` (no re-verification, Rule 74).
    pub fn attestation_command(&self, idx: usize) -> Option<&str> {
        let att = self.attestations.as_slice().get(idx)?;
        let start = att.cmd_offset as usize;
        let end = start.checked_add(att.cmd_len as usize)?;
        core::str::from_utf8(self.att_arena.as_slice().get(start..end)?).ok()
    }

    /// Returns whether verified attestation `idx` covers `node_digest` (zero alloc, O(log K)).
    pub fn attestation_covers_node(&self, idx: usize, node_digest: NodeDigest) -> bool {
        let Some(att) = self.attestations.as_slice().get(idx) else {
            return false;
        };
        if att.nodes_count == 0 {
            return true;
        }
        let start = att.nodes_offset as usize;
        let byte_len = (att.nodes_count as usize).saturating_mul(32);
        let Some(slice) = self.att_arena.as_slice().get(start..start + byte_len) else {
            return false;
        };
        let mut lo = 0usize;
        let mut hi = att.nodes_count as usize;
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            let off = mid * 32;
            let cur = &slice[off..off + 32];
            match cur.cmp(node_digest.as_bytes()) {
                core::cmp::Ordering::Equal => return true,
                core::cmp::Ordering::Less => lo = mid + 1,
                core::cmp::Ordering::Greater => hi = mid,
            }
        }
        false
    }

    /// Returns the most authoritative `BZAT01` verdict covering `node_digest` (zero alloc).
    /// Prefers `Fail` if any covering attestation failed, then `Partial`, then `Pass`.
    pub fn attestation_verdict_for_node(&self, node_digest: NodeDigest) -> Option<CommandVerdict> {
        let mut best: Option<CommandVerdict> = None;
        for idx in 0..self.attestations.len() {
            if !self.attestation_covers_node(idx, node_digest) {
                continue;
            }
            let v = self.attestations[idx].verdict;
            best = match (best, v) {
                (_, CommandVerdict::Fail) => Some(CommandVerdict::Fail),
                (Some(CommandVerdict::Fail), _) => Some(CommandVerdict::Fail),
                (_, CommandVerdict::Partial) => Some(CommandVerdict::Partial),
                (Some(CommandVerdict::Partial), _) => Some(CommandVerdict::Partial),
                _ => Some(CommandVerdict::Pass),
            };
        }
        best
    }

    #[inline]
    pub fn item_count(&self) -> usize {
        self.items.len()
    }

    #[inline]
    pub fn items(&self) -> &[IndexedItem] {
        self.items.as_slice()
    }

    /// Binary search for an item's dense index by [`ItemKey`].
    pub fn index_of_key(&self, key: ItemKey) -> Option<usize> {
        self.items.as_slice().binary_search_by(|it| it.key.cmp(&key)).ok()
    }

    /// Finds an item's [`ItemKey`] by name, optionally restricting it to one module.
    pub fn find_key_by_name(&self, module_path: Option<&str>, item_name: &str) -> Option<ItemKey> {
        self.symbol_indices(item_name).iter().find_map(|&idx| {
            let idx = idx as usize;
            let item = self.items.as_slice().get(idx)?;
            module_path.is_none_or(|path| self.item_meta(idx).is_some_and(|meta| meta.module_path == path))
                .then_some(item.key)
        })
    }

    fn symbol_indices(&self, item_name: &str) -> &[u32] {
        self.symbol_range(item_name).unwrap_or(&[])
    }

    fn symbol_range(&self, item_name: &str) -> Option<&[u32]> {
        let names = FstView::from_built_bytes(self.symbol_names.as_slice()).ok()?;
        let range = names.get(item_name.as_bytes())?;
        let start = (range >> 32) as usize;
        let end = (range as u32) as usize;
        self.symbol_items.as_slice().get(start..end)
    }

    /// Opens the verified `BZMN01` view for item `idx`.
    pub fn verified_node(&self, idx: usize) -> Option<VerifiedItemNode<'_>> {
        let it = self.items.as_slice().get(idx)?;
        let start = it.node_offset as usize;
        let end = start.checked_add(it.node_len as usize)?;
        VerifiedItemNode::open(self.nodes_arena.as_slice().get(start..end)?).ok()
    }

    /// Opens a verified `BZMN01` view by [`NodeDigest`].
    pub fn verified_node_by_digest(&self, digest: NodeDigest) -> Option<VerifiedItemNode<'_>> {
        let pos = self.node_to_item.as_slice().partition_point(|&(nd, _)| nd < digest);
        let &(nd, idx) = self.node_to_item.as_slice().get(pos)?;
        if nd != digest {
            return None;
        }
        self.verified_node(idx as usize)
    }

    /// Zero-copy [`ItemMeta`] for item `idx`.
    pub fn item_meta(&self, idx: usize) -> Option<ItemMeta<'_>> {
        indexed_item_meta(self.items.as_slice().get(idx)?, self.nodes_arena.as_slice())
    }

    /// Canonical surface text slice for item `idx`.
    pub fn item_surface_str(&self, idx: usize) -> Option<&str> {
        let nv = self.verified_node(idx)?;
        core::str::from_utf8(nv.surface_bytes()).ok()
    }

    /// Body text slice for item `idx` (empty for bodyless items).
    pub fn item_body_str(&self, idx: usize) -> Option<&str> {
        let nv = self.verified_node(idx)?;
        core::str::from_utf8(nv.bzir01_bytes()).ok()
    }

    /// Opens the unified workspace `BZMT01` view for this snapshot.
    pub fn combined_module_tree(&self) -> Result<VerifiedModuleTree<'_>, CodeDbError> {
        Ok(VerifiedModuleTree::open(self.combined_tree.as_slice())?)
    }

    /// Returns all attestations loaded for this snapshot.
    #[inline]
    pub fn attestations(&self) -> &[AttestationSummary] {
        self.attestations.as_slice()
    }

    /// Reverse-edge BFS: returns all items that use `item` up to `max_depth` hops (`depth >= 1`).
    pub fn usages<A: Allocator>(
        &self,
        item: ItemKey,
        max_depth: u32,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<UnmanagedVec<'id, UsageHit>, CodeDbError> {
        self.bfs_edges(item, max_depth, true, alloc)
    }

    /// Forward-edge BFS: returns all items that `item` depends on up to `max_depth` hops.
    pub fn deps<A: Allocator>(
        &self,
        item: ItemKey,
        max_depth: u32,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<UnmanagedVec<'id, UsageHit>, CodeDbError> {
        self.bfs_edges(item, max_depth, false, alloc)
    }

    fn bfs_edges<A: Allocator>(
        &self,
        start_key: ItemKey,
        max_depth: u32,
        reverse: bool,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<UnmanagedVec<'id, UsageHit>, CodeDbError> {
        let start_idx = self.index_of_key(start_key).ok_or(CodeDbError::MissingItem { key: start_key })?;
        let n = self.items.len();

        let erased = Erased::new(alloc.alloc());
        let alloc_cap = erased.handle();
        let mut visited = LinearGuard::new(
            with alloc = alloc_cap {
                CompactVec::try_from_elem(false, n).map_err(|_| CodeDbError::AllocFailure)?
            },
            move |v: CompactVec<bool>| v.drop_with(alloc_cap),
        );
        visited[start_idx] = true;

        let mut queue = LinearGuard::new(
            CompactVec::new(),
            move |v: CompactVec<(u32, u32)>| v.drop_with(alloc_cap),
        );
        with alloc = alloc_cap {
            queue.try_push((start_idx as u32, 0)).map_err(|_| CodeDbError::AllocFailure)?;
        }

        let mut out = LinearGuard::new(
            UnmanagedVec::new(),
            move |v: UnmanagedVec<'id, UsageHit>| v.free(alloc),
        );

        let mut head = 0usize;
        while head < queue.len() {
            let (cur, depth) = queue[head];
            head += 1;
            if depth >= max_depth {
                continue;
            }
            if reverse {
                let pos = self.rev_edges.as_slice().partition_point(|e| e.to_idx < cur);
                for e in self.rev_edges.as_slice().get(pos..).unwrap_or(&[]) {
                    if e.to_idx != cur {
                        break;
                    }
                    let next = e.from_idx as usize;
                    if !visited[next] {
                        visited[next] = true;
                        let it = self.items[next];
                        out.try_push(
                            alloc,
                            UsageHit {
                                key: it.key,
                                node_digest: it.node_digest,
                                edge_kind: e.edge_kind,
                                depth: depth + 1,
                            },
                        )
                        .map_err(|_| CodeDbError::AllocFailure)?;
                        with alloc = alloc_cap {
                            queue.try_push((e.from_idx, depth + 1)).map_err(|_| CodeDbError::AllocFailure)?;
                        }
                    }
                }
            } else {
                let pos = self.fwd_edges.as_slice().partition_point(|e| e.from_idx < cur);
                for e in self.fwd_edges.as_slice().get(pos..).unwrap_or(&[]) {
                    if e.from_idx != cur {
                        break;
                    }
                    let next = e.to_idx as usize;
                    if !visited[next] {
                        visited[next] = true;
                        let it = self.items[next];
                        out.try_push(
                            alloc,
                            UsageHit {
                                key: it.key,
                                node_digest: it.node_digest,
                                edge_kind: e.edge_kind,
                                depth: depth + 1,
                            },
                        )
                        .map_err(|_| CodeDbError::AllocFailure)?;
                        with alloc = alloc_cap {
                            queue.try_push((e.to_idx, depth + 1)).map_err(|_| CodeDbError::AllocFailure)?;
                        }
                    }
                }
            }
        }

        Ok(LinearGuard::dismiss(out))
    }

    /// Returns all `impl` items targeting `target` (inherent impls for a type or trait impls for a
    /// trait), via reverse `ImplTarget` / `TraitBound` edges.
    pub fn impls_of<A: Allocator>(
        &self,
        target: ItemKey,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<UnmanagedVec<'id, ItemKey>, CodeDbError> {
        let target_idx =
            self.index_of_key(target).ok_or(CodeDbError::MissingItem { key: target })? as u32;
        let mut out = LinearGuard::new(
            UnmanagedVec::new(),
            move |v: UnmanagedVec<'id, ItemKey>| v.free(alloc),
        );
        let pos = self.rev_edges.as_slice().partition_point(|e| e.to_idx < target_idx);
        for e in self.rev_edges.as_slice().get(pos..).unwrap_or(&[]) {
            if e.to_idx != target_idx {
                break;
            }
            if matches!(e.edge_kind, EdgeKind::ImplTarget | EdgeKind::TraitBound) {
                let reader = self.items[e.from_idx as usize];
                if reader.kind == ItemKind::Impl && !out.as_slice().contains(&reader.key) {
                    out.try_push(alloc, reader.key).map_err(|_| CodeDbError::AllocFailure)?;
                }
            }
        }
        out.sort_unstable();
        Ok(LinearGuard::dismiss(out))
    }

    /// Finds bounded simple call paths from `from` to `to` of length `<= max_depth` edges
    /// (iterative explicit-stack DFS, zero recursion).
    pub fn call_paths<A: Allocator>(
        &self,
        from: ItemKey,
        to: ItemKey,
        max_depth: u32,
        max_paths: usize,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<CallPathsResult<'id>, CodeDbError> {
        let start = self.index_of_key(from).ok_or(CodeDbError::MissingItem { key: from })? as u32;
        let goal = self.index_of_key(to).ok_or(CodeDbError::MissingItem { key: to })? as u32;

        let mut nodes = LinearGuard::new(
            UnmanagedVec::new(),
            move |v: UnmanagedVec<'id, ItemKey>| v.free(alloc),
        );
        let mut ends = LinearGuard::new(
            UnmanagedVec::new(),
            move |v: UnmanagedVec<'id, u32>| v.free(alloc),
        );

        if max_paths == 0 {
            return Ok(CallPathsResult {
                nodes: LinearGuard::dismiss(nodes),
                ends: LinearGuard::dismiss(ends),
            });
        }

        if start == goal {
            nodes.try_push(alloc, from).map_err(|_| CodeDbError::AllocFailure)?;
            ends.try_push(alloc, 1).map_err(|_| CodeDbError::AllocFailure)?;
            return Ok(CallPathsResult {
                nodes: LinearGuard::dismiss(nodes),
                ends: LinearGuard::dismiss(ends),
            });
        }

        let erased = Erased::new(alloc.alloc());
        let alloc_cap = erased.handle();

        // Explicit stack frames: `(node_idx, next_edge_cursor)`.
        let mut path = LinearGuard::new(
            CompactVec::new(),
            move |v: CompactVec<u32>| v.drop_with(alloc_cap),
        );
        let mut stack = LinearGuard::new(
            CompactVec::new(),
            move |v: CompactVec<(u32, usize)>| v.drop_with(alloc_cap),
        );

        let start_pos = self.fwd_edges.as_slice().partition_point(|e| e.from_idx < start);
        with alloc = alloc_cap {
            path.try_push(start).map_err(|_| CodeDbError::AllocFailure)?;
            stack.try_push((start, start_pos)).map_err(|_| CodeDbError::AllocFailure)?;
        }

        let mut steps = 0usize;
        while let Some(&mut (cur, ref mut cursor)) = stack.as_mut_slice().last_mut() {
            steps += 1;
            if steps > 100_000 || ends.len() >= max_paths {
                break;
            }
            let next_edge = self.fwd_edges.as_slice().get(*cursor).copied();
            match next_edge {
                Some(e) if e.from_idx == cur => {
                    *cursor += 1;
                    if e.edge_kind != EdgeKind::Call {
                        continue;
                    }
                    let next = e.to_idx;
                    if next == goal {
                        for &p in path.as_slice() {
                            nodes
                                .try_push(alloc, self.items[p as usize].key)
                                .map_err(|_| CodeDbError::AllocFailure)?;
                        }
                        nodes.try_push(alloc, to).map_err(|_| CodeDbError::AllocFailure)?;
                        let end_u32 = u32::try_from(nodes.len())
                            .map_err(|_| CodeDbError::LengthOverflow)?;
                        ends.try_push(alloc, end_u32).map_err(|_| CodeDbError::AllocFailure)?;
                        continue;
                    }
                    if (path.len() as u32) < max_depth && !path.as_slice().contains(&next) {
                        let next_pos =
                            self.fwd_edges.as_slice().partition_point(|x| x.from_idx < next);
                        with alloc = alloc_cap {
                            path.try_push(next).map_err(|_| CodeDbError::AllocFailure)?;
                            stack
                                .try_push((next, next_pos))
                                .map_err(|_| CodeDbError::AllocFailure)?;
                        }
                    }
                }
                _ => {
                    let _ = stack.pop();
                    let _ = path.pop();
                }
            }
        }

        Ok(CallPathsResult {
            nodes: LinearGuard::dismiss(nodes),
            ends: LinearGuard::dismiss(ends),
        })
    }

    /// Computes direct callers, full transitive blast radius, and touched crate count for `edited`.
    pub fn blast_radius<A: Allocator>(
        &self,
        edited: &[ItemKey],
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<BlastRadius<'id>, CodeDbError> {
        let mut edited_items = LinearGuard::new(
            alloc_vec(alloc, edited.len())?,
            move |v: UnmanagedVec<'id, ItemKey>| v.free(alloc),
        );
        edited_items.try_extend_from_slice(alloc, edited).map_err(|_| CodeDbError::AllocFailure)?;
        edited_items.sort_unstable();

        let mut direct_callers = LinearGuard::new(
            UnmanagedVec::new(),
            move |v: UnmanagedVec<'id, ItemKey>| v.free(alloc),
        );
        let mut transitive_items = LinearGuard::new(
            UnmanagedVec::new(),
            move |v: UnmanagedVec<'id, ItemKey>| v.free(alloc),
        );

        for &key in edited_items.as_slice() {
            if self.index_of_key(key).is_none() {
                continue;
            }
            let hits = LinearGuard::new(
                self.usages(key, u32::MAX, alloc)?,
                move |v: UnmanagedVec<'id, UsageHit>| v.free(alloc),
            );
            for h in hits.as_slice() {
                if h.depth == 1
                    && !edited_items.as_slice().contains(&h.key)
                    && !direct_callers.as_slice().contains(&h.key)
                {
                    direct_callers.try_push(alloc, h.key).map_err(|_| CodeDbError::AllocFailure)?;
                }
                if !edited_items.as_slice().contains(&h.key)
                    && !transitive_items.as_slice().contains(&h.key)
                {
                    transitive_items
                        .try_push(alloc, h.key)
                        .map_err(|_| CodeDbError::AllocFailure)?;
                }
            }
        }
        direct_callers.sort_unstable();
        transitive_items.sort_unstable();

        // Count distinct crates across edited + transitive items.
        let erased = Erased::new(alloc.alloc());
        let alloc_cap = erased.handle();
        let mut seen_crates = LinearGuard::new(
            CompactVec::new(),
            move |v: CompactVec<[u8; 8]>| v.drop_with(alloc_cap),
        );
        for &k in edited_items.as_slice().iter().chain(transitive_items.as_slice().iter()) {
            let p = k.crate_prefix();
            if !seen_crates.as_slice().contains(&p) {
                with alloc = alloc_cap {
                    seen_crates.try_push(p).map_err(|_| CodeDbError::AllocFailure)?;
                }
            }
        }
        let crates_touched =
            u32::try_from(seen_crates.len()).map_err(|_| CodeDbError::LengthOverflow)?;

        Ok(BlastRadius {
            edited_items: LinearGuard::dismiss(edited_items),
            direct_callers: LinearGuard::dismiss(direct_callers),
            transitive_items: LinearGuard::dismiss(transitive_items),
            crates_touched,
        })
    }

    /// Searches all items in this snapshot whose canonical surface text contains `pattern`
    /// (zero regex, zero full-file grep).
    pub fn search_by_signature<A: Allocator>(
        &self,
        pattern: &str,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<UnmanagedVec<'id, ItemKey>, CodeDbError> {
        let mut out = LinearGuard::new(
            UnmanagedVec::new(),
            move |v: UnmanagedVec<'id, ItemKey>| v.free(alloc),
        );
        if pattern.is_empty() {
            return Ok(LinearGuard::dismiss(out));
        }
        for idx in 0..self.items.len() {
            if let Some(surf) = self.item_surface_str(idx)
                && surf.contains(pattern)
            {
                out.try_push(alloc, self.items[idx].key).map_err(|_| CodeDbError::AllocFailure)?;
            }
        }
        Ok(LinearGuard::dismiss(out))
    }

    /// Packs a budget-aware LLM context slice for `item`:
    /// 1. Target item's full signature + body,
    /// 2. Direct callees / dependencies' **signatures only**,
    /// 3. Direct callers' signatures,
    /// 4. Covering `BZAT01` attestations (`verdict`, `sandbox_policy`, `command`),
    /// strictly bounded by `token_budget` (`tokens ~= bytes.div_ceil(4)`).
    pub fn context_slice<A: Allocator>(
        &self,
        item: ItemKey,
        token_budget: usize,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<ContextSlice<'id>, CodeDbError> {
        let idx = self.index_of_key(item).ok_or(CodeDbError::MissingItem { key: item })?;
        let target_it = self.items[idx];
        let surf = self.item_surface_str(idx).unwrap_or("");
        let body = self.item_body_str(idx).unwrap_or("");
        let meta = self.item_meta(idx);

        let max_bytes = token_budget.saturating_mul(4);
        let mut text = LinearGuard::new(
            UnmanagedString::new(),
            move |s: UnmanagedString<'id>| s.free(alloc),
        );

        // 1. Target item (always emitted first, clipped to budget if budget is tiny).
        text.try_push_str(alloc, "// === TARGET ").map_err(|_| CodeDbError::AllocFailure)?;
        if let Some(m) = meta {
            text.try_push_str(alloc, m.module_path).map_err(|_| CodeDbError::AllocFailure)?;
            text.try_push_str(alloc, "::").map_err(|_| CodeDbError::AllocFailure)?;
            text.try_push_str(alloc, m.item_name).map_err(|_| CodeDbError::AllocFailure)?;
        }
        text.try_push_str(alloc, " ===\n").map_err(|_| CodeDbError::AllocFailure)?;
        text.try_push_str(alloc, surf).map_err(|_| CodeDbError::AllocFailure)?;
        if !body.is_empty() {
            text.try_push(alloc, ' ').map_err(|_| CodeDbError::AllocFailure)?;
            text.try_push_str(alloc, body).map_err(|_| CodeDbError::AllocFailure)?;
        }
        text.try_push(alloc, '\n').map_err(|_| CodeDbError::AllocFailure)?;

        // 2. Direct callees / dependencies — SIGNATURES ONLY!
        let mut included_callees = 0u32;
        let deps = LinearGuard::new(
            self.deps(item, 1, alloc)?,
            move |v: UnmanagedVec<'id, UsageHit>| v.free(alloc),
        );
        if !deps.is_empty() && text.len() < max_bytes {
            let header = "\n// === CALLEES / DEPS (SIGNATURES ONLY) ===\n";
            if text.len().saturating_add(header.len()) <= max_bytes {
                text.try_push_str(alloc, header).map_err(|_| CodeDbError::AllocFailure)?;
                for d in deps.as_slice() {
                    if let Some(didx) = self.index_of_key(d.key)
                        && let Some(dsurf) = self.item_surface_str(didx)
                    {
                        let line_need = dsurf.len().saturating_add(2);
                        if text.len().saturating_add(line_need) > max_bytes {
                            break;
                        }
                        text.try_push_str(alloc, dsurf).map_err(|_| CodeDbError::AllocFailure)?;
                        text.try_push_str(alloc, ";\n").map_err(|_| CodeDbError::AllocFailure)?;
                        included_callees = included_callees.saturating_add(1);
                    }
                }
            }
        }

        // 3. Direct callers — signatures.
        let mut included_callers = 0u32;
        let callers = LinearGuard::new(
            self.usages(item, 1, alloc)?,
            move |v: UnmanagedVec<'id, UsageHit>| v.free(alloc),
        );
        if !callers.is_empty() && text.len() < max_bytes {
            let header = "\n// === DIRECT CALLERS ===\n";
            if text.len().saturating_add(header.len()) <= max_bytes {
                text.try_push_str(alloc, header).map_err(|_| CodeDbError::AllocFailure)?;
                for c in callers.as_slice() {
                    if let Some(cidx) = self.index_of_key(c.key)
                        && let Some(csurf) = self.item_surface_str(cidx)
                    {
                        let line_need = csurf.len().saturating_add(2);
                        if text.len().saturating_add(line_need) > max_bytes {
                            break;
                        }
                        text.try_push_str(alloc, csurf).map_err(|_| CodeDbError::AllocFailure)?;
                        text.try_push(alloc, '\n').map_err(|_| CodeDbError::AllocFailure)?;
                        included_callers = included_callers.saturating_add(1);
                    }
                }
            }
        }

        // 4. Covering BZAT01 attestations (zero re-verification, Rule 74).
        let mut included_attestations = 0u32;
        if !self.attestations.is_empty() && text.len() < max_bytes {
            let header = "\n// === ATTESTATIONS ===\n";
            let mut wrote_header = false;
            for (att_idx, att) in self.attestations.as_slice().iter().enumerate() {
                if !self.attestation_covers_node(att_idx, target_it.node_digest) {
                    continue;
                }
                let cmd = self.attestation_command(att_idx).unwrap_or("");
                let vstr = match att.verdict {
                    CommandVerdict::Pass => "PASS",
                    CommandVerdict::Fail => "FAIL",
                    CommandVerdict::Partial => "PARTIAL",
                };

                let prefix = "// BZAT01 ";
                let verdict_label = " verdict=";
                let command_label = " cmd=";
                let extra = if wrote_header { 0 } else { header.len() };
                let line_len = (prefix.len() + 64 + verdict_label.len() + vstr.len() + command_label.len() + 1)
                    .saturating_add(cmd.len());
                let additional = extra.saturating_add(line_len);
                if text.len().saturating_add(additional) > max_bytes {
                    break;
                }
                text.try_reserve(alloc, additional).map_err(|_| CodeDbError::AllocFailure)?;
                if !wrote_header {
                    text.try_push_str(alloc, header).map_err(|_| CodeDbError::AllocFailure)?;
                    wrote_header = true;
                }
                text.try_push_str(alloc, prefix).map_err(|_| CodeDbError::AllocFailure)?;
                push_hex32(&mut text, att.attestation_digest.as_bytes(), alloc)?;
                text.try_push_str(alloc, verdict_label).map_err(|_| CodeDbError::AllocFailure)?;
                text.try_push_str(alloc, vstr).map_err(|_| CodeDbError::AllocFailure)?;
                text.try_push_str(alloc, command_label).map_err(|_| CodeDbError::AllocFailure)?;
                text.try_push_str(alloc, cmd).map_err(|_| CodeDbError::AllocFailure)?;
                text.try_push(alloc, '\n').map_err(|_| CodeDbError::AllocFailure)?;
                included_attestations = included_attestations.saturating_add(1);
            }
        }

        let estimated_tokens = text.len().div_ceil(4);
        Ok(ContextSlice {
            target: item,
            estimated_tokens,
            token_budget,
            included_callees,
            included_callers,
            included_attestations,
            text: LinearGuard::dismiss(text),
        })
    }

    /// Frees all owned buffers in `alloc`.
    #[inline]
    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        let TypedSnapshot {
            snapshot_digest: _,
            attestation_digest: _,
            items,
            node_to_item,
            nodes_arena,
            combined_tree,
            fwd_edges,
            rev_edges,
            attestations,
            att_arena,
            extra_entries,
            extra_bounds: _,
            extra_arena,
            origin_paths,
            symbol_names,
            symbol_items,
        } = self;
        let erased = Erased::new(alloc.alloc());
        let alloc_cap = erased.handle();
        origin_paths.drop_with(alloc_cap);
        symbol_names.drop_with(alloc_cap);
        symbol_items.drop_with(alloc_cap);
        let _g0a = LinearGuard::new(extra_arena, move |v| v.drop_with(alloc_cap));
        let _g0b = LinearGuard::new(extra_entries, move |v| v.drop_with(alloc_cap));
        let _g1 = LinearGuard::new(att_arena, move |v| v.drop_with(alloc_cap));
        let _g2 = LinearGuard::new(attestations, move |v| v.drop_with(alloc_cap));
        let _g3 = LinearGuard::new(rev_edges, move |v| v.drop_with(alloc_cap));
        let _g4 = LinearGuard::new(fwd_edges, move |v| v.drop_with(alloc_cap));
        let _g5 = LinearGuard::new(combined_tree, move |v| v.free(alloc));
        let _g6 = LinearGuard::new(nodes_arena, move |v| v.drop_with(alloc_cap));
        let _g7 = LinearGuard::new(node_to_item, move |v| v.drop_with(alloc_cap));
        items.drop_with(alloc_cap);
    }
}

fn indexed_item_meta<'a>(item: &IndexedItem, nodes: &'a [u8]) -> Option<ItemMeta<'a>> {
    let start = item.node_offset as usize;
    let end = start.checked_add(item.node_len as usize)?;
    let node = VerifiedItemNode::open(nodes.get(start..end)?).ok()?;
    ItemMeta::decode(node.bindings_bytes())
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for TypedSnapshot<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

/// Computes a full item-grained [`TypedSemanticDiff`] between `old` and `new`, reusing
/// [`blaze_item_merkle::diff_trees`] and [`blaze_item_merkle::TransitiveInvalidation`].
pub fn semantic_diff<'id, A: Allocator>(
    old: &TypedSnapshot<'id>,
    new: &TypedSnapshot<'id>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<TypedSemanticDiff<'id>, CodeDbError> {
    let branded_alloc = alloc;
    let erased = Erased::new(branded_alloc.alloc());
    with alloc = erased.handle() {
        semantic_diff_in(old, new, branded_alloc)
    }
}

fn semantic_diff_in<'id, A: Allocator>(
    old: &TypedSnapshot<'id>,
    new: &TypedSnapshot<'id>,
    branded_alloc: &BrandedAlloc<'id, A>,
) -> Result<TypedSemanticDiff<'id>, CodeDbError> using alloc: Alloc<'_> {
    let old_tree = old.combined_module_tree()?;
    let new_tree = new.combined_module_tree()?;

    let merkle_diff = LinearGuard::new(
        diff_trees(&old_tree, &new_tree, branded_alloc)?,
        move |d| d.drop_with(branded_alloc),
    );

    // Filter out edge-digest-only ripples (where BOTH `surface_digest` AND `body_digest` are
    // identical between `old` and `new`, e.g. when a callee's body changed during full workspace
    // re-ingest) so body-only edits NEVER masquerade as surface changes or invalidate callers!
    let mut true_surface_changed = LinearGuard::new(
        CompactVec::new(),
        move |v: CompactVec<ItemKey>| v.drop_with(alloc),
    );
    let mut extra_unchanged = 0usize;
    for &key in merkle_diff.surface_changed.as_slice() {
        let is_edge_ripple = match (old_tree.lookup(key), new_tree.lookup(key)) {
            (Some(a), Some(b)) => {
                a.surface_digest == b.surface_digest && a.body_digest == b.body_digest
            }
            _ => false,
        };
        if is_edge_ripple {
            extra_unchanged += 1;
        } else {
            true_surface_changed.try_push(key).map_err(|_| CodeDbError::AllocFailure)?;
        }
    }

    // Build a filtered MerkleDiff for exact TransitiveInvalidation (zero propagation on body-only!).
    let mut filtered_body = LinearGuard::new(
        alloc_vec(branded_alloc, merkle_diff.body_only_changed.len())?,
        move |v: UnmanagedVec<'id, ItemKey>| v.free(branded_alloc),
    );
    filtered_body
        .try_extend_from_slice(branded_alloc, merkle_diff.body_only_changed.as_slice())
        .map_err(|_| CodeDbError::AllocFailure)?;
    let mut filtered_added = LinearGuard::new(
        alloc_vec(branded_alloc, merkle_diff.added.len())?,
        move |v: UnmanagedVec<'id, ItemKey>| v.free(branded_alloc),
    );
    filtered_added
        .try_extend_from_slice(branded_alloc, merkle_diff.added.as_slice())
        .map_err(|_| CodeDbError::AllocFailure)?;
    let mut filtered_removed = LinearGuard::new(
        alloc_vec(branded_alloc, merkle_diff.removed.len())?,
        move |v: UnmanagedVec<'id, ItemKey>| v.free(branded_alloc),
    );
    filtered_removed
        .try_extend_from_slice(branded_alloc, merkle_diff.removed.as_slice())
        .map_err(|_| CodeDbError::AllocFailure)?;
    let mut filtered_surf = LinearGuard::new(
        alloc_vec(branded_alloc, true_surface_changed.len())?,
        move |v: UnmanagedVec<'id, ItemKey>| v.free(branded_alloc),
    );
    filtered_surf
        .try_extend_from_slice(branded_alloc, true_surface_changed.as_slice())
        .map_err(|_| CodeDbError::AllocFailure)?;

    let filtered_diff = LinearGuard::new(
        blaze_item_merkle::MerkleDiff {
            unchanged: merkle_diff.unchanged + extra_unchanged,
            surface_changed: LinearGuard::dismiss(filtered_surf),
            body_only_changed: LinearGuard::dismiss(filtered_body),
            added: LinearGuard::dismiss(filtered_added),
            removed: LinearGuard::dismiss(filtered_removed),
        },
        move |d| d.drop_with(branded_alloc),
    );

    let inv = LinearGuard::new(
        TransitiveInvalidation::compute(
            &old_tree,
            &filtered_diff,
            |nd| old.verified_node_by_digest(nd),
            branded_alloc,
        )?,
        move |x| x.drop_with(branded_alloc),
    );

    // Pair removed + added items to detect Moves (cross-module same name + surface) and
    // Renames (same module + kind + body) into ONE contiguous `relocated` buffer (0 allocs when empty).
    let mut relocated = LinearGuard::new(
        CompactVec::new(),
        move |v: CompactVec<RelocatedItem>| v.drop_with(alloc),
    );
    let mut matched_removed = LinearGuard::new(
        CompactVec::try_from_elem(false, merkle_diff.removed.len())
            .map_err(|_| CodeDbError::AllocFailure)?,
        move |v: CompactVec<bool>| v.drop_with(alloc),
    );
    let mut matched_added = LinearGuard::new(
        CompactVec::try_from_elem(false, merkle_diff.added.len())
            .map_err(|_| CodeDbError::AllocFailure)?,
        move |v: CompactVec<bool>| v.drop_with(alloc),
    );

    // Pass 1: Detect Moved items (different module, same name & kind & surface_digest).
    for (ri, &old_key) in merkle_diff.removed.as_slice().iter().enumerate() {
        let Some(oidx) = old.index_of_key(old_key) else { continue };
        let oit = old.items[oidx];
        let Some(ometa) = old.item_meta(oidx) else { continue };
        for &nidx in new.symbol_indices(ometa.item_name) {
            let nidx = nidx as usize;
            let nit = new.items[nidx];
            let new_key = nit.key;
            let Ok(ai) = merkle_diff.added.as_slice().binary_search(&new_key) else { continue };
            if matched_added[ai] {
                continue;
            }
            let Some(nmeta) = new.item_meta(nidx) else { continue };
            if oit.kind == nit.kind
                && ometa.module_path != nmeta.module_path
                && oit.surface_digest == nit.surface_digest
            {
                matched_removed[ri] = true;
                matched_added[ai] = true;
                relocated
                    .try_push(RelocatedItem { old_key, new_key })
                    .map_err(|_| CodeDbError::AllocFailure)?;
                break;
            }
        }
    }
    let moved_end = u32::try_from(relocated.len()).map_err(|_| CodeDbError::LengthOverflow)?;

    // Pass 2: Detect Renamed items (same module & kind, different name, identical non-empty body).
    for (ri, &old_key) in merkle_diff.removed.as_slice().iter().enumerate() {
        if matched_removed[ri] {
            continue;
        }
        let Some(oidx) = old.index_of_key(old_key) else { continue };
        let oit = old.items[oidx];
        let Some(ometa) = old.item_meta(oidx) else { continue };
        for (ai, &new_key) in merkle_diff.added.as_slice().iter().enumerate() {
            if matched_added[ai] {
                continue;
            }
            let Some(nidx) = new.index_of_key(new_key) else { continue };
            let nit = new.items[nidx];
            let Some(nmeta) = new.item_meta(nidx) else { continue };
            let body_matches =
                oit.body_digest != BodyDigest::EMPTY && oit.body_digest == nit.body_digest;
            if oit.kind == nit.kind
                && ometa.module_path == nmeta.module_path
                && ometa.item_name != nmeta.item_name
                && body_matches
            {
                matched_removed[ri] = true;
                matched_added[ai] = true;
                relocated
                    .try_push(RelocatedItem { old_key, new_key })
                    .map_err(|_| CodeDbError::AllocFailure)?;
                break;
            }
        }
    }

    // Pack all 5 `ItemKey` buckets into ONE single-allocation `UnmanagedBuckets<'id, ItemKey, 5>`!
    let rem_added_count = matched_added.as_slice().iter().filter(|&&m| !m).count();
    let rem_removed_count = matched_removed.as_slice().iter().filter(|&&m| !m).count();
    let counts = BucketCounts::<5>::from_array([
        u32::try_from(merkle_diff.body_only_changed.len())
            .map_err(|_| CodeDbError::LengthOverflow)?,
        u32::try_from(true_surface_changed.len()).map_err(|_| CodeDbError::LengthOverflow)?,
        u32::try_from(rem_added_count).map_err(|_| CodeDbError::LengthOverflow)?,
        u32::try_from(rem_removed_count).map_err(|_| CodeDbError::LengthOverflow)?,
        u32::try_from(inv.invalidated_dependents.len())
            .map_err(|_| CodeDbError::LengthOverflow)?,
    ]);

    let mut writer = LinearGuard::new(
        counts
            .try_begin_unmanaged::<ItemKey, A>(branded_alloc)
            .map_err(|_| CodeDbError::AllocFailure)?,
        move |w| w.abort(branded_alloc),
    );
    for &k in merkle_diff.body_only_changed.as_slice() {
        writer.push(0, k);
    }
    for &k in true_surface_changed.as_slice() {
        writer.push(1, k);
    }
    for (ai, &k) in merkle_diff.added.as_slice().iter().enumerate() {
        if !matched_added[ai] {
            writer.push(2, k);
        }
    }
    for (ri, &k) in merkle_diff.removed.as_slice().iter().enumerate() {
        if !matched_removed[ri] {
            writer.push(3, k);
        }
    }
    for &k in inv.invalidated_dependents.as_slice() {
        writer.push(4, k);
    }
    let keys = LinearGuard::dismiss(writer).finish(branded_alloc);

    let attestation_delta = match (old.attestation_digest(), new.attestation_digest()) {
        (None, None) => AttestationDelta::Unchanged(None),
        (Some(a), Some(b)) if a == b => AttestationDelta::Unchanged(Some(a)),
        (None, Some(n)) => AttestationDelta::Added(n),
        (Some(o), None) => AttestationDelta::Removed(o),
        (Some(old_att), Some(new_att)) => AttestationDelta::Changed { old: old_att, new: new_att },
    };

    Ok(TypedSemanticDiff {
        unchanged: merkle_diff.unchanged + extra_unchanged,
        keys,
        relocated: LinearGuard::dismiss(relocated),
        moved_end,
        attestation_delta,
    })
}

fn dedup_graph_edges(edges: &mut CompactVec<GraphEdge>) {
    let mut write = 0usize;
    for read in 0..edges.len() {
        let cur = edges[read];
        if write == 0 || edges[write - 1] != cur {
            edges[write] = cur;
            write += 1;
        }
    }
    edges.truncate(write);
}
