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

use blaze_id::ItemKey;
use blaze_item_merkle::{
    BodyDigest, EdgeKind, ItemKind, ModuleTreeRecord, NodeDigest, SurfaceDigest,
    TransitiveInvalidation, TreeEntry, VerifiedItemNode, VerifiedModuleTree, diff_trees,
};
use blaze_own::planted::Planted;
use blaze_own::{BrandedAlloc, DropWith, LinearGuard, UnmanagedString, UnmanagedVec};
use bstd::block::BlockIoExt;

use crate::format::{
    AttestationDigest, CodeDbError, CommandVerdict, RecordKind, SandboxPolicy, SnapshotDigest,
    VerifiedAttestation, VerifiedSnapshot, alloc_vec,
};
use crate::ingest::{ItemMeta, push_hex32};
use crate::plant::CodeDbPlant;
use crate::store::{CodeDb, CodeDbTx};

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
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct AttestationSummary {
    pub attestation_digest: AttestationDigest,
    pub snapshot_digest: SnapshotDigest,
    pub verdict: CommandVerdict,
    pub sandbox_policy: SandboxPolicy,
    pub timestamp_ns: u64,
    pub raw_offset: u32,
    pub raw_len: u32,
}

/// Indexed semantic view over a `BZSN01` snapshot (committed or uncommitted `CodeDbTx` overlay).
///
/// Stores **no allocator** (`176` bytes on 64-bit) and tears down via [`TypedSnapshot::free`] /
/// [`DropWith`].
#[blaze::linear]
#[derive(Debug)]
pub struct TypedSnapshot<'id> {
    snapshot_digest: SnapshotDigest,
    attestation_digest: Option<AttestationDigest>,
    items: UnmanagedVec<'id, IndexedItem>,
    node_to_item: UnmanagedVec<'id, (NodeDigest, u32)>,
    nodes_arena: UnmanagedVec<'id, u8>,
    combined_tree: UnmanagedVec<'id, u8>,
    fwd_edges: UnmanagedVec<'id, GraphEdge>,
    rev_edges: UnmanagedVec<'id, GraphEdge>,
    attestations: UnmanagedVec<'id, AttestationSummary>,
    att_arena: UnmanagedVec<'id, u8>,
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

/// Item moved across modules while keeping the same name and content.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct MovedItem {
    pub old_key: ItemKey,
    pub new_key: ItemKey,
}

/// Item renamed in place within the same module.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct RenamedItem {
    pub old_key: ItemKey,
    pub new_key: ItemKey,
}

/// Change in snapshot-level `BZAT01` attestation between two snapshots.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum AttestationDelta {
    Unchanged(Option<AttestationDigest>),
    Added(AttestationDigest),
    Removed(AttestationDigest),
    Changed { old: AttestationDigest, new: AttestationDigest },
}

/// Item-grained semantic diff between two [`TypedSnapshot`]s (reusing `blaze_item_merkle`, zero
/// stored allocators).
#[blaze::linear]
#[derive(Debug)]
pub struct TypedSemanticDiff<'id> {
    pub unchanged: usize,
    pub moved: UnmanagedVec<'id, MovedItem>,
    pub renamed: UnmanagedVec<'id, RenamedItem>,
    pub body_only_changed: UnmanagedVec<'id, ItemKey>,
    pub surface_changed: UnmanagedVec<'id, ItemKey>,
    pub added: UnmanagedVec<'id, ItemKey>,
    pub removed: UnmanagedVec<'id, ItemKey>,
    pub invalidated_dependents: UnmanagedVec<'id, ItemKey>,
    pub attestation_delta: AttestationDelta,
}

impl<'id> TypedSemanticDiff<'id> {
    /// Returns `true` when zero items changed, moved, were renamed, added, or removed.
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.moved.is_empty()
            && self.renamed.is_empty()
            && self.body_only_changed.is_empty()
            && self.surface_changed.is_empty()
            && self.added.is_empty()
            && self.removed.is_empty()
    }

    /// Frees all owned buffers in `alloc`.
    #[inline]
    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        let TypedSemanticDiff {
            unchanged: _,
            moved,
            renamed,
            body_only_changed,
            surface_changed,
            added,
            removed,
            invalidated_dependents,
            attestation_delta: _,
        } = self;
        let _g1 = LinearGuard::new(invalidated_dependents, move |v| v.free(alloc));
        let _g2 = LinearGuard::new(removed, move |v| v.free(alloc));
        let _g3 = LinearGuard::new(added, move |v| v.free(alloc));
        let _g4 = LinearGuard::new(surface_changed, move |v| v.free(alloc));
        let _g5 = LinearGuard::new(body_only_changed, move |v| v.free(alloc));
        let _g6 = LinearGuard::new(renamed, move |v| v.free(alloc));
        moved.free(alloc);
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
        let mut items = LinearGuard::new(
            UnmanagedVec::new(),
            move |v: UnmanagedVec<'id, IndexedItem>| v.free(alloc),
        );
        let mut node_to_item = LinearGuard::new(
            UnmanagedVec::new(),
            move |v: UnmanagedVec<'id, (NodeDigest, u32)>| v.free(alloc),
        );
        let mut nodes_arena = LinearGuard::new(
            UnmanagedVec::new(),
            move |v: UnmanagedVec<'id, u8>| v.free(alloc),
        );
        let mut tree_entries = LinearGuard::new(
            UnmanagedVec::new(),
            move |v: UnmanagedVec<'id, TreeEntry>| v.free(alloc),
        );
        let mut attestations = LinearGuard::new(
            UnmanagedVec::new(),
            move |v: UnmanagedVec<'id, AttestationSummary>| v.free(alloc),
        );
        let mut att_arena = LinearGuard::new(
            UnmanagedVec::new(),
            move |v: UnmanagedVec<'id, u8>| v.free(alloc),
        );

        let mut attestation_digest = None;

        if !snapshot.is_empty() {
            let snap_bytes = LinearGuard::new(
                db.read_record_with_tx(tx, RecordKind::Snapshot, snapshot.as_bytes(), alloc)?,
                move |v: UnmanagedVec<'id, u8>| v.free(alloc),
            );
            let sv = VerifiedSnapshot::open(snap_bytes.as_slice())?;
            attestation_digest = sv.attestation_digest();

            for m in sv.modules() {
                let tree_bytes = LinearGuard::new(
                    db.read_record_with_tx(
                        tx,
                        RecordKind::ModuleTree,
                        m.tree_digest.as_bytes(),
                        alloc,
                    )?,
                    move |v: UnmanagedVec<'id, u8>| v.free(alloc),
                );
                let tv = VerifiedModuleTree::open(tree_bytes.as_slice())?;
                for entry in tv.iter() {
                    let nbytes = LinearGuard::new(
                        db.read_record_with_tx(
                            tx,
                            RecordKind::ItemNode,
                            entry.node_digest.as_bytes(),
                            alloc,
                        )?,
                        move |v: UnmanagedVec<'id, u8>| v.free(alloc),
                    );
                    let nv = VerifiedItemNode::open(nbytes.as_slice())?;
                    let off = u32::try_from(nodes_arena.len())
                        .map_err(|_| CodeDbError::LengthOverflow)?;
                    let len = u32::try_from(nbytes.len())
                        .map_err(|_| CodeDbError::LengthOverflow)?;
                    nodes_arena
                        .try_extend_from_slice(alloc, nbytes.as_slice())
                        .map_err(|_| CodeDbError::AllocFailure)?;
                    items
                        .try_push(
                            alloc,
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
                    tree_entries.try_push(alloc, entry).map_err(|_| CodeDbError::AllocFailure)?;
                }
            }

            // Load all verified BZAT01 attestations targeting this snapshot (or linked from it).
            let att_digests = LinearGuard::new(
                db.list_digests_of_kind(RecordKind::Attestation, alloc)?,
                move |v: UnmanagedVec<'id, [u8; 32]>| v.free(alloc),
            );
            for raw_dig in att_digests.as_slice() {
                let abytes = LinearGuard::new(
                    db.read_record_with_tx(tx, RecordKind::Attestation, raw_dig, alloc)?,
                    move |v: UnmanagedVec<'id, u8>| v.free(alloc),
                );
                let av = db.verify_attestation_bytes(abytes.as_slice(), alloc)?;
                if av.snapshot_digest() == snapshot
                    || attestation_digest == Some(av.attestation_digest())
                {
                    let off = u32::try_from(att_arena.len())
                        .map_err(|_| CodeDbError::LengthOverflow)?;
                    let len = u32::try_from(abytes.len())
                        .map_err(|_| CodeDbError::LengthOverflow)?;
                    att_arena
                        .try_extend_from_slice(alloc, abytes.as_slice())
                        .map_err(|_| CodeDbError::AllocFailure)?;
                    attestations
                        .try_push(
                            alloc,
                            AttestationSummary {
                                attestation_digest: av.attestation_digest(),
                                snapshot_digest: av.snapshot_digest(),
                                verdict: av.verdict(),
                                sandbox_policy: av.sandbox_policy(),
                                timestamp_ns: av.timestamp_ns(),
                                raw_offset: off,
                                raw_len: len,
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
                .try_push(alloc, (it.node_digest, idx_u32))
                .map_err(|_| CodeDbError::AllocFailure)?;
        }
        node_to_item.sort_unstable();

        // Build unified BZMT01 module tree across all items in the snapshot.
        let combined_tree = LinearGuard::new(
            ModuleTreeRecord::encode_in(tree_entries.as_slice(), alloc)?,
            move |v: UnmanagedVec<'id, u8>| v.free(alloc),
        );

        // Build sorted forward and reverse edge tables directly from verified BZMN01 edges.
        let mut fwd_edges = LinearGuard::new(
            UnmanagedVec::new(),
            move |v: UnmanagedVec<'id, GraphEdge>| v.free(alloc),
        );
        let mut rev_edges = LinearGuard::new(
            UnmanagedVec::new(),
            move |v: UnmanagedVec<'id, GraphEdge>| v.free(alloc),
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
                    fwd_edges.try_push(alloc, ge).map_err(|_| CodeDbError::AllocFailure)?;
                    rev_edges.try_push(alloc, ge).map_err(|_| CodeDbError::AllocFailure)?;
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

    /// Finds an item's [`ItemKey`] by `(module_path, item_name)` (helper for callers & tests).
    pub fn find_key_by_name(&self, module_path: Option<&str>, item_name: &str) -> Option<ItemKey> {
        for idx in 0..self.items.len() {
            if let Some(meta) = self.item_meta(idx)
                && meta.item_name == item_name
                && module_path.is_none_or(|mp| meta.module_path == mp)
            {
                return Some(self.items[idx].key);
            }
        }
        None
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
        let nv = self.verified_node(idx)?;
        ItemMeta::decode(nv.bindings_bytes())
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

        let mut visited = LinearGuard::new(
            alloc_vec(alloc, n)?,
            move |v: UnmanagedVec<'id, bool>| v.free(alloc),
        );
        visited.try_resize(alloc, n, false).map_err(|_| CodeDbError::AllocFailure)?;
        visited[start_idx] = true;

        let mut queue = LinearGuard::new(
            UnmanagedVec::new(),
            move |v: UnmanagedVec<'id, (u32, u32)>| v.free(alloc),
        );
        queue
            .try_push(alloc, (start_idx as u32, 0))
            .map_err(|_| CodeDbError::AllocFailure)?;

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
                        queue
                            .try_push(alloc, (e.from_idx, depth + 1))
                            .map_err(|_| CodeDbError::AllocFailure)?;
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
                        queue
                            .try_push(alloc, (e.to_idx, depth + 1))
                            .map_err(|_| CodeDbError::AllocFailure)?;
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

        // Explicit stack frames: `(node_idx, next_edge_cursor)`.
        let mut path = LinearGuard::new(
            UnmanagedVec::new(),
            move |v: UnmanagedVec<'id, u32>| v.free(alloc),
        );
        let mut stack = LinearGuard::new(
            UnmanagedVec::new(),
            move |v: UnmanagedVec<'id, (u32, usize)>| v.free(alloc),
        );

        let start_pos = self.fwd_edges.as_slice().partition_point(|e| e.from_idx < start);
        path.try_push(alloc, start).map_err(|_| CodeDbError::AllocFailure)?;
        stack.try_push(alloc, (start, start_pos)).map_err(|_| CodeDbError::AllocFailure)?;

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
                        path.try_push(alloc, next).map_err(|_| CodeDbError::AllocFailure)?;
                        stack
                            .try_push(alloc, (next, next_pos))
                            .map_err(|_| CodeDbError::AllocFailure)?;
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
        let mut seen_crates = LinearGuard::new(
            UnmanagedVec::new(),
            move |v: UnmanagedVec<'id, [u8; 8]>| v.free(alloc),
        );
        for &k in edited_items.as_slice().iter().chain(transitive_items.as_slice().iter()) {
            let p = k.crate_prefix();
            if !seen_crates.as_slice().contains(&p) {
                seen_crates.try_push(alloc, p).map_err(|_| CodeDbError::AllocFailure)?;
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

        // 4. Covering BZAT01 attestations.
        let mut included_attestations = 0u32;
        if !self.attestations.is_empty() && text.len() < max_bytes {
            let header = "\n// === ATTESTATIONS ===\n";
            let mut wrote_header = false;
            for att in self.attestations.as_slice() {
                let start = att.raw_offset as usize;
                let end = start + att.raw_len as usize;
                let Some(raw) = self.att_arena.as_slice().get(start..end) else {
                    continue;
                };
                // Open with NoPlant (already verified on load).
                let Ok(av) = VerifiedAttestation::open(raw, alloc) else {
                    continue;
                };
                if av.tested_node_count() > 0 && !av.covers_node(target_it.node_digest) {
                    continue;
                }
                let mut line = LinearGuard::new(
                    UnmanagedString::new(),
                    move |s: UnmanagedString<'id>| s.free(alloc),
                );
                line.try_push_str(alloc, "// BZAT01 ").map_err(|_| CodeDbError::AllocFailure)?;
                push_hex32(&mut line, att.attestation_digest.as_bytes(), alloc)?;
                line.try_push_str(alloc, " verdict=").map_err(|_| CodeDbError::AllocFailure)?;
                let vstr = match att.verdict {
                    CommandVerdict::Pass => "PASS",
                    CommandVerdict::Fail => "FAIL",
                    CommandVerdict::Partial => "PARTIAL",
                };
                line.try_push_str(alloc, vstr).map_err(|_| CodeDbError::AllocFailure)?;
                line.try_push_str(alloc, " cmd=").map_err(|_| CodeDbError::AllocFailure)?;
                line.try_push_str(alloc, av.command()).map_err(|_| CodeDbError::AllocFailure)?;
                line.try_push(alloc, '\n').map_err(|_| CodeDbError::AllocFailure)?;

                let extra = if wrote_header { 0 } else { header.len() };
                if text.len().saturating_add(extra).saturating_add(line.len()) > max_bytes {
                    break;
                }
                if !wrote_header {
                    text.try_push_str(alloc, header).map_err(|_| CodeDbError::AllocFailure)?;
                    wrote_header = true;
                }
                text.try_push_str(alloc, line.as_str()).map_err(|_| CodeDbError::AllocFailure)?;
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
        } = self;
        let _g1 = LinearGuard::new(att_arena, move |v| v.free(alloc));
        let _g2 = LinearGuard::new(attestations, move |v| v.free(alloc));
        let _g3 = LinearGuard::new(rev_edges, move |v| v.free(alloc));
        let _g4 = LinearGuard::new(fwd_edges, move |v| v.free(alloc));
        let _g5 = LinearGuard::new(combined_tree, move |v| v.free(alloc));
        let _g6 = LinearGuard::new(nodes_arena, move |v| v.free(alloc));
        let _g7 = LinearGuard::new(node_to_item, move |v| v.free(alloc));
        items.free(alloc);
    }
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
    let old_tree = old.combined_module_tree()?;
    let new_tree = new.combined_module_tree()?;

    let merkle_diff = LinearGuard::new(
        diff_trees(&old_tree, &new_tree, alloc)?,
        move |d| d.drop_with(alloc),
    );

    // Filter out edge-digest-only ripples (where BOTH `surface_digest` AND `body_digest` are
    // identical between `old` and `new`, e.g. when a callee's body changed during full workspace
    // re-ingest) so body-only edits NEVER masquerade as surface changes or invalidate callers!
    let mut true_surface_changed = LinearGuard::new(
        UnmanagedVec::new(),
        move |v: UnmanagedVec<'id, ItemKey>| v.free(alloc),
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
            true_surface_changed.try_push(alloc, key).map_err(|_| CodeDbError::AllocFailure)?;
        }
    }

    // Build a filtered MerkleDiff for exact TransitiveInvalidation (zero propagation on body-only!).
    let mut filtered_body = LinearGuard::new(
        alloc_vec(alloc, merkle_diff.body_only_changed.len())?,
        move |v: UnmanagedVec<'id, ItemKey>| v.free(alloc),
    );
    filtered_body
        .try_extend_from_slice(alloc, merkle_diff.body_only_changed.as_slice())
        .map_err(|_| CodeDbError::AllocFailure)?;
    let mut filtered_added = LinearGuard::new(
        alloc_vec(alloc, merkle_diff.added.len())?,
        move |v: UnmanagedVec<'id, ItemKey>| v.free(alloc),
    );
    filtered_added
        .try_extend_from_slice(alloc, merkle_diff.added.as_slice())
        .map_err(|_| CodeDbError::AllocFailure)?;
    let mut filtered_removed = LinearGuard::new(
        alloc_vec(alloc, merkle_diff.removed.len())?,
        move |v: UnmanagedVec<'id, ItemKey>| v.free(alloc),
    );
    filtered_removed
        .try_extend_from_slice(alloc, merkle_diff.removed.as_slice())
        .map_err(|_| CodeDbError::AllocFailure)?;
    let mut filtered_surf = LinearGuard::new(
        alloc_vec(alloc, true_surface_changed.len())?,
        move |v: UnmanagedVec<'id, ItemKey>| v.free(alloc),
    );
    filtered_surf
        .try_extend_from_slice(alloc, true_surface_changed.as_slice())
        .map_err(|_| CodeDbError::AllocFailure)?;

    let filtered_diff = LinearGuard::new(
        blaze_item_merkle::MerkleDiff {
            unchanged: merkle_diff.unchanged + extra_unchanged,
            surface_changed: LinearGuard::dismiss(filtered_surf),
            body_only_changed: LinearGuard::dismiss(filtered_body),
            added: LinearGuard::dismiss(filtered_added),
            removed: LinearGuard::dismiss(filtered_removed),
        },
        move |d| d.drop_with(alloc),
    );

    let inv = LinearGuard::new(
        TransitiveInvalidation::compute(
            &old_tree,
            &filtered_diff,
            |nd| old.verified_node_by_digest(nd),
            alloc,
        )?,
        move |x| x.drop_with(alloc),
    );

    // Pair removed + added items to detect Moves (cross-module same name + surface) and
    // Renames (same module + kind + body).
    let mut moved = LinearGuard::new(
        UnmanagedVec::new(),
        move |v: UnmanagedVec<'id, MovedItem>| v.free(alloc),
    );
    let mut renamed = LinearGuard::new(
        UnmanagedVec::new(),
        move |v: UnmanagedVec<'id, RenamedItem>| v.free(alloc),
    );
    let mut matched_removed = LinearGuard::new(
        alloc_vec(alloc, merkle_diff.removed.len())?,
        move |v: UnmanagedVec<'id, bool>| v.free(alloc),
    );
    matched_removed
        .try_resize(alloc, merkle_diff.removed.len(), false)
        .map_err(|_| CodeDbError::AllocFailure)?;
    let mut matched_added = LinearGuard::new(
        alloc_vec(alloc, merkle_diff.added.len())?,
        move |v: UnmanagedVec<'id, bool>| v.free(alloc),
    );
    matched_added
        .try_resize(alloc, merkle_diff.added.len(), false)
        .map_err(|_| CodeDbError::AllocFailure)?;

    // Pass 1: Detect Moved items (different module, same name & kind & surface_digest).
    for (ri, &old_key) in merkle_diff.removed.as_slice().iter().enumerate() {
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
            if oit.kind == nit.kind
                && ometa.item_name == nmeta.item_name
                && ometa.module_path != nmeta.module_path
                && oit.surface_digest == nit.surface_digest
            {
                matched_removed[ri] = true;
                matched_added[ai] = true;
                moved
                    .try_push(alloc, MovedItem { old_key, new_key })
                    .map_err(|_| CodeDbError::AllocFailure)?;
                break;
            }
        }
    }

    // Pass 2: Detect Renamed items (same module & kind, different name, identical non-empty body
    // OR matching kind in same module when sole pair).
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
            let body_matches = oit.body_digest != BodyDigest::EMPTY && oit.body_digest == nit.body_digest;
            if oit.kind == nit.kind
                && ometa.module_path == nmeta.module_path
                && ometa.item_name != nmeta.item_name
                && body_matches
            {
                matched_removed[ri] = true;
                matched_added[ai] = true;
                renamed
                    .try_push(alloc, RenamedItem { old_key, new_key })
                    .map_err(|_| CodeDbError::AllocFailure)?;
                break;
            }
        }
    }

    let mut remaining_added = LinearGuard::new(
        UnmanagedVec::new(),
        move |v: UnmanagedVec<'id, ItemKey>| v.free(alloc),
    );
    for (ai, &k) in merkle_diff.added.as_slice().iter().enumerate() {
        if !matched_added[ai] {
            remaining_added.try_push(alloc, k).map_err(|_| CodeDbError::AllocFailure)?;
        }
    }

    let mut remaining_removed = LinearGuard::new(
        UnmanagedVec::new(),
        move |v: UnmanagedVec<'id, ItemKey>| v.free(alloc),
    );
    for (ri, &k) in merkle_diff.removed.as_slice().iter().enumerate() {
        if !matched_removed[ri] {
            remaining_removed.try_push(alloc, k).map_err(|_| CodeDbError::AllocFailure)?;
        }
    }

    let mut body_only_changed = LinearGuard::new(
        alloc_vec(alloc, merkle_diff.body_only_changed.len())?,
        move |v: UnmanagedVec<'id, ItemKey>| v.free(alloc),
    );
    body_only_changed
        .try_extend_from_slice(alloc, merkle_diff.body_only_changed.as_slice())
        .map_err(|_| CodeDbError::AllocFailure)?;

    let mut surface_changed = LinearGuard::new(
        alloc_vec(alloc, true_surface_changed.len())?,
        move |v: UnmanagedVec<'id, ItemKey>| v.free(alloc),
    );
    surface_changed
        .try_extend_from_slice(alloc, true_surface_changed.as_slice())
        .map_err(|_| CodeDbError::AllocFailure)?;

    let mut invalidated_dependents = LinearGuard::new(
        alloc_vec(alloc, inv.invalidated_dependents.len())?,
        move |v: UnmanagedVec<'id, ItemKey>| v.free(alloc),
    );
    invalidated_dependents
        .try_extend_from_slice(alloc, inv.invalidated_dependents.as_slice())
        .map_err(|_| CodeDbError::AllocFailure)?;

    let attestation_delta = match (old.attestation_digest(), new.attestation_digest()) {
        (None, None) => AttestationDelta::Unchanged(None),
        (Some(a), Some(b)) if a == b => AttestationDelta::Unchanged(Some(a)),
        (None, Some(n)) => AttestationDelta::Added(n),
        (Some(o), None) => AttestationDelta::Removed(o),
        (Some(old_att), Some(new_att)) => AttestationDelta::Changed { old: old_att, new: new_att },
    };

    Ok(TypedSemanticDiff {
        unchanged: merkle_diff.unchanged + extra_unchanged,
        moved: LinearGuard::dismiss(moved),
        renamed: LinearGuard::dismiss(renamed),
        body_only_changed: LinearGuard::dismiss(body_only_changed),
        surface_changed: LinearGuard::dismiss(surface_changed),
        added: LinearGuard::dismiss(remaining_added),
        removed: LinearGuard::dismiss(remaining_removed),
        invalidated_dependents: LinearGuard::dismiss(invalidated_dependents),
        attestation_delta,
    })
}

fn dedup_graph_edges<'id>(edges: &mut UnmanagedVec<'id, GraphEdge>) {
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
