//! Transactional TigerBeetle-style item-Merkle code database over [`bstd::block`].
//!
//! - [`CodeDb<'id, B, P>`]: Fixed-offset layout (`LBA 0..2` alternating superblock `BZDB01`,
//!   `LBA 2..2+wal_blocks` ring WAL, `LBA 2+wal_blocks..` append-only 8-byte-aligned slab).
//!   Zero temp files, zero renames, **zero stored allocators** (capability-threaded collections and `DropWith`).
//! - [`CodeDbTx<'id>`]: Linear (`#[blaze::linear]`) atomic transaction staging items, assets,
//!   attestations, modules, snapshots, and branch refs in memory. `commit_tx` persists all data
//!   via WAL + slab + ONE [`AlternatingSuperblock::commit_flip`]; `abort` frees memory with zero
//!   disk writes.
//! - Branch/ref table (`main`, feature branches, tags) and O(1) snapshot switching / undo.

#![blaze::sans_io]

use core::alloc::Allocator;
use core::fmt;

use blaze_git::ssh_sign::Ed25519SigningKey;
use blaze_id::{ContentId, ItemKey};
use blaze_item_merkle::{
    ModuleTreeRecord, NodeDigest, TreeDigest, TreeEntry, VerifiedItemNode, VerifiedModuleTree,
};
use blaze_own::cap::{CompactString, CompactVec};
use blaze_own::planted::{NoPlant, Planted};
use blaze_own::{
    Alloc, BrandedAlloc, DropWith, Erased, LinearGuard, UnmanagedString, UnmanagedVec,
};
use bstd::block::{
    AlternatingSuperblock, AppendSlab, BlockIoExt, Blocks, Lba, RingWal, SlabConfig, SlabOffset,
    WalConfig, WalWatermark,
};

use crate::format::{
    AttestationDigest, AttestationInput, CodeDbError, IndexRow, ModuleDigest, ModuleRecordInput,
    NO_OFFSET, RecordKind, RefRow, SUPERBLOCK_MAGIC, SUPERBLOCK_VERSION, SnapshotAssetRow,
    SnapshotCrateRow, SnapshotDigest, SnapshotInput, SnapshotModuleRow, SnapshotOriginRow,
    SuperblockPayload, VerifiedAttestation, VerifiedBlobRecord, VerifiedIndexRecord,
    VerifiedModuleRecord, VerifiedRefsRecord, VerifiedSnapshot, alloc_vec,
    encode_attestation_record, encode_blob_record, encode_index_record, encode_module_record,
    encode_refs_record, encode_snapshot_record, push_cap_bytes, read_array_32, read_u32_le,
    read_u64_le, sort_and_dedup_index, validate_ref_name, validate_rel_path,
};
use crate::plant::CodeDbPlant;

/// Magic tag inside a WAL payload frame written by [`CodeDb::commit_tx`].
const WAL_TX_MAGIC: [u8; 4] = *b"BZTX";

/// Geometry configuration for a [`CodeDb`] container file or block device.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct CodeDbConfig {
    /// Number of 4 KiB blocks reserved for the ring WAL starting at `LBA 2`.
    pub wal_blocks: Blocks,
    /// Optional explicit timestamp (nanoseconds) used when auto-materializing a snapshot from
    /// item/asset ops in a transaction.
    pub default_timestamp_ns: u64,
}

impl CodeDbConfig {
    /// Standard configuration (`64` blocks = 256 KiB ring WAL, suitable for both local repos and
    /// compact simulated devices).
    pub const DEFAULT: CodeDbConfig = CodeDbConfig {
        wal_blocks: Blocks(64),
        default_timestamp_ns: 0,
    };

    /// Compact configuration (`16` blocks = 64 KiB ring WAL) for small DST devices.
    pub const COMPACT: CodeDbConfig = CodeDbConfig {
        wal_blocks: Blocks(16),
        default_timestamp_ns: 0,
    };

    fn geometries(self, total_blocks: Blocks) -> Result<(WalConfig, SlabConfig), CodeDbError> {
        let wal_start = Lba(2);
        let slab_start_u64 = 2u64
            .checked_add(self.wal_blocks.0)
            .ok_or(CodeDbError::LengthOverflow)?;
        if self.wal_blocks.0 == 0 || slab_start_u64 >= total_blocks.0 {
            return Err(CodeDbError::InvalidName {
                what: "CodeDbConfig wal_blocks exceeds device size",
            });
        }
        let slab_blocks = Blocks(total_blocks.0 - slab_start_u64);
        Ok((
            WalConfig { base_lba: wal_start, wal_blocks: self.wal_blocks },
            SlabConfig { base_lba: Lba(slab_start_u64), max_blocks: slab_blocks },
        ))
    }
}

/// One branch/tag entry in the database's in-memory ref table (zero stored allocator, `48` bytes).
#[blaze::linear]
#[derive(Debug)]
pub struct StoredRef<'id> {
    pub name: UnmanagedString<'id>,
    pub target: SnapshotDigest,
}

impl<'id> StoredRef<'id> {
    #[inline]
    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        self.name.free(alloc);
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for StoredRef<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

/// One staged content-addressed record held inside a [`CodeDbTx`] (zero stored allocator).
#[blaze::linear]
#[derive(Debug)]
pub struct StagedRecord<'id> {
    pub kind: RecordKind,
    pub digest: [u8; 32],
    pub bytes: UnmanagedVec<'id, u8>,
}

impl<'id> StagedRecord<'id> {
    #[inline]
    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        self.bytes.free(alloc);
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for StagedRecord<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

/// One item-level mutation staged via [`CodeDbTx::put_item`] or [`CodeDbTx::remove_item`].
#[blaze::linear]
#[derive(Debug)]
pub enum StagedItemOp<'id> {
    Put {
        module_path: UnmanagedString<'id>,
        key: ItemKey,
        node_digest: NodeDigest,
    },
    Remove {
        module_path: UnmanagedString<'id>,
        key: ItemKey,
    },
}

impl<'id> StagedItemOp<'id> {
    #[inline]
    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        match self {
            StagedItemOp::Put { module_path, .. } | StagedItemOp::Remove { module_path, .. } => {
                module_path.free(alloc);
            }
        }
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for StagedItemOp<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

/// One staged non-Rust asset mutation (`Cargo.toml`, docs, etc.).
#[blaze::linear]
#[derive(Debug)]
pub struct StagedAsset<'id> {
    pub rel_path: UnmanagedString<'id>,
    pub content_id: ContentId,
    pub byte_len: u64,
}

impl<'id> StagedAsset<'id> {
    #[inline]
    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        self.rel_path.free(alloc);
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for StagedAsset<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

/// Linear (`#[blaze::linear]`) atomic transaction staging buffer for [`CodeDb`].
///
/// Stores **no allocator** (`144` bytes on 64-bit). Must be consumed via either
/// [`CodeDb::commit_tx`] (WAL + slab + ONE superblock flip) or [`CodeDbTx::abort`] /
/// [`DropWith::drop_with`] (zero disk writes).
#[blaze::linear]
pub struct CodeDbTx<'id> {
    base_snapshot: SnapshotDigest,
    staged_records: CompactVec<StagedRecord<'id>>,
    staged_items: CompactVec<StagedItemOp<'id>>,
    staged_assets: CompactVec<StagedAsset<'id>>,
    staged_refs: CompactVec<StoredRef<'id>>,
    next_head: Option<SnapshotDigest>,
    timestamp_ns: u64,
}

impl fmt::Debug for CodeDbTx<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("CodeDbTx")
            .field("base_snapshot", &self.base_snapshot)
            .field("staged_records", &self.staged_records.as_slice())
            .field("staged_items", &self.staged_items.as_slice())
            .field("staged_assets", &self.staged_assets.as_slice())
            .field("staged_refs", &self.staged_refs.as_slice())
            .field("next_head", &self.next_head)
            .field("timestamp_ns", &self.timestamp_ns)
            .finish()
    }
}

impl<'id> CodeDbTx<'id> {
    /// Starts a fresh in-memory transaction over `base_snapshot` (zero allocations).
    #[inline]
    pub const fn begin(base_snapshot: SnapshotDigest) -> CodeDbTx<'id> {
        CodeDbTx {
            base_snapshot,
            staged_records: CompactVec::new(),
            staged_items: CompactVec::new(),
            staged_assets: CompactVec::new(),
            staged_refs: CompactVec::new(),
            next_head: None,
            timestamp_ns: 0,
        }
    }

    /// Snapshot digest this transaction started from.
    #[inline]
    pub const fn base_snapshot(&self) -> SnapshotDigest {
        self.base_snapshot
    }

    /// Sets the logical timestamp (nanoseconds) for any snapshot created by this transaction.
    #[inline]
    pub fn set_timestamp_ns(&mut self, timestamp_ns: u64) {
        self.timestamp_ns = timestamp_ns;
    }

    pub(crate) const fn timestamp_ns(&self) -> u64 {
        self.timestamp_ns
    }

    /// Publishes a fully prepared record batch into an empty transaction.
    pub(crate) fn install_snapshot<A: Allocator>(
        &mut self,
        staged: &mut Self,
        snapshot: SnapshotDigest,
        branded: &BrandedAlloc<'id, A>,
    ) -> Result<(), CodeDbError> {
        debug_assert!(self.is_empty());
        debug_assert!(staged.staged_items.is_empty() && staged.staged_assets.is_empty());
        debug_assert!(staged.staged_refs.is_empty());
        let erased = Erased::new(branded.alloc());
        with alloc = erased.handle() {
            self.staged_records.try_reserve(staged.staged_records.len())
                .map_err(|_| CodeDbError::AllocFailure)?;
            while let Some(record) = staged.staged_records.pop() {
                self.staged_records.push(record);
            }
        }
        self.set_head_snapshot(snapshot);
        Ok(())
    }

    /// Explicit head snapshot staged on this transaction, if set.
    #[inline]
    pub const fn staged_head_snapshot(&self) -> Option<SnapshotDigest> {
        self.next_head
    }

    /// Sets the head snapshot to flip to when this transaction commits.
    #[inline]
    pub fn set_head_snapshot(&mut self, head: SnapshotDigest) {
        self.next_head = Some(head);
    }

    /// Returns whether zero records, item ops, asset ops, ref updates, or head changes are staged.
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.staged_records.is_empty()
            && self.staged_items.is_empty()
            && self.staged_assets.is_empty()
            && self.staged_refs.is_empty()
            && self.next_head.is_none()
    }

    /// Number of staged content-addressed records in memory.
    #[inline]
    pub fn staged_record_count(&self) -> usize {
        self.staged_records.len()
    }

    /// Stages a pre-verified raw content-addressed record `(kind, digest, bytes)` in memory.
    /// Deduplicates against already-staged records with the same `(kind, digest)`.
    pub fn put_raw_record<A: Allocator>(
        &mut self,
        kind: RecordKind,
        digest: [u8; 32],
        bytes: &[u8],
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<(), CodeDbError> {
        if self.get_staged_record(kind, &digest).is_some() {
            return Ok(());
        }
        let bytes = UnmanagedVec::try_from_slice_in(alloc, bytes)
            .map_err(|_| CodeDbError::AllocFailure)?;
        let rec = StagedRecord { kind, digest, bytes };
        let erased = Erased::new(alloc.alloc());
        let alloc_cap = erased.handle();
        let pushed = with alloc = alloc_cap { self.staged_records.try_push(rec) };
        if let Err(refused) = pushed {
            refused.value.free(alloc);
            return Err(CodeDbError::AllocFailure);
        }
        Ok(())
    }

    /// Verifies `node_bytes` once as a canonical `BZMN01` record and stages an item put into
    /// `module_path` under `key`.
    pub fn put_item<A: Allocator>(
        &mut self,
        module_path: &str,
        key: ItemKey,
        node_bytes: &[u8],
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<NodeDigest, CodeDbError> {
        validate_rel_path(module_path)?;
        let verified = VerifiedItemNode::open(node_bytes)?;
        let digest = verified.node_digest();
        self.put_raw_record(RecordKind::ItemNode, digest.0, node_bytes, alloc)?;
        let path_str = UnmanagedString::try_from_str_in(alloc, module_path)
            .map_err(|_| CodeDbError::AllocFailure)?;
        let op = StagedItemOp::Put { module_path: path_str, key, node_digest: digest };
        let erased = Erased::new(alloc.alloc());
        let alloc_cap = erased.handle();
        let pushed = with alloc = alloc_cap { self.staged_items.try_push(op) };
        if let Err(refused) = pushed {
            refused.value.free(alloc);
            return Err(CodeDbError::AllocFailure);
        }
        Ok(digest)
    }

    /// Stages removal of `key` from `module_path`.
    pub fn remove_item<A: Allocator>(
        &mut self,
        module_path: &str,
        key: ItemKey,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<(), CodeDbError> {
        validate_rel_path(module_path)?;
        let path_str = UnmanagedString::try_from_str_in(alloc, module_path)
            .map_err(|_| CodeDbError::AllocFailure)?;
        let op = StagedItemOp::Remove { module_path: path_str, key };
        let erased = Erased::new(alloc.alloc());
        let alloc_cap = erased.handle();
        let pushed = with alloc = alloc_cap { self.staged_items.try_push(op) };
        if let Err(refused) = pushed {
            refused.value.free(alloc);
            return Err(CodeDbError::AllocFailure);
        }
        Ok(())
    }

    /// Encodes and stages a non-Rust asset (`Cargo.toml`, docs, etc.) at `rel_path`.
    pub fn put_asset<A: Allocator>(
        &mut self,
        rel_path: &str,
        bytes: &[u8],
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<ContentId, CodeDbError> {
        validate_rel_path(rel_path)?;
        let (cid, encoded) = encode_blob_record(bytes, alloc)?;
        let encoded = LinearGuard::new(encoded, move |v| v.free(alloc));
        self.put_raw_record(RecordKind::Blob, cid.0, encoded.as_slice(), alloc)?;
        let path_str = UnmanagedString::try_from_str_in(alloc, rel_path)
            .map_err(|_| CodeDbError::AllocFailure)?;
        let asset = StagedAsset {
            rel_path: path_str,
            content_id: cid,
            byte_len: bytes.len() as u64,
        };
        let erased = Erased::new(alloc.alloc());
        let alloc_cap = erased.handle();
        let pushed = with alloc = alloc_cap { self.staged_assets.try_push(asset) };
        if let Err(refused) = pushed {
            refused.value.free(alloc);
            return Err(CodeDbError::AllocFailure);
        }
        Ok(cid)
    }

    /// Signs and stages a `BZAT01` Ed25519 attestation record in this transaction.
    pub fn put_attestation<A: Allocator>(
        &mut self,
        input: &AttestationInput<'_>,
        signing_key: &Ed25519SigningKey,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<AttestationDigest, CodeDbError> {
        let (att_digest, encoded) = encode_attestation_record(input, signing_key, alloc)?;
        let encoded = LinearGuard::new(encoded, move |v| v.free(alloc));
        self.put_raw_record(RecordKind::Attestation, att_digest.0, encoded.as_slice(), alloc)?;
        Ok(att_digest)
    }

    /// Stages a branch/ref update (`name -> target`).
    pub fn set_ref<A: Allocator>(
        &mut self,
        name: &str,
        target: SnapshotDigest,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<(), CodeDbError> {
        validate_ref_name(name)?;
        for existing in self.staged_refs.as_mut_slice() {
            if existing.name.as_str() == name {
                existing.target = target;
                return Ok(());
            }
        }
        let ref_name =
            UnmanagedString::try_from_str_in(alloc, name).map_err(|_| CodeDbError::AllocFailure)?;
        let entry = StoredRef { name: ref_name, target };
        let erased = Erased::new(alloc.alloc());
        let alloc_cap = erased.handle();
        let pushed = with alloc = alloc_cap { self.staged_refs.try_push(entry) };
        if let Err(refused) = pushed {
            refused.value.free(alloc);
            return Err(CodeDbError::AllocFailure);
        }
        Ok(())
    }

    /// Looks up a staged record in this transaction's in-memory overlay.
    pub fn get_staged_record(&self, kind: RecordKind, digest: &[u8; 32]) -> Option<&[u8]> {
        for rec in self.staged_records.as_slice().iter().rev() {
            if rec.kind == kind && rec.digest == *digest {
                return Some(rec.bytes.as_slice());
            }
        }
        None
    }

    /// Iterates over staged item operations in insertion order.
    #[inline]
    pub fn staged_item_ops(&self) -> &[StagedItemOp<'id>] {
        self.staged_items.as_slice()
    }

    /// Iterates over staged asset updates in insertion order.
    #[inline]
    pub fn staged_assets(&self) -> &[StagedAsset<'id>] {
        self.staged_assets.as_slice()
    }

    /// Iterates over staged branch/ref updates.
    #[inline]
    pub fn staged_refs(&self) -> &[StoredRef<'id>] {
        self.staged_refs.as_slice()
    }

    /// Aborts the transaction, freeing all staged buffers with **zero disk writes**.
    #[inline]
    #[blaze::consumes]
    pub fn abort<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        self.free(alloc);
    }

    #[blaze::consumes]
    fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        let CodeDbTx {
            base_snapshot: _,
            staged_records,
            staged_items,
            staged_assets,
            staged_refs,
            next_head: _,
            timestamp_ns: _,
        } = self;
        let _g_refs = LinearGuard::new(staged_refs, move |v| v.drop_with_each(alloc.alloc(), alloc));
        let _g_assets = LinearGuard::new(staged_assets, move |v| v.drop_with_each(alloc.alloc(), alloc));
        let _g_items = LinearGuard::new(staged_items, move |v| v.drop_with_each(alloc.alloc(), alloc));
        staged_records.drop_with_each(alloc.alloc(), alloc);
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for CodeDbTx<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.abort(cx);
    }
}

/// Transactional item-Merkle code database over any [`BlockIoExt`] device (`SimBlockIo`,
/// `MappedFileIo`, `DirectIo`), with **zero stored allocators**.
#[blaze::linear]
pub struct CodeDb<'id, B: BlockIoExt, P: Planted<CodeDbPlant> = NoPlant> {
    io: B,
    superblock: AlternatingSuperblock,
    wal: RingWal,
    slab: AppendSlab,
    payload: SuperblockPayload,
    index: CompactVec<IndexRow>,
    refs: CompactVec<StoredRef<'id>>,
    config: CodeDbConfig,
    plant: P,
}

impl<'id, B: BlockIoExt> CodeDb<'id, B, NoPlant> {
    /// Opens (or initializes on a fresh zeroed device) a [`CodeDb`] over `io`.
    pub fn open<A: Allocator>(
        io: B,
        config: CodeDbConfig,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<CodeDb<'id, B, NoPlant>, CodeDbError> {
        CodeDb::open_planted(io, config, alloc, NoPlant)
    }
}

impl<'id, B: BlockIoExt, P: Planted<CodeDbPlant>> CodeDb<'id, B, P> {
    /// Opens a [`CodeDb`] with a typed [`Planted`] fault seam for DST negative controls.
    pub fn open_planted<A: Allocator>(
        mut io: B,
        config: CodeDbConfig,
        alloc: &BrandedAlloc<'id, A>,
        plant: P,
    ) -> Result<CodeDb<'id, B, P>, CodeDbError> {
        let (wal_cfg, slab_cfg) = config.geometries(io.total_blocks())?;
        let superblock =
            AlternatingSuperblock::open(&mut io, SUPERBLOCK_MAGIC, SUPERBLOCK_VERSION)?;

        let payload = if superblock.is_fresh() {
            SuperblockPayload::FRESH
        } else {
            let p = SuperblockPayload::from_bytes(superblock.payload())?;
            if p.generation != superblock.generation() {
                return Err(CodeDbError::ChecksumMismatch { what: "BZDB01 generation" });
            }
            p
        };

        let slab = AppendSlab::open(&mut io, slab_cfg, payload.slab_cursor)?;

        let erased = Erased::new(alloc.alloc());
        let alloc_cap = erased.handle();
        let mut index = LinearGuard::new(
            CompactVec::new(),
            move |v: CompactVec<IndexRow>| v.drop_with(alloc_cap),
        );
        let mut refs = LinearGuard::new(
            CompactVec::new(),
            move |v: CompactVec<StoredRef<'id>>| v.drop_with_each(alloc_cap, alloc),
        );

        // Load last compacted BZIX01 content index from slab.
        if payload.index_offset != NO_OFFSET && payload.index_len > 0 {
            with alloc = alloc_cap {
                with_slab_bytes(
                    &slab,
                    &mut io,
                    SlabOffset(payload.index_offset),
                    payload.index_len as usize,
                    |bytes| {
                        let verified = VerifiedIndexRecord::open(bytes)?;
                        with alloc = alloc_cap {
                            index.try_reserve(verified.len()).map_err(|_| CodeDbError::AllocFailure)?;
                            for i in 0..verified.len() {
                                index.try_push(verified.get(i)?)
                                    .map_err(|_| CodeDbError::AllocFailure)?;
                            }
                        }
                        Ok(())
                    },
                )
            }?;
        }

        // Load last compacted BZRF01 refs table from slab.
        if payload.refs_offset != NO_OFFSET && payload.refs_len > 0 {
            let load_refs = |bytes: &[u8]| {
                for row in VerifiedRefsRecord::open(bytes)?.iter() {
                    upsert_ref_vec(&mut refs, row.name, row.target, alloc)?;
                }
                Ok(())
            };
            with alloc = alloc_cap {
                with_slab_bytes(
                    &slab,
                    &mut io,
                    SlabOffset(payload.refs_offset),
                    payload.refs_len as usize,
                    load_refs,
                )
            }?;
        }

        // Replay ring WAL records whose `commit_gen <= committed_generation`.
        let committed_gen = payload.generation;
        let skip_wal_replay = plant.has(CodeDbPlant::SkipWalReplay);
        let mut replay_err: Option<CodeDbError> = None;

        let wal = RingWal::recover(
            &mut io,
            wal_cfg,
            payload.wal_watermark,
            alloc.alloc(),
            |_seq, frame_bytes| {
                if replay_err.is_some() || skip_wal_replay {
                    return;
                }
                if let Err(e) =
                    apply_wal_tx_frame(frame_bytes, committed_gen, &mut index, &mut refs, alloc)
                {
                    replay_err = Some(e);
                }
            },
        )?;

        if let Some(err) = replay_err {
            return Err(err);
        }

        sort_and_dedup_index(&mut index);

        Ok(CodeDb {
            io,
            superblock,
            wal,
            slab,
            payload,
            index: LinearGuard::dismiss(index),
            refs: LinearGuard::dismiss(refs),
            config,
            plant,
        })
    }

    /// Current durable superblock generation (`0` on a fresh database).
    #[inline]
    pub const fn generation(&self) -> u64 {
        self.payload.generation
    }

    /// Current default head snapshot digest (`SnapshotDigest::EMPTY` if fresh).
    #[inline]
    pub const fn head_snapshot(&self) -> SnapshotDigest {
        self.payload.head_snapshot
    }

    /// Number of distinct content-addressed records indexed in this database.
    #[inline]
    pub fn record_count(&self) -> usize {
        self.index.len()
    }

    /// Number of named branches/refs currently tracked.
    #[inline]
    pub fn ref_count(&self) -> usize {
        self.refs.len()
    }

    /// Current committed slab cursor in bytes.
    #[inline]
    pub const fn slab_cursor(&self) -> u64 {
        self.slab.cursor()
    }

    /// Number of uncompacted WAL frames waiting for compaction.
    #[inline]
    pub const fn pending_wal_records(&self) -> u64 {
        self.wal.pending_records()
    }

    /// Borrows the underlying block device (useful in DSTs to inspect or arm power cuts).
    #[inline]
    pub const fn io(&self) -> &B {
        &self.io
    }

    /// Mutably borrows the underlying block device (useful in DSTs to arm power cuts).
    #[inline]
    pub fn io_mut(&mut self) -> &mut B {
        &mut self.io
    }

    /// Resolves a named branch or ref to its [`SnapshotDigest`].
    pub fn get_ref(&self, name: &str) -> Option<SnapshotDigest> {
        for r in self.refs.as_slice() {
            if r.name.as_str() == name {
                return Some(r.target);
            }
        }
        None
    }

    /// Returns all tracked branch/ref entries.
    #[inline]
    pub fn list_refs(&self) -> &[StoredRef<'id>] {
        self.refs.as_slice()
    }

    /// Returns `true` if a content-addressed record `(kind, digest)` exists in the database.
    pub fn has_record(&self, kind: RecordKind, digest: &[u8; 32]) -> bool {
        find_index_row(self.index.as_slice(), kind, digest).is_some()
    }

    /// Starts a new atomic [`CodeDbTx`] based on the current head snapshot.
    #[inline]
    pub fn begin_tx(&self) -> CodeDbTx<'id> {
        CodeDbTx::begin(self.payload.head_snapshot)
    }

    /// Reads raw bytes for `(kind, digest)` from the slab (using zero-copy `read_mapped` when
    /// available, falling back to aligned block reads).
    pub fn read_record<A: Allocator>(
        &mut self,
        kind: RecordKind,
        digest: &[u8; 32],
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<UnmanagedVec<'id, u8>, CodeDbError> {
        let Some(row) = find_index_row(self.index.as_slice(), kind, digest) else {
            return Err(CodeDbError::MissingRecord { kind, digest: *digest });
        };
        read_slab_bytes(&self.slab, &mut self.io, SlabOffset(row.slab_offset), row.byte_len as usize, alloc)
    }

    /// Reads raw bytes for `(kind, digest)` checking an optional uncommitted `tx` overlay FIRST,
    /// then falling back to the durable slab.
    pub fn read_record_with_tx<A: Allocator>(
        &mut self,
        tx: Option<&CodeDbTx<'id>>,
        kind: RecordKind,
        digest: &[u8; 32],
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<UnmanagedVec<'id, u8>, CodeDbError> {
        if let Some(overlay) = tx
            && let Some(bytes) = overlay.get_staged_record(kind, digest)
        {
            return UnmanagedVec::try_from_slice_in(alloc, bytes)
                .map_err(|_| CodeDbError::AllocFailure);
        }
        self.read_record(kind, digest, alloc)
    }

    /// Reads and verifies a `BZAT01` attestation record by digest (respecting `CodeDbPlant`).
    pub fn verify_attestation_bytes<'b, A: Allocator>(
        &self,
        bytes: &'b [u8],
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<VerifiedAttestation<'b>, CodeDbError> {
        VerifiedAttestation::open_planted(bytes, alloc, self.plant)
    }

    /// Lists all indexed digests of a given [`RecordKind`].
    pub fn list_digests_of_kind<A: Allocator>(
        &self,
        kind: RecordKind,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<UnmanagedVec<'id, [u8; 32]>, CodeDbError> {
        let mut out = LinearGuard::new(
            UnmanagedVec::new(),
            move |v: UnmanagedVec<'id, [u8; 32]>| v.free(alloc),
        );
        for row in self.index.as_slice() {
            if row.kind == kind {
                out.try_push(alloc, row.digest).map_err(|_| CodeDbError::AllocFailure)?;
            }
        }
        Ok(LinearGuard::dismiss(out))
    }

    /// Materializes any item-level (`put_item` / `remove_item`) or asset-level (`put_asset`) ops
    /// staged in `tx` onto `tx.base_snapshot`, staging the updated `BZMT01`, `BZMD01`, and
    /// `BZSN01` records directly inside `tx` WITHOUT touching disk!
    ///
    /// Returns the resulting [`SnapshotDigest`] (or `tx.staged_head_snapshot()` if already set).
    pub fn materialize_tx_snapshot<A: Allocator>(
        &mut self,
        tx: &mut CodeDbTx<'id>,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<SnapshotDigest, CodeDbError> {
        if let Some(head) = tx.next_head {
            return Ok(head);
        }
        if tx.staged_items.is_empty() && tx.staged_assets.is_empty() {
            return Ok(tx.base_snapshot);
        }

        let base_snap = tx.base_snapshot;
        let base_bytes = if !base_snap.is_empty() {
            Some(LinearGuard::new(
                self.read_record_with_tx(Some(tx), RecordKind::Snapshot, base_snap.as_bytes(), alloc)?,
                move |v: UnmanagedVec<'id, u8>| v.free(alloc),
            ))
        } else {
            None
        };
        let base_view = match &base_bytes {
            Some(b) => Some(VerifiedSnapshot::open(b.as_slice())?),
            None => None,
        };

        let erased = Erased::new(alloc.alloc());
        let alloc_cap = erased.handle();

        // Collect all unique module paths touched or inherited from base snapshot.
        let mut mod_paths = LinearGuard::new(
            CompactVec::new(),
            move |v: CompactVec<CompactString>| v.drop_with_alloc_elems(alloc_cap),
        );
        if let Some(bv) = base_view {
            for m in bv.modules() {
                with alloc = alloc_cap { push_unique_string(&mut mod_paths, m.rel_path) }?;
            }
        }
        for op in tx.staged_items.as_slice() {
            let p = match op {
                StagedItemOp::Put { module_path, .. } | StagedItemOp::Remove { module_path, .. } => {
                    module_path.as_str()
                }
            };
            with alloc = alloc_cap { push_unique_string(&mut mod_paths, p) }?;
        }

        // Rebuild each module whose items changed; reuse unchanged modules verbatim!
        let mut mod_slices = LinearGuard::new(
            CompactVec::new(),
            move |v: CompactVec<SnapshotModuleRow<'_>>| v.drop_with(alloc_cap),
        );

        for path in mod_paths.as_slice() {
            let rel_path = path.as_str();
            let touched = tx.staged_items.as_slice().iter().any(|op| match op {
                StagedItemOp::Put { module_path, .. }
                | StagedItemOp::Remove { module_path, .. } => module_path.as_str() == rel_path,
            });
            let base_mod_row = base_view.and_then(|bv| bv.module_at_path(rel_path));

            if !touched {
                if let Some(bm) = base_mod_row {
                    with alloc = alloc_cap { mod_slices.try_push(bm) }
                        .map_err(|_| CodeDbError::AllocFailure)?;
                }
                continue;
            }

            // Load existing module metadata & tree entries if present.
            let mut entries = LinearGuard::new(
                CompactVec::new(),
                move |v: CompactVec<TreeEntry>| v.drop_with(alloc_cap),
            );
            let mut ordered_keys = LinearGuard::new(
                CompactVec::new(),
                move |v: CompactVec<ItemKey>| v.drop_with(alloc_cap),
            );
            let mut edition = 3u8; // 2024 default
            let mut inner_attrs = LinearGuard::new(
                CompactString::new(),
                move |s: CompactString| s.drop_with(alloc_cap),
            );
            let mut prelude = LinearGuard::new(
                CompactString::new(),
                move |s: CompactString| s.drop_with(alloc_cap),
            );

            if let Some(bm) = base_mod_row {
                let md_bytes = LinearGuard::new(
                    self.read_record_with_tx(
                        Some(tx),
                        RecordKind::Module,
                        bm.module_digest.as_bytes(),
                        alloc,
                    )?,
                    move |v: UnmanagedVec<'id, u8>| v.free(alloc),
                );
                let mv = VerifiedModuleRecord::open(md_bytes.as_slice())?;
                edition = mv.edition();
                with alloc = alloc_cap { inner_attrs.try_push_str(mv.inner_attrs()) }
                    .map_err(|_| CodeDbError::AllocFailure)?;
                with alloc = alloc_cap { prelude.try_push_str(mv.ordered_prelude()) }
                    .map_err(|_| CodeDbError::AllocFailure)?;
                for i in 0..mv.ordered_item_count() {
                    if let Some(k) = mv.ordered_item(i) {
                        with alloc = alloc_cap { ordered_keys.try_push(k) }
                            .map_err(|_| CodeDbError::AllocFailure)?;
                    }
                }
                let tr_bytes = LinearGuard::new(
                    self.read_record_with_tx(
                        Some(tx),
                        RecordKind::ModuleTree,
                        bm.tree_digest.as_bytes(),
                        alloc,
                    )?,
                    move |v: UnmanagedVec<'id, u8>| v.free(alloc),
                );
                let tv = VerifiedModuleTree::open(tr_bytes.as_slice())?;
                for e in tv.iter() {
                    with alloc = alloc_cap { entries.try_push(e) }
                        .map_err(|_| CodeDbError::AllocFailure)?;
                }
            }

            // Apply staged item puts and removals for this module.
            for op in tx.staged_items.as_slice() {
                match op {
                    StagedItemOp::Put { module_path, key, node_digest }
                        if module_path.as_str() == rel_path =>
                    {
                        let nbytes = LinearGuard::new(
                            self.read_record_with_tx(
                                Some(tx),
                                RecordKind::ItemNode,
                                node_digest.as_bytes(),
                                alloc,
                            )?,
                            move |v: UnmanagedVec<'id, u8>| v.free(alloc),
                        );
                        let nv = VerifiedItemNode::open(nbytes.as_slice())?;
                        let entry = TreeEntry::from_verified_node(*key, &nv);
                        if let Some(slot) = entries.as_mut_slice().iter_mut().find(|e| e.key == *key) {
                            *slot = entry;
                        } else {
                            with alloc = alloc_cap { entries.try_push(entry) }
                                .map_err(|_| CodeDbError::AllocFailure)?;
                            if !ordered_keys.as_slice().contains(key) {
                                with alloc = alloc_cap { ordered_keys.try_push(*key) }
                                    .map_err(|_| CodeDbError::AllocFailure)?;
                            }
                        }
                    }
                    StagedItemOp::Remove { module_path, key }
                        if module_path.as_str() == rel_path =>
                    {
                        if let Some(pos) = entries.as_slice().iter().position(|e| e.key == *key) {
                            let _ = entries.remove_swap(pos);
                        }
                        if let Some(pos) = ordered_keys.as_slice().iter().position(|k| k == key) {
                            // Preserve relative order of remaining items.
                            let mut idx = pos;
                            while idx + 1 < ordered_keys.len() {
                                ordered_keys[idx] = ordered_keys[idx + 1];
                                idx += 1;
                            }
                            let _ = ordered_keys.pop();
                        }
                    }
                    _ => {}
                }
            }

            let tree_bytes = LinearGuard::new(
                ModuleTreeRecord::encode_in(entries.as_slice(), alloc)?,
                move |v: UnmanagedVec<'id, u8>| v.free(alloc),
            );
            let tree_view = VerifiedModuleTree::open(tree_bytes.as_slice())?;
            let tree_digest = tree_view.root_digest();
            tx.put_raw_record(RecordKind::ModuleTree, tree_digest.0, tree_bytes.as_slice(), alloc)?;

            let (mod_digest, mod_bytes) = encode_module_record(
                &ModuleRecordInput {
                    edition,
                    rel_path,
                    inner_attrs: inner_attrs.as_str(),
                    ordered_prelude: prelude.as_str(),
                    tree_digest,
                    ordered_items: ordered_keys.as_slice(),
                },
                alloc,
            )?;
            let mod_bytes = LinearGuard::new(mod_bytes, move |v| v.free(alloc));
            tx.put_raw_record(RecordKind::Module, mod_digest.0, mod_bytes.as_slice(), alloc)?;

            with alloc = alloc_cap {
                mod_slices.try_push(SnapshotModuleRow {
                    rel_path,
                    module_digest: mod_digest,
                    tree_digest,
                })
            }
            .map_err(|_| CodeDbError::AllocFailure)?;
        }

        // Merge asset rows by borrowing paths from the base snapshot and staged overlay.
        let mut asset_slices = LinearGuard::new(
            CompactVec::new(),
            move |v: CompactVec<SnapshotAssetRow<'_>>| v.drop_with(alloc_cap),
        );
        with alloc = alloc_cap {
            if let Some(bv) = base_view {
                for asset in bv.assets() {
                    asset_slices.try_push(asset).map_err(|_| CodeDbError::AllocFailure)?;
                }
            }
            for asset in tx.staged_assets.as_slice() {
                let row = SnapshotAssetRow {
                    rel_path: asset.rel_path.as_str(),
                    content_id: asset.content_id,
                    byte_len: asset.byte_len,
                };
                if let Some(existing) = asset_slices
                    .as_mut_slice()
                    .iter_mut()
                    .find(|existing| existing.rel_path == row.rel_path)
                {
                    *existing = row;
                } else {
                    asset_slices.try_push(row).map_err(|_| CodeDbError::AllocFailure)?;
                }
            }
        }

        let mut crate_slices = LinearGuard::new(
            CompactVec::new(),
            move |v: CompactVec<SnapshotCrateRow<'_>>| v.drop_with(alloc_cap),
        );
        if let Some(bv) = base_view {
            for c in bv.crates() {
                with alloc = alloc_cap { crate_slices.try_push(c) }
                    .map_err(|_| CodeDbError::AllocFailure)?;
            }
        }
        let mut origin_slices = LinearGuard::new(
            CompactVec::new(),
            move |v: CompactVec<SnapshotOriginRow<'_>>| v.drop_with(alloc_cap),
        );
        if let Some(bv) = base_view {
            for o in bv.origin_map() {
                let touched_mod = tx.staged_items.as_slice().iter().any(|op| match op {
                    StagedItemOp::Put { module_path, .. }
                    | StagedItemOp::Remove { module_path, .. } => {
                        module_path.as_str() == o.rel_path
                    }
                });
                let touched_asset = tx
                    .staged_assets
                    .as_slice()
                    .iter()
                    .any(|a| a.rel_path.as_str() == o.rel_path);
                if !touched_mod && !touched_asset {
                    with alloc = alloc_cap { origin_slices.try_push(o) }
                        .map_err(|_| CodeDbError::AllocFailure)?;
                }
            }
        }

        let parents_arr = [base_snap];
        let parents: &[SnapshotDigest] = if base_snap.is_empty() { &[] } else { &parents_arr };
        let ts = if tx.timestamp_ns != 0 { tx.timestamp_ns } else { self.config.default_timestamp_ns };
        let manifest_digest = base_view.map_or(ContentId([0u8; 32]), |bv| bv.manifest_digest());

        let (snap_digest, snap_bytes) = encode_snapshot_record(
            &SnapshotInput {
                parents,
                timestamp_ns: ts,
                manifest_digest,
                attestation_digest: None,
                crates: crate_slices.as_slice(),
                modules: mod_slices.as_slice(),
                assets: asset_slices.as_slice(),
                origin_map: origin_slices.as_slice(),
            },
            alloc,
        )?;
        drop(asset_slices);
        let snap_bytes = LinearGuard::new(snap_bytes, move |v| v.free(alloc));
        tx.put_raw_record(RecordKind::Snapshot, snap_digest.0, snap_bytes.as_slice(), alloc)?;
        tx.next_head = Some(snap_digest);
        Ok(snap_digest)
    }

    /// Atomically commits `tx` to disk via WAL + slab + ONE [`AlternatingSuperblock::commit_flip`],
    /// consuming `tx` and returning the committed head [`SnapshotDigest`].
    ///
    /// On error (including simulated mid-commit power cuts), the in-memory state of `self` is
    /// left unchanged and `tx` is cleanly freed with zero leaks.
    pub fn commit_tx<A: Allocator>(
        &mut self,
        #[blaze::consumes] tx: CodeDbTx<'id>,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<SnapshotDigest, CodeDbError> {
        let mut tx_guard = LinearGuard::new(tx, move |t: CodeDbTx<'id>| t.abort(alloc));
        if tx_guard.is_empty() {
            return Ok(self.payload.head_snapshot);
        }

        // Materialize item/asset operations into a BZSN01 snapshot if not already set.
        if tx_guard.next_head.is_none()
            && (!tx_guard.staged_items.is_empty() || !tx_guard.staged_assets.is_empty())
        {
            let _ = self.materialize_tx_snapshot(&mut tx_guard, alloc)?;
        }

        let new_head = tx_guard.next_head.unwrap_or(self.payload.head_snapshot);

        let erased = Erased::new(alloc.alloc());
        let alloc_cap = erased.handle();

        // Append every new content-addressed record to the append-only slab.
        let mut new_rows = LinearGuard::new(
            with alloc = alloc_cap { CompactVec::try_with_capacity(tx_guard.staged_records.len()) }
                .map_err(|_| CodeDbError::AllocFailure)?,
            move |v: CompactVec<IndexRow>| v.drop_with(alloc_cap),
        );
        for rec in tx_guard.staged_records.as_slice() {
            if self.has_record(rec.kind, &rec.digest) {
                continue;
            }
            let byte_len =
                u32::try_from(rec.bytes.len()).map_err(|_| CodeDbError::LengthOverflow)?;
            let slab_off = self.slab.append(&mut self.io, rec.bytes.as_slice())?;
            with alloc = alloc_cap {
                new_rows.try_push(IndexRow {
                    digest: rec.digest,
                    kind: rec.kind,
                    byte_len,
                    slab_offset: slab_off.0,
                })
            }
            .map_err(|_| CodeDbError::AllocFailure)?;
        }

        // Estimate WAL frame size and auto-compact BEFORE encoding the commit frame so `commit_gen`
        // is computed once.
        let est_refs_bytes: usize = tx_guard
            .staged_refs
            .as_slice()
            .iter()
            .map(|r| 40 + r.name.len())
            .sum();
        let est_frame_len = 24usize
            .saturating_add(new_rows.len().saturating_mul(48))
            .saturating_add(est_refs_bytes);
        let needed_wal = (bstd::block::WAL_RECORD_HEADER_LEN as u64)
            .saturating_add(est_frame_len.next_multiple_of(8) as u64);
        if self.wal.free_bytes() < needed_wal {
            self.compact(alloc)?;
        }

        let commit_gen = self
            .superblock
            .generation()
            .checked_add(1)
            .ok_or(CodeDbError::LengthOverflow)?;

        let wal_frame = LinearGuard::new(
            with alloc = alloc_cap {
                encode_wal_tx_frame(
                    commit_gen,
                    new_rows.as_slice(),
                    tx_guard.staged_refs.as_slice(),
                )
            }?,
            move |v: CompactVec<u8>| v.drop_with(alloc_cap),
        );

        // Write WAL frame and flush dirty slab tail page BEFORE flipping the superblock.
        let _seq = self.wal.append(&mut self.io, wal_frame.as_slice())?;
        if !self.plant.has(CodeDbPlant::SkipPreFlipFlush) {
            self.slab.flush_tail(&mut self.io)?;
        }

        let next_payload = SuperblockPayload {
            generation: commit_gen,
            wal_watermark: self.wal.watermark(),
            slab_cursor: self.slab.cursor(),
            index_offset: self.payload.index_offset,
            index_len: self.payload.index_len,
            refs_offset: self.payload.refs_offset,
            refs_len: self.payload.refs_len,
            head_snapshot: new_head,
        };

        let _gen = self.superblock.commit_flip(&mut self.io, 0, &next_payload.to_bytes())?;

        // Only after durable superblock flip: commit to in-memory index & refs!
        self.payload = next_payload;
        if !new_rows.is_empty() {
            with alloc = alloc_cap { self.index.try_extend_from_slice(new_rows.as_slice()) }
                .map_err(|_| CodeDbError::AllocFailure)?;
            sort_and_dedup_index(&mut self.index);
        }
        for r in tx_guard.staged_refs.as_slice() {
            upsert_ref_vec(&mut self.refs, r.name.as_str(), r.target, alloc)?;
        }

        Ok(new_head)
    }

    /// Compacts the ring WAL by persisting a fresh `BZIX01` content index and `BZRF01` ref table
    /// to the slab, advancing the WAL watermark, and flipping the alternating superblock.
    ///
    /// **Crash safety:** If power cuts before the superblock flip, the old superblock still points
    /// to the old index/refs + uncompacted WAL watermark, recovering 100% of committed state.
    pub fn compact<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<u64, CodeDbError> {
        let index_bytes = LinearGuard::new(
            encode_index_record(self.index.as_slice(), alloc)?,
            move |v: UnmanagedVec<'id, u8>| v.free(alloc),
        );
        let index_off = self.slab.append(&mut self.io, index_bytes.as_slice())?;
        let index_len =
            u32::try_from(index_bytes.len()).map_err(|_| CodeDbError::LengthOverflow)?;

        let erased = Erased::new(alloc.alloc());
        let alloc_cap = erased.handle();
        let mut ref_rows = LinearGuard::new(
            with alloc = alloc_cap { CompactVec::try_with_capacity(self.refs.len()) }
                .map_err(|_| CodeDbError::AllocFailure)?,
            move |v: CompactVec<RefRow<'_>>| v.drop_with(alloc_cap),
        );
        with alloc = alloc_cap {
            for r in self.refs.as_slice() {
                ref_rows
                    .try_push(RefRow { name: r.name.as_str(), target: r.target })
                    .map_err(|_| CodeDbError::AllocFailure)?;
            }
        }
        let refs_bytes = LinearGuard::new(
            encode_refs_record(ref_rows.as_slice(), alloc)?,
            move |v: UnmanagedVec<'id, u8>| v.free(alloc),
        );
        let refs_off = self.slab.append(&mut self.io, refs_bytes.as_slice())?;
        let refs_len = u32::try_from(refs_bytes.len()).map_err(|_| CodeDbError::LengthOverflow)?;

        if !self.plant.has(CodeDbPlant::SkipPreFlipFlush) {
            self.slab.flush_tail(&mut self.io)?;
        }

        let wm = self.wal.watermark();
        let next_watermark = WalWatermark {
            head_seq: self.wal.next_seq(),
            head_offset: wm.head_offset.saturating_add(wm.valid_bytes),
            valid_bytes: 0,
        };

        let next_gen = self
            .superblock
            .generation()
            .checked_add(1)
            .ok_or(CodeDbError::LengthOverflow)?;
        let next_payload = SuperblockPayload {
            generation: next_gen,
            wal_watermark: next_watermark,
            slab_cursor: self.slab.cursor(),
            index_offset: index_off.0,
            index_len,
            refs_offset: refs_off.0,
            refs_len,
            head_snapshot: self.payload.head_snapshot,
        };

        let committed_gen =
            self.superblock.commit_flip(&mut self.io, 0, &next_payload.to_bytes())?;
        self.wal.commit_compaction(next_watermark)?;
        self.payload = next_payload;
        Ok(committed_gen)
    }

    /// O(1) snapshot switch / undo: flips `head_snapshot` to `target` in ONE superblock commit.
    pub fn switch_head<A: Allocator>(
        &mut self,
        target: SnapshotDigest,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<u64, CodeDbError> {
        if !target.is_empty() && !self.has_record(RecordKind::Snapshot, target.as_bytes()) {
            return Err(CodeDbError::MissingRecord {
                kind: RecordKind::Snapshot,
                digest: target.0,
            });
        }
        let mut tx = self.begin_tx();
        tx.set_head_snapshot(target);
        let _ = self.commit_tx(tx, alloc)?;
        Ok(self.payload.generation)
    }

    /// O(1) branch switch: resolves `branch` and flips `head_snapshot` to it.
    pub fn switch_branch<A: Allocator>(
        &mut self,
        branch: &str,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<SnapshotDigest, CodeDbError> {
        let target = self.get_ref(branch).ok_or(CodeDbError::MissingRef)?;
        let _ = self.switch_head(target, alloc)?;
        Ok(target)
    }

    /// Atomically updates branch/ref `name` to point at `target`.
    pub fn set_branch<A: Allocator>(
        &mut self,
        name: &str,
        target: SnapshotDigest,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<u64, CodeDbError> {
        if !target.is_empty() && !self.has_record(RecordKind::Snapshot, target.as_bytes()) {
            return Err(CodeDbError::MissingRecord {
                kind: RecordKind::Snapshot,
                digest: target.0,
            });
        }
        let mut tx = LinearGuard::new(self.begin_tx(), move |t| t.abort(alloc));
        tx.set_ref(name, target, alloc)?;
        let _ = self.commit_tx(LinearGuard::dismiss(tx), alloc)?;
        Ok(self.payload.generation)
    }

    /// Tears down all owned index/ref buffers in `alloc` and returns the backing [`BlockIoExt`].
    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) -> B {
        let CodeDb {
            io,
            superblock: _,
            wal: _,
            slab: _,
            payload: _,
            index,
            refs,
            config: _,
            plant: _,
        } = self;
        let _g_refs = LinearGuard::new(refs, move |v| v.drop_with_each(alloc.alloc(), alloc));
        let erased = Erased::new(alloc.alloc());
        let alloc_cap = erased.handle();
        index.drop_with(alloc_cap);
        io
    }
}

impl<'a, 'id, B: BlockIoExt, P: Planted<CodeDbPlant>, A: Allocator>
    DropWith<&'a BrandedAlloc<'id, A>> for CodeDb<'id, B, P>
{
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        let _io = self.free(cx);
    }
}

// ---------------------------------------------------------------------------
// Internal helpers
// ---------------------------------------------------------------------------

fn push_unique_string(list: &mut CompactVec<CompactString>, s: &str) -> Result<(), CodeDbError>
using alloc: Alloc<'_> {
    if list.as_slice().iter().any(|existing| existing.as_str() == s) {
        return Ok(());
    }
    let owned = CompactString::try_from_str(s).map_err(|_| CodeDbError::AllocFailure)?;
    if let Err(r) = list.try_push(owned) {
        r.value.drop_with(alloc);
        return Err(CodeDbError::AllocFailure);
    }
    Ok(())
}

fn read_slab_bytes<'id, B: BlockIoExt, A: Allocator>(
    slab: &AppendSlab,
    io: &mut B,
    offset: SlabOffset,
    len: usize,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<UnmanagedVec<'id, u8>, CodeDbError> {
    let mut out = LinearGuard::new(
        alloc_vec(alloc, len)?,
        move |v: UnmanagedVec<'id, u8>| v.free(alloc),
    );
    if let Some(mapped) = slab.read_mapped(io, offset, len) {
        out.try_extend_from_slice(alloc, mapped).map_err(|_| CodeDbError::AllocFailure)?;
        return Ok(LinearGuard::dismiss(out));
    }
    out.try_resize(alloc, len, 0).map_err(|_| CodeDbError::AllocFailure)?;
    slab.read_into(io, offset, out.as_mut_slice())?;
    Ok(LinearGuard::dismiss(out))
}

fn with_slab_bytes<B: BlockIoExt, R>(
    slab: &AppendSlab,
    io: &mut B,
    offset: SlabOffset,
    len: usize,
    read: impl FnOnce(&[u8]) -> Result<R, CodeDbError>,
) -> Result<R, CodeDbError>
using alloc: Alloc<'_> {
    if let Some(mapped) = slab.read_mapped(io, offset, len) {
        return read(mapped);
    }

    let mut scratch = LinearGuard::new(
        CompactVec::try_from_elem(0u8, len).map_err(|_| CodeDbError::AllocFailure)?,
        move |v: CompactVec<u8>| v.drop_with(alloc),
    );
    slab.read_into(io, offset, scratch.as_mut_slice())?;
    read(scratch.as_slice())
}

fn find_index_row(rows: &[IndexRow], kind: RecordKind, digest: &[u8; 32]) -> Option<IndexRow> {
    let idx = rows
        .binary_search_by(|r| r.digest.cmp(digest).then(r.kind.cmp(&kind)))
        .ok()?;
    rows.get(idx).copied()
}

fn upsert_ref_vec<'id, A: Allocator>(
    refs: &mut CompactVec<StoredRef<'id>>,
    name: &str,
    target: SnapshotDigest,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<(), CodeDbError> {
    validate_ref_name(name)?;
    let position = match refs.as_slice().binary_search_by(|row| row.name.as_str().cmp(name)) {
        Ok(position) => {
            refs[position].target = target;
            return Ok(());
        }
        Err(position) => position,
    };
    let owned = UnmanagedString::try_from_str_in(alloc, name)
        .map_err(|_| CodeDbError::AllocFailure)?;
    let entry = StoredRef { name: owned, target };
    let erased = Erased::new(alloc.alloc());
    let alloc_cap = erased.handle();
    let inserted = with alloc = alloc_cap { refs.try_insert_shift(position, entry) };
    if let Err(refused) = inserted {
        refused.value.free(alloc);
        return Err(CodeDbError::AllocFailure);
    }
    Ok(())
}

/// Encodes a `BZTX` WAL commit frame (`commit_gen`, new `IndexRow`s, and ref updates).
fn encode_wal_tx_frame(
    commit_gen: u64,
    rows: &[IndexRow],
    refs: &[StoredRef<'_>],
) -> Result<CompactVec<u8>, CodeDbError>
using alloc: Alloc<'_> {
    let row_count = u32::try_from(rows.len()).map_err(|_| CodeDbError::LengthOverflow)?;
    let ref_count = u32::try_from(refs.len()).map_err(|_| CodeDbError::LengthOverflow)?;

    let mut out = LinearGuard::new(
        CompactVec::try_with_capacity(24 + rows.len() * 48 + refs.len() * 48)
            .map_err(|_| CodeDbError::AllocFailure)?,
        move |v: CompactVec<u8>| v.drop_with(alloc),
    );
    push_cap_bytes(&mut out, &WAL_TX_MAGIC)?; // 0..4
    push_cap_bytes(&mut out, &0u32.to_le_bytes())?; // 4..8 reserved
    push_cap_bytes(&mut out, &commit_gen.to_le_bytes())?; // 8..16
    push_cap_bytes(&mut out, &row_count.to_le_bytes())?; // 16..20
    push_cap_bytes(&mut out, &ref_count.to_le_bytes())?; // 20..24
    for r in rows {
        push_cap_bytes(&mut out, &r.digest)?;
        push_cap_bytes(&mut out, &[r.kind.as_u8(), 0, 0, 0])?;
        push_cap_bytes(&mut out, &r.byte_len.to_le_bytes())?;
        push_cap_bytes(&mut out, &r.slab_offset.to_le_bytes())?;
    }
    for r in refs {
        let name_len = u32::try_from(r.name.len()).map_err(|_| CodeDbError::LengthOverflow)?;
        push_cap_bytes(&mut out, &name_len.to_le_bytes())?;
        push_cap_bytes(&mut out, &0u32.to_le_bytes())?;
        push_cap_bytes(&mut out, r.target.as_bytes())?;
        push_cap_bytes(&mut out, r.name.as_bytes())?;
    }
    Ok(LinearGuard::dismiss(out))
}

/// Applies one replayed `BZTX` WAL commit frame if `commit_gen <= committed_gen`.
fn apply_wal_tx_frame<'id, A: Allocator>(
    bytes: &[u8],
    committed_gen: u64,
    index: &mut CompactVec<IndexRow>,
    refs: &mut CompactVec<StoredRef<'id>>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<(), CodeDbError> {
    if bytes.len() < 24 || bytes.get(0..4) != Some(&WAL_TX_MAGIC) {
        return Err(CodeDbError::BadMagic);
    }
    let commit_gen = read_u64_le(bytes, 8)?;
    if commit_gen > committed_gen {
        // Uncommitted WAL frame from an interrupted transaction before superblock flip: ignore!
        return Ok(());
    }
    let row_count =
        usize::try_from(read_u32_le(bytes, 16)?).map_err(|_| CodeDbError::LengthOverflow)?;
    let ref_count =
        usize::try_from(read_u32_le(bytes, 20)?).map_err(|_| CodeDbError::LengthOverflow)?;

    let erased = Erased::new(alloc.alloc());
    let alloc_cap = erased.handle();
    let mut cur = 24usize;
    for _ in 0..row_count {
        let digest = read_array_32(bytes, cur)?;
        let tag = *bytes.get(cur + 32).ok_or(CodeDbError::Truncated)?;
        let kind =
            RecordKind::from_u8(tag).ok_or(CodeDbError::InvalidTag { what: "RecordKind", tag })?;
        let byte_len = read_u32_le(bytes, cur + 36)?;
        let slab_offset = read_u64_le(bytes, cur + 40)?;
        with alloc = alloc_cap {
            index.try_push(IndexRow { digest, kind, byte_len, slab_offset })
        }
        .map_err(|_| CodeDbError::AllocFailure)?;
        cur = cur.checked_add(48).ok_or(CodeDbError::LengthOverflow)?;
    }
    for _ in 0..ref_count {
        let name_len =
            usize::try_from(read_u32_le(bytes, cur)?).map_err(|_| CodeDbError::LengthOverflow)?;
        let target = SnapshotDigest(read_array_32(bytes, cur + 8)?);
        let start = cur.checked_add(40).ok_or(CodeDbError::LengthOverflow)?;
        let end = start.checked_add(name_len).ok_or(CodeDbError::LengthOverflow)?;
        let name = core::str::from_utf8(bytes.get(start..end).ok_or(CodeDbError::Truncated)?)
            .map_err(|_| CodeDbError::InvalidUtf8)?;
        upsert_ref_vec(refs, name, target, alloc)?;
        cur = end;
    }
    Ok(())
}

/// Decodes a verified `BZBL01` raw asset blob directly from the database (checking `tx` first).
pub fn read_asset_bytes<'id, B: BlockIoExt, P: Planted<CodeDbPlant>, A: Allocator>(
    db: &mut CodeDb<'id, B, P>,
    tx: Option<&CodeDbTx<'id>>,
    content_id: ContentId,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<UnmanagedVec<'id, u8>, CodeDbError> {
    with_asset_payload(db, tx, content_id, alloc, |payload| {
        UnmanagedVec::try_from_slice_in(alloc, payload).map_err(|_| CodeDbError::AllocFailure)
    })
}

/// Reads and verifies the blob before lending its payload to the caller.
pub(crate) fn with_asset_payload<'id, B: BlockIoExt, P: Planted<CodeDbPlant>, A: Allocator, R>(
    db: &mut CodeDb<'id, B, P>,
    tx: Option<&CodeDbTx<'id>>,
    content_id: ContentId,
    alloc: &BrandedAlloc<'id, A>,
    read: impl FnOnce(&[u8]) -> Result<R, CodeDbError>,
) -> Result<R, CodeDbError> {
    if let Some(tx) = tx
        && let Some(bytes) = tx.get_staged_record(RecordKind::Blob, &content_id.0)
    {
        return read(VerifiedBlobRecord::open(bytes)?.payload());
    }
    let kind = RecordKind::Blob;
    let Some(row) = find_index_row(db.index.as_slice(), kind, &content_id.0) else {
        return Err(CodeDbError::MissingRecord { kind, digest: content_id.0 });
    };
    let erased = Erased::new(alloc.alloc());
    let alloc_cap = erased.handle();
    with alloc = alloc_cap {
        with_slab_bytes(
            &db.slab,
            &mut db.io,
            SlabOffset(row.slab_offset),
            row.byte_len as usize,
            |bytes| read(VerifiedBlobRecord::open(bytes)?.payload()),
        )
    }
}
