//! Immutable compiler tables, content-partitioned item shards and forward-wake scheduling.
//! Builders and readers share one wire layout. All indices are local to their owning image
//! or graph, while item keys survive changes to file and crate boundaries.
//!
//! Cold stages borrow columns through [`CompiledWorldBuilder::view`]. A [`ShardMountSet`]
//! resolves imports against sealed global images and upstream API images without patching them.
//! [`CrateShardSplit`] keeps private implementation bytes out of the upstream API digest.
//! At commit, [`ShardSet::enqueue_dirty`] lends only changed frames to the writer.
//! For dense crate-local phase outputs, [`InRamShardWorld`] borrows each completed
//! slot directly. [`AsyncShardFlusher`] serializes only sealed, changed shards.
//! [`ShardMountSet::mount_reloc_bytes`] verifies unsigned BZRW01 snapshots alongside BZEX01.
//! For signed snapshots, pass the result of [`VerifiedRelocWorld::mount_verified_signed`]
//! to [`ShardMountSet::mount_reloc`].

#![forbid(unsafe_code)]

mod dense;
mod flush;
pub mod reloc_image;
pub mod scheduler;
pub mod shards;
pub mod soa;

pub use dense::{CrateIdx, DenseShardId, InsertError, LocalItemIdx, ShardPhase};
pub use flush::{
    AsyncShardFlusher, FlushError, FlushSummary, InRamShardWorld, ShardFlushQueue, ShardPersistSink,
};
pub use reloc_image::{
    CodeIndexEntry, CompactImplRow, HEADER_SIZE, ItemIndexRow, PreverifiedRelocBytes, RelocCode,
    RelocCrate, RelocError, RelocItem, RelocSymbol, RelocWorldHeader, RelocWorldWriter,
    SectionRange, VerifiedRelocWorld,
};
pub use scheduler::{
    ChunkItem, DagBuilder, ItemChunk, KahnLptScheduler, PriorityMode, ScheduleMode, SchedulerError,
    WakeReport, split_top_level_chunks,
};
pub use shards::{
    ApiShardBuf, ApiShardView, CONTRACT_API_SHARD, CONTRACT_PRIV_SHARD, CrateApiSummary,
    CrateShardSplit, DependencyHeadRow, DependencyHeads, DependencyHeadsCandidate,
    DependencyHeadsError, GlobalShardKey, ItemShardBuf, ItemShardHeader, ItemShardView,
    LocalShardId, MountId, MountedItemRef, PrivShardBuf, PrivShardView, RawShard, RelocMountError,
    SHARD_TARGET_ITEMS, SealedShardBuf, SealedShardView, ShardDelta, ShardDeltaPlan, ShardError,
    ShardImportEntry, ShardImportTable, ShardItem, ShardManifest, ShardMountSet, ShardSet,
    ShardSetBuilder, ShardVisibility, ToolchainShard, VisibleShardItem, shard_count_for_items,
    shard_index_for_key, target_triple_hash,
};
pub use soa::{
    AdtRow, AirRow, CalleeRefRow, CheckedBodyRow, CompiledWorldBuf, CompiledWorldBuilder,
    CompiledWorldView, ConstRow, FnEmitView, HeadRow, NameRow, OpaqueRow, OutlineRow, TableView,
    wire,
};

#[cfg(test)]
mod tests;

use core::fmt;

use blaze_ids::ContentId;
use blaze_ids::extent::{
    EXTENT_ENTRY_LEN, ExtentEntry, ExtentKind, ExtentManifestMode, ExtentRef, MANIFEST_HEADER_LEN,
    ManifestError, ManifestRole, STORE_EXTENT_ALIGNMENT, UnifiedExtentManifest,
};
use blaze_typeck::ItemKey;

/// Maximal consecutive runs of rows with the same key.
struct KeyRuns<'a, T, F> {
    rows: &'a [T],
    key: F,
}

impl<'a, T, K: PartialEq, F: FnMut(&T) -> K> Iterator for KeyRuns<'a, T, F> {
    type Item = &'a [T];

    fn next(&mut self) -> Option<Self::Item> {
        let rows = self.rows;
        let first = (self.key)(rows.first()?);
        let mut end = 1;
        while matches!(rows.get(end), Some(row) if (self.key)(row) == first) {
            end += 1;
        }
        let (run, rest) = rows.split_at(end);
        self.rows = rest;
        Some(run)
    }
}

fn key_runs<'a, T, K: PartialEq, F: FnMut(&T) -> K>(
    rows: &'a [T],
    key: F,
) -> KeyRuns<'a, T, F> {
    KeyRuns { rows, key }
}

#[derive(Clone, Copy, Debug, Default, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct WorldItemId(pub u32);

#[derive(Clone, Copy, Debug, Default, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct WorldFnId(pub u32);

#[derive(Clone, Copy, Debug, Default, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct WorldAdtId(pub u32);

#[derive(Clone, Copy, Debug, Default, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct WorldOpaqueId(pub u32);

#[derive(Clone, Copy, Debug, Default, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct WorldConstId(pub u32);

#[derive(Clone, Copy, Debug, Default, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct ShardId(pub u32);

#[derive(Clone, Copy, Debug, Default, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct NodeId(pub u32);

/// The first 16 digest bytes, interpreted little-endian. The remaining bytes are discarded.
pub fn item_key_from_content_id(id: ContentId) -> ItemKey {
    ItemKey(id.fingerprint().0)
}

/// Zero-extend a portable key for transport. This cannot recover a truncated digest.
pub fn content_id_from_item_key(key: ItemKey) -> ContentId {
    let mut bytes = [0; 32];
    for (dst, src) in bytes.iter_mut().zip(key.0.to_le_bytes()) {
        *dst = src;
    }
    ContentId(bytes)
}

/// Seed and input order are part of both the shard assignment and the on-disk index.
fn key_hash(key: ItemKey) -> u32 {
    blaze_own::low_u32(blaze_own::xxh64(&key.0.to_le_bytes(), 0))
}

#[derive(Debug, Eq, PartialEq)]
pub enum EnqueueError<E> {
    InvalidShard(ShardId),
    Sink(E),
}

impl<A: core::alloc::Allocator + Copy> ShardSet<A> {
    /// Lend BZEX01 frames to a scoped asynchronous writer after applying the plan.
    /// Validate the entire list before submission. A sink error may leave a prefix queued.
    pub fn enqueue_dirty<'a, E>(
        &'a self,
        plan: &ShardDeltaPlan<A>,
        mut enqueue: impl FnMut(ShardId, &'a [u8]) -> Result<(), E>,
    ) -> Result<(), EnqueueError<E>> {
        let shards = self.shards();
        let mut next = 0;
        for &id in &plan.dirty_shards {
            let index = crate::u32_to_usize(id.0);
            if index < next || index >= shards.len() {
                return Err(EnqueueError::InvalidShard(id));
            }
            next = index + 1;
        }
        for &id in &plan.dirty_shards {
            let shard = shards.get(crate::u32_to_usize(id.0)).ok_or(EnqueueError::InvalidShard(id))?;
            enqueue(id, shard.as_bytes()).map_err(EnqueueError::Sink)?;
        }
        Ok(())
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum WorldFormatError {
    Allocation(blaze_own::AllocFailure),
    Manifest(ManifestError),
    Invalid(&'static str),
    Overflow(&'static str),
    DuplicateItem(ItemKey),
    ChecksumMismatch,
}

impl fmt::Display for WorldFormatError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Allocation(error) => error.fmt(f),
            Self::Manifest(error) => error.fmt(f),
            Self::Invalid(field) => write!(f, "invalid {field}"),
            Self::Overflow(field) => write!(f, "{field} overflow"),
            Self::DuplicateItem(key) => write!(f, "duplicate item key {key:?}"),
            Self::ChecksumMismatch => f.write_str("BZEX01 payload checksum mismatch"),
        }
    }
}

impl core::error::Error for WorldFormatError {}

type WorldResult<T> = core::result::Result<T, WorldFormatError>;

// Stable TryReserveError has no kind accessor. An exact reservation
// can fail only on layout overflow or allocator refusal.
fn reserve_failure<T>(count: usize, what: &'static str) -> WorldFormatError {
    match core::alloc::Layout::array::<T>(count) {
        Ok(layout) => WorldFormatError::Allocation(blaze_own::AllocFailure::Refused { what, layout }),
        Err(_) => WorldFormatError::Overflow(what),
    }
}

/// Borrow a fixed-width wire field and the unconsumed suffix.
fn split_field<const N: usize>(bytes: &[u8]) -> Option<(&[u8; N], &[u8])> {
    let Ok(field) = <&[u8; N]>::try_from(bytes.get(..N)?) else { return None };
    Some((field, bytes.get(N..)?))
}

/// Read a fixed field after bounding its enclosing header or row.
fn word(bytes: &[u8], off: usize) -> u32 {
    // Callers validate the containing record first. A missing field is an
    // out-of-range offset or count, never an implicit zero.
    match bytes.get(off..).and_then(|tail| split_field::<4>(tail)) {
        Some((field, _)) => u32::from_le_bytes(*field),
        None => u32::MAX,
    }
}

// One versioned eight-byte contract and one inline read-only extent. The manifest root
// authenticates the contract and descriptor. The extent ID covers every payload byte.
const ENTRY_OFF: usize = MANIFEST_HEADER_LEN + 8;
const FRAME_LEN: usize = ENTRY_OFF + EXTENT_ENTRY_LEN;

fn seal_frame(bytes: &mut [u8], tag: [u8; 8]) -> WorldResult<()> {
    let payload = bytes.get(FRAME_LEN..).ok_or(WorldFormatError::Invalid("frame length"))?;
    let entry = ExtentEntry {
        extent: ExtentRef::new(ExtentKind::ReadOnly, STORE_EXTENT_ALIGNMENT, payload),
        startup: true,
    }
    .encode();
    let header = UnifiedExtentManifest::encode(
        ExtentManifestMode::InlineStream,
        ManifestRole::StoreBundle,
        &tag,
        &entry,
    )
    .map_err(WorldFormatError::Manifest)?;
    let frame = bytes.get_mut(..FRAME_LEN).ok_or(WorldFormatError::Invalid("frame length"))?;
    let (header_out, rest) = frame.split_at_mut(MANIFEST_HEADER_LEN);
    let (tag_out, entry_out) = rest.split_at_mut(tag.len());
    header_out.copy_from_slice(&header);
    tag_out.copy_from_slice(&tag);
    entry_out.copy_from_slice(&entry);
    Ok(())
}

fn open_frame(bytes: &[u8], tag: [u8; 8]) -> WorldResult<&[u8]> {
    let manifest = UnifiedExtentManifest::decode(bytes).map_err(WorldFormatError::Manifest)?;
    let header = manifest.header;
    if header.mode != ExtentManifestMode::InlineStream
        || header.role != ManifestRole::StoreBundle
        || header.count != 1
        || manifest.contract != tag
    {
        return Err(WorldFormatError::Invalid("BZEX01 store bundle contract"));
    }
    let entry = manifest.entries().next().ok_or(WorldFormatError::Invalid("missing extent"))?;
    let payload = bytes.get(header.prefix_len..).ok_or(WorldFormatError::Invalid("frame length"))?;
    if !entry.startup
        || entry.extent.kind != ExtentKind::ReadOnly
        || entry.extent.alignment != STORE_EXTENT_ALIGNMENT
        || usize::try_from(entry.extent.len) != Ok(payload.len())
    {
        return Err(WorldFormatError::Invalid("BZEX01 read-only extent"));
    }
    let actual = ExtentRef::new(ExtentKind::ReadOnly, STORE_EXTENT_ALIGNMENT, payload);
    if actual.id != entry.extent.id {
        return Err(WorldFormatError::ChecksumMismatch);
    }
    Ok(payload)
}
