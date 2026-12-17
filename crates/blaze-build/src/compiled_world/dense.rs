//! Session-local item ordinals index four independent columns. Only a changed shard
//! allocates slice slots. A mounted shard keeps just its directory and payload borrows.
//!
//! BZEX01 InlineStream / StoreBundle, zero entries and no trailing bytes. The
//! entire shard is the manifest contract, authenticated by its single root:
//! - BZDENS01, LE u32 shard ordinal, LE u32 item count n (1..=256).
//! - 4*n + 1 LE u32 byte offsets into the following payload, starting at zero
//!   and ending at its length. Equal adjacent offsets encode an empty slot.
//! - Concatenated phase bytes in ShardPhase order, then ascending local item
//!   order within each phase. The caller binds the root to a crate, so session
//!   crate numbering and the order of completion never enter the bytes.

use blaze_own::{Alloc, AllocFailure, DropWith, LinearGuard, replace_linear};
use blaze_own::cap::Vec;

use blaze_ids::ContentId;
use blaze_ids::extent::{
    ExtentManifestMode, MANIFEST_HEADER_LEN, ManifestHeader, ManifestRole, UnifiedExtentManifest,
};

use super::WorldFormatError::{ChecksumMismatch, Invalid, Manifest, Overflow};
use super::{SHARD_TARGET_ITEMS, ShardId, WorldResult, shards::shard_blocks};
use crate::guarded::scratch;
use crate::u32_to_usize;

#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct CrateIdx(pub u32);

#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct LocalItemIdx(pub u32);

#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct DenseShardId {
    pub krate: CrateIdx,
    pub shard: ShardId,
}

/// Discriminants are column ordinals in the BZDENS01 contract.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
#[repr(u8)]
pub enum ShardPhase {
    Heads = 0,
    Bodies = 1,
    Lower = 2,
    Code = 3,
}

impl ShardPhase {
    const fn column(self) -> usize {
        match self {
            Self::Heads => 0,
            Self::Bodies => 1,
            Self::Lower => 2,
            Self::Code => 3,
        }
    }
}

const PHASES: usize = ShardPhase::Code.column() + 1;
const TAG: [u8; 8] = *b"BZDENS01";
const HEADER: usize = TAG.len() + 8;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum InsertError {
    /// No mutation took place. Drain a queue entry and retry this same completion.
    Full,
    /// A previous flush failed. Consume the flusher with finish_and_sync for the error.
    Failed,
    /// The shard remains vacant, so the same completion can be retried.
    Allocation(AllocFailure),
    InvalidIndex,
    Occupied,
}

struct CrateRange {
    first: usize,
    items: usize,
}

struct Slot {
    id: DenseShardId,
    index: usize,
    count: usize,
    row: usize,
}

enum Storage<'a> {
    Vacant,
    Hot { slots: Vec<Option<&'a [u8]>>, remaining: usize },
    Mounted { offsets: &'a [u8], payload: &'a [u8] },
}

impl DropWith<Alloc<'_>> for Storage<'_> {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'_>) {
        match self {
            Storage::Hot { slots, .. } => slots.drop_with(alloc),
            Storage::Vacant | Storage::Mounted { .. } => {}
        }
    }
}

pub(super) struct DenseShardWorld<'a> {
    crates: Vec<CrateRange>,
    shards: Vec<Storage<'a>>,
    unfinished: usize,
}

impl<'a> DenseShardWorld<'a> {
    pub(super) fn new(counts: &[u32]) -> WorldResult<Self> using alloc: Alloc<'_> {
        if u32::try_from(counts.len()).is_err() {
            return Err(Overflow("dense crate count"));
        }
        if counts.len() > (usize::MAX >> 1) / core::mem::size_of::<CrateRange>() {
            return Err(Overflow("dense crate directory"));
        }
        let mut crates = scratch(Vec::try_with_capacity(counts.len())
            .map_err(super::WorldFormatError::Allocation)?, alloc);
        let mut total = 0usize;
        for &count in counts {
            let items = u32_to_usize(count);
            crates.push(CrateRange { first: total, items });
            total = total.checked_add(shard_blocks(items))
                .ok_or(Overflow("dense shard count"))?;
        }
        let mut shards = Vec::try_with_capacity(total).map_err(super::WorldFormatError::Allocation)?;
        for _ in 0..total {
            shards.push(Storage::Vacant);
        }
        Ok(Self { crates: LinearGuard::dismiss(crates), shards, unfinished: total })
    }

    pub(super) fn release(&mut self, alloc: Alloc<'_>) {
        replace_linear(&mut self.shards, Vec::new()).drop_with_alloc_elems(alloc);
        with alloc = alloc { self.crates.clear_and_free(); }
    }

    pub(super) fn unfinished(&self) -> usize {
        self.unfinished
    }

    /// Check the crate-local bound before indexing the flat directory, including
    /// when an empty crate shares its base with the next crate.
    fn locate(&self, id: DenseShardId) -> Option<(usize, usize)> {
        let range = self.crates.get(u32_to_usize(id.krate.0))?;
        let ordinal = u32_to_usize(id.shard.0);
        if ordinal >= shard_blocks(range.items) {
            return None;
        }
        let count = (range.items - ordinal * SHARD_TARGET_ITEMS).min(SHARD_TARGET_ITEMS);
        Some((range.first + ordinal, count))
    }

    fn slot(&self, krate: CrateIdx, item: LocalItemIdx, phase: ShardPhase) -> Option<Slot> {
        let item = u32_to_usize(item.0);
        let Ok(ordinal) = u32::try_from(item / SHARD_TARGET_ITEMS) else {
            return None;
        };
        let id = DenseShardId { krate, shard: ShardId(ordinal) };
        let (index, count) = self.locate(id)?;
        let local = item % SHARD_TARGET_ITEMS;
        if local >= count {
            return None;
        }
        Some(Slot { id, index, count, row: phase.column() * count + local })
    }

    pub(super) fn get(&self, krate: CrateIdx, item: LocalItemIdx, phase: ShardPhase) -> Option<&'a [u8]> {
        let Slot { index, row, .. } = self.slot(krate, item, phase)?;
        match self.shards.get(index)? {
            Storage::Vacant => None,
            Storage::Hot { slots, .. } => *slots.get(row)?,
            Storage::Mounted { offsets, payload } => {
                let start = offset(offsets, row)?;
                let end = offset(offsets, row + 1)?;
                (*payload).get(start..end)
            }
        }
    }

    pub(super) fn insert(
        &mut self,
        krate: CrateIdx,
        item: LocalItemIdx,
        phase: ShardPhase,
        bytes: &'a [u8],
        queue_full: bool,
    ) -> Result<Option<DenseShardId>, InsertError> using alloc: Alloc<'_> {
        let Slot { id, index, count, row } = self.slot(krate, item, phase).ok_or(InsertError::InvalidIndex)?;
        let Some(storage) = self.shards.get_mut_at(index) else {
            return Err(InsertError::InvalidIndex);
        };
        if matches!(storage, Storage::Vacant) {
            let remaining = PHASES * count;
            let slots = Vec::try_from_elem(None, remaining).map_err(InsertError::Allocation)?;
            replace_linear(storage, Storage::Hot { slots, remaining }).drop_with(alloc);
        }
        let Storage::Hot { slots, remaining } = storage else {
            return Err(InsertError::Occupied);
        };
        let slot = slots.get_mut(row).ok_or(InsertError::InvalidIndex)?;
        if slot.is_some() {
            return Err(InsertError::Occupied);
        }
        if *remaining == 1 && queue_full {
            return Err(InsertError::Full);
        }
        *slot = Some(bytes);
        *remaining -= 1;
        if *remaining != 0 {
            return Ok(None);
        }
        self.unfinished -= 1;
        Ok(Some(id))
    }

    /// Seal in slot order and reuse the manifest root as the shard identity.
    pub(super) fn encode(
        &self,
        id: DenseShardId,
        bytes: &mut Vec<u8>,
    ) -> WorldResult<ContentId> using alloc: Alloc<'_> {
        let (index, count) = self.locate(id).ok_or(Invalid("dense shard id"))?;
        let Some(Storage::Hot { slots, remaining: 0 }) = self.shards.get(index) else {
            return Err(Invalid("unsealed dense shard"));
        };
        let mut len = 0usize;
        for slot in slots.iter() {
            let bytes = slot.ok_or(Invalid("missing dense phase"))?;
            len = len.checked_add(bytes.len()).ok_or(Overflow("dense payload"))?;
        }
        let prefix = MANIFEST_HEADER_LEN + HEADER + (slots.len() + 1) * 4;
        let capacity = prefix.checked_add(len).ok_or(Overflow("dense frame"))?;
        if u32::try_from(len).is_err() || isize::try_from(capacity).is_err() {
            return Err(Overflow("dense frame"));
        }
        bytes.clear();
        bytes.try_reserve_exact(capacity).map_err(super::WorldFormatError::Allocation)?;
        bytes.resize(MANIFEST_HEADER_LEN, 0);
        bytes.extend_from_slice(&TAG);
        bytes.extend_from_slice(&id.shard.0.to_le_bytes());
        let count = u32::try_from(count).map_err(|_| Overflow("dense item count"))?;
        bytes.extend_from_slice(&count.to_le_bytes());
        bytes.resize(prefix, 0);
        for (i, slot) in slots.iter().enumerate() {
            bytes.extend_from_slice(slot.ok_or(Invalid("missing dense phase"))?);
            let end = u32::try_from(bytes.len() - prefix).map_err(|_| Overflow("dense payload"))?;
            let at = MANIFEST_HEADER_LEN + HEADER + (i + 1) * 4;
            bytes.get_mut(at..at + 4).ok_or(Invalid("dense offset"))?
                .copy_from_slice(&end.to_le_bytes());
        }
        let header = UnifiedExtentManifest::encode(
            ExtentManifestMode::InlineStream, ManifestRole::StoreBundle,
            bytes.get(MANIFEST_HEADER_LEN..).ok_or(Invalid("dense contract"))?, &[],
        ).map_err(Manifest)?;
        bytes.get_mut(..MANIFEST_HEADER_LEN).ok_or(Invalid("dense header"))?
            .copy_from_slice(&header);
        let root = ManifestHeader::parse(&header).map_err(Manifest)?.root;
        Ok(ContentId(root))
    }

    pub(super) fn mount(
        &mut self, id: DenseShardId, expected: ContentId, bytes: &'a [u8],
    ) -> WorldResult<()> using alloc: Alloc<'_> {
        let (index, count) = self.locate(id).ok_or(Invalid("dense shard id"))?;
        let Some(storage) = self.shards.get_mut_at(index) else {
            return Err(Invalid("dense shard id"));
        };
        if !matches!(storage, Storage::Vacant) {
            return Err(Invalid("occupied dense shard"));
        }
        let manifest = UnifiedExtentManifest::decode(bytes).map_err(Manifest)?;
        let header = manifest.header;
        if ContentId(header.root) != expected {
            return Err(ChecksumMismatch);
        }
        let contract = manifest.contract;
        let item_count = u32::try_from(count).map_err(|_| Overflow("dense item count"))?;
        if header.mode != ExtentManifestMode::InlineStream
            || header.role != ManifestRole::StoreBundle
            || header.count != 0
            || header.prefix_len != bytes.len()
            || !contract.starts_with(&TAG)
            || contract.get(8..12) != Some(id.shard.0.to_le_bytes().as_slice())
            || contract.get(12..HEADER) != Some(item_count.to_le_bytes().as_slice())
        {
            return Err(Invalid("dense shard contract"));
        }
        let slots = PHASES * count;
        let table_len = (slots + 1) * 4;
        let data = contract.get(HEADER..).ok_or(Invalid("dense shard contract"))?;
        if data.len() < table_len {
            return Err(Invalid("dense offset table"));
        }
        let (offsets, payload) = data.split_at(table_len);
        if offset(offsets, 0) != Some(0) || offset(offsets, slots) != Some(payload.len()) {
            return Err(Invalid("dense payload bounds"));
        }
        for i in 0..slots {
            if offset(offsets, i).ok_or(Invalid("dense offset"))?
                > offset(offsets, i + 1).ok_or(Invalid("dense offset"))?
            {
                return Err(Invalid("dense offset order"));
            }
        }
        replace_linear(storage, Storage::Mounted { offsets, payload }).drop_with(alloc);
        self.unfinished -= 1;
        Ok(())
    }
}

fn offset(offsets: &[u8], i: usize) -> Option<usize> {
    let (field, _) = super::split_field::<4>(offsets.get(i.checked_mul(4)?..)?)?;
    Some(u32_to_usize(u32::from_le_bytes(*field)))
}
