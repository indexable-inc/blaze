//! Each shard is one inline extent. Offsets are relative to the start of the
//! inner header. The manifest keeps its partition fixed across incremental edits.

use alloc::vec::Vec;
use core::alloc::Allocator;

use blaze_ids::{ContentId, Hasher};
use blaze_own::cap::Vec as CapVec;
use blaze_own::{Alloc, AllocFailure, DropWith, Erased, LinearGuard, replace_linear};
use blaze_typeck::ItemKey;

use crate::guarded::scratch;

use super::{
    FRAME_LEN, RelocError, ShardId, VerifiedRelocWorld, WorldFormatError, WorldItemId, key_hash,
    open_frame, seal_frame, split_field, word,
};

pub const SHARD_TARGET_ITEMS: usize = 256;
pub(super) const TAG: [u8; 8] = *b"BZSHRD01";
pub(super) const SEALED_TAG: [u8; 8] = *b"BZSEAL01";
pub const CONTRACT_API_SHARD: [u8; 8] = *b"BZAPI001";
pub const CONTRACT_PRIV_SHARD: [u8; 8] = *b"BZPRV001";
const IMPORT_STRIDE: usize = 56;
const MAGIC: [u8; 4] = *b"BZSH";
const VERSION: u32 = 1;
pub(super) const HEADER: usize = 64;
pub(super) const STRIDE: usize = 40;

pub(super) fn shard_blocks(items: usize) -> usize {
    items / SHARD_TARGET_ITEMS + usize::from(items % SHARD_TARGET_ITEMS != 0)
}

/// At least one shard, capped at the largest power of two representable in u32.
pub fn shard_count_for_items(total_items: usize) -> u32 {
    let needed = u32::try_from(shard_blocks(total_items)).unwrap_or(u32::MAX);
    needed.min(1 << 31).next_power_of_two()
}

/// Invalid counts yield an out-of-range ID, which cannot select a shard.
pub fn shard_index_for_key(key: ItemKey, shard_count: u32) -> ShardId {
    if !shard_count.is_power_of_two() {
        return ShardId(u32::MAX);
    }
    ShardId(key_hash(key) & (shard_count - 1))
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ShardError {
    Frame(WorldFormatError),
    Magic,
    Version(u32),
    InvalidPartition { index: u32, count: u32 },
    WrongShard(ItemKey),
    Overflow,
    HeaderBounds,
    PayloadBounds,
    UnsortedKeys,
    UnsortedImports,
    DuplicateImport,
    Checksum,
    DigestMismatch { expected: ContentId, actual: ContentId },
    ApiCountMismatch { expected: u32, actual: u32 },
    AliasedDigests,
    DuplicateItem(ItemKey),
    MissingItem(ItemKey),
    MissingUpsert(ItemKey),
    InvalidDelta,
    DuplicateShard(ContentId),
    MissingShard(ContentId),
    TooManyMounts,
}

impl core::fmt::Display for ShardError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "item shard {self:?}")
    }
}

impl core::error::Error for ShardError {}

fn allocation(error: AllocFailure) -> ShardError {
    ShardError::Frame(WorldFormatError::Allocation(error))
}

fn shard_scratch<'a, T>(
    capacity: usize,
    alloc: Alloc<'a>,
) -> Result<LinearGuard<CapVec<T>, impl FnOnce(CapVec<T>) + 'a>, ShardError> {
    let values = with alloc = alloc { CapVec::try_with_capacity(capacity) }.map_err(allocation)?;
    Ok(scratch(values, alloc))
}

/// Distinguish invalid BZRW01 bytes from a rejected directory insertion.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RelocMountError {
    Image(RelocError),
    Mount(ShardError),
}

impl core::fmt::Display for RelocMountError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::Image(error) => core::fmt::Display::fmt(error, f),
            Self::Mount(error) => core::fmt::Display::fmt(error, f),
        }
    }
}

impl core::error::Error for RelocMountError {}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ItemShardHeader {
    pub magic: [u8; 4],
    pub version: u32,
    pub shard_index: u32,
    pub shard_count: u32,
    pub item_count: u32,
    pub delta_table_off: u32,
    pub payload_off: u32,
    pub total_bytes: u32,
    pub content_hash: [u8; 32],
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ShardItem<'a> {
    pub key: ItemKey,
    pub content_hash: u128,
    pub payload: &'a [u8],
}

struct ItemDirectoryRow {
    key: ItemKey,
    content_hash: u128,
    offset: u32,
    len: u32,
}

pub(super) fn checksum(body: &[u8]) -> [u8; 32] {
    // Omit only the checksum field. Both callers validate the header length.
    Hasher::new("blaze item shard 1")
        .update(body.get(..32).unwrap_or(body))
        .update(body.get(HEADER..).unwrap_or_default())
        .finish()
        .0
}

fn decode_header(body: &[u8], tag: [u8; 8]) -> Result<ItemShardHeader, ShardError> {
    if body.len() < HEADER {
        return Err(ShardError::HeaderBounds);
    }
    if !body.starts_with(&MAGIC) {
        return Err(ShardError::Magic);
    }
    let version = word(body, 4);
    if version != VERSION {
        return Err(ShardError::Version(version));
    }
    let index = word(body, 8);
    let count = word(body, 12);
    if !count.is_power_of_two() || index >= count {
        return Err(ShardError::InvalidPartition { index, count });
    }
    let item_count = word(body, 16);
    let delta_table_off = word(body, 20);
    let payload_off = word(body, 24);
    let total_bytes = word(body, 28);
    // Only raw shards can span partitions. Sealed and API images can
    // carry imports between the header and the first item row.
    let table = usize::try_from(delta_table_off).map_err(|_| ShardError::Overflow)?;
    let import_bytes = table.checked_sub(HEADER).ok_or(ShardError::HeaderBounds)?;
    let rows = usize::try_from(item_count)
        .map_err(|_| ShardError::Overflow)?
        .checked_mul(STRIDE)
        .ok_or(ShardError::HeaderBounds)?;
    let payload = usize::try_from(payload_off).map_err(|_| ShardError::Overflow)?;
    if (tag != TAG && count != 1)
        || (tag != SEALED_TAG && tag != CONTRACT_API_SHARD && import_bytes != 0)
        || import_bytes % IMPORT_STRIDE != 0
        || table.checked_add(rows) != Some(payload)
        || payload_off > total_bytes
        || usize::try_from(total_bytes) != Ok(body.len())
    {
        return Err(ShardError::HeaderBounds);
    }
    Ok(ItemShardHeader {
        magic: MAGIC,
        version,
        shard_index: index,
        shard_count: count,
        item_count,
        delta_table_off,
        payload_off,
        total_bytes,
        content_hash: body
            .get(32..HEADER)
            .ok_or(ShardError::HeaderBounds)?
            .try_into()
            .map_err(|_| ShardError::HeaderBounds)?,
    })
}

#[derive(Clone, Copy, Debug)]
pub struct ItemShardView<'a> {
    bytes: &'a [u8],
    header: ItemShardHeader,
}

impl<'a> ItemShardView<'a> {
    pub fn from_bytes(bytes: &'a [u8]) -> Result<Self, ShardError> {
        Self::open(bytes, TAG)
    }

    fn open(bytes: &'a [u8], tag: [u8; 8]) -> Result<Self, ShardError> {
        let body = open_frame(bytes, tag).map_err(ShardError::Frame)?;
        let header = decode_header(body, tag)?;
        if checksum(body) != header.content_hash {
            return Err(ShardError::Checksum);
        }
        let view = Self { bytes, header };
        if tag == CONTRACT_API_SHARD {
            let imports = view.imports();
            let mut previous = None;
            for i in 0..imports.len() {
                let entry = imports.get(i).ok_or(ShardError::HeaderBounds)?;
                if let Some(prev) = previous {
                    if prev == entry {
                        return Err(ShardError::DuplicateImport);
                    }
                    if prev > entry {
                        return Err(ShardError::UnsortedImports);
                    }
                }
                previous = Some(entry);
            }
        }
        let mut cursor = header.payload_off;
        let mut previous = None;
        for i in 0..header.item_count {
            let row = view.row(i).ok_or(ShardError::HeaderBounds)?;
            let key = row.key;
            if let Some(prev) = previous {
                if prev >= key {
                    return Err(ShardError::UnsortedKeys);
                }
            }
            previous = Some(key);
            if header.shard_count > 1
                && shard_index_for_key(key, header.shard_count).0 != header.shard_index
            {
                return Err(ShardError::WrongShard(key));
            }
            if row.offset != cursor {
                return Err(ShardError::PayloadBounds);
            }
            cursor = cursor.checked_add(row.len).ok_or(ShardError::PayloadBounds)?;
        }
        if cursor != header.total_bytes {
            return Err(ShardError::PayloadBounds);
        }
        Ok(view)
    }

    pub fn as_bytes(&self) -> &'a [u8] {
        self.bytes
    }

    pub fn header(&self) -> ItemShardHeader {
        self.header
    }

    fn imports(&self) -> ShardImportTable<'a> {
        // decode_header has already bounded the table within this frame.
        let end = usize::try_from(self.header.delta_table_off).unwrap_or(usize::MAX);
        let bytes = self.bytes.get(FRAME_LEN..).and_then(|body| body.get(HEADER..end));
        ShardImportTable { bytes: bytes.unwrap_or_default() }
    }

    fn row(&self, i: u32) -> Option<ItemDirectoryRow> {
        if i >= self.header.item_count {
            return None;
        }
        let (Ok(table), Ok(index)) =
            (usize::try_from(self.header.delta_table_off), usize::try_from(i))
        else {
            return None;
        };
        let start = FRAME_LEN.checked_add(table)?.checked_add(index.checked_mul(STRIDE)?)?;
        let row = self.bytes.get(start..start.checked_add(STRIDE)?)?;
        let (key, rest) = split_field::<16>(row)?;
        let (hash, rest) = split_field::<16>(rest)?;
        Some(ItemDirectoryRow {
            key: ItemKey(u128::from_le_bytes(*key)),
            content_hash: u128::from_le_bytes(*hash),
            offset: word(rest, 0),
            len: word(rest, 4),
        })
    }

    pub fn item(&self, i: u32) -> Option<ShardItem<'a>> {
        self.item_at_offset(i).map(|(_, item)| item)
    }

    fn item_at_offset(&self, i: u32) -> Option<(usize, ShardItem<'a>)> {
        let row = self.row(i)?;
        let (Ok(offset), Ok(len)) = (usize::try_from(row.offset), usize::try_from(row.len)) else {
            return None;
        };
        let start = FRAME_LEN.checked_add(offset)?;
        let payload = self.bytes.get(start..start.checked_add(len)?)?;
        let item = ShardItem { key: row.key, content_hash: row.content_hash, payload };
        Some((start, item))
    }

    pub fn lookup_item(&self, key: ItemKey) -> Option<ShardItem<'a>> {
        self.item(self.local_id(key)?.0)
    }

    fn local_id(&self, key: ItemKey) -> Option<LocalShardId> {
        let mut lo = 0;
        let mut hi = self.header.item_count;
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            match self.row(mid)?.key.cmp(&key) {
                core::cmp::Ordering::Less => lo = mid + 1,
                core::cmp::Ordering::Greater => hi = mid,
                core::cmp::Ordering::Equal => return Some(LocalShardId(mid)),
            }
        }
        None
    }

    pub fn rewrite_item_in<A: Allocator + Copy>(
        &self,
        key: ItemKey,
        content_hash: u128,
        payload: &[u8],
        alloc: A,
    ) -> Result<ItemShardBuf<A>, ShardError> {
        let erased = Erased::new(alloc);
        let count = usize::try_from(self.header.item_count).map_err(|_| ShardError::Overflow)?;
        let mut items = shard_scratch(count, erased.handle())?;
        let mut found = false;
        for i in 0..self.header.item_count {
            let mut item = self.item(i).ok_or(ShardError::PayloadBounds)?;
            if item.key == key {
                found = true;
                item = ShardItem { key, content_hash, payload };
            }
            with alloc = erased.handle() { items.push(item); }
        }
        if !found {
            return Err(ShardError::MissingItem(key));
        }
        encode_shard(self.header.shard_index, self.header.shard_count, &items, TAG, &[], alloc)
    }
}

#[derive(Debug)]
pub struct ItemShardBuf<A: Allocator + Copy> {
    alloc: A,
    bytes: CapVec<u8>,
    header: ItemShardHeader,
}

impl<A: Allocator + Copy> Drop for ItemShardBuf<A> {
    fn drop(&mut self) {
        replace_linear(&mut self.bytes, CapVec::new()).drop_with(Erased::new(self.alloc).handle());
    }
}

impl<A: Allocator + Copy> ItemShardBuf<A> {
    pub fn as_bytes(&self) -> &[u8] {
        &self.bytes
    }

    pub fn view(&self) -> ItemShardView<'_> {
        ItemShardView { bytes: &self.bytes, header: self.header }
    }
}

fn encode_shard<A: Allocator + Copy>(
    index: u32,
    count: u32,
    items: &[ShardItem<'_>],
    tag: [u8; 8],
    imports: &[ShardImportEntry],
    alloc: A,
) -> Result<ItemShardBuf<A>, ShardError> {
    let rows_off = HEADER
        .checked_add(imports.len().checked_mul(IMPORT_STRIDE).ok_or(ShardError::Overflow)?)
        .ok_or(ShardError::Overflow)?;
    let payload_off = rows_off
        .checked_add(items.len().checked_mul(STRIDE).ok_or(ShardError::Overflow)?)
        .ok_or(ShardError::Overflow)?;
    let mut total = payload_off;
    for item in items {
        total = total.checked_add(item.payload.len()).ok_or(ShardError::Overflow)?;
    }
    let total_bytes = u32::try_from(total).map_err(|_| ShardError::Overflow)?;
    let capacity = FRAME_LEN.checked_add(total).ok_or(ShardError::Overflow)?;
    // The wire length can exceed Vec's maximum allocation on 32-bit hosts.
    let erased = Erased::new(alloc);
    let mut bytes = shard_scratch(capacity, erased.handle())?;
    let payload_off = u32::try_from(payload_off).map_err(|_| ShardError::Overflow)?;
    with alloc = erased.handle() {
        bytes.resize(FRAME_LEN, 0);
        bytes.extend_from_slice(&MAGIC);
        for field in [
            VERSION,
            index,
            count,
            u32::try_from(items.len()).map_err(|_| ShardError::Overflow)?,
            u32::try_from(rows_off).map_err(|_| ShardError::Overflow)?,
            payload_off,
            total_bytes,
        ] {
            bytes.extend_from_slice(&field.to_le_bytes());
        }
        bytes.resize(FRAME_LEN + HEADER, 0);
        for import in imports {
            bytes.extend_from_slice(&import.source_shard);
            bytes.extend_from_slice(&import.item_key.to_le_bytes());
            bytes.extend_from_slice(&import.local_slot.to_le_bytes());
            bytes.extend_from_slice(&import.kind.to_le_bytes());
            bytes.extend_from_slice(&import.flags.to_le_bytes());
        }
        let mut offset = payload_off;
        for item in items {
            bytes.extend_from_slice(&item.key.0.to_le_bytes());
            bytes.extend_from_slice(&item.content_hash.to_le_bytes());
            bytes.extend_from_slice(&offset.to_le_bytes());
            let len = u32::try_from(item.payload.len()).map_err(|_| ShardError::Overflow)?;
            bytes.extend_from_slice(&len.to_le_bytes());
            offset = offset.checked_add(len).ok_or(ShardError::Overflow)?;
        }
        for item in items {
            bytes.extend_from_slice(item.payload);
        }
    }
    let body = bytes.get_mut(FRAME_LEN..).ok_or(ShardError::HeaderBounds)?;
    let hash = checksum(body);
    body.get_mut(32..HEADER).ok_or(ShardError::HeaderBounds)?.copy_from_slice(&hash);
    let header = decode_header(body, tag)?;
    seal_frame(&mut bytes, tag).map_err(ShardError::Frame)?;
    Ok(ItemShardBuf { alloc, bytes: LinearGuard::dismiss(bytes), header })
}

pub struct ShardSetBuilder<'a, A: Allocator + Copy> {
    alloc: Erased<A>,
    items: CapVec<ShardItem<'a>>,
    failure: Option<AllocFailure>,
}

impl<A: Allocator + Copy> Drop for ShardSetBuilder<'_, A> {
    fn drop(&mut self) {
        with alloc = self.alloc.handle() {
            self.items.clear_and_free();
        }
    }
}

impl<'a, A: Allocator + Copy> ShardSetBuilder<'a, A> {
    pub fn new_in(alloc: A) -> Self {
        Self { alloc: Erased::new(alloc), items: CapVec::new(), failure: None }
    }

    /// Payloads are borrowed until finish. The digest must commit to the item's contents.
    /// The first allocation refusal closes the builder and is returned by finish.
    pub fn push_item(&mut self, key: ItemKey, content_hash: u128, payload: &'a [u8]) {
        if self.failure.is_none() {
            let item = ShardItem { key, content_hash, payload };
            let result = with alloc = self.alloc.handle() { self.items.try_push(item) };
            if let Err(refused) = result {
                self.failure = Some(refused.why);
            }
        }
    }

    pub fn finish(mut self) -> Result<ShardSet<A>, ShardError> {
        if let Some(error) = self.failure {
            return Err(allocation(error));
        }
        let alloc = *self.alloc.inner();
        let count = shard_count_for_items(self.items.len());
        let capacity = usize::try_from(count).map_err(|_| ShardError::Overflow)?;
        let tmp = self.alloc.handle();
        let mut groups = shard_scratch(capacity, tmp)?;
        with alloc = tmp {
            for _ in 0..count {
                groups.push(scratch(CapVec::new(), tmp));
            }
        }
        for &item in self.items.iter() {
            let index = shard_index_for_key(item.key, count);
            let slot = usize::try_from(index.0).map_err(|_| ShardError::Overflow)?;
            let group = groups.get_mut(slot).ok_or(ShardError::WrongShard(item.key))?;
            with alloc = tmp { group.try_push(item) }.map_err(|err| allocation(err.why))?;
        }
        with alloc = tmp { self.items.clear_and_free(); }
        let mut set = ShardSet::empty_in(count, alloc)?;
        for (id, group) in (0..count).zip(groups.iter_mut()) {
            group.sort_unstable_by_key(|item| item.key);
            let index = ShardIndex::from_items_in(count, group, alloc)?;
            let shard = encode_shard(id, count, group, TAG, &[], alloc)?;
            set.push(shard, index);
        }
        Ok(set)
    }
}

#[derive(Debug)]
pub struct ShardSet<A: Allocator + Copy> {
    shards: CapVec<ItemShardBuf<A>>,
    manifest: ShardManifest<A>,
}

#[derive(Clone, Copy)]
enum ShardEdit<'a> {
    Add(ShardItem<'a>),
    Change(ShardItem<'a>),
    Remove,
}

impl<A: Allocator + Copy> Drop for ShardSet<A> {
    fn drop(&mut self) {
        replace_linear(&mut self.shards, CapVec::new()).drop_with(self.manifest.alloc.handle());
    }
}

impl<A: Allocator + Copy> ShardSet<A> {
    fn empty_in(count: u32, alloc: A) -> Result<Self, ShardError> {
        let capacity = usize::try_from(count).map_err(|_| ShardError::Overflow)?;
        let mut set = Self {
            shards: CapVec::new(),
            manifest: ShardManifest { alloc: Erased::new(alloc), shard_count: count, indices: CapVec::new() },
        };
        with alloc = set.manifest.alloc.handle() {
            set.shards.try_reserve_exact(capacity).map_err(allocation)?;
            set.manifest.indices.try_reserve_exact(capacity).map_err(allocation)?;
        }
        Ok(set)
    }

    fn push(&mut self, shard: ItemShardBuf<A>, index: ShardIndex<A>) {
        with alloc = self.manifest.alloc.handle() {
            self.shards.push(shard);
            self.manifest.indices.push(index);
        }
    }

    /// Reopen one complete partition, in any order. Validation checks both
    /// digests once. The original frames and stored item hashes are retained.
    pub fn from_existing_shards_in(shards: &[&[u8]], alloc: A) -> Result<Self, ShardError> {
        let count = u32::try_from(shards.len()).map_err(|_| ShardError::Overflow)?;
        if !count.is_power_of_two() {
            return Err(ShardError::InvalidPartition { index: 0, count });
        }
        // A directory of decoded rows can exceed host capacity even when the
        // input slice of frame references fits.
        let erased = Erased::new(alloc);
        let mut views = shard_scratch(shards.len(), erased.handle())?;
        with alloc = erased.handle() {
            for &bytes in shards {
                views.push(ItemShardView::from_bytes(bytes)?);
            }
        }
        views.sort_unstable_by_key(|view| view.header.shard_index);
        let mut set = Self::empty_in(count, alloc)?;
        for &view in views.iter() {
            let header = view.header;
            // Validated rows hash to their shard, so unique slots also
            // exclude duplicate keys across the entire partition.
            if header.shard_count != count || usize::try_from(header.shard_index) != Ok(set.shards.len())
            {
                return Err(ShardError::InvalidPartition { index: header.shard_index, count });
            }
            let len = usize::try_from(header.item_count).map_err(|_| ShardError::Overflow)?;
            let mut index = ShardIndex::empty_in(count, len, alloc)?;
            for i in 0..header.item_count {
                let item = view.item(i).ok_or(ShardError::PayloadBounds)?;
                index.insert(item.key, item.content_hash)?;
            }
            let bytes = with alloc = erased.handle() {
                CapVec::try_from_slice(view.as_bytes())
            }.map_err(allocation)?;
            set.push(ItemShardBuf { alloc, header, bytes }, index);
        }
        Ok(set)
    }

    pub fn shards(&self) -> &[ItemShardBuf<A>] {
        &self.shards
    }

    pub fn shard_bytes(&self, id: ShardId) -> Option<&[u8]> {
        let Ok(slot) = usize::try_from(id.0) else { return None };
        self.shards.get(slot).map(ItemShardBuf::as_bytes)
    }

    pub fn manifest(&self) -> &ShardManifest<A> {
        &self.manifest
    }

    /// Supply exactly one payload and digest per added or changed key, in
    /// any order. Stage all replacements so an error leaves the set intact.
    pub fn apply_delta(
        &mut self,
        plan: &ShardDeltaPlan<A>,
        upserts: &[ShardItem<'_>],
    ) -> Result<(), ShardError> {
        let alloc = *self.manifest.alloc.inner();
        let count = self.manifest.shard_count;
        let erased = Erased::new(alloc);
        let tmp = erased.handle();
        let supplied = with alloc = tmp { CapVec::try_from_slice(upserts) }.map_err(allocation)?;
        let mut supplied = scratch(supplied, tmp);
        sort_unique_items(&mut supplied)?;

        let edit_count = plan.added_items.len()
            .checked_add(plan.changed_items.len())
            .and_then(|n| n.checked_add(plan.removed_items.len()))
            .ok_or(ShardError::Overflow)?;
        if plan.dirty_shards.len() > edit_count || plan.dirty_shards.len() > self.shards.len() {
            return Err(ShardError::InvalidDelta);
        }
        for keys in [&plan.added_items, &plan.changed_items, &plan.removed_items] {
            if keys.iter().zip(keys.iter().skip(1)).any(|(a, b)| a >= b) {
                return Err(ShardError::InvalidDelta);
            }
        }
        let mut edits = shard_scratch(edit_count, tmp)?;
        let upsert = |key| {
            let slot = supplied
                .binary_search_by_key(&key, |item| item.key)
                .map_err(|_| ShardError::MissingUpsert(key))?;
            supplied.get(slot).copied().ok_or(ShardError::MissingUpsert(key))
        };
        for &key in &plan.added_items {
            with alloc = tmp { edits.push((shard_index_for_key(key, count), key, ShardEdit::Add(upsert(key)?))); }
        }
        for &key in &plan.changed_items {
            with alloc = tmp { edits.push((shard_index_for_key(key, count), key, ShardEdit::Change(upsert(key)?))); }
        }
        if edits.len() != supplied.len() {
            return Err(ShardError::InvalidDelta);
        }
        for &key in &plan.removed_items {
            with alloc = tmp { edits.push((shard_index_for_key(key, count), key, ShardEdit::Remove)); }
        }
        edits.sort_unstable_by_key(|&(id, key, _)| (id, key));
        if edits.iter().zip(edits.iter().skip(1)).any(|(a, b)| a.1 == b.1) {
            return Err(ShardError::InvalidDelta);
        }

        let mut staged = shard_scratch(plan.dirty_shards.len(), tmp)?;
        for group in super::key_runs(&edits, |edit| edit.0) {
            let id = group.first().ok_or(ShardError::InvalidDelta)?.0;
            if plan.dirty_shards.get(staged.len()) != Some(&id) {
                return Err(ShardError::InvalidDelta);
            }
            let slot = usize::try_from(id.0).map_err(|_| ShardError::Overflow)?;
            let view = self.shards.get(slot).ok_or(ShardError::InvalidDelta)?.view();
            if slot >= self.manifest.indices.len() {
                return Err(ShardError::InvalidDelta);
            }
            let added = group.iter().filter(|entry| matches!(entry.2, ShardEdit::Add(_))).count();
            let size = usize::try_from(view.header.item_count)
                .map_err(|_| ShardError::Overflow)?
                .checked_add(added)
                .ok_or(ShardError::Overflow)?;
            let mut items = shard_scratch(size, tmp)?;
            let mut rows = (0..view.header.item_count)
                .map(|i| view.item(i).ok_or(ShardError::PayloadBounds));
            let mut old = rows.next().transpose()?;
            for &(_, key, edit) in group {
                while let Some(item) = old.filter(|item| item.key < key) {
                    with alloc = tmp { items.push(item); }
                    old = rows.next().transpose()?;
                }
                let prior = old.filter(|item| item.key == key);
                if prior.is_some() {
                    old = rows.next().transpose()?;
                }
                match (edit, prior) {
                    (ShardEdit::Add(item), None) => with alloc = tmp { items.push(item) },
                    (ShardEdit::Change(item), Some(prev)) => {
                        if prev.content_hash == item.content_hash {
                            return Err(ShardError::InvalidDelta);
                        }
                        with alloc = tmp { items.push(item); }
                    }
                    (ShardEdit::Remove, Some(_)) => {}
                    (ShardEdit::Add(_), Some(_))
                    | (ShardEdit::Change(_) | ShardEdit::Remove, None) => {
                        return Err(ShardError::InvalidDelta);
                    }
                }
            }
            with alloc = tmp {
                items.extend_from_iter(old);
                for row in rows {
                    items.push(row?);
                }
            }
            let index = ShardIndex::from_items_in(count, &items, alloc)?;
            let shard = encode_shard(id.0, count, &items, TAG, &[], alloc)?;
            with alloc = tmp { staged.push((slot, index, shard)); }
        }
        if staged.len() != plan.dirty_shards.len() {
            return Err(ShardError::InvalidDelta);
        }
        // Both directories were bounded before staging and neither changes length.
        staged.reverse();
        while let Some((slot, index, shard)) = staged.pop() {
            *self.manifest.indices.get_mut(slot).ok_or(ShardError::InvalidDelta)? = index;
            *self.shards.get_mut(slot).ok_or(ShardError::InvalidDelta)? = shard;
        }
        Ok(())
    }

    /// Update both pieces only after successful encoding. No other shard is read.
    pub fn rewrite_item(
        &mut self,
        key: ItemKey,
        content_hash: u128,
        payload: &[u8],
    ) -> Result<ShardId, ShardError> {
        let count = self.manifest.shard_count;
        let id = shard_index_for_key(key, count);
        let pos = usize::try_from(id.0).map_err(|_| ShardError::Overflow)?;
        let index = self.manifest.indices.get_mut(pos).ok_or(ShardError::WrongShard(key))?;
        let slot = index.slot(key)?;
        let entry = index.entries.get_mut(slot).ok_or(ShardError::Overflow)?;
        if entry.is_none() {
            return Err(ShardError::MissingItem(key));
        }
        let alloc = *self.manifest.alloc.inner();
        let shard = self.shards.get_mut(pos).ok_or(ShardError::WrongShard(key))?;
        *shard = shard.view().rewrite_item_in(key, content_hash, payload, alloc)?;
        *entry = Some((key, content_hash));
        Ok(id)
    }
}

/// Each dirty shard can replace its own index without probing or resizing
/// any of the clean shards' tables.
#[derive(Debug)]
pub struct ShardManifest<A: Allocator + Copy> {
    shard_count: u32,
    alloc: Erased<A>,
    indices: CapVec<ShardIndex<A>>,
}

impl<A: Allocator + Copy> Drop for ShardManifest<A> {
    fn drop(&mut self) {
        replace_linear(&mut self.indices, CapVec::new()).drop_with(self.alloc.handle());
    }
}

#[derive(Debug)]
struct ShardIndex<A: Allocator + Copy> {
    partition_bits: u32,
    alloc: A,
    entries: CapVec<Option<(ItemKey, u128)>>,
}

impl<A: Allocator + Copy> Drop for ShardIndex<A> {
    fn drop(&mut self) {
        replace_linear(&mut self.entries, CapVec::new()).drop_with(Erased::new(self.alloc).handle());
    }
}

impl<A: Allocator + Copy> ShardIndex<A> {
    fn empty_in(count: u32, len: usize, alloc: A) -> Result<Self, ShardError> {
        let size = len
            .checked_mul(2)
            .and_then(usize::checked_next_power_of_two)
            .ok_or(ShardError::Overflow)?;
        // An index can outgrow the address space even when the wire rows fit.
        let erased = Erased::new(alloc);
        let entries = with alloc = erased.handle() { CapVec::try_from_elem(None, size) }.map_err(allocation)?;
        Ok(Self { partition_bits: count.trailing_zeros(), alloc, entries })
    }

    fn from_items_in(count: u32, items: &[ShardItem<'_>], alloc: A) -> Result<Self, ShardError> {
        let mut index = Self::empty_in(count, items.len(), alloc)?;
        for item in items {
            index.insert(item.key, item.content_hash)?;
        }
        Ok(index)
    }

    // At most half full by construction. No tombstones or deletion.
    fn slot(&self, key: ItemKey) -> Result<usize, ShardError> {
        let mask = self.entries.len().checked_sub(1).ok_or(ShardError::Overflow)?;
        let hash = key_hash(key).checked_shr(self.partition_bits).ok_or(ShardError::Overflow)?;
        let mut slot = usize::try_from(hash).map_err(|_| ShardError::Overflow)? & mask;
        while let Some((stored, _)) = *self.entries.get(slot).ok_or(ShardError::Overflow)? {
            if stored == key {
                break;
            }
            slot = (slot + 1) & mask;
        }
        Ok(slot)
    }

    fn insert(&mut self, key: ItemKey, hash: u128) -> Result<(), ShardError> {
        let slot = self.slot(key)?;
        let entry = self.entries.get_mut(slot).ok_or(ShardError::Overflow)?;
        if entry.is_some() {
            return Err(ShardError::DuplicateItem(key));
        }
        *entry = Some((key, hash));
        Ok(())
    }
}

impl<A: Allocator + Copy> ShardManifest<A> {
    pub fn shard_count(&self) -> u32 {
        self.shard_count
    }

    fn hash(&self, key: ItemKey) -> Result<Option<u128>, ShardError> {
        let id = shard_index_for_key(key, self.shard_count);
        let pos = usize::try_from(id.0).map_err(|_| ShardError::Overflow)?;
        let index = self.indices.get(pos).ok_or(ShardError::WrongShard(key))?;
        let entry = index.entries.get(index.slot(key)?).ok_or(ShardError::Overflow)?;
        Ok(entry.map(|(_, hash)| hash))
    }

    pub fn single_edit(&self, key: ItemKey, hash: u128) -> Result<ShardDeltaPlan<A>, ShardError> {
        let Some(old) = self.hash(key)? else {
            return Err(ShardError::MissingItem(key));
        };
        let mut plan = ShardDelta::new_in(*self.alloc.inner());
        if old != hash {
            push_delta(&mut plan.changed_items, key)?;
            push_delta(&mut plan.dirty_shards, shard_index_for_key(key, self.shard_count))?;
        }
        Ok(plan)
    }

    /// Compare the complete new key set using the existing partition, even when
    /// the number of items crosses a cold-build sizing threshold.
    pub fn diff(&self, updated: &[(ItemKey, u128)]) -> Result<ShardDeltaPlan<A>, ShardError> {
        let alloc = *self.alloc.inner();
        let mut next = ShardIndex::empty_in(1, updated.len(), alloc)?;
        let mut plan = ShardDelta::new_in(alloc);
        let erased = Erased::new(alloc);
        let dirty = with alloc = erased.handle() {
            CapVec::try_from_elem(false, self.indices.len())
        }.map_err(allocation)?;
        let mut dirty = scratch(dirty, erased.handle());
        let mut mark_dirty = |key| {
            let id = shard_index_for_key(key, self.shard_count);
            let pos = usize::try_from(id.0).map_err(|_| ShardError::Overflow)?;
            *dirty.get_mut(pos).ok_or(ShardError::WrongShard(key))? = true;
            Ok::<(), ShardError>(())
        };
        for &(key, hash) in updated {
            next.insert(key, hash)?;
            match self.hash(key)? {
                Some(old) if old == hash => continue,
                Some(_) => push_delta(&mut plan.changed_items, key)?,
                None => push_delta(&mut plan.added_items, key)?,
            }
            mark_dirty(key)?;
        }
        for entry in self.indices.iter().flat_map(|index| index.entries.iter()) {
            let Some((key, _)) = *entry else { continue };
            if next.entries.get(next.slot(key)?).ok_or(ShardError::Overflow)?.is_none() {
                push_delta(&mut plan.removed_items, key)?;
                mark_dirty(key)?;
            }
        }
        for (id, &changed) in (0..self.shard_count).zip(dirty.iter()) {
            if changed {
                push_delta(&mut plan.dirty_shards, ShardId(id))?;
            }
        }
        plan.added_items.sort_unstable();
        plan.changed_items.sort_unstable();
        plan.removed_items.sort_unstable();
        Ok(plan)
    }
}

// Public delta columns use allocator-parameterized Vec. Grow only on edits,
// with an exact request so a refusal reports the actual allocation layout.
fn push_delta<T, A: Allocator>(column: &mut Vec<T, A>, value: T) -> Result<(), ShardError> {
    if column.len() == column.capacity() {
        let additional = column.len().max(1);
        let count = column.len().checked_add(additional).ok_or(ShardError::Overflow)?;
        column.try_reserve_exact(additional)
            .map_err(|_| ShardError::Frame(super::reserve_failure::<T>(count, "shard delta")))?;
    }
    column.push(value);
    Ok(())
}

#[cfg(test)]
#[test]
fn shard_build_and_delta_planning_propagate_allocation_refusals() {
    use alloc::alloc::Global;

    let result = blaze_own::testing::every_failure(&Global, |alloc| {
        let mut builder = ShardSetBuilder::new_in(alloc);
        builder.push_item(ItemKey(1), 1, b"changed");
        builder.push_item(ItemKey(2), 2, b"removed");
        let set = builder.finish()?;
        let manifest = set.manifest();
        let single = manifest.single_edit(ItemKey(1), 3)?;
        assert_eq!(single.changed_items.as_slice(), &[ItemKey(1)]);
        let delta = manifest.diff(&[(ItemKey(1), 3), (ItemKey(3), 4), (ItemKey(4), 5)])?;
        assert_eq!(delta.added_items.as_slice(), &[ItemKey(3), ItemKey(4)]);
        assert_eq!(delta.removed_items.as_slice(), &[ItemKey(2)]);
        Ok::<(), ShardError>(())
    });
    assert!(matches!(result, Ok(events) if events > 0), "{result:?}");
}

/// All outputs are sorted and duplicate-free, independent of submission order.
#[derive(Debug)]
pub struct ShardDelta<A: Allocator + Copy> {
    pub dirty_shards: Vec<ShardId, A>,
    pub added_items: Vec<ItemKey, A>,
    pub changed_items: Vec<ItemKey, A>,
    pub removed_items: Vec<ItemKey, A>,
}

pub type ShardDeltaPlan<A> = ShardDelta<A>;

impl<A: Allocator + Copy> ShardDelta<A> {
    fn new_in(alloc: A) -> Self {
        Self {
            dirty_shards: Vec::new_in(alloc),
            added_items: Vec::new_in(alloc),
            changed_items: Vec::new_in(alloc),
            removed_items: Vec::new_in(alloc),
        }
    }
}

type ToolchainRow = (ContentId, ContentId, core::ops::Range<usize>);

/// Portable directory of sealed toolchain units. Each row carries the full
/// closed identity and generation, independent of any store's physical slots.
/// Offsets keep the verified index movable with its immutable mapping.
#[derive(Debug)]
pub struct ToolchainShard {
    rows: CapVec<ToolchainRow>,
}

impl Drop for ToolchainShard {
    fn drop(&mut self) {
        replace_linear(&mut self.rows, CapVec::new()).drop_with(Erased::new(alloc::alloc::Global).handle());
    }
}

impl ToolchainShard {
    pub(super) const CONTRACT: [u8; 8] = *b"BZSTD001";
    const ROW_HEADER: usize = 32 + 32 + 4;

    pub fn encode(
        scope: ContentId,
        rows: &[(ContentId, ContentId, &[u8])],
    ) -> Result<Vec<u8>, ShardError> {
        if rows.is_empty() {
            return Err(ShardError::HeaderBounds);
        }
        if rows.iter().zip(rows.iter().skip(1)).any(|(a, b)| a.0 >= b.0) {
            return Err(ShardError::UnsortedKeys);
        }
        // Check the whole image before allocating or copying any sealed units.
        let mut total = FRAME_LEN + scope.0.len();
        for &(_, _, image) in rows {
            if image.is_empty() {
                return Err(ShardError::PayloadBounds);
            }
            u32::try_from(image.len()).map_err(|_| ShardError::Overflow)?;
            total = total
                .checked_add(Self::ROW_HEADER)
                .and_then(|n| n.checked_add(image.len()))
                .ok_or(ShardError::Overflow)?;
        }
        let mut bytes = Vec::new();
        if bytes.try_reserve_exact(total).is_err() {
            return Err(ShardError::Frame(super::reserve_failure::<u8>(total, "toolchain frame")));
        }
        bytes.resize(FRAME_LEN, 0);
        bytes.extend_from_slice(&scope.0);
        for &(id, generation, image) in rows {
            bytes.extend_from_slice(&id.0);
            bytes.extend_from_slice(&generation.0);
            let len = u32::try_from(image.len()).map_err(|_| ShardError::Overflow)?;
            bytes.extend_from_slice(&len.to_le_bytes());
            bytes.extend_from_slice(image);
        }
        seal_frame(&mut bytes, Self::CONTRACT).map_err(ShardError::Frame)?;
        Ok(bytes)
    }

    /// Verify the outer manifest and every directory boundary before lookup.
    /// The consumer verifies the selected generation and its sealed rows once.
    pub fn open(bytes: &[u8], expected: ContentId) -> Result<Self, ShardError> {
        let body = open_frame(bytes, Self::CONTRACT).map_err(ShardError::Frame)?;
        let (scope, mut tail) = split_field::<32>(body).ok_or(ShardError::HeaderBounds)?;
        if *scope != expected.0 {
            return Err(ShardError::DigestMismatch { expected, actual: ContentId(*scope) });
        }
        let heap = Erased::new(alloc::alloc::Global);
        let mut rows = scratch(CapVec::<ToolchainRow>::new(), heap.handle());
        while !tail.is_empty() {
            let (header, rest) =
                split_field::<{ Self::ROW_HEADER }>(tail).ok_or(ShardError::HeaderBounds)?;
            let (id, rest_header) = split_field::<32>(header).ok_or(ShardError::HeaderBounds)?;
            let id = ContentId(*id);
            let (generation, _) = split_field::<32>(rest_header).ok_or(ShardError::HeaderBounds)?;
            let generation = ContentId(*generation);
            if matches!(rows.last(), Some((old, _, _)) if *old >= id) {
                return Err(ShardError::UnsortedKeys);
            }
            let len = usize::try_from(word(header, 64)).map_err(|_| ShardError::Overflow)?;
            if len == 0 || len > rest.len() {
                return Err(ShardError::PayloadBounds);
            }
            let start = bytes.len() - rest.len();
            with alloc = heap.handle() {
                rows.try_push((id, generation, start..start + len)).map_err(|error| allocation(error.why))?;
            }
            tail = rest.get(len..).ok_or(ShardError::PayloadBounds)?;
        }
        if rows.is_empty() {
            return Err(ShardError::HeaderBounds);
        }
        Ok(Self { rows: LinearGuard::dismiss(rows) })
    }

    pub fn lookup(&self, id: ContentId) -> Option<(ContentId, core::ops::Range<usize>)> {
        let Ok(index) = self.rows.binary_search_by_key(&id, |row| row.0) else { return None };
        let (_, generation, range) = self.rows.get(index)?;
        Some((*generation, range.clone()))
    }
}

/// Workspace-independent store address. The source digest must cover the
/// dependency inputs, and cfg_hash must include the selected feature set.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct GlobalShardKey {
    pub source_content_hash: ContentId,
    pub target_triple_hash: u128,
    pub cfg_hash: u128,
    pub semantic_producer_id: u128,
}

impl GlobalShardKey {
    /// Fixed-width fields in declaration order, independent of host layout.
    pub fn store_id(&self) -> ContentId {
        Hasher::new("blaze global shard 1")
            .id(&self.source_content_hash)
            .update(&self.target_triple_hash.to_le_bytes())
            .update(&self.cfg_hash.to_le_bytes())
            .update(&self.semantic_producer_id.to_le_bytes())
            .finish()
    }
}

pub fn target_triple_hash(triple: &str) -> u128 {
    ContentId::of("blaze target triple 1", triple.as_bytes()).fingerprint().0
}

/// Export ordinal within one shard or relocatable world.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct LocalShardId(pub u32);

/// Stable within one mount set. Never written into an image.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct MountId(pub u16);

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct MountedItemRef {
    pub mount: MountId,
    pub local: LocalShardId,
}

/// An import names a portable export. The slot belongs to the importing
/// shard, so it need not coincide with the exporting shard's row number.
/// Field declaration order defines strict canonical API import order. Two
/// local slots may import the same export, but an exact row cannot repeat.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct ShardImportEntry {
    pub source_shard: [u8; 32],
    pub item_key: u128,
    pub local_slot: u32,
    pub kind: u16,
    pub flags: u16,
}

/// Packed little-endian rows. Decode only the requested entry so even an
/// unaligned mapping needs neither pointer fixups nor an owned import array.
#[derive(Clone, Copy, Debug)]
pub struct ShardImportTable<'a> {
    bytes: &'a [u8],
}

impl<'a> ShardImportTable<'a> {
    pub fn as_bytes(&self) -> &'a [u8] {
        self.bytes
    }

    pub fn len(&self) -> usize {
        self.bytes.len() / IMPORT_STRIDE
    }

    pub fn is_empty(&self) -> bool {
        self.bytes.is_empty()
    }

    pub fn get(&self, index: usize) -> Option<ShardImportEntry> {
        let start = index.checked_mul(IMPORT_STRIDE)?;
        let row = self.bytes.get(start..start.checked_add(IMPORT_STRIDE)?)?;
        let (source, rest) = split_field::<32>(row)?;
        let (key, rest) = split_field::<16>(rest)?;
        let (slot, rest) = split_field::<4>(rest)?;
        let (kind, rest) = split_field::<2>(rest)?;
        let (flags, _) = split_field::<2>(rest)?;
        Some(ShardImportEntry {
            source_shard: *source,
            item_key: u128::from_le_bytes(*key),
            local_slot: u32::from_le_bytes(*slot),
            kind: u16::from_le_bytes(*kind),
            flags: u16::from_le_bytes(*flags),
        })
    }
}

/// Commit-time encoder. Consumers can mount the resulting view directly.
#[derive(Debug)]
pub struct SealedShardBuf<A: Allocator + Copy>(ItemShardBuf<A>);

impl<A: Allocator + Copy> SealedShardBuf<A> {
    /// Items must be strictly sorted by key so local IDs survive sealing.
    pub fn new_in(
        items: &[ShardItem<'_>],
        imports: &[ShardImportEntry],
        alloc: A,
    ) -> Result<Self, ShardError> {
        for (a, b) in items.iter().zip(items.iter().skip(1)) {
            if a.key >= b.key {
                return Err(ShardError::UnsortedKeys);
            }
        }
        Ok(Self(encode_shard(0, 1, items, SEALED_TAG, imports, alloc)?))
    }

    pub fn as_bytes(&self) -> &[u8] {
        self.0.as_bytes()
    }

    pub fn view(&self) -> SealedShardView<'_> {
        SealedShardView(self.0.view(), RawShard)
    }
}

/// The sealed frame and item directory have been checked, without a payload contract.
#[derive(Clone, Copy)]
pub struct RawShard;

/// A closed dependency directory with one Names key and digest-checked
/// BZFZ-prefixed payloads. The head records still need decoding.
#[derive(Clone, Copy)]
pub struct DependencyHeadsCandidate<'a> {
    items: ItemShardView<'a>,
    names: [u8; 32],
}

/// Every head in this directory passed the caller's decoder.
#[derive(Clone, Copy)]
pub struct DependencyHeads {
    names: [u8; 32],
}

#[derive(Clone, Copy)]
pub struct SealedShardView<'a, K = RawShard>(ItemShardView<'a>, K);

impl<'a> SealedShardView<'a, RawShard> {
    pub fn from_bytes(bytes: &'a [u8]) -> Result<Self, ShardError> {
        Ok(Self(ItemShardView::open(bytes, SEALED_TAG)?, RawShard))
    }

    /// Non-sealed images and uniformly unrelated sealed rows (e.g. global
    /// Names) have no head view. Either head signal commits us to checking
    /// both signals on every row, including rows preceding the first head.
    pub fn classify_dependency_heads(
        bytes: &'a [u8],
    ) -> Result<Option<DependencyHeadsCandidate<'a>>, DependencyHeadsError> {
        if !bytes.starts_with(&blaze_ids::extent::MANIFEST_MAGIC)
            || bytes.get(super::MANIFEST_HEADER_LEN..super::ENTRY_OFF) != Some(SEALED_TAG.as_slice())
        {
            return Ok(None);
        }
        let raw = Self::from_bytes(bytes).map_err(DependencyHeadsError::Shard)?;
        match raw.kind()? {
            ShardKind::Other(_) => Ok(None),
            ShardKind::Heads(names) => Ok(Some(DependencyHeadsCandidate { items: raw.0, names })),
        }
    }

    fn kind(&self) -> Result<ShardKind, DependencyHeadsError> {
        use DependencyHeadsError as Error;

        let mut kind = None;
        for index in 0..self.0.header.item_count {
            let item = self.0.item(index).ok_or(Error::Shard(ShardError::PayloadBounds))?;
            let row = ShardKind::from_item(index, item)?;
            match (kind, row) {
                (None, first) => kind = Some(first),
                (Some(first @ ShardKind::Other(_)), ShardKind::Other(_)) => kind = Some(first),
                (Some(ShardKind::Other(error)), ShardKind::Heads(_))
                | (Some(ShardKind::Heads(_)), ShardKind::Other(error)) => return Err(error),
                (Some(ShardKind::Heads(first)), ShardKind::Heads(next)) => {
                    if first != next {
                        return Err(Error::Names(index));
                    }
                    kind = Some(ShardKind::Heads(first));
                }
            }
        }
        if matches!(kind, Some(ShardKind::Heads(_))) && !self.imports().is_empty() {
            return Err(Error::Imports);
        }
        kind.ok_or(Error::Empty)
    }
}

impl<'a, K> SealedShardView<'a, K> {
    pub fn as_bytes(&self) -> &'a [u8] {
        self.0.as_bytes()
    }

    pub fn imports(&self) -> ShardImportTable<'a> {
        self.0.imports()
    }

    pub fn item(&self, local: LocalShardId) -> Option<ShardItem<'a>> {
        self.0.item(local.0)
    }
}

const FROZEN_HEAD_TAG: [u8; 4] = *b"BZFZ";

// Retain the first non-head reason to diagnose mixed directories.
enum ShardKind {
    Other(DependencyHeadsError),
    Heads([u8; 32]),
}

impl ShardKind {
    fn from_item(index: u32, item: ShardItem<'_>) -> Result<Self, DependencyHeadsError> {
        use DependencyHeadsError as Error;

        let digest = ContentId::of("blaze frozen dependency payload", item.payload).fingerprint().0;
        let error = match split_field::<32>(item.payload) {
            Some((names, head)) if head.starts_with(&FROZEN_HEAD_TAG) => {
                if item.content_hash != digest {
                    return Err(Error::Digest(index));
                }
                return Ok(Self::Heads(*names));
            }
            Some((_, head)) if head.len() >= FROZEN_HEAD_TAG.len() => Error::Magic(index),
            Some(_) | None => Error::Truncated(index),
        };
        if item.content_hash == digest {
            return Err(error);
        }
        Ok(Self::Other(error))
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum DependencyHeadsError<E = core::convert::Infallible> {
    Shard(ShardError),
    Empty,
    Imports,
    Truncated(u32),
    Magic(u32),
    Digest(u32),
    Names(u32),
    Decode { index: u32, source: E },
}

impl DependencyHeadsError {
    fn with_decoder<E>(self) -> DependencyHeadsError<E> {
        use DependencyHeadsError as Error;
        match self {
            Self::Shard(error) => Error::Shard(error),
            Self::Empty => Error::Empty,
            Self::Imports => Error::Imports,
            Self::Truncated(index) => Error::Truncated(index),
            Self::Magic(index) => Error::Magic(index),
            Self::Digest(index) => Error::Digest(index),
            Self::Names(index) => Error::Names(index),
            Self::Decode { source, .. } => match source {},
        }
    }
}

/// A borrowed row. The payload includes the Names prefix, the head starts at BZFZ.
#[derive(Clone, Copy)]
pub struct DependencyHeadRow<'a> {
    index: u32,
    key: ItemKey,
    payload: &'a [u8],
    names: &'a [u8; 32],
    head: &'a [u8],
    start: usize,
}

impl<'a> DependencyHeadRow<'a> {
    fn at(items: &ItemShardView<'a>, index: u32) -> Option<Self> {
        let (start, item) = items.item_at_offset(index)?;
        let (names, head) = split_field::<32>(item.payload)?;
        Some(Self { index, key: item.key, payload: item.payload, names, head, start })
    }

    pub fn index(&self) -> u32 {
        self.index
    }

    pub fn key(&self) -> ItemKey {
        self.key
    }

    pub fn names_key(&self) -> [u8; 32] {
        *self.names
    }

    pub fn payload(&self) -> &'a [u8] {
        self.payload
    }

    pub fn head(&self) -> &'a [u8] {
        self.head
    }

    pub fn payload_range(&self) -> core::ops::Range<usize> {
        self.start..self.start + self.payload.len()
    }
}

impl<'a> DependencyHeadsCandidate<'a> {
    /// Require the producer's frozen-head version, canonical want and
    /// record-key checks on every row before publishing a decoded view.
    pub fn verify_with<E>(
        self,
        mut decode_head: impl FnMut(DependencyHeadRow<'a>) -> Result<(), E>,
    ) -> Result<SealedShardView<'a, DependencyHeads>, DependencyHeadsError<E>> {
        for index in 0..self.items.header.item_count {
            let row = DependencyHeadRow::at(&self.items, index)
                .ok_or(DependencyHeadsError::Shard(ShardError::PayloadBounds))?;
            decode_head(row).map_err(|source| DependencyHeadsError::Decode { index, source })?;
        }
        Ok(SealedShardView(self.items, DependencyHeads { names: self.names }))
    }
}

struct DependencyHeadRows<'a> {
    items: ItemShardView<'a>,
    indices: core::ops::Range<u32>,
}

impl<'a> Iterator for DependencyHeadRows<'a> {
    type Item = DependencyHeadRow<'a>;

    fn next(&mut self) -> Option<Self::Item> {
        DependencyHeadRow::at(&self.items, self.indices.next()?)
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        self.indices.size_hint()
    }
}

// Each index was decoded from the same immutable directory by verify_with.
impl ExactSizeIterator for DependencyHeadRows<'_> {}

impl<'a> SealedShardView<'a, DependencyHeads> {
    pub fn from_bytes_with<E>(
        bytes: &'a [u8],
        decode_head: impl FnMut(DependencyHeadRow<'a>) -> Result<(), E>,
    ) -> Result<Self, DependencyHeadsError<E>> {
        SealedShardView::classify_dependency_heads(bytes)
            .map_err(DependencyHeadsError::with_decoder::<E>)?
            .ok_or(DependencyHeadsError::Shard(ShardError::Frame(WorldFormatError::Invalid(
                "expected sealed dependency heads",
            ))))?
            .verify_with(decode_head)
    }

    pub fn names_key(&self) -> [u8; 32] {
        self.1.names
    }

    pub fn head_count(&self) -> u32 {
        self.0.header.item_count
    }

    pub fn head_row(&self, index: u32) -> Option<DependencyHeadRow<'a>> {
        DependencyHeadRow::at(&self.0, index)
    }

    pub fn rows(&self) -> impl ExactSizeIterator<Item = DependencyHeadRow<'a>> + '_ {
        DependencyHeadRows { items: self.0, indices: 0..self.head_count() }
    }

    /// Only return offsets for a row borrowed from this frame.
    pub fn payload_range(&self, row: DependencyHeadRow<'a>) -> Option<core::ops::Range<usize>> {
        let local = self.head_row(row.index)?;
        core::ptr::eq(local.payload, row.payload).then(|| local.payload_range())
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ShardVisibility {
    PublicApi,
    PrivateImpl,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VisibleShardItem<'a> {
    pub item: ShardItem<'a>,
    pub visibility: ShardVisibility,
}

fn api_digest(bytes: &[u8]) -> ContentId {
    ContentId::of("blaze api shard 1", bytes)
}

fn priv_digest(bytes: &[u8]) -> ContentId {
    ContentId::of("blaze private shard 1", bytes)
}

#[derive(Debug)]
pub struct ApiShardBuf<A: Allocator + Copy> {
    inner: ItemShardBuf<A>,
    digest: ContentId,
}

impl<A: Allocator + Copy> ApiShardBuf<A> {
    pub fn as_bytes(&self) -> &[u8] {
        self.inner.as_bytes()
    }

    pub fn digest(&self) -> ContentId {
        self.digest
    }

    pub fn view(&self) -> ApiShardView<'_> {
        ApiShardView { inner: self.inner.view(), digest: self.digest }
    }
}

#[derive(Clone, Copy, Debug)]
pub struct ApiShardView<'a> {
    inner: ItemShardView<'a>,
    digest: ContentId,
}

impl<'a> ApiShardView<'a> {
    pub fn from_bytes(bytes: &'a [u8]) -> Result<Self, ShardError> {
        let inner = ItemShardView::open(bytes, CONTRACT_API_SHARD)?;
        Ok(Self { inner, digest: api_digest(bytes) })
    }

    pub fn as_bytes(&self) -> &'a [u8] {
        self.inner.as_bytes()
    }

    pub fn digest(&self) -> ContentId {
        self.digest
    }

    pub fn visibility(&self) -> ShardVisibility {
        ShardVisibility::PublicApi
    }

    pub fn header(&self) -> ItemShardHeader {
        self.inner.header()
    }

    pub fn imports(&self) -> ShardImportTable<'a> {
        self.inner.imports()
    }

    pub fn item(&self, i: u32) -> Option<ShardItem<'a>> {
        self.inner.item(i)
    }

    pub fn lookup_item(&self, key: ItemKey) -> Option<ShardItem<'a>> {
        self.inner.lookup_item(key)
    }
}

#[derive(Debug)]
pub struct PrivShardBuf<A: Allocator + Copy> {
    inner: ItemShardBuf<A>,
    digest: ContentId,
}

impl<A: Allocator + Copy> PrivShardBuf<A> {
    pub fn as_bytes(&self) -> &[u8] {
        self.inner.as_bytes()
    }

    pub fn digest(&self) -> ContentId {
        self.digest
    }

    pub fn view(&self) -> PrivShardView<'_> {
        PrivShardView { inner: self.inner.view(), digest: self.digest }
    }
}

#[derive(Clone, Copy, Debug)]
pub struct PrivShardView<'a> {
    inner: ItemShardView<'a>,
    digest: ContentId,
}

impl<'a> PrivShardView<'a> {
    pub fn from_bytes(bytes: &'a [u8]) -> Result<Self, ShardError> {
        let inner = ItemShardView::open(bytes, CONTRACT_PRIV_SHARD)?;
        Ok(Self { inner, digest: priv_digest(bytes) })
    }

    pub fn as_bytes(&self) -> &'a [u8] {
        self.inner.as_bytes()
    }

    pub fn digest(&self) -> ContentId {
        self.digest
    }

    pub fn visibility(&self) -> ShardVisibility {
        ShardVisibility::PrivateImpl
    }

    pub fn header(&self) -> ItemShardHeader {
        self.inner.header()
    }

    pub fn imports(&self) -> ShardImportTable<'a> {
        self.inner.imports()
    }

    pub fn item(&self, i: u32) -> Option<ShardItem<'a>> {
        self.inner.item(i)
    }

    pub fn lookup_item(&self, key: ItemKey) -> Option<ShardItem<'a>> {
        self.inner.lookup_item(key)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CrateApiSummary {
    pub api_digest: ContentId,
    pub priv_digest: ContentId,
    pub api_item_count: u32,
    pub priv_item_count: u32,
}

impl CrateApiSummary {
    pub fn api_changed(&self, other: &Self) -> bool {
        self.api_digest != other.api_digest
    }

    pub fn priv_changed(&self, other: &Self) -> bool {
        self.priv_digest != other.priv_digest
    }
}

#[derive(Debug)]
pub struct CrateShardSplit<A: Allocator + Copy> {
    pub summary: CrateApiSummary,
    pub api: ApiShardBuf<A>,
    pub priv_impl: PrivShardBuf<A>,
}

fn sort_unique_items(items: &mut [ShardItem<'_>]) -> Result<(), ShardError> {
    items.sort_unstable_by_key(|item| item.key);
    for (a, b) in items.iter().zip(items.iter().skip(1)) {
        if a.key == b.key {
            return Err(ShardError::DuplicateItem(b.key));
        }
    }
    Ok(())
}

impl<A: Allocator + Copy> CrateShardSplit<A> {
    /// Each visibility owns a single frame, independent of the other frame's
    /// item count, row offsets and payloads. Only public imports enter the API.
    pub fn build_in(
        items: &[VisibleShardItem<'_>],
        public_imports: &[ShardImportEntry],
        alloc: A,
    ) -> Result<Self, ShardError> {
        let erased = Erased::new(alloc);
        let tmp = erased.handle();
        let mut public = scratch(CapVec::new(), tmp);
        let mut private = scratch(CapVec::new(), tmp);
        for entry in items {
            let target = match entry.visibility {
                ShardVisibility::PublicApi => &mut public,
                ShardVisibility::PrivateImpl => &mut private,
            };
            with alloc = tmp { target.try_push(entry.item) }.map_err(|err| allocation(err.why))?;
        }
        sort_unique_items(&mut public)?;
        sort_unique_items(&mut private)?;
        // A key cannot belong to both frames. Scan both sorted lists once.
        let mut remaining = private.iter().peekable();
        for item in public.iter() {
            while matches!(remaining.peek(), Some(entry) if entry.key < item.key) {
                let _ = remaining.next();
            }
            if matches!(remaining.peek(), Some(entry) if entry.key == item.key) {
                return Err(ShardError::DuplicateItem(item.key));
            }
        }
        let imports = with alloc = tmp { CapVec::try_from_slice(public_imports) }.map_err(allocation)?;
        let mut imports = scratch(imports, tmp);
        imports.sort_unstable();
        for (a, b) in imports.iter().zip(imports.iter().skip(1)) {
            if a == b {
                return Err(ShardError::DuplicateImport);
            }
        }
        let api = encode_shard(0, 1, &public, CONTRACT_API_SHARD, &imports, alloc)?;
        let priv_impl = encode_shard(0, 1, &private, CONTRACT_PRIV_SHARD, &[], alloc)?;
        let summary = CrateApiSummary {
            api_digest: api_digest(api.as_bytes()),
            priv_digest: priv_digest(priv_impl.as_bytes()),
            api_item_count: api.header.item_count,
            priv_item_count: priv_impl.header.item_count,
        };
        Ok(Self {
            summary,
            api: ApiShardBuf { inner: api, digest: summary.api_digest },
            priv_impl: PrivShardBuf { inner: priv_impl, digest: summary.priv_digest },
        })
    }
}

enum MountedShard<'a> {
    Sealed(ItemShardView<'a>),
    Api(ItemShardView<'a>),
    Reloc(VerifiedRelocWorld<'a>),
}

/// Views stay in mount order. Only small handles move when the index grows.
pub struct ShardMountSet<'a, A: Allocator + Copy> {
    alloc: Erased<A>,
    views: CapVec<(ContentId, MountedShard<'a>)>,
    index: CapVec<Option<MountId>>,
    api_count: usize,
}

impl<A: Allocator + Copy> Drop for ShardMountSet<'_, A> {
    fn drop(&mut self) {
        with alloc = self.alloc.handle() {
            self.index.clear_and_free();
            self.views.clear_and_free();
        }
    }
}

impl<'a, A: Allocator + Copy> ShardMountSet<'a, A> {
    pub fn new_in(alloc: A) -> Self {
        Self::with_capacity_in(0, alloc)
    }

    /// Reserve both directories up to the number of representable mount IDs.
    /// Mounts within the reservation need no allocation.
    pub fn with_capacity_in(capacity: usize, alloc: A) -> Self {
        let capacity = capacity.min(usize::from(u16::MAX) + 1);
        let mut mounts = Self {
            alloc: Erased::new(alloc),
            views: CapVec::new(),
            index: CapVec::new(),
            api_count: 0,
        };
        if capacity != 0 {
            with alloc = mounts.alloc.handle() {
                mounts.views.reserve_exact(capacity);
                mounts.index.resize(2 * capacity.next_power_of_two(), None);
            }
        }
        mounts
    }

    /// The store supplies the association between a build key and its image.
    pub fn mount(
        &mut self,
        id: ContentId,
        view: SealedShardView<'a>,
    ) -> Result<MountId, ShardError> {
        self.insert(id, MountedShard::Sealed(view.0))
    }

    /// Resolve BZEX01 imports against BZRW01 exports using the snapshot's
    /// verified identity. A resolved item's payload is its packed head.
    pub fn mount_reloc(
        &mut self,
        expected: ContentId,
        world: VerifiedRelocWorld<'a>,
    ) -> Result<MountId, ShardError> {
        let actual = world.content_id();
        if expected != actual {
            return Err(ShardError::DigestMismatch { expected, actual });
        }
        self.insert(actual, MountedShard::Reloc(world))
    }

    /// Verify an unsigned BZRW01 mapping and bind it to a trusted content ID.
    /// For signed images, use [`VerifiedRelocWorld::mount_verified_signed`]
    /// and pass the resulting view to [`Self::mount_reloc`].
    pub fn mount_reloc_bytes(
        &mut self,
        expected: ContentId,
        bytes: &'a [u8],
    ) -> Result<MountId, RelocMountError> {
        let world = VerifiedRelocWorld::mount_verified(bytes).map_err(RelocMountError::Image)?;
        self.mount_reloc(expected, world).map_err(RelocMountError::Mount)
    }

    /// Access the remaining mapped columns using a resolved import's mount.
    pub fn reloc(&self, mount: MountId) -> Option<VerifiedRelocWorld<'a>> {
        match &self.views.get(usize::from(mount.0))?.1 {
            MountedShard::Reloc(world) => Some(*world),
            MountedShard::Sealed(_) | MountedShard::Api(_) => None,
        }
    }

    pub fn mount_api(
        &mut self,
        expected_api_digest: ContentId,
        view: ApiShardView<'a>,
    ) -> Result<MountId, ShardError> {
        self.mount_checked_api(expected_api_digest, view, None)
    }

    fn mount_checked_api(
        &mut self,
        expected_api_digest: ContentId,
        view: ApiShardView<'a>,
        expected_count: Option<u32>,
    ) -> Result<MountId, ShardError> {
        let actual = view.digest();
        if actual != expected_api_digest {
            return Err(ShardError::DigestMismatch { expected: expected_api_digest, actual });
        }
        if let Some(expected) = expected_count {
            let actual = view.header().item_count;
            if expected != actual {
                return Err(ShardError::ApiCountMismatch { expected, actual });
            }
        }
        self.insert(actual, MountedShard::Api(view.inner))
    }

    pub fn mount_api_bytes(
        &mut self,
        expected_api_digest: ContentId,
        bytes: &'a [u8],
    ) -> Result<MountId, ShardError> {
        self.mount_api(expected_api_digest, ApiShardView::from_bytes(bytes)?)
    }

    /// Request exactly one API image. Reject an ambiguous summary before touching the store.
    pub fn mount_upstream_api<F>(
        &mut self,
        summary: &CrateApiSummary,
        fetch_by_digest: F,
    ) -> Result<MountId, ShardError>
    where
        F: FnOnce(ContentId) -> Option<&'a [u8]>,
    {
        let id = summary.api_digest;
        if id == summary.priv_digest {
            return Err(ShardError::AliasedDigests);
        }
        let bytes = fetch_by_digest(id).ok_or(ShardError::MissingShard(id))?;
        let view = ApiShardView::from_bytes(bytes)?;
        self.mount_checked_api(id, view, Some(summary.api_item_count))
    }

    /// Sealed shards, relocatable worlds and unknown handles have no API tag.
    pub fn mount_visibility(&self, mount: MountId) -> Option<ShardVisibility> {
        match &self.views.get(usize::from(mount.0))?.1 {
            MountedShard::Api(_) => Some(ShardVisibility::PublicApi),
            MountedShard::Sealed(_) | MountedShard::Reloc(_) => None,
        }
    }

    pub fn api_mount_count(&self) -> usize {
        self.api_count
    }

    // A nonempty directory is power-of-two sized and at most half occupied.
    // Even the last representable mount has a slot; no u16 value is reserved.
    fn slot(&self, id: ContentId) -> Result<(usize, Option<MountId>), ShardError> {
        let mask = self.index.len().checked_sub(1).ok_or(ShardError::MissingShard(id))?;
        let hash = blaze_own::low_u32(blaze_own::xxh64(&id.0, 0));
        let mut slot = usize::try_from(hash).map_err(|_| ShardError::Overflow)? & mask;
        while let Some(mount) = *self.index.get(slot).ok_or(ShardError::Overflow)? {
            let (stored, _) =
                self.views.get(usize::from(mount.0)).ok_or(ShardError::MissingShard(id))?;
            if *stored == id {
                return Ok((slot, Some(mount)));
            }
            slot = (slot + 1) & mask;
        }
        Ok((slot, None))
    }

    fn insert(&mut self, id: ContentId, view: MountedShard<'a>) -> Result<MountId, ShardError> {
        let vacant = if self.index.is_empty() {
            None
        } else {
            let (slot, existing) = self.slot(id)?;
            if existing.is_some() {
                return Err(ShardError::DuplicateShard(id));
            }
            Some(slot)
        };
        let mount =
            MountId(u16::try_from(self.views.len()).map_err(|_| ShardError::TooManyMounts)?);
        with alloc = self.alloc.handle() {
            self.views.try_reserve(1).map_err(allocation)?;
        }
        let slot = if self.views.len() == self.index.len() / 2 {
            let size = 2 * self.index.len().max(1);
            // Keep the old directory searchable if growth is refused.
            with alloc = self.alloc.handle() {
                self.index.try_resize(size, None).map_err(allocation)?;
            }
            self.index.fill(None);
            for (old, (stored, _)) in (0..mount.0).zip(self.views.iter()) {
                let (slot, _) = self.slot(*stored)?;
                *self.index.get_mut(slot).ok_or(ShardError::Overflow)? = Some(MountId(old));
            }
            self.slot(id)?.0
        } else {
            vacant.ok_or(ShardError::Overflow)?
        };
        let entry = self.index.get_mut(slot).ok_or(ShardError::Overflow)?;
        self.api_count += usize::from(matches!(&view, MountedShard::Api(_)));
        with alloc = self.alloc.handle() { self.views.push((id, view)); }
        *entry = Some(mount);
        Ok(mount)
    }

    /// Select a mount by store ID, then query its mapped export index.
    pub fn resolve(&self, import: &ShardImportEntry) -> Result<MountedItemRef, ShardError> {
        let id = ContentId(import.source_shard);
        let mount = self.slot(id)?.1.ok_or(ShardError::MissingShard(id))?;
        let key = ItemKey(import.item_key);
        let (_, view) = self.views.get(usize::from(mount.0)).ok_or(ShardError::MissingShard(id))?;
        let local = match view {
            MountedShard::Sealed(view) | MountedShard::Api(view) => view.local_id(key),
            MountedShard::Reloc(world) => world.lookup_item(key).map(|id| LocalShardId(id.0)),
        }
        .ok_or(ShardError::MissingItem(key))?;
        Ok(MountedItemRef { mount, local })
    }

    pub fn item(&self, reference: MountedItemRef) -> Option<ShardItem<'a>> {
        match &self.views.get(usize::from(reference.mount.0))?.1 {
            MountedShard::Sealed(view) | MountedShard::Api(view) => view.item(reference.local.0),
            MountedShard::Reloc(world) => world.item(WorldItemId(reference.local.0)),
        }
    }
}
