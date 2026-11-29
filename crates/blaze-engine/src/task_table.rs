//! Global chunked `TaskTable` (`BEXT`, 4,096 tasks per chunk, append-only with tombstone bitset)
//! assigning a stable `TaskId(u32)` to every live task `Name` across incremental edits.
//!
//! Eliminates 100% of 33-byte `Name` duplication across compact `BEP7` content and `READERS`
//! pages: every page references tasks by 4-byte `TaskId(u32)` instead of repeating `names_dict`
//! tables on every page.
//!
//! # Wire format (`BEXT`)
//!
//! ```text
//! chunk = "BEXT" | chunk_idx u32 | count u16 (<= 4096) | live_count u16
//!         | tombstone_bitset [512 bytes = 64 x u64 LE]
//!         | count x Name (1-byte Kind + 32-byte subject = 33 bytes each)
//! ```
//!
//! # Stability & tombstones
//!
//! Slots are append-only within a table's lifetime. Retiring a task sets its bit in
//! `tombstone_bitset` and removes its `Name` from the live lookup map, while keeping its
//! `TaskId` permanently tombstoned so no other `Name` can ever alias a stale `TaskId`
//! ([`TaskTablePlant::StaleTaskIdReuse`] plants that exact bug for the DST control).
//!
//! On a cold build (`TaskTable::from_names`), tasks are assigned `TaskId(0..N)` in strictly
//! ascending `Name` order (Rule 25: deterministic across builders). On an incremental edit, only
//! chunks that received new tasks or tombstones (`dirty == true`) are re-encoded and put.

use blaze_drive::key::{Key, Kind, Name, content_key};
use blaze_hash::{DigestKey, DigestState, Map, MapOpts, digest_word, fold_part};
use blaze_id::ContentId;
use blaze_own::{SharedAlloc, Vec};

use crate::engine::SVec;
use crate::pages::{Got, PagesError, ROOT_PAGE, Sealed};

/// Magic bytes identifying a `TaskTable` chunk record.
pub const TASK_CHUNK_MAGIC: &[u8; 4] = b"BEXT";
/// Maximum task slots per `BEXT` chunk (4,096 tasks = ~132 KiB max).
pub const TASK_CHUNK_SIZE: usize = 4_096;
/// Number of `u64` words in one chunk's tombstone bitset (`4096 / 64 = 64`).
pub const TOMBSTONE_WORDS: usize = TASK_CHUNK_SIZE / 64;
/// Fixed header size of one `BEXT` chunk before its `count * 33`-byte `Name` table.
pub const TASK_CHUNK_HEAD: usize = 4 + 4 + 2 + 2 + TOMBSTONE_WORDS * 8;
const NAME_BYTES: usize = 33;

/// Stable 4-byte global identifier of a task `Name` in a [`TaskTable`].
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug, Default)]
pub struct TaskId(pub u32);

impl TaskId {
    /// Index of the [`TaskChunk`] holding this id (`id / 4096`).
    #[inline]
    pub fn chunk_index(self) -> usize {
        usize::try_from(self.0).unwrap_or(usize::MAX) / TASK_CHUNK_SIZE
    }

    /// Slot within the [`TaskChunk`] holding this id (`id % 4096`).
    #[inline]
    pub fn slot_index(self) -> usize {
        usize::try_from(self.0).unwrap_or(usize::MAX) % TASK_CHUNK_SIZE
    }

    /// Construct a [`TaskId`] from `(chunk_index, slot_index)`, returning `None` on overflow.
    #[inline]
    pub fn from_parts(chunk: usize, slot: usize) -> Option<Self> {
        if slot >= TASK_CHUNK_SIZE {
            return None;
        }
        let raw = chunk.checked_mul(TASK_CHUNK_SIZE)?.checked_add(slot)?;
        u32::try_from(raw).ok().map(TaskId)
    }
}

/// Planted bugs for Rule-43 DST controls on [`TaskTable`]. Always [`TaskTablePlant::None`] in
/// production code.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub enum TaskTablePlant {
    #[default]
    None,
    /// Reuses a tombstoned `TaskId` slot for a newly interned `Name` instead of appending a fresh
    /// id, allowing stale references to the retired `TaskId` to silently alias the new task.
    StaleTaskIdReuse,
}

#[inline(always)]
const fn kind_to_u8(kind: Kind) -> u8 {
    match kind {
        Kind::Units => 1,
        Kind::UnitGraph => 2,
        Kind::Fetch => 3,
        Kind::FileItems => 4,
        Kind::ModuleScope => 5,
        Kind::Group => 6,
        Kind::Expansion => 7,
        Kind::Signature => 8,
        Kind::ImplBucket => 9,
        Kind::BodyCheck => 10,
        Kind::Code => 11,
        Kind::Test => 12,
        Kind::CrateScope => 13,
        Kind::MacroModule => 14,
        Kind::Surface => 15,
        Kind::Owners => 16,
        Kind::Script => 17,
        Kind::Links => 18,
        Kind::Native => 19,
        Kind::Given => 20,
        Kind::Lint => 21,
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct NameKey(Name);

impl DigestKey for NameKey {
    #[inline(always)]
    fn digest_word(&self) -> u64 {
        fold_part(digest_word(&self.0.subject.0), u64::from(kind_to_u8(self.0.kind)))
    }
}

/// One 4,096-slot chunk of a [`TaskTable`] (`BEXT`).
pub struct TaskChunk<'a> {
    index: u32,
    names: SVec<'a, Name>,
    tombstones: [u64; TOMBSTONE_WORDS],
    live_count: u16,
    key: Key,
    dirty: bool,
}

impl<'a> TaskChunk<'a> {
    fn new_in(index: u32, alloc: SharedAlloc<'a>) -> Self {
        Self {
            index,
            names: Vec::new_in(alloc),
            tombstones: [0u64; TOMBSTONE_WORDS],
            live_count: 0,
            key: Key::default(),
            dirty: true,
        }
    }

    /// Zero-based chunk index.
    #[inline]
    pub fn index(&self) -> u32 {
        self.index
    }

    /// Total allocated slots in this chunk (`<= TASK_CHUNK_SIZE`).
    #[inline]
    pub fn count(&self) -> usize {
        self.names.len()
    }

    /// Number of live (non-tombstoned) slots in this chunk.
    #[inline]
    pub fn live_count(&self) -> usize {
        usize::from(self.live_count)
    }

    /// Cached content key (or `Key::default()` if not yet encoded since the last mutation).
    #[inline]
    pub fn key(&self) -> Key {
        self.key
    }

    /// Whether `slot` has its tombstone bit set.
    #[inline]
    pub fn is_tombstoned(&self, slot: usize) -> bool {
        let word_idx = slot / 64;
        let bit_idx = slot % 64;
        self.tombstones
            .get(word_idx)
            .is_some_and(|&word| (word & (1u64 << bit_idx)) != 0)
    }

    #[inline]
    fn set_tombstone(&mut self, slot: usize) {
        let word_idx = slot / 64;
        let bit_idx = slot % 64;
        if let Some(word) = self.tombstones.get_mut(word_idx) {
            *word |= 1u64 << bit_idx;
        }
    }

    #[inline]
    fn clear_tombstone(&mut self, slot: usize) {
        let word_idx = slot / 64;
        let bit_idx = slot % 64;
        if let Some(word) = self.tombstones.get_mut(word_idx) {
            *word &= !(1u64 << bit_idx);
        }
    }

    /// Returns the live `Name` at `slot`, or `None` if `slot` is out of range or tombstoned.
    #[inline]
    pub fn get(&self, slot: usize) -> Option<Name> {
        if slot >= self.names.len() || self.is_tombstoned(slot) {
            return None;
        }
        self.names.get(slot).copied()
    }

    /// Returns the raw `Name` stored at `slot` even if tombstoned (for diagnostics/audit).
    #[inline]
    pub fn raw_name(&self, slot: usize) -> Option<Name> {
        self.names.get(slot).copied()
    }

    /// Encodes this chunk into canonical `BEXT` wire bytes and returns `(content_key, bytes)`.
    pub fn encode<'out>(&self, alloc: SharedAlloc<'out>) -> (Key, SVec<'out, u8>) {
        let cap = TASK_CHUNK_HEAD.saturating_add(self.names.len().saturating_mul(NAME_BYTES));
        let mut out = Vec::with_capacity_in(cap, alloc);
        out.extend_from_slice(TASK_CHUNK_MAGIC);
        out.extend_from_slice(&self.index.to_le_bytes());
        let count_u16 = u16::try_from(self.names.len()).unwrap_or(u16::MAX);
        out.extend_from_slice(&count_u16.to_le_bytes());
        out.extend_from_slice(&self.live_count.to_le_bytes());
        for &word in self.tombstones.iter() {
            out.extend_from_slice(&word.to_le_bytes());
        }
        for &name in self.names.iter() {
            out.push(kind_to_u8(name.kind));
            out.extend_from_slice(&name.subject.0);
        }
        let key = content_key(&out);
        (key, out)
    }

    /// Decodes and validates one `BEXT` chunk record proved by `sealed`.
    pub fn decode(sealed: Sealed<'_>, expected_index: u32, alloc: SharedAlloc<'a>) -> Result<Self, PagesError> {
        let bytes = sealed.bytes();
        if bytes.len() < TASK_CHUNK_HEAD {
            return Err(PagesError::Short {
                page: ROOT_PAGE,
                at: u32::try_from(bytes.len()).unwrap_or(u32::MAX),
            });
        }
        if bytes.get(0..4) != Some(TASK_CHUNK_MAGIC.as_slice()) {
            return Err(PagesError::Magic { page: ROOT_PAGE });
        }
        let idx_bytes = bytes.get(4..8).ok_or(PagesError::Short { page: ROOT_PAGE, at: 4 })?;
        let index = u32::from_le_bytes([
            idx_bytes.first().copied().unwrap_or(0),
            idx_bytes.get(1).copied().unwrap_or(0),
            idx_bytes.get(2).copied().unwrap_or(0),
            idx_bytes.get(3).copied().unwrap_or(0),
        ]);
        if index != expected_index {
            return Err(PagesError::Magic { page: ROOT_PAGE });
        }
        let count_u16 = u16::from_le_bytes([
            bytes.get(8).copied().unwrap_or(0),
            bytes.get(9).copied().unwrap_or(0),
        ]);
        let live_count = u16::from_le_bytes([
            bytes.get(10).copied().unwrap_or(0),
            bytes.get(11).copied().unwrap_or(0),
        ]);
        let count = usize::from(count_u16);
        if count > TASK_CHUNK_SIZE || usize::from(live_count) > count {
            return Err(PagesError::Count { page: ROOT_PAGE, count: u32::from(count_u16) });
        }
        let expected_len = TASK_CHUNK_HEAD.saturating_add(count.saturating_mul(NAME_BYTES));
        if bytes.len() < expected_len {
            return Err(PagesError::Short {
                page: ROOT_PAGE,
                at: u32::try_from(bytes.len()).unwrap_or(u32::MAX),
            });
        }
        if bytes.len() > expected_len {
            return Err(PagesError::Trailing {
                page: ROOT_PAGE,
                at: u32::try_from(expected_len).unwrap_or(u32::MAX),
            });
        }
        let mut tombstones = [0u64; TOMBSTONE_WORDS];
        let mut dead = 0usize;
        for (w, slot_word) in tombstones.iter_mut().enumerate() {
            let off = 12 + w * 8;
            let raw = bytes.get(off..off + 8).ok_or(PagesError::Short {
                page: ROOT_PAGE,
                at: u32::try_from(off).unwrap_or(u32::MAX),
            })?;
            let mut arr = [0u8; 8];
            arr.copy_from_slice(raw);
            let word = u64::from_le_bytes(arr);
            *slot_word = word;
            let base_slot = w * 64;
            if base_slot >= count {
                if word != 0 {
                    return Err(PagesError::Count { page: ROOT_PAGE, count: u32::from(count_u16) });
                }
            } else if base_slot + 64 > count {
                let valid_bits = count - base_slot;
                let mask = (1u64 << valid_bits) - 1;
                if (word & !mask) != 0 {
                    return Err(PagesError::Count { page: ROOT_PAGE, count: u32::from(count_u16) });
                }
                dead = dead.saturating_add(usize::try_from(word.count_ones()).unwrap_or(0));
            } else {
                dead = dead.saturating_add(usize::try_from(word.count_ones()).unwrap_or(0));
            }
        }
        if count.saturating_sub(dead) != usize::from(live_count) {
            return Err(PagesError::Count { page: ROOT_PAGE, count: u32::from(live_count) });
        }
        let mut names = Vec::with_capacity_in(count, alloc);
        let tail = bytes.get(TASK_CHUNK_HEAD..expected_len).unwrap_or(&[]);
        for (i, chunk) in tail.chunks_exact(NAME_BYTES).enumerate() {
            let kind_byte = chunk.first().copied().unwrap_or(0);
            let kind = Kind::from_u8(kind_byte).ok_or(PagesError::Tag {
                page: ROOT_PAGE,
                at: u32::try_from(TASK_CHUNK_HEAD + i * NAME_BYTES).unwrap_or(u32::MAX),
                byte: kind_byte,
            })?;
            let mut subject = [0u8; 32];
            if let Some(src) = chunk.get(1..33) {
                subject.copy_from_slice(src);
            }
            names.push(Name::new(kind, ContentId(subject)));
        }
        Ok(Self {
            index,
            names,
            tombstones,
            live_count,
            key: sealed.key(),
            dirty: false,
        })
    }

    fn clone_in<'out>(&self, alloc: SharedAlloc<'out>) -> TaskChunk<'out> {
        TaskChunk {
            index: self.index,
            names: Vec::from_slice_in(self.names.as_slice(), alloc),
            tombstones: self.tombstones,
            live_count: self.live_count,
            key: self.key,
            dirty: self.dirty,
        }
    }
}

/// Global chunked `Name <-> TaskId(u32)` table (`BEXT`, 4,096 slots per chunk, append-only with
/// tombstone bitset).
pub struct TaskTable<'a> {
    chunks: SVec<'a, TaskChunk<'a>>,
    name_to_id: Map<NameKey, TaskId, DigestState, SharedAlloc<'a>>,
    alloc: SharedAlloc<'a>,
    plant: TaskTablePlant,
}

impl<'a> TaskTable<'a> {
    /// Creates an empty [`TaskTable`] in `alloc`.
    pub fn new_in(alloc: SharedAlloc<'a>) -> Self {
        Self::with_plant_in(TaskTablePlant::None, alloc)
    }

    /// Creates an empty [`TaskTable`] with an explicit [`TaskTablePlant`] for DST controls.
    pub fn with_plant_in(plant: TaskTablePlant, alloc: SharedAlloc<'a>) -> Self {
        Self {
            chunks: Vec::new_in(alloc),
            name_to_id: Map::new(MapOpts { hasher: DigestState, alloc, capacity: None }),
            alloc,
            plant,
        }
    }

    /// Builds a canonical [`TaskTable`] from `names`, sorting and deduplicating strictly ascending
    /// so every builder produces byte-identical `BEXT` chunks (Rule 25).
    pub fn from_names(names: impl IntoIterator<Item = Name>, alloc: SharedAlloc<'a>) -> Result<Self, PagesError> {
        let mut sorted: SVec<'a, Name> = Vec::new_in(alloc);
        for name in names {
            sorted.push(name);
        }
        sorted.sort_unstable();
        sorted.dedup();
        let mut table = Self::new_in(alloc);
        table.name_to_id = Map::new(MapOpts {
            hasher: DigestState,
            alloc,
            capacity: Some(sorted.len()),
        });
        for name in sorted {
            let _ = table.intern(name)?;
        }
        Ok(table)
    }

    /// Sets the planted bug mode (tests only).
    pub fn set_plant(&mut self, plant: TaskTablePlant) {
        self.plant = plant;
    }

    /// Returns the existing live [`TaskId`] for `name`, or appends a new [`TaskId`] into the
    /// active tail chunk (creating a new chunk every [`TASK_CHUNK_SIZE`] tasks).
    pub fn intern(&mut self, name: Name) -> Result<TaskId, PagesError> {
        let key = NameKey(name);
        if let Some(&id) = self.name_to_id.get(&key) {
            return Ok(id);
        }
        // Planted bug for Rule-43 DST control: overwrite an existing tombstoned slot with a
        // different task Name, causing stale TaskId references to silently alias the new task.
        if self.plant == TaskTablePlant::StaleTaskIdReuse {
            for (c_idx, chunk) in self.chunks.iter_mut().enumerate() {
                if usize::from(chunk.live_count) < chunk.names.len() {
                    for slot in 0..chunk.names.len() {
                        if chunk.is_tombstoned(slot) {
                            if let Some(dst) = chunk.names.get_mut(slot) {
                                *dst = name;
                            }
                            chunk.clear_tombstone(slot);
                            chunk.live_count = chunk.live_count.saturating_add(1);
                            chunk.dirty = true;
                            let id = TaskId::from_parts(c_idx, slot)
                                .ok_or(PagesError::Count { page: ROOT_PAGE, count: u32::MAX })?;
                            self.name_to_id.insert(key, id);
                            return Ok(id);
                        }
                    }
                }
            }
        }
        let need_new = self.chunks.last().is_none_or(|c| c.names.len() >= TASK_CHUNK_SIZE);
        if need_new {
            let next_idx = u32::try_from(self.chunks.len())
                .map_err(|_| PagesError::Count { page: ROOT_PAGE, count: u32::MAX })?;
            self.chunks.push(TaskChunk::new_in(next_idx, self.alloc));
        }
        let c_idx = self.chunks.len().saturating_sub(1);
        let chunk = self
            .chunks
            .get_mut(c_idx)
            .ok_or(PagesError::Count { page: ROOT_PAGE, count: u32::MAX })?;
        let slot = chunk.names.len();
        let id = TaskId::from_parts(c_idx, slot)
            .ok_or(PagesError::Count { page: ROOT_PAGE, count: u32::MAX })?;
        chunk.names.push(name);
        chunk.live_count = chunk.live_count.saturating_add(1);
        chunk.dirty = true;
        self.name_to_id.insert(key, id);
        Ok(id)
    }

    /// Marks `name` as tombstoned and removes it from the live lookup map. Its [`TaskId`] slot
    /// remains tombstoned and is never reused for another `Name`.
    pub fn tombstone(&mut self, name: Name) -> Option<TaskId> {
        let key = NameKey(name);
        let id = self.name_to_id.remove(&key)?;
        let c_idx = id.chunk_index();
        let slot = id.slot_index();
        if let Some(chunk) = self.chunks.get_mut(c_idx)
            && !chunk.is_tombstoned(slot)
        {
            chunk.set_tombstone(slot);
            chunk.live_count = chunk.live_count.saturating_sub(1);
            chunk.dirty = true;
        }
        Some(id)
    }

    /// Looks up the live [`TaskId`] of `name` in `O(1)`.
    #[inline]
    pub fn id_of(&self, name: Name) -> Option<TaskId> {
        self.name_to_id.get(&NameKey(name)).copied()
    }

    /// Looks up the live [`Name`] of `id` in `O(1)`. Returns `None` if `id` is out of range or
    /// tombstoned.
    #[inline]
    pub fn name_of(&self, id: TaskId) -> Option<Name> {
        self.chunks.get(id.chunk_index())?.get(id.slot_index())
    }

    /// Looks up the [`Name`] stored at `id` even if tombstoned (for page-placement verification
    /// when a retired task's `TaskId` is still referenced on an untouched page).
    #[inline]
    pub fn raw_name_of(&self, id: TaskId) -> Option<Name> {
        self.chunks.get(id.chunk_index())?.raw_name(id.slot_index())
    }

    /// Whether `id` currently refers to a live (non-tombstoned) task.
    #[inline]
    pub fn is_live(&self, id: TaskId) -> bool {
        self.name_of(id).is_some()
    }

    /// Number of live (non-tombstoned) tasks.
    #[inline]
    pub fn live_count(&self) -> usize {
        self.name_to_id.len()
    }

    /// Total allocated slots across all chunks (live + tombstoned).
    pub fn total_slots(&self) -> usize {
        self.chunks.iter().map(TaskChunk::count).sum()
    }

    /// Number of `BEXT` chunks currently held.
    #[inline]
    pub fn chunk_count(&self) -> usize {
        self.chunks.len()
    }

    /// Borrows all chunks.
    #[inline]
    pub fn chunks(&self) -> &[TaskChunk<'a>] {
        self.chunks.as_slice()
    }

    /// Iterates every live `(TaskId, Name)` in ascending `TaskId` order.
    pub fn iter_live(&self) -> impl Iterator<Item = (TaskId, Name)> + '_ {
        self.chunks.iter().enumerate().flat_map(|(c_idx, chunk)| {
            (0..chunk.names.len()).filter_map(move |slot| {
                let name = chunk.get(slot)?;
                let id = TaskId::from_parts(c_idx, slot)?;
                Some((id, name))
            })
        })
    }

    /// Encodes ONLY dirty chunks (those modified since load or last encode), returning the full
    /// list of chunk keys (in chunk-index order) plus the `(Key, bytes)` puts for dirty chunks.
    pub fn encode_dirty<'out>(
        &mut self,
        alloc: SharedAlloc<'out>,
    ) -> (SVec<'out, Key>, SVec<'out, (Key, SVec<'out, u8>)>) {
        let mut keys = Vec::with_capacity_in(self.chunks.len(), alloc);
        let mut puts = Vec::new_in(alloc);
        for chunk in self.chunks.iter_mut() {
            if chunk.dirty || chunk.key == Key::default() {
                let old_key = chunk.key;
                let (new_key, bytes) = chunk.encode(alloc);
                chunk.key = new_key;
                chunk.dirty = false;
                keys.push(new_key);
                if new_key != old_key {
                    puts.push((new_key, bytes));
                }
            } else {
                keys.push(chunk.key);
            }
        }
        (keys, puts)
    }

    /// Encodes every chunk unconditionally (cold build), returning `(chunk_keys, puts)`.
    pub fn encode_all<'out>(
        &self,
        alloc: SharedAlloc<'out>,
    ) -> (SVec<'out, Key>, SVec<'out, (Key, SVec<'out, u8>)>) {
        let mut keys = Vec::with_capacity_in(self.chunks.len(), alloc);
        let mut puts = Vec::with_capacity_in(self.chunks.len(), alloc);
        for chunk in self.chunks.iter() {
            let (key, bytes) = chunk.encode(alloc);
            keys.push(key);
            puts.push((key, bytes));
        }
        (keys, puts)
    }

    /// Decodes a complete [`TaskTable`] from `chunk_keys` through `get`, validating every chunk
    /// and rejecting duplicate live task names across chunks.
    pub fn decode_all<'g>(
        chunk_keys: &[Key],
        mut get: impl FnMut(Key) -> Got<'g>,
        alloc: SharedAlloc<'a>,
    ) -> Result<Self, PagesError> {
        let mut chunks = Vec::with_capacity_in(chunk_keys.len(), alloc);
        let mut total_live = 0usize;
        for (i, &key) in chunk_keys.iter().enumerate() {
            let expected_idx = u32::try_from(i)
                .map_err(|_| PagesError::Count { page: ROOT_PAGE, count: u32::MAX })?;
            let sealed = get(key)
                .ok_or(PagesError::Missing { page: ROOT_PAGE, key })?
                .map_err(|torn| torn.at(ROOT_PAGE))?;
            let chunk = TaskChunk::decode(sealed, expected_idx, alloc)?;
            total_live = total_live.saturating_add(chunk.live_count());
            chunks.push(chunk);
        }
        let mut name_to_id = Map::new(MapOpts {
            hasher: DigestState,
            alloc,
            capacity: Some(total_live),
        });
        for (c_idx, chunk) in chunks.iter().enumerate() {
            for slot in 0..chunk.names.len() {
                if let Some(name) = chunk.get(slot) {
                    let id = TaskId::from_parts(c_idx, slot)
                        .ok_or(PagesError::Count { page: ROOT_PAGE, count: u32::MAX })?;
                    let key = NameKey(name);
                    if name_to_id.get(&key).is_some() {
                        return Err(PagesError::Unsorted {
                            page: ROOT_PAGE,
                            section: "task table duplicate live name",
                            at: id.0,
                        });
                    }
                    name_to_id.insert(key, id);
                }
            }
        }
        Ok(Self {
            chunks,
            name_to_id,
            alloc,
            plant: TaskTablePlant::None,
        })
    }

    /// Clones this table into `alloc`.
    pub fn clone_in<'out>(&self, alloc: SharedAlloc<'out>) -> TaskTable<'out> {
        let mut chunks = Vec::with_capacity_in(self.chunks.len(), alloc);
        let mut name_to_id = Map::new(MapOpts {
            hasher: DigestState,
            alloc,
            capacity: Some(self.name_to_id.len()),
        });
        for (c_idx, chunk) in self.chunks.iter().enumerate() {
            let cloned = chunk.clone_in(alloc);
            for slot in 0..cloned.names.len() {
                if let Some(name) = cloned.get(slot)
                    && let Some(id) = TaskId::from_parts(c_idx, slot)
                {
                    name_to_id.insert(NameKey(name), id);
                }
            }
            chunks.push(cloned);
        }
        TaskTable {
            chunks,
            name_to_id,
            alloc,
            plant: self.plant,
        }
    }
}
