//! Global chunked `TaskTable` (`BEX2`, 4,096 tasks + 8,192 cells per chunk, append-only with
//! task tombstone bitset) assigning a stable `TaskId(u32)` to every live task `Name` and a stable
//! `CellNo(u32)` to every unique `(TaskId, Cell)` across incremental edits.
//!
//! Eliminates 100% of 33-byte `Name` AND 20-byte `(TaskId, Cell)` per-page dictionary duplication
//! across compact `BEP8` content and `READERS` pages: every page references tasks by global
//! `TaskId(u32)` and cells by global `CellNo(u32)` instead of repeating `names_dict` or
//! `cells_dict` tables on every page.
//!
//! # Wire format (`BEX2`)
//!
//! ```text
//! chunk = "BEX2" | chunk_idx u32 | task_count u16 (<= 4096) | task_live u16 (<= task_count)
//!         | cell_count u16 (<= 8192) | pad u16 (0)
//!         | [if task_count > 0: tombstone_bitset [512 bytes = 64 x u64 LE]]
//!         | task_count x Name (1-byte Kind + 32-byte subject = 33 bytes each)
//!         | cell_count x CompactCell (of_task_id u32 + cell [16] = 20 bytes each)
//! ```
//!
//! # Stability & tombstones
//!
//! Task slots are append-only within a table's lifetime. Retiring a task sets its bit in
//! `tombstone_bitset` and removes its `Name` from the live lookup map, while keeping its
//! `TaskId` permanently tombstoned so no other `Name` can ever alias a stale `TaskId`
//! ([`TaskTablePlant::StaleTaskIdReuse`] plants that exact bug for the DST control).
//! Because a `CellNo` identifies `(TaskId, Cell)` and a retired `TaskId` is never reused,
//! `CellNo` slots are immutable and append-only with zero aliasing risk.
//!
//! On a cold build, tasks are assigned `TaskId(0..N)` in strictly ascending `Name` order and cells
//! are assigned `CellNo(0..M)` in strictly ascending `(TaskId, Cell)` order (Rule 25: deterministic
//! across builders, and contiguous per-definer `CellNo`s maximize delta-varint density). On an
//! incremental edit, only chunks that received new tasks, tombstones, or new cells (`dirty == true`)
//! are re-encoded and put.

use blaze_drive::cells::Cell;
use blaze_drive::key::{Key, Kind, Name, content_key};
use blaze_hash::{DigestKey, DigestState, Map, MapOpts, digest_word, fold_part};
use blaze_id::ContentId;
use blaze_own::{SharedAlloc, Vec};

use crate::engine::{CellId, SVec};
use crate::pages::{Got, PagesError, ROOT_PAGE, Sealed};

/// Magic bytes identifying a `TaskTable` + `CellTable` chunk record (`BEXT` is rejected cleanly).
pub const TASK_CHUNK_MAGIC: &[u8; 4] = b"BEX2";
/// Maximum task slots per `BEX2` chunk (4,096 tasks = ~132 KiB max).
pub const TASK_CHUNK_SIZE: usize = 4_096;
/// Maximum cell slots per `BEX2` chunk (8,192 cells = ~160 KiB max).
pub const CELL_CHUNK_SIZE: usize = 8_192;
/// Number of `u64` words in one chunk's task tombstone bitset (`4096 / 64 = 64`).
pub const TOMBSTONE_WORDS: usize = TASK_CHUNK_SIZE / 64;
/// Fixed header size of one `BEX2` chunk before optional tombstones, tasks, and cells.
pub const TASK_CHUNK_HEAD: usize = 4 + 4 + 2 + 2 + 2 + 2;
const TOMBSTONE_BYTES: usize = TOMBSTONE_WORDS * 8;
const NAME_BYTES: usize = 33;
const COMPACT_CELL_BYTES: usize = 4 + 16;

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

/// Stable 4-byte global identifier of a `(TaskId, Cell)` pair in a [`TaskTable`].
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default)]
pub struct CellNo(pub u32);

impl CellNo {
    /// Index of the [`TaskChunk`] holding this cell (`no / 8192`).
    #[inline]
    pub fn chunk_index(self) -> usize {
        crate::pages::bep7::sat_usize(self.0) / CELL_CHUNK_SIZE
    }

    /// Slot within the [`TaskChunk`] holding this cell (`no % 8192`).
    #[inline]
    pub fn slot_index(self) -> usize {
        crate::pages::bep7::sat_usize(self.0) % CELL_CHUNK_SIZE
    }

    /// Construct a [`CellNo`] from `(chunk_index, slot_index)`, returning `None` on overflow.
    #[inline]
    pub fn from_parts(chunk: usize, slot: usize) -> Option<Self> {
        if slot >= CELL_CHUNK_SIZE {
            return None;
        }
        let raw = chunk.checked_mul(CELL_CHUNK_SIZE)?.checked_add(slot)?;
        crate::pages::bep7::opt_u32(raw).map(CellNo)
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

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct CompactCellKey {
    of: u32,
    cell: Cell,
}

impl DigestKey for CompactCellKey {
    #[inline(always)]
    fn digest_word(&self) -> u64 {
        let (chunks, _) = self.cell.0.as_chunks::<8>();
        let c0 = chunks.first().copied().map_or(0, u64::from_le_bytes);
        let c1 = chunks.get(1).copied().map_or(0, u64::from_le_bytes);
        fold_part(fold_part(u64::from(self.of), c0), c1)
    }
}

/// One chunk of a [`TaskTable`] (`BEX2`): holds up to 4,096 task `Name`s AND up to 8,192
/// `(TaskId, Cell)` definitions.
pub struct TaskChunk<'a> {
    index: u32,
    names: SVec<'a, Name>,
    cells: SVec<'a, (TaskId, Cell)>,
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
            cells: Vec::new_in(alloc),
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

    /// Total allocated task slots in this chunk (`<= TASK_CHUNK_SIZE`).
    #[inline]
    pub fn count(&self) -> usize {
        self.names.len()
    }

    /// Total allocated cell slots in this chunk (`<= CELL_CHUNK_SIZE`).
    #[inline]
    pub fn cell_count(&self) -> usize {
        self.cells.len()
    }

    /// Number of live (non-tombstoned) task slots in this chunk.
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

    /// Returns the `(TaskId, Cell)` stored at cell `slot`.
    #[inline]
    pub fn get_cell(&self, slot: usize) -> Option<(TaskId, Cell)> {
        self.cells.get(slot).copied()
    }

    /// Encodes this chunk into canonical `BEX2` wire bytes and returns `(content_key, bytes)`.
    pub fn encode<'out>(&self, alloc: SharedAlloc<'out>) -> (Key, SVec<'out, u8>) {
        let tomb_bytes = if self.names.is_empty() { 0 } else { TOMBSTONE_BYTES };
        let cap = TASK_CHUNK_HEAD
            .saturating_add(tomb_bytes)
            .saturating_add(self.names.len().saturating_mul(NAME_BYTES))
            .saturating_add(self.cells.len().saturating_mul(COMPACT_CELL_BYTES));
        let mut out = Vec::with_capacity_in(cap, alloc);
        out.extend_from_slice(TASK_CHUNK_MAGIC);
        out.extend_from_slice(&self.index.to_le_bytes());
        let count_u16 = crate::pages::bep7::sat_u16(self.names.len());
        let cell_count_u16 = crate::pages::bep7::sat_u16(self.cells.len());
        out.extend_from_slice(&count_u16.to_le_bytes());
        out.extend_from_slice(&self.live_count.to_le_bytes());
        out.extend_from_slice(&cell_count_u16.to_le_bytes());
        out.extend_from_slice(&0u16.to_le_bytes());
        if !self.names.is_empty() {
            for &word in self.tombstones.iter() {
                out.extend_from_slice(&word.to_le_bytes());
            }
        }
        for &name in self.names.iter() {
            out.push(kind_to_u8(name.kind));
            out.extend_from_slice(&name.subject.0);
        }
        for &(of, cell) in self.cells.iter() {
            out.extend_from_slice(&of.0.to_le_bytes());
            out.extend_from_slice(&cell.0);
        }
        let key = content_key(&out);
        (key, out)
    }

    /// Decodes and validates one `BEX2` chunk record proved by `sealed`.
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
        let cell_count_u16 = u16::from_le_bytes([
            bytes.get(12).copied().unwrap_or(0),
            bytes.get(13).copied().unwrap_or(0),
        ]);
        let pad_u16 = u16::from_le_bytes([
            bytes.get(14).copied().unwrap_or(0),
            bytes.get(15).copied().unwrap_or(0),
        ]);
        if pad_u16 != 0 {
            return Err(PagesError::Tag { page: ROOT_PAGE, at: 14, byte: bytes.get(14).copied().unwrap_or(0) });
        }
        let count = usize::from(count_u16);
        let cell_count = usize::from(cell_count_u16);
        if count > TASK_CHUNK_SIZE || usize::from(live_count) > count {
            return Err(PagesError::Count { page: ROOT_PAGE, count: u32::from(count_u16) });
        }
        if cell_count > CELL_CHUNK_SIZE {
            return Err(PagesError::Count { page: ROOT_PAGE, count: u32::from(cell_count_u16) });
        }
        let tomb_bytes = if count == 0 { 0 } else { TOMBSTONE_BYTES };
        let names_off = TASK_CHUNK_HEAD.saturating_add(tomb_bytes);
        let cells_off = names_off.saturating_add(count.saturating_mul(NAME_BYTES));
        let expected_len = cells_off.saturating_add(cell_count.saturating_mul(COMPACT_CELL_BYTES));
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
        if count > 0 {
            for (w, slot_word) in tombstones.iter_mut().enumerate() {
                let off = TASK_CHUNK_HEAD + w * 8;
                let raw = bytes.get(off..off + 8).ok_or(PagesError::Short {
                    page: ROOT_PAGE,
                    at: crate::pages::bep7::sat_u32(off),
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
                    dead = dead.saturating_add(crate::pages::bep7::sat_usize(word.count_ones()));
                } else {
                    dead = dead.saturating_add(crate::pages::bep7::sat_usize(word.count_ones()));
                }
            }
        }
        if count.saturating_sub(dead) != usize::from(live_count) {
            return Err(PagesError::Count { page: ROOT_PAGE, count: u32::from(live_count) });
        }
        let mut names = Vec::with_capacity_in(count, alloc);
        let names_tail = bytes.get(names_off..cells_off).unwrap_or(&[]);
        for (i, chunk) in names_tail.chunks_exact(NAME_BYTES).enumerate() {
            let kind_byte = chunk.first().copied().unwrap_or(0);
            let kind = Kind::from_u8(kind_byte).ok_or(PagesError::Tag {
                page: ROOT_PAGE,
                at: crate::pages::bep7::sat_u32(names_off + i * NAME_BYTES),
                byte: kind_byte,
            })?;
            let mut subject = [0u8; 32];
            if let Some(src) = chunk.get(1..33) {
                subject.copy_from_slice(src);
            }
            names.push(Name::new(kind, ContentId(subject)));
        }
        let mut cells = Vec::with_capacity_in(cell_count, alloc);
        let cells_tail = bytes.get(cells_off..expected_len).unwrap_or(&[]);
        for chunk in cells_tail.chunks_exact(COMPACT_CELL_BYTES) {
            let of = u32::from_le_bytes([
                chunk.first().copied().unwrap_or(0),
                chunk.get(1).copied().unwrap_or(0),
                chunk.get(2).copied().unwrap_or(0),
                chunk.get(3).copied().unwrap_or(0),
            ]);
            let mut c = [0u8; 16];
            if let Some(src) = chunk.get(4..20) {
                c.copy_from_slice(src);
            }
            cells.push((TaskId(of), Cell(c)));
        }
        Ok(Self {
            index,
            names,
            cells,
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
            cells: Vec::from_slice_in(self.cells.as_slice(), alloc),
            tombstones: self.tombstones,
            live_count: self.live_count,
            key: self.key,
            dirty: self.dirty,
        }
    }
}

/// Global chunked `Name <-> TaskId(u32)` and `(TaskId, Cell) <-> CellNo(u32)` table (`BEX2`,
/// 4,096 task slots + 8,192 cell slots per chunk, append-only with task tombstone bitset).
pub struct TaskTable<'a> {
    chunks: SVec<'a, TaskChunk<'a>>,
    /// Number of leading chunks that hold at least one task (`0..=chunks.len()`).
    task_chunks_len: usize,
    /// Number of leading chunks that hold at least one cell (`0..=chunks.len()`).
    cell_chunks_len: usize,
    name_to_id: Map<NameKey, TaskId, DigestState, SharedAlloc<'a>>,
    cell_to_no: Map<CompactCellKey, CellNo, DigestState, SharedAlloc<'a>>,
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
            task_chunks_len: 0,
            cell_chunks_len: 0,
            name_to_id: Map::new(MapOpts { hasher: DigestState, alloc, capacity: None }),
            cell_to_no: Map::new(MapOpts { hasher: DigestState, alloc, capacity: None }),
            alloc,
            plant,
        }
    }

    /// Builds a canonical [`TaskTable`] from `names`, sorting and deduplicating strictly ascending
    /// so every builder produces byte-identical `BEX2` chunks (Rule 25).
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

    /// Reserves hash map capacity for upcoming task and cell insertions.
    pub fn reserve(&mut self, extra_tasks: usize, extra_cells: usize) {
        if extra_tasks > 0 {
            let need = self.name_to_id.len().saturating_add(extra_tasks);
            if self.name_to_id.is_empty() {
                self.name_to_id = Map::new(MapOpts {
                    hasher: DigestState,
                    alloc: self.alloc,
                    capacity: Some(need),
                });
            }
        }
        if extra_cells > 0 {
            let need = self.cell_to_no.len().saturating_add(extra_cells);
            if self.cell_to_no.is_empty() {
                self.cell_to_no = Map::new(MapOpts {
                    hasher: DigestState,
                    alloc: self.alloc,
                    capacity: Some(need),
                });
            }
        }
    }

    /// Returns the existing live [`TaskId`] for `name`, or appends a new [`TaskId`] into the
    /// active task tail chunk (creating a new chunk every [`TASK_CHUNK_SIZE`] tasks).
    pub fn intern(&mut self, name: Name) -> Result<TaskId, PagesError> {
        let key = NameKey(name);
        if let Some(&id) = self.name_to_id.get(&key) {
            return Ok(id);
        }
        // Planted bug for Rule-43 DST control: overwrite an existing tombstoned slot with a
        // different task Name, causing stale TaskId references to silently alias the new task.
        if self.plant == TaskTablePlant::StaleTaskIdReuse {
            for (c_idx, chunk) in self.chunks.iter_mut().take(self.task_chunks_len).enumerate() {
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
        let need_next_chunk = self.task_chunks_len == 0
            || self
                .chunks
                .get(self.task_chunks_len - 1)
                .is_none_or(|c| c.names.len() >= TASK_CHUNK_SIZE);
        if need_next_chunk {
            let target_c = self.task_chunks_len;
            if target_c == self.chunks.len() {
                let next_idx = u32::try_from(target_c)
                    .map_err(|_| PagesError::Count { page: ROOT_PAGE, count: u32::MAX })?;
                self.chunks.push(TaskChunk::new_in(next_idx, self.alloc));
            }
            self.task_chunks_len = target_c + 1;
        }
        let c_idx = self.task_chunks_len - 1;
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

    /// Returns the existing [`CellNo`] for `(of, cell)`, or appends a new [`CellNo`] into the
    /// active cell tail chunk (creating a new chunk every [`CELL_CHUNK_SIZE`] cells).
    pub fn intern_cell_parts(&mut self, of: TaskId, cell: Cell) -> Result<CellNo, PagesError> {
        let key = CompactCellKey { of: of.0, cell };
        if let Some(&cno) = self.cell_to_no.get(&key) {
            return Ok(cno);
        }
        let need_next_chunk = self.cell_chunks_len == 0
            || self
                .chunks
                .get(self.cell_chunks_len - 1)
                .is_none_or(|c| c.cells.len() >= CELL_CHUNK_SIZE);
        if need_next_chunk {
            let target_c = self.cell_chunks_len;
            if target_c == self.chunks.len() {
                let next_idx = u32::try_from(target_c)
                    .map_err(|_| PagesError::Count { page: ROOT_PAGE, count: u32::MAX })?;
                self.chunks.push(TaskChunk::new_in(next_idx, self.alloc));
            }
            self.cell_chunks_len = target_c + 1;
        }
        let c_idx = self.cell_chunks_len - 1;
        let chunk = self
            .chunks
            .get_mut(c_idx)
            .ok_or(PagesError::Count { page: ROOT_PAGE, count: u32::MAX })?;
        let slot = chunk.cells.len();
        let cno = CellNo::from_parts(c_idx, slot)
            .ok_or(PagesError::Count { page: ROOT_PAGE, count: u32::MAX })?;
        chunk.cells.push((of, cell));
        chunk.dirty = true;
        self.cell_to_no.insert(key, cno);
        Ok(cno)
    }

    /// Interns `cid.of` (if not already present) and `(of_tid, cid.cell)` into the global table.
    pub fn intern_cell(&mut self, cid: CellId) -> Result<CellNo, PagesError> {
        let of = self.intern(cid.of)?;
        self.intern_cell_parts(of, cid.cell)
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

    /// Looks up the global [`CellNo`] of `(of, cell)` in `O(1)`.
    #[inline]
    pub fn cell_no_of_parts(&self, of: TaskId, cell: Cell) -> Option<CellNo> {
        self.cell_to_no.get(&CompactCellKey { of: of.0, cell }).copied()
    }

    /// Looks up the global [`CellNo`] of `cid` in `O(1)` (returns `None` if `cid.of` is not live
    /// or the cell has never been interned).
    #[inline]
    pub fn cell_no_of(&self, cid: &CellId) -> Option<CellNo> {
        let of = self.id_of(cid.of)?;
        self.cell_no_of_parts(of, cid.cell)
    }

    /// Looks up the `(TaskId, Cell)` stored at `cno` in `O(1)`.
    #[inline]
    pub fn cell_parts_of(&self, cno: CellNo) -> Option<(TaskId, Cell)> {
        self.chunks.get(cno.chunk_index())?.get_cell(cno.slot_index())
    }

    /// Looks up the [`CellId`] of `cno` in `O(1)`, returning `None` if `cno` is out of range or
    /// its defining task has been tombstoned.
    #[inline]
    pub fn cell_id_of(&self, cno: CellNo) -> Option<CellId> {
        let (of, cell) = self.cell_parts_of(cno)?;
        Some(CellId { of: self.name_of(of)?, cell })
    }

    /// Looks up the [`CellId`] of `cno` in `O(1)` even if its defining task has been tombstoned
    /// (for page-placement verification and unchanged-entry decode).
    #[inline]
    pub fn raw_cell_id_of(&self, cno: CellNo) -> Option<CellId> {
        let (of, cell) = self.cell_parts_of(cno)?;
        Some(CellId { of: self.raw_name_of(of)?, cell })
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

    /// Total number of interned global cells.
    #[inline]
    pub fn cell_count(&self) -> usize {
        self.cell_to_no.len()
    }

    /// Total allocated task slots across all chunks (live + tombstoned).
    pub fn total_slots(&self) -> usize {
        self.chunks.iter().map(TaskChunk::count).sum()
    }

    /// Number of `BEX2` chunks currently held.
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
        self.chunks.iter().take(self.task_chunks_len).enumerate().flat_map(|(c_idx, chunk)| {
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

    /// Decodes a complete [`TaskTable`] from `chunk_keys` through `get`, validating every chunk,
    /// dense chunk packing, cell definer bounds, and rejecting duplicate live names or cells.
    pub fn decode_all<'g>(
        chunk_keys: &[Key],
        mut get: impl FnMut(Key) -> Got<'g>,
        alloc: SharedAlloc<'a>,
    ) -> Result<Self, PagesError> {
        let mut chunks = Vec::with_capacity_in(chunk_keys.len(), alloc);
        let mut total_live = 0usize;
        let mut total_cells = 0usize;
        let mut task_chunks_len = 0usize;
        let mut cell_chunks_len = 0usize;
        let mut tasks_closed = false;
        let mut cells_closed = false;
        for (i, &key) in chunk_keys.iter().enumerate() {
            let expected_idx = u32::try_from(i)
                .map_err(|_| PagesError::Count { page: ROOT_PAGE, count: u32::MAX })?;
            let sealed = get(key)
                .ok_or(PagesError::Missing { page: ROOT_PAGE, key })?
                .map_err(|torn| torn.at(ROOT_PAGE))?;
            let chunk = TaskChunk::decode(sealed, expected_idx, alloc)?;
            if chunk.names.is_empty() {
                tasks_closed = true;
            } else {
                if tasks_closed {
                    return Err(PagesError::Count {
                        page: ROOT_PAGE,
                        count: crate::pages::bep7::sat_u32(chunk.names.len()),
                    });
                }
                if chunk.names.len() < TASK_CHUNK_SIZE {
                    tasks_closed = true;
                }
                task_chunks_len = i + 1;
            }
            if chunk.cells.is_empty() {
                cells_closed = true;
            } else {
                if cells_closed {
                    return Err(PagesError::Count {
                        page: ROOT_PAGE,
                        count: crate::pages::bep7::sat_u32(chunk.cells.len()),
                    });
                }
                if chunk.cells.len() < CELL_CHUNK_SIZE {
                    cells_closed = true;
                }
                cell_chunks_len = i + 1;
            }
            total_live = total_live.saturating_add(chunk.live_count());
            total_cells = total_cells.saturating_add(chunk.cells.len());
            chunks.push(chunk);
        }
        let mut name_to_id = Map::new(MapOpts {
            hasher: DigestState,
            alloc,
            capacity: Some(total_live),
        });
        for (c_idx, chunk) in chunks.iter().take(task_chunks_len).enumerate() {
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
        let mut cell_to_no = Map::new(MapOpts {
            hasher: DigestState,
            alloc,
            capacity: Some(total_cells),
        });
        for (c_idx, chunk) in chunks.iter().take(cell_chunks_len).enumerate() {
            for (slot, &(of, cell)) in chunk.cells.iter().enumerate() {
                if chunks
                    .get(of.chunk_index())
                    .and_then(|tc| tc.raw_name(of.slot_index()))
                    .is_none()
                {
                    return Err(PagesError::Count { page: ROOT_PAGE, count: of.0 });
                }
                let cno = CellNo::from_parts(c_idx, slot)
                    .ok_or(PagesError::Count { page: ROOT_PAGE, count: u32::MAX })?;
                let key = CompactCellKey { of: of.0, cell };
                if cell_to_no.get(&key).is_some() {
                    return Err(PagesError::Unsorted {
                        page: ROOT_PAGE,
                        section: "task table duplicate cell",
                        at: cno.0,
                    });
                }
                cell_to_no.insert(key, cno);
            }
        }
        Ok(Self {
            chunks,
            task_chunks_len,
            cell_chunks_len,
            name_to_id,
            cell_to_no,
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
        let mut cell_to_no = Map::new(MapOpts {
            hasher: DigestState,
            alloc,
            capacity: Some(self.cell_to_no.len()),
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
            for (slot, &(of, cell)) in cloned.cells.iter().enumerate() {
                if let Some(cno) = CellNo::from_parts(c_idx, slot) {
                    cell_to_no.insert(CompactCellKey { of: of.0, cell }, cno);
                }
            }
            chunks.push(cloned);
        }
        TaskTable {
            chunks,
            task_chunks_len: self.task_chunks_len,
            cell_chunks_len: self.cell_chunks_len,
            name_to_id,
            cell_to_no,
            alloc,
            plant: self.plant,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Previous persisted `TaskTable` chunk magic (`BEXT`) is rejected cleanly (rule 26 / `layouts.txt`).
    #[test]
    fn previous_task_chunk_magic_bext_is_rejected() {
        let alloc = blaze_own::testing::heap().shared();
        let mut old: SVec<'_, u8> = Vec::with_capacity_in(524, alloc);
        old.extend_from_slice(b"BEXT");
        old.extend_from_slice(&[0u8; 520]);
        let key = content_key(&old);
        let sealed = Sealed::hashed(key, &old).expect("hashed");
        assert_eq!(
            TaskChunk::decode(sealed, 0, alloc).err(),
            Some(PagesError::Magic { page: ROOT_PAGE }),
            "previous BEXT chunk magic must be refused cleanly"
        );
    }

    /// Global `CellNo` chunking spans multiple `BEX2` chunks (> 8,192 cells), keeps small
    /// workspaces in 1 chunk, and round-trips deterministically.
    #[test]
    fn cell_table_multi_chunk_round_trip() {
        let alloc = blaze_own::testing::heap().shared();
        let mut table = TaskTable::new_in(alloc);
        let mut subjects = [0u8; 32];
        subjects[0] = 1;
        let t0 = Name::new(Kind::BodyCheck, ContentId(subjects));
        let tid0 = table.intern(t0).expect("intern t0");
        assert_eq!(table.chunk_count(), 1);
        for i in 0u32..8_300 {
            let mut raw = [0u8; 16];
            raw[..4].copy_from_slice(&i.to_le_bytes());
            let cno = table.intern_cell_parts(tid0, Cell(raw)).expect("intern cell");
            assert_eq!(cno.0, i);
        }
        assert_eq!(table.chunk_count(), 2, "8,300 cells spans 2 BEX2 chunks (8,192 + 108)");
        let (keys, puts) = table.encode_dirty(alloc);
        assert_eq!(keys.len(), 2);
        assert_eq!(puts.len(), 2);
        let decoded = TaskTable::decode_all(
            &keys,
            |k| {
                puts.iter()
                    .find(|(pk, _)| *pk == k)
                    .map(|(_, b)| Sealed::hashed(k, b))
            },
            alloc,
        )
        .expect("decode_all BEX2");
        assert_eq!(decoded.live_count(), 1);
        assert_eq!(decoded.cell_count(), 8_300);
        assert_eq!(decoded.cell_id_of(CellNo(8_299)), table.cell_id_of(CellNo(8_299)));
    }
}
