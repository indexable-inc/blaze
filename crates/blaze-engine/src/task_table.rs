//! Global chunked `TaskTable` (`BEX2`, 4,096 tasks + 8,192 cells per chunk, append-only with
//! task tombstone bitset) assigning a stable `TaskId(u32)` to every live task `Name` and a stable
//! `CellNo(u32)` to every unique `(TaskId, Cell)` across incremental edits.
//!
//! Eliminates 100% of 33-byte `Name` AND 20-byte `(TaskId, Cell)` per-page dictionary duplication
//! across compact `BEP9` content and `READERS` pages: every page references tasks by global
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
use blaze_drive::key::{KINDS, Key, Kind, Name, content_key};
use blaze_hash::{DigestKey, DigestState, Map, MapOpts};
use blaze_hash::hash_map::Entry;
use blaze_id::ContentId;
use blaze_own::brand::{replace_linear, swap_linear, take_option};
use blaze_own::cap::Vec as CapVec;
use blaze_own::{DropWith, LinearGuard, SharedAlloc, Vec};

use crate::engine::{CellId, SVec};
use crate::pages::{Got, PagesError, ROOT_PAGE, Sealed};
use crate::readers::NameKey;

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

fn chunk_field<const N: usize>(bytes: &[u8], at: usize) -> Result<[u8; N], PagesError> {
    let short = || PagesError::Short { page: ROOT_PAGE, at: crate::pages::bep7::sat_u32(at) };
    let end = at.checked_add(N).ok_or_else(short)?;
    let mut field = [0; N];
    field.copy_from_slice(bytes.get(at..end).ok_or_else(short)?);
    Ok(field)
}

/// Stable 4-byte global identifier of a task `Name` in a [`TaskTable`].
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug, Default)]
pub struct TaskId(pub u32);

impl TaskId {
    /// Index of the [`TaskChunk`] holding this id (`id / 4096`).
    #[inline]
    pub fn chunk_index(self) -> usize {
        crate::pages::bep7::sat_usize(self.0) / TASK_CHUNK_SIZE
    }

    /// Slot within the [`TaskChunk`] holding this id (`id % 4096`).
    #[inline]
    pub fn slot_index(self) -> usize {
        crate::pages::bep7::sat_usize(self.0) % TASK_CHUNK_SIZE
    }

    /// Construct a [`TaskId`] from `(chunk_index, slot_index)`, returning `None` on overflow.
    #[inline]
    pub fn from_parts(chunk: usize, slot: usize) -> Option<Self> {
        if slot >= TASK_CHUNK_SIZE {
            return None;
        }
        let raw = chunk.checked_mul(TASK_CHUNK_SIZE)?.checked_add(slot)?;
        crate::pages::bep7::opt_u32(raw).map(TaskId)
    }
}

/// Stable 4-byte global identifier of a `(TaskId, Cell)` pair in a [`TaskTable`].
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug, Default)]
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

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct CompactCellKey {
    of: u32,
    cell: Cell,
}

impl DigestKey for CompactCellKey {
    #[inline(always)]
    fn digest_word(&self) -> u64 {
        crate::cell_table::fold_words(u64::from(self.of), &self.cell.0)
    }
}

/// One chunk of a [`TaskTable`] (`BEX2`): holds up to 4,096 task `Name`s AND up to 8,192
/// `(TaskId, Cell)` definitions.
pub struct TaskChunk<'a> {
    index: u32,
    alloc: SharedAlloc<'a>,
    names: CapVec<Name>,
    cells: CapVec<(TaskId, Cell)>,
    tombstones: [u64; TOMBSTONE_WORDS],
    live_count: u16,
    key: Key,
    dirty: bool,
}

// A decoded chunk can outlive its table. Both columns use the chunk's one handle.
impl Drop for TaskChunk<'_> {
    fn drop(&mut self) {
        with alloc = self.alloc.local() {
            self.names.clear_and_free();
            self.cells.clear_and_free();
        }
    }
}

impl<'a> TaskChunk<'a> {
    fn new_in(index: u32, alloc: SharedAlloc<'a>) -> Self {
        Self {
            index,
            alloc,
            names: CapVec::new(),
            cells: CapVec::new(),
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

    /// Last encoded key for comparison on write, even if the chunk has since changed.
    #[inline]
    pub fn key(&self) -> Key {
        self.key
    }

    /// Only an unchanged chunk can prove its current contents by the cached key.
    pub(crate) fn current_key(&self) -> Option<Key> {
        (!self.dirty).then_some(self.key)
    }

    /// Whether `slot` has its tombstone bit set.
    #[inline]
    pub fn is_tombstoned(&self, slot: usize) -> bool {
        let word_idx = slot / 64;
        let bit_idx = slot % 64;
        self.tombstones
            .get(word_idx)
            .map_or(false, |&word| (word & (1u64 << bit_idx)) != 0)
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
    pub fn encode<'out>(&self, alloc: SharedAlloc<'out>) -> Result<(Key, SVec<'out, u8>), PagesError> {
        let tomb_bytes = if self.names.is_empty() { 0 } else { TOMBSTONE_BYTES };
        let cap = TASK_CHUNK_HEAD
            .saturating_add(tomb_bytes)
            .saturating_add(self.names.len().saturating_mul(NAME_BYTES))
            .saturating_add(self.cells.len().saturating_mul(COMPACT_CELL_BYTES));
        let mut out = Vec::try_with_capacity_in(cap, alloc)
            .map_err(|why| PagesError::allocation(ROOT_PAGE, "task chunk bytes", why))?;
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
            out.push(name.kind.wire_byte());
            out.extend_from_slice(&name.subject.0);
        }
        for &(of, cell) in self.cells.iter() {
            out.extend_from_slice(&of.0.to_le_bytes());
            out.extend_from_slice(&cell.0);
        }
        let key = content_key(&out);
        Ok((key, out))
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
        let index = u32::from_le_bytes(chunk_field(bytes, 4)?);
        if index != expected_index {
            return Err(PagesError::Magic { page: ROOT_PAGE });
        }
        let count_u16 = u16::from_le_bytes(chunk_field(bytes, 8)?);
        let live_count = u16::from_le_bytes(chunk_field(bytes, 10)?);
        let cell_count_u16 = u16::from_le_bytes(chunk_field(bytes, 12)?);
        for offset in [14u8, 15] {
            let at = u32::from(offset);
            let byte = *bytes.get(usize::from(offset)).ok_or(PagesError::Short { page: ROOT_PAGE, at })?;
            if byte != 0 {
                return Err(PagesError::Tag { page: ROOT_PAGE, at, byte });
            }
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
                let word = u64::from_le_bytes(chunk_field(bytes, off)?);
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
        let mut chunk = Self::new_in(index, alloc);
        with alloc = alloc.local() { chunk.names.try_reserve_exact(count).map_err(|why| PagesError::allocation(ROOT_PAGE, "decoded names", why))?; }
        for at in (names_off..cells_off).step_by(NAME_BYTES) {
            let [kind_byte] = chunk_field::<1>(bytes, at)?;
            let kind = Kind::from_wire_byte(kind_byte).ok_or(PagesError::Tag {
                page: ROOT_PAGE,
                at: crate::pages::bep7::sat_u32(at),
                byte: kind_byte,
            })?;
            let subject = chunk_field(bytes, at.saturating_add(1))?;
            with alloc = alloc.local() { chunk.names.push(Name::new(kind, ContentId(subject))); }
        }
        with alloc = alloc.local() { chunk.cells.try_reserve_exact(cell_count).map_err(|why| PagesError::allocation(ROOT_PAGE, "decoded cells", why))?; }
        for at in (cells_off..expected_len).step_by(COMPACT_CELL_BYTES) {
            let of = u32::from_le_bytes(chunk_field(bytes, at)?);
            let c = chunk_field(bytes, at.saturating_add(4))?;
            with alloc = alloc.local() { chunk.cells.push((TaskId(of), Cell(c))); }
        }
        chunk.tombstones = tombstones;
        chunk.live_count = live_count;
        chunk.key = sealed.key();
        chunk.dirty = false;
        Ok(chunk)
    }

    fn clone_in<'out>(&self, alloc: SharedAlloc<'out>) -> TaskChunk<'out> {
        let mut chunk = TaskChunk::new_in(self.index, alloc);
        with alloc = alloc.local() {
            chunk.names.extend_from_slice(self.names.as_slice());
            chunk.cells.extend_from_slice(self.cells.as_slice());
        }
        chunk.tombstones = self.tombstones;
        chunk.live_count = self.live_count;
        chunk.key = self.key;
        chunk.dirty = self.dirty;
        chunk
    }
}

/// Maximum radix prefix bit count per `Kind` in the sorted-prefix task index (`1 << 20` buckets).
const MAX_NAME_BUCKET_BITS: u32 = 20;
/// Maximum task slice length scanned linearly before switching to binary search.
const LINEAR_TASK_SCAN_MAX: usize = 8;
/// Maximum per-task cell slice length scanned linearly before switching to binary search.
const LINEAR_CELL_SCAN_MAX: usize = 12;

/// Per-`Kind` range and radix-bucket directory header covering the sorted task prefix
/// `TaskId(0..sorted_tasks)`.
#[derive(Clone, Copy, Default)]
struct KindIndex {
    /// First `TaskId` of this `Kind` in `0..sorted_tasks`.
    start: u32,
    /// Exclusive end `TaskId` of this `Kind` in `0..sorted_tasks`.
    end: u32,
    /// Start offset into [`TaskTable::name_buckets`] when `bits > 0` (`(1 << bits) + 1` entries).
    bucket_off: u32,
    /// Leading prefix bit count (`0` means search `[start..end)` directly; `1..=20` indexes
    /// `name_buckets` by the top `bits` of `subject[0..4]` big-endian).
    bits: u8,
}

#[inline(always)]
fn subject_prefix32(subject: &[u8; 32]) -> u32 {
    let [a, b, c, d, ..] = *subject;
    u32::from_be_bytes([a, b, c, d])
}

#[inline]
fn bucket_bits_for_count(count: u32) -> u8 {
    if count <= 16 {
        return 0;
    }
    let target = (count / 4).max(1);
    let mut bits = 1u8;
    while u32::from(bits) < MAX_NAME_BUCKET_BITS && (1u32 << bits) <= target {
        bits += 1;
    }
    bits
}

/// Builds per-`Kind` radix bucket offsets over the strictly ascending task prefix
/// `0..sorted_tasks` in `chunks`.
fn build_name_index_from_chunks<'a>(
    chunks: &[TaskChunk<'a>],
    sorted_tasks: u32,
    kind_counts: &[u32; KINDS],
    alloc: SharedAlloc<'a>,
) -> Result<([KindIndex; KINDS], CapVec<u32>), PagesError> {
    let mut kind_index = [KindIndex::default(); KINDS];
    if sorted_tasks == 0 {
        return Ok((kind_index, CapVec::new()));
    }
    let mut cursor = 0u32;
    let mut total_buckets = 0usize;
    for (k, &count) in kind_counts.iter().enumerate() {
        let start = cursor;
        let end = cursor.saturating_add(count);
        cursor = end;
        let bits = bucket_bits_for_count(count);
        let bucket_off = crate::pages::bep7::sat_u32(total_buckets);
        if bits > 0 {
            let num_buckets = 1usize << usize::from(bits);
            total_buckets = total_buckets.saturating_add(num_buckets.saturating_add(1));
        }
        if let Some(meta) = kind_index.get_mut(k) {
            *meta = KindIndex { start, end, bucket_off, bits };
        }
    }
    if total_buckets == 0 {
        return Ok((kind_index, CapVec::new()));
    }
    let mut name_buckets = with alloc = alloc.local() { CapVec::try_from_elem(0u32, total_buckets) }
        .map_err(|why| PagesError::allocation(ROOT_PAGE, "name buckets", why))?;
    for meta in kind_index.iter() {
        if meta.bits == 0 || meta.start >= meta.end {
            continue;
        }
        let shift = 32u32.saturating_sub(u32::from(meta.bits));
        let num_buckets = 1usize << usize::from(meta.bits);
        let base_off = crate::pages::bep7::sat_usize(meta.bucket_off);
        let mut cur_b = 0usize;
        let mut tid = meta.start;
        while tid < meta.end {
            let c_idx = crate::pages::bep7::sat_usize(tid) / TASK_CHUNK_SIZE;
            let slot_lo = crate::pages::bep7::sat_usize(tid) % TASK_CHUNK_SIZE;
            let rem = crate::pages::bep7::sat_usize(meta.end.saturating_sub(tid));
            let take = rem.min(TASK_CHUNK_SIZE.saturating_sub(slot_lo));
            let slice = chunks
                .get(c_idx)
                .and_then(|c| c.names.get(slot_lo..slot_lo.saturating_add(take)))
                .unwrap_or(&[]);
            for (rel, name) in slice.iter().enumerate() {
                let cur_tid = tid.saturating_add(crate::pages::bep7::sat_u32(rel));
                let b = crate::pages::bep7::sat_usize(subject_prefix32(&name.subject.0) >> shift);
                while cur_b <= b {
                    if let Some(dst) = name_buckets.get_mut(base_off.saturating_add(cur_b)) {
                        *dst = cur_tid;
                    }
                    cur_b = cur_b.saturating_add(1);
                }
            }
            tid = tid.saturating_add(crate::pages::bep7::sat_u32(slice.len().max(1)));
        }
        while cur_b <= num_buckets {
            if let Some(dst) = name_buckets.get_mut(base_off.saturating_add(cur_b)) {
                *dst = meta.end;
            }
            cur_b = cur_b.saturating_add(1);
        }
    }
    Ok((kind_index, name_buckets))
}

/// Builds CSR per-`TaskId` offsets over the strictly ascending `(TaskId, Cell)` prefix
/// `0..sorted_cells` in `chunks`.
fn build_cell_offsets_from_chunks<'a>(
    chunks: &[TaskChunk<'a>],
    sorted_cells: u32,
    max_tid: u32,
    alloc: SharedAlloc<'a>,
) -> Result<CapVec<u32>, PagesError> {
    if sorted_cells == 0 {
        return Ok(CapVec::new());
    }
    let offset_tasks = crate::pages::bep7::sat_usize(max_tid).saturating_add(1);
    let mut offsets = with alloc = alloc.local() { CapVec::try_from_elem(0u32, offset_tasks.saturating_add(1)) }
        .map_err(|why| PagesError::allocation(ROOT_PAGE, "cell offsets", why))?;
    let mut cur_t = 0usize;
    let mut cno = 0u32;
    while cno < sorted_cells {
        let c_idx = crate::pages::bep7::sat_usize(cno) / CELL_CHUNK_SIZE;
        let rem = crate::pages::bep7::sat_usize(sorted_cells.saturating_sub(cno));
        let take = rem.min(CELL_CHUNK_SIZE);
        let slice = chunks
            .get(c_idx)
            .and_then(|c| c.cells.get(..take.min(c.cells.len())))
            .unwrap_or(&[]);
        for (rel, &(of, _)) in slice.iter().enumerate() {
            let cur_cno = cno.saturating_add(crate::pages::bep7::sat_u32(rel));
            let t = crate::pages::bep7::sat_usize(of.0);
            while cur_t <= t {
                if let Some(dst) = offsets.get_mut(cur_t) {
                    *dst = cur_cno;
                }
                cur_t = cur_t.saturating_add(1);
            }
        }
        cno = cno.saturating_add(crate::pages::bep7::sat_u32(slice.len().max(1)));
    }
    while cur_t <= offset_tasks {
        if let Some(dst) = offsets.get_mut(cur_t) {
            *dst = sorted_cells;
        }
        cur_t = cur_t.saturating_add(1);
    }
    Ok(offsets)
}

struct ChunkTail {
    index: usize,
    names: usize,
    cells: usize,
    live: u16,
    dirty: bool,
}

/// The two append streams may advance into chunks already occupied by the other.
/// Keep their original lengths and log individual overwrites separately.
struct EditBase<'a> {
    chunks: usize,
    task_chunks: usize,
    cell_chunks: usize,
    sorted_live: u32,
    demoted: Option<(u32, [KindIndex; KINDS], CapVec<u32>)>,
    tails: CapVec<ChunkTail>,
    slots: CapVec<(TaskId, Name, bool)>,
    names: Map<NameKey, TaskId, DigestState, SharedAlloc<'a>>,
    cells: Map<CompactCellKey, CellNo, DigestState, SharedAlloc<'a>>,
    retired: CapVec<NameKey>,
}

impl Drop for EditBase<'_> {
    fn drop(&mut self) {
        // Both map generations use the table's allocator, including after a swap.
        with alloc = self.names.allocator().local() {
            self.tails.clear_and_free();
            self.slots.clear_and_free();
            self.retired.clear_and_free();
            if let Some((_, _, buckets)) = take_option(&mut self.demoted) {
                buckets.free();
            }
        }
    }
}

impl EditBase<'_> {
    fn save_tail(&mut self, index: usize, chunk: &TaskChunk<'_>) -> Result<(), PagesError> {
        if index < self.chunks && self.tails.last().map_or(true, |tail| tail.index != index) {
            let tail = ChunkTail {
                index,
                names: chunk.count(),
                cells: chunk.cell_count(),
                live: chunk.live_count,
                dirty: chunk.dirty,
            };
            with alloc = self.names.allocator().local() {
                self.tails.try_push(tail).map_err(|r| PagesError::allocation(ROOT_PAGE, "task edit tail", r.why))?;
            }
        }
        Ok(())
    }

    fn save_slot(&mut self, id: TaskId, chunk: &TaskChunk<'_>) -> Result<(), PagesError> {
        self.save_tail(id.chunk_index(), chunk)?;
        let slot = id.slot_index();
        if let Some(&name) = chunk.names.get(slot) {
            with alloc = self.names.allocator().local() {
                self.slots.try_push((id, name, chunk.is_tombstoned(slot)))
                    .map_err(|r| PagesError::allocation(ROOT_PAGE, "task edit slot", r.why))?;
            }
        }
        Ok(())
    }
}

/// Appends one `Name` to the active task tail chunk (disjoint-field helper for single-probe
/// `Entry::Vacant` insertion).
fn append_task_slot<'a>(
    chunks: &mut CapVec<TaskChunk<'a>>,
    base: Option<&mut EditBase<'a>>,
    task_chunks_len: &mut usize,
    alloc: SharedAlloc<'a>,
    name: Name,
) -> Result<TaskId, PagesError> {
    let need_next_chunk = *task_chunks_len == 0
        || chunks
            .get(task_chunks_len.saturating_sub(1))
            .map_or(true, |c| c.names.len() >= TASK_CHUNK_SIZE);
    if need_next_chunk {
        let target_c = *task_chunks_len;
        TaskId::from_parts(target_c, 0)
            .ok_or(PagesError::Count { page: ROOT_PAGE, count: u32::MAX })?;
        if target_c == chunks.len() {
            let next_idx = PagesError::wire_u32(ROOT_PAGE, "task chunk index", target_c)?;
            let mut chunk = TaskChunk::new_in(next_idx, alloc);
            with alloc = alloc.local() {
                chunk.names.try_reserve(1).map_err(|why| PagesError::allocation(ROOT_PAGE, "task slot", why))?;
                chunks.try_push(chunk).map_err(|r| PagesError::allocation(ROOT_PAGE, "task chunks", r.why))?;
            }
        }
    }
    let c_idx = if need_next_chunk { *task_chunks_len } else { task_chunks_len.saturating_sub(1) };
    let chunk = chunks
        .get_mut(c_idx)
        .ok_or(PagesError::Count { page: ROOT_PAGE, count: u32::MAX })?;
    let slot = chunk.names.len();
    let id = TaskId::from_parts(c_idx, slot)
        .ok_or(PagesError::Count { page: ROOT_PAGE, count: u32::MAX })?;
    if let Some(base) = base {
        base.save_tail(c_idx, chunk)?;
    }
    with alloc = alloc.local() {
        chunk.names.try_push(name).map_err(|r| PagesError::allocation(ROOT_PAGE, "task slot", r.why))?;
    }
    *task_chunks_len = c_idx.saturating_add(1);
    chunk.live_count = chunk.live_count.saturating_add(1);
    chunk.dirty = true;
    Ok(id)
}

/// Appends one `(TaskId, Cell)` to the active cell tail chunk (disjoint-field helper for
/// single-probe `Entry::Vacant` insertion).
fn append_cell_slot<'a>(
    chunks: &mut CapVec<TaskChunk<'a>>,
    base: Option<&mut EditBase<'a>>,
    cell_chunks_len: &mut usize,
    alloc: SharedAlloc<'a>,
    of: TaskId,
    cell: Cell,
) -> Result<CellNo, PagesError> {
    let need_next_chunk = *cell_chunks_len == 0
        || chunks
            .get(cell_chunks_len.saturating_sub(1))
            .map_or(true, |c| c.cells.len() >= CELL_CHUNK_SIZE);
    if need_next_chunk {
        let target_c = *cell_chunks_len;
        CellNo::from_parts(target_c, 0)
            .ok_or(PagesError::Count { page: ROOT_PAGE, count: u32::MAX })?;
        if target_c == chunks.len() {
            let next_idx = PagesError::wire_u32(ROOT_PAGE, "cell chunk index", target_c)?;
            let mut chunk = TaskChunk::new_in(next_idx, alloc);
            with alloc = alloc.local() {
                chunk.cells.try_reserve(1).map_err(|why| PagesError::allocation(ROOT_PAGE, "cell slot", why))?;
                chunks.try_push(chunk).map_err(|r| PagesError::allocation(ROOT_PAGE, "cell chunks", r.why))?;
            }
        }
    }
    let c_idx = if need_next_chunk { *cell_chunks_len } else { cell_chunks_len.saturating_sub(1) };
    let chunk = chunks
        .get_mut(c_idx)
        .ok_or(PagesError::Count { page: ROOT_PAGE, count: u32::MAX })?;
    let slot = chunk.cells.len();
    let cno = CellNo::from_parts(c_idx, slot)
        .ok_or(PagesError::Count { page: ROOT_PAGE, count: u32::MAX })?;
    if let Some(base) = base {
        base.save_tail(c_idx, chunk)?;
    }
    with alloc = alloc.local() {
        chunk.cells.try_push((of, cell)).map_err(|r| PagesError::allocation(ROOT_PAGE, "cell slot", r.why))?;
    }
    *cell_chunks_len = c_idx.saturating_add(1);
    chunk.dirty = true;
    Ok(cno)
}

/// Global chunked `Name <-> TaskId(u32)` and `(TaskId, Cell) <-> CellNo(u32)` table (`BEX2`,
/// 4,096 task slots + 8,192 cell slots per chunk, append-only with task tombstone bitset).
///
/// Cold builds and canonical `decode_all` loads index the strictly ascending prefix (`0..sorted_tasks`
/// and `0..sorted_cells`) directly via a compact L2-resident per-`Kind` radix bucket directory and
/// per-`TaskId` CSR cell offset table (~1.3 MB for 225k tasks / 350k+ cells, zero SwissTable probes
/// on build), while incremental appends past the sorted prefix live in small delta hash maps.
pub struct TaskTable<'a> {
    chunks: CapVec<TaskChunk<'a>>,
    /// Number of leading chunks that hold at least one task (`0..=chunks.len()`).
    task_chunks_len: usize,
    /// Number of leading chunks that hold at least one cell (`0..=chunks.len()`).
    cell_chunks_len: usize,
    /// Length of the strictly ascending `Name` prefix (`TaskId(0..sorted_tasks)`) indexed by
    /// `kind_index` + `name_buckets`.
    sorted_tasks: u32,
    /// Number of live (non-tombstoned) tasks inside `0..sorted_tasks`.
    sorted_tasks_live: u32,
    /// Per-`Kind` range and radix bucket metadata over `0..sorted_tasks`.
    kind_index: [KindIndex; KINDS],
    /// Flat radix bucket offsets over `0..sorted_tasks` (each entry is a `TaskId` in `start..=end`).
    name_buckets: CapVec<u32>,
    /// Length of the strictly ascending `(TaskId, Cell)` prefix (`CellNo(0..sorted_cells)`)
    /// indexed by `cell_offsets`.
    sorted_cells: u32,
    /// CSR offsets for `0..sorted_cells`: cells of `TaskId(t)` live at
    /// `CellNo(cell_offsets[t]..cell_offsets[t + 1])`.
    cell_offsets: CapVec<u32>,
    /// Delta lookup map for live tasks outside `0..sorted_tasks`.
    name_to_id: Map<NameKey, TaskId, DigestState, SharedAlloc<'a>>,
    /// Delta lookup map for cells outside `0..sorted_cells`.
    cell_to_no: Map<CompactCellKey, CellNo, DigestState, SharedAlloc<'a>>,
    /// During an edit the ordinary maps hold only additions. Keep the base maps
    /// intact so unwinding never has to allocate or recreate deleted buckets.
    base: Option<blaze_own::Box<EditBase<'a>, SharedAlloc<'a>>>,
    alloc: SharedAlloc<'a>,
    plant: TaskTablePlant,
}

impl Drop for TaskTable<'_> {
    fn drop(&mut self) {
        with alloc = self.alloc.local() {
            self.chunks.clear_and_free();
            self.name_buckets.clear_and_free();
            self.cell_offsets.clear_and_free();
        }
    }
}

impl<'a> TaskTable<'a> {
    /// Creates an empty [`TaskTable`] in `alloc`.
    pub fn new_in(alloc: SharedAlloc<'a>) -> Self {
        Self::with_plant_in(TaskTablePlant::None, alloc)
    }

    /// Creates an empty [`TaskTable`] with an explicit [`TaskTablePlant`] for DST controls.
    pub fn with_plant_in(plant: TaskTablePlant, alloc: SharedAlloc<'a>) -> Self {
        Self {
            chunks: CapVec::new(),
            task_chunks_len: 0,
            cell_chunks_len: 0,
            sorted_tasks: 0,
            sorted_tasks_live: 0,
            kind_index: [KindIndex::default(); KINDS],
            name_buckets: CapVec::new(),
            sorted_cells: 0,
            cell_offsets: CapVec::new(),
            name_to_id: Map::new(MapOpts { hasher: DigestState, alloc, capacity: None }),
            cell_to_no: Map::new(MapOpts { hasher: DigestState, alloc, capacity: None }),
            base: None,
            alloc,
            plant,
        }
    }

    /// Builds a canonical [`TaskTable`] from `names`, sorting and deduplicating strictly ascending
    /// so every builder produces byte-identical `BEX2` chunks (Rule 25).
    pub fn from_names(names: impl IntoIterator<Item = Name>, alloc: SharedAlloc<'a>) -> Result<Self, PagesError> {
        let mut sorted = LinearGuard::new(CapVec::new(), |v: CapVec<Name>| v.drop_with(alloc.local()));
        with alloc = alloc.local() {
            for name in names {
                sorted.try_push(name).map_err(|r| PagesError::allocation(ROOT_PAGE, "sorted tasks", r.why))?;
            }
        }
        sorted.sort_unstable();
        sorted.dedup();
        let mut table = Self::new_in(alloc);
        table.intern_sorted_names(&sorted)?;
        Ok(table)
    }

    /// Sets the planted bug mode (tests only).
    pub fn set_plant(&mut self, plant: TaskTablePlant) {
        self.plant = plant;
    }

    /// Treat estimates as hints. Preallocate at most one chunk per stream
    /// until inserts establish the actual number of distinct keys.
    pub fn reserve(&mut self, extra_tasks: usize, extra_cells: usize) -> Result<(), PagesError> {
        if extra_tasks > 0 {
            self.name_to_id.try_reserve(extra_tasks.min(TASK_CHUNK_SIZE))
                .map_err(|why| PagesError::allocation(ROOT_PAGE, "task index", why))?;
        }
        if extra_cells > 0 {
            self.cell_to_no.try_reserve(extra_cells.min(CELL_CHUNK_SIZE))
                .map_err(|why| PagesError::allocation(ROOT_PAGE, "cell index", why))?;
        }
        Ok(())
    }

    /// Moves all live tasks from the sorted prefix `0..sorted_tasks` into `name_to_id` and clears
    /// the sorted task prefix (used only by [`TaskTablePlant::StaleTaskIdReuse`] DST control when
    /// overwriting a tombstoned slot inside the sorted prefix).
    fn demote_sorted_tasks(&mut self) {
        if self.sorted_tasks == 0 {
            return;
        }
        let limit = crate::pages::bep7::sat_usize(self.sorted_tasks);
        let mut seen = 0usize;
        for (c_idx, chunk) in self.chunks.iter().take(self.task_chunks_len).enumerate() {
            let take = chunk.names.len().min(limit.saturating_sub(seen));
            for slot in 0..take {
                if let (Some(name), Some(id)) = (chunk.get(slot), TaskId::from_parts(c_idx, slot)) {
                    let _prev = self.name_to_id.insert(NameKey(name), id);
                }
            }
            seen = seen.saturating_add(take);
            if seen >= limit {
                break;
            }
        }
        if let Some(base) = self.base.as_mut() {
            let buckets = replace_linear(&mut self.name_buckets, CapVec::new());
            base.demoted = Some((self.sorted_tasks, self.kind_index, buckets));
        } else {
            self.name_buckets.clear();
        }
        self.sorted_tasks = 0;
        self.sorted_tasks_live = 0;
        self.kind_index = [KindIndex::default(); KINDS];
    }

    #[inline]
    fn lookup_sorted_task(&self, name: Name) -> Option<TaskId> {
        if self.sorted_tasks == 0 {
            return None;
        }
        let meta = self.kind_index.get(name.kind.index()).copied()?;
        if meta.start >= meta.end {
            return None;
        }
        let (lo, hi) = if meta.bits == 0 {
            (meta.start, meta.end)
        } else {
            let shift = 32u32.saturating_sub(u32::from(meta.bits));
            let bucket = crate::pages::bep7::sat_usize(subject_prefix32(&name.subject.0) >> shift);
            let off = crate::pages::bep7::sat_usize(meta.bucket_off).saturating_add(bucket);
            let lo = self.name_buckets.get(off).copied()?;
            let hi = self.name_buckets.get(off.saturating_add(1)).copied()?;
            (lo, hi)
        };
        if lo >= hi {
            return None;
        }
        let no_tombstones = self.sorted_tasks_live == self.sorted_tasks;
        let lo_u = crate::pages::bep7::sat_usize(lo);
        let hi_last_u = crate::pages::bep7::sat_usize(hi.saturating_sub(1));
        let lo_chunk = lo_u / TASK_CHUNK_SIZE;
        let hi_chunk = hi_last_u / TASK_CHUNK_SIZE;
        if lo_chunk == hi_chunk {
            let chunk = self.chunks.get(lo_chunk)?;
            let lo_slot = lo_u % TASK_CHUNK_SIZE;
            let hi_slot = (hi_last_u % TASK_CHUNK_SIZE).saturating_add(1);
            let slice = chunk.names.get(lo_slot..hi_slot)?;
            let delta = if slice.len() <= LINEAR_TASK_SCAN_MAX {
                let mut found = None;
                for (i, cand) in slice.iter().enumerate() {
                    if cand.subject == name.subject {
                        found = Some(i);
                        break;
                    }
                }
                found?
            } else {
                slice.binary_search_by(|cand| cand.subject.cmp(&name.subject)).ok()?
            };
            let slot = lo_slot.saturating_add(delta);
            if !no_tombstones && chunk.is_tombstoned(slot) {
                return None;
            }
            return Some(TaskId(lo.saturating_add(crate::pages::bep7::sat_u32(delta))));
        }
        let mut l = lo;
        let mut r = hi;
        while l < r {
            let mid = l + (r - l) / 2;
            let mid_id = TaskId(mid);
            let cand = self.raw_name_of(mid_id)?;
            match cand.subject.cmp(&name.subject) {
                core::cmp::Ordering::Less => l = mid.saturating_add(1),
                core::cmp::Ordering::Greater => r = mid,
                core::cmp::Ordering::Equal => {
                    if !no_tombstones {
                        let chunk = self.chunks.get(mid_id.chunk_index())?;
                        if chunk.is_tombstoned(mid_id.slot_index()) {
                            return None;
                        }
                    }
                    return Some(mid_id);
                }
            }
        }
        None
    }

    #[inline]
    fn lookup_sorted_cell(&self, of: TaskId, cell: Cell) -> Option<CellNo> {
        if self.sorted_cells == 0 {
            return None;
        }
        let tid = crate::pages::bep7::sat_usize(of.0);
        let lo = self.cell_offsets.get(tid).copied()?;
        let hi = self.cell_offsets.get(tid.saturating_add(1)).copied()?;
        if lo >= hi {
            return None;
        }
        let lo_u = crate::pages::bep7::sat_usize(lo);
        let hi_last_u = crate::pages::bep7::sat_usize(hi.saturating_sub(1));
        let lo_chunk = lo_u / CELL_CHUNK_SIZE;
        let hi_chunk = hi_last_u / CELL_CHUNK_SIZE;
        if lo_chunk == hi_chunk {
            let chunk = self.chunks.get(lo_chunk)?;
            let lo_slot = lo_u % CELL_CHUNK_SIZE;
            let hi_slot = (hi_last_u % CELL_CHUNK_SIZE).saturating_add(1);
            let slice = chunk.cells.get(lo_slot..hi_slot)?;
            let delta = if slice.len() <= LINEAR_CELL_SCAN_MAX {
                let mut found = None;
                for (i, &(_, cand)) in slice.iter().enumerate() {
                    if cand == cell {
                        found = Some(i);
                        break;
                    }
                }
                found?
            } else {
                slice.binary_search_by(|&(_, cand)| cand.cmp(&cell)).ok()?
            };
            return Some(CellNo(lo.saturating_add(crate::pages::bep7::sat_u32(delta))));
        }
        let mut l = lo;
        let mut r = hi;
        while l < r {
            let mid = l + (r - l) / 2;
            let (_, cand) = self.cell_parts_of(CellNo(mid))?;
            match cand.cmp(&cell) {
                core::cmp::Ordering::Less => l = mid.saturating_add(1),
                core::cmp::Ordering::Greater => r = mid,
                core::cmp::Ordering::Equal => return Some(CellNo(mid)),
            }
        }
        None
    }

    /// Bulk-interns `names` in order, producing byte-for-byte identical chunk layout and [`TaskId`]
    /// assignments to calling [`TaskTable::intern`] for every element.
    ///
    /// On an empty task table with strictly ascending deduplicated `names` (cold builds), copies
    /// directly into exact-sized `BEX2` chunks and builds the compact per-`Kind` radix bucket index
    /// in `O(N)` with zero SwissTable allocations or hash probes.
    pub fn intern_sorted_names(&mut self, names: &[Name]) -> Result<(), PagesError> {
        if names.is_empty() {
            return Ok(());
        }
        let mut edit = self.edit()?;
        edit.intern_sorted_names(names)?;
        edit.publish(None)
    }

    fn stage_intern_sorted_names(&mut self, names: &[Name]) -> Result<(), PagesError> {
        if names.is_empty() {
            return Ok(());
        }
        if let (0, TaskTablePlant::None, Some(count_u32)) =
            (self.task_chunks_len, self.plant, crate::pages::bep7::opt_u32(names.len()))
        {
            let mut kind_counts = [0u32; KINDS];
            let mut strictly_ascending = true;
            let mut prev: Option<Name> = None;
            for &name in names.iter() {
                if prev.map_or(false, |p| name <= p) {
                    strictly_ascending = false;
                    break;
                }
                prev = Some(name);
                if let Some(slot) = kind_counts.get_mut(name.kind.index()) {
                    *slot = slot.saturating_add(1);
                }
            }
            if strictly_ascending {
                let need_chunks = names.chunks(TASK_CHUNK_SIZE).len();
                while self.chunks.len() < need_chunks {
                    let next_idx = PagesError::wire_u32(ROOT_PAGE, "task chunk index", self.chunks.len())?;
                    with alloc = self.alloc.local() {
                        self.chunks.try_push(TaskChunk::new_in(next_idx, self.alloc))
                            .map_err(|r| PagesError::allocation(ROOT_PAGE, "task chunks", r.why))?;
                    }
                }
                for (c_idx, chunk_slice) in names.chunks(TASK_CHUNK_SIZE).enumerate() {
                    if let Some(chunk) = self.chunks.get_mut(c_idx) {
                        with alloc = self.alloc.local() {
                            chunk.names.clear();
                            chunk.names.try_extend_from_slice(chunk_slice)
                                .map_err(|why| PagesError::allocation(ROOT_PAGE, "sorted names", why))?;
                        }
                        chunk.live_count = crate::pages::bep7::sat_u16(chunk_slice.len());
                        chunk.dirty = true;
                    }
                }
                self.task_chunks_len = need_chunks;
                self.sorted_tasks = count_u32;
                self.sorted_tasks_live = count_u32;
                let (kind_index, name_buckets) =
                    build_name_index_from_chunks(&self.chunks, count_u32, &kind_counts, self.alloc)?;
                self.kind_index = kind_index;
                replace_linear(&mut self.name_buckets, name_buckets).drop_with(self.alloc.local());
                return Ok(());
            }
        }
        self.reserve(names.len(), 0)?;
        for &name in names.iter() {
            let _id = self.intern(name)?;
        }
        Ok(())
    }

    /// Bulk-interns `(TaskId, Cell)` pairs in order, producing byte-for-byte identical chunk layout
    /// and [`CellNo`] assignments to calling [`TaskTable::intern_cell_parts`] for every element.
    ///
    /// On an empty cell table with strictly ascending deduplicated `(TaskId, Cell)` pairs, copies
    /// directly into exact-sized `BEX2` chunks and builds the CSR per-`TaskId` offset index in
    /// `O(M)` with zero SwissTable allocations or hash probes.
    pub fn intern_sorted_cells(&mut self, cells: &[(TaskId, Cell)]) -> Result<(), PagesError> {
        if cells.is_empty() {
            return Ok(());
        }
        let mut edit = self.edit()?;
        edit.intern_sorted_cells(cells)?;
        edit.publish(None)
    }

    fn stage_intern_sorted_cells(&mut self, cells: &[(TaskId, Cell)]) -> Result<(), PagesError> {
        let Some(&(last_of, _)) = cells.last() else { return Ok(()) };
        // A first cell batch may share existing task chunks. Save their dirty bits and tails.
        if let (0, true, Some(count_u32)) = (
            self.cell_chunks_len,
            self.base.as_ref().map_or(true, |base| base.cell_chunks == 0),
            crate::pages::bep7::opt_u32(cells.len()),
        ) {
            let mut strictly_ascending = true;
            let mut prev: Option<(TaskId, Cell)> = None;
            for &pair in cells.iter() {
                if prev.map_or(false, |p| pair <= p) {
                    strictly_ascending = false;
                    break;
                }
                prev = Some(pair);
            }
            if strictly_ascending {
                // Task slots are dense, including tombstones. The largest ID proves all
                // definers exist before we allocate offsets or publish the sorted prefix.
                if self.raw_name_of(last_of).is_none() {
                    return Err(PagesError::Count { page: ROOT_PAGE, count: last_of.0 });
                }
                let need_chunks = cells.chunks(CELL_CHUNK_SIZE).len();
                while self.chunks.len() < need_chunks {
                    let next_idx = PagesError::wire_u32(ROOT_PAGE, "cell chunk index", self.chunks.len())?;
                    with alloc = self.alloc.local() {
                        self.chunks.try_push(TaskChunk::new_in(next_idx, self.alloc))
                            .map_err(|r| PagesError::allocation(ROOT_PAGE, "task chunks", r.why))?;
                    }
                }
                for (c_idx, chunk_slice) in cells.chunks(CELL_CHUNK_SIZE).enumerate() {
                    if let Some(chunk) = self.chunks.get_mut(c_idx) {
                        if let Some(base) = self.base.as_mut() {
                            base.save_tail(c_idx, chunk)?;
                        }
                        with alloc = self.alloc.local() {
                            chunk.cells.clear();
                            chunk.cells.try_extend_from_slice(chunk_slice)
                                .map_err(|why| PagesError::allocation(ROOT_PAGE, "sorted cells", why))?;
                        }
                        chunk.dirty = true;
                    }
                }
                self.cell_chunks_len = need_chunks;
                self.sorted_cells = count_u32;
                let offsets =
                    build_cell_offsets_from_chunks(&self.chunks, count_u32, last_of.0, self.alloc)?;
                replace_linear(&mut self.cell_offsets, offsets).drop_with(self.alloc.local());
                return Ok(());
            }
        }
        // Even an unsorted batch must not publish a prefix before rejecting a bad owner.
        for &(of, _) in cells {
            if self.raw_name_of(of).is_none() {
                return Err(PagesError::Count { page: ROOT_PAGE, count: of.0 });
            }
        }
        self.reserve(0, cells.len())?;
        for &(of, cell) in cells.iter() {
            let _cno = self.intern_cell_parts(of, cell)?;
        }
        Ok(())
    }

    /// Cold zero-copy bulk-intern of strictly ascending borrowed [`CellId`] references directly
    /// against a freshly populated sorted task prefix (`0..sorted_tasks`), resolving `cid.of ->
    /// TaskId` via a single `O(N + M)` two-pointer scan with zero `id_of` probes and zero
    /// intermediate `(TaskId, Cell)` copy.
    ///
    /// Any `cid` whose `cid.of` is not live in `self` is skipped, matching `intern_from_collected`.
    pub fn intern_cold_sorted_cell_ids(&mut self, cell_ids: &[&CellId]) -> Result<(), PagesError> {
        if cell_ids.is_empty() {
            return Ok(());
        }
        let mut edit = self.edit()?;
        edit.intern_cold_sorted_cell_ids(cell_ids)?;
        edit.publish(None)
    }

    fn stage_intern_cold_sorted_cell_ids(&mut self, cell_ids: &[&CellId]) -> Result<(), PagesError> {
        if cell_ids.is_empty() {
            return Ok(());
        }
        if self.cell_chunks_len == 0
            && self.base.as_ref().map_or(true, |base| base.cell_chunks == 0)
            && self.sorted_tasks > 0
            && self.sorted_tasks_live == self.sorted_tasks
            && self.name_to_id.is_empty()
            && self.base.as_ref().map_or(true, |base| base.names.is_empty())
            && crate::pages::bep7::opt_u32(cell_ids.len()).is_some()
        {
            let need_chunks = cell_ids.chunks(CELL_CHUNK_SIZE).len();
            let sorted_tasks_usize = crate::pages::bep7::sat_usize(self.sorted_tasks);
            let local = self.alloc.local();
            let mut offsets = LinearGuard::new(
                with alloc = local { CapVec::try_from_elem(0u32, sorted_tasks_usize.saturating_add(1)) }
                    .map_err(|why| PagesError::allocation(ROOT_PAGE, "cold offsets", why))?,
                |v: CapVec<u32>| v.drop_with(local),
            );
            // Guard every staged column until the order check succeeds. Swapping
            // transfers the buffers without copying cells or leaving two owners.
            let mut out_chunks = LinearGuard::new(
                with alloc = local { CapVec::try_with_capacity(need_chunks) }
                    .map_err(|why| PagesError::allocation(ROOT_PAGE, "cold chunks", why))?,
                |v: CapVec<CapVec<(TaskId, Cell)>>| v.drop_with_alloc_elems(local),
            );
            let mut cur_cells = LinearGuard::new(
                with alloc = local { CapVec::try_with_capacity(cell_ids.len().min(CELL_CHUNK_SIZE)) }
                    .map_err(|why| PagesError::allocation(ROOT_PAGE, "cold cells", why))?,
                |v: CapVec<(TaskId, Cell)>| v.drop_with(local),
            );

            let mut tid_cursor = 0u32;
            let mut name_c_idx = 0usize;
            let mut name_slot = 0usize;
            let mut name_slice: &[Name] = self
                .chunks
                .first()
                .map_or(&[], |c| c.names.as_slice());
            let mut cur_name: Option<Name> = name_slice.first().copied();
            let mut cur_off_t = 0usize;
            let mut written = 0u32;
            let mut prev_cid: Option<CellId> = None;
            let mut cur_of_matched = false;
            let mut cur_of = TaskId(0);
            let mut strictly_ascending = true;

            for (idx, &cid) in cell_ids.iter().enumerate() {
                if let Some(prev) = prev_cid {
                    if cid.of == prev.of {
                        if cid.cell <= prev.cell {
                            strictly_ascending = false;
                            break;
                        }
                        prev_cid = Some(*cid);
                        if cur_of_matched {
                            if cur_cells.len() == CELL_CHUNK_SIZE {
                                let rem = cell_ids.len().saturating_sub(idx);
                                with alloc = local {
                                    let next = CapVec::try_with_capacity(rem.min(CELL_CHUNK_SIZE))
                                        .map_err(|why| PagesError::allocation(ROOT_PAGE, "cold cells", why))?;
                                    out_chunks.push(replace_linear(&mut *cur_cells, next));
                                }
                            }
                            with alloc = local { cur_cells.push((cur_of, cid.cell)); }
                            written = written.saturating_add(1);
                        }
                        continue;
                    }
                    if cid.of < prev.of {
                        strictly_ascending = false;
                        break;
                    }
                }
                prev_cid = Some(*cid);
                while let Some(cn) = cur_name {
                    if cn < cid.of {
                        tid_cursor = tid_cursor.saturating_add(1);
                        if tid_cursor >= self.sorted_tasks {
                            cur_name = None;
                            break;
                        }
                        name_slot = name_slot.saturating_add(1);
                        if name_slot >= name_slice.len() {
                            name_c_idx = name_c_idx.saturating_add(1);
                            name_slot = 0;
                            name_slice = self
                                .chunks
                                .get(name_c_idx)
                                .map_or(&[], |c| c.names.as_slice());
                        }
                        cur_name = name_slice.get(name_slot).copied();
                    } else {
                        break;
                    }
                }
                if cur_name != Some(cid.of) {
                    cur_of_matched = false;
                    continue;
                }
                cur_of_matched = true;
                cur_of = TaskId(tid_cursor);
                let t_usize = crate::pages::bep7::sat_usize(tid_cursor);
                while cur_off_t <= t_usize {
                    if let Some(dst) = offsets.get_mut(cur_off_t) {
                        *dst = written;
                    }
                    cur_off_t = cur_off_t.saturating_add(1);
                }
                if cur_cells.len() == CELL_CHUNK_SIZE {
                    let rem = cell_ids.len().saturating_sub(idx);
                    with alloc = local {
                        let next = CapVec::try_with_capacity(rem.min(CELL_CHUNK_SIZE))
                            .map_err(|why| PagesError::allocation(ROOT_PAGE, "cold cells", why))?;
                        out_chunks.push(replace_linear(&mut *cur_cells, next));
                    }
                }
                with alloc = local { cur_cells.push((cur_of, cid.cell)); }
                written = written.saturating_add(1);
            }

            if strictly_ascending {
                if !cur_cells.is_empty() {
                    with alloc = local { out_chunks.push(LinearGuard::dismiss(cur_cells)); }
                }
                let actual_chunks = out_chunks.len();
                while self.chunks.len() < actual_chunks {
                    let next_idx = PagesError::wire_u32(ROOT_PAGE, "cell chunk index", self.chunks.len())?;
                    with alloc = self.alloc.local() {
                        self.chunks.try_push(TaskChunk::new_in(next_idx, self.alloc))
                            .map_err(|r| PagesError::allocation(ROOT_PAGE, "task chunks", r.why))?;
                    }
                }
                for (index, (chunk, cells)) in self.chunks.iter_mut().zip(out_chunks.iter_mut()).enumerate() {
                    if let Some(base) = self.base.as_mut() {
                        base.save_tail(index, chunk)?;
                    }
                    swap_linear(&mut chunk.cells, cells);
                    chunk.dirty = true;
                }
                while cur_off_t <= sorted_tasks_usize {
                    if let Some(dst) = offsets.get_mut(cur_off_t) {
                        *dst = written;
                    }
                    cur_off_t = cur_off_t.saturating_add(1);
                }
                self.cell_chunks_len = actual_chunks;
                self.sorted_cells = written;
                if written == 0 {
                    with alloc = local { self.cell_offsets.clear_and_free(); }
                } else {
                    swap_linear(&mut self.cell_offsets, &mut *offsets);
                }
                return Ok(());
            }
        }
        self.reserve(0, cell_ids.len())?;
        let mut last_of: Option<(Name, TaskId)> = None;
        for &cid in cell_ids.iter() {
            let of = match last_of {
                Some((pn, ptid)) if pn == cid.of => ptid,
                Some(_) | None => {
                    let Some(tid) = self.id_of(cid.of) else { continue };
                    last_of = Some((cid.of, tid));
                    tid
                }
            };
            let _cno = self.intern_cell_parts(of, cid.cell)?;
        }
        Ok(())
    }

    /// Returns the existing live [`TaskId`] for `name`, or appends a new [`TaskId`] into the
    /// active task tail chunk (creating a new chunk every [`TASK_CHUNK_SIZE`] tasks).
    pub fn intern(&mut self, name: Name) -> Result<TaskId, PagesError> {
        if let Some(id) = self.lookup_sorted_task(name) {
            return Ok(id);
        }
        let key = NameKey(name);
        if let Some(id) = self.base_task(key) {
            return Ok(id);
        }
        // Planted bug for Rule-43 DST control: overwrite an existing tombstoned slot with a
        // different task Name, causing stale TaskId references to silently alias the new task.
        if self.plant == TaskTablePlant::StaleTaskIdReuse {
            if let Some(&id) = self.name_to_id.get(&key) {
                return Ok(id);
            }
            let mut reuse: Option<(usize, usize, TaskId)> = None;
            'scan: for (c_idx, chunk) in self.chunks.iter().take(self.task_chunks_len).enumerate() {
                if usize::from(chunk.live_count) < chunk.names.len() {
                    for slot in 0..chunk.names.len() {
                        if chunk.is_tombstoned(slot) {
                            let id = TaskId::from_parts(c_idx, slot)
                                .ok_or(PagesError::Count { page: ROOT_PAGE, count: u32::MAX })?;
                            reuse = Some((c_idx, slot, id));
                            break 'scan;
                        }
                    }
                }
            }
            if let Some((c_idx, slot, id)) = reuse {
                // Reserve both the demoted prefix and the replacement before changing
                // the index or the slot, even when running the planted control.
                let demoted = if id.0 < self.sorted_tasks {
                    crate::pages::bep7::sat_usize(self.sorted_tasks_live)
                } else {
                    0
                };
                self.name_to_id.try_reserve(demoted.saturating_add(1))
                    .map_err(|why| PagesError::allocation(ROOT_PAGE, "reused task index", why))?;
                if let Some(base) = self.base.as_mut() {
                    let chunk = self.chunks.get(c_idx).ok_or(PagesError::Count { page: ROOT_PAGE, count: id.0 })?;
                    base.save_slot(id, chunk)?;
                }
                if id.0 < self.sorted_tasks {
                    self.demote_sorted_tasks();
                }
                if let Some(chunk) = self.chunks.get_mut(c_idx) {
                    if let Some(dst) = chunk.names.get_mut(slot) {
                        *dst = name;
                    }
                    chunk.clear_tombstone(slot);
                    chunk.live_count = chunk.live_count.saturating_add(1);
                    chunk.dirty = true;
                }
                let _prev = self.name_to_id.insert(key, id);
                return Ok(id);
            }
        }
        // VacantEntry::insert can grow the map. Reserve before publishing the
        // corresponding slot so an allocation unwind cannot leave an unindexed id.
        if self.name_to_id.len() == self.name_to_id.capacity() {
            if let Some(&id) = self.name_to_id.get(&key) {
                return Ok(id);
            }
            self.reserve(1, 0)?;
        }
        match self.name_to_id.entry(key) {
            Entry::Occupied(occupied) => Ok(*occupied.get()),
            Entry::Vacant(vacant) => {
                let id = append_task_slot(
                    &mut self.chunks,
                    self.base.as_deref_mut(),
                    &mut self.task_chunks_len,
                    self.alloc,
                    name,
                )?;
                let _inserted = vacant.insert(id);
                Ok(id)
            }
        }
    }

    /// Returns the existing [`CellNo`] for `(of, cell)`, or appends a new [`CellNo`] into the
    /// active cell tail chunk (creating a new chunk every [`CELL_CHUNK_SIZE`] cells).
    pub fn intern_cell_parts(&mut self, of: TaskId, cell: Cell) -> Result<CellNo, PagesError> {
        if self.raw_name_of(of).is_none() {
            return Err(PagesError::Count { page: ROOT_PAGE, count: of.0 });
        }
        if let Some(cno) = self.lookup_sorted_cell(of, cell) {
            return Ok(cno);
        }
        let key = CompactCellKey { of: of.0, cell };
        if let Some(&cno) = self.base.as_ref().and_then(|base| base.cells.get(&key)) {
            return Ok(cno);
        }
        if self.cell_to_no.len() == self.cell_to_no.capacity() {
            if let Some(&no) = self.cell_to_no.get(&key) {
                return Ok(no);
            }
            self.reserve(0, 1)?;
        }
        match self.cell_to_no.entry(key) {
            Entry::Occupied(occupied) => Ok(*occupied.get()),
            Entry::Vacant(vacant) => {
                let cno = append_cell_slot(
                    &mut self.chunks,
                    self.base.as_deref_mut(),
                    &mut self.cell_chunks_len,
                    self.alloc,
                    of,
                    cell,
                )?;
                let _inserted = vacant.insert(cno);
                Ok(cno)
            }
        }
    }

    /// Interns `cid.of` (if not already present) and `(of_tid, cid.cell)` into the global table.
    pub fn intern_cell(&mut self, cid: CellId) -> Result<CellNo, PagesError> {
        // A new definer would need a new cell as well. Refuse exhaustion before
        // appending its name, while still allowing lookups of existing cells.
        if self.cell_parts_of(CellNo(u32::MAX)).is_some() {
            return self.cell_no_of(&cid).ok_or(PagesError::Count { page: ROOT_PAGE, count: u32::MAX });
        }
        if let Some(of) = self.id_of(cid.of) {
            return self.intern_cell_parts(of, cid.cell);
        }
        let mut edit = self.edit()?;
        let of = edit.intern(cid.of)?;
        let no = edit.intern_cell_parts(of, cid.cell)?;
        edit.publish(None)?;
        Ok(no)
    }

    /// Marks `name` as tombstoned and removes it from the live lookup map. Its [`TaskId`] slot
    /// remains tombstoned and is never reused for another `Name`.
    pub fn tombstone(&mut self, name: Name) -> Option<TaskId> {
        let id = self.id_of(name)?;
        if id.0 < self.sorted_tasks {
            self.sorted_tasks_live = self.sorted_tasks_live.saturating_sub(1);
        } else {
            let _ = self.name_to_id.remove(&NameKey(name));
        }
        let chunk = self.chunks.get_mut(id.chunk_index())?;
        chunk.set_tombstone(id.slot_index());
        chunk.live_count = chunk.live_count.saturating_sub(1);
        chunk.dirty = true;
        Some(id)
    }

    fn stage_tombstone(&mut self, name: Name) -> Result<Option<TaskId>, PagesError> {
        let Some(id) = self.id_of(name) else { return Ok(None) };
        let key = NameKey(name);
        let chunk = self.chunks.get(id.chunk_index()).ok_or(PagesError::Count { page: ROOT_PAGE, count: id.0 })?;
        let base = self.base.as_deref_mut().ok_or(PagesError::Total { page: ROOT_PAGE, field: "missing task edit journal" })?;
        base.save_slot(id, chunk)?;
        if base.names.get(&key) == Some(&id) {
            with alloc = self.alloc.local() {
                base.retired.try_push(key).map_err(|r| PagesError::allocation(ROOT_PAGE, "task retirements", r.why))?;
            }
        }
        Ok(self.tombstone(name))
    }

    fn base_task(&self, key: NameKey) -> Option<TaskId> {
        let base = self.base.as_ref()?;
        if base.names.is_empty() {
            return None;
        }
        let id = *base.names.get(&key)?;
        // Retirements stay in the original map until commit. A planted reuse
        // can even make that ID live again under a different name.
        (self.name_of(id) == Some(key.0)).then_some(id)
    }

    /// Looks up the live [`TaskId`] of `name` in `O(1)`.
    #[inline]
    pub fn id_of(&self, name: Name) -> Option<TaskId> {
        if let Some(id) = self.lookup_sorted_task(name) {
            return Some(id);
        }
        let key = NameKey(name);
        if self.name_to_id.is_empty() {
            return self.base_task(key);
        }
        self.name_to_id.get(&key).copied().or_else(|| self.base_task(key))
    }

    /// Looks up the global [`CellNo`] of `(of, cell)` in `O(1)`.
    #[inline]
    pub fn cell_no_of_parts(&self, of: TaskId, cell: Cell) -> Option<CellNo> {
        if let Some(cno) = self.lookup_sorted_cell(of, cell) {
            return Some(cno);
        }
        let key = CompactCellKey { of: of.0, cell };
        if !self.cell_to_no.is_empty() {
            if let Some(&no) = self.cell_to_no.get(&key) {
                return Some(no);
            }
        }
        self.base.as_ref()?.cells.get(&key).copied()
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
        let prior = self.base.as_ref().map_or(0, |base| base.names.len().saturating_sub(base.retired.len()));
        crate::pages::bep7::sat_usize(self.sorted_tasks_live)
            .saturating_add(self.name_to_id.len())
            .saturating_add(prior)
    }

    /// Total number of interned global cells.
    #[inline]
    pub fn cell_count(&self) -> usize {
        let prior = self.base.as_ref().map_or(0, |base| base.cells.len());
        crate::pages::bep7::sat_usize(self.sorted_cells)
            .saturating_add(self.cell_to_no.len())
            .saturating_add(prior)
    }

    /// Number of tasks indexed in the zero-hash-table sorted base prefix (diagnostics & tests).
    #[inline]
    pub fn sorted_task_prefix_len(&self) -> usize {
        crate::pages::bep7::sat_usize(self.sorted_tasks)
    }

    /// Number of cells indexed in the zero-hash-table sorted base prefix (diagnostics & tests).
    #[inline]
    pub fn sorted_cell_prefix_len(&self) -> usize {
        crate::pages::bep7::sat_usize(self.sorted_cells)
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
    ) -> Result<(SVec<'out, Key>, SVec<'out, (Key, SVec<'out, u8>)>), PagesError> {
        let (keys, puts) = self.stage_dirty(alloc)?;
        // stage_dirty emits exactly one key per chunk with no intervening edit.
        self.apply_chunk_keys(&keys);
        Ok((keys, puts))
    }

    /// Keep every dirty bit until the entire enclosing page operation succeeds.
    pub(crate) fn stage_dirty<'out>(
        &self,
        alloc: SharedAlloc<'out>,
    ) -> Result<(SVec<'out, Key>, SVec<'out, (Key, SVec<'out, u8>)>), PagesError> {
        let mut keys = Vec::try_with_capacity_in(self.chunks.len(), alloc)
            .map_err(|why| PagesError::allocation(ROOT_PAGE, "task chunk keys", why))?;
        let mut puts = Vec::new_in(alloc);
        for chunk in self.chunks.iter() {
            if chunk.dirty || chunk.key == Key::default() {
                let (new_key, bytes) = chunk.encode(alloc)?;
                keys.push(new_key);
                if new_key != chunk.key {
                    puts.try_push((new_key, bytes))
                        .map_err(|refused| PagesError::allocation(ROOT_PAGE, "dirty task chunk puts", refused.why))?;
                }
            } else {
                keys.push(chunk.key);
            }
        }
        Ok((keys, puts))
    }

    fn validate_chunk_keys(&self, keys: &[Key]) -> Result<(), PagesError> {
        if self.chunks.len() != keys.len() {
            return Err(PagesError::Total { page: ROOT_PAGE, field: "task chunk key count" });
        }
        Ok(())
    }

    fn apply_chunk_keys(&mut self, keys: &[Key]) {
        for (chunk, &key) in self.chunks.iter_mut().zip(keys) {
            if chunk.dirty || chunk.key == Key::default() {
                chunk.key = key;
                chunk.dirty = false;
            }
        }
    }

    /// Encodes every chunk unconditionally (cold build), returning `(chunk_keys, puts)`.
    pub fn encode_all<'out>(
        &self,
        alloc: SharedAlloc<'out>,
    ) -> Result<(SVec<'out, Key>, SVec<'out, (Key, SVec<'out, u8>)>), PagesError> {
        let mut keys = Vec::try_with_capacity_in(self.chunks.len(), alloc)
            .map_err(|why| PagesError::allocation(ROOT_PAGE, "task chunk keys", why))?;
        let mut puts = Vec::try_with_capacity_in(self.chunks.len(), alloc)
            .map_err(|why| PagesError::allocation(ROOT_PAGE, "task chunk puts", why))?;
        for chunk in self.chunks.iter() {
            let (key, bytes) = chunk.encode(alloc)?;
            keys.push(key);
            puts.push((key, bytes));
        }
        Ok((keys, puts))
    }

    /// Decodes a complete [`TaskTable`] from `chunk_keys` through `get`, validating every chunk,
    /// dense chunk packing, cell definer bounds, and rejecting duplicate live names or cells.
    pub fn decode_all<'g>(
        chunk_keys: &[Key],
        mut get: impl FnMut(Key) -> Got<'g>,
        alloc: SharedAlloc<'a>,
    ) -> Result<Self, PagesError> {
        // Validate the ID space before requesting any chunks. Grow only as
        // records are verified, never from an untrusted key count.
        if let Some(last) = chunk_keys.len().checked_sub(1) {
            TaskId::from_parts(last, 0).ok_or(PagesError::Count { page: ROOT_PAGE, count: u32::MAX })?;
        }
        let mut table = Self::new_in(alloc);
        let chunks = &mut table.chunks;
        let mut total_live = 0usize;
        let mut total_cells = 0usize;
        let mut task_chunks_len = 0usize;
        let mut cell_chunks_len = 0usize;
        let mut tasks_closed = false;
        let mut cells_closed = false;
        for (i, &key) in chunk_keys.iter().enumerate() {
            let expected_idx = PagesError::wire_u32(ROOT_PAGE, "task chunk index", i)?;
            let sealed = crate::pages::requested(get(key), key, ROOT_PAGE)?;
            let chunk = TaskChunk::decode(sealed, expected_idx, alloc)?;
            if chunk.names.is_empty() && chunk.cells.is_empty() {
                return Err(PagesError::Count { page: ROOT_PAGE, count: 0 });
            }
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
                task_chunks_len = i.saturating_add(1);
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
                cell_chunks_len = i.saturating_add(1);
            }
            total_live = total_live.saturating_add(chunk.live_count());
            total_cells = total_cells.saturating_add(chunk.cells.len());
            with alloc = alloc.local() {
                chunks.try_push(chunk).map_err(|r| PagesError::allocation(ROOT_PAGE, "decoded chunks", r.why))?;
            }
        }

        // 1. Detect maximal strictly ascending raw-Name prefix `0..sorted_tasks` (duplicate-free
        //    by strict monotonicity) and build its compact radix bucket index.
        let mut sorted_tasks = 0u32;
        let mut sorted_tasks_live = 0u32;
        let mut kind_counts = [0u32; KINDS];
        let mut prev_name: Option<Name> = None;
        let mut task_prefix_open = true;
        for (c_idx, chunk) in chunks.iter().take(task_chunks_len).enumerate() {
            for (slot, &name) in chunk.names.iter().enumerate() {
                let _id = TaskId::from_parts(c_idx, slot)
                    .ok_or(PagesError::Count { page: ROOT_PAGE, count: u32::MAX })?;
                // The exclusive prefix bound is u32. Keep ID u32::MAX in the delta.
                if task_prefix_open && sorted_tasks < u32::MAX {
                    if prev_name.map_or(true, |p| name > p) {
                        prev_name = Some(name);
                        sorted_tasks = sorted_tasks.saturating_add(1);
                        if !chunk.is_tombstoned(slot) {
                            sorted_tasks_live = sorted_tasks_live.saturating_add(1);
                        }
                        if let Some(kc) = kind_counts.get_mut(name.kind.index()) {
                            *kc = kc.saturating_add(1);
                        }
                    } else {
                        task_prefix_open = false;
                    }
                }
            }
        }
        let (kind_index, name_buckets) =
            build_name_index_from_chunks(chunks, sorted_tasks, &kind_counts, alloc)?;
        table.kind_index = kind_index;
        replace_linear(&mut table.name_buckets, name_buckets).drop_with(alloc.local());

        // 2. Validate every cell's defining `TaskId` exists in `chunks` and detect the maximal
        //    strictly ascending `(TaskId, Cell)` prefix `0..sorted_cells`.
        let mut sorted_cells = 0u32;
        let mut max_sorted_cell_tid = 0u32;
        let mut prev_cell: Option<(TaskId, Cell)> = None;
        let mut cell_prefix_open = true;
        for (c_idx, chunk) in chunks.iter().take(cell_chunks_len).enumerate() {
            for (slot, &(of, cell)) in chunk.cells.iter().enumerate() {
                if chunks
                    .get(of.chunk_index())
                    .and_then(|tc| tc.raw_name(of.slot_index()))
                    .is_none()
                {
                    return Err(PagesError::Count { page: ROOT_PAGE, count: of.0 });
                }
                let _cno = CellNo::from_parts(c_idx, slot)
                    .ok_or(PagesError::Count { page: ROOT_PAGE, count: u32::MAX })?;
                if cell_prefix_open && sorted_cells < u32::MAX {
                    let pair = (of, cell);
                    if prev_cell.map_or(true, |p| pair > p) {
                        prev_cell = Some(pair);
                        sorted_cells = sorted_cells.saturating_add(1);
                        max_sorted_cell_tid = of.0;
                    } else {
                        cell_prefix_open = false;
                    }
                }
            }
        }
        let cell_offsets =
            build_cell_offsets_from_chunks(chunks, sorted_cells, max_sorted_cell_tid, alloc)?;
        replace_linear(&mut table.cell_offsets, cell_offsets).drop_with(alloc.local());

        let tail_live_est = total_live.saturating_sub(crate::pages::bep7::sat_usize(sorted_tasks_live));
        let tail_cells_est = total_cells.saturating_sub(crate::pages::bep7::sat_usize(sorted_cells));
        table.task_chunks_len = task_chunks_len;
        table.cell_chunks_len = cell_chunks_len;
        table.sorted_tasks = sorted_tasks;
        table.sorted_tasks_live = sorted_tasks_live;
        table.sorted_cells = sorted_cells;
        table.name_to_id.try_reserve(tail_live_est)
            .map_err(|why| PagesError::allocation(ROOT_PAGE, "decoded task index", why))?;
        table.cell_to_no.try_reserve(tail_cells_est)
            .map_err(|why| PagesError::allocation(ROOT_PAGE, "decoded cell index", why))?;

        // 3. Populate and duplicate-check any post-prefix delta tasks (`id >= sorted_tasks`).
        let mut skip_tasks = crate::pages::bep7::sat_usize(table.sorted_tasks);
        for (c_idx, chunk) in table.chunks.iter().take(table.task_chunks_len).enumerate() {
            let start_slot = skip_tasks.min(chunk.names.len());
            skip_tasks -= start_slot;
            for slot in start_slot..chunk.names.len() {
                if let Some(name) = chunk.get(slot) {
                    let id = TaskId::from_parts(c_idx, slot)
                        .ok_or(PagesError::Count { page: ROOT_PAGE, count: u32::MAX })?;
                    if table.lookup_sorted_task(name).is_some() {
                        return Err(PagesError::Unsorted {
                            page: ROOT_PAGE,
                            section: "task table duplicate live name",
                            at: id.0,
                        });
                    }
                    let key = NameKey(name);
                    match table.name_to_id.entry(key) {
                        Entry::Occupied(_) => {
                            return Err(PagesError::Unsorted {
                                page: ROOT_PAGE,
                                section: "task table duplicate live name",
                                at: id.0,
                            });
                        }
                        Entry::Vacant(vacant) => {
                            let _ins = vacant.insert(id);
                        }
                    }
                }
            }
        }

        // 4. Populate and duplicate-check any post-prefix delta cells (`cno >= sorted_cells`).
        let mut skip_cells = crate::pages::bep7::sat_usize(table.sorted_cells);
        for (c_idx, chunk) in table.chunks.iter().take(table.cell_chunks_len).enumerate() {
            let start_slot = skip_cells.min(chunk.cells.len());
            skip_cells -= start_slot;
            for (slot, &(of, cell)) in chunk.cells.iter().enumerate().skip(start_slot) {
                let cno = CellNo::from_parts(c_idx, slot)
                    .ok_or(PagesError::Count { page: ROOT_PAGE, count: u32::MAX })?;
                if table.lookup_sorted_cell(of, cell).is_some() {
                    return Err(PagesError::Unsorted {
                        page: ROOT_PAGE,
                        section: "task table duplicate cell",
                        at: cno.0,
                    });
                }
                let key = CompactCellKey { of: of.0, cell };
                match table.cell_to_no.entry(key) {
                    Entry::Occupied(_) => {
                        return Err(PagesError::Unsorted {
                            page: ROOT_PAGE,
                            section: "task table duplicate cell",
                            at: cno.0,
                        });
                    }
                    Entry::Vacant(vacant) => {
                        let _ins = vacant.insert(cno);
                    }
                }
            }
        }

        Ok(table)
    }

    /// Allocate the journal before moving either map out of the table.
    pub(crate) fn edit(&mut self) -> Result<TaskEdit<'_, 'a>, PagesError> {
        let alloc = self.alloc;
        let mut base = blaze_own::Box::try_new_in(EditBase {
            chunks: self.chunks.len(),
            task_chunks: self.task_chunks_len,
            cell_chunks: self.cell_chunks_len,
            sorted_live: self.sorted_tasks_live,
            demoted: None,
            tails: CapVec::new(),
            slots: CapVec::new(),
            names: Map::new(MapOpts { hasher: DigestState, alloc, capacity: None }),
            cells: Map::new(MapOpts { hasher: DigestState, alloc, capacity: None }),
            retired: CapVec::new(),
        }, alloc).map_err(|r| PagesError::allocation(ROOT_PAGE, "task edit journal", r.why))?;
        core::mem::swap(&mut self.name_to_id, &mut base.names);
        core::mem::swap(&mut self.cell_to_no, &mut base.cells);
        self.base = Some(base);
        Ok(TaskEdit { table: self })
    }

    /// Clones this table into `alloc` in `O(chunks + delta)` (zero rehashing of the sorted base).
    pub fn clone_in<'out>(&self, alloc: SharedAlloc<'out>) -> TaskTable<'out> {
        let mut table = TaskTable::with_plant_in(self.plant, alloc);
        with alloc = alloc.local() {
            table.chunks.reserve_exact(self.chunks.len());
            table.name_buckets.extend_from_slice(self.name_buckets.as_slice());
            table.cell_offsets.extend_from_slice(self.cell_offsets.as_slice());
        }
        for chunk in self.chunks.iter() {
            let copy = chunk.clone_in(alloc);
            with alloc = alloc.local() { table.chunks.push(copy); }
        }
        table.name_to_id.reserve(self.name_to_id.len());
        for (&key, &id) in self.name_to_id.iter() {
            let _prev = table.name_to_id.insert(key, id);
        }
        table.cell_to_no.reserve(self.cell_to_no.len());
        for (&key, &cno) in self.cell_to_no.iter() {
            let _prev = table.cell_to_no.insert(key, cno);
        }
        if let Some(base) = self.base.as_ref() {
            for (&key, &id) in base.names.iter() {
                if self.name_of(id) == Some(key.0) {
                    let _prev = table.name_to_id.insert(key, id);
                }
            }
            for (&key, &cno) in base.cells.iter() {
                let _prev = table.cell_to_no.insert(key, cno);
            }
        }
        table.task_chunks_len = self.task_chunks_len;
        table.cell_chunks_len = self.cell_chunks_len;
        table.sorted_tasks = self.sorted_tasks;
        table.sorted_tasks_live = self.sorted_tasks_live;
        table.kind_index = self.kind_index;
        table.sorted_cells = self.sorted_cells;
        table
    }
}

/// Only journaled mutations are available until the encoder publishes the keys.
pub(crate) struct TaskEdit<'edit, 'a> {
    table: &'edit mut TaskTable<'a>,
}

impl<'a> TaskEdit<'_, 'a> {
    /// Read the staged table without bypassing the mutation journal.
    pub(crate) fn table(&self) -> &TaskTable<'a> {
        self.table
    }

    pub(crate) fn intern_sorted_names(&mut self, names: &[Name]) -> Result<(), PagesError> {
        self.table.stage_intern_sorted_names(names)
    }

    pub(crate) fn intern_sorted_cells(&mut self, cells: &[(TaskId, Cell)]) -> Result<(), PagesError> {
        self.table.stage_intern_sorted_cells(cells)
    }

    pub(crate) fn intern_cold_sorted_cell_ids(&mut self, ids: &[&CellId]) -> Result<(), PagesError> {
        self.table.stage_intern_cold_sorted_cell_ids(ids)
    }

    pub(crate) fn intern(&mut self, name: Name) -> Result<TaskId, PagesError> {
        self.table.intern(name)
    }

    pub(crate) fn intern_cell_parts(&mut self, of: TaskId, cell: Cell) -> Result<CellNo, PagesError> {
        self.table.intern_cell_parts(of, cell)
    }

    pub(crate) fn tombstone(&mut self, name: Name) -> Result<Option<TaskId>, PagesError> {
        self.table.stage_tombstone(name)
    }

    pub(crate) fn commit(self, keys: &[Key]) -> Result<(), PagesError> {
        self.table.validate_chunk_keys(keys)?;
        self.publish(Some(keys))
    }

    fn publish(self, keys: Option<&[Key]>) -> Result<(), PagesError> {
        let table = &mut *self.table;
        let base = table.base.as_deref_mut().ok_or(PagesError::Total {
            page: ROOT_PAGE,
            field: "missing task edit journal",
        })?;
        // Complete both potentially allocating reserves while rollback is armed.
        base.names.try_reserve(table.name_to_id.len())
            .map_err(|why| PagesError::allocation(ROOT_PAGE, "committed task index", why))?;
        base.cells.try_reserve(table.cell_to_no.len())
            .map_err(|why| PagesError::allocation(ROOT_PAGE, "committed cell index", why))?;
        for key in base.retired.iter() {
            let _old = base.names.remove(key);
        }
        for (&key, &id) in table.name_to_id.iter() {
            let _old = base.names.insert(key, id);
        }
        for (&key, &no) in table.cell_to_no.iter() {
            let _old = base.cells.insert(key, no);
        }
        core::mem::swap(&mut table.name_to_id, &mut base.names);
        core::mem::swap(&mut table.cell_to_no, &mut base.cells);
        if let Some(keys) = keys {
            table.apply_chunk_keys(keys);
        }
        table.base = None;
        Ok(())
    }
}

impl Drop for TaskEdit<'_, '_> {
    fn drop(&mut self) {
        let table = &mut *self.table;
        let Some(mut base) = table.base.take() else { return };
        core::mem::swap(&mut table.name_to_id, &mut base.names);
        core::mem::swap(&mut table.cell_to_no, &mut base.cells);
        table.task_chunks_len = base.task_chunks;
        table.cell_chunks_len = base.cell_chunks;
        table.sorted_tasks_live = base.sorted_live;
        if base.chunks == 0 {
            // A cold edit may have built both indexes directly, without delta entries.
            table.sorted_tasks = 0;
            table.kind_index = [KindIndex::default(); KINDS];
            with alloc = table.alloc.local() { table.name_buckets.clear_and_free(); }
        } else if let Some((sorted, kinds, buckets)) = take_option(&mut base.demoted) {
            table.sorted_tasks = sorted;
            table.kind_index = kinds;
            replace_linear(&mut table.name_buckets, buckets).drop_with(table.alloc.local());
        }
        if base.cell_chunks == 0 {
            table.sorted_cells = 0;
            with alloc = table.alloc.local() { table.cell_offsets.clear_and_free(); }
        }
        // Restore overwritten slots before shortening either append stream.
        while let Some((id, name, tombstoned)) = base.slots.pop() {
            if let Some(chunk) = table.chunks.get_mut(id.chunk_index()) {
                let slot = id.slot_index();
                if let Some(dst) = chunk.names.get_mut(slot) {
                    *dst = name;
                    if tombstoned {
                        chunk.set_tombstone(slot);
                    } else {
                        chunk.clear_tombstone(slot);
                    }
                }
            }
        }
        while let Some(tail) = base.tails.pop() {
            if let Some(chunk) = table.chunks.get_mut(tail.index) {
                chunk.names.truncate(tail.names);
                chunk.cells.truncate(tail.cells);
                chunk.live_count = tail.live;
                chunk.dirty = tail.dirty;
            }
        }
        table.chunks.truncate(base.chunks);
    }
}

#[cfg(test)]
mod tests {
    use super::{
        CELL_CHUNK_SIZE, CapVec, Cell, CellId, CellNo, ContentId, DropWith, Key, Kind, LinearGuard,
        NAME_BYTES, Name, PagesError, ROOT_PAGE, Sealed, SharedAlloc, TASK_CHUNK_HEAD, TASK_CHUNK_SIZE,
        TOMBSTONE_BYTES, TaskChunk, TaskId, TaskTable, TaskTablePlant, content_key,
    };
    use crate::test_support::Require;

    #[test]
    fn refused_cell_intern_rolls_back_its_new_owner() {
        let cid = CellId { of: Name::units(), cell: Cell([7; 16]) };
        let events = blaze_own::testing::every_failure(&blaze_own::testing::TestHeap, |fail| {
            let erased = blaze_own::Erased::new(fail);
            let mut table = TaskTable::new_in(erased.shared());
            if let Err(error) = table.intern_cell(cid) {
                assert!(matches!(error, PagesError::Refused { .. }));
                assert_eq!(table.id_of(cid.of), None);
                assert_eq!(table.live_count(), 0);
                assert_eq!(table.cell_count(), 0);
                assert_eq!(table.chunk_count(), 0);
                assert_eq!(table.intern_cell(cid), Ok(CellNo(0)));
                assert_eq!(table.cell_id_of(CellNo(0)), Some(cid));
                return Err(error);
            }
            Ok(())
        }).require("each refused allocation rolls back");
        assert!(events > 0);
    }

    #[test]
    fn refused_sorted_indexes_and_chunk_decode_leave_no_partial_table() {
        let mut names = [Name::units(); 17];
        for (byte, name) in (0u8..17).zip(&mut names) {
            *name = Name::new(Kind::BodyCheck, ContentId([byte; 32]));
        }
        let pair = (TaskId(16), Cell([9; 16]));
        let heap = blaze_own::testing::heap().shared();
        let events = blaze_own::testing::every_failure(&blaze_own::testing::TestHeap, |fail| {
            let erased = blaze_own::Erased::new(fail);
            let mut table = TaskTable::new_in(erased.shared());
            if let Err(error) = table.intern_sorted_names(&names) {
                assert_eq!(table.live_count(), 0);
                assert_eq!(table.sorted_task_prefix_len(), 0);
                assert_eq!(table.chunk_count(), 0);
                return Err(error);
            }
            let before = table.encode_dirty(heap)?.0;
            if let Err(error) = table.intern_sorted_cells(&[pair]) {
                assert_eq!(table.sorted_cell_prefix_len(), 0);
                assert_eq!(table.cell_count(), 0);
                assert_eq!(table.cell_parts_of(CellNo(0)), None);
                assert_eq!(table.id_of(names[16]), Some(pair.0));
                assert_eq!(table.chunks[0].current_key(), Some(before[0]));
                return Err(error);
            }
            let (keys, puts) = table.encode_all(heap)?;
            let restored = TaskTable::decode_all(
                &keys, |key| puts.iter().find(|(k, _)| *k == key).map(|(_, bytes)| Sealed::hashed(key, bytes)), erased.shared(),
            )?;
            assert_eq!(restored.cell_parts_of(CellNo(0)), Some(pair));
            Ok(())
        }).require("each failed allocation is reported");
        assert!(events > 0);
    }

    #[test]
    fn refused_retirement_journal_keeps_live_owner_and_chunk_key() {
        let heap = blaze_own::testing::heap().shared();
        let name = Name::units();
        let events = blaze_own::testing::every_failure(&blaze_own::testing::TestHeap, |fail| {
            let erased = blaze_own::Erased::new(fail);
            let mut table = TaskTable::new_in(erased.shared());
            let id = table.intern(name)?;
            let keys = table.encode_dirty(heap)?.0;
            let mut edit = table.edit()?;
            let result = edit.tombstone(name);
            drop(edit);
            assert_eq!(table.id_of(name), Some(id));
            assert_eq!(table.name_of(id), Some(name));
            assert_eq!(table.live_count(), 1);
            assert_eq!(table.chunks[0].current_key(), Some(keys[0]));
            assert_eq!(result?, Some(id));
            Ok::<(), PagesError>(())
        }).require("retirement either fails cleanly or rolls back");
        assert!(events > 0);
    }

    #[test]
    fn bulk_edit_rolls_back_cold_indexes_and_warm_first_cells() {
        let alloc = blaze_own::testing::heap().shared();
        let mut table = TaskTable::new_in(alloc);
        let name = Name::units();
        let cid = CellId { of: name, cell: Cell([1; 16]) };
        {
            let mut edit = table.edit().require("journal");
            edit.intern_sorted_names(&[name]).require("cold names");
            edit.intern_cold_sorted_cell_ids(&[&cid]).require("cold cells");
            assert_eq!(edit.table().sorted_task_prefix_len(), 1);
            assert_eq!(edit.table().sorted_cell_prefix_len(), 1);
        }
        assert_eq!(table.chunk_count(), 0);
        assert_eq!(table.sorted_task_prefix_len(), 0);
        assert_eq!(table.sorted_cell_prefix_len(), 0);
        let id = table.intern(name).require("retry name");
        let keys = table.encode_dirty(alloc).require("encode task chunks").0;
        {
            let mut edit = table.edit().require("journal");
            edit.intern_sorted_cells(&[(id, cid.cell)]).require("first cell");
            assert_eq!(edit.table().cell_no_of(&cid), Some(CellNo(0)));
        }
        assert_eq!(table.cell_parts_of(CellNo(0)), None);
        assert_eq!(table.chunks[0].current_key(), Some(keys[0]));
        let invalid = [(id, cid.cell), (TaskId(1), cid.cell), (id, cid.cell)];
        assert!(table.intern_sorted_cells(&invalid).is_err());
        assert_eq!(table.cell_count(), 0);
        assert_eq!(table.chunks[0].current_key(), Some(keys[0]));
    }

    #[test]
    fn task_edit_restores_both_tails_and_retries() {
        let alloc = blaze_own::testing::heap().shared();
        let name = |n: u32| Name::new(Kind::BodyCheck, ContentId::of("edit", &n.to_le_bytes()));
        let end = u32::try_from(TASK_CHUNK_SIZE).require("chunk size");
        let mut table = TaskTable::from_names((0..end).map(name), alloc).require("prefix");
        let owner = table.id_of(name(0)).require("owner");
        let cell = Cell([1; 16]);
        let old = table.intern_cell_parts(owner, cell).require("base cell");
        let _encoded = table.encode_dirty(alloc).require("encode task chunks");
        let delta = table.intern(name(end)).require("dirty second chunk");
        let before = table.stage_dirty(alloc).require("encode task chunks").0;
        let added = name(end + 1);
        let extra = Cell([2; 16]);
        {
            let mut edit = table.edit().require("journal");
            let id = edit.intern(added).require("new task");
            let _new = edit.intern_cell_parts(id, extra).require("new cell");
            assert_eq!(edit.tombstone(name(0)), Ok(Some(owner)));
            assert_eq!(edit.tombstone(name(end)), Ok(Some(delta)));
            assert_eq!(edit.table().id_of(name(end)), None);
            assert_eq!(edit.table().live_count(), TASK_CHUNK_SIZE);
            assert!(edit.intern_cell_parts(TaskId(u32::MAX), cell).is_err());
            assert!(matches!(edit.commit(&[]), Err(PagesError::Total { field: "task chunk key count", .. })));
        }
        assert_eq!(table.stage_dirty(alloc).require("encode task chunks").0.as_slice(), before.as_slice());
        assert_eq!(table.chunks[0].current_key(), Some(before[0]));
        assert!(table.chunks[1].dirty);
        assert_eq!(table.id_of(name(0)), Some(owner));
        assert_eq!(table.id_of(name(end)), Some(delta));
        assert_eq!(table.id_of(added), None);
        assert_eq!(table.live_count(), TASK_CHUNK_SIZE + 1);
        assert_eq!(table.cell_count(), 1);
        assert_eq!(table.cell_no_of_parts(owner, cell), Some(old));
        let mut edit = table.edit().require("journal");
        let id = edit.intern(added).require("retry task");
        assert_eq!(id, TaskId(end + 1));
        let no = edit.intern_cell_parts(id, extra).require("retry cell");
        assert_eq!(no, CellNo(1));
        assert_eq!(edit.tombstone(name(end)), Ok(Some(delta)));
        let keys = edit.table().stage_dirty(alloc).require("encode task chunks").0;
        edit.commit(&keys).require("commit complete task edit");
        assert_eq!(table.id_of(name(end)), None);
        assert_eq!(table.id_of(added), Some(id));
        assert_eq!(table.cell_no_of_parts(id, extra), Some(no));
        assert!(table.stage_dirty(alloc).require("encode task chunks").1.is_empty());
    }

    #[test]
    #[cfg(panic = "unwind")]
    fn task_edit_unwinds_reuse_and_new_chunks() {
        let alloc = blaze_own::testing::heap().shared();
        let old = Name::new(Kind::BodyCheck, ContentId([1; 32]));
        let new = Name::new(Kind::BodyCheck, ContentId([2; 32]));
        let mut table = TaskTable::from_names([old, new], alloc).require("prefix");
        let id = table.tombstone(old).require("retire");
        let keys = table.encode_dirty(alloc).require("encode task chunks").0;
        table.set_plant(TaskTablePlant::StaleTaskIdReuse);
        let replacement = Name::new(Kind::BodyCheck, ContentId([3; 32]));
        let mut reached = false;
        let result = std::panic::catch_unwind(core::panic::AssertUnwindSafe(|| {
            let mut edit = table.edit().require("journal");
            assert_eq!(edit.intern(replacement).require("reuse"), id);
            for i in 0..=CELL_CHUNK_SIZE {
                let mut bytes = [0; 16];
                bytes[..8].copy_from_slice(&u64::try_from(i).require("cell index").to_le_bytes());
                let _no = edit.intern_cell_parts(id, Cell(bytes)).require("cell");
            }
            reached = true;
            panic!("executor unwind");
        }));
        assert!(result.is_err() && reached);
        assert_eq!(table.chunk_count(), 1);
        assert_eq!(table.cell_chunks_len, 0);
        assert_eq!(table.cell_count(), 0);
        assert_eq!(table.sorted_task_prefix_len(), 2);
        assert_eq!(table.raw_name_of(id), Some(old));
        assert_eq!(table.name_of(id), None);
        assert_eq!(table.id_of(replacement), None);
        assert_eq!(table.id_of(new), Some(TaskId(1)));
        assert_eq!(table.chunks[0].current_key(), Some(keys[0]));
    }

    #[test]
    fn task_chunk_reports_the_nonzero_reserved_byte() {
        let alloc = blaze_own::testing::heap().shared();
        for offset in [14u8, 15] {
            let (_, mut bytes) = TaskChunk::new_in(0, alloc).encode(alloc).require("encode task chunks");
            bytes[usize::from(offset)] = 0x80;
            let sealed = Sealed::hashed(content_key(&bytes), &bytes).require("hashed");
            assert_eq!(
                TaskChunk::decode(sealed, 0, alloc).err(),
                Some(PagesError::Tag { page: ROOT_PAGE, at: u32::from(offset), byte: 0x80 })
            );
        }
    }

    #[test]
    fn task_chunk_round_trips_all_kinds_and_rejects_unknown_tags() {
        let alloc = blaze_own::testing::heap().shared();
        let mut chunk = TaskChunk::new_in(0, alloc);
        for kind in Kind::ALL {
            with alloc = alloc.local() { chunk.names.push(Name::new(kind, ContentId([7; 32]))); }
            chunk.live_count += 1;
        }
        let (key, mut bytes) = chunk.encode(alloc).require("encode task chunks");
        let sealed = Sealed::hashed(key, &bytes).require("hashed");
        let decoded = TaskChunk::decode(sealed, 0, alloc).require("decode all kinds");
        let start = TASK_CHUNK_HEAD + TOMBSTONE_BYTES;
        for (slot, kind) in Kind::ALL.iter().copied().enumerate() {
            assert_eq!(bytes[start + slot * NAME_BYTES], kind.wire_byte());
            assert_eq!(decoded.get(slot), chunk.get(slot));
        }
        for byte in [0, 0xff] {
            bytes[start] = byte;
            let sealed = Sealed::hashed(content_key(&bytes), &bytes).require("hashed");
            assert_eq!(
                TaskChunk::decode(sealed, 0, alloc).err(),
                Some(PagesError::Tag { page: ROOT_PAGE, at: u32::try_from(start).require("name offset"), byte })
            );
        }
    }

    /// Previous persisted `TaskTable` chunk magic (`BEXT`) is rejected cleanly (rule 26 / `layouts.txt`).
    #[test]
    fn previous_task_chunk_magic_bext_is_rejected() {
        let alloc = blaze_own::testing::heap().shared();
        let mut old = [0u8; 524];
        old[..4].copy_from_slice(b"BEXT");
        let key = content_key(&old);
        let sealed = Sealed::hashed(key, &old).require("hashed");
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
        let tid0 = table.intern(t0).require("intern t0");
        assert_eq!(table.chunk_count(), 1);
        for i in 0u32..8_300 {
            let mut raw = [0u8; 16];
            raw[..4].copy_from_slice(&i.to_le_bytes());
            let cno = table.intern_cell_parts(tid0, Cell(raw)).require("intern cell");
            assert_eq!(cno.0, i);
        }
        assert_eq!(table.chunk_count(), 2, "8,300 cells spans 2 BEX2 chunks (8,192 + 108)");
        let (keys, puts) = table.encode_dirty(alloc).require("encode task chunks");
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
        .require("decode_all BEX2");
        assert_eq!(decoded.live_count(), 1);
        assert_eq!(decoded.cell_count(), 8_300);
        assert_eq!(decoded.cell_id_of(CellNo(8_299)), table.cell_id_of(CellNo(8_299)));
    }

    #[test]
    fn bulk_intern_cold_warm_tombstone_and_decode_parity() {
        let alloc = blaze_own::testing::heap().shared();
        let mut names = LinearGuard::new(
            with alloc = alloc.local() { CapVec::with_capacity(4_300) },
            |v: CapVec<Name>| v.drop_with(alloc.local()),
        );
        // 1. Small Kind (<= 16 items, bits == 0 direct search).
        for i in 0u32..8 {
            with alloc = alloc.local() { names.push(Name::new(Kind::Units, ContentId::of("w16b units", &i.to_le_bytes()))); }
        }
        // 2. Large Kind spanning > 1 task chunk (crosses 4,096 boundary).
        for i in 0u32..4_200 {
            with alloc = alloc.local() { names.push(Name::new(Kind::BodyCheck, ContentId::of("w16b body", &i.to_le_bytes()))); }
        }
        // 3. Adversarial colliding 4-byte prefix (> LINEAR_TASK_SCAN_MAX in one bucket, forces binary search).
        for i in 0u32..32 {
            let mut subj = [0u8; 32];
            if let Some(head) = subj.get_mut(0..4) {
                head.copy_from_slice(&[0xAA, 0xBB, 0xCC, 0xDD]);
            }
            if let Some(tail) = subj.get_mut(28..32) {
                tail.copy_from_slice(&i.to_be_bytes());
            }
            with alloc = alloc.local() { names.push(Name::new(Kind::Signature, ContentId(subj))); }
        }
        names.sort_unstable();
        names.dedup();

        // Build cells spanning > 1 cell chunk (8,500+ cells), including one task with 64 cells
        // straddling the 8,192 chunk boundary (exercises both > LINEAR_CELL_SCAN_MAX and cross-chunk search).
        let mut cell_ids = LinearGuard::new(
            with alloc = alloc.local() { CapVec::with_capacity(8_600) },
            |v: CapVec<CellId>| v.drop_with(alloc.local()),
        );
        for (idx, &owner) in names.iter().enumerate() {
            let per_task = if idx == 4_090 { 64 } else { 2 };
            for c in 0u32..per_task {
                let mut raw = [0u8; 16];
                raw[..4].copy_from_slice(&u32::try_from(idx).unwrap_or(0).to_le_bytes());
                raw[4..8].copy_from_slice(&c.to_le_bytes());
                with alloc = alloc.local() { cell_ids.push(CellId { of: owner, cell: Cell(raw) }); }
            }
        }
        cell_ids.sort_unstable();
        cell_ids.dedup();
        let mut cell_refs = LinearGuard::new(
            with alloc = alloc.local() { CapVec::with_capacity(cell_ids.len()) },
            |v: CapVec<&CellId>| v.drop_with(alloc.local()),
        );
        with alloc = alloc.local() { cell_refs.extend_from_iter(cell_ids.iter()); }

        // Incremental reference table.
        let mut inc = TaskTable::new_in(alloc);
        for &n in names.iter() {
            let _id = inc.intern(n).require("inc intern");
        }
        for cid in cell_ids.iter() {
            let _cno = inc.intern_cell(*cid).require("inc intern_cell");
        }

        // Cold bulk table using zero-copy two-pointer cell_ids path.
        let mut bulk = TaskTable::new_in(alloc);
        bulk.intern_sorted_names(&names).require("bulk names");
        bulk.intern_cold_sorted_cell_ids(&cell_refs).require("bulk cell_ids");

        // Causal proof (Rule 23): cold bulk path populated sorted prefix with zero hash-map fallback.
        assert_eq!(bulk.sorted_task_prefix_len(), names.len());
        assert_eq!(bulk.sorted_cell_prefix_len(), cell_ids.len());
        assert_eq!(bulk.live_count(), inc.live_count());
        assert_eq!(bulk.cell_count(), inc.cell_count());

        // Cold bulk table using `(TaskId, Cell)` slice path.
        let mut pairs = LinearGuard::new(
            with alloc = alloc.local() { CapVec::with_capacity(cell_ids.len()) },
            |v: CapVec<(TaskId, Cell)>| v.drop_with(alloc.local()),
        );
        for cid in cell_ids.iter() {
            let tid = inc.id_of(cid.of).require("tid");
            with alloc = alloc.local() { pairs.push((tid, cid.cell)); }
        }
        let mut bulk_pairs = TaskTable::new_in(alloc);
        bulk_pairs.intern_sorted_names(&names).require("bulk_pairs names");
        bulk_pairs.intern_sorted_cells(&pairs).require("bulk_pairs cells");
        assert_eq!(bulk_pairs.sorted_cell_prefix_len(), pairs.len());

        // Byte-for-byte BEX2 chunk parity across all three builders.
        let (inc_keys, inc_puts) = inc.encode_all(alloc).require("encode task chunks");
        let (bulk_keys, bulk_puts) = bulk.encode_all(alloc).require("encode task chunks");
        let (pair_keys, pair_puts) = bulk_pairs.encode_all(alloc).require("encode task chunks");
        assert_eq!(inc_keys, bulk_keys);
        assert_eq!(inc_keys, pair_keys);
        for ((_, ib), (_, bb)) in inc_puts.iter().zip(bulk_puts.iter()) {
            assert_eq!(ib.as_slice(), bb.as_slice());
        }
        for ((_, ib), (_, pb)) in inc_puts.iter().zip(pair_puts.iter()) {
            assert_eq!(ib.as_slice(), pb.as_slice());
        }

        // Every live task & cell lookup matches identically, and absent keys return None.
        for &n in names.iter() {
            assert_eq!(bulk.id_of(n), inc.id_of(n));
        }
        for cid in cell_ids.iter() {
            assert_eq!(bulk.cell_no_of(cid).map(|c| c.0), inc.cell_no_of(cid).map(|c| c.0));
        }
        let absent_name = Name::new(Kind::Lint, ContentId::of("w16b absent", b"x"));
        assert_eq!(bulk.id_of(absent_name), None);
        assert!(bulk.cell_no_of_parts(TaskId(0), Cell([0xFF; 16])).is_none());

        // Tombstone inside sorted prefix, double tombstone, re-intern into delta map, warm bulk append.
        let victim = names.get(123).copied().require("victim");
        assert_eq!(bulk.tombstone(victim), inc.tombstone(victim));
        assert_eq!(bulk.tombstone(victim), None);
        assert_eq!(bulk.id_of(victim), None);
        assert_eq!(bulk.live_count(), inc.live_count());

        let new_tid_bulk = bulk.intern(victim).require("re-intern bulk");
        let new_tid_inc = inc.intern(victim).require("re-intern inc");
        assert_eq!(new_tid_bulk, new_tid_inc);
        assert_eq!(bulk.id_of(victim), Some(new_tid_bulk));
        assert_eq!(bulk.live_count(), inc.live_count());

        let extra_names = [
            Name::new(Kind::Code, ContentId::of("w16b warm", b"a")),
            Name::new(Kind::Code, ContentId::of("w16b warm", b"b")),
        ];
        bulk.intern_sorted_names(&extra_names).require("warm bulk names");
        for &n in extra_names.iter() {
            let _id = inc.intern(n).require("warm inc names");
        }
        let warm0 = bulk.id_of(extra_names.first().copied().require("extra0")).require("warm0");
        let extra_cells = [
            (new_tid_bulk, Cell([0xEE; 16])),
            (warm0, Cell([0xDD; 16])),
            // Out-of-order `TaskId(0)` cell after higher `TaskId`s exercises the non-monotonic
            // delta-tail path in `decode_all` as well as ascending-tail prefix absorption.
            (TaskId(0), Cell([0xCC; 16])),
        ];
        bulk.intern_sorted_cells(&extra_cells).require("warm bulk cells");
        for &(of, c) in extra_cells.iter() {
            let _cno = inc.intern_cell_parts(of, c).require("warm inc cells");
        }

        let (inc_k2, inc_p2) = inc.encode_all(alloc).require("encode task chunks");
        let (bulk_k2, bulk_p2) = bulk.encode_all(alloc).require("encode task chunks");
        assert_eq!(inc_k2, bulk_k2);
        for ((_, ib), (_, bb)) in inc_p2.iter().zip(bulk_p2.iter()) {
            assert_eq!(ib.as_slice(), bb.as_slice());
        }

        // clone_in & decode_all round-trip preserves sorted prefix, tombstones, and delta tail.
        let cloned = bulk.clone_in(alloc);
        assert_eq!(cloned.sorted_task_prefix_len(), bulk.sorted_task_prefix_len());
        assert_eq!(cloned.id_of(victim), Some(new_tid_bulk));
        for &(of, c) in extra_cells.iter() {
            assert_eq!(
                cloned.cell_no_of_parts(of, c).map(|n| n.0),
                bulk.cell_no_of_parts(of, c).map(|n| n.0)
            );
        }

        let decoded = TaskTable::decode_all(
            &bulk_k2,
            |k| {
                bulk_p2
                    .iter()
                    .find(|(pk, _)| *pk == k)
                    .map(|(_, b)| Sealed::hashed(k, b))
            },
            alloc,
        )
        .require("decode_all with tombstone + re-intern + delta tail");
        assert_eq!(decoded.sorted_task_prefix_len(), names.len());
        assert_eq!(decoded.sorted_cell_prefix_len(), cell_ids.len() + 2);
        assert_eq!(decoded.live_count(), bulk.live_count());
        assert_eq!(decoded.cell_count(), bulk.cell_count());
        assert_eq!(decoded.id_of(victim), Some(new_tid_bulk));
        for &(of, c) in extra_cells.iter() {
            assert_eq!(
                decoded.cell_no_of_parts(of, c).map(|n| n.0),
                bulk.cell_no_of_parts(of, c).map(|n| n.0)
            );
        }
        let (dec_k, _) = decoded.encode_all(alloc).require("encode task chunks");
        assert_eq!(dec_k, bulk_k2);

        // StaleTaskIdReuse planted bug demotes sorted prefix cleanly and still reproduces reuse.
        let mut planted = TaskTable::new_in(alloc);
        planted.intern_sorted_names(names.get(..32).unwrap_or(&[])).require("planted init");
        let retired_id = planted.tombstone(names.get(5).copied().require("n5")).require("retire 5");
        planted.set_plant(TaskTablePlant::StaleTaskIdReuse);
        let reused_id = planted.intern(absent_name).require("planted reuse");
        assert_eq!(reused_id, retired_id, "StaleTaskIdReuse control must still alias tombstoned slot");
        assert_eq!(planted.id_of(absent_name), Some(retired_id));
        assert_eq!(planted.id_of(names.get(6).copied().require("n6")), Some(TaskId(6)));
    }

    #[test]
    fn decode_all_rejects_duplicate_live_name_and_duplicate_cell_across_prefix_boundary() {
        let alloc = blaze_own::testing::heap().shared();
        let n0 = Name::new(Kind::BodyCheck, ContentId::of("dup", b"0"));
        let n1 = Name::new(Kind::BodyCheck, ContentId::of("dup", b"1"));
        let (lo, hi) = if n0 < n1 { (n0, n1) } else { (n1, n0) };
        let c0 = Cell([1u8; 16]);

        // Duplicate live name: [lo, hi, lo] in chunk 0 (live lo in prefix collides with lo in tail).
        let mut bad_name_chunk = TaskChunk::new_in(0, alloc);
        with alloc = alloc.local() {
            bad_name_chunk.names.push(lo);
            bad_name_chunk.names.push(hi);
            bad_name_chunk.names.push(lo);
        }
        bad_name_chunk.live_count = 3;
        let (k, b) = bad_name_chunk.encode(alloc).require("encode task chunks");
        let err = TaskTable::decode_all(&[k], |want| (want == k).then(|| Sealed::hashed(k, &b)), alloc).err();
        assert_eq!(
            err,
            Some(PagesError::Unsorted {
                page: ROOT_PAGE,
                section: "task table duplicate live name",
                at: 2,
            })
        );

        // Duplicate cell: [(0, c0), (1, c0), (0, c0)] in chunk 0 (prefix collides with tail).
        let mut bad_cell_chunk = TaskChunk::new_in(0, alloc);
        with alloc = alloc.local() {
            bad_cell_chunk.names.push(lo);
            bad_cell_chunk.names.push(hi);
        }
        bad_cell_chunk.live_count = 2;
        with alloc = alloc.local() {
            bad_cell_chunk.cells.push((TaskId(0), c0));
            bad_cell_chunk.cells.push((TaskId(1), c0));
            bad_cell_chunk.cells.push((TaskId(0), c0));
        }
        let (kc, bc) = bad_cell_chunk.encode(alloc).require("encode task chunks");
        let err_c = TaskTable::decode_all(&[kc], |want| (want == kc).then(|| Sealed::hashed(kc, &bc)), alloc).err();
        assert_eq!(
            err_c,
            Some(PagesError::Unsorted {
                page: ROOT_PAGE,
                section: "task table duplicate cell",
                at: 2,
            })
        );
    }

    #[test]
    #[ignore = "scale benchmark: run explicitly with --release -- --ignored --nocapture"]
    fn bench_225k_tasks_350k_cells_bulk_vs_incremental() {
        let alloc = blaze_own::testing::heap().shared();
        let n_tasks = 225_000usize;
        let n_cells = 350_000usize;
        let kinds = [Kind::FileItems, Kind::Signature, Kind::BodyCheck, Kind::Code, Kind::ImplBucket];
        let mut names = LinearGuard::new(
            with alloc = alloc.local() { CapVec::with_capacity(n_tasks) },
            |v: CapVec<Name>| v.drop_with(alloc.local()),
        );
        for i in 0..n_tasks {
            let i_u64 = u64::try_from(i).unwrap_or(0);
            let mut h = i_u64.wrapping_mul(0x9E37_79B9_7F4A_7C15).wrapping_add(1);
            let mut subj = [0u8; 32];
            for chunk in subj.chunks_exact_mut(8) {
                h ^= h >> 30;
                h = h.wrapping_mul(0xBF58_476D_1CE4_E5B9);
                h ^= h >> 27;
                h = h.wrapping_mul(0x94D0_49BB_1331_11EB);
                h ^= h >> 31;
                chunk.copy_from_slice(&h.to_le_bytes());
            }
            with alloc = alloc.local() { names.push(Name::new(kinds[i % kinds.len()], ContentId(subj))); }
        }
        names.sort_unstable();
        names.dedup();
        let mut cell_ids = LinearGuard::new(
            with alloc = alloc.local() { CapVec::with_capacity(n_cells) },
            |v: CapVec<CellId>| v.drop_with(alloc.local()),
        );
        for i in 0..n_cells {
            let i_u64 = u64::try_from(i).unwrap_or(0);
            let owner = names[(i.wrapping_mul(7919)) % names.len()];
            let mut raw = [0u8; 16];
            raw[..8].copy_from_slice(&i_u64.to_le_bytes());
            raw[8..].copy_from_slice(&i_u64.wrapping_mul(0x517C_C1B7).to_le_bytes());
            with alloc = alloc.local() { cell_ids.push(CellId { of: owner, cell: Cell(raw) }); }
        }
        cell_ids.sort_unstable();
        cell_ids.dedup();
        let mut cell_refs = LinearGuard::new(
            with alloc = alloc.local() { CapVec::with_capacity(cell_ids.len()) },
            |v: CapVec<&CellId>| v.drop_with(alloc.local()),
        );
        with alloc = alloc.local() { cell_refs.extend_from_iter(cell_ids.iter()); }

        // Incremental reference
        let mut inc = TaskTable::new_in(alloc);
        inc.reserve(names.len(), cell_ids.len()).require("reserve task and cell indexes");
        for &n in names.iter() {
            let _id = inc.intern(n).require("inc intern");
        }
        let mut last_of: Option<(Name, TaskId)> = None;
        for cid in cell_ids.iter() {
            let of = match last_of {
                Some((pn, ptid)) if pn == cid.of => ptid,
                Some(_) | None => {
                    let tid = inc.id_of(cid.of).require("id_of");
                    last_of = Some((cid.of, tid));
                    tid
                }
            };
            let _cno = inc.intern_cell_parts(of, cid.cell).require("inc intern_cell");
        }

        // Bulk sorted cold path
        let mut table = TaskTable::new_in(alloc);
        table.intern_sorted_names(&names).require("bulk names");
        table.intern_cold_sorted_cell_ids(&cell_refs).require("bulk cells");

        assert_eq!(table.sorted_task_prefix_len(), names.len());
        assert_eq!(table.sorted_cell_prefix_len(), cell_ids.len());

        let mut acc = 0u64;
        for &n in names.iter() {
            acc = acc.wrapping_add(u64::from(table.id_of(n).require("id").0));
        }
        for cid in cell_ids.iter() {
            acc = acc.wrapping_add(u64::from(table.cell_no_of(cid).require("cno").0));
        }
        let cloned = table.clone_in(alloc);
        let (keys, puts) = table.encode_all(alloc).require("encode task chunks");
        let (inc_keys, _) = inc.encode_all(alloc).require("encode task chunks");
        assert_eq!(keys, inc_keys, "bulk BEX2 chunk keys must match incremental byte-for-byte");

        let mut put_map: blaze_hash::Map<Key, &[u8], blaze_hash::FixedState, SharedAlloc<'_>> =
            blaze_hash::Map::new(blaze_hash::MapOpts {
                hasher: blaze_hash::FixedState,
                alloc,
                capacity: Some(puts.len()),
            });
        for (k, b) in puts.iter() {
            let _prev = put_map.insert(*k, b.as_slice());
        }
        let decoded = TaskTable::decode_all(
            &keys,
            |k| put_map.get(&k).map(|b| Sealed::hashed(k, b)),
            alloc,
        )
        .require("decode_all");
        assert!(acc > 0);
        assert_eq!(cloned.live_count(), names.len());
        assert_eq!(decoded.sorted_task_prefix_len(), names.len());
        assert_eq!(decoded.sorted_cell_prefix_len(), cell_ids.len());
        assert_eq!(decoded.cell_count(), cell_ids.len());
    }
}
