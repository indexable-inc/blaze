//! `BEP9` compact Structure-of-Arrays (SoA) stored answer page codec.
//!
//! Both wire profiles keep the `BEP8` layout under `PAGE_MAGIC = b"BEP9"`:
//! 1. **Compact `TaskTable` + global `CellTable` delta-varint mode (`PAGE_FLAG_COMPACT`)**:
//!    - `names_dict` is EMPTY (`names_count == 0`) AND `cells_dict` is EMPTY (`cells_count == 0`):
//!      100% elimination of BOTH 33-byte `Name` AND 20-byte `(TaskId, Cell)` per-page duplication
//!      via global chunked `BEX2` [`TaskTable`] (`TaskId(u32)` + `CellNo(u32)`).
//!    - Inline `ROWS.defines`: `defs x (cell: [u8; 16], digest_idx: u32)` (20 B, sorted by `Cell`),
//!      so `StoredRow::defines()` and `define_of()` remain zero-`TaskTable`, zero-alloc, and 8 B
//!      smaller than `BEP7`.
//!    - Delta-varint generation-checked `ROWS.reads`: `reads_byte_len: u32` + LEB128 delta-1 varint
//!      over strictly ascending global `CellNo(u32)` (~1.1–1.5 B/read instead of 24 B/read in `BEP7`!)
//!      + optional sparse `bloom_runs: [(read_idx: u16, bloom: u128)]`.
//!    - `CELLS`: global `CellNo(u32)` + 16-byte BLAKE3 digest prefix inline + `moved_at: Gen(u64)` (28 B).
//!    - Delta-varint SoA `READERS`: `cell_no: u32 | count: u32 | rflags: u8 | pad[3] | ids_byte_len: u32`
//!      + LEB128 delta-1 varint over strictly ascending global `TaskId(u32)` (~1.1 B/edge) +
//!      automatic sparse `(reader_idx: u32, bloom: u128)` vs dense `count x u128` `ModBloom` column.
//! 2. **Self-contained mode (`page_flags == 0`)**:
//!    - Keeps per-page `names_dict`, `cells_dict`, and full seen digests so standalone
//!      `VerifiedPage::open(sealed, page, bits)` without a `TaskTable` works with zero breakage.
//!
//! Every page is read in place with zero allocations and zero `unsafe`, and two builders of the
//! same page always emit bit-identical bytes (Rule 25).

use blaze_drive::key::{Key, Name};
use blaze_hash::{DigestKey, DigestState, Map, MapOpts, digest_word};
use blaze_id::ContentId;
use blaze_own::{Alloc, DropWith, LinearGuard, SharedAlloc, cap::Vec};
use crate::last::{guard_column, guarded_column};

use super::view::{self, PageDicts, VerifiedPage};
use super::{
    CAUSES, CELL, CELLS, FAILED, FILE_MEMBER, FILES, ID, INDEXED, INLINE, NAME, OWED_CELLS,
    OWED_TASKS, PAGE_MAGIC, READERS, RECORDS, ROWS, SECTIONS, SVec, put_id, put_name, put_phase,
    PageMetadata, PagesError,
};
use crate::engine::{Cause, CellId, Gen, Planned, Row, SMap};
use crate::overlay::ModBloom;
use crate::readers::NameKey;
use crate::task_table::{TaskId, TaskTable};

pub(super) const IDX: usize = 4;

/// Page header flag: page uses global `TaskTable` `TaskId(u32)` (empty `names_dict`).
pub const PAGE_FLAG_TASK_TABLE: u8 = 1;
/// Page header flag: `ROWS.reads` are generation-checked & canonically sorted (no per-read
/// `digest_idx`, no `by_cell`).
pub const PAGE_FLAG_GEN_READS: u8 = 2;
/// Page header flag: `CELLS` stores 16-byte BLAKE3 digest prefix inline (`[u8; 16]`) + `u64` gen.
pub const PAGE_FLAG_CELL_PREFIX16: u8 = 4;
/// Page header flag: page uses global `CellNo(u32)` (empty `cells_dict`), inline 20-byte
/// `ROWS.defines`, and LEB128 delta-1 varint encoding for `ROWS.reads` and `READERS`.
pub const PAGE_FLAG_GLOBAL_CELLS_DELTA: u8 = 8;
/// Combined compact `BEP9` page flags.
pub const PAGE_FLAG_COMPACT: u8 =
    PAGE_FLAG_TASK_TABLE | PAGE_FLAG_GEN_READS | PAGE_FLAG_CELL_PREFIX16 | PAGE_FLAG_GLOBAL_CELLS_DELTA;

/// Row flag bit 3: row carries trailing `bloom_count: u16 | bloom_count x (read_idx: u16, bloom: u128)`.
pub(super) const HAS_BLOOMS: u8 = 8;
/// `READERS` entry flag bit 0: entry carries a dense parallel `count x u128` Bloom column.
pub(super) const READER_FLAG_BLOOMS: u8 = 1;
/// `READERS` entry flag bit 1: entry carries a sparse `bloom_count: u32 | bloom_count x (reader_idx: u32, bloom: u128)` Bloom column.
pub(super) const READER_FLAG_SPARSE_BLOOMS: u8 = 2;
/// Fixed header before a self-contained `READERS` entry's SoA columns: `cell_idx u32 | count u32 | flags u8 | pad [3]`.
pub(super) const READER_HEAD_V7: usize = IDX + 4 + 1 + 3;
/// Fixed header before a compact delta-varint `READERS` entry: `cell_no u32 | count u32 | flags u8 | pad [3] | ids_byte_len u32`.
pub(super) const READER_HEAD_V8_DELTA: usize = READER_HEAD_V7 + 4;
/// One sparse reader bloom entry: `reader_idx u32 | bloom u128`.
pub(super) const SPARSE_BLOOM_ENTRY: usize = 4 + 16;
/// One sparse row bloom run: `read_idx u16 | bloom u128`.
pub(super) const BLOOM_RUN_V7: usize = 2 + 16;
/// Truncated BLAKE3 cell digest prefix stored in compact `CELLS` entries.
pub(super) const CELL_PREFIX_LEN: usize = 16;

/// Fixed header before the `(n + 1)` start table:
/// `magic [4] | bits [1] | index [4] | page_flags [1] | names_count [4] | cells_count [4] | ids_count [4] | 8 x count [32]`.
pub(super) const HEAD_V7: usize = 4 + 1 + 4 + 1 + 4 * 3 + 4 * SECTIONS;
/// One `cells_dict` entry (self-contained mode): `of_idx u32 | cell [16]`.
pub(super) const DICT_CELL: usize = IDX + CELL;
/// Fixed prefix of a `BEP9` row (44 bytes):
/// `name_or_id | key_idx | phase [3] | file_or_id | source_idx | out_idx | serial u64 | findings u32 | flags u8 | defines u32 | reads u32`.
pub(super) const ROW_FIXED_V7: usize = IDX + IDX + 3 + IDX + IDX + IDX + 8 + 4 + 1 + 4 + 4;
/// One self-contained `BEP9` row define entry: `cell_idx u32 | digest_idx u32`.
pub(super) const DEFINE_V7: usize = IDX + IDX;
/// One compact `BEP9` inline row define entry: `cell [16] | digest_idx u32`.
pub(super) const DEFINE_V8_COMPACT: usize = CELL + IDX;
/// One self-contained `BEP9` row read entry: `cell_idx u32 | digest_idx u32`.
pub(super) const READ_V7_FULL: usize = IDX + IDX;
/// One fixed generation-checked row read entry (legacy non-delta): `cell_idx u32`.
pub(super) const READ_V7_GEN: usize = IDX;
/// One self-contained `BEP9` `CELLS` entry: `cell_idx u32 | digest_idx u32 | gen u64`.
pub(super) const CELL_ENTRY_V7_FULL: usize = IDX + IDX + 8;
/// One compact `BEP9` `CELLS` entry: `cell_no u32 | digest_prefix [16] | gen u64`.
pub(super) const CELL_ENTRY_V7_COMPACT: usize = IDX + CELL_PREFIX_LEN + 8;
/// One `BEP9` `OWED_CELLS` entry: `cell_no_or_idx u32 | gen u64`.
pub(super) const OWED_CELL_V7: usize = IDX + 8;
/// One `BEP9` `OWED_TASKS` entry: `name_or_id u32 | phase [3] | source_idx u32 | file_or_id u32`.
pub(super) const OWED_TASK_V7: usize = IDX + 3 + IDX + IDX;
/// One `BEP9` `FILES` member entry: `name_or_id u32 | standing u8 | key_idx u32 | phase [3] | source_idx u32`.
pub(super) const FILE_MEMBER_V7: usize = IDX + 1 + IDX + 3 + IDX;
/// Short `BEP9` `CAUSES` entry (`New`, `KeyMoved`, `Owed`, `Inline`): `name_or_id u32 | gen u64 | tag u8`.
pub(super) const CAUSE_SHORT_V7: usize = IDX + 8 + 1;
/// Full `BEP9` `CAUSES` entry (`ReadMoved`): short prefix + `cell_no_or_idx u32 | was_idx u32 | now_idx u32`.
pub(super) const CAUSE_READ_MOVED_V7: usize = CAUSE_SHORT_V7 + IDX + IDX + IDX;
/// One `BEP9` `RECORDS` entry: `name_or_id u32 | key_idx u32`.
pub(super) const RECORD_V7: usize = IDX + IDX;

/// First 16 bytes of a 32-byte BLAKE3 `ContentId` digest.
#[inline]
pub fn digest_prefix16(digest: &ContentId) -> [u8; CELL_PREFIX_LEN] {
    let mut prefix = [0; CELL_PREFIX_LEN];
    for (dst, &src) in prefix.iter_mut().zip(digest.0.iter()) {
        *dst = src;
    }
    prefix
}

/// Encodes unsigned `v` as LEB128 into `out` (1 byte for `0..128`, 2 bytes for `128..16384`).
#[inline(always)]
pub(super) fn put_varint(out: &mut Vec<u8>, mut v: u32) using alloc: Alloc<'_> {
    loop {
        let [low, ..] = v.to_le_bytes();
        if v < 0x80 {
            out.push(low);
            return;
        }
        out.push(low | 0x80);
        v >>= 7;
    }
}

/// Saturating `usize -> u32` without `as` casts.
#[inline(always)]
pub(crate) fn sat_u32(n: usize) -> u32 {
    match u32::try_from(n) {
        Ok(v) => v,
        Err(_) => u32::MAX,
    }
}

/// Saturating `usize -> u16` without `as` casts.
#[inline(always)]
pub(crate) fn sat_u16(n: usize) -> u16 {
    match u16::try_from(n) {
        Ok(v) => v,
        Err(_) => u16::MAX,
    }
}

/// Saturating `usize -> u64` without `as` casts.
#[inline(always)]
pub(crate) fn sat_u64(n: usize) -> u64 {
    match u64::try_from(n) {
        Ok(v) => v,
        Err(_) => u64::MAX,
    }
}

/// Saturating `u32 -> usize` without `as` casts.
#[inline(always)]
pub(crate) fn sat_usize(n: u32) -> usize {
    match usize::try_from(n) {
        Ok(v) => v,
        Err(_) => usize::MAX,
    }
}

/// Checked `usize -> u32`, returning `None` on overflow.
#[inline(always)]
pub(crate) fn opt_u32(n: usize) -> Option<u32> {
    match u32::try_from(n) {
        Ok(v) => Some(v),
        Err(_) => None,
    }
}

/// Decodes one unsigned LEB128 `u32` from `bytes`, advancing the slice. Fast-paths 1-byte deltas.
#[inline(always)]
pub(super) fn decode_varint(bytes: &mut &[u8]) -> Option<u32> {
    let (&b0, tail) = bytes.split_first()?;
    if b0 < 0x80 {
        *bytes = tail;
        return Some(u32::from(b0));
    }
    decode_varint_slow(bytes)
}

#[cold]
#[inline(never)]
fn decode_varint_slow(bytes: &mut &[u8]) -> Option<u32> {
    let mut val = 0u32;
    let mut remaining = *bytes;
    for shift in [0, 7, 14, 21, 28] {
        let (&b, rest) = remaining.split_first()?;
        // Reject redundant leading zero groups and bits beyond u32.
        if (shift > 0 && b == 0) || (shift == 28 && (b & 0xF0) != 0) {
            return None;
        }
        val |= u32::from(b & 0x7F) << shift;
        if b < 0x80 {
            *bytes = rest;
            return Some(val);
        }
        remaining = rest;
    }
    None
}

/// Encodes a strictly ascending slice of `u32` IDs as LEB128 delta-1 varints into `out`.
/// Returns `(start, end)` range inside `out`.
#[inline]
fn encode_delta_u32(ids: impl Iterator<Item = u32>, out: &mut Vec<u8>) -> Result<(usize, usize), &'static str> using alloc: Alloc<'_> {
    let start = out.len();
    let mut iter = ids;
    if let Some(mut prev) = iter.next() {
        put_varint(out, prev);
        for cur in iter {
            let delta = cur.checked_sub(prev).and_then(|d| d.checked_sub(1)).ok_or("strictly increasing compact IDs")?;
            put_varint(out, delta);
            prev = cur;
        }
    }
    Ok((start, out.len()))
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct IdKey(ContentId);

impl DigestKey for IdKey {
    #[inline(always)]
    fn digest_word(&self) -> u64 {
        digest_word(&self.0.0)
    }
}

/// Deterministic dictionary builder for `BEP9` pages.
///
/// - When `tasks` is `Some` (compact `TaskTable` + global `CellTable` mode): BOTH `names` AND
///   `cells` stay completely EMPTY (`0` bytes on page, zero per-page `name_map`/`cell_map`
///   allocations!). Only `ids` (`ContentId`s referenced on this page) is built.
/// - When `tasks` is `None` (self-contained mode): collects unique `Name`, `CellId`, `ContentId`,
///   sorts each strictly ascending, and assigns canonical `0..len` indices.
pub(super) struct DictBuilder<'r, 't, 's> {
    tasks: Option<&'r TaskTable<'t>>,
    names: Vec<Name>,
    name_map: Map<NameKey, u32, DigestState, Alloc<'s>>,
    cells: Vec<CellId>,
    cell_map: Map<CellId, u32, DigestState, Alloc<'s>>,
    ids: Vec<ContentId>,
    id_map: Map<IdKey, u32, DigestState, Alloc<'s>>,
}

impl<'r, 't, 's> DictBuilder<'r, 't, 's> {
    pub(super) fn new_with_tasks_in(tasks: Option<&'r TaskTable<'t>>, alloc: Alloc<'s>) -> Self {
        Self {
            tasks,
            names: Vec::new(),
            name_map: Map::new(MapOpts { hasher: DigestState, alloc, capacity: None }),
            cells: Vec::new(),
            cell_map: Map::new(MapOpts { hasher: DigestState, alloc, capacity: None }),
            ids: Vec::new(),
            id_map: Map::new(MapOpts { hasher: DigestState, alloc, capacity: None }),
        }
    }

    #[inline]
    pub(super) fn is_task_table(&self) -> bool {
        self.tasks.is_some()
    }

    #[inline]
    pub(super) fn add_name(&mut self, name: Name) using alloc: Alloc<'_> {
        if self.tasks.is_some() {
            return;
        }
        let key = NameKey(name);
        if self.name_map.get(&key).is_none() {
            self.name_map.insert(key, 0);
            self.names.push(name);
        }
    }

    #[inline]
    pub(super) fn add_cell(&mut self, cell: CellId) using alloc: Alloc<'_> {
        if self.tasks.is_some() {
            return;
        }
        self.add_name(cell.of);
        if self.cell_map.get(&cell).is_none() {
            self.cell_map.insert(cell, 0);
            self.cells.push(cell);
        }
    }

    #[inline]
    pub(super) fn add_id(&mut self, id: ContentId) using alloc: Alloc<'_> {
        let key = IdKey(id);
        if self.id_map.get(&key).is_none() {
            self.id_map.insert(key, 0);
            self.ids.push(id);
        }
    }

    fn finalize(&mut self) -> Result<(), &'static str> {
        if self.tasks.is_none() {
            self.names.sort_unstable();
            for (i, &n) in self.names.iter().enumerate() {
                self.name_map.insert(NameKey(n), opt_u32(i).ok_or("dictionary index")?);
            }
            self.cells.sort_unstable();
            for (i, &c) in self.cells.iter().enumerate() {
                self.cell_map.insert(c, opt_u32(i).ok_or("dictionary index")?);
            }
        }
        self.ids.sort_unstable();
        for (i, &id) in self.ids.iter().enumerate() {
            self.id_map.insert(IdKey(id), opt_u32(i).ok_or("dictionary index")?);
        }
        Ok(())
    }

    pub(super) fn names_len(&self) -> usize {
        self.names.len()
    }

    pub(super) fn cells_len(&self) -> usize {
        self.cells.len()
    }

    pub(super) fn ids_len(&self) -> usize {
        self.ids.len()
    }

    #[inline]
    fn name_idx(&self, name: Name) -> Result<u32, &'static str> {
        match self.tasks {
            Some(tasks) => tasks.id_of(name).map(|id| id.0).ok_or("task table"),
            None => self.name_map.get(&NameKey(name)).copied().ok_or("name dictionary"),
        }
    }

    #[inline]
    fn cell_idx(&self, cell: &CellId) -> Result<u32, &'static str> {
        match self.tasks {
            Some(tasks) => tasks.cell_no_of(cell).map(|cno| cno.0).ok_or("cell table"),
            None => self.cell_map.get(cell).copied().ok_or("cell dictionary"),
        }
    }

    #[inline]
    fn id_idx(&self, id: &ContentId) -> Result<u32, &'static str> {
        self.id_map.get(&IdKey(*id)).copied().ok_or("digest dictionary")
    }

    fn write_dicts(&self, out: &mut SVec<'_, u8>) -> Result<(), &'static str> {
        if self.tasks.is_none() {
            for &n in self.names.iter() {
                put_name(out, n);
            }
            for c in self.cells.iter() {
                out.extend_from_slice(&self.name_idx(c.of)?.to_le_bytes());
                out.extend_from_slice(&c.cell.0);
            }
        }
        for id in self.ids.iter() {
            put_id(out, id);
        }
        Ok(())
    }
}

/// Byte offset where the first section entry begins in a `BEP9` page.
pub(super) fn body_start_v7(entries: usize, names: usize, cells: usize, ids: usize) -> Option<usize> {
    let starts = entries.checked_add(1)?.checked_mul(IDX)?;
    let n_bytes = names.checked_mul(NAME)?;
    let c_bytes = cells.checked_mul(DICT_CELL)?;
    let i_bytes = ids.checked_mul(ID)?;
    HEAD_V7
        .checked_add(starts)?
        .checked_add(n_bytes)?
        .checked_add(c_bytes)?
        .checked_add(i_bytes)
}

#[inline]
pub(super) fn row_len_v7(
    defines: usize,
    reads: usize,
    indexed: bool,
    gen_reads: bool,
    bloom_runs: usize,
) -> usize {
    let reads_bytes = if gen_reads {
        READ_V7_GEN.saturating_mul(reads)
    } else {
        READ_V7_FULL
            .saturating_mul(reads)
            .saturating_add(if indexed { IDX.saturating_mul(reads) } else { 0 })
    };
    let bloom_bytes = if bloom_runs > 0 {
        2usize.saturating_add(BLOOM_RUN_V7.saturating_mul(bloom_runs))
    } else {
        0
    };
    ROW_FIXED_V7
        .saturating_add(DEFINE_V7.saturating_mul(defines))
        .saturating_add(reads_bytes)
        .saturating_add(bloom_bytes)
}

#[inline]
pub(super) fn row_len_v8_compact(defines: usize, reads_varint_bytes: usize, bloom_runs: usize) -> usize {
    let bloom_bytes = if bloom_runs > 0 {
        2usize.saturating_add(BLOOM_RUN_V7.saturating_mul(bloom_runs))
    } else {
        0
    };
    ROW_FIXED_V7
        .saturating_add(DEFINE_V8_COMPACT.saturating_mul(defines))
        .saturating_add(4)
        .saturating_add(reads_varint_bytes)
        .saturating_add(bloom_bytes)
}

#[inline]
pub(super) fn readers_len_v7(count: usize, has_blooms: bool) -> usize {
    let ids = IDX.saturating_mul(count);
    let blooms = if has_blooms { 16usize.saturating_mul(count) } else { 0 };
    READER_HEAD_V7.saturating_add(ids).saturating_add(blooms)
}

#[inline]
pub(super) fn readers_bloom_layout(count: usize, non_all_blooms: usize) -> (u8, usize) {
    if non_all_blooms == 0 {
        return (0, 0);
    }
    let sparse_bytes = 4usize.saturating_add(non_all_blooms.saturating_mul(SPARSE_BLOOM_ENTRY));
    let dense_bytes = count.saturating_mul(16);
    if sparse_bytes < dense_bytes {
        (READER_FLAG_SPARSE_BLOOMS, sparse_bytes)
    } else {
        (READER_FLAG_BLOOMS, dense_bytes)
    }
}

#[inline]
pub(super) fn cause_len_v7(cause: Cause) -> usize {
    match cause {
        Cause::ReadMoved { .. } => CAUSE_READ_MOVED_V7,
        Cause::New | Cause::KeyMoved | Cause::Owed | Cause::Inline => CAUSE_SHORT_V7,
    }
}

pub(super) fn put_u32(out: &mut SVec<'_, u8>, value: usize) -> Result<(), &'static str> {
    put_idx(out, opt_u32(value).ok_or("page count or offset")?);
    Ok(())
}

pub(super) fn write_header_v7(
    page: &mut SVec<'_, u8>,
    bits: u8,
    index: u32,
    page_flags: u8,
    dicts: &DictBuilder<'_, '_, '_>,
    counts: [usize; SECTIONS],
) -> Result<(), &'static str> {
    page.extend_from_slice(PAGE_MAGIC);
    page.push(bits);
    page.extend_from_slice(&index.to_le_bytes());
    page.push(page_flags);
    put_u32(page, dicts.names_len())?;
    put_u32(page, dicts.cells_len())?;
    put_u32(page, dicts.ids_len())?;
    for count in counts {
        put_u32(page, count)?;
    }
    Ok(())
}

#[inline]
pub(super) fn put_idx(out: &mut SVec<'_, u8>, idx: u32) {
    out.extend_from_slice(&idx.to_le_bytes());
}

/// Borrowed view over row-level `ModBloom` masks during either whole-answer encoding (`ByReader` /
/// `Full`) or incremental `PageJob` merging (`Delta`), avoiding O(|edges| log |blooms|) B-tree probes.
#[derive(Clone, Copy)]
pub(super) enum RowBlooms<'r, 'm> {
    None,
    /// Pre-sorted `(reader, cell, bloom)` slice built once per whole-answer encode so each row
    /// probes ONCE via binary search instead of once per read edge.
    ByReader(&'r [(Name, CellId, ModBloom)]),
    Delta(&'r SMap<'m, (CellId, Name), Option<ModBloom>>),
}

impl<'r, 'm> RowBlooms<'r, 'm> {
    #[inline]
    pub(super) fn is_empty(self) -> bool {
        match self {
            Self::None => true,
            Self::ByReader(s) => s.is_empty(),
            Self::Delta(m) => m.is_empty(),
        }
    }

    /// Returns the subslice of `(reader, cell, bloom)` entries for `reader` when `ByReader` is
    /// active, or `None` if `reader` has zero blooms (O(log B) once per row!).
    #[inline]
    pub(super) fn slice_for_reader(self, reader: Name) -> Option<&'r [(Name, CellId, ModBloom)]> {
        let Self::ByReader(s) = self else { return None };
        let start = s.partition_point(|&(r, _, _)| r < reader);
        let end = s.partition_point(|&(r, _, _)| r <= reader);
        (end > start).then(|| s.get(start..end).unwrap_or(&[]))
    }

    #[inline]
    pub(super) fn get(self, id: CellId, reader: Name) -> Option<ModBloom> {
        match self {
            Self::None => None,
            Self::ByReader(_) => {
                let slice = self.slice_for_reader(reader)?;
                slice
                    .binary_search_by_key(&id, |&(_, cid, _)| cid)
                    .ok()
                    .and_then(|i| slice.get(i).map(|&(_, _, b)| b))
            }
            Self::Delta(m) => m.get(&(id, reader)).copied().flatten(),
        }
    }
}

#[inline]
pub(super) fn count_row_blooms(name: Name, row: &Row<'_>, blooms: RowBlooms<'_, '_>) -> usize {
    if blooms.is_empty() {
        return 0;
    }
    let mut count = 0usize;
    // Both the run count and each index are u16. The reverse READERS
    // column retains every filter even when this optional cache is full.
    for &(cid, _) in row.reads.iter().take(usize::from(u16::MAX) + 1) {
        if blooms.get(cid, name).is_some() {
            count += 1;
            if count == usize::from(u16::MAX) {
                break;
            }
        }
    }
    count
}

/// Pre-encoded scratch payload produced during Pass 1 (`collect_entry_v8`) for delta-varint
/// `ROWS` and `READERS` entries so Pass 2 (`write_entry_v8`) copies them in one `memcpy` with
/// zero re-sorting, zero duplicate `TaskTable` lookups, and zero double varint encoding.
#[derive(Clone, Copy)]
enum PreEncoded {
    None,
    RowReads {
        varint_start: usize,
        varint_end: usize,
        bloom_start: usize,
        bloom_count: u16,
    },
    Readers {
        varint_start: usize,
        varint_end: usize,
        rflags: u8,
        bloom_start: usize,
        bloom_end: usize,
    },
}

/// Source of one section entry when encoding, merging, or re-paging into a `BEP9` page.
#[derive(Clone, Copy)]
pub(super) enum EntrySource<'p, 'm> {
    /// Directly borrowed `Row` (zero flat staging buffer).
    RowRef {
        name: Name,
        row: &'p Row<'m>,
        blooms: RowBlooms<'p, 'm>,
    },
    /// Directly borrowed `CELLS` value (zero flat staging buffer).
    CellVal {
        id: CellId,
        digest: ContentId,
        moved: Gen,
    },
    /// Directly borrowed `OWED_CELLS` value.
    OwedCellVal {
        id: CellId,
        moved: Gen,
    },
    /// Directly borrowed `OWED_TASKS` value.
    OwedTaskVal {
        planned: Planned,
    },
    /// Flat staging bytes for `FILES` (only for the tiny set of changed files).
    FileFlat(&'p [u8]),
    /// Directly borrowed `CAUSES` value.
    CauseVal {
        name: Name,
        serial: Gen,
        cause: Cause,
    },
    /// Directly borrowed `RECORDS` value.
    RecordVal {
        name: Name,
        key: Key,
    },
    /// Contiguous reader slice plus optional parallel `ModBloom` slice (same length when `Some`).
    ReadersNames {
        id: CellId,
        names: &'p [Name],
        blooms: Option<&'p [ModBloom]>,
    },
    /// Contiguous `TaskId` slice (already sorted ascending by `TaskId`) plus optional parallel
    /// `ModBloom` slice — zero `Name` lookup during compact `READERS` encoding!
    ReadersIds {
        id: CellId,
        ids: &'p [TaskId],
        blooms: Option<&'p [ModBloom]>,
    },
    /// Existing `BEP9` entry borrowed zero-copy from a previous `VerifiedPage`.
    Existing {
        dicts: PageDicts<'p>,
        page_flags: u8,
        bytes: &'p [u8],
    },
}

impl<'p, 'm> EntrySource<'p, 'm> {
    pub(super) fn from_page(page: &'p VerifiedPage<'p>, bytes: &'p [u8]) -> Self {
        Self::Existing {
            dicts: page.dicts(),
            page_flags: page.page_flags(),
            bytes,
        }
    }
}

enum EntryError {
    Invalid(&'static str),
    Allocation(&'static str, blaze_own::AllocFailure),
}

impl From<&'static str> for EntryError {
    fn from(field: &'static str) -> Self {
        Self::Invalid(field)
    }
}

impl EntryError {
    fn at(self, page: u32) -> PagesError {
        match self {
            Self::Invalid(field) => PagesError::Total { page, field },
            Self::Allocation(field, why) => PagesError::allocation(page, field, why),
        }
    }
}

#[expect(clippy::too_many_arguments, reason = "pre-encode scratch buffers passed as refs to stay zero-stored-alloc")]
fn pre_encode_compact_row(
    name: Name,
    row: &Row<'_>,
    blooms: RowBlooms<'_, '_>,
    tasks: &TaskTable<'_>,
    varint_arena: &mut Vec<u8>,
    bloom_arena: &mut Vec<u8>,
    u32_buf: &mut Vec<u32>,
    pair_buf: &mut Vec<(u32, Option<ModBloom>)>,
) -> Result<(usize, PreEncoded), EntryError> using alloc: Alloc<'_> {
    let reader_slice = match blooms {
        RowBlooms::ByReader(_) => blooms.slice_for_reader(name),
        RowBlooms::None | RowBlooms::Delta(_) => None,
    };
    let has_any_bloom = match blooms {
        RowBlooms::None => false,
        RowBlooms::ByReader(_) => reader_slice.is_some(),
        RowBlooms::Delta(m) => !m.is_empty(),
    };
    let mut last_of: Option<(Name, TaskId)> = None;
    let mut lookup_cno = |cid: &CellId| -> Result<u32, &'static str> {
        let of = match last_of {
            Some((pn, ptid)) if pn == cid.of => ptid,
            None | Some(_) => match tasks.id_of(cid.of) {
                Some(tid) => {
                    last_of = Some((cid.of, tid));
                    tid
                }
                None => return Err("read owner in task table"),
            },
        };
        tasks.cell_no_of_parts(of, cid.cell).map(|c| c.0).ok_or("read in cell table")
    };
    let (v_start, v_end, b_start, b_count) = if !has_any_bloom {
        u32_buf.clear();
        u32_buf.try_reserve(row.reads.len()).map_err(|why| EntryError::Allocation("row read", why))?;
        let mut sorted = true;
        let mut prev = 0u32;
        for (i, &(cid, _)) in row.reads.iter().enumerate() {
            let cno = lookup_cno(&cid)?;
            if i > 0 && cno < prev {
                sorted = false;
            }
            prev = cno;
            u32_buf.push(cno);
        }
        if !sorted {
            u32_buf.sort_unstable();
        }
        let (vs, ve) = encode_delta_u32(u32_buf.iter().copied(), varint_arena)?;
        (vs, ve, 0usize, 0u16)
    } else {
        pair_buf.clear();
        pair_buf.try_reserve(row.reads.len()).map_err(|why| EntryError::Allocation("row bloom", why))?;
        let mut bc = 0usize;
        let mut sorted = true;
        let mut prev = 0u32;
        for (i, &(cid, _)) in row.reads.iter().enumerate() {
            let cno = lookup_cno(&cid)?;
            if i > 0 && cno < prev {
                sorted = false;
            }
            prev = cno;
            let b = match reader_slice {
                Some(rs) => rs
                    .binary_search_by_key(&cid, |&(_, c, _)| c)
                    .ok()
                    .and_then(|idx| rs.get(idx).map(|&(_, _, bm)| bm)),
                None => blooms.get(cid, name),
            };
            if b.is_some() {
                bc = bc.saturating_add(1);
            }
            pair_buf.push((cno, b));
        }
        if !sorted {
            pair_buf.sort_unstable_by_key(|&(cno, _)| cno);
        }
        let (vs, ve) = encode_delta_u32(pair_buf.iter().map(|&(id, _)| id), varint_arena)?;
        if bc == 0 {
            (vs, ve, 0usize, 0u16)
        } else {
            let bs = bloom_arena.len();
            let mut emitted = 0u16;
            for (idx, &(_, b)) in (0..=u16::MAX).zip(pair_buf.iter()) {
                if emitted == u16::MAX {
                    break;
                }
                if let Some(bloom) = b {
                    bloom_arena.extend_from_slice(&idx.to_le_bytes());
                    bloom_arena.extend_from_slice(&bloom.0.to_le_bytes());
                    emitted += 1;
                }
            }
            (vs, ve, bs, emitted)
        }
    };
    let bytes = v_end.checked_sub(v_start).ok_or("row varint range")?;
    let len = row_len_v8_compact(row.defines.len(), bytes, usize::from(b_count));
    Ok((
        len,
        PreEncoded::RowReads {
            varint_start: v_start,
            varint_end: v_end,
            bloom_start: b_start,
            bloom_count: b_count,
        },
    ))
}

#[expect(clippy::too_many_arguments, reason = "pre-encode scratch buffers passed as refs to stay zero-stored-alloc")]
fn pre_encode_compact_readers_names(
    names: &[Name],
    blooms: Option<&[ModBloom]>,
    tasks: &TaskTable<'_>,
    varint_arena: &mut Vec<u8>,
    bloom_arena: &mut Vec<u8>,
    u32_buf: &mut Vec<u32>,
    pair_buf: &mut Vec<(u32, Option<ModBloom>)>,
) -> Result<(usize, PreEncoded), EntryError> using alloc: Alloc<'_> {
    let count = names.len();
    let (v_start, v_end, rflags, b_start, b_end) = match blooms {
        None => {
            u32_buf.clear();
            u32_buf.try_reserve(count).map_err(|why| EntryError::Allocation("reader ID", why))?;
            let mut sorted = true;
            let mut prev = 0u32;
            for (i, &name) in names.iter().enumerate() {
                let tid = tasks.id_of(name).ok_or("reader in task table")?.0;
                if i > 0 && tid < prev {
                    sorted = false;
                }
                prev = tid;
                u32_buf.push(tid);
            }
            if !sorted {
                u32_buf.sort_unstable();
            }
            let (vs, ve) = encode_delta_u32(u32_buf.iter().copied(), varint_arena)?;
            (vs, ve, 0u8, 0usize, 0usize)
        }
        Some(bs) => {
            pair_buf.clear();
            pair_buf.try_reserve(count).map_err(|why| EntryError::Allocation("reader bloom", why))?;
            let mut non_all = 0usize;
            let mut sorted = true;
            let mut prev = 0u32;
            for (i, &name) in names.iter().enumerate() {
                let tid = tasks.id_of(name).ok_or("reader in task table")?.0;
                if i > 0 && tid < prev {
                    sorted = false;
                }
                prev = tid;
                let b = *bs.get(i).ok_or("reader bloom count")?;
                let opt = if b != ModBloom::ALL {
                    non_all = non_all.saturating_add(1);
                    Some(b)
                } else {
                    None
                };
                pair_buf.push((tid, opt));
            }
            if !sorted {
                pair_buf.sort_unstable_by_key(|&(tid, _)| tid);
            }
            let (vs, ve) = encode_delta_u32(pair_buf.iter().map(|&(id, _)| id), varint_arena)?;
            let (rflags, _) = readers_bloom_layout(count, non_all);
            let bs_off = bloom_arena.len();
            if rflags == READER_FLAG_SPARSE_BLOOMS {
                bloom_arena.extend_from_slice(&sat_u32(non_all).to_le_bytes());
                for (i, &(_, b_opt)) in pair_buf.iter().enumerate() {
                    if let Some(b) = b_opt {
                        bloom_arena.extend_from_slice(&sat_u32(i).to_le_bytes());
                        bloom_arena.extend_from_slice(&b.0.to_le_bytes());
                    }
                }
            } else if rflags == READER_FLAG_BLOOMS {
                for &(_, b_opt) in pair_buf.iter() {
                    let b = b_opt.unwrap_or(ModBloom::ALL);
                    bloom_arena.extend_from_slice(&b.0.to_le_bytes());
                }
            }
            (vs, ve, rflags, bs_off, bloom_arena.len())
        }
    };
    let len = READER_HEAD_V8_DELTA
        .saturating_add(v_end.checked_sub(v_start).ok_or("reader varint range")?)
        .saturating_add(b_end.checked_sub(b_start).ok_or("reader bloom range")?);
    Ok((
        len,
        PreEncoded::Readers {
            varint_start: v_start,
            varint_end: v_end,
            rflags,
            bloom_start: b_start,
            bloom_end: b_end,
        },
    ))
}

fn pre_encode_compact_readers_ids(
    ids: &[TaskId],
    blooms: Option<&[ModBloom]>,
    varint_arena: &mut Vec<u8>,
    bloom_arena: &mut Vec<u8>,
) -> Result<(usize, PreEncoded), EntryError> using alloc: Alloc<'_> {
    let count = ids.len();
    let (vs, ve) = encode_delta_u32(ids.iter().map(|id| id.0), varint_arena)?;
    let (rflags, b_start, b_end) = match blooms {
        None => (0u8, 0usize, 0usize),
        Some(bs) => {
            let non_all = bs.iter().filter(|&&b| b != ModBloom::ALL).count();
            let (rf, _) = readers_bloom_layout(count, non_all);
            let bs_off = bloom_arena.len();
            if rf == READER_FLAG_SPARSE_BLOOMS {
                bloom_arena.extend_from_slice(&sat_u32(non_all).to_le_bytes());
                for (i, &b) in bs.iter().enumerate() {
                    if b != ModBloom::ALL {
                        bloom_arena.extend_from_slice(&sat_u32(i).to_le_bytes());
                        bloom_arena.extend_from_slice(&b.0.to_le_bytes());
                    }
                }
            } else if rf == READER_FLAG_BLOOMS {
                for &b in bs.iter() {
                    bloom_arena.extend_from_slice(&b.0.to_le_bytes());
                }
            }
            (rf, bs_off, bloom_arena.len())
        }
    };
    let len = READER_HEAD_V8_DELTA
        .saturating_add(ve.checked_sub(vs).ok_or("reader varint range")?)
        .saturating_add(b_end.checked_sub(b_start).ok_or("reader bloom range")?);
    Ok((
        len,
        PreEncoded::Readers {
            varint_start: vs,
            varint_end: ve,
            rflags,
            bloom_start: b_start,
            bloom_end: b_end,
        },
    ))
}

/// Intern every dictionary reference in `src` and return `(exact_encoded_len, PreEncoded)`.
#[expect(clippy::too_many_arguments, reason = "BEP9 Pass 1 collector takes scratch buffers by ref to avoid stored-alloc structs")]
fn collect_entry_v8(
    section: usize,
    src: EntrySource<'_, '_>,
    page_flags: u8,
    tasks: Option<&TaskTable<'_>>,
    dicts: &mut DictBuilder<'_, '_, '_>,
    varint_arena: &mut Vec<u8>,
    bloom_arena: &mut Vec<u8>,
    u32_buf: &mut Vec<u32>,
    pair_buf: &mut Vec<(u32, Option<ModBloom>)>,
) -> Result<(usize, PreEncoded), EntryError> using alloc: Alloc<'_> {
    let global_delta = (page_flags & PAGE_FLAG_GLOBAL_CELLS_DELTA) != 0;
    let gen_reads = (page_flags & PAGE_FLAG_GEN_READS) != 0;
    let cell_prefix16 = (page_flags & PAGE_FLAG_CELL_PREFIX16) != 0;
    Ok(match src {
        EntrySource::RowRef { name, row, blooms } => {
            dicts.add_name(name);
            dicts.add_id(row.key.0);
            dicts.add_name(row.file);
            dicts.add_id(row.source);
            dicts.add_id(row.out);
            let mut previous = None;
            for &(cell, digest) in row.defines.iter() {
                if previous.map_or(false, |last| last >= cell) {
                    return Err(EntryError::Invalid("strictly increasing row definitions"));
                }
                previous = Some(cell);
                if !global_delta {
                    dicts.add_cell(CellId { of: name, cell });
                }
                dicts.add_id(digest);
            }
            if global_delta {
                let t = tasks.ok_or("compact task table")?;
                return pre_encode_compact_row(
                    name,
                    row,
                    blooms,
                    t,
                    varint_arena,
                    bloom_arena,
                    u32_buf,
                    pair_buf,
                );
            }
            // A bad permutation can hide a dependency from binary search even
            // when the encoded read count and total byte length are correct.
            if row.by_cell.len() != row.reads.len() {
                return Err(EntryError::Invalid("row index length"));
            }
            let mut previous = None;
            for &at in row.by_cell.iter() {
                let &(id, digest) = row.reads.get(sat_usize(at)).ok_or("row index")?;
                if previous.map_or(false, |last| last >= id) {
                    return Err(EntryError::Invalid("strictly increasing row index"));
                }
                previous = Some(id);
                dicts.add_cell(id);
                if !gen_reads {
                    dicts.add_id(digest);
                }
            }
            let bloom_runs = count_row_blooms(name, row, blooms);
            let indexed = super::row_is_indexed(row);
            (
                row_len_v7(row.defines.len(), row.reads.len(), indexed && !gen_reads, gen_reads, bloom_runs),
                PreEncoded::None,
            )
        }
        EntrySource::CellVal { id, digest, .. } => {
            dicts.add_cell(id);
            if cell_prefix16 {
                (CELL_ENTRY_V7_COMPACT, PreEncoded::None)
            } else {
                dicts.add_id(digest);
                (CELL_ENTRY_V7_FULL, PreEncoded::None)
            }
        }
        EntrySource::OwedCellVal { id, .. } => {
            dicts.add_cell(id);
            (OWED_CELL_V7, PreEncoded::None)
        }
        EntrySource::OwedTaskVal { planned } => {
            dicts.add_name(planned.name);
            dicts.add_id(planned.source);
            dicts.add_name(planned.file);
            (OWED_TASK_V7, PreEncoded::None)
        }
        EntrySource::FileFlat(b) => {
            dicts.add_name(view::name(b).ok_or("file name")?);
            let members = b.get(NAME + 4..).ok_or("file header")?;
            let count = members.len() / FILE_MEMBER;
            if members.len() % FILE_MEMBER != 0 || sat_usize(view::word(b.get(NAME..).ok_or("file count")?)) != count {
                return Err(EntryError::Invalid("file member count"));
            }
            // The root hashes the flat Name order even when the compact
            // page later reorders these members by TaskId.
            let mut previous = None;
            for m in members.chunks_exact(FILE_MEMBER) {
                let member = view::name(m).ok_or("file member name")?;
                if previous.is_some_and(|last| last >= member) {
                    return Err(EntryError::Invalid("strictly increasing file members"));
                }
                previous = Some(member);
                dicts.add_name(member);
                if m.get(NAME).copied() == Some(1) {
                    dicts.add_id(view::id(m.get(NAME + 1..).unwrap_or(&[])));
                    dicts.add_id(view::id(m.get(NAME + 1 + ID + 3..).unwrap_or(&[])));
                }
            }
            let size = count.checked_mul(FILE_MEMBER_V7).and_then(|n| n.checked_add(IDX + 4)).ok_or("file size")?;
            (size, PreEncoded::None)
        }
        EntrySource::CauseVal { name, cause, .. } => {
            dicts.add_name(name);
            if let Cause::ReadMoved { read, was, now } = cause {
                dicts.add_cell(read);
                dicts.add_id(was);
                dicts.add_id(now);
            }
            (cause_len_v7(cause), PreEncoded::None)
        }
        EntrySource::RecordVal { name, key } => {
            dicts.add_name(name);
            dicts.add_id(key.0);
            (RECORD_V7, PreEncoded::None)
        }
        EntrySource::ReadersNames { id, names, blooms } => {
            if names.is_empty() { return Err(EntryError::Invalid("empty reader list")); }
            if blooms.map_or(false, |bs| bs.len() != names.len()) { return Err(EntryError::Invalid("reader bloom count")); }
            if global_delta {
                let t = tasks.ok_or("compact task table")?;
                return pre_encode_compact_readers_names(
                    names,
                    blooms,
                    t,
                    varint_arena,
                    bloom_arena,
                    u32_buf,
                    pair_buf,
                );
            }
            dicts.add_cell(id);
            let mut previous = None;
            for &name in names.iter() {
                if previous.is_some_and(|last| last >= name) {
                    return Err(EntryError::Invalid("strictly increasing readers"));
                }
                previous = Some(name);
                dicts.add_name(name);
            }
            (readers_len_v7(names.len(), blooms.is_some()), PreEncoded::None)
        }
        EntrySource::ReadersIds { ids, blooms, .. } => {
            if ids.is_empty() { return Err(EntryError::Invalid("empty reader list")); }
            if blooms.map_or(false, |bs| bs.len() != ids.len()) { return Err(EntryError::Invalid("reader bloom count")); }
            // Raw TaskIds cannot index a page-local name dictionary.
            if !global_delta { return Err(EntryError::Invalid("compact reader IDs")); }
            return pre_encode_compact_readers_ids(ids, blooms, varint_arena, bloom_arena);
        }
        EntrySource::Existing { dicts: old, page_flags: old_flags, bytes: b } => {
            // A carried entry uses either page-local dictionaries or global IDs.
            // Reinterpreting one layout as the other would change its references.
            if old_flags != page_flags {
                return Err(EntryError::Invalid("carried page format"));
            }
            let len = collect_existing_entry(section, old, old_flags, b, page_flags, dicts)
                .ok_or("invalid carried entry")?;
            if len != b.len() { return Err(EntryError::Invalid("carried entry size")); }
            (len, PreEncoded::None)
        }
    })
}

#[expect(clippy::too_many_arguments, reason = "BEP9 entry writer: section, source, pre-encoded handle, dicts, and output")]
fn write_entry_v8(
    section: usize,
    src: EntrySource<'_, '_>,
    pre: PreEncoded,
    page_flags: u8,
    dicts: &DictBuilder<'_, '_, '_>,
    tasks: Option<&TaskTable<'_>>,
    varint_arena: &[u8],
    bloom_arena: &[u8],
    out: &mut SVec<'_, u8>,
) -> Result<Option<(Name, Key)>, EntryError> using alloc: Alloc<'_> {
    let global_delta = (page_flags & PAGE_FLAG_GLOBAL_CELLS_DELTA) != 0;
    let gen_reads = (page_flags & PAGE_FLAG_GEN_READS) != 0;
    let cell_prefix16 = (page_flags & PAGE_FLAG_CELL_PREFIX16) != 0;
    Ok(match src {
        EntrySource::RowRef { name, row, blooms } => {
            if global_delta {
                let PreEncoded::RowReads { varint_start, varint_end, bloom_start, bloom_count } = pre else { return Err(EntryError::Invalid("compact entry layout")) };
                put_idx(out, dicts.name_idx(name)?);
                put_idx(out, dicts.id_idx(&row.key.0)?);
                put_phase(out, row.phase);
                put_idx(out, dicts.name_idx(row.file)?);
                put_idx(out, dicts.id_idx(&row.source)?);
                put_idx(out, dicts.id_idx(&row.out)?);
                out.extend_from_slice(&row.serial.0.to_le_bytes());
                out.extend_from_slice(&row.findings.to_le_bytes());
                let flags = u8::from(row.inline) * INLINE
                    | u8::from(row.failed) * FAILED
                    | u8::from(bloom_count > 0) * HAS_BLOOMS;
                out.push(flags);
                put_u32(out, row.defines.len())?;
                put_u32(out, row.reads.len())?;
                for &(cell, digest) in row.defines.iter() {
                    out.extend_from_slice(&cell.0);
                    put_idx(out, dicts.id_idx(&digest)?);
                }
                let vslice = varint_arena.get(varint_start..varint_end).ok_or("row varints")?;
                put_u32(out, vslice.len())?;
                out.extend_from_slice(vslice);
                if bloom_count > 0 {
                    out.extend_from_slice(&bloom_count.to_le_bytes());
                    let bend = bloom_start.saturating_add(usize::from(bloom_count).saturating_mul(BLOOM_RUN_V7));
                    out.extend_from_slice(bloom_arena.get(bloom_start..bend).ok_or("row blooms")?);
                }
                return Ok(None);
            }
            let indexed = super::row_is_indexed(row);
            write_row_self_contained(out, name, row, indexed, gen_reads, blooms, dicts)?;
            None
        }
        EntrySource::CellVal { id, digest, moved } => {
            put_idx(out, dicts.cell_idx(&id)?);
            if cell_prefix16 {
                out.extend_from_slice(&digest_prefix16(&digest));
            } else {
                put_idx(out, dicts.id_idx(&digest)?);
            }
            out.extend_from_slice(&moved.0.to_le_bytes());
            None
        }
        EntrySource::OwedCellVal { id, moved } => {
            put_idx(out, dicts.cell_idx(&id)?);
            out.extend_from_slice(&moved.0.to_le_bytes());
            None
        }
        EntrySource::OwedTaskVal { planned } => {
            put_idx(out, dicts.name_idx(planned.name)?);
            put_phase(out, planned.phase);
            put_idx(out, dicts.id_idx(&planned.source)?);
            put_idx(out, dicts.name_idx(planned.file)?);
            None
        }
        EntrySource::FileFlat(b) => {
            put_idx(out, dicts.name_idx(view::name(b).ok_or("file name")?)?);
            let members = b.get(NAME + 4..).ok_or("file header")?;
            put_u32(out, members.len() / FILE_MEMBER)?;
            if dicts.is_task_table() {
                let mut rows = guard_column(
                    Vec::try_with_capacity(members.len() / FILE_MEMBER).map_err(|why| EntryError::Allocation("file member", why))?,
                    alloc,
                );
                for m in members.chunks_exact(FILE_MEMBER) {
                    rows.push((dicts.name_idx(view::name(m).ok_or("file member name")?)?, m));
                }
                rows.sort_unstable_by_key(|&(tid, _)| tid);
                for &(tid, m) in rows.iter() {
                    put_idx(out, tid);
                    let standing = m.get(NAME).copied().unwrap_or(0);
                    out.push(standing);
                    if standing == 1 {
                        put_idx(out, dicts.id_idx(&view::id(m.get(NAME + 1..).unwrap_or(&[])))?);
                        out.extend_from_slice(m.get(NAME + 1 + ID..NAME + 1 + ID + 3).unwrap_or(&[0; 3]));
                        put_idx(out, dicts.id_idx(&view::id(m.get(NAME + 1 + ID + 3..).unwrap_or(&[])))?);
                    } else {
                        out.extend_from_slice(&[0u8; IDX + 3 + IDX]);
                    }
                }
            } else {
                for m in members.chunks_exact(FILE_MEMBER) {
                    put_idx(out, dicts.name_idx(view::name(m).ok_or("file member name")?)?);
                    let standing = m.get(NAME).copied().unwrap_or(0);
                    out.push(standing);
                    if standing == 1 {
                        put_idx(out, dicts.id_idx(&view::id(m.get(NAME + 1..).unwrap_or(&[])))?);
                        out.extend_from_slice(m.get(NAME + 1 + ID..NAME + 1 + ID + 3).unwrap_or(&[0; 3]));
                        put_idx(out, dicts.id_idx(&view::id(m.get(NAME + 1 + ID + 3..).unwrap_or(&[])))?);
                    } else {
                        out.extend_from_slice(&[0u8; IDX + 3 + IDX]);
                    }
                }
            }
            None
        }
        EntrySource::CauseVal { name, serial, cause } => {
            put_idx(out, dicts.name_idx(name)?);
            out.extend_from_slice(&serial.0.to_le_bytes());
            match cause {
                Cause::New => out.push(0),
                Cause::KeyMoved => out.push(1),
                Cause::ReadMoved { read, was, now } => {
                    out.push(2);
                    put_idx(out, dicts.cell_idx(&read)?);
                    put_idx(out, dicts.id_idx(&was)?);
                    put_idx(out, dicts.id_idx(&now)?);
                }
                Cause::Owed => out.push(3),
                Cause::Inline => out.push(4),
            }
            None
        }
        EntrySource::RecordVal { name, key } => {
            put_idx(out, dicts.name_idx(name)?);
            put_idx(out, dicts.id_idx(&key.0)?);
            Some((name, key))
        }
        EntrySource::ReadersNames { id, names, blooms } => {
            if global_delta {
                let PreEncoded::Readers { varint_start, varint_end, rflags, bloom_start, bloom_end } = pre else { return Err(EntryError::Invalid("compact entry layout")) };
                put_idx(out, dicts.cell_idx(&id)?);
                put_u32(out, names.len())?;
                out.push(rflags);
                out.extend_from_slice(&[0u8; 3]);
                let vslice = varint_arena.get(varint_start..varint_end).ok_or("reader varints")?;
                put_u32(out, vslice.len())?;
                out.extend_from_slice(vslice);
                out.extend_from_slice(bloom_arena.get(bloom_start..bloom_end).ok_or("reader blooms")?);
                return Ok(None);
            }
            put_idx(out, dicts.cell_idx(&id)?);
            put_u32(out, names.len())?;
            let has_blooms = blooms.is_some();
            out.push(u8::from(has_blooms) * READER_FLAG_BLOOMS);
            out.extend_from_slice(&[0u8; 3]);
            for &name in names.iter() {
                put_idx(out, dicts.name_idx(name)?);
            }
            if let Some(bs) = blooms {
                for &b in bs.iter() {
                    out.extend_from_slice(&b.0.to_le_bytes());
                }
            }
            None
        }
        EntrySource::ReadersIds { id, ids, .. } => {
            let PreEncoded::Readers { varint_start, varint_end, rflags, bloom_start, bloom_end } = pre else {
                return Err(EntryError::Invalid("compact entry layout"));
            };
            put_idx(out, dicts.cell_idx(&id)?);
            put_u32(out, ids.len())?;
            out.push(rflags);
            out.extend_from_slice(&[0u8; 3]);
            let vslice = varint_arena.get(varint_start..varint_end).ok_or("reader IDs")?;
            put_u32(out, vslice.len())?;
            out.extend_from_slice(vslice);
            out.extend_from_slice(bloom_arena.get(bloom_start..bloom_end).ok_or("reader blooms")?);
            None
        }
        EntrySource::Existing { dicts: old, page_flags: old_flags, bytes: b } => {
            write_existing_entry(section, old, old_flags, b, page_flags, dicts, tasks, out)?
        }
    })
}

fn write_row_self_contained(
    out: &mut SVec<'_, u8>,
    name: Name,
    row: &Row<'_>,
    indexed: bool,
    gen_reads: bool,
    blooms: RowBlooms<'_, '_>,
    dicts: &DictBuilder<'_, '_, '_>,
) -> Result<(), &'static str> {
    let bloom_runs_count = count_row_blooms(name, row, blooms);
    let eff_indexed = indexed && !gen_reads;
    put_idx(out, dicts.name_idx(name)?);
    put_idx(out, dicts.id_idx(&row.key.0)?);
    put_phase(out, row.phase);
    put_idx(out, dicts.name_idx(row.file)?);
    put_idx(out, dicts.id_idx(&row.source)?);
    put_idx(out, dicts.id_idx(&row.out)?);
    out.extend_from_slice(&row.serial.0.to_le_bytes());
    out.extend_from_slice(&row.findings.to_le_bytes());
    let flags = u8::from(row.inline) * INLINE
        | u8::from(row.failed) * FAILED
        | u8::from(eff_indexed) * INDEXED
        | u8::from(bloom_runs_count > 0) * HAS_BLOOMS;
    out.push(flags);
    put_u32(out, row.defines.len())?;
    put_u32(out, row.reads.len())?;
    for &(cell, digest) in row.defines.iter() {
        put_idx(out, dicts.cell_idx(&CellId { of: name, cell })?);
        put_idx(out, dicts.id_idx(&digest)?);
    }
    for &(id, digest) in row.reads.iter() {
        put_idx(out, dicts.cell_idx(&id)?);
        if !gen_reads {
            put_idx(out, dicts.id_idx(&digest)?);
        }
    }
    if eff_indexed {
        for at in row.by_cell.iter() {
            out.extend_from_slice(&at.to_le_bytes());
        }
    }
    if bloom_runs_count > 0 {
        let bc_u16 = sat_u16(bloom_runs_count);
        out.extend_from_slice(&bc_u16.to_le_bytes());
        let mut remaining = bc_u16;
        for (idx, &(id, _)) in (0..=u16::MAX).zip(row.reads.iter()) {
            if remaining == 0 {
                break;
            }
            if let Some(b) = blooms.get(id, name) {
                out.extend_from_slice(&idx.to_le_bytes());
                out.extend_from_slice(&b.0.to_le_bytes());
                remaining -= 1;
            }
        }
    }
    Ok(())
}

fn collect_existing_entry(
    section: usize,
    old: PageDicts<'_>,
    old_flags: u8,
    b: &[u8],
    new_flags: u8,
    dicts: &mut DictBuilder<'_, '_, '_>,
) -> Option<usize> using alloc: Alloc<'_> {
    let old_global = (old_flags & PAGE_FLAG_GLOBAL_CELLS_DELTA) != 0;
    let new_global = (new_flags & PAGE_FLAG_GLOBAL_CELLS_DELTA) != 0;
    let old_gen_reads = (old_flags & PAGE_FLAG_GEN_READS) != 0;
    let old_prefix16 = (old_flags & PAGE_FLAG_CELL_PREFIX16) != 0;
    let new_gen_reads = (new_flags & PAGE_FLAG_GEN_READS) != 0;
    let new_prefix16 = (new_flags & PAGE_FLAG_CELL_PREFIX16) != 0;

    // Fast path: compact `BEP9` -> compact `BEP9` (both TaskId and CellNo are global, so
    // `ROWS.reads` and `READERS` delta-varint bytes copy verbatim with ZERO decoding!).
    if old_global && new_global {
        match section {
            ROWS => {
                dicts.add_id(old.get_id(view::word(b.get(4..)?))?);
                dicts.add_id(old.get_id(view::word(b.get(15..)?))?);
                dicts.add_id(old.get_id(view::word(b.get(19..)?))?);
                let defs = sat_usize(view::word(b.get(ROW_FIXED_V7 - 8..).unwrap_or(&[])));
                let def_bytes = b.get(ROW_FIXED_V7..)?.get(..defs.checked_mul(DEFINE_V8_COMPACT)?)?;
                for chunk in def_bytes.chunks_exact(DEFINE_V8_COMPACT) {
                    dicts.add_id(old.get_id(view::word(chunk.get(CELL..)?))?);
                }
                return Some(b.len());
            }
            CELLS => return Some(CELL_ENTRY_V7_COMPACT),
            OWED_CELLS => return Some(OWED_CELL_V7),
            OWED_TASKS => {
                dicts.add_id(old.get_id(view::word(b.get(7..)?))?);
                return Some(OWED_TASK_V7);
            }
            FILES => {
                let members = b.get(8..)?;
                if members.len() % FILE_MEMBER_V7 != 0 { return None; }
                for m in members.chunks_exact(FILE_MEMBER_V7) {
                    if m.get(4).copied() == Some(1) {
                        dicts.add_id(old.get_id(view::word(m.get(5..)?))?);
                        dicts.add_id(old.get_id(view::word(m.get(12..)?))?);
                    }
                }
                return Some(b.len());
            }
            CAUSES => {
                if b.get(12).copied() == Some(2) {
                    dicts.add_id(old.get_id(view::word(b.get(17..)?))?);
                    dicts.add_id(old.get_id(view::word(b.get(21..)?))?);
                    return Some(CAUSE_READ_MOVED_V7);
                }
                return Some(CAUSE_SHORT_V7);
            }
            RECORDS => {
                dicts.add_id(old.get_id(view::word(b.get(4..)?))?);
                return Some(RECORD_V7);
            }
            READERS => return Some(b.len()),
            _ => return None,
        }
    }

    // Self-contained `BEP9` -> self-contained `BEP9`.
    Some(match section {
        ROWS => {
            dicts.add_name(old.name(view::word(b))?);
            dicts.add_id(old.get_id(view::word(b.get(4..)?))?);
            dicts.add_name(old.name(view::word(b.get(11..)?))?);
            dicts.add_id(old.get_id(view::word(b.get(15..)?))?);
            dicts.add_id(old.get_id(view::word(b.get(19..)?))?);
            let flags = b.get(ROW_FIXED_V7 - 9).copied().unwrap_or(0);
            let defs = usize::try_from(view::word(b.get(ROW_FIXED_V7 - 8..).unwrap_or(&[]))).unwrap_or(0);
            let reads = usize::try_from(view::word(b.get(ROW_FIXED_V7 - 4..).unwrap_or(&[]))).unwrap_or(0);
            let read_off = ROW_FIXED_V7.checked_add(defs.checked_mul(DEFINE_V7)?)?;
            let def_bytes = b.get(ROW_FIXED_V7..read_off)?;
            for chunk in def_bytes.chunks_exact(DEFINE_V7) {
                dicts.add_cell(old.cell_id(view::word(chunk))?);
                dicts.add_id(old.get_id(view::word(chunk.get(4..)?))?);
            }
            let read_stride = if old_gen_reads { READ_V7_GEN } else { READ_V7_FULL };
            let read_end = read_off.checked_add(reads.checked_mul(read_stride)?)?;
            let read_bytes = b.get(read_off..read_end)?;
            for chunk in read_bytes.chunks_exact(read_stride) {
                dicts.add_cell(old.cell_id(view::word(chunk))?);
                if !old_gen_reads && !new_gen_reads {
                    dicts.add_id(old.get_id(view::word(chunk.get(4..)?))?);
                }
            }
            let after_reads = if !old_gen_reads && (flags & INDEXED) != 0 {
                read_end.checked_add(reads.checked_mul(IDX)?)?
            } else {
                read_end
            };
            let bloom_runs = if (flags & HAS_BLOOMS) != 0 {
                usize::from(view::u16_le(b.get(after_reads..)?.get(..2)?))
            } else {
                0
            };
            row_len_v7(defs, reads, (flags & INDEXED) != 0 && !new_gen_reads, new_gen_reads, bloom_runs)
        }
        CELLS => {
            dicts.add_cell(old.cell_id(view::word(b))?);
            if new_prefix16 {
                CELL_ENTRY_V7_COMPACT
            } else {
                if !old_prefix16 {
                    dicts.add_id(old.get_id(view::word(b.get(4..)?))?);
                }
                CELL_ENTRY_V7_FULL
            }
        }
        OWED_CELLS => {
            dicts.add_cell(old.cell_id(view::word(b))?);
            OWED_CELL_V7
        }
        OWED_TASKS => {
            dicts.add_name(old.name(view::word(b))?);
            dicts.add_id(old.get_id(view::word(b.get(7..)?))?);
            dicts.add_name(old.name(view::word(b.get(11..)?))?);
            OWED_TASK_V7
        }
        FILES => {
            dicts.add_name(old.name(view::word(b))?);
            let members = b.get(8..)?;
            if members.len() % FILE_MEMBER_V7 != 0 { return None; }
            for m in members.chunks_exact(FILE_MEMBER_V7) {
                dicts.add_name(old.name(view::word(m))?);
                if m.get(4).copied() == Some(1) {
                    dicts.add_id(old.get_id(view::word(m.get(5..)?))?);
                    dicts.add_id(old.get_id(view::word(m.get(12..)?))?);
                }
            }
            b.len()
        }
        CAUSES => {
            dicts.add_name(old.name(view::word(b))?);
            let tag = b.get(12).copied().unwrap_or(0);
            if tag == 2 {
                dicts.add_cell(old.cell_id(view::word(b.get(13..)?))?);
                dicts.add_id(old.get_id(view::word(b.get(17..)?))?);
                dicts.add_id(old.get_id(view::word(b.get(21..)?))?);
                CAUSE_READ_MOVED_V7
            } else {
                CAUSE_SHORT_V7
            }
        }
        RECORDS => {
            dicts.add_name(old.name(view::word(b))?);
            dicts.add_id(old.get_id(view::word(b.get(4..)?))?);
            RECORD_V7
        }
        READERS => {
            dicts.add_cell(old.cell_id(view::word(b))?);
            let count = usize::try_from(view::word(b.get(4..).unwrap_or(&[]))).unwrap_or(0);
            let rflags = b.get(8).copied().unwrap_or(0);
            let has_blooms = (rflags & READER_FLAG_BLOOMS) != 0;
            let ids_bytes = b.get(READER_HEAD_V7..)?.get(..count.checked_mul(IDX)?)?;
            for chunk in ids_bytes.chunks_exact(IDX) {
                dicts.add_name(old.name(view::word(chunk))?);
            }
            if rflags & READER_FLAG_SPARSE_BLOOMS != 0 { b.len() } else { readers_len_v7(count, has_blooms) }
        }
        _ => return None,
    })
}

#[expect(clippy::too_many_arguments, reason = "BEP9 existing-entry transcode: old/new page descriptors and output")]
fn write_existing_entry(
    section: usize,
    old: PageDicts<'_>,
    old_flags: u8,
    b: &[u8],
    new_flags: u8,
    dicts: &DictBuilder<'_, '_, '_>,
    tasks: Option<&TaskTable<'_>>,
    out: &mut SVec<'_, u8>,
) -> Result<Option<(Name, Key)>, &'static str> {
    let old_global = (old_flags & PAGE_FLAG_GLOBAL_CELLS_DELTA) != 0;
    let new_global = (new_flags & PAGE_FLAG_GLOBAL_CELLS_DELTA) != 0;
    let old_gen_reads = (old_flags & PAGE_FLAG_GEN_READS) != 0;
    let old_prefix16 = (old_flags & PAGE_FLAG_CELL_PREFIX16) != 0;
    let new_gen_reads = (new_flags & PAGE_FLAG_GEN_READS) != 0;
    let new_prefix16 = (new_flags & PAGE_FLAG_CELL_PREFIX16) != 0;

    // Fast path: compact `BEP9` -> compact `BEP9` (zero TaskId/CellNo remapping!).
    if old_global && new_global {
        match section {
            ROWS => {
                put_idx(out, view::word(b));
                put_idx(out, dicts.id_idx(&old.id(view::word(b.get(4..).unwrap_or(&[]))))?);
                out.extend_from_slice(b.get(8..15).unwrap_or(&[0; 7]));
                put_idx(out, dicts.id_idx(&old.id(view::word(b.get(15..).unwrap_or(&[]))))?);
                put_idx(out, dicts.id_idx(&old.id(view::word(b.get(19..).unwrap_or(&[]))))?);
                out.extend_from_slice(b.get(23..ROW_FIXED_V7).unwrap_or(&[]));
                let defs = sat_usize(view::word(b.get(ROW_FIXED_V7 - 8..).unwrap_or(&[])));
                let def_end = defs.checked_mul(DEFINE_V8_COMPACT).and_then(|n| ROW_FIXED_V7.checked_add(n))
                    .ok_or("compact definition count")?;
                let def_bytes = b.get(ROW_FIXED_V7..def_end).ok_or("compact definitions")?;
                for chunk in def_bytes.chunks_exact(DEFINE_V8_COMPACT) {
                    out.extend_from_slice(chunk.get(..CELL).unwrap_or(&[0; CELL]));
                    put_idx(out, dicts.id_idx(&old.id(view::word(chunk.get(CELL..).unwrap_or(&[]))))?);
                }
                // Copy `reads_byte_len | reads_delta_varint | optional bloom_runs` verbatim!
                out.extend_from_slice(b.get(def_end..).unwrap_or(&[]));
                return Ok(None);
            }
            CELLS | OWED_CELLS | READERS => {
                out.extend_from_slice(b);
                return Ok(None);
            }
            OWED_TASKS => {
                out.extend_from_slice(b.get(0..7).unwrap_or(&[0; 7]));
                put_idx(out, dicts.id_idx(&old.id(view::word(b.get(7..).unwrap_or(&[]))))?);
                out.extend_from_slice(b.get(11..15).unwrap_or(&[0; 4]));
                return Ok(None);
            }
            FILES => {
                out.extend_from_slice(b.get(0..8).unwrap_or(&[0; 8]));
                let members = b.get(8..).unwrap_or(&[]);
                for m in members.chunks_exact(FILE_MEMBER_V7) {
                    out.extend_from_slice(m.get(0..4).unwrap_or(&[0; 4]));
                    let standing = m.get(4).copied().unwrap_or(0);
                    out.push(standing);
                    if standing == 1 {
                        put_idx(out, dicts.id_idx(&old.id(view::word(m.get(5..).unwrap_or(&[]))))?);
                        out.extend_from_slice(m.get(9..12).unwrap_or(&[0; 3]));
                        put_idx(out, dicts.id_idx(&old.id(view::word(m.get(12..).unwrap_or(&[]))))?);
                    } else {
                        out.extend_from_slice(&[0u8; IDX + 3 + IDX]);
                    }
                }
                return Ok(None);
            }
            CAUSES => {
                out.extend_from_slice(b.get(0..13).unwrap_or(&[0; 13]));
                if b.get(12).copied() == Some(2) {
                    out.extend_from_slice(b.get(13..17).unwrap_or(&[0; 4]));
                    put_idx(out, dicts.id_idx(&old.id(view::word(b.get(17..).unwrap_or(&[]))))?);
                    put_idx(out, dicts.id_idx(&old.id(view::word(b.get(21..).unwrap_or(&[]))))?);
                }
                return Ok(None);
            }
            RECORDS => {
                let raw_id = view::word(b);
                let rec_id = old.id(view::word(b.get(4..).unwrap_or(&[])));
                put_idx(out, raw_id);
                put_idx(out, dicts.id_idx(&rec_id)?);
                let name = tasks.and_then(|t| t.name_of(TaskId(raw_id)))
                    .ok_or("carried record in task table")?;
                return Ok(Some((name, Key(rec_id))));
            }
            _ => return Err("page section"),
        }
    }

    // Self-contained `BEP9` -> self-contained `BEP9`.
    let name = |bytes: &[u8]| old.name(view::word(bytes)).ok_or("carried name");
    let cell = |bytes: &[u8]| old.cell_id(view::word(bytes)).ok_or("carried cell");
    Ok(match section {
        ROWS => {
            put_idx(out, dicts.name_idx(name(b)?)?);
            put_idx(out, dicts.id_idx(&old.id(view::word(b.get(4..).unwrap_or(&[]))))?);
            out.extend_from_slice(b.get(8..11).unwrap_or(&[0; 3]));
            put_idx(out, dicts.name_idx(name(b.get(11..).ok_or("row file")?)?)?);
            put_idx(out, dicts.id_idx(&old.id(view::word(b.get(15..).unwrap_or(&[]))))?);
            put_idx(out, dicts.id_idx(&old.id(view::word(b.get(19..).unwrap_or(&[]))))?);
            out.extend_from_slice(b.get(23..ROW_FIXED_V7).unwrap_or(&[]));
            let flags = b.get(ROW_FIXED_V7 - 9).copied().unwrap_or(0);
            let defs = usize::try_from(view::word(b.get(ROW_FIXED_V7 - 8..).unwrap_or(&[]))).unwrap_or(0);
            let reads = usize::try_from(view::word(b.get(ROW_FIXED_V7 - 4..).unwrap_or(&[]))).unwrap_or(0);
            let read_off = defs.checked_mul(DEFINE_V7).and_then(|n| ROW_FIXED_V7.checked_add(n))
                .ok_or("definition count")?;
            let def_bytes = b.get(ROW_FIXED_V7..read_off).ok_or("row definitions")?;
            for chunk in def_bytes.chunks_exact(DEFINE_V7) {
                put_idx(out, dicts.cell_idx(&cell(chunk)?)?);
                put_idx(out, dicts.id_idx(&old.id(view::word(chunk.get(4..).unwrap_or(&[]))))?);
            }
            let read_stride = if old_gen_reads { READ_V7_GEN } else { READ_V7_FULL };
            let mut cursor = reads.checked_mul(read_stride).and_then(|n| read_off.checked_add(n))
                .ok_or("read count")?;
            let read_bytes = b.get(read_off..cursor).ok_or("row reads")?;
            for chunk in read_bytes.chunks_exact(read_stride) {
                put_idx(out, dicts.cell_idx(&cell(chunk)?)?);
                if !old_gen_reads && !new_gen_reads {
                    put_idx(out, dicts.id_idx(&old.id(view::word(chunk.get(4..).unwrap_or(&[]))))?);
                }
            }
            if !old_gen_reads && (flags & INDEXED) != 0 {
                let end = reads.checked_mul(IDX).and_then(|n| cursor.checked_add(n)).ok_or("row index size")?;
                if !new_gen_reads {
                    out.extend_from_slice(b.get(cursor..end).ok_or("row index")?);
                }
                cursor = end;
            }
            if (flags & HAS_BLOOMS) != 0 {
                out.extend_from_slice(b.get(cursor..).ok_or("row blooms")?);
            }
            None
        }
        CELLS => {
            put_idx(out, dicts.cell_idx(&cell(b)?)?);
            if new_prefix16 {
                if old_prefix16 {
                    out.extend_from_slice(b.get(4..4 + CELL_PREFIX_LEN + 8).unwrap_or(&[0; CELL_PREFIX_LEN + 8]));
                } else {
                    let digest = old.id(view::word(b.get(4..).unwrap_or(&[])));
                    out.extend_from_slice(&digest_prefix16(&digest));
                    out.extend_from_slice(b.get(8..16).unwrap_or(&[0; 8]));
                }
            } else {
                put_idx(out, dicts.id_idx(&old.id(view::word(b.get(4..).unwrap_or(&[]))))?);
                out.extend_from_slice(b.get(8..16).unwrap_or(&[0; 8]));
            }
            None
        }
        OWED_CELLS => {
            put_idx(out, dicts.cell_idx(&cell(b)?)?);
            out.extend_from_slice(b.get(4..12).unwrap_or(&[0; 8]));
            None
        }
        OWED_TASKS => {
            put_idx(out, dicts.name_idx(name(b)?)?);
            out.extend_from_slice(b.get(4..7).unwrap_or(&[0; 3]));
            put_idx(out, dicts.id_idx(&old.id(view::word(b.get(7..).unwrap_or(&[]))))?);
            put_idx(out, dicts.name_idx(name(b.get(11..).ok_or("owed file")?)?)?);
            None
        }
        FILES => {
            put_idx(out, dicts.name_idx(name(b)?)?);
            let members = b.get(8..).unwrap_or(&[]);
            put_u32(out, members.len() / FILE_MEMBER_V7)?;
            for m in members.chunks_exact(FILE_MEMBER_V7) {
                put_idx(out, dicts.name_idx(name(m)?)?);
                let standing = m.get(4).copied().unwrap_or(0);
                out.push(standing);
                if standing == 1 {
                    put_idx(out, dicts.id_idx(&old.id(view::word(m.get(5..).unwrap_or(&[]))))?);
                    out.extend_from_slice(m.get(9..12).unwrap_or(&[0; 3]));
                    put_idx(out, dicts.id_idx(&old.id(view::word(m.get(12..).unwrap_or(&[]))))?);
                } else {
                    out.extend_from_slice(&[0u8; IDX + 3 + IDX]);
                }
            }
            None
        }
        CAUSES => {
            put_idx(out, dicts.name_idx(name(b)?)?);
            out.extend_from_slice(b.get(4..12).unwrap_or(&[0; 8]));
            let tag = b.get(12).copied().unwrap_or(0);
            out.push(tag);
            if tag == 2 {
                put_idx(out, dicts.cell_idx(&cell(b.get(13..).ok_or("cause cell")?)?)?);
                put_idx(out, dicts.id_idx(&old.id(view::word(b.get(17..).unwrap_or(&[]))))?);
                put_idx(out, dicts.id_idx(&old.id(view::word(b.get(21..).unwrap_or(&[]))))?);
            }
            None
        }
        RECORDS => {
            let n = name(b)?;
            let rec_id = old.id(view::word(b.get(4..).unwrap_or(&[])));
            put_idx(out, dicts.name_idx(n)?);
            put_idx(out, dicts.id_idx(&rec_id)?);
            Some((n, Key(rec_id)))
        }
        READERS => {
            put_idx(out, dicts.cell_idx(&cell(b)?)?);
            let count = usize::try_from(view::word(b.get(4..).unwrap_or(&[]))).unwrap_or(0);
            let rflags = b.get(8).copied().unwrap_or(0);
            put_u32(out, count)?;
            out.push(rflags);
            out.extend_from_slice(&[0u8; 3]);
            let ids_end = count.checked_mul(IDX).and_then(|n| READER_HEAD_V7.checked_add(n))
                .ok_or("reader count")?;
            let ids_bytes = b.get(READER_HEAD_V7..ids_end).ok_or("reader IDs")?;
            for chunk in ids_bytes.chunks_exact(IDX) {
                put_idx(out, dicts.name_idx(name(chunk)?)?);
            }
            if (rflags & (READER_FLAG_BLOOMS | READER_FLAG_SPARSE_BLOOMS)) != 0 {
                out.extend_from_slice(b.get(ids_end..).ok_or("reader blooms")?);
            }
            None
        }
        _ => return Err("page section"),
    })
}

/// Write a staging flat `FILE_MEMBER` (101 bytes) from a decoded `BEP9` file member slice.
pub(super) fn write_flat_file_member_from_v7(
    dicts: PageDicts<'_>,
    tasks: Option<&TaskTable<'_>>,
    m: &[u8],
    out: &mut Vec<u8>,
) -> Result<bool, u32> using alloc: Alloc<'_> {
    let raw_id = view::word(m);
    let member_name = match tasks {
        Some(t) => t.name_of(TaskId(raw_id)).ok_or(raw_id)?,
        None => dicts.name(raw_id).ok_or(raw_id)?,
    };
    let standing = *m.get(4).ok_or(raw_id)?;
    if standing == 1 {
        let key = dicts.get_id(view::word(m.get(5..).ok_or(raw_id)?)).ok_or(raw_id)?;
        let phase = m.get(9..12).ok_or(raw_id)?;
        let source = dicts.get_id(view::word(m.get(12..).ok_or(raw_id)?)).ok_or(raw_id)?;
        super::put_flat_name(out, member_name);
        out.push(standing);
        out.extend_from_slice(&key.0);
        out.extend_from_slice(phase);
        out.extend_from_slice(&source.0);
        Ok(true)
    } else if standing == 0 {
        super::put_flat_name(out, member_name);
        out.push(standing);
        out.extend_from_slice(&[0u8; ID + 3 + ID]);
        Ok(false)
    } else {
        Err(raw_id)
    }
}

/// Approximate `BEP9` page weight for sizing paging bits.
pub(super) fn estimate_row_v7(defines: usize, reads: usize, compact: bool) -> u64 {
    if compact {
        // Compact BEP9: 0 bytes names_dict, 0 bytes cells_dict, ~1.5-2 B/read delta-varint, 20 B/define + 32 B digest.
        let base = ROW_FIXED_V7 + 3 * ID;
        sat_u64(base.saturating_add(defines.saturating_mul(24)).saturating_add(reads.saturating_mul(2)))
    } else {
        let base = ROW_FIXED_V7 + NAME + 3 * ID;
        sat_u64(base.saturating_add(defines.saturating_mul(16)).saturating_add(reads.saturating_mul(12)))
    }
}

/// Write a complete `BEP9` page from eight sections of `EntrySource` items (self-contained or
/// compact `TaskTable` + global `CellTable` delta-varint mode).
pub(super) fn encode_page_from_sources<'a>(
    bits: u8,
    index: u32,
    page_flags: u8,
    tasks: Option<&TaskTable<'_>>,
    sections: [&[EntrySource<'_, '_>]; SECTIONS],
    out_alloc: SharedAlloc<'a>,
) -> Result<(SVec<'a, u8>, PageMetadata<'a>), PagesError> using alloc: Alloc<'_> {
    let invalid = |field: &'static str| PagesError::Total { page: index, field };
    if page_flags != (if tasks.is_some() { PAGE_FLAG_COMPACT } else { 0 }) {
        return Err(PagesError::Magic { page: index });
    }
    let counts = sections.map(|s| s.len());
    let entries = counts.iter().try_fold(0usize, |n, &count| n.checked_add(count))
        .ok_or_else(|| invalid("page entry count"))?;
    if entries == 0 {
        return Ok((SVec::new_in(out_alloc), PageMetadata::empty(out_alloc)));
    }
    let mut dicts = LinearGuard::new(
        DictBuilder::new_with_tasks_in(tasks, alloc),
        |d: DictBuilder<'_, '_, '_>| {
            d.names.drop_with(alloc);
            d.cells.drop_with(alloc);
            d.ids.drop_with(alloc);
        },
    );
    let mut varint_arena = guarded_column(0, alloc);
    let mut bloom_arena = guarded_column(0, alloc);
    let mut u32_buf = guarded_column(0, alloc);
    let mut pair_buf = guarded_column(0, alloc);
    let mut lengths = guard_column(
        Vec::try_with_capacity(entries).map_err(|why| PagesError::allocation(index, "page length", why))?,
        alloc,
    );
    let mut pre_encoded = guard_column(
        Vec::try_with_capacity(entries).map_err(|why| PagesError::allocation(index, "page entry", why))?,
        alloc,
    );
    let mut body_len = 0usize;
    for (section, items) in sections.iter().enumerate() {
        for &src in items.iter() {
            if let EntrySource::RowRef { row, .. } = src {
                if row.reads.len() > crate::READS_CAP {
                    return Err(PagesError::Reads { page: index, at: sat_u32(body_len), count: sat_u32(row.reads.len()) });
                }
            }
            let (len, pre) = collect_entry_v8(
                section,
                src,
                page_flags,
                tasks,
                &mut dicts,
                &mut varint_arena,
                &mut bloom_arena,
                &mut u32_buf,
                &mut pair_buf,
            ).map_err(|why| why.at(index))?;
            lengths.push(len);
            pre_encoded.push(pre);
            body_len = body_len.checked_add(len).ok_or_else(|| invalid("page body size"))?;
        }
    }
    // Every offset, dictionary index and section count must fit the u32 start table.
    let body_at = body_start_v7(entries, dicts.names_len(), dicts.cells_len(), dicts.ids_len()).ok_or_else(|| invalid("page header size"))?;
    let total_len = body_at.checked_add(body_len).filter(|&n| u32::try_from(n).is_ok() && isize::try_from(n).is_ok())
        .ok_or_else(|| invalid("page byte count"))?;
    dicts.finalize().map_err(invalid)?;
    let mut page: SVec<'a, u8> = SVec::try_with_capacity_in(total_len, out_alloc)
        .map_err(|why| PagesError::allocation(index, "page", why))?;
    write_header_v7(&mut page, bits, index, page_flags, &dicts, counts).map_err(invalid)?;
    let mut at = body_at;
    for &len in lengths.iter() {
        put_u32(&mut page, at).map_err(invalid)?;
        at = at.checked_add(len).ok_or_else(|| invalid("page offset"))?;
    }
    put_u32(&mut page, total_len).map_err(invalid)?;
    dicts.write_dicts(&mut page).map_err(invalid)?;
    let record_count = *counts.get(RECORDS).ok_or_else(|| invalid("record section"))?;
    let mut records = PageMetadata::empty(out_alloc);
    with alloc = out_alloc.local() {
        records.rows.try_reserve_exact(record_count).map_err(|why| PagesError::allocation(index, "record", why))?;
    }
    let mut prepared = pre_encoded.iter().copied();
    for (section, items) in sections.iter().enumerate() {
        for &src in items.iter() {
            let pre = prepared.next().ok_or_else(|| invalid("missing prepared entry"))?;
            if let Some(rec) = write_entry_v8(
                section,
                src,
                pre,
                page_flags,
                &dicts,
                tasks,
                &varint_arena,
                &bloom_arena,
                &mut page,
            ).map_err(|why| why.at(index))? {
                with alloc = out_alloc.local() { records.rows.push(rec) };
            }
        }
    }
    if records.rows.len() != record_count { return Err(invalid("record count")); }
    if page.len() != total_len { return Err(invalid("page byte count")); }
    Ok((page, records))
}

#[cfg(test)]
mod wire_tests {
    use super::{
        CellId, ContentId, EntrySource, HEAD_V7, IDX, Key, ModBloom, Name, PAGE_FLAG_COMPACT, PagesError, READERS,
        READER_FLAG_SPARSE_BLOOMS, READER_HEAD_V7, RECORDS, SECTIONS, TaskId, TaskTable, VerifiedPage,
        decode_varint, encode_delta_u32, encode_page_from_sources, guarded_column, put_idx, sat_usize, view,
    };
    use crate::test_support::Require;

    #[test]
    fn invalid_first_reader_is_rejected_before_zipping_blooms() {
        use blaze_drive::cells::Cell;
        use blaze_drive::key::{Kind, content_key};
        use crate::pages::{Sealed, readers_page_of};

        let alloc = blaze_own::testing::heap().shared();
        let id = CellId { of: Name::new(Kind::Units, ContentId([5; 32])), cell: Cell([6; 16]) };
        let names = [Name::new(Kind::BodyCheck, ContentId([7; 32])), Name::new(Kind::BodyCheck, ContentId([8; 32]))];
        let blooms = [ModBloom(1), ModBloom(2)];
        let index = readers_page_of(&id, 1);
        let rows = [EntrySource::ReadersNames { id, names: &names, blooms: Some(&blooms) }];
        let mut sections: [&[EntrySource<'_, '_>]; SECTIONS] = [&[]; SECTIONS];
        sections[READERS] = &rows;
        let shared = alloc;
        let (mut bytes, _) = with alloc = alloc.local() {
            encode_page_from_sources(1, index, 0, None, sections, shared).require("reader page")
        };
        let sealed = Sealed::hashed(content_key(&bytes), &bytes).require("sealed");
        let page = VerifiedPage::open(sealed, index, 1).require("valid reader names");
        assert!(page.readers(&id).eq(names.iter().copied()));
        let at = sat_usize(view::word(&bytes[HEAD_V7..])) + READER_HEAD_V7;
        bytes[at..at + IDX].copy_from_slice(&u32::MAX.to_le_bytes());
        let sealed = Sealed::hashed(content_key(&bytes), &bytes).require("resealed");
        assert!(matches!(VerifiedPage::open(sealed, index, 1), Err(PagesError::Count { count: u32::MAX, .. })));
    }

    #[test]
    fn self_contained_rewrite_preserves_sparse_reader_blooms() {
        use blaze_drive::cells::Cell;
        use blaze_drive::key::{Kind, content_key};
        use crate::pages::{Sealed, readers_page_of};

        let alloc = blaze_own::testing::heap().shared();
        let id = CellId { of: Name::new(Kind::Units, ContentId([5; 32])), cell: Cell([6; 16]) };
        let names = [Name::new(Kind::BodyCheck, ContentId([7; 32]))];
        let index = readers_page_of(&id, 1);
        let rows = [EntrySource::ReadersNames { id, names: &names, blooms: None }];
        let mut sections: [&[EntrySource<'_, '_>]; SECTIONS] = [&[]; SECTIONS];
        sections[READERS] = &rows;
        let shared = alloc;
        let (mut bytes, _) = with alloc = alloc.local() {
            encode_page_from_sources(1, index, 0, None, sections, shared).require("reader page")
        };

        // Self-contained writers normally use dense blooms. A sparse column is
        // also valid on input and must survive a rewrite of a neighboring entry.
        let start = sat_usize(view::word(&bytes[HEAD_V7..]));
        bytes[start + 8] = READER_FLAG_SPARSE_BLOOMS;
        put_idx(&mut bytes, 1);
        put_idx(&mut bytes, 0);
        bytes.extend_from_slice(&[9; 16]);
        let end = u32::try_from(bytes.len()).require("small page");
        bytes[HEAD_V7 + IDX..HEAD_V7 + 2 * IDX].copy_from_slice(&end.to_le_bytes());

        let sealed = Sealed::hashed(content_key(&bytes), &bytes).require("sealed page");
        let page = VerifiedPage::open_whole(sealed, index, 1).require("valid sparse column");
        let raw = page.entries(READERS).next().require("reader entry");
        let carried = [EntrySource::from_page(&page, raw)];
        let mut rewrite: [&[EntrySource<'_, '_>]; SECTIONS] = [&[]; SECTIONS];
        rewrite[READERS] = &carried;
        let shared = alloc;
        let (out, _) = with alloc = alloc.local() {
            encode_page_from_sources(1, index, 0, None, rewrite, shared).require("rewrite")
        };
        assert_eq!(out.as_slice(), bytes.as_slice());
    }

    #[test]
    fn reader_columns_require_matching_blooms_and_id_space() {
        let alloc = blaze_own::testing::heap().shared();
        let name = Name::new(blaze_drive::key::Kind::Units, ContentId([8; 32]));
        let id = CellId { of: name, cell: blaze_drive::cells::Cell([9; 16]) };
        let names = [name];
        let duplicates = [name, name];
        let reversed = [name, Name::new(blaze_drive::key::Kind::Units, ContentId([7; 32]))];
        let ids = [TaskId(0)];
        for (entry, expected) in [
            (EntrySource::ReadersNames { id, names: &[], blooms: None }, "empty reader list"),
            (EntrySource::ReadersIds { id, ids: &[], blooms: None }, "empty reader list"),
            (EntrySource::ReadersNames { id, names: &duplicates, blooms: None }, "strictly increasing readers"),
            (EntrySource::ReadersNames { id, names: &reversed, blooms: None }, "strictly increasing readers"),
            (EntrySource::ReadersNames { id, names: &names, blooms: Some(&[]) }, "reader bloom count"),
            (EntrySource::ReadersIds { id, ids: &ids, blooms: Some(&[]) }, "reader bloom count"),
            (EntrySource::ReadersIds { id, ids: &ids, blooms: None }, "compact reader IDs"),
        ] {
            let mut sections: [&[EntrySource<'_, '_>]; SECTIONS] = [&[]; SECTIONS];
            sections[READERS] = core::slice::from_ref(&entry);
            let shared = alloc;
            let result = with alloc = alloc.local() { encode_page_from_sources(1, 1, 0, None, sections, shared) };
            assert!(matches!(result, Err(PagesError::Total { page: 1, field }) if field == expected));
        }
    }

    #[test]
    fn compact_deltas_are_strict_and_canonical() {
        let alloc = blaze_own::testing::heap().shared();
        let mut bytes = guarded_column(0, alloc.local());
        with alloc = alloc.local() {
            encode_delta_u32([0, 1, 130, u32::MAX].into_iter(), &mut bytes).require("ascending");
        }
        let mut input = bytes.as_slice();
        for delta in [0, 0, 128, u32::MAX - 131] {
            assert_eq!(decode_varint(&mut input), Some(delta));
        }
        assert!(input.is_empty());
        for pair in [[1, 1], [2, 1]] {
            let result = with alloc = alloc.local() { encode_delta_u32(pair.into_iter(), &mut bytes) };
            assert!(result.is_err());
        }
        for mut bad in [&[128u8, 0][..], &[128], &[255, 255, 255, 255, 16]] {
            assert_eq!(decode_varint(&mut bad), None);
        }
    }

    #[test]
    fn missing_compact_name_is_never_task_zero() {
        let alloc = blaze_own::testing::heap().shared();
        let tasks = TaskTable::new_in(alloc);
        let name = Name::new(blaze_drive::key::Kind::Units, ContentId([7; 32]));
        let records = [EntrySource::RecordVal { name, key: Key::default() }];
        let mut sections: [&[EntrySource<'_, '_>]; SECTIONS] = [&[]; SECTIONS];
        sections[RECORDS] = &records;
        let shared = alloc;
        let result = with alloc = alloc.local() { encode_page_from_sources(1, 0, PAGE_FLAG_COMPACT, Some(&tasks), sections, shared) };
        assert!(matches!(result, Err(PagesError::Total { page: 0, field: "task table" })));
    }
}
