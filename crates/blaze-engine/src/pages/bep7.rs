//! `BEP7` compact Structure-of-Arrays (SoA) stored answer page codec.
//!
//! Replaces `BEP6` whole-port (Rule 24). Supports two unified wire profiles under `PAGE_MAGIC = b"BEP7"`:
//! 1. **Compact `TaskTable` SoA mode (`PAGE_FLAG_COMPACT = PAGE_FLAG_TASK_TABLE | PAGE_FLAG_GEN_READS | PAGE_FLAG_CELL_PREFIX16`)**:
//!    - `names_dict` is EMPTY (`names_count == 0`): 100% elimination of 33-byte `Name` duplication
//!      across all content & `READERS` pages via global chunked [`TaskTable`] `TaskId(u32)`.
//!    - Generation-checked `ROWS.reads`: canonically sorted `cell_idx: u32` (4 B/read), dropping
//!      per-read 32-byte `digest_idx` AND dropping `by_cell` (4 B/read), plus optional sparse
//!      `bloom_runs: [(read_idx: u16, bloom: u128)]` ONLY for `ModNames`/`ModExports` reads.
//!    - `CELLS`: 16-byte BLAKE3 digest prefix inline + `moved_at: Gen(u64)` (28 B, zero `ids_dict`
//!      bloat for cell digests).
//!    - Contiguous SoA `READERS`: `cell_idx | count | flags | pad[3] | count x TaskId(u32)` (4 B/edge)
//!      + optional parallel `count x u128` Bloom column ONLY when a cell has Bloom readers.
//! 2. **Self-contained mode (`page_flags == 0`)**:
//!    - Keeps per-page `names_dict` and full seen digests so standalone `VerifiedPage::open(sealed, page, bits)`
//!      without a `TaskTable` continues working with zero breakage for existing callers, while
//!      using the same `BEP7` header, sparse `CAUSES`, and SoA `READERS` (with optional `u128` Blooms).
//!
//! Every page is read in place with zero allocations and zero `unsafe`, and two builders of the
//! same page always emit bit-identical bytes (Rule 25).

use core::alloc::Allocator;

use blaze_drive::cells::Cell;
use blaze_drive::key::{Key, Kind, Name};
use blaze_hash::{DigestKey, DigestState, Map, MapOpts, digest_word, fold_part};
use blaze_id::ContentId;
use blaze_own::{SharedAlloc, Vec};

use super::view::{self, PageDicts, VerifiedPage};
use super::{
    CAUSES, CELL, CELLS, FAILED, FILE_MEMBER, FILES, ID, INDEXED, INLINE, NAME, OWED_CELLS,
    OWED_TASKS, PAGE_MAGIC, READERS, RECORDS, ROWS, SECTIONS, SVec, put_id, put_name, put_phase,
    put_u32,
};
use crate::engine::{Cause, CellId, Gen, Planned, Row, SMap};
use crate::overlay::ModBloom;
use crate::task_table::{TaskId, TaskTable};

pub(super) const IDX: usize = 4;

/// Page header flag: page uses global `TaskTable` `TaskId(u32)` (empty `names_dict`).
pub const PAGE_FLAG_TASK_TABLE: u8 = 1;
/// Page header flag: `ROWS.reads` are generation-checked & canonically sorted (`cell_idx: u32`
/// only, no per-read `digest_idx`, no `by_cell`).
pub const PAGE_FLAG_GEN_READS: u8 = 2;
/// Page header flag: `CELLS` stores 16-byte BLAKE3 digest prefix inline (`[u8; 16]`) + `u64` gen.
pub const PAGE_FLAG_CELL_PREFIX16: u8 = 4;
/// Combined compact Pillar #4 `BEP7` page flags.
pub const PAGE_FLAG_COMPACT: u8 = PAGE_FLAG_TASK_TABLE | PAGE_FLAG_GEN_READS | PAGE_FLAG_CELL_PREFIX16;

/// Row flag bit 3: row carries trailing `bloom_count: u16 | bloom_count x (read_idx: u16, bloom: u128)`.
pub(super) const HAS_BLOOMS: u8 = 8;
/// `READERS` entry flag bit 0: entry carries a parallel `count x u128` Bloom column after `count x u32`.
pub(super) const READER_FLAG_BLOOMS: u8 = 1;
/// Fixed header before a `BEP7` `READERS` entry's SoA columns: `cell_idx u32 | count u32 | flags u8 | pad [3]`.
pub(super) const READER_HEAD_V7: usize = IDX + 4 + 1 + 3;
/// One sparse row bloom run: `read_idx u16 | bloom u128`.
pub(super) const BLOOM_RUN_V7: usize = 2 + 16;
/// Truncated BLAKE3 cell digest prefix stored in compact `CELLS` entries.
pub(super) const CELL_PREFIX_LEN: usize = 16;

/// Fixed header before the `(n + 1)` start table:
/// `magic [4] | bits [1] | index [4] | page_flags [1] | names_count [4] | cells_count [4] | ids_count [4] | 8 x count [32]`.
pub(super) const HEAD_V7: usize = 4 + 1 + 4 + 1 + 4 * 3 + 4 * SECTIONS;
/// One `cells_dict` entry: `of_id_or_idx u32 | cell [16]`.
pub(super) const DICT_CELL: usize = IDX + CELL;
/// Fixed prefix of a `BEP7` row (44 bytes):
/// `name_or_id | key_idx | phase [3] | file_or_id | source_idx | out_idx | serial u64 | findings u32 | flags u8 | defines u32 | reads u32`.
pub(super) const ROW_FIXED_V7: usize = IDX + IDX + 3 + IDX + IDX + IDX + 8 + 4 + 1 + 4 + 4;
/// One `BEP7` row define entry: `cell_idx u32 | digest_idx u32`.
pub(super) const DEFINE_V7: usize = IDX + IDX;
/// One self-contained `BEP7` row read entry: `cell_idx u32 | digest_idx u32`.
pub(super) const READ_V7_FULL: usize = IDX + IDX;
/// One generation-checked compact `BEP7` row read entry: `cell_idx u32` (canonically sorted).
pub(super) const READ_V7_GEN: usize = IDX;
/// One self-contained `BEP7` `CELLS` entry: `cell_idx u32 | digest_idx u32 | gen u64`.
pub(super) const CELL_ENTRY_V7_FULL: usize = IDX + IDX + 8;
/// One compact `BEP7` `CELLS` entry: `cell_idx u32 | digest_prefix [16] | gen u64`.
pub(super) const CELL_ENTRY_V7_COMPACT: usize = IDX + CELL_PREFIX_LEN + 8;
/// One `BEP7` `OWED_CELLS` entry: `cell_idx u32 | gen u64`.
pub(super) const OWED_CELL_V7: usize = IDX + 8;
/// One `BEP7` `OWED_TASKS` entry: `name_or_id u32 | phase [3] | source_idx u32 | file_or_id u32`.
pub(super) const OWED_TASK_V7: usize = IDX + 3 + IDX + IDX;
/// One `BEP7` `FILES` member entry: `name_or_id u32 | standing u8 | key_idx u32 | phase [3] | source_idx u32`.
pub(super) const FILE_MEMBER_V7: usize = IDX + 1 + IDX + 3 + IDX;
/// Short `BEP7` `CAUSES` entry (`New`, `KeyMoved`, `Owed`, `Inline`): `name_or_id u32 | gen u64 | tag u8`.
pub(super) const CAUSE_SHORT_V7: usize = IDX + 8 + 1;
/// Full `BEP7` `CAUSES` entry (`ReadMoved`): short prefix + `cell_idx u32 | was_idx u32 | now_idx u32`.
pub(super) const CAUSE_READ_MOVED_V7: usize = CAUSE_SHORT_V7 + IDX + IDX + IDX;
/// One `BEP7` `RECORDS` entry: `name_or_id u32 | key_idx u32`.
pub(super) const RECORD_V7: usize = IDX + IDX;

#[inline(always)]
pub(super) const fn kind_u8(kind: Kind) -> u8 {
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

/// First 16 bytes of a 32-byte BLAKE3 `ContentId` digest.
#[inline]
pub fn digest_prefix16(digest: &ContentId) -> [u8; CELL_PREFIX_LEN] {
    digest.0.first_chunk::<CELL_PREFIX_LEN>().copied().unwrap_or([0u8; CELL_PREFIX_LEN])
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct NameKey(Name);

impl DigestKey for NameKey {
    #[inline(always)]
    fn digest_word(&self) -> u64 {
        fold_part(digest_word(&self.0.subject.0), u64::from(kind_u8(self.0.kind)))
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct CellKey(CellId);

impl DigestKey for CellKey {
    #[inline(always)]
    fn digest_word(&self) -> u64 {
        let w0 = fold_part(digest_word(&self.0.of.subject.0), u64::from(kind_u8(self.0.of.kind)));
        let (chunks, _) = self.0.cell.0.as_chunks::<8>();
        let c0 = chunks.first().copied().map_or(0, u64::from_le_bytes);
        let c1 = chunks.get(1).copied().map_or(0, u64::from_le_bytes);
        fold_part(fold_part(w0, c0), c1)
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

#[derive(Clone, Copy, PartialEq, Eq)]
struct IdKey(ContentId);

impl DigestKey for IdKey {
    #[inline(always)]
    fn digest_word(&self) -> u64 {
        digest_word(&self.0.0)
    }
}

/// Deterministic dictionary builder for `BEP7` pages.
///
/// - When `tasks` is `None` (self-contained mode): collects unique `Name`, `CellId`, `ContentId`,
///   sorts each strictly ascending, and assigns canonical `0..len` indices.
/// - When `tasks` is `Some` (compact `TaskTable` mode): `names` stays empty (`0` bytes on page!),
///   `name_idx` returns the task's global `TaskId.0`, and `cells` stores sorted unique
///   `(TaskId, Cell)` pairs so zero 33-byte `Name`s are ever duplicated on the page!
pub(super) struct DictBuilder<'r, 't, A: Allocator + Copy> {
    tasks: Option<&'r TaskTable<'t>>,
    names: Vec<Name, A>,
    name_map: Map<NameKey, u32, DigestState, A>,
    cells: Vec<CellId, A>,
    cell_map: Map<CellKey, u32, DigestState, A>,
    compact_cells: Vec<CompactCellKey, A>,
    compact_cell_map: Map<CompactCellKey, u32, DigestState, A>,
    ids: Vec<ContentId, A>,
    id_map: Map<IdKey, u32, DigestState, A>,
}

impl<'r, 't, A: Allocator + Copy> DictBuilder<'r, 't, A> {
    pub(super) fn new_with_tasks_in(tasks: Option<&'r TaskTable<'t>>, alloc: A) -> Self {
        Self {
            tasks,
            names: Vec::new_in(alloc),
            name_map: Map::new(MapOpts { hasher: DigestState, alloc, capacity: None }),
            cells: Vec::new_in(alloc),
            cell_map: Map::new(MapOpts { hasher: DigestState, alloc, capacity: None }),
            compact_cells: Vec::new_in(alloc),
            compact_cell_map: Map::new(MapOpts { hasher: DigestState, alloc, capacity: None }),
            ids: Vec::new_in(alloc),
            id_map: Map::new(MapOpts { hasher: DigestState, alloc, capacity: None }),
        }
    }

    #[inline]
    pub(super) fn is_task_table(&self) -> bool {
        self.tasks.is_some()
    }

    #[inline]
    pub(super) fn add_name(&mut self, name: Name) {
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
    pub(super) fn add_cell(&mut self, cell: CellId) {
        if let Some(tasks) = self.tasks {
            let of = tasks.id_of(cell.of).map_or(0, |id| id.0);
            self.add_compact_cell(of, cell.cell);
            return;
        }
        self.add_name(cell.of);
        let key = CellKey(cell);
        if self.cell_map.get(&key).is_none() {
            self.cell_map.insert(key, 0);
            self.cells.push(cell);
        }
    }

    #[inline]
    pub(super) fn add_compact_cell(&mut self, of_task_id: u32, cell: Cell) {
        let key = CompactCellKey { of: of_task_id, cell };
        if self.compact_cell_map.get(&key).is_none() {
            self.compact_cell_map.insert(key, 0);
            self.compact_cells.push(key);
        }
    }

    #[inline]
    pub(super) fn add_id(&mut self, id: ContentId) {
        let key = IdKey(id);
        if self.id_map.get(&key).is_none() {
            self.id_map.insert(key, 0);
            self.ids.push(id);
        }
    }

    pub(super) fn finalize(&mut self) {
        if self.tasks.is_some() {
            self.compact_cells.sort_unstable();
            for (i, &c) in self.compact_cells.iter().enumerate() {
                self.compact_cell_map.insert(c, u32::try_from(i).unwrap_or(u32::MAX));
            }
        } else {
            self.names.sort_unstable();
            for (i, &n) in self.names.iter().enumerate() {
                self.name_map.insert(NameKey(n), u32::try_from(i).unwrap_or(u32::MAX));
            }
            self.cells.sort_unstable();
            for (i, &c) in self.cells.iter().enumerate() {
                self.cell_map.insert(CellKey(c), u32::try_from(i).unwrap_or(u32::MAX));
            }
        }
        self.ids.sort_unstable();
        for (i, &id) in self.ids.iter().enumerate() {
            self.id_map.insert(IdKey(id), u32::try_from(i).unwrap_or(u32::MAX));
        }
    }

    pub(super) fn names_len(&self) -> usize {
        self.names.len()
    }

    pub(super) fn cells_len(&self) -> usize {
        if self.tasks.is_some() {
            self.compact_cells.len()
        } else {
            self.cells.len()
        }
    }

    pub(super) fn ids_len(&self) -> usize {
        self.ids.len()
    }

    #[inline]
    pub(super) fn name_idx(&self, name: Name) -> u32 {
        match self.tasks {
            Some(tasks) => tasks.id_of(name).map_or(0, |id| id.0),
            None => self.name_map.get(&NameKey(name)).copied().unwrap_or(0),
        }
    }

    #[inline]
    pub(super) fn cell_idx(&self, cell: &CellId) -> u32 {
        match self.tasks {
            Some(tasks) => {
                let of = tasks.id_of(cell.of).map_or(0, |id| id.0);
                self.compact_cell_idx(of, cell.cell)
            }
            None => self.cell_map.get(&CellKey(*cell)).copied().unwrap_or(0),
        }
    }

    #[inline]
    pub(super) fn compact_cell_idx(&self, of_task_id: u32, cell: Cell) -> u32 {
        self.compact_cell_map
            .get(&CompactCellKey { of: of_task_id, cell })
            .copied()
            .unwrap_or(0)
    }

    #[inline]
    pub(super) fn id_idx(&self, id: &ContentId) -> u32 {
        self.id_map.get(&IdKey(*id)).copied().unwrap_or(0)
    }

    pub(super) fn write_dicts(&self, out: &mut SVec<'_, u8>) {
        if self.tasks.is_some() {
            for c in self.compact_cells.iter() {
                out.extend_from_slice(&c.of.to_le_bytes());
                out.extend_from_slice(&c.cell.0);
            }
        } else {
            for &n in self.names.iter() {
                put_name(out, n);
            }
            for c in self.cells.iter() {
                out.extend_from_slice(&self.name_idx(c.of).to_le_bytes());
                out.extend_from_slice(&c.cell.0);
            }
        }
        for id in self.ids.iter() {
            put_id(out, id);
        }
    }
}

/// Byte offset where the first section entry begins in a `BEP7` page.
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
pub(super) fn readers_len_v7(count: usize, has_blooms: bool) -> usize {
    let ids = IDX.saturating_mul(count);
    let blooms = if has_blooms { 16usize.saturating_mul(count) } else { 0 };
    READER_HEAD_V7.saturating_add(ids).saturating_add(blooms)
}

#[inline]
pub(super) fn cause_len_v7(cause: Cause) -> usize {
    match cause {
        Cause::ReadMoved { .. } => CAUSE_READ_MOVED_V7,
        Cause::New | Cause::KeyMoved | Cause::Owed | Cause::Inline => CAUSE_SHORT_V7,
    }
}

pub(super) fn write_header_v7<A: Allocator + Copy>(
    page: &mut SVec<'_, u8>,
    bits: u8,
    index: u32,
    page_flags: u8,
    dicts: &DictBuilder<'_, '_, A>,
    counts: [usize; SECTIONS],
) {
    page.extend_from_slice(PAGE_MAGIC);
    page.push(bits);
    page.extend_from_slice(&index.to_le_bytes());
    page.push(page_flags);
    put_u32(page, dicts.names_len());
    put_u32(page, dicts.cells_len());
    put_u32(page, dicts.ids_len());
    for count in counts {
        put_u32(page, count);
    }
}

#[inline]
pub(super) fn put_idx(out: &mut SVec<'_, u8>, idx: u32) {
    out.extend_from_slice(&idx.to_le_bytes());
}

/// Borrowed view over row-level `ModBloom` masks during either whole-answer encoding (`Full`) or
/// incremental `PageJob` merging (`Delta`), avoiding intermediate map conversions.
#[derive(Clone, Copy)]
pub(super) enum RowBlooms<'r, 'm> {
    None,
    Full(&'r SMap<'m, (CellId, Name), ModBloom>),
    Delta(&'r SMap<'m, (CellId, Name), Option<ModBloom>>),
}

impl<'r, 'm> RowBlooms<'r, 'm> {
    #[inline]
    pub(super) fn is_empty(self) -> bool {
        match self {
            Self::None => true,
            Self::Full(m) => m.is_empty(),
            Self::Delta(m) => m.is_empty(),
        }
    }

    #[inline]
    pub(super) fn get(self, id: CellId, reader: Name) -> Option<ModBloom> {
        match self {
            Self::None => None,
            Self::Full(m) => m.get(&(id, reader)).copied(),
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
    for (idx, &(cid, _)) in row.reads.iter().enumerate() {
        if idx <= usize::from(u16::MAX) && blooms.get(cid, name).is_some() {
            count = count.saturating_add(1);
        }
    }
    count
}

pub(super) fn collect_row_v7<A: Allocator + Copy>(
    name: Name,
    row: &Row<'_>,
    indexed: bool,
    gen_reads: bool,
    blooms: RowBlooms<'_, '_>,
    dicts: &mut DictBuilder<'_, '_, A>,
) -> usize {
    dicts.add_name(name);
    dicts.add_id(row.key.0);
    dicts.add_name(row.file);
    dicts.add_id(row.source);
    dicts.add_id(row.out);
    for &(cell, digest) in row.defines.iter() {
        dicts.add_cell(CellId { of: name, cell });
        dicts.add_id(digest);
    }
    for &(id, digest) in row.reads.iter() {
        dicts.add_cell(id);
        if !gen_reads {
            dicts.add_id(digest);
        }
    }
    let bloom_runs = count_row_blooms(name, row, blooms);
    row_len_v7(row.defines.len(), row.reads.len(), indexed && !gen_reads, gen_reads, bloom_runs)
}

#[expect(clippy::too_many_arguments, reason = "BEP7 row encoder: each argument one encoding parameter or scratch")]
pub(super) fn write_row_v7<A: Allocator + Copy>(
    out: &mut SVec<'_, u8>,
    name: Name,
    row: &Row<'_>,
    indexed: bool,
    gen_reads: bool,
    blooms: RowBlooms<'_, '_>,
    dicts: &DictBuilder<'_, '_, A>,
    scratch: A,
) {
    let bloom_runs_count = count_row_blooms(name, row, blooms);
    let eff_indexed = indexed && !gen_reads;
    put_idx(out, dicts.name_idx(name));
    put_idx(out, dicts.id_idx(&row.key.0));
    put_phase(out, row.phase);
    put_idx(out, dicts.name_idx(row.file));
    put_idx(out, dicts.id_idx(&row.source));
    put_idx(out, dicts.id_idx(&row.out));
    out.extend_from_slice(&row.serial.0.to_le_bytes());
    out.extend_from_slice(&row.findings.to_le_bytes());
    let flags = u8::from(row.inline) * INLINE
        | u8::from(row.failed) * FAILED
        | u8::from(eff_indexed) * INDEXED
        | u8::from(bloom_runs_count > 0) * HAS_BLOOMS;
    out.push(flags);
    put_u32(out, row.defines.len());
    put_u32(out, row.reads.len());
    for &(cell, digest) in row.defines.iter() {
        put_idx(out, dicts.cell_idx(&CellId { of: name, cell }));
        put_idx(out, dicts.id_idx(&digest));
    }
    if gen_reads {
        // Canonically sort reads strictly ascending by `cell_idx: u32` (zero `digest_idx`,
        // zero `by_cell`!) and attach sparse `bloom_runs` at the sorted indices.
        let mut sorted: Vec<(u32, Option<ModBloom>), A> = Vec::with_capacity_in(row.reads.len(), scratch);
        for &(id, _) in row.reads.iter() {
            let bloom = blooms.get(id, name);
            sorted.push((dicts.cell_idx(&id), bloom));
        }
        sorted.sort_unstable_by_key(|&(cidx, _)| cidx);
        for &(cidx, _) in sorted.iter() {
            put_idx(out, cidx);
        }
        if bloom_runs_count > 0 {
            let bc_u16 = u16::try_from(bloom_runs_count).unwrap_or(u16::MAX);
            out.extend_from_slice(&bc_u16.to_le_bytes());
            for (idx, &(_, bloom)) in sorted.iter().enumerate() {
                if let Some(b) = bloom
                    && let Ok(idx_u16) = u16::try_from(idx)
                {
                    out.extend_from_slice(&idx_u16.to_le_bytes());
                    out.extend_from_slice(&b.0.to_le_bytes());
                }
            }
        }
    } else {
        for &(id, digest) in row.reads.iter() {
            put_idx(out, dicts.cell_idx(&id));
            put_idx(out, dicts.id_idx(&digest));
        }
        if eff_indexed {
            for at in row.by_cell.iter() {
                out.extend_from_slice(&at.to_le_bytes());
            }
        }
        if bloom_runs_count > 0 {
            let bc_u16 = u16::try_from(bloom_runs_count).unwrap_or(u16::MAX);
            out.extend_from_slice(&bc_u16.to_le_bytes());
            for (idx, &(id, _)) in row.reads.iter().enumerate() {
                if let Some(b) = blooms.get(id, name)
                    && let Ok(idx_u16) = u16::try_from(idx)
                {
                    out.extend_from_slice(&idx_u16.to_le_bytes());
                    out.extend_from_slice(&b.0.to_le_bytes());
                }
            }
        }
    }
}

pub(super) fn collect_cause_v7<A: Allocator + Copy>(
    name: Name,
    cause: Cause,
    dicts: &mut DictBuilder<'_, '_, A>,
) -> usize {
    dicts.add_name(name);
    if let Cause::ReadMoved { read, was, now } = cause {
        dicts.add_cell(read);
        dicts.add_id(was);
        dicts.add_id(now);
    }
    cause_len_v7(cause)
}

pub(super) fn write_cause_v7<A: Allocator + Copy>(
    out: &mut SVec<'_, u8>,
    name: Name,
    serial: Gen,
    cause: Cause,
    dicts: &DictBuilder<'_, '_, A>,
) {
    put_idx(out, dicts.name_idx(name));
    out.extend_from_slice(&serial.0.to_le_bytes());
    match cause {
        Cause::New => out.push(0),
        Cause::KeyMoved => out.push(1),
        Cause::ReadMoved { read, was, now } => {
            out.push(2);
            put_idx(out, dicts.cell_idx(&read));
            put_idx(out, dicts.id_idx(&was));
            put_idx(out, dicts.id_idx(&now));
        }
        Cause::Owed => out.push(3),
        Cause::Inline => out.push(4),
    }
}

/// Source of one section entry when encoding, merging, or re-paging into a `BEP7` page.
///
/// Borrowed variants (`RowRef`, `CellVal`, `OwedCellVal`, `OwedTaskVal`, `CauseVal`, `RecordVal`,
/// `ReadersNames`) eliminate intermediate per-entry flat `SVec<u8>` heap allocations on the main
/// thread so `PageJob::run_in` performs 100% of serialization in parallel inside worker scratch.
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
    /// Existing `BEP7` entry borrowed zero-copy from a previous `VerifiedPage`.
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

/// Intern every dictionary reference in `src` and return its exact `BEP7` encoded byte length.
pub(super) fn collect_entry_v7<A: Allocator + Copy>(
    section: usize,
    src: EntrySource<'_, '_>,
    page_flags: u8,
    dicts: &mut DictBuilder<'_, '_, A>,
) -> usize {
    let gen_reads = (page_flags & PAGE_FLAG_GEN_READS) != 0;
    let cell_prefix16 = (page_flags & PAGE_FLAG_CELL_PREFIX16) != 0;
    match src {
        EntrySource::RowRef { name, row, blooms } => {
            let indexed = super::row_is_indexed(row);
            collect_row_v7(name, row, indexed, gen_reads, blooms, dicts)
        }
        EntrySource::CellVal { id, digest, .. } => {
            dicts.add_cell(id);
            if cell_prefix16 {
                CELL_ENTRY_V7_COMPACT
            } else {
                dicts.add_id(digest);
                CELL_ENTRY_V7_FULL
            }
        }
        EntrySource::OwedCellVal { id, .. } => {
            dicts.add_cell(id);
            OWED_CELL_V7
        }
        EntrySource::OwedTaskVal { planned } => {
            dicts.add_name(planned.name);
            dicts.add_id(planned.source);
            dicts.add_name(planned.file);
            OWED_TASK_V7
        }
        EntrySource::FileFlat(b) => {
            dicts.add_name(view::name(b));
            let members = b.get(NAME + 4..).unwrap_or(&[]);
            let mut count = 0usize;
            for m in members.chunks_exact(FILE_MEMBER) {
                count = count.saturating_add(1);
                dicts.add_name(view::name(m));
                if m.get(NAME).copied() == Some(1) {
                    dicts.add_id(view::id(m.get(NAME + 1..).unwrap_or(&[])));
                    dicts.add_id(view::id(m.get(NAME + 1 + ID + 3..).unwrap_or(&[])));
                }
            }
            IDX + 4 + count * FILE_MEMBER_V7
        }
        EntrySource::CauseVal { name, cause, .. } => collect_cause_v7(name, cause, dicts),
        EntrySource::RecordVal { name, key } => {
            dicts.add_name(name);
            dicts.add_id(key.0);
            RECORD_V7
        }
        EntrySource::ReadersNames { id, names, blooms } => {
            dicts.add_cell(id);
            for &name in names.iter() {
                dicts.add_name(name);
            }
            readers_len_v7(names.len(), blooms.is_some())
        }
        EntrySource::ReadersIds { id, ids, blooms } => {
            dicts.add_cell(id);
            readers_len_v7(ids.len(), blooms.is_some())
        }
        EntrySource::Existing { dicts: old, page_flags: old_flags, bytes: b } => {
            collect_existing_entry(section, old, old_flags, b, page_flags, dicts)
        }
    }
}

/// Encode `src` into `out` using finalized `dicts`. For `RECORDS`, returns `(Name, Key)` (when
/// `tasks` is `Some` or self-contained `Name` is known).
pub(super) fn write_entry_v7<A: Allocator + Copy>(
    section: usize,
    src: EntrySource<'_, '_>,
    page_flags: u8,
    dicts: &DictBuilder<'_, '_, A>,
    tasks: Option<&TaskTable<'_>>,
    out: &mut SVec<'_, u8>,
    scratch: A,
) -> Option<(Name, Key)> {
    let gen_reads = (page_flags & PAGE_FLAG_GEN_READS) != 0;
    let cell_prefix16 = (page_flags & PAGE_FLAG_CELL_PREFIX16) != 0;
    match src {
        EntrySource::RowRef { name, row, blooms } => {
            let indexed = super::row_is_indexed(row);
            write_row_v7(out, name, row, indexed, gen_reads, blooms, dicts, scratch);
            None
        }
        EntrySource::CellVal { id, digest, moved } => {
            put_idx(out, dicts.cell_idx(&id));
            if cell_prefix16 {
                out.extend_from_slice(&digest_prefix16(&digest));
            } else {
                put_idx(out, dicts.id_idx(&digest));
            }
            out.extend_from_slice(&moved.0.to_le_bytes());
            None
        }
        EntrySource::OwedCellVal { id, moved } => {
            put_idx(out, dicts.cell_idx(&id));
            out.extend_from_slice(&moved.0.to_le_bytes());
            None
        }
        EntrySource::OwedTaskVal { planned } => {
            put_idx(out, dicts.name_idx(planned.name));
            put_phase(out, planned.phase);
            put_idx(out, dicts.id_idx(&planned.source));
            put_idx(out, dicts.name_idx(planned.file));
            None
        }
        EntrySource::FileFlat(b) => {
            put_idx(out, dicts.name_idx(view::name(b)));
            let members = b.get(NAME + 4..).unwrap_or(&[]);
            put_u32(out, members.len() / FILE_MEMBER);
            if dicts.is_task_table() {
                // Sort file members by TaskId in compact TaskTable mode so binary search by TaskId holds.
                let mut rows: Vec<(u32, &[u8]), A> = Vec::with_capacity_in(members.len() / FILE_MEMBER, scratch);
                for m in members.chunks_exact(FILE_MEMBER) {
                    rows.push((dicts.name_idx(view::name(m)), m));
                }
                rows.sort_unstable_by_key(|&(tid, _)| tid);
                for (tid, m) in rows {
                    put_idx(out, tid);
                    let standing = m.get(NAME).copied().unwrap_or(0);
                    out.push(standing);
                    if standing == 1 {
                        put_idx(out, dicts.id_idx(&view::id(m.get(NAME + 1..).unwrap_or(&[]))));
                        out.extend_from_slice(m.get(NAME + 1 + ID..NAME + 1 + ID + 3).unwrap_or(&[0; 3]));
                        put_idx(out, dicts.id_idx(&view::id(m.get(NAME + 1 + ID + 3..).unwrap_or(&[]))));
                    } else {
                        out.extend_from_slice(&[0u8; IDX + 3 + IDX]);
                    }
                }
            } else {
                for m in members.chunks_exact(FILE_MEMBER) {
                    put_idx(out, dicts.name_idx(view::name(m)));
                    let standing = m.get(NAME).copied().unwrap_or(0);
                    out.push(standing);
                    if standing == 1 {
                        put_idx(out, dicts.id_idx(&view::id(m.get(NAME + 1..).unwrap_or(&[]))));
                        out.extend_from_slice(m.get(NAME + 1 + ID..NAME + 1 + ID + 3).unwrap_or(&[0; 3]));
                        put_idx(out, dicts.id_idx(&view::id(m.get(NAME + 1 + ID + 3..).unwrap_or(&[]))));
                    } else {
                        out.extend_from_slice(&[0u8; IDX + 3 + IDX]);
                    }
                }
            }
            None
        }
        EntrySource::CauseVal { name, serial, cause } => {
            write_cause_v7(out, name, serial, cause, dicts);
            None
        }
        EntrySource::RecordVal { name, key } => {
            put_idx(out, dicts.name_idx(name));
            put_idx(out, dicts.id_idx(&key.0));
            Some((name, key))
        }
        EntrySource::ReadersNames { id, names, blooms } => {
            put_idx(out, dicts.cell_idx(&id));
            put_u32(out, names.len());
            let has_blooms = blooms.is_some();
            out.push(u8::from(has_blooms) * READER_FLAG_BLOOMS);
            out.extend_from_slice(&[0u8; 3]);
            if dicts.is_task_table() {
                let mut pairs: Vec<(u32, ModBloom), A> = Vec::with_capacity_in(names.len(), scratch);
                for (i, &name) in names.iter().enumerate() {
                    let b = blooms.and_then(|bs| bs.get(i).copied()).unwrap_or(ModBloom::ALL);
                    pairs.push((dicts.name_idx(name), b));
                }
                pairs.sort_unstable_by_key(|&(tid, _)| tid);
                for &(tid, _) in pairs.iter() {
                    put_idx(out, tid);
                }
                if has_blooms {
                    for &(_, b) in pairs.iter() {
                        out.extend_from_slice(&b.0.to_le_bytes());
                    }
                }
            } else {
                for &name in names.iter() {
                    put_idx(out, dicts.name_idx(name));
                }
                if let Some(bs) = blooms {
                    for &b in bs.iter() {
                        out.extend_from_slice(&b.0.to_le_bytes());
                    }
                }
            }
            None
        }
        EntrySource::ReadersIds { id, ids, blooms } => {
            put_idx(out, dicts.cell_idx(&id));
            put_u32(out, ids.len());
            let has_blooms = blooms.is_some();
            out.push(u8::from(has_blooms) * READER_FLAG_BLOOMS);
            out.extend_from_slice(&[0u8; 3]);
            for &tid in ids.iter() {
                put_idx(out, tid.0);
            }
            if let Some(bs) = blooms {
                for &b in bs.iter() {
                    out.extend_from_slice(&b.0.to_le_bytes());
                }
            }
            None
        }
        EntrySource::Existing { dicts: old, page_flags: old_flags, bytes: b } => {
            write_existing_entry(section, old, old_flags, b, page_flags, dicts, tasks, out)
        }
    }
}

fn collect_existing_entry<A: Allocator + Copy>(
    section: usize,
    old: PageDicts<'_>,
    old_flags: u8,
    b: &[u8],
    new_flags: u8,
    dicts: &mut DictBuilder<'_, '_, A>,
) -> usize {
    let old_task_table = (old_flags & PAGE_FLAG_TASK_TABLE) != 0;
    let old_gen_reads = (old_flags & PAGE_FLAG_GEN_READS) != 0;
    let old_prefix16 = (old_flags & PAGE_FLAG_CELL_PREFIX16) != 0;
    let new_gen_reads = (new_flags & PAGE_FLAG_GEN_READS) != 0;
    let new_prefix16 = (new_flags & PAGE_FLAG_CELL_PREFIX16) != 0;
    let add_cell_from_old = |cidx: u32, dicts: &mut DictBuilder<'_, '_, A>| {
        if old_task_table {
            let (of_id, cell) = old.cell_of_idx(cidx);
            dicts.add_compact_cell(of_id, cell);
        } else {
            dicts.add_cell(old.cell_id(cidx));
        }
    };
    let add_name_from_old = |nidx: u32, dicts: &mut DictBuilder<'_, '_, A>| {
        if !old_task_table {
            dicts.add_name(old.name(nidx));
        }
    };
    match section {
        ROWS => {
            add_name_from_old(view::word(b), dicts);
            dicts.add_id(old.id(view::word(b.get(4..).unwrap_or(&[]))));
            add_name_from_old(view::word(b.get(11..).unwrap_or(&[])), dicts);
            dicts.add_id(old.id(view::word(b.get(15..).unwrap_or(&[]))));
            dicts.add_id(old.id(view::word(b.get(19..).unwrap_or(&[]))));
            let flags = b.get(ROW_FIXED_V7 - 9).copied().unwrap_or(0);
            let defs = usize::try_from(view::word(b.get(ROW_FIXED_V7 - 8..).unwrap_or(&[]))).unwrap_or(0);
            let reads = usize::try_from(view::word(b.get(ROW_FIXED_V7 - 4..).unwrap_or(&[]))).unwrap_or(0);
            let def_bytes = b.get(ROW_FIXED_V7..ROW_FIXED_V7 + defs * DEFINE_V7).unwrap_or(&[]);
            for chunk in def_bytes.chunks_exact(DEFINE_V7) {
                add_cell_from_old(view::word(chunk), dicts);
                dicts.add_id(old.id(view::word(chunk.get(4..).unwrap_or(&[]))));
            }
            let read_off = ROW_FIXED_V7 + defs * DEFINE_V7;
            let read_stride = if old_gen_reads { READ_V7_GEN } else { READ_V7_FULL };
            let read_bytes = b.get(read_off..read_off + reads * read_stride).unwrap_or(&[]);
            for chunk in read_bytes.chunks_exact(read_stride) {
                add_cell_from_old(view::word(chunk), dicts);
                if !old_gen_reads && !new_gen_reads {
                    dicts.add_id(old.id(view::word(chunk.get(4..).unwrap_or(&[]))));
                }
            }
            let after_reads = read_off
                + reads * read_stride
                + if !old_gen_reads && (flags & INDEXED) != 0 { reads * IDX } else { 0 };
            let bloom_runs = if (flags & HAS_BLOOMS) != 0 {
                let raw = b.get(after_reads..after_reads + 2).unwrap_or(&[0, 0]);
                usize::from(u16::from_le_bytes([raw.first().copied().unwrap_or(0), raw.get(1).copied().unwrap_or(0)]))
            } else {
                0
            };
            row_len_v7(defs, reads, (flags & INDEXED) != 0 && !new_gen_reads, new_gen_reads, bloom_runs)
        }
        CELLS => {
            add_cell_from_old(view::word(b), dicts);
            if new_prefix16 {
                CELL_ENTRY_V7_COMPACT
            } else {
                if !old_prefix16 {
                    dicts.add_id(old.id(view::word(b.get(4..).unwrap_or(&[]))));
                }
                CELL_ENTRY_V7_FULL
            }
        }
        OWED_CELLS => {
            add_cell_from_old(view::word(b), dicts);
            OWED_CELL_V7
        }
        OWED_TASKS => {
            add_name_from_old(view::word(b), dicts);
            dicts.add_id(old.id(view::word(b.get(7..).unwrap_or(&[]))));
            add_name_from_old(view::word(b.get(11..).unwrap_or(&[])), dicts);
            OWED_TASK_V7
        }
        FILES => {
            add_name_from_old(view::word(b), dicts);
            let members = b.get(8..).unwrap_or(&[]);
            let mut count = 0usize;
            for m in members.chunks_exact(FILE_MEMBER_V7) {
                count = count.saturating_add(1);
                add_name_from_old(view::word(m), dicts);
                if m.get(4).copied() == Some(1) {
                    dicts.add_id(old.id(view::word(m.get(5..).unwrap_or(&[]))));
                    dicts.add_id(old.id(view::word(m.get(12..).unwrap_or(&[]))));
                }
            }
            IDX + 4 + count * FILE_MEMBER_V7
        }
        CAUSES => {
            add_name_from_old(view::word(b), dicts);
            let tag = b.get(12).copied().unwrap_or(0);
            if tag == 2 {
                add_cell_from_old(view::word(b.get(13..).unwrap_or(&[])), dicts);
                dicts.add_id(old.id(view::word(b.get(17..).unwrap_or(&[]))));
                dicts.add_id(old.id(view::word(b.get(21..).unwrap_or(&[]))));
                CAUSE_READ_MOVED_V7
            } else {
                CAUSE_SHORT_V7
            }
        }
        RECORDS => {
            add_name_from_old(view::word(b), dicts);
            dicts.add_id(old.id(view::word(b.get(4..).unwrap_or(&[]))));
            RECORD_V7
        }
        READERS => {
            add_cell_from_old(view::word(b), dicts);
            let count = usize::try_from(view::word(b.get(4..).unwrap_or(&[]))).unwrap_or(0);
            let rflags = b.get(8).copied().unwrap_or(0);
            let has_blooms = (rflags & READER_FLAG_BLOOMS) != 0;
            if !old_task_table {
                let ids_bytes = b.get(READER_HEAD_V7..READER_HEAD_V7 + count * IDX).unwrap_or(&[]);
                for chunk in ids_bytes.chunks_exact(IDX) {
                    dicts.add_name(old.name(view::word(chunk)));
                }
            }
            readers_len_v7(count, has_blooms)
        }
        _ => 0,
    }
}

#[expect(clippy::too_many_arguments, reason = "BEP7 existing-entry transcode: old/new page descriptors and output")]
fn write_existing_entry<A: Allocator + Copy>(
    section: usize,
    old: PageDicts<'_>,
    old_flags: u8,
    b: &[u8],
    new_flags: u8,
    dicts: &DictBuilder<'_, '_, A>,
    tasks: Option<&TaskTable<'_>>,
    out: &mut SVec<'_, u8>,
) -> Option<(Name, Key)> {
    let old_task_table = (old_flags & PAGE_FLAG_TASK_TABLE) != 0;
    let old_gen_reads = (old_flags & PAGE_FLAG_GEN_READS) != 0;
    let old_prefix16 = (old_flags & PAGE_FLAG_CELL_PREFIX16) != 0;
    let new_gen_reads = (new_flags & PAGE_FLAG_GEN_READS) != 0;
    let new_prefix16 = (new_flags & PAGE_FLAG_CELL_PREFIX16) != 0;
    let map_name = |nidx: u32| -> u32 {
        if old_task_table {
            nidx
        } else {
            dicts.name_idx(old.name(nidx))
        }
    };
    let map_cell = |cidx: u32| -> u32 {
        if old_task_table {
            let (of_id, cell) = old.cell_of_idx(cidx);
            dicts.compact_cell_idx(of_id, cell)
        } else {
            dicts.cell_idx(&old.cell_id(cidx))
        }
    };
    match section {
        ROWS => {
            put_idx(out, map_name(view::word(b)));
            put_idx(out, dicts.id_idx(&old.id(view::word(b.get(4..).unwrap_or(&[])))));
            out.extend_from_slice(b.get(8..11).unwrap_or(&[0; 3]));
            put_idx(out, map_name(view::word(b.get(11..).unwrap_or(&[]))));
            put_idx(out, dicts.id_idx(&old.id(view::word(b.get(15..).unwrap_or(&[])))));
            put_idx(out, dicts.id_idx(&old.id(view::word(b.get(19..).unwrap_or(&[])))));
            out.extend_from_slice(b.get(23..ROW_FIXED_V7).unwrap_or(&[]));
            let flags = b.get(ROW_FIXED_V7 - 9).copied().unwrap_or(0);
            let defs = usize::try_from(view::word(b.get(ROW_FIXED_V7 - 8..).unwrap_or(&[]))).unwrap_or(0);
            let reads = usize::try_from(view::word(b.get(ROW_FIXED_V7 - 4..).unwrap_or(&[]))).unwrap_or(0);
            let def_bytes = b.get(ROW_FIXED_V7..ROW_FIXED_V7 + defs * DEFINE_V7).unwrap_or(&[]);
            for chunk in def_bytes.chunks_exact(DEFINE_V7) {
                put_idx(out, map_cell(view::word(chunk)));
                put_idx(out, dicts.id_idx(&old.id(view::word(chunk.get(4..).unwrap_or(&[])))));
            }
            let read_off = ROW_FIXED_V7 + defs * DEFINE_V7;
            let read_stride = if old_gen_reads { READ_V7_GEN } else { READ_V7_FULL };
            let read_bytes = b.get(read_off..read_off + reads * read_stride).unwrap_or(&[]);
            for chunk in read_bytes.chunks_exact(read_stride) {
                put_idx(out, map_cell(view::word(chunk)));
                if !old_gen_reads && !new_gen_reads {
                    put_idx(out, dicts.id_idx(&old.id(view::word(chunk.get(4..).unwrap_or(&[])))));
                }
            }
            let mut cursor = read_off + reads * read_stride;
            if !old_gen_reads && (flags & INDEXED) != 0 {
                if !new_gen_reads
                    && let Some(by_cell) = b.get(cursor..cursor + reads * IDX)
                {
                    out.extend_from_slice(by_cell);
                }
                cursor = cursor.saturating_add(reads * IDX);
            }
            if (flags & HAS_BLOOMS) != 0
                && let Some(tail) = b.get(cursor..)
            {
                out.extend_from_slice(tail);
            }
            None
        }
        CELLS => {
            put_idx(out, map_cell(view::word(b)));
            if new_prefix16 {
                if old_prefix16 {
                    out.extend_from_slice(b.get(4..4 + CELL_PREFIX_LEN + 8).unwrap_or(&[0; CELL_PREFIX_LEN + 8]));
                } else {
                    let digest = old.id(view::word(b.get(4..).unwrap_or(&[])));
                    out.extend_from_slice(&digest_prefix16(&digest));
                    out.extend_from_slice(b.get(8..16).unwrap_or(&[0; 8]));
                }
            } else {
                put_idx(out, dicts.id_idx(&old.id(view::word(b.get(4..).unwrap_or(&[])))));
                out.extend_from_slice(b.get(8..16).unwrap_or(&[0; 8]));
            }
            None
        }
        OWED_CELLS => {
            put_idx(out, map_cell(view::word(b)));
            out.extend_from_slice(b.get(4..12).unwrap_or(&[0; 8]));
            None
        }
        OWED_TASKS => {
            put_idx(out, map_name(view::word(b)));
            out.extend_from_slice(b.get(4..7).unwrap_or(&[0; 3]));
            put_idx(out, dicts.id_idx(&old.id(view::word(b.get(7..).unwrap_or(&[])))));
            put_idx(out, map_name(view::word(b.get(11..).unwrap_or(&[]))));
            None
        }
        FILES => {
            put_idx(out, map_name(view::word(b)));
            let members = b.get(8..).unwrap_or(&[]);
            put_u32(out, members.len() / FILE_MEMBER_V7);
            for m in members.chunks_exact(FILE_MEMBER_V7) {
                put_idx(out, map_name(view::word(m)));
                let standing = m.get(4).copied().unwrap_or(0);
                out.push(standing);
                if standing == 1 {
                    put_idx(out, dicts.id_idx(&old.id(view::word(m.get(5..).unwrap_or(&[])))));
                    out.extend_from_slice(m.get(9..12).unwrap_or(&[0; 3]));
                    put_idx(out, dicts.id_idx(&old.id(view::word(m.get(12..).unwrap_or(&[])))));
                } else {
                    out.extend_from_slice(&[0u8; IDX + 3 + IDX]);
                }
            }
            None
        }
        CAUSES => {
            put_idx(out, map_name(view::word(b)));
            out.extend_from_slice(b.get(4..12).unwrap_or(&[0; 8]));
            let tag = b.get(12).copied().unwrap_or(0);
            out.push(tag);
            if tag == 2 {
                put_idx(out, map_cell(view::word(b.get(13..).unwrap_or(&[]))));
                put_idx(out, dicts.id_idx(&old.id(view::word(b.get(17..).unwrap_or(&[])))));
                put_idx(out, dicts.id_idx(&old.id(view::word(b.get(21..).unwrap_or(&[])))));
            }
            None
        }
        RECORDS => {
            let raw_id = view::word(b);
            let rec_id = old.id(view::word(b.get(4..).unwrap_or(&[])));
            put_idx(out, map_name(raw_id));
            put_idx(out, dicts.id_idx(&rec_id));
            let resolved_name = if old_task_table {
                tasks.and_then(|t| t.name_of(TaskId(raw_id)))
            } else {
                Some(old.name(raw_id))
            };
            resolved_name.map(|n| (n, Key(rec_id)))
        }
        READERS => {
            put_idx(out, map_cell(view::word(b)));
            let count = usize::try_from(view::word(b.get(4..).unwrap_or(&[]))).unwrap_or(0);
            let rflags = b.get(8).copied().unwrap_or(0);
            put_u32(out, count);
            out.push(rflags);
            out.extend_from_slice(&[0u8; 3]);
            let ids_end = READER_HEAD_V7 + count * IDX;
            let ids_bytes = b.get(READER_HEAD_V7..ids_end).unwrap_or(&[]);
            if old_task_table {
                out.extend_from_slice(ids_bytes);
            } else {
                for chunk in ids_bytes.chunks_exact(IDX) {
                    put_idx(out, dicts.name_idx(old.name(view::word(chunk))));
                }
            }
            if (rflags & READER_FLAG_BLOOMS) != 0
                && let Some(bloom_bytes) = b.get(ids_end..ids_end + count * 16)
            {
                out.extend_from_slice(bloom_bytes);
            }
            None
        }
        _ => None,
    }
}

/// Write a staging flat `FILE_MEMBER` (101 bytes) from a decoded `BEP7` file member slice.
pub(super) fn write_flat_file_member_from_v7(
    dicts: PageDicts<'_>,
    tasks: Option<&TaskTable<'_>>,
    m: &[u8],
    out: &mut SVec<'_, u8>,
) -> bool {
    let raw_id = view::word(m);
    let member_name = match tasks {
        Some(t) => t.name_of(TaskId(raw_id)).unwrap_or_else(|| Name::new(Kind::Units, ContentId([0; 32]))),
        None => dicts.name(raw_id),
    };
    put_name(out, member_name);
    let standing = m.get(4).copied().unwrap_or(0);
    out.push(standing);
    if standing == 1 {
        put_id(out, &dicts.id(view::word(m.get(5..).unwrap_or(&[]))));
        out.extend_from_slice(m.get(9..12).unwrap_or(&[0; 3]));
        put_id(out, &dicts.id(view::word(m.get(12..).unwrap_or(&[]))));
        true
    } else {
        out.extend_from_slice(&[0u8; ID + 3 + ID]);
        false
    }
}

/// Approximate `BEP7` page weight for sizing `bits_kept_partitioned`.
pub(super) fn estimate_row_v7(defines: usize, reads: usize, compact: bool) -> u64 {
    if compact {
        // Compact BEP7: 0 bytes names_dict, 4 B/read (generation-checked), 8 B/define.
        let base = ROW_FIXED_V7 + 3 * ID;
        u64::try_from(base.saturating_add(defines.saturating_mul(12)).saturating_add(reads.saturating_mul(5)))
            .unwrap_or(u64::MAX)
    } else {
        let base = ROW_FIXED_V7 + NAME + 3 * ID;
        u64::try_from(base.saturating_add(defines.saturating_mul(16)).saturating_add(reads.saturating_mul(12)))
            .unwrap_or(u64::MAX)
    }
}

/// Write a complete `BEP7` page from eight sections of `EntrySource` items (self-contained or
/// compact `TaskTable` mode).
pub(super) fn encode_page_from_sources<'a, A: Allocator + Copy>(
    bits: u8,
    index: u32,
    page_flags: u8,
    tasks: Option<&TaskTable<'_>>,
    sections: [&[EntrySource<'_, '_>]; SECTIONS],
    out_alloc: SharedAlloc<'a>,
    scratch: A,
) -> (SVec<'a, u8>, SVec<'a, (Name, Key)>) {
    let counts = sections.map(|s| s.len());
    let entries: usize = counts.iter().sum();
    if entries == 0 {
        return (SVec::new_in(out_alloc), SVec::new_in(out_alloc));
    }
    let mut dicts = DictBuilder::new_with_tasks_in(tasks, scratch);
    let mut lengths: Vec<usize, A> = Vec::with_capacity_in(entries, scratch);
    let mut body_len = 0usize;
    for (section, items) in sections.iter().enumerate() {
        for &src in items.iter() {
            let len = collect_entry_v7(section, src, page_flags, &mut dicts);
            lengths.push(len);
            body_len = body_len.saturating_add(len);
        }
    }
    dicts.finalize();
    let body_at = body_start_v7(entries, dicts.names_len(), dicts.cells_len(), dicts.ids_len()).unwrap_or(0);
    let total_len = body_at.saturating_add(body_len);
    let mut page: SVec<'a, u8> = Vec::with_capacity_in(total_len, out_alloc);
    write_header_v7(&mut page, bits, index, page_flags, &dicts, counts);
    let mut at = body_at;
    for &len in lengths.iter() {
        put_u32(&mut page, at);
        at = at.saturating_add(len);
    }
    put_u32(&mut page, total_len);
    dicts.write_dicts(&mut page);
    let mut records: SVec<'a, (Name, Key)> =
        Vec::with_capacity_in(counts.get(RECORDS).copied().unwrap_or(0), out_alloc);
    for (section, items) in sections.iter().enumerate() {
        for &src in items.iter() {
            if let Some(rec) = write_entry_v7(section, src, page_flags, &dicts, tasks, &mut page, scratch) {
                records.push(rec);
            }
        }
    }
    debug_assert_eq!(page.len(), total_len, "a BEP7 page's start table ends at its length");
    (page, records)
}
