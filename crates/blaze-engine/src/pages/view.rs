//! A page read in place (`BEP9`). Its bytes come proved ([`Sealed`]); its header, start table,
//! and dictionaries sit at its head. [`VerifiedPage::open`] also checks self-contained row keys,
//! records, file and reader references before exposing their iterators. It allocates nothing.
//!
//! Supports both:
//! - **Compact `TaskTable` + global `CellTable` delta-varint mode (`PAGE_FLAG_COMPACT`)**: zero
//!   `names_dict` and zero `cells_dict` on the page, inline 20-byte `ROWS.defines`, LEB128
//!   delta-varint generation-checked `ROWS.reads` (`~1.2 B/read`, optional sparse `bloom_runs`),
//!   16-byte BLAKE3 digest prefix inline in `CELLS`, and LEB128 delta-varint SoA `READERS`
//!   (`~1.1 B/edge` + automatic sparse/dense `ModBloom` column).
//! - **Self-contained mode (`page_flags == 0`)**: per-page `names_dict`, `cells_dict`, and full
//!   seen digests so standalone `VerifiedPage::open(sealed, page, bits)` works with zero
//!   `TaskTable` parameter.

use super::bep7::{
    self, BLOOM_RUN_V7, CAUSE_READ_MOVED_V7, CAUSE_SHORT_V7, CELL_ENTRY_V7_COMPACT, CELL_PREFIX_LEN,
    DEFINE_V7, DEFINE_V8_COMPACT, DICT_CELL, FILE_MEMBER_V7, HAS_BLOOMS, HEAD_V7, IDX,
    PAGE_FLAG_CELL_PREFIX16, PAGE_FLAG_GEN_READS, PAGE_FLAG_GLOBAL_CELLS_DELTA, PAGE_FLAG_TASK_TABLE,
    READ_V7_FULL, READ_V7_GEN, READER_FLAG_BLOOMS, READER_FLAG_SPARSE_BLOOMS, READER_HEAD_V7,
    READER_HEAD_V8_DELTA, ROW_FIXED_V7, SPARSE_BLOOM_ENTRY,
};
use super::changes::wire_reserve;
use super::{
    Alloc, CAUSES, CELL, CELLS, CELL_ID, CapVec, Cause, Cell, CellId, ContentId, DEFINE, FAILED, FILES,
    FILE_MEMBER, Gen, ID, INDEXED, INLINE, Kept, Key, Kind, MOST_BITS, NAME, Name, OWED_CELLS, OWED_TASKS,
    PAGE_MAGIC, PagesError, Planned, READ, READERS, RECORDS, ROWS, Rd, Row, SECTIONS, SECTION_NAMES, SVec,
    Sealed, SharedAlloc, content_page_of, readers_page_of,
};
use crate::RowFacts;
use crate::overlay::{CellDelta, ModBloom};
use crate::task_table::{CellNo, TaskId, TaskTable};

fn fixed<const N: usize>(bytes: &[u8]) -> Option<[u8; N]> {
    match bytes.get(..N)?.try_into() {
        Ok(field) => Some(field),
        Err(_) => None,
    }
}

pub(super) fn id(bytes: &[u8]) -> ContentId {
    fixed(bytes).map(ContentId).unwrap_or(blaze_drive::key::ABSENT)
}

pub(super) fn name_bytes(wanted: Name) -> [u8; NAME] {
    let mut needle = [0u8; NAME];
    let [kind, subject @ ..] = &mut needle;
    *kind = wanted.kind.wire_byte();
    *subject = wanted.subject.0;
    needle
}

pub(super) fn name(bytes: &[u8]) -> Option<Name> {
    let (&byte, subject) = bytes.split_first()?;
    Some(Name::new(Kind::from_wire_byte(byte)?, ContentId(fixed(subject)?)))
}

fn cell(bytes: &[u8]) -> Cell {
    Cell(fixed(bytes).unwrap_or([0; CELL]))
}

fn cell_id(bytes: &[u8]) -> Option<CellId> {
    Some(CellId { of: name(bytes)?, cell: Cell(fixed(bytes.get(NAME..)?)?) })
}

pub(super) fn word(bytes: &[u8]) -> u32 {
    // No page dictionary can have an entry at this index (u32 byte offsets).
    fixed(bytes).map(u32::from_le_bytes).unwrap_or(u32::MAX)
}

pub(super) fn u16_le(bytes: &[u8]) -> u16 {
    fixed(bytes).map(u16::from_le_bytes).unwrap_or(0)
}

pub(super) fn u128_le(bytes: &[u8]) -> u128 {
    fixed(bytes).map(u128::from_le_bytes).unwrap_or(0)
}

fn serial(bytes: &[u8]) -> Option<Gen> {
    Some(Gen(u64::from_le_bytes(fixed(bytes)?)))
}

/// Borrowed slices of a `BEP9` page's three sorted unique dictionaries (48 bytes, `Copy`, zero
/// allocations). In compact `BEP9` mode, BOTH `names` and `cells` are empty (`0` bytes).
#[derive(Clone, Copy)]
pub(super) struct PageDicts<'b> {
    names: &'b [u8],
    cells: &'b [u8],
    ids: &'b [u8],
}

impl<'b> PageDicts<'b> {
    #[inline]
    pub(super) fn names_count(&self) -> usize {
        self.names.len() / NAME
    }

    #[inline]
    pub(super) fn cells_count(&self) -> usize {
        self.cells.len() / DICT_CELL
    }

    #[inline]
    pub(super) fn ids_count(&self) -> usize {
        self.ids.len() / ID
    }

    #[inline]
    pub(super) fn name(&self, idx: u32) -> Option<Name> {
        let off = bep7::sat_usize(idx).checked_mul(NAME)?;
        name(self.names.get(off..)?)
    }

    #[inline]
    pub(super) fn cell_of_idx(&self, idx: u32) -> (u32, Cell) {
        let off = usize::try_from(idx).unwrap_or(usize::MAX).saturating_mul(DICT_CELL);
        let entry = self.cells.get(off..off.saturating_add(DICT_CELL)).unwrap_or(&[]);
        (word(entry), cell(entry.get(IDX..).unwrap_or(&[])))
    }

    #[inline]
    pub(super) fn cell(&self, idx: u32) -> Cell {
        self.cell_of_idx(idx).1
    }

    #[inline]
    pub(super) fn cell_id(&self, idx: u32) -> Option<CellId> {
        if bep7::sat_usize(idx) >= self.cells_count() {
            return None;
        }
        let (of_idx, c) = self.cell_of_idx(idx);
        Some(CellId { of: self.name(of_idx)?, cell: c })
    }

    #[inline]
    pub(super) fn id(&self, idx: u32) -> ContentId {
        self.get_id(idx).unwrap_or(blaze_drive::key::ABSENT)
    }

    pub(super) fn get_id(&self, idx: u32) -> Option<ContentId> {
        let off = bep7::sat_usize(idx).checked_mul(ID)?;
        Some(ContentId(fixed(self.ids.get(off..)?)?))
    }

    pub(super) fn find_name(&self, wanted: Name) -> Option<u32> {
        let needle = name_bytes(wanted);
        let (at, _) = crate::search(self.names_count(), |i| {
            let off = i.saturating_mul(NAME);
            self.names.get(off..off.saturating_add(NAME)).unwrap_or(&[]).cmp(needle.as_slice())
        });
        at.and_then(|i| u32::try_from(i).ok())
    }

    pub(super) fn find_cell_by_of(&self, of_idx: u32, wanted_cell: Cell) -> Option<u32> {
        let (at, _) = crate::search(self.cells_count(), |i| {
            let off = i.saturating_mul(DICT_CELL);
            let entry = self.cells.get(off..off.saturating_add(DICT_CELL)).unwrap_or(&[]);
            word(entry)
                .cmp(&of_idx)
                .then_with(|| entry.get(IDX..DICT_CELL).unwrap_or(&[]).cmp(wanted_cell.0.as_slice()))
        });
        at.and_then(|i| u32::try_from(i).ok())
    }

    pub(super) fn find_cell_id(&self, wanted: &CellId) -> Option<u32> {
        let of_idx = self.find_name(wanted.of)?;
        self.find_cell_by_of(of_idx, wanted.cell)
    }
}

/// Zero-alloc view over `u32` `TaskId`s (compact delta-varint `~1.1 B/edge`) or page-local
/// `name_idx`s (self-contained fixed `4 B/edge`) in a `BEP9` `READERS` entry.
#[derive(Clone, Copy)]
pub struct StoredTaskIds<'b> {
    bytes: &'b [u8],
    remaining: usize,
    prev: u32,
    started: bool,
    delta_varint: bool,
}

impl<'b> StoredTaskIds<'b> {
    #[inline]
    pub(super) fn empty() -> Self {
        Self { bytes: &[], remaining: 0, prev: 0, started: false, delta_varint: false }
    }

    #[inline]
    pub(super) fn fixed(bytes: &'b [u8]) -> Self {
        Self {
            bytes,
            remaining: bytes.len() / IDX,
            prev: 0,
            started: false,
            delta_varint: false,
        }
    }

    #[inline]
    pub(super) fn delta(bytes: &'b [u8], count: usize) -> Self {
        Self {
            bytes,
            remaining: count,
            prev: 0,
            started: false,
            delta_varint: true,
        }
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.remaining
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.remaining == 0
    }

    #[inline]
    pub fn get(&self, index: usize) -> Option<u32> {
        if index >= self.remaining {
            return None;
        }
        if !self.delta_varint {
            let off = index.checked_mul(IDX)?;
            let slice = self.bytes.get(off..off.checked_add(IDX)?)?;
            return Some(word(slice));
        }
        let mut copy = *self;
        copy.nth(index)
    }

    #[inline]
    pub fn binary_search(&self, target: u32) -> Option<usize> {
        if !self.delta_varint {
            let (found, _) = crate::search(self.remaining, |i| {
                self.get(i).unwrap_or(u32::MAX).cmp(&target)
            });
            return found;
        }
        let mut slice = self.bytes;
        let mut prev = self.prev;
        let mut started = self.started;
        for i in 0..self.remaining {
            let d = bep7::decode_varint(&mut slice)?;
            let val = if !started {
                started = true;
                d
            } else {
                prev.checked_add(1)?.checked_add(d)?
            };
            if val >= target {
                return (val == target).then_some(i);
            }
            prev = val;
        }
        None
    }

    #[inline]
    pub fn iter(&self) -> impl ExactSizeIterator<Item = u32> + 'b {
        *self
    }
}

impl Iterator for StoredTaskIds<'_> {
    type Item = u32;
    #[inline]
    fn next(&mut self) -> Option<u32> {
        if self.remaining == 0 {
            return None;
        }
        if !self.delta_varint {
            let head = self.bytes.get(..IDX)?;
            self.bytes = self.bytes.get(IDX..)?;
            self.remaining -= 1;
            return Some(word(head));
        }
        let d = bep7::decode_varint(&mut self.bytes)?;
        let val = if !self.started {
            self.started = true;
            d
        } else {
            self.prev.checked_add(1)?.checked_add(d)?
        };
        self.prev = val;
        self.remaining -= 1;
        Some(val)
    }
    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        (self.remaining, Some(self.remaining))
    }
}
impl ExactSizeIterator for StoredTaskIds<'_> {}

/// Zero-alloc view over parallel `u128` [`ModBloom`] values in a `BEP9` `READERS` entry,
/// supporting BOTH dense (`count x 16 B`) and sparse (`bloom_count x (reader_idx: u32, bloom: u128)`)
/// wire encodings transparently.
#[derive(Clone, Copy)]
pub struct StoredBlooms<'b> {
    bytes: &'b [u8],
    total: usize,
    cursor: usize,
    sparse_pos: usize,
    sparse: bool,
}

impl<'b> StoredBlooms<'b> {
    #[inline]
    pub(super) fn dense(bytes: &'b [u8]) -> Self {
        Self {
            bytes,
            total: bytes.len() / 16,
            cursor: 0,
            sparse_pos: 0,
            sparse: false,
        }
    }

    #[inline]
    pub(super) fn sparse(bytes: &'b [u8], total: usize) -> Self {
        Self {
            bytes,
            total,
            cursor: 0,
            sparse_pos: 0,
            sparse: true,
        }
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.total.saturating_sub(self.cursor)
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    #[inline]
    pub fn get(&self, index: usize) -> Option<ModBloom> {
        let logical = self.cursor.checked_add(index)?;
        if logical >= self.total {
            return None;
        }
        if !self.sparse {
            let off = logical.checked_mul(16)?;
            let slice = self.bytes.get(off..off.checked_add(16)?)?;
            return Some(ModBloom(u128_le(slice)));
        }
        let target = bep7::opt_u32(logical)?;
        let count = self.bytes.len() / SPARSE_BLOOM_ENTRY;
        let (found, _) = crate::search(count, |i| {
            let off = i.saturating_mul(SPARSE_BLOOM_ENTRY);
            word(self.bytes.get(off..).unwrap_or(&[])).cmp(&target)
        });
        match found {
            Some(i) => {
                let off = i.saturating_mul(SPARSE_BLOOM_ENTRY).saturating_add(4);
                Some(ModBloom(u128_le(self.bytes.get(off..).unwrap_or(&[]))))
            }
            None => Some(ModBloom::ALL),
        }
    }

    #[inline]
    pub fn iter(&self) -> impl ExactSizeIterator<Item = ModBloom> + 'b {
        *self
    }
}

impl Iterator for StoredBlooms<'_> {
    type Item = ModBloom;
    #[inline]
    fn next(&mut self) -> Option<ModBloom> {
        if self.cursor >= self.total {
            return None;
        }
        let idx = self.cursor;
        self.cursor = self.cursor.checked_add(1)?;
        if !self.sparse {
            let off = idx.saturating_mul(16);
            let slice = self.bytes.get(off..off.saturating_add(16))?;
            return Some(ModBloom(u128_le(slice)));
        }
        if let Some(entry) = self.bytes.get(self.sparse_pos..self.sparse_pos.saturating_add(SPARSE_BLOOM_ENTRY)) {
            let ridx = bep7::sat_usize(word(entry));
            if ridx == idx {
                self.sparse_pos = self.sparse_pos.checked_add(SPARSE_BLOOM_ENTRY)?;
                return Some(ModBloom(u128_le(entry.get(4..20).unwrap_or(&[]))));
            }
        }
        Some(ModBloom::ALL)
    }
    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        let n = self.len();
        (n, Some(n))
    }
}
impl ExactSizeIterator for StoredBlooms<'_> {}

/// Zero-alloc iterator over sparse `bloom_runs: [(read_idx: u16, bloom: u128)]` on a `BEP9` row.
#[derive(Clone)]
pub struct StoredBloomRuns<'b> {
    chunks: core::slice::ChunksExact<'b, u8>,
}

impl Iterator for StoredBloomRuns<'_> {
    type Item = (u16, ModBloom);
    fn next(&mut self) -> Option<Self::Item> {
        let b = self.chunks.next()?;
        Some((u16_le(b), ModBloom(u128_le(b.get(2..18).unwrap_or(&[])))))
    }
    fn size_hint(&self) -> (usize, Option<usize>) {
        self.chunks.size_hint()
    }
}
impl ExactSizeIterator for StoredBloomRuns<'_> {}

/// The list of names in a stored file plan or reverse reader list (self-contained `BEP9` mode).
#[derive(Clone)]
pub struct StoredNames<'b> {
    chunks: core::slice::ChunksExact<'b, u8>,
    dicts: PageDicts<'b>,
}

impl Iterator for StoredNames<'_> {
    type Item = Name;
    fn next(&mut self) -> Option<Name> {
        self.dicts.name(word(self.chunks.next()?))
    }
    fn size_hint(&self) -> (usize, Option<usize>) {
        self.chunks.size_hint()
    }
}
impl ExactSizeIterator for StoredNames<'_> {}

/// Zero-alloc iterator over a compact `BEP9` row's canonically sorted read [`CellId`]s,
/// decoding LEB128 delta-varint global `CellNo`s and resolving through `tasks`.
#[derive(Clone)]
pub struct StoredGenReads<'b, 't> {
    bytes: &'b [u8],
    remaining: usize,
    prev: u32,
    started: bool,
    delta_varint: bool,
    live_only: bool,
    stride: usize,
    dicts: Option<PageDicts<'b>>,
    tasks: &'t TaskTable<'t>,
}

impl StoredGenReads<'_, '_> {
    /// Point queries resolve only live defining tasks. A historical read of a
    /// tombstoned slot must not match a new slot with the same name.
    pub(crate) fn live_only(mut self) -> Self {
        self.live_only = true;
        self
    }

    /// Number of remaining raw read entries in this row.
    #[inline]
    pub fn len(&self) -> usize {
        self.remaining
    }

    /// Whether no raw read entries remain.
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.remaining == 0
    }
}

impl Iterator for StoredGenReads<'_, '_> {
    type Item = CellId;

    #[inline]
    fn next(&mut self) -> Option<CellId> {
        while self.remaining > 0 {
            if self.delta_varint {
                let d = bep7::decode_varint(&mut self.bytes)?;
                let cno = if !self.started {
                    self.started = true;
                    d
                } else {
                    self.prev.checked_add(1)?.checked_add(d)?
                };
                self.prev = cno;
                self.remaining -= 1;
                let id = if self.live_only {
                    self.tasks.cell_id_of(CellNo(cno))
                } else {
                    self.tasks.raw_cell_id_of(CellNo(cno))
                };
                if let Some(cid) = id {
                    return Some(cid);
                }
            } else {
                let dicts = self.dicts?;
                let head = self.bytes.get(..self.stride)?;
                self.bytes = self.bytes.get(self.stride..)?;
                self.remaining -= 1;
                return dicts.cell_id(word(head));
            }
        }
        None
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        (0, Some(self.remaining))
    }
}

#[derive(Clone)]
pub struct StoredReads<'b> {
    chunks: core::slice::ChunksExact<'b, u8>,
    dicts: Option<PageDicts<'b>>,
    gen_reads: bool,
}

impl Iterator for StoredReads<'_> {
    type Item = (CellId, ContentId);
    fn next(&mut self) -> Option<Self::Item> {
        let b = self.chunks.next()?;
        Some(match (self.dicts, self.gen_reads) {
            (Some(dicts), false) => (dicts.cell_id(word(b))?, dicts.get_id(word(b.get(IDX..)?))?),
            (Some(dicts), true) => (dicts.cell_id(word(b))?, blaze_drive::key::ABSENT),
            (None, false | true) => (cell_id(b)?, id(b.get(CELL_ID..)?)),
        })
    }
    fn size_hint(&self) -> (usize, Option<usize>) {
        self.chunks.size_hint()
    }
}
impl ExactSizeIterator for StoredReads<'_> {}

#[derive(Clone)]
pub struct StoredDefines<'b> {
    chunks: core::slice::ChunksExact<'b, u8>,
    dicts: Option<PageDicts<'b>>,
    compact_inline: bool,
}

impl Iterator for StoredDefines<'_> {
    type Item = (Cell, ContentId);
    #[inline]
    fn next(&mut self) -> Option<Self::Item> {
        let b = self.chunks.next()?;
        Some(match (self.dicts, self.compact_inline) {
            (Some(dicts), true) => (cell(b), dicts.get_id(word(b.get(CELL..)?))?),
            (Some(dicts), false) => (dicts.cell(word(b)), dicts.get_id(word(b.get(IDX..)?))?),
            (None, false | true) => (cell(b), id(b.get(CELL..).unwrap_or(&[]))),
        })
    }
    fn size_hint(&self) -> (usize, Option<usize>) {
        self.chunks.size_hint()
    }
}
impl ExactSizeIterator for StoredDefines<'_> {}

/// A row's checked fixed fields and its borrowed variable-width columns.
#[derive(Clone, Copy)]
pub struct StoredRow<'b> {
    pub facts: RowFacts,
    defines: &'b [u8],
    reads: &'b [u8],
    reads_count: usize,
    by_cell: &'b [u8],
    bloom_runs: &'b [u8],
    dicts: Option<PageDicts<'b>>,
    gen_reads: bool,
    global_delta: bool,
}

fn row_facts_v7(
    b: &[u8],
    dicts: PageDicts<'_>,
    tasks: Option<&TaskTable<'_>>,
    page: u32,
) -> Result<RowFacts, PagesError> {
    let mut r = Rd { bytes: b, at: IDX, page };
    let key = r.u32()?;
    let phase = r.phase()?;
    let file = check_name_or_task(r.u32()?, dicts, tasks, page)?;
    let ids = dicts.ids_count();
    let source = dicts.id(check_idx(r.u32()?, ids, page)?);
    let out = dicts.id(check_idx(r.u32()?, ids, page)?);
    let serial = Gen(r.u64()?);
    let findings = r.u32()?;
    let flags = r.u8()?;
    Ok(RowFacts {
        key: Key(dicts.id(check_idx(key, ids, page)?)),
        phase,
        file,
        source,
        out,
        serial,
        findings,
        inline: flags & INLINE != 0,
        failed: flags & FAILED != 0,
    })
}

/// O(log D) binary search for `wanted` in a `BEP9` row's `Cell`-sorted `defines` bytes.
fn search_defines_v7(defines: &[u8], dicts: PageDicts<'_>, global_delta: bool, wanted: Cell) -> Option<ContentId> {
    if global_delta {
        let count = defines.len() / DEFINE_V8_COMPACT;
        let (found, _) = crate::search(count, |at| {
            let off = at.saturating_mul(DEFINE_V8_COMPACT);
            cell(defines.get(off..).unwrap_or(&[])).cmp(&wanted)
        });
        return found.and_then(|at| {
            let off = at.saturating_mul(DEFINE_V8_COMPACT).saturating_add(CELL);
            dicts.get_id(word(defines.get(off..)?))
        });
    }
    let count = defines.len() / DEFINE_V7;
    let (found, _) = crate::search(count, |at| {
        let off = at.saturating_mul(DEFINE_V7);
        let b = defines.get(off..).unwrap_or(&[]);
        dicts.cell(word(b)).cmp(&wanted)
    });
    found.and_then(|at| {
        let off = at.saturating_mul(DEFINE_V7).saturating_add(IDX);
        dicts.get_id(word(defines.get(off..)?))
    })
}

/// Searches a compact generation-checked row's `reads` bytes for `wanted`, returning
/// `(read_position, comparisons)`.
fn search_reads_gen_v7(
    reads: &[u8],
    reads_count: usize,
    dicts: PageDicts<'_>,
    global_delta: bool,
    wanted: &CellId,
    tasks: Option<&TaskTable<'_>>,
) -> (Option<usize>, u32) {
    if global_delta {
        let Some(target) = tasks.and_then(|t| t.cell_no_of(wanted)).map(|cno| cno.0) else {
            return (None, 0);
        };
        let mut slice = reads;
        let mut prev = 0u32;
        let mut compared = 0u32;
        for i in 0..reads_count {
            let Some(d) = bep7::decode_varint(&mut slice) else {
                return (None, compared);
            };
            let cur = if i == 0 {
                d
            } else if let Some(next) = prev.checked_add(1).and_then(|v| v.checked_add(d)) {
                next
            } else {
                return (None, compared);
            };
            compared = compared.saturating_add(1);
            if cur >= target {
                return ((cur == target).then_some(i), compared);
            }
            prev = cur;
        }
        return (None, compared);
    }
    let Some(target) = dicts.find_cell_id(wanted) else {
        return (None, 0);
    };
    let count = reads.len() / READ_V7_GEN;
    crate::search(count, |at| {
        let off = at.saturating_mul(READ_V7_GEN);
        word(reads.get(off..).unwrap_or(&[])).cmp(&target)
    })
}

impl<'b> StoredRow<'b> {
    /// `BEP9` page row reader (handles both compact delta-varint and self-contained modes).
    fn from_checked_v7(
        b: &'b [u8],
        dicts: PageDicts<'b>,
        page_flags: u8,
        tasks: Option<&TaskTable<'_>>,
        page: u32,
    ) -> Result<Self, PagesError> {
        let facts = row_facts_v7(b, dicts, tasks, page)?;
        let global_delta = (page_flags & PAGE_FLAG_GLOBAL_CELLS_DELTA) != 0;
        let gen_reads = (page_flags & PAGE_FLAG_GEN_READS) != 0;
        let mut r = Rd { bytes: b, at: ROW_FIXED_V7 - 9, page };
        let flags = r.u8()?;
        if flags & !(INLINE | FAILED | INDEXED | HAS_BLOOMS) != 0 {
            return Err(r.tag(flags));
        }
        if (gen_reads || global_delta) && (flags & INDEXED) != 0 {
            return Err(r.tag(flags));
        }
        let definitions = usize::try_from(r.u32()?).unwrap_or(usize::MAX);
        let observations = usize::try_from(r.u32()?).unwrap_or(usize::MAX);
        if observations > crate::READS_CAP {
            return Err(PagesError::Reads {
                page,
                at: bep7::sat_u32(r.at),
                count: bep7::sat_u32(observations),
            });
        }
        if global_delta {
            let defines = list(&mut r, definitions, DEFINE_V8_COMPACT)?;
            let reads_byte_len = bep7::sat_usize(r.u32()?);
            let reads = r.take(reads_byte_len)?;
            // Each LEB128 varint occupies at least one byte.
            if reads.len() < observations {
                return Err(PagesError::Short {
                    page,
                    at: bep7::sat_u32(r.at),
                });
            }
            let bloom_runs = read_bloom_runs(&mut r, flags, observations)?;
            if r.at != b.len() {
                return Err(PagesError::Trailing {
                    page,
                    at: bep7::sat_u32(r.at),
                });
            }
            return Ok(Self {
                facts,
                defines,
                reads,
                reads_count: observations,
                by_cell: &[],
                bloom_runs,
                dicts: Some(dicts),
                gen_reads: true,
                global_delta: true,
            });
        }
        let defines = list(&mut r, definitions, DEFINE_V7)?;
        let read_stride = if gen_reads { READ_V7_GEN } else { READ_V7_FULL };
        let reads = list(&mut r, observations, read_stride)?;
        let by_cell = if !gen_reads && (flags & INDEXED) != 0 {
            list(&mut r, observations, IDX)?
        } else {
            &[]
        };
        let bloom_runs = read_bloom_runs(&mut r, flags, observations)?;
        if r.at != b.len() {
            return Err(PagesError::Trailing {
                page,
                at: bep7::sat_u32(r.at),
            });
        }
        Ok(Self {
            facts,
            defines,
            reads,
            reads_count: observations,
            by_cell,
            bloom_runs,
            dicts: Some(dicts),
            gen_reads,
            global_delta: false,
        })
    }

    /// Whether this row stores canonically sorted generation-checked reads.
    #[inline]
    pub fn is_gen_reads(&self) -> bool {
        self.gen_reads
    }

    /// Number of reads recorded on this row.
    #[inline]
    pub fn reads_len(&self) -> usize {
        self.reads_count
    }

    pub fn defines(&self) -> StoredDefines<'b> {
        let stride = match (self.dicts.is_some(), self.global_delta) {
            (true, true) => DEFINE_V8_COMPACT,
            (true, false) => DEFINE_V7,
            (false, false | true) => DEFINE,
        };
        StoredDefines {
            chunks: self.defines.chunks_exact(stride),
            dicts: self.dicts,
            compact_inline: self.global_delta,
        }
    }

    /// O(log D) binary search for `wanted` in this row's `Cell`-sorted `defines` table.
    pub fn define_of(&self, wanted: Cell) -> Option<ContentId> {
        if let Some(dicts) = self.dicts {
            search_defines_v7(self.defines, dicts, self.global_delta, wanted)
        } else {
            let count = self.defines.len() / DEFINE;
            let (found, _) = crate::search(count, |at| {
                let off = at.saturating_mul(DEFINE);
                cell(self.defines.get(off..).unwrap_or(&[])).cmp(&wanted)
            });
            found.map(|at| {
                let off = at.saturating_mul(DEFINE).saturating_add(CELL);
                id(self.defines.get(off..).unwrap_or(&[]))
            })
        }
    }

    pub fn reads(&self) -> StoredReads<'b> {
        if self.global_delta {
            return StoredReads { chunks: [].chunks_exact(READ_V7_GEN), dicts: self.dicts, gen_reads: true };
        }
        let stride = match (self.dicts.is_some(), self.gen_reads) {
            (true, true) => READ_V7_GEN,
            (true, false) => READ_V7_FULL,
            (false, false | true) => READ,
        };
        StoredReads {
            chunks: self.reads.chunks_exact(stride),
            dicts: self.dicts,
            gen_reads: self.gen_reads,
        }
    }

    /// Iterates every read `CellId` of a compact generation-checked row using `tasks`.
    pub fn gen_reads_with_tasks<'t>(&self, tasks: &'t TaskTable<'t>) -> StoredGenReads<'b, 't> {
        let stride = if self.gen_reads { READ_V7_GEN } else { READ_V7_FULL };
        StoredGenReads {
            bytes: self.reads,
            remaining: self.reads_count,
            prev: 0,
            started: false,
            delta_varint: self.global_delta,
            live_only: false,
            stride,
            dicts: self.dicts,
            tasks,
        }
    }

    /// Sparse `bloom_runs: [(read_idx: u16, bloom: ModBloom)]` attached to `ModNames`/`ModExports` reads.
    pub fn bloom_runs(&self) -> StoredBloomRuns<'b> {
        StoredBloomRuns { chunks: self.bloom_runs.chunks_exact(BLOOM_RUN_V7) }
    }

    /// Binary-searches `bloom_runs` for `read_idx`.
    pub fn bloom_at(&self, read_idx: u16) -> Option<ModBloom> {
        let count = self.bloom_runs.len() / BLOOM_RUN_V7;
        let (found, _) = crate::search(count, |i| {
            let off = i.saturating_mul(BLOOM_RUN_V7);
            u16_le(self.bloom_runs.get(off..).unwrap_or(&[])).cmp(&read_idx)
        });
        found.map(|i| {
            let off = i.saturating_mul(BLOOM_RUN_V7).saturating_add(2);
            ModBloom(u128_le(self.bloom_runs.get(off..).unwrap_or(&[])))
        })
    }

    /// Searches a compact generation-checked row's canonically sorted reads for `wanted`.
    /// Returns `(read_position, comparisons)`.
    pub fn read_of_gen(&self, wanted: &CellId, tasks: &TaskTable<'_>) -> (Option<usize>, u32) {
        if !self.gen_reads {
            return (None, 0);
        }
        let Some(dicts) = self.dicts else {
            return (None, 0);
        };
        search_reads_gen_v7(self.reads, self.reads_count, dicts, self.global_delta, wanted, Some(tasks))
    }

    fn position(&self, at: usize) -> usize {
        if self.by_cell.is_empty() {
            at
        } else {
            usize::try_from(word(self.by_cell.get(at.saturating_mul(4)..).unwrap_or(&[]))).unwrap_or(0)
        }
    }

    pub fn read_of(&self, wanted: &CellId) -> (Option<ContentId>, u32) {
        if let Some(dicts) = self.dicts {
            if self.gen_reads {
                return (None, 0);
            }
            let Some(target) = dicts.find_cell_id(wanted) else {
                return (None, 0);
            };
            let count = self.reads.len() / READ_V7_FULL;
            let (found, compared) = crate::search(count, |at| {
                let off = self.position(at).saturating_mul(READ_V7_FULL);
                word(self.reads.get(off..).unwrap_or(&[])).cmp(&target)
            });
            let digest = found.and_then(|at| {
                let off = self.position(at).saturating_mul(READ_V7_FULL).saturating_add(IDX);
                dicts.get_id(word(self.reads.get(off..)?))
            });
            return (digest, compared);
        }
        let (found, compared) = crate::search(self.reads.len() / READ, |at| {
            let off = self.position(at).saturating_mul(READ);
            cell_id(self.reads.get(off..).unwrap_or(&[])).as_ref().cmp(&Some(wanted))
        });
        (
            found.map(|at| {
                let off = self.position(at).saturating_mul(READ).saturating_add(CELL_ID);
                id(self.reads.get(off..).unwrap_or(&[]))
            }),
            compared,
        )
    }

    pub fn to_owned<'a>(&self, alloc: SharedAlloc<'a>) -> Row<'a> {
        self.to_owned_with_blooms(None, alloc, |_, _| {})
    }

    pub(super) fn try_to_owned<'a>(
        &self,
        tasks: Option<&TaskTable<'_>>,
        alloc: SharedAlloc<'a>,
        page: u32,
    ) -> Result<Row<'a>, PagesError> {
        // The checked columns bound every push, including the compact read
        // count. Acquire all three buffers before publishing any row.
        let by_cell = SVec::try_with_capacity_in(self.reads_count, alloc)
            .map_err(|why| PagesError::allocation(page, "row index", why))?;
        let reads = SVec::try_with_capacity_in(self.reads_count, alloc)
            .map_err(|why| PagesError::allocation(page, "row reads", why))?;
        let defines = SVec::try_with_capacity_in(self.defines().len(), alloc)
            .map_err(|why| PagesError::allocation(page, "row definitions", why))?;
        Ok(self.fill_row(tasks, by_cell, reads, defines, |_, _| {}))
    }

    /// Materializes a compact generation-checked row into an owned [`Row`] using `tasks` (filling
    /// each read's digest with `ABSENT` since compact rows stand by generation), restoring
    /// canonical `CellId` sort order after BEP9 `CellNo` delta-varint decoding.
    pub fn to_owned_with_tasks<'a>(&self, tasks: &TaskTable<'_>, alloc: SharedAlloc<'a>) -> Row<'a> {
        self.to_owned_with_blooms(Some(tasks), alloc, |_, _| {})
    }

    /// Materializes this row (compact or self-contained) into an owned [`Row`], reporting every
    /// attached `bloom_runs` entry `(cid, bloom)` in wire order before any `CellId` re-sorting.
    pub fn to_owned_with_blooms<'a>(
        &self,
        tasks: Option<&TaskTable<'_>>,
        alloc: SharedAlloc<'a>,
        on_bloom: impl FnMut(CellId, ModBloom),
    ) -> Row<'a> {
        let count = if tasks.is_some() && self.global_delta { self.reads_count } else { self.reads().len() };
        self.fill_row(
            tasks,
            SVec::with_capacity_in(wire_reserve::<u32>(count), alloc),
            SVec::with_capacity_in(wire_reserve::<(CellId, ContentId)>(count), alloc),
            SVec::with_capacity_in(wire_reserve::<(Cell, ContentId)>(self.defines().len()), alloc),
            on_bloom,
        )
    }

    fn fill_row<'a>(
        &self,
        tasks: Option<&TaskTable<'_>>,
        mut by_cell: SVec<'a, u32>,
        mut reads_vec: SVec<'a, (CellId, ContentId)>,
        mut defines_vec: SVec<'a, (Cell, ContentId)>,
        mut on_bloom: impl FnMut(CellId, ModBloom),
    ) -> Row<'a> {
        let f = self.facts;
        if let Some(table) = tasks.filter(|_| self.global_delta) {
            for (at, cid) in (0u32..).zip(self.gen_reads_with_tasks(table)) {
                by_cell.push(at);
                reads_vec.push((cid, blaze_drive::key::ABSENT));
            }
        } else {
            for (at, read) in self.reads().enumerate() {
                by_cell.push(u32::try_from(self.position(at)).unwrap_or(u32::MAX));
                reads_vec.push(read);
            }
        }
        // `bloom_runs` indices refer to wire-order reads (sorted by `CellNo` in BEP9 delta mode),
        // so map them to `CellId` before restoring canonical `CellId` order.
        for (read_idx, bloom) in self.bloom_runs() {
            if let Some(&(cid, _)) = reads_vec.get(usize::from(read_idx)) {
                on_bloom(cid, bloom);
            }
        }
        // Compact CellNo order can differ from CellId order across commits.
        // The sorted reads are their own index.
        if self.global_delta {
            reads_vec.sort_unstable_by_key(|&(cid, _)| cid);
        }
        for def in self.defines() {
            defines_vec.push(def);
        }
        Row {
            key: f.key,
            phase: f.phase,
            file: f.file,
            source: f.source,
            out: f.out,
            serial: f.serial,
            findings: f.findings,
            failed: f.failed,
            inline: f.inline,
            by_cell,
            reads: reads_vec,
            defines: defines_vec,
        }
    }
}

fn list<'b>(r: &mut Rd<'b>, n: usize, width: usize) -> Result<&'b [u8], PagesError> {
    let len = n.checked_mul(width).ok_or(PagesError::Short {
        page: r.page,
        at: u32::try_from(r.at).unwrap_or(u32::MAX),
    })?;
    r.take(len)
}

fn read_bloom_runs<'b>(r: &mut Rd<'b>, flags: u8, observations: usize) -> Result<&'b [u8], PagesError> {
    if flags & HAS_BLOOMS == 0 {
        return Ok(&[]);
    }
    let count = r.u16()?;
    if count == 0 || usize::from(count) > observations {
        return Err(PagesError::Count { page: r.page, count: u32::from(count) });
    }
    list(r, usize::from(count), BLOOM_RUN_V7)
}

/// Check flat `BEH1` row fields on admission (`headers.rs`).
pub(super) fn read_row<'b>(r: &mut Rd<'b>) -> Result<StoredRow<'b>, PagesError> {
    let key = Key(r.id()?);
    let phase = r.phase()?;
    let file = r.name()?;
    let source = r.id()?;
    let out = r.id()?;
    let serial = Gen(r.u64()?);
    let findings = r.u32()?;
    let flags = r.u8()?;
    if flags & !(INLINE | FAILED | INDEXED) != 0 {
        return Err(r.tag(flags));
    }
    let definitions = usize::try_from(r.u32()?).unwrap_or(usize::MAX);
    let observations = usize::try_from(r.u32()?).unwrap_or(usize::MAX);
    if observations > crate::READS_CAP {
        return Err(PagesError::Reads {
            page: r.page,
            at: u32::try_from(r.at).unwrap_or(u32::MAX),
            count: u32::try_from(observations).unwrap_or(u32::MAX),
        });
    }
    let defines = list(r, definitions, DEFINE)?;
    let reads = list(r, observations, READ)?;
    let by_cell = list(r, if flags & INDEXED == 0 { 0 } else { observations }, 4)?;
    Ok(StoredRow {
        facts: RowFacts {
            key,
            phase,
            file,
            source,
            out,
            serial,
            findings,
            failed: flags & FAILED != 0,
            inline: flags & INLINE != 0,
        },
        defines,
        reads,
        reads_count: observations,
        by_cell,
        bloom_runs: &[],
        dicts: None,
        gen_reads: false,
        global_delta: false,
    })
}

/// Check flat `BEH1` row ordering (`headers.rs`).
pub(super) fn check_row(row: &StoredRow<'_>, page: u32, start: usize) -> Result<(), PagesError> {
    let start_u32 = u32::try_from(start).unwrap_or(u32::MAX);
    let unsorted = || PagesError::Unsorted {
        page,
        section: SECTION_NAMES.get(ROWS).copied().unwrap_or("rows"),
        at: start_u32,
    };
    let mut previous = None;
    for field in row.defines.chunks_exact(DEFINE) {
        let cell_slice = field.get(..CELL).unwrap_or(&[]);
        if previous.map_or(false, |last: &[u8]| last >= cell_slice) {
            return Err(unsorted());
        }
        previous = Some(cell_slice);
    }
    previous = None;
    let count = row.reads.len() / READ;
    for at in 0..count {
        let position = row.position(at);
        if position >= count {
            return Err(unsorted());
        }
        let off = position.checked_mul(READ).ok_or_else(unsorted)?;
        let field = row.reads.get(off..).and_then(|b| b.get(..CELL_ID)).ok_or_else(unsorted)?;
        let kind_byte = field.first().copied().unwrap_or(0);
        if Kind::from_wire_byte(kind_byte).is_none() {
            return Err(PagesError::Tag { page, at: start_u32, byte: kind_byte });
        }
        if previous.map_or(false, |last| last >= field) {
            return Err(unsorted());
        }
        previous = Some(field);
    }
    Ok(())
}

fn check_idx(idx: u32, limit: usize, page: u32) -> Result<u32, PagesError> {
    let idx_usize = usize::try_from(idx).unwrap_or(usize::MAX);
    if idx_usize >= limit {
        return Err(PagesError::Count { page, count: idx });
    }
    Ok(idx)
}

fn check_name_or_task(
    raw: u32,
    dicts: PageDicts<'_>,
    tasks: Option<&TaskTable<'_>>,
    page: u32,
) -> Result<Name, PagesError> {
    match tasks {
        Some(t) => t.raw_name_of(TaskId(raw)).ok_or(PagesError::Count { page, count: raw }),
        None => {
            check_idx(raw, dicts.names_count(), page)?;
            // A head-only open has not validated the dictionary's kind bytes.
            let at = bep7::sat_usize(raw).checked_mul(NAME).ok_or(PagesError::Count { page, count: raw })?;
            Rd { bytes: dicts.names, at, page }.name()
        }
    }
}

fn check_cell_ref(
    raw: u32,
    dicts: PageDicts<'_>,
    global_delta: bool,
    tasks: Option<&TaskTable<'_>>,
    page: u32,
) -> Result<CellId, PagesError> {
    if global_delta {
        let t = tasks.ok_or(PagesError::Magic { page })?;
        t.raw_cell_id_of(CellNo(raw)).ok_or(PagesError::Count { page, count: raw })
    } else {
        check_idx(raw, dicts.cells_count(), page)?;
        let (owner, cell) = dicts.cell_of_idx(raw);
        Ok(CellId { of: check_name_or_task(owner, dicts, None, page)?, cell })
    }
}

/// Establish the ordering required for binary search once per page,
/// independently of the observations a point digest lookup does not need.
fn check_definitions(
    r: &mut Rd<'_>,
    dicts: PageDicts<'_>,
    row_name_or_id: u32,
    global_delta: bool,
    definitions: usize,
) -> Result<(), PagesError> {
    let page = r.page;
    let at = bep7::sat_u32(r.at);
    let unsorted = || PagesError::Unsorted { page, section: "rows", at };
    let n_ids = dicts.ids_count();
    if global_delta {
        let defines = list(r, definitions, DEFINE_V8_COMPACT)?;
        let mut prev_cell: Option<&[u8]> = None;
        for chunk in defines.chunks_exact(DEFINE_V8_COMPACT) {
            let cell_slice = chunk.get(..CELL).unwrap_or(&[]);
            let _dig_idx = check_idx(word(chunk.get(CELL..).unwrap_or(&[])), n_ids, page)?;
            if prev_cell.map_or(false, |last| last >= cell_slice) {
                return Err(unsorted());
            }
            prev_cell = Some(cell_slice);
        }
        return Ok(());
    }
    let n_cells = dicts.cells_count();
    let defines = list(r, definitions, DEFINE_V7)?;
    let mut prev_def: Option<(u32, Cell)> = None;
    for chunk in defines.chunks_exact(DEFINE_V7) {
        let cell_idx = check_idx(word(chunk), n_cells, page)?;
        let _dig_idx = check_idx(word(chunk.get(IDX..).unwrap_or(&[])), n_ids, page)?;
        let (definer_idx, cell) = dicts.cell_of_idx(cell_idx);
        if definer_idx != row_name_or_id {
            return Err(PagesError::Magic { page });
        }
        if prev_def.map_or(false, |(idx, selector)| idx >= cell_idx || selector >= cell) {
            return Err(unsorted());
        }
        prev_def = Some((cell_idx, cell));
    }
    Ok(())
}

fn read_row_v7<'b>(
    r: &mut Rd<'b>,
    row_name_or_id: u32,
    dicts: PageDicts<'b>,
    page_flags: u8,
    tasks: Option<&TaskTable<'_>>,
    start: usize,
) -> Result<(), PagesError> {
    let page = r.page;
    let start_u32 = u32::try_from(start).unwrap_or(u32::MAX);
    let global_delta = (page_flags & PAGE_FLAG_GLOBAL_CELLS_DELTA) != 0;
    let gen_reads = (page_flags & PAGE_FLAG_GEN_READS) != 0;
    let n_ids = dicts.ids_count();
    let _key_idx = check_idx(r.u32()?, n_ids, page)?;
    let _phase = r.phase()?;
    let file_raw = r.u32()?;
    let _ = check_name_or_task(file_raw, dicts, tasks, page)?;
    let _source_idx = check_idx(r.u32()?, n_ids, page)?;
    let _out_idx = check_idx(r.u32()?, n_ids, page)?;
    let _serial = r.u64()?;
    let _findings = r.u32()?;
    let flags = r.u8()?;
    if flags & !(INLINE | FAILED | INDEXED | HAS_BLOOMS) != 0 {
        return Err(r.tag(flags));
    }
    if (gen_reads || global_delta) && (flags & INDEXED) != 0 {
        return Err(r.tag(flags));
    }
    let definitions = usize::try_from(r.u32()?).unwrap_or(usize::MAX);
    let observations = usize::try_from(r.u32()?).unwrap_or(usize::MAX);
    if observations > crate::READS_CAP {
        return Err(PagesError::Reads {
            page,
            at: u32::try_from(r.at).unwrap_or(u32::MAX),
            count: u32::try_from(observations).unwrap_or(u32::MAX),
        });
    }
    let unsorted = || PagesError::Unsorted {
        page,
        section: SECTION_NAMES.get(ROWS).copied().unwrap_or("rows"),
        at: start_u32,
    };

    check_definitions(r, dicts, row_name_or_id, global_delta, definitions)?;
    if global_delta {
        let reads_byte_len = bep7::sat_usize(r.u32()?);
        let reads_start_at = r.at;
        let mut vbytes = r.take(reads_byte_len)?;
        let mut prev_cno: Option<u32> = None;
        for _ in 0..observations {
            let delta = bep7::decode_varint(&mut vbytes).ok_or(PagesError::Short {
                page,
                at: bep7::sat_u32(r.at),
            })?;
            let cno = match prev_cno {
                None => delta,
                Some(p) => p
                    .checked_add(1)
                    .and_then(|v| v.checked_add(delta))
                    .ok_or_else(unsorted)?,
            };
            let _ = check_cell_ref(cno, dicts, true, tasks, page)?;
            prev_cno = Some(cno);
        }
        if !vbytes.is_empty() {
            return Err(PagesError::Trailing {
                page,
                at: bep7::sat_u32(reads_start_at.saturating_add(reads_byte_len.saturating_sub(vbytes.len()))),
            });
        }
        let bloom_runs = read_bloom_runs(r, flags, observations)?;
        let mut prev_bloom: Option<u16> = None;
        for chunk in bloom_runs.chunks_exact(BLOOM_RUN_V7) {
            let read_idx = u16_le(chunk);
            if usize::from(read_idx) >= observations || prev_bloom.map_or(false, |last| last >= read_idx) {
                return Err(unsorted());
            }
            prev_bloom = Some(read_idx);
        }
        return Ok(());
    }

    let read_stride = if gen_reads { READ_V7_GEN } else { READ_V7_FULL };
    let reads = list(r, observations, read_stride)?;
    let by_cell = list(r, if !gen_reads && (flags & INDEXED) != 0 { observations } else { 0 }, IDX)?;
    let bloom_runs = read_bloom_runs(r, flags, observations)?;

    let mut prev_read: Option<(u32, CellId)> = None;
    for at in 0..observations {
        let pos = if by_cell.is_empty() {
            at
        } else {
            usize::try_from(word(by_cell.get(at.saturating_mul(IDX)..).unwrap_or(&[]))).unwrap_or(usize::MAX)
        };
        if pos >= observations {
            return Err(unsorted());
        }
        let off = pos.checked_mul(read_stride).ok_or_else(unsorted)?;
        let chunk = reads.get(off..).and_then(|b| b.get(..read_stride)).ok_or_else(unsorted)?;
        let cell_idx = word(chunk);
        let cid = check_cell_ref(cell_idx, dicts, false, None, page)?;
        if !gen_reads {
            let _dig_idx = check_idx(word(chunk.get(IDX..).unwrap_or(&[])), n_ids, page)?;
        }
        if prev_read.map_or(false, |(idx, id)| idx >= cell_idx || id >= cid) {
            return Err(unsorted());
        }
        prev_read = Some((cell_idx, cid));
    }

    let mut prev_bloom: Option<u16> = None;
    for chunk in bloom_runs.chunks_exact(BLOOM_RUN_V7) {
        let read_idx = u16_le(chunk);
        if usize::from(read_idx) >= observations || prev_bloom.map_or(false, |last| last >= read_idx) {
            return Err(unsorted());
        }
        prev_bloom = Some(read_idx);
    }
    Ok(())
}

fn read_cause_v7(
    r: &mut Rd<'_>,
    dicts: PageDicts<'_>,
    global_delta: bool,
    tasks: Option<&TaskTable<'_>>,
) -> Result<(Gen, Cause), PagesError> {
    let serial = Gen(r.u64()?);
    let tag = r.u8()?;
    let bad_tag = r.tag(tag);
    let cause = match tag {
        0 => Cause::New,
        1 => Cause::KeyMoved,
        2 => {
            let cell_raw = r.u32()?;
            let was_idx = check_idx(r.u32()?, dicts.ids_count(), r.page)?;
            let now_idx = check_idx(r.u32()?, dicts.ids_count(), r.page)?;
            let read = check_cell_ref(cell_raw, dicts, global_delta, tasks, r.page)?;
            Cause::ReadMoved {
                read,
                was: dicts.id(was_idx),
                now: dicts.id(now_idx),
            }
        }
        3 => Cause::Owed,
        4 => Cause::Inline,
        _ => return Err(bad_tag),
    };
    Ok((serial, cause))
}

pub(super) fn key_width(section: usize) -> usize {
    if matches!(section, CELLS | OWED_CELLS | READERS) { CELL_ID } else { NAME }
}

/// A `BEP9` page whose bytes are its key's ([`Sealed`]) and whose head delimits its dictionaries
/// and entries: the pages' one reader. Borrows the record directly, allocates nothing.
pub struct VerifiedPage<'b> {
    pub(super) key: Key,
    pub(super) page: u32,
    bytes: &'b [u8],
    page_flags: u8,
    /// The first entry of each section, and past the last: section `s` is entries
    /// `first[s]..first[s + 1]` of the start table.
    first: [usize; SECTIONS + 1],
    dicts: PageDicts<'b>,
}

impl<'b> VerifiedPage<'b> {
    /// The page's length in bytes.
    pub fn len(&self) -> usize {
        self.bytes.len()
    }

    /// Raw `BEP9` page flags byte.
    #[inline]
    pub fn page_flags(&self) -> u8 {
        self.page_flags
    }

    /// Whether this page uses global `TaskTable` `TaskId(u32)` encoding (zero `names_dict`).
    #[inline]
    pub fn is_compact(&self) -> bool {
        (self.page_flags & PAGE_FLAG_TASK_TABLE) != 0
    }

    /// Whether this page uses global `CellNo(u32)` + LEB128 delta-varint encoding (zero `cells_dict`).
    #[inline]
    pub fn is_global_delta(&self) -> bool {
        (self.page_flags & PAGE_FLAG_GLOBAL_CELLS_DELTA) != 0
    }

    /// Whether this page stores generation-checked reads (`PAGE_FLAG_GEN_READS` or
    /// `PAGE_FLAG_GLOBAL_CELLS_DELTA`, matching [`StoredRow::from_checked_v7`]).
    #[inline]
    pub fn is_gen_reads(&self) -> bool {
        (self.page_flags & (PAGE_FLAG_GEN_READS | PAGE_FLAG_GLOBAL_CELLS_DELTA)) != 0
    }

    /// Number of entries in this page's per-page `names_dict` (`0` for compact pages).
    #[inline]
    pub fn names_dict_len(&self) -> usize {
        self.dicts.names_count()
    }

    /// Number of entries in this page's per-page `cells_dict` (`0` for compact `BEP9` pages).
    #[inline]
    pub fn cells_dict_len(&self) -> usize {
        self.dicts.cells_count()
    }

    pub(super) fn dicts(&self) -> PageDicts<'b> {
        self.dicts
    }

    /// Where entry `j` starts (the start table's word `j`; word `n` is the page's length).
    fn start(&self, j: usize) -> usize {
        let off = HEAD_V7.saturating_add(j.saturating_mul(IDX));
        usize::try_from(word(self.bytes.get(off..off.saturating_add(IDX)).unwrap_or(&[]))).unwrap_or(0)
    }

    fn try_start(&self, j: usize) -> Result<usize, PagesError> {
        let off = j
            .checked_mul(IDX)
            .and_then(|n| HEAD_V7.checked_add(n))
            .ok_or(PagesError::Short { page: self.page, at: bep7::sat_u32(self.bytes.len()) })?;
        let raw = Rd { bytes: self.bytes, at: off, page: self.page }.u32()?;
        PagesError::wire_index(self.page, raw)
    }

    fn entry(&self, j: usize) -> &'b [u8] {
        let from = self.start(j);
        let to = self.start(j.saturating_add(1));
        self.bytes.get(from..to).unwrap_or(&[])
    }

    fn try_entry(&self, j: usize) -> Result<&'b [u8], PagesError> {
        let body = self.try_start(0)?;
        let from = self.try_start(j)?;
        let next = j.checked_add(1).ok_or(PagesError::Starts { page: self.page, entry: bep7::sat_u32(j) })?;
        let to = self.try_start(next)?;
        if from < body || from > to || to > self.bytes.len() {
            return Err(PagesError::Starts { page: self.page, entry: bep7::sat_u32(j) });
        }
        self.bytes
            .get(from..to)
            .ok_or(PagesError::Short { page: self.page, at: bep7::sat_u32(self.bytes.len()) })
    }

    pub(super) fn entry_key(&self, section: usize, entry: &[u8]) -> Option<CellId> {
        let idx = word(entry);
        if key_width(section) == CELL_ID {
            self.dicts.cell_id(idx)
        } else {
            Some(CellId { of: self.dicts.name(idx)?, cell: Cell([0; CELL]) })
        }
    }

    fn restore_cell(&self, kept: &mut Kept<'_>, id: CellId, value: (ContentId, Gen)) -> Result<(), PagesError> {
        if kept.answer.cells.contains_key(&id) {
            return Err(PagesError::Total { page: self.page, field: "duplicate cell" });
        }
        let _old = kept.answer.cells.try_insert(id, value)
            .map_err(|why| PagesError::allocation(self.page, "restored cell", why))?;
        Ok(())
    }

    pub(super) fn restore<'r>(
        &self,
        kept: &mut Kept<'r>,
        reader_pairs: &mut CapVec<(CellId, Name)>,
        alloc: SharedAlloc<'r>,
    ) -> Result<(), PagesError> {
        let page = self.page;
        let name_at = |idx| self.dicts.name(idx).ok_or(PagesError::Count { page, count: idx });
        let cell_at = |idx| self.dicts.cell_id(idx).ok_or(PagesError::Count { page, count: idx });
        for b in self.entries(ROWS) {
            let n = name_at(word(b))?;
            // Only READERS is authoritative. Filter-only edits can leave
            // a narrow row hint behind after the filter was cleared.
            let owned = self.materialize_row(b, None, alloc)?;
            if owned.findings > 0 || owned.failed {
                let _ = kept.answer.with_findings.try_insert(n)
                    .map_err(|refused| PagesError::allocation(page, "restored finding", refused.why))?;
            }
            let _ = kept.answer.rows.try_insert(n, owned)
                .map_err(|refused| PagesError::allocation(page, "restored row", refused.why))?;
        }
        for b in self.entries(CELLS) {
            let cid = cell_at(word(b))?;
            let value = self.cell_value(b).ok_or(PagesError::Total { page, field: "cell value" })?;
            self.restore_cell(kept, cid, value)?;
        }
        for b in self.entries(OWED_CELLS) {
            let cid = cell_at(word(b))?;
            let moved = Gen(Rd { bytes: b, at: IDX, page }.u64()?);
            let _ = kept.answer.owed_cells.try_insert(cid, moved)
                .map_err(|refused| PagesError::allocation(page, "restored owed cell", refused.why))?;
        }
        for b in self.entries(OWED_TASKS) {
            let n = name_at(word(b))?;
            if let Some(plan) = self.decode_plan(b, n, None)? {
                let _ = kept.answer.owed_tasks.try_insert(n, plan)
                    .map_err(|refused| PagesError::allocation(page, "restored owed task", refused.why))?;
            }
        }
        for b in self.entries(FILES) {
            let f = name_at(word(b))?;
            let members = b.get(8..).unwrap_or(&[]);
            let mut names = SVec::new_in(alloc);
            for member in members.chunks_exact(FILE_MEMBER_V7) {
                names.try_push(name_at(word(member))?)
                    .map_err(|refused| PagesError::allocation(page, "restored file member", refused.why))?;
            }
            let _ = kept.answer.by_file.try_insert(f, names)
                .map_err(|refused| PagesError::allocation(page, "restored file", refused.why))?;
        }
        for b in self.entries(CAUSES) {
            let n = name_at(word(b))?;
            let c = read_cause_v7(&mut Rd { bytes: b, at: IDX, page }, self.dicts, false, None)?;
            let _ = kept.causes.try_insert(n, c)
                .map_err(|refused| PagesError::allocation(page, "restored cause", refused.why))?;
        }
        for b in self.entries(RECORDS) {
            let idx = Rd { bytes: b, at: IDX, page }.u32()?;
            let digest = self.dicts.get_id(idx).ok_or(PagesError::Count { page, count: idx })?;
            let _ = kept.records.try_insert(name_at(word(b))?, Key(digest))
                .map_err(|refused| PagesError::allocation(page, "restored record", refused.why))?;
        }
        self.restore_readers(kept, reader_pairs, None, alloc)
    }

    /// Restores a compact `BEP9` page into `kept` and `reader_pairs` using `tasks`.
    pub(super) fn restore_compact<'r>(
        &self,
        tasks: &TaskTable<'_>,
        kept: &mut Kept<'r>,
        reader_pairs: &mut CapVec<(CellId, Name)>,
        alloc: SharedAlloc<'r>,
    ) -> Result<(), PagesError> {
        let page = self.page;
        let global_delta = self.is_global_delta();
        for b in self.entries(ROWS) {
            let Some(n) = tasks.name_of(TaskId(word(b))) else { continue };
            // Restore current filters from READERS as in the self-contained form.
            let owned = self.materialize_row(b, Some(tasks), alloc)?;
            if owned.findings > 0 || owned.failed {
                let _ = kept.answer.with_findings.try_insert(n)
                    .map_err(|refused| PagesError::allocation(page, "restored finding", refused.why))?;
            }
            let _ = kept.answer.rows.try_insert(n, owned)
                .map_err(|refused| PagesError::allocation(page, "restored row", refused.why))?;
        }
        for b in self.entries(CELLS) {
            // Untouched pages may retain a retired slot. Restoring its raw name
            // would attach its digest and generation to a re-interned task.
            let Some(cid) = tasks.cell_id_of(CellNo(word(b))) else { continue };
            let value = self.cell_value(b).ok_or(PagesError::Total { page, field: "cell value" })?;
            self.restore_cell(kept, cid, value)?;
        }
        for b in self.entries(OWED_CELLS) {
            let Some(cid) = tasks.cell_id_of(CellNo(word(b))) else { continue };
            let moved = Gen(Rd { bytes: b, at: IDX, page }.u64()?);
            let _ = kept.answer.owed_cells.try_insert(cid, moved)
                .map_err(|refused| PagesError::allocation(page, "restored owed cell", refused.why))?;
        }
        for b in self.entries(OWED_TASKS) {
            let Some(n) = tasks.name_of(TaskId(word(b))) else { continue };
            if let Some(plan) = self.decode_plan(b, n, Some(tasks))? {
                let _ = kept.answer.owed_tasks.try_insert(n, plan)
                    .map_err(|refused| PagesError::allocation(page, "restored owed task", refused.why))?;
            }
        }
        for b in self.entries(FILES) {
            let Some(f) = tasks.name_of(TaskId(word(b))) else { continue };
            let members = b.get(8..).unwrap_or(&[]);
            let mut names = SVec::new_in(alloc);
            for m in members.chunks_exact(FILE_MEMBER_V7) {
                if let Some(mn) = tasks.name_of(TaskId(word(m))) {
                    names.try_push(mn)
                        .map_err(|refused| PagesError::allocation(page, "restored file member", refused.why))?;
                }
            }
            names.sort_unstable();
            let _ = kept.answer.by_file.try_insert(f, names)
                .map_err(|refused| PagesError::allocation(page, "restored file", refused.why))?;
        }
        for b in self.entries(CAUSES) {
            let Some(n) = tasks.name_of(TaskId(word(b))) else { continue };
            let c = read_cause_v7(&mut Rd { bytes: b, at: IDX, page }, self.dicts, global_delta, Some(tasks))?;
            let _ = kept.causes.try_insert(n, c)
                .map_err(|refused| PagesError::allocation(page, "restored cause", refused.why))?;
        }
        for b in self.entries(RECORDS) {
            if let Some(n) = tasks.name_of(TaskId(word(b))) {
                let idx = Rd { bytes: b, at: IDX, page }.u32()?;
                let digest = self.dicts.get_id(idx).ok_or(PagesError::Count { page, count: idx })?;
                let _ = kept.records.try_insert(n, Key(digest))
                    .map_err(|refused| PagesError::allocation(page, "restored record", refused.why))?;
            }
        }
        self.restore_readers(kept, reader_pairs, Some(tasks), alloc)
    }

    fn restore_readers<'r>(
        &self,
        kept: &mut Kept<'r>,
        pairs: &mut CapVec<(CellId, Name)>,
        tasks: Option<&TaskTable<'_>>,
        alloc: SharedAlloc<'r>,
    ) -> Result<(), PagesError> {
        let page = self.page;
        let before = pairs.len();
        let result = self.entries(READERS).try_for_each(|entry| {
            let raw = word(entry);
            let id = match tasks {
                Some(table) => {
                    let Some(id) = table.cell_id_of(CellNo(raw)) else { return Ok(()) };
                    id
                }
                None => self.dicts.cell_id(raw).ok_or(PagesError::Count { page, count: raw })?,
            };
            let (ids, mut blooms) = Self::split_readers_entry(entry, self.is_global_delta());
            for raw in ids {
                // Retired slots still occupy a position in the Bloom column.
                let bloom = blooms.as_mut().and_then(|column| column.next()).filter(|b| *b != ModBloom::ALL);
                let reader = match tasks {
                    Some(table) => table.name_of(TaskId(raw)),
                    None => Some(self.dicts.name(raw).ok_or(PagesError::Count { page, count: raw })?),
                };
                if let Some(name) = reader {
                    let pair = (id, name);
                    with alloc = alloc.local() { pairs.try_push(pair) }
                        .map_err(|refused| PagesError::allocation(page, "reader pair", refused.why))?;
                    if let Some(filter) = bloom {
                        let _old = kept.answer.reader_blooms.try_insert(pair, filter)
                            .map_err(|refused| PagesError::allocation(page, "reader bloom", refused.why))?;
                    }
                }
            }
            Ok(())
        });
        if result.is_err() {
            // Whole-page validation places each cell on exactly one reader page.
            for pair in pairs.iter().skip(before) {
                let _old = kept.answer.reader_blooms.remove(pair);
            }
            pairs.truncate(before);
        }
        result
    }

    /// Validate searchable dictionaries, entry boundaries and columns used
    /// by infallible iterators. Resolve compact references with the task table
    /// and decode individual rows, owed plans and causes at lookup.
    pub fn open(sealed: Sealed<'b>, page: u32, bits: u8) -> Result<Self, PagesError> {
        let view = Self::open_head(sealed, page, bits)?;
        view.validate_entries(bits, None, false)?;
        Ok(view)
    }

    fn open_head(sealed: Sealed<'b>, page: u32, bits: u8) -> Result<Self, PagesError> {
        let bytes = sealed.bytes();
        let mut r = Rd { bytes, at: 0, page };
        if r.take(4)? != PAGE_MAGIC || r.u8()? != bits || r.u32()? != page {
            return Err(PagesError::Magic { page });
        }
        let page_flags = r.u8()?;
        if page_flags != 0 && page_flags != bep7::PAGE_FLAG_COMPACT {
            return Err(r.tag(page_flags));
        }
        if bits == 0 || bits > MOST_BITS || page >= (1u32 << bits) {
            return Err(PagesError::Count { page, count: u32::from(bits) });
        }
        let names_count = usize::try_from(r.u32()?).unwrap_or(usize::MAX);
        let cells_count = usize::try_from(r.u32()?).unwrap_or(usize::MAX);
        let ids_count = usize::try_from(r.u32()?).unwrap_or(usize::MAX);
        if (page_flags & PAGE_FLAG_TASK_TABLE) != 0 && names_count != 0 {
            return Err(PagesError::Count {
                page,
                count: u32::try_from(names_count).unwrap_or(u32::MAX),
            });
        }
        if (page_flags & PAGE_FLAG_GLOBAL_CELLS_DELTA) != 0 && cells_count != 0 {
            return Err(PagesError::Count {
                page,
                count: u32::try_from(cells_count).unwrap_or(u32::MAX),
            });
        }
        let mut first = [0usize; SECTIONS + 1];
        let mut entries = 0usize;
        for slot in first.iter_mut().skip(1) {
            let count = usize::try_from(r.u32()?).unwrap_or(usize::MAX);
            entries = entries.checked_add(count).ok_or(PagesError::Short {
                page,
                at: u32::try_from(r.at).unwrap_or(u32::MAX),
            })?;
            *slot = entries;
        }
        let body_at = bep7::body_start_v7(entries, names_count, cells_count, ids_count)
            .ok_or(PagesError::Short { page, at: u32::try_from(r.at).unwrap_or(u32::MAX) })?;
        if body_at > bytes.len() {
            return Err(PagesError::Short {
                page,
                at: u32::try_from(bytes.len()).unwrap_or(u32::MAX),
            });
        }
        let starts = entries.checked_add(1).ok_or(PagesError::Short { page, at: bep7::sat_u32(r.at) })?;
        list(&mut r, starts, IDX)?;
        let dicts = PageDicts {
            names: list(&mut r, names_count, NAME)?,
            cells: list(&mut r, cells_count, DICT_CELL)?,
            ids: list(&mut r, ids_count, ID)?,
        };
        let view = Self { key: sealed.key(), page, bytes, page_flags, first, dicts };
        if view.start(0) != body_at {
            return Err(PagesError::Starts { page, entry: 0 });
        }
        if view.start(entries) != bytes.len() {
            return Err(PagesError::Starts {
                page,
                entry: u32::try_from(entries).unwrap_or(u32::MAX),
            });
        }
        Ok(view)
    }

    /// [`VerifiedPage::open`], then every dictionary entry and every section entry walked and
    /// verified (ordering, kind bytes, dictionary bounds, page placement, start table alignment).
    pub fn open_whole(sealed: Sealed<'b>, page: u32, bits: u8) -> Result<Self, PagesError> {
        Self::open_whole_inner(sealed, page, bits, None)
    }

    /// [`VerifiedPage::open_whole`] for a compact `TaskTable`-backed `BEP9` page: validates every
    /// `TaskId` and `CellNo` against `tasks`, page placement, delta-varint ordering, sparse/dense
    /// blooms, and 16-byte `CELLS` prefixes.
    pub fn open_whole_compact(
        sealed: Sealed<'b>,
        page: u32,
        bits: u8,
        tasks: &TaskTable<'_>,
    ) -> Result<Self, PagesError> {
        Self::open_whole_inner(sealed, page, bits, Some(tasks))
    }

    fn open_whole_inner(
        sealed: Sealed<'b>,
        page: u32,
        bits: u8,
        tasks: Option<&TaskTable<'_>>,
    ) -> Result<Self, PagesError> {
        let view = Self::open_head(sealed, page, bits)?;
        view.validate_whole(page, bits, tasks)?;
        Ok(view)
    }

    pub(super) fn validate_for_merge(
        &self,
        page: u32,
        bits: u8,
        tasks: Option<&TaskTable<'_>>,
        serial: Gen,
    ) -> Result<(), PagesError> {
        self.validate_whole(page, bits, tasks)?;
        self.validate_serial(serial)
    }

    fn validate_whole(
        &self,
        page: u32,
        bits: u8,
        tasks: Option<&TaskTable<'_>>,
    ) -> Result<(), PagesError> {
        if self.page != page || self.bytes.get(PAGE_MAGIC.len()) != Some(&bits) || self.is_compact() != tasks.is_some() {
            return Err(PagesError::Magic { page });
        }
        self.validate_entries(bits, tasks, true)
    }

    /// A page may predate its root, but it cannot contain a future event.
    pub(super) fn validate_serial(&self, root: Gen) -> Result<(), PagesError> {
        let cell_digest = if self.is_compact() { CELL_PREFIX_LEN } else { IDX };
        for (section, at) in [(ROWS, 5 * IDX + 3), (CELLS, IDX + cell_digest), (OWED_CELLS, IDX), (CAUSES, IDX)] {
            for bytes in self.entries(section) {
                let mut r = Rd { bytes, at, page: self.page };
                if Gen(r.u64()?) > root {
                    return Err(PagesError::Total { page: self.page, field: "future generation" });
                }
            }
        }
        Ok(())
    }

    fn validate_entries(&self, bits: u8, tasks: Option<&TaskTable<'_>>, whole: bool) -> Result<(), PagesError> {
        let view = self;
        let page = self.page;
        let is_task_table = view.is_compact();
        let global_delta = view.is_global_delta();
        let external = is_task_table && tasks.is_none();
        let bytes = view.bytes;
        let dicts = view.dicts;
        let page_flags = view.page_flags;
        let cell_prefix16 = (page_flags & PAGE_FLAG_CELL_PREFIX16) != 0;
        let n_names = dicts.names_count();
        let n_cells = dicts.cells_count();
        let n_ids = dicts.ids_count();

        // 1. Validate sorted unique `names_dict` (empty in TaskTable mode).
        {
            let mut prev: Option<Name> = None;
            let mut r = Rd { bytes: dicts.names, at: 0, page };
            for _ in 0..n_names {
                let at = r.at;
                let n = r.name()?;
                if prev.map_or(false, |last| last >= n) {
                    return Err(PagesError::Unsorted {
                        page,
                        section: "names dictionary",
                        at: u32::try_from(at).unwrap_or(u32::MAX),
                    });
                }
                prev = Some(n);
            }
        }
        // 2. Validate sorted unique `cells_dict` (empty in global-delta compact mode).
        {
            let mut prev: Option<(u32, Cell)> = None;
            let mut r = Rd { bytes: dicts.cells, at: 0, page };
            for _ in 0..n_cells {
                let at = r.at;
                let of_raw = r.u32()?;
                let _ = check_name_or_task(of_raw, dicts, if is_task_table { tasks } else { None }, page)?;
                let c = r.cell()?;
                let cur = (of_raw, c);
                if prev.map_or(false, |last| last >= cur) {
                    return Err(PagesError::Unsorted {
                        page,
                        section: "cells dictionary",
                        at: u32::try_from(at).unwrap_or(u32::MAX),
                    });
                }
                prev = Some(cur);
            }
        }
        // 3. Validate sorted unique `ids_dict`.
        {
            let mut prev: Option<ContentId> = None;
            let mut r = Rd { bytes: dicts.ids, at: 0, page };
            for _ in 0..n_ids {
                let at = r.at;
                let cur = r.id()?;
                if prev.map_or(false, |last| last >= cur) {
                    return Err(PagesError::Unsorted {
                        page,
                        section: "ids dictionary",
                        at: u32::try_from(at).unwrap_or(u32::MAX),
                    });
                }
                prev = Some(cur);
            }
        }

        let eff_tasks = if is_task_table { tasks } else { None };
        // 4. Validate all eight sections in order.
        let mut r = Rd { bytes, at: view.start(0), page };
        for section in 0..SECTIONS {
            let is_cell_key = key_width(section) == CELL_ID;
            let section_name = SECTION_NAMES.get(section).copied().unwrap_or("");
            let unsorted = |at: usize| PagesError::Unsorted {
                page,
                section: section_name,
                at: u32::try_from(at).unwrap_or(u32::MAX),
            };
            let mut prev_key: Option<u32> = None;
            let sec_from = view.first.get(section).copied().unwrap_or(0);
            let sec_to = view.first.get(section + 1).copied().unwrap_or(sec_from);
            for j in sec_from..sec_to {
                let start = r.at;
                if view.start(j) != start {
                    return Err(PagesError::Starts {
                        page,
                        entry: u32::try_from(j).unwrap_or(u32::MAX),
                    });
                }
                let key_idx = r.u32()?;
                if external {
                    if (section == READERS) != (page >= (1u32 << (bits - 1))) {
                        return Err(PagesError::Magic { page });
                    }
                } else {
                    let (expected_page, reported) = if is_cell_key {
                        let cid = check_cell_ref(key_idx, dicts, global_delta, eff_tasks, page)?;
                        let expected = if section == READERS {
                            readers_page_of(&cid, bits)
                        } else {
                            content_page_of(cid.of, bits)
                        };
                        (expected, cid.of)
                    } else {
                        let n = check_name_or_task(key_idx, dicts, eff_tasks, page)?;
                        (content_page_of(n, bits), n)
                    };
                    if expected_page != page {
                        return Err(PagesError::Misplaced {
                            page,
                            section: section_name,
                            name: reported,
                        });
                    }
                }
                if prev_key.map_or(false, |last| last >= key_idx) {
                    return Err(unsorted(start));
                }
                prev_key = Some(key_idx);
                match section {
                    ROWS | OWED_TASKS | CAUSES if !whole => {
                        let end = view.try_start(j + 1)?;
                        if end < r.at || end > bytes.len() {
                            return Err(PagesError::Starts { page, entry: bep7::sat_u32(j) });
                        }
                        // Short fixed fields are diagnosed by the selected lookup.
                        if section == ROWS && end - start >= ROW_FIXED_V7 {
                            let mut fields = Rd { bytes: view.try_entry(j)?, at: ROW_FIXED_V7 - 8, page };
                            let definitions = bep7::sat_usize(fields.u32()?);
                            let _observations = fields.u32()?;
                            check_definitions(&mut fields, dicts, key_idx, global_delta, definitions)?;
                        }
                        r.at = end;
                    }
                    ROWS => read_row_v7(&mut r, key_idx, dicts, page_flags, eff_tasks, start)?,
                    CELLS => {
                        if cell_prefix16 {
                            let _ = r.take(CELL_PREFIX_LEN)?;
                            let _gen = r.u64()?;
                            if r.at.saturating_sub(start) != CELL_ENTRY_V7_COMPACT {
                                return Err(PagesError::Starts {
                                    page,
                                    entry: u32::try_from(j).unwrap_or(u32::MAX),
                                });
                            }
                        } else {
                            check_idx(r.u32()?, n_ids, page)?;
                            let _gen = r.u64()?;
                        }
                    }
                    OWED_CELLS => {
                        let _gen = r.u64()?;
                    }
                    OWED_TASKS => {
                        let _phase = r.phase()?;
                        check_idx(r.u32()?, n_ids, page)?;
                        let _ = check_name_or_task(r.u32()?, dicts, eff_tasks, page)?;
                    }
                    FILES => {
                        let count = r.count(FILE_MEMBER_V7)?;
                        let mut prev_member: Option<u32> = None;
                        for _ in 0..count {
                            let at = r.at;
                            let m_idx = r.u32()?;
                            if !external {
                                check_name_or_task(m_idx, dicts, eff_tasks, page)?;
                            }
                            if prev_member.map_or(false, |last| last >= m_idx) {
                                return Err(unsorted(at));
                            }
                            prev_member = Some(m_idx);
                            match r.u8()? {
                                0 => {
                                    if r.take(IDX + 3 + IDX)?.iter().any(|&b| b != 0) {
                                        return Err(PagesError::Tag {
                                            page,
                                            at: u32::try_from(at).unwrap_or(u32::MAX),
                                            byte: 0,
                                        });
                                    }
                                }
                                1 => {
                                    check_idx(r.u32()?, n_ids, page)?;
                                    let _phase = r.phase()?;
                                    check_idx(r.u32()?, n_ids, page)?;
                                }
                                tag => return Err(r.tag(tag)),
                            }
                        }
                    }
                    CAUSES => {
                        let _ = read_cause_v7(&mut r, dicts, global_delta, eff_tasks)?;
                        let entry_len = r.at.saturating_sub(start);
                        if entry_len != CAUSE_SHORT_V7 && entry_len != CAUSE_READ_MOVED_V7 {
                            return Err(PagesError::Starts {
                                page,
                                entry: u32::try_from(j).unwrap_or(u32::MAX),
                            });
                        }
                    }
                    RECORDS => {
                        check_idx(r.u32()?, n_ids, page)?;
                    }
                    READERS => {
                        let count = bep7::sat_usize(r.u32()?);
                        if count == 0 {
                            return Err(PagesError::Count { page, count: 0 });
                        }
                        let rflags = r.u8()?;
                        if rflags & !(READER_FLAG_BLOOMS | READER_FLAG_SPARSE_BLOOMS) != 0
                            || (rflags & (READER_FLAG_BLOOMS | READER_FLAG_SPARSE_BLOOMS))
                                == (READER_FLAG_BLOOMS | READER_FLAG_SPARSE_BLOOMS)
                        {
                            return Err(r.tag(rflags));
                        }
                        let pad = r.take(3)?;
                        if pad.iter().any(|&b| b != 0) {
                            return Err(PagesError::Tag {
                                page,
                                at: bep7::sat_u32(r.at.saturating_sub(1)),
                                byte: pad.iter().fold(0, |bits, &byte| bits | byte),
                            });
                        }
                        if global_delta {
                            let ids_byte_len = bep7::sat_usize(r.u32()?);
                            let vstart = r.at;
                            let mut vbytes = r.take(ids_byte_len)?;
                            let mut prev_reader: Option<u32> = None;
                            for _ in 0..count {
                                let delta = bep7::decode_varint(&mut vbytes).ok_or(PagesError::Short {
                                    page,
                                    at: bep7::sat_u32(r.at),
                                })?;
                                let reader_id = match prev_reader {
                                    None => delta,
                                    Some(p) => p
                                        .checked_add(1)
                                        .and_then(|v| v.checked_add(delta))
                                        .ok_or_else(|| unsorted(vstart))?,
                                };
                                if !external {
                                    check_name_or_task(reader_id, dicts, eff_tasks, page)?;
                                }
                                prev_reader = Some(reader_id);
                            }
                            if !vbytes.is_empty() {
                                return Err(PagesError::Trailing {
                                    page,
                                    at: bep7::sat_u32(vstart.saturating_add(ids_byte_len.saturating_sub(vbytes.len()))),
                                });
                            }
                        } else {
                            let mut prev_reader: Option<u32> = None;
                            for _ in 0..count {
                                let at = r.at;
                                let reader_id = r.u32()?;
                                let _ = check_name_or_task(reader_id, dicts, eff_tasks, page)?;
                                if prev_reader.map_or(false, |last| last >= reader_id) {
                                    return Err(unsorted(at));
                                }
                                prev_reader = Some(reader_id);
                            }
                        }
                        if (rflags & READER_FLAG_BLOOMS) != 0 {
                            let _ = list(&mut r, count, 16)?;
                        } else if (rflags & READER_FLAG_SPARSE_BLOOMS) != 0 {
                            let bcount = r.count(SPARSE_BLOOM_ENTRY)?;
                            if bcount == 0 || bcount > count {
                                return Err(PagesError::Count {
                                    page,
                                    count: bep7::sat_u32(bcount),
                                });
                            }
                            let mut prev_bidx: Option<u32> = None;
                            for _ in 0..bcount {
                                let at = r.at;
                                let ridx = r.u32()?;
                                let _ = r.take(16)?;
                                if bep7::sat_usize(ridx) >= count
                                    || prev_bidx.map_or(false, |last| last >= ridx)
                                {
                                    return Err(unsorted(at));
                                }
                                prev_bidx = Some(ridx);
                            }
                        }
                    }
                    _ => return Err(PagesError::Magic { page }),
                }
            }
        }
        if r.at != bytes.len() {
            return Err(PagesError::Trailing {
                page,
                at: u32::try_from(r.at).unwrap_or(u32::MAX),
            });
        }
        Ok(())
    }

    pub(super) fn entries(&self, section: usize) -> impl Iterator<Item = &'b [u8]> + '_ {
        let from = self.first.get(section).copied().unwrap_or(0);
        let to = self.first.get(section.saturating_add(1)).copied().unwrap_or(from);
        (from..to).map(|j| self.entry(j))
    }

    fn try_find_by_idx(&self, section: usize, target: u32) -> Result<Option<&'b [u8]>, PagesError> {
        let from = self.first.get(section).copied().unwrap_or(0);
        let to = self.first.get(section.saturating_add(1)).copied().unwrap_or(from);
        let (mut lo, mut hi) = (from, to);
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            let entry = self.try_entry(mid)?;
            let k = Rd { bytes: entry, at: 0, page: self.page }.u32()?;
            match k.cmp(&target) {
                core::cmp::Ordering::Less => lo = mid + 1,
                core::cmp::Ordering::Greater => hi = mid,
                core::cmp::Ordering::Equal => return Ok(Some(entry)),
            }
        }
        Ok(None)
    }

    fn try_find_name_with_tasks(
        &self,
        section: usize,
        wanted: Name,
        tasks: Option<&TaskTable<'_>>,
    ) -> Result<Option<&'b [u8]>, PagesError> {
        let target = if self.is_compact() {
            let Some(id) = tasks.and_then(|t| t.id_of(wanted)) else { return Ok(None) };
            id.0
        } else {
            let Some(id) = self.dicts.find_name(wanted) else { return Ok(None) };
            id
        };
        self.try_find_by_idx(section, target)
    }

    fn find_by_idx(&self, section: usize, target: u32) -> Option<&'b [u8]> {
        self.try_find_by_idx(section, target).unwrap_or(None)
    }

    fn find_name(&self, section: usize, wanted: Name) -> Option<&'b [u8]> {
        let target = self.dicts.find_name(wanted)?;
        self.find_by_idx(section, target)
    }

    fn find_name_with_tasks(&self, section: usize, wanted: Name, tasks: Option<&TaskTable<'_>>) -> Option<&'b [u8]> {
        let target = if self.is_compact() {
            tasks?.id_of(wanted)?.0
        } else {
            self.dicts.find_name(wanted)?
        };
        self.find_by_idx(section, target)
    }

    fn find_cell(&self, section: usize, wanted: &CellId) -> Option<&'b [u8]> {
        let target = self.dicts.find_cell_id(wanted)?;
        self.find_by_idx(section, target)
    }

    fn find_cell_with_tasks(&self, section: usize, wanted: &CellId, tasks: Option<&TaskTable<'_>>) -> Option<&'b [u8]> {
        let target = if self.is_global_delta() {
            tasks?.cell_no_of(wanted)?.0
        } else {
            self.dicts.find_cell_id(wanted)?
        };
        self.find_by_idx(section, target)
    }

    pub fn row_names(&self) -> impl Iterator<Item = Name> + '_ {
        self.entries(ROWS).filter_map(|b| self.dicts.name(word(b)))
    }

    /// Iterates every row's `TaskId` on a compact `TaskTable` page (or `name_idx` on a
    /// self-contained page).
    pub fn row_task_ids(&self) -> impl Iterator<Item = TaskId> + '_ {
        self.entries(ROWS).map(|b| TaskId(word(b)))
    }

    fn lookup_tasks<'t, 'a>(
        &self,
        tasks: Option<&'t TaskTable<'a>>,
    ) -> Result<Option<&'t TaskTable<'a>>, PagesError> {
        if self.is_compact() && tasks.is_none() {
            return Err(PagesError::Total { page: self.page, field: "compact task table" });
        }
        Ok(if self.is_compact() { tasks } else { None })
    }

    /// Decode the selected entry on demand. Validate references before exposing
    /// iterators. A malformed compact delta must not shorten the read set.
    pub fn try_row(
        &self,
        wanted: Name,
        tasks: Option<&TaskTable<'_>>,
    ) -> Result<Option<StoredRow<'b>>, PagesError> {
        let t = self.lookup_tasks(tasks)?;
        let Some(b) = self.try_find_name_with_tasks(ROWS, wanted, t)? else { return Ok(None) };
        let row = StoredRow::from_checked_v7(b, self.dicts, self.page_flags, t, self.page)?;
        let mut r = Rd { bytes: b, at: 0, page: self.page };
        let owner = r.u32()?;
        read_row_v7(&mut r, owner, self.dicts, self.page_flags, t, 0)?;
        Ok(Some(row))
    }

    /// Projection opens the page lazily. Walk the selected row as whole-page
    /// admission would, including every index, before infallible iteration.
    pub(crate) fn try_owned_row<'a>(
        &self,
        wanted: Name,
        tasks: Option<&TaskTable<'_>>,
        alloc: SharedAlloc<'a>,
    ) -> Result<Option<Row<'a>>, PagesError> {
        let tasks = self.lookup_tasks(tasks)?;
        let Some(b) = self.try_find_name_with_tasks(ROWS, wanted, tasks)? else { return Ok(None) };
        let mut r = Rd { bytes: b, at: 0, page: self.page };
        let owner = r.u32()?;
        read_row_v7(&mut r, owner, self.dicts, self.page_flags, tasks, 0)?;
        self.materialize_row(b, tasks, alloc).map(Some)
    }

    /// Called after a whole-page or single-row walk. Distinct historical
    /// slots must not collapse into one cell and silently lose the index.
    fn materialize_row<'a>(
        &self,
        b: &'b [u8],
        tasks: Option<&TaskTable<'_>>,
        alloc: SharedAlloc<'a>,
    ) -> Result<Row<'a>, PagesError> {
        let stored = StoredRow::from_checked_v7(b, self.dicts, self.page_flags, tasks, self.page)?;
        let row = stored.try_to_owned(tasks, alloc, self.page)?;
        if stored.global_delta && row.reads.iter().zip(row.reads.iter().skip(1)).any(|(a, b)| a.0 == b.0) {
            return Err(PagesError::Total { page: self.page, field: "duplicate compact read" });
        }
        if row.reads.len() != stored.reads_count || row.by_cell.len() != row.reads.len() {
            return Err(PagesError::Total { page: self.page, field: "stored row reads" });
        }
        Ok(row)
    }

    pub fn row(&self, wanted: Name) -> Option<StoredRow<'b>> {
        self.try_row(wanted, None).unwrap_or(None)
    }

    /// Looks up `wanted`'s row on either a compact `TaskTable` or self-contained `BEP9` page.
    pub fn row_with_tasks(&self, wanted: Name, tasks: &TaskTable<'_>) -> Option<StoredRow<'b>> {
        self.try_row(wanted, Some(tasks)).unwrap_or(None)
    }

    /// O(log R) existence check for `wanted`'s row without decoding `row_facts_v7` or `TaskTable::name_of`.
    #[inline]
    pub fn has_row_with_tasks(&self, wanted: Name, tasks: Option<&TaskTable<'_>>) -> bool {
        let t = if self.is_compact() { tasks } else { None };
        self.find_name_with_tasks(ROWS, wanted, t).is_some()
    }

    /// Look up a definition after validating the fixed fields and column bounds.
    pub(crate) fn try_row_define_of_with_tasks(
        &self,
        wanted: Name,
        target_cell: Cell,
        tasks: Option<&TaskTable<'_>>,
    ) -> Result<Option<(ContentId, Gen)>, PagesError> {
        let tasks = self.lookup_tasks(tasks)?;
        let Some(b) = self.try_find_name_with_tasks(ROWS, wanted, tasks)? else { return Ok(None) };
        let row = StoredRow::from_checked_v7(b, self.dicts, self.page_flags, tasks, self.page)?;
        Ok(row.define_of(target_cell).map(|digest| (digest, row.facts.serial)))
    }

    /// Look up a single defined cell digest on `wanted`'s row.
    pub fn row_define_of_with_tasks(
        &self,
        wanted: Name,
        target_cell: Cell,
        tasks: Option<&TaskTable<'_>>,
    ) -> Option<ContentId> {
        self.try_row_define_of_with_tasks(wanted, target_cell, tasks).unwrap_or(None).map(|pair| pair.0)
    }

    /// Search a generation-checked row and return its serial, match position and comparisons.
    pub fn row_read_of_gen_with_tasks(
        &self,
        wanted: Name,
        target: &CellId,
        tasks: Option<&TaskTable<'_>>,
    ) -> Option<(Gen, Option<usize>, u32)> {
        if !self.is_gen_reads() {
            return None;
        }
        let tasks = tasks?;
        let row = self.row_with_tasks(wanted, tasks)?;
        let (pos, compared) = row.read_of_gen(target, tasks);
        Some((row.facts.serial, pos, compared))
    }

    pub fn cell(&self, wanted: &CellId) -> Option<(ContentId, Gen)> {
        self.cell_value(self.find_cell(CELLS, wanted)?)
    }

    fn cell_value(&self, b: &[u8]) -> Option<(ContentId, Gen)> {
        let (digest, tail) = if (self.page_flags & PAGE_FLAG_CELL_PREFIX16) != 0 {
            let mut full = [0u8; ID];
            let prefix = b.get(IDX..IDX + CELL_PREFIX_LEN)?;
            for (dst, &src) in full.iter_mut().zip(prefix) {
                *dst = src;
            }
            (ContentId(full), b.get(IDX + CELL_PREFIX_LEN..)?)
        } else {
            (self.dicts.get_id(word(b.get(IDX..)?))?, b.get(2 * IDX..)?)
        };
        Some((digest, serial(tail)?))
    }

    /// Looks up a cell's 16-byte BLAKE3 digest prefix and `moved_at: Gen` on a compact (or
    /// self-contained) `BEP9` page.
    pub fn cell_prefix(&self, wanted: &CellId, tasks: Option<&TaskTable<'_>>) -> Option<([u8; CELL_PREFIX_LEN], Gen)> {
        let b = self.find_cell_with_tasks(CELLS, wanted, tasks)?;
        let (digest, moved) = self.cell_value(b)?;
        Some((bep7::digest_prefix16(&digest), moved))
    }

    pub fn owed_cell(&self, wanted: &CellId) -> Option<Gen> {
        serial(self.find_cell(OWED_CELLS, wanted)?.get(IDX..)?)
    }

    /// Looks up `wanted`'s owed cell generation on either a compact `TaskTable` or self-contained `BEP9` page.
    pub fn owed_cell_with_tasks(&self, wanted: &CellId, tasks: &TaskTable<'_>) -> Option<Gen> {
        let t = if self.is_compact() { Some(tasks) } else { None };
        serial(self.find_cell_with_tasks(OWED_CELLS, wanted, t)?.get(IDX..)?)
    }

    fn decode_plan(
        &self,
        b: &[u8],
        name: Name,
        tasks: Option<&TaskTable<'_>>,
    ) -> Result<Option<Planned>, PagesError> {
        let mut r = Rd { bytes: b, at: IDX, page: self.page };
        let phase = r.phase()?;
        let source = self.dicts.id(check_idx(r.u32()?, self.dicts.ids_count(), self.page)?);
        let raw = r.u32()?;
        let file = check_name_or_task(raw, self.dicts, tasks, self.page)?;
        if r.at != b.len() {
            return Err(PagesError::Trailing { page: self.page, at: bep7::sat_u32(r.at) });
        }
        if tasks.map_or(false, |t| !t.is_live(TaskId(raw))) {
            return Ok(None);
        }
        Ok(Some(Planned { name, phase, source, file }))
    }

    pub fn try_owed_task(&self, wanted: Name, tasks: Option<&TaskTable<'_>>) -> Result<Option<Planned>, PagesError> {
        let t = self.lookup_tasks(tasks)?;
        let Some(b) = self.try_find_name_with_tasks(OWED_TASKS, wanted, t)? else { return Ok(None) };
        self.decode_plan(b, wanted, t)
    }

    pub fn owed_task(&self, wanted: Name) -> Option<Planned> {
        self.try_owed_task(wanted, None).unwrap_or(None)
    }

    /// Looks up `wanted`'s owed task plan on either a compact `TaskTable` or self-contained `BEP9` page.
    pub fn owed_task_with_tasks(&self, wanted: Name, tasks: &TaskTable<'_>) -> Option<Planned> {
        self.try_owed_task(wanted, Some(tasks)).unwrap_or(None)
    }

    /// Why `wanted` last reran, `None` when the page holds no cause for it.
    pub fn cause(&self, wanted: Name) -> Result<Option<(Gen, Cause)>, PagesError> {
        self.try_cause(wanted, None)
    }

    /// Looks up `wanted`'s cause on either a compact `TaskTable` or self-contained `BEP9` page.
    pub fn cause_with_tasks(&self, wanted: Name, tasks: &TaskTable<'_>) -> Result<Option<(Gen, Cause)>, PagesError> {
        self.try_cause(wanted, Some(tasks))
    }

    fn try_cause(&self, wanted: Name, tasks: Option<&TaskTable<'_>>) -> Result<Option<(Gen, Cause)>, PagesError> {
        let t = self.lookup_tasks(tasks)?;
        let Some(b) = self.try_find_name_with_tasks(CAUSES, wanted, t)? else { return Ok(None) };
        let mut r = Rd { bytes: b, at: IDX, page: self.page };
        let cause = read_cause_v7(&mut r, self.dicts, self.is_global_delta(), t)?;
        if r.at != b.len() {
            return Err(PagesError::Trailing { page: self.page, at: bep7::sat_u32(r.at) });
        }
        Ok(Some(cause))
    }

    pub(crate) fn try_record(
        &self,
        wanted: Name,
        tasks: Option<&TaskTable<'_>>,
    ) -> Result<Option<Key>, PagesError> {
        let t = self.lookup_tasks(tasks)?;
        let Some(b) = self.try_find_name_with_tasks(RECORDS, wanted, t)? else { return Ok(None) };
        let mut r = Rd { bytes: b, at: IDX, page: self.page };
        let idx = check_idx(r.u32()?, self.dicts.ids_count(), self.page)?;
        if r.at != b.len() {
            return Err(PagesError::Trailing { page: self.page, at: bep7::sat_u32(r.at) });
        }
        Ok(Some(Key(self.dicts.id(idx))))
    }

    pub fn record(&self, wanted: Name) -> Option<Key> {
        self.try_record(wanted, None).unwrap_or(None)
    }

    pub fn record_with_tasks(&self, wanted: Name, tasks: &TaskTable<'_>) -> Option<Key> {
        self.try_record(wanted, Some(tasks)).unwrap_or(None)
    }

    pub fn records(&self) -> impl Iterator<Item = (Name, Key)> + '_ {
        self.entries(RECORDS).filter_map(|b| {
            Some((self.dicts.name(word(b))?, Key(self.dicts.get_id(word(b.get(4..)?))?)))
        })
    }

    /// Zero-alloc split of a `READERS` entry into `(StoredTaskIds, Option<StoredBlooms>)`.
    pub(super) fn split_readers_entry(entry: &'b [u8], global_delta: bool) -> (StoredTaskIds<'b>, Option<StoredBlooms<'b>>) {
        let count = bep7::sat_usize(word(entry.get(4..).unwrap_or(&[])));
        let rflags = entry.get(8).copied().unwrap_or(0);
        let (ids, blooms_off) = if global_delta {
            let ids_byte_len = bep7::sat_usize(word(entry.get(READER_HEAD_V7..).unwrap_or(&[])));
            let ids_end = READER_HEAD_V8_DELTA.saturating_add(ids_byte_len);
            let ids_bytes = entry.get(READER_HEAD_V8_DELTA..ids_end).unwrap_or(&[]);
            if count > ids_bytes.len() {
                return (StoredTaskIds::empty(), None);
            }
            (StoredTaskIds::delta(ids_bytes, count), ids_end)
        } else {
            let ids_end = READER_HEAD_V7.saturating_add(count.saturating_mul(IDX));
            let ids_bytes = entry.get(READER_HEAD_V7..ids_end).unwrap_or(&[]);
            (StoredTaskIds::fixed(ids_bytes), ids_end)
        };
        let blooms = if (rflags & READER_FLAG_BLOOMS) != 0 {
            entry
                .get(blooms_off..blooms_off.saturating_add(count.saturating_mul(16)))
                .map(StoredBlooms::dense)
        } else if (rflags & READER_FLAG_SPARSE_BLOOMS) != 0 {
            let bcount = bep7::sat_usize(word(entry.get(blooms_off..).unwrap_or(&[])));
            let data_start = blooms_off.saturating_add(4);
            entry
                .get(data_start..data_start.saturating_add(bcount.saturating_mul(SPARSE_BLOOM_ENTRY)))
                .map(|slice| StoredBlooms::sparse(slice, count))
        } else {
            None
        };
        (ids, blooms)
    }

    pub fn readers(&self, wanted: &CellId) -> StoredNames<'b> {
        let ids = self
            .find_cell(READERS, wanted)
            .map(|b| Self::split_readers_entry(b, false).0.bytes)
            .unwrap_or(&[]);
        StoredNames { chunks: ids.chunks_exact(IDX), dicts: self.dicts }
    }

    /// Zero-alloc view over `wanted`'s `u32` `TaskId`s (compact delta-varint) or
    /// `name_idx`s (self-contained fixed 4B).
    pub fn readers_ids(&self, wanted: &CellId, tasks: Option<&TaskTable<'_>>) -> StoredTaskIds<'b> {
        let global_delta = self.is_global_delta();
        self.find_cell_with_tasks(READERS, wanted, tasks)
            .map_or_else(StoredTaskIds::empty, |b| Self::split_readers_entry(b, global_delta).0)
    }

    /// Zero-alloc view over `wanted`'s parallel `u128` [`ModBloom`] column (dense or sparse),
    /// returning `Some` ONLY when this cell has Bloom readers (zero Bloom bytes otherwise!).
    pub fn readers_blooms(&self, wanted: &CellId, tasks: Option<&TaskTable<'_>>) -> Option<StoredBlooms<'b>> {
        let entry = self.find_cell_with_tasks(READERS, wanted, tasks)?;
        Self::split_readers_entry(entry, self.is_global_delta()).1
    }

    /// Looks up the `ModBloom` recorded for `(wanted, reader)` on this `READERS` page
    /// (returns `None` if no Bloom column is present, `reader` is absent, or bloom is `ModBloom::ALL`).
    pub fn reader_bloom(
        &self,
        wanted: &CellId,
        reader: Name,
        tasks: Option<&TaskTable<'_>>,
    ) -> Option<ModBloom> {
        let entry = self.find_cell_with_tasks(READERS, wanted, tasks)?;
        let (ids, blooms_opt) = Self::split_readers_entry(entry, self.is_global_delta());
        let blooms = blooms_opt?;
        let target_id = if self.is_compact() {
            tasks?.id_of(reader)?.0
        } else {
            self.dicts.find_name(reader)?
        };
        let at = ids.binary_search(target_id)?;
        let bloom = blooms.get(at)?;
        (bloom != ModBloom::ALL).then_some(bloom)
    }

    /// Single-pass traversal of every non-`ALL` `(reader_name, ModBloom)` stored on this `READERS`
    /// page for `wanted` (`O(readers)` instead of `O(readers^2)` per-reader varint rescans, and
    /// `O(1)` when no Bloom column is present).
    pub fn for_each_reader_bloom_with_tasks(
        &self,
        wanted: &CellId,
        tasks: Option<&TaskTable<'_>>,
        mut visit: impl FnMut(Name, ModBloom),
    ) {
        let Some(entry) = self.find_cell_with_tasks(READERS, wanted, tasks) else {
            return;
        };
        let (ids, blooms_opt) = Self::split_readers_entry(entry, self.is_global_delta());
        let Some(blooms) = blooms_opt else {
            return;
        };
        if self.is_compact() {
            let Some(t) = tasks else {
                return;
            };
            for (raw_id, bloom) in ids.iter().zip(blooms.iter()) {
                if bloom != ModBloom::ALL {
                    if let Some(name) = t.name_of(TaskId(raw_id)) {
                        visit(name, bloom);
                    }
                }
            }
        } else {
            for (raw_id, bloom) in ids.iter().zip(blooms.iter()) {
                if bloom != ModBloom::ALL {
                    if let Some(name) = self.dicts.name(raw_id) {
                        visit(name, bloom);
                    }
                }
            }
        }
    }

    /// Append matching live readers, including every unfiltered reader even
    /// when the change mask is empty. Restore the output length on refusal.
    pub fn wake_with_mask(
        &self,
        delta: CellDelta,
        tasks: Option<&TaskTable<'_>>,
        out: &mut CapVec<Name>,
    ) -> Result<(), blaze_own::AllocFailure> using alloc: Alloc<'_> {
        let Some(entry) = self.find_cell_with_tasks(READERS, &delta.id, tasks) else {
            return Ok(());
        };
        let (ids, blooms_opt) = Self::split_readers_entry(entry, self.is_global_delta());
        let resolve = |raw: u32| -> Option<Name> {
            if self.is_compact() {
                tasks?.name_of(TaskId(raw))
            } else {
                self.dicts.name(raw)
            }
        };
        let before = out.len();
        let mut blooms = blooms_opt;
        for raw_id in ids {
            let filter = blooms.as_mut().and_then(|column| column.next()).filter(|b| *b != ModBloom::ALL);
            if delta.wakes_bloom(filter) {
                if let Some(name) = resolve(raw_id) {
                    if let Err(refused) = out.try_push(name) {
                        out.truncate(before);
                        return Err(refused.why);
                    }
                }
            }
        }
        Ok(())
    }

    pub fn file_tasks(&self, wanted: Name) -> StoredNames<'b> {
        StoredNames {
            chunks: self.file_members(wanted).chunks_exact(FILE_MEMBER_V7),
            dicts: self.dicts,
        }
    }

    /// Iterates every live member `Name` of `wanted`'s stored file plan on either a compact
    /// `TaskTable` or self-contained `BEP9` page.
    pub fn file_tasks_with_tasks<'s>(&'s self, wanted: Name, tasks: &'s TaskTable<'_>) -> impl Iterator<Item = Name> + 's {
        let t = if self.is_compact() { Some(tasks) } else { None };
        let dicts = self.dicts;
        self.file_members_with_tasks(wanted, t)
            .chunks_exact(FILE_MEMBER_V7)
            .filter_map(move |b| match t {
                Some(t) => t.name_of(TaskId(word(b))),
                None => dicts.name(word(b)),
            })
    }

    /// All members of `wanted`'s stored file plan with each standing member's certified key,
    /// sorted ascending by `Name`, in a single lookup of the `FILES` section.
    pub fn file_member_keys(&self, wanted: Name) -> impl ExactSizeIterator<Item = (Name, Option<Key>)> + '_ {
        let dicts = self.dicts;
        let chunks = self.file_members(wanted).chunks_exact(FILE_MEMBER_V7);
        let names = StoredNames { chunks: chunks.clone(), dicts };
        names.zip(chunks).map(move |(member, b)| {
            let standing = if b.get(4).copied() == Some(1) {
                dicts.get_id(word(b.get(5..).unwrap_or(&[]))).map(Key)
            } else {
                None
            };
            (member, standing)
        })
    }

    /// Number of stored file-plan member entries for `wanted` on either a compact `TaskTable`
    /// or self-contained `BEP9` page.
    pub fn file_members_len_with_tasks(&self, wanted: Name, tasks: Option<&TaskTable<'_>>) -> usize {
        let t = if self.is_compact() { tasks } else { None };
        self.file_members_with_tasks(wanted, t).len() / FILE_MEMBER_V7
    }

    /// O(1) when this page has no `FILES` entries, otherwise O(log F) check for whether `wanted`
    /// has a stored `FILES` entry (e.g. a file plan or a grower's grown tasks).
    #[inline]
    pub fn has_file_with_tasks(&self, wanted: Name, tasks: Option<&TaskTable<'_>>) -> bool {
        let from = self.first.get(FILES).copied().unwrap_or(0);
        let to = self.first.get(FILES + 1).copied().unwrap_or(from);
        if from == to {
            return false;
        }
        let t = if self.is_compact() { tasks } else { None };
        self.find_name_with_tasks(FILES, wanted, t).is_some()
    }

    /// All live members of `wanted`'s stored file plan with each standing member's certified key
    /// on either a compact `TaskTable` or self-contained `BEP9` page, alongside an exact upper
    /// bound on the member count from a single `FILES` lookup.
    pub fn file_member_keys_with_tasks_counted<'s>(
        &'s self,
        wanted: Name,
        tasks: &'s TaskTable<'_>,
    ) -> (usize, impl Iterator<Item = (Name, Option<Key>)> + 's) {
        let t = if self.is_compact() { Some(tasks) } else { None };
        let dicts = self.dicts;
        let members = self.file_members_with_tasks(wanted, t);
        let cap = members.len() / FILE_MEMBER_V7;
        let iter = members.chunks_exact(FILE_MEMBER_V7).filter_map(move |b| {
            let name = match t {
                Some(t) => t.name_of(TaskId(word(b)))?,
                None => dicts.name(word(b))?,
            };
            let standing = if b.get(4).copied() == Some(1) {
                Some(Key(dicts.get_id(word(b.get(5..)?))?))
            } else {
                None
            };
            Some((name, standing))
        });
        (cap, iter)
    }

    /// All live members of `wanted`'s stored file plan with each standing member's certified key
    /// on either a compact `TaskTable` or self-contained `BEP9` page.
    pub fn file_member_keys_with_tasks<'s>(&'s self, wanted: Name, tasks: &'s TaskTable<'_>) -> impl Iterator<Item = (Name, Option<Key>)> + 's {
        let t = if self.is_compact() { Some(tasks) } else { None };
        let dicts = self.dicts;
        self.file_members_with_tasks(wanted, t)
            .chunks_exact(FILE_MEMBER_V7)
            .filter_map(move |b| {
                let name = match t {
                    Some(t) => t.name_of(TaskId(word(b)))?,
                    None => dicts.name(word(b))?,
                };
                let standing = if b.get(4).copied() == Some(1) {
                    Some(Key(dicts.get_id(word(b.get(5..)?))?))
                } else {
                    None
                };
                Some((name, standing))
            })
    }

    pub(super) fn file_members(&self, wanted: Name) -> &'b [u8] {
        self.find_name(FILES, wanted).and_then(|b| b.get(8..)).unwrap_or(&[])
    }

    pub(crate) fn try_file_members(
        &self,
        wanted: Name,
        tasks: Option<&TaskTable<'_>>,
    ) -> Result<Option<&'b [u8]>, PagesError> {
        let tasks = self.lookup_tasks(tasks)?;
        let Some(entry) = self.try_find_name_with_tasks(FILES, wanted, tasks)? else { return Ok(None) };
        let mut r = Rd { bytes: entry, at: IDX, page: self.page };
        let count = r.count(FILE_MEMBER_V7)?;
        let members = list(&mut r, count, FILE_MEMBER_V7)?;
        if r.at != entry.len() {
            return Err(PagesError::Trailing { page: self.page, at: bep7::sat_u32(r.at) });
        }
        if let Some(table) = tasks {
            for member in members.chunks_exact(FILE_MEMBER_V7) {
                check_name_or_task(word(member), self.dicts, Some(table), self.page)?;
            }
        }
        Ok(Some(members))
    }

    pub(super) fn file_members_with_tasks(&self, wanted: Name, tasks: Option<&TaskTable<'_>>) -> &'b [u8] {
        self.find_name_with_tasks(FILES, wanted, tasks).and_then(|b| b.get(8..)).unwrap_or(&[])
    }

    pub(super) fn member_v7(&self, members: &'b [u8], wanted: Name, tasks: Option<&TaskTable<'_>>) -> Option<&'b [u8]> {
        let target = if self.is_compact() {
            tasks?.id_of(wanted)?.0
        } else {
            self.dicts.find_name(wanted)?
        };
        let (at, _) = crate::search(members.len() / FILE_MEMBER_V7, |at| {
            word(members.get(at.saturating_mul(FILE_MEMBER_V7)..).unwrap_or(&[])).cmp(&target)
        });
        members.get(at?.checked_mul(FILE_MEMBER_V7)?..)?.get(..FILE_MEMBER_V7)
    }

    /// A successful lookup certifies a row under exactly this key, present and unowed.
    pub fn planned_key(&self, file: Name, wanted: Name) -> Option<Key> {
        let b = self.member_v7(self.file_members(file), wanted, None)?;
        if b.get(4).copied() != Some(1) { return None; }
        self.dicts.get_id(word(b.get(5..)?)).map(Key)
    }

    /// [`VerifiedPage::planned_key`] on either a compact `TaskTable` or self-contained `BEP9` page.
    pub fn planned_key_with_tasks(&self, file: Name, wanted: Name, tasks: &TaskTable<'_>) -> Option<Key> {
        let t = if self.is_compact() { Some(tasks) } else { None };
        let b = self.member_v7(self.file_members_with_tasks(file, t), wanted, t)?;
        if b.get(4).copied() != Some(1) { return None; }
        self.dicts.get_id(word(b.get(5..)?)).map(Key)
    }

    /// Check whether `wanted`'s stored `BEP9` file members equal the freshly built flat staging
    /// slice `flat_members` (without allocating).
    pub(super) fn file_members_match_flat(&self, wanted: Name, flat_members: &[u8], tasks: Option<&TaskTable<'_>>) -> bool {
        let v7 = self.file_members_with_tasks(wanted, tasks);
        let count = v7.len() / FILE_MEMBER_V7;
        if count != flat_members.len() / FILE_MEMBER {
            return false;
        }
        for (stored, fm) in v7.chunks_exact(FILE_MEMBER_V7).zip(flat_members.chunks_exact(FILE_MEMBER)) {
            let Some(member) = name(fm) else { return false };
            // Compact pages sort by TaskId, while the digest sorts by Name.
            let vm = match tasks {
                Some(table) => {
                    let Some(found) = self.member_v7(v7, member, Some(table)) else { return false };
                    found
                }
                None if self.dicts.name(word(stored)) == Some(member) => stored,
                None => return false,
            };
            let standing = vm.get(4).copied().unwrap_or(0);
            if standing != fm.get(NAME).copied().unwrap_or(0) {
                return false;
            }
            if standing == 1 {
                if self.dicts.get_id(word(vm.get(5..).unwrap_or(&[]))) != Some(id(fm.get(NAME + 1..).unwrap_or(&[]))) {
                    return false;
                }
                if vm.get(9..12) != fm.get(NAME + 1 + ID..NAME + 1 + ID + 3) {
                    return false;
                }
                if self.dicts.get_id(word(vm.get(12..).unwrap_or(&[]))) != Some(id(fm.get(NAME + 1 + ID + 3..).unwrap_or(&[]))) {
                    return false;
                }
            }
        }
        true
    }
}

#[cfg(test)]
mod field_tests {
    use super::{
        CAUSES, CELL, CELLS, Cause, Cell, CellDelta, CellId, ContentId, DEFINE_V8_COMPACT, FILES, FILE_MEMBER, Gen,
        HEAD_V7, ID, IDX, INDEXED, Kept, Kind, ModBloom, NAME, Name, OWED_TASKS, PAGE_MAGIC, PagesError, READERS,
        READER_HEAD_V7, READ_V7_FULL, ROWS, ROW_FIXED_V7, SECTIONS, SVec, Sealed, StoredTaskIds, TaskTable,
        VerifiedPage, bep7, content_page_of, fixed, name, word,
    };
    use crate::pages::{
        content_key, guarded_column, put_name,
    };
    use crate::test_support::Require;

    #[test]
    fn compact_restore_does_not_rebind_a_retired_cell() {
        let alloc = blaze_own::testing::heap().shared();
        let owner = Name::new(Kind::Units, ContentId([1; ID]));
        let id = CellId { of: owner, cell: Cell([2; CELL]) };
        let mut tasks = TaskTable::new_in(alloc);
        let old = tasks.intern_cell(id).require("cell");
        let index = content_page_of(owner, 1);
        let entry = bep7::EntrySource::CellVal { id, digest: ContentId([3; ID]), moved: Gen(1) };
        let mut sections: [&[bep7::EntrySource<'_, '_>]; SECTIONS] = [&[]; SECTIONS];
        sections[CELLS] = core::slice::from_ref(&entry);
        let shared = alloc;
        let (bytes, _) = with alloc = shared.local() {
            bep7::encode_page_from_sources(1, index, bep7::PAGE_FLAG_COMPACT, Some(&tasks), sections, shared)
                .require("compact page")
        };
        tasks.tombstone(owner).require("retire owner");
        assert_ne!(tasks.intern_cell(id).require("replacement"), old);
        let sealed = Sealed::hashed(content_key(&bytes), &bytes).require("sealed");
        let page = VerifiedPage::open_whole_compact(sealed, index, 1, &tasks).require("historical page");
        let mut kept = Kept::new_in(alloc);
        let mut pairs = guarded_column(0, alloc.local());
        page.restore_compact(&tasks, &mut kept, &mut pairs, alloc).require("restore");
        assert_eq!(page.cell_prefix(&id, Some(&tasks)), None);
        assert!(kept.answer.cells.is_empty());
    }

    #[test]
    fn restoring_a_cell_refuses_future_generations_duplicates_and_allocation_failure() {
        let shared = blaze_own::testing::heap().shared();
        let id = CellId { of: Name::new(Kind::Units, ContentId([1; ID])), cell: Cell([2; CELL]) };
        let digest = ContentId([3; ID]);
        let entry = bep7::EntrySource::CellVal { id, digest, moved: Gen(2) };
        let mut sections: [&[bep7::EntrySource<'_, '_>]; SECTIONS] = [&[]; SECTIONS];
        sections[CELLS] = core::slice::from_ref(&entry);
        let (bytes, _) = with alloc = shared.local() {
            bep7::encode_page_from_sources(1, 0, 0, None, sections, shared).require("cell page")
        };
        let sealed = Sealed::hashed(content_key(&bytes), &bytes).require("sealed");
        let page = VerifiedPage::open(sealed, 0, 1).require("valid");
        assert!(matches!(page.validate_for_merge(0, 1, None, Gen(1)), Err(PagesError::Total { field: "future generation", .. })));
        page.validate_for_merge(0, 1, None, Gen(2)).require("current");
        let fail = blaze_own::testing::FailAt::never(shared);
        let erased = blaze_own::Erased::new(&fail);
        let arena = erased.shared();
        let mut kept = Kept::new_in(arena);
        let mut pairs = guarded_column(0, arena.local());
        fail.fail_at(fail.seen());
        assert!(matches!(page.restore(&mut kept, &mut pairs, arena), Err(PagesError::Refused { .. })));
        assert!(kept.answer.cells.is_empty());
        page.restore(&mut kept, &mut pairs, arena).require("retry");
        assert!(matches!(page.restore(&mut kept, &mut pairs, arena), Err(PagesError::Total { field: "duplicate cell", .. })));
        assert_eq!(kept.answer.cells.get(&id), Some(&(digest, Gen(2))));
    }

    #[test]
    fn lazy_cause_lookup_rejects_trailing_bytes() {
        let shared = blaze_own::testing::heap().shared();
        let name = Name::new(Kind::Units, ContentId([1; ID]));
        let entry = bep7::EntrySource::CauseVal { name, serial: Gen(1), cause: Cause::New };
        let mut sections: [&[bep7::EntrySource<'_, '_>]; SECTIONS] = [&[]; SECTIONS];
        sections[CAUSES] = core::slice::from_ref(&entry);
        let (mut bytes, _) = with alloc = shared.local() {
            bep7::encode_page_from_sources(1, 0, 0, None, sections, shared).require("cause page")
        };
        bytes.push(7);
        let len = u32::try_from(bytes.len()).require("small page");
        bytes[HEAD_V7 + IDX..HEAD_V7 + 2 * IDX].copy_from_slice(&len.to_le_bytes());
        let sealed = Sealed::hashed(content_key(&bytes), &bytes).require("sealed");
        let page = VerifiedPage::open(sealed, 0, 1).require("valid head");
        assert!(matches!(page.cause(name), Err(PagesError::Trailing { .. })));
        assert!(matches!(page.validate_for_merge(0, 1, None, Gen(1)), Err(PagesError::Trailing { .. })));
    }

    #[test]
    fn reader_admission_and_wake_preserve_filter_alignment_and_retry() {
        let shared = blaze_own::testing::heap().shared();
        let id = CellId { of: Name::new(Kind::Units, ContentId([1; ID])), cell: Cell([2; CELL]) };
        let names = [Name::new(Kind::BodyCheck, ContentId([2; ID])), Name::new(Kind::BodyCheck, ContentId([3; ID]))];
        let blooms = [ModBloom::ALL, ModBloom(4)];
        let entry = bep7::EntrySource::ReadersNames { id, names: &names, blooms: Some(&blooms) };
        let mut sections: [&[bep7::EntrySource<'_, '_>]; SECTIONS] = [&[]; SECTIONS];
        sections[READERS] = core::slice::from_ref(&entry);
        let (bytes, _) = with alloc = shared.local() {
            bep7::encode_page_from_sources(1, 1, 0, None, sections, shared).require("reader page")
        };
        let sealed = Sealed::hashed(content_key(&bytes), &bytes).require("sealed");
        let page = VerifiedPage::open(sealed, 1, 1).require("valid");
        let fail = blaze_own::testing::FailAt::never(shared);
        let erased = blaze_own::Erased::new(&fail);
        let cap = erased.handle();
        let mut out = guarded_column(2, cap);
        with alloc = cap {
            page.wake_with_mask(CellDelta::masked(id, 0), None, &mut out).require("unfiltered reader");
            assert_eq!(out.as_slice(), &[names[0]]);
            fail.fail_at(fail.seen());
            assert!(page.wake_with_mask(CellDelta::all(id), None, &mut out).is_err());
            assert_eq!(out.as_slice(), &[names[0]]);
            page.wake_with_mask(CellDelta::all(id), None, &mut out).require("retry");
            assert_eq!(out.as_slice(), &[names[0], names[0], names[1]]);
        }
        let arena = erased.shared();
        let mut kept = Kept::new_in(arena);
        let mut pairs = guarded_column(0, arena.local());
        fail.fail_at(fail.seen());
        assert!(matches!(page.restore(&mut kept, &mut pairs, arena), Err(PagesError::Refused { .. })));
        assert!(pairs.is_empty());
        assert!(kept.answer.reader_blooms.is_empty());
        let mut pairs = guarded_column(2, arena.local());
        fail.fail_at(fail.seen());
        assert!(matches!(page.restore(&mut kept, &mut pairs, arena), Err(PagesError::Refused { field: "reader bloom", .. })));
        assert!(pairs.is_empty());
        assert!(kept.answer.reader_blooms.is_empty());
        page.restore(&mut kept, &mut pairs, arena).require("retry reader page");
        assert_eq!(pairs.as_slice(), &[(id, names[0]), (id, names[1])]);
        assert_eq!(kept.answer.reader_blooms.get(&(id, names[1])), Some(&ModBloom(4)));
        let start = page.start(0);
        for (at, byte) in [(start + IDX, 0), (start + 8, 3), (start + 9, 1), (start + READER_HEAD_V7 + IDX, 1)] {
            let mut bad = bytes.clone();
            bad[at] = byte;
            let sealed = Sealed::hashed(content_key(&bad), &bad).require("sealed");
            assert!(VerifiedPage::open(sealed, 1, 1).is_err());
        }
    }

    #[test]
    fn compact_file_members_distinguish_invalid_absent_and_retired_slots() {
        let shared = blaze_own::testing::heap().shared();
        let file = Name::new(Kind::FileItems, ContentId([1; ID]));
        let member = Name::new(Kind::BodyCheck, ContentId([2; ID]));
        let mut tasks = TaskTable::new_in(shared);
        let _file = tasks.intern(file).require("file");
        let _member = tasks.intern(member).require("member");
        let mut flat = SVec::new_in(shared);
        put_name(&mut flat, file);
        bep7::put_idx(&mut flat, 1);
        put_name(&mut flat, member);
        flat.resize(NAME + IDX + FILE_MEMBER, 0);
        let entry = bep7::EntrySource::FileFlat(&flat);
        let mut sections: [&[bep7::EntrySource<'_, '_>]; SECTIONS] = [&[]; SECTIONS];
        sections[FILES] = core::slice::from_ref(&entry);
        let (mut bytes, _) = with alloc = shared.local() {
            bep7::encode_page_from_sources(1, 0, bep7::PAGE_FLAG_COMPACT, Some(&tasks), sections, shared).require("file page")
        };
        let sealed = Sealed::hashed(content_key(&bytes), &bytes).require("sealed");
        let page = VerifiedPage::open(sealed, 0, 1).require("valid");
        assert!(page.try_file_members(member, Some(&tasks)).require("missing").is_none());
        let _retired = tasks.tombstone(member).require("retired");
        assert!(page.try_file_members(file, Some(&tasks)).require("historical").is_some());
        let at = page.start(0) + 2 * IDX;
        bytes[at..at + IDX].copy_from_slice(&u32::MAX.to_le_bytes());
        let sealed = Sealed::hashed(content_key(&bytes), &bytes).require("sealed");
        let page = VerifiedPage::open(sealed, 0, 1).require("external table");
        assert!(matches!(page.try_file_members(file, Some(&tasks)), Err(PagesError::Count { .. })));
        bytes[at + IDX] = 2;
        let sealed = Sealed::hashed(content_key(&bytes), &bytes).require("sealed");
        assert!(matches!(VerifiedPage::open(sealed, 0, 1), Err(PagesError::Tag { .. })));

        // An explicit empty plan still belongs to this file.
        bytes.truncate(at);
        bytes[at - IDX..at].copy_from_slice(&0u32.to_le_bytes());
        bytes[HEAD_V7 + IDX..HEAD_V7 + 2 * IDX].copy_from_slice(&u32::try_from(at).require("small page").to_le_bytes());
        let sealed = Sealed::hashed(content_key(&bytes), &bytes).require("sealed");
        let page = VerifiedPage::open(sealed, 0, 1).require("empty plan");
        assert!(page.has_file_with_tasks(file, Some(&tasks)));
        assert_eq!(page.try_file_members(file, Some(&tasks)), Ok(Some(&[][..])));
    }

    #[test]
    fn compact_ids_cannot_wrap_back_to_task_zero() {
        let ids = StoredTaskIds::delta(&[255, 255, 255, 255, 15, 0], 2);
        assert_eq!(ids.get(0), Some(u32::MAX));
        assert_eq!(ids.get(1), None);
    }

    #[test]
    fn a_cut_field_cannot_select_dictionary_entry_zero() {
        assert_eq!(word(&[1, 0, 0, 0, 9]), 1);
        assert_eq!(fixed::<4>(&[1, 0]), None);
        assert_eq!(word(&[1, 0]), u32::MAX);
    }

    #[test]
    fn an_unknown_kind_cannot_alias_units() {
        assert_eq!(name(&[0u8; 1 + super::ID]), None);
        assert_eq!(name(&[Kind::Units.wire_byte()]), None);
    }

    fn malformed_phase_lookup(compact: bool) {
        let alloc = blaze_own::testing::heap().shared();
        let wanted = Name::new(Kind::Units, ContentId([0; ID]));
        let absent = Name::new(Kind::Units, ContentId([1; ID]));
        let mut table = TaskTable::new_in(alloc);
        let task = table.intern(wanted).require("task");
        let tasks = compact.then_some(&table);
        let names = usize::from(!compact);
        let body = bep7::body_start_v7(1, names, 0, 1).require("single entry");
        for section in [OWED_TASKS, ROWS] {
            let at = if section == ROWS { 8 } else { 4 };
            for truncated in [true, false] {
                let size = if truncated {
                    at + 2
                } else if section == ROWS {
                    ROW_FIXED_V7 + usize::from(compact) * IDX
                } else {
                    15
                };
                let mut bytes = SVec::new_in(alloc);
                bytes.extend_from_slice(PAGE_MAGIC);
                bytes.push(1);
                bep7::put_idx(&mut bytes, 0);
                bytes.push(if compact { bep7::PAGE_FLAG_COMPACT } else { 0 });
                bep7::put_u32(&mut bytes, names).require("name count");
                bep7::put_idx(&mut bytes, 0);
                bep7::put_idx(&mut bytes, 1);
                for s in 0..SECTIONS {
                    bep7::put_idx(&mut bytes, u32::from(s == section));
                }
                bep7::put_u32(&mut bytes, body).require("entry start");
                bep7::put_u32(&mut bytes, body + size).require("entry end");
                if !compact {
                    put_name(&mut bytes, wanted);
                }
                bytes.extend_from_slice(&[0; ID]);
                bep7::put_idx(&mut bytes, if compact { task.0 } else { 0 });
                bytes.resize(body + size, 0);
                if !truncated {
                    bytes[body + at] = u8::MAX;
                }
                let sealed = Sealed::hashed(content_key(&bytes), &bytes).require("sealed page");
                let page = VerifiedPage::open(sealed, 0, 1).require("head is valid");
                let lookup = |name| {
                    if section == ROWS {
                        page.try_row(name, tasks).map(|row| row.map(|r| r.facts.phase))
                    } else {
                        page.try_owed_task(name, tasks).map(|plan| plan.map(|p| p.phase))
                    }
                };
                assert_eq!(lookup(absent), Ok(None));
                let whole = match tasks {
                    Some(t) => VerifiedPage::open_whole_compact(sealed, 0, 1, t),
                    None => VerifiedPage::open_whole(sealed, 0, 1),
                };
                if truncated {
                    assert!(matches!(lookup(wanted), Err(PagesError::Short { .. })));
                    assert!(matches!(whole, Err(PagesError::Short { .. })));
                } else {
                    assert!(matches!(lookup(wanted), Err(PagesError::Tag { byte: u8::MAX, .. })));
                    assert!(matches!(whole, Err(PagesError::Tag { byte: u8::MAX, .. })));
                    if section == ROWS {
                        if compact {
                            assert!(page.row_with_tasks(wanted, &table).is_none());
                        } else {
                            assert!(page.row(wanted).is_none());
                        }
                    } else if compact {
                        assert!(page.owed_task_with_tasks(wanted, &table).is_none());
                    } else {
                        assert!(page.owed_task(wanted).is_none());
                    }
                }
            }
        }
    }

    #[test]
    fn compact_lookup_refuses_a_malformed_phase() {
        malformed_phase_lookup(true);
    }

    #[test]
    fn self_contained_lookup_refuses_a_malformed_phase() {
        malformed_phase_lookup(false);
    }

    #[test]
    fn try_row_refuses_short_tail_clamped_reads_and_corrupt_interior_offset() {
        let alloc = blaze_own::testing::heap().shared();
        let wanted = Name::new(Kind::Units, ContentId([0; ID]));
        let other = Name::new(Kind::Units, ContentId([1; ID]));
        let build_single_row = |size: usize, declare_one_read: bool| {
            let body = bep7::body_start_v7(1, 1, 0, 1).require("single entry");
            let mut bytes = SVec::new_in(alloc);
            bytes.extend_from_slice(PAGE_MAGIC);
            bytes.push(1);
            bep7::put_idx(&mut bytes, 0);
            bytes.push(0);
            bep7::put_idx(&mut bytes, 1);
            bep7::put_idx(&mut bytes, 0);
            bep7::put_idx(&mut bytes, 1);
            for s in 0..SECTIONS {
                bep7::put_idx(&mut bytes, u32::from(s == ROWS));
            }
            bep7::put_u32(&mut bytes, body).require("start");
            bep7::put_u32(&mut bytes, body + size).require("end");
            put_name(&mut bytes, wanted);
            bytes.extend_from_slice(&[0; ID]);
            bytes.resize(body + size, 0);
            if declare_one_read {
                let off = body + ROW_FIXED_V7 - 4;
                bytes[off..off + 4].copy_from_slice(&1u32.to_le_bytes());
            }
            bytes
        };

        // 1. Row truncated immediately after `flags` (before `definitions` / `observations`).
        let short_after_flags = build_single_row(ROW_FIXED_V7 - 8, false);
        let sealed = Sealed::hashed(content_key(&short_after_flags), &short_after_flags).require("sealed");
        let page = VerifiedPage::open(sealed, 0, 1).require("head valid");
        assert!(matches!(page.try_row(wanted, None), Err(PagesError::Short { .. })));

        // The byte count fits, but the sole position points past the reads.
        let mut bad_index = build_single_row(ROW_FIXED_V7 + READ_V7_FULL + IDX, true);
        let start = bep7::body_start_v7(1, 1, 0, 1).require("single entry");
        bad_index[start + ROW_FIXED_V7 - 9] = INDEXED;
        bad_index[start + ROW_FIXED_V7 + READ_V7_FULL] = 1;
        let sealed = Sealed::hashed(content_key(&bad_index), &bad_index).require("sealed");
        let page = VerifiedPage::open(sealed, 0, 1).require("head valid");
        assert!(matches!(page.try_owned_row(wanted, None, alloc), Err(PagesError::Unsorted { .. })));

        // 2. Row declaring 1 read with 0 read bytes must fail closed, never clamp to 0 reads.
        let missing_read = build_single_row(ROW_FIXED_V7, true);
        let sealed = Sealed::hashed(content_key(&missing_read), &missing_read).require("sealed");
        let page = VerifiedPage::open(sealed, 0, 1).require("head valid");
        assert!(matches!(page.try_row(wanted, None), Err(PagesError::Short { .. })));

        // 2b. Compact global-delta row declaring 1 read with 0 varint bytes must fail closed too.
        let mut table = TaskTable::new_in(alloc);
        let task = table.intern(wanted).require("task");
        let compact_body = bep7::body_start_v7(1, 0, 0, 1).require("single compact entry");
        let compact_size = ROW_FIXED_V7 + IDX;
        let mut compact_missing_read = SVec::new_in(alloc);
        compact_missing_read.extend_from_slice(PAGE_MAGIC);
        compact_missing_read.push(1);
        bep7::put_idx(&mut compact_missing_read, 0);
        compact_missing_read.push(bep7::PAGE_FLAG_COMPACT);
        bep7::put_idx(&mut compact_missing_read, 0);
        bep7::put_idx(&mut compact_missing_read, 0);
        bep7::put_idx(&mut compact_missing_read, 1);
        for s in 0..SECTIONS {
            bep7::put_idx(&mut compact_missing_read, u32::from(s == ROWS));
        }
        bep7::put_u32(&mut compact_missing_read, compact_body).require("start");
        bep7::put_u32(&mut compact_missing_read, compact_body + compact_size).require("end");
        compact_missing_read.extend_from_slice(&[0; ID]);
        bep7::put_idx(&mut compact_missing_read, task.0);
        compact_missing_read.resize(compact_body + compact_size, 0);
        let obs_off = compact_body + ROW_FIXED_V7 - 4;
        compact_missing_read[obs_off..obs_off + 4].copy_from_slice(&1u32.to_le_bytes());
        let sealed = Sealed::hashed(content_key(&compact_missing_read), &compact_missing_read).require("sealed");
        let page = VerifiedPage::open(sealed, 0, 1).require("head valid");
        assert!(matches!(page.try_row(wanted, Some(&table)), Err(PagesError::Short { .. })));

        // A byte count alone cannot prove a complete varint or a valid cell.
        compact_missing_read.push(0x80);
        compact_missing_read[compact_body + ROW_FIXED_V7] = 1;
        let len = u32::try_from(compact_missing_read.len()).require("small page");
        compact_missing_read[HEAD_V7 + IDX..HEAD_V7 + 2 * IDX].copy_from_slice(&len.to_le_bytes());
        for (byte, expected_short) in [(0x80, true), (0, false)] {
            compact_missing_read[compact_body + compact_size] = byte;
            let sealed = Sealed::hashed(content_key(&compact_missing_read), &compact_missing_read).require("sealed");
            let page = VerifiedPage::open(sealed, 0, 1).require("head valid");
            if expected_short {
                assert!(matches!(page.try_row(wanted, Some(&table)), Err(PagesError::Short { .. })));
            } else {
                assert!(matches!(page.try_row(wanted, Some(&table)), Err(PagesError::Count { .. })));
            }
        }

        // Definition lookup must never binary-search a duplicate key.
        compact_missing_read.resize(compact_body + compact_size + 2 * DEFINE_V8_COMPACT, 0);
        compact_missing_read[obs_off] = 0;
        compact_missing_read[obs_off - IDX] = 2;
        compact_missing_read[compact_body + ROW_FIXED_V7] = 0;
        let len = u32::try_from(compact_missing_read.len()).require("small page");
        compact_missing_read[HEAD_V7 + IDX..HEAD_V7 + 2 * IDX].copy_from_slice(&len.to_le_bytes());
        let sealed = Sealed::hashed(content_key(&compact_missing_read), &compact_missing_read).require("sealed");
        assert!(matches!(VerifiedPage::open(sealed, 0, 1), Err(PagesError::Unsorted { .. })));
        compact_missing_read[compact_body + ROW_FIXED_V7 + DEFINE_V8_COMPACT] = 1;
        let sealed = Sealed::hashed(content_key(&compact_missing_read), &compact_missing_read).require("sealed");
        let page = VerifiedPage::open(sealed, 0, 1).require("unique definitions");
        let fail = blaze_own::testing::FailAt::at(alloc, 0);
        let erased = blaze_own::Erased::new(&fail);
        assert!(matches!(
            page.try_owned_row(wanted, Some(&table), erased.shared()),
            Err(PagesError::Refused { field: "row definitions", .. }),
        ));
        let row = page.try_owned_row(wanted, Some(&table), erased.shared()).require("retry").require("row");
        assert_eq!(row.defines.len(), 2);
        assert_eq!(
            page.try_row_define_of_with_tasks(wanted, Cell([0; CELL]), Some(&table)),
            Ok(Some((ContentId([0; ID]), Gen(0)))),
        );

        // 3. Both admission and lazy lookup reject a corrupt interior start.
        let body = bep7::body_start_v7(2, 2, 0, 1).require("two entries");
        let total = body + 2 * ROW_FIXED_V7;
        let mut bad_offset = SVec::new_in(alloc);
        bad_offset.extend_from_slice(PAGE_MAGIC);
        bad_offset.push(1);
        bep7::put_idx(&mut bad_offset, 0);
        bad_offset.push(0);
        bep7::put_idx(&mut bad_offset, 2);
        bep7::put_idx(&mut bad_offset, 0);
        bep7::put_idx(&mut bad_offset, 1);
        for s in 0..SECTIONS {
            bep7::put_idx(&mut bad_offset, if s == ROWS { 2 } else { 0 });
        }
        bep7::put_u32(&mut bad_offset, body).require("start 0");
        bep7::put_u32(&mut bad_offset, total + 16).require("corrupt interior start 1");
        bep7::put_u32(&mut bad_offset, total).require("end");
        put_name(&mut bad_offset, wanted);
        put_name(&mut bad_offset, other);
        bad_offset.extend_from_slice(&[0; ID]);
        bad_offset.resize(total, 0);
        let sealed = Sealed::hashed(content_key(&bad_offset), &bad_offset).require("sealed");
        assert!(matches!(VerifiedPage::open(sealed, 0, 1), Err(PagesError::Starts { .. })));
        let page = VerifiedPage::open_head(sealed, 0, 1).require("head valid");
        assert!(matches!(page.try_row(wanted, None), Err(PagesError::Starts { .. })));
    }
}
