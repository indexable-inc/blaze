//! The segment kinds (lib.rs, "The form"; plans and findings in the run's bytes, owed cells in
//! the cells segment's): each a builder that writes its bytes from sorted
//! columns, and a view over `&[u8]` that checks its bounds once at open and then reads every
//! field in place, infallibly.

use blaze_drive::cells::Cell;
use blaze_drive::key::{Key, Kind, Name};
use blaze_id::ContentId;
use blaze_own::{Alloc, DropWith, LenIdx, LinearGuard, cap::Vec};

use crate::bytes::{arr, filter_has, filter_set, filter_words, hash, len64, packed_bytes, put_u16, put_u32, put_u64, search_u32, u16_at, u32_at, u64_at, unpack};
use crate::{AnswerError, CellDigest, CellNo, DIGEST_BYTES, FORMAT, Flags, MAX_ROWS_PER_SEGMENT, MAX_TASKS, Plant, SEGMENT_MAGIC, Serial, TaskId};

/// What a segment holds. Discriminants are the form's.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[repr(u8)]
pub enum SegmentKind {
    /// Names and cell ids a request first named, with their dense ids.
    Dict = 1,
    /// The rows a request made or re-made, and the tasks it retired.
    Rows = 2,
    /// The cells that moved in a request, with that request's serial.
    Cells = 3,
    /// A run of signed reverse entries (cell, reader, +1 or -1).
    Run = 4,
    /// The file plans: a run of (a file's task id, a task its plan lists, +1 or -1), in the run's
    /// bytes.
    Plans = 5,
    /// The rows with findings: a run of (0, a task with findings or failed, +1 or -1).
    Findings = 6,
    /// The owed tasks, whole: the newest such segment is the answer's set (one per root).
    Owed = 7,
    /// The owed cells, whole, each with the request it moved in, in the cells segment's bytes: the
    /// newest such segment is the answer's set (one per root).
    OwedCells = 8,
}

impl SegmentKind {
    pub(crate) const fn as_u8(self) -> u8 {
        match self {
            Self::Dict => 1,
            Self::Rows => 2,
            Self::Cells => 3,
            Self::Run => 4,
            Self::Plans => 5,
            Self::Findings => 6,
            Self::Owed => 7,
            Self::OwedCells => 8,
        }
    }

    pub fn from_u8(byte: u8) -> Option<SegmentKind> {
        match byte {
            1 => Some(SegmentKind::Dict),
            2 => Some(SegmentKind::Rows),
            3 => Some(SegmentKind::Cells),
            4 => Some(SegmentKind::Run),
            5 => Some(SegmentKind::Plans),
            6 => Some(SegmentKind::Findings),
            7 => Some(SegmentKind::Owed),
            8 => Some(SegmentKind::OwedCells),
            _ => None,
        }
    }

    /// A kind whose segments are runs of signed entries, counted against [`crate::MAX_RUNS`].
    pub fn is_run(self) -> bool {
        matches!(self, SegmentKind::Run | SegmentKind::Plans | SegmentKind::Findings)
    }

    /// A kind whose newest segment is the whole set: a new one replaces the last's in the root.
    pub fn is_whole(self) -> bool {
        matches!(self, SegmentKind::Owed | SegmentKind::OwedCells)
    }
}

/// The head every segment starts with.
pub(crate) const HEAD: usize = 24;
const DICT_HEAD: usize = HEAD + 24;
const ROWS_HEAD: usize = HEAD + 16;
const CELLS_HEAD: usize = HEAD + 4;
const RUN_HEAD: usize = HEAD + 8;
const IDS_HEAD: usize = HEAD + 4;
/// Bit 31 of a run entry: the entry is -1.
const MINUS: u32 = 1 << 31;

fn put_head(out: &mut Vec<u8>, kind: SegmentKind, serial: Serial) using alloc: Alloc<'_> {
    out.extend_from_slice(&SEGMENT_MAGIC);
    put_u32(out, FORMAT);
    // Kind and seven zero bytes: the serial at 16, eight-aligned, the head 24 B (`HEAD`).
    out.extend_from_slice(&[kind.as_u8(), 0, 0, 0, 0, 0, 0, 0]);
    put_u64(out, serial.0);
}

/// The segment's serial, once its head is this form's and of `kind`, with room for `fixed`.
fn check_head(bytes: &[u8], kind: SegmentKind, fixed: usize, segment: u32) -> Result<Serial, AnswerError> {
    if bytes.len() < fixed {
        return Err(AnswerError::SegmentSize { segment, section: "head" });
    }
    if !bytes.starts_with(&SEGMENT_MAGIC) {
        return Err(AnswerError::Magic { segment });
    }
    let format = u32_at(bytes, 4);
    if format != FORMAT {
        return Err(AnswerError::Format { segment, found: format });
    }
    let found = *bytes.get(8).ok_or(AnswerError::SegmentSize { segment, section: "head" })?;
    if found != kind.as_u8() {
        return Err(AnswerError::SegmentKind { segment, found });
    }
    if bytes.get(9..16) != Some([0; 7].as_slice()) {
        return Err(AnswerError::Bounds { segment, section: "reserved head bytes", at: 9 });
    }
    Ok(Serial(u64_at(bytes, 16)))
}

fn task_hash(kind: u8, subject: &[u8]) -> u64 {
    hash(&[&[kind], subject])
}

fn cell_hash(definer: u32, cell: &[u8]) -> u64 {
    hash(&[&definer.to_le_bytes(), cell])
}

fn count(bytes: &[u8], at: usize) -> usize {
    u32_at(bytes, at).to_usize()
}

fn row_read_count(meta: u32) -> usize {
    (meta & 0x00FF_FFFF).to_usize()
}

// A constant read list stores only its base, even for 2^24 - 1 reads.
fn add_reads(total: usize, meta: u32) -> Result<usize, AnswerError> {
    total.checked_add(row_read_count(meta)).ok_or(AnswerError::Cap {
        what: "reads a segment",
        cap: len64(usize::MAX),
    })
}

/// Check deltas before adding the base. Constant lists and bit widths that
/// cannot cross the limit need no per-read work.
fn reads_fit(bytes: &[u8], meta: u32, limit: u32) -> bool {
    let n = row_read_count(meta);
    let width = meta >> 24;
    let base = u32_at(bytes, 0);
    if n == 0 || u64::from(base) + (1u64 << width) <= u64::from(limit) {
        return true;
    }
    base < limit && (0..n).all(|i| unpack(bytes, i, 0, width) < limit - base)
}

// ---------------------------------------------------------------------------------------------
// The dictionary.

/// A request's new names and cell ids, in id order from `first_task` and `first_cell`.
#[blaze::linear]
pub(crate) struct DictBuilder {
    pub(crate) first_task: u32,
    pub(crate) first_cell: u32,
    kinds: Vec<u8>,
    subjects: Vec<[u8; 32]>,
    definers: Vec<u32>,
    cells: Vec<[u8; 16]>,
}

impl<'a> DropWith<Alloc<'a>> for DictBuilder {
    fn drop_with(self, alloc: Alloc<'a>) {
        self.kinds.drop_with(alloc);
        self.subjects.drop_with(alloc);
        self.definers.drop_with(alloc);
        self.cells.drop_with(alloc);
    }
}

impl DictBuilder {
    pub(crate) fn new(first_task: u32, first_cell: u32) -> DictBuilder {
        DictBuilder { first_task, first_cell, kinds: Vec::new(), subjects: Vec::new(), definers: Vec::new(), cells: Vec::new() }
    }

    pub(crate) fn tasks(&self) -> u32 {
        u32::try_from(self.kinds.len()).unwrap_or(u32::MAX)
    }

    pub(crate) fn cells(&self) -> u32 {
        u32::try_from(self.cells.len()).unwrap_or(u32::MAX)
    }

    pub(crate) fn push_task(&mut self, name: Name) using alloc: Alloc<'_> {
        self.kinds.push(name.kind.wire_byte());
        self.subjects.push(name.subject.0);
    }

    pub(crate) fn name(&self, task: TaskId) -> Option<Name> {
        let local = task.0.checked_sub(self.first_task)?.to_usize();
        let kind = Kind::from_u8(*self.kinds.get(local)?)?;
        Some(Name { kind, subject: ContentId(*self.subjects.get(local)?) })
    }

    pub(crate) fn push_cell(&mut self, definer: TaskId, cell: Cell) using alloc: Alloc<'_> {
        self.definers.push(definer.0);
        self.cells.push(cell.0);
    }

    /// The definer of the builder's `local`th cell.
    pub(crate) fn definer(&self, local: usize) -> Option<TaskId> {
        self.definers.get(local).copied().map(TaskId)
    }

    /// A compacted dictionary can exceed a single allocation on 32-bit hosts
    /// even when each source segment fits. Check before copying its columns.
    pub(crate) fn check_size(tasks: u32, cells: u32) -> Result<(), AnswerError> {
        if usize::BITS == 32 {
            let cap = AnswerError::Cap { what: "dictionary bytes", cap: u64::from(u32::MAX >> 1) };
            let n = tasks.to_usize();
            let m = cells.to_usize();
            if dict_layout(n, filter_words(n), m, filter_words(m)).is_none() {
                return Err(cap);
            }
        }
        Ok(())
    }

    pub(crate) fn encode(&self, serial: Serial) -> Vec<u8> using alloc: Alloc<'_> {
        let (n, m) = (self.kinds.len(), self.cells.len());
        let (tw, cw) = (filter_words(n), filter_words(m));
        // Commit checks the full layout before encoding. Limit speculative
        // reservation to the first MiB even for a large in-memory dictionary.
        let mut out = LinearGuard::new(Vec::new(), |v: Vec<u8>| v.drop_with(alloc));
        if let Some([.., size]) = dict_layout(n, tw, m, cw) {
            out.reserve(size.min(1 << 20));
        }
        put_head(&mut out, SegmentKind::Dict, serial);
        let (tasks, cells) = (self.tasks(), self.cells());
        let task_words = u32::try_from(tw).unwrap_or(u32::MAX);
        let cell_words = u32::try_from(cw).unwrap_or(u32::MAX);
        for v in [self.first_task, tasks, task_words, self.first_cell, cells, cell_words] {
            put_u32(&mut out, v);
        }
        out.extend_from_slice(&self.kinds);
        for subject in self.subjects.iter() {
            out.extend_from_slice(subject);
        }
        let mut sorted = LinearGuard::new(
            Vec::with_capacity(n.max(m).min(1 << 18)),
            |v: Vec<u32>| v.drop_with(alloc),
        );
        sorted.extend_from_iter(0..tasks);
        sorted.sort_unstable_by(|&a, &b| {
            let key = |i: u32| (self.kinds.get(i.to_usize()), self.subjects.get(i.to_usize()));
            key(a).cmp(&key(b))
        });
        for local in sorted.iter() {
            put_u32(&mut out, *local);
        }
        let mut filter = LinearGuard::new(
            Vec::from_elem(0, tw),
            |v: Vec<u64>| v.drop_with(alloc),
        );
        for (&tag, bytes) in self.kinds.iter().zip(self.subjects.iter()) {
            filter_set(&mut filter, task_hash(tag, bytes));
        }
        for word in filter.iter() {
            put_u64(&mut out, *word);
        }
        for definer in self.definers.iter() {
            put_u32(&mut out, *definer);
        }
        for cell in self.cells.iter() {
            out.extend_from_slice(cell);
        }
        sorted.clear();
        sorted.extend_from_iter(0..cells);
        sorted.sort_unstable_by(|&a, &b| {
            let key = |i: u32| (self.definers.get(i.to_usize()), self.cells.get(i.to_usize()));
            key(a).cmp(&key(b))
        });
        for local in sorted.iter() {
            put_u32(&mut out, *local);
        }
        filter.clear();
        filter.resize(cw, 0);
        for (&tag, bytes) in self.definers.iter().zip(self.cells.iter()) {
            filter_set(&mut filter, cell_hash(tag, bytes));
        }
        for word in filter.iter() {
            put_u64(&mut out, *word);
        }
        LinearGuard::dismiss(out)
    }
}

/// Where each dictionary column starts, and the end: kind, subject, sorted, filter, definer,
/// cell, cell sorted, cell filter.
fn dict_layout(n: usize, tw: usize, m: usize, cw: usize) -> Option<[usize; 9]> {
    column_layout(DICT_HEAD, &[(n, 1), (n, 32), (n, 4), (tw, 8), (m, 4), (m, 16), (m, 4), (cw, 8)])
}

fn column_layout<const N: usize>(head: usize, columns: &[(usize, usize)]) -> Option<[usize; N]> {
    let mut at = [0usize; N];
    let (first, ends) = at.split_first_mut()?;
    if ends.len() != columns.len() {
        return None;
    }
    *first = head;
    let mut end = head;
    for (slot, &(count, width)) in ends.iter_mut().zip(columns.iter()) {
        end = end.checked_add(count.checked_mul(width)?)?;
        *slot = end;
    }
    if isize::try_from(end).is_err() {
        return None;
    }
    Some(at)
}

/// One dictionary segment read in place: tasks `first_task..first_task + tasks` and cells
/// `first_cell..first_cell + cells`, each with its key, and the sorted runs a lookup walks.
#[derive(Clone, Copy)]
pub struct DictView<'a> {
    bytes: &'a [u8],
    subjects: usize,
    task_order: usize,
    task_filter: usize,
    definers: usize,
    selectors: usize,
    cell_order: usize,
    cell_filter: usize,
    pub(crate) first_task: u32,
    pub(crate) tasks: u32,
    pub(crate) first_cell: u32,
    pub(crate) cells: u32,
}

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<DictView<'static>>() == 88);

impl<'a> DictView<'a> {
    pub(crate) fn open(bytes: &'a [u8], segment: u32) -> Result<DictView<'a>, AnswerError> {
        check_head(bytes, SegmentKind::Dict, DICT_HEAD, segment)?;
        let (first_task, tasks, tw) = (u32_at(bytes, HEAD), u32_at(bytes, HEAD + 4), count(bytes, HEAD + 8));
        let (first_cell, cells, cw) = (u32_at(bytes, HEAD + 12), u32_at(bytes, HEAD + 16), count(bytes, HEAD + 20));
        let n = tasks.to_usize();
        let m = cells.to_usize();
        if tw != filter_words(n) || cw != filter_words(m) {
            return Err(AnswerError::SegmentSize { segment, section: "filters" });
        }
        let [kinds, subjects, task_order, task_filter, definers, selectors, cell_order, cell_filter, end_offset] =
            dict_layout(n, tw, m, cw).ok_or(AnswerError::SegmentSize { segment, section: "columns" })?;
        if end_offset != bytes.len() {
            return Err(AnswerError::SegmentSize { segment, section: "columns" });
        }
        let end = u64::from(first_task) + u64::from(tasks);
        if end > u64::from(MAX_TASKS) || u64::from(first_cell) + u64::from(cells) > u64::from(u32::MAX) {
            return Err(AnswerError::Bounds { segment, section: "id ranges", at: 0 });
        }
        for local in 0..n {
            if bytes.get(kinds + local).copied().and_then(Kind::from_u8).is_none() {
                return Err(AnswerError::Bounds { segment, section: "task kinds", at: local });
            }
            if count(bytes, task_order + 4 * local) >= n {
                return Err(AnswerError::Bounds { segment, section: "task sorted", at: local });
            }
        }
        for local in 0..m {
            if u64::from(u32_at(bytes, definers + 4 * local)) >= end {
                return Err(AnswerError::Bounds { segment, section: "cell definers", at: local });
            }
            if count(bytes, cell_order + 4 * local) >= m {
                return Err(AnswerError::Bounds { segment, section: "cell sorted", at: local });
            }
        }
        Ok(DictView {
            bytes, subjects, task_order, task_filter, definers, selectors, cell_order, cell_filter,
            first_task, tasks, first_cell, cells,
        })
    }

    fn task_words(&self) -> usize {
        (self.definers - self.task_filter) / 8
    }

    fn cell_words(&self) -> usize {
        (self.bytes.len() - self.cell_filter) / 8
    }

    fn task_key(&self, local: usize) -> Option<(u8, &'a [u8])> {
        if local >= self.tasks.to_usize() {
            return None;
        }
        let start = self.subjects + 32 * local;
        Some((*self.bytes.get(DICT_HEAD + local)?, self.bytes.get(start..start + 32)?))
    }

    fn cell_key(&self, local: usize) -> Option<(u32, &'a [u8])> {
        if local >= self.cells.to_usize() {
            return None;
        }
        let start = self.selectors + 16 * local;
        Some((u32_at(self.bytes, self.definers + 4 * local), self.bytes.get(start..start + 16)?))
    }

    /// The name of the segment's `local`th task.
    pub(crate) fn name(&self, local: usize) -> Option<Name> {
        let (kind, subject) = self.task_key(local)?;
        Some(Name { kind: Kind::from_u8(kind)?, subject: ContentId(arr(subject, 0)) })
    }

    /// The definer and cell of the segment's `local`th cell.
    pub(crate) fn cell(&self, local: usize) -> Option<(TaskId, Cell)> {
        let (definer, cell) = self.cell_key(local)?;
        Some((TaskId(definer), Cell(arr(cell, 0))))
    }

    /// The id of `name`, when this segment gave it.
    pub(crate) fn find_task(&self, name: &Name) -> Option<TaskId> {
        let key = (name.kind.wire_byte(), name.subject.0.as_slice());
        if !filter_has(self.bytes, self.task_filter, self.task_words(), task_hash(key.0, key.1)) {
            return None;
        }
        let n = self.tasks.to_usize();
        let (mut lo, mut hi) = (0, n);
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            let local = u32_at(self.bytes, self.task_order + 4 * mid);
            match self.task_key(local.to_usize())?.cmp(&key) {
                core::cmp::Ordering::Less => lo = mid + 1,
                core::cmp::Ordering::Greater => hi = mid,
                core::cmp::Ordering::Equal => return Some(TaskId(self.first_task + local)),
            }
        }
        None
    }

    /// The number of `(definer, cell)`, when this segment gave it.
    pub(crate) fn find_cell(&self, definer: TaskId, cell: &Cell) -> Option<CellNo> {
        let key = (definer.0, cell.0.as_slice());
        if !filter_has(self.bytes, self.cell_filter, self.cell_words(), cell_hash(key.0, key.1)) {
            return None;
        }
        let m = self.cells.to_usize();
        let (mut lo, mut hi) = (0, m);
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            let local = u32_at(self.bytes, self.cell_order + 4 * mid);
            match self.cell_key(local.to_usize())?.cmp(&key) {
                core::cmp::Ordering::Less => lo = mid + 1,
                core::cmp::Ordering::Greater => hi = mid,
                core::cmp::Ordering::Equal => return Some(CellNo(self.first_cell + local)),
            }
        }
        None
    }

    pub(crate) fn verify(&self, segment: u32) -> Result<(), AnswerError> {
        let tasks = self.tasks.to_usize();
        let cells = self.cells.to_usize();
        for local in 0..tasks {
            let (kind, subject) = self.task_key(local).ok_or(AnswerError::Bounds { segment, section: "task key", at: local })?;
            if !filter_has(self.bytes, self.task_filter, self.task_words(), task_hash(kind, subject)) {
                return Err(AnswerError::FilterMissing { segment, section: "task", at: local });
            }
        }
        for local in 0..cells {
            let (definer, selector) = self.cell_key(local).ok_or(AnswerError::Bounds { segment, section: "cell key", at: local })?;
            if !filter_has(self.bytes, self.cell_filter, self.cell_words(), cell_hash(definer, selector)) {
                return Err(AnswerError::FilterMissing { segment, section: "cell", at: local });
            }
        }
        for mid in 1..tasks {
            let (a, b) = (count(self.bytes, self.task_order + 4 * (mid - 1)), count(self.bytes, self.task_order + 4 * mid));
            let left = self.task_key(a).ok_or(AnswerError::Bounds { segment, section: "task key", at: a })?;
            let right = self.task_key(b).ok_or(AnswerError::Bounds { segment, section: "task key", at: b })?;
            if left >= right {
                return Err(AnswerError::Unsorted { segment, section: "task sorted", at: mid });
            }
        }
        for mid in 1..cells {
            let (a, b) = (count(self.bytes, self.cell_order + 4 * (mid - 1)), count(self.bytes, self.cell_order + 4 * mid));
            let left = self.cell_key(a).ok_or(AnswerError::Bounds { segment, section: "cell key", at: a })?;
            let right = self.cell_key(b).ok_or(AnswerError::Bounds { segment, section: "cell key", at: b })?;
            if left >= right {
                return Err(AnswerError::Unsorted { segment, section: "cell sorted", at: mid });
            }
        }
        Ok(())
    }
}

#[cfg(test)]
#[test]
fn a_dictionary_filter_cannot_hide_a_stored_task() {
    let alloc = blaze_own::testing::heap().alloc();
    let mut dict = LinearGuard::new(DictBuilder::new(0, 0), |d: DictBuilder| d.drop_with(alloc));
    let name = Name { kind: Kind::FileItems, subject: ContentId([9; 32]) };
    let bytes = with (alloc = alloc) {
        dict.push_task(name);
        dict.encode(Serial(1))
    };
    let mut bytes = LinearGuard::new(bytes, |v: Vec<u8>| v.drop_with(alloc));
    let at = crate::must_some(dict_layout(1, filter_words(1), 0, filter_words(0)), "dictionary layout");
    bytes[at[3]..at[4]].fill(0);
    let view = crate::must_ok(DictView::open(&bytes, 0), "the directory bounds are intact");
    assert_eq!(view.verify(0), Err(AnswerError::FilterMissing { segment: 0, section: "task", at: 0 }));
}

// ---------------------------------------------------------------------------------------------
// Rows.

pub(crate) fn valid_flags(flags: Flags, reads: usize, defines: usize) -> bool {
    flags.0 & !(Flags::FAILED | Flags::OWED | Flags::INLINE | Flags::UNMADE) == 0
        && (flags.0 & Flags::UNMADE == 0 || (flags.0 & Flags::OWED != 0 && reads == 0))
        && (flags.0 & (Flags::UNMADE | Flags::FAILED) == 0 || defines == 0)
}

/// A row's fixed and cold fields, as a builder takes them.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct RowHead {
    pub(crate) serial: u64,
    pub(crate) task: u32,
    pub(crate) file: u32,
    pub(crate) findings: u32,
    pub(crate) wave: u16,
    pub(crate) stage: u8,
    pub(crate) flags: u8,
    pub(crate) key: [u8; 32],
    pub(crate) out: [u8; 32],
    pub(crate) source: [u8; 32],
    pub(crate) record: [u8; 32],
}

struct RowRec {
    head: RowHead,
    reads_at: usize,
    defines: (usize, usize),
    meta: u32,
}

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<RowRec>() == 184);

impl RowRec {
    fn read_bytes(&self) -> usize {
        4 + packed_bytes(row_read_count(self.meta), self.meta >> 24)
    }
}

/// A segment's rows and tombstones before they are written, in any order.
#[blaze::linear]
pub(crate) struct RowsBuilder {
    recs: Vec<RowRec>,
    reads: Vec<u8>,
    defines: Vec<(u32, [u8; DIGEST_BYTES])>,
    tombs: Vec<u32>,
}

impl<'a> DropWith<Alloc<'a>> for RowsBuilder {
    fn drop_with(self, alloc: Alloc<'a>) {
        self.recs.drop_with(alloc);
        self.reads.drop_with(alloc);
        self.defines.drop_with(alloc);
        self.tombs.drop_with(alloc);
    }
}

impl RowsBuilder {
    pub(crate) fn new() -> RowsBuilder {
        RowsBuilder { recs: Vec::new(), reads: Vec::new(), defines: Vec::new(), tombs: Vec::new() }
    }

    pub(crate) fn is_empty(&self) -> bool {
        self.recs.is_empty() && self.tombs.is_empty()
    }

    /// One row: its reads as packed (`meta` its count and width, `reads` its base and bits) and
    /// its defines sorted by cell.
    pub(crate) fn push(&mut self, head: RowHead, meta: u32, reads: &[u8], defines: impl Iterator<Item = (u32, [u8; DIGEST_BYTES])>) using alloc: Alloc<'_> {
        let r0 = self.reads.len();
        self.reads.extend_from_slice(reads);
        let d0 = self.defines.len();
        self.defines.extend_from_iter(defines);
        self.recs.push(RowRec { head, reads_at: r0, defines: (d0, self.defines.len()), meta });
    }

    pub(crate) fn tomb(&mut self, task: TaskId) using alloc: Alloc<'_> {
        self.tombs.push(task.0);
    }

    pub(crate) fn encode(&mut self, serial: Serial) -> Result<Vec<u8>, AnswerError> using alloc: Alloc<'_> {
        let (n, t, r, d) = (self.recs.len(), self.tombs.len(), self.reads.len(), self.defines.len());
        if n > MAX_ROWS_PER_SEGMENT || t > MAX_ROWS_PER_SEGMENT {
            return Err(AnswerError::Cap { what: "rows a segment", cap: len64(MAX_ROWS_PER_SEGMENT) });
        }
        let size_cap = AnswerError::Cap { what: "read bytes or defines a segment", cap: u64::from(u32::MAX) };
        let read_bytes = u32::from_usize(r).ok_or(size_cap)?;
        let define_count = u32::from_usize(d).ok_or(size_cap)?;
        if usize::BITS == 32 {
            self.recs.iter().try_fold(0, |total, rec| add_reads(total, rec.meta))?;
        }
        self.recs.sort_unstable_by_key(|rec| rec.head.task);
        self.tombs.sort_unstable();
        let (_, size) = rows_layout(n, t, r, d).ok_or(AnswerError::Cap {
            what: "row segment bytes",
            cap: len64(usize::MAX >> 1),
        })?;
        let mut out = LinearGuard::new(Vec::with_capacity(size), |v: Vec<u8>| v.drop_with(alloc));
        put_head(&mut out, SegmentKind::Rows, serial);
        let row_count = u32::from_usize(n).ok_or(size_cap)?;
        let tomb_count = u32::from_usize(t).ok_or(size_cap)?;
        for v in [row_count, tomb_count, read_bytes, define_count] {
            put_u32(&mut out, v);
        }
        let recs = &self.recs;
        let defines = |rec: &RowRec| {
            self.defines.as_slice().get(rec.defines.0..rec.defines.1)
                .ok_or(AnswerError::Bounds { segment: crate::ROOT, section: "defines", at: rec.defines.0 })
        };
        for rec in recs.iter() {
            put_u32(&mut out, rec.head.task);
        }
        for rec in recs.iter() {
            out.extend_from_slice(&rec.head.key);
        }
        for rec in recs.iter() {
            out.extend_from_slice(&rec.head.out);
        }
        for rec in recs.iter() {
            put_u64(&mut out, rec.head.serial);
        }
        for rec in recs.iter() {
            put_u32(&mut out, rec.head.file);
        }
        for rec in recs.iter() {
            out.extend_from_slice(&[rec.head.stage, rec.head.flags]);
            put_u16(&mut out, rec.head.wave);
        }
        let mut offset = 0usize;
        for rec in recs.iter() {
            put_u32(&mut out, u32::from_usize(offset).ok_or(size_cap)?);
            offset += rec.read_bytes();
        }
        for rec in recs.iter() {
            put_u32(&mut out, rec.meta);
        }
        let mut end = 0usize;
        for rec in recs.iter() {
            end += rec.defines.1 - rec.defines.0;
            put_u32(&mut out, u32::from_usize(end).ok_or(size_cap)?);
        }
        for rec in recs.iter() {
            out.extend_from_slice(&rec.head.source);
        }
        for rec in recs.iter() {
            put_u32(&mut out, rec.head.findings);
        }
        for rec in recs.iter() {
            out.extend_from_slice(&rec.head.record);
        }
        for tomb in self.tombs.iter() {
            put_u32(&mut out, *tomb);
        }
        for rec in recs.iter() {
            let reads = self.reads.as_slice().get(rec.reads_at..rec.reads_at + rec.read_bytes())
                .ok_or(AnswerError::Bounds { segment: crate::ROOT, section: "reads", at: rec.reads_at })?;
            out.extend_from_slice(reads);
        }
        for rec in recs.iter() {
            for (cell, _) in defines(rec)? {
                put_u32(&mut out, *cell);
            }
        }
        for rec in recs.iter() {
            for (_, digest) in defines(rec)? {
                out.extend_from_slice(digest);
            }
        }
        Ok(LinearGuard::dismiss(out))
    }
}

#[derive(Clone, Copy)]
struct RowsLayout {
    key: usize,
    out: usize,
    serial: usize,
    file: usize,
    phase: usize,
    reads_at: usize,
    reads_meta: usize,
    defines_end: usize,
    source: usize,
    findings: usize,
    record: usize,
    tomb: usize,
    reads: usize,
    def_cell: usize,
    def_digest: usize,
}

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<RowsLayout>() == 120);

/// Where each rows column starts, and the end (the column order of lib.rs, "The form").
fn rows_layout(n: usize, t: usize, r: usize, d: usize) -> Option<(RowsLayout, usize)> {
    let [
        _, key, out, serial, file, phase, reads_at, reads_meta, defines_end,
        source, findings, record, tomb, reads, def_cell, def_digest, end,
    ] = column_layout::<17>(ROWS_HEAD, &[
        (n, 4), (n, 32), (n, 32), (n, 8), (n, 4), (n, 4), (n, 4), (n, 4),
        (n, 4), (n, 32), (n, 4), (n, 32), (t, 4), (r, 1), (d, 4), (d, DIGEST_BYTES),
    ])?;
    let layout = RowsLayout {
        key, out, serial, file, phase, reads_at, reads_meta, defines_end,
        source, findings, record, tomb, reads, def_cell, def_digest,
    };
    Some((layout, end))
}

/// One rows segment read in place: rows sorted by task, the tasks it retired, the read lists and
/// the defines.
#[derive(Clone, Copy)]
pub struct RowsView<'a> {
    bytes: &'a [u8],
    read_count: usize,
    at: RowsLayout,
}

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<RowsView<'static>>() == 144);

/// Where a rows segment's bytes go, for the size test and the profile.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct RowsBytes {
    pub rows: usize,
    pub fixed: usize,
    pub cold: usize,
    pub reads: usize,
    pub read_count: usize,
    pub defines: usize,
    pub define_count: usize,
    pub tombs: usize,
}

impl<'a> RowsView<'a> {
    pub(crate) fn open(bytes: &'a [u8], segment: u32) -> Result<RowsView<'a>, AnswerError> {
        let serial = check_head(bytes, SegmentKind::Rows, ROWS_HEAD, segment)?;
        let (n, t, r, d) = (count(bytes, HEAD), count(bytes, HEAD + 4), count(bytes, HEAD + 8), count(bytes, HEAD + 12));
        if n > MAX_ROWS_PER_SEGMENT || t > MAX_ROWS_PER_SEGMENT {
            return Err(AnswerError::Cap { what: "rows a segment", cap: len64(MAX_ROWS_PER_SEGMENT) });
        }
        let (at, end) = rows_layout(n, t, r, d).ok_or(AnswerError::SegmentSize { segment, section: "columns" })?;
        if end != bytes.len() {
            return Err(AnswerError::SegmentSize { segment, section: "columns" });
        }
        let mut read_end = 0usize;
        let mut read_count = 0usize;
        let mut last_define = 0usize;
        for i in 0..n {
            if u64_at(bytes, at.serial + 8 * i) > serial.0 {
                return Err(AnswerError::Bounds { segment, section: "row serial", at: i });
            }
            let start = count(bytes, at.reads_at + 4 * i);
            let meta = u32_at(bytes, at.reads_meta + 4 * i);
            read_count = add_reads(read_count, meta)?;
            let (reads, width) = (row_read_count(meta), meta >> 24);
            if start != read_end || width > 32 || 4 + packed_bytes(reads, width) > r - start {
                return Err(AnswerError::Bounds { segment, section: "reads", at: i });
            }
            read_end += 4 + packed_bytes(reads, width);
            let list = bytes.get(at.reads + start..at.reads + read_end)
                .ok_or(AnswerError::Bounds { segment, section: "reads", at: i })?;
            // The writer emits a zero base for an empty list and packs low bits first.
            let used = (reads * width.to_usize()) % 8;
            if (reads == 0 && (width != 0 || u32_at(list, 0) != 0))
                || (used != 0 && list.last().map_or(true, |last| *last >> used != 0))
            {
                return Err(AnswerError::Bounds { segment, section: "read padding", at: i });
            }
            if !reads_fit(list, meta, u32::MAX) {
                return Err(AnswerError::Bounds { segment, section: "read cell", at: i });
            }
            let define_end = count(bytes, at.defines_end + 4 * i);
            if define_end < last_define || define_end > d {
                return Err(AnswerError::Bounds { segment, section: "defines", at: i });
            }
            let flags = bytes.get(at.phase + 4 * i + 1)
                .ok_or(AnswerError::Bounds { segment, section: "row flags", at: i })?;
            if !valid_flags(Flags(*flags), reads, define_end - last_define) {
                return Err(AnswerError::Bounds { segment, section: "row flags", at: i });
            }
            last_define = define_end;
        }
        if read_end != r || last_define != d {
            return Err(AnswerError::SegmentSize { segment, section: "row lists" });
        }
        Ok(RowsView { bytes, read_count, at })
    }

    pub fn len(&self) -> usize {
        (self.at.key - ROWS_HEAD) / 4
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    fn tomb_count(&self) -> usize {
        (self.at.reads - self.at.tomb) / 4
    }

    fn read_bytes(&self) -> usize {
        self.at.def_cell - self.at.reads
    }

    /// The index of `task`'s row here.
    pub(crate) fn find(&self, task: TaskId) -> Option<usize> {
        search_u32(self.bytes, ROWS_HEAD, self.len(), task.0).ok()
    }

    /// Whether this segment retired `task`.
    pub(crate) fn retires(&self, task: TaskId) -> bool {
        search_u32(self.bytes, self.at.tomb, self.tomb_count(), task.0).is_ok()
    }

    pub(crate) fn row(&self, i: usize) -> Option<RowView<'_>> {
        if i >= self.len() {
            return None;
        }
        let at = self.at.reads_at + 4 * i;
        let start = count(self.bytes, at);
        let end = if i + 1 < self.len() { count(self.bytes, at + 4) } else { self.read_bytes() };
        let reads = self.bytes.get(self.at.reads + start..self.at.reads + end)?;
        Some(RowView { seg: self, i, reads })
    }

    pub fn bytes(&self) -> RowsBytes {
        RowsBytes {
            rows: self.len(),
            fixed: self.at.source - ROWS_HEAD,
            cold: self.at.tomb - self.at.source,
            reads: self.read_bytes(),
            read_count: self.read_count,
            defines: self.bytes.len() - self.at.def_cell,
            define_count: (self.at.def_digest - self.at.def_cell) / 4,
            tombs: self.at.reads - self.at.tomb,
        }
    }

    pub(crate) fn verify(&self, segment: u32, tasks: u32, cells: u32) -> Result<(), AnswerError> {
        let tombs = self.tomb_count();
        for i in 0..tombs {
            let task = u32_at(self.bytes, self.at.tomb + 4 * i);
            if task >= tasks {
                return Err(AnswerError::Bounds { segment, section: "tombs", at: i });
            }
            if i > 0 && u32_at(self.bytes, self.at.tomb + 4 * (i - 1)) >= task {
                return Err(AnswerError::Unsorted { segment, section: "tombs", at: i });
            }
        }
        let mut tomb = 0;
        for i in 0..self.len() {
            let row = self.row(i).ok_or(AnswerError::Bounds { segment, section: "reads", at: i })?;
            let task = row.task();
            if task.0 >= tasks || row.file().0 >= tasks {
                return Err(AnswerError::Bounds { segment, section: "row task or file", at: i });
            }
            if i > 0 && u32_at(self.bytes, ROWS_HEAD + 4 * (i - 1)) >= task.0 {
                return Err(AnswerError::Unsorted { segment, section: "rows", at: i });
            }
            while tomb < tombs && u32_at(self.bytes, self.at.tomb + 4 * tomb) < task.0 {
                tomb += 1;
            }
            if tomb < tombs && u32_at(self.bytes, self.at.tomb + 4 * tomb) == task.0 {
                return Err(AnswerError::TwoValues { task });
            }
            if !reads_fit(row.reads, row.meta(), cells) {
                return Err(AnswerError::Bounds { segment, section: "read cell", at: i });
            }
            let (start, end) = row.define_range();
            for j in start..end {
                let cell = u32_at(self.bytes, self.at.def_cell + 4 * j);
                if cell >= cells {
                    return Err(AnswerError::Bounds { segment, section: "define cell", at: j });
                }
                if j > start && u32_at(self.bytes, self.at.def_cell + 4 * (j - 1)) >= cell {
                    return Err(AnswerError::Unsorted { segment, section: "defines", at: j });
                }
            }
        }
        Ok(())
    }
}

/// One task's row, read in place: the engine's `Row` less its causes and findings, its reads as
/// cell numbers in read order and its defines as (cell, digest) sorted by cell.
#[derive(Clone, Copy)]
pub struct RowView<'v> {
    seg: &'v RowsView<'v>,
    reads: &'v [u8],
    i: usize,
}

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<RowView<'static>>() == 32);

impl<'v> RowView<'v> {
    fn field(&self, column_start: usize, width: usize) -> usize {
        column_start + width * self.i
    }

    pub fn task(&self) -> TaskId {
        TaskId(u32_at(self.seg.bytes, self.field(ROWS_HEAD, 4)))
    }

    /// The task's key: its kind's tool, its name and its source.
    pub fn key(&self) -> Key {
        Key(ContentId(arr(self.seg.bytes, self.field(self.seg.at.key, 32))))
    }

    /// The digest of what it made: equal bytes move no reader.
    pub fn out(&self) -> ContentId {
        ContentId(arr(self.seg.bytes, self.field(self.seg.at.out, 32)))
    }

    /// The request that made it.
    pub fn serial(&self) -> Serial {
        Serial(u64_at(self.seg.bytes, self.field(self.seg.at.serial, 8)))
    }

    /// The file whose outline lists it (its outline task's id).
    pub fn file(&self) -> TaskId {
        TaskId(u32_at(self.seg.bytes, self.field(self.seg.at.file, 4)))
    }

    /// Its phase's stage, as the engine numbers stages.
    pub fn stage(&self) -> u8 {
        let [stage, _] = u16_at(self.seg.bytes, self.field(self.seg.at.phase, 4)).to_le_bytes();
        stage
    }

    pub fn flags(&self) -> Flags {
        let [_, flags] = u16_at(self.seg.bytes, self.field(self.seg.at.phase, 4)).to_le_bytes();
        Flags(flags)
    }

    /// Its phase's wave inside its stage.
    pub fn wave(&self) -> u16 {
        u16_at(self.seg.bytes, self.field(self.seg.at.phase, 4) + 2)
    }

    /// Its source (cold): what an owed task is planned again from.
    pub fn source(&self) -> ContentId {
        ContentId(arr(self.seg.bytes, self.field(self.seg.at.source, 32)))
    }

    /// How many findings it made (cold): the findings themselves are in its record.
    pub fn findings(&self) -> u32 {
        u32_at(self.seg.bytes, self.field(self.seg.at.findings, 4))
    }

    /// The store key of the record its last entry made (cold): what a restart reads its result
    /// and findings from.
    pub fn record(&self) -> Key {
        Key(ContentId(arr(self.seg.bytes, self.field(self.seg.at.record, 32))))
    }

    fn meta(&self) -> u32 {
        u32_at(self.seg.bytes, self.field(self.seg.at.reads_meta, 4))
    }

    pub fn read_count(&self) -> usize {
        row_read_count(self.meta())
    }

    /// The cells it read, in the order it read them (a cell read twice is listed twice).
    pub fn reads(&self) -> Reads<'v> {
        Reads { list: self.reads, i: 0, base: u32_at(self.reads, 0), meta: self.meta() }
    }

    /// The read list as stored (its count and width, its base and bits): copied whole by
    /// compaction.
    pub(crate) fn packed(&self) -> (u32, &'v [u8]) {
        (self.meta(), self.reads)
    }

    fn define_range(&self) -> (usize, usize) {
        let start = if self.i == 0 { 0 } else { count(self.seg.bytes, self.field(self.seg.at.defines_end, 4) - 4) };
        (start, count(self.seg.bytes, self.field(self.seg.at.defines_end, 4)))
    }

    pub fn define_count(&self) -> usize {
        let (start, end) = self.define_range();
        end - start
    }

    /// The `j`th of its defines, by cell. Outside this row return the reserved
    /// cell number `u32::MAX` and an absent digest.
    pub fn define(&self, j: usize) -> (CellNo, CellDigest) {
        let (start, end) = self.define_range();
        if j >= end - start {
            return (CellNo(u32::MAX), CellDigest::ABSENT);
        }
        let at = start + j;
        (CellNo(u32_at(self.seg.bytes, self.seg.at.def_cell + 4 * at)), CellDigest(arr(self.seg.bytes, self.seg.at.def_digest + DIGEST_BYTES * at)))
    }

    /// The cells it defines and their digests, sorted by cell.
    pub fn defines(&self) -> impl Iterator<Item = (CellNo, CellDigest)> + 'v {
        let row = *self;
        (0..self.define_count()).map(move |j| row.define(j))
    }

    /// The digest it gives `cell`, when it defines it.
    pub fn digest_of(&self, cell: CellNo) -> Option<CellDigest> {
        let (start, end) = self.define_range();
        let j = search_u32(self.seg.bytes, self.seg.at.def_cell + 4 * start, end - start, cell.0).ok()?;
        Some(self.define(j).1)
    }
}

/// A row's reads, unpacked one at a time in read order.
#[derive(Clone)]
pub struct Reads<'v> {
    list: &'v [u8],
    i: usize,
    base: u32,
    meta: u32,
}

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<Reads<'static>>() == 32);

impl Iterator for Reads<'_> {
    type Item = CellNo;

    fn next(&mut self) -> Option<CellNo> {
        if self.i == row_read_count(self.meta) {
            return None;
        }
        let cell = unpack(self.list, self.i, self.base, self.meta >> 24);
        self.i += 1;
        Some(CellNo(cell))
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        let remaining = row_read_count(self.meta) - self.i;
        (remaining, Some(remaining))
    }
}

impl ExactSizeIterator for Reads<'_> {}

// ---------------------------------------------------------------------------------------------
// Cells.

/// The segment of `kind` ([`SegmentKind::Cells`] or [`SegmentKind::OwedCells`]) of `moved`, each
/// (cell, the serial it last moved at), ascending by cell.
pub(crate) fn encode_cells(kind: SegmentKind, moved: &[(u32, u64)], serial: Serial) -> Result<Vec<u8>, AnswerError> using alloc: Alloc<'_> {
    let count = u32::from_usize(moved.len())
        .ok_or(AnswerError::Cap { what: "moved cells", cap: u64::from(u32::MAX) })?;
    let [_, bytes] = column_layout::<2>(CELLS_HEAD, &[(moved.len(), 12)])
        .ok_or(AnswerError::SegmentSize { segment: crate::ROOT, section: "moved cells" })?;
    let mut out = Vec::with_capacity(bytes);
    put_head(&mut out, kind, serial);
    put_u32(&mut out, count);
    for (cell, _) in moved.iter() {
        put_u32(&mut out, *cell);
    }
    for (_, at) in moved.iter() {
        put_u64(&mut out, *at);
    }
    Ok(out)
}

/// One cells segment read in place: the serial each listed cell last moved at, as of its request.
#[derive(Clone, Copy)]
pub struct CellsView<'a> {
    bytes: &'a [u8],
}

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<CellsView<'static>>() == 16);

impl<'a> CellsView<'a> {
    pub(crate) fn open(bytes: &'a [u8], kind: SegmentKind, segment: u32) -> Result<CellsView<'a>, AnswerError> {
        let serial = check_head(bytes, kind, CELLS_HEAD, segment)?;
        let n = count(bytes, HEAD);
        if n.checked_mul(12).and_then(|size| size.checked_add(CELLS_HEAD)) != Some(bytes.len()) {
            return Err(AnswerError::SegmentSize { segment, section: "columns" });
        }
        let cells = CellsView { bytes };
        for (i, (_, moved)) in cells.all().enumerate() {
            if moved.0 == 0 || moved > serial {
                return Err(AnswerError::Bounds { segment, section: "cell movement serial", at: i });
            }
        }
        Ok(cells)
    }

    fn len(&self) -> usize {
        (self.bytes.len() - CELLS_HEAD) / 12
    }

    pub(crate) fn find(&self, cell: CellNo) -> Option<Serial> {
        let n = self.len();
        let i = search_u32(self.bytes, CELLS_HEAD, n, cell.0).ok()?;
        Some(Serial(u64_at(self.bytes, CELLS_HEAD + 4 * n + 8 * i)))
    }

    /// Every (cell, serial), ascending by cell.
    pub(crate) fn all(&self) -> impl Iterator<Item = (CellNo, Serial)> + '_ {
        let n = self.len();
        (0..n).map(move |i| (CellNo(u32_at(self.bytes, CELLS_HEAD + 4 * i)), Serial(u64_at(self.bytes, CELLS_HEAD + 4 * n + 8 * i))))
    }

    pub(crate) fn verify(&self, segment: u32) -> Result<(), AnswerError> {
        for i in 1..self.len() {
            if u32_at(self.bytes, CELLS_HEAD + 4 * (i - 1)) >= u32_at(self.bytes, CELLS_HEAD + 4 * i) {
                return Err(AnswerError::Unsorted { segment, section: "cells", at: i });
            }
        }
        Ok(())
    }
}

// ---------------------------------------------------------------------------------------------
// Runs.

/// What a run's entries may sum to.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum RunSums {
    /// One request's run: a reader added (+1), removed (-1), or both (dropped).
    Request,
    /// Every run of an answer merged: a reader (+1), or none (dropped).
    Whole,
}

/// The run of `kind` (a [`SegmentKind::is_run`] kind) of `entries` (key, task, +1 or -1): the key
/// a cell, a file's task id or 0. Sorted and summed per (key, task); `None` when every entry
/// cancels. A sum outside `sums` is [`AnswerError::ReadersSum`].
pub(crate) fn encode_run(kind: SegmentKind, entries: &mut [(u32, u32, i32)], sums: RunSums, plant: Plant, serial: Serial) -> Result<Option<Vec<u8>>, AnswerError> using alloc: Alloc<'_> {
    entries.sort_unstable_by_key(|(cell, task, _)| (*cell, *task));
    let mut cells = LinearGuard::new(Vec::new(), |v: Vec<u32>| v.drop_with(alloc));
    let mut starts = LinearGuard::new(Vec::new(), |v: Vec<u32>| v.drop_with(alloc));
    let mut kept = LinearGuard::new(Vec::new(), |v: Vec<u32>| v.drop_with(alloc));
    let size_cap = AnswerError::Cap { what: "entries a run", cap: u64::from(u32::MAX) };
    let mut i = 0;
    while let Some(&(cell, task, _)) = entries.get(i) {
        let mut sum = 0i32;
        while let Some(&(next_cell, next_task, delta)) = entries.get(i) {
            if (next_cell, next_task) != (cell, task) {
                break;
            }
            sum = sum.checked_add(delta).ok_or(AnswerError::Bounds {
                segment: crate::ROOT, section: "run posting sum", at: i,
            })?;
            i += 1;
        }
        let entry = match (sum, sums) {
            (1, RunSums::Request | RunSums::Whole) => Some(task),
            (-1, RunSums::Request) => Some(task | MINUS),
            (0, RunSums::Whole) if plant == Plant::CancelledKept => Some(task),
            (0, RunSums::Request | RunSums::Whole) => None,
            (_, RunSums::Request | RunSums::Whole) => {
                return Err(AnswerError::ReadersSum { kind, cell: CellNo(cell), task: TaskId(task), sum });
            }
        };
        if let Some(entry) = entry {
            if cells.last() != Some(&cell) {
                cells.push(cell);
                starts.push(u32::from_usize(kept.len()).ok_or(size_cap)?);
            }
            kept.push(entry);
        }
    }
    if kept.is_empty() {
        return Ok(None);
    }
    let entry_count = u32::from_usize(kept.len()).ok_or(size_cap)?;
    let cell_count = u32::from_usize(cells.len()).ok_or(size_cap)?;
    starts.push(entry_count);
    let [_, _, _, bytes] = column_layout::<4>(RUN_HEAD, &[(cells.len(), 4), (starts.len(), 4), (kept.len(), 4)])
        .ok_or(AnswerError::SegmentSize { segment: crate::ROOT, section: "run columns" })?;
    let mut out = Vec::with_capacity(bytes);
    put_head(&mut out, kind, serial);
    put_u32(&mut out, cell_count);
    put_u32(&mut out, entry_count);
    for column in [cells.as_slice(), starts.as_slice(), kept.as_slice()] {
        for v in column.iter() {
            put_u32(&mut out, *v);
        }
    }
    Ok(Some(out))
}

/// One run read in place: for each of its cells, the readers added (+1) and removed (-1).
#[derive(Clone, Copy)]
pub struct RunView<'a> {
    bytes: &'a [u8],
    k: usize,
}

impl<'a> RunView<'a> {
    pub(crate) fn open(bytes: &'a [u8], kind: SegmentKind, segment: u32) -> Result<RunView<'a>, AnswerError> {
        check_head(bytes, kind, RUN_HEAD, segment)?;
        let (k, e) = (count(bytes, HEAD), count(bytes, HEAD + 4));
        let cell_bytes = k.checked_mul(8).and_then(|size| size.checked_add(RUN_HEAD + 4));
        let total = cell_bytes.and_then(|size| size.checked_add(e.checked_mul(4)?));
        if total != Some(bytes.len()) {
            return Err(AnswerError::SegmentSize { segment, section: "columns" });
        }
        // encode_run omits cancelled groups and emits no segment for an empty run.
        if k == 0 || k > e {
            return Err(AnswerError::Bounds { segment, section: "run groups", at: 0 });
        }
        let run = RunView { bytes, k };
        let mut last = 0usize;
        for j in 0..=k {
            let start = run.start(j);
            if (j > 0 && start <= last) || start > e || (j == 0 && start != 0) || (j == k && start != e) {
                return Err(AnswerError::Bounds { segment, section: "run starts", at: j });
            }
            last = start;
        }
        Ok(run)
    }

    fn start(&self, j: usize) -> usize {
        count(self.bytes, RUN_HEAD + 4 * self.k + 4 * j)
    }

    fn entry(&self, at: usize) -> (TaskId, i32) {
        let raw = u32_at(self.bytes, RUN_HEAD + 4 * (2 * self.k + 1) + 4 * at);
        match raw & MINUS {
            0 => (TaskId(raw), 1),
            _ => (TaskId(raw & !MINUS), -1),
        }
    }

    fn cell(&self, j: usize) -> u32 {
        u32_at(self.bytes, RUN_HEAD + 4 * j)
    }

    /// The entries of `cell` in this run, by task.
    pub(crate) fn of(&self, cell: CellNo) -> impl Iterator<Item = (TaskId, i32)> + '_ {
        let range = match self.k > 0 && self.cell(0) <= cell.0 && cell.0 <= self.cell(self.k - 1) {
            true => match search_u32(self.bytes, RUN_HEAD, self.k, cell.0) {
                Ok(j) => self.start(j)..self.start(j + 1),
                Err(_) => 0..0,
            },
            false => 0..0,
        };
        range.map(|at| self.entry(at))
    }

    /// `task`'s entry under `cell` in this run (+1, -1, or 0 for none), and the fields compared:
    /// a binary search for the cell, then one for the task among its entries (ascending by task,
    /// [`RunView::verify`]), read in place.
    pub(crate) fn sign_of(&self, cell: CellNo, task: TaskId) -> (i32, u32) {
        let mut compared = 0u32;
        let (mut lo, mut hi) = (0usize, self.k);
        let mut found = None;
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            compared += 1;
            match self.cell(mid).cmp(&cell.0) {
                core::cmp::Ordering::Less => lo = mid + 1,
                core::cmp::Ordering::Greater => hi = mid,
                core::cmp::Ordering::Equal => {
                    found = Some(mid);
                    break;
                }
            }
        }
        let Some(j) = found else { return (0, compared) };
        let (mut lo, mut hi) = (self.start(j), self.start(j + 1));
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            compared += 1;
            let (at, sign) = self.entry(mid);
            match at.0.cmp(&task.0) {
                core::cmp::Ordering::Less => lo = mid + 1,
                core::cmp::Ordering::Greater => hi = mid,
                core::cmp::Ordering::Equal => return (sign, compared),
            }
        }
        (0, compared)
    }

    /// Every entry: (cell, task, +1 or -1).
    pub(crate) fn all(&self) -> impl Iterator<Item = (u32, u32, i32)> + '_ {
        (0..self.k).flat_map(move |j| (self.start(j)..self.start(j + 1)).map(move |at| {
            let (task, sign) = self.entry(at);
            (self.cell(j), task.0, sign)
        }))
    }

    pub(crate) fn verify(&self, segment: u32) -> Result<(), AnswerError> {
        for j in 0..self.k {
            if j > 0 && self.cell(j - 1) >= self.cell(j) {
                return Err(AnswerError::Unsorted { segment, section: "run cells", at: j });
            }
            for at in self.start(j) + 1..self.start(j + 1) {
                if self.entry(at - 1).0 >= self.entry(at).0 {
                    return Err(AnswerError::Unsorted { segment, section: "run entries", at });
                }
            }
        }
        Ok(())
    }
}

// ---------------------------------------------------------------------------------------------
// Owed tasks.

/// The owed tasks segment of `tasks`, ascending.
pub(crate) fn encode_owed(tasks: &[u32], serial: Serial) -> Result<Vec<u8>, AnswerError> using alloc: Alloc<'_> {
    let count = u32::from_usize(tasks.len())
        .ok_or(AnswerError::Cap { what: "owed tasks", cap: u64::from(u32::MAX) })?;
    let [_, bytes] = column_layout::<2>(IDS_HEAD, &[(tasks.len(), 4)])
        .ok_or(AnswerError::SegmentSize { segment: crate::ROOT, section: "owed tasks" })?;
    let mut out = Vec::with_capacity(bytes);
    put_head(&mut out, SegmentKind::Owed, serial);
    put_u32(&mut out, count);
    for task in tasks.iter() {
        put_u32(&mut out, *task);
    }
    Ok(out)
}

/// One owed tasks segment read in place: the answer's owed tasks, ascending.
#[derive(Clone, Copy)]
pub struct OwedView<'a> {
    bytes: &'a [u8],
}

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<OwedView<'static>>() == 16);

impl<'a> OwedView<'a> {
    pub(crate) fn open(bytes: &'a [u8], segment: u32) -> Result<OwedView<'a>, AnswerError> {
        check_head(bytes, SegmentKind::Owed, IDS_HEAD, segment)?;
        let n = count(bytes, HEAD);
        if n.checked_mul(4).and_then(|size| size.checked_add(IDS_HEAD)) != Some(bytes.len()) {
            return Err(AnswerError::SegmentSize { segment, section: "owed tasks" });
        }
        Ok(OwedView { bytes })
    }

    fn len(&self) -> usize {
        (self.bytes.len() - IDS_HEAD) / 4
    }

    pub(crate) fn contains(&self, task: TaskId) -> bool {
        search_u32(self.bytes, IDS_HEAD, self.len(), task.0).is_ok()
    }

    pub(crate) fn all(&self) -> impl Iterator<Item = TaskId> + '_ {
        (0..self.len()).map(move |i| TaskId(u32_at(self.bytes, IDS_HEAD + 4 * i)))
    }

    pub(crate) fn verify(&self, segment: u32) -> Result<(), AnswerError> {
        for i in 1..self.len() {
            if u32_at(self.bytes, IDS_HEAD + 4 * (i - 1)) >= u32_at(self.bytes, IDS_HEAD + 4 * i) {
                return Err(AnswerError::Unsorted { segment, section: "owed tasks", at: i });
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use blaze_own::{DropWith, LinearGuard, cap::Vec};

    use super::{
        CELLS_HEAD, CellsView, HEAD, ROWS_HEAD, RUN_HEAD, RowsView, RunSums, RunView, SegmentKind,
        add_reads, encode_cells, encode_run, rows_layout,
    };
    use crate::{AnswerError, FORMAT, Flags, Plant, SEGMENT_MAGIC, Serial, must_ok, must_some};

    #[test]
    fn constant_lists_cannot_wrap_the_read_count() {
        assert_eq!(add_reads(usize::MAX - 1, 1), Ok(usize::MAX));
        assert!(add_reads(usize::MAX - 1, 2).is_err());
    }

    #[test]
    fn owed_cells_require_zero_padding_and_a_past_or_current_movement() {
        let alloc = blaze_own::testing::heap().alloc();
        let kind = SegmentKind::OwedCells;
        let bytes = with (alloc = alloc) { encode_cells(kind, &[(0, 1)], Serial(1)) };
        let bytes = must_ok(bytes, "encode owed cells");
        let mut bytes = LinearGuard::new(bytes, |v: Vec<u8>| v.drop_with(alloc));
        assert!(CellsView::open(&bytes, kind, 0).is_ok());
        bytes[15] = 1;
        assert!(CellsView::open(&bytes, kind, 0).is_err());
        bytes[15] = 0;
        for moved in [0, 2] {
            bytes[CELLS_HEAD + 4] = moved;
            assert!(CellsView::open(&bytes, kind, 0).is_err());
        }
    }

    #[test]
    fn row_rejects_unused_read_bits_and_invalid_flags() {
        let mut bytes = [0u8; ROWS_HEAD + crate::ROW_FIXED_BYTES + crate::ROW_COLD_BYTES + 5];
        bytes[..4].copy_from_slice(&SEGMENT_MAGIC);
        bytes[4..8].copy_from_slice(&FORMAT.to_le_bytes());
        bytes[8] = SegmentKind::Rows.as_u8();
        bytes[16] = 1;
        bytes[HEAD] = 1;
        bytes[HEAD + 8] = 5;
        let (at, _) = must_some(rows_layout(1, 0, 5, 0), "row layout with reads");
        bytes[at.reads_meta..at.reads_meta + 4].copy_from_slice(&[2, 0, 0, 1]);
        bytes[at.reads + 4] = 2; // reads 0, 1
        let rows = must_ok(RowsView::open(&bytes, 0), "packed row");
        let row = must_some(rows.row(0), "first row");
        let mut reads = row.reads();
        assert_eq!(reads.len(), 2);
        assert_eq!(reads.next(), Some(crate::CellNo(0)));
        assert_eq!(reads.len(), 1);
        assert_eq!(reads.next(), Some(crate::CellNo(1)));
        assert_eq!(reads.next(), None);
        bytes[at.reads + 4] |= 4;
        assert!(RowsView::open(&bytes, 0).is_err());
        bytes[at.reads + 4] = 2;
        for flags in [Flags::UNMADE, Flags::UNMADE | Flags::OWED, 0x80] {
            bytes[at.phase + 1] = flags;
            assert!(RowsView::open(&bytes, 0).is_err());
        }
    }

    #[test]
    fn failed_or_unmade_rows_cannot_publish_definitions() {
        let mut bytes = [0u8; ROWS_HEAD + crate::ROW_FIXED_BYTES + crate::ROW_COLD_BYTES + 4 + crate::DEFINE_BYTES];
        bytes[..4].copy_from_slice(&SEGMENT_MAGIC);
        bytes[4..8].copy_from_slice(&FORMAT.to_le_bytes());
        bytes[8] = SegmentKind::Rows.as_u8();
        bytes[16] = 1;
        bytes[HEAD] = 1;
        bytes[HEAD + 8] = 4;
        bytes[HEAD + 12] = 1;
        let (at, _) = must_some(rows_layout(1, 0, 4, 1), "row layout with a definition");
        bytes[at.defines_end] = 1;
        bytes[at.def_digest] = 1;
        assert!(RowsView::open(&bytes, 0).is_ok());
        for flags in [Flags::FAILED, Flags::UNMADE | Flags::OWED] {
            bytes[at.phase + 1] = flags;
            assert_eq!(RowsView::open(&bytes, 0).err(), Some(AnswerError::Bounds { segment: 0, section: "row flags", at: 0 }));
        }
    }

    #[test]
    fn run_cannot_hide_a_key_in_an_empty_group() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut entries = [(1, 0, 1), (2, 1, 1)];
        let bytes = with (alloc = alloc) {
            encode_run(SegmentKind::Run, &mut entries, RunSums::Request, Plant::None, Serial(1))
        };
        let bytes = must_some(must_ok(bytes, "encode postings"), "nonempty run");
        let mut bytes = LinearGuard::new(bytes, |v: Vec<u8>| v.drop_with(alloc));
        bytes[RUN_HEAD + 8 + 4] = 0; // starts [0, 0, 2] moves both postings to key 2
        assert!(RunView::open(&bytes, SegmentKind::Run, 0).is_err());
    }
}
