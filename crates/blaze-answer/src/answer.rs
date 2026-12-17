//! The root and the answer it names: [`AnswerView`] opens a root over its segments' bytes (mapped
//! or read: this crate only sees slices), checks each bound once, then answers every lookup a
//! request makes in place: a task's id and row, a cell's number, its last move and its digest,
//! its readers, whether a row stands.

use blaze_drive::cells::Cell;
use blaze_drive::key::Name;
use blaze_id::ContentId;
use blaze_own::{Alloc, DropWith, LenIdx, LinearGuard, SharedAlloc, Vec, cap::Vec as CapVec};

use crate::bytes::{arr, len64, put_u32, put_u64, u32_at, u64_at};
#[cfg(test)]
use crate::{must_err, must_ok, must_some};
use crate::segment::{CellsView, DictView, OwedView, RowView, RowsBytes, RowsView, RunView, SegmentKind};
use crate::{AnswerError, COMPACT_AT, CellDigest, CellNo, FORMAT, LinesKey, MAX_RUNS, MAX_SEGMENTS, MAX_SUMMARY, Plant, ROOT, ROOT_MAGIC, Serial, TaskId, TreeDigest};

/// The domain of a segment's id: the content digest of its bytes.
pub(crate) const SEGMENT_DOMAIN: &str = "blaze-answer segment 1";

const ROOT_HEAD: usize = 4 + 4 + 8 + 32 + 32 + 4;
const ROOT_ENTRY: usize = 1 + 8 + 32;

/// One segment as its root names it: what it holds, its length, and the digest of its bytes,
/// which is its name in the store (so a second worktree's root names the same segments).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct SegmentRef {
    pub kind: SegmentKind,
    pub len: u64,
    pub id: ContentId,
}

impl SegmentRef {
    /// The reference a root holds for `bytes` of `kind`.
    pub fn of(kind: SegmentKind, bytes: &[u8]) -> SegmentRef {
        SegmentRef { kind, len: len64(bytes.len()), id: ContentId::of(SEGMENT_DOMAIN, bytes) }
    }
}

/// A bounded root directory. Parsing checks its structure without opening any child.
#[derive(Clone, Copy, Debug)]
pub struct RootView<'a> {
    serial: Serial,
    tree: TreeDigest,
    lines: LinesKey,
    summary: &'a [u8],
    entries: &'a [u8],
}

impl<'a> RootView<'a> {
    /// Maximum bytes to read or authenticate for one root.
    pub const MAX_BYTES: usize = ROOT_HEAD + MAX_SUMMARY + 4 + MAX_SEGMENTS * ROOT_ENTRY;

    /// Validate the root's format, layout, directory limits and set cardinalities.
    pub fn parse(bytes: &'a [u8]) -> Result<RootView<'a>, AnswerError> {
        if bytes.len() < ROOT_HEAD {
            return Err(AnswerError::RootShort { at: bytes.len() });
        }
        if !bytes.starts_with(&ROOT_MAGIC) {
            return Err(AnswerError::Magic { segment: ROOT });
        }
        let format = u32_at(bytes, 4);
        if format != FORMAT {
            return Err(AnswerError::Format { segment: ROOT, found: format });
        }
        let summary_len = u32_at(bytes, ROOT_HEAD - 4).to_usize();
        if summary_len > MAX_SUMMARY {
            return Err(AnswerError::Cap { what: "summary bytes", cap: len64(MAX_SUMMARY) });
        }
        let at = ROOT_HEAD + summary_len;
        if bytes.len() < at + 4 {
            return Err(AnswerError::RootShort { at: bytes.len() });
        }
        let count = u32_at(bytes, at).to_usize();
        if count > MAX_SEGMENTS {
            return Err(AnswerError::Cap { what: "segments a root", cap: len64(MAX_SEGMENTS) });
        }
        let end = at + 4 + count * ROOT_ENTRY;
        if bytes.len() < end {
            return Err(AnswerError::RootShort { at: bytes.len() });
        }
        if bytes.len() > end {
            return Err(AnswerError::RootTrailing { at: end });
        }
        let entries = bytes.get(at + 4..end).ok_or(AnswerError::RootShort { at: bytes.len() })?;
        let mut runs = 0;
        let mut whole = 0u16;
        for (segment, entry) in (0u32..).zip(entries.chunks_exact(ROOT_ENTRY)) {
            let found = *entry.first().ok_or(AnswerError::RootShort { at: bytes.len() })?;
            let kind = SegmentKind::from_u8(found).ok_or(AnswerError::SegmentKind { segment, found })?;
            if kind.is_run() {
                runs += 1;
                if runs > MAX_RUNS {
                    return Err(AnswerError::Cap { what: "runs a root", cap: len64(MAX_RUNS) });
                }
            }
            if kind.is_whole() {
                let bit = 1u16 << found;
                if whole & bit != 0 {
                    return Err(AnswerError::TwoWhole { kind, segment });
                }
                whole |= bit;
            }
        }
        for (segment, entry) in (0u32..).zip(entries.chunks_exact(ROOT_ENTRY)) {
            let len = u64_at(entry, 1);
            if len < len64(crate::segment::HEAD) || isize::try_from(len).is_err() {
                return Err(AnswerError::SegmentSize { segment, section: "directory length" });
            }
        }
        // Commit::new must be able to assign the next request a strictly newer serial.
        let serial = Serial(u64_at(bytes, 8));
        if serial.0 == 0 && count != 0 {
            return Err(AnswerError::Bounds { segment: ROOT, section: "segments before first request", at: 8 });
        }
        if serial.0 == u64::MAX {
            return Err(AnswerError::Cap { what: "request serial", cap: u64::MAX - 1 });
        }
        Ok(RootView {
            serial,
            tree: TreeDigest(arr(bytes, 16)),
            lines: LinesKey(arr(bytes, 48)),
            summary: bytes.get(ROOT_HEAD..at).ok_or(AnswerError::RootShort { at: bytes.len() })?,
            entries,
        })
    }

    pub fn tree(&self) -> TreeDigest {
        self.tree
    }

    pub fn lines(&self) -> LinesKey {
        self.lines
    }

    pub fn summary(&self) -> &'a [u8] {
        self.summary
    }

    pub fn byte_len(&self) -> usize {
        ROOT_HEAD + self.summary.len() + 4 + self.entries.len()
    }

    /// Child references in lookup order, newest first.
    pub fn segments(&self) -> impl ExactSizeIterator<Item = SegmentRef> + '_ {
        // Parsing has validated every tag in these immutable, full entries.
        struct Entries<'b>(core::slice::ChunksExact<'b, u8>);
        impl Iterator for Entries<'_> {
            type Item = SegmentRef;

            fn next(&mut self) -> Option<Self::Item> {
                let entry = self.0.next()?;
                Some(SegmentRef {
                    kind: SegmentKind::from_u8(*entry.first()?)?,
                    len: u64_at(entry, 1),
                    id: ContentId(arr(entry, 9)),
                })
            }

            fn size_hint(&self) -> (usize, Option<usize>) {
                self.0.size_hint()
            }
        }
        impl ExactSizeIterator for Entries<'_> {}
        Entries(self.entries.chunks_exact(ROOT_ENTRY))
    }

    /// Explicitly check the contents of every child against this root and verify its indexes.
    /// A scrub reads all segment bytes. Certificate lookup uses the directory alone.
    pub fn scrub<'s>(&'s self, fetch: impl FnMut(&SegmentRef) -> Option<&'s [u8]>, alloc: SharedAlloc<'s>) -> Result<(), AnswerError> {
        RootView::verified_view(*self, fetch, Plant::None, alloc).map(|_| ())
    }

    fn verified_view(self, fetch: impl FnMut(&SegmentRef) -> Option<&'a [u8]>, plant: Plant, alloc: SharedAlloc<'a>) -> Result<AnswerView<'a>, AnswerError> {
        let view = AnswerView::read_segments(self, fetch, plant, alloc)?;
        view.verify()?;
        Ok(view)
    }
}

#[cfg(test)]
#[test]
fn root_limits_are_checked_before_following_children() {
    let refusal = |root: &[u8]| {
        AnswerView::open(root, |child| panic!("opened child {child:?} of an invalid root"), Plant::None, blaze_own::testing::heap().shared()).err()
    };
    let mut bytes = [0; ROOT_HEAD + 4 + 2 * ROOT_ENTRY];
    bytes[..4].copy_from_slice(&ROOT_MAGIC);
    bytes[4..8].copy_from_slice(&FORMAT.to_le_bytes());
    bytes[ROOT_HEAD - 4..ROOT_HEAD].copy_from_slice(&u32::MAX.to_le_bytes());
    assert_eq!(refusal(&bytes), Some(AnswerError::Cap { what: "summary bytes", cap: must_ok(u64::try_from(MAX_SUMMARY), "summary cap fits in u64") }));
    bytes[ROOT_HEAD - 4..ROOT_HEAD].fill(0);
    bytes[ROOT_HEAD..ROOT_HEAD + 4].copy_from_slice(&u32::MAX.to_le_bytes());
    assert_eq!(refusal(&bytes), Some(AnswerError::Cap { what: "segments a root", cap: must_ok(u64::try_from(MAX_SEGMENTS), "segment cap fits in u64") }));

    bytes[ROOT_HEAD..ROOT_HEAD + 4].copy_from_slice(&2u32.to_le_bytes());
    bytes[ROOT_HEAD + 4] = SegmentKind::Owed.as_u8();
    bytes[ROOT_HEAD + 4 + ROOT_ENTRY] = SegmentKind::Owed.as_u8();
    assert_eq!(refusal(&bytes), Some(AnswerError::TwoWhole { kind: SegmentKind::Owed, segment: 1 }));
    bytes[ROOT_HEAD + 4 + ROOT_ENTRY] = SegmentKind::Cells.as_u8();
    for len in [0u64, 23, u64::MAX] {
        bytes[ROOT_HEAD + 5..ROOT_HEAD + 13].copy_from_slice(&len.to_le_bytes());
        assert_eq!(refusal(&bytes), Some(AnswerError::SegmentSize { segment: 0, section: "directory length" }));
    }
    for i in 0..2 {
        let at = ROOT_HEAD + 5 + i * ROOT_ENTRY;
        bytes[at..at + 8].copy_from_slice(&40u64.to_le_bytes());
    }
    assert_eq!(refusal(&bytes), Some(AnswerError::Bounds { segment: ROOT, section: "segments before first request", at: 8 }));
}

/// The root's bytes: the commit record of one answer.
pub(crate) fn encode_root(serial: Serial, tree: &TreeDigest, lines: &LinesKey, summary: &[u8], segments: &[SegmentRef]) -> CapVec<u8> using alloc: Alloc<'_> {
    let mut out = CapVec::with_capacity(ROOT_HEAD + summary.len().min(MAX_SUMMARY) + 4 + ROOT_ENTRY * segments.len().min(MAX_SEGMENTS));
    out.extend_from_slice(&ROOT_MAGIC);
    put_u32(&mut out, FORMAT);
    put_u64(&mut out, serial.0);
    out.extend_from_slice(&tree.0);
    out.extend_from_slice(&lines.0);
    put_u32(&mut out, u32::try_from(summary.len()).unwrap_or(u32::MAX));
    out.extend_from_slice(summary);
    put_u32(&mut out, u32::try_from(segments.len()).unwrap_or(u32::MAX));
    for one in segments.iter() {
        out.push(one.kind.as_u8());
        put_u64(&mut out, one.len);
        out.extend_from_slice(&one.id.0);
    }
    out
}

/// "Nothing changed": whether the root answers `tree`. Reads the root's head only, none of its
/// segments (design point 6; the floor's "change detection plus one certificate read").
pub fn nothing_changed(root: &[u8], tree: &TreeDigest) -> Result<bool, AnswerError> {
    Ok(RootView::parse(root)?.tree == *tree)
}

/// The closing line's summary the root holds, read from the root alone (no segment): what a
/// certificate prints when [`nothing_changed`] says the root answers today's tree.
pub fn summary_of(root: &[u8]) -> Result<&[u8], AnswerError> {
    Ok(RootView::parse(root)?.summary)
}

/// Whether the answer's segments call for compaction (rule 18: a state, never a failure).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Health {
    Fine,
    /// At least [`COMPACT_AT`] segments, or half of [`MAX_RUNS`] runs: compact before more
    /// requests reach [`AnswerError::CompactionOwed`].
    CompactionDue { segments: usize, runs: usize },
}

/// One answer, as a root and its segments name it: what the checkout kept from its last request.
/// Every lookup probes the segments newest to oldest and reads in place; nothing is decoded and
/// no index is built when it opens.
pub struct AnswerView<'a> {
    serial: Serial,
    tree: TreeDigest,
    lines: LinesKey,
    summary: &'a [u8],
    tables: LinearGuard<ViewTables<'a>, for<'b> fn(ViewTables<'b>)>,
    row_totals: RowsBytes,
    /// The one owed tasks segment and the one owed cells segment, when the root lists one.
    owed: Option<(u32, OwedView<'a>)>,
    owed_cells: Option<(u32, CellsView<'a>)>,
    tasks: u32,
    cell_count: u32,
    plant: Plant,
}

// One shared allocator keeps the view Sync and releases partially opened tables.
#[blaze::linear]
struct ViewTables<'a> {
    alloc: SharedAlloc<'a>,
    segments: CapVec<SegmentRef>,
    /// Oldest first: id order. Directory index and last index at the same serial.
    dicts: CapVec<((u32, u32), DictView<'a>)>,
    /// Newest first, as the root lists them.
    rows: CapVec<(u32, RowsView<'a>)>,
    cells: CapVec<(u32, CellsView<'a>)>,
    runs: CapVec<(u32, RunView<'a>)>,
    /// The file plans' runs and the findings' runs, newest first.
    plans: CapVec<(u32, RunView<'a>)>,
    findings: CapVec<(u32, RunView<'a>)>,
}

impl<'a> AnswerView<'a> {
    /// The answer before any request: serial 0, no task, no cell, no segment.
    pub fn empty(plant: Plant, alloc: SharedAlloc<'a>) -> AnswerView<'a> {
        fn release(#[blaze::consumes] tables: ViewTables<'_>) {
            let ViewTables { alloc, segments, dicts, rows, cells, runs, plans, findings } = tables;
            let alloc = alloc.local();
            (segments, dicts).drop_with(alloc);
            (rows, cells).drop_with(alloc);
            (runs, (plans, findings)).drop_with(alloc);
        }
        let tables = ViewTables {
            alloc,
            segments: CapVec::new(),
            dicts: CapVec::new(),
            rows: CapVec::new(),
            cells: CapVec::new(),
            runs: CapVec::new(),
            plans: CapVec::new(),
            findings: CapVec::new(),
        };
        let release: for<'b> fn(ViewTables<'b>) = release;
        AnswerView {
            serial: Serial(0),
            tree: TreeDigest::default(),
            lines: LinesKey::default(),
            summary: &[],
            tables: LinearGuard::new(tables, release),
            row_totals: RowsBytes::default(),
            owed: None,
            owed_cells: None,
            tasks: 0,
            cell_count: 0,
            plant,
        }
    }

    /// The answer `root` names, each segment's bytes from `fetch` (a mapping of the store's
    /// segment of that id). Authenticate each child and verify its indexes before lookup.
    /// For an already parsed directory, use [`Self::from_root`].
    pub fn open<F: FnMut(&SegmentRef) -> Option<&'a [u8]>>(root: &'a [u8], fetch: F, plant: Plant, alloc: SharedAlloc<'a>) -> Result<AnswerView<'a>, AnswerError> {
        RootView::parse(root)?.verified_view(fetch, plant, alloc)
    }

    /// Authenticate and verify store-held segments of a previously parsed root.
    pub fn from_root<F: FnMut(&SegmentRef) -> Option<&'a [u8]>>(parsed: RootView<'a>, fetch: F, plant: Plant, alloc: SharedAlloc<'a>) -> Result<AnswerView<'a>, AnswerError> {
        parsed.verified_view(fetch, plant, alloc)
    }

    fn read_segments(
        parsed: RootView<'a>,
        mut fetch: impl FnMut(&SegmentRef) -> Option<&'a [u8]>,
        plant: Plant,
        alloc: SharedAlloc<'a>,
    ) -> Result<AnswerView<'a>, AnswerError> {
        let mut view = AnswerView::empty(plant, alloc);
        let alloc = alloc.local();
        view.serial = parsed.serial;
        view.tree = parsed.tree;
        view.lines = parsed.lines;
        view.summary = parsed.summary;
        let mut newest_allowed = parsed.serial;
        let mut kinds = 0u16;
        for (segment, one) in (0u32..).zip(parsed.segments()) {
            let i = segment.to_usize();
            let Some(bytes) = fetch(&one) else { return Err(AnswerError::MissingSegment { segment, id: one.id }) };
            let found = len64(bytes.len());
            if found != one.len {
                return Err(AnswerError::SegmentLength { segment, expected: one.len, found });
            }
            let found = ContentId::of(SEGMENT_DOMAIN, bytes);
            if found != one.id {
                return Err(AnswerError::SegmentDigest { segment, expected: one.id, found });
            }
            // RootView checked the minimum header length. A request emits at most one
            // segment of each kind, and lookup relies on the newest one coming first.
            let serial = Serial(u64_at(bytes, 16));
            if serial.0 == 0 || serial > newest_allowed {
                return Err(AnswerError::Bounds { segment, section: "segment serial", at: i });
            }
            if serial < newest_allowed {
                // Only the oldest group can be a compacted snapshot. Every later
                // Cells delta records moves in its own request. Reusing an earlier
                // generation could make a stale reader stand after a move back.
                if kinds & (1u16 << SegmentKind::Cells.as_u8()) != 0 {
                    if let Some((previous, cells)) = view.tables.cells.last() {
                        if let Some(at) = cells.all().position(|(_, moved)| moved != newest_allowed) {
                            return Err(AnswerError::Bounds { segment: *previous, section: "cell validity generation", at });
                        }
                    }
                }
                newest_allowed = serial;
                kinds = 0;
            }
            let bit = 1u16 << one.kind.as_u8();
            if kinds & bit != 0 {
                return Err(AnswerError::Unsorted { segment, section: "duplicate kind at serial", at: i });
            }
            kinds |= bit;
            with (alloc = alloc) {
                match one.kind {
                    SegmentKind::Dict => view.tables.dicts.push(((segment, segment), DictView::open(bytes, segment)?)),
                    SegmentKind::Rows => {
                        let rows = RowsView::open(bytes, segment)?;
                        view.row_totals = view.row_totals.checked_add(rows.bytes())?;
                        view.tables.rows.push((segment, rows));
                    }
                    SegmentKind::Cells => view.tables.cells.push((segment, CellsView::open(bytes, SegmentKind::Cells, segment)?)),
                    SegmentKind::Run => view.tables.runs.push((segment, RunView::open(bytes, SegmentKind::Run, segment)?)),
                    SegmentKind::Plans => view.tables.plans.push((segment, RunView::open(bytes, SegmentKind::Plans, segment)?)),
                    SegmentKind::Findings => view.tables.findings.push((segment, RunView::open(bytes, SegmentKind::Findings, segment)?)),
                    SegmentKind::Owed => view.owed = Some((segment, OwedView::open(bytes, segment)?)),
                    SegmentKind::OwedCells => view.owed_cells = Some((segment, CellsView::open(bytes, SegmentKind::OwedCells, segment)?)),
                }
                view.tables.segments.push(one);
            }
            if kinds & (1u16 << SegmentKind::Dict.as_u8()) != 0 {
                if let Some(((_, end), _)) = view.tables.dicts.as_mut_slice().last_mut() {
                    *end = segment;
                }
            }
        }
        view.tables.dicts.reverse();
        for ((segment, _), dict) in view.tables.dicts.iter() {
            if dict.first_task != view.tasks {
                return Err(AnswerError::IdGap { segment: *segment, section: "tasks", expected: view.tasks, found: dict.first_task });
            }
            if dict.first_cell != view.cell_count {
                return Err(AnswerError::IdGap { segment: *segment, section: "cells", expected: view.cell_count, found: dict.first_cell });
            }
            view.tasks += dict.tasks;
            view.cell_count += dict.cells;
        }
        Ok(view)
    }

    /// Another checkout's answer for `tree` (a second worktree at the same commit, a branch
    /// switched back, a tree CI checked), its root found in the shared store by the tree's digest:
    /// The root must identify the requested tree before any child is opened.
    pub fn adopt<F: FnMut(&SegmentRef) -> Option<&'a [u8]>>(tree: &TreeDigest, root: &'a [u8], fetch: F, plant: Plant, alloc: SharedAlloc<'a>) -> Result<AnswerView<'a>, AnswerError> {
        let directory = RootView::parse(root)?;
        if directory.tree != *tree {
            return Err(AnswerError::TreeMismatch);
        }
        directory.verified_view(fetch, plant, alloc)
    }

    /// The request that made this answer.
    pub fn serial(&self) -> Serial {
        self.serial
    }

    pub fn tree(&self) -> TreeDigest {
        self.tree
    }

    /// The key of the record of the lines the closing request printed.
    pub fn lines(&self) -> LinesKey {
        self.lines
    }

    /// The closing line's summary, as the committing request gave it.
    pub fn summary(&self) -> &'a [u8] {
        self.summary
    }

    /// The live segments, newest first: what the next root lists after its own.
    pub fn segments(&self) -> &[SegmentRef] {
        &self.tables.segments
    }

    /// How many task ids the dictionary has given out: ids are `0..tasks`.
    pub fn tasks(&self) -> u32 {
        self.tasks
    }

    /// How many cell numbers the dictionary has given out.
    pub fn cells(&self) -> u32 {
        self.cell_count
    }

    /// The runs of every run kind (reverse index, plans, findings): what [`MAX_RUNS`] caps.
    pub(crate) fn run_count(&self) -> usize {
        self.tables.runs.len() + self.tables.plans.len() + self.tables.findings.len()
    }

    pub fn health(&self) -> Health {
        let (segments, runs) = (self.tables.segments.len(), self.run_count());
        match segments >= COMPACT_AT || runs >= MAX_RUNS / 2 {
            true => Health::CompactionDue { segments, runs },
            false => Health::Fine,
        }
    }

    /// The runs of `kind` ([`SegmentKind::is_run`]), newest first.
    pub(crate) fn runs(&self, kind: SegmentKind) -> impl Iterator<Item = &RunView<'a>> {
        let list = match kind {
            SegmentKind::Plans => &self.tables.plans,
            SegmentKind::Findings => &self.tables.findings,
            SegmentKind::Run
            | SegmentKind::Dict
            | SegmentKind::Rows
            | SegmentKind::Cells
            | SegmentKind::Owed
            | SegmentKind::OwedCells => &self.tables.runs,
        };
        list.iter().map(|(_, run)| run)
    }

    /// The owed tasks, ascending: the newest owed segment's.
    pub fn owed(&self) -> impl Iterator<Item = TaskId> + '_ {
        self.owed.iter().flat_map(|(_, owed)| owed.all())
    }

    /// Whether `task` is owed: one binary search.
    pub fn is_owed(&self, task: TaskId) -> bool {
        self.owed.is_some_and(|(_, owed)| owed.contains(task))
    }

    /// The owed cells, ascending, each with the request it moved in: the newest owed cells
    /// segment's.
    pub fn owed_cells(&self) -> impl Iterator<Item = (CellNo, Serial)> + '_ {
        self.owed_cells.iter().flat_map(|(_, cells)| cells.all())
    }

    /// The tasks `file`'s plan lists, ascending: every plans run's entries for the file, summed.
    pub fn file_tasks<'m>(&self, file: TaskId, alloc: Alloc<'m>) -> Result<Vec<TaskId, Alloc<'m>>, AnswerError> {
        with (alloc = alloc) { summed(SegmentKind::Plans, &self.tables.plans, file.0) }
    }

    /// The tasks whose row made findings or failed, ascending: every findings run, summed.
    pub fn with_findings<'m>(&self, alloc: Alloc<'m>) -> Result<Vec<TaskId, Alloc<'m>>, AnswerError> {
        with (alloc = alloc) { summed(SegmentKind::Findings, &self.tables.findings, 0) }
    }

    /// The id of the task `name`.
    pub fn task(&self, name: &Name) -> Option<TaskId> {
        self.tables.dicts.iter().find_map(|(_, dict)| dict.find_task(name))
    }

    fn dict_of_task(&self, task: TaskId) -> Option<&DictView<'a>> {
        let at = self.tables.dicts.partition_point(|(_, dict)| dict.first_task + dict.tasks <= task.0);
        self.tables.dicts.get(at).map(|(_, dict)| dict).filter(|dict| dict.first_task <= task.0 && task.0 < dict.first_task + dict.tasks)
    }

    fn dict_of_cell(&self, cell: CellNo) -> Option<&DictView<'a>> {
        let at = self.tables.dicts.partition_point(|(_, dict)| dict.first_cell + dict.cells <= cell.0);
        self.tables.dicts.get(at).map(|(_, dict)| dict).filter(|dict| dict.first_cell <= cell.0 && cell.0 < dict.first_cell + dict.cells)
    }

    /// The name of `task`.
    pub fn name(&self, task: TaskId) -> Option<Name> {
        self.dict_of_task(task).and_then(|dict| dict.name((task.0 - dict.first_task).to_usize()))
    }

    /// The number of the cell `cell` of the task `definer`.
    pub fn cell_of(&self, definer: TaskId, cell: &Cell) -> Option<CellNo> {
        self.tables.dicts.iter().find_map(|(_, dict)| dict.find_cell(definer, cell))
    }

    /// The number of the engine's `CellId { of, cell }`.
    pub fn cell(&self, of: &Name, cell: &Cell) -> Option<CellNo> {
        self.cell_of(self.task(of)?, cell)
    }

    /// The definer and the cell of `cell`.
    pub fn cell_key(&self, cell: CellNo) -> Option<(TaskId, Cell)> {
        self.dict_of_cell(cell).and_then(|dict| dict.cell((cell.0 - dict.first_cell).to_usize()))
    }

    /// The task that defines `cell`.
    pub fn definer(&self, cell: CellNo) -> Option<TaskId> {
        self.cell_key(cell).map(|(definer, _)| definer)
    }

    /// The task's row today: the newest segment that has the task decides, a tombstone meaning
    /// none.
    pub fn row(&self, task: TaskId) -> Option<RowView<'_>> {
        for (_, seg) in self.tables.rows.iter() {
            if self.plant != Plant::TombstoneIgnored && seg.retires(task) {
                return None;
            }
            if let Some(i) = seg.find(task) {
                return seg.row(i);
            }
        }
        None
    }

    /// Every row of the task still in a segment, newest first, past tombstones: older versions
    /// live until compaction.
    pub(crate) fn versions(&self, task: TaskId) -> impl Iterator<Item = RowView<'_>> {
        self.tables.rows.iter().filter_map(move |(_, seg)| seg.find(task).and_then(|i| seg.row(i)))
    }

    /// The request `cell` last moved in; [`Serial`] 0 when it never did.
    pub fn moved(&self, cell: CellNo) -> Serial {
        self.tables.cells.iter().find_map(|(_, cells)| cells.find(cell)).unwrap_or(Serial(0))
    }

    /// What `cell` holds today: its definer's row's define entry, else absent.
    pub fn digest(&self, cell: CellNo) -> CellDigest {
        self.definer(cell).and_then(|definer| self.row(definer)).and_then(|row| row.digest_of(cell)).unwrap_or(CellDigest::ABSENT)
    }

    /// The tasks whose rows read `cell`, ascending: the signed entries of every run for the
    /// cell, summed per task (at most [`MAX_RUNS`] runs, each a binary search). A sum other than
    /// 0 or 1 is [`AnswerError::ReadersSum`].
    pub fn readers<'m>(&self, cell: CellNo, alloc: Alloc<'m>) -> Result<Vec<TaskId, Alloc<'m>>, AnswerError> {
        with (alloc = alloc) { summed(SegmentKind::Run, &self.tables.runs, cell.0) }
    }

    /// Whether `task`'s row reads `cell`, and the fields compared: the task's signed entries under
    /// the cell in every run, summed, each run two binary searches in place (at most
    /// [`MAX_RUNS`] runs). The read list is in read order, so this is how one read is found
    /// without a walk (blaze-engine `LastAnswer::read_of`). A sum other than 0 or 1 is
    /// [`AnswerError::ReadersSum`].
    pub fn reads_cell(&self, cell: CellNo, task: TaskId) -> Result<(bool, u32), AnswerError> {
        let (mut sum, mut compared) = (0i32, 0u32);
        for (_, run) in self.tables.runs.iter() {
            let (sign, probes) = run.sign_of(cell, task);
            sum += sign;
            compared = compared.saturating_add(probes);
        }
        match sum {
            0 => Ok((false, compared)),
            1 => Ok((true, compared)),
            _ => Err(AnswerError::ReadersSum { kind: SegmentKind::Run, cell, task, sum }),
        }
    }

    /// Whether `task`'s row stands: no cell it read moved after the row's serial, walked in read
    /// order, stopping at the first that moved. `None`: no row.
    pub fn stands(&self, task: TaskId) -> Option<bool> {
        let row = self.row(task)?;
        let serial = row.serial();
        Some(row.reads().all(|cell| self.moved(cell) <= serial))
    }

    /// Where the rows segments' bytes go, summed.
    pub fn rows_bytes(&self) -> RowsBytes {
        self.row_totals
    }

    /// Check search indexes, dictionary identity, references and signed posting histories.
    pub fn verify(&self) -> Result<(), AnswerError> {
        for (i, ((segment, _), dict)) in self.tables.dicts.iter().enumerate() {
            dict.verify(*segment)?;
            if i > 0 {
                let older = self.tables.dicts.get(..i).ok_or(AnswerError::Bounds { segment: *segment, section: "dictionary", at: i })?;
                for at in 0..dict.tasks.to_usize() {
                    let name = dict.name(at).ok_or(AnswerError::Bounds { segment: *segment, section: "dictionary name", at })?;
                    if older.iter().any(|(_, old)| old.find_task(&name).is_some()) {
                        return Err(AnswerError::Unsorted { segment: *segment, section: "duplicate task name", at });
                    }
                }
                for at in 0..dict.cells.to_usize() {
                    let (task, cell) = dict.cell(at).ok_or(AnswerError::Bounds { segment: *segment, section: "dictionary cell", at })?;
                    if older.iter().any(|(_, old)| old.find_cell(task, &cell).is_some()) {
                        return Err(AnswerError::Unsorted { segment: *segment, section: "duplicate cell key", at });
                    }
                }
            }
        }
        // The first strictly newer dictionary starts at the counts available
        // to this request. A later extension cannot repair a dangling id.
        let limits = |segment: u32| {
            let next = self.tables.dicts.partition_point(|((_, end), _)| *end >= segment);
            self.tables.dicts.get(next).map_or((self.tasks, self.cell_count), |(_, dict)| (dict.first_task, dict.first_cell))
        };
        for (segment, rows) in self.tables.rows.iter() {
            let (tasks, cells) = limits(*segment);
            rows.verify(*segment, tasks, cells)?;
            for i in 0..rows.len() {
                let row = rows.row(i).ok_or(AnswerError::Bounds { segment: *segment, section: "reads", at: i })?;
                for (cell, _) in row.defines() {
                    if self.definer(cell) != Some(row.task()) {
                        return Err(AnswerError::NotDefiner { task: row.task(), cell });
                    }
                }
            }
        }
        for (segment, cells) in self.tables.cells.iter().chain(self.owed_cells.iter()) {
            cells.verify(*segment)?;
            let (_, count) = limits(*segment);
            if let Some(at) = cells.all().position(|(cell, _)| cell.0 >= count) {
                return Err(AnswerError::Bounds { segment: *segment, section: "cell id", at });
            }
        }
        for (kind, runs) in [
            (SegmentKind::Run, &self.tables.runs),
            (SegmentKind::Plans, &self.tables.plans),
            (SegmentKind::Findings, &self.tables.findings),
        ] {
            for (i, (segment, run)) in runs.iter().enumerate().rev() {
                run.verify(*segment)?;
                let (tasks, cells) = limits(*segment);
                let limit = if kind == SegmentKind::Run { cells } else if kind == SegmentKind::Plans { tasks } else { 1 };
                for (at, (key, id, sign)) in run.all().enumerate() {
                    if key >= limit || id >= tasks {
                        return Err(AnswerError::Bounds { segment: *segment, section: "run key or task", at });
                    }
                    // The last transition alone tells us membership before this request.
                    // Checking only the final sum would let a later +1 hide an initial -1.
                    let (cell, task) = (CellNo(key), TaskId(id));
                    let last = runs.iter().skip(i + 1).map(|(_, older)| older.sign_of(cell, task).0).find(|s| *s != 0);
                    let sum = i32::from(last == Some(1)) + sign;
                    if sum != 0 && sum != 1 {
                        return Err(AnswerError::ReadersSum { kind, cell, task, sum });
                    }
                }
            }
        }
        if let Some((segment, owed)) = self.owed {
            owed.verify(segment)?;
            let (tasks, _) = limits(segment);
            if let Some(at) = owed.all().position(|task| task.0 >= tasks) {
                return Err(AnswerError::Bounds { segment, section: "owed task", at });
            }
        }
        Ok(())
    }
}

impl RowsBytes {
    // Zero-width reads can exceed usize in aggregate even when their bytes fit.
    pub(crate) fn checked_add(self, other: Self) -> Result<Self, AnswerError> {
        let cap = AnswerError::Cap { what: "row totals", cap: len64(usize::MAX) };
        Ok(Self {
            rows: self.rows.checked_add(other.rows).ok_or(cap)?,
            fixed: self.fixed.checked_add(other.fixed).ok_or(cap)?,
            cold: self.cold.checked_add(other.cold).ok_or(cap)?,
            reads: self.reads.checked_add(other.reads).ok_or(cap)?,
            read_count: self.read_count.checked_add(other.read_count).ok_or(cap)?,
            defines: self.defines.checked_add(other.defines).ok_or(cap)?,
            define_count: self.define_count.checked_add(other.define_count).ok_or(cap)?,
            tombs: self.tombs.checked_add(other.tombs).ok_or(cap)?,
        })
    }
}

/// The tasks under `key` in `runs` (of `kind`), ascending: each run's entries for the key (one
/// binary search a run), summed per task. Keep one cursor per matching run. The leaves of the
/// tournament hold their current postings, and each internal node holds its smallest child.
/// Advancing one cursor updates only its path to the root.
fn summed<'m>(kind: SegmentKind, runs: &[(u32, RunView<'_>)], key: u32) -> Result<Vec<TaskId, Alloc<'m>>, AnswerError> using alloc: Alloc<'m> {
    // A posting uses bit 31 for its sign, so no decoded TaskId can be u32::MAX.
    const END: (u32, usize, i32) = (u32::MAX, 0, 0);
    let mut cursors = LinearGuard::new(
        CapVec::with_capacity(runs.len().min(MAX_RUNS)),
        |v: CapVec<_>| v.drop_with(alloc),
    );
    let cap = AnswerError::Cap { what: "runs a root", cap: len64(MAX_RUNS) };
    if runs.len() > MAX_RUNS {
        return Err(cap);
    }
    let mut tree = [END; 2 * MAX_RUNS];
    // AnswerView::open and Commit::finish cap the total number of runs at MAX_RUNS.
    let leaves = runs.len().next_power_of_two();
    for (segment, run) in runs.iter() {
        let mut cursor = run.of(CellNo(key)).enumerate();
        if let Some((_, (task, sign))) = cursor.next() {
            let slot = cursors.len();
            *tree.get_mut(leaves + slot).ok_or(cap)? = (task.0, slot, sign);
            cursors.push((*segment, cursor));
        }
    }
    for parent in (1..leaves).rev() {
        *tree.get_mut(parent).ok_or(cap)? = (*tree.get(2 * parent).ok_or(cap)?).min(*tree.get(2 * parent + 1).ok_or(cap)?);
    }
    let mut out = Vec::new_in(alloc);
    loop {
        let first = *tree.get(1).ok_or(cap)?;
        if first == END {
            break;
        }
        let task = TaskId(first.0);
        let mut sum = 0;
        loop {
            let (id, slot, sign) = *tree.get(1).ok_or(cap)?;
            if id != task.0 {
                break;
            }
            sum += sign;
            let mut node = leaves + slot;
            let (segment, cursor) = cursors.get_mut(slot).ok_or(cap)?;
            *tree.get_mut(node).ok_or(cap)? = match cursor.next() {
                Some((_, (next, sign))) if next > task => (next.0, slot, sign),
                Some((at, _)) => return Err(AnswerError::Unsorted { segment: *segment, section: "matched run slice", at }),
                None => END,
            };
            while node > 1 {
                node /= 2;
                *tree.get_mut(node).ok_or(cap)? = (*tree.get(2 * node).ok_or(cap)?).min(*tree.get(2 * node + 1).ok_or(cap)?);
            }
        }
        match sum {
            0 => {}
            1 => out.push(task),
            _ => return Err(AnswerError::ReadersSum { kind, cell: CellNo(key), task, sum }),
        }
    }
    Ok(out)
}

#[cfg(test)]
#[test]
fn a_disordered_posting_slice_names_its_segment() {
    use crate::segment::{RunSums, encode_run};

    let alloc = blaze_own::testing::heap().alloc();
    let mut entries = [(7, 1, 1), (7, 3, 1)];
    let bytes = with (alloc = alloc) {
        encode_run(SegmentKind::Run, &mut entries, RunSums::Request, Plant::None, Serial(1))
    };
    let bytes = must_some(must_ok(bytes, "encode postings"), "nonempty run");
    let mut bytes = LinearGuard::new(bytes, |v: CapVec<u8>| v.drop_with(alloc));
    let last = bytes.len() - 4;
    bytes[last..].copy_from_slice(&0u32.to_le_bytes());
    let run = must_ok(RunView::open(&bytes, SegmentKind::Run, 5), "open run");
    assert_eq!(
        must_err(
            with (alloc = alloc) { summed(SegmentKind::Run, &[(5, run)], 7) },
            "reject disordered postings",
        ),
        AnswerError::Unsorted { segment: 5, section: "matched run slice", at: 1 }
    );
}

#[cfg(test)]
#[test]
fn parsed_directory_still_authenticates_and_checks_child_ids() {
    let heap = blaze_own::testing::heap();
    let alloc = heap.alloc();
    let child = must_ok(with (alloc = alloc) { crate::segment::encode_owed(&[0], Serial(1)) }, "encode child");
    let mut child = LinearGuard::new(child, |v: CapVec<u8>| v.drop_with(alloc));
    let one = SegmentRef::of(SegmentKind::Owed, &child);
    let root = with (alloc = alloc) { encode_root(Serial(1), &TreeDigest::default(), &LinesKey::default(), &[], &[one]) };
    let root = LinearGuard::new(root, |v: CapVec<u8>| v.drop_with(alloc));
    let parsed = must_ok(RootView::parse(&root), "parse root");
    let error = AnswerView::from_root(parsed, |_| Some(&child), Plant::None, heap.shared()).err();
    assert_eq!(error, Some(AnswerError::Bounds { segment: 0, section: "owed task", at: 0 }));
    child[0] ^= 1;
    let error = AnswerView::from_root(parsed, |_| Some(&child), Plant::None, heap.shared()).err();
    assert!(matches!(error, Some(AnswerError::SegmentDigest { segment: 0, .. })));
}

#[cfg(test)]
#[test]
fn owed_tasks_must_exist_at_their_request_serial() {
    use crate::segment::{DictBuilder, encode_owed};
    let heap = blaze_own::testing::heap();
    let alloc = heap.alloc();
    let mut dict = LinearGuard::new(DictBuilder::new(0, 0), |d: DictBuilder| d.drop_with(alloc));
    let names = with (alloc = alloc) {
        dict.push_task(Name { kind: blaze_drive::key::Kind::FileItems, subject: ContentId([9; 32]) });
        dict.encode(Serial(2))
    };
    let names = LinearGuard::new(names, |v: CapVec<u8>| v.drop_with(alloc));
    let dictionary = SegmentRef::of(SegmentKind::Dict, &names);
    for (serial, dict_first) in [(Serial(1), true), (Serial(2), true), (Serial(2), false)] {
        let owed = must_ok(with (alloc = alloc) { encode_owed(&[0], serial) }, "encode owed tasks");
        let owed = LinearGuard::new(owed, |v: CapVec<u8>| v.drop_with(alloc));
        let tasks = SegmentRef::of(SegmentKind::Owed, &owed);
        let refs = if dict_first { [dictionary, tasks] } else { [tasks, dictionary] };
        let root = with (alloc = alloc) { encode_root(Serial(2), &TreeDigest::default(), &LinesKey::default(), &[], &refs) };
        let root = LinearGuard::new(root, |v: CapVec<u8>| v.drop_with(alloc));
        let result = AnswerView::open(&root, |child| {
            if child == &dictionary { Some(names.as_slice()) } else { Some(owed.as_slice()) }
        }, Plant::None, heap.shared());
        if serial == Serial(1) {
            assert_eq!(result.err(), Some(AnswerError::Bounds { segment: 1, section: "owed task", at: 0 }));
        } else {
            assert!(must_ok(result, "open answer with owed task").is_owed(TaskId(0)));
        }
    }
}

#[cfg(test)]
#[test]
fn dictionary_extensions_cannot_reassign_names_or_cells() {
    use crate::segment::DictBuilder;
    let heap = blaze_own::testing::heap();
    let alloc = heap.alloc();
    let name = Name { kind: blaze_drive::key::Kind::FileItems, subject: ContentId([9; 32]) };
    let make = |first, add_name| {
        let mut dict = LinearGuard::new(DictBuilder::new(first, first), |d: DictBuilder| d.drop_with(alloc));
        let bytes = with (alloc = alloc) {
            if add_name {
                dict.push_task(name);
            }
            dict.push_cell(TaskId(0), Cell([1; 16]));
            dict.encode(Serial(1 + u64::from(first)))
        };
        LinearGuard::new(bytes, |v: CapVec<u8>| v.drop_with(alloc))
    };
    let first = make(0, true);
    for (add_name, section) in [(true, "duplicate task name"), (false, "duplicate cell key")] {
        let next = make(1, add_name);
        let mut view = AnswerView::empty(Plant::None, heap.shared());
        with (alloc = alloc) {
            view.tables.dicts.push(((1, 1), must_ok(DictView::open(&first, 1), "open initial dictionary")));
            view.tables.dicts.push(((0, 0), must_ok(DictView::open(&next, 0), "open dictionary extension")));
        }
        assert_eq!(view.verify(), Err(AnswerError::Unsorted { segment: 0, section, at: 0 }));
    }
}

#[cfg(test)]
#[test]
fn later_addition_cannot_hide_an_initial_removal() {
    use crate::segment::{RunSums, encode_run};
    let heap = blaze_own::testing::heap();
    let alloc = heap.alloc();
    let kind = SegmentKind::Run;
    let make = |sign, serial| {
        let bytes = with (alloc = alloc) {
            encode_run(kind, &mut [(0, 0, sign)], RunSums::Request, Plant::None, Serial(serial))
        };
        let bytes = must_some(must_ok(bytes, "encode postings"), "nonempty run");
        LinearGuard::new(bytes, |v: CapVec<u8>| v.drop_with(alloc))
    };
    let add = make(1, 2);
    let remove = make(-1, 1);
    let mut view = AnswerView::empty(Plant::None, heap.shared());
    view.tasks = 1;
    with (alloc = alloc) { view.tables.runs.push((0, must_ok(RunView::open(&add, kind, 0), "open addition"))); }
    assert_eq!(view.verify(), Err(AnswerError::Bounds { segment: 0, section: "run key or task", at: 0 }));
    view.cell_count = 1;
    assert_eq!(view.verify(), Ok(()));
    with (alloc = alloc) { view.tables.runs.push((1, must_ok(RunView::open(&remove, kind, 1), "open removal"))); }
    assert_eq!(view.verify(), Err(AnswerError::ReadersSum { kind, cell: CellNo(0), task: TaskId(0), sum: -1 }));
}

#[cfg(test)]
#[test]
fn read_totals_cannot_wrap_across_segments() {
    let prior = RowsBytes { read_count: usize::MAX, ..RowsBytes::default() };
    let more = RowsBytes { read_count: 1, ..RowsBytes::default() };
    assert!(matches!(prior.checked_add(more), Err(AnswerError::Cap { what: "row totals", .. })));
}

#[cfg(test)]
#[test]
fn a_row_cannot_define_another_tasks_cell() {
    use crate::segment::{DictBuilder, RowHead, RowsBuilder};
    let heap = blaze_own::testing::heap();
    let alloc = heap.alloc();
    let mut dict = LinearGuard::new(DictBuilder::new(0, 0), |d: DictBuilder| d.drop_with(alloc));
    let mut rows = LinearGuard::new(RowsBuilder::new(), |r: RowsBuilder| r.drop_with(alloc));
    let head = RowHead {
        task: 1, key: [0; 32], out: [0; 32], serial: 1, file: 0, stage: 0,
        flags: 0, wave: 0, source: [0; 32], findings: 0, record: [0; 32],
    };
    let names = with (alloc = alloc) {
        for id in 0..2 {
            dict.push_task(Name { kind: blaze_drive::key::Kind::FileItems, subject: ContentId([id; 32]) });
        }
        dict.push_cell(TaskId(0), Cell([1; 16]));
        dict.encode(Serial(1))
    };
    let names = LinearGuard::new(names, |v: CapVec<u8>| v.drop_with(alloc));
    let bytes = with (alloc = alloc) {
        rows.push(head, 0, &[0; 4], core::iter::once((0, [1; 32])));
        rows.encode(Serial(1))
    };
    let bytes = must_ok(bytes, "encode rows");
    let bytes = LinearGuard::new(bytes, |v: CapVec<u8>| v.drop_with(alloc));
    let mut view = AnswerView::empty(Plant::None, heap.shared());
    view.tasks = 2;
    view.cell_count = 1;
    with (alloc = alloc) {
        view.tables.dicts.push(((1, 1), must_ok(DictView::open(&names, 1), "open dictionary")));
        view.tables.rows.push((0, must_ok(RowsView::open(&bytes, 0), "open rows")));
    }
    assert_eq!(view.verify(), Err(AnswerError::NotDefiner { task: TaskId(1), cell: CellNo(0) }));
}
