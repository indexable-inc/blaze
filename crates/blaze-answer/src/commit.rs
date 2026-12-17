//! [`Commit`] derives cell moves and reverse postings from each row or tombstone.
//! Both [`Commit::finish`] and [`compact`] produce [`Effects`], the segments followed by the root.

use blaze_drive::cells::Cell;
use blaze_drive::key::{Key, Name};
use blaze_id::ContentId;
use blaze_own::{ABTreeMap, Alloc, BTreeMap, DropWith, LenIdx, LinearGuard, cap::Vec, replace_linear, swap_linear};

use crate::answer::{AnswerView, SegmentRef, encode_root};
use crate::bytes::{bits, len64, pack, packed_bytes};
use crate::segment::{DictBuilder, RowHead, RowView, RowsBuilder, RunSums, SegmentKind, encode_cells, encode_owed, encode_run};
use crate::{AnswerError, CellDigest, CellNo, Flags, LinesKey, MAX_CELLS, MAX_READS_PER_ROW, MAX_RUNS, MAX_SEGMENTS, MAX_SUMMARY, MAX_TASKS, Plant, Serial, TaskId, TreeDigest};

/// A row's fields as the engine's `Row` gives them, less its reads and defines (passed beside it
/// as cell numbers) and its causes and findings (which are records, not the row's).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct RowIn {
    /// The task's key: its kind's tool, its name and its source.
    pub key: Key,
    /// The digest of what it made.
    pub out: ContentId,
    /// The file whose outline lists it (its outline task's id).
    pub file: TaskId,
    /// Its phase: the engine's stage number and the wave inside it.
    pub stage: u8,
    pub wave: u16,
    pub flags: Flags,
    /// What it is planned again from when owed.
    pub source: ContentId,
    /// How many findings its record holds.
    pub findings: u32,
    /// The store key of the record its last entry made (zeros: a plan never made).
    pub record: Key,
}

/// Whether a row with `findings` and `flags` is one with findings: it made some or failed
/// (blaze-engine engine.rs `apply`).
pub fn has_findings(findings: u32, flags: Flags) -> bool {
    findings > 0 || flags.0 & Flags::FAILED != 0
}

/// The file whose plan lists a row of `file` and `flags`: none when made inline.
fn plan_of(file: TaskId, flags: Flags) -> Option<u32> {
    match flags.0 & Flags::INLINE {
        0 => Some(file.0),
        _ => None,
    }
}

/// One write of a commit, in the order [`Effects::writes`] lists it.
#[blaze::linear]
pub enum Write {
    /// A new immutable segment, stored under `at.id`.
    Segment { at: SegmentRef, bytes: Vec<u8> },
    /// The root: the commit itself, written after every segment it names.
    Root { bytes: Vec<u8> },
}

/// What a commit asks of the store: the writes, in order. The root's write is the commit; a
/// crash before it leaves the last root whole.
pub struct Effects<'m> {
    pub serial: Serial,
    lines: LinesKey,
    buffers: LinearGuard<EffectBuffers<'m>, for<'a> fn(EffectBuffers<'a>)>,
}

// Keep the public owner ordinary. A guard consumes the entire linear bundle
// even when a commit fails before writing its root.
#[blaze::linear]
struct EffectBuffers<'m> {
    writes: Vec<Write>,
    segments: Vec<SegmentRef>,
    records: Vec<(Name, Key)>,
    alloc: Alloc<'m>,
}

impl<'m> Effects<'m> {
    fn new(serial: Serial, lines: LinesKey, alloc: Alloc<'m>) -> Self {
        fn release(#[blaze::consumes] buffers: EffectBuffers<'_>) {
            let EffectBuffers { writes, segments, records, alloc } = buffers;
            writes.drop_with_fn(alloc, |write| match write {
                Write::Segment { bytes, .. } | Write::Root { bytes } => bytes.drop_with(alloc),
            });
            (segments, records).drop_with(alloc);
        }
        let buffers = EffectBuffers { writes: Vec::new(), segments: Vec::new(), records: Vec::new(), alloc };
        let release: for<'a> fn(EffectBuffers<'a>) = release;
        Self { serial, lines, buffers: LinearGuard::new(buffers, release) }
    }

    fn push_segment(&mut self, kind: SegmentKind, #[blaze::consumes] bytes: Vec<u8>) {
        let buffers = &mut *self.buffers;
        let alloc = buffers.alloc;
        // Keep ownership until neither table can fail to grow.
        let bytes = LinearGuard::new(bytes, |v: Vec<u8>| v.drop_with(alloc));
        let at = SegmentRef::of(kind, &bytes);
        with (alloc = alloc) {
            buffers.writes.reserve(1);
            buffers.segments.push(at);
            buffers.writes.push(Write::Segment { at, bytes: LinearGuard::dismiss(bytes) });
        }
    }

    fn finish(mut self, tree: &TreeDigest, summary: &[u8], plant: Plant) -> Self {
        let buffers = &mut *self.buffers;
        // Contiguous groups let the sink expand a shared record once regardless
        // of the order in which its tasks completed.
        buffers.records.sort_unstable_by_key(|&(name, record)| (name.kind, record, name.subject));
        with (alloc = buffers.alloc) {
            buffers.writes.reserve(1);
            let bytes = encode_root(self.serial, tree, &self.lines, summary, &buffers.segments);
            let root = Write::Root { bytes };
            if plant == Plant::RootFirst {
                buffers.writes.insert_shift(0, root);
            } else {
                buffers.writes.push(root);
            }
        }
        self
    }

    pub fn writes(&self) -> &[Write] {
        &self.buffers.writes
    }

    /// The reader changes written here, excluding runs carried from earlier commits.
    #[cfg(test)]
    pub(crate) fn written_run(&self) -> Option<&[u8]> {
        self.writes().iter().find_map(|write| match write {
            Write::Segment { at, bytes } if at.kind == SegmentKind::Run => Some(bytes.as_slice()),
            Write::Segment { .. } | Write::Root { .. } => None,
        })
    }

    /// Exactly the segments named in the new root, including carried segments.
    pub fn segments(&self) -> &[SegmentRef] {
        &self.buffers.segments
    }

    pub fn lines(&self) -> LinesKey {
        self.lines
    }

    /// Every payload in this batch's rows segment, grouped by kind and record, with the name needed to
    /// interpret its references when building the segment's reach index.
    pub fn row_records(&self) -> &[(Name, Key)] {
        &self.buffers.records
    }

    /// The root's bytes.
    pub fn root(&self) -> &[u8] {
        self.buffers.writes
            .iter()
            .find_map(|write| match write {
                Write::Root { bytes } => Some(bytes.as_slice()),
                Write::Segment { .. } => None,
            })
            .unwrap_or(&[])
    }
}

/// One request's change to the answer `last`, on the coordinator: it gives ids to new names and
/// cells, computes moves and index changes from each task's new row or tombstone, and writes
/// the next answer's segments and root ([`Commit::finish`]).
pub struct Commit<'v, 'a, 'm> {
    last: &'v AnswerView<'a>,
    serial: Serial,
    plant: Plant,
    buffers: LinearGuard<CommitBuffers<'m>, for<'b> fn(CommitBuffers<'b>)>,
    new_tasks: ABTreeMap<'m, Name, TaskId>,
    new_cells: ABTreeMap<'m, (TaskId, [u8; 16]), CellNo>,
    moved: ABTreeMap<'m, u32, u64>,
    /// Whether each task this request put or retired is owed from now on.
    /// Every successful row or tombstone inserts a key, even when its value
    /// is false. Key presence therefore rules out a second value for the task.
    owed: ABTreeMap<'m, u32, bool>,
}

#[blaze::linear]
struct CommitBuffers<'m> {
    alloc: Alloc<'m>,
    dict: DictBuilder,
    rows: RowsBuilder,
    records: Vec<(Name, Key)>,
    entries: Vec<(u32, u32, i32)>,
    /// The plans' and the findings' changes: (file or 0, task, +1 or -1).
    plans: Vec<(u32, u32, i32)>,
    findings: Vec<(u32, u32, i32)>,
    /// The owed cells, whole, when this request gave them ([`Commit::owe_cells`]).
    owed_cells: Option<Vec<(u32, u64)>>,
}

impl<'v, 'a, 'm> Commit<'v, 'a, 'm> {
    /// The request after `last`: its serial is the next.
    pub fn new(last: &'v AnswerView<'a>, plant: Plant, alloc: Alloc<'m>) -> Commit<'v, 'a, 'm> {
        fn release(#[blaze::consumes] buffers: CommitBuffers<'_>) {
            let CommitBuffers { alloc, dict, rows, records, entries, plans, findings, owed_cells } = buffers;
            (dict, rows).drop_with(alloc);
            (records, owed_cells).drop_with(alloc);
            (entries, (plans, findings)).drop_with(alloc);
        }
        let release: for<'b> fn(CommitBuffers<'b>) = release;
        let buffers = CommitBuffers {
            alloc,
            dict: DictBuilder::new(last.tasks(), last.cells()),
            rows: RowsBuilder::new(),
            records: Vec::new(),
            entries: Vec::new(),
            plans: Vec::new(),
            findings: Vec::new(),
            owed_cells: None,
        };
        Commit {
            last,
            serial: Serial(last.serial().0 + 1),
            plant,
            buffers: LinearGuard::new(buffers, release),
            new_tasks: BTreeMap::new_in(alloc),
            new_cells: BTreeMap::new_in(alloc),
            moved: BTreeMap::new_in(alloc),
            owed: BTreeMap::new_in(alloc),
        }
    }

    /// The plans, findings and owed changes of `task` going from `old` to `new` (its file, flags
    /// and findings; `None`: retired): kinds 5 to 7 derived from the rows, never given apart.
    fn index(&mut self, task: TaskId, old: Option<RowView<'_>>, new: Option<(TaskId, Flags, u32)>) using alloc: Alloc<'_> {
        let was = old.and_then(|row| plan_of(row.file(), row.flags()));
        let now = new.and_then(|(file, flags, _)| plan_of(file, flags));
        if was != now {
            if let Some(file) = was {
                if !(self.plant == Plant::PlanKeptOnRetire && new.is_none()) {
                    self.buffers.plans.push((file, task.0, -1));
                }
            }
            if let Some(file) = now {
                self.buffers.plans.push((file, task.0, 1));
            }
        }
        let had = old.is_some_and(|row| has_findings(row.findings(), row.flags()));
        let has = new.is_some_and(|(_, flags, findings)| has_findings(findings, flags));
        match (had, has) {
            (false, true) => self.buffers.findings.push((0, task.0, 1)),
            (true, false) if self.plant != Plant::FindingsKeptOnClear => self.buffers.findings.push((0, task.0, -1)),
            (false, false) | (true, true) | (true, false) => {}
        }
        let owed_now = new.is_some_and(|(_, flags, _)| flags.0 & Flags::OWED != 0);
        let kept = self.plant == Plant::OwedKeptOnRetire && new.is_none() && self.last.is_owed(task);
        self.owed.insert(task.0, owed_now || kept);
    }

    /// The owed cells from this request on, whole, each with the request it moved in. Not given:
    /// the last answer's stand.
    pub fn owe_cells(&mut self, cells: &[(CellNo, Serial)]) -> Result<(), AnswerError> {
        let alloc = self.buffers.alloc;
        let mut sorted = LinearGuard::new(
            with alloc = alloc { Vec::with_capacity(cells.len().min(4096)) },
            |v: Vec<(u32, u64)>| v.drop_with(alloc),
        );
        for (i, (cell, at)) in cells.iter().enumerate() {
            if cell.0 >= self.cells() {
                return Err(AnswerError::UnknownCell { cell: *cell });
            }
            if at.0 == 0 || *at > self.serial {
                return Err(AnswerError::Bounds { segment: crate::ROOT, section: "owed cell movement serial", at: i });
            }
            with alloc = alloc { sorted.push((cell.0, at.0)); }
        }
        sorted.sort_unstable();
        for (prev, next) in sorted.iter().zip(sorted.iter().skip(1)) {
            if prev.0 == next.0 {
                return Err(AnswerError::OwedTwice { cell: CellNo(next.0) });
            }
        }
        if let Some(old) = replace_linear(&mut self.buffers.owed_cells, Some(LinearGuard::dismiss(sorted))) {
            old.drop_with(alloc);
        }
        Ok(())
    }

    /// The owed tasks after this request, ascending: the last's under this request's changes.
    fn owed_after(&self) -> Vec<u32> using alloc: Alloc<'_> {
        let mut out = LinearGuard::new(Vec::new(), |v: Vec<u32>| v.drop_with(alloc));
        out.extend_from_iter(self.last.owed().map(|task| task.0).filter(|task| !self.owed.contains_key(task)));
        out.extend_from_iter(self.owed.iter().filter(|(_, owed)| **owed).map(|(task, _)| *task));
        out.sort_unstable();
        LinearGuard::dismiss(out)
    }

    pub fn serial(&self) -> Serial {
        self.serial
    }

    fn tasks(&self) -> u32 {
        self.last.tasks() + self.buffers.dict.tasks()
    }

    fn cells(&self) -> u32 {
        self.last.cells() + self.buffers.dict.cells()
    }

    /// The id of `name`, given now when the answer has none (ids in call order).
    pub fn task(&mut self, name: Name) -> Result<TaskId, AnswerError> {
        if let Some(task) = self.last.task(&name).or_else(|| self.new_tasks.get(&name).copied()) {
            return Ok(task);
        }
        if self.tasks() >= MAX_TASKS {
            return Err(AnswerError::Cap { what: "task ids", cap: u64::from(MAX_TASKS) });
        }
        let task = TaskId(self.tasks());
        with alloc = self.buffers.alloc { self.buffers.dict.push_task(name); }
        self.new_tasks.insert(name, task);
        Ok(task)
    }

    /// The number of the cell `cell` of `definer`, given now when the answer has none.
    pub fn cell(&mut self, definer: TaskId, cell: Cell) -> Result<CellNo, AnswerError> {
        self.known_task(definer)?;
        if let Some(no) = self.last.cell_of(definer, &cell).or_else(|| self.new_cells.get(&(definer, cell.0)).copied()) {
            return Ok(no);
        }
        if self.cells() >= MAX_CELLS {
            return Err(AnswerError::Cap { what: "cell numbers", cap: u64::from(MAX_CELLS) });
        }
        let no = CellNo(self.cells());
        with alloc = self.buffers.alloc { self.buffers.dict.push_cell(definer, cell); }
        self.new_cells.insert((definer, cell.0), no);
        Ok(no)
    }

    fn known_task(&self, task: TaskId) -> Result<(), AnswerError> {
        match task.0 < self.tasks() {
            true => Ok(()),
            false => Err(AnswerError::UnknownTask { task }),
        }
    }

    fn definer(&self, cell: CellNo) -> Result<TaskId, AnswerError> {
        if cell.0 < self.last.cells() {
            return self.last.definer(cell).ok_or(AnswerError::UnknownCell { cell });
        }
        match cell.0 < self.cells() {
            true => self.buffers.dict.definer((cell.0 - self.last.cells()).to_usize()).ok_or(AnswerError::UnknownCell { cell }),
            false => Err(AnswerError::UnknownCell { cell }),
        }
    }

    fn check_value(&self, task: TaskId) -> Result<(), AnswerError> {
        self.known_task(task)?;
        match self.owed.contains_key(&task.0) {
            true => Err(AnswerError::TwoValues { task }),
            false => Ok(()),
        }
    }

    /// `cell` of `task` now holds `digest`: it moves in this request.
    fn moves(&mut self, task: TaskId, cell: CellNo, digest: CellDigest) {
        let mut at = self.serial.0;
        if self.plant == Plant::GenerationByDigest {
            if let Some(older) = self.last.versions(task).find(|row| row.digest_of(cell) == Some(digest)) {
                at = older.serial().0;
            }
        }
        self.moved.insert(cell.0, at);
    }

    /// `task`'s row as this request made it: `reads` in the order it read them, `defines` in any
    /// order. Each define whose digest differs from the cell's today moves the cell, and each cell
    /// the old row defined and this one does not moves to absent.
    pub fn put_row(&mut self, task: TaskId, row: &RowIn, reads: &[CellNo], defines: &[(CellNo, CellDigest)]) -> Result<(), AnswerError> {
        self.put_row_from(task, row, reads, defines, self.serial)
    }

    /// [`Commit::put_row`] with the serial the row stands from: this request's, or an earlier one
    /// (blaze-engine overlay.rs "Generations": a row that saw a digest the request does not end
    /// with stands from the one before; a carried row's plan changed keeps its own). Past this
    /// request's serial is [`AnswerError::RowSerial`].
    pub fn put_row_from(&mut self, task: TaskId, row: &RowIn, reads: &[CellNo], defines: &[(CellNo, CellDigest)], from: Serial) -> Result<(), AnswerError> {
        if from > self.serial {
            return Err(AnswerError::RowSerial { task, serial: from });
        }
        if !crate::segment::valid_flags(row.flags, reads.len(), defines.len()) {
            return Err(AnswerError::Bounds { segment: crate::ROOT, section: "row flags", at: task.0.to_usize() });
        }
        self.check_value(task)?;
        self.known_task(row.file)?;
        let read_count = u32::from_usize(reads.len())
            .filter(|count| count.to_usize() <= MAX_READS_PER_ROW)
            .ok_or(AnswerError::Cap { what: "reads a row", cap: len64(MAX_READS_PER_ROW) })?;
        for cell in reads.iter() {
            if cell.0 >= self.cells() {
                return Err(AnswerError::UnknownCell { cell: *cell });
            }
        }
        let alloc = self.buffers.alloc;
        let mut sorted = LinearGuard::new(
            with alloc = alloc { Vec::from_slice(defines) },
            |v: Vec<(CellNo, CellDigest)>| v.drop_with(alloc),
        );
        sorted.sort_unstable_by_key(|(cell, _)| *cell);
        let mut previous = None;
        for &(cell, _) in sorted.iter() {
            if previous.replace(cell) == Some(cell) {
                return Err(AnswerError::DefinedTwice { task, cell });
            }
            if self.definer(cell)? != task {
                return Err(AnswerError::NotDefiner { task, cell });
            }
        }
        let name = if task.0 < self.buffers.dict.first_task {
            self.last.name(task).ok_or(AnswerError::UnknownTask { task })?
        } else {
            self.buffers.dict.name(task).ok_or(AnswerError::UnknownTask { task })?
        };
        let last = self.last;
        let old = last.row(task);
        self.replace_reads(task, old, reads)?;
        for (cell, digest) in sorted.iter() {
            let was = old.and_then(|row| row.digest_of(*cell)).unwrap_or(CellDigest::ABSENT);
            if was != *digest {
                self.moves(task, *cell, *digest);
            }
        }
        if let Some(old) = old {
            for (cell, was) in old.defines() {
                if was != CellDigest::ABSENT && sorted.binary_search_by_key(&cell, |(c, _)| *c).is_err() {
                    self.moves(task, cell, CellDigest::ABSENT);
                }
            }
        }
        let (base, top) = reads.iter().fold((u32::MAX, 0u32), |(lo, hi), cell| (lo.min(cell.0), hi.max(cell.0)));
        let base = if reads.is_empty() { 0 } else { base };
        let width = if reads.is_empty() { 0 } else { bits(top - base) };
        let mut packed = LinearGuard::new(
            with alloc = alloc { Vec::with_capacity(4 + packed_bytes(reads.len(), width)) },
            |v: Vec<u8>| v.drop_with(alloc),
        );
        with alloc = alloc {
            packed.extend_from_slice(&base.to_le_bytes());
            pack(&mut packed, reads.iter().map(|cell| cell.0), base, width);
        }
        let meta = read_count | (width << 24);
        let head = RowHead {
            task: task.0,
            key: row.key.0.0,
            out: row.out.0,
            serial: from.0,
            file: row.file.0,
            stage: row.stage,
            flags: row.flags.0,
            wave: row.wave,
            source: row.source.0,
            findings: row.findings,
            record: row.record.0.0,
        };
        with alloc = alloc {
            self.buffers.rows.push(head, meta, &packed, sorted.iter().map(|(cell, digest)| (cell.0, digest.0)));
        }
        with alloc = alloc {
            if row.record != Key::default() {
                self.buffers.records.push((name, row.record));
            }
            self.index(task, old, Some((row.file, row.flags, row.findings)));
        }
        Ok(())
    }

    /// Retire `task` with a tombstone, remove its reader postings and move its defines to absent.
    pub fn retire(&mut self, task: TaskId) -> Result<(), AnswerError> {
        self.check_value(task)?;
        let last = self.last;
        let Some(old) = last.row(task) else { return Err(AnswerError::NoRow { task }) };
        self.replace_reads(task, Some(old), &[])?;
        for (cell, was) in old.defines() {
            if was != CellDigest::ABSENT {
                self.moves(task, cell, CellDigest::ABSENT);
            }
        }
        with alloc = self.buffers.alloc {
            self.buffers.rows.tomb(task);
            self.index(task, Some(old), None);
        }
        Ok(())
    }

    fn distinct(cells: impl Iterator<Item = CellNo>) -> Vec<CellNo> using alloc: Alloc<'_> {
        let mut out = LinearGuard::new(Vec::new(), |v: Vec<CellNo>| v.drop_with(alloc));
        out.extend_from_iter(cells);
        out.sort_unstable();
        out.dedup();
        LinearGuard::dismiss(out)
    }

    /// Rows preserve order and repetitions. Each distinct cell has just one posting per reader.
    fn replace_reads(&mut self, task: TaskId, old: Option<RowView<'_>>, new: &[CellNo]) -> Result<(), AnswerError> {
        if old.is_none() && new.is_empty() {
            return Ok(());
        }
        if old.is_some_and(|row| row.reads().eq(new.iter().copied())) {
            return Ok(());
        }
        let alloc = self.buffers.alloc;
        let was = LinearGuard::new(
            with alloc = alloc { Self::distinct(old.into_iter().flat_map(|row| {
                // A zero-width list stores one base even for 2^24 - 1 reads.
                // Only one copy participates in the reverse index.
                let reads = row.reads();
                let count = if row.packed().1.len() == 4 { 1 } else { reads.len() };
                reads.take(count)
            })) },
            |v: Vec<CellNo>| v.drop_with(alloc),
        );
        let now = LinearGuard::new(
            with alloc = alloc { Self::distinct(new.iter().copied()) },
            |v: Vec<CellNo>| v.drop_with(alloc),
        );
        let mut added = now.iter().copied().peekable();
        for cell in was.iter().copied() {
            while let Some(next) = added.next_if(|next| *next < cell) {
                with alloc = alloc { self.buffers.entries.push((next.0, task.0, 1)); }
            }
            if added.next_if_eq(&cell).is_some() {
                continue;
            }
            if self.plant == Plant::LastReaderRemovalDropped && self.last.readers(cell, alloc)?.as_slice() == [task] {
                continue;
            }
            with alloc = alloc { self.buffers.entries.push((cell.0, task.0, -1)); }
        }
        with alloc = alloc {
            self.buffers.entries.extend_from_iter(added.map(|cell| (cell.0, task.0, 1)));
        }
        Ok(())
    }

    /// `cell` moves in this request though no define of it changed: a row this request put saw
    /// another digest of it than the request ends with (blaze-engine overlay.rs "Generations").
    /// `true`: no define had moved it already.
    pub fn move_cell(&mut self, cell: CellNo) -> Result<bool, AnswerError> {
        if cell.0 >= self.cells() {
            return Err(AnswerError::UnknownCell { cell });
        }
        Ok(self.moved.insert(cell.0, self.serial.0).is_none())
    }

    /// The cells this request moved so far, ascending: whose readers the engine runs again.
    pub fn moved(&self) -> impl Iterator<Item = CellNo> + '_ {
        self.moved.keys().map(|cell| CellNo(*cell))
    }

    /// The next answer: its new segments and its root over them and every live segment of the
    /// last. Past [`MAX_SEGMENTS`] segments or [`MAX_RUNS`] runs it is
    /// [`AnswerError::CompactionOwed`], and nothing is written.
    pub fn finish(mut self, tree: &TreeDigest, summary: &[u8], lines: &LinesKey) -> Result<Effects<'m>, AnswerError> {
        if self.serial.0 == u64::MAX {
            return Err(AnswerError::Cap { what: "request serial", cap: u64::MAX - 1 });
        }
        if summary.len() > MAX_SUMMARY {
            return Err(AnswerError::Cap { what: "summary bytes", cap: len64(MAX_SUMMARY) });
        }
        let alloc = self.buffers.alloc;
        let serial = self.serial;
        let mut effects = Effects::new(serial, *lines, alloc);
        swap_linear(&mut effects.buffers.records, &mut self.buffers.records);
        let buffers = &mut *self.buffers;
        for (kind, entries) in [(SegmentKind::Run, &mut buffers.entries), (SegmentKind::Plans, &mut buffers.plans), (SegmentKind::Findings, &mut buffers.findings)] {
            let run = with (alloc = alloc) { encode_run(kind, entries, RunSums::Request, self.plant, serial)? };
            if let Some(run) = run {
                effects.push_segment(kind, run);
            }
        }
        if !self.moved.is_empty() {
            let mut moved = LinearGuard::new(
                with alloc = alloc { Vec::with_capacity(self.moved.len().min(4096)) },
                |v: Vec<(u32, u64)>| v.drop_with(alloc),
            );
            with alloc = alloc { moved.extend_from_iter(self.moved.iter().map(|(cell, at)| (*cell, *at))); }
            effects.push_segment(SegmentKind::Cells, with (alloc = alloc) { encode_cells(SegmentKind::Cells, &moved, serial)? });
        }
        // The whole sets: written when they changed, the last's then dropped from the root; an
        // emptied set is an empty segment, so it shadows the last's.
        let owed = LinearGuard::new(with alloc = alloc { self.owed_after() }, |v: Vec<u32>| v.drop_with(alloc));
        if !owed.iter().copied().eq(self.last.owed().map(|task| task.0)) {
            effects.push_segment(SegmentKind::Owed, with (alloc = alloc) { encode_owed(&owed, serial)? });
        }
        if let Some(cells) = self.buffers.owed_cells.as_ref() {
            let changed = !cells.iter().copied().eq(self.last.owed_cells().map(|(cell, at)| (cell.0, at.0)));
            let dropped = self.plant == Plant::OwedCellsEmptyDropped && cells.is_empty();
            if changed && !dropped {
                effects.push_segment(SegmentKind::OwedCells, with (alloc = alloc) { encode_cells(SegmentKind::OwedCells, cells, serial)? });
            }
        }
        if !self.buffers.rows.is_empty() {
            let bytes = LinearGuard::new(
                with (alloc = alloc) { self.buffers.rows.encode(serial)? },
                |v: Vec<u8>| v.drop_with(alloc),
            );
            // Zero-width read lists can exceed a 32-bit count across otherwise valid segments.
            if usize::BITS == 32 {
                let rows = crate::segment::RowsView::open(&bytes, 0)?;
                self.last.rows_bytes().checked_add(rows.bytes())?;
            }
            effects.push_segment(SegmentKind::Rows, LinearGuard::dismiss(bytes));
        }
        if self.buffers.dict.tasks() > 0 || self.buffers.dict.cells() > 0 {
            DictBuilder::check_size(self.buffers.dict.tasks(), self.buffers.dict.cells())?;
            effects.push_segment(SegmentKind::Dict, with (alloc = alloc) { self.buffers.dict.encode(serial) });
        }
        let refs = &mut effects.buffers.segments;
        let replaced = refs.iter().filter(|one| one.kind.is_whole()).fold(0u16, |mask, one| mask | (1 << one.kind.as_u8()));
        with alloc = alloc {
            refs.reserve(self.last.segments().len().min(MAX_SEGMENTS));
            refs.extend_from_iter(self.last.segments().iter().filter(|one| replaced & (1 << one.kind.as_u8()) == 0).copied());
        }
        let runs = refs.iter().filter(|one| one.kind.is_run()).count();
        if runs > MAX_RUNS {
            return Err(AnswerError::CompactionOwed { what: "runs", count: runs, cap: MAX_RUNS });
        }
        if refs.len() > MAX_SEGMENTS {
            return Err(AnswerError::CompactionOwed { what: "segments", count: refs.len(), cap: MAX_SEGMENTS });
        }
        Ok(effects.finish(tree, summary, self.plant))
    }
}

/// The answer `last` as one segment of each kind: every task's row today (read lists copied as
/// stored), every cell that ever moved, every run merged with cancelled pairs dropped. The same
/// serial, tree, summary and lines; the old segments stay readable until the caller deletes them
/// after the new root is written.
pub fn compact<'m>(last: &AnswerView<'_>, plant: Plant, alloc: Alloc<'m>) -> Result<Effects<'m>, AnswerError> {
    DictBuilder::check_size(last.tasks(), last.cells())?;
    let serial = last.serial();
    let mut effects = Effects::new(serial, last.lines(), alloc);
    let mut dict = LinearGuard::new(DictBuilder::new(0, 0), |d: DictBuilder| d.drop_with(alloc));
    let mut rows = LinearGuard::new(RowsBuilder::new(), |r: RowsBuilder| r.drop_with(alloc));
    for t in 0..last.tasks() {
        let task = TaskId(t);
        let name = last.name(task).ok_or(AnswerError::UnknownTask { task })?;
        with alloc = alloc { dict.push_task(name); }
        let Some(row) = last.row(task) else { continue };
        let head = RowHead {
            task: t,
            key: row.key().0.0,
            out: row.out().0,
            serial: row.serial().0,
            file: row.file().0,
            stage: row.stage(),
            flags: row.flags().0,
            wave: row.wave(),
            source: row.source().0,
            findings: row.findings(),
            record: if plant == Plant::RecordDropped { [0; 32] } else { row.record().0.0 },
        };
        let (meta, packed) = row.packed();
        with alloc = alloc {
            let record = Key(ContentId(head.record));
            if record != Key::default() {
                effects.buffers.records.push((name, record));
            }
            rows.push(head, meta, packed, row.defines().map(|(cell, digest)| (cell.0, digest.0)));
        }
    }
    let mut moved = LinearGuard::new(Vec::new(), |v: Vec<(u32, u64)>| v.drop_with(alloc));
    for c in 0..last.cells() {
        let cell = CellNo(c);
        let (definer, key) = last.cell_key(cell).ok_or(AnswerError::UnknownCell { cell })?;
        with alloc = alloc { dict.push_cell(definer, key); }
        let at = last.moved(cell);
        if at.0 > 0 {
            with alloc = alloc { moved.push((c, at.0)); }
        }
    }
    let mut entries = LinearGuard::new(Vec::new(), |v: Vec<(u32, u32, i32)>| v.drop_with(alloc));
    for kind in [SegmentKind::Run, SegmentKind::Plans, SegmentKind::Findings] {
        entries.clear();
        for run in last.runs(kind) {
            with alloc = alloc { entries.extend_from_iter(run.all()); }
        }
        let run = with (alloc = alloc) { encode_run(kind, &mut entries, RunSums::Whole, plant, serial)? };
        if let Some(run) = run {
            effects.push_segment(kind, run);
        }
    }
    if !moved.is_empty() {
        effects.push_segment(SegmentKind::Cells, with (alloc = alloc) { encode_cells(SegmentKind::Cells, &moved, serial)? });
    }
    let mut owed = LinearGuard::new(Vec::new(), |v: Vec<u32>| v.drop_with(alloc));
    with alloc = alloc { owed.extend_from_iter(last.owed().map(|task| task.0)); }
    if !owed.is_empty() {
        effects.push_segment(SegmentKind::Owed, with (alloc = alloc) { encode_owed(&owed, serial)? });
    }
    let mut owed_cells = LinearGuard::new(Vec::new(), |v: Vec<(u32, u64)>| v.drop_with(alloc));
    with alloc = alloc { owed_cells.extend_from_iter(last.owed_cells().map(|(cell, at)| (cell.0, at.0))); }
    if !owed_cells.is_empty() {
        effects.push_segment(SegmentKind::OwedCells, with (alloc = alloc) { encode_cells(SegmentKind::OwedCells, &owed_cells, serial)? });
    }
    if !rows.is_empty() {
        effects.push_segment(SegmentKind::Rows, with (alloc = alloc) { rows.encode(serial)? });
    }
    if dict.tasks() > 0 || dict.cells() > 0 {
        effects.push_segment(SegmentKind::Dict, with (alloc = alloc) { dict.encode(serial) });
    }
    Ok(effects.finish(&last.tree(), last.summary(), plant))
}

#[cfg(test)]
mod tests {
    use blaze_drive::cells::Cell;
    use blaze_drive::key::{Key, Kind, Name};
    use blaze_id::ContentId;
    use blaze_own::{DropWith, LinearGuard, cap::Vec};

    use super::{Commit, Effects, RowIn, Write};
    use crate::segment::RunView;
    use crate::{
        AnswerError, AnswerView, CellDigest, CellNo, Flags, LinesKey, Plant, SegmentKind,
        Serial, TaskId, TreeDigest, must_ok, must_some,
    };

    fn segment<'a>(effects: &'a Effects<'_>, id: ContentId) -> Option<&'a [u8]> {
        effects.writes().iter().find_map(|write| match write {
            Write::Segment { at, bytes } if at.id == id => Some(bytes.as_slice()),
            Write::Segment { .. } | Write::Root { .. } => None,
        })
    }

    fn input(file: TaskId) -> RowIn {
        RowIn {
            key: Key(ContentId([1; 32])),
            out: ContentId([2; 32]),
            file,
            stage: 5,
            wave: 0,
            flags: Flags(0),
            source: ContentId([3; 32]),
            findings: 0,
            record: Key(ContentId([4; 32])),
        }
    }

    #[test]
    fn rejected_values_leave_the_task_available_for_retry() {
        let heap = blaze_own::testing::heap();
        let empty = AnswerView::empty(Plant::None, heap.shared());
        let mut commit = Commit::new(&empty, Plant::None, heap.alloc());
        let task = must_ok(commit.task(Name { kind: Kind::BodyCheck, subject: ContentId([1; 32]) }), "register task");
        let cell = must_ok(commit.cell(task, Cell([2; 16])), "register cell");
        let row = input(task);
        let define = (cell, CellDigest::of(&row.out));
        assert_eq!(commit.retire(task), Err(AnswerError::NoRow { task }));
        assert_eq!(commit.put_row(task, &input(TaskId(1)), &[], &[]), Err(AnswerError::UnknownTask { task: TaskId(1) }));
        assert_eq!(commit.put_row(task, &row, &[CellNo(1)], &[]), Err(AnswerError::UnknownCell { cell: CellNo(1) }));
        assert_eq!(commit.put_row(task, &row, &[], &[define, define]), Err(AnswerError::DefinedTwice { task, cell }));
        must_ok(commit.put_row(task, &row, &[cell], &[define]), "write row");
        assert_eq!(commit.retire(task), Err(AnswerError::TwoValues { task }));
        let effects = must_ok(commit.finish(&TreeDigest::default(), &[], &LinesKey::default()), "finish commit");
        let view = must_ok(AnswerView::open(effects.root(), |at| segment(&effects, at.id), Plant::None, heap.shared()), "open answer");
        assert_eq!(view.digest(cell), define.1);
        assert_eq!(must_ok(view.readers(cell, heap.alloc()), "read postings").as_slice(), &[task]);
    }

    #[test]
    fn failed_rows_cannot_define_and_unmade_rows_cannot_read_or_define() {
        let heap = blaze_own::testing::heap();
        let empty = AnswerView::empty(Plant::None, heap.shared());
        let mut commit = Commit::new(&empty, Plant::None, heap.alloc());
        let task = must_ok(commit.task(Name { kind: Kind::BodyCheck, subject: ContentId([1; 32]) }), "register task");
        let cell = must_ok(commit.cell(task, Cell([2; 16])), "register cell");
        let failed = RowIn { flags: Flags(Flags::FAILED), ..input(task) };
        let unmade = RowIn { flags: Flags(Flags::UNMADE | Flags::OWED), ..input(task) };
        let defines = [(cell, CellDigest::of(&failed.out))];
        let invalid = Err(AnswerError::Bounds { segment: crate::ROOT, section: "row flags", at: 0 });
        assert_eq!(commit.put_row(task, &failed, &[], &defines), invalid);
        assert_eq!(commit.put_row(task, &unmade, &[], &defines), invalid);
        assert_eq!(commit.put_row(task, &unmade, &[cell], &[]), invalid);
        must_ok(commit.put_row(task, &failed, &[cell], &[]), "write row");
    }

    #[test]
    fn invalid_debt_cannot_replace_the_pending_set_or_hide_a_row() {
        let heap = blaze_own::testing::heap();
        let empty = AnswerView::empty(Plant::None, heap.shared());
        let mut commit = Commit::new(&empty, Plant::None, heap.alloc());
        let task = must_ok(commit.task(Name { kind: Kind::BodyCheck, subject: ContentId([1; 32]) }), "register task");
        let cell = must_ok(commit.cell(task, Cell([2; 16])), "register cell");
        let owed = (cell, commit.serial());
        must_ok(commit.owe_cells(&[owed]), "record owed cells");
        for at in [Serial(0), Serial(2)] {
            assert!(matches!(commit.owe_cells(&[(cell, at)]), Err(AnswerError::Bounds { .. })));
        }
        for flags in [Flags(Flags::UNMADE), Flags(0x80)] {
            let row = RowIn { flags, ..input(task) };
            assert!(matches!(commit.put_row(task, &row, &[], &[]), Err(AnswerError::Bounds { .. })));
        }
        must_ok(commit.put_row(task, &input(task), &[], &[]), "write row");
        let effects = must_ok(commit.finish(&TreeDigest([3; 32]), &[], &LinesKey([0; 32])), "finish commit");
        let view = must_ok(AnswerView::open(effects.root(), |at| segment(&effects, at.id), Plant::None, heap.shared()), "open answer");
        assert!(view.owed_cells().eq([owed]));
        assert_eq!(must_some(view.row(task), "committed row").flags(), Flags(0));
    }

    #[test]
    fn abandoned_and_finished_commits_release_their_buffers() {
        let heap = blaze_own::testing::heap();
        let counting = blaze_own::testing::Counting::new(heap.alloc());
        let erased = blaze_own::Erased::new(&counting);
        let alloc = erased.handle();
        let empty = AnswerView::empty(Plant::None, heap.shared());
        for finish in [false, true] {
            {
                let mut commit = Commit::new(&empty, Plant::None, alloc);
                let task = must_ok(commit.task(Name { kind: Kind::BodyCheck, subject: ContentId([1; 32]) }), "register task");
                let cell = must_ok(commit.cell(task, Cell([2; 16])), "register cell");
                let owed = (cell, commit.serial());
                must_ok(commit.owe_cells(&[owed]), "record owed cells");
                assert!(matches!(commit.owe_cells(&[owed, owed]), Err(AnswerError::OwedTwice { .. })));
                must_ok(commit.owe_cells(&[owed]), "record owed cells");
                must_ok(commit.put_row(task, &input(task), &[cell], &[]), "write row");
                if finish {
                    let effects = must_ok(commit.finish(&TreeDigest([3; 32]), &[], &LinesKey([0; 32])), "finish commit");
                    assert!(!effects.root().is_empty());
                }
            }
            counting.assert_empty();
        }
    }

    /// An edit replaces one of the reader's producers and reorders its remaining observations.
    /// The run has exactly the two membership changes. After restart the removed producer has
    /// no readers, including when its value subsequently moves.
    #[test]
    fn reader_postings_equal_the_membership_difference() {
        const UNCHANGED: u32 = 100_000;
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let empty = AnswerView::empty(Plant::None, heap.shared());
        let mut first = Commit::new(&empty, Plant::None, alloc);
        let producer = must_ok(first.task(Name { kind: Kind::BodyCheck, subject: ContentId([1; 32]) }), "register task");
        let reader = must_ok(first.task(Name { kind: Kind::BodyCheck, subject: ContentId([2; 32]) }), "register task");
        let row = input(reader);
        let mut reads = LinearGuard::new(Vec::new(), |v: Vec<CellNo>| v.drop_with(alloc));
        with alloc = alloc {
            reads.extend_from_iter((0..UNCHANGED + 2).map(|i| {
                must_ok(first.cell(producer, Cell(u128::from(i).to_le_bytes())), "register producer cell")
            }));
        }
        let removed = reads[0];
        let added = must_some(reads.pop(), "spare cell");
        must_ok(first.put_row(reader, &row, &reads, &[]), "write row");
        let base = must_ok(first.finish(&TreeDigest([1; 32]), &[], &LinesKey([0; 32])), "finish commit");
        let last = must_ok(AnswerView::open(base.root(), |at| segment(&base, at.id), Plant::None, heap.shared()), "open answer");
        reads.reverse();
        let mut reorder = Commit::new(&last, Plant::None, alloc);
        must_ok(reorder.put_row(reader, &row, &reads, &[]), "write row");
        let reordered = must_ok(reorder.finish(&TreeDigest([2; 32]), &[], &LinesKey([0; 32])), "finish commit");
        assert!(reordered.written_run().is_none(), "observation order leaves posting membership unchanged");

        *must_some(reads.last_mut(), "last read") = added;
        let mut next = Commit::new(&last, Plant::None, alloc);
        must_ok(next.put_row(reader, &row, &reads, &[]), "write row");
        let edited = must_ok(next.finish(&TreeDigest([2; 32]), &[], &LinesKey([0; 32])), "finish commit");
        let run = must_some(edited.written_run(), "postings for changed membership");
        let changes = must_ok(RunView::open(run, SegmentKind::Run, 0), "open postings");
        assert!(changes.all().eq([(removed.0, reader.0, -1), (added.0, reader.0, 1)]));
        let reopened = must_ok(
            AnswerView::open(
                edited.root(),
                |at| segment(&edited, at.id).or_else(|| segment(&base, at.id)),
                Plant::None,
                heap.shared(),
            ),
            "reopen edited answer",
        );
        assert!(must_some(reopened.row(reader), "committed row").reads().eq(reads.iter().copied()));
        assert_eq!(must_ok(reopened.readers(added, alloc), "read postings").as_slice(), &[reader]);
        let mut moved = Commit::new(&reopened, Plant::None, alloc);
        must_ok(moved.put_row(producer, &row, &[], &[(removed, CellDigest::of(&ContentId([7; 32])))]), "write row");
        assert!(moved.moved().eq([removed]));
        assert!(must_ok(reopened.readers(removed, alloc), "read postings").is_empty(), "moving the removed producer schedules no reader");
    }
}
