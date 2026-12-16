//! A request's operations to the bytes it writes: the coordinator's [`Commit`] (ids, rows,
//! tombstones, the moves they make), each worker's [`RunWriter`] (the reverse entries of the rows
//! it made), and [`compact`]. The output is [`Effects`]: segments, then the root.

use blaze_drive::cells::Cell;
use blaze_drive::key::{Key, Name};
use blaze_id::ContentId;
use blaze_own::{ABTreeMap, ABTreeSet, Alloc, BTreeMap, BTreeSet, DropWith, LinearGuard, cap::Vec, replace_linear, swap_linear};

use crate::answer::{AnswerView, SegmentRef, encode_root};
use crate::bytes::{bits, pack, packed_bytes};
use crate::segment::{DictBuilder, RowHead, RowView, RowsBuilder, RunSums, RunView, SegmentKind, encode_cells, encode_owed, encode_run};
use crate::{AnswerError, CellDigest, CellNo, Flags, INPUT, LinesKey, MAX_CELLS, MAX_READS_PER_ROW, MAX_RUNS, MAX_SEGMENTS, MAX_SUMMARY, MAX_TASKS, Plant, Serial, TaskId, TreeDigest};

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
    records: RowRecords,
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
        let buffers = EffectBuffers { writes: Vec::new(), segments: Vec::new(), records: RowRecords::empty(), alloc };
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

    /// Exactly the segments named in the new root, including carried segments.
    pub fn segments(&self) -> &[SegmentRef] {
        &self.buffers.segments
    }

    pub fn lines(&self) -> LinesKey {
        self.lines
    }

    /// The payloads referenced by the rows segment in this batch of writes, and the
    /// subset whose payloads can own expansion records.
    pub fn row_records(&self) -> (&[Key], &[(Name, Key)]) {
        (&self.buffers.records.keys, &self.buffers.records.scopes)
    }

    /// The root's bytes.
    pub fn root(&self) -> &[u8] {
        self.buffers.writes
            .iter()
            .find_map(|write| match write {
                Write::Root { bytes } => Some(&bytes[..]),
                Write::Segment { .. } => None,
            })
            .expect("every effects lists its root")
    }
}

#[blaze::linear]
struct RowRecords {
    keys: Vec<Key>,
    scopes: Vec<(Name, Key)>,
}

impl<'a> DropWith<Alloc<'a>> for RowRecords {
    fn drop_with(self, alloc: Alloc<'a>) {
        self.keys.drop_with(alloc);
        self.scopes.drop_with(alloc);
    }
}

impl RowRecords {
    fn empty() -> Self {
        Self { keys: Vec::new(), scopes: Vec::new() }
    }

    fn add(&mut self, name: Name, key: Key) using alloc: Alloc<'_> {
        if key != Key::default() {
            self.keys.push(key);
            if name.kind == blaze_drive::Kind::CrateScope {
                self.scopes.push((name, key));
            }
        }
    }
}

/// One request's change to the answer `last`, on the coordinator: it gives ids to new names and
/// cells, takes each task's new row or tombstone and computes the cells they move, takes the
/// workers' runs, and writes the next answer's segments and root ([`Commit::finish`]).
pub struct Commit<'v, 'a, 'm> {
    last: &'v AnswerView<'a>,
    serial: Serial,
    plant: Plant,
    buffers: LinearGuard<CommitBuffers<'m>, for<'b> fn(CommitBuffers<'b>)>,
    new_tasks: ABTreeMap<'m, Name, TaskId>,
    new_cells: ABTreeMap<'m, (TaskId, [u8; 16]), CellNo>,
    touched: ABTreeSet<'m, TaskId>,
    moved: ABTreeMap<'m, u32, u64>,
    /// Whether each task this request put or retired is owed from now on.
    owed: ABTreeMap<'m, u32, bool>,
}

#[blaze::linear]
struct CommitBuffers<'m> {
    alloc: Alloc<'m>,
    dict: DictBuilder,
    rows: RowsBuilder,
    records: RowRecords,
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
            records: RowRecords::empty(),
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
            touched: BTreeSet::new_in(alloc),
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
            _ => {}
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
            with alloc = alloc { Vec::with_capacity(cells.len()) },
            |v: Vec<(u32, u64)>| v.drop_with(alloc),
        );
        for (cell, at) in cells.iter() {
            if cell.0 >= self.cells() {
                return Err(AnswerError::UnknownCell { cell: *cell });
            }
            with alloc = alloc { sorted.push((cell.0, at.0)); }
        }
        sorted.sort_unstable();
        for j in 1..sorted.len() {
            if sorted[j - 1].0 == sorted[j].0 {
                return Err(AnswerError::OwedTwice { cell: CellNo(sorted[j].0) });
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
            true => Ok(self.buffers.dict.definer(usize::try_from(cell.0 - self.last.cells()).expect("local cell index fits in usize"))),
            false => Err(AnswerError::UnknownCell { cell }),
        }
    }

    fn give_value(&mut self, task: TaskId) -> Result<(), AnswerError> {
        self.known_task(task)?;
        match self.touched.insert(task) {
            true => Ok(()),
            false => Err(AnswerError::TwoValues { task }),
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
        self.give_value(task)?;
        self.known_task(row.file)?;
        if reads.len() > MAX_READS_PER_ROW {
            return Err(AnswerError::Cap { what: "reads a row", cap: u64::try_from(MAX_READS_PER_ROW).expect("read cap fits in u64") });
        }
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
        for j in 0..sorted.len() {
            let cell = sorted[j].0;
            if j > 0 && sorted[j - 1].0 == cell {
                return Err(AnswerError::DefinedTwice { task, cell });
            }
            if self.definer(cell)? != task {
                return Err(AnswerError::NotDefiner { task, cell });
            }
        }
        let last = self.last;
        let old = last.row(task);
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
        let meta = u32::try_from(reads.len()).expect("row read count is capped at 24 bits") | (width << 24);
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
        let name = if task.0 < self.buffers.dict.first_task {
            self.last.name(task).ok_or(AnswerError::UnknownTask { task })?
        } else {
            self.buffers.dict.name(task)
        };
        with alloc = alloc {
            self.buffers.records.add(name, row.record);
            self.index(task, old, Some((row.file, row.flags, row.findings)));
        }
        Ok(())
    }

    /// `task` has no row from this request on: a tombstone, and every cell it defined moves to
    /// absent. Its reverse entries are its worker's ([`RunWriter::row_retired`]).
    pub fn retire(&mut self, task: TaskId) -> Result<(), AnswerError> {
        self.give_value(task)?;
        let last = self.last;
        let Some(old) = last.row(task) else { return Err(AnswerError::NoRow { task }) };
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

    /// A worker's run ([`RunWriter::finish`]): merged into this request's one run.
    pub fn add_run(&mut self, bytes: &[u8]) -> Result<(), AnswerError> {
        let run = RunView::open(bytes, SegmentKind::Run, INPUT)?;
        run.verify(INPUT)?;
        for (cell, task, sign) in run.all() {
            self.known_task(TaskId(task))?;
            if cell >= self.cells() {
                return Err(AnswerError::UnknownCell { cell: CellNo(cell) });
            }
            if self.plant == Plant::LastReaderRemovalDropped && sign == -1 && self.last.readers(CellNo(cell), self.buffers.alloc)?.as_slice() == [TaskId(task)] {
                continue;
            }
            with alloc = self.buffers.alloc { self.buffers.entries.push((cell, task, sign)); }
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
        if summary.len() > MAX_SUMMARY {
            return Err(AnswerError::Cap { what: "summary bytes", cap: u64::try_from(MAX_SUMMARY).expect("summary cap fits in u64") });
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
                with alloc = alloc { Vec::with_capacity(self.moved.len()) },
                |v: Vec<(u32, u64)>| v.drop_with(alloc),
            );
            with alloc = alloc { moved.extend_from_iter(self.moved.iter().map(|(cell, at)| (*cell, *at))); }
            effects.push_segment(SegmentKind::Cells, with (alloc = alloc) { encode_cells(SegmentKind::Cells, &moved, serial) });
        }
        // The whole sets: written when they changed, the last's then dropped from the root; an
        // emptied set is an empty segment, so it shadows the last's.
        let owed = LinearGuard::new(with alloc = alloc { self.owed_after() }, |v: Vec<u32>| v.drop_with(alloc));
        if !owed.iter().copied().eq(self.last.owed().map(|task| task.0)) {
            effects.push_segment(SegmentKind::Owed, with (alloc = alloc) { encode_owed(&owed, serial) });
        }
        if let Some(cells) = self.buffers.owed_cells.as_ref() {
            let changed = !cells.iter().copied().eq(self.last.owed_cells().map(|(cell, at)| (cell.0, at.0)));
            let dropped = self.plant == Plant::OwedCellsEmptyDropped && cells.is_empty();
            if changed && !dropped {
                effects.push_segment(SegmentKind::OwedCells, with (alloc = alloc) { encode_cells(SegmentKind::OwedCells, cells, serial) });
            }
        }
        if !self.buffers.rows.is_empty() {
            effects.push_segment(SegmentKind::Rows, with (alloc = alloc) { self.buffers.rows.encode(serial)? });
        }
        if self.buffers.dict.tasks() > 0 || self.buffers.dict.cells() > 0 {
            effects.push_segment(SegmentKind::Dict, with (alloc = alloc) { self.buffers.dict.encode(serial) });
        }
        let refs = &mut effects.buffers.segments;
        let replaced = refs.iter().filter(|one| one.kind.is_whole()).fold(0u16, |mask, one| mask | (1 << one.kind.as_u8()));
        with alloc = alloc {
            refs.reserve(self.last.segments().len());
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

/// One worker's reverse entries for the rows it made: (cell, task, +1) for a cell a row reads now
/// and did not, -1 for one it read and does not. Its bytes go to [`Commit::add_run`].
pub struct RunWriter<'m> {
    serial: Serial,
    run: LinearGuard<RunEntries<'m>, for<'a> fn(RunEntries<'a>)>,
}

#[blaze::linear]
struct RunEntries<'m> {
    alloc: Alloc<'m>,
    entries: Vec<(u32, u32, i32)>,
}

impl<'m> RunWriter<'m> {
    /// A worker's writer for the request of `serial`.
    pub fn new(serial: Serial, alloc: Alloc<'m>) -> RunWriter<'m> {
        fn release(#[blaze::consumes] run: RunEntries<'_>) {
            let RunEntries { alloc, entries } = run;
            entries.drop_with(alloc);
        }
        let release: for<'a> fn(RunEntries<'a>) = release;
        RunWriter { serial, run: LinearGuard::new(RunEntries { alloc, entries: Vec::new() }, release) }
    }

    pub fn read_added(&mut self, cell: CellNo, task: TaskId) {
        with alloc = self.run.alloc { self.run.entries.push((cell.0, task.0, 1)); }
    }

    pub fn read_removed(&mut self, cell: CellNo, task: TaskId) {
        with alloc = self.run.alloc { self.run.entries.push((cell.0, task.0, -1)); }
    }

    fn distinct(cells: impl Iterator<Item = CellNo>) -> Vec<CellNo> using alloc: Alloc<'_> {
        let mut out = LinearGuard::new(Vec::new(), |v: Vec<CellNo>| v.drop_with(alloc));
        out.extend_from_iter(cells);
        out.sort_unstable();
        let mut len = 0;
        for i in 0..out.len() {
            if len == 0 || out[i] != out[len - 1] {
                out.as_mut_slice().swap(i, len);
                len += 1;
            }
        }
        out.truncate(len);
        LinearGuard::dismiss(out)
    }

    /// `task`'s row was `old` (as the last answer has it) and now reads `new`.
    pub fn row_reads(&mut self, task: TaskId, old: Option<RowView<'_>>, new: &[CellNo]) {
        let alloc = self.run.alloc;
        let was = LinearGuard::new(
            with alloc = alloc { Self::distinct(old.into_iter().flat_map(|row| row.reads())) },
            |v: Vec<CellNo>| v.drop_with(alloc),
        );
        let now = LinearGuard::new(
            with alloc = alloc { Self::distinct(new.iter().copied()) },
            |v: Vec<CellNo>| v.drop_with(alloc),
        );
        let (mut i, mut j) = (0, 0);
        while i < was.len() || j < now.len() {
            match (was.get(i), now.get(j)) {
                (Some(a), Some(b)) if a == b => {
                    i += 1;
                    j += 1;
                }
                (Some(a), Some(b)) if a < b => {
                    self.read_removed(*a, task);
                    i += 1;
                }
                (Some(a), None) => {
                    self.read_removed(*a, task);
                    i += 1;
                }
                (_, Some(b)) => {
                    self.read_added(*b, task);
                    j += 1;
                }
                (None, None) => break,
            }
        }
    }

    /// `task`'s row `old` is retired: it reads nothing.
    pub fn row_retired(&mut self, task: TaskId, old: RowView<'_>) {
        self.row_reads(task, Some(old), &[]);
    }

    /// The worker's run; `None` when it changed no reader.
    pub fn finish(mut self) -> Result<Option<impl core::ops::Deref<Target = Vec<u8>> + 'm>, AnswerError> {
        let run = &mut *self.run;
        let alloc = run.alloc;
        let bytes = with (alloc = alloc) {
            encode_run(SegmentKind::Run, &mut run.entries, RunSums::Request, Plant::None, self.serial)?
        };
        Ok(bytes.map(|v| LinearGuard::new(v, move |bytes: Vec<u8>| bytes.drop_with(alloc))))
    }
}

/// The answer `last` as one segment of each kind: every task's row today (read lists copied as
/// stored), every cell that ever moved, every run merged with cancelled pairs dropped. The same
/// serial, tree, summary and lines; the old segments stay readable until the caller deletes them
/// after the new root is written.
pub fn compact<'m>(last: &AnswerView<'_>, plant: Plant, alloc: Alloc<'m>) -> Result<Effects<'m>, AnswerError> {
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
            effects.buffers.records.add(name, Key(ContentId(head.record)));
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
        effects.push_segment(SegmentKind::Cells, with (alloc = alloc) { encode_cells(SegmentKind::Cells, &moved, serial) });
    }
    let mut owed = LinearGuard::new(Vec::new(), |v: Vec<u32>| v.drop_with(alloc));
    with alloc = alloc { owed.extend_from_iter(last.owed().map(|task| task.0)); }
    if !owed.is_empty() {
        effects.push_segment(SegmentKind::Owed, with (alloc = alloc) { encode_owed(&owed, serial) });
    }
    let mut owed_cells = LinearGuard::new(Vec::new(), |v: Vec<(u32, u64)>| v.drop_with(alloc));
    with alloc = alloc { owed_cells.extend_from_iter(last.owed_cells().map(|(cell, at)| (cell.0, at.0))); }
    if !owed_cells.is_empty() {
        effects.push_segment(SegmentKind::OwedCells, with (alloc = alloc) { encode_cells(SegmentKind::OwedCells, &owed_cells, serial) });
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
    use super::*;
    use blaze_drive::key::Kind;

    fn segment<'a>(effects: &'a Effects<'_>, id: ContentId) -> Option<&'a [u8]> {
        effects.writes().iter().find_map(|write| match write {
            Write::Segment { at, bytes } if at.id == id => Some(bytes.as_slice()),
            _ => None,
        })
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
                let task = commit.task(Name { kind: Kind::BodyCheck, subject: ContentId([1; 32]) }).unwrap();
                let cell = commit.cell(task, Cell([2; 16])).unwrap();
                let owed = (cell, commit.serial());
                commit.owe_cells(&[owed]).unwrap();
                assert!(matches!(commit.owe_cells(&[owed, owed]), Err(AnswerError::OwedTwice { .. })));
                commit.owe_cells(&[owed]).unwrap();
                let mut writer = RunWriter::new(commit.serial(), alloc);
                writer.read_added(cell, task);
                if finish {
                    commit.add_run(&writer.finish().unwrap().unwrap()).unwrap();
                    let effects = commit.finish(&TreeDigest([3; 32]), &[], &LinesKey([0; 32])).unwrap();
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
        let producer = first.task(Name { kind: Kind::BodyCheck, subject: ContentId([1; 32]) }).unwrap();
        let reader = first.task(Name { kind: Kind::BodyCheck, subject: ContentId([2; 32]) }).unwrap();
        let row = RowIn {
            key: Key(ContentId([1; 32])),
            out: ContentId([2; 32]),
            file: reader,
            stage: 5,
            wave: 0,
            flags: Flags(0),
            source: ContentId([3; 32]),
            findings: 0,
            record: Key(ContentId([4; 32])),
        };
        let mut reads = LinearGuard::new(Vec::new(), |v: Vec<CellNo>| v.drop_with(alloc));
        with alloc = alloc {
            reads.extend_from_iter((0..UNCHANGED + 2).map(|i| first.cell(producer, Cell(u128::from(i).to_le_bytes())).unwrap()));
        }
        let removed = reads[0];
        let added = reads.pop().unwrap();
        let mut writer = RunWriter::new(first.serial(), alloc);
        first.put_row(reader, &row, &reads, &[]).unwrap();
        writer.row_reads(reader, None, &reads);
        first.add_run(&writer.finish().unwrap().unwrap()).unwrap();
        let base = first.finish(&TreeDigest([1; 32]), &[], &LinesKey([0; 32])).unwrap();
        let last = AnswerView::open(base.root(), |at| segment(&base, at.id), Plant::None, heap.shared()).unwrap();
        let old = last.row(reader).unwrap();
        reads.reverse();
        let mut reorder = RunWriter::new(Serial(2), alloc);
        reorder.row_reads(reader, Some(old), &reads);
        assert!(reorder.finish().unwrap().is_none(), "observation order leaves posting membership unchanged");

        *reads.last_mut().unwrap() = added;
        let mut next = Commit::new(&last, Plant::None, alloc);
        let mut writer = RunWriter::new(next.serial(), alloc);
        next.put_row(reader, &row, &reads, &[]).unwrap();
        writer.row_reads(reader, Some(old), &reads);
        let run = writer.finish().unwrap().unwrap();
        let changes = RunView::open(&run, SegmentKind::Run, INPUT).unwrap();
        assert!(changes.all().eq([(removed.0, reader.0, -1), (added.0, reader.0, 1)]));
        next.add_run(&run).unwrap();
        let edited = next.finish(&TreeDigest([2; 32]), &[], &LinesKey([0; 32])).unwrap();
        let reopened = AnswerView::open(edited.root(), |at| segment(&edited, at.id).or_else(|| segment(&base, at.id)), Plant::None, heap.shared()).unwrap();
        assert!(reopened.row(reader).unwrap().reads().eq(reads.iter().copied()));
        assert_eq!(reopened.readers(added, alloc).unwrap().as_slice(), &[reader]);
        let mut moved = Commit::new(&reopened, Plant::None, alloc);
        moved.put_row(producer, &row, &[], &[(removed, CellDigest::of(&ContentId([7; 32])))]).unwrap();
        assert!(moved.moved().eq([removed]));
        assert!(reopened.readers(removed, alloc).unwrap().is_empty(), "moving the removed producer schedules no reader");
    }
}
