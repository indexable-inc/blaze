//! The engine's [`Answer`] behind [`LastAnswer`]. On a restart each point read borrows its
//! fields from a verified page. The finished request keeps its writes and tombstones above
//! those pages. A fresh request builds its tables in memory.
//!
//! Handles are the engine's own `Name` and `CellId`. A row of an owed task carries the plan's
//! phase, file and source and [`Flags::OWED`]; an owed task with no row is a row of the plan
//! alone with [`Flags::UNMADE`] (last.rs), as the page form's (blaze-cli `PagesAnswer`).
//! The driver counts reads where its page source opens each record.

use core::sync::atomic::Ordering;

use blaze_answer::{CellDigest, Flags, Serial, TreeDigest};
use blaze_drive::cells::Cell;
use blaze_drive::key::{ABSENT, Key, Name};
use blaze_id::ContentId;
use blaze_own::cap::Vec;
use blaze_own::{Alloc, LinearGuard, SharedAlloc};

use crate::engine::{Answer, CellId, Gen, Planned, Row, SMap};
use crate::last::{BatchReads, Found, LastAnswer, LastError, LastRow, ReadOf, Touched, try_guarded_column};
use crate::overlay::{RowFacts, Work};
use crate::pages::bep7::sat_u32;
use crate::pages::{Header, PagesError, StoredDefines, StoredGenReads, StoredReads, StoredRow, VerifiedPage};

pub(crate) fn compact_tasks<S: StoredPages + ?Sized>(stored: &S) -> Result<&crate::TaskTable<'_>, PagesError> {
    stored.task_table()?.ok_or(PagesError::Total { page: crate::pages::ROOT_PAGE, field: "compact task table" })
}

// An explicit absent cell may outlive its definer. No other digest can be
// reconstructed from a prefix without the corresponding definition.
pub(crate) fn compact_digest(
    page: &VerifiedPage<'_>,
    tasks: &crate::TaskTable<'_>,
    id: &CellId,
    prefix: [u8; 16],
    base: Gen,
) -> Result<ContentId, PagesError> {
    let full = checked_definition(page, id, Some(tasks), base)?.unwrap_or(ABSENT);
    if crate::pages::digest_prefix16(&full) != prefix {
        return Err(PagesError::Total { page: crate::pages::ROOT_PAGE, field: "cell definition digest" });
    }
    Ok(full)
}

fn checked_definition(
    page: &VerifiedPage<'_>,
    id: &CellId,
    tasks: Option<&crate::TaskTable<'_>>,
    base: Gen,
) -> Result<Option<ContentId>, PagesError> {
    let Some((digest, serial)) = page.try_row_define_of_with_tasks(id.of, id.cell, tasks)? else {
        return Ok(None);
    };
    if serial > base {
        return Err(PagesError::Total { page: crate::pages::ROOT_PAGE, field: "future definition generation" });
    }
    Ok(Some(digest))
}

/// The driver's immutable, request-local page directory. An implementation retains each
/// verified page (or its typed refusal), so a worker may borrow its bytes until the merge.
pub trait StoredPages: Sync {
    fn page(&self, name: Name) -> Result<Option<&VerifiedPage<'_>>, PagesError>;
    /// [`StoredPages::page`] asked for `ask`'s purpose: a driver that counts its asks tells them
    /// by it (blaze-cli engine_answer.rs `AskedByKind`), so a growth names its reader.
    fn page_for(&self, name: Name, _ask: Ask) -> Result<Option<&VerifiedPage<'_>>, PagesError> {
        self.page(name)
    }
    /// Global `BEXT` [`TaskTable`](crate::TaskTable) for compact `BER7`/`BEP7` roots; `Ok(None)`
    /// for self-contained roots.
    fn task_table(&self) -> Result<Option<&crate::TaskTable<'_>>, PagesError> {
        Ok(None)
    }
    /// Fixed fields needed to plan a producer. A store may group these in compact
    /// metadata pages, independently of the rows' variable-width observations.
    fn header(&self, name: Name) -> Result<Option<Header>, PagesError> {
        let Some(page) = self.page_for(name, Ask::Header)? else {
            return Ok(None);
        };
        if page.is_compact() {
            let tasks = compact_tasks(self)?;
            let Some(row) = page.try_row(name, Some(tasks))? else {
                return Ok(None);
            };
            return Ok(Some(Header {
                facts: row.facts,
                // Both lengths originate in u32 fields of the verified page.
                reads: sat_u32(row.reads_len()),
                defines: sat_u32(row.defines().len()),
                record: page.try_record(name, Some(tasks))?,
            }));
        }
        Header::try_from_page(page, name)
    }
    /// The root's findings column, including failed rows which have zero findings.
    fn finding(&self, name: Name) -> Option<u32>;
    /// Exhaustive inspection, used only when the caller explicitly requests a full audit.
    fn visit_rows(&self, visit: &mut dyn FnMut(Name) -> Result<(), LastError>) -> Result<(), LastError>;
    /// The first failed page lookup, including one made by a worker's infallible query.
    fn refusal(&self) -> Option<PagesError>;
}

/// Why a reader asked the stored answer for a page by name ([`StoredPages::page_for`]). Asks of
/// one name for different purposes are different reads of its page (a row's facts, one of its
/// cells, its file's plan), so a count by name alone calls them repeats.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Ask {
    /// The row's facts, reads or defines (`Answer::entry`; the delta's `previous`).
    Row,
    /// One cell of the row, by its cell ([`CellId::cell`]).
    Cell(Cell),
    /// The row's header: its facts and counts ([`StoredPages::header`]).
    Header,
    /// A file's tasks or members (`file_tasks`; the delta's file plan).
    File,
    /// A task's planned key in its file's plan (`planned_key`).
    PlannedKey,
    /// A cell's reader list, on its slot's page (pages.rs `readers_slot`: the name is the cell's).
    Readers,
    /// A changed page's witness row (the delta's page rewrite).
    Witness,
    /// A reader that did not say ([`StoredPages::page`]).
    Unsaid,
}

impl Ask {
    /// How many purposes there are, and their words, by [`Ask::purpose`].
    pub const PURPOSES: usize = 8;
    pub const WORDS: [&'static str; Ask::PURPOSES] = ["row", "cell", "header", "file", "planned key", "readers", "witness", "unsaid"];

    /// The purpose's index, the cell set aside.
    pub fn purpose(self) -> usize {
        match self {
            Ask::Row => 0,
            Ask::Cell(_) => 1,
            Ask::Header => 2,
            Ask::File => 3,
            Ask::PlannedKey => 4,
            Ask::Readers => 5,
            Ask::Witness => 6,
            Ask::Unsaid => 7,
        }
    }
}

#[derive(Clone, Copy)]
enum Entry<'r, 'a> {
    Owned(&'r Row<'a>),
    Stored(StoredRow<'r>, Option<&'r crate::TaskTable<'r>>),
}

impl<'r, 'a> Entry<'r, 'a> {
    fn defines(&self) -> Defines<'r> {
        match *self {
            Self::Owned(row) => Defines::Owned(row.defines.iter()),
            Self::Stored(row, _) => Defines::Stored(row.defines()),
        }
    }
}

impl<'a> Answer<'a> {
    /// Open a request over a stored directory. The caller supplies the root's sparse
    /// findings and owed columns in the corresponding tables before handing it to the engine.
    pub fn from_pages(stored: &'a dyn StoredPages, serial: Gen, alloc: SharedAlloc<'a>) -> Self {
        let mut answer = Self::new_in(alloc);
        answer.stored = Some(stored);
        answer.serial = serial;
        answer
    }

    pub fn stored(&self) -> Option<&dyn StoredPages> {
        self.stored
    }

    /// The net changes on top of the immutable base, including row and cell tombstones.
    pub fn work(&self) -> Option<&Work<'a>> {
        self.work.as_ref()
    }

    fn page(&self, name: Name, ask: Ask) -> Result<Option<&VerifiedPage<'_>>, LastError> {
        match self.stored {
            Some(stored) => stored.page_for(name, ask).map_err(|error| self.page_refusal(error)),
            None => Ok(None),
        }
    }

    fn task_table(&self) -> Result<&crate::TaskTable<'_>, LastError> {
        let stored = self.stored.ok_or(LastError::Pages(PagesError::Base { serial: self.serial }))?;
        compact_tasks(stored).map_err(|error| self.page_refusal(error))
    }

    fn page_refusal(&self, error: PagesError) -> LastError {
        // Infallible worker queries also use this path. Refuse their batch at merge.
        self.invalid_page.store(true, Ordering::Release);
        LastError::Pages(error)
    }

    // A folded answer can have a newer serial than the immutable pages it shadows.
    fn stored_serial(&self) -> Gen {
        self.work.as_ref().map_or(self.serial, Work::base_serial)
    }

    fn check_stored_generation(&self, serial: Gen) -> Result<(), LastError> {
        if serial > self.stored_serial() {
            return Err(self.page_refusal(PagesError::Total {
                page: crate::pages::ROOT_PAGE, field: "generation newer than stored answer",
            }));
        }
        Ok(())
    }

    fn entry(&self, name: Name) -> Result<Option<Entry<'_, 'a>>, LastError> {
        if let Some(slot) = self.work.as_ref().and_then(|work| work.rows.get(&name)) {
            return Ok(slot.as_ref().map(Entry::Owned));
        }
        if let Some(row) = self.rows.get(&name) {
            return Ok(Some(Entry::Owned(row)));
        }
        let Some(page) = self.page(name, Ask::Row)? else {
            return Ok(None);
        };
        let tasks = if page.is_compact() || page.is_global_delta() {
            Some(self.task_table()?)
        } else {
            None
        };
        let row = page.try_row(name, tasks).map_err(|error| self.page_refusal(error))?;
        if let Some(stored) = row {
            self.check_stored_generation(stored.facts.serial)?;
        }
        Ok(row.map(|row| Entry::Stored(row, tasks)))
    }

    fn row_header(&self, name: Name) -> Result<Option<(RowFacts, u32, u32)>, LastError> {
        let owned = |row: &Row<'_>| {
            let reads = LastError::row_count(name, "reads", row.reads.len())?;
            let defines = LastError::row_count(name, "defines", row.defines.len())?;
            Ok((RowFacts::of(row), reads, defines))
        };
        if let Some(slot) = self.work.as_ref().and_then(|work| work.rows.get(&name)) {
            return slot.as_ref().map(owned).transpose();
        }
        if let Some(row) = self.rows.get(&name) {
            return owned(row).map(Some);
        }
        let Some(source) = self.stored else { return Ok(None) };
        let Some(header) = source.header(name).map_err(|error| self.page_refusal(error))? else {
            return Ok(None);
        };
        self.check_stored_generation(header.facts.serial)?;
        Ok(Some((header.facts, header.reads, header.defines)))
    }

    /// A point read after applying the request's changes. An owed plan alone has no row.
    pub fn row_facts(&self, name: Name) -> Result<Option<RowFacts>, LastError> {
        Ok(self.row_header(name)?.map(|(facts, _, _)| facts))
    }

    pub fn observations(&self, name: Name) -> Result<Option<MemSeen<'_>>, LastError> {
        Ok(match self.entry(name)? {
            Some(Entry::Owned(row)) => Some(MemSeen::Owned(row.reads.iter())),
            Some(Entry::Stored(row, _)) if !row.is_gen_reads() => Some(MemSeen::Stored(row.reads())),
            Some(Entry::Stored(..)) | None => None,
        })
    }

    /// The cell ids read by `name`'s row (works on both seen-digest and compact generation-checked
    /// rows).
    pub fn read_cells(&self, name: Name) -> Result<Option<MemReads<'_>>, LastError> {
        Ok(match self.entry(name)? {
            Some(Entry::Owned(row)) => Some(MemReads { inner: ReadsInner::Seen(MemSeen::Owned(row.reads.iter())) }),
            Some(Entry::Stored(row, tasks)) => Some(MemReads::stored(&row, tasks)),
            None => None,
        })
    }

    /// Visit the current rows once, including inserted rows and excluding retired ones.
    /// This operation explicitly requests the whole answer.
    pub fn visit_rows(&self, mut visit: impl FnMut(Name) -> Result<(), LastError>) -> Result<(), LastError> {
        let shadowed = |name: &Name| self.work.as_ref().is_some_and(|work| work.rows.contains_key(name));
        if let Some(stored) = self.stored {
            stored.visit_rows(&mut |name| {
                if !shadowed(&name) && !self.rows.contains_key(&name) {
                    visit(name)?;
                }
                Ok(())
            })?;
        }
        for &name in self.rows.keys() {
            if !shadowed(&name) {
                visit(name)?;
            }
        }
        if let Some(work) = &self.work {
            for (&name, row) in work.rows.iter() {
                if row.is_some() {
                    visit(name)?;
                }
            }
        }
        Ok(())
    }

    // A sparse answer may omit CELLS for an unread definition. Recover its
    // digest, but never invent a movement time for an existing reader.
    pub(crate) fn sparse_cell(
        &self, page: &VerifiedPage<'_>, id: &CellId, tasks: Option<&crate::TaskTable<'_>>,
    ) -> Result<Option<(ContentId, Gen)>, LastError> {
        let Some(digest) = checked_definition(page, id, tasks, self.stored_serial()).map_err(|error| self.page_refusal(error))? else {
            return Ok(None);
        };
        if digest == ABSENT {
            return Ok(None);
        }
        if let Some(readers) = self.page(crate::pages::readers_slot(id), Ask::Readers)? {
            // Untouched compact pages can still name retired readers. Only
            // live readers need a stamp, and an unknown id is never retired.
            let observed = if readers.is_compact() {
                let table = self.task_table()?;
                let mut ids = readers.readers_ids(id, Some(table));
                ids.any(|raw| {
                    let task = crate::TaskId(raw);
                    table.is_live(task) || table.raw_name_of(task).is_none()
                }) || !ids.is_empty()
            } else {
                !readers.readers_ids(id, None).is_empty()
            };
            if observed {
                return Err(self.page_refusal(PagesError::Total {
                    page: crate::pages::ROOT_PAGE, field: "missing cell generation",
                }));
            }
        }
        Ok(Some((digest, self.stored_serial())))
    }

    fn cell_entry(&self, id: &CellId) -> Result<Option<(ContentId, Gen)>, LastError> {
        if let Some(slot) = self.work.as_ref().and_then(|work| work.cells.get(id)) {
            return Ok(*slot);
        }
        if let Some(cell) = self.cells.get(id) {
            return Ok(Some(*cell));
        }
        let Some(page) = self.page(id.of, Ask::Cell(id.cell))? else {
            return Ok(None);
        };
        if page.is_compact() {
            let tasks = self.task_table()?;
            let Some((prefix, moved_at)) = page.cell_prefix(id, Some(tasks)) else {
                return self.sparse_cell(page, id, Some(tasks));
            };
            self.check_stored_generation(moved_at)?;
            // Compact `BEP9` stores a 16-byte BLAKE3 prefix in `CELLS`; recover the full 32-byte
            // digest from the definer's sorted `ROWS.defines` after checking its generation.
            let full = compact_digest(page, tasks, id, prefix, self.stored_serial()).map_err(|error| self.page_refusal(error))?;
            return Ok(Some((full, moved_at)));
        }
        self.full_cell(page, id)
    }

    fn full_cell(&self, page: &VerifiedPage<'_>, id: &CellId) -> Result<Option<(ContentId, Gen)>, LastError> {
        let Some((digest, at)) = page.cell(id) else {
            return self.sparse_cell(page, id, None);
        };
        self.check_stored_generation(at)?;
        let definition = checked_definition(page, id, None, self.stored_serial()).map_err(|error| self.page_refusal(error))?;
        if definition.is_some_and(|defined| defined != digest) {
            return Err(self.page_refusal(PagesError::Total {
                page: crate::pages::ROOT_PAGE, field: "cell definition digest",
            }));
        }
        Ok(Some((digest, at)))
    }

    /// Presence in the cell table, including an explicitly stored absent digest.
    pub fn has_cell(&self, id: &CellId) -> Result<bool, LastError> {
        Ok(self.cell_entry(id)?.is_some())
    }

    pub fn current_owed_tasks(&self) -> &SMap<'a, Name, Planned> {
        self.work.as_ref().map_or(&self.owed_tasks, |work| &work.owed_tasks)
    }

    pub fn current_owed_cells(&self) -> &SMap<'a, CellId, Gen> {
        self.work.as_ref().map_or(&self.owed_cells, |work| &work.owed_cells)
    }
}

enum ReadsInner<'r> {
    Seen(MemSeen<'r>),
    Gen(StoredGenReads<'r, 'r>),
}

/// A row's reads as the seam's cells, in read order (or canonical cell order for compact
/// generation-checked rows).
pub struct MemReads<'r> {
    inner: ReadsInner<'r>,
}

impl<'r> MemReads<'r> {
    fn stored(row: &StoredRow<'r>, tasks: Option<&'r crate::TaskTable<'r>>) -> Self {
        // Self-contained generation rows use the local dictionary. StoredReads
        // supplies the cell id, and MemReads discards its placeholder digest.
        let inner = match tasks {
            Some(table) if row.is_gen_reads() => ReadsInner::Gen(row.gen_reads_with_tasks(table)),
            Some(_) | None => ReadsInner::Seen(MemSeen::Stored(row.reads())),
        };
        Self { inner }
    }

    /// Number of remaining raw read entries.
    #[inline]
    pub fn len(&self) -> usize {
        match &self.inner {
            ReadsInner::Seen(seen) => seen.len(),
            ReadsInner::Gen(gen_reads) => gen_reads.len(),
        }
    }

    /// Whether no raw read entries remain.
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }
}

impl Iterator for MemReads<'_> {
    type Item = CellId;

    fn next(&mut self) -> Option<CellId> {
        match &mut self.inner {
            ReadsInner::Seen(seen) => seen.next().map(|(id, _)| id),
            ReadsInner::Gen(gen_reads) => gen_reads.next(),
        }
    }
}

/// A row's defines as the seam's cells and their kept digests, by cell.
pub struct MemDefines<'r> {
    of: Name,
    inner: Defines<'r>,
}

enum Defines<'r> {
    Owned(core::slice::Iter<'r, (Cell, ContentId)>),
    Stored(StoredDefines<'r>),
}

impl Iterator for MemDefines<'_> {
    type Item = (CellId, CellDigest);

    fn next(&mut self) -> Option<(CellId, CellDigest)> {
        let (cell, digest) = match &mut self.inner {
            Defines::Owned(items) => items.next().copied(),
            Defines::Stored(items) => items.next(),
        }?;
        Some((CellId { of: self.of, cell }, CellDigest::of(&digest)))
    }
}

/// A row's reads with the digest it saw of each, in read order.
pub enum MemSeen<'r> {
    Owned(core::slice::Iter<'r, (CellId, ContentId)>),
    Stored(StoredReads<'r>),
}

impl Iterator for MemSeen<'_> {
    type Item = (CellId, ContentId);

    fn next(&mut self) -> Option<(CellId, ContentId)> {
        match self { Self::Owned(items) => items.next().copied(), Self::Stored(items) => items.next() }
    }
    fn size_hint(&self) -> (usize, Option<usize>) {
        match self { Self::Owned(items) => items.size_hint(), Self::Stored(items) => items.size_hint() }
    }
}

impl ExactSizeIterator for MemSeen<'_> {}

impl<'a> LastAnswer for Answer<'a> {
    type Task = Name;
    type Cell = CellId;
    type Reads<'r>
        = MemReads<'r>
    where
        Self: 'r;
    type Defines<'r>
        = MemDefines<'r>
    where
        Self: 'r;
    type Seen<'r>
        = MemSeen<'r>
    where
        Self: 'r;

    fn refusal(&self) -> Option<LastError> {
        // A failed fold remains visible to the next request and to read_audit callers.
        if let Some(Err(error)) = &self.read_audit {
            return Some(*error);
        }
        self.stored.and_then(StoredPages::refusal).map(LastError::Pages).or_else(|| {
            self.invalid_page.load(Ordering::Acquire).then_some(LastError::Pages(PagesError::Total {
                page: crate::pages::ROOT_PAGE,
                field: "stored page or compact task table",
            }))
        })
    }

    fn serial(&self) -> Serial {
        Serial(self.serial.0)
    }

    /// The in-memory form keeps no tree digest: it is never the certificate (the command's
    /// stored forms are).
    fn certificate(&self, _tree: &TreeDigest) -> bool {
        false
    }

    fn task(&self, name: &Name) -> Option<Name> {
        Some(*name)
    }

    fn name(&self, task: Name) -> Option<Name> {
        Some(task)
    }

    fn cell(&self, id: &CellId) -> Option<CellId> {
        Some(*id)
    }

    fn cell_id(&self, cell: CellId) -> Option<CellId> {
        Some(cell)
    }

    fn row(&self, task: Name) -> Result<Option<LastRow>, LastError> {
        let owed = self.current_owed_tasks().get(&task);
        let Some((row, reads, defines)) = self.row_header(task)? else {
            return Ok(owed.map(|planned| LastRow {
                key: Key::default(),
                out: ABSENT,
                serial: Serial(self.serial.0),
                phase: planned.phase,
                file: planned.file,
                source: planned.source,
                flags: Flags(Flags::OWED | Flags::UNMADE),
                findings: 0,
                reads: 0,
                defines: 0,
            }));
        };
        let mut flags = 0u8;
        if row.failed {
            flags |= Flags::FAILED;
        }
        if row.inline {
            flags |= Flags::INLINE;
        }
        if owed.is_some() {
            flags |= Flags::OWED;
        }
        let (phase, file, source) = owed.map_or((row.phase, row.file, row.source), |planned: &Planned| (planned.phase, planned.file, planned.source));
        Ok(Some(LastRow {
            key: row.key,
            out: row.out,
            serial: Serial(row.serial.0),
            phase,
            file,
            source,
            flags: Flags(flags),
            findings: row.findings,
            reads,
            defines,
        }))
    }

    fn take_row_fast(
        &self,
        task: Name,
    ) -> Result<Option<Option<(RowFacts, Vec<CellId>, Vec<(Cell, CellDigest)>, bool)>>, LastError> using alloc: Alloc<'_> {
        if self.work.as_ref().is_some_and(|w| w.rows.contains_key(&task)) || self.rows.contains_key(&task) {
            return Ok(None);
        }
        let Some(page) = self.page(task, Ask::Row)? else {
            return Ok(Some(None));
        };
        let tasks = if page.is_compact() || page.is_global_delta() {
            Some(self.task_table()?)
        } else {
            None
        };
        let Some(stored) = page.try_row(task, tasks).map_err(|error| self.page_refusal(error))? else {
            return Ok(Some(None));
        };
        let mut facts = stored.facts;
        self.check_stored_generation(facts.serial)?;
        if let Some(planned) = self.current_owed_tasks().get(&task) {
            facts.phase = planned.phase;
            facts.file = planned.file;
            facts.source = planned.source;
        }
        let mut reads = try_guarded_column(stored.reads_len(), alloc)?;
        reads.try_extend_from_iter(MemReads::stored(&stored, tasks))?;
        let defs = stored.defines();
        let mut defines = try_guarded_column(defs.len(), alloc)?;
        for (cell, digest) in defs {
            defines.push((cell, CellDigest::of(&digest)));
        }
        let has_grown = self.work.as_ref().is_some_and(|w| w.by_file.contains_key(&task))
            || self.by_file.contains_key(&task)
            || page.has_file_with_tasks(task, tasks);
        Ok(Some(Some((facts, LinearGuard::dismiss(reads), LinearGuard::dismiss(defines), has_grown))))
    }

    fn reads(&self, task: Name) -> Option<MemReads<'_>> {
        self.read_cells(task).ok()?.or_else(|| {
            self.current_owed_tasks().contains_key(&task).then_some(MemReads { inner: ReadsInner::Seen(MemSeen::Owned([].iter())) })
        })
    }

    fn batch_reads(&self, task: Name) -> Result<BatchReads<Self::Seen<'_>, Self::Reads<'_>>, LastError> {
        let Some(entry) = self.entry(task)? else { return Ok(BatchReads::Missing) };
        let facts = match entry {
            Entry::Owned(row) => RowFacts::of(row),
            Entry::Stored(row, _) => row.facts,
        };
        let plan = self.current_owed_tasks().get(&task).copied().unwrap_or_else(|| facts.planned(task));
        Ok(match entry {
            Entry::Owned(row) => BatchReads::Seen(plan, MemSeen::Owned(row.reads.iter())),
            Entry::Stored(row, tasks) if row.is_gen_reads() => {
                let reads = match tasks {
                    Some(table) => MemReads { inner: ReadsInner::Gen(row.gen_reads_with_tasks(table).live_only()) },
                    None => MemReads::stored(&row, None),
                };
                BatchReads::Generation(plan, Serial(facts.serial.0), reads)
            }
            Entry::Stored(row, _) => BatchReads::Seen(plan, MemSeen::Stored(row.reads())),
        })
    }

    fn defines(&self, task: Name) -> Option<MemDefines<'_>> {
        // A failed lookup is held by StoredPages::refusal and stops the merge.
        let inner = match self.entry(task).ok()? {
            Some(entry) => entry.defines(),
            None if self.current_owed_tasks().contains_key(&task) => Defines::Owned([].iter()),
            None => return None,
        };
        Some(MemDefines { of: task, inner })
    }

    fn seen(&self, task: Name) -> Option<MemSeen<'_>> {
        match self.entry(task).ok()? {
            Some(Entry::Owned(row)) => Some(MemSeen::Owned(row.reads.iter())),
            Some(Entry::Stored(row, _)) if !row.is_gen_reads() => Some(MemSeen::Stored(row.reads())),
            Some(Entry::Stored(..)) => None,
            None if self.current_owed_tasks().contains_key(&task) => Some(MemSeen::Owned([].iter())),
            None => None,
        }
    }

    fn stands(&self, task: Name) -> Option<bool> {
        let stands = if let Some(mut reads) = self.seen(task) {
            reads.all(|(id, seen)| self.content_eq(id, &seen))
        } else {
            let Some(Entry::Stored(row, tasks)) = self.entry(task).ok()? else {
                return None;
            };
            let serial = Serial(row.facts.serial.0);
            MemReads::stored(&row, tasks).all(|id| self.moved(id) <= serial)
        };
        self.refusal().is_none().then_some(stands)
    }

    /// A read list is in read order (engine.rs invariant 9), or canonical cell order on compact
    /// generation-checked rows: the cell is found by a binary search, O(log reads).
    fn read_of(&self, task: Name, cell: CellId) -> Result<ReadOf, LastError> {
        Ok(match self.entry(task)? {
            Some(Entry::Owned(row)) => {
                let (seen, compared) = row.try_read_of(&cell)?;
                ReadOf { found: seen.map_or(Found::NotRead, Found::Saw), compared }
            }
            Some(Entry::Stored(row, Some(tasks))) if row.is_gen_reads() => {
                let (position, compared) = row.read_of_gen(&cell, tasks);
                let found = position.map_or(Found::NotRead, |_| Found::ReadAt(Serial(row.facts.serial.0)));
                ReadOf { found, compared }
            }
            Some(Entry::Stored(row, _)) => {
                let (seen, compared) = row.read_of(&cell);
                ReadOf { found: seen.map_or(Found::NotRead, Found::Saw), compared }
            }
            None => ReadOf { found: Found::NotRead, compared: 0 },
        })
    }

    fn row_exists_if_gen_reads(&self, task: Name) -> Result<Option<bool>, LastError> {
        if self.work.as_ref().is_some_and(|work| work.rows.contains_key(&task)) || self.rows.contains_key(&task) {
            return Ok(None);
        }
        let Some(page) = self.page(task, Ask::Row)? else {
            return Ok(None);
        };
        if !page.is_gen_reads() {
            return Ok(None);
        }
        let tasks = if page.is_compact() {
            Some(self.task_table()?)
        } else {
            None
        };
        Ok(Some(page.has_row_with_tasks(task, tasks)))
    }

    fn content_eq(&self, cell: CellId, want: &ContentId) -> bool {
        if let Some(slot) = self.work.as_ref().and_then(|work| work.cells.get(&cell)) {
            return slot.map_or(ABSENT, |(digest, _)| digest) == *want;
        }
        if let Some(&(digest, _)) = self.cells.get(&cell) {
            return digest == *want;
        }
        let page = match self.page(cell.of, Ask::Cell(cell.cell)) {
            Ok(Some(page)) => page,
            Ok(None) => return *want == ABSENT,
            Err(_) => return false,
        };
        if page.is_compact() {
            let Ok(tasks) = self.task_table() else {
                return false;
            };
            let Some((prefix, at)) = page.cell_prefix(&cell, Some(tasks)) else {
                return match self.sparse_cell(page, &cell, Some(tasks)) {
                    Ok(value) => value.map_or(ABSENT, |(digest, _)| digest) == *want,
                    Err(_) => false,
                };
            };
            if self.check_stored_generation(at).is_err() || prefix != crate::pages::digest_prefix16(want) {
                return false;
            }
            return match compact_digest(page, tasks, &cell, prefix, self.stored_serial()) {
                Ok(full) => full == *want,
                Err(error) => {
                    self.page_refusal(error);
                    false
                }
            };
        }
        match self.full_cell(page, &cell) {
            Ok(value) => value.map_or(ABSENT, |(digest, _)| digest) == *want,
            Err(_) => false,
        }
    }

    fn digest(&self, cell: CellId) -> CellDigest {
        CellDigest::of(&self.content(cell))
    }

    fn content(&self, cell: CellId) -> ContentId {
        // Worker reads are infallible. A refused page invalidates the batch before merge.
        self.cell_entry(&cell).ok().flatten().map_or(ABSENT, |(digest, _)| digest)
    }

    fn moved(&self, cell: CellId) -> Serial {
        match self.cell_entry(&cell) {
            Ok(Some((_, at))) => Serial(at.0),
            Ok(None) => Serial(self.current_owed_cells().get(&cell).map_or(0, |at| at.0)),
            Err(_) => Serial(u64::MAX),
        }
    }

    fn readers(&self, cell: CellId) -> Result<Vec<Name>, LastError> using alloc: Alloc<'_> {
        let mut out = try_guarded_column(0, alloc)?;
        // A page-backed answer can also carry an eager in-memory index from an earlier fold.
        // Both describe the same base, so combine them before applying the request's delta.
        if let Some(readers) = self.readers.get(&cell) {
            out.try_extend_from_iter(readers.iter().copied())?;
        }
        if let Some(stored) = self.stored {
            // On its cell's own page (pages.rs `readers_slot`), not its task's.
            if let Some(page) = stored.page_for(crate::pages::readers_slot(&cell), Ask::Readers).map_err(|error| self.page_refusal(error))? {
                if page.is_compact() {
                    let tasks = self.task_table()?;
                    for raw_id in page.readers_ids(&cell, Some(tasks)) {
                        let id = crate::TaskId(raw_id);
                        // Untouched pages may still list retired readers, whose raw names remain.
                        if let Some(name) = tasks.name_of(id) {
                            out.try_push(name).map_err(|r| r.why)?;
                        } else if tasks.raw_name_of(id).is_none() {
                            return Err(LastError::NoName { what: "a reader", id: raw_id });
                        }
                    }
                } else {
                    out.try_extend_from_iter(page.readers(&cell))?;
                }
            }
        }
        crate::readers::canonicalize(&mut out, alloc, |&name| crate::readers::name_order(name))?;
        out.dedup();
        if let Some(delta) = self.work.as_ref().and_then(|work| work.readers.edits_of(cell)) {
            crate::readers::merge_readers(&mut out, delta.iter())?;
        }
        Ok(LinearGuard::dismiss(out))
    }

    fn reader_bloom(&self, cell: CellId, task: Name) -> Option<crate::overlay::ModBloom> {
        if let Some(work) = &self.work {
            if let Some(slot) = work.reader_blooms.get(&(cell, task)) {
                return *slot;
            }
            if work.rows.contains_key(&task) {
                return None;
            }
        }
        if let Some(&bloom) = self.reader_blooms.get(&(cell, task)) {
            return Some(bloom);
        }
        let Ok(Some(page)) = self.page(crate::pages::readers_slot(&cell), Ask::Readers) else {
            return None;
        };
        let tasks = if page.is_compact() {
            let Ok(table) = self.task_table() else { return None };
            Some(table)
        } else {
            None
        };
        page.reader_bloom(&cell, task, tasks)
    }

    fn for_each_reader_bloom(
        &self,
        cell: CellId,
        tasks: &[Name],
        mut visit: impl FnMut(usize, crate::overlay::ModBloom),
    ) {
        if self.stored.is_none() || tasks.len() <= 8 || !tasks.windows(2).all(|w| matches!(w, [a, b] if a < b)) {
            for (index, &task) in tasks.iter().enumerate() {
                if let Some(bloom) = self.reader_bloom(cell, task) {
                    visit(index, bloom);
                }
            }
            return;
        }
        let work_blooms = self.work.as_ref();
        let has_mem_blooms = !self.reader_blooms.is_empty();
        if work_blooms.is_some() || has_mem_blooms {
            for (index, &task) in tasks.iter().enumerate() {
                if let Some(slot) = work_blooms.and_then(|work| work.reader_blooms.get(&(cell, task))) {
                    if let Some(bloom) = *slot {
                        visit(index, bloom);
                    }
                } else if !work_blooms.is_some_and(|work| work.rows.contains_key(&task)) {
                    if let Some(&bloom) = self.reader_blooms.get(&(cell, task)) {
                        visit(index, bloom);
                    }
                }
            }
        }
        let Ok(Some(page)) = self.page(crate::pages::readers_slot(&cell), Ask::Readers) else {
            return;
        };
        let table = if page.is_compact() {
            match self.task_table() {
                Ok(t) => Some(t),
                Err(_) => return,
            }
        } else {
            None
        };
        page.for_each_reader_bloom_with_tasks(&cell, table, |name, bloom| {
            if let Ok(index) = tasks.binary_search(&name) {
                if work_blooms.is_some_and(|work| work.rows.contains_key(&name) || work.reader_blooms.contains_key(&(cell, name)))
                    || (has_mem_blooms && self.reader_blooms.contains_key(&(cell, name)))
                {
                    return;
                }
                visit(index, bloom);
            }
        });
    }

    fn file_tasks(&self, file: Name) -> Result<Vec<Name>, LastError> using alloc: Alloc<'_> {
        let mut out = try_guarded_column(0, alloc)?;
        if let Some(slot) = self.work.as_ref().and_then(|work| work.by_file.get(&file)) {
            if let Some(names) = slot {
                out.try_extend_from_iter(names.iter().copied())?;
            }
        } else if let Some(names) = self.by_file.get(&file) {
            out.try_extend_from_iter(names.iter().copied())?;
        } else if let Some(page) = self.page(file, Ask::File)? {
            if page.is_compact() {
                let tasks = self.task_table()?;
                let _ = page.try_file_members(file, Some(tasks)).map_err(|error| self.page_refusal(error))?;
                out.try_extend_from_iter(page.file_tasks_with_tasks(file, tasks))?;
                crate::readers::canonicalize(&mut out, alloc, |&name| crate::readers::name_order(name))?;
            } else {
                out.try_extend_from_iter(page.file_tasks(file))?;
            }
        }
        Ok(LinearGuard::dismiss(out))
    }

    fn file_member_keys(&self, file: Name) -> Result<Option<Vec<(Name, Option<Key>)>>, LastError> using alloc: Alloc<'_> {
        let row_key = |name: Name| -> Option<Option<Key>> {
            if let Some(slot) = self.work.as_ref().and_then(|work| work.rows.get(&name)) {
                return Some(slot.as_ref().map(|row| row.key));
            }
            if let Some(row) = self.rows.get(&name) {
                return Some(Some(row.key));
            }
            None
        };
        if let Some(slot) = self.work.as_ref().and_then(|work| work.by_file.get(&file)) {
            let mut out = try_guarded_column(0, alloc)?;
            if let Some(names) = slot {
                out.try_reserve(names.len())?;
                for &name in names.iter() {
                    out.push((name, row_key(name).flatten()));
                }
            }
            return Ok(Some(LinearGuard::dismiss(out)));
        }
        if let Some(names) = self.by_file.get(&file) {
            let mut out = try_guarded_column(names.len(), alloc)?;
            for &name in names.iter() {
                out.push((name, row_key(name).flatten()));
            }
            return Ok(Some(LinearGuard::dismiss(out)));
        }
        let mut out = try_guarded_column(0, alloc)?;
        if let Some(page) = self.page(file, Ask::File)? {
            if page.is_compact() {
                let tasks = self.task_table()?;
                let _ = page.try_file_members(file, Some(tasks)).map_err(|error| self.page_refusal(error))?;
                let (cap, members) = page.file_member_keys_with_tasks_counted(file, tasks);
                out.try_reserve(cap)?;
                for (name, page_key) in members {
                    let key = match row_key(name) {
                        Some(overridden) => overridden,
                        None => page_key,
                    };
                    out.push((name, key));
                }
                crate::readers::canonicalize(&mut out, alloc, |&(name, _)| crate::readers::name_order(name))?;
            } else {
                let members = page.file_member_keys(file);
                out.try_reserve(members.len())?;
                for (name, page_key) in members {
                    let key = match row_key(name) {
                        Some(overridden) => overridden,
                        None => page_key,
                    };
                    out.push((name, key));
                }
            }
        }
        Ok(Some(LinearGuard::dismiss(out)))
    }

    fn planned_key(&self, file: Name, name: Name) -> Result<Option<Key>, LastError> {
        if let Some(slot) = self.work.as_ref().and_then(|work| work.rows.get(&name)) {
            return Ok(slot.as_ref().map(|row| row.key));
        }
        if let Some(row) = self.rows.get(&name) {
            return Ok(Some(row.key));
        }
        let Some(page) = self.page(file, Ask::PlannedKey)? else {
            return Ok(None);
        };
        if page.is_compact() {
            return Ok(page.planned_key_with_tasks(file, name, self.task_table()?));
        }
        Ok(page.planned_key(file, name))
    }

    fn owed(&self) -> Result<Vec<Planned>, LastError> using alloc: Alloc<'_> {
        let mut out = try_guarded_column(0, alloc)?;
        out.try_extend_from_iter(self.current_owed_tasks().values().copied())?;
        Ok(LinearGuard::dismiss(out))
    }

    fn owed_cells(&self) -> Result<Vec<(CellId, Serial)>, LastError> using alloc: Alloc<'_> {
        let mut out = try_guarded_column(0, alloc)?;
        out.try_extend_from_iter(self.current_owed_cells().iter().map(|(id, at)| (*id, Serial(at.0))))?;
        Ok(LinearGuard::dismiss(out))
    }

    fn with_findings(&self) -> Result<Vec<(Name, u32)>, LastError> using alloc: Alloc<'_> {
        let mut rows = try_guarded_column(self.with_findings.len(), alloc)?;
        for &name in self.with_findings.iter() {
            let count = match self.work.as_ref().and_then(|work| work.rows.get(&name)) {
                Some(slot) => slot.as_ref().map(|row| row.findings),
                None => match self.rows.get(&name) {
                    Some(row) => Some(row.findings),
                    None => self.stored.and_then(|stored| stored.finding(name)),
                },
            };
            let count = count.ok_or(LastError::FindingRow { task: name })?;
            rows.push((name, count));
        }
        Ok(LinearGuard::dismiss(rows))
    }

    fn touched(&self) -> Touched {
        Touched::default()
    }
}
