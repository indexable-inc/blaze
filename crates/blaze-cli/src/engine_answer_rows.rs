//! Verify the records reachable through an answer page before publication or reuse.
//! Tests also expose a loaded page answer through the engine's `LastAnswer` trait.

use core::fmt;

use blaze_core::Driver;
use blaze_drive::{Key, Name};
use blaze_own::Vec;

use crate::CliError;

#[derive(Debug)]
pub(crate) enum PublishError {
    #[expect(dead_code, reason = "matched by engine_answer::reach_error but never emitted by page verification")]
    Command(CliError),
    Cas(blaze_cas::plain::LentError),
    /// A `CrateScope` record a page lists whose expansion records could not be read from it.
    ScopeRecord { record: Key, why: ScopeRecordWhy },
    MissingPayload { name: Name, record: Key, key: Key },
    InvalidPayload { record: Key, what: &'static str },
    #[expect(dead_code, reason = "matched by engine_answer::reach_error but never emitted by page verification")]
    RowsIndex { segment: Key, index: Key },
    RowsReach { segment: Key, cap: usize },
}

/// Why a page's `CrateScope` record could not supply its expansion and sidecar records.
#[derive(Debug)]
pub(crate) enum ScopeRecordWhy {
    /// The store holds no record under the key the page lists.
    Missing,
    /// An expansion or D189 sidecar child record listed by the `CrateScope` record is not in the store.
    MissingChild { child: Key },
    /// The record is a shape, not a whole record with a payload.
    NotWhole,
    /// The record is not a drive record.
    Wire(blaze_drive::WireError),
    /// Its payload is not a `CrateScope` payload of this form.
    Sections(crate::names::sections::SectionsError),
    /// Its expansions directory does not read.
    Directory(blaze_scope::expansion_records::ExpansionRecordsError),
}

impl ScopeRecordWhy {
    /// What it says in a page reach error (engine_answer.rs `reach_error`).
    pub(crate) fn says(&self) -> &'static str {
        match self {
            Self::Missing => "a names record its page lists is not in the store",
            Self::MissingChild { .. } => "an expansion or sidecar record a names record lists is not in the store",
            Self::NotWhole => "a names record its page lists is a shape, not a whole record",
            Self::Wire(_) => "a names record its page lists is not a drive record",
            Self::Sections(_) => "a names record its page lists has no CrateScope payload of this form",
            Self::Directory(_) => "a names record its page lists has an expansions directory that does not read",
        }
    }
}

impl fmt::Display for ScopeRecordWhy {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Missing | Self::NotWhole => f.write_str(self.says()),
            Self::MissingChild { child } => write!(f, "{}: {child:?}", self.says()),
            Self::Wire(why) => write!(f, "{}: {why}", self.says()),
            Self::Sections(why) => write!(f, "{}: {why}", self.says()),
            Self::Directory(why) => write!(f, "{}: {why}", self.says()),
        }
    }
}

impl fmt::Display for PublishError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Command(why) => write!(f, "{why}"),
            Self::Cas(why) => write!(f, "answer publication: {why}"),
            Self::ScopeRecord { record, why } => write!(f, "names record {record:?}: {why}"),
            Self::MissingPayload { name, record, key } => write!(f, "{name:?} record {record:?} requires missing store key {key:?}"),
            Self::InvalidPayload { record, what } => write!(f, "answer record {record:?}: {what}"),
            Self::RowsIndex { segment, index } => write!(f, "rows segment {segment:?} is missing its admitted local payload index {index:?}"),
            Self::RowsReach { segment, cap } => write!(f, "rows segment {segment:?} reaches more than {cap} record keys"),
        }
    }
}

/// The keys of every extra CAS record the `CrateScope` record `bytes` (under `record`) owns,
/// pushed onto `out`: its macro expansions directory's record keys (one per call; repeats and all,
/// since an index sorts and dedups them) plus any D189 sidecar keys embedded in its listed header
/// (`HeldBodiesRecord`, `TreeRecord`, `MacroEffect`-enriched `ItemsRecord`). The exact same set
/// `engine_store.rs` `put_all` filed beside `record` from `made.extras.records` (`names.rs`
/// `encode_expansions_section` + `engine_names.rs` `d189_extras`), read strictly from the record's
/// own content-addressed bytes so they are a pure function of it (rule 21).
fn scope_owned_keys_into<A: core::alloc::Allocator>(name: Name, record: Key, bytes: &[u8], out: &mut Vec<blaze_cas::Key, A>) -> Result<usize, PublishError> {
    let start = out.len();
    let refused = |why| PublishError::ScopeRecord { record, why };
    let view = match blaze_drive::record::open(bytes) {
        Ok(blaze_drive::record::Stored::Whole(view)) => view,
        Ok(blaze_drive::record::Stored::Shape(_)) => return Err(refused(ScopeRecordWhy::NotWhole)),
        Err(why) => return Err(refused(ScopeRecordWhy::Wire(why))),
    };
    if view.name != name {
        return Err(PublishError::InvalidPayload { record, what: "scope belongs to another task" });
    }
    let parts = crate::names::sections::sections(view.payload).map_err(|why| refused(ScopeRecordWhy::Sections(why)))?;
    let directory = blaze_scope::expansion_records::Directory::open(parts.expansions).map_err(|why| refused(ScopeRecordWhy::Directory(why)))?;
    let d189 = crate::engine_body_plan::d189_parts_of(view.name, &view);
    out.reserve(directory.len().saturating_add(if d189.is_some() { 3 } else { 0 }));
    for i in 0..directory.len() {
        let entry = directory.entry_at(i).map_err(|why| refused(ScopeRecordWhy::Directory(why)))?;
        out.push(blaze_cas::Key(entry.record));
    }
    let listed_start = out.len();
    if let Some(crate::engine_body_plan::CrateD189Parts { held_bodies, held_count: _, tree_record, effect_items }) = d189 {
        out.push(blaze_cas::Key(held_bodies.0));
        out.push(blaze_cas::Key(tree_record.0));
        if let Some(effect_items) = effect_items {
            out.push(blaze_cas::Key(effect_items.0));
        }
    }
    // BSD1 is a page dependency, outside the immutable put_all extras index.
    let owned = out.len() - start;
    if let Some(key) = crate::unused_deps::semantic_deps_key_from_parts(view.name, &view) {
        out.push(blaze_cas::Key(key.0));
    }
    // The readers return None for partial sidecar sets or a non-source locator.
    // Only the inline links digest can legitimately contribute no store key.
    let links = Name::links_of(name);
    if view.parts().filter(|part| part.name != links).count() != out.len() - listed_start {
        return Err(PublishError::InvalidPayload { record, what: "incomplete, duplicate or unknown scope sidecar" });
    }
    Ok(owned)
}

/// Verifies that the `CrateScope` record under `record` AND every expansion and D189 sidecar child
/// record it lists are present in `lent`, appending all owned child keys onto `out` and returning
/// the count belonging to the scope's own side index (before BSD1).
///
/// Enforces strict bottom-up Merkle visibility: no answer page, `beside` index, or reach root may
/// ever reference a `CrateScope` record unless both the record itself and 100% of its owned child
/// records are already present in `lent`.
fn verify_scope_record_owned<D: Driver, A: core::alloc::Allocator>(
    lent: &blaze_cas::plain::Lent<D, crate::store::StoreAlloc>,
    name: Name,
    record: Key,
    out: &mut Vec<blaze_cas::Key, A>,
) -> Result<usize, PublishError> {
    let owned_from = out.len();
    let read = lent
        .with_bytes(&blaze_cas::Key(record.0), |_, _, bytes| scope_owned_keys_into(name, record, bytes, out))
        .map_err(PublishError::Cas)?;
    let owned = match read {
        Some(read) => read?,
        None => return Err(PublishError::ScopeRecord { record, why: ScopeRecordWhy::Missing }),
    };
    for &child in &out[owned_from..] {
        if lent.tag_of(&child).map_err(PublishError::Cas)?.is_none() {
            return Err(PublishError::ScopeRecord {
                record,
                why: ScopeRecordWhy::MissingChild { child: Key(child.0) },
            });
        }
    }
    Ok(owned)
}

/// Append every indirect record the row needs and verify it in this store generation.
/// Return the scope side-index prefix length and whether this is a shared signature.
/// The page publisher flattens this list because GC follows only one index.
pub(crate) fn verify_page_record<D: Driver, A: core::alloc::Allocator>(
    lent: &blaze_cas::plain::Lent<D, crate::store::StoreAlloc>,
    name: Name,
    record: Key,
    out: &mut Vec<blaze_cas::Key, A>,
) -> Result<(usize, bool), PublishError> {
    use blaze_drive::{Kind, Locate, record::Stored};
    use crate::engine_body_facts::{self, BodyFacts};

    match name.kind {
        Kind::CrateScope => return verify_scope_record_owned(lent, name, record, out).map(|owned| (owned, false)),
        Kind::BodyCheck | Kind::Signature => {}
        // Fetch is the engine's source receipt. The pack manifest of the drive
        // protocol is not persisted in an engine answer.
        Kind::Units | Kind::UnitGraph | Kind::Fetch | Kind::FileItems | Kind::ModuleScope
        | Kind::Group | Kind::Expansion | Kind::ImplBucket | Kind::Code | Kind::Test
        | Kind::MacroModule | Kind::Surface | Kind::Owners | Kind::Script | Kind::Links
        | Kind::Native | Kind::Given | Kind::Lint => return Ok((0, false)),
    }
    let start = out.len();
    let invalid = |what| PublishError::InvalidPayload { record, what };
    let missing = |key| PublishError::MissingPayload { name, record, key };
    let shared = lent.with_bytes(&blaze_cas::Key(record.0), |_, _, bytes| {
        let view = match blaze_drive::record::open(bytes) {
            Ok(Stored::Whole(view)) => view,
            Ok(Stored::Shape(_)) => return Err(invalid("run facts require a whole drive record")),
            Err(_) => return Err(invalid("invalid drive record for run facts")),
        };
        if name.kind == Kind::Signature {
            // A shared constructor record names its backing Names/Heads shard
            // and all members' BSD1 parts. Its closure must be row-independent.
            if view.name != name {
                if view.name != Name::new(Kind::Signature, view.source) {
                    return Err(invalid("signature belongs to another task"));
                }
                out.push(blaze_cas::Key(view.source));
            }
            for part in view.parts() {
                match part.locate {
                    Locate::Source(id) => out.push(blaze_cas::Key(id)),
                    Locate::File { .. } | Locate::Key(_) => return Err(invalid("invalid signature semantic dependency")),
                }
            }
        } else if view.name != name {
            return Err(invalid("body facts belong to another task"));
        }
        let facts = crate::engine_run_answer::facts_of(name, view.payload).map_err(invalid)?;
        let BodyFacts { class: _, covers: _, typed, body_ir, semantic_deps } =
            engine_body_facts::read(facts).map_err(|_| invalid("malformed BRF2 run facts"))?;
        if let Some(key) = typed { out.push(blaze_cas::Key(key.0)); }
        if let Some(key) = body_ir { out.push(key); }
        if let Some(key) = semantic_deps { out.push(blaze_cas::Key(key.0)); }
        Ok(view.name != name)
    }).map_err(PublishError::Cas)?.ok_or_else(|| missing(record))??;
    for &child in &out[start..] {
        if lent.tag_of(&child).map_err(PublishError::Cas)?.is_none() {
            return Err(missing(Key(child.0)));
        }
    }
    Ok((0, shared))
}

#[cfg(test)]
pub(crate) use pages::PagesAnswer;

#[cfg(test)]
mod pages {
    use core::sync::atomic::{AtomicU64, Ordering};

    use blaze_answer::{CellDigest, Flags, Serial, TreeDigest};
    use blaze_drive::cells::Cell;
    use blaze_drive::key::ABSENT;
    use blaze_engine::last::{Found, LastAnswer, LastError, LastRow, ReadOf, Touched};
    use blaze_engine::pages::Kept;
    use blaze_engine::{CellId, Planned};
    use blaze_ids::ContentId;
    use blaze_own::Alloc;
    use blaze_own::cap::Vec as CapVec;

    use super::{Key, Name};
    use crate::engine_answer::Facts;

    #[derive(Default)]
    struct Counters {
        rows: AtomicU64,
        reads: AtomicU64,
        readers: AtomicU64,
        bytes: AtomicU64,
    }

    impl Counters {
        fn add(counter: &AtomicU64, n: u64) {
            counter.fetch_add(n, Ordering::Relaxed);
        }

        fn get(&self) -> Touched {
            Touched {
                rows: self.rows.load(Ordering::Relaxed),
                reads: self.reads.load(Ordering::Relaxed),
                readers: self.readers.load(Ordering::Relaxed),
                bytes: self.bytes.load(Ordering::Relaxed),
            }
        }
    }

    const fn len64(n: usize) -> u64 {
        bstd::int::Cast::<usize, u64>::widen(n)
    }

    fn len32(n: usize) -> u32 {
        u32::try_from(n).unwrap_or(u32::MAX)
    }

    /// The loaded [`Kept`] (engine_answer.rs
    /// `load_answer`, which read every page), the pointer's facts, and the tree the sweep found the
    /// pointer answers (`Some` when nothing it read moved: the page form keeps no tree digest).
    pub(crate) struct PagesAnswer<'k, 'a> {
        kept: &'k Kept<'a>,
        facts: Facts,
        answered: Option<TreeDigest>,
        counters: Counters,
    }

    impl<'k, 'a> PagesAnswer<'k, 'a> {
        /// `bytes`: the pages' bytes `load_answer` read (`Root::bytes`): the load touched them all.
        pub(crate) fn new(kept: &'k Kept<'a>, bytes: u64, facts: Facts, answered: Option<TreeDigest>) -> PagesAnswer<'k, 'a> {
            let answer = &kept.answer;
            let counters = Counters::default();
            Counters::add(&counters.rows, len64(answer.rows.len()));
            Counters::add(&counters.reads, answer.rows.values().map(|row| len64(row.reads.len())).sum::<u64>());
            Counters::add(&counters.bytes, bytes);
            PagesAnswer { kept, facts, answered, counters }
        }
    }

    /// A page row's reads as the seam's cells.
    pub(crate) struct PageReads<'r> {
        inner: core::slice::Iter<'r, (CellId, ContentId)>,
        walked: &'r AtomicU64,
    }

    impl Iterator for PageReads<'_> {
        type Item = CellId;

        fn next(&mut self) -> Option<CellId> {
            let (id, _) = self.inner.next()?;
            Counters::add(self.walked, 1);
            Some(*id)
        }
    }

    /// A page row's defines as the seam's cells.
    pub(crate) struct PageDefines<'r> {
        of: Name,
        inner: core::slice::Iter<'r, (Cell, ContentId)>,
    }

    impl Iterator for PageDefines<'_> {
        type Item = (CellId, CellDigest);

        fn next(&mut self) -> Option<(CellId, CellDigest)> {
            let (cell, digest) = self.inner.next()?;
            Some((CellId { of: self.of, cell: *cell }, CellDigest::of(digest)))
        }
    }

    impl LastAnswer for PagesAnswer<'_, '_> {
        type Task = Name;
        type Cell = CellId;
        type Reads<'r>
            = PageReads<'r>
        where
            Self: 'r;
        type Defines<'r>
            = PageDefines<'r>
        where
            Self: 'r;
        type Seen<'r>
            = core::iter::Copied<core::slice::Iter<'r, (CellId, ContentId)>>
        where
            Self: 'r;

        fn serial(&self) -> Serial {
            Serial(self.kept.answer.serial.0)
        }

        fn certificate(&self, tree: &TreeDigest) -> bool {
            self.answered == Some(*tree) && self.facts.owed == 0 && self.facts.printed.replayable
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
            let answer = &self.kept.answer;
            let owed = answer.owed_tasks.get(&task);
            let Some(row) = answer.rows.get(&task) else {
                return Ok(owed.map(|planned| LastRow {
                    key: Key::default(),
                    out: ABSENT,
                    serial: Serial(answer.serial.0),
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
            let (phase, file, source) = owed.map_or((row.phase, row.file, row.source), |planned| (planned.phase, planned.file, planned.source));
            Ok(Some(LastRow {
                key: row.key,
                out: row.out,
                serial: Serial(row.serial.0),
                phase,
                file,
                source,
                flags: Flags(flags),
                findings: row.findings,
                reads: len32(row.reads.len()),
                defines: len32(row.defines.len()),
            }))
        }

        fn reads(&self, task: Name) -> Option<PageReads<'_>> {
            let reads = match self.kept.answer.rows.get(&task) {
                Some(row) => &row.reads[..],
                // An owed task with no row exists only in the plan.
                None if self.kept.answer.owed_tasks.contains_key(&task) => &[],
                None => return None,
            };
            Some(PageReads { inner: reads.iter(), walked: &self.counters.reads })
        }

        fn defines(&self, task: Name) -> Option<PageDefines<'_>> {
            let defines = match self.kept.answer.rows.get(&task) {
                Some(row) => &row.defines[..],
                None if self.kept.answer.owed_tasks.contains_key(&task) => &[],
                None => return None,
            };
            Some(PageDefines { of: task, inner: defines.iter() })
        }

        fn stands(&self, task: Name) -> Option<bool> {
            let answer = &self.kept.answer;
            match answer.rows.get(&task) {
                Some(row) => Some(row.reads.iter().all(|(id, seen)| answer.cell(id) == *seen)),
                None => answer.owed_tasks.contains_key(&task).then_some(true),
            }
        }

        /// A read list is in read order (engine.rs invariant 9), not sorted: the cell is found by a
        /// binary search over the row's order by cell (`Row::read_of`), O(log reads).
        fn read_of(&self, task: Name, cell: CellId) -> Result<ReadOf, LastError> {
            Ok(match self.kept.answer.rows.get(&task) {
                Some(row) => {
                    let (seen, compared) = row.read_of(&cell);
                    ReadOf { found: seen.map_or(Found::NotRead, Found::Saw), compared }
                }
                None => ReadOf { found: Found::NotRead, compared: 0 },
            })
        }

        fn digest(&self, cell: CellId) -> CellDigest {
            CellDigest::of(&self.kept.answer.cell(&cell))
        }

        fn content(&self, cell: CellId) -> ContentId {
            self.kept.answer.cell(&cell)
        }

        fn moved(&self, cell: CellId) -> Serial {
            let answer = &self.kept.answer;
            match answer.cells.get(&cell) {
                Some((_, at)) => Serial(at.0),
                None => Serial(answer.owed_cells.get(&cell).map_or(0, |at| at.0)),
            }
        }

        fn seen(&self, task: Name) -> Option<core::iter::Copied<core::slice::Iter<'_, (CellId, ContentId)>>> {
            let reads = match self.kept.answer.rows.get(&task) {
                Some(row) => &row.reads[..],
                None if self.kept.answer.owed_tasks.contains_key(&task) => &[],
                None => return None,
            };
            Counters::add(&self.counters.reads, len64(reads.len()));
            Some(reads.iter().copied())
        }

        fn readers(&self, cell: CellId) -> Result<CapVec<Name>, LastError> using alloc: Alloc<'_> {
            let mut out = crate::guarded::Scratch::new();
            if let Some(readers) = self.kept.answer.readers.get(&cell) {
                out.extend_from_iter(readers.iter().copied());
            }
            Counters::add(&self.counters.readers, len64(out.len()));
            Ok(out.into_inner().dismiss().0)
        }

        fn file_tasks(&self, file: Name) -> Result<CapVec<Name>, LastError> using alloc: Alloc<'_> {
            let mut out = crate::guarded::Scratch::new();
            if let Some(names) = self.kept.answer.by_file.get(&file) {
                out.extend_from_iter(names.iter().copied());
            }
            Ok(out.into_inner().dismiss().0)
        }

        fn owed(&self) -> Result<CapVec<Planned>, LastError> using alloc: Alloc<'_> {
            let mut out = crate::guarded::Scratch::new();
            out.extend_from_iter(self.kept.answer.owed_tasks.values().copied());
            Ok(out.into_inner().dismiss().0)
        }

        fn owed_cells(&self) -> Result<CapVec<(CellId, Serial)>, LastError> using alloc: Alloc<'_> {
            let mut out = crate::guarded::Scratch::new();
            out.extend_from_iter(self.kept.answer.owed_cells.iter().map(|(id, at)| (*id, Serial(at.0))));
            Ok(out.into_inner().dismiss().0)
        }

        fn with_findings(&self) -> Result<CapVec<(Name, u32)>, LastError> using alloc: Alloc<'_> {
            let answer = &self.kept.answer;
            let mut out = crate::guarded::Scratch::new();
            out.extend_from_iter(answer.with_findings.iter().map(|name| (*name, answer.rows.get(name).map_or(0, |row| row.findings))));
            Ok(out.into_inner().dismiss().0)
        }

        fn touched(&self) -> Touched {
            self.counters.get()
        }
    }
}
