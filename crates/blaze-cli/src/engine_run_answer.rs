//! The engine's stored answer as the run path reads it (run.md, "Run and test read the engine's
//! answer", piece E2): [`EngineAnswer`] implements `run_ids.rs`'s two seams, [`Today`] (a name's
//! out, a cell's digest) and [`Answer`] (a named record's parts then its payload, and a body's
//! facts), over the rows and records `engine-check` stored. Nothing here builds the old request.
//!
//! WHERE EACH THING IS READ, every one a point read of the answer (nothing loads the whole of it):
//! - a name's out: the row's [`RowFacts::out`] (`blaze_engine::Answer::row_facts`, a header read);
//! - a cell's digest today: the cell [`blaze_engine::Answer::cell`] gives, when the row's
//!   `defines` (`LastAnswer::defines`) lists the cell;
//! - a record: the key the row names ([`Records`]: the page header's `record` for the stored
//!   answer, `Kept::records` for one read whole), opened with the reader the old answer uses
//!   (run_ids.rs `open_record`);
//! - a body: its row (key) and its FACTS RECORD (engine_body_facts.rs: the class and the covered
//!   item keys). A row with no facts record is `Checked::Absent`, never `Clean` (rule 3); a
//!   record the row names that the store does not hold or that does not read is an error naming
//!   the body. A constructor's "body" is its ADT's head task (`Signature`): the same facts, the
//!   trailer of that task's record ([`facts_of`]);
//! - a body's reads: BY NEED, at the call that steps it, from the stored rows in place
//!   (`BodyReads` for `blaze_engine::Answer`, `Answer::observations` folded into one proof);
//! - a file the check planned no body task of (a features-skipped target's): its place in the
//!   root (`Root::places`, engine_check.rs `PLACE_SKIPPED`), so the walk does not open it.

use blaze_drive::{Cell, Key, Kind, Name, Tool, WireError, WireWhy};
use blaze_drive::record::{Stored as DriveRecord, WholeView};
use blaze_engine::last::{LastAnswer, LastError};
use blaze_engine::pages::{Kept, PagesError};
use blaze_engine::CellId;
use blaze_ids::ContentId;
use bstd::cx::Cx;

use crate::engine_answer::Stored;
use crate::engine_body_facts::Class;
use crate::run_ids::{
    Answer, BodyFacts, BodyReads, BodyScratch, Checked, Missing, Proof, ProofFold, RunIdsError,
    Seen, SyncAnswer, SyncWalkError, Today, Unread, cell_fact, open_record,
};
use crate::store::{Store, StoreSnapshot};
use crate::units::WorkspaceUnits;

#[derive(Clone, Copy)]
struct UnitsRecord<'a> {
    root: WholeView<'a>,
    members: WorkspaceUnits<'a>,
}

impl<'a> UnitsRecord<'a> {
    fn open(bytes: &'a [u8]) -> Result<Self, WireError> {
        let DriveRecord::Whole(root) = blaze_drive::record::open(bytes)? else {
            return Err(Self::error(WireWhy::Magic));
        };
        if root.name != Name::units() {
            return Err(Self::error(WireWhy::Magic));
        }
        Ok(Self { root, members: WorkspaceUnits::open(root.payload)? })
    }

    fn row(self, name: Name) -> Result<WholeView<'a>, WireError> {
        if name == self.root.name {
            return Ok(self.root);
        }
        let idx = self.members.index(name).ok_or_else(|| Self::error(WireWhy::Count(0)))?;
        self.members.member(idx)
    }

    fn error(why: WireWhy) -> WireError {
        WireError { what: "workspace units", at: 0, why }
    }

    fn visit<E>(self, name: Name, seen: &mut dyn FnMut(Seen<'_>) -> Result<(), E>, refused: impl FnOnce(WireError) -> E) -> Result<bool, E> {
        let row = self.row(name).map_err(refused)?;
        for part in row.parts() {
            seen(Seen::Part(part))?;
        }
        let payload = if name == self.root.name { &[][..] } else { row.payload };
        seen(Seen::Payload(payload))?;
        Ok(true)
    }
}

/// Where the record of a row is: the key the driver put it under.
pub(crate) trait Records: Sync {
    /// `name`'s record key; `Ok(None)`: the row has none (or there is no row). `Err`: the stored
    /// answer refused the page that holds it, by the page's own error (pages.rs `PagesError`).
    fn record(&self, name: Name) -> Result<Option<Key>, PagesError>;

    /// Whether the file `file`'s place carries engine_check.rs `PLACE_SKIPPED`: reached only from
    /// a target its features skip, outlined, with no body task (run_ids.rs `Answer::skipped`).
    fn skipped(&self, file: Name) -> bool;

    /// Fast bulk lookup of `name`'s `RowFacts` and stored record key in a single page lookup with
    /// zero `note_ask` lock overhead. Returns `Some(res)` when supported (e.g. [`Stored`]), or
    /// `None` when callers should use the serial [`EngineAnswer`] path.
    fn row_facts_and_record(&self, _name: Name) -> Option<Result<Option<(blaze_engine::RowFacts, Option<Key>)>, PagesError>> {
        None
    }

    /// Fast bulk lookup of `name`'s stored record key with zero `note_ask` lock overhead.
    fn record_fast(&self, name: Name) -> Result<Option<Key>, PagesError> {
        self.record(name)
    }

    /// Whether this `Records` implementation supports lock-free parallel [`SyncEngineAnswer`]
    /// walks via [`Records::row_facts_and_record`].
    fn supports_sync_walk(&self) -> bool {
        false
    }
}

/// Whether `place` is a features-skipped target's file (engine_check.rs `PLACE_SKIPPED`).
fn place_skipped(place: Option<&blaze_engine::pages::FilePlace>) -> bool {
    place.map_or(false, |place| place.flags & crate::engine_check::PLACE_SKIPPED != 0)
}

/// The answer read in place: a row's record is in the records section of its own page (the page
/// `page_of` names), never found through a producer header shard (pages/headers.rs, D187).
impl Records for Stored<'_> {
    /// The page `engine_ready_edit.rs` `page` reads (an unsaid ask), its refusal returned as is.
    fn record(&self, name: Name) -> Result<Option<Key>, PagesError> {
        match self.named_page(name, blaze_engine::Ask::Unsaid)? {
            Some(page) => self.record_on(page, name),
            None => Ok(None),
        }
    }

    /// The root's place of the file (the root holds every planned file's place, D187).
    fn skipped(&self, file: Name) -> bool {
        place_skipped(self.root.places.get(&file))
    }

    fn row_facts_and_record(&self, name: Name) -> Option<Result<Option<(blaze_engine::RowFacts, Option<Key>)>, PagesError>> {
        Some(Stored::row_facts_and_record(self, name))
    }

    fn record_fast(&self, name: Name) -> Result<Option<Key>, PagesError> {
        Stored::record_fast(self, name)
    }

    fn supports_sync_walk(&self) -> bool {
        true
    }
}

/// The answer read whole: its `records` column.
impl Records for Kept<'_> {
    fn record(&self, name: Name) -> Result<Option<Key>, PagesError> {
        Ok(self.records.get(&name).copied())
    }

    /// Its `places`: a decoded answer's are the root's (pages.rs `decode_at`); a request's own
    /// hold only the files it planned, and a file not there is not said to be skipped (the walk
    /// then refuses a body part with no row by name).
    fn skipped(&self, file: Name) -> bool {
        place_skipped(self.places.get(&file))
    }
}

/// The engine's stored answer as [`Today`] and [`Answer`]: `answer` the rows (from
/// `Stored::answer`, or the whole `Kept::answer`), `records` where each row's record is, `store`
/// the records' bytes.
pub(crate) struct EngineAnswer<'q, 'a, 's, 'm> {
    answer: &'q blaze_engine::Answer<'a>,
    records: &'q dyn Records,
    store: &'s mut dyn Store<'m>,
    units: Option<(Key, UnitsRecord<'m>)>,
}

impl<'q, 'a, 's, 'm> EngineAnswer<'q, 'a, 's, 'm> {
    pub(crate) fn new(answer: &'q blaze_engine::Answer<'a>, records: &'q dyn Records, store: &'s mut dyn Store<'m>) -> Self {
        EngineAnswer { answer, records, store, units: None }
    }

    /// A page the stored answer refused while a point read answered `None`: stops the question
    /// that asked, naming `name` (rule 3: a refused page is never read as an absent row).
    fn refused(&self, name: Name) -> Result<(), RunIdsError<'static>> {
        match LastAnswer::refusal(self.answer) {
            Some(why) => Err(RunIdsError::EngineAnswer { name, why }),
            None => Ok(()),
        }
    }
}

impl Today for EngineAnswer<'_, '_, '_, '_> {
    /// The row's `out`.
    fn out(&self, name: Name) -> Result<Option<ContentId>, LastError> {
        match self.answer.row_facts(name) {
            Ok(Some(row)) => Ok(Some(row.out)),
            Ok(None) => match LastAnswer::refusal(self.answer) {
                Some(why) => Err(why),
                None => Ok(None),
            },
            Err(why) => Err(why),
        }
    }

    /// The row's `defines` entry for `cell`: its digest today. `None`: no row, or it defines no
    /// such cell.
    fn cell(&self, name: Name, cell: Cell) -> Option<ContentId> {
        let id = CellId { of: name, cell };
        let mut defines = LastAnswer::defines(self.answer, name)?;
        defines.any(|(defined, _)| defined == id).then(|| self.answer.cell(&id))
    }
}

impl Answer for EngineAnswer<'_, '_, '_, '_> {
    fn open(&mut self, cx: &Cx, name: Name, seen: &mut dyn FnMut(Seen<'_>) -> Result<(), RunIdsError<'static>>) -> Result<bool, RunIdsError<'static>> {
        let record = self.records.record(name).map_err(|why| RunIdsError::EngineAnswer { name, why: LastError::Pages(why) })?;
        let Some(at) = record else {
            // No record: no row, or a row that keeps none; a refused page is told, not skipped.
            self.refused(name)?;
            return Ok(false);
        };
        if name.kind == Kind::Units {
            let refused = |why| RunIdsError::AnswerRecord { name, why };
            let (key, units) = match self.units {
                Some(cached) => cached,
                None => {
                    let held = match self.store.get(cx, at) {
                        Ok(Some(held)) => held,
                        Ok(None) => return Err(RunIdsError::AnswerGone { name }),
                        Err(why) => return Err(RunIdsError::AnswerStore { name, why }),
                    };
                    let cached = (at, UnitsRecord::open(held.bytes).map_err(refused)?);
                    self.units = Some(cached);
                    cached
                }
            };
            if key != at {
                return Err(refused(UnitsRecord::error(WireWhy::Magic)));
            }
            return units.visit(name, seen, refused);
        }
        open_record(cx, &mut *self.store, name, at, seen)
    }

    fn skipped(&self, file: Name) -> bool {
        self.records.skipped(file)
    }

    fn body(
        &mut self,
        cx: &Cx,
        check: Name,
        _tool: Tool,
        _known: Option<(ContentId, Name)>,
        out: &mut BodyScratch<'_>,
    ) -> Result<Option<BodyFacts>, RunIdsError<'static>> {
        out.clear();
        let row = match self.answer.row_facts(check) {
            Ok(Some(row)) => row,
            Ok(None) => {
                self.refused(check)?;
                return Ok(None);
            }
            Err(why) => return Err(RunIdsError::EngineAnswer { name: check, why }),
        };
        // What `WorkspaceBody` holds besides the item: the row's source is the body's entry text
        // and its file the `FileItems` that lists it.
        let held = BodyFacts { key: row.key.0, checked: Checked::Absent(Missing::NoRecord), text: row.source, file: row.file };
        let record = self.records.record(check).map_err(|why| RunIdsError::EngineAnswer { name: check, why: LastError::Pages(why) })?;
        // A row with no facts record: never `Clean`.
        let Some(at) = record else { return Ok(Some(held)) };
        let bytes = self.store.get(cx, at).map_err(|why| RunIdsError::AnswerStore { name: check, why })?;
        let Some(bytes) = bytes else { return Err(RunIdsError::AnswerGone { name: check }) };
        // The facts are the record's PAYLOAD (the Bodies stage puts a plain drive record: its
        // head, then the facts bytes; engine_check.rs).
        let whole = match blaze_drive::record::open(bytes.bytes).map_err(|why| RunIdsError::AnswerRecord { name: check, why })? {
            blaze_drive::record::Stored::Whole(whole) => whole,
            blaze_drive::record::Stored::Shape(_) => return Err(RunIdsError::EngineBody { check, what: "its facts record is a shape record, which holds no payload" }),
        };
        let facts = facts_of(check, whole.payload).map_err(|what| RunIdsError::EngineBody { check, what })?;
        let facts = crate::engine_body_facts::read(facts).map_err(|_| RunIdsError::EngineBody { check, what: "its facts record does not read (engine_body_facts.rs)" })?;
        let checked = match facts.class {
            Class::Clean => Checked::Clean,
            // At least one error by its type: a zero count was refused where the record was read
            // (engine_body_facts.rs `BodyFactsError::NoErrors`; rule 74).
            Class::Errors { errors, first } => Checked::Errors { errors, first },
            // Types whole, borrows not checked: run (D151, `Checked::runs`).
            Class::Typed { rule } => Checked::Typed { rule },
            Class::Untyped { rule } => Checked::Incomplete { rule },
        };
        out.extend_covers(facts.covered());
        // Its reads are not copied here: its check's proof is read by need at the call
        // (`BodyReads` below, run_ids.rs `RunIds::runnable`).
        Ok(Some(BodyFacts { checked, ..held }))
    }

    fn checkout_dep_digest(&self, scope: Name, alloc: blaze_own::Alloc<'_>) -> Result<Option<[u8; 32]>, RunIdsError<'static>> {
        let row = match self.answer.row_facts(scope) {
            Ok(Some(row)) => row,
            Ok(None) => {
                self.refused(scope)?;
                return Ok(None);
            }
            Err(why) => return Err(RunIdsError::EngineAnswer { name: scope, why }),
        };
        let mut rows: blaze_run::guarded::GuardedVec<'_, (Name, Cell, ContentId)> = match self.answer.observations(scope) {
            Ok(Some(seen)) => {
                let mut v = blaze_run::guarded::GuardedVec::with_capacity_in(seen.len(), alloc);
                for (id, saw) in seen {
                    v.push((id.of, id.cell, saw));
                }
                v
            }
            Ok(None) => match self.answer.read_cells(scope) {
                Ok(Some(reads)) => {
                    let row_serial = blaze_answer::Serial(row.serial.0);
                    let mut v = blaze_run::guarded::GuardedVec::with_capacity_in(reads.len(), alloc);
                    for id in reads {
                        let now = self.answer.cell(&id);
                        let saw = if LastAnswer::moved(self.answer, id) <= row_serial {
                            now
                        } else if now == blaze_drive::key::ABSENT {
                            ContentId([0xFF; 32])
                        } else {
                            blaze_drive::key::ABSENT
                        };
                        v.push((id.of, id.cell, saw));
                    }
                    v
                }
                Ok(None) => {
                    self.refused(scope)?;
                    return Ok(None);
                }
                Err(why) => return Err(RunIdsError::EngineAnswer { name: scope, why }),
            },
            Err(why) => return Err(RunIdsError::EngineAnswer { name: scope, why }),
        };
        rows.sort_unstable();
        let mut h = blaze_ids::Hasher::new(crate::run_ids::CHECKOUT_DEP_DIGEST_DOMAIN);
        h.id(&row.out);
        h.update(&u64::try_from(rows.len()).unwrap_or(u64::MAX).to_le_bytes());
        for (of, cell, saw) in rows {
            h.part(of.kind.name().as_bytes()).id(&of.subject).update(&cell.0).id(&saw);
            if of.kind == blaze_drive::Kind::FileItems {
                let whole = self.out(of)
                    .map_err(|why| RunIdsError::EngineAnswer { name: of, why })?
                    .unwrap_or(blaze_drive::key::ABSENT);
                let data = self.cell(of, crate::engine_tasks::DATA).unwrap_or(blaze_drive::key::ABSENT);
                h.id(&whole).id(&data);
            }
        }
        self.refused(scope)?;
        Ok(Some(h.finish().0))
    }
}

/// Lock-free `Sync` answer read path backed by a paged [`Records`] implementation (typically
/// [`Stored`]) and a committed [`StoreSnapshot`]: performs 1 page lookup per body with zero
/// `note_ask` lock overhead so cold `workspace_of_scoped_sync` walks scale across `cx.workers()`.
pub(crate) struct SyncEngineAnswer<'r, 's> {
    records: &'r dyn Records,
    snapshot: &'s StoreSnapshot,
    units: std::sync::OnceLock<(Key, Result<UnitsRecord<'s>, UnitsReadError>)>,
}

enum UnitsReadError {
    Missing,
    Store(blaze_cas::plain::SnapshotError),
    Record(WireError),
}

impl<'r, 's> SyncEngineAnswer<'r, 's> {
    /// Lock-free `Sync` answer over `Standing::records()` and a committed [`StoreSnapshot`];
    /// returns `None` when `records` does not support fast bulk `row_facts_and_record` lookups.
    pub(crate) fn from_records(records: &'r dyn Records, snapshot: &'s StoreSnapshot) -> Option<Self> {
        records.supports_sync_walk().then_some(SyncEngineAnswer { records, snapshot, units: std::sync::OnceLock::new() })
    }
}

impl SyncAnswer for SyncEngineAnswer<'_, '_> {
    fn open(
        &self,
        name: Name,
        seen: &mut dyn FnMut(Seen<'_>) -> Result<(), SyncWalkError>,
    ) -> Result<bool, SyncWalkError> {
        let record = self
            .records
            .record_fast(name)
            .map_err(|why| SyncWalkError::EngineAnswer { name, why: LastError::Pages(why) })?;
        let Some(at) = record else {
            return Ok(false);
        };
        if name.kind == Kind::Units {
            let refused = |why| SyncWalkError::AnswerRecord { name, why };
            let (key, units) = self.units.get_or_init(|| {
                let record = match self.snapshot.get(at) {
                    Ok(Some(bytes)) => UnitsRecord::open(bytes).map_err(UnitsReadError::Record),
                    Ok(None) => Err(UnitsReadError::Missing),
                    Err(why) => Err(UnitsReadError::Store(why)),
                };
                (at, record)
            });
            if *key != at {
                return Err(refused(UnitsRecord::error(WireWhy::Magic)));
            }
            return match units {
                Ok(units) => units.visit(name, seen, refused),
                Err(UnitsReadError::Missing) => Err(SyncWalkError::AnswerGone { name }),
                Err(UnitsReadError::Store(why)) => Err(SyncWalkError::SnapshotStore { name, key: at, why: why.clone() }),
                Err(UnitsReadError::Record(why)) => Err(refused(*why)),
            };
        }
        let bytes = self
            .snapshot
            .get(at)
            .map_err(|why| SyncWalkError::SnapshotStore { name, key: at, why })?;
        let Some(bytes) = bytes else {
            return Err(SyncWalkError::AnswerGone { name });
        };
        match blaze_drive::record::open(bytes).map_err(|why| SyncWalkError::AnswerRecord { name, why })? {
            blaze_drive::record::Stored::Whole(whole) => {
                for part in whole.parts() {
                    seen(Seen::Part(part))?;
                }
                seen(Seen::Payload(whole.payload))?;
                Ok(true)
            }
            blaze_drive::record::Stored::Shape(_) => Err(SyncWalkError::AnswerShape { name }),
        }
    }

    fn skipped(&self, file: Name) -> bool {
        self.records.skipped(file)
    }

    fn body(
        &self,
        check: Name,
        _tool: Tool,
        on_cover: &mut dyn FnMut(blaze_typeck::ItemKey),
    ) -> Result<Option<BodyFacts>, SyncWalkError> {
        let Some(res) = self.records.row_facts_and_record(check) else {
            return Ok(None);
        };
        let Some((row, record)) =
            res.map_err(|why| SyncWalkError::EngineAnswer { name: check, why: LastError::Pages(why) })?
        else {
            return Ok(None);
        };
        let held = BodyFacts {
            key: row.key.0,
            checked: Checked::Absent(Missing::NoRecord),
            text: row.source,
            file: row.file,
        };
        let Some(at) = record else {
            return Ok(Some(held));
        };
        let bytes = self
            .snapshot
            .get(at)
            .map_err(|why| SyncWalkError::SnapshotStore { name: check, key: at, why })?;
        let Some(bytes) = bytes else {
            return Err(SyncWalkError::AnswerGone { name: check });
        };
        let whole = match blaze_drive::record::open(bytes).map_err(|why| SyncWalkError::AnswerRecord { name: check, why })? {
            blaze_drive::record::Stored::Whole(whole) => whole,
            blaze_drive::record::Stored::Shape(_) => {
                return Err(SyncWalkError::EngineBody {
                    check,
                    what: "its facts record is a shape record, which holds no payload",
                });
            }
        };
        let facts = facts_of(check, whole.payload).map_err(|what| SyncWalkError::EngineBody { check, what })?;
        let facts = crate::engine_body_facts::read(facts).map_err(|_| SyncWalkError::EngineBody {
            check,
            what: "its facts record does not read (engine_body_facts.rs)",
        })?;
        let checked = match facts.class {
            Class::Clean => Checked::Clean,
            Class::Errors { errors, first } => Checked::Errors { errors, first },
            Class::Typed { rule } => Checked::Typed { rule },
            Class::Untyped { rule } => Checked::Incomplete { rule },
        };
        for item in facts.covered() {
            on_cover(item);
        }
        Ok(Some(BodyFacts { checked, ..held }))
    }
}

/// The run facts' bytes (engine_body_facts.rs's form) in the payload of `check`'s record, the one
/// place that says where they are: a `BodyCheck`'s record IS its facts; a head task's
/// (`Signature`) holds them after its runs (engine_seeds.rs `runs_from`, engine_heads.rs
/// `ctor_facts`). A head payload with no trailer is refused by name.
pub(crate) fn facts_of(check: Name, payload: &[u8]) -> Result<&[u8], &'static str> {
    match check.kind {
        Kind::Signature => crate::engine_seeds::runs_from(payload).map(|(_, facts)| facts),
        Kind::BodyCheck => Ok(payload),
        Kind::Units | Kind::UnitGraph | Kind::Fetch | Kind::FileItems | Kind::ModuleScope
        | Kind::Group | Kind::Expansion | Kind::ImplBucket | Kind::Code | Kind::Test
        | Kind::MacroModule | Kind::Surface | Kind::Owners | Kind::Script | Kind::Links
        | Kind::Native | Kind::Given | Kind::Lint | Kind::CrateScope => Err("task has no run facts"),
    }
}

/// A workspace body's proof from the stored rows themselves (engine_check.rs `Standing::rows`),
/// read in place by need: the row's reads in its stored order, each a cell fact with the digest
/// the check saw and the cell's digest today, folded as they stream (run_ids.rs `ProofFold`),
/// nothing copied. A row the answer does not hold is `NoRow`, a refused page `Refused` (rule 3:
/// never read as an absent row), more than `most` reads `TooManyReads` (rule 18).
impl BodyReads for blaze_engine::Answer<'_> {
    fn proof(&self, check: Name, most: u32) -> Result<Proof, Unread> {
        let refused = |answer: &Self| LastAnswer::refusal(answer).is_some();
        let mut fold = ProofFold::new(check);
        let most_usize = usize::try_from(most).unwrap_or(usize::MAX);
        match self.observations(check) {
            Ok(Some(seen)) => {
                let count = seen.len();
                if count > most_usize {
                    return Err(Unread::TooManyReads { check, count, most });
                }
                for (id, saw) in seen {
                    fold.read(&cell_fact(id.of, id.cell), &saw, &self.cell(&id));
                }
            }
            Ok(None) => match self.read_cells(check) {
                Ok(Some(reads)) => {
                    let count = reads.len();
                    if count > most_usize {
                        return Err(Unread::TooManyReads { check, count, most });
                    }
                    let row_serial = match self.row_facts(check) {
                        Ok(Some(facts)) => blaze_answer::Serial(facts.serial.0),
                        Ok(None) if refused(self) => return Err(Unread::Refused { check }),
                        Ok(None) => return Err(Unread::NoRow { check }),
                        Err(_) => return Err(Unread::Refused { check }),
                    };
                    for id in reads {
                        let now = self.cell(&id);
                        let saw = if LastAnswer::moved(self, id) <= row_serial {
                            now
                        } else if now == blaze_drive::key::ABSENT {
                            ContentId([0xFF; 32])
                        } else {
                            blaze_drive::key::ABSENT
                        };
                        fold.read(&cell_fact(id.of, id.cell), &saw, &now);
                    }
                }
                Ok(None) if refused(self) => return Err(Unread::Refused { check }),
                Ok(None) => return Err(Unread::NoRow { check }),
                Err(_) => return Err(Unread::Refused { check }),
            },
            Err(_) => return Err(Unread::Refused { check }),
        }
        // A page refused while a digest was read answered `ABSENT` for it: never folded as one.
        if refused(self) {
            return Err(Unread::Refused { check });
        }
        Ok(fold.finish())
    }
}
