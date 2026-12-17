//! A run's records sent INLINE, over descriptor 3 (blaze-launch wire/bytes.rs `Down::Bytes`,
//! run schema 6): the parent's [`Folder`] that writes no file. [`RecordsDir`], one file a
//! record under `run/records`, is the tested control and, until run_bytes_tests.rs and
//! blaze-launch-rt received_tests.rs pass on a clean compile, the default: each caller names
//! its [`Delivery`] at its one seam line ([`Chosen::of`]; rule 78: `Lazy`'s `D: Folder`).
//!
//! Why: a record a first call needs is often one the parent made a moment ago, still in its
//! store's arena and in no file yet, so the file was a second copy made to be read once. The
//! bytes go over the channel the program already holds, so no sandbox gains a path.
//!
//! What it keeps, and for how long (rule 51: nothing here outlives the run but store pointers):
//! - `sent`: every id whose bytes went on the wire (or are queued for it) this run. The child
//!   keeps every record it was sent for the whole run (blaze-launch-rt run_mode/received.rs),
//!   so each id is sent ONCE a run, however many publications name it (equal statics, equal
//!   code under two symbols, a datum two start-list groups share).
//! - the queue: the bytes of the answer at hand, copied from the store's entry (or the made
//!   entry), until the one writer ([`Needs`](crate::run_parent::Needs)) has framed them; cleared
//!   at the next [`Folder::begin`]. Its capacity is the largest single answer's.
//! - `codes`: each code record's id and the key of the entry holding it, for a crash's read
//!   (the child's copy died with it).
//!
//! A start-list replay (run_parent.rs `ahead_of`) finds a group's bytes without a front end: a
//! code row by its row's key (its entry's record), a datum (no key in its row) through a store
//! POINTER from its id to the entry that carries it, written the first time the datum is sent
//! ([`Folder::kept`]). Two pointer domains say how the entry carries it: as its own record (a
//! static's entry), or as one of its vtables (a code entry's). A datum or code row whose entry
//! the store does not hold (an unkeyed instance's, never put) is not placed ahead: it is
//! resolved at its first call, as a file the folder does not hold is.

use core::fmt;

use blaze_hash::{BuildKeyHasher, ByHash, ByHashSet};
use blaze_hash::cap::{Map, Set};
use blaze_ids::ContentId;
use blaze_ladder::code_records::{CodeClass, CodeKey, CodeStore, ENTRY_FORM, EntryError, EntryView, StoreError, entry_under};
use blaze_tier::record::VerifiedRecordBytes;
use blaze_launch::wire::RecordId;
use blaze_launch::wire::data::Datum;
use blaze_launch::wire::run::{BYTES_RECORD_MOST, Symbol};
use blaze_own::Alloc;
use crate::guarded::{Guarded, Scratch, guard};

use crate::boot_image::BootImageMissReason;
use crate::run_parent::{Folder, Front, ParentError, RecordsDir};
use crate::start_list::Row;

/// The pointer domain of a datum that is its entry's own record (a static's datum).
pub(crate) const RECORD_OF: &str = "blaze-cli run record by id: the entry's own record 1";
/// The pointer domain of a datum that is one of its entry's vtables (code_records.rs form 6).
pub(crate) const VTABLE_OF: &str = "blaze-cli run record by id: a vtable the entry carries 1";

/// The store key of the pointer from datum `record` (its BLAKE3) to an entry carrying it, in
/// `domain` for code-record format [`ENTRY_FORM`]. The id names the bytes exactly, so any entry
/// of the same [`ENTRY_FORM`] it points to carries equal bytes (rule 21); including `ENTRY_FORM`
/// ensures an upgrade or downgrade between `blaze` builds with different entry formats never
/// resolves a datum pointer to an entry this build cannot read; nothing of the machine is in it
/// (rule 25).
pub(crate) fn pointer(domain: &'static str, record: &[u8; 32]) -> CodeKey {
    pointer_for_form(domain, record, ENTRY_FORM)
}

/// [`pointer`] parameterized by `entry_form` so tests can verify cross-form key isolation.
pub(crate) fn pointer_for_form(domain: &'static str, record: &[u8; 32], entry_form: u32) -> CodeKey {
    let mut bytes = [0u8; 36];
    bytes[..32].copy_from_slice(record);
    bytes[32..].copy_from_slice(&entry_form.to_le_bytes());
    CodeKey(ContentId::of(domain, &bytes))
}

/// Where a record's bytes are kept past this run, told to [`Folder::kept`] after it was filed.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Kept {
    /// A code record: the record of the entry under `key` (its start-list row's key).
    Code(CodeKey),
    /// A static's datum: the own record of the entry stored under `under`.
    Static { under: CodeKey },
    /// A vtable's datum: carried by the code entry stored under `under`.
    Vtable { under: CodeKey },
    /// Only in hand: an unkeyed entry's, never put; a replay resolves it again.
    Unkept,
}

/// The baseline is pinned through selection. A file is already available to the launcher.
/// For inline delivery the immutable store borrow keeps the validated bytes alive.
pub(crate) enum Baseline<'s> {
    Filed,
    Inline { key: CodeKey, bytes: &'s [u8] },
}

#[cfg(test)]
pub(crate) struct RawRecordForm;

#[cfg(test)]
impl blaze_ladder::body_ids::Form for RawRecordForm {
    fn declared(&self, entry: &[u8], out: &mut blaze_ladder::body_ids::DeclaredList<'_>) -> Result<(), EntryError> {
        let view = blaze_tier::record::read(entry).map_err(EntryError::Record)?;
        for i in 0..view.declared_count() {
            let row = view.declared(i);
            if row.kind == blaze_tier::record::DeclaredKind::Instance {
                out.push(blaze_typeck::ItemKey(row.item), row.name);
            }
        }
        Ok(())
    }
}

/// Keep the canonical decoder's proof next to its original entry. Static and
/// model forms have their own decoders and never receive a bzcode proof.
#[derive(Clone, Copy)]
pub(crate) struct DecodedEntry<'e> {
    bytes: &'e [u8],
    view: Option<EntryView<'e>>,
}

impl<'e> DecodedEntry<'e> {
    pub(crate) fn read(
        front: &impl Front, store: &'e dyn CodeStore, under: CodeKey, bytes: &'e [u8],
    ) -> Result<Self, EntryError> {
        Ok(Self { bytes, view: front.form().code_entry(store, under, bytes)? })
    }

    pub(crate) fn record(self, front: &impl Front) -> Result<&'e [u8], EntryError> {
        match self.view {
            Some(view) => Ok(view.record.bytes()),
            None => front.record_of(self.bytes),
        }
    }

    pub(crate) fn proof(self) -> Option<VerifiedRecordBytes<'e>> {
        self.view.map(|view| view.record.verified_bytes())
    }

    pub(crate) fn bytes(self) -> &'e [u8] {
        self.bytes
    }

    pub(crate) fn declared(self, front: &impl Front, out: &mut blaze_ladder::body_ids::DeclaredList<'_>) -> Result<(), EntryError> {
        match self.view {
            Some(view) => view.append_declared(out),
            None => front.form().declared(self.bytes, out),
        }
    }

    pub(crate) fn statics_named(
        self, front: &impl Front, out: &mut blaze_ladder::Covariant<'_, blaze_own::cap::Vec<Symbol>>,
    ) -> Result<(), EntryError> {
        let Some(view) = self.view else { return front.statics_named(self.bytes, out) };
        view.each_static_named(|target| with alloc = out.get().1 { out.push(Symbol(target.0)) })
    }

    pub(crate) fn each_vtable(
        self, front: &impl Front, symbol: [u8; 32], each: &mut dyn FnMut(Symbol, &[u8]) -> Result<(), ParentError>,
    ) -> Result<(), ParentError> {
        let Some(view) = self.view else { return front.each_vtable(symbol, self.bytes, each) };
        view.each_vtable(|name, datum| each(Symbol(name.0), datum.encoded()), |why| ParentError::Entry { symbol, why })
    }
}

/// These are the exact names that Walk::step_placed will reconstruct.
/// The optimized record's own declarations cannot certify a cold edge.
fn baseline_functions<'a>(
    front: &impl Front, symbol: [u8; 32], entry: DecodedEntry<'_>, alloc: Alloc<'a>,
) -> Result<ByHashSet<[u8; 32], Alloc<'a>>, ParentError> {
    let mut declarations = blaze_ladder::body_ids::DeclaredList::new_in(alloc);
    entry.declared(front, &mut declarations).map_err(|why| ParentError::Entry { symbol, why })?;
    let mut functions = ByHashSet::with_capacity_in(declarations.len(), alloc);
    for i in 0..declarations.len() {
        functions.insert(blaze_ladder::symbols::fn_symbol_of_name(declarations.row(i).1).0);
    }
    Ok(functions)
}

/// A staged image keeps just the entry slice and its proof per row. Only a
/// promoted target with a cold edge needs the full declarations again.
pub(crate) fn staged_functions<'a>(
    front: &impl Front, symbol: [u8; 32], bytes: &[u8], proof: Option<VerifiedRecordBytes<'_>>, alloc: Alloc<'a>,
) -> Result<ByHashSet<[u8; 32], Alloc<'a>>, ParentError> {
    let view = proof.map(|checked| EntryView::read_pinned(bytes, Some(checked)))
        .transpose().map_err(|why| ParentError::Entry { symbol, why })?;
    baseline_functions(front, symbol, DecodedEntry { bytes, view }, alloc)
}

/// Recover a cold edge only from the entry matching the certified row.
pub(crate) fn admitted_functions<'a>(
    row: Row, (front, store): (&impl Front, &dyn CodeStore), alloc: Alloc<'a>,
) -> Result<Option<ByHashSet<[u8; 32], Alloc<'a>>>, ParentError> {
    let mut declared = None;
    if admit_code(row, front, store, |_, _, entry| {
        declared = Some(baseline_functions(front, row.symbol.0, entry, alloc)?);
        Ok(())
    })?.is_some() {
        return Ok(None);
    }
    Ok(declared)
}

pub(crate) fn admit_code<'s, F: Front>(
    row: Row,
    front: &F,
    store: &'s dyn CodeStore,
    accept: impl FnOnce(&'s [u8], CodeKey, DecodedEntry<'s>) -> Result<(), ParentError>,
) -> Result<Option<BootImageMissReason>, ParentError> {
    let stored = |why| ParentError::Store { symbol: row.symbol.0, why };
    let target = store.pointed(row.key).map_err(stored)?;
    let under = target.unwrap_or(row.key);
    let Some(entry) = store.get(under).map_err(stored)? else {
        return Ok(Some(BootImageMissReason::MissingCode));
    };
    let unread = |why| ParentError::Entry { symbol: row.symbol.0, why };
    let entry = DecodedEntry::read(front, store, under, entry).map_err(unread)?;
    let bytes = entry.record(front).map_err(unread)?;
    if blaze_blake3::hash(bytes) != row.record.0 {
        if target.is_some() {
            return Ok(Some(BootImageMissReason::MovedCode));
        }
        return Err(stored(StoreError::Failed { key: under, what: "code digest disagrees with the certified start list" }));
    }
    accept(bytes, under, entry)?;
    Ok(None)
}

struct Siblings<'a> {
    symbols: ByHashSet<[u8; 32], Alloc<'a>>,
    records: ByHash<[u8; 32], Scratch<'a, u8>, Alloc<'a>>,
}

/// One decode per containing entry, even when a group names every vtable it carries.
/// Like VTABLE_OF, index siblings by record digest. Different symbols can share a
/// datum, and the retained carrier need only name one of them.
/// The front lends vtable bytes only inside its callback, so keep them in batch scratch.
pub(crate) struct VtableCache<'a> {
    entries: ByHash<[u8; 32], Siblings<'a>, Alloc<'a>>,
}

impl<'a> VtableCache<'a> {
    pub(crate) fn new(alloc: Alloc<'a>) -> Self {
        Self { entries: ByHash::new_in(alloc) }
    }
}

/// Resolve the same immutable bytes for inline placement and image construction. A moved
/// special is a normal miss. Bytes disagreeing with an immutable key are a store failure.
pub(crate) fn admit_record<F: Front>(
    symbol: Symbol,
    record: RecordId,
    code: Option<CodeKey>,
    front: &F,
    store: &dyn CodeStore,
    vtables: &mut VtableCache<'_>,
    mut accept: impl FnMut(&[u8], Kept) -> Result<(), ParentError>,
) -> Result<Option<BootImageMissReason>, ParentError> {
    let stored = |why| ParentError::Store { symbol: symbol.0, why };
    let unread = |why| ParentError::Entry { symbol: symbol.0, why };
    let mismatch = |key| stored(StoreError::Failed { key, what: "record digest disagrees with the certified start list" });
    if let Some(key) = code {
        return admit_code(Row { symbol, key, record }, front, store, |bytes, under, _| accept(bytes, Kept::Code(under)));
    }
    if let Some(under) = store.pointed(pointer(RECORD_OF, &record.0)).map_err(stored)? {
        if let Some(entry) = store.get(under).map_err(stored)? {
            let bytes = front.record_of(entry).map_err(unread)?;
            if blaze_blake3::hash(bytes) != record.0 {
                return Err(mismatch(under));
            }
            accept(bytes, Kept::Static { under })?;
            return Ok(None);
        }
    }
    let Some(under) = store.pointed(pointer(VTABLE_OF, &record.0)).map_err(stored)? else {
        return Ok(Some(BootImageMissReason::MissingDatum));
    };
    let alloc = *vtables.entries.allocator();
    let no_room = |len| ParentError::Sent { record: record.0, why: SentWhy::NoRoom { len } };
    let siblings: &Siblings<'_> = match vtables.entries.get(&under.0.0) {
        Some(hit) => hit,
        None => {
            let Some(entry) = store.get(under).map_err(stored)? else {
                return Ok(Some(BootImageMissReason::MissingVtable));
            };
            let mut siblings = Siblings { symbols: ByHashSet::new_in(alloc), records: ByHash::new_in(alloc) };
            DecodedEntry::read(front, store, under, entry).map_err(unread)?.each_vtable(front, symbol.0, &mut |name, bytes| {
                siblings.symbols.try_reserve(1).map_err(|_| no_room(name.0.len()))?;
                if !siblings.symbols.insert(name.0) {
                    return Err(unread(EntryError::VtablesOrder));
                }
                let digest = blaze_blake3::hash(bytes);
                let held = siblings.records.try_get_or_insert_with(&digest, |id| (*id, with alloc = alloc { Scratch::new() }))
                    .map_err(|_| no_room(bytes.len()))?;
                if held.is_empty() {
                    with alloc = alloc {
                        held.try_extend_from_slice(bytes).map_err(|_| no_room(bytes.len()))?;
                    }
                } else if held.as_slice() != bytes {
                    return Err(mismatch(under));
                }
                Ok(())
            })?;
            vtables.entries.try_get_or_insert_with(&under.0.0, |key| (*key, siblings))
                .map_err(|_| no_room(core::mem::size_of::<([u8; 32], Siblings<'_>)>()))?
        }
    };
    let Some(bytes) = siblings.records.get(&record.0) else {
        if siblings.symbols.contains(&symbol.0) {
            return Err(mismatch(under));
        }
        return Ok(Some(BootImageMissReason::MissingVtable));
    };
    accept(bytes, Kept::Vtable { under })?;
    Ok(None)
}

/// The records an answer (or a start-list group) sends inline, in the order queued, each
/// whole: what the one writer frames as `Bytes` before the frames that name them. Every
/// record in it is 1 byte to [`BYTES_RECORD_MOST`] long ([`RunBytes`] refuses any other by
/// name before queueing it).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct Sent<'s> {
    /// Each record's id and the end of its bytes in `bytes`.
    records: &'s [([u8; 32], usize)],
    bytes: &'s [u8],
}

impl Sent<'static> {
    /// Nothing sent inline: the files control's, and every model resolver's.
    pub(crate) const NONE: Sent<'static> = Sent { records: &[], bytes: &[] };
}

impl<'s> Sent<'s> {
    /// Builds a [`Sent`] view over already-staged `(id, end_offset)` pairs and flat `bytes`.
    pub(crate) fn from_parts(records: &'s [([u8; 32], usize)], bytes: &'s [u8]) -> Sent<'s> {
        Sent { records, bytes }
    }

    /// Each record, its id and its bytes, in the order queued.
    pub(crate) fn each(self) -> impl Iterator<Item = (RecordId, &'s [u8])> + 's {
        let mut start = 0;
        self.records.iter().map(move |&(id, end)| {
            let bytes = &self.bytes[start..end];
            start = end;
            (RecordId(id), bytes)
        })
    }
}

/// Why a record could not be sent inline, or found again for a replay or a crash's read.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum SentWhy {
    /// It has no bytes: a part is never empty (wire/bytes.rs), so it cannot be sent.
    Empty,
    /// It is longer than `BYTES_RECORD_MOST` (1 GiB), which the child refuses before it
    /// allocates.
    TooLong { len: usize },
    /// The parent's allocator refused room for its `len` bytes.
    NoRoom { len: usize },
    /// The store refused the pointer from its id, or a read through it or its row's key.
    Store(StoreError),
    /// The entry its id or key names does not read.
    Entry(EntryError),
    /// A crash's read of a code record this run did not send, or sent from an unkeyed entry
    /// (never put): the store holds no entry of it.
    NotKept,
}

impl fmt::Display for SentWhy {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            SentWhy::Empty => write!(f, "it has no bytes, and a `Bytes` part is never empty"),
            SentWhy::TooLong { len } => write!(f, "it is {len} bytes, longer than BYTES_RECORD_MOST ({BYTES_RECORD_MOST}), which the program refuses"),
            SentWhy::NoRoom { len } => write!(f, "the parent's allocator refused room for its {len} bytes"),
            SentWhy::Store(why) => write!(f, "{why}"),
            SentWhy::Entry(why) => write!(f, "the entry that holds it does not read: {why}"),
            SentWhy::NotKept => write!(f, "this run did not send it from an entry the store holds (an unkeyed instance's is never put), so its bytes are not here to read"),
        }
    }
}

/// How a run's records reach the program: what a caller names at its seam line.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Delivery {
    /// One file a record under the home's `run/records` ([`RecordsDir`]), kept as the tested
    /// control behind the seam (rule 78).
    #[cfg_attr(not(test), expect(dead_code, reason = "kept as the tested control in run_bytes_tests.rs (rule 78); live callers use Delivery::Inline"))]
    Files,
    /// Inline over descriptor 3 ([`RunBytes`]): sends each record once per run, writes no file.
    Inline,
}

/// The folder a caller's [`Delivery`] picks: both strategies behind the one `D: Folder`
/// seam, so the choice is one word at each caller.
pub(crate) enum Chosen<'r, 'a> {
    Files(RecordsDir<'r>),
    Inline(RunBytes<'a>),
}

impl<'r, 'a> Chosen<'r, 'a> {
    /// `delivery`'s folder: `files` (the records folder, opened by the caller either way, as
    /// the launcher's `BLAZE_LAUNCH_STORE` holds the program's native library), or the inline
    /// folder in `alloc`.
    pub(crate) fn of(delivery: Delivery, files: RecordsDir<'r>, alloc: Alloc<'a>) -> Chosen<'r, 'a> {
        match delivery {
            Delivery::Files => Chosen::Files(files),
            Delivery::Inline => Chosen::Inline(RunBytes::new(alloc)),
        }
    }

    /// A patch is a new wire answer. Discard untaken speculation before consulting
    /// the child's record history, just as a demand publication does.
    pub(crate) fn begin_patch(&mut self) -> Result<&mut RunBytes<'a>, &'static str> {
        match self {
            Chosen::Files(_) => Err("live patching requires inline record delivery"),
            Chosen::Inline(inline) => {
                inline.begin();
                Ok(inline)
            }
        }
    }
}

impl Folder for Chosen<'_, '_> {
    fn canonical_record(&mut self, record: &[u8]) -> Result<RecordId, ParentError> {
        match self {
            Chosen::Files(files) => files.canonical_record(record),
            Chosen::Inline(inline) => inline.canonical_record(record),
        }
    }

    fn admit_datum<F: Front>(&mut self, datum: Datum, front: &F, store: &dyn CodeStore, vtables: &mut VtableCache<'_>) -> Result<bool, ParentError> {
        match self {
            Chosen::Files(files) => files.admit_datum(datum, front, store, vtables),
            Chosen::Inline(inline) => inline.admit_datum(datum, front, store, vtables),
        }
    }

    fn probe_code<'s, F: Front>(&mut self, row: Row, front: &F, store: &'s dyn CodeStore) -> Result<Option<Baseline<'s>>, ParentError> {
        match self {
            Chosen::Files(files) => files.probe_code(row, front, store),
            Chosen::Inline(inline) => inline.probe_code(row, front, store),
        }
    }

    fn begin(&mut self) {
        match self {
            Chosen::Files(files) => files.begin(),
            Chosen::Inline(inline) => inline.begin(),
        }
    }

    fn file(&mut self, record: &[u8]) -> Result<RecordId, ParentError> {
        match self {
            Chosen::Files(files) => files.file(record),
            Chosen::Inline(inline) => inline.file(record),
        }
    }

    fn file_keyed(&mut self, key: Option<CodeKey>, record: &[u8]) -> Result<RecordId, ParentError> {
        match self {
            Chosen::Files(files) => files.file_keyed(key, record),
            Chosen::Inline(inline) => inline.file_keyed(key, record),
        }
    }

    fn seed_key_record(&mut self, key: CodeKey, record: RecordId) {
        match self {
            Chosen::Files(files) => files.seed_key_record(key, record),
            Chosen::Inline(inline) => inline.seed_key_record(key, record),
        }
    }

    fn note_preloaded(&mut self, record: RecordId, code: Option<CodeKey>) {
        match self {
            Chosen::Files(files) => files.note_preloaded(record, code),
            Chosen::Inline(inline) => inline.note_preloaded(record, code),
        }
    }

    fn kept(&mut self, record: RecordId, kept: Kept, store: &mut dyn CodeStore) -> Result<(), ParentError> {
        match self {
            Chosen::Files(files) => files.kept(record, kept, store),
            Chosen::Inline(inline) => inline.kept(record, kept, store),
        }
    }

    fn ahead<F: Front>(&mut self, symbol: Symbol, record: &RecordId, code: Option<CodeKey>, front: &F, store: &dyn CodeStore) -> Result<bool, ParentError> {
        match self {
            Chosen::Files(files) => files.ahead(symbol, record, code, front, store),
            Chosen::Inline(inline) => inline.ahead(symbol, record, code, front, store),
        }
    }

    fn take(&mut self) -> Sent<'_> {
        match self {
            Chosen::Files(files) => files.take(),
            Chosen::Inline(inline) => inline.take(),
        }
    }

    fn read<F: Front>(&self, record: &RecordId, front: &F, store: &dyn CodeStore, into: &mut bstd::mem::Bytes<'_>) -> Result<(), ParentError> {
        match self {
            Chosen::Files(files) => files.read(record, front, store, into),
            Chosen::Inline(inline) => inline.read(record, front, store, into),
        }
    }
}

/// THE INLINE FOLDER (the module's doc), in the command's allocator: nothing it holds outlives
/// the run.
pub(crate) struct RunBytes<'a> {
    sent: Guarded<'a, Set<[u8; 32], BuildKeyHasher>>,
    /// Queued since the last [`Folder::begin`]: each id and the end of its bytes in `bytes`.
    queued: Scratch<'a, ([u8; 32], usize)>,
    bytes: Scratch<'a, u8>,
    /// How many of `queued` the one writer took: the rest are dropped as not sent at `begin`.
    taken: usize,
    codes: Guarded<'a, Map<[u8; 32], CodeKey, BuildKeyHasher>>,
    /// Pure content-addressed memo `CodeKey -> RecordId` (BLAKE3 of the entry's record payload),
    /// seeded from start-list rows, boot images, and prior `file_keyed` calls so CAS hits skip
    /// redundant full-record BLAKE3 hashing.
    by_key: Guarded<'a, Map<[u8; 32], RecordId, BuildKeyHasher>>,
}

impl<'a> RunBytes<'a> {
    pub(crate) fn new(alloc: Alloc<'a>) -> RunBytes<'a> {
        RunBytes {
            sent: guard(Set::with_hasher(BuildKeyHasher::default()), alloc),
            queued: with alloc = alloc { Scratch::new() },
            bytes: with alloc = alloc { Scratch::new() },
            taken: 0,
            codes: guard(Map::with_hasher(BuildKeyHasher::default()), alloc),
            by_key: guard(Map::with_hasher(BuildKeyHasher::default()), alloc),
        }
    }

    pub(crate) fn was_sent(&self, record: RecordId) -> bool {
        self.sent.0.contains(&record.0)
    }

    /// Bytes precede the patch request on the wire and survive a slot refusal.
    pub(crate) fn note_patch_record(&mut self, record: RecordId) {
        with alloc = self.sent.1 {
            self.sent.0.insert(record.0);
        }
    }

    fn keep_code(&mut self, record: RecordId, key: CodeKey) {
        let alloc = self.codes.1;
        with alloc = alloc {
            self.codes.0.insert(record.0, key);
        }
    }

    /// `bytes` queued as record `id`'s, once a run; a record no part can carry is refused by
    /// name before anything is queued (rule 3).
    fn queue(&mut self, id: [u8; 32], bytes: &[u8]) -> Result<(), ParentError> {
        if self.sent.0.contains(&id) {
            return Ok(());
        }
        let refused = |why| ParentError::Sent { record: id, why };
        if bytes.is_empty() {
            return Err(refused(SentWhy::Empty));
        }
        if bstd::int::Cast::<usize, u64>::widen(bytes.len()) > BYTES_RECORD_MOST {
            return Err(refused(SentWhy::TooLong { len: bytes.len() }));
        }
        let alloc = self.sent.1;
        with alloc = alloc {
            self.bytes.try_reserve(bytes.len()).map_err(|_| refused(SentWhy::NoRoom { len: bytes.len() }))?;
            self.queued.try_reserve(1).map_err(|_| refused(SentWhy::NoRoom { len: bytes.len() }))?;
            self.bytes.extend_from_slice(bytes);
            self.queued.push((id, self.bytes.len()));
            self.sent.0.insert(id);
        }
        Ok(())
    }
}

impl Folder for RunBytes<'_> {
    fn canonical_record(&mut self, record: &[u8]) -> Result<RecordId, ParentError> {
        Ok(RecordId(blaze_blake3::hash(record)))
    }

    fn begin(&mut self) {
        for (id, _) in &self.queued[self.taken..] {
            self.sent.0.remove(id);
        }
        self.queued.clear();
        self.bytes.clear();
        self.taken = 0;
    }

    fn file(&mut self, record: &[u8]) -> Result<RecordId, ParentError> {
        let id = blaze_blake3::hash(record);
        self.queue(id, record)?;
        Ok(RecordId(id))
    }

    fn file_keyed(&mut self, key: Option<CodeKey>, record: &[u8]) -> Result<RecordId, ParentError> {
        if let Some(&cached) = key.and_then(|key| self.by_key.0.get(&key.0.0)) {
            self.queue(cached.0, record)?;
            return Ok(cached);
        }
        let id = RecordId(blaze_blake3::hash(record));
        if let Some(key) = key {
            self.seed_key_record(key, id);
        }
        self.queue(id.0, record)?;
        Ok(id)
    }

    fn seed_key_record(&mut self, key: CodeKey, record: RecordId) {
        let alloc = self.by_key.1;
        with alloc = alloc {
            self.by_key.0.insert(key.0.0, record);
        }
    }

    fn note_preloaded(&mut self, record: RecordId, code: Option<CodeKey>) {
        if let Some(key) = code {
            self.keep_code(record, key);
            self.seed_key_record(key, record);
        }
    }

    fn kept(&mut self, record: RecordId, kept: Kept, store: &mut dyn CodeStore) -> Result<(), ParentError> {
        let (domain, under) = match kept {
            Kept::Code(key) => {
                self.keep_code(record, key);
                return Ok(());
            }
            Kept::Static { under } => (RECORD_OF, under),
            Kept::Vtable { under } => (VTABLE_OF, under),
            Kept::Unkept => return Ok(()),
        };
        let refused = |why| ParentError::Sent { record: record.0, why: SentWhy::Store(why) };
        let key = pointer(domain, &record.0);
        // Any entry carrying the bytes will do (the id names them), so one pointed already is
        // kept; one whose target the store let go reads as none and is pointed anew. The class
        // is the program's: the pointer is kept by the root of the run that read it (a
        // toolchain entry's pointer is pointed again by a later program's first send).
        if store.pointed(key).map_err(refused)?.is_none() {
            store.point(CodeClass::Program, key, under).map_err(refused)?;
        }
        Ok(())
    }

    fn ahead<F: Front>(&mut self, symbol: Symbol, record: &RecordId, code: Option<CodeKey>, front: &F, store: &dyn CodeStore) -> Result<bool, ParentError> {
        if let Some(key) = code {
            let Some(baseline) = self.probe_code(Row { symbol, record: *record, key }, front, store)? else {
                return Ok(false);
            };
            if let Baseline::Inline { key, bytes } = baseline {
                self.note_preloaded(*record, Some(key));
                self.queue(record.0, bytes)?;
            }
            return Ok(true);
        }
        let mut vtables = VtableCache::new(self.sent.1);
        self.admit_datum(Datum { symbol, record: *record }, front, store, &mut vtables)
    }

    fn admit_datum<F: Front>(&mut self, datum: Datum, front: &F, store: &dyn CodeStore, vtables: &mut VtableCache<'_>) -> Result<bool, ParentError> {
        let miss = admit_record(datum.symbol, datum.record, None, front, store, vtables, |bytes, kept| {
            if let Kept::Static { under } = kept {
                self.seed_key_record(under, datum.record);
            }
            self.queue(datum.record.0, bytes)
        })?;
        Ok(miss.is_none())
    }

    fn probe_code<'s, F: Front>(&mut self, row: Row, front: &F, store: &'s dyn CodeStore) -> Result<Option<Baseline<'s>>, ParentError> {
        let mut baseline = None;
        let miss = admit_code(row, front, store, |bytes, key, _| {
            baseline = Some(Baseline::Inline { key, bytes });
            Ok(())
        })?;
        debug_assert_eq!(miss.is_some(), baseline.is_none());
        Ok(baseline)
    }

    fn take(&mut self) -> Sent<'_> {
        self.taken = self.queued.len();
        Sent { records: self.queued.as_slice(), bytes: self.bytes.as_slice() }
    }

    fn read<F: Front>(&self, record: &RecordId, front: &F, store: &dyn CodeStore, into: &mut bstd::mem::Bytes<'_>) -> Result<(), ParentError> {
        let refused = |why| ParentError::Sent { record: record.0, why };
        let Some(&key) = self.codes.0.get(&record.0) else { return Err(refused(SentWhy::NotKept)) };
        let Some((under, entry)) = entry_under(store, key).map_err(|why| refused(SentWhy::Store(why)))? else {
            return Err(refused(SentWhy::NotKept));
        };
        let unread = |why| refused(SentWhy::Entry(why));
        let bytes = DecodedEntry::read(front, store, under, entry).map_err(unread)?.record(front).map_err(unread)?;
        if blaze_blake3::hash(bytes) != record.0 {
            return Err(refused(SentWhy::Store(StoreError::Failed {
                key: under, what: "crash record digest disagrees with the published code",
            })));
        }
        into.try_extend(bytes).map_err(|_| refused(SentWhy::NoRoom { len: bytes.len() }))
    }
}
