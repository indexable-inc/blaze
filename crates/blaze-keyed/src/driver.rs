//! The driver of one request: a sans-IO state machine. Its host performs each [`Effect`] (asks
//! the store, answers facts now over a universe of mapped tables, runs a task, files a record)
//! and gives back the answer as an [`Input`], in any order.
//!
//! Records are read-addressed (docs/plan/design/read-addressed.md): a body or a surface is
//! filed at the address of its key and the answers its work saw, so a record is found by what
//! it read, nothing is refiled under a moved key, and an undone edit finds its old record at its
//! old address. One request, in one [`Snapshot`]:
//!
//! - The certificate, an outside record ([`crate::outside`]): a value at the address of the
//!   request's outside answers is [`Certified`], and nothing below is checked.
//! - Else per unit in dependency order: key it from text (a task); look up its [`Mark`] under its
//!   text key and its view (its direct dependencies' universe digests). A hit settles the unit:
//!   one lookup, and nothing it names is read.
//! - On a miss, with the manifest the last certificate named (`L`): read its root; answer its
//!   dictionary's rows owned by other units now, which gives the changed facts; keep the surface
//!   when its key is `L`'s and its shape read none of them, else find it by address; answer the
//!   unit's own rows when the surface's result moved; walk the postings of every changed fact to
//!   the entries that read it. Those items, and items whose key moved, are examined: each tries
//!   its last shape, then its key's shape trie, answering a shape now and reading the address it
//!   makes; only a miss of every candidate runs the work. Everything else stands as `L` has it.
//! - Facts a body makes (a const's value, a hidden type, what escapes a body, its effects) are
//!   asked of their maker's table, which starts as `L`'s: a reader's shape is answered only once
//!   the maker of each made fact in it settled (a maker `L` names, examined; for a fact no row
//!   names, every other examined item), so an address asked, and a hit redone under audit, see
//!   one made table; at the end every examined reader is checked against the made table, and one
//!   that read another digest is redone (an edge found only on a redo, or a run with no shape
//!   known before it); an item settled more than [`SETTLES_MOST`] times is
//!   [`Failure::MadeCycle`]. A run is the last resort, and one rule orders it: a run (an item
//!   with no shape to try, or whose candidate shapes all missed; a surface, a body or a
//!   demanded maker) starts only when the request is quiet, nothing out but held runs
//!   (`Driver::quiet`); the held runs then start together as a wave, each reading the made
//!   facts as they stood when the wave started. So a maker found by lookup, and a maker any
//!   unit's reader demanded, is settled before a run that could read it starts, and what a
//!   run reads, what it files and how often it runs do not depend on the order answers arrive
//!   in (the store's, or a resident memo's, which answers at once). A wave's records may
//!   demand makers and move made facts; the readers they make stale are redone in the next
//!   wave. Why this cannot deadlock is on `Driver::quiet`.
//! - A record makes only what it may: a body facts of a made kind its own unit owns, a surface
//!   no made fact; anything else is [`Failure::NotMade`], never dropped.
//! - A unit whose bodies the request does not ask ([`Bodies::NotAsked`]: std, a registry
//!   dependency under `check`) is keyed and its surface settled, and none of its bodies is
//!   examined unless demanded: a fact one of them makes, asked by a reader (a dictionary row
//!   answered, a shape probed, a record settled), names its subject, so the id of the subject's
//!   [`record::FactKind::Maker`] row ([`record::maker_row_of`]) is formed from it; that row of
//!   the unit's surface (read once a request, one binary search) gives the body's text id, the
//!   unit's keyed items (sorted by text id) its body key, and the maker is found by its key's
//!   shape trie, or run, as a slot of its unit past the unit's files. A subject with no row has
//!   no body: `absent`, as a fresh build answers it. The reader waits ([`SlotState::Demanding`]) until the maker settles, then is
//!   answered from the request's demanded table; a record that read another answer is redone.
//!   Demanded makers demand further makers; a wait that comes back to its waiter is
//!   [`Failure::MadeCycle`]. Nothing of a demanded maker is in its unit's manifest or mark: the
//!   unit was filed before any reader of it was keyed. The reader's own record holds the made
//!   fact in its shape, and its unit's dictionary lists it as another unit's row. A unit not
//!   asked has a universe digest of its text, not of a made table (it files none), so a reader
//!   that read a demanded fact is not settled by its mark past an edit of the maker.
//! - Silent items. The key task keys items from text (blaze-unitkey), the surface names the
//!   items the def map reaches (a maker row per body-bearing definition). A keyed item the
//!   surface does not name is text the def map does not reach: an item only an unused
//!   `macro_rules!` arm holds, say. It gets no body task, and that silence is no error: an own
//!   item of an asked unit is examined once its unit's maker rows are known (from the
//!   surface record as it settles, or read once a request when the surface was kept;
//!   [`SlotState::Naming`] meanwhile), and one
//!   whose text id no row names settles with no task,
//!   no record and no read, filed with the [`record::SILENT`] address (cost: one binary search
//!   per item that would run, and per unit whose surface was kept and an item would run, one read of
//!   that surface a request). Nothing here compares a
//!   module path (blaze-unitkey's `{k}`-suffixed paths of a module included twice are its own
//!   business): items are joined by text id alone. When the surface result moves, the
//!   old entries tell us which items became named or silent despite unchanged body keys.
//! - A unit files only what moved: the records its runs made (at their addresses), the shape
//!   nodes their walks ended at, the chunks of the files whose entries moved, the manifest root,
//!   and its mark; a unit whose manifest stands files its mark alone. The certificate is filed
//!   after every mark, at the address of what the request read.
//!
//! Floors (rule 67; read-addressed.md, "Floors"), per path, `r` the rows of a unit's dictionary,
//! `c` the changed facts, `p` their postings, `e` the items examined:
//! - **Mark lookup**: one hash of the view and one read: the floor of settling a unit.
//! - **Dictionary merge**: one answer per dependency-owned row of `L` (`r` lookups in mapped
//!   tables), one per own row when the surface's result moved. The floor of finding what changed
//!   is `c`; this is `r` (the rows are not indexed by the dependency fact that moved), the one
//!   path above the floor, bounded by the unit's own reads.
//! - **Posting walk**: one read per chunk holding a reader of a changed fact, one binary search
//!   per changed fact in it, then the `p` readers: the floor.
//! - **Address lookup**: per examined item, one answer per fact of a candidate shape and one read
//!   of the address: the floor of proving a record by what it read. A walk is bounded by
//!   [`WALK_MOST`] nodes; past it the work runs ([`Checks::walks_capped`]).
//! - **Filing**: the moved chunks and the root, rebuilt in one pass over their entries, and one
//!   mark: `O(e + moved files' entries + r)`.
//! - **What a record makes**: one route per fact it holds, checked as it settles: at the floor.
//! - **Demanded makers**: a demanded made fact costs its maker's body once (the floor: the
//!   value is asked and no table holds it), then one record found per request that asks it
//!   again: one trie walk per demanded maker per request that re-examines a reader of it or
//!   answers a dictionary row of it, cached per request (each maker is demanded once a
//!   request, however many read it). A unit settled by its mark asks nothing. Past the floor:
//!   one binary search per read routed to a made table, only in a request with a unit not
//!   asked; per unit demanded of, one read of its surface record a request (its maker rows) and
//!   on disk one maker row per body-bearing item of every surface; per demanded maker, one
//!   binary search in those rows and one in the unit's keyed items; a reader run before its
//!   maker settled (no shape of it known) runs again with the answer, once; per task, the
//!   unit's made table merged once with the demanded facts each time those grow.
//! - **Waves**: per event, three emptiness checks (`O(1)`); per wave, a sort of its runs and
//!   one copy of each of its units' made answer. The time floor of a run is to start once
//!   every answer it reads is final; a wave starts when every answer it could read is final,
//!   which on a warm request with a few cold items is after the request's other lookups (reads
//!   of the store, overlapped): the cost is their latency, never a run. On a fully cold unit
//!   every item's lookup misses at its first read, so its items start as one wave, at the
//!   floor. Above the floor: runs of two waves never overlap, so a wave's tail (its longest
//!   run, with the pool's other workers idle) is paid once per wave, and a unit that becomes
//!   ready while a wave runs waits for it to end. A cold build of `n` dependency levels pays up
//!   to two tails per level (its surfaces, then its bodies) plus one per round of demands and
//!   redos: not measured, said plainly; incremental requests, which run few items, pay it
//!   rarely.
//!
//! Programs (`program.rs`, [`crate::program`]): a request given programs, once every unit is
//! complete, finds or makes each program's plans (read-addressed, keyed by the front end's plan
//! name), their code (keyed by the template identity the walker gives), and gives one link
//! step per program the rows that moved and the span tables that moved (found by the files
//! they read, which the driver answers from its key rows). What a program reaches is decided
//! by its walker, blaze-program's walk; `check` gives none.
//!
//! A failed task fails what depends on it and nothing else: a unit's dependents are never
//! keyed, a program fails alone, and the request ends with every failure.

#![blaze::sans_io]

use alloc::vec::Vec;
mod program;

use core::alloc::Allocator;
use core::marker::PhantomData;
use alloc::{alloc::Global, collections::VecDeque};

use blaze_format::Aligned;
use blaze_ids::ContentId;

use crate::{
    Plant,
    exec::{Executor, LOCAL_TASKS},
    front::{FileItems, table_route},
    kind::{
        Body, Certificate, CodeRecord, Key, Kind, Layout, Mark, MarkInputs, Namespace, PlanRecord, ProgramManifest, Shape, SpanTable, Steps,
        Surface, Tag, UnitChunk, UnitManifest,
    },
    memo::{Arena, Memo},
    outside::{self, Filer, Found, Lookup, OutsideError, Want},
    planted,
    pool::Ticket,
    program::{NoWalk, PlanAt, ProgramPlan, RowChange, SpanRecordAt, Walker},
    proof::{self, AnyHolds, Certified, Checks, Holds, Snapshot},
    record::{self, ChunkParts, ChunkRoot, Entry, Fact, FileChunk, ManifestParts, ManifestRoot, Owner, RecordError, Route, StableId, Traced},
    store::Put,
};

/// The most shape nodes one item's lookup walks before it runs the work instead.
pub const WALK_MOST: u32 = 64;

/// The most times one item is settled in a request: past it its made facts and their readers
/// do not agree, [`Failure::MadeCycle`].
pub const SETTLES_MOST: u32 = 3;

/// The most body records one plan task is given: its own and each another body it read and
/// asked for ([`TaskFailed::NoBody`]), one run of the plan each. Past it the plan fails by the
/// body it asked last.
pub const BODIES_MOST: u32 = 16;

/// A body record a plan task is given: the item by its fact subject (what
/// [`record::mir_id`] takes) and where its record is filed. The host reads it there and hands it
/// to the front end as a [`crate::front::GivenBody`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct BodyAt {
    pub item: StableId,
    pub address: Key<Body>,
}

/// The item a unit's surface is in [`Driver::proofs`].
pub const SURFACE_ITEM: StableId = StableId(ContentId([0; 32]));

/// The unit of an effect about the request itself (its certificate).
pub const NO_UNIT: u32 = u32::MAX;

/// The slot of a unit's surface; its bodies are `1..`.
const SURFACE: u32 = 0;

const ZERO: ContentId = ContentId([0; 32]);

/// A unit's answer table is to be merged again ([`Driver::sync_answer`]).
const STALE: u64 = u64::MAX;

/// One unit of the request: its dependencies, by index below its own, the manifest root the
/// last certified build filed for it (the certificate's list), its owner and its namespace.
#[derive(Clone, Copy, Debug)]
pub struct UnitPlan<'p> {
    pub deps: &'p [u32],
    pub last: Option<Key<UnitManifest>>,
    /// The namespace the unit's records are filed in: [`crate::kind::namespace_of`] of its
    /// package, computed once per package by the host.
    pub namespace: Namespace,
    /// The first eight bytes of the unit's crate key: what the ids of the facts it owns begin
    /// with ([`record::Owner`]).
    pub owner: Owner,
    /// Whether the request checks the unit's bodies ([`Bodies`]): `check` asks the bodies of
    /// the workspace's units, never of std's or a registry dependency's.
    pub bodies: Bodies,
}

/// Whether a request checks a unit's bodies.
///
/// A unit whose bodies are [`Bodies::NotAsked`] is keyed, and its surface found or made, and
/// nothing else is filed: no body entry, no chunk, an empty made table. Its manifest is filed
/// under [`manifest_of`] of its text key, so the same text asked with bodies and without is two
/// manifests and two marks (rule keys-cover-every-input). Its body items are kept by text id:
/// a reader of a fact one of them makes demands that maker, named by the unit's surface's
/// [`record::FactKind::Maker`] row, which is found or run for the request alone (the driver's
/// module doc).
///
/// Floor: a unit not asked costs its keying and its surface, the floor of what its dependents
/// read of it, and each maker demanded of it its body once. Costs past it: the key task still
/// keys every body (the front's `key` has no way to be told not to), kept here as one sorted
/// list.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Bodies {
    Asked,
    NotAsked,
}

/// The key the request's certificate is filed under: the plan's base when every unit's bodies
/// are asked, else the base and which units' are not. The certificate names manifests, which
/// differ by [`Bodies`], so its key covers them too (rule keys-cover-every-input) whatever base
/// the command gave. Floor: one hash over the units when one is not asked, none else.
pub fn certificate_of(plan: &Plan<'_>) -> Key<Certificate> {
    if plan.units.iter().all(|unit| unit.bodies == Bodies::Asked) {
        return plan.certificate;
    }
    let mut hasher = blaze_ids::Hasher::new("blaze-keyed certificate, bodies not asked");
    hasher.id(&plan.certificate.id());
    for (index, unit) in plan.units.iter().enumerate() {
        if unit.bodies == Bodies::NotAsked {
            // The wire key uses the low four bytes. Driver::build rejects larger plans.
            let [a, b, c, d, ..] = index.to_le_bytes();
            hasher.update(&[a, b, c, d]);
        }
    }
    Key::from_id(hasher.finish())
}

/// The manifest key a unit of text key `text` is filed under when its bodies are `bodies`:
/// `text` itself when asked, else a key of its own, so a manifest without bodies is never found
/// where one with them is wanted, or the other way.
pub fn manifest_of(text: Key<UnitManifest>, bodies: Bodies) -> Key<UnitManifest> {
    match bodies {
        Bodies::Asked => text,
        Bodies::NotAsked => Key::from_id(ContentId::of("blaze-keyed unit manifest, bodies not asked", &text.id().0)),
    }
}

#[derive(Clone, Copy, Debug)]
pub struct Plan<'p> {
    /// The request's base: the key its certificate's shapes are filed under.
    pub certificate: Key<Certificate>,
    /// The namespace the certificate is filed in.
    pub namespace: Namespace,
    pub units: &'p [UnitPlan<'p>],
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum PlanError {
    DepOrder { unit: u32, dep: u32 },
    /// Unit `unit`'s owner is reserved ([`Owner::ASKER`], [`Owner::OUTSIDE`]) or another unit's.
    Owner { unit: u32 },
    /// The certificate lookup handed in is not a finished lookup of this request's certificate
    /// key ([`certificate_with`] of the plan and programs): `what` says which.
    CertificateLookup { what: &'static str },
}

/// A request's certificate lookup made before its driver (the command looks it up before it
/// gathers anything): a finished [`Lookup`] under the key it was made for, which
/// [`Driver::build`] checks once against the request's own key, so a lookup of another
/// request's certificate cannot stand in. Its hit keeps the value bytes, so nothing is read
/// twice.
pub type CertificateLookup<'s> = Lookup<'s, Certificate>;

/// A task the host runs on the pool.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Task {
    /// Key unit `unit`: its text key, its surface's and its bodies' keys, from text.
    Key { unit: u32 },
    Surface { unit: u32, key: Key<Surface> },
    /// One body's record, running `steps`, under `key` (`steps.key(..)` of its keyed key): the
    /// body of a unit asked is [`Steps::Checked`], one demanded of a unit not asked
    /// [`Steps::Mir`].
    Body { unit: u32, item: StableId, key: Key<Body>, steps: Steps },
    /// The plan named `key` for program `program`, its task given the front end's ask the
    /// effect's `bytes` hold: [`crate::front::Front::plan`], given the body records the effect's
    /// `bodies` name (its own item's, and each another body it read asked for, see
    /// [`TaskFailed::NoBody`]).
    Plan { program: u32, key: Key<PlanRecord> },
    /// The code for `key`, from the plan record the effect's `bytes` hold and the callees' plans
    /// its `plans` name: [`crate::front::Front::code`].
    Code { program: u32, key: Key<CodeRecord> },
    /// The span tables of `owner` (an item of unit `unit`) for program `program`:
    /// [`crate::front::Front::spans`], over the effect's universe asked as `unit`.
    Spans { program: u32, unit: u32, owner: StableId },
}

/// What a task gives back; bytes borrowed from the worker's frame, 16-aligned.
#[derive(Clone, Copy, Debug)]
pub enum Done<'a> {
    /// [`crate::front::Keyed`]'s fields.
    Keyed {
        manifest: Key<UnitManifest>,
        surface: Key<Surface>,
        files: &'a [FileItems],
        items: &'a [(StableId, Key<Body>)],
        names: &'a [ContentId],
    },
    Wrote {
        record: &'a [u8],
    },
    /// [`crate::front::SpanTables`]'s fields: the owner's read list and its tables by anchor.
    Spans {
        reads: &'a [Fact],
        tables: &'a [(ContentId, &'a [u8])],
    },
}

/// A task that did not finish.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum TaskFailed {
    /// The task panicked: only it fails (rule 20).
    Panicked { what: &'static str },
    /// The task refused its input, naming what.
    Refused { what: &'static str },
    /// The task asked a fact no rule gives an id or a value to: the rule that refused it
    /// (`what`), the front end's query kind of the fact (`kind`) and the subject asked (an item,
    /// module or crate key), so the refusal names the item it is about.
    RefusedFact { what: &'static str, kind: u16, subject: ContentId },
    /// A key task found two items under one key (rule 21): both places, so the refusal names
    /// each.
    TwoItems { first: ItemPlace, second: ItemPlace },
    /// A plan task read the MIR of a body it was not given (`hir_ty::body_store::Unserved`
    /// of kind `NO_RECORD`), by the body's fact subject. Not a failure of the program: the
    /// driver finds that body's record as any plan's read of it is answered (a unit asked: its
    /// checked body; a unit not asked: the body demanded, [`Steps::Mir`]) and runs the plan
    /// again given it too. A plan that names a body it was given, or one with no record, or more
    /// than [`BODIES_MOST`] bodies, fails by it.
    NoBody { item: StableId },
}

/// Where an item is: its file (the unit's file index) and its row in that file's image.
/// Item-relative (rule 71): `file:line:col` exists only when printed.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ItemPlace {
    pub file: u32,
    pub row: u32,
}

impl TaskFailed {
    /// The rule that failed the task, whichever variant.
    pub fn what(&self) -> &'static str {
        match *self {
            TaskFailed::Panicked { what } | TaskFailed::Refused { what } | TaskFailed::RefusedFact { what, .. } => what,
            TaskFailed::TwoItems { .. } => "two items under one key (rule 21)",
            TaskFailed::NoBody { .. } => "a plan read the MIR of a body it was not given",
        }
    }
}

/// A store failure, by name.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct StoreFault {
    pub what: &'static str,
}

/// One unit's tables as an effect names them: its surface record's address and its manifest
/// root's address (`None` for the asking unit's own and for a unit whose bodies are not asked,
/// whose made facts come with the effect, and for its surface until it is settled). The host
/// reads each in place.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct TableRef {
    pub unit: u32,
    pub owner: Owner,
    pub surface: Option<Key<Surface>>,
    pub manifest: Option<Key<UnitManifest>>,
}

/// The answer to an effect. Record bytes are 16-aligned.
#[derive(Clone, Copy, Debug)]
pub enum Input<'a> {
    /// To [`Effect::Get`].
    Got { ticket: Ticket, record: Option<&'a [u8]> },
    /// To [`Effect::Answer`] and [`Effect::Outside`]: the answer now of each ask, in order.
    Answers { ticket: Ticket, now: &'a [ContentId] },
    Ran { ticket: Ticket, outcome: Result<Done<'a>, TaskFailed> },
    Put { ticket: Ticket, put: Result<Put, StoreFault> },
    /// To [`Effect::Reads`]: the request's outside reads, as a shape (the asks' bytes), their
    /// answers when the request began, and their answers now.
    Reads { ticket: Ticket, shape: &'a [u8], then: &'a [ContentId], now: &'a [ContentId] },
    /// To [`Effect::Link`]: the linker's new state, or why the link step failed. The patch the
    /// step returned stays with the host until [`Effect::Image`].
    Linked { ticket: Ticket, outcome: Result<&'a [u8], TaskFailed> },
    /// To [`Effect::Image`]: the program's image is made and durable, or why not.
    Imaged { ticket: Ticket, outcome: Result<(), TaskFailed> },
    /// To [`Effect::Place`]: the program's path names the image, or why not.
    Placed { ticket: Ticket, outcome: Result<(), TaskFailed> },
}

impl Input<'_> {
    fn ticket(&self) -> Ticket {
        match *self {
            Input::Got { ticket, .. }
            | Input::Answers { ticket, .. }
            | Input::Ran { ticket, .. }
            | Input::Put { ticket, .. }
            | Input::Reads { ticket, .. }
            | Input::Linked { ticket, .. }
            | Input::Imaged { ticket, .. }
            | Input::Placed { ticket, .. } => ticket,
        }
    }
}

/// What the host is to do.
#[derive(Clone, Copy, Debug)]
pub enum Effect<'d> {
    /// Read the record of `tag` filed at `key`, for unit `unit` ([`NO_UNIT`] for the
    /// certificate): by pread for a flat one, mapped for a plain one.
    Get { ticket: Ticket, unit: u32, tag: Tag, key: ContentId, layout: Layout },
    /// Answer each ask of `shape`, a shape filed under the outside record `key` of kind `tag`,
    /// as it is now: [`Input::Answers`].
    Outside { ticket: Ticket, tag: Tag, key: ContentId, shape: &'d [u8] },
    /// Answer each fact id of `asks` now, as unit `unit` sees it: over `universe` (sorted by
    /// owner) and, for the unit's own made facts, `made` (sorted by id), by
    /// [`crate::front::Universe::answer`]: [`Input::Answers`].
    Answer { ticket: Ticket, unit: u32, asks: &'d [ContentId], universe: &'d [TableRef], made: &'d [Fact] },
    /// Run `task` over `universe` and `made` (as [`Effect::Answer`]'s): on the local pool, or,
    /// when `remote`, through the executor's [`RemoteService`](crate::exec::RemoteService).
    /// `bytes`: a plan task's ask, a code task's plan record; empty for the others. `plans`: the
    /// plan records a code task reads (its callees', sorted by instance), which the host reads
    /// at their addresses; empty for the others.
    Run {
        ticket: Ticket,
        task: Task,
        remote: bool,
        universe: &'d [TableRef],
        made: &'d [Fact],
        bytes: &'d [u8],
        plans: &'d [PlanAt],
        /// A plan or code task's body records, sorted by item, each once (a code task's are its
        /// plan's); empty for every other task.
        bodies: &'d [BodyAt],
    },
    /// File `bytes` at `tag`, `key` in `namespace` ([`crate::store::Store::put`]).
    Put { ticket: Ticket, tag: Tag, key: ContentId, namespace: Namespace, bytes: &'d [u8] },
    /// Give the request's outside reads: [`Input::Reads`].
    Reads { ticket: Ticket },
    /// Program `program`'s one link step ([`crate::front::Front::link`]): `changes` are the rows
    /// that came, went or moved, in instance order (the host reads each `now` code record from
    /// the store, filed before this effect is asked), `plans` the plan records of the rows that
    /// came or moved and of their callees (sorted by instance, read at their addresses),
    /// `spans` the span tables that came or moved against the kept manifest (sorted by anchor,
    /// read at their addresses, each record's payload handed on), `payload` the kept linker
    /// state: [`Input::Linked`]. `changes` may be empty when `spans` is not.
    Link { ticket: Ticket, program: u32, changes: &'d [RowChange], plans: &'d [PlanAt], spans: &'d [SpanRecordAt], payload: &'d [u8] },
    /// Make program `program`'s image named `to` (the key of the kept manifest about to be put:
    /// O(1) to name, never a hash of the image) in the store's program files: a clone of the
    /// image named `from` (`None`: an empty file), with the patch its link step in this request
    /// returned applied when `patched` (none: the same linker state under a manifest filed
    /// again). Durable before the answer; an image under `to` already is these bytes by its
    /// name and is left. Asked before the kept manifest is put (crate::driver::program,
    /// "Durability"): [`Input::Imaged`].
    Image { ticket: Ticket, program: u32, from: Option<Key<ProgramManifest>>, to: Key<ProgramManifest>, patched: bool },
    /// Make program `program`'s path name the image `image`, the kept manifest the answer
    /// certifies: one look at the path, and an atomic rename only when it names another (a
    /// request killed before it placed, a deleted file, a user's overwrite). The last effect of
    /// every answer, a certified one included: [`Input::Placed`].
    Place { ticket: Ticket, program: u32, image: Key<ProgramManifest> },
}

#[derive(Clone, Copy, Debug)]
pub enum Step<'d> {
    Do(Effect<'d>),
    /// Nothing to do until an answer comes: what is waited for.
    Wait(&'static str),
    Exit(&'d Outcome),
}

/// What a request did. Equal under every memo but [`crate::memo::Audit`] (the refinement
/// oracle compares it).
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct Ran {
    pub keyed: u32,
    pub surfaces: u32,
    pub bodies: u32,
    /// Records found at their address (none ran).
    pub found: u32,
    /// Units settled by their mark.
    pub marked: u32,
    /// Units whose manifest stood: only a mark filed.
    pub stood: u32,
    /// Manifest roots filed.
    pub manifests: u32,
    /// Chunks filed (a file's entries moved).
    pub chunks: u32,
    /// Shape nodes read past a key's root: lookups a value-dependent shape sent down the trie.
    pub walked: u32,
    /// Items settled again because a fact their unit's bodies make moved after they read it.
    pub redone: u32,
    /// Plan tasks run, code tasks run, link steps given.
    pub plans: u32,
    pub codes: u32,
    pub links: u32,
    /// Plans found at their address (none ran).
    pub plans_found: u32,
    /// Span tasks run (one per owner), and span tables found at their address.
    pub spans: u32,
    pub spans_found: u32,
    pub checks: Checks,
}

/// Asks, which differ by memo.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct Asks {
    pub gets: u32,
    pub memo_hits: u32,
}

/// The first thing that differs between a record found and the one its work made again.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum First {
    /// A fact of the shape (asked by one and not the other, or seen with another digest).
    Read(ContentId),
    /// A fact the work makes.
    Made(ContentId),
    /// The payload, or a record that is not traced (a mark, the certificate's value).
    Payload,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Failure {
    Task { tag: Tag, unit: u32, failed: TaskFailed },
    /// Other bytes are filed at a key or address this request made: a key that misses an input.
    TwoValues { tag: Tag, key: ContentId },
    Store(StoreFault),
    /// A record that is not what its key says.
    Record { tag: Tag, key: ContentId, why: RecordError },
    /// The certificate's lookup or filing.
    Outside(OutsideError),
    /// An outside read of the request moved while it ran (ask `at` of its shape): nothing is
    /// certified; the next request builds against what is there then.
    Raced { at: u32 },
    /// The facts unit `unit`'s bodies make and the bodies that read them did not agree after
    /// [`SETTLES_MOST`] settles of `items`: a cycle through made facts (a const reading a const
    /// that reads it), which the front end must refuse by name. For makers demanded of a unit
    /// not asked: `items` are the maker demanded and the demanded maker that waits on it,
    /// itself waiting (through others, or at once) on the first.
    MadeCycle { unit: u32, items: Vec<StableId, Global> },
    /// The record of item `item` of unit `unit` ([`SURFACE_ITEM`] for its surface) holds fact
    /// `id`, of kind byte `kind` (a [`record::FactKind`]'s, or none), which it may not make: a
    /// body a fact that is no made fact of its own unit, a surface a made fact. No table would
    /// answer it from this record, so it is refused, never dropped.
    NotMade { unit: u32, item: StableId, kind: u8, id: ContentId },
    /// Unit `unit`'s surface names text id `item` as the body that makes a demanded fact (its
    /// [`record::FactKind::Maker`] row), and the unit's key task gave no item of that text id:
    /// the surface and the key task disagree on the unit's bodies, so the maker cannot be run
    /// and the fact cannot be answered.
    MakerNotKeyed { unit: u32, item: StableId },
    /// Unit `unit`'s records saw two digests of fact `id`: one fact answered at two moments.
    TwoDigests { unit: u32, id: ContentId },
    /// Under [`crate::memo::Audit`]: the record of `tag` found at `address`, made again, is other
    /// bytes, first at `first`: a shape that leaves out a read, a key that leaves out an input,
    /// or a task that is not deterministic.
    Audit { tag: Tag, address: ContentId, first: First },
    /// The host broke the protocol: an answer to no effect, or of the wrong form.
    Misused(&'static str),
}

/// How the certificate was filed.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Filed {
    /// At the address of the request's answers.
    Certificate,
    /// Every one of the [`outside::MAX_SHAPES`] shape slots of the request's base holds another
    /// shape: nothing certifies this request, and the next one settles every unit through its
    /// mark (one lookup each) instead of one certificate lookup. Costs a rebuild of nothing.
    Full,
    /// Under [`crate::memo::Audit`], the certificate held and the request built again to the
    /// same value: nothing filed.
    Audited,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Outcome {
    /// The certificate held: nothing ran, and nothing below it was checked.
    Certified { checks: Checks },
    Built { ran: Ran, filed: Filed },
    Failed { ran: Ran, why: Failure },
    /// Nothing ready and nothing asked: a bug of the driver, said by name.
    Stalled { ran: Ran },
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Work {
    CertShape,
    CertAnswers,
    CertValue,
    Reads,
    FileRead,
    FilePut,
    Key(u32),
    GetMark(u32),
    GetLast(u32),
    GetChunk(u32, u32),
    /// The unit's dictionary rows being answered.
    Rows(u32),
    Probe(u32, u32),
    GetAddress(u32, u32),
    GetNode(u32, u32),
    Run(u32, u32),
    PutRecord(u32, u32),
    PutNode(u32, u32),
    PutChunk(u32, u32),
    PutManifest(u32),
    PutMark(u32),
    /// The planted check after a mark: a read of the unit's surface.
    UnderMark(u32),
    /// A read of the surface record of a unit not asked, for its maker rows: a maker was
    /// demanded of it ([`Driver::demand`]).
    GetMakers(u32),
    /// A step of a program's phase (`program.rs`).
    Program(program::Step),
}

impl Work {
    fn unit(self) -> Option<u32> {
        match self {
            Work::Key(u)
            | Work::GetMark(u)
            | Work::GetLast(u)
            | Work::GetChunk(u, _)
            | Work::Rows(u)
            | Work::Probe(u, _)
            | Work::GetAddress(u, _)
            | Work::GetNode(u, _)
            | Work::Run(u, _)
            | Work::PutRecord(u, _)
            | Work::PutNode(u, _)
            | Work::PutChunk(u, _)
            | Work::PutManifest(u)
            | Work::PutMark(u)
            | Work::UnderMark(u) => Some(u),
            Work::CertShape | Work::CertAnswers | Work::CertValue | Work::Reads | Work::FileRead | Work::FilePut
            | Work::GetMakers(_) | Work::Program(_) => None,
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
enum UnitState {
    Waiting,
    Keying,
    Marking,
    Last,
    /// The dependency rows of `L`'s dictionary being answered.
    DepRows,
    Surface,
    OwnRows,
    Chunks,
    Items,
    Writing,
    Complete,
    /// A task of the unit failed, or a unit it depends on did: nothing of it is filed, and
    /// nothing that depends on it is keyed. Past `Complete`: no state above it is reached.
    Failed,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum SlotState {
    /// Stands as the last manifest has it; not examined.
    Kept,
    Waiting,
    Asking,
    Getting,
    Walking,
    /// To run, held until the request is quiet and then started with every other held run, as
    /// one wave ([`Driver::start_wave`]).
    Held,
    Running,
    Putting,
    /// Waiting for a demanded maker ([`Driver::gate`]): its probe unasked, or its record held
    /// in `gated` until every fact of it a unit not asked makes is final.
    Demanding,
    /// Waiting for its unit's maker rows ([`Work::GetMakers`]), read once a request: whether its
    /// surface names it, or it is silent ([`record::SILENT`]).
    Naming,
    Settled,
    /// Its task failed (or a demanded maker it waited on did): its unit fails at quiesce, and
    /// every other item of the request goes on.
    Failed,
}

/// What waits for a demanded maker: a unit's dictionary rows, a slot's probe, a slot's record,
/// or instance `i` of program `p` (its plan's body: [`program`]).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Waiter {
    Rows(u32),
    Probe(u32, u32),
    Settle(u32, u32),
    Plan(u32, u32),
    /// A slot of an asked unit waiting for its unit's maker rows ([`SlotState::Naming`]).
    Naming(u32, u32),
}

impl Waiter {
    /// The unit whose progress the waiter is; [`NO_UNIT`] for a plan.
    fn unit(self) -> u32 {
        match self {
            Waiter::Rows(u) | Waiter::Probe(u, _) | Waiter::Settle(u, _) | Waiter::Naming(u, _) => u,
            Waiter::Plan(..) => NO_UNIT,
        }
    }

    /// The slot that waits: a plan is no slot, and no maker waits on one (no cycle runs
    /// through it); a slot waiting for maker rows waits on no maker.
    fn slot(self) -> Option<(u32, u32)> {
        match self {
            Waiter::Rows(_) | Waiter::Plan(..) | Waiter::Naming(..) => None,
            Waiter::Probe(u, s) | Waiter::Settle(u, s) => Some((u, s)),
        }
    }
}

/// The maker rows of a unit not asked ([`record::FactKind::Maker`]), as the request has them.
enum MakerRows<A: Allocator> {
    /// Not read: nothing was demanded of the unit yet.
    Unread,
    /// Its surface record asked ([`Work::GetMakers`]); the waiters in [`Driver::loading`].
    Asked,
    /// Sorted by id, each once: subject's maker row id to the body's text id (its digest).
    Read(Vec<Fact, A>),
}

/// A maker demanded in this request: item `item` of unit `unit`, whose bodies are not asked,
/// run (or found) as slot `slot` of that unit because a reader asked a fact it makes. Its slot
/// lies past the unit's files, so nothing of it is in the unit's manifest or mark.
struct Demand<A: Allocator> {
    unit: u32,
    item: StableId,
    slot: u32,
    waiters: Vec<Waiter, A>,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Probing {
    Old,
    Node,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Filing {
    Chunks,
    Root,
    Mark,
}

/// What the last manifest said of an item: where its record was and the shape it asked.
struct OldEntry<A: Allocator> {
    address: ContentId,
    shape: Vec<ContentId, A>,
}

struct Slot<'s, A: Allocator> {
    item: StableId,
    /// Its task's key: `steps.key(..)` of the key its unit's key task gave.
    key: ContentId,
    /// The steps its body task runs: [`Steps::Checked`] but for a body demanded of a unit not
    /// asked ([`Driver::demand`]).
    steps: Steps,
    file: u32,
    old: Option<OldEntry<A>>,
    state: SlotState,
    examined: bool,
    /// Started without waiting for its known makers: the unit stalled on them.
    released: bool,
    /// Waiting with its candidate shape in `probe`, unanswered: a fact of it is made by an item
    /// of the unit not settled yet ([`Driver::waits_on_maker`]); resumed at its probe.
    parked: bool,
    settles: u32,
    probing: Probing,
    probe: Vec<ContentId, A>,
    /// The address asked last.
    asked: ContentId,
    depth: u32,
    /// Where a run's shape is filed: the node the walk found empty.
    node: Option<Key<Shape>>,
    address: ContentId,
    result: ContentId,
    reads: Vec<Fact, A>,
    made: Vec<Fact, A>,
    bytes: Option<Aligned>,
    node_bytes: Option<Aligned>,
    /// Under audit: the bytes found, until the work made again is compared with them.
    audit: Option<Aligned>,
    holds: Option<AnyHolds<'s>>,
    /// [`SlotState::Demanding`] on its record: the record's address and bytes, settled once
    /// every demanded maker it read is final.
    gated: Option<(ContentId, Aligned)>,
    /// Times redone because a demanded fact it read was answered otherwise once its maker
    /// settled: past [`SETTLES_MOST`], [`Failure::MadeCycle`].
    redos: u32,
}

/// The last manifest's root, copied out once.
struct Last<A: Allocator> {
    address: Key<UnitManifest>,
    text: ContentId,
    surface_key: ContentId,
    surface: ContentId,
    surface_result: ContentId,
    files: Vec<FileChunk, A>,
    dictionary: Vec<Fact, A>,
    readers: Vec<u32, A>,
    reader_at: Vec<u32, A>,
    surface_shape: Vec<u32, A>,
    made: Vec<Fact, A>,
    makers: Vec<ContentId, A>,
}

fn posting_row<'a>(offsets: &[u32], postings: &'a [u32], row: usize) -> Option<&'a [u32]> {
    let [start, end, ..] = offsets.get(row..)? else { return None };
    postings.get(crate::index(*start)..crate::index(*end))
}

impl<A: Allocator> Last<A> {
    fn readers(&self, row: usize) -> Option<&[u32]> {
        posting_row(&self.reader_at, &self.readers, row)
    }

    fn row(&self, id: &ContentId) -> Option<usize> {
        self.dictionary.binary_search_by(|fact| fact.id.cmp(id)).ok()
    }
}

/// An old chunk, copied out once.
struct OldChunk<A: Allocator> {
    entries: Vec<Entry, A>,
    shapes: Vec<u32, A>,
    dictionary: Vec<ContentId, A>,
    postings: Vec<u32, A>,
    posting_at: Vec<u32, A>,
}

impl<A: Allocator + Copy> OldChunk<A> {
    fn entry(&self, item: &StableId) -> Option<usize> {
        self.entries.binary_search_by(|entry| entry.item.cmp(&item.0)).ok()
    }

    fn shape_of(&self, at: usize, alloc: A) -> Option<Vec<ContentId, A>> {
        let entry = self.entries.get(at)?;
        let end = entry.shape_at.checked_add(entry.shape_len)?;
        let ords = self.shapes.get(crate::index(entry.shape_at)..crate::index(end))?;
        let mut ids = Vec::with_capacity_in(ords.len(), alloc);
        for &ord in ords {
            ids.push(*self.dictionary.get(crate::index(ord))?);
        }
        Some(ids)
    }

    fn readers_of(&self, id: &ContentId) -> Option<&[u32]> {
        match self.dictionary.binary_search(id) {
            Ok(k) => posting_row(&self.posting_at, &self.postings, k),
            Err(_) => Some(&[]),
        }
    }
}

enum ChunkState<A: Allocator> {
    Unread,
    Wanted,
    Asked,
    Held(OldChunk<A>),
    Gone,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum RowAsk {
    Deps,
    Own,
}

struct Unit<'s, A: Allocator> {
    state: UnitState,
    waiting: u32,
    deps: Vec<u32, A>,
    owner: Owner,
    namespace: Namespace,
    bodies: Bodies,
    plan_last: Option<Key<UnitManifest>>,
    text: Key<UnitManifest>,
    surface_key: Key<Surface>,
    files: Vec<FileItems, A>,
    /// Its files as span tables read them ([`record::FactKind::SpanFile`]), sorted by id, each
    /// once: from its key task this request, whether or not its bodies are asked, so the
    /// driver answers them with no host and no record.
    span_files: Vec<Fact, A>,
    mark: Key<Mark>,
    audit_mark: Option<Aligned>,
    last: Option<Last<A>>,
    /// Per row of `last`'s dictionary: its digest now, and whether that moved.
    now: Vec<ContentId, A>,
    changed: Vec<bool, A>,
    row_ask: RowAsk,
    asked_rows: Vec<u32, A>,
    asked_ids: Vec<ContentId, A>,
    /// Per new file: the old file it continues.
    old_of: Vec<Option<u32>, A>,
    /// Per old file.
    chunks: Vec<ChunkState<A>, A>,
    /// Facts whose readers are to be walked once the chunks holding them are read.
    walks: Vec<ContentId, A>,
    slots: Vec<Slot<'s, A>, A>,
    /// Every body slot by stable id.
    index: Vec<(StableId, u32), A>,
    /// The unit's own made table now, sorted by id, and each row's maker.
    made: Vec<Fact, A>,
    makers: Vec<ContentId, A>,
    /// For a unit whose bodies are not asked: its body items, sorted by text id, so a demanded
    /// maker named by its surface's maker row finds its key. Empty for a unit asked.
    text_items: Vec<(StableId, Key<Body>), A>,
    /// Its surface's maker rows, read once a request: of a unit not asked once a maker is
    /// demanded of it, of a unit asked once a body of it is examined or a plan reads one.
    maker_rows: MakerRows<A>,
    /// The text ids the maker rows name (their digests), sorted, each once: the items the
    /// surface names. A keyed item not here is silent ([`record::SILENT`]). Filled with
    /// `maker_rows`.
    named: Vec<StableId, A>,
    /// The made facts the unit's runs of the current wave read, fixed as the wave starts
    /// ([`Driver::start_wave`]): its surface's the demanded table, its bodies' what `made_for`
    /// gave then. A run of the wave started late (the pool full) reads what one started first
    /// does, not what a wave-mate settled since.
    wave: Vec<Fact, A>,
    /// What the unit's tasks are answered made facts from while a maker is demanded in the
    /// request: `made` merged with [`Driver::demanded`], as of `answer_epoch`.
    answer: Vec<Fact, A>,
    answer_epoch: u64,
    /// Its dictionary rows wait for a demanded maker ([`Waiter::Rows`]).
    rows_gated: bool,
    deps_universe: Vec<TableRef, A>,
    own_universe: Vec<TableRef, A>,
    surface_kept: bool,
    surface_result: ContentId,
    manifest: Option<Key<UnitManifest>>,
    universe: Option<ContentId>,
    mark_holds: Option<Holds<'s, Mark>>,
    /// Every table the unit's dependents may read through it: its closure and itself.
    closure: Vec<TableRef, A>,
    filing: Filing,
    chunk_out: Vec<(Key<UnitChunk>, Option<Aligned>), A>,
    manifest_out: Option<Aligned>,
    mark_out: Option<Aligned>,
    puts: u32,
    /// Settled by its mark: nothing of it moved, so no body of it did (a plan's
    /// [`record::FactKind::Mir`] read of it stands).
    marked: bool,
}

enum Phase {
    Start,
    Certifying,
    Building,
    Filing,
    Done(Outcome),
}

impl Phase {
    fn step(&self) -> Step<'_> {
        match self {
            Phase::Done(outcome) => Step::Exit(outcome),
            Phase::Start | Phase::Certifying | Phase::Building | Phase::Filing => Step::Wait("the answers of the effects asked"),
        }
    }

    fn finish(&mut self, memo: &mut impl Memo, outcome: Outcome) {
        if !matches!(self, Phase::Done(_)) {
            *self = Phase::Done(outcome);
            memo.end_request();
        }
    }

    fn fail<A: Allocator>(
        &mut self,
        memo: &mut impl Memo,
        failures: &mut Vec<((u32, u32), Failure), A>,
        ran: Ran,
        why: Failure,
    ) {
        if !matches!(self, Phase::Done(_)) {
            failures.sort_by_key(|(at, _)| *at);
            failures.insert(0, ((NO_UNIT, SURFACE), why.clone()));
            self.finish(memo, Outcome::Failed { ran, why });
        }
    }
}

impl<A: Allocator> Unit<'_, A> {
    /// Reads see the merged answers once the request has demanded a maker.
    fn made_for(&self, demanded: &[Fact]) -> &[Fact] {
        if demanded.is_empty() { &self.made } else { &self.answer }
    }
}

/// The driver's placement rule, whatever the executor: a key task, and every task while fewer
/// than [`LOCAL_TASKS`] are queued or running (the edit loop), run locally; a round trip costs
/// more than the task. Only a cold fan-out goes remote, in batches.
pub fn stays_local(task: &Task, queued: u32) -> bool {
    matches!(task, Task::Key { .. }) || queued < LOCAL_TASKS
}

fn layout_of(tag: Tag) -> Layout {
    match tag {
        t if t == Surface::TAG => Surface::LAYOUT,
        t if t == Body::TAG => Body::LAYOUT,
        t if t == Mark::TAG => Mark::LAYOUT,
        t if t == Shape::TAG => Shape::LAYOUT,
        t if t == UnitChunk::TAG => UnitChunk::LAYOUT,
        t if t == Certificate::TAG => Certificate::LAYOUT,
        t if t == PlanRecord::TAG => PlanRecord::LAYOUT,
        t if t == CodeRecord::TAG => CodeRecord::LAYOUT,
        t if t == ProgramManifest::TAG => ProgramManifest::LAYOUT,
        t if t == SpanTable::TAG => SpanTable::LAYOUT,
        Tag(_) => UnitManifest::LAYOUT,
    }
}

fn slot_tag(slot: u32) -> Tag {
    match slot {
        SURFACE => Surface::TAG,
        1.. => Body::TAG,
    }
}

fn memo_get<M: Memo>(memo: &M, arena: Arena, tag: Tag, key: ContentId) -> Option<Aligned> {
    let found = match tag {
        t if t == Mark::TAG => memo.get::<Mark>(arena, &Key::from_id(key)),
        t if t == UnitManifest::TAG => memo.get::<UnitManifest>(arena, &Key::from_id(key)),
        t if t == UnitChunk::TAG => memo.get::<UnitChunk>(arena, &Key::from_id(key)),
        t if t == Shape::TAG => memo.get::<Shape>(arena, &Key::from_id(key)),
        t if t == Body::TAG => memo.get::<Body>(arena, &Key::from_id(key)),
        t if t == Surface::TAG => memo.get::<Surface>(arena, &Key::from_id(key)),
        Tag(_) => None,
    };
    found.map(Aligned::copy_from)
}

fn memo_keep<'s, M: Memo, K: Kind>(memo: &mut M, arena: Arena, hit: proof::Hit<'s, '_, K>) -> AnyHolds<'s> {
    memo.keep(arena, &hit);
    hit.holds().into()
}

/// Reject invalid output before it can enter the store or resident memo.
fn validate_rows(u: u32, owner: Owner, s: u32, item: StableId, facts: &[Fact]) -> Result<(), Failure> {
    let may_make = |fact: &Fact| {
        match table_route(&fact.id) {
            Ok(Route::Asker) => s == SURFACE,
            Ok(Route::Surface(table)) => s == SURFACE && table == owner,
            Ok(Route::Made(table)) => s != SURFACE && table == owner,
            Ok(Route::Outside) | Err(_) => false,
        }
    };
    if let Some(fact) = facts.iter().find(|fact| !may_make(fact)) {
        let id = fact.id;
        return Err(Failure::NotMade { unit: u, item, kind: id.0[10], id });
    }
    Ok(())
}

/// A surface runs before its own table exists. Neither task can replay
/// the driver's private MIR and span-file reads.
fn slot_readable(slot: u32, id: &ContentId) -> bool {
    match table_route(id) {
        Ok(Route::Asker) => slot != SURFACE,
        Ok(Route::Outside | Route::Surface(_) | Route::Made(_)) => true,
        Err(_) => false,
    }
}

/// The checked record a slot found or made: its address and root.
fn read_slot(slot: u32, key: ContentId, bytes: &[u8]) -> Result<(ContentId, &Traced), RecordError> {
    let (address, root) = match slot {
        SURFACE => record::check_read::<Surface>(bytes, Key::from_id(key)).map(|(at, root)| (at.id(), root)),
        1.. => record::check_read::<Body>(bytes, Key::from_id(key)).map(|(at, root)| (at.id(), root)),
    }?;
    let reads = root.reads.follow(bytes).map_err(RecordError::Format)?;
    if let Some(at) = reads.iter().position(|read| !slot_readable(slot, &read.id)) {
        return Err(malformed(at, "unit read"));
    }
    Ok((address, root))
}

fn keep_slot<'s, M: Memo>(
    memo: &mut M, arena: Arena, snap: Snapshot<'s>, slot: u32, address: ContentId, bytes: &[u8],
) -> Result<AnyHolds<'s>, RecordError> {
    match slot {
        SURFACE => Ok(memo_keep(memo, arena, proof::hit::<Surface>(snap, Key::from_id(address), bytes)?)),
        1.. => Ok(memo_keep(memo, arena, proof::hit::<Body>(snap, Key::from_id(address), bytes)?)),
    }
}

fn first_fact(a: &[Fact], b: &[Fact]) -> Option<ContentId> {
    for at in 0..a.len().max(b.len()) {
        match (a.get(at), b.get(at)) {
            (Some(x), Some(y)) if x == y => continue,
            (Some(x), Some(y)) => return Some(x.id.min(y.id)),
            (Some(x), None) | (None, Some(x)) => return Some(x.id),
            (None, None) => break,
        }
    }
    None
}

/// The first difference between a traced record found and the one made again.
///
/// Legitimately best-effort: it runs only after the audit has already failed the request
/// (`Failure::Audit`) because the two records' bytes differ, and only says where. A record
/// that does not open is still a difference, and `First::Payload` is the honest "somewhere in
/// the bytes"; no build decision reads it.
pub fn first_difference(found: &[u8], made: &[u8]) -> First {
    // The read and made lists as they lie in the record's bytes: compared in place, not copied.
    fn open(bytes: &[u8]) -> Option<(&[Fact], &[Fact])> {
        let root = blaze_format::open::<Traced>(bytes).ok()?;
        Some((root.reads.follow(bytes).ok()?, root.facts.follow(bytes).ok()?))
    }
    match (open(found), open(made)) {
        (Some((found_reads, found_facts)), Some((made_reads, made_facts))) => {
            if let Some(id) = first_fact(found_reads, made_reads) {
                return First::Read(id);
            }
            match first_fact(found_facts, made_facts) {
                Some(id) => First::Made(id),
                None => First::Payload,
            }
        }
        (None, _) | (Some(_), None) => First::Payload,
    }
}

/// Never turn a missing record into an empty put at a valid key.
fn put_bytes<'b>(bytes: Option<&'b [u8]>, what: &'static str) -> Result<&'b [u8], Failure> {
    bytes.ok_or(Failure::Misused(what))
}

fn copy_in<T: Copy, A: Allocator>(from: &[T], alloc: A) -> Vec<T, A> {
    let mut out = Vec::with_capacity_in(from.len(), alloc);
    out.extend_from_slice(from);
    out
}

/// The driver of one request in snapshot `'s`, over memo `M` and executor `X`, allocating in the
/// request's frame `A`.
///
/// The invariants (tests.rs):
/// - Every record a request settles is the one a from-scratch build makes now: a record found
///   at an address was made by a run whose answers to its shape are the answers now, and a run
///   that gets the same answers asks the same questions (by induction from its key), so it is
///   that run's record.
/// - A unit whose text and view are unchanged is settled by one lookup, and nothing it names is
///   read.
/// - Nothing is refiled or copied; a unit files only what moved.
/// - No task runs for a record the store or the memo holds at the address its shape makes now.
/// - At most `max(workers, 1)` tasks run at once.
/// - A record is filed before the chunk naming it, chunks before their root, the root before the
///   mark, every mark before the certificate.
/// - Every request ends in an [`Outcome`]: the host's loop is bounded by the effects asked.
/// - A failed task fails what depends on it and nothing else: every task that does not depend
///   on it still runs, every unit that does not still files, and the request ends with every
///   failure ([`Driver::failures`]); no certificate is filed.
///
/// Programs (`W`, [`crate::program`]): once every unit is complete, each program's plans and
/// code are found or made as its walker asks, and one link step is given the rows that moved.
pub struct Driver<'s, 'm, M: Memo, X: Executor, A: Allocator + Copy, W: Walker = NoWalk> {
    walker: W,
    progs: program::Progs<A>,
    /// Every failure, with its place ([`Driver::failures`]); the first in that order is the
    /// outcome's.
    failures: Vec<((u32, u32), Failure), A>,
    /// Units failed or blocked by a failed dependency.
    failed_units: u32,
    snap: Snapshot<'s>,
    memo: &'m mut M,
    executor: X,
    workers: u32,
    running: u32,
    phase: Phase,
    units: Vec<Unit<'s, A>, A>,
    /// The units whose bodies are not asked, (owner, unit), sorted by owner.
    unasked: Vec<(Owner, u32), A>,
    /// The makers demanded in this request, sorted by (unit, item).
    demands: Vec<Demand<A>, A>,
    /// Every fact the settled demanded makers made, sorted by id: the made table of the units
    /// not asked, for this request only (no manifest holds it).
    demanded: Vec<Fact, A>,
    /// Bumped each time `demanded` grows.
    demand_epoch: u64,
    /// What waits for a unit's maker rows to be read ([`MakerRows::Asked`]): (unit, waiter).
    loading: Vec<(u32, Waiter), A>,
    // Drain after the caller has parked. A maker can already have failed when asked.
    failed_waiters: Vec<(Waiter, Failure), A>,
    dependents: Vec<Vec<u32, A>, A>,
    ready: VecDeque<Work, A>,
    runs: VecDeque<Work, A>,
    /// Runs waiting for the request to be quiet, (unit, slot) ([`SlotState::Held`]); started
    /// together, sorted, by [`Driver::start_wave`].
    held: Vec<(u32, u32), A>,
    pending: Vec<(Ticket, Work), A>,
    next_ticket: u64,
    manifests: Vec<Key<UnitManifest>, A>,
    complete: u32,
    ran: Ran,
    asks: Asks,
    alloc: A,
    certificate: Key<Certificate>,
    namespace: Namespace,
    lookup: Lookup<'s, Certificate>,
    certified: Option<Certified<'s>>,
    filer: Option<Filer<Certificate>>,
    cert_shape: Option<Aligned>,
    cert_shape_record: Option<Aligned>,
    cert_value: Option<Aligned>,
    /// Under audit: the certificate value found, compared at filing.
    audit_cert: Option<Aligned>,
    /// The answer, once found, while each program's path is placed ([`Effect::Place`]): it is
    /// given when the last place is answered.
    placing: Option<Outcome>,
    places_out: u32,
}

impl<'s, 'm, M: Memo, X: Executor, A: Allocator + Copy> Driver<'s, 'm, M, X, A, NoWalk> {
    /// A driver of one request in `snap` that builds no program, over memo `M` and executor
    /// `X`, both static policies; at most `executor.capacity()` tasks run at once.
    /// `certificate_lookup`: the certificate's lookup made before the driver, which it takes
    /// instead of its own (see [`CertificateLookup`]).
    pub fn new(
        snap: Snapshot<'s>,
        memo: &'m mut M,
        executor: X,
        plan: Plan<'_>,
        certificate_lookup: Option<CertificateLookup<'s>>,
        alloc: A,
    ) -> Result<Self, PlanError> {
        Driver::build(snap, memo, executor, plan, &[], NoWalk, certificate_lookup, alloc)
    }
}

/// The key a request's certificate is filed under when it builds `programs`: [`certificate_of`]
/// when it builds none, else that and each program's identity and settings (the certificate's
/// value names their kept manifests, so its key covers which programs: rule
/// keys-cover-every-input). Floor: one hash over the programs.
pub fn certificate_with(plan: &Plan<'_>, programs: &[ProgramPlan]) -> Key<Certificate> {
    let base = certificate_of(plan);
    if programs.is_empty() {
        return base;
    }
    let mut hasher = blaze_ids::Hasher::new("blaze-keyed certificate, programs 2");
    hasher.id(&base.id());
    for program in programs {
        hasher.id(&program.program).id(&program.settings);
    }
    Key::from_id(hasher.finish())
}

impl<'s, 'm, M: Memo, X: Executor, A: Allocator + Copy, W: Walker> Driver<'s, 'm, M, X, A, W> {
    /// A driver of one request in `snap` that builds the units of `plan` and then each of
    /// `programs`, walked by `walker`. `certificate_lookup`: the certificate's lookup made
    /// before the driver; it must be finished and of this request's key ([`certificate_with`]),
    /// checked here once, else [`PlanError::CertificateLookup`]. With it the driver reads
    /// nothing of the certificate: a no-op is the sweep and that one lookup.
    #[expect(clippy::too_many_arguments, reason = "the request's parts, each its own borrow or policy; a struct would only rename them")]
    pub fn build(
        snap: Snapshot<'s>,
        memo: &'m mut M,
        executor: X,
        plan: Plan<'_>,
        programs: &[ProgramPlan],
        walker: W,
        certificate_lookup: Option<CertificateLookup<'s>>,
        alloc: A,
    ) -> Result<Self, PlanError> {
        if u32::try_from(plan.units.len()).is_err() || u32::try_from(programs.len()).is_err() {
            return Err(PlanError::CertificateLookup { what: "too many units or programs for certificate indices" });
        }
        let certificate = certificate_with(&plan, programs);
        let lookup = match certificate_lookup {
            None => Lookup::new(snap, certificate),
            Some(early) if early.key() != certificate => {
                return Err(PlanError::CertificateLookup { what: "a lookup of another key than this request's certificate" });
            }
            Some(early) if !matches!(early.want(), Want::Done) || early.found().is_none() => {
                return Err(PlanError::CertificateLookup { what: "a certificate lookup handed in before it was done" });
            }
            Some(early) => early,
        };
        let count = plan.units.len();
        let mut units = Vec::with_capacity_in(count, alloc);
        let mut dependents = Vec::with_capacity_in(count, alloc);
        for _ in 0..count {
            dependents.push(Vec::new_in(alloc));
        }
        let mut owners = Vec::with_capacity_in(count, alloc);
        for (unit, id) in plan.units.iter().zip(0u32..) {
            if !unit.owner.is_crate() {
                return Err(PlanError::Owner { unit: id });
            }
            let Ok(waiting) = u32::try_from(unit.deps.len()) else {
                return Err(PlanError::CertificateLookup { what: "too many dependencies for a unit's wait count" });
            };
            owners.push((unit.owner, id, unit.bodies == Bodies::NotAsked));
            for &dep in unit.deps {
                if dep >= id {
                    return Err(PlanError::DepOrder { unit: id, dep });
                }
                dependents.get_mut(crate::index(dep)).ok_or(PlanError::DepOrder { unit: id, dep })?.push(id);
            }
            units.push(Unit {
                state: UnitState::Waiting,
                waiting,
                deps: copy_in(unit.deps, alloc),
                owner: unit.owner,
                namespace: unit.namespace,
                bodies: unit.bodies,
                plan_last: unit.last,
                text: Key::from_id(ZERO),
                surface_key: Key::from_id(ZERO),
                files: Vec::new_in(alloc),
                span_files: Vec::new_in(alloc),
                mark: Key::from_id(ZERO),
                audit_mark: None,
                last: None,
                now: Vec::new_in(alloc),
                changed: Vec::new_in(alloc),
                row_ask: RowAsk::Deps,
                asked_rows: Vec::new_in(alloc),
                asked_ids: Vec::new_in(alloc),
                old_of: Vec::new_in(alloc),
                chunks: Vec::new_in(alloc),
                walks: Vec::new_in(alloc),
                slots: Vec::new_in(alloc),
                index: Vec::new_in(alloc),
                made: Vec::new_in(alloc),
                makers: Vec::new_in(alloc),
                text_items: Vec::new_in(alloc),
                maker_rows: MakerRows::Unread,
                named: Vec::new_in(alloc),
                wave: Vec::new_in(alloc),
                answer: Vec::new_in(alloc),
                answer_epoch: STALE,
                rows_gated: false,
                deps_universe: Vec::new_in(alloc),
                own_universe: Vec::new_in(alloc),
                surface_kept: false,
                surface_result: ZERO,
                manifest: None,
                universe: None,
                mark_holds: None,
                closure: Vec::new_in(alloc),
                filing: Filing::Chunks,
                chunk_out: Vec::new_in(alloc),
                manifest_out: None,
                mark_out: None,
                puts: 0,
                marked: false,
            });
        }
        owners.sort_unstable();
        if let Some((_, duplicate)) = record::adjacent(&owners).find(|(a, b)| a.0 == b.0) {
            return Err(PlanError::Owner { unit: duplicate.1 });
        }
        let mut unasked = Vec::new_in(alloc);
        unasked.extend(owners.into_iter().filter_map(|(owner, id, skip)| skip.then_some((owner, id))));
        let mut manifests = Vec::with_capacity_in(count, alloc);
        manifests.resize(count, Key::from_id(ZERO));
        Ok(Driver {
            walker,
            progs: program::Progs::new(programs, alloc),
            failures: Vec::new_in(alloc),
            failed_units: 0,
            snap,
            memo,
            workers: executor.capacity().max(1),
            executor,
            running: 0,
            phase: Phase::Start,
            units,
            unasked,
            demands: Vec::new_in(alloc),
            demanded: Vec::new_in(alloc),
            demand_epoch: 0,
            loading: Vec::new_in(alloc),
            failed_waiters: Vec::new_in(alloc),
            dependents,
            ready: VecDeque::new_in(alloc),
            runs: VecDeque::new_in(alloc),
            held: Vec::new_in(alloc),
            pending: Vec::new_in(alloc),
            next_ticket: 0,
            manifests,
            complete: 0,
            ran: Ran::default(),
            asks: Asks::default(),
            alloc,
            certificate,
            namespace: plan.namespace,
            lookup,
            certified: None,
            filer: None,
            cert_shape: None,
            cert_shape_record: None,
            cert_value: None,
            audit_cert: None,
            placing: None,
            places_out: 0,
        })
    }

    pub fn executor(&self) -> &X {
        &self.executor
    }

    pub fn asks(&self) -> Asks {
        self.asks
    }

    pub fn ran(&self) -> Ran {
        self.ran
    }

    /// The certificate's proof, when it held.
    pub fn certified(&self) -> Option<Certified<'s>> {
        self.certified
    }

    /// The certificate's value record, when it held: the manifest roots it names, 32 bytes each
    /// in plan order, are its payload.
    pub fn certified_value(&self) -> Option<&[u8]> {
        self.certified.and(self.lookup.hit_bytes())
    }

    /// Unit `unit`'s manifest root, once its mark is held or filed: proved by the mark.
    pub fn manifest(&self, unit: u32) -> Option<Holds<'s, UnitManifest>> {
        let unit = self.units.get(crate::index(unit))?;
        if unit.state != UnitState::Complete {
            return None;
        }
        Holds::named_by(&unit.mark_holds?, unit.manifest?)
    }

    /// Unit `unit`'s universe digest, once settled.
    pub fn universe(&self, unit: u32) -> Option<ContentId> {
        self.units.get(crate::index(unit)).filter(|unit| unit.state == UnitState::Complete).and_then(|unit| unit.universe)
    }

    /// A fatal driver error first, then task failures by unit, item and program.
    /// The first cause is the failed outcome's `why`.
    pub fn failures(&self) -> impl Iterator<Item = &Failure> + '_ {
        self.failures.iter().map(|(_, why)| why)
    }

    /// Program `program`'s kept manifest once built or standing: the next request's
    /// [`ProgramPlan::last`].
    pub fn program_manifest(&self, program: u32) -> Option<Key<ProgramManifest>> {
        self.progs.kept_key(program)
    }

    pub fn walker(&self) -> &W {
        &self.walker
    }

    /// The records of unit `unit` proved in this request, by item ([`SURFACE_ITEM`] for its
    /// surface, named by its mark when the mark held): what a later stage (blaze-program, an
    /// action's reader) takes instead of checking again.
    pub fn proofs(&self, unit: u32) -> impl Iterator<Item = (StableId, AnyHolds<'s>)> + '_ {
        let complete = self.units.get(crate::index(unit)).filter(|unit| unit.state == UnitState::Complete);
        let named = complete.and_then(|unit| {
            let mark = unit.mark_holds?;
            let surface = unit.own_universe.iter().find(|table| table.owner == unit.owner)?.surface?;
            if unit.bodies == Bodies::NotAsked || unit.slots.first().map_or(true, |slot| slot.holds.is_none()) {
                Some((SURFACE_ITEM, AnyHolds::from(Holds::named_by(&mark, surface)?)))
            } else {
                None
            }
        });
        // A unit not asked proves its surface alone: a demanded maker is this request's, not
        // the unit's.
        named.into_iter().chain(
            complete.into_iter()
                .filter(|unit| unit.bodies == Bodies::Asked)
                .flat_map(|unit| unit.slots.iter().filter_map(|slot| slot.holds.map(|holds| (slot.item, holds)))),
        )
    }

    /// The next thing to do.
    pub fn next(&mut self) -> Step<'_> {
        let Some((work, ticket)) = self.plan_next() else { return self.phase.step() };
        if let Some((unit, tag, key)) = self.get_of(work) {
            return Step::Do(Effect::Get { ticket, unit, tag, key, layout: layout_of(tag) });
        }
        // Borrow only the work's inputs. An invalid effect can still close the request
        // and preserve the failure without borrowing the whole driver for the returned step.
        let unit_at = |u| self.units.get(crate::index(u)).ok_or(Failure::Misused("work for an unknown unit"));
        let effect = || -> Result<Effect<'_>, Failure> {
            let cert_get = |key: Key<Certificate>| Effect::Get {
                ticket,
                unit: NO_UNIT,
                tag: Certificate::TAG,
                key: key.id(),
                layout: Certificate::LAYOUT,
            };
            Ok(match work {
                Work::CertShape | Work::CertValue => match self.lookup.want() {
                    Want::ReadShape(at) | Want::ReadValue(at) => cert_get(at),
                    Want::Answers | Want::PutShape(_) | Want::PutValue(_) | Want::Done => return Err(Failure::Misused("certificate lookup with no requested key")),
                },
                Work::CertAnswers => Effect::Outside {
                    ticket,
                    tag: Certificate::TAG,
                    key: self.certificate.id(),
                    shape: self.cert_shape.as_deref().unwrap_or(&[]),
                },
                Work::Reads => Effect::Reads { ticket },
                Work::FileRead | Work::FilePut => {
                    let want = self.filer.as_ref().map_or(Want::Done, |filer| filer.want());
                    let (at, bytes): (Key<Certificate>, Option<&[u8]>) = match want {
                        Want::ReadShape(at) => return Ok(cert_get(at)),
                        Want::PutShape(at) => (at, self.cert_shape_record.as_deref()),
                        Want::PutValue(at) => (at, self.cert_value.as_deref()),
                        Want::Answers | Want::ReadValue(_) | Want::Done => return Err(Failure::Misused("filing work with no certificate to file")),
                    };
                    Effect::Put { ticket, tag: Certificate::TAG, key: at.id(), namespace: self.namespace, bytes: put_bytes(bytes, "missing certificate record")? }
                }
                Work::Key(unit) => {
                    Effect::Run { ticket, task: Task::Key { unit }, remote: false, universe: &[], made: &[], bytes: &[], plans: &[], bodies: &[] }
                }
                Work::Program(step) => Self::program_effect(&self.progs, &self.demanded, step, ticket)?,
                Work::Rows(u) => {
                    let unit = unit_at(u)?;
                    Effect::Answer { ticket, unit: u, asks: &unit.asked_ids, universe: &unit.own_universe, made: unit.made_for(&self.demanded) }
                }
                Work::Probe(u, s) => {
                    let unit = unit_at(u)?;
                    let (universe, made): (&[TableRef], &[Fact]) = match s {
                        SURFACE => (&unit.deps_universe, &self.demanded),
                        1.. => (&unit.own_universe, unit.made_for(&self.demanded)),
                    };
                    let slot = unit.slots.get(crate::index(s)).ok_or(Failure::Misused("probe for an unknown slot"))?;
                    Effect::Answer { ticket, unit: u, asks: &slot.probe, universe, made }
                }
                Work::Run(u, s) => {
                    let unit = unit_at(u)?;
                    let slot = unit.slots.get(crate::index(s)).ok_or(Failure::Misused("work for an unknown slot"))?;
                    let (task, universe, now): (Task, &[TableRef], &[Fact]) = match s {
                        SURFACE => (Task::Surface { unit: u, key: Key::from_id(slot.key) }, &unit.deps_universe, &self.demanded),
                        1.. => (Task::Body { unit: u, item: slot.item, key: Key::from_id(slot.key), steps: slot.steps }, &unit.own_universe, unit.made_for(&self.demanded)),
                    };
                    // A run reads the made facts its wave started with ([`Unit::wave`]); unheld (the
                    // plant), what is there now.
                    let made = match planted(Plant::RunBeforeLookups) {
                        true => now,
                        false => &unit.wave[..],
                    };
                    let mut queued = self.running;
                    add_count(&mut queued, self.runs.len())?;
                    Effect::Run { ticket, task, remote: X::REMOTE && !stays_local(&task, queued), universe, made, bytes: &[], plans: &[], bodies: &[] }
                }
                Work::PutRecord(u, s) => {
                    let unit = unit_at(u)?;
                    let slot = unit.slots.get(crate::index(s)).ok_or(Failure::Misused("work for an unknown slot"))?;
                    let bytes = put_bytes(slot.bytes.as_deref(), "missing slot's record")?;
                    Effect::Put { ticket, tag: slot_tag(s), key: slot.address, namespace: unit.namespace, bytes }
                }
                Work::PutNode(u, s) => {
                    let unit = unit_at(u)?;
                    let slot = unit.slots.get(crate::index(s)).ok_or(Failure::Misused("work for an unknown slot"))?;
                    let key = slot.node.ok_or(Failure::Misused("a shape put without a node"))?.id();
                    Effect::Put { ticket, tag: Shape::TAG, key, namespace: unit.namespace, bytes: put_bytes(slot.node_bytes.as_deref(), "missing slot's shape")? }
                }
                Work::PutChunk(u, f) => {
                    let unit = unit_at(u)?;
                    let (key, bytes) = unit.chunk_out.get(crate::index(f)).ok_or(Failure::Misused("put for an unknown chunk"))?;
                    Effect::Put { ticket, tag: UnitChunk::TAG, key: key.id(), namespace: unit.namespace, bytes: put_bytes(bytes.as_deref(), "missing unit chunk")? }
                }
                Work::PutManifest(u) => {
                    let unit = unit_at(u)?;
                    let key = unit.manifest.ok_or(Failure::Misused("a manifest put without a key"))?.id();
                    Effect::Put { ticket, tag: UnitManifest::TAG, key, namespace: unit.namespace, bytes: put_bytes(unit.manifest_out.as_deref(), "missing unit manifest")? }
                }
                Work::PutMark(u) => {
                    let unit = unit_at(u)?;
                    Effect::Put { ticket, tag: Mark::TAG, key: unit.mark.id(), namespace: unit.namespace, bytes: put_bytes(unit.mark_out.as_deref(), "missing unit's mark")? }
                }
                // Every get was answered above.
                Work::GetMark(_) | Work::GetLast(_) | Work::GetChunk(..) | Work::GetAddress(..)
                | Work::GetNode(..) | Work::UnderMark(_) | Work::GetMakers(_) => return Err(Failure::Misused("a get with no requested key")),
            })
        };
        match effect() {
            Ok(effect) => Step::Do(effect),
            Err(why) => {
                self.phase.fail(self.memo, &mut self.failures, self.ran, why);
                self.phase.step()
            }
        }
    }

    fn ticket(&mut self, work: Work) -> Ticket {
        let ticket = Ticket(self.next_ticket);
        self.next_ticket += 1;
        self.pending.push((ticket, work));
        ticket
    }

    fn finish(&mut self, outcome: Outcome) {
        self.phase.finish(self.memo, outcome);
    }

    fn fail(&mut self, why: Failure) {
        self.phase.fail(self.memo, &mut self.failures, self.ran, why);
    }

    fn done(&self) -> bool {
        matches!(self.phase, Phase::Done(_))
    }

    /// The next work with its ticket, owned, so the effect can borrow the driver after.
    fn plan_next(&mut self) -> Option<(Work, Ticket)> {
        match self.phase {
            Phase::Done(_) => return None,
            Phase::Start => {
                self.phase = Phase::Certifying;
                self.cert_step();
            }
            Phase::Certifying | Phase::Building | Phase::Filing => {}
        }
        loop {
            if self.done() {
                return None;
            }
            if let Some((waiter, why)) = self.failed_waiters.pop() {
                self.fail_waiter(waiter, why);
                continue;
            }
            if let Some(work) = self.ready.pop_front() {
                if self.begin(work) {
                    self.sync_answer(work);
                    return (!self.done()).then(|| (work, self.ticket(work)));
                }
                continue;
            }
            if self.running < self.workers || planted(Plant::OverCommitsPool) {
                if let Some(work) = self.runs.pop_front() {
                    self.running += 1;
                    if let Work::Key(_) = work {
                        self.ran.keyed += 1;
                    } else if let Work::Program(step) = work {
                        self.counted(step);
                    } else if let Work::Run(_, slot) = work {
                        self.ran.checks.records_run += 1;
                        match slot {
                            SURFACE => self.ran.surfaces += 1,
                            1.. => self.ran.bodies += 1,
                        }
                    }
                    self.sync_answer(work);
                    return (!self.done()).then(|| (work, self.ticket(work)));
                }
            }
            if self.quiet() {
                self.start_wave();
                continue;
            }
            break;
        }
        // Nothing out and nothing to start (a held run is started above once quiet): the bound
        // that turns a driver that stops making progress into a typed outcome, never a hang.
        if self.pending.is_empty() && !self.done() {
            let ran = self.ran;
            self.finish(Outcome::Stalled { ran });
        }
        None
    }

    /// Merges unit `u`'s made table with the demanded facts, for `work`'s effect, when either
    /// moved since the last merge. Floor of a task's answers: none while nothing is demanded;
    /// else one merge per unit each time the demanded table grows or its own made table is
    /// refreshed, `O(made + demanded)`.
    fn sync_answer(&mut self, work: Work) {
        let (Work::Rows(u) | Work::Probe(u, _) | Work::Run(u, _)) = work else { return };
        if self.demanded.is_empty() {
            return;
        }
        let epoch = self.demand_epoch;
        let Some(unit) = self.units.get_mut(crate::index(u)) else {
            return self.fail(Failure::Misused("work for an unknown unit"));
        };
        if unit.answer_epoch == epoch {
            return;
        }
        unit.answer.clear();
        unit.answer.reserve(unit.made.len() + self.demanded.len());
        let (mut a, mut b) = (0, 0);
        while a < unit.made.len() || b < self.demanded.len() {
            let next = match (unit.made.get(a), self.demanded.get(b)) {
                (Some(x), Some(y)) if x.id <= y.id => {
                    a += 1;
                    if x.id == y.id {
                        b += 1;
                    }
                    *x
                }
                (_, Some(y)) => {
                    b += 1;
                    *y
                }
                (Some(x), None) => {
                    a += 1;
                    *x
                }
                (None, None) => break,
            };
            unit.answer.push(next);
        }
        unit.answer_epoch = epoch;
    }

    /// What a get work reads: its unit, kind and key.
    fn get_of(&self, work: Work) -> Option<(u32, Tag, ContentId)> {
        let unit = |u: u32| self.units.get(crate::index(u));
        Some(match work {
            Work::GetMark(u) => (u, Mark::TAG, unit(u)?.mark.id()),
            Work::GetLast(u) => (u, UnitManifest::TAG, unit(u)?.plan_last?.id()),
            Work::GetChunk(u, o) => (u, UnitChunk::TAG, unit(u)?.last.as_ref()?.files.get(crate::index(o))?.chunk),
            Work::GetAddress(u, s) => (u, slot_tag(s), unit(u)?.slots.get(crate::index(s))?.asked),
            Work::GetNode(u, s) => (u, Shape::TAG, unit(u)?.slots.get(crate::index(s))?.node?.id()),
            Work::UnderMark(u) | Work::GetMakers(u) => {
                let unit = unit(u)?;
                let surface = unit.own_universe.iter().find(|table| table.owner == unit.owner)?.surface?;
                (u, Surface::TAG, surface.id())
            }
            Work::Program(step) => return self.program_get(step),
            Work::CertShape | Work::CertAnswers | Work::CertValue | Work::Reads | Work::FileRead | Work::FilePut
            | Work::Key(_) | Work::Rows(_) | Work::Probe(..) | Work::Run(..) | Work::PutRecord(..)
            | Work::PutNode(..) | Work::PutChunk(..) | Work::PutManifest(_) | Work::PutMark(_) => return None,
        })
    }

    /// Whether `work` needs an effect; a memo hit is answered here.
    fn begin(&mut self, work: Work) -> bool {
        if matches!(work, Work::CertShape | Work::CertValue | Work::FileRead) {
            self.asks.gets += 1;
            return true;
        }
        if let Work::UnderMark(_) = work {
            self.ran.checks.rechecks += 1;
        }
        let Some((unit, tag, key)) = self.get_of(work) else {
            return true;
        };
        self.ran.checks.key_lookups += 1;
        match memo_get(&*self.memo, unit, tag, key) {
            None => {
                self.asks.gets += 1;
                true
            }
            Some(bytes) => {
                self.asks.memo_hits += 1;
                self.got(work, Some(&bytes));
                if let Work::Program(_) = work {
                    self.program_progress();
                } else {
                    self.progress(unit);
                }
                false
            }
        }
    }

    /// Gives the answer to an effect.
    pub fn give(&mut self, input: Input<'_>) {
        if self.done() {
            return;
        }
        let ticket = input.ticket();
        let Ok(at) = self.pending.binary_search_by_key(&ticket, |(ticket, _)| *ticket) else {
            return self.fail(Failure::Misused("an answer to no effect asked"));
        };
        let (_, work) = self.pending.remove(at);
        match (work, input) {
            (Work::CertShape, Input::Got { record, .. }) => match self.lookup.shape(record, &mut self.ran.checks) {
                Ok(shape) => {
                    self.cert_shape = shape.map(Aligned::copy_from);
                    self.cert_step();
                }
                Err(why) => self.fail(Failure::Outside(why)),
            },
            (Work::CertAnswers, Input::Answers { now, .. }) => match self.lookup.answers(now, &mut self.ran.checks) {
                Ok(()) => self.cert_step(),
                Err(why) => self.fail(Failure::Outside(why)),
            },
            (Work::CertValue, Input::Got { record, .. }) => {
                match self.lookup.value(record, &mut self.ran.checks) {
                    Ok(()) => self.cert_step(),
                    Err(why) => self.fail(Failure::Outside(why)),
                }
            }
            (Work::Reads, Input::Reads { shape, then, now, .. }) => self.reads(shape, then, now),
            (Work::FileRead, Input::Got { record, .. }) => {
                let shape = self.cert_shape.as_deref().unwrap_or(&[]);
                let read = match self.filer.as_mut() {
                    Some(filer) => filer.read(record, shape, &mut self.ran.checks),
                    None => Err(OutsideError::Misused("a certificate read with no filing")),
                };
                match read {
                    Ok(()) => self.file_step(),
                    Err(why) => self.filing_failed(why),
                }
            }
            (Work::FilePut, Input::Put { put, .. }) => {
                let filed = match (put, self.filer.as_mut()) {
                    (Ok(put), Some(filer)) => filer.put(put),
                    (Err(fault), _) => return self.fail(Failure::Store(fault)),
                    (_, None) => Err(OutsideError::Misused("a certificate put with no filing")),
                };
                match filed {
                    Ok(()) => self.file_step(),
                    Err(why) => self.filing_failed(why),
                }
            }
            (Work::Key(u), Input::Ran { outcome, .. }) => {
                self.running -= 1;
                match outcome {
                    Ok(Done::Keyed { manifest, surface, files, items, names }) => self.keyed(u, manifest, surface, files, items, names),
                    Ok(Done::Wrote { .. } | Done::Spans { .. }) => self.fail(Failure::Misused("a key task that wrote a record")),
                    Err(failed) => self.unit_failed(u, SURFACE, Failure::Task { tag: UnitManifest::TAG, unit: u, failed }),
                }
            }
            (Work::Program(step), input) => self.program_give(step, input),
            (
                Work::GetMark(_)
                | Work::GetLast(_)
                | Work::GetChunk(..)
                | Work::GetAddress(..)
                | Work::GetNode(..)
                | Work::UnderMark(_)
                | Work::GetMakers(_),
                Input::Got { record, .. },
            ) => self.got(work, record),
            (Work::Rows(u), Input::Answers { now, .. }) => self.rows_answered(u, now),
            (Work::Probe(u, s), Input::Answers { now, .. }) => self.probed(u, s, now),
            (Work::Run(u, s), Input::Ran { outcome, .. }) => {
                self.running -= 1;
                match outcome {
                    Ok(Done::Wrote { record }) => self.ran_slot(u, s, record),
                    Ok(Done::Keyed { .. } | Done::Spans { .. }) => self.fail(Failure::Misused("a record task that keyed")),
                    Err(failed) => self.slot_failed(u, s, Failure::Task { tag: slot_tag(s), unit: u, failed }),
                }
            }
            (Work::PutRecord(u, s) | Work::PutNode(u, s), Input::Put { put, .. }) => self.slot_put(u, s, work, put),
            (Work::PutChunk(u, _) | Work::PutManifest(u) | Work::PutMark(u), Input::Put { put, .. }) => self.unit_put(u, work, put),
            (
                Work::CertShape | Work::CertAnswers | Work::CertValue | Work::Reads | Work::FileRead | Work::FilePut
                | Work::Key(_) | Work::Rows(_) | Work::Probe(..) | Work::Run(..) | Work::PutRecord(..)
                | Work::PutNode(..) | Work::PutChunk(..) | Work::PutManifest(_) | Work::PutMark(_)
                | Work::GetMark(_) | Work::GetLast(_) | Work::GetChunk(..) | Work::GetAddress(..)
                | Work::GetNode(..) | Work::UnderMark(_) | Work::GetMakers(_),
                Input::Got { .. } | Input::Answers { .. } | Input::Ran { .. } | Input::Put { .. }
                | Input::Reads { .. } | Input::Linked { .. } | Input::Imaged { .. } | Input::Placed { .. },
            ) => {
                self.fail(Failure::Misused("an answer of another form than its effect"));
            }
        }
        if let Some(u) = work.unit() {
            self.progress(u);
        }
    }

    fn got(&mut self, work: Work, record: Option<&[u8]>) {
        match work {
            Work::GetMark(u) => self.got_mark(u, record),
            Work::GetLast(u) => self.got_last(u, record),
            Work::GetChunk(u, o) => self.got_chunk(u, o, record),
            Work::GetAddress(u, s) => self.got_address(u, s, record),
            Work::GetNode(u, s) => self.got_node(u, s, record),
            Work::GetMakers(u) => self.got_makers(u, record),
            Work::Program(step) => self.program_got(step, record),
            Work::CertShape | Work::CertAnswers | Work::CertValue | Work::Reads | Work::FileRead | Work::FilePut
            | Work::Key(_) | Work::Rows(_) | Work::Probe(..) | Work::Run(..) | Work::PutRecord(..)
            | Work::PutNode(..) | Work::PutChunk(..) | Work::PutManifest(_) | Work::PutMark(_)
            | Work::UnderMark(_) => {}
        }
    }

    // ---- the certificate ----

    /// The certificate's lookup, one step: the next read or answer, or its end.
    fn cert_step(&mut self) {
        match self.lookup.want() {
            Want::ReadShape(_) => self.ready.push_back(Work::CertShape),
            Want::ReadValue(_) => self.ready.push_back(Work::CertValue),
            Want::Answers => self.ready.push_back(Work::CertAnswers),
            Want::Done | Want::PutShape(_) | Want::PutValue(_) => match self.lookup.found() {
                Some(Found::Hit(_)) if M::AUDIT => {
                    self.ran.checks.audits += 1;
                    self.audit_cert = self.lookup.hit_bytes().map(Aligned::copy_from);
                    self.cert_shape = None;
                    self.start();
                }
                Some(Found::Hit(holds)) => {
                    let checks = self.ran.checks;
                    if let Err(why) = self.certified_kept() {
                        return self.fail(why);
                    }
                    self.certified = Some(holds.certified());
                    // The plant: a certified answer places nothing, so a path a killed request
                    // left unplaced, or one deleted or overwritten, stays so.
                    match planted(Plant::CertifiedNotPlaced) {
                        true => self.finish(Outcome::Certified { checks }),
                        false => self.answer(Outcome::Certified { checks }),
                    }
                }
                Some(Found::Miss) | None => {
                    self.cert_shape = None;
                    self.start();
                }
            },
        }
    }

    fn start(&mut self) {
        self.phase = Phase::Building;
        for (unit, id) in self.units.iter_mut().zip(0u32..) {
            if unit.waiting == 0 {
                unit.state = UnitState::Keying;
                self.runs.push_back(Work::Key(id));
            }
        }
        if self.units.is_empty() {
            self.units_ended();
        }
    }

    /// The request's outside reads, settled: its certificate is filed at their address, its
    /// value every unit's manifest root.
    fn reads(&mut self, shape: &[u8], then: &[ContentId], now: &[ContentId]) {
        let settled = match outside::settle(self.certificate, shape, then, now, &mut self.ran.checks) {
            Ok(settled) => settled,
            Err(raced) => return self.fail(Failure::Raced { at: raced.at }),
        };
        let Some(capacity) = self.manifests.len().checked_add(crate::index(self.progs.len())).and_then(|n| n.checked_mul(32)) else {
            return self.fail(Failure::Misused("certificate payload length overflow"));
        };
        let mut payload = Vec::new_in(self.alloc);
        if payload.try_reserve_exact(capacity).is_err() {
            return self.fail(Failure::Misused("certificate payload does not fit in memory"));
        }
        self.manifests.iter().for_each(|key| payload.extend_from_slice(&key.id().0));
        // Then each program's kept manifest, in plan order: the next request's `last`.
        for p in 0..self.progs.len() {
            let Some(key) = self.progs.kept_key(p) else {
                return self.fail(Failure::Misused("a certificate would name an unfinished program"));
            };
            payload.extend_from_slice(&key.id().0);
        }
        let value = outside::write_value(&settled.address, &[], &payload, self.alloc);
        if let Some(found) = self.audit_cert.take() {
            let ran = self.ran;
            return match *found == value[..] {
                // An audited answer is an answer too: its paths are placed.
                true => self.answer(Outcome::Built { ran, filed: Filed::Audited }),
                false => self.fail(Failure::Audit { tag: Certificate::TAG, address: settled.address.id(), first: First::Payload }),
            };
        }
        // The lookup missed in this snapshot: it read the slots, so filing reads none again.
        let filer = match self.lookup.filer(settled, shape) {
            Ok(filer) => filer,
            Err(why) => return self.filing_failed(why),
        };
        self.cert_value = Some(Aligned::copy_from(&value));
        self.cert_shape = Some(Aligned::copy_from(shape));
        self.filer = Some(filer);
        self.file_step();
    }

    /// A filing that stopped: every slot taken is a built request whose next one settles
    /// through marks; anything else fails it.
    fn filing_failed(&mut self, why: OutsideError) {
        match why {
            OutsideError::TooManyShapes { .. } => {
                let ran = self.ran;
                self.answer(Outcome::Built { ran, filed: Filed::Full });
            }
            why @ (OutsideError::Record { .. } | OutsideError::TwoValues { .. } | OutsideError::Misused(_)) => {
                self.fail(Failure::Outside(why));
            }
        }
    }

    fn file_step(&mut self) {
        let want = self.filer.as_ref().map_or(Want::Done, |filer| filer.want());
        match want {
            Want::ReadShape(_) => self.ready.push_back(Work::FileRead),
            Want::PutShape(at) => {
                let shape = self.cert_shape.as_deref().unwrap_or(&[]);
                self.cert_shape_record = Some(Aligned::copy_from(&outside::write_shape(&at, shape, self.alloc)));
                self.ready.push_back(Work::FilePut);
            }
            Want::PutValue(_) => self.ready.push_back(Work::FilePut),
            Want::Done | Want::Answers | Want::ReadValue(_) => {
                let ran = self.ran;
                self.answer(Outcome::Built { ran, filed: Filed::Certificate });
            }
        }
    }

    /// The request's answer, given once each program's path names the image of the kept
    /// manifest the answer certifies ([`Effect::Place`], the last effect of every answer).
    fn answer(&mut self, outcome: Outcome) {
        let mut places = 0;
        for p in 0..self.progs.len() {
            if self.progs.kept_key(p).is_some() {
                self.ready.push_back(Work::Program(program::Step::Place(p)));
                places += 1;
            }
        }
        if places == 0 {
            return self.finish(outcome);
        }
        self.places_out = places;
        self.placing = Some(outcome);
    }

    /// A program's path is placed: the answer is given after the last.
    pub(super) fn placed(&mut self) {
        self.places_out = self.places_out.saturating_sub(1);
        if self.places_out == 0 {
            if let Some(outcome) = self.placing.take() {
                self.finish(outcome);
            }
        }
    }

    /// The kept manifest of each program, as the certificate found names them (after the
    /// units' manifest roots, 32 bytes each in plan order): what a certified answer places.
    fn certified_kept(&mut self) -> Result<(), Failure> {
        let units = self.units.len();
        let count = crate::index(self.progs.len());
        let key = self.certificate.id();
        let bad = |what| Failure::Record { tag: Certificate::TAG, key, why: malformed(0, what) };
        let bytes = self.lookup.hit_bytes().ok_or(bad("a certificate found with no value held"))?;
        let format = |error| Failure::Record { tag: Certificate::TAG, key, why: RecordError::Format(error) };
        let root = blaze_format::open::<Traced>(bytes).map_err(format)?;
        let payload = root.payload.follow(bytes).map_err(format)?;
        if units.checked_add(count).and_then(|n| n.checked_mul(32)) != Some(payload.len()) {
            return Err(bad("a certificate naming another number of manifests than the plan has units and programs"));
        }
        let mut keys = Vec::with_capacity_in(count, self.alloc);
        for chunk in payload.chunks_exact(32).skip(units) {
            let mut id = [0u8; 32];
            id.copy_from_slice(chunk);
            if id == ZERO.0 {
                return Err(bad("a certificate missing a program manifest"));
            }
            keys.push(Some(Key::from_id(ContentId(id))));
        }
        for (key, p) in keys.into_iter().zip(0u32..) {
            self.progs.certified(p, key);
        }
        Ok(())
    }

    // ---- a unit: key and mark ----

    fn keyed(
        &mut self,
        u: u32,
        manifest: Key<UnitManifest>,
        surface: Key<Surface>,
        files: &[FileItems],
        items: &[(StableId, Key<Body>)],
        names: &[ContentId],
    ) {
        let alloc = self.alloc;
        // Its files as span tables read them, from every file (a span table of an owner of a
        // unit not asked reads its files too): taken before a unit not asked drops its files.
        if items.len() >= crate::index(u32::MAX) || files.len() > crate::index(u32::MAX) {
            return self.fail(Failure::Misused("too many items or files for the unit's indices"));
        }
        if names.len() != files.len() {
            return self.fail(Failure::Misused("a key task whose printed names are not one per file"));
        }
        // Build accepts only dependencies preceding this unit in plan order.
        let Some((prior, [unit, ..])) = self.units.split_at_mut_checked(crate::index(u)) else {
            return self.fail(Failure::Misused("key task for an unknown unit"));
        };
        let owner = unit.owner;
        let mut span_files = Vec::with_capacity_in(files.len(), alloc);
        for (file, name) in files.iter().zip(names) {
            if *name != ZERO {
                span_files.push(Fact { id: record::span_file_id(owner, name), digest: record::span_file_digest(&file.image) });
            }
        }
        // One file may be two modules (two `#[path]`s naming it, legal Rust): two entries of one
        // name and one image are one file, so one fact. One name over two images is two files
        // printed alike, which the front's key task refuses by name before it gets here.
        span_files.sort_unstable();
        span_files.dedup();
        if record::adjacent(&span_files).any(|(a, b)| a.id == b.id) {
            return self.fail(Failure::Misused("a key task that gave two files one printed name"));
        }
        unit.span_files = span_files;
        // A unit whose bodies are not asked holds no body slot and files no entry: its items are
        // kept by text id for demand only, and its manifest is filed under a key that says so.
        let bodies = unit.bodies;
        let manifest = manifest_of(manifest, bodies);
        if bodies == Bodies::NotAsked {
            unit.text_items.clear();
            unit.text_items.extend_from_slice(items);
            unit.text_items.sort_unstable_by_key(|(item, _)| *item);
            if record::adjacent(&unit.text_items).any(|(a, b)| a.0 == b.0) {
                return self.fail(Failure::Misused("a key task that gave two items of one text id"));
            }
        }
        let (files, items) = match bodies {
            Bodies::Asked => (files, items),
            Bodies::NotAsked if planted(Plant::RunsUnaskedBodies) => (files, items),
            Bodies::NotAsked => (&[][..], &[][..]),
        };
        // The files' ranges cover the items in order, each once.
        let mut next = 0u32;
        for file in files {
            if file.at != next || file.at.checked_add(file.len).map_or(true, |end| crate::index(end) > items.len()) {
                return self.fail(Failure::Misused("a key task whose files do not cover its items in order"));
            }
            next = file.at + file.len;
            let Some(group) = items.get(crate::index(file.at)..crate::index(next)) else {
                return self.fail(Failure::Misused("a key task with an invalid item range"));
            };
            if record::adjacent(group).any(|(a, b)| a.0 >= b.0) {
                return self.fail(Failure::Misused("a key task whose file items are not in stable-id order"));
            }
        }
        if crate::index(next) != items.len() {
            return self.fail(Failure::Misused("a key task whose files do not cover its items in order"));
        }
        let mut closure = Vec::new_in(alloc);
        let view = {
            let mut uds = Vec::with_capacity_in(unit.deps.len() + 1, alloc);
            uds.push(owner_key(owner));
            for &dep in &unit.deps {
                let Some(dependency) = prior.get(crate::index(dep)) else {
                    return self.fail(Failure::Misused("unknown unit dependency"));
                };
                match dependency.universe {
                    Some(ud) => uds.push(ud),
                    None => return self.fail(Failure::Misused("a unit keyed before a dependency settled")),
                }
                closure.extend_from_slice(&dependency.closure);
            }
            record::view(&uds)
        };
        closure.sort_by_key(|table: &TableRef| table.unit);
        closure.dedup_by_key(|table| table.unit);
        closure.sort_by_key(|table| table.owner);
        unit.text = manifest;
        unit.surface_key = surface;
        unit.files = copy_in(files, alloc);
        unit.slots.clear();
        unit.slots.push(new_slot(SURFACE_ITEM, surface.id(), u32::MAX, alloc));
        // The checked counts above fit the slot and file ordinals.
        for (file, f) in files.iter().zip(0u32..) {
            let Some(group) = items.get(crate::index(file.at)..crate::index(file.at + file.len)) else {
                return self.fail(Failure::Misused("a key task with an invalid file range"));
            };
            for &(item, key) in group {
                unit.slots.push(new_slot(item, key.id(), f, alloc));
            }
        }
        unit.index.clear();
        unit.index.extend(items.iter().zip(1u32..).map(|((item, _), at)| (*item, at)));
        unit.index.sort_unstable_by_key(|(item, _)| *item);
        if record::adjacent(&unit.index).any(|(a, b)| a.0 == b.0) {
            return self.fail(Failure::Misused("a key task that gave one item twice"));
        }
        let mut own = copy_in(&closure, alloc);
        own.push(TableRef { unit: u, owner: unit.owner, surface: None, manifest: None });
        own.sort_by_key(|table| table.owner);
        unit.deps_universe = closure;
        unit.own_universe = own;
        unit.mark = Mark::key(&MarkInputs { manifest, view, of: PhantomData });
        unit.state = UnitState::Marking;
        self.ready.push_back(Work::GetMark(u));
    }

    fn got_mark(&mut self, u: u32, record: Option<&[u8]>) {
        let Some(bytes) = record else {
            return self.miss(u);
        };
        let key = self.units[crate::index(u)].mark;
        let hit = match proof::hit::<Mark>(self.snap, key, bytes) {
            Ok(hit) => hit,
            Err(why) => return self.fail(Failure::Record { tag: Mark::TAG, key: key.id(), why }),
        };
        let (holds, root) = (hit.holds(), *hit.root());
        self.memo.keep(u, &hit);
        if M::AUDIT {
            self.ran.checks.audits += 1;
            self.units[crate::index(u)].audit_mark = Some(Aligned::copy_from(bytes));
            return self.miss(u);
        }
        self.ran.marked += 1;
        let unit = &mut self.units[crate::index(u)];
        unit.marked = true;
        unit.mark_holds = Some(holds);
        unit.manifest = Some(Key::from_id(root.manifest));
        unit.universe = Some(root.universe);
        set_own_surface(unit, Key::from_id(root.surface));
        if planted(Plant::LooksUpUnderMark) {
            self.ready.push_back(Work::UnderMark(u));
        }
        self.unit_complete(u);
    }

    /// No mark: from the last manifest, or (none, or under audit, which redoes every unit from
    /// scratch so its manifest and mark are compared whole) every item by its key alone.
    fn miss(&mut self, u: u32) {
        let unit = &mut self.units[crate::index(u)];
        match unit.plan_last {
            Some(_) if !M::AUDIT => {
                unit.state = UnitState::Last;
                self.ready.push_back(Work::GetLast(u));
            }
            Some(_) | None => self.cold(u),
        }
    }

    /// No last manifest: every item is examined, by its key's shape trie alone.
    fn cold(&mut self, u: u32) {
        let unit = &mut self.units[crate::index(u)];
        unit.last = None;
        unit.state = UnitState::Surface;
        self.examine(u, SURFACE);
    }

    fn got_last(&mut self, u: u32, record: Option<&[u8]>) {
        let Some(bytes) = record else {
            return self.cold(u);
        };
        let Some(address) = self.units[crate::index(u)].plan_last else {
            return self.fail(Failure::Misused("a last manifest read for a unit with none"));
        };
        let hit = match proof::hit(self.snap, address, bytes) {
            Ok(hit) => hit,
            Err(why) => return self.fail(Failure::Record { tag: UnitManifest::TAG, key: address.id(), why }),
        };
        let last = match read_last(&hit, self.alloc) {
            Ok(last) => last,
            Err(why) => return self.fail(Failure::Record { tag: UnitManifest::TAG, key: address.id(), why }),
        };
        let alloc = self.alloc;
        let unit = &mut self.units[crate::index(u)];
        let rows = last.dictionary.len();
        unit.now = Vec::with_capacity_in(rows, alloc);
        unit.now.extend(last.dictionary.iter().map(|row| row.digest));
        unit.changed = Vec::with_capacity_in(rows, alloc);
        unit.changed.resize(rows, false);
        unit.chunks = Vec::with_capacity_in(last.files.len(), alloc);
        for _ in 0..last.files.len() {
            unit.chunks.push(ChunkState::Unread);
        }
        unit.asked_rows.clear();
        unit.asked_ids.clear();
        // read_last checked that the dictionary length fits in u32.
        for (row, fact) in (0..u32::MAX).zip(last.dictionary.iter()) {
            let other = match table_route(&fact.id) {
                Ok(Route::Outside) => true,
                Ok(Route::Surface(owner) | Route::Made(owner)) => owner != unit.owner,
                Ok(Route::Asker) => false,
                Err(_) => {
                    let why = RecordError::Malformed { at: row, what: "dictionary" };
                    return self.fail(Failure::Record { tag: UnitManifest::TAG, key: address.id(), why });
                }
            };
            if other {
                unit.asked_rows.push(row);
                unit.asked_ids.push(fact.id);
            }
        }
        self.memo.keep(u, &hit);
        unit.last = Some(last);
        // The made table starts as the last manifest's, before any item asks of it: a fact a
        // kept body makes is answered by its row, not as absent.
        self.refresh_made(u);
        let unit = &mut self.units[crate::index(u)];
        match unit.asked_ids.is_empty() {
            true => self.after_deps(u),
            false => {
                unit.state = UnitState::DepRows;
                unit.row_ask = RowAsk::Deps;
                self.ask_rows(u);
            }
        }
    }

    fn rows_answered(&mut self, u: u32, now: &[ContentId]) {
        let unit = &mut self.units[crate::index(u)];
        if now.len() != unit.asked_rows.len() {
            return self.fail(Failure::Misused("rows answered with another number of facts than asked"));
        }
        self.ran.checks.read_lists += 1;
        if let Err(why) = add_count(&mut self.ran.checks.facts_compared, now.len()) {
            return self.fail(why);
        }
        for (&row, &answer) in unit.asked_rows.iter().zip(now) {
            let row = crate::index(row);
            let (Some(value), Some(changed)) = (unit.now.get_mut(row), unit.changed.get_mut(row)) else {
                return self.fail(Failure::Misused("an answer outside the last dictionary"));
            };
            if *value != answer {
                *value = answer;
                *changed = true;
            }
        }
        match unit.row_ask {
            RowAsk::Deps => self.after_deps(u),
            RowAsk::Own => self.after_own(u),
        }
    }

    /// The dependency rows answered: the surface stands, or is examined.
    fn after_deps(&mut self, u: u32) {
        let alloc = self.alloc;
        let unit = &mut self.units[crate::index(u)];
        let Some(last) = unit.last.as_ref() else {
            return self.fail(Failure::Misused("a dictionary answered with no last manifest"));
        };
        let mut moved = unit.surface_key.id() != last.surface_key;
        let mut shape = Vec::with_capacity_in(last.surface_shape.len(), alloc);
        for &row in &last.surface_shape {
            let row = crate::index(row);
            let (Some(fact), Some(&changed)) = (last.dictionary.get(row), unit.changed.get(row)) else {
                return self.fail(Failure::Misused("a surface row outside the last dictionary"));
            };
            moved |= changed;
            shape.push(fact.id);
        }
        shape.sort_unstable();
        let (address, result) = (last.surface, last.surface_result);
        unit.state = UnitState::Surface;
        match moved {
            false => {
                unit.surface_kept = true;
                unit.surface_result = result;
                let slot = &mut unit.slots[crate::index(SURFACE)];
                slot.state = SlotState::Settled;
                slot.address = address;
                slot.result = result;
                set_own_surface(unit, Key::from_id(address));
                self.after_surface(u);
            }
            true => {
                unit.slots[crate::index(SURFACE)].old = Some(OldEntry { address, shape });
                self.examine(u, SURFACE);
            }
        }
    }

    /// The surface settled: the unit's own rows are answered if its result moved.
    fn after_surface(&mut self, u: u32) {
        let unit = &mut self.units[crate::index(u)];
        let (address, result) = {
            let slot = &unit.slots[crate::index(SURFACE)];
            (slot.address, slot.result)
        };
        unit.surface_result = result;
        set_own_surface(unit, Key::from_id(address));
        let Some(last) = unit.last.as_ref() else {
            // Cold: every body is examined.
            unit.state = UnitState::Items;
            let mut all = Vec::with_capacity_in(unit.slots.len(), self.alloc);
            let Ok(end) = u32::try_from(unit.slots.len()) else {
                return self.fail(Failure::Misused("too many slots for a cold unit"));
            };
            all.extend(1..end);
            return self.examine_all(u, &all);
        };
        if unit.surface_kept || result == last.surface_result {
            return self.after_own(u);
        }
        unit.asked_rows.clear();
        unit.asked_ids.clear();
        // read_last checked that the dictionary length fits in u32.
        for (row, fact) in (0..u32::MAX).zip(last.dictionary.iter()) {
            let own = match record::route(&fact.id) {
                Ok(Route::Asker) => true,
                Ok(Route::Surface(owner)) => owner == unit.owner,
                Ok(Route::Made(_) | Route::Outside) | Err(_) => false,
            };
            if own {
                unit.asked_rows.push(row);
                unit.asked_ids.push(fact.id);
            }
        }
        match unit.asked_ids.is_empty() {
            true => self.after_own(u),
            false => {
                unit.state = UnitState::OwnRows;
                unit.row_ask = RowAsk::Own;
                self.ask_rows(u);
            }
        }
    }

    /// Every row but the made ones answered: which chunks are read, and which facts walked.
    fn after_own(&mut self, u: u32) {
        let alloc = self.alloc;
        let unit = &mut self.units[crate::index(u)];
        unit.state = UnitState::Chunks;
        let Some(last) = unit.last.as_ref() else {
            return self.fail(Failure::Misused("rows answered with no last manifest"));
        };
        let mut used = Vec::with_capacity_in(last.files.len(), alloc);
        used.resize(last.files.len(), false);
        unit.old_of = Vec::with_capacity_in(unit.files.len(), alloc);
        for file in unit.files.iter() {
            let old = (0..u32::MAX).zip(last.files.iter().zip(&mut used))
                .find(|(_, (chunk, taken))| !**taken && chunk.file == file.image.id());
            unit.old_of.push(old.map(|(o, (_, taken))| {
                *taken = true;
                o
            }));
        }
        if unit.files.len() == last.files.len() {
            for (f, (old, taken)) in (0..u32::MAX).zip(unit.old_of.iter_mut().zip(used)) {
                if old.is_none() && !taken {
                    *old = Some(f);
                }
            }
        }
        // A file whose image or item keys moved: its old chunk tells which items did.
        for (file, &old) in unit.files.iter().zip(&unit.old_of) {
            let Some(o) = old else { continue };
            let Some(previous) = last.files.get(crate::index(o)) else {
                return self.fail(Failure::Misused("a file outside the last manifest"));
            };
            let Some(items) = file_slots(file).and_then(|range| unit.slots.get(range)) else {
                return self.fail(Failure::Misused("file items outside their unit"));
            };
            if last.surface_result != unit.surface_result
                || previous.file != file.image.id()
                || previous.keys != slot_keys(items)
            {
                want(&mut unit.chunks, o);
            }
        }
        for (row, (fact, &changed)) in last.dictionary.iter().zip(&unit.changed).enumerate() {
            if !changed {
                continue;
            }
            unit.walks.push(fact.id);
            let Some(readers) = last.readers(row) else {
                return self.fail(Failure::Misused("a missing manifest posting list"));
            };
            for &chunk in readers {
                if crate::index(chunk) < last.files.len() {
                    want(&mut unit.chunks, chunk);
                }
            }
        }
        self.request_chunks(u);
    }

    fn request_chunks(&mut self, u: u32) {
        let unit = &mut self.units[crate::index(u)];
        for (o, chunk) in (0..u32::MAX).zip(unit.chunks.iter_mut()) {
            if let ChunkState::Wanted = chunk {
                *chunk = ChunkState::Asked;
                self.ready.push_back(Work::GetChunk(u, o));
            }
        }
    }

    fn got_chunk(&mut self, u: u32, o: u32, record: Option<&[u8]>) {
        let alloc = self.alloc;
        let Some(address) = self.units[crate::index(u)].last.as_ref().and_then(|last| last.files.get(crate::index(o))).map(|file| file.chunk)
        else {
            return self.fail(Failure::Misused("a chunk read of a unit with no such old file"));
        };
        let state = match record {
            None => ChunkState::Gone,
            Some(bytes) => {
                let hit = match proof::hit::<UnitChunk>(self.snap, Key::from_id(address), bytes) {
                    Ok(hit) => hit,
                    Err(why) => return self.fail(Failure::Record { tag: UnitChunk::TAG, key: address, why }),
                };
                let chunk = match read_chunk(&hit, alloc) {
                    Ok(chunk) => chunk,
                    Err(why) => return self.fail(Failure::Record { tag: UnitChunk::TAG, key: address, why }),
                };
                self.memo.keep(u, &hit);
                ChunkState::Held(chunk)
            },
        };
        let Some(chunk) = self.units[crate::index(u)].chunks.get_mut(crate::index(o)) else {
            return self.fail(Failure::Misused("a chunk read outside the last manifest"));
        };
        *chunk = state;
    }

    /// The first time every chunk asked is held: each file's items whose key moved, or whose
    /// file has no old chunk, are examined; then the walks.
    fn map_files(&mut self, u: u32) {
        let alloc = self.alloc;
        let mut examine = Vec::new_in(alloc);
        {
            let unit = &mut self.units[crate::index(u)];
            unit.state = UnitState::Items;
            for (file, &old) in unit.files.iter().zip(&unit.old_of) {
                let Some(range) = file_slots(file) else {
                    return self.fail(Failure::Misused("file items outside their unit"));
                };
                let chunk = match old {
                    None => None,
                    Some(o) => match unit.chunks.get(crate::index(o)) {
                        Some(ChunkState::Held(chunk)) => Some(chunk),
                        Some(ChunkState::Gone) => None,
                        // Unread: the file's image and keys are equal; nothing in it moved.
                        Some(ChunkState::Unread | ChunkState::Asked | ChunkState::Wanted) => continue,
                        None => return self.fail(Failure::Misused("a chunk outside the last manifest")),
                    },
                };
                for at in range {
                    let (Some(slot), Ok(s)) = (unit.slots.get_mut(at), u32::try_from(at)) else {
                        return self.fail(Failure::Misused("file items outside their unit"));
                    };
                    match chunk.and_then(|chunk| chunk.entry(&slot.item).map(|at| (chunk, at))) {
                        Some((chunk, at)) => {
                            let Some(entry) = chunk.entries.get(at) else {
                                return self.fail(Failure::Misused("a missing item in a held chunk"));
                            };
                            let was_named = entry.address != record::SILENT;
                            let flipped = matches!(unit.maker_rows, MakerRows::Read(_))
                                && was_named != unit.named.binary_search(&slot.item).is_ok();
                            if flipped || entry.key != slot.key {
                                let Some(shape) = chunk.shape_of(at, alloc) else {
                                    return self.fail(Failure::Misused("a shape outside its chunk"));
                                };
                                slot.old = Some(OldEntry { address: entry.address, shape });
                                examine.push(s);
                            }
                        }
                        None => examine.push(s),
                    }
                }
            }
        }
        self.examine_all(u, &examine);
    }

    /// Walks the postings of every fact in `walks` whose chunks are held: each kept reader is
    /// examined with its old entry.
    fn walk(&mut self, u: u32) {
        let alloc = self.alloc;
        let mut examine = Vec::new_in(alloc);
        {
            let unit = &mut self.units[crate::index(u)];
            let Some(last) = unit.last.as_ref() else { return };
            let walks = core::mem::replace(&mut unit.walks, Vec::new_in(alloc));
            for id in walks.iter() {
                let Some(row) = last.row(id) else { continue };
                let Some(readers) = last.readers(row) else {
                    return self.fail(Failure::Misused("a missing manifest posting list"));
                };
                for &c in readers {
                    let Some(ChunkState::Held(chunk)) = unit.chunks.get(crate::index(c)) else { continue };
                    let Some(entries) = chunk.readers_of(id) else {
                        return self.fail(Failure::Misused("a missing chunk posting list"));
                    };
                    for &e in entries {
                        let Some(entry) = chunk.entries.get(crate::index(e)) else {
                            return self.fail(Failure::Misused("a posting outside its chunk"));
                        };
                        let Ok(at) = unit.index.binary_search_by(|(item, _)| item.0.cmp(&entry.item)) else { continue };
                        let Some(&(_, s)) = unit.index.get(at) else {
                            return self.fail(Failure::Misused("a missing item in the unit index"));
                        };
                        let Some(slot) = unit.slots.get_mut(crate::index(s)) else {
                            return self.fail(Failure::Misused("a reader outside its unit"));
                        };
                        if slot.state == SlotState::Kept && !slot.examined {
                            let Some(shape) = chunk.shape_of(crate::index(e), alloc) else {
                                return self.fail(Failure::Misused("a shape outside its chunk"));
                            };
                            slot.old = Some(OldEntry { address: entry.address, shape });
                            examine.push(s);
                        }
                    }
                }
            }
        }
        self.examine_all(u, &examine);
    }

    // ---- an item: candidates, the walk, the run ----

    fn examine(&mut self, u: u32, s: u32) {
        self.examine_all(u, &[s]);
    }

    /// Examines every item of `list` at once: all are marked first, so a reader sees its maker
    /// examined (and waits for it) whichever comes first in the list.
    fn examine_all(&mut self, u: u32, list: &[u32]) {
        for &s in list {
            let slot = &mut self.units[crate::index(u)].slots[crate::index(s)];
            if slot.examined && slot.state != SlotState::Settled && slot.state != SlotState::Kept {
                continue;
            }
            slot.examined = true;
            slot.released = false;
            slot.parked = false;
            slot.state = SlotState::Waiting;
        }
        for &s in list {
            self.try_start(u, s);
        }
    }

    /// Whether item `s` waits for a maker of a fact of its candidate shape (its parked probe when
    /// `parked`, else its old entry's shape): an answer of a fact the unit's own bodies make is
    /// final only once its maker settled, so a shape is answered only then (else the address
    /// asked, and under audit the work redone, see another made table than the one the record
    /// is checked against). A fact in the made table waits for its maker when that maker is
    /// examined and not settled (its row is provisional: the last manifest's, or a redone
    /// maker's last); a fact in no row waits while any other item of the unit is examined and
    /// not settled (no maker is known yet: cold, or under audit). A stall of every waiting item
    /// is released lowest first ([`Driver::progress`]); the readers that saw another digest are
    /// redone at quiesce.
    fn waits_on_maker(&self, u: u32, s: u32, parked: bool) -> bool {
        let unit = &self.units[crate::index(u)];
        let slot = &unit.slots[crate::index(s)];
        // A demanded maker of a unit not asked waits on other makers of its unit through the
        // demand gate ([`Driver::gate`]), not here.
        if s == SURFACE || slot.released || unit.bodies == Bodies::NotAsked || planted(Plant::MakerAfterReader) {
            return false;
        }
        let shape: &[ContentId] = match (parked, slot.old.as_ref()) {
            (true, _) => &slot.probe,
            (false, Some(old)) => &old.shape,
            (false, None) => return false,
        };
        let unsettled = |m: usize, slot: &Slot<'_, A>| {
            m != crate::index(s) && slot.examined && slot.state != SlotState::Settled
        };
        shape.iter().any(|id| {
            if record::route(id) != Ok(Route::Made(unit.owner)) {
                return false;
            }
            match unit.made.binary_search_by(|fact| fact.id.cmp(id)) {
                Ok(at) => {
                    let maker = unit.makers[at];
                    let Ok(found) = unit.index.binary_search_by(|(item, _)| item.0.cmp(&maker)) else { return false };
                    let m = crate::index(unit.index[found].1);
                    unit.slots.get(m).is_some_and(|slot| unsettled(m, slot))
                }
                Err(_) => unit.slots.iter().enumerate().skip(1).any(|(m, slot)| unsettled(m, slot)),
            }
        })
    }

    fn try_start(&mut self, u: u32, s: u32) {
        if s != SURFACE && self.units[crate::index(u)].state < UnitState::Items {
            return;
        }
        if self.units[crate::index(u)].slots[crate::index(s)].state != SlotState::Waiting {
            return;
        }
        // A cached record only proves what a named body read. Its existence cannot
        // establish whether the current surface still names that body.
        let own = s != SURFACE && crate::index(s) <= self.units[crate::index(u)].index.len();
        if own && self.units[crate::index(u)].bodies == Bodies::Asked && !planted(Plant::AsksUnnamedBodies) {
            match self.named(u, s) {
                Some(true) => {}
                Some(false) => return self.settle_silent(u, s),
                None => return,
            }
        }
        if self.units[crate::index(u)].slots[crate::index(s)].parked {
            if self.waits_on_maker(u, s, true) {
                return;
            }
            self.units[crate::index(u)].slots[crate::index(s)].parked = false;
            return self.ask_probe(u, s);
        }
        if self.waits_on_maker(u, s, false) {
            return;
        }
        let alloc = self.alloc;
        let slot = &mut self.units[crate::index(u)].slots[crate::index(s)];
        match slot.old.as_ref() {
            Some(old) if planted(Plant::CacheHitNoReplay) => {
                slot.asked = old.address;
                slot.probing = Probing::Old;
                slot.state = SlotState::Getting;
                self.ready.push_back(Work::GetAddress(u, s));
            }
            Some(old) => {
                slot.probe = copy_in(&old.shape, alloc);
                slot.probing = Probing::Old;
                self.probe(u, s);
            }
            None => self.walk_from_root(u, s),
        }
    }

    /// Whether unit `u`'s surface names slot `s`'s item (a maker row whose digest is its text
    /// id); `None` while the unit's maker rows are read, the slot waiting
    /// ([`SlotState::Naming`]) and resumed ([`Driver::try_start`]) when they come. Floor: one
    /// binary search.
    fn named(&mut self, u: u32, s: u32) -> Option<bool> {
        let unit = self.units.get_mut(crate::index(u))?;
        let slot = unit.slots.get_mut(crate::index(s))?;
        if matches!(unit.maker_rows, MakerRows::Unread) {
            unit.maker_rows = MakerRows::Asked;
            self.ready.push_back(Work::GetMakers(u));
        }
        if !matches!(unit.maker_rows, MakerRows::Read(_)) {
            slot.state = SlotState::Naming;
            if !self.loading.contains(&(u, Waiter::Naming(u, s))) {
                self.loading.push((u, Waiter::Naming(u, s)));
            }
            return None;
        }
        let item = slot.item;
        Some(unit.named.binary_search(&item).is_ok())
    }

    /// Slot `s` of unit `u` is silent ([`record::SILENT`]): settled with no task, no record, no
    /// read and nothing made; its entry is filed with the silent address.
    fn settle_silent(&mut self, u: u32, s: u32) {
        let slot = &mut self.units[crate::index(u)].slots[crate::index(s)];
        slot.state = SlotState::Settled;
        slot.settles += 1;
        slot.address = record::SILENT;
        slot.result = record::SILENT;
        slot.reads.clear();
        slot.made.clear();
        slot.holds = None;
        slot.old = None;
        self.refresh_made(u);
    }

    fn walk_from_root(&mut self, u: u32, s: u32) {
        let slot = &mut self.units[crate::index(u)].slots[crate::index(s)];
        slot.depth = 0;
        slot.node = Some(if s == SURFACE {
            record::shape_root::<Surface>(Key::from_id(slot.key))
        } else {
            record::shape_root::<Body>(Key::from_id(slot.key))
        });
        slot.state = SlotState::Walking;
        self.ready.push_back(Work::GetNode(u, s));
    }

    /// Answers the slot's candidate shape now (none to answer: straight to its address), once
    /// every maker of a made fact of it settled: until then the slot is parked.
    fn probe(&mut self, u: u32, s: u32) {
        if self.waits_on_maker(u, s, true) {
            let slot = &mut self.units[crate::index(u)].slots[crate::index(s)];
            slot.parked = true;
            slot.state = SlotState::Waiting;
            return;
        }
        self.ask_probe(u, s);
    }

    fn ask_probe(&mut self, u: u32, s: u32) {
        // A fact of the shape a unit not asked makes is answered once its maker settled.
        if !self.unasked.is_empty() && !planted(Plant::DemandAnsweredAbsent) {
            let reads = self.unasked_reads(u, s, self.units[crate::index(u)].slots[crate::index(s)].probe.iter().copied());
            if !reads.is_empty() {
                match self.gate(Waiter::Probe(u, s), &reads) {
                    Err(why) => return self.fail(why),
                    Ok(false) => {
                        self.units[crate::index(u)].slots[crate::index(s)].state = SlotState::Demanding;
                        return;
                    }
                    Ok(true) => {}
                }
            }
        }
        if self.done() {
            return;
        }
        let slot = &mut self.units[crate::index(u)].slots[crate::index(s)];
        match slot.probe.is_empty() {
            true => self.probed(u, s, &[]),
            false => {
                slot.state = SlotState::Asking;
                self.ready.push_back(Work::Probe(u, s));
            }
        }
    }

    fn probed(&mut self, u: u32, s: u32, now: &[ContentId]) {
        let alloc = self.alloc;
        let slot = &mut self.units[crate::index(u)].slots[crate::index(s)];
        if now.len() != slot.probe.len() {
            return self.fail(Failure::Misused("a shape answered with another number of facts than it asks"));
        }
        if !now.is_empty() {
            self.ran.checks.read_lists += 1;
            if let Err(why) = add_count(&mut self.ran.checks.facts_compared, now.len()) {
                return self.fail(why);
            }
        }
        let mut facts = Vec::with_capacity_in(now.len(), alloc);
        facts.extend(slot.probe.iter().zip(now).map(|(id, digest)| Fact { id: *id, digest: *digest }));
        slot.asked = if s == SURFACE {
            record::address::<Surface>(Key::from_id(slot.key), &facts).id()
        } else {
            record::address::<Body>(Key::from_id(slot.key), &facts).id()
        };
        slot.state = SlotState::Getting;
        self.ready.push_back(Work::GetAddress(u, s));
    }

    fn got_address(&mut self, u: u32, s: u32, record: Option<&[u8]>) {
        let slot = &mut self.units[crate::index(u)].slots[crate::index(s)];
        let (key, asked) = (slot.key, slot.asked);
        let Some(bytes) = record else {
            return match slot.probing {
                Probing::Old => self.walk_from_root(u, s),
                Probing::Node => {
                    slot.depth += 1;
                    if slot.depth >= WALK_MOST {
                        self.ran.checks.walks_capped += 1;
                        slot.node = None;
                        return self.run(u, s);
                    }
                    slot.node = Some(if s == SURFACE {
                        record::shape_next::<Surface>(Key::from_id(asked))
                    } else {
                        record::shape_next::<Body>(Key::from_id(asked))
                    });
                    slot.state = SlotState::Walking;
                    self.ready.push_back(Work::GetNode(u, s));
                }
            };
        };
        let (address, root) = match read_slot(s, key, bytes) {
            Ok(read) => read,
            Err(why) => return self.fail(Failure::Record { tag: slot_tag(s), key: asked, why }),
        };
        if address != asked {
            let why = RecordError::Address { found: address, wanted: asked };
            return self.fail(Failure::Record { tag: slot_tag(s), key: asked, why });
        }
        let facts = match root.facts.follow(bytes) {
            Ok(facts) => facts,
            Err(error) => return self.fail(Failure::Record { tag: slot_tag(s), key: address, why: RecordError::Format(error) }),
        };
        let unit = &self.units[crate::index(u)];
        if let Err(why) = validate_rows(u, unit.owner, s, unit.slots[crate::index(s)].item, facts) {
            return self.fail(why);
        }
        match keep_slot(self.memo, u, self.snap, s, address, bytes) {
            Ok(holds) => {
                self.units[crate::index(u)].slots[crate::index(s)].holds = Some(holds);
            }
            Err(why) => return self.fail(Failure::Record { tag: slot_tag(s), key: address, why }),
        }
        if M::AUDIT {
            self.ran.checks.audits += 1;
            self.units[crate::index(u)].slots[crate::index(s)].audit = Some(Aligned::copy_from(bytes));
            return self.run(u, s);
        }
        self.ran.found += 1;
        self.settle(u, s, address, bytes);
    }

    fn got_node(&mut self, u: u32, s: u32, record: Option<&[u8]>) {
        let alloc = self.alloc;
        let slot = &mut self.units[crate::index(u)].slots[crate::index(s)];
        let Some(node) = slot.node else {
            return self.fail(Failure::Misused("a shape node read with no node asked"));
        };
        let Some(bytes) = record else {
            return self.run(u, s);
        };
        let ids = match record::open::<Shape>(bytes, &node).and_then(|root| root.ids.follow(bytes).map_err(RecordError::Format)) {
            Ok(ids) => ids,
            Err(why) => return self.fail(Failure::Record { tag: Shape::TAG, key: node.id(), why }),
        };
        if let Err(why) = record::sorted_ids(ids) {
            return self.fail(Failure::Record { tag: Shape::TAG, key: node.id(), why });
        }
        if let Some(at) = ids.iter().position(|id| !slot_readable(s, id)) {
            return self.fail(Failure::Record { tag: Shape::TAG, key: node.id(), why: malformed(at, "unit shape") });
        }
        if slot.depth > 0 {
            self.ran.walked += 1;
        }
        slot.probe = copy_in(ids, alloc);
        slot.probing = Probing::Node;
        self.probe(u, s);
    }

    /// Runs item `s` of unit `u` (its surface, a body, or a demanded maker): every lookup of it
    /// missed. The run is held ([`SlotState::Held`]) until the request is quiet
    /// ([`Driver::quiet`]), then started with every other held run as one wave
    /// ([`Driver::start_wave`]). A lookup still out may settle a maker of a fact this item
    /// reads, or demand one; a run answered before it would read a provisional row or
    /// `absent`, and whether it did would depend on the order the store answers in.
    fn run(&mut self, u: u32, s: u32) {
        if planted(Plant::RunBeforeLookups) {
            self.units[crate::index(u)].slots[crate::index(s)].state = SlotState::Running;
            return self.runs.push_back(Work::Run(u, s));
        }
        self.units[crate::index(u)].slots[crate::index(s)].state = SlotState::Held;
        self.held.push((u, s));
    }

    /// Whether the request is quiet, so the held runs start: a run is held and nothing else is
    /// out or to start (no effect answered yet, nothing ready, no run queued for the pool).
    ///
    /// The rule: a run starts only when no answer it could read can still change. What can
    /// change one is any work out: a lookup of its own unit (asking a shape, getting an address,
    /// walking a trie) may settle a maker without running; a lookup of any unit, a dictionary
    /// answered, or a record settling may demand a maker of a unit not asked, which joins the
    /// demanded table every unit reads; a run or a put of the wave before settles makers; a unit
    /// filed starts its dependents, whose lookups demand. Only a run held itself changes
    /// nothing until it starts. So the one count is the driver's own count of work out, kept as
    /// effects start and end (`pending`, `ready`, `runs`), not a count of item lookups: those
    /// miss every way above but the first. Cost per event: three emptiness checks, `O(1)`.
    ///
    /// No deadlock. A held run waits for one thing, quiet; it waits on no item and no item
    /// waits on it through this rule. What is out when a run is held is effects asked of the
    /// host (each answered, or the request killed), work ready or queued (started by this loop
    /// as the pool frees, which it does as runs are answered), and nothing else: an item parked
    /// (`Waiting`) or `Demanding` has no work out of its own and waits on an item that is held,
    /// or on work out, or on another parked item (released lowest first by
    /// [`Driver::progress`], or a demand cycle, [`Failure::MadeCycle`]). So work out drains in
    /// a bounded number of steps (every walk is bounded by [`WALK_MOST`], every item's settles
    /// by [`SETTLES_MOST`]), the request goes quiet, and the wave starts at least one run. A
    /// demanded maker's run is held like any other and starts in the next wave: a demand always
    /// finishes, since quiet does not wait for demands to settle, only for work out. If the
    /// request ever has nothing out, nothing to start and nothing held while not done, the
    /// driver ends with [`Outcome::Stalled`] (`plan_next`): a typed outcome, never a hang.
    fn quiet(&self) -> bool {
        !self.held.is_empty()
            && self.ready.is_empty()
            && self.runs.is_empty()
            && (self.pending.is_empty() || planted(Plant::ColdRunBeforeQuiet))
            && !planted(Plant::WaveNeverStarts)
    }

    /// Starts every held run as one wave, in (unit, slot) order, each unit's runs reading the
    /// made facts as they stand now ([`Unit::wave`]), whatever the pool's order of starting
    /// them. What the wave's records make stale is redone once its units quiesce (held again,
    /// into the next wave). Cost: a sort of the wave and one copy of each of its units' made
    /// answer, the size of the merge `made_for` does per demand anyway.
    fn start_wave(&mut self) {
        let mut wave = core::mem::replace(&mut self.held, Vec::new_in(self.alloc));
        wave.sort_unstable();
        // The (unit, whether a surface) last frozen: slot 0, the surface, sorts first.
        let mut frozen = (u32::MAX, false);
        for &(u, s) in wave.iter() {
            if frozen != (u, s == SURFACE) {
                if frozen.0 == u {
                    return self.fail(Failure::Misused("a unit's surface and its bodies held for one wave"));
                }
                self.freeze(u, s);
                frozen = (u, s == SURFACE);
            }
            let slot = &mut self.units[crate::index(u)].slots[crate::index(s)];
            if slot.state == SlotState::Held {
                slot.state = SlotState::Running;
                self.runs.push_back(Work::Run(u, s));
            }
        }
        wave.clear();
        self.held = wave;
    }

    /// Fixes what unit `u`'s runs of this wave read: its surface (`s` the surface) the
    /// demanded table, its bodies its made answer. A unit's surface and its bodies never run in
    /// one wave (its bodies are examined once its surface settled); `start_wave` refuses it by
    /// name rather than answer one of them from the other's table.
    fn freeze(&mut self, u: u32, s: u32) {
        self.sync_answer(Work::Run(u, s));
        let mut wave = core::mem::replace(&mut self.units[crate::index(u)].wave, Vec::new_in(self.alloc));
        wave.clear();
        let now: &[Fact] = if s == SURFACE {
            &self.demanded
        } else {
            self.units[crate::index(u)].made_for(&self.demanded)
        };
        wave.extend_from_slice(now);
        self.units[crate::index(u)].wave = wave;
    }

    fn ran_slot(&mut self, u: u32, s: u32, record: &[u8]) {
        let alloc = self.alloc;
        let owner = self.units[crate::index(u)].owner;
        let slot = &mut self.units[crate::index(u)].slots[crate::index(s)];
        let (key, asked) = (slot.key, slot.asked);
        let (address, root) = match read_slot(s, key, record) {
            Ok(read) => read,
            Err(why) => return self.fail(Failure::Record { tag: slot_tag(s), key, why }),
        };
        if let Some(found) = slot.audit.take() {
            if *found != *record {
                let first = first_difference(&found, record);
                return self.fail(Failure::Audit { tag: slot_tag(s), address: asked, first });
            }
            self.ran.found += 1;
            return self.settle(u, s, address, record);
        }
        let reads = match root.reads.follow(record) {
            Ok(reads) => reads,
            Err(error) => return self.fail(Failure::Record { tag: slot_tag(s), key: address, why: RecordError::Format(error) }),
        };
        let facts = match root.facts.follow(record) {
            Ok(facts) => facts,
            Err(error) => return self.fail(Failure::Record { tag: slot_tag(s), key: address, why: RecordError::Format(error) }),
        };
        if let Err(why) = validate_rows(u, owner, s, slot.item, facts) {
            return self.fail(why);
        }
        // The shape is filed at the node the walk ended at, unless it is the shape of the node
        // whose address missed (its record was gone; it is filed again now). The node goes
        // first: a record in the store is reachable from its key's root (a kill between the
        // two leaves a node whose address misses, which a walk passes).
        let same = slot.probing == Probing::Node && slot.probe.len() == reads.len() && slot.probe.iter().zip(reads).all(|(id, read)| *id == read.id);
        slot.asked = address;
        slot.address = address;
        slot.bytes = Some(Aligned::copy_from(record));
        slot.state = SlotState::Putting;
        match slot.node.filter(|_| !same) {
            Some(node) => {
                let mut ids = Vec::with_capacity_in(reads.len(), alloc);
                ids.extend(reads.iter().map(|read| read.id));
                slot.node_bytes = Some(Aligned::copy_from(&record::write_shape(&node, &ids, alloc)));
                self.ready.push_back(Work::PutNode(u, s));
            }
            None => self.ready.push_back(Work::PutRecord(u, s)),
        }
    }

    fn slot_put(&mut self, u: u32, s: u32, work: Work, put: Result<Put, StoreFault>) {
        let slot = &mut self.units[crate::index(u)].slots[crate::index(s)];
        match (work, put) {
            (_, Err(fault)) => return self.fail(Failure::Store(fault)),
            (Work::PutNode(..), Ok(put)) => {
                if put == Put::Other {
                    self.ran.checks.shape_races += 1;
                }
                slot.node_bytes = None;
                self.ready.push_back(Work::PutRecord(u, s));
                return;
            }
            (_, Ok(Put::Other)) => {
                let address = slot.address;
                return self.fail(Failure::TwoValues { tag: slot_tag(s), key: address });
            }
            (_, Ok(Put::Written | Put::Same)) => {}
        }
        let Some(bytes) = slot.bytes.take() else {
            return self.fail(Failure::Misused("a record put with no bytes held"));
        };
        let address = slot.address;
        match keep_slot(self.memo, u, self.snap, s, address, &bytes) {
            Ok(holds) => slot.holds = Some(holds),
            Err(why) => return self.fail(Failure::Record { tag: slot_tag(s), key: address, why }),
        }
        self.settle(u, s, address, &bytes);
    }

    /// Item `s` holds the record at `address`: its shape, its made facts and its result.
    fn settle(&mut self, u: u32, s: u32, address: ContentId, bytes: &[u8]) {
        let alloc = self.alloc;
        let root = match blaze_format::open::<Traced>(bytes) {
            Ok(root) => root,
            Err(error) => return self.fail(Failure::Record { tag: slot_tag(s), key: address, why: RecordError::Format(error) }),
        };
        let (reads, facts, result) = match (root.reads.follow(bytes), root.facts.follow(bytes), record::result_digest(root, bytes)) {
            (Ok(reads), Ok(facts), Ok(result)) => (reads, facts, result),
            (Err(_), _, _) | (_, Err(_), _) | (_, _, Err(_)) => {
                return self.fail(Failure::Record { tag: slot_tag(s), key: address, why: RecordError::Malformed { at: 0, what: "root" } });
            }
        };
        // A read of a fact a unit not asked makes: the record waits for its maker, and is
        // redone if it read another answer than the maker gave. Floor: one binary search per
        // read routed to a made table, in the units not asked (none in a request that asks
        // every unit's bodies).
        if !self.unasked.is_empty() && !planted(Plant::DemandAnsweredAbsent) {
            let demanded = self.unasked_reads(u, s, reads.iter().map(|read| read.id));
            if !demanded.is_empty() {
                match self.gate(Waiter::Settle(u, s), &demanded) {
                    Err(why) => return self.fail(why),
                    Ok(false) => {
                        let slot = &mut self.units[crate::index(u)].slots[crate::index(s)];
                        slot.gated = Some((address, Aligned::copy_from(bytes)));
                        slot.state = SlotState::Demanding;
                        return;
                    }
                    Ok(true) => {
                        let answered = &self.demanded;
                        let stale = reads.iter().any(|read| {
                            demanded.iter().any(|(_, id)| *id == read.id) && read.digest != made_answer(answered, &read.id)
                        });
                        if stale {
                            return self.redo_demanded(u, s, address, reads);
                        }
                    }
                }
            }
        }
        let unit = &mut self.units[crate::index(u)];
        let slot = &mut unit.slots[crate::index(s)];
        slot.state = SlotState::Settled;
        slot.settles += 1;
        slot.address = address;
        slot.result = result;
        slot.reads = copy_in(reads, alloc);
        if s != SURFACE {
            // Every fact is a made fact of this unit: checked above.
            slot.made = copy_in(facts, alloc);
        }
        if s == SURFACE {
            // The surface's maker rows are in hand: its bodies need no read to learn which items
            // it names. A kept surface's are read when a body would run ([`Driver::named`]). A
            // unit not asked keeps reading them when a maker is first demanded of it, as before.
            let unit = &self.units[crate::index(u)];
            if unit.bodies == Bodies::Asked && matches!(unit.maker_rows, MakerRows::Unread) {
                self.keep_makers(u, facts);
            }
            return self.after_surface(u);
        }
        // A slot past the unit's own items is a demanded maker ([`Driver::demand`]).
        if crate::index(s) > self.units[crate::index(u)].index.len() {
            return self.settled_demand(u, s, facts);
        }
        self.refresh_made(u);
        // Items waiting for this maker may start.
        let Ok(end) = u32::try_from(self.units[crate::index(u)].slots.len()) else {
            return self.fail(Failure::Misused("too many slots for a settled unit"));
        };
        for w in 1..end {
            if self.units[crate::index(u)].slots[crate::index(w)].state == SlotState::Waiting {
                self.try_start(u, w);
            }
        }
    }

    /// The unit's own made table now: the last manifest's rows of makers still in the unit and
    /// not yet settled (provisionally, until they settle), and the settled makers' own.
    ///
    /// A last row whose maker is gone from the unit's index is dropped: an item deleted, or
    /// every item of a unit whose bodies are not asked (its index is empty). A fresh build files
    /// no row for a maker it does not hold, so the table must not either; keeping the row is a
    /// made fact answered by a body that no longer runs (the stale rows of unit 1 after its
    /// bodies went from asked to not asked).
    fn refresh_made(&mut self, u: u32) {
        let unit = &mut self.units[crate::index(u)];
        let mut rows: Vec<(Fact, ContentId), A> = Vec::new_in(self.alloc);
        if let Some(last) = unit.last.as_ref() {
            for (fact, maker) in last.made.iter().zip(last.makers.iter()) {
                let pending = match unit.index.binary_search_by(|(item, _)| item.0.cmp(maker)) {
                    Ok(at) => unit.slots[crate::index(unit.index[at].1)].settles == 0,
                    Err(_) => planted(Plant::DemandedRowsFiled),
                };
                if pending {
                    rows.push((*fact, *maker));
                }
            }
        }
        for slot in unit.slots.iter().skip(1) {
            if slot.settles > 0 {
                rows.extend(slot.made.iter().map(|fact| (*fact, slot.item.0)));
            }
        }
        rows.sort_unstable_by_key(|(fact, maker)| (fact.id, *maker));
        // Temporary overlap is possible when a fact changes makers. Once every
        // slot has settled, there must be a unique maker to invalidate on edits.
        if unit.state == UnitState::Items && unit.slots.iter().all(|slot| matches!(slot.state, SlotState::Settled | SlotState::Kept)) {
            if let Some((first, _)) = record::adjacent(&rows).find(|(a, b)| a.0.id == b.0.id) {
                return self.fail(Failure::TwoDigests { unit: u, id: first.0.id });
            }
        }
        rows.dedup_by_key(|(fact, _)| fact.id);
        unit.made.clear();
        unit.makers.clear();
        for (fact, maker) in rows {
            unit.made.push(fact);
            unit.makers.push(maker);
        }
        unit.answer_epoch = STALE;
    }

    // ---- makers demanded of units not asked ----

    /// The facts of `ids`, read by slot `s` of unit `u`, that a unit not asked makes, each with
    /// that unit. A surface's reads of its own unit's made facts are none of them: its universe
    /// holds no table of its own unit, so it is answered `GONE` whether the unit is asked or not.
    fn unasked_reads(&self, u: u32, s: u32, ids: impl Iterator<Item = ContentId>) -> Vec<(u32, ContentId), A> {
        let mut out = Vec::new_in(self.alloc);
        for id in ids {
            let Ok(Route::Made(owner)) = record::route(&id) else { continue };
            let Ok(at) = self.unasked.binary_search_by_key(&owner, |&(owner, _)| owner) else { continue };
            let visible = self.units[crate::index(u)].own_universe.binary_search_by_key(&owner, |table| table.owner).is_ok();
            if visible && (s != SURFACE || self.unasked[at].1 != u) {
                out.push((self.unasked[at].1, id));
            }
        }
        out
    }

    /// Demands the maker of each of `reads` (facts units not asked make); whether every one is
    /// final now. `waiter` is woken by each that is not, and checks again then. All are demanded
    /// at once, so independent makers run side by side.
    fn gate(&mut self, waiter: Waiter, reads: &[(u32, ContentId)]) -> Result<bool, Failure> {
        let mut ready = true;
        for &(d, id) in reads {
            ready &= self.demand(d, id, waiter)?;
            if self.done() {
                return Ok(false);
            }
        }
        Ok(ready)
    }

    /// Demands the maker of fact `id` of unit `d`: whether its answer is final (its maker
    /// settled, or `d`'s surface has no maker row of its subject, so no body makes it and it is
    /// `absent` as a fresh build answers it). The maker is named by `d`'s surface: the maker
    /// row of the fact's subject ([`record::maker_row_of`], one binary search) holds the body's
    /// text id, and `d`'s keyed items its key (one more). Until `d`'s maker rows are read
    /// ([`Work::GetMakers`], once a request) the waiter waits for them. A maker not demanded
    /// yet becomes a slot of `d` past its files, examined by its key's shape trie like any
    /// item; one already demanded is shared.
    fn demand(&mut self, d: u32, id: ContentId, waiter: Waiter) -> Result<bool, Failure> {
        let Some(row) = record::maker_row_of(&id) else {
            return Err(Failure::Misused("a fact routed to a made table whose kind no body makes"));
        };
        let unit = self.units.get_mut(crate::index(d)).ok_or(Failure::Misused("a demand outside the plan"))?;
        if unit.state != UnitState::Complete {
            return Err(Failure::Misused("a made fact demanded of a unit not filed yet"));
        }
        if matches!(unit.maker_rows, MakerRows::Unread) {
            unit.maker_rows = MakerRows::Asked;
            self.ready.push_back(Work::GetMakers(d));
        }
        let MakerRows::Read(rows) = &unit.maker_rows else {
            if !self.loading.contains(&(d, waiter)) {
                self.loading.push((d, waiter));
            }
            return Ok(false);
        };
        let Ok(at) = rows.binary_search_by(|fact| fact.id.cmp(&row)) else {
            return Ok(true);
        };
        let text = StableId(rows.get(at).ok_or(Failure::Misused("a missing maker row"))?.digest);
        let Ok(at) = unit.text_items.binary_search_by(|(item, _)| item.cmp(&text)) else {
            return Err(Failure::MakerNotKeyed { unit: d, item: text });
        };
        let &(item, key) = unit.text_items.get(at).ok_or(Failure::MakerNotKeyed { unit: d, item: text })?;
        let by = |demand: &Demand<A>| (demand.unit, demand.item);
        if let Err(at) = self.demands.binary_search_by_key(&(d, item), by) {
            let alloc = self.alloc;
            let s = ordinal(unit.slots.len())?;
            if s == u32::MAX {
                return Err(Failure::Misused("too many demanded slots"));
            }
            // A unit not asked is checked by no request: its body is made for its MIR and the
            // facts it makes alone, under the key that says so.
            let mut slot = new_slot(item, Steps::Mir.key(key, item).id(), u32::MAX, alloc);
            slot.steps = Steps::Mir;
            slot.examined = true;
            slot.state = SlotState::Waiting;
            unit.slots.push(slot);
            self.demands.insert(at, Demand { unit: d, item, slot: s, waiters: Vec::new_in(alloc) });
            self.try_start(d, s);
            if self.done() {
                return Ok(false);
            }
        }
        let Ok(k) = self.demands.binary_search_by_key(&(d, item), by) else {
            return Err(Failure::Misused("a demand lost as it was made"));
        };
        let demand = self.demands.get(k).ok_or(Failure::Misused("a demand lost as it was made"))?;
        let slot = demand.slot;
        let state = self.units.get(crate::index(d)).and_then(|unit| unit.slots.get(crate::index(slot)))
            .ok_or(Failure::Misused("a demand outside its unit"))?.state;
        if state == SlotState::Settled {
            return Ok(true);
        }
        if state == SlotState::Failed {
            let Some((_, why)) = self.failures.iter().find(|(at, _)| *at == (d, slot)) else {
                return Err(Failure::Misused("a failed demand without a cause"));
            };
            self.failed_waiters.push((waiter, why.clone()));
            return Ok(false);
        }
        if let Some(at) = waiter.slot().filter(|&at| self.reaches(k, at)) {
            let mut items = Vec::with_capacity_in(2, Global);
            items.push(item);
            let waiting = self.units.get(crate::index(at.0)).and_then(|unit| unit.slots.get(crate::index(at.1)))
                .ok_or(Failure::Misused("a waiter outside its unit"))?;
            items.push(waiting.item);
            return Err(Failure::MadeCycle { unit: d, items });
        }
        let demand = self.demands.get_mut(k).ok_or(Failure::Misused("a demand lost as it was made"))?;
        if !demand.waiters.contains(&waiter) {
            demand.waiters.push(waiter);
        }
        Ok(false)
    }

    /// Whether demand `from`'s maker is slot `to`, or waits, through other demanded makers, on
    /// slot `to`: a cycle if `to` waited on `from`. Bounded: each demand is visited once.
    fn reaches(&self, from: usize, to: (u32, u32)) -> bool {
        let mut seen = Vec::with_capacity_in(self.demands.len(), self.alloc);
        seen.resize(self.demands.len(), false);
        let mut stack = Vec::new_in(self.alloc);
        stack.push(from);
        while let Some(k) = stack.pop() {
            if seen[k] {
                continue;
            }
            seen[k] = true;
            let at = (self.demands[k].unit, self.demands[k].slot);
            if at == to {
                return true;
            }
            // What `at` waits on: every demand whose waiters name it.
            for (e, demand) in self.demands.iter().enumerate() {
                if !seen[e] && demand.waiters.iter().any(|waiter| waiter.slot() == Some(at)) {
                    stack.push(e);
                }
            }
        }
        false
    }

    /// A demanded maker (slot `s` of unit `u`, not asked) settled with `facts`: they join the
    /// request's demanded table, and what waited on it is resumed.
    fn settled_demand(&mut self, u: u32, s: u32, facts: &[Fact]) {
        let item = self.units[crate::index(u)].slots[crate::index(s)].item;
        let by = |demand: &Demand<A>| (demand.unit, demand.item);
        let Ok(k) = self.demands.binary_search_by_key(&(u, item), by) else {
            return self.fail(Failure::Misused("a body of a unit not asked settled with no demand of it"));
        };
        if !facts.is_empty() {
            if let Some(fact) = facts.iter().find(|fact| self.demanded.binary_search_by_key(&fact.id, |row| row.id).is_ok()) {
                return self.fail(Failure::TwoDigests { unit: u, id: fact.id });
            }
            self.demanded.extend_from_slice(facts);
            self.demanded.sort_unstable_by_key(|fact| fact.id);
            self.demand_epoch += 1;
        }
        let waiters = core::mem::replace(&mut self.demands[k].waiters, Vec::new_in(self.alloc));
        self.resume(&waiters);
    }

    /// Resumes each of `waiters`, which waited for a demanded maker or a unit's maker rows: each
    /// asks its gate again ([`Driver::gate`]), and waits again for what is still not final. A
    /// waiter that went on since (its rows asked, its probe asked, its record settled) is
    /// passed. Then the waiters' units may quiesce: `give` goes on with the answered work's
    /// unit only.
    fn resume(&mut self, waiters: &[Waiter]) {
        for &waiter in waiters.iter() {
            if self.done() {
                return;
            }
            match waiter {
                Waiter::Rows(r) => {
                    if self.units[crate::index(r)].rows_gated {
                        self.ask_rows(r);
                    }
                }
                Waiter::Probe(r, w) => {
                    if self.units[crate::index(r)].slots[crate::index(w)].state == SlotState::Demanding
                        && self.units[crate::index(r)].slots[crate::index(w)].gated.is_none()
                    {
                        self.ask_probe(r, w);
                    }
                }
                Waiter::Settle(r, w) => {
                    if let Some((address, bytes)) = self.units[crate::index(r)].slots[crate::index(w)].gated.take() {
                        self.settle(r, w, address, &bytes);
                    }
                }
                Waiter::Plan(p, i) => self.plan_resumed(p, i),
                Waiter::Naming(r, w) => {
                    if self.units[crate::index(r)].slots[crate::index(w)].state == SlotState::Naming {
                        self.units[crate::index(r)].slots[crate::index(w)].state = SlotState::Waiting;
                        self.try_start(r, w);
                    }
                }
            }
        }
        for &waiter in waiters.iter() {
            if self.done() {
                return;
            }
            match waiter.unit() {
                NO_UNIT => self.program_progress(),
                u => self.progress(u),
            }
        }
    }

    /// Keeps unit `d`'s maker rows for the request from its surface's `facts` (sorted by id),
    /// with the text ids they name. Floor: one pass over the facts, one sort of the makers.
    fn keep_makers(&mut self, d: u32, facts: &[Fact]) {
        let alloc = self.alloc;
        let mut rows = Vec::new_in(alloc);
        rows.extend(facts.iter().filter(|fact| record::kind_of(&fact.id) == Some(record::FactKind::Maker)).copied());
        let mut named = Vec::with_capacity_in(rows.len(), alloc);
        named.extend(rows.iter().map(|row: &Fact| StableId(row.digest)));
        named.sort_unstable();
        named.dedup();
        let unit = &mut self.units[crate::index(d)];
        unit.maker_rows = MakerRows::Read(rows);
        unit.named = named;
    }

    /// The surface record of unit `d` read for its maker rows: they are kept for the request,
    /// with the text ids they name, and what waited on them is resumed. The record is the one `d`'s table names
    /// (its address checked); a record the store does not hold, or that does not open, fails
    /// by name: a demanded fact must not be answered `absent` for want of a read.
    fn got_makers(&mut self, d: u32, record: Option<&[u8]>) {
        let alloc = self.alloc;
        let Some((_, _, address)) = self.get_of(Work::GetMakers(d)) else {
            return self.fail(Failure::Misused("maker rows read of a unit with no surface"));
        };
        let Some(bytes) = record else {
            let what = "the surface record of a unit, which its table names, read for its maker rows: the store does not hold it";
            return self.fail(Failure::Store(StoreFault { what }));
        };
        let surface = self.units[crate::index(d)].surface_key;
        let facts = match read_slot(SURFACE, surface.id(), bytes).and_then(|(at, root)| {
            if at != address {
                return Err(RecordError::Address { found: at, wanted: address });
            }
            root.facts.follow(bytes).map_err(RecordError::Format)
        }) {
            Ok(facts) => facts,
            Err(why) => return self.fail(Failure::Record { tag: Surface::TAG, key: address, why }),
        };
        if let Err(why) = validate_rows(d, self.units[crate::index(d)].owner, SURFACE, SURFACE_ITEM, facts) {
            return self.fail(why);
        }
        self.keep_makers(d, facts);
        let mut waiters = Vec::new_in(alloc);
        self.loading.retain(|&(unit, waiter)| {
            if unit == d {
                waiters.push(waiter);
            }
            unit != d
        });
        self.resume(&waiters);
    }

    /// Slot `s` of unit `u` read a demanded fact as another answer than its maker gave (it ran
    /// before the maker settled): examined again from its shape, answered now.
    fn redo_demanded(&mut self, u: u32, s: u32, address: ContentId, reads: &[Fact]) {
        let alloc = self.alloc;
        let slot = &mut self.units[crate::index(u)].slots[crate::index(s)];
        if slot.redos >= SETTLES_MOST {
            let mut items = Vec::with_capacity_in(1, Global);
            items.push(slot.item);
            return self.fail(Failure::MadeCycle { unit: u, items });
        }
        slot.redos += 1;
        let mut shape = Vec::with_capacity_in(reads.len(), alloc);
        shape.extend(reads.iter().map(|read| read.id));
        slot.old = Some(OldEntry { address, shape });
        slot.holds = None;
        slot.examined = true;
        slot.parked = false;
        slot.released = false;
        slot.state = SlotState::Waiting;
        self.ran.redone += 1;
        self.try_start(u, s);
    }

    /// Asks unit `u`'s dictionary rows, once every fact of them a unit not asked makes is final.
    fn ask_rows(&mut self, u: u32) {
        if !self.unasked.is_empty() && !planted(Plant::DemandAnsweredAbsent) {
            // The rows are no slot's: `u32::MAX` is none.
            let reads = self.unasked_reads(u, u32::MAX, self.units[crate::index(u)].asked_ids.iter().copied());
            if !reads.is_empty() {
                match self.gate(Waiter::Rows(u), &reads) {
                    Err(why) => return self.fail(why),
                    Ok(false) => {
                        self.units[crate::index(u)].rows_gated = true;
                        return;
                    }
                    Ok(true) => {}
                }
            }
        }
        if self.done() {
            return;
        }
        self.units[crate::index(u)].rows_gated = false;
        self.ready.push_back(Work::Rows(u));
    }

    /// After every event of unit `u`: starts what can start, releases a stall on makers, and
    /// when nothing of the unit is in flight, settles what its made facts moved, then files it.
    fn progress(&mut self, u: u32) {
        if self.done() {
            return;
        }
        let state = self.units[crate::index(u)].state;
        if state == UnitState::Chunks || state == UnitState::Items {
            let asked = self.units[crate::index(u)].chunks.iter().any(|chunk| matches!(chunk, ChunkState::Asked | ChunkState::Wanted));
            if asked {
                return;
            }
            if state == UnitState::Chunks {
                self.map_files(u);
            }
            self.walk(u);
        } else {
            return;
        }
        if self.done() {
            return;
        }
        let unit = &self.units[crate::index(u)];
        let busy = unit.slots.iter().any(|slot| {
            matches!(
                slot.state,
                SlotState::Asking
                    | SlotState::Getting
                    | SlotState::Walking
                    | SlotState::Held
                    | SlotState::Running
                    | SlotState::Putting
                    | SlotState::Demanding
                    | SlotState::Naming
            )
        });
        if busy {
            return;
        }
        if let Some(w) = unit.slots.iter().position(|slot| slot.state == SlotState::Waiting) {
            // Every waiting item waits for a maker that waits too: the lowest goes first.
            let Ok(s) = u32::try_from(w) else {
                return self.fail(Failure::Misused("a waiting slot exceeds the unit index"));
            };
            self.units[crate::index(u)].slots[w].released = true;
            return self.try_start(u, s);
        }
        self.quiesce(u);
    }

    /// Nothing of the unit in flight: its made facts are final for what settled. Readers they
    /// moved are examined; when none is, the unit is filed.
    fn quiesce(&mut self, u: u32) {
        // A body of the unit failed, and nothing of it is out: the unit files nothing, and what
        // depends on it is blocked; the failure is already recorded.
        if self.units[crate::index(u)].slots.iter().any(|slot| slot.state == SlotState::Failed) {
            return self.block(u);
        }
        self.refresh_made(u);
        if self.done() {
            return;
        }
        let alloc = self.alloc;
        // The rows of the unit's own made facts, now, against the last manifest's.
        {
            let unit = &mut self.units[crate::index(u)];
            if let Some(last) = unit.last.as_ref() {
                for (row, fact) in last.dictionary.iter().enumerate() {
                    let id = fact.id;
                    if record::route(&id) != Ok(Route::Made(unit.owner)) {
                        continue;
                    }
                    let now = made_answer(&unit.made, &id);
                    let (Some(digest), Some(changed)) = (unit.now.get_mut(row), unit.changed.get_mut(row)) else {
                        return self.fail(Failure::Misused("a made row outside the last dictionary"));
                    };
                    if now == *digest {
                        continue;
                    }
                    *digest = now;
                    *changed = true;
                    unit.walks.push(id);
                    let Some(readers) = last.readers(row) else {
                        return self.fail(Failure::Misused("a missing manifest posting list"));
                    };
                    for &chunk in readers {
                        if crate::index(chunk) < last.files.len() {
                            want(&mut unit.chunks, chunk);
                        }
                    }
                }
            }
        }
        if !self.units[crate::index(u)].walks.is_empty() {
            self.request_chunks(u);
            if self.units[crate::index(u)].chunks.iter().any(|chunk| matches!(chunk, ChunkState::Asked)) {
                return;
            }
            self.walk(u);
            if self.units[crate::index(u)].slots.iter().any(|slot| slot.state != SlotState::Settled && slot.state != SlotState::Kept) {
                return self.release_parked(u);
            }
        }
        // Readers examined in this request against the made table now.
        if !planted(Plant::MakerAfterReader) {
            let mut redo = Vec::new_in(alloc);
            {
                let unit = &self.units[crate::index(u)];
                for (s, slot) in unit.slots.iter().enumerate().skip(1) {
                    if slot.state != SlotState::Settled || !slot.examined {
                        continue;
                    }
                    let stale = slot.reads.iter().any(|read| {
                        record::route(&read.id) == Ok(Route::Made(unit.owner)) && read.digest != made_answer(&unit.made, &read.id)
                    });
                    if stale {
                        let Ok(s) = u32::try_from(s) else {
                            return self.fail(Failure::Misused("a stale slot exceeds the unit index"));
                        };
                        redo.push(s);
                    }
                }
            }
            if !redo.is_empty() {
                let unit = &mut self.units[crate::index(u)];
                if redo.iter().any(|&s| unit.slots[crate::index(s)].settles >= SETTLES_MOST) {
                    let mut items = Vec::with_capacity_in(redo.len(), Global);
                    items.extend(redo.iter().map(|&s| unit.slots[crate::index(s)].item));
                    return self.fail(Failure::MadeCycle { unit: u, items });
                }
                if let Err(why) = add_count(&mut self.ran.redone, redo.len()) {
                    return self.fail(why);
                }
                for &s in redo.iter() {
                    let slot = &mut unit.slots[crate::index(s)];
                    let mut shape = Vec::with_capacity_in(slot.reads.len(), alloc);
                    shape.extend(slot.reads.iter().map(|read| read.id));
                    slot.old = Some(OldEntry { address: slot.address, shape });
                    slot.holds = None;
                }
                self.examine_all(u, &redo);
                // All redone slots can park on each other. No new answer would
                // then drive progress to release the first waiter.
                return self.release_parked(u);
            }
        }
        // The old chunks of every file to rebuild.
        {
            let unit = &mut self.units[crate::index(u)];
            for (file, &old) in unit.files.iter().zip(&unit.old_of) {
                let Some(o) = old else { continue };
                let Some(items) = file_slots(file).and_then(|range| unit.slots.get(range)) else {
                    return self.fail(Failure::Misused("file items outside their unit"));
                };
                if items.iter().any(|slot| slot.examined) {
                    want(&mut unit.chunks, o);
                }
            }
        }
        self.request_chunks(u);
        if self.units[crate::index(u)].chunks.iter().any(|chunk| matches!(chunk, ChunkState::Asked)) {
            return;
        }
        // A file whose old chunk is not in the store: its items are found by address instead.
        let mut gone = Vec::new_in(alloc);
        {
            let unit = &self.units[crate::index(u)];
            for (file, &old) in unit.files.iter().zip(&unit.old_of) {
                let Some(o) = old else { continue };
                if !matches!(unit.chunks.get(crate::index(o)), Some(ChunkState::Gone)) {
                    continue;
                }
                let Some(range) = file_slots(file) else {
                    return self.fail(Failure::Misused("file items outside their unit"));
                };
                for at in range {
                    let (Some(slot), Ok(s)) = (unit.slots.get(at), u32::try_from(at)) else {
                        return self.fail(Failure::Misused("file items outside their unit"));
                    };
                    if !slot.examined {
                        gone.push(s);
                    }
                }
            }
        }
        if !gone.is_empty() {
            self.examine_all(u, &gone);
            // Silent items settle synchronously. If all did, no later effect
            // will call progress to file the replacement chunk.
            if self.done() {
                return;
            }
            if gone.iter().any(|&s| self.units[crate::index(u)].slots[crate::index(s)].state != SlotState::Settled) {
                return self.release_parked(u);
            }
        }
        self.write(u);
    }

    fn release_parked(&mut self, u: u32) {
        let slots = &self.units[crate::index(u)].slots;
        if slots.iter().all(|slot| matches!(slot.state, SlotState::Waiting | SlotState::Settled | SlotState::Kept)) {
            if let Some(w) = slots.iter().position(|slot| slot.state == SlotState::Waiting) {
                let Ok(s) = u32::try_from(w) else {
                    return self.fail(Failure::Misused("a waiting slot exceeds the unit index"));
                };
                self.units[crate::index(u)].slots[w].released = true;
                self.try_start(u, s);
            }
        }
    }

    // ---- filing a unit ----

    fn write(&mut self, u: u32) {
        let alloc = self.alloc;
        let deps_uds = {
            let deps = &self.units[crate::index(u)].deps;
            let mut uds = Vec::with_capacity_in(deps.len() + 1, alloc);
            // Even an empty table answers differently from a missing owner.
            uds.push(owner_key(self.units[crate::index(u)].owner));
            uds.extend(deps.iter().map(|&dep| self.units[crate::index(dep)].universe.unwrap_or(ZERO)));
            uds
        };
        let unit = &mut self.units[crate::index(u)];
        unit.state = UnitState::Writing;
        let examined = unit.slots.iter().any(|slot| slot.examined);
        let stands = match unit.last.as_ref() {
            Some(last) => {
                !examined && unit.surface_kept && last.text == unit.text.id() && !unit.changed.iter().any(|changed| *changed)
            }
            None => false,
        };
        let (manifest, surface, surface_result, made_digest) = if let (true, Some(last)) = (stands, unit.last.as_ref()) {
            self.ran.stood += 1;
            unit.chunk_out.clear();
            (last.address, last.surface, last.surface_result, record::table_digest(&last.made))
        } else {
            match build_manifest(u, unit, alloc) {
                Ok((key, bytes)) => {
                    self.ran.manifests += 1;
                    if let Err(why) = add_count(&mut self.ran.chunks, unit.chunk_out.iter().filter(|(_, bytes)| bytes.is_some()).count()) {
                        return self.fail(why);
                    }
                    unit.manifest_out = Some(Aligned::copy_from(&bytes));
                    let slot = &unit.slots[crate::index(SURFACE)];
                    (key, slot.address, slot.result, record::table_digest(&unit.made))
                }
                Err(why) => return self.fail(why),
            }
        };
        // A unit not asked files no made table, yet its bodies' facts are demanded by readers:
        // its universe covers its text in the made table's place, so a reader's mark moves with
        // any edit of a maker it may have demanded (rule keys-cover-every-input). Units not
        // asked are not edited in the edit loop (std, registry dependencies): the coarse key
        // costs nothing there.
        let made_digest = match unit.bodies {
            Bodies::Asked => made_digest,
            Bodies::NotAsked => ContentId::of("blaze-keyed made table, bodies not asked", &unit.text.id().0),
        };
        let universe = record::universe(surface_result, made_digest, &deps_uds);
        let mark = unit.mark;
        let mark_bytes = record::write_mark(&mark, manifest.id(), surface, universe, alloc);
        if unit.audit_mark.take().is_some_and(|found| *found != mark_bytes[..]) {
            return self.fail(Failure::Audit { tag: Mark::TAG, address: mark.id(), first: First::Payload });
        }
        unit.manifest = Some(manifest);
        unit.universe = Some(universe);
        unit.surface_result = surface_result;
        set_own_surface(unit, Key::from_id(surface));
        unit.mark_out = Some(Aligned::copy_from(&mark_bytes));
        unit.filing = Filing::Chunks;
        self.file_unit(u);
    }

    /// Files the unit's moved chunks, then its root, then its mark, each stage after the last
    /// is in the store (all at once under the planted bug).
    fn file_unit(&mut self, u: u32) {
        let early = planted(Plant::ManifestBeforeRecords);
        let unit = &mut self.units[crate::index(u)];
        loop {
            match unit.filing {
                Filing::Chunks => {
                    for (f, (_, bytes)) in (0..u32::MAX).zip(unit.chunk_out.iter()) {
                        if bytes.is_some() {
                            unit.puts += 1;
                            self.ready.push_back(Work::PutChunk(u, f));
                        }
                    }
                    unit.filing = Filing::Root;
                    if unit.puts > 0 && !early {
                        return;
                    }
                }
                Filing::Root => {
                    if unit.manifest_out.is_some() {
                        unit.puts += 1;
                        self.ready.push_back(Work::PutManifest(u));
                    }
                    unit.filing = Filing::Mark;
                    if unit.puts > 0 && !early {
                        return;
                    }
                }
                Filing::Mark => {
                    if unit.mark_out.is_some() {
                        unit.puts += 1;
                        self.ready.push_back(Work::PutMark(u));
                        return;
                    }
                    return self.unit_complete(u);
                }
            }
        }
    }

    fn unit_put(&mut self, u: u32, work: Work, put: Result<Put, StoreFault>) {
        let (tag, key) = {
            let unit = &self.units[crate::index(u)];
            if let Work::PutChunk(_, f) = work {
                let Some((key, _)) = unit.chunk_out.get(crate::index(f)) else {
                    return self.fail(Failure::Misused("a chunk put outside its unit"));
                };
                (UnitChunk::TAG, key.id())
            } else if let Work::PutManifest(_) = work {
                (UnitManifest::TAG, unit.manifest.map_or(ZERO, |key| key.id()))
            } else {
                (Mark::TAG, unit.mark.id())
            }
        };
        match put {
            Err(fault) => return self.fail(Failure::Store(fault)),
            Ok(Put::Other) => return self.fail(Failure::TwoValues { tag, key }),
            Ok(_) => {}
        }
        let unit = &mut self.units[crate::index(u)];
        let Some(remaining) = unit.puts.checked_sub(1) else {
            return self.fail(Failure::Misused("a put answer with no outstanding put"));
        };
        unit.puts = remaining;
        if work == Work::PutMark(u) {
            let Some(bytes) = unit.mark_out.take() else {
                return self.fail(Failure::Misused("a mark put with no bytes held"));
            };
            let hit = match proof::hit(self.snap, unit.mark, &bytes) {
                Ok(hit) => hit,
                Err(why) => return self.fail(Failure::Record { tag, key, why }),
            };
            self.memo.keep(u, &hit);
            unit.mark_holds = Some(hit.holds());
            return self.unit_complete(u);
        }
        if unit.puts == 0 {
            self.file_unit(u);
        }
    }

    fn unit_complete(&mut self, u: u32) {
        let alloc = self.alloc;
        let unit = &mut self.units[crate::index(u)];
        if unit.state == UnitState::Complete {
            return;
        }
        unit.state = UnitState::Complete;
        let Some(manifest) = unit.manifest else {
            return self.fail(Failure::Misused("a unit complete with no manifest"));
        };
        let surface = unit.own_universe.iter().find(|table| table.owner == unit.owner).and_then(|table| table.surface);
        // A unit not asked is read with no manifest: its made facts are the demanded ones each
        // effect carries ([`Unit::made_for`]), never its manifest's empty table.
        let manifest_ref = match unit.bodies {
            Bodies::Asked => Some(manifest),
            Bodies::NotAsked => None,
        };
        let own = TableRef { unit: u, owner: unit.owner, surface, manifest: manifest_ref };
        let mut closure = copy_in(&unit.deps_universe, alloc);
        closure.push(own);
        closure.sort_by_key(|table| table.owner);
        unit.closure = closure;
        let (Some(output), Some(dependents)) = (self.manifests.get_mut(crate::index(u)), self.dependents.get(crate::index(u))) else {
            return self.fail(Failure::Misused("a completed unit outside the plan"));
        };
        *output = manifest;
        self.complete += 1;
        for &dependent in dependents {
            let Some(next) = self.units.get_mut(crate::index(dependent)) else {
                return self.fail(Failure::Misused("a dependent outside the plan"));
            };
            let Some(waiting) = next.waiting.checked_sub(1) else {
                return self.fail(Failure::Misused("a dependent with no outstanding dependency"));
            };
            next.waiting = waiting;
            // A dependent blocked by another failed dependency is never keyed.
            if waiting == 0 && next.state == UnitState::Waiting {
                next.state = UnitState::Keying;
                self.runs.push_back(Work::Key(dependent));
            }
        }
        self.units_ended();
    }

    /// When every unit is complete or failed: the programs, or, with none, the certificate's
    /// filing; with a failure, the request's end, carrying every failure.
    fn units_ended(&mut self) {
        if crate::index(self.complete + self.failed_units) != self.units.len() {
            return;
        }
        if !self.failures.is_empty() {
            return self.end_failed();
        }
        if !self.progs.is_empty() {
            return self.programs_start();
        }
        self.phase = Phase::Filing;
        self.ready.push_back(Work::Reads);
    }

    /// The request ends with its failures: the first, in the order of what failed, is the
    /// outcome's; [`Driver::failures`] gives all. Units that completed filed their records and
    /// marks; nothing certifies the request.
    fn end_failed(&mut self) {
        self.failures.sort_by_key(|(at, _)| *at);
        let Some((_, why)) = self.failures.first() else {
            return self.fail(Failure::Misused("a failed request without a cause"));
        };
        let why = why.clone();
        let ran = self.ran;
        self.finish(Outcome::Failed { ran, why });
    }

    /// Records a failure of the task at `at` (unit, item; programs past the units).
    fn failed_at(&mut self, at: (u32, u32), why: Failure) {
        if planted(Plant::FailureStopsAll) {
            return self.fail(why);
        }
        self.failures.push((at, why));
    }

    /// Unit `u` failed (its task at slot `s`, or [`SURFACE`] for its key or surface): nothing of
    /// it is filed, and every unit that depends on it, at any depth, is blocked (never keyed).
    fn unit_failed(&mut self, u: u32, s: u32, why: Failure) {
        self.failed_at((u, s), why);
        self.block(u);
    }

    /// Unit `u` and every unit depending on it, at any depth, fail with no failure of their own:
    /// one of `u`'s tasks already gave it.
    fn block(&mut self, u: u32) {
        if self.done() {
            return;
        }
        let mut stack = Vec::new_in(self.alloc);
        stack.push(u);
        while let Some(f) = stack.pop() {
            let unit = &mut self.units[crate::index(f)];
            if unit.state == UnitState::Failed || unit.state == UnitState::Complete {
                continue;
            }
            unit.state = UnitState::Failed;
            self.failed_units += 1;
            stack.extend(self.dependents[crate::index(f)].iter().copied());
        }
        self.units_ended();
    }

    /// Slot `s` of unit `u` failed its task: a surface fails its unit at once; a body fails its
    /// unit when the unit quiesces, its other items going on; a demanded maker fails what
    /// waited on it.
    fn slot_failed(&mut self, u: u32, s: u32, why: Failure) {
        self.units[crate::index(u)].slots[crate::index(s)].state = SlotState::Failed;
        if s == SURFACE {
            return self.unit_failed(u, s, why);
        }
        if crate::index(s) <= self.units[crate::index(u)].index.len() {
            return self.failed_at((u, s), why);
        }
        let item = self.units[crate::index(u)].slots[crate::index(s)].item;
        let by = |demand: &Demand<A>| (demand.unit, demand.item);
        let Ok(k) = self.demands.binary_search_by_key(&(u, item), by) else {
            return self.fail(Failure::Misused("a demanded maker failed with no demand of it"));
        };
        self.failed_at((u, s), why.clone());
        let waiters = &mut self.demands[k].waiters;
        for &waiter in waiters.iter() {
            self.failed_waiters.push((waiter, why.clone()));
        }
        waiters.clear();
    }

    fn fail_waiter(&mut self, waiter: Waiter, why: Failure) {
        match waiter {
            Waiter::Rows(r) => {
                if self.units[crate::index(r)].rows_gated {
                    self.units[crate::index(r)].rows_gated = false;
                    self.unit_failed(r, SURFACE, why);
                }
            }
            Waiter::Probe(r, w) | Waiter::Settle(r, w) | Waiter::Naming(r, w) => {
                let slot = &mut self.units[crate::index(r)].slots[crate::index(w)];
                if slot.state != SlotState::Failed {
                    slot.gated = None;
                    self.slot_failed(r, w, why);
                    self.progress(r);
                }
            }
            Waiter::Plan(p, i) => {
                self.plan_failed(p, i, why);
                self.program_progress();
            }
        }
    }
}

fn new_slot<'s, A: Allocator + Copy>(item: StableId, key: ContentId, file: u32, alloc: A) -> Slot<'s, A> {
    Slot {
        item,
        key,
        steps: Steps::Checked,
        file,
        old: None,
        state: SlotState::Kept,
        examined: false,
        released: false,
        parked: false,
        settles: 0,
        probing: Probing::Old,
        probe: Vec::new_in(alloc),
        asked: ZERO,
        depth: 0,
        node: None,
        address: ZERO,
        result: ZERO,
        reads: Vec::new_in(alloc),
        made: Vec::new_in(alloc),
        bytes: None,
        node_bytes: None,
        audit: None,
        holds: None,
        gated: None,
        redos: 0,
    }
}

fn want<A: Allocator>(chunks: &mut [ChunkState<A>], o: u32) {
    if let Some(chunk @ ChunkState::Unread) = chunks.get_mut(crate::index(o)) {
        *chunk = ChunkState::Wanted;
    }
}

fn set_own_surface<A: Allocator>(unit: &mut Unit<'_, A>, surface: Key<Surface>) {
    let owner = unit.owner;
    if let Some(table) = unit.own_universe.iter_mut().find(|table| table.owner == owner) {
        table.surface = Some(surface);
    }
}

/// The answer now of an own made fact: its row, or its absence.
fn made_answer(made: &[Fact], id: &ContentId) -> ContentId {
    match made.binary_search_by(|fact| fact.id.cmp(id)) {
        Ok(at) => made[at].digest,
        Err(_) => record::absent(id),
    }
}

/// The stable table identity. Other files' edits cannot change a chunk's identity.
fn owner_key(owner: Owner) -> ContentId {
    ContentId::of("blaze-keyed table owner", &owner.0)
}

/// Slot zero belongs to the surface and is absent from file offsets.
fn file_slots(file: &FileItems) -> Option<core::ops::Range<usize>> {
    let start = file.at.checked_add(1)?;
    Some(crate::index(start)..crate::index(start.checked_add(file.len)?))
}

/// The keys digest of a file's slots, as [`record::keys_digest`] of its items.
fn slot_keys<A: Allocator>(slots: &[Slot<'_, A>]) -> ContentId {
    let mut hasher = blaze_ids::Hasher::new("blaze-keyed file keys");
    hasher.update(&crate::wide(slots.len()).to_le_bytes());
    for slot in slots {
        hasher.id(&slot.item.0).id(&slot.key);
    }
    hasher.finish()
}

fn ordinal(value: usize) -> Result<u32, Failure> {
    match u32::try_from(value) {
        Ok(index) => Ok(index),
        Err(_) => Err(Failure::Misused("an index exceeds the record format")),
    }
}

fn add_count(total: &mut u32, amount: usize) -> Result<(), Failure> {
    let overflow = || Failure::Misused("a driver count exceeds u32");
    let Ok(n) = u32::try_from(amount) else { return Err(overflow()) };
    *total = total.checked_add(n).ok_or_else(overflow)?;
    Ok(())
}

fn malformed(at: usize, what: &'static str) -> RecordError {
    // Report the first unrepresentable boundary for oversized input.
    RecordError::Malformed { at: u32::try_from(at).unwrap_or(u32::MAX), what }
}

/// The last manifest's root, checked and copied out: every index in its bounds.
fn read_last<A: Allocator + Copy>(hit: &proof::Hit<'_, '_, UnitManifest>, alloc: A) -> Result<Last<A>, RecordError> {
    let root: &ManifestRoot = hit.root();
    let bytes = hit.bytes();
    let address = hit.holds().key();
    let follow = |error| RecordError::Format(error);
    let files = root.files.follow(bytes).map_err(follow)?;
    let dictionary = root.dictionary.follow(bytes).map_err(follow)?;
    let readers = root.readers.follow(bytes).map_err(follow)?;
    let reader_at = root.reader_at.follow(bytes).map_err(follow)?;
    let surface_shape = root.surface_shape.follow(bytes).map_err(follow)?;
    let made = root.made.follow(bytes).map_err(follow)?;
    let makers = root.makers.follow(bytes).map_err(follow)?;
    record::sorted(dictionary)?;
    record::sorted(made)?;
    if let Some(at) = files.iter().position(|file| file.pad != 0) {
        return Err(malformed(at, "file padding"));
    }
    if files.len() > crate::index(u32::MAX) || dictionary.len() > crate::index(u32::MAX) || Some(reader_at.len()) != dictionary.len().checked_add(1) {
        return Err(malformed(reader_at.len(), "reader_at"));
    }
    if let Some(at) = record::adjacent(reader_at).position(|(a, b)| a > b) {
        return Err(malformed(at, "reader_at"));
    }
    if reader_at.first() != Some(&0) || reader_at.last().map_or(true, |&end| crate::index(end) != readers.len()) {
        return Err(malformed(dictionary.len(), "reader_at"));
    }
    if let Some(at) = readers.iter().position(|&chunk| crate::index(chunk) > files.len()) {
        return Err(malformed(at, "readers"));
    }
    if let Some(at) = surface_shape.iter().position(|&row| crate::index(row) >= dictionary.len()) {
        return Err(malformed(at, "surface_shape"));
    }
    // A surface read and its reverse posting must agree. Otherwise a moved
    // dependency can be missed even though every ordinal is in bounds.
    let mut surface_rows = surface_shape.iter().copied();
    for row in 0..dictionary.len() {
        let chunks = posting_row(reader_at, readers, row).ok_or_else(|| malformed(row, "readers"))?;
        if chunks.is_empty() || record::adjacent(chunks).any(|(a, b)| a >= b) {
            return Err(malformed(row, "readers"));
        }
        if chunks.last().copied().map(crate::index) == Some(files.len()) {
            let fact = dictionary.get(row).ok_or_else(|| malformed(row, "dictionary"))?;
            if surface_rows.next().map(crate::index) != Some(row) || !slot_readable(SURFACE, &fact.id) {
                return Err(malformed(row, "surface posting"));
            }
        }
    }
    if surface_rows.next().is_some() {
        return Err(malformed(surface_shape.len(), "surface posting"));
    }
    if makers.len() != made.len() {
        return Err(malformed(makers.len(), "makers"));
    }
    Ok(Last {
        address,
        text: root.key,
        surface_key: root.surface_key,
        surface: root.surface,
        surface_result: root.surface_result,
        files: copy_in(files, alloc),
        dictionary: copy_in(dictionary, alloc),
        readers: copy_in(readers, alloc),
        reader_at: copy_in(reader_at, alloc),
        surface_shape: copy_in(surface_shape, alloc),
        made: copy_in(made, alloc),
        makers: copy_in(makers, alloc),
    })
}

/// An old chunk, checked and copied out.
fn read_chunk<A: Allocator + Copy>(hit: &proof::Hit<'_, '_, UnitChunk>, alloc: A) -> Result<OldChunk<A>, RecordError> {
    let root: &ChunkRoot = hit.root();
    let bytes = hit.bytes();
    let follow = |error| RecordError::Format(error);
    let entries = root.entries.follow(bytes).map_err(follow)?;
    let shapes = root.shapes.follow(bytes).map_err(follow)?;
    let dictionary = root.dictionary.follow(bytes).map_err(follow)?;
    let postings = root.postings.follow(bytes).map_err(follow)?;
    let posting_at = root.posting_at.follow(bytes).map_err(follow)?;
    record::sorted_ids(dictionary)?;
    if let Some(at) = dictionary.iter().position(|id| table_route(id).is_err()) {
        return Err(malformed(at, "chunk dictionary"));
    }
    if let Some(at) = record::adjacent(entries).position(|(a, b)| a.item >= b.item) {
        let Ok(at) = u32::try_from(at + 1) else { return Err(malformed(at, "entries")) };
        return Err(RecordError::Unsorted { at });
    }
    if let Some(at) = entries.iter().position(|entry| {
        entry.tag != Body::TAG.0 || entry.pad != 0 || entry.pad2 != 0
            || (entry.address == record::SILENT && (entry.result != record::SILENT || entry.shape_len != 0))
            || entry.shape_at.checked_add(entry.shape_len).map_or(true, |end| crate::index(end) > shapes.len())
    }) {
        return Err(malformed(at, "entries"));
    }
    if let Some(at) = shapes.iter().position(|&ord| crate::index(ord) >= dictionary.len()) {
        return Err(malformed(at, "shapes"));
    }
    if Some(posting_at.len()) != dictionary.len().checked_add(1) || record::adjacent(posting_at).any(|(a, b)| a > b) {
        return Err(malformed(posting_at.len(), "posting_at"));
    }
    if posting_at.first() != Some(&0) || posting_at.last().map_or(true, |&end| crate::index(end) != postings.len()) {
        return Err(malformed(dictionary.len(), "posting_at"));
    }
    if let Some(at) = postings.iter().position(|&entry| crate::index(entry) >= entries.len()) {
        return Err(malformed(at, "postings"));
    }
    // The inverted index must cover every read. With strictly increasing
    // ordinals per entry and readers per row, containment plus equal counts
    // proves equality without rebuilding the index.
    let mut next = 0usize;
    for (at, entry) in entries.iter().enumerate() {
        if crate::index(entry.shape_at) != next {
            return Err(malformed(at, "shape_at"));
        }
        let end = next.checked_add(crate::index(entry.shape_len)).ok_or_else(|| malformed(at, "shape_len"))?;
        let shape = shapes.get(next..end).ok_or_else(|| malformed(at, "shape_len"))?;
        if record::adjacent(shape).any(|(a, b)| a >= b) {
            return Err(malformed(at, "shape order"));
        }
        next = end;
    }
    if next != shapes.len() || postings.len() != shapes.len() {
        return Err(malformed(next, "posting coverage"));
    }
    for row in 0..dictionary.len() {
        let readers = posting_row(posting_at, postings, row).ok_or_else(|| malformed(row, "postings"))?;
        let Ok(ord) = u32::try_from(row) else { return Err(malformed(row, "posting_at")) };
        if record::adjacent(readers).any(|(a, b)| a >= b) {
            return Err(malformed(row, "posting order"));
        }
        for &reader in readers {
            let entry = entries.get(crate::index(reader)).ok_or_else(|| malformed(row, "postings"))?;
            let start = crate::index(entry.shape_at);
            let end = start.checked_add(crate::index(entry.shape_len)).ok_or_else(|| malformed(row, "shape_len"))?;
            let shape = shapes.get(start..end).ok_or_else(|| malformed(row, "shape_len"))?;
            if shape.binary_search(&ord).is_err() {
                return Err(malformed(row, "posting mismatch"));
            }
        }
    }
    Ok(OldChunk {
        entries: copy_in(entries, alloc),
        shapes: copy_in(shapes, alloc),
        dictionary: copy_in(dictionary, alloc),
        postings: copy_in(postings, alloc),
        posting_at: copy_in(posting_at, alloc),
    })
}

/// One entry being filed: its item's identity and the ids of its shape.
struct NewEntry<A: Allocator> {
    entry: Entry,
    shape: Vec<ContentId, A>,
}

/// A chunk of `entries`: its dictionary of every id the entries' shapes ask, their shapes as
/// ordinals, and the postings. Floor: one sort of the ids, one pass.
fn build_chunk<A: Allocator + Copy>(unit: ContentId, file: ContentId, entries: &mut [NewEntry<A>], alloc: A) -> Result<(Key<UnitChunk>, Vec<u8, A>), Failure> {
    let mut dictionary = Vec::new_in(alloc);
    for entry in entries.iter() {
        if entry.shape.len() > crate::index(u32::MAX) - dictionary.len() {
            return Err(Failure::Misused("a chunk's shapes exceed its offset range"));
        }
        dictionary.extend_from_slice(&entry.shape);
    }
    dictionary.sort_unstable();
    dictionary.dedup();
    if planted(Plant::DictionaryMissesFact) {
        dictionary.pop();
    }
    let mut shapes = Vec::new_in(alloc);
    let mut rows = Vec::with_capacity_in(entries.len(), alloc);
    let mut readers: Vec<(u32, u32), A> = Vec::new_in(alloc);
    for (e, entry) in entries.iter_mut().enumerate() {
        let at = ordinal(shapes.len())?;
        for id in entry.shape.iter() {
            if let Ok(ord) = dictionary.binary_search(id) {
                let ord = ordinal(ord)?;
                shapes.push(ord);
                readers.push((ord, ordinal(e)?));
            }
        }
        entry.entry.shape_at = at;
        entry.entry.shape_len = ordinal(shapes.len())? - at;
        rows.push(entry.entry);
    }
    readers.sort_unstable();
    let mut postings = Vec::with_capacity_in(readers.len(), alloc);
    let mut posting_at = Vec::with_capacity_in(dictionary.len() + 1, alloc);
    let mut readers = readers.into_iter().peekable();
    for k in 0..ordinal(dictionary.len())? {
        posting_at.push(ordinal(postings.len())?);
        while let Some((_, reader)) = readers.next_if(|&(ord, _)| ord == k) {
            postings.push(reader);
        }
    }
    posting_at.push(ordinal(postings.len())?);
    let parts = ChunkParts { unit, file, entries: &rows, shapes: &shapes, dictionary: &dictionary, postings: &postings, posting_at: &posting_at };
    record::write_chunk(&parts, alloc).map_err(|why| Failure::Record { tag: UnitChunk::TAG, key: file, why })
}

/// The digest now of fact `id` as a kept item read it: its row of the last dictionary.
fn kept_digest<A: Allocator>(unit: &Unit<'_, A>, id: &ContentId) -> Option<ContentId> {
    let last = unit.last.as_ref()?;
    unit.now.get(last.row(id)?).copied()
}

/// The unit's chunks (each reused when nothing in its file moved, else rebuilt) and its root:
/// `unit.chunk_out` is filled, and the root's address and bytes returned.
fn build_manifest<A: Allocator + Copy>(u: u32, unit: &mut Unit<'_, A>, alloc: A) -> Result<(Key<UnitManifest>, Vec<u8, A>), Failure> {
    let n = unit.files.len();
    let unit_id = owner_key(unit.owner);
    let mut files = Vec::with_capacity_in(n, alloc);
    // (id, digest, reader): every fact a record of the unit read, by the chunk that holds it.
    let mut rows: Vec<(ContentId, ContentId, u32), A> = Vec::new_in(alloc);
    let old_files = unit.last.as_ref().map_or(0, |last| last.files.len());
    let mut reused: Vec<Option<u32>, A> = Vec::with_capacity_in(old_files, alloc);
    reused.resize(old_files, None);
    unit.chunk_out.clear();
    let surface_reader = ordinal(n)?;
    for (f, file) in unit.files.iter().enumerate() {
        let reader = ordinal(f)?;
        let slots = file_slots(file).and_then(|range| unit.slots.get(range))
            .ok_or(Failure::Misused("file items outside their unit"))?;
        let keys = slot_keys(slots);
        let examined = slots.iter().any(|slot| slot.examined);
        let old = unit.old_of.get(f).copied().flatten();
        if let (Some(o), Some(last), false) = (old, unit.last.as_ref(), examined) {
            let chunk = last.files.get(crate::index(o)).ok_or(Failure::Misused("a file outside the last manifest"))?;
            if chunk.file == file.image.id() && chunk.keys == keys {
                *reused.get_mut(crate::index(o)).ok_or(Failure::Misused("a reused file outside the last manifest"))? = Some(reader);
                files.push(FileChunk { file: file.image.id(), chunk: chunk.chunk, keys, items: file.len, pad: 0 });
                unit.chunk_out.push((Key::from_id(chunk.chunk), None));
                continue;
            }
        }
        let held = match old {
            Some(o) => match unit.chunks.get(crate::index(o)).ok_or(Failure::Misused("a chunk outside the last manifest"))? {
                ChunkState::Held(chunk) => Some(chunk),
                ChunkState::Unread | ChunkState::Asked | ChunkState::Wanted | ChunkState::Gone => None,
            },
            None => None,
        };
        let mut entries = Vec::with_capacity_in(crate::index(file.len), alloc);
        for slot in slots {
            let entry = |address, result| Entry {
                item: slot.item.0,
                key: slot.key,
                address,
                result,
                shape_at: 0,
                shape_len: 0,
                tag: Body::TAG.0,
                pad: 0,
                pad2: 0,
            };
            if slot.examined {
                let mut shape = Vec::with_capacity_in(slot.reads.len(), alloc);
                shape.extend(slot.reads.iter().map(|read| read.id));
                for read in slot.reads.iter() {
                    rows.push((read.id, read.digest, reader));
                }
                entries.push(NewEntry { entry: entry(slot.address, slot.result), shape });
                continue;
            }
            let Some((chunk, at)) = held.and_then(|chunk| chunk.entry(&slot.item).map(|at| (chunk, at))) else {
                return Err(Failure::Misused("an item kept with no entry of its last chunk held"));
            };
            let shape = chunk.shape_of(at, alloc).ok_or(Failure::Misused("a shape outside its chunk"))?;
            for id in shape.iter() {
                let Some(digest) = kept_digest(unit, id) else {
                    return Err(Failure::Misused("a kept item's fact is not in its last dictionary"));
                };
                rows.push((*id, digest, reader));
            }
            let old = chunk.entries.get(at).ok_or(Failure::Misused("a kept entry outside its chunk"))?;
            entries.push(NewEntry { entry: entry(old.address, old.result), shape });
        }
        let (address, bytes) = build_chunk(unit_id, file.image.id(), &mut entries, alloc)?;
        files.push(FileChunk { file: file.image.id(), chunk: address.id(), keys, items: file.len, pad: 0 });
        unit.chunk_out.push((address, Some(Aligned::copy_from(&bytes))));
    }
    // The rows of reused chunks, as the last dictionary has them now.
    if let Some(last) = unit.last.as_ref() {
        for (row, fact) in last.dictionary.iter().enumerate() {
            for &c in last.readers(row).ok_or(Failure::Misused("a missing manifest posting list"))? {
                if let Some(Some(f)) = reused.get(crate::index(c)) {
                    let &digest = unit.now.get(row).ok_or(Failure::Misused("a missing digest for a reused chunk"))?;
                    rows.push((fact.id, digest, *f));
                }
            }
        }
    }
    // The surface's shape.
    let surface = unit.slots.get(crate::index(SURFACE)).ok_or(Failure::Misused("a manifest with no surface"))?;
    match (unit.surface_kept, unit.last.as_ref()) {
        (true, Some(last)) => {
            for &row in last.surface_shape.iter() {
                let row = crate::index(row);
                let fact = last.dictionary.get(row).ok_or(Failure::Misused("a surface row outside its dictionary"))?;
                let &digest = unit.now.get(row).ok_or(Failure::Misused("a missing digest for a kept surface"))?;
                rows.push((fact.id, digest, surface_reader));
            }
        }
        (false, _) | (true, None) => {
            for read in surface.reads.iter() {
                rows.push((read.id, read.digest, surface_reader));
            }
        }
    }
    rows.sort_unstable();
    rows.dedup();
    if rows.len() > crate::index(u32::MAX) {
        return Err(Failure::Misused("a manifest's readers exceed its offset range"));
    }
    let mut dictionary = Vec::new_in(alloc);
    let mut readers = Vec::with_capacity_in(rows.len(), alloc);
    let mut reader_at = Vec::new_in(alloc);
    for &(id, digest, reader) in &rows {
        match dictionary.last().map(|fact: &Fact| (fact.id, fact.digest)) {
            Some((last, seen)) if last == id => {
                if seen != digest {
                    return Err(Failure::TwoDigests { unit: u, id });
                }
                if readers.last() != Some(&reader) {
                    readers.push(reader);
                }
            }
            Some(_) | None => {
                reader_at.push(ordinal(readers.len())?);
                dictionary.push(Fact { id, digest });
                readers.push(reader);
            }
        }
    }
    reader_at.push(ordinal(readers.len())?);
    let mut surface_shape = Vec::new_in(alloc);
    match (unit.surface_kept, unit.last.as_ref()) {
        (true, Some(last)) => {
            for &row in last.surface_shape.iter() {
                let id = last.dictionary.get(crate::index(row)).ok_or(Failure::Misused("a surface row outside its dictionary"))?.id;
                if let Ok(at) = dictionary.binary_search_by(|fact: &Fact| fact.id.cmp(&id)) {
                    surface_shape.push(ordinal(at)?);
                }
            }
        }
        (false, _) | (true, None) => {
            for read in surface.reads.iter() {
                if let Ok(at) = dictionary.binary_search_by(|fact: &Fact| fact.id.cmp(&read.id)) {
                    surface_shape.push(ordinal(at)?);
                }
            }
        }
    }
    surface_shape.sort_unstable();
    let parts = ManifestParts {
        key: unit.text,
        surface_key: unit.surface_key.id(),
        surface: surface.address,
        surface_result: surface.result,
        files: &files,
        dictionary: &dictionary,
        readers: &readers,
        reader_at: &reader_at,
        surface_shape: &surface_shape,
        made: &unit.made,
        makers: &unit.makers,
    };
    record::write_manifest(&parts, alloc).map_err(|why| Failure::Record { tag: UnitManifest::TAG, key: unit.text.id(), why })
}

#[cfg(test)]
mod driver_tests {
    use super::*;
    use crate::{exec::Local, memo::RecordsOnly};

    fn plan(bodies: Bodies, owner: u8) -> UnitPlan<'static> {
        UnitPlan { deps: &[], last: None, namespace: Namespace::LOCAL, owner: Owner([owner; 8]), bodies }
    }

    #[test]
    fn unfiled_mark_cannot_prove_a_manifest_or_surface() {
        proof::scope(|snap| {
            let mut memo = RecordsOnly;
            let units = [plan(Bodies::Asked, 1)];
            let request = Plan { certificate: Key::from_id(ZERO), namespace: Namespace::LOCAL, units: &units };
            let mut driver = Driver::new(snap, &mut memo, Local { workers: 1 }, request, None, Global).unwrap();
            driver.keyed(0, Key::from_id(ZERO), Key::from_id(ZERO), &[], &[], &[]);
            driver.write(0);
            driver.unit_put(0, Work::PutManifest(0), Ok(Put::Written));
            assert!(driver.units[0].mark_holds.is_none());
            assert!(driver.manifest(0).is_none());
            assert!(driver.universe(0).is_none());
            assert_eq!(driver.proofs(0).count(), 0);
            let fault = StoreFault { what: "mark put failed" };
            driver.unit_put(0, Work::PutMark(0), Err(fault));
            assert_eq!(driver.failures().next(), Some(&Failure::Store(fault)));
            assert!(driver.universe(0).is_none());
        });
    }

    #[test]
    fn unasked_units_prove_their_new_surface_after_filing() {
        proof::scope(|snap| {
            let mut memo = RecordsOnly;
            let units = [plan(Bodies::NotAsked, 1)];
            let request = Plan { certificate: Key::from_id(ZERO), namespace: Namespace::LOCAL, units: &units };
            let mut driver = Driver::new(snap, &mut memo, Local { workers: 1 }, request, None, Global).unwrap();
            let key = Key::<Surface>::from_id(ZERO);
            driver.keyed(0, Key::from_id(ZERO), key, &[], &[], &[]);
            let (address, bytes) = record::write_read(key, &[], &[], &[], Global);
            let bytes = Aligned::copy_from(&bytes);
            let slot = &mut driver.units[0].slots[0];
            slot.holds = Some(proof::hit(snap, address, &bytes).unwrap().holds().into());
            slot.address = address.id();
            driver.write(0);
            driver.unit_put(0, Work::PutManifest(0), Ok(Put::Written));
            driver.unit_put(0, Work::PutMark(0), Ok(Put::Written));
            assert!(driver.universe(0).is_some());
            let mut proofs = driver.proofs(0);
            let (item, proof) = proofs.next().unwrap();
            assert_eq!(item, SURFACE_ITEM);
            assert_eq!(proof.get::<Surface>().unwrap().key(), address);
            assert!(proofs.next().is_none());
        });
    }

    #[test]
    fn empty_tables_from_different_owners_have_distinct_views() {
        proof::scope(|snap| {
            let mut memo = RecordsOnly;
            let units = [plan(Bodies::Asked, 1), plan(Bodies::Asked, 2)];
            let request = Plan { certificate: Key::from_id(ZERO), namespace: Namespace::LOCAL, units: &units };
            let mut driver = Driver::new(snap, &mut memo, Local { workers: 1 }, request, None, Global).unwrap();
            for u in 0..2 {
                driver.keyed(u, Key::from_id(ZERO), Key::from_id(ZERO), &[], &[], &[]);
                driver.write(u);
            }
            assert_ne!(driver.units[0].mark, driver.units[1].mark);
            assert_ne!(driver.units[0].universe, driver.units[1].universe);
        });
    }

    #[test]
    fn unit_records_must_have_replayable_reads() {
        let mir = record::mir_id(&StableId(ContentId([1; 32])));
        let file = record::span_file_id(Owner([1; 8]), &ZERO);
        for id in [mir, file, ZERO, record::seen_id()] {
            let reads = [Fact { id, digest: ZERO }];
            let (_, bytes) = record::write_read::<Surface, _>(Key::from_id(ZERO), &reads, &[], &[], Global);
            assert!(matches!(read_slot(SURFACE, ZERO, &Aligned::copy_from(&bytes)), Err(RecordError::Malformed { .. })));
            let (_, bytes) = record::write_read::<Body, _>(Key::from_id(ZERO), &reads, &[], &[], Global);
            assert_eq!(read_slot(1, ZERO, &Aligned::copy_from(&bytes)).is_ok(), id == record::seen_id());
        }
    }

    #[test]
    fn a_surface_cannot_publish_another_units_rows() {
        proof::scope(|snap| {
            let mut memo = RecordsOnly;
            let units = [plan(Bodies::Asked, 1)];
            let request = Plan { certificate: Key::from_id(ZERO), namespace: Namespace::LOCAL, units: &units };
            let mut driver = Driver::new(snap, &mut memo, Local { workers: 1 }, request, None, Global).unwrap();
            let surface = Key::from_id(ZERO);
            driver.keyed(0, Key::from_id(ZERO), surface, &[], &[], &[]);
            let id = record::maker_row(&StableId(ContentId([2; 32])));
            let (_, bytes) = record::write_read(surface, &[], &[Fact { id, digest: ZERO }], &[], Global);
            driver.ran_slot(0, SURFACE, &Aligned::copy_from(&bytes));
            assert!(matches!(driver.next(), Step::Exit(Outcome::Failed { why: Failure::NotMade { .. }, .. })));
        });
    }

    #[test]
    fn failed_demand_reaches_a_surface_through_another_demand() {
        proof::scope(|snap| {
            let mut memo = RecordsOnly;
            let units = [plan(Bodies::NotAsked, 1), plan(Bodies::Asked, 2)];
            let request = Plan { certificate: Key::from_id(ZERO), namespace: Namespace::LOCAL, units: &units };
            let mut driver = Driver::new(snap, &mut memo, Local { workers: 1 }, request, None, Global).unwrap();
            driver.phase = Phase::Building;
            driver.complete = 1;
            driver.units[0].state = UnitState::Complete;
            driver.units[1].state = UnitState::Surface;
            for unit in &mut driver.units {
                unit.slots.push(new_slot(SURFACE_ITEM, ZERO, u32::MAX, Global));
            }
            for (slot, waiter) in [(1, Waiter::Probe(0, 2)), (2, Waiter::Settle(1, SURFACE))] {
                let item = StableId(ContentId([u8::try_from(slot).expect("test slot fits one byte"); 32]));
                driver.units[0].slots.push(new_slot(item, ZERO, u32::MAX, Global));
                let mut waiters = Vec::new_in(Global);
                waiters.push(waiter);
                driver.demands.push(Demand { unit: 0, item, slot, waiters });
            }
            driver.units[0].slots[2].state = SlotState::Demanding;
            driver.units[1].slots[0].state = SlotState::Demanding;
            let why = Failure::Task { tag: Body::TAG, unit: 0, failed: TaskFailed::Refused { what: "maker failed" } };
            driver.slot_failed(0, 1, why.clone());
            assert!(matches!(driver.next(), Step::Exit(Outcome::Failed { why: cause, .. }) if cause == &why));
        });
    }

    #[test]
    fn a_manifest_cannot_hide_a_surface_read() {
        let parts = ManifestParts {
            key: Key::from_id(ZERO), surface_key: ZERO, surface: ZERO, surface_result: ZERO,
            files: &[], dictionary: &[Fact { id: record::late_id(1, b"ENV"), digest: ZERO }],
            readers: &[0], reader_at: &[0, 1], surface_shape: &[], made: &[], makers: &[],
        };
        let (key, bytes) = record::write_manifest(&parts, Global).expect("encode test manifest");
        proof::scope(|snap| {
            let bytes = Aligned::copy_from(&bytes);
            let hit = proof::hit(snap, key, &bytes).unwrap();
            assert!(matches!(read_last(&hit, Global), Err(RecordError::Malformed { .. })));
        });
    }

    #[test]
    fn a_chunk_cannot_hide_a_reader_or_wrap_its_shape() {
        let mut entry = Entry {
            item: ZERO, key: ZERO, address: ContentId([1; 32]), result: ContentId([2; 32]),
            shape_at: 0, shape_len: 1, tag: Body::TAG.0, pad: 0, pad2: 0,
        };
        for start in [0, u32::MAX] {
            entry.shape_at = start;
            let (key, bytes) = record::write_chunk(&ChunkParts {
                unit: ZERO, file: ZERO, entries: &[entry], shapes: &[0], dictionary: &[record::seen_id()], postings: &[], posting_at: &[0, 0],
            }, Global).expect("encode test chunk");
            proof::scope(|snap| {
                let bytes = Aligned::copy_from(&bytes);
                let hit = proof::hit(snap, key, &bytes).unwrap();
                assert!(matches!(read_chunk(&hit, Global), Err(RecordError::Malformed { .. })));
            });
        }
    }

    #[test]
    fn conflicting_makers_cannot_publish_an_arbitrary_digest() {
        proof::scope(|snap| {
            let mut memo = RecordsOnly;
            let units = [plan(Bodies::Asked, 1)];
            let request = Plan { certificate: Key::from_id(ZERO), namespace: Namespace::LOCAL, units: &units };
            let mut driver = Driver::new(snap, &mut memo, Local { workers: 1 }, request, None, Global).unwrap();
            driver.phase = Phase::Building;
            let unit = &mut driver.units[0];
            unit.state = UnitState::Items;
            for i in 0..3 {
                let digest = ContentId([i; 32]);
                let mut slot = new_slot(StableId(digest), ZERO, 0, Global);
                slot.settles = 1;
                slot.state = SlotState::Settled;
                if i != 0 {
                    slot.made.push(Fact { id: ZERO, digest });
                }
                unit.slots.push(slot);
            }
            driver.refresh_made(0);
            assert!(matches!(driver.next(), Step::Exit(Outcome::Failed { why: Failure::TwoDigests { unit: 0, .. }, .. })));
        });
    }
}

#[cfg(test)]
mod put_bytes_tests {
    use super::{Failure, put_bytes};

    /// A put with no record held stops by name; before, it filed an empty record at the key.
    #[test]
    fn a_put_with_no_record_held_stops_not_files_empty_bytes() {
        assert_eq!(put_bytes(None, "missing unit manifest"), Err(Failure::Misused("missing unit manifest")));
    }

    /// The cause removed: a held record is filed as it is, unchanged.
    #[test]
    fn a_put_with_its_record_held_files_those_bytes() {
        let bytes: &[u8] = &[1, 2, 3];
        assert_eq!(put_bytes(Some(bytes), "missing unit manifest"), Ok(bytes));
    }
}
