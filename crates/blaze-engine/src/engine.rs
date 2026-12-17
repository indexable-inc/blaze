//! The plan, its phases and the bulk merge (end-state.md D157).
//!
//! # The invariants (rule 53), each with its simulation in sim.rs
//!
//! 1. **The plan is made from text.** An [`Edit`] holds every planned task of each changed file
//!    (its outline's items), whatever the request's [`Scope`]: a changed file outside what the
//!    request runs is still planned, so its tasks' keys and its cells are compared
//!    (`a_shrinking_scope_answers_as_fresh_builds`; lane DR's finding 1, 2026-11-17).
//! 2. **Producers before consumers.** A task enters after the producers named by its read list
//!    have settled, so a part is never entered before its file's outline is made again (finding
//!    2). Independent stages may have open phases at once. A moved cell read by a task of an
//!    earlier stage, or of the same stage outside Heads and Bodies at the same or an earlier wave,
//!    is [`EngineError::BackwardRead`].
//!    Inside Heads and Bodies a reader of a cell moved at wave `w` of its own stage, whose row did
//!    not see the cell's digest today, is entered at wave `w + 1` (the plan's point 3: "a row's
//!    wave is one more than the highest same-stage row it read"), so a head that reads a head is
//!    ordered after it and never refused or left stale (`a_same_stage_reader_enters_after_its_definer`).
//!    A merge moves its cells after every row of the phase is in, so a reader merged in the same
//!    phase is seen whatever the order. Waves past [`WAVE_CAP`] are [`EngineError::WaveTooDeep`].
//! 3. **Entered once.** Each task a phase names gets exactly one result ([`EngineError::NoResult`],
//!    [`EngineError::Unplanned`], [`EngineError::TwoValues`]); results are merged sorted by name.
//! 4. **Dirtying by cell, forward.** A result whose defined cells moved puts the cells' readers (the
//!    reverse index) in their phase's candidates. A candidate is entered when its key moved, it has
//!    no row, or a cell it read now holds another digest than its row saw. Nothing else enters.
//!    The reads are compared in the row's read order and the walk stops at the first that moved
//!    (invariant 9): its cause names that read, and no later read is looked up
//!    ([`Report::compared`]; `a_later_read_is_never_looked_up`).
//! 5. **The walk is global, the running scoped.** A candidate the scope does not run writes
//!    nothing. What makes its row not today's is kept in proportion to the edit, never to its
//!    readers: a moved cell is owed ([`Answer::owed_cells`], with the [`Gen`] it moved at) until
//!    every reader's row saw its digest, and a task whose key moved is owed by name
//!    ([`Answer::owed_tasks`]). Each request enters the owed cells' readers it runs: a reader held
//!    out of scope is entered when the scope reaches it (findings 3 and 4), and it never takes a
//!    read from its own row: validity compares every read with today's digest.
//! 6. **Prints by scope.** [`Answer::prints`] lists the findings of the rows the scope runs; a
//!    finding of a row outside it stays in the answer, unprinted, for the request that reaches
//!    it again (finding 5).
//! 7. **A failure is a row.** A failed task's result is its failure and its reads: it defines
//!    nothing (its old cells move to absent), prints as a finding, and stands until its key or a
//!    read moves, so the request after a failure with nothing changed is the certificate (tempo,
//!    tag g090627). The rest of the request is merged and compared like any (finding 6). A
//!    failure is a record like a success (rule 81's spirit): it is valid by its key, or else by
//!    its read list, or else it is owed. Only the stage knows which, so the stage says it
//!    ([`Stands`]): [`Stands::ByKey`] (a function of the task's key alone: a parse refusal, a
//!    module the store's listing lacks, the listing being in the key), [`Stands::ByReads`] (its
//!    read list covers it), or [`Stands::OwedNextRequest`] (a panic, a machine or network fault,
//!    a missing home, a stage that could not start the work: listed on [`Buffer::owed`]; invariant
//!    13). The engine never guesses from the read list's length: an empty list is a key-covered
//!    failure as often as a hole (blaze-cli's `MacroModule` lookup that found no module is one).
//! 8. **Inline needs.** A result may carry records the plan did not name ([`Made`]), each keyed
//!    from its own text, with a name, key, out, defines and reads like a task's; the merge takes
//!    them like any result, equal duplicates once. Two records under one name in a request (two
//!    makers, a maker and the planned task, or makers in two phases) must be equal bytes, else
//!    [`EngineError::TwoValues`] (rule 21). A later request finds a made row standing or moved by
//!    the same validation as a planned task's ([`View::hit`]). A made row whose own read moved is
//!    re-validated in its phase when a row the scope runs, not entered in that phase, reads it
//!    (invariant 10); a reader entered in the same phase makes it again through its claim. Its
//!    re-made cells move its readers only when their bytes moved (early cutoff, invariant 12).
//! 9. **Read lists in read order.** A result's reads are in the order the task first read each
//!    cell, each cell once ([`EngineError::ReadTwice`], checked in debug builds): a later read may
//!    exist only because of an earlier answer (a question formed from what an earlier read said),
//!    so the order is part of the result. A deterministic task reads in a deterministic order, so
//!    the row's bytes are still a function of the task alone (rule 25). A sorted list is one valid
//!    order. The reverse index stays keyed by cell and does not see the order.
//! 10. **Changed and still needed.** A candidate is entered only when the request still needs it:
//!    a task of today's plan (a file's, grown, or owed), or a made row that a row the scope runs
//!    and not entered in the phase still reads (`RemakesUnneeded`). A
//!    row no plan lists and no row reads, a made record whose last reader went, is retired: its
//!    row leaves the answer and its cells move to absent ([`Report::retired`]). A task whose file
//!    or grower dropped it is retired the same way, and its readers are entered for the read
//!    whose definer went ([`Cause::definer_gone`]).
//! 11. **The plan grows inside a request.** [`Engine::grow`] adds the tasks a merged task's result
//!    names (a crate's names name the items its macros made; their heads and bodies are planned)
//!    to later phases, before those phases start: growing a phase already passed is
//!    [`EngineError::GrownLate`]. A grown task is keyed from text like any other and reused by
//!    key like any other; the grower's last growth that it no longer names is retired. The
//!    grown tasks are listed under their grower in [`Answer::by_file`], so the answer is over the
//!    plan closed under growth: a request where nothing changed enters no grower, grows nothing
//!    and is the certificate. A grower's row removed retires its growth with it.
//! 12. **Every hit is a read.** A hit is ONE read, of the hit record's result; the record keeps
//!    its own reads (the plan's point 6). A task that uses a made record (made by itself, by
//!    another task, or standing from an earlier request) reads the record's cells it uses and
//!    none of the record's own reads; a task that made a record inline and read none of its
//!    cells is [`EngineError::HitWithoutReads`]. So an edit to a cell only the made record read
//!    re-validates the record, and its user is entered only when the record's bytes moved
//!    (`a_hit_is_one_read`).
//! 13. **A record right for this request only is owed WITH its row.** A task's stage may answer
//!    it with a record that holds for this request and no longer (a build script that asked a
//!    question no cell names, such as git's; a failure on a fault, invariant 7): the stage
//!    names it on [`Buffer::owed`] ([`Stands::OwedNextRequest`]). Its row is put like any (its
//!    record is in the answer and every reader uses it this request) and then owed by name, AFTER
//!    the row's own `unowe` in `apply`, so the mark the row was made with survives the merge.
//!    Beside an owed task with no row (its key moved and the scope did not run it, invariant 5),
//!    an owed ROW differs in one thing: it holds a record. Both are entered by the next request
//!    whose scope reaches them, whatever their reads say, with [`Cause::Owed`] when nothing else
//!    moved, until a request answers them [`Stands::ByReads`]; a request that does not reach one
//!    leaves it owed, under today's plan (a key that moves while it is held re-plans it, and one
//!    that moves back makes it an owed row again, never a standing one); a request that holds
//!    any owed task at its finish, with a row or not, is never certified ([`Report::owed_rows`]
//!    counts the rows under today's key). Its READERS are not owed: a reader's row saw the owed row's cell
//!    by digest, which is the record's bytes, so when the owed task runs again and makes equal
//!    bytes no cell moves and its readers stand (early cutoff), and when it makes other bytes its
//!    cells move and its readers are entered through them (invariant 4). The digest covers the
//!    reader; owing it as well would only enter it for nothing (owed_rows_sim.rs proves both
//!    halves against fresh builds). The owed names are sorted and kept once (rule 25: the
//!    answer is the same whatever the workers' order), and a name the phase did not enter is
//!    [`EngineError::Unplanned`]; a made record is never owed (its maker makes it again).
//! 14. **A file found while the request runs is planned as if it had been in the edit.** A task
//!    may need a file no plan named (a crate's names expanding a macro that writes `mod $n;`:
//!    D161, "a task that lacks a fact waits on it"). [`Engine::plan_file`] takes the file's whole
//!    plan, the same tasks the edit would have held for it (its outline, its heads, bodies and
//!    lint units), with the outline's result: the outline is filed at once as its phase's merge
//!    files it (keyed from its text, a planned row, never an inline one, so its row is the
//!    bytes a file the walk found would have), its cells move, and every other task is a
//!    candidate of its phase, which must still be ahead for that file ([`EngineError::FiledLate`]). The file's
//!    tasks of the last answer it no longer plans are retired, as for a changed file. A file
//!    already planned or merged this request is [`EngineError::FiledTwice`]. Both drivers call
//!    it: the phase path between phases (as [`Engine::grow`]), the ready path when a task's Need
//!    names an outline no kind planned. A file found by an earlier request is in the edit as
//!    the walk planned it from its kept place; once the names have said what they read, a plan
//!    of it that moved is given again with no outline (the outline's row already in), and one
//!    no crate's names read any more is dropped by [`Engine::drop_file`], as a removed file.
//!
//! # The last answer and this request's writes
//!
//! The engine reads the answer the last request left through the seam (last.rs `LastAnswer`), a
//! type parameter `L` (rule 78): `Engine<Answer>` over the in-memory maps (last_mem.rs), the
//! default and the engine as it always was; a stored form read in place behind the same seam.
//! What this request writes goes to its working set (overlay.rs `Work`), never to `L`, and every
//! question goes through one [`Overlay`]: what this request did first, the last answer second.
//! Where the invariants above say "the answer's rows", "a row" or "the reverse index", they mean
//! the overlay's: a row this request put or retired shadows the last answer's row of that name
//! (invariants 3, 7, 10); a cell this request moved shadows the last answer's digest (4, 5, 9); a
//! reader this request dropped is no reader of the cell, one it added is (4, 10, 12); the owed
//! tasks and cells are this request's sets, started from the last answer's (5). A row stands
//! by the digests it saw where the form keeps them (invariant 4 as written), and otherwise by
//! generation: none of its reads moved after its serial (overlay.rs `first_moved`). The finished
//! request's writes go to the form at [`Engine::finish`] (overlay.rs `Fold`).
//!
//! # Cost
//!
//! A phase costs a sort of its results and a constant, and one sort of its owed names (their own
//! length, [`Report::owed_merged`]; matched to the tasks in one walk); an edit costs its changed files' plans,
//! the moved cells and their readers. Nothing scans the answer's rows: each question to the last
//! answer names one row, one cell or one file ([`Finished::touched`] counts the rows asked).
//!
//! # Threads
//!
//! A phase's tasks run on many workers at once: each reads the tables through one [`View`]
//! (`Copy + Sync`, read-only) and writes only its own [`Buffer`] (`Send`). So everything a view
//! reaches and everything a buffer holds is over a [`SharedAlloc`] (a `Sync` allocator's
//! handle); the work is `&(dyn Fn(..) + Sync)`, called from any worker.

use core::fmt;

use blaze_answer::CellDigest;
use blaze_drive::cells::Cell;
use blaze_drive::key::{self, ABSENT, Key, Name, Tool};
use blaze_hash::hash_map::Entry;
use blaze_hash::{DigestState, Map, MapOpts, Set, SetOpts};
use blaze_id::ContentId;
use blaze_own::brand::{replace_linear, swap_linear};
use blaze_own::cap::Vec as CapVec;
use blaze_own::{Alloc, BTreeMap, BTreeSet, DropWith, LinearGuard, SharedAlloc, Vec};

use crate::cell_table::CellTable;
use crate::last::{LastAnswer, LastError, Touched, guard_column, guarded_column};
use crate::overlay::{BatchRow, Fold, Overlay, ReadAudit, RowFacts};
use crate::readers::{IndexCost, NameKey, Paired, ReaderEdits, ReaderIndex, ReaderIndexOverflow, canonicalize, merge_readers, name_order};

/// A vector over a `Sync` allocator: what a buffer holds and a view reads.
pub type SVec<'a, T> = Vec<T, SharedAlloc<'a>>;
/// A map over a `Sync` allocator: the answer's tables, read by every worker.
pub type SMap<'a, K, V> = BTreeMap<K, V, SharedAlloc<'a>>;
/// A set over a `Sync` allocator.
pub type SSet<'a, T> = BTreeSet<T, SharedAlloc<'a>>;

/// What a phase does, listed in serial execution order.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Stage {
    /// The manifests, the lock, the unit graph and the fetched sources: the records the rest of
    /// the plan is made from (the crates and their dependency depths). Its own stage, first,
    /// because every later task's plan and key come from it, and nothing of it reads code.
    Units = 0,
    /// Build scripts and the module lookups they and the proc macros read: one task a run or a
    /// module, in the unit graph's order (a script after the scripts whose `links` metadata it
    /// is served), keyed from manifests and text. A crate's names wait for the script it reads.
    Scripts = 1,
    /// One file's outline: its items and the cells of their text.
    Outlines = 2,
    /// Names: crates in dependency waves, modules inside.
    Names = 3,
    /// Frozen heads and impl tables.
    Heads = 4,
    /// Bodies, at body grain.
    Bodies = 5,
    /// Token lints: one task an item, every selected rule in its one walk, keyed by its text.
    Lints = 6,
}

/// Each kind's tool, by `Kind::index` (decision D105): a task's key is its kind's tool's, so an
/// edit of one producer moves only its kinds' keys (rule 52: a change of the type checker never
/// moves an outline's key).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Tools(pub [Tool; key::KINDS]);

impl Tools {
    /// The tool `name`'s kind is made by.
    pub fn of(&self, name: Name) -> Tool {
        use blaze_drive::key::Kind;
        let [units, graph, fetch, items, module, group, expansion, signature, bucket, body,
            code, test, scope, macros, surface, owners, script, links, native, given, lint] = &self.0;
        *match name.kind {
            Kind::Units => units,
            Kind::UnitGraph => graph,
            Kind::Fetch => fetch,
            Kind::FileItems => items,
            Kind::ModuleScope => module,
            Kind::Group => group,
            Kind::Expansion => expansion,
            Kind::Signature => signature,
            Kind::ImplBucket => bucket,
            Kind::BodyCheck => body,
            Kind::Code => code,
            Kind::Test => test,
            Kind::CrateScope => scope,
            Kind::MacroModule => macros,
            Kind::Surface => surface,
            Kind::Owners => owners,
            Kind::Script => script,
            Kind::Links => links,
            Kind::Native => native,
            Kind::Given => given,
            Kind::Lint => lint,
        }
    }

    /// The key of the task `name` over `source`.
    pub fn key(&self, name: Name, source: &ContentId) -> Key {
        // All Units rows consume the same layout source and name slices of its one record.
        // Row identity and output remain per member through Name and the member's own out.
        let record = if name.kind == key::Kind::Units { Name::new(name.kind, ContentId([0; 32])) } else { name };
        key::task_key(self.of(name), record, source)
    }
}

/// One phase: a stage and a wave in it (a crate's names after its dependencies').
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Phase {
    pub stage: Stage,
    pub wave: u16,
}

impl Phase {
    pub const fn new(stage: Stage, wave: u16) -> Phase {
        Phase { stage, wave }
    }
}

impl Stage {
    /// Every stage, in phase order: `Stage::ALL[stage.index()] == stage`.
    pub const ALL: [Stage; STAGES] = [Stage::Units, Stage::Scripts, Stage::Outlines, Stage::Names, Stage::Heads, Stage::Bodies, Stage::Lints];

    pub const fn index(self) -> usize {
        match self {
            Stage::Units => 0,
            Stage::Scripts => 1,
            Stage::Outlines => 2,
            Stage::Names => 3,
            Stage::Heads => 4,
            Stage::Bodies => 5,
            Stage::Lints => 6,
        }
    }

    pub(crate) const fn wire_byte(self) -> u8 {
        let [byte, ..] = self.index().to_le_bytes();
        byte
    }
}

/// How many stages there are.
pub const STAGES: usize = 7;

/// Why a task was entered: the first reason the engine found, in this order. Kept for every
/// entered task and nothing for a task that stood, so a profile says why each was redone and
/// `blaze why` can walk the chain back to the edit (end-state.md D157).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Cause {
    /// No row of it: never made, or removed.
    New,
    /// Its key moved: its own text (its source), or its tool.
    KeyMoved,
    /// Its key stands and a cell it read moved: the first such in its read list's order (the
    /// order it read them, invariant 9), the digest its row saw and the digest today. The cell's
    /// defining task is `read.of`; `now` is [`ABSENT`] when that task no longer defines it or was
    /// retired ([`Cause::definer_gone`]).
    ReadMoved { read: CellId, was: ContentId, now: ContentId },
    /// Owed from an earlier request whose scope did not run it, its key and reads standing.
    Owed,
    /// Made inline by another task of its phase (no file's plan lists it).
    Inline,
}

/// What [`Engine::decide`] finds for one candidate, against the merged state only (the ready
/// path, ready.rs).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Decision {
    /// Nothing to enter: no plan and no row, or its row is today's (invariant 4).
    Stands,
    /// To be entered, and the first reason found (invariant 9).
    Enter { task: Task, cause: Cause },
    /// The scope does not run it: owed when its row is not under today's key (invariant 5).
    OutOfScope,
}

/// [`Decision`] without its side effects, for a question asked of a row the driver does not
/// enter: the ready driver's finality walk ([`Engine::standing`]).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Standing {
    /// No plan and no row, or its row is today's against the merged state.
    Stands,
    /// The scope does not run it: its row does not move this request.
    NotRun,
    /// [`Engine::decide`] would enter it.
    Moves,
}

/// What [`Engine::judge`] found: [`Decision`] before its side effects.
enum Judged {
    NoPlan,
    NotRun { planned: Planned, key: Key },
    Stands,
    Moves { planned: Planned, key: Key, cause: Cause },
}

impl Cause {
    /// The cause's kind, for counting causes in a table.
    pub const fn kind(&self) -> &'static str {
        match self {
            Cause::New => "new",
            Cause::KeyMoved => "key moved",
            Cause::ReadMoved { .. } => "read moved",
            Cause::Owed => "owed",
            Cause::Inline => "inline",
        }
    }

    /// Entered because the cell it read first among those that moved has no definer today: its
    /// task was retired or no longer defines it (invariant 10).
    pub fn definer_gone(&self) -> bool {
        matches!(self, Cause::ReadMoved { now, .. } if *now == ABSENT)
    }
}

/// One entered task's row: its name, its phase, why it was entered, whether its result came
/// out the same bytes as its last row's (`out` equal, a wasted entry), whether it failed,
/// how many cells it moved, and optional per-task timing (`dur_ns`, `0` unless populated by
/// the driver).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Entered {
    pub name: Name,
    pub phase: Phase,
    pub cause: Cause,
    pub identical: bool,
    pub failed: bool,
    pub cells_moved: u32,
    pub dur_ns: u64,
}

/// One stage's entries in a request: how many were entered, and of those how many came out the
/// same bytes as their last row (early cutoff: such a task moves no cell, so no reader of it is
/// entered for it).
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct StageCount {
    pub entered: u32,
    pub identical: u32,
}

/// A request's number: each answer is one more than the last.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug, Default)]
pub struct Gen(pub u64);

/// One cell of one task's record: what a reader looked up.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct CellId {
    pub of: Name,
    pub cell: Cell,
}

/// Fold the task hash and both selector words. Probes still compare the full id.
impl blaze_hash::DigestKey for CellId {
    fn digest_word(&self) -> u64 {
        let word = blaze_hash::DigestKey::digest_word(&NameKey(self.of));
        crate::cell_table::fold_words(word, &self.cell.0)
    }
}

/// A task as the plan names it, from text: what it is, when it runs, its source and the file whose
/// outline lists it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Planned {
    pub name: Name,
    pub phase: Phase,
    pub source: ContentId,
    pub file: Name,
}

/// Outcome of an additive reachability discovery on the phase driver.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[must_use]
pub enum BodyAdmission {
    /// Added to the file plan. The batch already lent to workers is unchanged.
    Admitted,
    /// The same task is already planned, running or standing.
    Existing,
    /// No Bodies batch is in flight, or a later stage has already entered.
    Closed,
    /// This scope cannot run the discovered task.
    OutOfScope,
    /// Only file-owned BodyCheck tasks at the initial Bodies wave can be added.
    NotBody,
}

/// A task a phase enters: its plan and its key.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Task {
    pub planned: Planned,
    pub key: Key,
}

/// One task's result, as a worker writes it into its buffer.
#[derive(PartialEq, Eq, Debug)]
pub struct Done<'a> {
    pub name: Name,
    pub key: Key,
    pub out: ContentId,
    /// The cells it defines and their digests, sorted by cell.
    pub defines: SVec<'a, (Cell, ContentId)>,
    /// The cells it read and the digest each held ([`ABSENT`]: none), in the order it first read
    /// each, each cell once (invariant 9; sorted is one valid order). A made record it used is
    /// one read of that record's cell, never the record's own reads (invariant 12).
    pub reads: SVec<'a, (CellId, ContentId)>,
    pub findings: u32,
    /// The task failed on its reads: its row is the failure (invariant 7), its `defines` empty.
    pub failed: bool,
}

/// A record a task made inline that the plan did not name (end-state.md D157).
#[derive(PartialEq, Eq, Debug)]
pub struct Made<'a> {
    pub planned: Planned,
    pub done: Done<'a>,
    /// The task that made it, whose result must read it (invariant 12). Not part of the
    /// record: two makers of one record make equal `planned` and `done`.
    pub by: Name,
}

impl Made<'_> {
    /// The record's bytes, without its maker: what two makers must agree on (rule 21).
    fn same_record(&self, other: &Made<'_>) -> bool {
        self.planned == other.planned && self.done == other.done
    }
}

/// How a task's row stands after the request that answered it (invariants 7 and 13).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Stands {
    /// On its key and its read list, until one of them moves: a success, or a failure whose read
    /// list covers what it depended on (a type error on the reads it made).
    ByReads,
    /// On its key alone, until it moves: a result that is a function of the task's key (a parse
    /// refusal of its own text, a lookup in a listing the key holds). Its read list may be empty;
    /// the engine treats it as [`Stands::ByReads`] over that list, the name saying why it holds.
    ByKey,
    /// Right for this request only: its row is put and used this request, and owed, so the next
    /// request that reaches it enters it again whatever its key and reads say (a panic, a machine
    /// or network fault, a missing home, a question no cell names). Its name is on
    /// [`Buffer::owed`]; nothing else makes a task owed, and the engine never guesses it.
    OwedNextRequest,
}

/// One worker's results for a phase: `Send`, so a worker thread fills it.
pub struct Buffer<'a> {
    pub done: SVec<'a, Done<'a>>,
    pub made: SVec<'a, Made<'a>>,
    /// Tasks answered with a record right for this request only: their rows are kept owed
    /// (invariant 13, [`Stands::OwedNextRequest`]). Each a task of the phase (else
    /// [`EngineError::Unplanned`]), in any order, a name any number of times: the merge sorts
    /// and dedups the phase's whole list.
    pub owed: SVec<'a, Name>,
    /// Optional 128-bit Bloom masks for non-structural cell diffs (e.g. `ModNames`/`ModExports`
    /// where only specific `(ns, ident)` bindings changed). When a moved cell appears here,
    /// `Engine::merge` wakes ONLY readers whose `ModBloom` intersects the merged mask (plus
    /// readers with no Bloom attached). Structural diffs omit the cell (or pass `u128::MAX`).
    pub cell_masks: SVec<'a, (CellId, u128)>,
}

impl<'a> Buffer<'a> {
    pub fn new_in(alloc: SharedAlloc<'a>) -> Buffer<'a> {
        Buffer {
            done: Vec::new_in(alloc),
            made: Vec::new_in(alloc),
            owed: Vec::new_in(alloc),
            cell_masks: Vec::new_in(alloc),
        }
    }

    /// `done` with how it stands, as its stage says: [`Stands::OwedNextRequest`] lists its name on
    /// [`Buffer::owed`]; [`Stands::ByKey`] and [`Stands::ByReads`] list nothing and stand on the
    /// key and the read list. A result put on [`Buffer::done`] directly stands the same way.
    pub fn push(&mut self, done: Done<'a>, stands: Stands) {
        match stands {
            Stands::OwedNextRequest => self.owed.push(done.name),
            Stands::ByKey | Stands::ByReads => {}
        }
        self.done.push(done);
    }
}

/// One task's row in the answer.
#[derive(PartialEq, Eq, Debug)]
pub struct Row<'a> {
    pub key: Key,
    pub phase: Phase,
    pub file: Name,
    pub source: ContentId,
    pub out: ContentId,
    /// The request that made or checked it last.
    pub serial: Gen,
    pub defines: SVec<'a, (Cell, ContentId)>,
    /// In read order, as the result gave them (invariant 9).
    pub reads: SVec<'a, (CellId, ContentId)>,
    /// The positions in `reads` sorted by cell ([`by_cell`]): a read of one cell is found by a
    /// binary search ([`Row::read_of`]), never a walk (plan row B1).
    pub by_cell: SVec<'a, u32>,
    pub findings: u32,
    /// Made inline: no file's plan lists it.
    pub inline: bool,
    /// The task failed on these reads: it defines nothing, its failure is a finding, and it
    /// stands like any row until a read or its key moves (invariant 7).
    pub failed: bool,
}

impl Row<'_> {
    fn planned(&self, name: Name) -> Planned {
        Planned { name, phase: self.phase, source: self.source, file: self.file }
    }

    /// What this row saw of `id`, `None` when it did not read it, and the reads compared: a
    /// binary search over [`Row::by_cell`], at most `floor(log2 reads) + 1` for a valid row.
    /// A caller supplying a broken index still gets the answer from the forward reads.
    pub fn read_of(&self, id: &CellId) -> (Option<ContentId>, u32) {
        match self.try_read_of(id) {
            Ok(found) => found,
            Err(_) => crate::overlay::walked(self.reads.iter().copied(), |cell| cell == id),
        }
    }

    /// A broken rank cannot certify absence when deciding whether a reader stands.
    pub(crate) fn try_read_of(&self, id: &CellId) -> Result<(Option<ContentId>, u32), ReaderIndexOverflow> {
        if self.by_cell.len() != self.reads.len() {
            return Err(ReaderIndexOverflow::InvalidEdge(self.by_cell.len().min(self.reads.len())));
        }
        let probe = |i: usize| read_at(&self.reads, *self.by_cell.get(i)?);
        // Stop at a missing rank so the checked lookup below reports it.
        let (at, compared) = crate::last::search(self.by_cell.len(), |i| {
            probe(i).map_or(core::cmp::Ordering::Equal, |(cell, _)| cell.cmp(id))
        });
        let digest = match at {
            Some(i) => Some(probe(i).ok_or(ReaderIndexOverflow::InvalidEdge(i))?.1),
            None => None,
        };
        Ok((digest, compared))
    }
}

/// The most reads one row holds (rule 18): the rows form's cap, so every form refuses alike.
pub const READS_CAP: usize = blaze_answer::MAX_READS_PER_ROW;

pub(crate) fn read_at(reads: &[(CellId, ContentId)], at: u32) -> Option<&(CellId, ContentId)> {
    let Ok(pos) = usize::try_from(at) else { return None };
    reads.get(pos)
}

/// The positions of `reads` sorted by cell: the order [`Row::read_of`] searches, built once
/// where a row is made (`Engine::apply`) or read back (pages.rs `decode`). `name`'s list past
/// [`READS_CAP`] is refused, and so is one holding a cell twice (invariant 9; the sort finds it
/// for free, in every build).
pub fn by_cell<'a>(name: Name, reads: &[(CellId, ContentId)], alloc: SharedAlloc<'a>) -> Result<SVec<'a, u32>, EngineError> {
    if reads.len() > READS_CAP {
        return Err(EngineError::ReadsTooMany { name, count: reads.len() });
    }
    let mut order: SVec<'a, u32> = Vec::try_with_capacity_in(reads.len(), alloc)?;
    for (at, _) in (0u32..).zip(reads.iter()) {
        order.push(at);
    }
    // A row already in canonical order (strictly ascending: the body writer sorts its distinct
    // ids once, lane BD4) is its own index: no second sort, and strict order proves no cell twice.
    if reads.iter().zip(reads.iter().skip(1)).all(|(a, b)| a.0 < b.0) {
        return Ok(order);
    }
    let cell = |&at: &u32| read_at(reads, at).map(|&(id, _)| id);
    order.sort_unstable_by_key(cell);
    let mut previous = None;
    for at in order.iter() {
        let read = cell(at).ok_or(ReaderIndexOverflow::MissingRank(*at))?;
        if previous == Some(read) {
            return Err(EngineError::ReadTwice { name, read });
        }
        previous = Some(read);
    }
    Ok(order)
}

/// End offsets and hash slots choose their widths independently. Only slots reserve MAX.
#[derive(PartialEq, Eq)]
enum IndexVec {
    U32(CapVec<u32>),
    Usize(CapVec<usize>),
}

impl IndexVec {
    fn try_column(len: usize, compact: bool) -> Result<Self, blaze_own::AllocFailure> using alloc: Alloc<'_> {
        if compact {
            Ok(Self::U32(CapVec::try_with_capacity(len)?))
        } else {
            Ok(Self::Usize(CapVec::try_with_capacity(len)?))
        }
    }

    fn release(&mut self, alloc: Alloc<'_>) {
        match self {
            Self::U32(v) => replace_linear(v, CapVec::new()).drop_with(alloc),
            Self::Usize(v) => replace_linear(v, CapVec::new()).drop_with(alloc),
        }
    }

    fn len(&self) -> usize {
        match self {
            Self::U32(v) => v.len(),
            Self::Usize(v) => v.len(),
        }
    }

    #[inline]
    fn get(&self, idx: usize) -> Option<usize> {
        match self {
            Self::U32(v) => match usize::try_from(*v.get(idx)?) {
                Ok(n) => Some(n),
                Err(_) => None,
            },
            Self::Usize(v) => v.get(idx).copied(),
        }
    }

    // Use the actual cumulative edge count, even if a merge overestimated its output.
    fn push_end(&mut self, end: usize) using alloc: Alloc<'_> {
        match self {
            Self::U32(v) => match u32::try_from(end) {
                Ok(n) => v.push(n),
                Err(_) => {
                    // Only a host wider than u32 can reach this arm.
                    let mut wide = guarded_column::<usize>(v.len().saturating_add(1), alloc);
                    wide.extend_from_iter(v.iter().map(|&n| usize::try_from(n).unwrap_or(usize::MAX)));
                    wide.push(end);
                    self.release(alloc);
                    *self = Self::Usize(LinearGuard::dismiss(wide));
                }
            },
            Self::Usize(v) => v.push(end),
        }
    }
}

/// Flat Compressed Sparse Row reverse index of cell readers (`CellId -> sorted unique &[Name]`).
///
/// Replaces `BTreeMap<CellId, BTreeSet<Name>>`: every cell key lives in one sorted `CapVec<CellId>`
/// and all reader names live contiguously in one flat CSR (`items` + `ends`),
/// eliminating hundreds of thousands of per-cell `BTreeSet` heap allocations on cold builds while
/// keeping sorted ranges and expected constant-time point lookup. Slots hold only
/// row numbers. Equality, iteration and persistence use the canonical columns.
pub struct Readers<'a> {
    keys: CapVec<CellId>,
    items: CapVec<Name>,
    // Offsets and row numbers are local vector indices, never wire-format counts.
    ends: IndexVec,
    slots: IndexVec,
    alloc: SharedAlloc<'a>,
}

impl Drop for Readers<'_> {
    fn drop(&mut self) {
        let alloc = self.alloc.local();
        replace_linear(&mut self.keys, CapVec::new()).drop_with(alloc);
        replace_linear(&mut self.items, CapVec::new()).drop_with(alloc);
        self.ends.release(alloc);
        self.slots.release(alloc);
    }
}

impl<'a> Readers<'a> {
    pub fn new_in(alloc: SharedAlloc<'a>) -> Readers<'a> {
        Readers {
            keys: CapVec::new(),
            items: CapVec::new(),
            ends: IndexVec::U32(CapVec::new()),
            slots: IndexVec::U32(CapVec::new()),
            alloc,
        }
    }

    fn with_capacity(cells: usize, edges: usize, alloc: SharedAlloc<'a>) -> Self {
        // Install the owner before the first reservation so every allocation is guarded.
        let mut out = Self::new_in(alloc);
        with alloc = alloc.local() {
            out.keys.reserve_exact(cells);
            out.items.reserve_exact(edges);
            if let IndexVec::U32(ends) = &mut out.ends {
                ends.reserve_exact(cells);
            }
        }
        out
    }

    fn compact_slots(cells: usize) -> bool {
        u32::try_from(cells).map_or(false, |len| len < u32::MAX)
    }

    /// At least half the slots stay empty. A CellId occupies more than four
    /// bytes, so even rounding twice the key count up to a power of two fits.
    fn slot_count(cells: usize) -> Option<usize> {
        if cells == 0 { return Some(0); }
        cells.checked_mul(2).and_then(usize::checked_next_power_of_two)
    }

    fn reindex(&mut self) {
        let compact = Self::compact_slots(self.keys.len());
        if compact != matches!(&self.slots, IndexVec::U32(_)) {
            self.slots.release(self.alloc.local());
            self.slots = if compact {
                IndexVec::U32(CapVec::new())
            } else {
                IndexVec::Usize(CapVec::new())
            };
        }
        let alloc = self.alloc.local();
        match &mut self.slots {
            IndexVec::U32(v) => Self::fill_slots(&self.keys, v, u32::MAX, 0u32.., alloc),
            IndexVec::Usize(v) => Self::fill_slots(&self.keys, v, usize::MAX, 0usize.., alloc),
        }
    }

    fn fill_slots<I: Copy + Eq>(keys: &[CellId], slots: &mut CapVec<I>, empty: I, rows: impl Iterator<Item = I>, alloc: Alloc<'_>) {
        slots.clear();
        if keys.is_empty() {
            return;
        }
        let Some(size) = Self::slot_count(keys.len()) else {
            return;
        };
        with alloc = alloc { slots.resize(size, empty) }
        for (id, row) in keys.iter().zip(rows) {
            let home = Self::home(id, size);
            for at in (home..size).chain(0..home) {
                if let Some(slot) = slots.get_mut(at) {
                    if *slot == empty {
                        *slot = row;
                        break;
                    }
                }
            }
        }
    }

    #[inline]
    fn home(id: &CellId, size: usize) -> usize {
        // Only the low log2(size) bits select a slot, including on 32-bit hosts.
        let mask = u64::try_from(size.saturating_sub(1)).unwrap_or(u64::MAX);
        usize::try_from(blaze_hash::DigestKey::digest_word(id) & mask).unwrap_or(0)
    }

    #[inline]
    fn row(&self, idx: usize) -> Option<&[Name]> {
        let end = self.ends.get(idx)?;
        let start = if idx == 0 {
            0
        } else {
            self.ends.get(idx.checked_sub(1)?)?
        };
        self.items.get(start..end)
    }

    #[inline]
    fn push_csr_slice(&mut self, id: CellId, slice: &[Name]) {
        with alloc = self.alloc.local() {
            self.keys.push(id);
            self.items.extend_from_slice(slice);
            self.ends.push_end(self.items.len());
        }
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.keys.len()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.keys.is_empty()
    }

    #[inline]
    pub fn edges(&self) -> usize {
        self.items.len()
    }

    #[inline]
    pub fn get(&self, id: &CellId) -> Option<&[Name]> {
        let size = self.slots.len();
        if size == 0 {
            let Ok(row) = self.keys.binary_search(id) else { return None };
            return self.row(row);
        }
        let home = Self::home(id, size);
        for slot in (home..size).chain(0..home) {
            // Both empty sentinels lie outside the corresponding key range.
            let row = self.slots.get(slot)?;
            if self.keys.get(row)? == id {
                return self.row(row);
            }
        }
        None
    }

    #[inline]
    pub fn iter(&self) -> impl ExactSizeIterator<Item = (&CellId, &[Name])> + '_ {
        self.keys.iter().zip(self.values())
    }

    #[inline]
    pub fn values(&self) -> impl ExactSizeIterator<Item = &[Name]> + '_ {
        (0..self.ends.len()).map(|idx| self.row(idx).unwrap_or(&[]))
    }

    pub fn range(&self, bounds: core::ops::RangeInclusive<CellId>) -> impl Iterator<Item = (&CellId, &[Name])> + '_ {
        let start = self.keys.partition_point(|k| k < bounds.start());
        let end = self.keys.partition_point(|k| k <= bounds.end());
        let keys = self.keys.get(start..end).unwrap_or(&[]);
        keys.iter().enumerate().filter_map(move |(offset, k)| {
            self.row(start.saturating_add(offset)).map(|row| (k, row))
        })
    }

    /// Builds a canonical CSR reverse index from unsorted `(cell, reader)` pairs in flat
    /// buffers (zero B-tree nodes).
    pub fn from_pairs(mut pairs: SVec<'a, (CellId, Name)>, alloc: SharedAlloc<'a>) -> Readers<'a> {
        if pairs.is_empty() {
            return Readers::new_in(alloc);
        }
        crate::readers::canonicalize_in_place(&mut pairs);
        pairs.dedup();
        Self::from_sorted_pairs(&pairs, alloc)
    }

    fn distinct_cells(pairs: &[(CellId, Name)]) -> usize {
        pairs.iter().zip(pairs.iter().skip(1))
            .filter(|(a, b)| a.0 != b.0).count().saturating_add(usize::from(!pairs.is_empty()))
    }

    fn from_sorted_pairs(pairs: &[(CellId, Name)], alloc: SharedAlloc<'a>) -> Self {
        Self::with_capacity(Self::distinct_cells(pairs), pairs.len(), alloc).fill_sorted(pairs)
    }

    fn fill_sorted(mut self, pairs: &[(CellId, Name)]) -> Self {
        with alloc = self.alloc.local() {
            for &(cell, reader) in pairs {
                if self.keys.last() != Some(&cell) {
                    if !self.keys.is_empty() {
                        self.ends.push_end(self.items.len());
                    }
                    self.keys.push(cell);
                }
                self.items.push(reader);
            }
            if !self.keys.is_empty() {
                self.ends.push_end(self.items.len());
            }
        }
        self.reindex();
        self
    }

    /// Rebuilds a canonical CSR reverse index from every row's reads in `rows`.
    pub fn from_rows(rows: &SMap<'a, Name, Row<'a>>, alloc: SharedAlloc<'a>) -> Readers<'a> {
        let total = rows.values().fold(0usize, |n, row| n.saturating_add(row.reads.len()));
        let mut pairs = guarded_column(total, alloc.local());
        with alloc = alloc.local() {
            for (&name, row) in rows.iter() {
                for &(id, _) in row.reads.iter() {
                    pairs.push((id, name));
                }
            }
        }
        Self::from_cap_pairs(&mut pairs, alloc)
    }

    pub(crate) fn from_cap_pairs(pairs: &mut CapVec<(CellId, Name)>, alloc: SharedAlloc<'a>) -> Self {
        crate::readers::canonicalize_in_place(pairs);
        pairs.dedup();
        Self::from_sorted_pairs(pairs, alloc)
    }

    /// Restore from scratch pairs. Reserve all four columns under one owner
    /// before filling, including the final widths of both index columns.
    pub(crate) fn try_from_cap_pairs(
        pairs: &mut CapVec<(CellId, Name)>,
        alloc: SharedAlloc<'a>,
    ) -> Result<Self, blaze_own::AllocFailure> {
        crate::readers::canonicalize_in_place(pairs);
        pairs.dedup();
        let cells = Self::distinct_cells(pairs);
        let slots = Self::slot_count(cells).ok_or(blaze_own::AllocFailure::CapacityOverflow {
            what: "reader slots", len: cells, additional: cells,
        })?;
        let mut out = Self::new_in(alloc);
        let cap = alloc.local();
        with alloc = cap {
            out.keys.try_reserve_exact(cells)?;
            out.items.try_reserve_exact(pairs.len())?;
            out.ends.release(cap);
            out.ends = IndexVec::try_column(cells, u32::try_from(pairs.len()).is_ok())?;
            out.slots.release(cap);
            out.slots = IndexVec::try_column(slots, Self::compact_slots(cells))?;
        }
        Ok(out.fill_sorted(pairs))
    }

    /// Inserts a single `(cell, reader)` edge while preserving sorted CSR invariants.
    /// Prefer [`Readers::from_pairs`], [`Readers::from_rows`], or [`Readers::apply_edits`] for
    /// bulk construction.
    pub fn insert(&mut self, id: CellId, reader: Name) {
        if self.get(&id).is_some_and(|existing| existing.binary_search(&reader).is_ok()) {
            return;
        }
        let edits = ReaderEdits::from_single(id, reader, true, self.alloc);
        self.apply_edits(&edits);
    }

    /// Applies sorted membership `edits` (`true` = add, `false` = remove) to `self` in one linear
    /// pass, allocating only flat CSR buffers (`keys` + `items` + `ends`) and zero per-cell heap nodes.
    pub fn apply_edits(&mut self, edits: &ReaderEdits<'_>) {
        if edits.is_empty() {
            return;
        }
        let alloc = self.alloc;
        if self.is_empty() {
            // Single-pass cold construction: decode each compact edit edge once instead of three
            // times (count, `any`, `push_row`). On a cold build every edit is an addition, so
            // pre-sizing `items` to `edits.len()` avoids reallocating the 33-byte `Name`
            // column.
            let total = edits.len();
            let est_cells = (total / 4).saturating_add(usize::from(total % 4 != 0));
            let mut next = Self::with_capacity(est_cells, total, alloc);
            with alloc = alloc.local() {
                for (id, delta) in edits.iter() {
                    let start = next.items.len();
                    next.items.extend_from_iter(delta.iter().filter_map(|(reader, added)| added.then_some(reader)));
                    if next.items.len() != start {
                        next.keys.push(id);
                        next.ends.push_end(next.items.len());
                    }
                }
            }
            next.reindex();
            *self = next;
            return;
        }

        let mut edit_cells = 0usize;
        let mut added_edges = 0usize;
        for (_, delta) in edits.iter() {
            edit_cells = edit_cells.saturating_add(1);
            for (_, added) in delta.iter() {
                if added {
                    added_edges = added_edges.saturating_add(1);
                }
            }
        }
        let est_cells = self.keys.len().saturating_add(edit_cells);
        let est_edges = self.items.len().saturating_add(added_edges);
        let mut next = Self::with_capacity(est_cells, est_edges, alloc);
        let mut scratch = guarded_column(0, alloc.local());

        let mut old_iter = self.iter().peekable();
        let mut edit_iter = edits.iter().peekable();
        loop {
            match (old_iter.peek(), edit_iter.peek()) {
                (None, None) => break,
                (Some(_), None) => {
                    if let Some((&id, old_slice)) = old_iter.next() {
                        next.push_csr_slice(id, old_slice);
                    }
                }
                (None, Some(_)) => {
                    if let Some((id, delta)) = edit_iter.next() {
                        scratch.clear();
                        for (reader, added) in delta.iter() {
                            if added {
                                with alloc = alloc.local() { scratch.push(reader) }
                            }
                        }
                        if !scratch.is_empty() {
                            next.push_csr_slice(id, &scratch);
                        }
                    }
                }
                (Some(&(old_id, _)), Some(&(edit_id, _))) => match old_id.cmp(&edit_id) {
                    core::cmp::Ordering::Less => {
                        if let Some((&id, old_slice)) = old_iter.next() {
                            next.push_csr_slice(id, old_slice);
                        }
                    }
                    core::cmp::Ordering::Greater => {
                        if let Some((id, delta)) = edit_iter.next() {
                            scratch.clear();
                            for (reader, added) in delta.iter() {
                                if added {
                                    with alloc = alloc.local() { scratch.push(reader) }
                                }
                            }
                            if !scratch.is_empty() {
                                next.push_csr_slice(id, &scratch);
                            }
                        }
                    }
                    core::cmp::Ordering::Equal => {
                        let Some((&id, old_slice)) = old_iter.next() else { break };
                        let Some((_, delta)) = edit_iter.next() else { break };
                        scratch.clear();
                        let mut oi = old_slice.iter().copied().peekable();
                        let mut di = delta.iter().peekable();
                        loop {
                            match (oi.peek().copied(), di.peek().copied()) {
                                (None, None) => break,
                                (Some(o), None) => {
                                    with alloc = alloc.local() { scratch.push(o) }
                                    let _ = oi.next();
                                }
                                (None, Some((d, added))) => {
                                    if added {
                                        with alloc = alloc.local() { scratch.push(d) }
                                    }
                                    let _ = di.next();
                                }
                                (Some(o), Some((d, added))) => match o.cmp(&d) {
                                    core::cmp::Ordering::Less => {
                                        with alloc = alloc.local() { scratch.push(o) }
                                        let _ = oi.next();
                                    }
                                    core::cmp::Ordering::Greater => {
                                        if added {
                                            with alloc = alloc.local() { scratch.push(d) }
                                        }
                                        let _ = di.next();
                                    }
                                    core::cmp::Ordering::Equal => {
                                        if added {
                                            with alloc = alloc.local() { scratch.push(o) }
                                        }
                                        let _ = oi.next();
                                        let _ = di.next();
                                    }
                                },
                            }
                        }
                        if !scratch.is_empty() {
                            next.push_csr_slice(id, &scratch);
                        }
                    }
                },
            }
        }
        drop(old_iter);
        swap_linear(&mut self.slots, &mut next.slots);
        next.reindex();
        *self = next;
    }
}

impl PartialEq for Readers<'_> {
    fn eq(&self, other: &Self) -> bool {
        self.keys == other.keys && self.ends == other.ends && self.items == other.items
    }
}

impl Eq for Readers<'_> {}

impl fmt::Debug for Readers<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_map().entries(self.iter()).finish()
    }
}

/// The answer: every row, every cell's digest, the reverse index, and what is owed. `Sync`: a
/// phase's workers read it at once through a [`View`].
pub struct Answer<'a> {
    /// The authenticated base of a restarted request. Its rows stay in the store.
    pub(crate) stored: Option<&'a dyn crate::StoredPages>,
    /// A stored page contradicted another during an infallible lookup.
    pub(crate) invalid_page: core::sync::atomic::AtomicBool,
    /// A folded request over that base, including removals for the page writer.
    pub(crate) work: Option<crate::Work<'a>>,
    /// Established after the base tables have been populated, then maintained by their fold.
    pub(crate) read_audit: Option<Result<ReadAudit<'a>, LastError>>,
    pub serial: Gen,
    pub rows: SMap<'a, Name, Row<'a>>,
    /// Each cell's digest and the request it last moved in.
    pub cells: CellTable<'a, (ContentId, Gen)>,
    /// Each cell's readers, stored flat as sorted keys + CSR columns (zero per-cell B-tree nodes).
    pub readers: Readers<'a>,
    /// Optional 128-bit `ModBloom` filters attached to `(ModNames/ModExports cell, reader)` edges.
    pub reader_blooms: SMap<'a, (CellId, Name), crate::overlay::ModBloom>,
    /// Each file's planned tasks, sorted.
    pub by_file: SMap<'a, Name, SVec<'a, Name>>,
    /// Cells that moved while a reader of them was not run, with the request they moved in.
    pub owed_cells: SMap<'a, CellId, Gen>,
    /// Tasks whose key moved while the scope did not run them (no row of today's), and tasks
    /// answered with a record right for one request only (invariant 13: their row is today's
    /// record, kept, and entered again by the next request that reaches it).
    pub owed_tasks: SMap<'a, Name, Planned>,
    pub with_findings: SSet<'a, Name>,
}

impl<'a> Answer<'a> {
    pub fn new_in(alloc: SharedAlloc<'a>) -> Answer<'a> {
        Answer {
            stored: None,
            invalid_page: core::sync::atomic::AtomicBool::new(false),
            work: None,
            read_audit: None,
            serial: Gen(0),
            rows: BTreeMap::new_in(alloc),
            cells: CellTable::new_in(alloc),
            readers: Readers::new_in(alloc),
            reader_blooms: BTreeMap::new_in(alloc),
            by_file: BTreeMap::new_in(alloc),
            owed_cells: BTreeMap::new_in(alloc),
            owed_tasks: BTreeMap::new_in(alloc),
            with_findings: BTreeSet::new_in(alloc),
        }
    }

    /// Attaches a 128-bit `ModBloom` filter to `(cell, reader)` in both the full answer map
    /// (`save_edit`) and the incremental `Work` delta (`save_changes`), coalescing via bitwise OR.
    pub fn insert_reader_bloom(&mut self, cell: CellId, reader: Name, bloom: crate::overlay::ModBloom) {
        let combined = match self.reader_blooms.get(&(cell, reader)) {
            Some(&prev) => prev.union(bloom),
            None => bloom,
        };
        self.reader_blooms.insert((cell, reader), combined);
        if let Some(work) = self.work.as_mut() {
            work.reader_blooms.insert((cell, reader), Some(combined));
        }
    }

    /// The cell's digest today ([`ABSENT`]: no task defines it).
    pub fn cell(&self, id: &CellId) -> ContentId {
        <Self as LastAnswer>::content(self, *id)
    }

    /// Whether this request removed any reader from any cell of task kind `kind` (in the folded
    /// incremental work delta). Returns `true` when there is no incremental base (`work` is `None`).
    pub fn any_reader_removed_of(&self, kind: blaze_drive::Kind) -> bool {
        let Some(work) = &self.work else { return true };
        work.readers.any_removed_of(kind)
    }

    /// Whether this request removed any reader from `cell` (in the folded incremental work delta).
    /// Returns `true` when there is no incremental base (`work` is `None`).
    pub fn reader_removed(&self, cell: CellId) -> bool {
        let Some(work) = &self.work else { return true };
        work.readers.edits_of(cell).is_some_and(|delta| delta.iter().any(|(_, added)| !added))
    }

    /// Establish the base proof once. An explicit audit of a paged answer visits its rows.
    pub fn certify_reads(&mut self, alloc: SharedAlloc<'a>) {
        if self.read_audit.is_none() {
            self.read_audit = Some(if self.stored.is_some() {
                ReadAudit::from_pages(self, alloc)
            } else {
                Ok(ReadAudit::from_answer(self, alloc))
            });
        }
    }

    /// The proof carried from the certified base through every intervening fold.
    pub fn read_audit(&self) -> Result<&ReadAudit<'a>, EngineError> {
        if let Some(error) = self.refusal() {
            return Err(error.into());
        }
        self.read_audit.as_ref().ok_or(EngineError::MissingReadAudit { serial: self.serial })?
            .as_ref().map_err(|error| EngineError::from(*error))
    }

    /// The rows with findings the scope runs, by name; a row outside it keeps its findings
    /// unprinted (invariant 6). A row whose facts cannot be read fails the whole list (its
    /// findings would otherwise go unprinted with nothing said).
    pub fn prints<S: Scope>(&self, scope: &S) -> Result<CapVec<(Name, u32)>, LastError> using alloc: Alloc<'_> {
        let mut out = LinearGuard::new(CapVec::new(), |v: CapVec<(Name, u32)>| v.drop_with(alloc));
        for name in self.with_findings.iter() {
            let row = self.row_facts(*name)?.ok_or(LastError::FindingRow { task: *name })?;
            if row.inline || scope.runs(&row.planned(*name)) {
                out.push((*name, row.findings));
            }
        }
        Ok(LinearGuard::dismiss(out))
    }
}

fn repeated_name(names: &[Name]) -> Option<Name> {
    names.iter().zip(names.iter().skip(1)).find_map(|(&a, &b)| (a == b).then_some(a))
}

/// Whether `row` holds exactly the result `done` (rule 21: two records under one name are equal
/// bytes or a refusal).
fn same(row: &Row<'_>, done: &Done<'_>) -> bool {
    row.key == done.key
        && row.out == done.out
        && row.defines.as_slice() == done.defines.as_slice()
        && row.reads.as_slice() == done.reads.as_slice()
        && row.findings == done.findings
        && row.failed == done.failed
}

/// What a request runs (`check`: every body asked; `run`: its closure's). The walk is global:
/// what it does not run is still planned and compared, and owed (invariant 5).
pub trait Scope {
    fn runs(&self, task: &Planned) -> bool;
}

/// A scope that runs everything.
pub struct Everything;

impl Scope for Everything {
    fn runs(&self, _: &Planned) -> bool {
        true
    }
}

/// A request's input from the sweep: each changed, new or gone file with every task its outline
/// plans today (none for a gone file).
pub struct Edit<'e> {
    pub files: &'e [(Name, &'e [Planned])],
}

/// A bug the simulation plants to show its oracle catches it. Always `None` outside the tests.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Plant {
    None,
    /// The owed cells are dropped at the finish: a reader a narrower scope did not run is never
    /// entered when the scope reaches it again.
    OwedForgotten,
    /// A candidate whose key stands is valid without its reads compared.
    ReadsNotCompared,
    /// Records made inline are not merged.
    MadeDropped,
    /// A failed task writes no row and is owed, so every later request enters it again (tempo,
    /// tag g090627: 744 bodies with no record made nothing-changed 25 s instead of 0.09 s).
    FailureNotKept,
    /// A task entered for a moved read is said to be entered for its key.
    WrongCause,
    /// A row's reads are compared from the last: a later read, which may exist only because of an
    /// earlier answer, is looked up first (invariant 9).
    LaterReadFirst,
    /// A made row is entered for its own moved read whether or not a row still needs it, and
    /// never retired when its last reader goes (invariant 10).
    RemakesUnneeded,
    /// A grower's growth it no longer names is kept (invariant 11).
    GrownNotRetired,
    /// Planted in the simulation's tasks, not here: a task that hits or makes a made record
    /// records no read of it (invariant 12).
    HitWithoutReads,
    /// A reader of a cell moved in its own stage and wave is dropped instead of entered at the
    /// next wave: left stale for a request (invariant 2).
    SameStageStale,
    /// The overlay answers a cell's readers from the last answer alone, ignoring the readers
    /// this request dropped (overlay.rs, shadowing rule 3): a row that no longer reads a made
    /// record still keeps it (last_sim.rs's control).
    ReadersStale,
    /// A cell re-made to equal bytes counts as moved for the generation rule (overlay.rs
    /// "Generations"): inside the request (`Overlay::moved_now`) and at its end
    /// (`Generations::moved`), every define of a row put again advances (last_gen_sim.rs's control).
    GenIdenticalMoves,
    /// `Overlay::saw`'s generation branch ignores this request's moves: a reader of the last
    /// answer is taken to have seen a cell this request moved (last_gen_sim.rs's control).
    GenSawIgnoresRequest,
    /// `Overlay::saw` walks the read list again, as before plan row B1, in place of the search
    /// (finish_scale_sim.rs's control: its reads-compared bound breaks).
    LinearSaw,
    /// A row taken out of the tables does not leave the stale counts of the cells it read
    /// (overlay.rs "Stale counts"): a cell every reader now saw stays owed (finish_scale_sim.rs's
    /// control).
    StaleKeptOnTake,
    /// The column reader index (readers.rs `Paired`) loses the last reader of a cell from each
    /// question's answer: readers_sim.rs's differential test, against the old index, catches it.
    LastReaderDropped,
    /// Replace a row's entire reader set even when most reads stand.
    RewriteAllMemberships,
    /// Drop a removal while handing the finished delta to the next answer.
    LostReaderTombstone,
    /// Classify changed memberships but miss standing readers of a newly present or absent row.
    SkipDefinerReaders,
    /// An owed row is owed BEFORE its result is applied, so `apply`'s `unowe` takes the mark the
    /// row was made with (invariant 13): owed_rows_sim.rs's control.
    OwedBeforeUnowe,
    /// A request that holds an owed task is certified when nothing else moved (invariant 13):
    /// owed_rows_sim.rs's control.
    OwedRowCertified,
    /// A result its stage pushed owed ([`Stands::OwedNextRequest`], a fault in the simulation) is
    /// left standing on its key and reads instead of owed (invariants 7 and 13): owed_rows_sim.rs's
    /// control.
    PushedOwedLeftStanding,
    /// Drops one bit from a `ModBloom` wake mask or reader bloom filter, causing a false negative
    /// on Bloom-filtered `ModNames`/`ModExports` wake (pages_sim.rs & readers_sim.rs control).
    DropBloomBit,
    /// Reuses a tombstoned `TaskId` in `TaskTable` for a newly interned `Name` (pages_sim.rs
    /// control).
    StaleTaskIdReuse,
    /// Skips bumping a moved cell's generation in `Work::generations`, leaving a generation-checked
    /// reader falsely standing (last_gen_sim.rs & pages_sim.rs control).
    SkipGenerationBump,
}

/// What one request did.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct Report {
    /// Tasks entered, planned or inline, and results merged: equal in every request.
    pub entered: u32,
    pub results: u32,
    pub made: u32,
    /// Candidates the scope did not run.
    pub not_run: u32,
    pub failed: u32,
    pub phases: u32,
    /// Nothing entered, nothing moved and no owed task held: the answer is the last one, and
    /// nothing in it is right for one request only or owed to a later scope (invariant 13).
    pub certified: bool,
    /// Owed rows the answer holds at the finish: owed tasks whose row is under today's key (the
    /// plan this request gave, else the one owed), a record right for one request only or a row
    /// owed while its key moved and moved back (invariant 13).
    pub owed_rows: u32,
    /// Owed names the merges took from the buffers, before the dedup: the length of the one sort
    /// a merge does for them (the floor, rule 67: O(k log k) a phase for k names, and nothing
    /// when none is listed).
    pub owed_merged: u32,
    /// Each stage's entries, by [`Stage::index`].
    pub stages: [StageCount; STAGES],
    /// Reads looked up to decide whether a candidate stands: each candidate's walk stops at its
    /// first moved read (invariant 9).
    pub compared: u32,
    /// Rows retired: dropped by their file or grower, or made records nobody reads (invariant 10).
    pub retired: u32,
    /// Tasks grown into later phases by merged results (invariant 11).
    pub grown: u32,
    /// What settling the owed cells cost (plan row B1).
    pub settle: Settle,
    /// What the request's reader index held and cost (readers.rs): read edges, bytes an edge,
    /// allocations in all and the most one phase's merge made. Not a decision: two strategies
    /// of the index decide alike and cost otherwise.
    pub index: IndexCost,
}

/// What settling the owed cells cost: the profile's `finish:` line (plan row B1).
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct Settle {
    /// Owed cells at the finish, before settling.
    pub owed: u32,
    /// Of those, the cells every reader's row saw: no longer owed.
    pub settled: u32,
    /// `Overlay::saw` questions: each reader of each cell visited (`readers_of`), and each read
    /// of a counted cell by a row taken out (overlay.rs "Stale counts").
    pub saw_calls: u64,
    /// Reads compared by point probes or by a shared batch scan.
    pub compared: u64,
    /// The finish's wall time: set by the caller, which holds the clock (rule 75); 0 here.
    pub finish_ns: u64,
}

/// The most tasks one grower may grow in a request (rule 18): a crate's macros made more items
/// than this, or a grower loops.
pub const GROWN_CAP: usize = 1 << 20;

/// The highest wave a same-stage read may raise a reader to (rule 18, invariant 2): a chain of
/// heads reading heads deeper than this, or a cycle of them, is refused by name.
pub const WAVE_CAP: u16 = 1 << 12;

/// Why a request stopped. Each names the thing (rule 19).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum EngineError {
    /// A request column could not grow.
    Alloc { error: blaze_own::AllocFailure },
    /// A membership write or its canonical rank exceeded the reverse index's limits.
    ReaderIndex { error: ReaderIndexOverflow },
    /// A task the phase named got no result.
    NoResult { name: Name },
    /// A result for a task the phase did not name.
    Unplanned { name: Name },
    /// Two results under one name differ (rule 21).
    TwoValues { name: Name },
    /// A result's key is not its task's.
    KeyMoved { name: Name, planned: Key, got: Key },
    /// A cell moved in `phase` and `reader` reads it in the same or an earlier phase.
    BackwardRead { reader: Name, read: CellId, reader_phase: Phase, phase: Phase },
    /// A phase was merged with no phase open, or a phase opened with one not merged.
    OutOfTurn,
    /// A consumer was left pending when the driver finished the request.
    StillPending { phase: Phase, name: Name },
    /// A result still reads an old digest of a cell that moved while the task ran.
    UnsettledRead { reader: Name, read: CellId },
    /// The ready path (ready.rs R1): `read` moved after `reader` merged this request having seen
    /// another digest of it. The driver answered the read before its producer was final.
    ReadAfterMerge { reader: Name, read: CellId },
    /// `name`'s result reads `read` twice: a read list holds each cell once (invariant 9).
    ReadTwice { name: Name, read: CellId },
    /// `reader` made the record `made` inline and its result reads no cell of it (invariant 12:
    /// every hit is a read).
    HitWithoutReads { reader: Name, made: Name },
    /// The purported maker of an inline record is absent from both result columns.
    MissingMaker { reader: Name, made: Name },
    /// `reader` reads `read`, moved at wave `wave` of its own stage, and the next wave would pass
    /// [`WAVE_CAP`] (rule 18, invariant 2): a same-stage chain that deep, or a cycle.
    WaveTooDeep { reader: Name, read: CellId, wave: u16 },
    /// `name` was grown into `phase`, at or before `passed`, the phase its grower ran in or the
    /// last phase the request passed (invariant 11).
    GrownLate { by: Name, name: Name, phase: Phase, passed: Phase },
    /// `by` grew tasks and has no result merged this request.
    GrownByUnmerged { by: Name },
    /// `by` grew twice in one request: a grower's growth is given whole, once.
    GrownTwice { by: Name },
    /// `by` is its own file's namesake (an outline): its file's plan is listed under its name,
    /// so it grows nothing.
    GrownByFile { by: Name },
    /// `name`, grown by `by`, names another grower in its `file`.
    GrownForeign { by: Name, name: Name },
    /// `by` grew `count` tasks, past [`GROWN_CAP`] (rule 18).
    GrownTooMany { by: Name, count: usize },
    /// A file found while the request ran ([`Engine::plan_file`], invariant 14) plans `name` into
    /// `phase`, which is not after `passed`, the phase already admitted: only the file's
    /// own outline is filed at once; every other task of it must still be ahead.
    FiledLate { file: Name, name: Name, phase: Phase, passed: Phase },
    /// [`Engine::plan_file`] of a file this request already plans or merged: a file's plan is
    /// given once a request (invariant 14).
    FiledTwice { file: Name },
    /// [`Engine::plan_file`] of `file` was given `name`, whose own file is another, or whose
    /// plan holds no task named `file` (its outline): a file's plan is its own (invariant 14).
    FiledForeign { file: Name, name: Name },
    /// [`Engine::plan_file`] of `file` with no outline (a file planned again after the names
    /// said what they read), but no row of its outline stands or was merged under the plan's
    /// key: only a file this request already planned is planned again (invariant 14).
    FiledUnplanned { file: Name },
    /// The last answer refused a question (last.rs): it contradicts itself.
    Last { error: LastError },
    /// The last answer names a `what` (a task, a cell) its dictionary does not: in the row, the
    /// reader list or the plan of `by`, or among the owed cells (`None`).
    LastUnnamed { what: &'static str, by: Option<Name> },
    /// A task's question to the last answer through its view was refused (overlay.rs
    /// `Overlay::refuse`): the phase's merge stops (`None`: found at the finish, before any
    /// phase merged).
    ViewRefused { phase: Option<Phase> },
    /// `name`'s result reads `count` cells, past [`READS_CAP`] (rule 18).
    ReadsTooMany { name: Name, count: usize },
    /// The stale count of `cell` (overlay.rs "Stale counts") went below zero, or the cell is owed
    /// at the finish and was never counted: the reverse index and the rows disagree.
    StaleCount { cell: CellId },
    /// This form neither established a base read audit nor carried one through the fold.
    MissingReadAudit { serial: Gen },
    AuditBase { expected: Key, recorded: Key },
    AuditCount { base: Key, field: &'static str, count: u64, limit: u64 },
    AuditWitness { base: Key, reader: Name, cell: CellId },
}

impl From<blaze_own::AllocFailure> for EngineError {
    fn from(error: blaze_own::AllocFailure) -> Self {
        Self::Alloc { error }
    }
}

impl From<LastError> for EngineError {
    fn from(error: LastError) -> EngineError {
        EngineError::Last { error }
    }
}

impl From<ReaderIndexOverflow> for EngineError {
    fn from(error: ReaderIndexOverflow) -> EngineError {
        EngineError::ReaderIndex { error }
    }
}

impl fmt::Display for EngineError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            EngineError::Alloc { error } => write!(f, "engine allocation: {error}"),
            EngineError::MissingMaker { reader, made } => write!(f, "no result for {reader:?}, maker of {made:?}"),
            EngineError::ReaderIndex { error } => write!(f, "reverse index: {error}"),
            EngineError::NoResult { name } => write!(f, "{name:?} was entered and gave no result (engine.rs `merge`)"),
            EngineError::Unplanned { name } => write!(f, "a result for {name:?}, which the phase did not enter (engine.rs `merge`)"),
            EngineError::TwoValues { name } => write!(f, "two different results for {name:?} (rule 21, engine.rs `merge`)"),
            EngineError::KeyMoved { name, planned, got } => {
                write!(f, "{name:?}'s result has key {got:?}, its task {planned:?} (engine.rs `merge`)")
            }
            EngineError::BackwardRead { reader, read, reader_phase, phase } => write!(
                f,
                "{read:?} moved in {phase:?} and {reader:?} reads it in {reader_phase:?}: a phase reads only earlier ones (invariant 2)"
            ),
            EngineError::OutOfTurn => write!(f, "a merge with no phase open, or a phase opened before the last merged (engine.rs)"),
            EngineError::StillPending { phase, name } => write!(f, "{name:?} in {phase:?} was still waiting for its producers at finish (engine.rs)"),
            EngineError::UnsettledRead { reader, read } => write!(f, "{reader:?} returned an old digest of {read:?}, which moved while it ran (engine.rs)"),
            EngineError::ReadAfterMerge { reader, read } => write!(
                f,
                "{read:?} moved after {reader:?} merged this request having seen another digest of it: the read was answered before its producer was final (ready.rs R1, engine.rs `readers_of`)"
            ),
            EngineError::ReadTwice { name, read } => {
                write!(f, "{name:?}'s result reads {read:?} twice: a read list holds each cell once, at its first read (engine.rs invariant 9)")
            }
            EngineError::HitWithoutReads { reader, made } => {
                write!(f, "{reader:?} made the record {made:?} and read none of its cells: every hit is a read (engine.rs invariant 12)")
            }
            EngineError::WaveTooDeep { reader, read, wave } => write!(
                f,
                "{reader:?} reads {read:?}, moved at wave {wave} of its own stage: past the cap of {WAVE_CAP} waves, a chain too deep or a cycle (rule 18, engine.rs invariant 2)"
            ),
            EngineError::GrownLate { by, name, phase, passed } => {
                write!(f, "{by:?} grew {name:?} into {phase:?}, which is not after {passed:?}: a phase is grown before it starts (engine.rs invariant 11)")
            }
            EngineError::GrownByUnmerged { by } => write!(f, "{by:?} grew tasks with no result merged this request (engine.rs `grow`)"),
            EngineError::GrownTwice { by } => write!(f, "{by:?} grew twice in one request: a growth is given whole, once (engine.rs `grow`)"),
            EngineError::GrownByFile { by } => {
                write!(f, "{by:?} is its file's namesake, whose plan is listed under its name: it cannot grow (engine.rs `grow`)")
            }
            EngineError::GrownForeign { by, name } => write!(f, "{name:?}, grown by {by:?}, names another grower as its file (engine.rs `grow`)"),
            EngineError::GrownTooMany { by, count } => {
                write!(f, "{by:?} grew {count} tasks, past the cap of {GROWN_CAP} (rule 18, engine.rs `grow`)")
            }
            EngineError::FiledLate { file, name, phase, passed } => write!(
                f,
                "the file {file:?}, found while the request ran, plans {name:?} into {phase:?}, which is not after its admission boundary {passed:?} (engine.rs invariant 14, `plan_file`)"
            ),
            EngineError::FiledTwice { file } => write!(f, "the file {file:?} was planned twice in one request: a found file's plan is given once (engine.rs invariant 14, `plan_file`)"),
            EngineError::FiledForeign { file, name } => {
                write!(f, "the plan given for the found file {file:?} holds {name:?}, which is not its own, or holds no outline of it (engine.rs invariant 14, `plan_file`)")
            }
            EngineError::FiledUnplanned { file } => write!(
                f,
                "the file {file:?} was planned again with no outline, but no row of its outline stands or was merged under the plan's key: only a file this request planned is planned again (engine.rs invariant 14, `plan_file`)"
            ),
            EngineError::Last { error } => write!(f, "{error} (engine.rs, read through overlay.rs)"),
            EngineError::LastUnnamed { what, by: Some(by) } => {
                write!(f, "the stored answer: {by:?}'s entry names {what} its dictionary does not (overlay.rs)")
            }
            EngineError::LastUnnamed { what, by: None } => write!(f, "the stored answer: {what} its dictionary does not name (overlay.rs)"),
            EngineError::ViewRefused { phase } => {
                write!(f, "a task of {phase:?} asked the stored answer through its view and was refused: the answer contradicts itself (overlay.rs `refuse`)")
            }
            EngineError::ReadsTooMany { name, count } => {
                write!(f, "{name:?}'s result reads {count} cells, past the cap of {READS_CAP} (rule 18, engine.rs `by_cell`)")
            }
            EngineError::StaleCount { cell } => write!(
                f,
                "the stale readers of {cell:?} were miscounted (below zero, or owed and never counted): the reverse index and the rows disagree (overlay.rs \"Stale counts\")"
            ),
            EngineError::MissingReadAudit { serial } => write!(f, "answer {} has no certified read audit (engine.rs)", serial.0),
            EngineError::AuditBase { expected, recorded } => write!(f, "read audit is for {recorded:?}, expected answer {expected:?}"),
            EngineError::AuditCount { base, field, count, limit } => write!(f, "answer {base:?}'s read audit has {count} {field}, past {limit}"),
            EngineError::AuditWitness { base, reader, cell } => write!(f, "answer {base:?}'s read audit requires sorted distinct undefined ordinary reads, refused {reader:?}'s {cell:?}"),
        }
    }
}

/// What a finished request gives: the next answer in the form the last answer's [`Fold`] gives
/// (`Answer` for `Engine<Answer>`).
pub struct Finished<'a, A = Answer<'a>> {
    pub answer: A,
    pub report: Report,
    /// The names entered, in phase order and name order within a phase.
    pub entered: SVec<'a, Name>,
    /// Why each was entered, in the same order as `entered`.
    pub causes: SVec<'a, Entered>,
    /// What the request's questions to the last answer cost (last.rs): the rows, reads and
    /// readers it was asked for, never the answer's size.
    pub touched: Touched,
}

/// The read-only view shared by a phase's workers. Its shared borrow freezes the cell tables
/// until the workers return. A merge or retirement that changes them needs the engine exclusively.
pub struct View<'e, 'a, L = Answer<'a>> {
    overlay: &'e Overlay<'a, L>,
}

impl<L> Clone for View<'_, '_, L> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<L> Copy for View<'_, '_, L> {}

impl<'e, 'a, L> View<'e, 'a, L> {
    /// The view of `overlay` alone, with no engine around it: what a stage's own code is run
    /// against outside a phase (blaze-cli engine_dry.rs runs the Outlines task this way, its
    /// result compared and never merged).
    pub fn from_overlay(overlay: &'e Overlay<'a, L>) -> Self {
        Self { overlay }
    }
}

/// Held at compile time: a view is shared by the workers and a buffer sent to one.
const _: () = {
    const fn sync<T: Sync + Copy>() {}
    const fn send<T: Send>() {}
    sync::<View<'static, 'static>>();
    send::<Buffer<'static>>();
};

impl<L: LastAnswer> View<'_, '_, L> {
    /// The cell's digest today: complete for every earlier phase.
    pub fn cell(&self, id: &CellId) -> ContentId {
        self.overlay.digest(id)
    }

    /// `name`'s row as it stands: merged this request, or standing from the last answer. A
    /// question the last answer refuses answers `None` and stops the phase's merge
    /// ([`EngineError::ViewRefused`]).
    pub fn row(&self, name: Name) -> Option<RowFacts> {
        match self.overlay.row(name) {
            Ok(found) => found,
            Err(_) => {
                self.overlay.refuse();
                None
            }
        }
    }

    /// A record a task needs inline (end-state.md D157), found standing: `name`'s row
    /// under `key`, owed nothing, every read of it today in its read order (the validation a
    /// planned task's row gets, invariant 8). The hit is one read: the caller reads the cells of
    /// it that it uses, as any cell, and none of the record's own reads, which the record keeps
    /// (invariant 12). `None`: no such row stands, and the task makes the record itself
    /// ([`Made`]), reading its cells the same way.
    pub fn hit(&self, name: Name, key: Key) -> Option<RowFacts> {
        let row = self.row(name)?;
        if row.key != key || self.overlay.owed(name).is_some() {
            return None;
        }
        match self.overlay.first_moved(name, false) {
            // Another worker may already have invalidated this view.
            Ok((None, _)) => (!self.overlay.refused()).then_some(row),
            Ok((Some(_), _)) => None,
            Err(_) => {
                self.overlay.refuse();
                None
            }
        }
    }
}

/// What a task's own code reads of today's answer: a cell's digest, whether a row failed, and a
/// record found standing. The one read seam between a kind's code and whoever drives it (D187):
/// the phase driver's [`View`], shared by its workers, and the `Ready` driver's recorded host
/// (kinds.rs [`crate::kinds::Recorded`], wrapped by blaze-cli engine_ready_check.rs
/// `HostCells`), one task's on the thread that runs it. Not a `Sync` supertrait: the recorded
/// host keeps its read log in a `RefCell` (one task, one thread), and a caller that shares the
/// reader across threads asks `Sync` of the type it holds (the phase path's `View` is).
pub trait CellDigests {
    /// The cell's digest today ([`blaze_drive::key::ABSENT`] when nothing defines it).
    fn cell(&self, id: &CellId) -> ContentId;
    /// Whether `name`'s row failed; `None` when the answer has no row of it.
    fn row_failed(&self, name: Name) -> Option<bool>;
    /// `name`'s row under `key`, standing today ([`View::hit`]).
    fn hit(&self, name: Name, key: Key) -> Option<RowFacts>;
}

impl<L: LastAnswer> CellDigests for View<'_, '_, L> {
    fn cell(&self, id: &CellId) -> ContentId {
        View::cell(self, id)
    }

    fn row_failed(&self, name: Name) -> Option<bool> {
        View::row(self, name).map(|row| row.failed)
    }

    fn hit(&self, name: Name, key: Key) -> Option<RowFacts> {
        View::hit(self, name, key)
    }
}

/// The pool behind a small trait, so the simulation drives it with 1 worker, N, or reversed, and
/// the driver with real threads.
pub trait Pool<'a> {
    /// What a worker hands each task: the system and the task's own frame on the driver's pool
    /// (bstd's `Cx`), nothing in the simulation's.
    type Cx: ?Sized;
    /// Runs every task once, each into one of `buffers` (a worker owns one buffer while it runs;
    /// `work` may be called from many threads at once).
    fn run(&mut self, tasks: &[Task], buffers: &mut [Buffer<'a>], work: &(dyn Fn(&Self::Cx, &Task, &mut Buffer<'a>) + Sync));
}

type Detached<'a> = Set<NameKey, DigestState, SharedAlloc<'a>>;

struct ReaderBatch<'a> {
    /// At request open the only writes are whole-row deletions.
    detached: Option<Detached<'a>>,
    /// Non-retired targets. All others in the batch have moved to ABSENT.
    owed: Option<CellTable<'a, ContentId>>,
    rows: Map<NameKey, (BatchRow<'a>, bool), DigestState, SharedAlloc<'a>>,
}

impl<'a> ReaderBatch<'a> {
    fn new_in(alloc: SharedAlloc<'a>) -> Self {
        Self {
            detached: None,
            owed: None,
            rows: Map::new(MapOpts { hasher: DigestState, alloc, capacity: None }),
        }
    }
}

/// Both columns are in name order. Preserve the old column's stack order,
/// including duplicate seeds, without searching the new plan per member.
fn removed_members<'s>(old: &'s [Name], mut current: &'s [Name]) -> impl Iterator<Item = Name> + 's {
    old.iter().copied().filter(move |name| {
        while let Some((next, rest)) = current.split_first() {
            if next >= name {
                break;
            }
            current = rest;
        }
        current.first() != Some(name)
    })
}

/// Reused columns share the allocator of the private membership map.
/// Keeping their teardown here lets finish move the public result fields out of Engine.
struct RequestScratch<'a> {
    edits: CapVec<(Name, bool)>,
    names: CapVec<Name>,
    found: CapVec<Planned>,
    tasks: CapVec<Task>,
    opened: CapVec<Cause>,
    body_members: SMap<'a, Name, CapVec<Name>>,
}

impl Drop for RequestScratch<'_> {
    fn drop(&mut self) {
        let alloc = self.body_members.allocator().local();
        replace_linear(&mut self.edits, CapVec::new()).drop_with(alloc);
        replace_linear(&mut self.names, CapVec::new()).drop_with(alloc);
        replace_linear(&mut self.found, CapVec::new()).drop_with(alloc);
        replace_linear(&mut self.tasks, CapVec::new()).drop_with(alloc);
        replace_linear(&mut self.opened, CapVec::new()).drop_with(alloc);
        for members in self.body_members.values_mut() {
            replace_linear(members, CapVec::new()).drop_with(alloc);
        }
    }
}

/// One request's engine, over the last answer in the form `L` (the module's "The last answer
/// and this request's writes"), keeping its writes to the reverse index in the strategy `R`
/// (readers.rs, rule 78: [`Paired`], columns, the engine's; `Mapped`, the old maps, for the
/// differential test).
pub struct Engine<'a, S: Scope, L = Answer<'a>, R = Paired<'a>> {
    alloc: SharedAlloc<'a>,
    #[cfg(test)]
    retire_probes: usize,
    /// This request's writes to the reverse index (shadowing rule 3's "less" and "plus").
    index: R,
    scratch: RequestScratch<'a>,
    tools: Tools,
    plant: Plant,
    scope: S,
    /// The last answer under this request's writes: every table question and every write.
    view: Overlay<'a, L>,
    serial: Gen,
    /// Candidates by phase.
    pending: SMap<'a, Phase, SSet<'a, Name>>,
    /// This request's plan of its changed files.
    planned: SMap<'a, Name, Planned>,
    /// Counts from the supplied edit, for a driver's per-wave plan report.
    edit_counts: SMap<'a, Phase, u32>,
    /// The open phase and its tasks, sorted by name.
    open: Option<Phase>,
    /// Entered work still running while the driver selects or files another batch.
    saved: SMap<'a, Phase, SMap<'a, Name, (Task, Cause)>>,
    /// Multiplicity of each file in `saved`, for admission while other files run.
    saved_files: SMap<'a, Name, usize>,
    /// Cells moved this request, stamped with the length of the append-only entered list.
    /// Each nonempty merge extends that list before moving any cells.
    moved: CellTable<'a, usize>,
    entered: SVec<'a, Name>,
    /// Where the last filed batch starts in `entered`: [`Engine::merged`].
    merged_from: usize,
    causes: SVec<'a, Entered>,
    report: Report,
    /// The highest phase taken, used for general task growth (invariant 11).
    passed: Option<Phase>,
    /// Downstream admission seals a file's plan even after the batch has been filed.
    file_passed: SMap<'a, Name, Phase>,
    /// Entry and filing each consume a batch and may fail after partially applying it.
    /// Arm OutOfTurn before calling user code with a transition in progress. A
    /// caught unwind must leave finish closed even when the batch is already gone.
    merge_error: Option<EngineError>,
    /// The growers that grew this request: each grows once.
    grew: SSet<'a, Name>,
    /// Made records that lost a reader: retired at finish unless one is left then
    /// (invariant 10, `retire_orphans`).
    orphans: SSet<'a, Name>,
    /// Driven by the ready driver ([`Engine::ready_path`]): every row merges once a request, so
    /// a moved cell whose reader merged this request having seen another digest is
    /// [`EngineError::ReadAfterMerge`] (ready.rs R1). Goes at the switch, the check made
    /// unconditional.
    ready: bool,
    /// Whether `last` held any prior rows or owed state (`serial != 0`, or non-empty owed sets).
    /// When `false` (cold build), `last` has zero prior readers for any cell defined during this
    /// request, enabling the cold `readers_of` and `finish` fast paths.
    has_prior_rows: bool,
    /// Whether any cell moved during this request observed at least one stale reader in
    /// [`Engine::readers_of`]. When `!has_prior_rows && !had_stale_cell`, every moved cell is
    /// already settled at `finish` with zero `Overlay::saw` or `owed_cells` churn.
    had_stale_cell: bool,
    /// Both endpoints of each Bloom-skipped stale edge. Replacing a reader or moving a
    /// cell again touches only its incident edges. Set order never determines wake order.
    bloom_skipped_by_reader: Map<NameKey, Skipped<'a, CellId>, DigestState, SharedAlloc<'a>>,
    bloom_skipped_by_cell: CellTable<'a, Skipped<'a, NameKey>>,
}

type Skipped<'a, T> = Set<T, DigestState, SharedAlloc<'a>>;

impl<'a, S: Scope, L: LastAnswer> Engine<'a, S, L, Paired<'a>> {
    /// [`Engine::with_index_in`] with the engine's reader index, the columns ([`Paired`]).
    pub fn new_in(tools: Tools, last: L, edit: &Edit<'_>, scope: S, plant: Plant, alloc: SharedAlloc<'a>) -> Result<Engine<'a, S, L>, EngineError> {
        Engine::with_index_in(tools, last, edit, scope, plant, alloc)
    }
}

impl<'a, S: Scope, L: LastAnswer, R: ReaderIndex<'a>> Engine<'a, S, L, R> {
    /// Plans a request from the last answer and the edit (invariant 1): each changed file's
    /// tasks whose key moved, its tasks gone (their cells move to absent), the owed tasks, and
    /// the readers of the owed cells. Its writes to the reverse index are kept in `R`.
    pub fn with_index_in(tools: Tools, last: L, edit: &Edit<'_>, scope: S, plant: Plant, alloc: SharedAlloc<'a>) -> Result<Engine<'a, S, L, R>, EngineError> {
        let previous = last.serial().0;
        let had_serial = previous != 0;
        let serial = Gen(previous.checked_add(1).ok_or(LastError::Answer(blaze_answer::AnswerError::Cap {
            what: "request serial", cap: u64::MAX,
        }))?);
        let view = Overlay::new_in(last, serial, plant, alloc)?;
        let mut engine = Engine {
            alloc,
            #[cfg(test)]
            retire_probes: 0,
            index: R::new_in(alloc, plant),
            scratch: RequestScratch {
                edits: CapVec::new(),
                names: CapVec::new(),
                found: CapVec::new(),
                tasks: CapVec::new(),
                opened: CapVec::new(),
                body_members: BTreeMap::new_in(alloc),
            },
            tools,
            plant,
            scope,
            view,
            serial,
            pending: BTreeMap::new_in(alloc),
            planned: BTreeMap::new_in(alloc),
            edit_counts: BTreeMap::new_in(alloc),
            open: None,
            saved: BTreeMap::new_in(alloc),
            saved_files: BTreeMap::new_in(alloc),
            moved: CellTable::new_in(alloc),
            entered: Vec::new_in(alloc),
            merged_from: 0,
            causes: Vec::new_in(alloc),
            report: Report::default(),
            passed: None,
            file_passed: BTreeMap::new_in(alloc),
            merge_error: None,
            grew: BTreeSet::new_in(alloc),
            orphans: BTreeSet::new_in(alloc),
            ready: false,
            has_prior_rows: had_serial,
            had_stale_cell: false,
            bloom_skipped_by_reader: Map::new(MapOpts { hasher: DigestState, alloc, capacity: None }),
            bloom_skipped_by_cell: CellTable::new_in(alloc),
        };
        // Both paths must see one complete plan per file. Overwriting a task here
        // would key it from the last entry but retire it through either owner.
        let mut files = Set::new(SetOpts { hasher: DigestState, alloc, capacity: None });
        for &(file, plan) in edit.files {
            if !files.insert(NameKey(file)) {
                return Err(EngineError::FiledTwice { file });
            }
            for &planned in plan {
                if planned.file != file {
                    return Err(EngineError::FiledForeign { file, name: planned.name });
                }
                if engine.planned.insert(planned.name, planned).is_some() {
                    return Err(EngineError::TwoValues { name: planned.name });
                }
                let count = engine.edit_counts.entry(planned.phase).or_insert(0);
                *count = count.saturating_add(1);
            }
        }
        drop(files);
        // Owed tasks arrive by name. Append to each file in that same order.
        let mut owed_before = LinearGuard::new(
            Map::new(MapOpts { hasher: DigestState, alloc, capacity: None }),
            |mut map: Map<NameKey, CapVec<Name>, DigestState, SharedAlloc<'a>>| {
                for names in map.values_mut() {
                    replace_linear(names, CapVec::new()).drop_with(alloc.local());
                }
            },
        );
        let cap = alloc.local();
        let prior_tasks = guard_column(with alloc = cap { engine.view.owed_tasks()? }, cap);
        for planned in prior_tasks.iter() {
            engine.has_prior_rows = true;
            with alloc = alloc.local() {
                owed_before.entry(NameKey(planned.file)).or_insert_with(CapVec::new)
                    .try_push(planned.name).map_err(|refused| refused.why)?;
            }
        }
        drop(prior_tasks);
        let mut cells = guard_column(with alloc = cap { engine.view.owed_cells()? }, cap);
        if !cells.is_empty() {
            engine.has_prior_rows = true;
        }
        let mut batch = ReaderBatch::new_in(alloc);
        if engine.plant == Plant::None {
            let mut retire_stack = guarded_column(0, alloc.local());
            let mut file_entries = LinearGuard::new(
                with alloc = cap { CapVec::try_with_capacity(edit.files.len())? },
                |v: CapVec<(Name, Option<crate::overlay::StandingKeys<'a>>, SVec<'a, Name>, &[Planned])>| v.drop_with(alloc.local()),
            );
            for (file, plan) in edit.files.iter() {
                let owed: &[Name] = owed_before.get(&NameKey(*file)).map_or(&[], |names| names.as_slice());
                if plan.is_empty() {
                    let old_names = guard_column(with alloc = cap { engine.view.take_file(*file) }?, cap);
                    if !old_names.is_empty() {
                        engine.has_prior_rows = true;
                        for name in old_names.iter() {
                            engine.view.unowe(*name);
                            with alloc = alloc.local() { retire_stack.try_push(*name).map_err(|refused| refused.why)?; }
                        }
                    }
                    for &name in owed {
                        engine.view.unowe(name);
                        with alloc = alloc.local() { retire_stack.try_push(name).map_err(|refused| refused.why)?; }
                    }
                    continue;
                }
                let mut old = engine.view.take_file_members(*file)?;
                if !old.names.is_empty() {
                    engine.has_prior_rows = true;
                }
                let mut names: SVec<'a, Name> = Vec::try_with_capacity_in(plan.len(), alloc)?;
                for planned in plan.iter() {
                    names.push(planned.name);
                }
                canonicalize(&mut names, Alloc::from(alloc), |&name| name_order(name))?;
                for name in removed_members(&old.names, &names).chain(removed_members(owed, &names)) {
                    engine.view.unowe(name);
                    with alloc = alloc.local() { retire_stack.try_push(name).map_err(|refused| refused.why)?; }
                }
                with alloc = alloc.local() { file_entries.push((*file, old.standing.take(), names, *plan)) }
            }
            batch.detached = Some(Set::new(SetOpts { hasher: DigestState, alloc, capacity: None }));
            engine.retire_batch(&mut retire_stack, None, Some((&mut batch, &cells)))?;
            // An owed cell retired above already visited the final reader set.
            // Publishing file membership below changes neither rows nor edges.
            cells.retain_mut(|id| !engine.moved.contains_key(id));
            file_entries.reverse();
            while let Some((file, standing, names, plan)) = file_entries.pop() {
                let standing_ref = standing.as_ref();
                for planned in plan.iter() {
                    let key = tools.key(planned.name, &planned.source);
                    if !engine.view.member_stands_with(file, standing_ref, planned.name, key)? {
                        engine.candidate(*planned, None)?;
                    }
                }
                if !names.is_empty() {
                    engine.view.put_file(file, names)?;
                }
            }
        } else {
            for (file, plan) in edit.files.iter() {
                let old = engine.view.take_file_members(*file)?;
                if !old.names.is_empty() {
                    engine.has_prior_rows = true;
                }
                let mut names: SVec<'a, Name> = Vec::try_with_capacity_in(plan.len(), alloc)?;
                for planned in plan.iter() {
                    names.push(planned.name);
                }
                names.sort_unstable();
                let owed: &[Name] = owed_before.get(&NameKey(*file)).map_or(&[], |names| names.as_slice());
                for name in removed_members(&old.names, &names).chain(removed_members(owed, &names)) {
                    engine.view.unowe(name);
                    engine.report.retired = engine.report.retired.saturating_add(u32::from(engine.view.row(name)?.is_some()));
                    engine.remove_row(name, None)?;
                }
                let standing = old.standing.as_ref();
                for planned in plan.iter() {
                    let key = tools.key(planned.name, &planned.source);
                    if !engine.view.member_stands_with(*file, standing, planned.name, key)? {
                        engine.candidate(*planned, None)?;
                    }
                }
                if !names.is_empty() {
                    engine.view.put_file(*file, names)?;
                }
            }
        }
        let owed = guard_column(with alloc = cap { engine.view.owed_tasks()? }, cap);
        for planned in owed.iter() {
            let planned = engine.planned.get(&planned.name).copied().unwrap_or(*planned);
            engine.candidate(planned, None)?;
        }
        let cache = (plant == Plant::None).then_some(&mut batch);
        engine.readers_of(&cells, None, cache)?;
        engine.view.check_last()?;
        Ok(engine)
    }

    /// Opens the next phase with anything to enter: `None` when none is left. A candidate the
    /// scope does not run is left as it is (invariant 5); one whose row is today's is not
    /// entered (invariant 4).
    pub fn next_phase(&mut self) -> Result<Option<Phase>, EngineError> {
        if let Some(error) = self.merge_error {
            return Err(error);
        }
        if self.open.is_some() || !self.saved.is_empty() {
            return Err(EngineError::OutOfTurn);
        }
        while let Some((phase, selected)) = self.pending.pop_first() {
            if self.enter(phase, selected.iter().copied())? {
                return Ok(Some(phase));
            }
        }
        Ok(None)
    }

    /// Selects among the earliest pending waves of the stages. A blocked candidate remains
    /// pending; another stage can run. Only [`Self::next_phase_in`] allows the driver to prove
    /// readiness across waves of one stage.
    pub fn next_phase_when(&mut self, ready: &mut dyn FnMut(Phase, Name) -> bool) -> Result<Option<Phase>, EngineError> {
        for stage in Stage::ALL {
            if self.open.is_some_and(|phase| phase.stage == stage) || self.saved.keys().any(|phase| phase.stage == stage) {
                continue;
            }
            if let Some(phase) = self.select(stage, false, &mut |phase, name, _| ready(phase, name))? {
                return Ok(Some(phase));
            }
        }
        Ok(None)
    }

    /// Opens a ready batch in this stage, even while another batch is running. `ready` checks
    /// the task's own producer edges, including same-stage edges. Its second argument asks if
    /// a producer is pending or entered but not yet filed. Neither query walks the last answer.
    pub fn next_phase_in(&mut self, stage: Stage, ready: &mut dyn FnMut(Name, &dyn Fn(Name) -> bool) -> bool) -> Result<Option<Phase>, EngineError> {
        self.select(stage, true, &mut |_, name, unsettled| ready(name, unsettled))
    }

    /// Forward-wake consumers whose producer edges the driver has sealed. Prefer a ready
    /// body over another head batch so an unrelated head wave cannot hold up the body.
    pub fn next_consumer_phase(
        &mut self,
        ready: &mut dyn FnMut(Stage, Name, &dyn Fn(Name) -> bool) -> bool,
    ) -> Result<Option<Phase>, EngineError> {
        for stage in [Stage::Bodies, Stage::Heads] {
            if let Some(phase) = self.next_phase_in(stage, &mut |name, unsettled| ready(stage, name, unsettled))? {
                return Ok(Some(phase));
            }
        }
        Ok(None)
    }

    fn unsettled(&self, name: Name) -> bool {
        self.in_flight(name) || self.pending.values().any(|names| names.contains(&name))
    }

    fn in_flight(&self, name: Name) -> bool {
        (self.open.is_some() && self.scratch.tasks.binary_search_by_key(&name, |task| task.planned.name).is_ok())
            || self.saved.values().any(|tasks| tasks.contains_key(&name))
    }

    /// Select only from the pending index. In particular, an empty frontier asks no task a
    /// readiness question and allocates no list proportional to the workspace.
    fn select(&mut self, stage: Stage, across_waves: bool, ready: &mut dyn FnMut(Phase, Name, &dyn Fn(Name) -> bool) -> bool) -> Result<Option<Phase>, EngineError> {
        if let Some(error) = self.merge_error {
            return Err(error);
        }
        let mut wave = 0;
        while let Some((&phase, names)) = self.pending.range(Phase::new(stage, wave)..=Phase::new(stage, u16::MAX)).next() {
            let mut selected = guarded_column(0, self.alloc.local());
            with alloc = self.alloc.local() { selected.try_extend_from_iter(names.iter().copied().filter(|name| ready(phase, *name, &|producer| self.unsettled(producer))))?; }
            let all = selected.len() == names.len();
            if all {
                self.pending.remove(&phase);
            } else if !selected.is_empty() {
                if let Some(pending) = self.pending.get_mut(&phase) {
                    for name in selected.iter() {
                        pending.remove(name);
                    }
                }
            }
            if !selected.is_empty() {
                self.save_open()?;
                if self.enter(phase, selected.iter().copied())? {
                    return Ok(Some(phase));
                }
            }
            if !all && !across_waves { break; }
            let Some(next) = phase.wave.checked_add(1) else { break };
            wave = next;
        }
        Ok(None)
    }

    fn save_open(&mut self) -> Result<(), EngineError> {
        if let Some(phase) = self.open.take() {
            self.merge_error = Some(EngineError::OutOfTurn);
            let alloc = self.alloc;
            let rows = self.saved.entry(phase).or_insert_with(|| BTreeMap::new_in(alloc));
            for (&task, &cause) in self.scratch.tasks.iter().zip(self.scratch.opened.iter()) {
                if rows.insert(task.planned.name, (task, cause)).is_some() {
                    let error = EngineError::TwoValues { name: task.planned.name };
                    self.merge_error = Some(error);
                    return Err(error);
                }
                let count = self.saved_files.entry(task.planned.file).or_insert(0);
                *count = count.checked_add(1).ok_or(EngineError::OutOfTurn)?;
            }
            self.scratch.tasks.clear();
            self.scratch.opened.clear();
            self.merge_error = None;
        }
        Ok(())
    }

    fn enter(&mut self, phase: Phase, selected: impl Iterator<Item = Name> + Clone) -> Result<bool, EngineError> {
        // The caller removed the selected names from pending. A cycle or other
        // refusal here must not leave a finishable request with those names lost.
        self.merge_error = Some(EngineError::OutOfTurn);
        let result = self.enter_selected(phase, selected);
        self.merge_error = result.err();
        result
    }

    fn enter_selected(&mut self, phase: Phase, selected: impl Iterator<Item = Name> + Clone) -> Result<bool, EngineError> {
        self.passed = Some(self.passed.map_or(phase, |passed| passed.max(phase)));
        self.scratch.tasks.clear();
        self.scratch.opened.clear();
        // The made rows to decide once this phase's other tasks are known: those pending, and
        // those a reader was deferred for (`consider`). Track membership in a `BTreeSet` so
        // deduplication stays O(N log N) instead of O(N^2) while preserving insertion order.
        let mut made_rows = guarded_column(0, self.alloc.local());
        let mut made_seen: SSet<'a, Name> = BTreeSet::new_in(self.alloc);
        for name in selected.clone() {
            if self.plant != Plant::RemakesUnneeded && !self.planned.contains_key(&name) && self.view.made_only(name)? {
                continue;
            }
            if let Some(stale) = self.consider(phase, name)?.filter(|&stale| made_seen.insert(stale)) {
                with alloc = self.alloc.local() { made_rows.try_push(stale).map_err(|refused| refused.why)?; }
            }
        }
        for name in selected {
            if self.plant != Plant::RemakesUnneeded && !self.planned.contains_key(&name) && self.view.made_only(name)? && made_seen.insert(name) {
                with alloc = self.alloc.local() { made_rows.try_push(name).map_err(|refused| refused.why)?; }
            }
        }
        // Revalidate a made row only if another row the scope runs, and this batch does not
        // enter, still needs it. A reader entered here makes its claim again if needed.
        let mut needed = guarded_column(0, self.alloc.local());
        for name in made_rows.iter() {
            if self.still_needed(*name)? && self.scratch.tasks.binary_search_by_key(name, |task| task.planned.name).is_err() {
                with alloc = self.alloc.local() { needed.try_push(*name).map_err(|refused| refused.why)?; }
            }
        }
        if !needed.is_empty() {
            for name in needed.iter() {
                // A made row reading a stale made row is deferred to the next wave like any reader.
                let _deferred_for = self.consider(phase, *name)?;
            }
            let cap = self.alloc.local();
            let mut pairs = guard_column(with alloc = cap { CapVec::try_with_capacity(self.scratch.tasks.len())? }, cap);
            for (task, cause) in self.scratch.tasks.iter().zip(self.scratch.opened.iter()) {
                with alloc = self.alloc.local() { pairs.push((*task, *cause)) }
            }
            pairs.sort_unstable_by_key(|(task, _)| task.planned.name);
            self.scratch.tasks.clear();
            self.scratch.opened.clear();
            for (task, cause) in pairs.iter() {
                with alloc = self.alloc.local() { self.scratch.tasks.push(*task) }
                with alloc = self.alloc.local() { self.scratch.opened.push(*cause) }
            }
        }
        if self.scratch.tasks.is_empty() {
            return Ok(false);
        }
        if phase.stage >= Stage::Heads {
            for task in self.scratch.tasks.iter() {
                let passed = self.file_passed.entry(task.planned.file).or_insert(phase);
                *passed = (*passed).max(phase);
            }
        }
        self.report.phases = self.report.phases.saturating_add(1);
        self.report.entered = self.report.entered.saturating_add(u32::try_from(self.scratch.tasks.len()).unwrap_or(u32::MAX));
        self.open = Some(phase);
        Ok(true)
    }

    /// Whether a candidate for `stage` remains pending. Drivers use this to keep a producer
    /// phase behind already-planned outline work before opening a consumer pipeline.
    pub fn has_pending_stage(&self, stage: Stage) -> bool {
        self.pending.range(Phase::new(stage, 0)..=Phase::new(stage, u16::MAX)).next().is_some()
    }

    /// Number of tasks of this phase in the input edit, including standing tasks.
    pub fn edited_phase_size(&self, phase: Phase) -> u32 {
        self.edit_counts.get(&phase).copied().unwrap_or(0)
    }

    /// Whether a pending task of `stage` satisfies a driver's producer predicate.
    pub fn has_pending_ready(&self, stage: Stage, ready: &mut dyn FnMut(Name) -> bool) -> bool {
        self.pending.range(Phase::new(stage, 0)..=Phase::new(stage, u16::MAX))
            .any(|(_, names)| names.iter().any(|name| ready(*name)))
    }

    /// Puts the candidate `name` in `phase`, being opened, when it is to be entered: a candidate
    /// the scope does not run is left as it is, owed by name when its key moved (invariant 5);
    /// one whose row is today's is not entered (invariant 4). Inside Heads and Bodies, one whose
    /// first moved read is a cell of a made row that is not today's (its own read moved) is put
    /// at the next wave instead, after the made row is re-validated, so its cause names the
    /// digest the cell holds today (invariant 2): the made row's name is returned, for the phase
    /// to decide it. If the made row is already running, the reader waits at its current wave.
    fn consider(&mut self, phase: Phase, name: Name) -> Result<Option<Name>, EngineError> {
        // Several producer waves can queue the same name before its first
        // entry. A saved batch owns it until merge validates its reads.
        if self.in_flight(name) {
            return Ok(None);
        }
        let Some(planned) = self.planned_of(name)? else { return Ok(None) };
        let key = self.tools.key(planned.name, &planned.source);
        if !self.scope.runs(&planned) {
            self.report.not_run = self.report.not_run.saturating_add(1);
            // Owed when its row is not under today's key; an owed task stays owed, its plan
            // made today's (invariant 13: an owed row whose key moved and moved back is owed
            // under today's plan, never under the one it was owed with).
            if self.view.owed(name).is_some() || !self.view.row(name)?.is_some_and(|row| row.key == key) {
                self.view.owe(planned);
            }
            return Ok(None);
        }
        // Why, or `None` when its row stands: no row, its key, the first read in read order that
        // moved (the walk stops there, invariant 9), owed.
        let reverse = self.plant == Plant::LaterReadFirst;
        let cause = match self.view.row(name)? {
            None => Some(Cause::New),
            Some(row) if row.key != key => Some(Cause::KeyMoved),
            Some(_) => {
                let owed = self.view.owed(name).is_some();
                if self.plant == Plant::ReadsNotCompared && !owed {
                    None
                } else {
                    let (moved, compared) = self.view.first_moved(name, reverse)?;
                    self.report.compared = self.report.compared.saturating_add(compared);
                    match moved {
                        Some(_) if self.plant == Plant::WrongCause => Some(Cause::KeyMoved),
                        Some(moved) => Some(moved),
                        None => owed.then_some(Cause::Owed),
                    }
                }
            }
        };
        let Some(cause) = cause else { return Ok(None) };
        if let Cause::ReadMoved { read, .. } = cause {
            if matches!(phase.stage, Stage::Heads | Stage::Bodies) && read.of != name && self.stale_made(read.of)? {
                let alloc = self.alloc;
                if self.in_flight(read.of) {
                    self.pending.entry(phase).or_insert_with(|| BTreeSet::new_in(alloc)).insert(name);
                    return Ok(None);
                }
                if phase.wave >= WAVE_CAP {
                    return Err(EngineError::WaveTooDeep { reader: name, read, wave: phase.wave });
                }
                self.pending.entry(Phase::new(phase.stage, phase.wave.saturating_add(1))).or_insert_with(|| BTreeSet::new_in(alloc)).insert(name);
                return Ok(Some(read.of));
            }
        }
        with alloc = self.alloc.local() {
            self.scratch.opened.try_reserve(1)?;
            self.scratch.tasks.try_reserve(1)?;
            self.scratch.opened.push(cause);
            self.scratch.tasks.push(Task { planned, key });
        }
        Ok(None)
    }

    /// Whether `name` is a made row whose row is not today's: a read of it moved (invariant 10).
    fn stale_made(&self, name: Name) -> Result<bool, EngineError> {
        Ok(!self.planned.contains_key(&name) && self.view.made_only(name)? && self.view.first_moved(name, false)?.0.is_some())
    }

    /// Whether the made row `made` is still needed by the request (invariant 10): a row other
    /// than itself reads one of its cells, the scope runs that row, and the phase being opened
    /// does not enter it (`self.scratch.tasks`, sorted by name, holds the phase's other tasks).
    fn still_needed(&mut self, made: Name) -> Result<bool, EngineError> {
        if self.view.row(made)?.is_none() {
            return Ok(false);
        }
        let mut names = guard_column(replace_linear(&mut self.scratch.names, CapVec::new()), self.alloc.local());
        let mut needed = false;
        let cap = self.alloc.local();
        let cells = guard_column(with alloc = cap { self.view.defines(made)? }, cap);
        for cell in cells.iter() {
            self.readers_into(CellId { of: made, cell: *cell }, &mut names)?;
            for reader in names.iter() {
                if *reader != made
                    && self.scratch.tasks.binary_search_by_key(reader, |task| task.planned.name).is_err()
                    && self.planned_of(*reader)?.is_some_and(|planned| self.scope.runs(&planned))
                {
                    needed = true;
                    break;
                }
            }
            if needed {
                break;
            }
        }
        swap_linear(&mut self.scratch.names, &mut *names);
        Ok(needed)
    }

    /// The tasks whose rows read `id`, ascending by name, into `out` (cleared first): the last
    /// answer's readers less those this request dropped, plus those it added (overlay.rs
    /// shadowing rule 3; `Plant::ReadersStale` drops the "less"). The index's writes are asked
    /// once, sorted by name, and merged with the prior readers in one pass.
    fn readers_into(&mut self, id: CellId, out: &mut CapVec<Name>) -> Result<(), EngineError> {
        self.base_readers_into(id, out)?;
        with alloc = self.alloc.local() { self.index.edits_of(id, &mut self.scratch.edits)?; }
        let stale = self.plant == Plant::ReadersStale;
        with alloc = self.alloc.local() {
            merge_readers(out, self.scratch.edits.iter().copied().filter(|&(_, added)| !stale || added))?;
        }
        Ok(())
    }

    fn base_readers_into(&self, id: CellId, out: &mut CapVec<Name>) -> Result<(), EngineError> {
        out.clear();
        if self.has_prior_rows || self.plant != Plant::None {
            with alloc = self.alloc.local() { self.view.last_readers_into(id, out)?; }
            // Dense handle order need not be name order.
            canonicalize(out, Alloc::from(self.alloc), |&name| name_order(name))?;
            out.dedup();
        }
        Ok(())
    }

    // The ready path (D157's end state, ready.rs): the driver keeps every task's state; the
    // engine keeps the plan, the overlay, the owed sets, `entered`, `causes` and the report, and
    // answers four questions: what a candidate is (`decide`), what a row is without entering it
    // (`standing`), whether a made row is still read (`wanted`), and the merge of a set of
    // results (`merge_results`). Candidates are taken by name (`take_candidates`); no phase,
    // wave or batch is kept for them.

    /// Puts this engine, fresh from [`Engine::new_in`], on the ready path: each row merges once
    /// a request, and a moved cell whose reader already merged having seen another digest is
    /// [`EngineError::ReadAfterMerge`] (`readers_of`).
    pub(crate) fn ready_path(&mut self) -> Result<(), EngineError> {
        if self.open.is_some() || !self.saved.is_empty() || !self.entered.is_empty() {
            return Err(EngineError::OutOfTurn);
        }
        self.ready = true;
        Ok(())
    }

    /// Moves every candidate into `into`, by name: the plan's, the owed tasks', a growth's and
    /// each merge's moved readers. The phases `candidate` filed them under are dropped.
    pub(crate) fn take_candidates(&mut self, mut on_candidate: impl FnMut(Name)) {
        while let Some((_, names)) = self.pending.pop_first() {
            for name in names.into_iter() {
                on_candidate(name);
            }
        }
    }

    /// What `name` is to the request now, against the merged state only, without a side effect.
    fn judge(&self, name: Name) -> Result<(Judged, u32), EngineError> {
        let Some(planned) = self.planned_of(name)? else { return Ok((Judged::NoPlan, 0)) };
        let key = self.tools.key(planned.name, &planned.source);
        if !self.scope.runs(&planned) {
            return Ok((Judged::NotRun { planned, key }, 0));
        }
        // Why, as `consider` finds it: no row, its key, the first read in read order that moved
        // (the walk stops there, invariant 9), owed.
        let (cause, compared) = match self.view.row(name)? {
            None => (Some(Cause::New), 0),
            Some(row) if row.key != key => (Some(Cause::KeyMoved), 0),
            Some(_) => {
                let owed = self.view.owed(name).is_some();
                let (moved, compared) = self.view.first_moved(name, false)?;
                (moved.or(owed.then_some(Cause::Owed)), compared)
            }
        };
        Ok(match cause {
            Some(cause) => (Judged::Moves { planned, key, cause }, compared),
            None => (Judged::Stands, compared),
        })
    }

    /// Decides the candidate `name` against the merged state (invariants 4, 5, 9): its row
    /// stands, it is to be entered and why, or the scope does not run it (then owed when its row
    /// is not under today's key, as `consider` owes it). Nothing is put in a batch or a wave: the
    /// driver enters it, once.
    pub fn decide(&mut self, name: Name) -> Result<Decision, EngineError> {
        let (judged, compared) = self.judge(name)?;
        self.report.compared = self.report.compared.saturating_add(compared);
        Ok(match judged {
            Judged::NoPlan | Judged::Stands => Decision::Stands,
            Judged::NotRun { planned, key } => {
                self.report.not_run = self.report.not_run.saturating_add(1);
                if self.view.owed(name).is_some() || !self.view.row(name)?.is_some_and(|row| row.key == key) {
                    self.view.owe(planned);
                }
                Decision::OutOfScope
            }
            Judged::Moves { planned, key, cause } => Decision::Enter { task: Task { planned, key }, cause },
        })
    }

    /// [`Engine::decide`]'s answer without its side effects (no owing, no counts): what the
    /// ready driver's finality walk asks of a row it does not enter.
    pub fn standing(&self, name: Name) -> Result<Standing, EngineError> {
        Ok(match self.judge(name)?.0 {
            Judged::NoPlan | Judged::Stands => Standing::Stands,
            Judged::NotRun { .. } => Standing::NotRun,
            Judged::Moves { .. } => Standing::Moves,
        })
    }

    /// Whether `name`'s row is the last answer's and nothing this request can move it: it stands
    /// in the last answer, is owed nothing, the scope does not run it, its key matches today's
    /// plan and no read of the row moved, even for an unedited file.
    /// What the ready driver answers a read of a kind it registers no [`TaskKind`] for (ready.rs
    /// R1): such a row is never entered, so its cells are final as stored. A row with none of
    /// these (no row, owed, run by the scope, keyed otherwise today, or a read moved) is not: a
    /// Need of it is [`crate::ready::Error::Unplanned`] (R5).
    ///
    /// Planned by an edited file is not "can move" by itself: a body edit plans the file's head
    /// tasks again under the same text digest, so their rows are today's. Whether a row stands
    /// is its key and its reads (what [`Engine::judge`] compares), never which file plans it; a
    /// head the edit DID move is entered by the forward wake, and the ready precondition refuses
    /// its kind before any run (engine_ready_edit.rs `admit`).
    ///
    /// [`TaskKind`]: crate::kinds::TaskKind
    pub fn stands_unrun(&self, name: Name) -> Result<bool, EngineError> {
        if self.view.owed(name).is_some() {
            return Ok(false);
        }
        let Some(row) = self.view.row(name)? else { return Ok(false) };
        let planned = self.planned.get(&name).copied().unwrap_or(row.planned(name));
        if self.scope.runs(&planned) || row.key != self.tools.key(name, &planned.source) {
            return Ok(false);
        }
        Ok(self.view.first_moved(name, false)?.0.is_none())
    }

    /// [`Engine::stands_unrun`] for a name of a STOOD kind (kinds.rs `KindTable::stood`): also
    /// final when it has no row, the request owes it nothing and plans no task of it: no task of
    /// the plan is named so (the last answer would hold its row, or owe it), so its cells are
    /// absent and nothing this request makes them (a stood kind's tasks never run here). That is
    /// a body's read of a head entry no head task is named for (a member's group of cfg
    /// alternatives) or of a crate's impl bucket where the crate has no impl: the phase driver
    /// answers both as absent once their stage is past. A name planned today with no row is a
    /// task the request would run: not final (R5 refuses its Need as `Unplanned`).
    pub fn stands_or_absent(&self, name: Name) -> Result<bool, EngineError> {
        if self.view.owed(name).is_none() && !self.planned.contains_key(&name) && self.view.row(name)?.is_none() {
            self.view.check_last()?;
            return Ok(true);
        }
        self.stands_unrun(name)
    }

    /// Whether `name`'s row was merged this request: on the ready path it can no longer move
    /// (each row merges once, and a read of it moving after is refused, `readers_of`).
    pub fn merged_now(&self, name: Name) -> bool {
        self.view.row_now(name).is_some_and(|row| row.serial == self.serial)
    }

    /// Whether `name` is a made record no plan lists (invariant 10): the ready driver enters one
    /// only on demand, never because a read of it moved.
    pub fn made_row(&self, name: Name) -> Result<bool, EngineError> {
        Ok(!self.planned.contains_key(&name) && self.view.made_only(name)?)
    }

    /// The rows `name`'s row read a cell of, each once, sorted, into `out`.
    pub fn producers_into(&self, name: Name, out: &mut CapVec<Name>) -> Result<(), EngineError> using alloc: Alloc<'_> {
        self.view.producers_into(name, out)
    }

    /// Whether the made row `made` is read by a row other than itself that the scope runs and
    /// that is not `live` (invariant 10): a live reader runs again and asks for it on demand.
    /// The ready driver asks it of a made row whose read moved, once nothing else can run.
    pub(crate) fn wanted(&mut self, made: Name, live: &dyn Fn(Name) -> bool) -> Result<bool, EngineError> {
        if self.view.row(made)?.is_none() {
            return Ok(false);
        }
        let cap = self.alloc.local();
        let cells = guard_column(with alloc = cap { self.view.defines(made)? }, cap);
        let mut names = guard_column(replace_linear(&mut self.scratch.names, CapVec::new()), self.alloc.local());
        let mut wanted = false;
        let mut failed = None;
        'cells: for cell in cells.iter() {
            if let Err(error) = self.readers_into(CellId { of: made, cell: *cell }, &mut names) {
                failed = Some(error);
                break;
            }
            for reader in names.iter() {
                if *reader == made || live(*reader) {
                    continue;
                }
                match self.planned_of(*reader) {
                    Ok(Some(planned)) if self.scope.runs(&planned) => {
                        wanted = true;
                        break 'cells;
                    }
                    Ok(_) => {}
                    Err(error) => {
                        failed = Some(error);
                        break 'cells;
                    }
                }
            }
        }
        swap_linear(&mut self.scratch.names, &mut *names);
        match failed {
            Some(error) => Err(error),
            None => Ok(wanted),
        }
    }

    /// Files the results of `entered` (each task with the cause it was entered for, sorted by
    /// name, each once) from `buffers` (invariant 3): the merge's body shared with the phase
    /// path, with no phase. Every row goes in before any cell moves; each moved cell's readers
    /// become candidates by name, and one that already merged this request having seen another
    /// digest is [`EngineError::ReadAfterMerge`].
    pub fn merge_results(&mut self, entered: &[(Task, Cause)], buffers: &mut [Buffer<'a>]) -> Result<(), EngineError> {
        if let Some(error) = self.merge_error {
            return Err(error);
        }
        if !self.ready || self.open.is_some() || !self.saved.is_empty() {
            return Err(EngineError::OutOfTurn);
        }
        let Some(first) = entered.first() else { return Err(EngineError::OutOfTurn) };
        let mut last = first.0.planned.name;
        for (at, (task, _)) in entered.iter().enumerate() {
            let name = task.planned.name;
            if at > 0 && name == last {
                return Err(EngineError::TwoValues { name });
            }
            if at > 0 && name < last {
                return Err(EngineError::OutOfTurn);
            }
            last = name;
        }
        self.merge_error = Some(EngineError::OutOfTurn);
        self.report.phases = self.report.phases.saturating_add(1);
        self.report.entered = self.report.entered.saturating_add(u32::try_from(entered.len()).unwrap_or(u32::MAX));
        let result = self.file(None, Some(entered), buffers);
        self.merge_error = result.err();
        result
    }

    /// The open phase's tasks, sorted by name.
    pub fn tasks(&self) -> &[Task] {
        &self.scratch.tasks
    }

    /// The names the last merge filed, its tasks then its made records: after its merge,
    /// the results a driver grows from ([`Engine::grow`]).
    pub fn merged(&self) -> &[Name] {
        self.entered.get(self.merged_from..).unwrap_or(&[])
    }

    /// Plans the tasks `by`'s result names (invariant 11): `by` was merged this request, and
    /// `planned` is its whole growth, each task with `by` as its `file` and a phase after `by`'s
    /// and after every phase passed. A driver calls it once for each grower it merged (an empty
    /// `planned` when it grew nothing), after the merge and before the next phase opens. A grown
    /// task is keyed from its source like a file's; one whose row stands under that key is
    /// reused, one with no row or another key is a candidate, and `by`'s last growth that it
    /// no longer names is retired, its readers entered for the definer gone.
    pub fn grow(&mut self, by: Name, planned: &[Planned]) -> Result<(), EngineError> {
        if let Some(error) = self.merge_error {
            return Err(error);
        }
        if self.open.is_some() || !self.saved.is_empty() {
            return Err(EngineError::OutOfTurn);
        }
        let Some(grower) = self.view.row(by)? else { return Err(EngineError::GrownByUnmerged { by }) };
        if grower.serial != self.serial {
            return Err(EngineError::GrownByUnmerged { by });
        }
        if grower.file == by || self.scratch.body_members.contains_key(&by) {
            return Err(EngineError::GrownByFile { by });
        }
        let after = match self.passed {
            Some(passed) if passed > grower.phase => passed,
            Some(_) | None => grower.phase,
        };
        if planned.len() > GROWN_CAP {
            return Err(EngineError::GrownTooMany { by, count: planned.len() });
        }
        if self.grew.contains(&by) {
            return Err(EngineError::GrownTwice { by });
        }
        let alloc = self.alloc;
        let mut names: SVec<'a, Name> = Vec::try_with_capacity_in(planned.len(), alloc)?;
        for one in planned.iter() {
            if one.file != by {
                return Err(EngineError::GrownForeign { by, name: one.name });
            }
            self.validate_owner(one)?;
            if one.phase <= after {
                return Err(EngineError::GrownLate { by, name: one.name, phase: one.phase, passed: after });
            }
            names.push(one.name);
        }
        names.sort_unstable();
        if let Some(name) = repeated_name(&names) {
            return Err(EngineError::TwoValues { name });
        }
        let old = self.view.take_file_members(by)?;
        self.merge_error = Some(EngineError::OutOfTurn);
        self.grew.insert(by);
        let result = self.install_growth(by, planned, after, names, old);
        self.merge_error = result.err();
        result
    }

    fn install_growth(&mut self, by: Name, planned: &[Planned], after: Phase, names: SVec<'a, Name>, old: crate::overlay::TakenFile<'a>) -> Result<(), EngineError> {
        if self.plant == Plant::None {
            let mut stack = guarded_column(0, self.alloc.local());
            for name in removed_members(&old.names, &names) {
                self.view.unowe(name);
                self.planned.remove(&name);
                with alloc = self.alloc.local() { stack.try_push(name).map_err(|refused| refused.why)?; }
            }
            self.retire_batch(&mut stack, Some(after), None)?;
        } else {
            for name in old.names.iter() {
                if names.binary_search(name).is_ok() {
                    continue;
                }
                if self.plant == Plant::GrownNotRetired {
                    // The planted bug: dropped from the plan, its row kept.
                    continue;
                }
                self.view.unowe(*name);
                self.planned.remove(name);
                self.report.retired = self.report.retired.saturating_add(u32::from(self.view.row(*name)?.is_some()));
                self.remove_row(*name, Some(after))?;
            }
        }
        let standing = old.standing.as_ref();
        for one in planned.iter() {
            self.planned.insert(one.name, *one);
            self.report.grown = self.report.grown.saturating_add(1);
            let key = self.tools.key(one.name, &one.source);
            if !self.view.member_stands_with(by, standing, one.name, key)? {
                self.candidate(*one, None)?;
            }
        }
        if !names.is_empty() {
            self.view.put_file(by, names)?;
        }
        Ok(())
    }

    /// Add a newly reachable body of a known file while a Bodies batch is running.
    /// The coordinator applies discoveries before filing their producing batch.
    /// Its exclusive borrow serializes this transition with merge and finish: the
    /// body uses ordinary pending and in-flight tracking. An already running
    /// inline producer keeps its slot. Finishing consumes the engine.
    ///
    /// The driver still proves producer readiness at selection. No file replacement,
    /// head changes or retirement are permitted by this operation. Duplicate calls
    /// must agree on the complete plan, even after a previous call has merged.
    pub fn admit_body(&mut self, body: Planned) -> Result<BodyAdmission, EngineError> {
        if let Some(error) = self.merge_error {
            return Err(error);
        }
        let phase = Phase::new(Stage::Bodies, 0);
        if self.ready || self.passed.is_some_and(|passed| passed.stage > Stage::Bodies)
            || (!self.open.is_some_and(|open| open.stage == Stage::Bodies)
                && self.saved.range(phase..=Phase::new(Stage::Bodies, u16::MAX)).next().is_none())
        {
            return Ok(BodyAdmission::Closed);
        }
        let Planned { name, file, .. } = body;
        if body.phase != phase || name.kind != key::Kind::BodyCheck || file.kind != key::Kind::FileItems {
            return Ok(BodyAdmission::NotBody);
        }
        if !self.scope.runs(&body) {
            return Ok(BodyAdmission::OutOfScope);
        }
        let prior = self.planned_of(name)?;
        if let Some(prior) = prior {
            if prior != body {
                return Err(EngineError::TwoValues { name });
            }
            // An owed inline row still needs to become a file member.
            if self.planned.contains_key(&name) || !self.view.row(name)?.is_some_and(|row| row.inline) {
                return Ok(BodyAdmission::Existing);
            }
        }
        let cap = self.alloc.local();
        if let Some(members) = self.scratch.body_members.get_mut(&file) {
            with alloc = cap { members.try_push(name).map_err(|refused| refused.why)?; }
        } else {
            if self.planned_of(file)?.is_some_and(|owner| owner.file != file) {
                return Err(EngineError::FiledUnplanned { file });
            }
            // A failed first append must not leave an empty membership entry
            // that bars later growth, replanning or retirement of this file.
            let first = guard_column(with alloc = cap { CapVec::try_from_slice(&[name]) }?, cap);
            self.view.ensure_body_plan(file)?;
            let blaze_own::btree::Entry::Vacant(slot) = self.scratch.body_members.entry(file) else {
                return Err(EngineError::OutOfTurn);
            };
            if let Err(refused) = slot.try_insert(LinearGuard::dismiss(first)) {
                refused.value.1.drop_with(cap);
                return Err(refused.why.into());
            }
        }
        self.planned.insert(name, body);
        let count = self.edit_counts.entry(phase).or_insert(0);
        *count = count.saturating_add(1);
        // A matching inline maker can win before or after discovery. Promote
        // its current row at fold. A prior request's inline row needs a fresh
        // result to change ownership, even if all its inputs still stand.
        if prior.is_some() && self.view.row_now(name).is_none() {
            self.view.owe(body);
        }
        if prior.is_none() || !self.unsettled(name) {
            self.candidate(body, None)?;
        }
        Ok(BodyAdmission::Admitted)
    }

    /// Plans `file`, found while the request ran (invariant 14): `planned` is its whole plan, one
    /// task of it named `file` (its outline, of the outlines' stage) whose result is `outline`;
    /// every other task of a phase still ahead for the file. Called between batches. Batches
    /// saved by the driver may still be running for other files. The outline is filed now unless its row stands under today's key;
    /// each other task whose row is not under today's key is a candidate of its phase.
    ///
    /// `outline` is `None` for a file this request already plans (the walk took it from the last
    /// answer's places, and the names said after what they read of it): its outline's row stands
    /// or was merged under `planned`'s key ([`EngineError::FiledUnplanned`] if not), and only the
    /// rest of its plan is given again, the tasks it no longer plans retired.
    pub fn plan_file(&mut self, file: Name, outline: Option<Done<'a>>, planned: &[Planned]) -> Result<(), EngineError> {
        if let Some(error) = self.merge_error {
            return Err(error);
        }
        if self.open.is_some()
            || self.scratch.body_members.contains_key(&file)
            || self.saved_files.contains_key(&file)
        {
            return Err(EngineError::OutOfTurn);
        }
        if outline.is_some() && (self.planned.contains_key(&file) || self.view.row_now(file).is_some_and(|row| row.serial == self.serial)) {
            return Err(EngineError::FiledTwice { file });
        }
        let Some(own) = planned.iter().find(|one| one.name == file).copied() else {
            return Err(EngineError::FiledForeign { file, name: file });
        };
        let key = self.tools.key(file, &own.source);
        match &outline {
            Some(outline) if outline.name != file => return Err(EngineError::FiledForeign { file, name: outline.name }),
            Some(outline) if outline.key != key => return Err(EngineError::KeyMoved { name: file, planned: key, got: outline.key }),
            Some(_) => {}
            None => {
                if !self.view.row(file)?.is_some_and(|row| row.key == key) {
                    return Err(EngineError::FiledUnplanned { file });
                }
            }
        }
        let alloc = self.alloc;
        let mut names: SVec<'a, Name> = Vec::try_with_capacity_in(planned.len(), alloc)?;
        for one in planned.iter() {
            if one.file != file {
                return Err(EngineError::FiledForeign { file, name: one.name });
            }
            self.validate_owner(one)?;
            let passed = if one.phase.stage < Stage::Heads { self.passed } else { self.file_passed.get(&file).copied() };
            if one.name != file {
                if let Some(passed) = passed.filter(|&passed| one.phase <= passed) {
                    return Err(EngineError::FiledLate { file, name: one.name, phase: one.phase, passed });
                }
            }
            names.push(one.name);
        }
        names.sort_unstable();
        if let Some(name) = repeated_name(&names) {
            return Err(EngineError::TwoValues { name });
        }
        // As a changed file's plan at the request's start (`with_index_in`): what the last answer
        // planned of the file and this plan does not is retired.
        let old = self.view.take_file_members(file)?;
        self.merge_error = Some(EngineError::OutOfTurn);
        let result = self.install_file(own, key, outline, planned, names, old);
        self.merge_error = result.err();
        result
    }

    fn install_file(&mut self, own: Planned, key: Key, outline: Option<Done<'a>>, planned: &[Planned], names: SVec<'a, Name>, old: crate::overlay::TakenFile<'a>) -> Result<(), EngineError> {
        let file = own.name;
        let alloc = self.alloc;
        if self.plant == Plant::None {
            let mut stack = guarded_column(0, alloc.local());
            for name in removed_members(&old.names, &names) {
                self.view.unowe(name);
                self.planned.remove(&name);
                with alloc = self.alloc.local() { stack.try_push(name).map_err(|refused| refused.why)?; }
            }
            self.retire_batch(&mut stack, Some(own.phase), None)?;
        } else {
            for name in old.names.iter() {
                if names.binary_search(name).is_ok() {
                    continue;
                }
                self.view.unowe(*name);
                self.planned.remove(name);
                self.report.retired = self.report.retired.saturating_add(u32::from(self.view.row(*name)?.is_some()));
                self.remove_row(*name, Some(own.phase))?;
            }
        }
        for one in planned.iter() {
            self.planned.insert(one.name, *one);
            // Planned again (no outline): only a task the earlier plan did not hold is new to
            // the edit's counts.
            if outline.is_some() || old.names.binary_search(&one.name).is_err() {
                let count = self.edit_counts.entry(one.phase).or_insert(0);
                *count = count.saturating_add(1);
            }
        }
        let standing = old.standing.as_ref();
        // The outline, filed as its phase's merge files a planned result: a planned row (not
        // inline), its cells moved once it is in, each reader that did not see them a candidate.
        let changed_outline = match outline {
            Some(_) if self.view.member_stands_with(file, standing, file, key)? => None,
            Some(done) => Some(done),
            None => None,
        };
        if let Some(outline) = changed_outline {
            let cause = match self.view.row(file)? {
                Some(_) => Cause::KeyMoved,
                None => Cause::New,
            };
            let mut changes = guarded_column(0, alloc.local());
            self.report.entered = self.report.entered.saturating_add(1);
            self.report.results = self.report.results.saturating_add(1);
            self.entered.try_reserve(1)?;
            self.causes.try_reserve(1)?;
            self.entered.push(file);
            let failed = outline.failed;
            let before_moved = changes.len();
            let identical = self.apply(own, outline, own.phase, false, &mut changes)?;
            let cells_moved = u32::try_from(changes.len().saturating_sub(before_moved)).unwrap_or(u32::MAX);
            self.count(own, cause, identical, failed, cells_moved);
            for (id, digest) in changes.iter() {
                self.move_cell(*id, *digest, Some(own.phase))?;
            }
            self.validate_moved_reads(file)?;
        }
        for one in planned.iter() {
            if one.name == file {
                continue;
            }
            let key = self.tools.key(one.name, &one.source);
            if !self.view.member_stands_with(file, standing, one.name, key)? {
                self.candidate(*one, None)?;
            }
        }
        self.view.put_file(file, names)?;
        Ok(())
    }

    /// Drops `file`, a file found by an earlier request that no crate's names read now
    /// (invariant 14): every task it plans, this request's plan of it or the last answer's, is
    /// retired as for a file the edit removes, its rows gone and their cells absent from the last
    /// phase taken. Called with no phase open, as [`Engine::plan_file`] is.
    pub fn drop_file(&mut self, file: Name) -> Result<(), EngineError> {
        if let Some(error) = self.merge_error {
            return Err(error);
        }
        if self.open.is_some() || !self.saved.is_empty() || self.scratch.body_members.contains_key(&file) {
            return Err(EngineError::OutOfTurn);
        }
        let cap = self.alloc.local();
        let mut old = guard_column(with alloc = cap { self.view.take_file(file) }?, cap);
        self.merge_error = Some(EngineError::OutOfTurn);
        let result = self.retire_file(&mut old);
        self.merge_error = result.err();
        result
    }

    fn retire_file(&mut self, old: &mut CapVec<Name>) -> Result<(), EngineError> {
        if self.plant == Plant::None {
            for name in old.iter() {
                self.view.unowe(*name);
                self.planned.remove(name);
            }
            return self.retire_batch(old, self.passed, None);
        }
        for name in old.iter() {
            self.view.unowe(*name);
            self.planned.remove(name);
            self.report.retired = self.report.retired.saturating_add(u32::from(self.view.row(*name)?.is_some()));
            self.remove_row(*name, self.passed)?;
        }
        Ok(())
    }

    /// Retires each made record that lost a reader and has none left (invariant 10): its row
    /// leaves the answer, its cells move to absent, and its own reads may orphan another.
    ///
    /// Called once, by `finish`, when every reader edge of the request is in: never between
    /// phases or ticks. Retired between them, a record a later task of the same request reads
    /// again (a body of a crate out of the last request's scope reading the constant a removed
    /// body made) is removed and made again: its row and cells take this request's serial, so
    /// the stored bytes depended on where the schedule put a phase boundary (rule 25), and the
    /// record was built twice (rule 77). Kept to the end, it is read where it stands, and an
    /// orphan still unread then is retired then. Until then an orphan is an ordinary row: a
    /// reader finds it by key and read list like any other (`View::hit`).
    fn retire_orphans(&mut self) -> Result<(), EngineError> {
        // A still-running batch has not installed its reader edges yet. As in the serial
        // merge, decide whether an inline row lost its last reader after those edges are in.
        if self.open.is_some() || !self.saved.is_empty() {
            return Ok(());
        }
        if self.plant == Plant::RemakesUnneeded {
            self.orphans.clear();
            return Ok(());
        }
        if self.plant == Plant::None {
            // Drain the set directly. Only retire_batch writes removals and queues
            // the next wave, so all questions here share one sealed snapshot.
            let alloc = self.alloc;
            while !self.orphans.is_empty() {
                let mut dead = guarded_column(0, alloc.local());
                let mut names = guard_column(replace_linear(&mut self.scratch.names, CapVec::new()), self.alloc.local());
                while let Some(name) = self.orphans.pop_first() {
                    let Some(row) = self.view.row(name)? else { continue };
                    if !row.inline || self.planned.contains_key(&name) {
                        continue;
                    }
                    let mut read = false;
                    let cap = self.alloc.local();
                    let cells = guard_column(with alloc = cap { self.view.defines(name)? }, cap);
                    for cell in cells.iter() {
                        self.readers_into(CellId { of: name, cell: *cell }, &mut names)?;
                        if names.iter().any(|reader| *reader != name) {
                            read = true;
                            break;
                        }
                    }
                    if !read {
                        self.view.unowe(name);
                        with alloc = self.alloc.local() { dead.try_push(name).map_err(|refused| refused.why)?; }
                    }
                }
                swap_linear(&mut self.scratch.names, &mut *names);
                if dead.is_empty() {
                    break;
                }
                self.retire_batch(&mut dead, self.passed, None)?;
            }
            return Ok(());
        }
        while let Some(name) = self.orphans.pop_first() {
            let Some(row) = self.view.row(name)? else { continue };
            if !row.inline || self.planned.contains_key(&name) {
                continue;
            }
            let mut read = false;
            let mut names = guard_column(replace_linear(&mut self.scratch.names, CapVec::new()), self.alloc.local());
            let cap = self.alloc.local();
            let cells = guard_column(with alloc = cap { self.view.defines(name)? }, cap);
            for cell in cells.iter() {
                self.readers_into(CellId { of: name, cell: *cell }, &mut names)?;
                if names.iter().any(|reader| *reader != name) {
                    read = true;
                    break;
                }
            }
            swap_linear(&mut self.scratch.names, &mut *names);
            if read {
                continue;
            }
            self.report.retired = self.report.retired.saturating_add(1);
            self.view.unowe(name);
            self.remove_row(name, self.passed)?;
        }
        Ok(())
    }

    /// The tables of filed results. A pipelined worker uses only the producer rows that were
    /// ready when it entered. The view's borrow ends before the coordinator files new results.
    pub fn view(&self) -> View<'_, 'a, L> {
        View::from_overlay(&self.view)
    }

    /// Files the complete named phase. Other entered phases can still be running on immutable
    /// inputs. The serial path merges its current batch without copying its tasks.
    pub fn merge_phase(&mut self, phase: Phase, buffers: &mut [Buffer<'a>]) -> Result<(), EngineError> {
        if let Some(error) = self.merge_error {
            return Err(error);
        }
        if self.open == Some(phase) && !self.saved.contains_key(&phase) {
            return self.merge(buffers);
        }
        self.save_open()?;
        let count = self.saved.get(&phase).ok_or(EngineError::OutOfTurn)?.len();
        self.scratch.tasks.clear();
        self.scratch.opened.clear();
        with alloc = self.alloc.local() {
            self.scratch.tasks.try_reserve(count)?;
            self.scratch.opened.try_reserve(count)?;
        }
        let tasks = self.saved.remove(&phase).ok_or(EngineError::OutOfTurn)?;
        self.merge_error = Some(EngineError::OutOfTurn);
        for (_, (task, cause)) in tasks {
            with alloc = self.alloc.local() { self.scratch.tasks.push(task) }
            with alloc = self.alloc.local() { self.scratch.opened.push(cause) }
        }
        self.merge_saved(phase, buffers)
    }

    /// Files exactly the entered tasks whose results the driver supplies, leaving the rest in
    /// flight. A driver can file a deterministic prefix in task-name order as soon as it has
    /// all its results, and immediately reconsider the consumers. It need not join an
    /// unrelated phase. A result for an unentered task or another phase is refused.
    pub fn merge_tasks(&mut self, phase: Phase, buffers: &mut [Buffer<'a>]) -> Result<(), EngineError> {
        if let Some(error) = self.merge_error {
            return Err(error);
        }
        let mut names = guarded_column(0, self.alloc.local());
        with alloc = self.alloc.local() { names.try_extend_from_iter(buffers.iter().flat_map(|buffer| buffer.done.iter().map(|done| done.name)))?; }
        names.sort_unstable();
        let Some(first) = names.first().copied() else { return Err(EngineError::OutOfTurn) };
        if let Some(name) = repeated_name(&names) {
            return Err(EngineError::TwoValues { name });
        }
        self.save_open()?;
        let saved = self.saved.get_mut(&phase).ok_or(EngineError::Unplanned { name: first })?;
        // A stray result must not consume an earlier, valid prefix of the batch.
        for &name in names.iter() {
            if !saved.contains_key(&name) {
                return Err(EngineError::Unplanned { name });
            }
        }
        self.scratch.tasks.clear();
        self.scratch.opened.clear();
        with alloc = self.alloc.local() {
            self.scratch.tasks.try_reserve(names.len())?;
            self.scratch.opened.try_reserve(names.len())?;
        }
        self.merge_error = Some(EngineError::OutOfTurn);
        for &name in names.iter() {
            let (task, cause) = saved.remove(&name).ok_or(EngineError::Unplanned { name })?;
            with alloc = self.alloc.local() { self.scratch.tasks.push(task) }
            with alloc = self.alloc.local() { self.scratch.opened.push(cause) }
        }
        if saved.is_empty() {
            self.saved.remove(&phase);
        }
        self.merge_saved(phase, buffers)
    }

    fn merge_saved(&mut self, phase: Phase, buffers: &mut [Buffer<'a>]) -> Result<(), EngineError> {
        for task in self.scratch.tasks.iter() {
            let file = task.planned.file;
            let count = self.saved_files.get_mut(&file).ok_or(EngineError::OutOfTurn)?;
            *count = count.checked_sub(1).ok_or(EngineError::OutOfTurn)?;
            if *count == 0 {
                self.saved_files.remove(&file);
            }
        }
        self.open = Some(phase);
        self.merge_error = None;
        self.merge(buffers)
    }

    /// Merges the open phase's buffers in bulk, sorted by name (invariant 3): rows, cells, the
    /// reverse index, and the readers of every moved cell as candidates of later phases.
    pub fn merge(&mut self, buffers: &mut [Buffer<'a>]) -> Result<(), EngineError> {
        if let Some(error) = self.merge_error {
            return Err(error);
        }
        let phase = self.open.take().ok_or(EngineError::OutOfTurn)?;
        self.merge_error = Some(EngineError::OutOfTurn);
        let result = self.file(Some(phase), None, buffers);
        self.merge_error = result.err();
        result
    }

    /// The merge's body, shared by the phase path ([`Engine::merge`]: `phase` the open one, the
    /// tasks its own) and the ready path ([`Engine::merge_results`]: no phase, the tasks given).
    /// With no phase a moved cell's readers are candidates by name, with no wave.
    fn file(&mut self, phase: Option<Phase>, given: Option<&[(Task, Cause)]>, buffers: &mut [Buffer<'a>]) -> Result<(), EngineError> {
        self.view.check_last()?;
        if self.view.refused() {
            return Err(EngineError::ViewRefused { phase });
        }
        let index_before = self.index.cost().allocations;
        let cap = self.alloc.local();
        let mut done = LinearGuard::new(CapVec::new(), |v: CapVec<Done<'a>>| v.drop_with(cap));
        let mut made = LinearGuard::new(CapVec::new(), |v: CapVec<Made<'a>>| v.drop_with(cap));
        let mut owed = guarded_column(0, self.alloc.local());
        let mut cell_masks = guarded_column(0, self.alloc.local());
        for buffer in buffers.iter_mut() {
            with alloc = cap {
                done.try_extend_from_iter(buffer.done.drain(..))?;
                made.try_extend_from_iter(buffer.made.drain(..))?;
                owed.try_extend_from_iter(buffer.owed.drain(..))?;
                cell_masks.try_extend_from_iter(buffer.cell_masks.drain(..))?;
            }
        }
        cell_masks.sort_unstable_by_key(|(id, _)| *id);
        let mut count = 0usize;
        for read in 0..cell_masks.len() {
            let (id, bits) = cell_masks.get(read).copied().ok_or(EngineError::OutOfTurn)?;
            if let Some(last) = count.checked_sub(1).and_then(|at| cell_masks.get_mut(at)) {
                if last.0 == id {
                    last.1 |= bits;
                    continue;
                }
            }
            *cell_masks.get_mut(count).ok_or(EngineError::OutOfTurn)? = (id, bits);
            count = count.saturating_add(1);
        }
        cell_masks.truncate(count);
        done.sort_unstable_by_key(|d| d.name);
        made.sort_unstable_by_key(|m| m.planned.name);
        // The owed names whatever the workers' order (rule 25): one sort of their own length.
        self.report.owed_merged = self.report.owed_merged.saturating_add(u32::try_from(owed.len()).unwrap_or(u32::MAX));
        owed.sort_unstable();
        owed.dedup();
        let (mut tasks, mut opened) = if given.is_some() {
            (guard_column(CapVec::new(), cap), guard_column(CapVec::new(), cap))
        } else {
            (
                guard_column(replace_linear(&mut self.scratch.tasks, CapVec::new()), cap),
                guard_column(replace_linear(&mut self.scratch.opened, CapVec::new()), cap),
            )
        };
        if let Some(entered) = given {
            with alloc = cap {
                tasks.try_extend_from_iter(entered.iter().map(|&(task, _)| task))?;
                opened.try_extend_from_iter(entered.iter().map(|&(_, cause)| cause))?;
            }
        }
        self.merged_from = self.entered.len();
        self.entered.try_reserve(tasks.len())?;
        self.causes.try_reserve(tasks.len())?;
        self.entered.extend(tasks.iter().map(|task| task.planned.name));
        // Each owed name is a task this phase entered (invariant 13), refused before anything is
        // written; a made record is never owed.
        for name in owed.iter() {
            if tasks.binary_search_by_key(name, |task| task.planned.name).is_err() {
                return Err(EngineError::Unplanned { name: *name });
            }
        }
        // Both sorted by name: matched one to one, or the first mismatch named.
        for at in 0..tasks.len().max(done.len()) {
            match (tasks.get(at), done.get(at)) {
                (Some(task), Some(result)) if task.planned.name == result.name => {
                    // Reject ties before inspecting either worker's key or payload.
                    if done.get(at.saturating_add(1)).is_some_and(|next| next.name == result.name) {
                        return Err(EngineError::TwoValues { name: result.name });
                    }
                    if result.key != task.key {
                        return Err(EngineError::KeyMoved { name: result.name, planned: task.key, got: result.key });
                    }
                    // An inline maker can finish between this task's entry and
                    // its merge. A new task must agree with that first result.
                    if opened.get(at) == Some(&Cause::New)
                        && self.view.row_now(result.name).is_some_and(|row| row.planned(result.name) != task.planned || !same(row, result))
                    {
                        return Err(EngineError::TwoValues { name: result.name });
                    }
                }
                (Some(task), Some(result)) if result.name < task.planned.name => return Err(EngineError::Unplanned { name: result.name }),
                (Some(task), Some(_) | None) => return Err(EngineError::NoResult { name: task.planned.name }),
                (None, Some(result)) => return Err(EngineError::Unplanned { name: result.name }),
                (None, None) => break,
            }
        }
        // Validate ties before a binary search can select an arbitrary maker.
        for (a, b) in made.iter().zip(made.iter().skip(1)) {
            if a.planned.name == b.planned.name && !a.same_record(b) {
                return Err(EngineError::TwoValues { name: a.planned.name });
            }
        }
        if !made.is_empty() {
            self.audit_makers(&done, &made)?;
        }
        // The made records, keyed from their own text, sorted by name, equal duplicates once.
        let mut kept = LinearGuard::new(CapVec::new(), |v: CapVec<Made<'a>>| v.drop_with(cap));
        if self.plant != Plant::MadeDropped {
            let mut last: Option<Name> = None;
            made.reverse();
            while let Some(one) = made.pop() {
                if one.done.name != one.planned.name || self.planned.get(&one.planned.name).is_some_and(|plan| *plan != one.planned) {
                    return Err(EngineError::TwoValues { name: one.planned.name });
                }
                let key = self.tools.key(one.planned.name, &one.planned.source);
                if one.done.key != key {
                    return Err(EngineError::KeyMoved { name: one.planned.name, planned: key, got: one.done.key });
                }
                if last == Some(one.planned.name) {
                    continue;
                }
                last = Some(one.planned.name);
                with alloc = cap { kept.try_push(one).map_err(|refused| refused.why)?; }
            }
        }
        // A record made under the name of a task of this phase, or of a row merged earlier in
        // this request, is that result's bytes (invariant 8, rule 21).
        for one in kept.iter() {
            let name = one.planned.name;
            match tasks.binary_search_by_key(&name, |task| task.planned.name) {
                Ok(at) => {
                    if tasks.get(at).map(|task| task.planned) != Some(one.planned) || done.get(at) != Some(&one.done) {
                        return Err(EngineError::TwoValues { name });
                    }
                }
                Err(_) => {
                    // A row of this request's serial is one this request put.
                    if self.view.row_now(name).is_some_and(|row| {
                        row.serial == self.serial && (row.planned(name) != one.planned || !same(row, &one.done))
                    }) {
                        return Err(EngineError::TwoValues { name });
                    }
                }
            }
        }
        // Results are in task order now: both are sorted by name and matched one to one. Every
        // row goes in before any cell moves, so a reader merged in this phase is seen as it now
        // reads, whatever the order (invariant 2).
        let mut changes = guarded_column(0, self.alloc.local());
        self.report.results = self.report.results.saturating_add(u32::try_from(done.len()).unwrap_or(u32::MAX));
        done.reverse();
        // `owed` and `tasks` are both sorted by name: one walk matches them.
        let mut owed_at = 0usize;
        for (task, cause) in tasks.iter().zip(opened.iter()) {
            let result = done.pop().ok_or(EngineError::NoResult { name: task.planned.name })?;
            let name = task.planned.name;
            while owed.get(owed_at).is_some_and(|one| *one < name) {
                owed_at = owed_at.saturating_add(1);
            }
            // Owed only as its stage said (invariant 7): a name on the list. Anything else stands on
            // its key and its read list, as before owed rows existed; the engine never guesses one
            // from the read list's length (an empty list is a key-covered failure as often as not).
            let listed = owed.get(owed_at) == Some(&name);
            let stands = match listed && self.plant != Plant::PushedOwedLeftStanding {
                true => Stands::OwedNextRequest,
                // The planted bug, when listed: a result pushed owed stands like one on reads.
                false => Stands::ByReads,
            };
            if stands == Stands::OwedNextRequest && self.plant == Plant::OwedBeforeUnowe {
                // The planted bug: owed before `apply`, whose `unowe` then takes the mark.
                self.view.owe(task.planned);
            }
            // A made row re-validated as a task stays a made row (invariant 10).
            let inline = !self.planned.contains_key(&name) && self.view.row(name)?.is_some_and(|row| row.inline);
            let failed = result.failed;
            let before_moved = changes.len();
            let identical = self.apply(task.planned, result, phase.unwrap_or(task.planned.phase), inline, &mut changes)?;
            let cells_moved = u32::try_from(changes.len().saturating_sub(before_moved)).unwrap_or(u32::MAX);
            // Right for this request only (invariant 13): owed AFTER `apply`'s `unowe`, so the row
            // made this request keeps its mark.
            if stands == Stands::OwedNextRequest && self.plant != Plant::OwedBeforeUnowe {
                self.view.owe(task.planned);
            }
            self.count(task.planned, *cause, identical, failed, cells_moved);
        }
        kept.reverse();
        while let Some(one) = kept.pop() {
            let name = one.planned.name;
            if tasks.binary_search_by_key(&name, |task| task.planned.name).is_ok() {
                continue;
            }
            // Made earlier in this request, the same bytes (compared above): merged once.
            if self.view.row_now(name).is_some_and(|row| row.serial == self.serial) {
                continue;
            }
            self.report.made = self.report.made.saturating_add(1);
            self.report.entered = self.report.entered.saturating_add(1);
            self.report.results = self.report.results.saturating_add(1);
            self.entered.try_reserve(1)?;
            self.causes.try_reserve(1)?;
            self.entered.push(name);
            let failed = one.done.failed;
            let before_moved = changes.len();
            // A discovery may have promoted this result to a planned body while
            // its maker ran. Keep file ownership regardless of merge order.
            let inline = !self.planned.contains_key(&name);
            let identical = self.apply(one.planned, one.done, phase.unwrap_or(one.planned.phase), inline, &mut changes)?;
            let cells_moved = u32::try_from(changes.len().saturating_sub(before_moved)).unwrap_or(u32::MAX);
            self.count(one.planned, Cause::Inline, identical, failed, cells_moved);
            // A record whose makers no longer read it is retired at finish.
            if inline {
                self.orphans.insert(name);
            }
        }
        for (id, digest) in changes.iter() {
            let mask = match cell_masks.binary_search_by_key(id, |(c, _)| *c) {
                Ok(at) => Some(cell_masks.get(at).ok_or(EngineError::OutOfTurn)?.1),
                Err(_) => None,
            };
            self.move_cell_masked(*id, *digest, mask, phase)?;
        }
        for &reader in self.merged() {
            self.validate_moved_reads(reader)?;
        }
        // Count column growth for the actual edits and the seals caused by subsequent queries.
        let index_made = self.index.cost().allocations.saturating_sub(index_before);
        self.report.index.phase_allocations_max = self.report.index.phase_allocations_max.max(index_made);
        Ok(())
    }

    // An in-flight task may have acquired a read absent from its previous row, so
    // the old reverse index cannot tell us every input to validate. This batch's
    // own moves already visited its new edges (including same-stage waves).
    fn validate_moved_reads(&self, reader: Name) -> Result<(), EngineError> {
        let Some(row) = self.view.row_now(reader) else {
            return if self.plant == Plant::FailureNotKept { Ok(()) } else { Err(EngineError::NoResult { name: reader }) };
        };
        for &(read, seen) in row.reads.iter() {
            if self.moved.get(&read).is_some_and(|&stamp| stamp < self.entered.len())
                && seen != self.view.digest(&read)
            {
                return Err(if self.ready {
                    EngineError::ReadAfterMerge { reader, read }
                } else {
                    EngineError::UnsettledRead { reader, read }
                });
            }
        }
        Ok(())
    }

    /// Every record made inline is read by the task that made it (invariant 12: a hit is one
    /// read, of the record's result, and so is a make). Group claims by maker so
    /// a single body producing many records scans its reads just once.
    fn audit_makers(&self, done: &[Done<'a>], made: &[Made<'a>]) -> Result<(), EngineError> {
        let mut claims = guarded_column(0, self.alloc.local());
        with alloc = self.alloc.local() {
            claims.try_extend_from_iter(made.iter().map(|one| (one.by, one.planned.name)))?;
        }
        claims.sort_unstable();
        let mut owners = guarded_column(0, self.alloc.local());
        let mut previous = None;
        for &(reader, record) in claims.iter() {
            if previous != Some(reader) {
                let reads = match done.binary_search_by_key(&reader, |result| result.name) {
                    Ok(at) => &done.get(at).ok_or(EngineError::Unplanned { name: reader })?.reads,
                    Err(_) => {
                        let Ok(at) = made.binary_search_by_key(&reader, |other| other.planned.name) else {
                            return Err(EngineError::MissingMaker { reader, made: record });
                        };
                        &made.get(at).ok_or(EngineError::Unplanned { name: reader })?.done.reads
                    }
                };
                if reads.len() > READS_CAP {
                    return Err(EngineError::ReadsTooMany { name: reader, count: reads.len() });
                }
                owners.clear();
                with alloc = self.alloc.local() { owners.try_extend_from_iter(reads.iter().map(|(id, _)| id.of))?; }
                owners.sort_unstable();
                previous = Some(reader);
            }
            if owners.binary_search(&record).is_err() {
                return Err(EngineError::HitWithoutReads { reader, made: record });
            }
        }
        Ok(())
    }

    /// One entered task's cause row, and its stage's counts.
    fn count(&mut self, planned: Planned, cause: Cause, identical: bool, failed: bool, cells_moved: u32) {
        self.causes.push(Entered {
            name: planned.name,
            phase: planned.phase,
            cause,
            identical,
            failed,
            cells_moved,
            dur_ns: 0,
        });
        let [units, scripts, outlines, names, heads, bodies, lints] = &mut self.report.stages;
        let stage = match planned.phase.stage {
            Stage::Units => units,
            Stage::Scripts => scripts,
            Stage::Outlines => outlines,
            Stage::Names => names,
            Stage::Heads => heads,
            Stage::Bodies => bodies,
            Stage::Lints => lints,
        };
        stage.entered = stage.entered.saturating_add(1);
        stage.identical = stage.identical.saturating_add(u32::from(identical));
    }

    // Unedited files retain their members without entries in self.planned.
    // Retirement removes both the owed plan and the row. Inline rows alone
    // have no file membership to conflict with a new plan.
    fn validate_owner(&self, plan: &Planned) -> Result<(), EngineError> {
        let name = plan.name;
        let owner = match self.planned.get(&name).copied().or_else(|| self.view.owed(name)) {
            Some(prior) => Some(prior.file),
            None => {
                let row = self.view.row(name)?;
                self.view.check_last()?;
                row.filter(|row| !row.inline).map(|row| row.file)
            }
        };
        if owner.is_some_and(|file| file != plan.file) {
            return Err(EngineError::TwoValues { name });
        }
        Ok(())
    }

    fn planned_of(&self, name: Name) -> Result<Option<Planned>, EngineError> {
        if let Some(planned) = self.planned.get(&name) {
            return Ok(Some(*planned));
        }
        if let Some(planned) = self.view.owed(name) {
            return Ok(Some(planned));
        }
        Ok(self.view.row(name)?.map(|row| row.planned(name)))
    }

    /// Puts `planned` in its phase's candidates; `moved_in` is the phase merging, whose readers
    /// must come later (invariant 2). A reader of Heads or Bodies at or before the merging wave
    /// of its own stage is put at the next wave instead: its row keeps its planned phase, and the
    /// wave it is entered at is the one its read gives.
    fn candidate(&mut self, planned: Planned, moved_in: Option<(Phase, CellId)>) -> Result<(), EngineError> {
        if moved_in.is_some() && self.in_flight(planned.name) {
            return Ok(());
        }
        let mut at = planned.phase;
        if let Some((phase, read)) = moved_in.filter(|&(phase, _)| planned.phase <= phase) {
            let waved = matches!(phase.stage, Stage::Heads | Stage::Bodies) && planned.phase.stage == phase.stage;
            if !waved {
                return Err(EngineError::BackwardRead { reader: planned.name, read, reader_phase: planned.phase, phase });
            }
            if phase.wave >= WAVE_CAP {
                return Err(EngineError::WaveTooDeep { reader: planned.name, read, wave: phase.wave });
            }
            if self.plant == Plant::SameStageStale {
                // The planted bug: the reader is dropped, its row left on the old digest.
                return Ok(());
            }
            at = Phase::new(phase.stage, phase.wave.saturating_add(1));
        }
        let alloc = self.alloc;
        self.pending.entry(at).or_insert_with(|| BTreeSet::new_in(alloc)).insert(planned.name);
        Ok(())
    }

    fn bloom_skipped_count(&self, id: &CellId) -> u32 {
        self.bloom_skipped_by_cell.get(id).map_or(0, |readers| u32::try_from(readers.len()).unwrap_or(u32::MAX))
    }

    fn clear_bloom_skipped_for_cell(&mut self, id: CellId) {
        let Some(readers) = self.bloom_skipped_by_cell.remove(&id) else { return };
        for reader in readers.iter() {
            if let Some(cells) = self.bloom_skipped_by_reader.get_mut(reader) {
                cells.remove(&id);
                if cells.is_empty() {
                    self.bloom_skipped_by_reader.remove(reader);
                }
            }
        }
    }

    fn clear_bloom_skipped_for_reader(&mut self, reader: Name) {
        let key = NameKey(reader);
        let Some(cells) = self.bloom_skipped_by_reader.remove(&key) else { return };
        for id in cells.iter() {
            if let Some(readers) = self.bloom_skipped_by_cell.get_mut(id) {
                readers.remove(&key);
                if readers.is_empty() {
                    self.bloom_skipped_by_cell.remove(id);
                }
            }
        }
    }

    /// Request-open retirement and debt visits share the same frozen rows.
    /// Later retirements get fresh caches because merges can replace any row.
    fn readers_of(
        &mut self,
        cells: &[CellId],
        moved_in: Option<Phase>,
        mut batch: Option<&mut ReaderBatch<'a>>,
    ) -> Result<(), EngineError> {
        for &id in cells {
            self.readers_of_masked(id, None, moved_in, batch.as_deref_mut())?;
        }
        Ok(())
    }

    fn readers_of_masked(
        &mut self,
        id: CellId,
        mask: Option<u128>,
        moved_in: Option<Phase>,
        mut batch: Option<&mut ReaderBatch<'a>>,
    ) -> Result<(), EngineError> {
        self.clear_bloom_skipped_for_cell(id);
        let mut readers = guard_column(replace_linear(&mut self.scratch.names, CapVec::new()), self.alloc.local());
        if let Some(detached) = batch.as_ref().and_then(|cache| cache.detached.as_ref()) {
            // Do not seal and then search the removal runs once per cell.
            // The writes remain in the index for later merges and the fold.
            self.base_readers_into(id, &mut readers)?;
            if !detached.is_empty() {
                readers.retain_mut(|name| !detached.contains(&NameKey(*name)));
            }
        } else {
            self.readers_into(id, &mut readers)?;
        }
        if readers.is_empty() {
            if self.has_prior_rows || self.plant != Plant::None || self.view.stale_of(&id).is_some() {
                self.view.count_stale(id, 0);
            }
            swap_linear(&mut self.scratch.names, &mut *readers);
            return Ok(());
        }
        let now = match batch.as_ref() {
            Some(cache) => cache.owed.as_ref().and_then(|cells| cells.get(&id)).copied().unwrap_or(ABSENT),
            None => self.view.digest(&id),
        };
        let saw_cell = self.view.prepare_saw(id, now);
        let mut found = guard_column(replace_linear(&mut self.scratch.found, CapVec::new()), self.alloc.local());
        found.clear();
        let mut stale = 0u32;
        let mut after_merge = None;

        // When a non-structural Bloom mask is supplied for `id`, filter candidate readers via
        // `Overlay::wake_with_mask_from_readers` (which preserves `readers` order, wakes readers
        // without a Bloom unconditionally, and applies `Plant::DropBloomBit`).
        let effective_mask = mask.filter(|&bits| bits != u128::MAX);
        let mut woken = guarded_column(0, self.alloc.local());
        if let Some(bits) = effective_mask {
            with alloc = self.alloc.local() {
                self.view.wake_with_mask_from_readers(crate::overlay::CellDelta::masked(id, bits), &readers, &mut woken)?;
            }
        }
        let mut woken_at = 0usize;
        let alloc = self.alloc;
        let mut skipped_stale: Option<Skipped<'a, NameKey>> = None;

        for reader in readers.iter() {
            let is_woken = match effective_mask {
                Some(_) => {
                    if woken.get(woken_at) == Some(reader) {
                        woken_at = woken_at.saturating_add(1);
                        true
                    } else {
                        false
                    }
                }
                None => true,
            };
            // A reader whose row saw today's digest of the cell is today's for it: the maker of
            // an inline record, or a reader merged in the same phase (invariant 4). A made row
            // is a candidate like any; the phase decides whether it is still needed (invariant 10).
            let (saw, cached) = if let Some(cache) = batch.as_deref_mut() {
                let (row, queued) = match cache.rows.entry(NameKey(*reader)) {
                    Entry::Occupied(entry) => entry.into_mut(),
                    Entry::Vacant(entry) => {
                        #[cfg(test)]
                        if self.view.cell_tombstoned(&id) {
                            self.retire_probes += 1;
                        }
                        let row = self.view.batch_row(*reader, cache.owed.as_ref(), &mut self.report.settle.compared)?;
                        entry.insert((row, false))
                    }
                };
                let saw = self.view.saw_batch(*reader, row, &saw_cell, &mut self.report.settle.compared)?;
                (saw, Some((row, queued)))
            } else {
                let (saw, compared) = self.view.saw_prepared(*reader, &saw_cell)?;
                self.report.settle.compared = self.report.settle.compared.saturating_add(u64::from(compared));
                (saw, None)
            };
            self.report.settle.saw_calls = self.report.settle.saw_calls.saturating_add(1);
            match saw {
                Some(true) => continue,
                Some(false) => stale = stale.checked_add(1).ok_or(EngineError::StaleCount { cell: id })?,
                None => {}
            }
            if !is_woken {
                if saw == Some(false) {
                    skipped_stale.get_or_insert_with(|| {
                        Set::new(SetOpts { hasher: DigestState, alloc, capacity: None })
                    }).insert(NameKey(*reader));
                }
                continue;
            }
            // The ready path's one check (ready.rs R1): a row merges once a request, so a reader
            // merged this request that saw another digest read the cell before it was final.
            // This replaces the phase path's second waves.
            if self.ready && saw == Some(false) && self.view.row_now(*reader).is_some_and(|row| row.serial == self.serial) {
                after_merge = Some(*reader);
                break;
            }
            // The pending set needs one insertion. In-flight readers validate at merge.
            let plan = if let Some((row, queued)) = cached {
                if *queued {
                    continue;
                }
                *queued = true;
                match row {
                    BatchRow::Point => self.planned_of(*reader)?,
                    BatchRow::Missing => self.planned.get(reader).copied().or_else(|| self.view.owed(*reader)),
                    BatchRow::Made { plan, .. } => self.planned.get(reader).copied().or_else(|| self.view.owed(*reader)).or(Some(*plan)),
                }
            } else {
                self.planned_of(*reader)?
            };
            if let Some(planned) = plan {
                with alloc = self.alloc.local() { found.try_push(planned).map_err(|refused| refused.why)?; }
            }
        }
        if let Some(reader) = after_merge {
            swap_linear(&mut self.scratch.names, &mut *readers);
            swap_linear(&mut self.scratch.found, &mut *found);
            return Err(EngineError::ReadAfterMerge { reader, read: id });
        }
        if let Some(skipped_stale) = skipped_stale {
            for &reader in skipped_stale.iter() {
                self.bloom_skipped_by_reader.entry(reader).or_insert_with(|| {
                    Set::new(SetOpts { hasher: DigestState, alloc, capacity: None })
                }).insert(id);
            }
            self.bloom_skipped_by_cell.insert(id, skipped_stale);
        }
        // The cell's stale count from this visit on (overlay.rs "Stale counts"): `finish` settles
        // the cell when it equals `bloom_skipped_count`, asking no reader again. On a cold build
        // (`!has_prior_rows`), only track cells that actually observed a stale reader so
        // `Overlay::put_row` does not search a 200k-entry `stale` map on every read.
        if stale > 0 {
            self.had_stale_cell = true;
            self.view.count_stale(id, stale);
        } else if self.has_prior_rows || self.plant != Plant::None || self.view.stale_of(&id).is_some() {
            self.view.count_stale(id, 0);
        }
        swap_linear(&mut self.scratch.names, &mut *readers);
        for planned in found.iter() {
            self.candidate(*planned, moved_in.map(|phase| (phase, id)))?;
        }
        swap_linear(&mut self.scratch.found, &mut *found);
        Ok(())
    }

    /// A cell's digest changed (or it went): recorded, owed, and its readers made candidates.
    fn move_cell(&mut self, id: CellId, digest: Option<ContentId>, phase: Option<Phase>) -> Result<(), EngineError> {
        self.move_cell_masked(id, digest, None, phase)
    }

    /// Like [`Engine::move_cell`], with an optional 128-bit Bloom wake mask (`Buffer::cell_masks`).
    fn move_cell_masked(&mut self, id: CellId, digest: Option<ContentId>, mask: Option<u128>, phase: Option<Phase>) -> Result<(), EngineError> {
        self.view.set_cell(id, digest);
        self.moved.insert(id, self.entered.len());
        self.readers_of_masked(id, mask, phase, None)
    }

    /// Two-phase batch retirement (`self.plant == Plant::None`): detaches every retired row and
    /// all recursive grown rows first (removing their reader edges while keeping pre-batch cell
    /// digests stable for `take_row` stale accounting), checks unique surviving orphan definers
    /// once each, tombstones all retired cells to absent, and only then wakes surviving live
    /// readers. Each shared reader's observations are projected once per batch.
    fn retire_batch(
        &mut self,
        stack: &mut CapVec<Name>,
        phase: Option<Phase>,
        opening: Option<(&mut ReaderBatch<'a>, &[CellId])>,
    ) -> Result<(), EngineError> {
        let alloc = self.alloc;
        let mut local = ReaderBatch::new_in(alloc);
        let (batch, owed) = opening.unwrap_or((&mut local, &[]));
        let detached = &mut batch.detached;
        let mut orphan_candidates = Set::new(SetOpts { hasher: DigestState, alloc, capacity: None });
        let mut retired_cells = guarded_column(0, alloc.local());
        while let Some(name) = stack.pop() {
            if detached.as_ref().is_some_and(|rows| rows.contains(&NameKey(name))) {
                continue;
            }
            let Some((row, has_grown)) = self.view.take_row_with_grown(name)? else { continue };
            if let Some(rows) = detached.as_mut() {
                rows.insert(NameKey(name));
            }
            self.report.retired = self.report.retired.saturating_add(1);
            self.clear_bloom_skipped_for_reader(name);
            self.view.set_findings(name, false);
            self.index.try_write_reader_batch(name, &row.reads, false)?;
            let mut prev_of: Option<Name> = None;
            for id in row.reads.iter() {
                if id.of != name && prev_of != Some(id.of) {
                    prev_of = Some(id.of);
                    orphan_candidates.insert(NameKey(id.of));
                }
            }
            for (cell, _) in row.defines.iter() {
                with alloc = self.alloc.local() { retired_cells.try_push(CellId { of: name, cell: *cell }).map_err(|refused| refused.why)?; }
            }
            if row.facts.file != name && has_grown {
                let cap = self.alloc.local();
                let grown = guard_column(with alloc = cap { self.view.take_file(name) }?, cap);
                for one in grown.iter() {
                    self.view.unowe(*one);
                    if self.planned.get(one).is_some_and(|p| p.file == name) {
                        self.planned.remove(one);
                    }
                    with alloc = self.alloc.local() { stack.try_push(*one).map_err(|refused| refused.why)?; }
                }
            }
        }
        if !orphan_candidates.is_empty() {
            let cap = alloc.local();
            let mut sorted_orphans = guard_column(with alloc = cap { CapVec::try_with_capacity(orphan_candidates.len())? }, cap);
            for key in orphan_candidates.iter() {
                with alloc = self.alloc.local() { sorted_orphans.push(key.0) }
            }
            canonicalize(&mut sorted_orphans, Alloc::from(alloc), |&name| name_order(name))?;
            for &definer in sorted_orphans.iter() {
                if !detached.as_ref().is_some_and(|rows| rows.contains(&NameKey(definer)))
                    && self.view.row(definer)?.is_some_and(|row| row.inline)
                {
                    self.orphans.insert(definer);
                }
            }
        }
        canonicalize(&mut retired_cells, Alloc::from(alloc), |id| (name_order(id.of), id.cell.0))?;
        retired_cells.dedup();
        for &id in retired_cells.iter() {
            self.view.set_cell(id, None);
            self.moved.insert(id, self.entered.len());
        }
        for &id in owed {
            if !self.moved.contains_key(&id) {
                batch.owed.get_or_insert_with(|| CellTable::new_in(alloc)).insert(id, self.view.digest(&id));
            }
        }
        self.readers_of(&retired_cells, phase, Some(batch))
    }

    /// Removes `name`'s row: its reads leave the reverse index and its cells move to absent. A
    /// grower's growth goes with it (invariant 11): the tasks listed under it in `by_file`, when
    /// it is not its own file (an outline is its file's namesake, never a grower).
    fn remove_row(&mut self, name: Name, phase: Option<Phase>) -> Result<(), EngineError> {
        let mut stack = guarded_column(0, self.alloc.local());
        with alloc = self.alloc.local() { stack.try_push(name).map_err(|refused| refused.why)?; }
        while let Some(name) = stack.pop() {
            let Some(row) = self.view.take_row(name)? else { continue };
            self.clear_bloom_skipped_for_reader(name);
            self.view.set_findings(name, false);
            self.index.reserve(row.reads.len())?;
            for id in row.reads.iter() {
                self.unread(*id, name)?;
            }
            for (cell, _) in row.defines.iter() {
                self.move_cell(CellId { of: name, cell: *cell }, None, phase)?;
            }
            if row.facts.file != name {
                let cap = self.alloc.local();
                let grown = guard_column(with alloc = cap { self.view.take_file(name) }?, cap);
                for one in grown.iter() {
                    self.view.unowe(*one);
                    self.planned.remove(one);
                    self.report.retired = self.report.retired.saturating_add(u32::from(self.view.row(*one)?.is_some()));
                    with alloc = self.alloc.local() { stack.try_push(*one).map_err(|refused| refused.why)?; }
                }
            }
        }
        Ok(())
    }

    fn unread(&mut self, id: CellId, reader: Name) -> Result<(), EngineError> {
        self.index.try_write(id, reader, false)?;
        // A made record that lost a reader may have none left (invariant 10).
        if id.of != reader && self.view.row(id.of)?.is_some_and(|row| row.inline) {
            self.orphans.insert(id.of);
        }
        Ok(())
    }

    /// Update the reverse index from the two sets of selectors. The forward observations
    /// retain both their order and their digests. Only the detached old list is scratch.
    fn replace_reads(&mut self, reader: Name, old: &mut [CellId], reads: &[(CellId, ContentId)], order: &[u32]) -> Result<(), EngineError> {
        if old.is_empty() || reads.is_empty() || self.plant == Plant::RewriteAllMemberships {
            self.index.reserve(old.len().saturating_add(reads.len()))?;
            for &id in old.iter() {
                self.unread(id, reader)?;
            }
            for &(id, _) in reads {
                self.index.try_write(id, reader, true)?;
            }
            return Ok(());
        }
        if old.iter().copied().eq(reads.iter().map(|&(id, _)| id)) {
            return Ok(());
        }
        crate::readers::canonicalize_in_place(old);
        let cell = |at: u32| read_at(reads, at).map(|&(id, _)| id).ok_or(ReaderIndexOverflow::MissingRank(at));
        let mut old = old.iter().copied().peekable();
        let mut new = order.iter().copied().peekable();
        while let (Some(&before), Some(&at)) = (old.peek(), new.peek()) {
            let now = cell(at)?;
            match before.cmp(&now) {
                core::cmp::Ordering::Less => {
                    self.unread(before, reader)?;
                    let _ = old.next();
                }
                core::cmp::Ordering::Greater => {
                    self.index.try_write(now, reader, true)?;
                    let _ = new.next();
                }
                core::cmp::Ordering::Equal => {
                    let _ = old.next();
                    let _ = new.next();
                }
            }
        }
        self.index.reserve(old.len().saturating_add(new.len()))?;
        for id in old {
            self.unread(id, reader)?;
        }
        for at in new {
            self.index.try_write(cell(at)?, reader, true)?;
        }
        Ok(())
    }

    /// Applies one result; true when it came out the same bytes as the task's last row (`out`
    /// equal), a wasted entry. Its defined cells that moved are pushed on `moved`, for the merge
    /// to move once the phase's rows are all in.
    fn apply(&mut self, planned: Planned, mut done: Done<'a>, phase: Phase, inline: bool, moved: &mut CapVec<(CellId, Option<ContentId>)>) -> Result<bool, EngineError> {
        let name = planned.name;
        // The two-way diff below must see each selector exactly once in ascending order.
        if !done.defines.iter().zip(done.defines.iter().skip(1)).all(|(a, b)| a.0 < b.0) {
            done.defines.sort_unstable_by_key(|&(cell, _)| cell);
            if done.defines.iter().zip(done.defines.iter().skip(1)).any(|(a, b)| a.0 == b.0) {
                return Err(EngineError::TwoValues { name });
            }
        }
        // Refuse excessive or duplicate reads before changing the row or its owed mark.
        let alloc = self.alloc;
        let by_cell = by_cell(name, &done.reads, alloc)?;
        let identical = self.view.row(name)?.is_some_and(|old| old.out == done.out);
        if done.failed {
            self.report.failed = self.report.failed.saturating_add(1);
            if self.plant == Plant::FailureNotKept {
                self.view.owe(planned);
                return self.remove_row(name, Some(phase)).map(|()| identical);
            }
        }
        self.view.unowe(name);
        let mut old = self.view.take_row(name)?;
        self.clear_bloom_skipped_for_reader(name);
        let old_reads = old.as_mut().map(|row| row.reads.as_mut_slice()).unwrap_or(&mut []);
        self.replace_reads(name, old_reads, &done.reads, &by_cell)?;
        // The defined cells: each that moved is recorded and its readers made candidates. The
        // last row's digests are the answer's kept form (`CellDigest`): equal bytes compare
        // equal there too, so a define compares all 32 bytes with CellDigest::of.
        let empty: &[(Cell, CellDigest)] = &[];
        let before = old.as_ref().map_or(empty, |old| old.defines.as_slice());
        let old_from_last = old.as_ref().is_some_and(|old| old.from_last);
        let absent_digest = CellDigest::of(&ABSENT);
        let mut previous = before.iter().peekable();
        let mut current = done.defines.iter().peekable();
        loop {
            match (previous.peek().copied(), current.peek().copied()) {
                (Some(b), Some(n)) if b.0 == n.0 => {
                    let id = CellId { of: name, cell: n.0 };
                    // When `old` came from `self.last` with a non-ABSENT digest, every cell in
                    // `old.defines` is already in `self.last`'s cell table unless tombstoned in
                    // `self.work.cells` during this request; skip the `Ask::Cell` page lookup.
                    let changed = b.1 != CellDigest::of(&n.1)
                        || if old_from_last && b.1 != absent_digest {
                            self.view.cell_tombstoned(&id)
                        } else {
                            !self.view.has_cell(&id)
                        };
                    if changed {
                        with alloc = alloc.local() { moved.try_push((id, Some(n.1))).map_err(|refused| refused.why)?; }
                    }
                    let _ = previous.next();
                    let _ = current.next();
                }
                (Some(b), Some(n)) if b.0 < n.0 => {
                    with alloc = alloc.local() { moved.try_push((CellId { of: name, cell: b.0 }, None)).map_err(|refused| refused.why)?; }
                    let _ = previous.next();
                }
                (Some(b), None) => {
                    with alloc = alloc.local() { moved.try_push((CellId { of: name, cell: b.0 }, None)).map_err(|refused| refused.why)?; }
                    let _ = previous.next();
                }
                (Some(_) | None, Some(n)) => {
                    with alloc = alloc.local() { moved.try_push((CellId { of: name, cell: n.0 }, Some(n.1))).map_err(|refused| refused.why)?; }
                    let _ = current.next();
                }
                (None, None) => break,
            }
        }
        self.view.set_findings(name, done.findings > 0 || done.failed);
        self.view.put_row(
            name,
            Row {
                key: done.key,
                phase: planned.phase,
                file: planned.file,
                source: planned.source,
                out: done.out,
                serial: self.serial,
                defines: done.defines,
                reads: done.reads,
                by_cell,
                findings: done.findings,
                inline,
                failed: done.failed,
            },
        );
        Ok(identical)
    }
}

impl<'a, S: Scope, L: Fold<'a>, R: ReaderIndex<'a>> Engine<'a, S, L, R> {
    /// Ends the request: the owed cells are this request's moved ones and the earlier ones, less
    /// each whose every reader's row saw its digest; this request's writes go to the form
    /// ([`Fold`]).
    pub fn finish(self) -> Result<Finished<'a, L::Out>, EngineError> {
        self.finish_with_readers(|_| Ok(()))
    }

    /// Hand the canonical, base-relative membership delta to a writer before the form consumes
    /// the very same column. A refused write prevents the fold.
    pub fn finish_with_readers(mut self, readers: impl FnOnce(&ReaderEdits<'a>) -> Result<(), EngineError>) -> Result<Finished<'a, L::Out>, EngineError> {
        if let Some(error) = self.merge_error {
            return Err(error);
        }
        let cap = self.alloc.local();
        self.view.check_last()?;
        if self.open.is_some() || !self.saved.is_empty() {
            return Err(EngineError::OutOfTurn);
        }
        if self.view.refused() {
            return Err(EngineError::ViewRefused { phase: self.passed });
        }
        self.retire_orphans()?;
        if let Some((&phase, names)) = self.pending.first_key_value() {
            if let Some(&name) = names.first() {
                return Err(EngineError::StillPending { phase, name });
            }
        }
        if !self.has_prior_rows && self.plant == Plant::None {
            // Cold fast path: `last` had zero standing rows and zero prior owed cells, so no prior
            // reader exists for any cell defined during this request. Skip inserting and removing
            // every moved cell in `work.owed_cells`, keeping only any cell that actually observed
            // a still-stale reader during this request.
            let owed_count = u32::try_from(self.moved.len()).unwrap_or(u32::MAX);
            let mut still_owed = 0u32;
            if self.had_stale_cell {
                for id in self.moved.keys() {
                    let skipped = self.bloom_skipped_count(id);
                    if self.view.stale_of(id).is_some_and(|count| count > skipped) {
                        self.view.owe_cell(*id, self.serial);
                        still_owed = still_owed.saturating_add(1);
                    }
                }
            } else {
                self.view.forget_owed_cells();
            }
            let (saw_calls, compared) = self.view.take_cost();
            self.report.settle.saw_calls = self.report.settle.saw_calls.saturating_add(saw_calls);
            self.report.settle.compared = self.report.settle.compared.saturating_add(compared);
            self.report.settle.owed = owed_count;
            self.report.settle.settled = owed_count.saturating_sub(still_owed);
        } else if self.plant == Plant::None {
            // Fast settle: check every moved cell directly against `self.view.stale_of(id)`
            // without inserting and immediately deleting millions of already-settled cells in
            // `work.owed_cells`.
            let mut owed_count = 0u32;
            let mut settled_count = 0u32;
            for id in self.moved.keys() {
                let skipped = self.bloom_skipped_count(id);
                let is_settled = match self.view.stale_of(id) {
                    Some(count) => count == skipped,
                    None => return Err(EngineError::StaleCount { cell: *id }),
                };
                owed_count = owed_count.saturating_add(1);
                if is_settled {
                    settled_count = settled_count.saturating_add(1);
                    if self.view.is_owed_cell(id) {
                        self.view.settle(*id);
                    }
                } else {
                    self.view.owe_cell(*id, self.serial);
                }
            }
            let prior_owed = guard_column(with alloc = cap { self.view.owed_cells()? }, cap);
            let mut settled_prior = guarded_column(0, self.alloc.local());
            for id in prior_owed.iter() {
                if self.moved.contains_key(id) {
                    continue;
                }
                owed_count = owed_count.saturating_add(1);
                let skipped = self.bloom_skipped_count(id);
                match self.view.stale_of(id) {
                    Some(count) if count == skipped => {
                        settled_count = settled_count.saturating_add(1);
                        with alloc = self.alloc.local() { settled_prior.try_push(*id).map_err(|refused| refused.why)?; }
                    }
                    Some(_) => {}
                    None => return Err(EngineError::StaleCount { cell: *id }),
                }
            }
            for id in settled_prior.iter() {
                self.view.settle(*id);
            }
            let (saw_calls, compared) = self.view.take_cost();
            self.report.settle.saw_calls = self.report.settle.saw_calls.saturating_add(saw_calls);
            self.report.settle.compared = self.report.settle.compared.saturating_add(compared);
            self.report.settle.owed = owed_count;
            self.report.settle.settled = settled_count;
        } else {
            for id in self.moved.keys() {
                self.view.owe_cell(*id, self.serial);
            }
            // A cell is settled when every woken stale reader's row saw its digest: its stale
            // count equals `bloom_skipped_count(id)` (the exact count of still-untouched readers
            // skipped by Bloom-masked wake).
            let owed = guard_column(with alloc = cap { self.view.owed_cells()? }, cap);
            let mut settled = guarded_column(0, self.alloc.local());
            for id in owed.iter() {
                let skipped = self.bloom_skipped_count(id);
                match self.view.stale_of(id) {
                    Some(count) if count == skipped => with alloc = cap { settled.try_push(*id).map_err(|refused| refused.why)?; },
                    Some(_) => {}
                    None => return Err(EngineError::StaleCount { cell: *id }),
                }
            }
            let (saw_calls, compared) = self.view.take_cost();
            self.report.settle.saw_calls = self.report.settle.saw_calls.saturating_add(saw_calls);
            self.report.settle.compared = self.report.settle.compared.saturating_add(compared);
            self.report.settle.owed = u32::try_from(owed.len()).unwrap_or(u32::MAX);
            self.report.settle.settled = u32::try_from(settled.len()).unwrap_or(u32::MAX);
            for id in settled.iter() {
                self.view.settle(*id);
            }
            if self.plant == Plant::OwedForgotten {
                self.view.forget_owed_cells();
            }
        }
        // The owed rows held (invariant 13): each owed task whose row is under today's key. The
        // owed set is small by construction (read whole by `Overlay::new_in`): one lookup each.
        // Today's key is the plan's this request gave, else the plan the task was owed with.
        let owed_tasks = guard_column(with alloc = cap { self.view.owed_tasks()? }, cap);
        let mut owed_rows = 0u32;
        for owed in owed_tasks.iter() {
            let planned = self.planned.get(&owed.name).copied().unwrap_or(*owed);
            let key = self.tools.key(planned.name, &planned.source);
            if self.view.row(planned.name)?.is_some_and(|row| row.key == key) {
                owed_rows = owed_rows.saturating_add(1);
            }
        }
        self.report.owed_rows = owed_rows;
        // Any owed task held, with a row under today's key or not, refuses the certificate: its
        // row is not today's answer for its plan until a request reaches it.
        let holds_owed = !owed_tasks.is_empty() && self.plant != Plant::OwedRowCertified;
        self.report.certified = self.report.entered == 0 && self.moved.is_empty() && !holds_owed;
        // The reverse index's writes, one sorted column, to the working set the form folds.
        let mut cost = self.index.cost();
        cost.phase_allocations_max = self.report.index.phase_allocations_max;
        self.report.index = cost;
        let edits = self.index.try_finish(self.alloc)?;
        self.view.put_readers(edits)?;
        self.view.check_last()?;
        let touched = self.view.touched();
        let (last, mut work) = self.view.into_parts();
        // Commit file ownership and membership together before the reader
        // writer can observe any change. Sort once per file, never per task.
        for (&file, additions) in self.scratch.body_members.iter_mut() {
            additions.sort_unstable();
            for &name in additions.iter() {
                let Some(Some(row)) = work.rows.get_mut(&name) else {
                    return Err(EngineError::NoResult { name });
                };
                if row.serial != self.serial || row.file != file || self.planned.get(&name) != Some(&row.planned(name)) {
                    return Err(EngineError::TwoValues { name });
                }
                row.inline = false;
            }
            let Some(Some(members)) = work.by_file.get_mut(&file) else {
                return Err(EngineError::FiledUnplanned { file });
            };
            members.try_extend_from_slice(additions)?;
            members.sort_unstable();
            members.dedup();
        }
        readers(&work.readers)?;
        let answer = last.fold(work)?;
        Ok(Finished { answer, report: self.report, entered: self.entered, causes: self.causes, touched })
    }
}

/// One request's loop: each phase opened, run on the pool into the buffers, merged.
pub fn drive<'a, S: Scope, P: Pool<'a>, L: LastAnswer + Sync, R: ReaderIndex<'a>>(
    engine: &mut Engine<'a, S, L, R>,
    pool: &mut P,
    buffers: &mut [Buffer<'a>],
    work: &(dyn Fn(&P::Cx, View<'_, 'a, L>, &Task, &mut Buffer<'a>) + Sync),
) -> Result<(), EngineError> {
    drive_growing(engine, pool, buffers, work, &mut |_| Ok(()))
}

/// [`drive`] with growth (invariant 11): after each phase's merge, `grow` is handed the engine to
/// call [`Engine::grow`] for each grower among [`Engine::merged`], before the next phase opens.
pub fn drive_growing<'a, S: Scope, P: Pool<'a>, L: LastAnswer + Sync, R: ReaderIndex<'a>>(
    engine: &mut Engine<'a, S, L, R>,
    pool: &mut P,
    buffers: &mut [Buffer<'a>],
    work: &(dyn Fn(&P::Cx, View<'_, 'a, L>, &Task, &mut Buffer<'a>) + Sync),
    grow: &mut dyn FnMut(&mut Engine<'a, S, L, R>) -> Result<(), EngineError>,
) -> Result<(), EngineError> {
    while engine.next_phase()?.is_some() {
        // Neither a partially run batch nor a partially grown plan can be
        // finished if the caller catches an unwind out of the driver.
        let mut batch = LinearGuard::new(&mut *engine, |e: &mut Engine<'a, S, L, R>| {
            e.merge_error.get_or_insert(EngineError::OutOfTurn);
        });
        {
            let view = batch.view();
            let tasks = batch.tasks();
            pool.run(tasks, buffers, &|cx: &P::Cx, task: &Task, buffer: &mut Buffer<'a>| {
                // A pool may catch a task panic after it appended Done. Roll
                // back every column so merge still requires a complete result.
                let done = buffer.done.len();
                let made = buffer.made.len();
                let owed = buffer.owed.len();
                let masks = buffer.cell_masks.len();
                let mut output = LinearGuard::new(buffer, |b: &mut Buffer<'a>| {
                    b.done.truncate(done);
                    b.made.truncate(made);
                    b.owed.truncate(owed);
                    b.cell_masks.truncate(masks);
                });
                work(cx, view, task, &mut **output);
                let _ = LinearGuard::dismiss(output);
            });
        }
        batch.merge(buffers)?;
        if let Err(error) = grow(&mut **batch) {
            batch.merge_error.get_or_insert(error);
            return Err(error);
        }
        let _ = LinearGuard::dismiss(batch);
    }
    Ok(())
}

#[cfg(test)]
mod readers_csr_tests {
    use super::{
        ABSENT, Answer, BodyAdmission, Buffer, Cause, Cell, CellId, ContentId, Done, Edit, Engine,
        EngineError, Everything, Gen, IndexVec, LinearGuard, Made, Name, Phase, Planned, Plant,
        ReaderEdits, Readers, Row, Scope, Stage, Stands, Task, Tool, Tools, Vec, by_cell, guarded_column,
        key,
    };
    use crate::test_support::Require;
    use blaze_drive::key::Kind;
    use ::alloc::collections::{BTreeMap as StdMap, BTreeSet as StdSet};
    use ::alloc::vec::Vec as StdVec;

    fn cell(owner: u32, tag: u8) -> CellId {
        CellId {
            of: Name::new(Kind::Signature, ContentId::of("readers test owner", &owner.to_le_bytes())),
            cell: Cell([tag; 16]),
        }
    }

    fn reader(id: u32) -> Name {
        Name::new(Kind::BodyCheck, ContentId::of("readers test body", &id.to_le_bytes()))
    }

    #[test]
    fn pending_ready_sees_past_a_blocked_wave() {
        let alloc = crate::sim::alloc();
        let tools = Tools([crate::sim::TOOL; key::KINDS]);
        let file = Name::new(Kind::FileItems, ContentId([1; 32]));
        let blocked = Planned { name: reader(1), file, phase: Phase::new(Stage::Bodies, 0), source: ContentId([2; 32]) };
        let ready = Planned { name: reader(2), phase: Phase::new(Stage::Bodies, 1), ..blocked };
        let plan = [blocked, ready];
        let files = [(file, &plan[..])];
        let mut engine = Engine::new_in(tools, Answer::new_in(alloc), &Edit { files: &files }, Everything, Plant::None, alloc)
            .require("two body waves");
        assert!(engine.has_pending_ready(Stage::Bodies, &mut |name| name == ready.name));
        assert_eq!(engine.next_phase_in(Stage::Bodies, &mut |name, _| name == ready.name), Ok(Some(ready.phase)));
        assert!(!engine.has_pending_ready(Stage::Bodies, &mut |name| name == ready.name));
        assert!(engine.has_pending_ready(Stage::Bodies, &mut |name| name == blocked.name));
    }

    #[test]
    fn duplicate_results_refuse_before_worker_key_validation() {
        let alloc = crate::sim::alloc();
        let tools = Tools([crate::sim::TOOL; key::KINDS]);
        let file = Name::file(b"src/lib.rs");
        let phase = Phase::new(Stage::Bodies, 0);
        let name = reader(1);
        let plan = [Planned { name, file, phase, source: ContentId([2; 32]) }];
        let files = [(file, &plan[..])];
        for reverse in [false, true] {
            let mut engine = Engine::new_in(tools, Answer::new_in(alloc), &Edit { files: &files },
                Everything, Plant::None, alloc).require("plan");
            assert_eq!(engine.next_phase(), Ok(Some(phase)));
            let mut buffers = [Buffer::new_in(alloc), Buffer::new_in(alloc)];
            let key = engine.tasks()[0].key;
            let mut wrong = key;
            wrong.0.0[0] ^= 1;
            for (buffer, key) in buffers.iter_mut().zip([key, wrong]) {
                buffer.push(Done {
                    name, key, out: plan[0].source, defines: Vec::new_in(alloc),
                    reads: Vec::new_in(alloc), findings: 0, failed: false,
                }, Stands::ByReads);
            }
            if reverse {
                buffers.reverse();
            }
            assert_eq!(engine.merge(&mut buffers), Err(EngineError::TwoValues { name }));
        }
    }

    #[test]
    fn reject_ambiguous_edit_ownership() {
        let alloc = crate::sim::alloc();
        let tools = Tools([crate::sim::TOOL; key::KINDS]);
        let file = Name::new(Kind::FileItems, ContentId([1; 32]));
        let task = Planned { name: reader(1), file, phase: Phase::new(Stage::Bodies, 0), source: ContentId([2; 32]) };
        let refusal = |files: &[(Name, &[Planned])]| {
            Engine::new_in(tools, Answer::new_in(alloc), &Edit { files }, Everything, Plant::None, alloc).err()
        };
        assert_eq!(refusal(&[(file, &[task]), (file, &[])]), Some(EngineError::FiledTwice { file }));
        assert_eq!(refusal(&[(file, &[task, task])]), Some(EngineError::TwoValues { name: task.name }));
        assert_eq!(refusal(&[(reader(2), &[task])]), Some(EngineError::FiledForeign { file: reader(2), name: task.name }));
    }

    #[test]
    fn body_discoveries_survive_split_merges_and_match_an_exhaustive_edit() {
        let alloc = blaze_own::testing::heap().shared();
        let tools = Tools([Tool(ContentId([7; 32])); key::KINDS]);
        let file = Name::new(Kind::FileItems, ContentId([1; 32]));
        let phase = Phase::new(Stage::Bodies, 0);
        let plan = [1u8, 2, 3].map(|id| Planned {
            name: reader(u32::from(id)), file, phase, source: ContentId([id; 32]),
        });
        let start = |tasks: &[Planned]| {
            let files = [(file, tasks)];
            Engine::new_in(tools, Answer::new_in(alloc), &Edit { files: &files }, Everything, Plant::None, alloc)
                .require("plan")
        };
        let input = cell(7, 1);
        let push = |buffer: &mut Buffer<'_>, task: Task| {
            let mut reads = Vec::new_in(alloc);
            let owed = task.planned.name == plan[2].name;
            if owed {
                reads.push((input, ABSENT));
            }
            buffer.push(Done {
                name: task.planned.name, key: task.key, out: task.planned.source,
                defines: Vec::new_in(alloc), reads, findings: u32::from(owed), failed: false,
            }, if owed { Stands::OwedNextRequest } else { Stands::ByReads });
        };
        let mut all = start(&plan);
        assert_eq!(all.next_phase(), Ok(Some(phase)));
        let mut buffers = [Buffer::new_in(alloc)];
        for &task in all.tasks() {
            push(&mut buffers[0], task);
        }
        all.merge(&mut buffers).require("complete all");
        let expected = all.finish().require("exhaustive answer");

        for [first, second] in [[plan[1], plan[2]], [plan[2], plan[1]]] {
            let mut engine = start(&plan[..1]);
            assert_eq!(engine.admit_body(first), Ok(BodyAdmission::Closed));
            assert_eq!(engine.next_phase(), Ok(Some(phase)));
            let root = engine.tasks()[0];
            assert_eq!(engine.admit_body(plan[0]), Ok(BodyAdmission::Existing));
            assert_eq!(engine.admit_body(first), Ok(BodyAdmission::Admitted));
            assert_eq!(engine.admit_body(first), Ok(BodyAdmission::Existing));
            assert_eq!(engine.admit_body(Planned { source: ContentId([9; 32]), ..first }),
                Err(EngineError::TwoValues { name: first.name }));
            assert_eq!(engine.tasks(), &[root]);
            assert_eq!(engine.next_phase_in(Stage::Bodies, &mut |_, _| true), Ok(Some(phase)));
            let child = engine.tasks()[0];
            assert_eq!(child.planned, first);
            push(&mut buffers[0], child);
            engine.merge_tasks(phase, &mut buffers).require("child before root");
            // Only the saved batch remains. It still holds admission open.
            assert_eq!(engine.admit_body(first), Ok(BodyAdmission::Existing));
            assert_eq!(engine.admit_body(second), Ok(BodyAdmission::Admitted));
            assert_eq!(engine.edited_phase_size(phase), 3);
            push(&mut buffers[0], root);
            engine.merge_tasks(phase, &mut buffers).require("root");
            assert_eq!(engine.next_phase(), Ok(Some(phase)));
            assert_eq!(engine.tasks()[0].planned, second);
            push(&mut buffers[0], engine.tasks()[0]);
            engine.merge(&mut buffers).require("last child");
            assert_eq!(engine.admit_body(second), Ok(BodyAdmission::Closed));
            assert_eq!(engine.next_phase(), Ok(None));
            let actual = engine.finish_with_readers(|edits| {
                assert_eq!(edits.get(0), Some(((input, plan[2].name), true)));
                Ok(())
            }).require("all admitted work filed");
            assert_eq!(actual.report.results, 3);
            assert_eq!(actual.answer.rows, expected.answer.rows);
            assert_eq!(actual.answer.by_file, expected.answer.by_file);
            assert_eq!(actual.answer.with_findings, expected.answer.with_findings);
            assert_eq!(actual.answer.owed_tasks.get(&plan[2].name), Some(&plan[2]));
            assert_eq!(actual.answer.readers, expected.answer.readers);
            let mut next = Engine::new_in(tools, actual.answer, &Edit { files: &[(file, &plan[..1])] },
                Everything, Plant::None, alloc).require("prune both children");
            assert_eq!(next.next_phase(), Ok(None));
            let pruned = next.finish().require("pruned");
            assert_eq!(pruned.report.retired, 2);
            assert!(pruned.answer.owed_tasks.is_empty());
            assert!(pruned.answer.readers.get(&input).is_none());
        }
    }

    #[test]
    fn discovery_and_inline_completion_preserve_the_same_file_owner_in_either_order() {
        let alloc = blaze_own::testing::heap().shared();
        let tools = Tools([Tool(ContentId([5; 32])); key::KINDS]);
        let file = Name::file(b"src/lib.rs");
        let phase = Phase::new(Stage::Bodies, 0);
        let [maker, sibling, child] = [1u8, 2, 3].map(|id| Planned {
            name: reader(u32::from(id)), file, phase, source: ContentId([id; 32]),
        });
        let roots = [maker, sibling];
        let files = [(file, roots.as_slice())];
        let result = |plan: Planned| Done {
            name: plan.name, key: tools.key(plan.name, &plan.source), out: plan.source,
            defines: Vec::new_in(alloc), reads: Vec::new_in(alloc), findings: 0, failed: false,
        };
        let id = CellId { of: child.name, cell: Cell([1; 16]) };
        for early in [true, false] {
            let mut engine = Engine::new_in(tools, Answer::new_in(alloc), &Edit { files: &files },
                Everything, Plant::None, alloc).require("plan");
            assert_eq!(engine.next_phase(), Ok(Some(phase)));
            if early {
                assert_eq!(engine.admit_body(child), Ok(BodyAdmission::Admitted));
            }
            let mut buffers = [Buffer::new_in(alloc)];
            let mut made = result(child);
            made.defines.push((id.cell, child.source));
            let mut parent = result(maker);
            parent.reads.push((id, child.source));
            buffers[0].made.push(Made { planned: child, done: made, by: maker.name });
            buffers[0].push(parent, Stands::ByReads);
            engine.merge_tasks(phase, &mut buffers).require("maker");
            if !early {
                assert_eq!(engine.admit_body(child), Ok(BodyAdmission::Admitted));
            }
            assert_eq!(engine.admit_body(child), Ok(BodyAdmission::Existing));
            buffers[0].push(result(sibling), Stands::ByReads);
            engine.merge_tasks(phase, &mut buffers).require("sibling");
            assert_eq!(engine.next_phase(), Ok(None));
            let answer = engine.finish().require("promote inline body").answer;
            assert!(!answer.rows.get(&child.name).require("child").inline);
            let members = answer.by_file.get(&file).require("file");
            assert_eq!(members.len(), 3);
            assert!(members.windows(2).all(|pair| pair[0] < pair[1]));
            assert_eq!(answer.readers.get(&id), Some(core::slice::from_ref(&maker.name)));
        }
    }

    #[test]
    fn refused_body_discoveries_leave_the_open_plan_unchanged() {
        struct Selected(Name);
        impl Scope for Selected {
            fn runs(&self, task: &Planned) -> bool {
                task.name != self.0
            }
        }
        let alloc = blaze_own::testing::heap().shared();
        let tools = Tools([Tool(ContentId([5; 32])); key::KINDS]);
        let file = Name::file(b"src/lib.rs");
        let phase = Phase::new(Stage::Bodies, 0);
        let root = Planned { name: reader(1), file, phase, source: ContentId([1; 32]) };
        let files = [(file, core::slice::from_ref(&root))];
        let mut engine = Engine::new_in(tools, Answer::new_in(alloc), &Edit { files: &files },
            Selected(reader(2)), Plant::None, alloc).require("plan");
        assert_eq!(engine.next_phase(), Ok(Some(phase)));
        let unknown = Name::file(b"src/missing.rs");
        assert_eq!(engine.admit_body(Planned { name: reader(2), ..root }), Ok(BodyAdmission::OutOfScope));
        assert_eq!(engine.admit_body(Planned { name: reader(3), file: unknown, ..root }),
            Err(EngineError::FiledUnplanned { file: unknown }));
        assert_eq!(engine.edited_phase_size(phase), 1);
        assert!(!engine.has_pending_stage(Stage::Bodies));
        let mut buffers = [Buffer::new_in(alloc)];
        buffers[0].push(Done {
            name: root.name, key: engine.tasks()[0].key, out: root.source,
            defines: Vec::new_in(alloc), reads: Vec::new_in(alloc), findings: 0, failed: false,
        }, Stands::ByReads);
        engine.merge(&mut buffers).require("root");
        let finished = engine.finish().require("no phantom work");
        assert_eq!(finished.answer.by_file.get(&file).require("root file").as_slice(), &[root.name]);
        assert!(!finished.answer.by_file.contains_key(&unknown));
    }

    #[test]
    fn finish_refuses_pending_open_and_saved_body_discoveries_before_writing() {
        let alloc = blaze_own::testing::heap().shared();
        let tools = Tools([Tool(ContentId([5; 32])); key::KINDS]);
        let file = Name::new(Kind::FileItems, ContentId([2; 32]));
        let phase = Phase::new(Stage::Bodies, 0);
        let root = Planned { name: reader(1), file, phase, source: ContentId([1; 32]) };
        let child = Planned { name: reader(2), ..root };
        let files = [(file, core::slice::from_ref(&root))];
        for step in 0..5 {
            let mut engine = Engine::new_in(tools, Answer::new_in(alloc), &Edit { files: &files },
                Everything, Plant::None, alloc).require("plan");
            assert_eq!(engine.next_phase(), Ok(Some(phase)));
            assert_eq!(engine.admit_body(Planned { phase: Phase::new(Stage::Heads, 0), ..child }),
                Ok(BodyAdmission::NotBody));
            assert_eq!(engine.admit_body(child), Ok(BodyAdmission::Admitted));
            let mut buffers = [Buffer::new_in(alloc)];
            if step == 4 {
                // The producing batch failed before the newly admitted one ran.
                let error = EngineError::NoResult { name: root.name };
                assert_eq!(engine.merge(&mut buffers), Err(error));
                assert_eq!(engine.admit_body(child), Err(error));
                assert_eq!(engine.finish_with_readers(|_| panic!("premature reader commit")).err(), Some(error));
                continue;
            }
            buffers[0].push(Done {
                name: root.name, key: engine.tasks()[0].key, out: root.source,
                defines: Vec::new_in(alloc), reads: Vec::new_in(alloc), findings: 0, failed: false,
            }, Stands::ByReads);
            engine.merge(&mut buffers).require("root");
            if step >= 1 {
                assert_eq!(engine.next_phase(), Ok(Some(phase)));
            }
            if step == 2 {
                engine.save_open().require("child in flight");
            }
            if step == 3 {
                assert_eq!(engine.merge(&mut buffers), Err(EngineError::NoResult { name: child.name }));
            }
            let refusal = engine.finish_with_readers(|_| panic!("premature reader commit")).err();
            assert_eq!(refusal, Some(if step == 0 {
                EngineError::StillPending { phase, name: child.name }
            } else if step == 3 {
                EngineError::NoResult { name: child.name }
            } else {
                EngineError::OutOfTurn
            }));
        }
    }

    #[test]
    fn reader_restore_refuses_each_column_and_retries_from_scratch() {
        let heap = crate::sim::alloc();
        let a = (cell(1, 0), reader(3));
        let b = (cell(2, 0), reader(4));
        for at in 0..4 {
            let fail = blaze_own::testing::FailAt::at(heap, at);
            let erased = blaze_own::Erased::new(&fail);
            let mut pairs = guarded_column(3, heap.local());
            with alloc = heap.local() { pairs.extend_from_slice(&[b, a, b]) }
            assert!(matches!(Readers::try_from_cap_pairs(&mut pairs, erased.shared()),
                Err(blaze_own::AllocFailure::Refused { .. })));
            let restored = Readers::try_from_cap_pairs(&mut pairs, erased.shared()).require("retry after refusal");
            assert_eq!(restored.len(), 2);
            assert_eq!(restored.edges(), 2);
            for (id, name) in [a, b] {
                assert_eq!(restored.get(&id), Some(core::slice::from_ref(&name)));
            }
        }
    }

    #[cfg(target_pointer_width = "64")]
    #[test]
    fn readers_csr_widens_only_past_the_last_compact_end() {
        let alloc = blaze_own::testing::heap().shared();
        let mut readers = Readers::new_in(alloc);
        let ends = &mut readers.ends;
        let last = usize::try_from(u32::MAX).require("64-bit host");
        with alloc = alloc.local() { ends.push_end(last) }
        assert!(matches!(&*ends, IndexVec::U32(_)));
        with alloc = alloc.local() { ends.push_end(last + 1) }
        assert!(matches!(&*ends, IndexVec::Usize(_)));
        assert_eq!(ends.get(0), Some(last));
        assert_eq!(ends.get(1), Some(last + 1));
    }

    #[test]
    fn readers_csr_matches_btreemap_oracle_cold_and_incremental() {
        let alloc = blaze_own::testing::heap().shared();
        let mut csr = Readers::new_in(alloc);
        let mut oracle: StdMap<CellId, StdSet<Name>> = StdMap::new();

        // Step 1: cold apply_edits fast path (empty -> populated, with a no-op removal ignored).
        let mut cold_raw = guarded_column(0, alloc.local());
        for c in 0..8u32 {
            let cid = cell(c, u8::try_from(c % 3).require("remainder below 3"));
            for r in 0..6u32 {
                if (c + r) % 2 == 0 {
                    with alloc = alloc.local() { cold_raw.push(((cid, reader(r)), true)) }
                    oracle.entry(cid).or_default().insert(reader(r));
                }
            }
        }
        with alloc = alloc.local() { cold_raw.push(((cell(99, 1), reader(0)), false)) }
        cold_raw.sort_unstable_by_key(|&(k, _)| k);
        let cold_edits = ReaderEdits::from_sorted_flat(LinearGuard::dismiss(cold_raw), alloc);
        csr.apply_edits(&cold_edits);

        let check_eq = |csr: &Readers<'_>, oracle: &StdMap<CellId, StdSet<Name>>| {
            assert!(matches!(&csr.ends, IndexVec::U32(_)));
            assert!(matches!(&csr.slots, IndexVec::U32(_)));
            assert_eq!(csr.len(), oracle.len());
            assert_eq!(csr.is_empty(), oracle.is_empty());
            for (cid, expected) in oracle.iter() {
                let got = csr.get(cid).require("cell present");
                let want: StdVec<Name> = expected.iter().copied().collect();
                assert_eq!(got, want.as_slice());
            }
            let all_got: StdVec<(CellId, StdVec<Name>)> =
                csr.iter().map(|(&c, ns)| (c, ns.to_vec())).collect();
            let all_want: StdVec<(CellId, StdVec<Name>)> =
                oracle.iter().map(|(&c, ns)| (c, ns.iter().copied().collect())).collect();
            assert_eq!(all_got, all_want);
        };
        check_eq(&csr, &oracle);

        // Step 2: incremental two-way merge adding new cells, adding/removing readers, and emptying a cell.
        let mut inc_raw = guarded_column(0, alloc.local());
        let c0 = cell(0, 0);
        for &r in oracle[&c0].iter() {
            with alloc = alloc.local() { inc_raw.push(((c0, r), false)) }
        }
        oracle.remove(&c0);

        let c2 = cell(2, 2);
        with alloc = alloc.local() { inc_raw.push(((c2, reader(0)), false)) }
        with alloc = alloc.local() { inc_raw.push(((c2, reader(10)), true)) }
        oracle.entry(c2).or_default().remove(&reader(0));
        oracle.entry(c2).or_default().insert(reader(10));

        let c_new = cell(50, 7);
        with alloc = alloc.local() { inc_raw.push(((c_new, reader(3)), true)) }
        with alloc = alloc.local() { inc_raw.push(((c_new, reader(1)), true)) }
        oracle.entry(c_new).or_default().insert(reader(3));
        oracle.entry(c_new).or_default().insert(reader(1));

        inc_raw.sort_unstable_by_key(|&(k, _)| k);
        let inc = ReaderEdits::from_sorted_flat(LinearGuard::dismiss(inc_raw), alloc);
        csr.apply_edits(&inc);
        check_eq(&csr, &oracle);

        // Step 3: range query and from_pairs equivalence.
        let owner = cell(2, 2).of;
        let first = CellId { of: owner, cell: Cell([0; 16]) };
        let last = CellId { of: owner, cell: Cell([u8::MAX; 16]) };
        let range_got: StdVec<CellId> = csr.range(first..=last).map(|(&c, _)| c).collect();
        let range_want: StdVec<CellId> = oracle.range(first..=last).map(|(&c, _)| c).collect();
        assert_eq!(range_got, range_want);

        let mut pairs = Vec::new_in(alloc);
        for (&c, rs) in oracle.iter() {
            for &r in rs.iter() {
                pairs.push((c, r));
            }
        }
        pairs.reverse();
        let rebuilt = Readers::from_pairs(pairs, alloc);
        assert_eq!(rebuilt, csr);
    }

    #[test]
    fn cold_finish_fast_path_settles_with_zero_owed_cells_and_handles_same_stage_waves() {
        let alloc = blaze_own::testing::heap().shared();
        let tools = Tools([Tool(ContentId::of("cold finish test tool", b"v1")); key::KINDS]);
        let file = Name::new(Kind::FileItems, ContentId::of("cold finish file", b"f0"));
        let producer = Name::new(Kind::Signature, ContentId::of("cold finish prod", b"p0"));
        let consumer = Name::new(Kind::BodyCheck, ContentId::of("cold finish cons", b"c0"));
        let cell_a = Cell([7u8; 16]);
        let digest_a = ContentId::of("cold finish digest", b"d0");
        let plan = [
            Planned { name: producer, phase: Phase::new(Stage::Heads, 0), source: ContentId([1; 32]), file },
            Planned { name: consumer, phase: Phase::new(Stage::Bodies, 0), source: ContentId([2; 32]), file },
        ];
        let files = [(file, &plan[..])];
        let mut engine = Engine::new_in(tools, Answer::new_in(alloc), &Edit { files: &files }, Everything, Plant::None, alloc)
            .require("cold engine init");
        assert!(!engine.has_prior_rows, "empty Answer must mark has_prior_rows = false");
        let mut buf = [Buffer::new_in(alloc)];
        assert_eq!(engine.next_phase().require("heads phase"), Some(Phase::new(Stage::Heads, 0)));
        let task_p = engine.tasks()[0];
        let mut defines = Vec::new_in(alloc);
        defines.push((cell_a, digest_a));
        buf[0].push(
            Done { name: producer, key: task_p.key, out: digest_a, defines, reads: Vec::new_in(alloc), findings: 0, failed: false },
            Stands::ByReads,
        );
        engine.merge(&mut buf).require("merge heads");

        assert_eq!(engine.next_phase().require("bodies phase"), Some(Phase::new(Stage::Bodies, 0)));
        let task_c = engine.tasks()[0];
        let mut reads = Vec::new_in(alloc);
        reads.push((CellId { of: producer, cell: cell_a }, digest_a));
        buf[0].push(
            Done { name: consumer, key: task_c.key, out: ContentId([9; 32]), defines: Vec::new_in(alloc), reads, findings: 0, failed: false },
            Stands::ByReads,
        );
        engine.merge(&mut buf).require("merge bodies");
        assert_eq!(engine.next_phase().require("done"), None);

        let finished = engine.finish().require("cold finish");
        assert!(finished.answer.owed_cells.is_empty(), "cold finish must leave 0 owed cells");
        assert_eq!(finished.report.settle.owed, 1);
        assert_eq!(finished.report.settle.settled, 1);
        assert_eq!(finished.report.settle.saw_calls, 0, "cold build with producer before consumer must do 0 saw calls");
        assert_eq!(finished.report.settle.compared, 0);

        // Follow-up incremental build over the finished answer must mark `has_prior_rows = true`
        // and settle moved cells via `CellTable::keys` without leaving stale owed cells.
        let digest_b = ContentId::of("cold finish digest", b"d1");
        let plan_v2 = [
            Planned { name: producer, phase: Phase::new(Stage::Heads, 0), source: ContentId([3; 32]), file },
            Planned { name: consumer, phase: Phase::new(Stage::Bodies, 0), source: ContentId([2; 32]), file },
        ];
        let files_v2 = [(file, &plan_v2[..])];
        let mut inc = Engine::new_in(tools, finished.answer, &Edit { files: &files_v2 }, Everything, Plant::None, alloc)
            .require("inc engine init");
        assert!(inc.has_prior_rows, "non-empty Answer must mark has_prior_rows = true");
        assert_eq!(inc.next_phase().require("inc heads"), Some(Phase::new(Stage::Heads, 0)));
        let task_p2 = inc.tasks()[0];
        let mut defines_v2 = Vec::new_in(alloc);
        defines_v2.push((cell_a, digest_b));
        buf[0].push(
            Done { name: producer, key: task_p2.key, out: digest_b, defines: defines_v2, reads: Vec::new_in(alloc), findings: 0, failed: false },
            Stands::ByReads,
        );
        inc.merge(&mut buf).require("inc merge heads");
        assert_eq!(inc.next_phase().require("inc bodies"), Some(Phase::new(Stage::Bodies, 0)));
        let task_c2 = inc.tasks()[0];
        let mut reads_v2 = Vec::new_in(alloc);
        reads_v2.push((CellId { of: producer, cell: cell_a }, digest_b));
        buf[0].push(
            Done { name: consumer, key: task_c2.key, out: ContentId([10; 32]), defines: Vec::new_in(alloc), reads: reads_v2, findings: 0, failed: false },
            Stands::ByReads,
        );
        inc.merge(&mut buf).require("inc merge bodies");
        assert_eq!(inc.next_phase().require("inc done"), None);
        let inc_finished = inc.finish().require("inc finish");
        assert!(inc_finished.answer.owed_cells.is_empty());
        assert_eq!(inc_finished.report.settle.owed, 1);
        assert_eq!(inc_finished.report.settle.settled, 1);
    }

    #[test]
    fn buffer_cell_masks_wakes_only_intersecting_bloom_readers_and_settles_cleanly() {
        let alloc = blaze_own::testing::heap().shared();
        let tools = Tools([Tool(ContentId::of("bloom wake test tool", b"v1")); key::KINDS]);
        let file = Name::new(Kind::FileItems, ContentId::of("bloom wake file", b"f0"));
        let producer = Name::new(Kind::CrateScope, ContentId::of("bloom wake prod", b"p0"));
        let hit_reader = Name::new(Kind::BodyCheck, ContentId::of("bloom wake hit", b"r1"));
        let miss_reader = Name::new(Kind::BodyCheck, ContentId::of("bloom wake miss", b"r2"));
        let key_moved_miss = Name::new(Kind::BodyCheck, ContentId::of("bloom wake key_miss", b"r3"));
        let no_bloom_reader = Name::new(Kind::BodyCheck, ContentId::of("bloom wake none", b"r4"));
        let mod_cell = Cell([0x22; 16]);
        let mod_cell_id = CellId { of: producer, cell: mod_cell };
        let d0 = ContentId::of("bloom wake digest", b"d0");
        let d1 = ContentId::of("bloom wake digest", b"d1");
        let d2 = ContentId::of("bloom wake digest", b"d2");

        let plan_v1 = [
            Planned { name: producer, phase: Phase::new(Stage::Names, 0), source: ContentId([1; 32]), file },
            Planned { name: hit_reader, phase: Phase::new(Stage::Bodies, 0), source: ContentId([2; 32]), file },
            Planned { name: miss_reader, phase: Phase::new(Stage::Bodies, 0), source: ContentId([3; 32]), file },
            Planned { name: key_moved_miss, phase: Phase::new(Stage::Bodies, 0), source: ContentId([4; 32]), file },
            Planned { name: no_bloom_reader, phase: Phase::new(Stage::Bodies, 0), source: ContentId([5; 32]), file },
        ];
        let files_v1 = [(file, &plan_v1[..])];
        let mut e1 = Engine::new_in(tools, Answer::new_in(alloc), &Edit { files: &files_v1 }, Everything, Plant::None, alloc).require("e1");
        let mut buf = [Buffer::new_in(alloc)];
        assert_eq!(e1.next_phase().require("names"), Some(Phase::new(Stage::Names, 0)));
        let tp = e1.tasks()[0];
        let mut defs = Vec::new_in(alloc);
        defs.push((mod_cell, d0));
        buf[0].push(Done { name: producer, key: tp.key, out: d0, defines: defs, reads: Vec::new_in(alloc), findings: 0, failed: false }, Stands::ByReads);
        e1.merge(&mut buf).require("merge names v1");

        assert_eq!(e1.next_phase().require("bodies"), Some(Phase::new(Stage::Bodies, 0)));
        for task in e1.tasks() {
            let mut reads = Vec::new_in(alloc);
            reads.push((mod_cell_id, d0));
            buf[0].push(Done { name: task.planned.name, key: task.key, out: d0, defines: Vec::new_in(alloc), reads, findings: 0, failed: false }, Stands::ByReads);
        }
        e1.merge(&mut buf).require("merge bodies v1");
        assert_eq!(e1.next_phase().require("done v1"), None);
        let mut fin1 = e1.finish().require("finish v1");
        // Attach reader blooms: hit_reader watches bit 1, miss_reader & key_moved_miss watch bit 2,
        // no_bloom_reader has no bloom (wakes unconditionally).
        fin1.answer.insert_reader_bloom(mod_cell_id, hit_reader, crate::overlay::ModBloom(1u128 << 1));
        fin1.answer.insert_reader_bloom(mod_cell_id, miss_reader, crate::overlay::ModBloom(1u128 << 2));
        fin1.answer.insert_reader_bloom(mod_cell_id, key_moved_miss, crate::overlay::ModBloom(1u128 << 2));

        // Request 2: producer moves `mod_cell` with mask `1 << 1` (only bit 1 changed!), AND
        // `key_moved_miss`'s own key moves (verifying `take_row` on a skipped reader never
        // underflows `StaleCount`).
        let plan_v2 = [
            Planned { name: producer, phase: Phase::new(Stage::Names, 0), source: ContentId([11; 32]), file },
            Planned { name: hit_reader, phase: Phase::new(Stage::Bodies, 0), source: ContentId([2; 32]), file },
            Planned { name: miss_reader, phase: Phase::new(Stage::Bodies, 0), source: ContentId([3; 32]), file },
            Planned { name: key_moved_miss, phase: Phase::new(Stage::Bodies, 0), source: ContentId([44; 32]), file },
            Planned { name: no_bloom_reader, phase: Phase::new(Stage::Bodies, 0), source: ContentId([5; 32]), file },
        ];
        let files_v2 = [(file, &plan_v2[..])];
        let mut e2 = Engine::new_in(tools, fin1.answer, &Edit { files: &files_v2 }, Everything, Plant::None, alloc).require("e2");
        assert_eq!(e2.next_phase().require("names v2"), Some(Phase::new(Stage::Names, 0)));
        let tp2 = e2.tasks()[0];
        let mut defs2 = Vec::new_in(alloc);
        defs2.push((mod_cell, d1));
        buf[0].push(Done { name: producer, key: tp2.key, out: d1, defines: defs2, reads: Vec::new_in(alloc), findings: 0, failed: false }, Stands::ByReads);
        buf[0].cell_masks.push((mod_cell_id, 1u128 << 1));
        e2.merge(&mut buf).require("merge names v2");

        assert_eq!(e2.next_phase().require("bodies v2"), Some(Phase::new(Stage::Bodies, 0)));
        let woken_v2 = |name| e2.tasks().iter().any(|task| task.planned.name == name);
        assert!(woken_v2(hit_reader), "intersecting bloom reader must wake");
        assert!(woken_v2(no_bloom_reader), "reader without bloom must wake");
        assert!(woken_v2(key_moved_miss), "key-moved reader must run");
        assert!(!woken_v2(miss_reader), "disjoint bloom reader must be skipped");
        for task in e2.tasks() {
            let mut reads = Vec::new_in(alloc);
            reads.push((mod_cell_id, d1));
            buf[0].push(Done { name: task.planned.name, key: task.key, out: d1, defines: Vec::new_in(alloc), reads, findings: 0, failed: false }, Stands::ByReads);
        }
        e2.merge(&mut buf).require("merge bodies v2");
        assert_eq!(e2.next_phase().require("done v2"), None);
        let fin2 = e2.finish().require("finish v2 settles masked cell cleanly");
        assert!(fin2.answer.owed_cells.is_empty(), "masked cell must settle with 0 owed cells");

        // Request 3: unmasked structural edit wakes the previously skipped `miss_reader`!
        let plan_v3 = [
            Planned { name: producer, phase: Phase::new(Stage::Names, 0), source: ContentId([22; 32]), file },
            Planned { name: hit_reader, phase: Phase::new(Stage::Bodies, 0), source: ContentId([2; 32]), file },
            Planned { name: miss_reader, phase: Phase::new(Stage::Bodies, 0), source: ContentId([3; 32]), file },
            Planned { name: key_moved_miss, phase: Phase::new(Stage::Bodies, 0), source: ContentId([44; 32]), file },
            Planned { name: no_bloom_reader, phase: Phase::new(Stage::Bodies, 0), source: ContentId([5; 32]), file },
        ];
        let files_v3 = [(file, &plan_v3[..])];
        let mut e3 = Engine::new_in(tools, fin2.answer, &Edit { files: &files_v3 }, Everything, Plant::None, alloc).require("e3");
        assert_eq!(e3.next_phase().require("names v3"), Some(Phase::new(Stage::Names, 0)));
        let tp3 = e3.tasks()[0];
        let mut defs3 = Vec::new_in(alloc);
        defs3.push((mod_cell, d2));
        buf[0].push(Done { name: producer, key: tp3.key, out: d2, defines: defs3, reads: Vec::new_in(alloc), findings: 0, failed: false }, Stands::ByReads);
        e3.merge(&mut buf).require("merge names v3");
        assert_eq!(e3.next_phase().require("bodies v3"), Some(Phase::new(Stage::Bodies, 0)));
        assert!(e3.tasks().iter().any(|task| task.planned.name == miss_reader), "unmasked structural diff must wake previously skipped reader");
    }

    #[test]
    fn retirement_resolves_shared_readers_once_at_both_scales() {
        fn check(n: u32) -> Result<(), EngineError> {
            let alloc = blaze_own::testing::heap().shared();
            let tools = Tools([Tool(ContentId([7; 32])); key::KINDS]);
            let removed = Name::new(Kind::FileItems, ContentId([1; 32]));
            let kept = Name::new(Kind::FileItems, ContentId([2; 32]));
            let names = Phase::new(Stage::Names, 0);
            let heads = Phase::new(Stage::Heads, 0);
            let bodies = Phase::new(Stage::Bodies, 0);
            let old = ContentId([3; 32]);
            let new = ContentId([4; 32]);
            let shared = reader(0);
            let already_absent = reader(1);
            let unrelated = reader(2);
            let hit = reader(3);
            let miss = reader(4);
            let output = CellId { of: shared, cell: Cell([9; 16]) };
            let later = CellId { of: shared, cell: Cell([10; 16]) };
            let mut prior = Answer::new_in(alloc);
            prior.serial = Gen(1);
            let mut add = |name: Name, file: Name, phase: Phase, defines: &[(Cell, ContentId)], reads: &[(CellId, ContentId)]| -> Result<(), EngineError> {
                for &(selector, digest) in defines {
                    prior.cells.insert(CellId { of: name, cell: selector }, (digest, Gen(1)));
                }
                prior.by_file.entry(file).or_insert_with(|| Vec::new_in(alloc)).push(name);
                prior.rows.insert(name, Row {
                    key: tools.key(name, &old), phase, file, source: old, out: old, serial: Gen(1),
                    defines: Vec::from_slice_in(defines, alloc),
                    reads: Vec::from_slice_in(reads, alloc),
                    by_cell: by_cell(name, reads, alloc)?,
                    findings: 0, inline: false, failed: false,
                });
                Ok(())
            };
            // Read order deliberately differs from canonical retirement order.
            let mut inputs = guarded_column(0, alloc.local());
            with alloc = alloc.local() { inputs.try_extend_from_iter((0..n).map(|i| (cell(i, 1), old)))?; }
            inputs.sort_unstable_by_key(|&(id, _)| core::cmp::Reverse(id));
            for &(id, digest) in inputs.iter() {
                add(id.of, removed, names, &[(id.cell, digest)], &[])?;
            }
            let first = inputs[0].0;
            // The first cell visited agrees. It must not suppress later stale edges.
            let agreeing = inputs.last_mut().require("nonempty retirement");
            agreeing.1 = ABSENT;
            let agreed = agreeing.0;
            // One surviving debt has a non-ABSENT target. Its reader must
            // reuse the retirement projection and still see the correct digest.
            let debt = CellId { of: unrelated, cell: Cell([11; 16]) };
            with alloc = alloc.local() { inputs.try_push((debt, old)).map_err(|refused| refused.why)?; }
            add(shared, kept, heads, &[(output.cell, old), (later.cell, old)], &inputs)?;
            add(already_absent, kept, heads, &[], &[(first, ABSENT)])?;
            add(unrelated, kept, names, &[(debt.cell, old)], &[(CellId { of: first.of, cell: Cell([2; 16]) }, ABSENT)])?;
            add(hit, kept, bodies, &[], &[(output, old), (later, old)])?;
            add(miss, kept, bodies, &[], &[(output, old)])?;
            for members in prior.by_file.values_mut() {
                members.sort_unstable();
            }
            // Both file membership and a prior debt seed the same retirement.
            prior.owed_tasks.insert(first.of, Planned { name: first.of, phase: names, file: removed, source: old });
            prior.owed_cells.insert(first, Gen(1));
            prior.owed_cells.insert(agreed, Gen(1));
            prior.owed_cells.insert(debt, Gen(1));
            prior.readers = Readers::from_rows(&prior.rows, alloc);
            prior.insert_reader_bloom(output, hit, crate::ModBloom(2));
            prior.insert_reader_bloom(later, hit, crate::ModBloom(1));
            prior.insert_reader_bloom(output, miss, crate::ModBloom(2));
            let files = [(removed, &[][..])];
            let mut engine: Engine<'_, Everything> = Engine::with_index_in(
                tools, prior, &Edit { files: &files }, Everything, Plant::None, alloc,
            )?;
            assert_eq!(engine.report.retired, n);
            assert_eq!(engine.retire_probes, 2);
            assert_eq!(engine.report.settle.saw_calls, u64::from(n) + 2);
            assert_eq!(engine.report.settle.compared, u64::from(n) + 2);
            assert_eq!(engine.view.stale_of(&debt), Some(0));
            assert_eq!(inputs.pop(), Some((debt, old)));
            for &(id, seen) in inputs.iter() {
                assert!(engine.view.row(id.of)?.is_none());
                assert_eq!(engine.view.digest(&id), ABSENT);
                assert_eq!(engine.view.stale_of(&id), Some(u32::from(seen != ABSENT)));
            }
            assert_eq!(engine.pending.len(), 1);
            assert_eq!(engine.pending.get(&heads).map(|set| set.len()), Some(1));
            assert_eq!(engine.next_phase()?, Some(heads));
            assert!(engine.tasks().iter().map(|task| task.planned.name).eq([shared]));
            assert_eq!(engine.scratch.opened.as_slice(), &[Cause::ReadMoved { read: first, was: old, now: ABSENT }]);

            // Both are masked on output. The later cell wakes hit, whose cause
            // must still be the first changed read in observation order.
            let mut buffers = [Buffer::new_in(alloc)];
            buffers[0].push(Done {
                name: shared, key: tools.key(shared, &old), out: new,
                defines: Vec::from_slice_in(&[(output.cell, new), (later.cell, new)], alloc),
                reads: Vec::new_in(alloc), findings: 0, failed: false,
            }, Stands::ByReads);
            buffers[0].cell_masks.push((output, 1));
            buffers[0].cell_masks.push((later, 1));
            engine.merge(&mut buffers)?;
            assert_eq!(engine.next_phase()?, Some(bodies));
            assert!(engine.tasks().iter().map(|task| task.planned.name).eq([hit]));
            assert_eq!(engine.scratch.opened.as_slice(), &[Cause::ReadMoved { read: output, was: old, now: new }]);
            assert_eq!(engine.bloom_skipped_count(&output), 2);
            buffers[0].push(Done {
                name: hit, key: tools.key(hit, &old), out: new,
                defines: Vec::new_in(alloc),
                reads: Vec::from_slice_in(&[(output, new), (later, new)], alloc),
                findings: 0, failed: false,
            }, Stands::ByReads);
            engine.merge(&mut buffers)?;
            assert_eq!(engine.next_phase()?, None);
            assert_eq!(engine.bloom_skipped_count(&output), 1);
            assert_eq!(engine.view.stale_of(&output), Some(1));
            assert_eq!(engine.view.stale_of(&later), Some(0));
            let finished = engine.finish()?;
            assert_eq!(finished.report.settle.owed, n + 3);
            assert_eq!(finished.report.settle.settled, n + 3);
            assert!(finished.answer.owed_cells.is_empty());
            assert!(finished.answer.owed_tasks.is_empty());
            Ok(())
        }

        for n in [1_000, 10_000] {
            assert_eq!(check(n), Ok(()));
        }
    }

    /// Rule-23 causal test: retiring a large interconnected prior answer (1,000 rows all reading
    /// a shared hub cell + chained dependencies) in a single scoped request must batch-detach all
    /// retired rows before waking readers — causing 0 `saw_calls` for doomed readers while still
    /// waking any surviving live reader that depended on a retired cell.
    #[test]
    fn bulk_retire_skips_doomed_reader_saw_calls_and_wakes_only_surviving_readers() {
        let alloc = blaze_own::testing::heap().shared();
        let tools = Tools([Tool(ContentId([0x33; 32])); key::KINDS]);
        let make_id = |tag: u8, n: u32| -> ContentId {
            let mut b = [0u8; 32];
            b[0] = tag;
            b[1..5].copy_from_slice(&n.to_le_bytes());
            ContentId(b)
        };
        let retired_count = 1_000u32;
        let hub_file = Name::new(Kind::FileItems, make_id(1, 0));
        let hub_name = Name::new(Kind::CrateScope, make_id(2, 0));
        let hub_cell = Cell([0xAA; 16]);
        let hub_cid = CellId { of: hub_name, cell: hub_cell };
        let survivor_file = Name::new(Kind::FileItems, make_id(1, 9_999));
        let survivor_name = Name::new(Kind::BodyCheck, make_id(3, 9_999));
        let phase_names = Phase::new(Stage::Names, 0);
        let phase_bodies = Phase::new(Stage::Bodies, 0);

        let mut prior = Answer::new_in(alloc);
        prior.serial = Gen(1);
        let mut reader_pairs = guarded_column(0, alloc.local());
        let hub_out = make_id(9, 0);
        let hub_src = make_id(8, 0);
        let mut hub_defs = Vec::new_in(alloc);
        hub_defs.push((hub_cell, hub_out));
        prior.cells.insert(hub_cid, (hub_out, Gen(1)));
        prior.rows.insert(
            hub_name,
            Row {
                key: tools.key(hub_name, &hub_src),
                phase: phase_names,
                file: hub_file,
                source: hub_src,
                out: hub_out,
                serial: Gen(1),
                defines: hub_defs,
                reads: Vec::new_in(alloc),
                by_cell: Vec::new_in(alloc),
                findings: 0,
                inline: false,
                failed: false,
            },
        );
        let mut hub_members = Vec::new_in(alloc);
        hub_members.push(hub_name);
        prior.by_file.insert(hub_file, hub_members);

        let mut edit_files = guarded_column::<(Name, &[Planned])>(100, alloc.local());
        with alloc = alloc.local() { edit_files.push((hub_file, &[])) }
        let mut prev_chain: Option<(CellId, ContentId)> = None;
        for f in 1u32..100 {
            let file = Name::new(Kind::FileItems, make_id(1, f));
            with alloc = alloc.local() { edit_files.push((file, &[])) }
            let mut members = Vec::with_capacity_in(10, alloc);
            for k in 0u32..10 {
                let idx = (f - 1) * 10 + k + 1;
                if idx >= retired_count {
                    break;
                }
                let name = Name::new(Kind::BodyCheck, make_id(3, idx));
                let src = make_id(8, idx);
                let out = make_id(9, idx);
                let mut cell_bytes = [0u8; 16];
                cell_bytes[..4].copy_from_slice(&idx.to_le_bytes());
                let own_cell = Cell(cell_bytes);
                let own_cid = CellId { of: name, cell: own_cell };
                let mut defines = Vec::with_capacity_in(1, alloc);
                defines.push((own_cell, out));
                prior.cells.insert(own_cid, (out, Gen(1)));
                let mut reads = Vec::with_capacity_in(2, alloc);
                reads.push((hub_cid, hub_out));
                with alloc = alloc.local() { reader_pairs.push((hub_cid, name)) }
                if let Some((prev_cid, prev_out)) = prev_chain {
                    reads.push((prev_cid, prev_out));
                    with alloc = alloc.local() { reader_pairs.push((prev_cid, name)) }
                }
                let bc = by_cell(name, &reads, alloc).require("by_cell");
                prev_chain = Some((own_cid, out));
                prior.rows.insert(
                    name,
                    Row {
                        key: tools.key(name, &src),
                        phase: phase_bodies,
                        file,
                        source: src,
                        out,
                        serial: Gen(1),
                        defines,
                        reads,
                        by_cell: bc,
                        findings: 0,
                        inline: false,
                        failed: false,
                    },
                );
                members.push(name);
            }
            members.sort_unstable();
            prior.by_file.insert(file, members);
        }
        // Recursive grown task owned by `hub_name` (whose `file == hub_file != hub_name`),
        // verifying `retire_batch` cascades through `take_file(hub_name)` with 0 doomed saw_calls.
        let grown_child = Name::new(Kind::BodyCheck, make_id(4, 7_777));
        let grown_src = make_id(8, 7_777);
        let grown_out = make_id(9, 7_777);
        let mut grown_reads = Vec::with_capacity_in(1, alloc);
        grown_reads.push((hub_cid, hub_out));
        let grown_bc = by_cell(grown_child, &grown_reads, alloc).require("grown by_cell");
        with alloc = alloc.local() { reader_pairs.push((hub_cid, grown_child)) }
        prior.rows.insert(
            grown_child,
            Row {
                key: tools.key(grown_child, &grown_src),
                phase: phase_bodies,
                file: hub_name,
                source: grown_src,
                out: grown_out,
                serial: Gen(1),
                defines: Vec::new_in(alloc),
                reads: grown_reads,
                by_cell: grown_bc,
                findings: 0,
                inline: false,
                failed: false,
            },
        );
        let mut grown_members = Vec::with_capacity_in(1, alloc);
        grown_members.push(grown_child);
        prior.by_file.insert(hub_name, grown_members);

        // Surviving task in a separate file that does NOT read the retired hub cell.
        let surv_src = make_id(8, 9_999);
        let surv_out = make_id(9, 9_999);
        prior.rows.insert(
            survivor_name,
            Row {
                key: tools.key(survivor_name, &surv_src),
                phase: phase_bodies,
                file: survivor_file,
                source: surv_src,
                out: surv_out,
                serial: Gen(1),
                defines: Vec::new_in(alloc),
                reads: Vec::new_in(alloc),
                by_cell: Vec::new_in(alloc),
                findings: 0,
                inline: false,
                failed: false,
            },
        );
        let mut surv_members = Vec::new_in(alloc);
        surv_members.push(survivor_name);
        prior.by_file.insert(survivor_file, surv_members);
        prior.readers = Readers::from_cap_pairs(&mut reader_pairs, alloc);
        drop(reader_pairs);

        // Retire all 100 files (991 direct + 1 recursively grown = 992 rows) at once while
        // keeping `survivor_file`.
        let mut eng = Engine::new_in(
            tools,
            prior,
            &Edit { files: &edit_files },
            Everything,
            Plant::None,
            alloc,
        )
        .require("bulk retire engine");
        assert_eq!(eng.next_phase().require("no phases needed"), None);
        let fin = eng.finish().require("bulk retire finish");
        assert_eq!(fin.report.retired, 992, "every direct + recursively grown retired row is counted");
        assert!(!fin.answer.rows.contains_key(&grown_child), "recursively grown child must be retired");
        assert_eq!(
            fin.report.settle.saw_calls, 0,
            "causal: two-phase batch retirement must make 0 saw_calls for doomed readers (not O(retired * readers))"
        );
        assert!(fin.answer.owed_cells.is_empty(), "all retired cells settle cleanly");
        assert!(fin.answer.rows.contains_key(&survivor_name), "surviving row stays intact");

        // Twin check: a surviving reader of the retired hub cell MUST still wake and run.
        let mut prior2 = Answer::new_in(alloc);
        prior2.serial = Gen(1);
        let mut defs2 = Vec::new_in(alloc);
        defs2.push((hub_cell, hub_out));
        prior2.cells.insert(hub_cid, (hub_out, Gen(1)));
        prior2.rows.insert(
            hub_name,
            Row {
                key: tools.key(hub_name, &hub_src),
                phase: phase_names,
                file: hub_file,
                source: hub_src,
                out: hub_out,
                serial: Gen(1),
                defines: defs2,
                reads: Vec::new_in(alloc),
                by_cell: Vec::new_in(alloc),
                findings: 0,
                inline: false,
                failed: false,
            },
        );
        let mut hub_m2 = Vec::new_in(alloc);
        hub_m2.push(hub_name);
        prior2.by_file.insert(hub_file, hub_m2);

        let mut surv_reads = Vec::new_in(alloc);
        surv_reads.push((hub_cid, hub_out));
        let mut surv_bc = Vec::new_in(alloc);
        surv_bc.push(0u32);
        prior2.rows.insert(
            survivor_name,
            Row {
                key: tools.key(survivor_name, &surv_src),
                phase: phase_bodies,
                file: survivor_file,
                source: surv_src,
                out: surv_out,
                serial: Gen(1),
                defines: Vec::new_in(alloc),
                reads: surv_reads,
                by_cell: surv_bc,
                findings: 0,
                inline: false,
                failed: false,
            },
        );
        let mut surv_m2 = Vec::new_in(alloc);
        surv_m2.push(survivor_name);
        prior2.by_file.insert(survivor_file, surv_m2);
        prior2.readers = Readers::from_sorted_pairs(&[(hub_cid, survivor_name)], alloc);

        let retire_hub = [(hub_file, &[][..])];
        let mut eng2 = Engine::new_in(
            tools,
            prior2,
            &Edit { files: &retire_hub },
            Everything,
            Plant::None,
            alloc,
        )
        .require("retire hub with live survivor");
        assert_eq!(eng2.next_phase().require("survivor wakes"), Some(phase_bodies));
        assert_eq!(eng2.tasks().len(), 1);
        assert_eq!(eng2.tasks().first().map(|t| t.planned.name), Some(survivor_name));
    }
}
