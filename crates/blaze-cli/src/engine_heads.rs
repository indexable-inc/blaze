//! The `Heads` stage of `blaze engine-check` (end-state.md D157): each crate's impl tables made ONCE
//! a request as its own task, and shared read-only by every body.
//!
//! THE PLAN, from text: one `ImplBucket` task a crate of the names world, named
//! [`impl_tables_name`] of its key, in `Phase { stage: Heads, wave: 0 }` (after every crate's
//! names), its source and its file the crate's names task's, so its key is known before any
//! phase runs and it enters with its crate's names ([`plan`]).
//!
//! THE TASK, on the pool: the crate's check scope (engine_bodies.rs `scope_of`, the rule the
//! Bodies stage takes too), its records opened in the task's frame, its impl rows collected
//! (`NamesSource::each_impl_row` of the crate at 0), and front2 buckets/records.rs
//! `impl_tables_task` run over the read-only view with its own recorder. Its row:
//! - defines: the tables' own cells (a bucket's, a trait's) and `WHOLE`, the three records' digest;
//! - reads: the crate's names record whole (its impl rows are its items record's), each names
//!   read of the filing as its crate's names record whole (the Names stage defines that cell),
//!   and a header text the filing lowered as every scope crate's names record whole (no task
//!   defines a head's cell yet: the header's crate is one of the scope's, whose records hold its
//!   text); at cell grain (engine_scope_reads.rs `ScopeReads::TABLES_AT_CELLS`) each names read
//!   is its cell instead and each header read the cell of the head task covering it;
//! - its record in the store: the three records as one framed payload (buckets/records.rs
//!   `framed`), which a later request puts on its shelf while the task stands ([`complete`]).
//!
//! THE SHELF: each crate's records copied once onto engine_bodies.rs `BodiesStage::shelf` on the
//! coordinator after the phase; every body run reads it through its own `TableSet::lent`.
//! Nothing on it changes after the Heads phase, so nothing shared is mutable.
//!
//! THE HEAD TASKS (lane EY): one `Signature` task an outline entry that has a head, named and
//! keyed from text as the outline lists it ([`plan_items`]), in the same phase. Its record is the
//! frozen heads of every head cell the entry covers (front2 tables/head.rs `head_task`: a fn's
//! signature, an ADT, a trait with its members, an impl's header, an impl fn), each the cell
//! [`head_cell`] of the task with the frozen head's meaning, so a head re-made to equal bytes
//! moves no reader (early cutoff by digest, blaze-engine engine.rs). Its reads: each names cell its
//! freeze consulted, and for each head the freeze read (followed through the heads those read),
//! that head's head task's cell (a same-stage read, entered after its definer; before lane BH1
//! its file's `HEADS` cell, which every sibling head added moved)
//! or, for a dependency's head, its crate's names record whole. A body's
//! read of a member's head is the head's cell ([`Owners::place`], engine_bodies.rs `widen`). A
//! head that cannot be frozen fails ALONE (A8): the task defines the heads it froze, and the
//! failed head's cell is defined by its reason's digest ([`HEAD_FAILED_DOMAIN`]), so a reader
//! moves when the reason does; the row counts one finding a failed head, and its reason is a
//! head note (engine_head_notes.rs) a body that read it quotes. A task that cannot run its heads
//! at all (its crate's records, a cap) is a failed row, named by its file. A dependency's head is
//! read as its crate's names record whole (end-state.md D157). The freeze has a constant
//! evaluator, and a head that evaluated reads what the evaluation read (engine_head_consts.rs).
//!
//! ONE FREEZE A UNIT (lane RU1): a member crate is checked as several units (its lib, its test
//! harness, a bin that `mod`s its files), each with its own crate key, and an item's key holds
//! its unit's prefix. A head task (one an entry, by text) freezes its heads once for EACH member
//! unit whose items record lists its file, under that unit's records, and defines one cell a
//! (unit, head) ([`head_cell`] holds the unit); its payload is each unit's runs then the task's
//! run facts (the constructors its ADTs give, each unit's, gated as a body's are: [`ctor_facts`]),
//! its reads the union of each unit's, and a unit that stops holding an item (a `cfg`) drops its cell. Which
//! units hold the file is read too (lane RU2): each unit whose module walk reaches the file but
//! whose items record does not list it is read by its not-held cell (engine_body_plan.rs
//! `not_held_cell`, the one home the body plan reads), so a `cfg` taken off a `mod` enters the
//! task again and the newly holding unit gets its cell (rule 21). A
//! reader finds the cell by its own key ([`Owners::place`]), so it is never handed bytes frozen
//! under another unit's keys. The profile counts it: "heads frozen: N for M items in U units
//! (K items held by 2+ units)" ([`UnitCounts`]).
//! [`plan_head_shards`] groups files in (tier, file, name) order, cutting oversized files
//! at balanced item boundaries. [`merge_head_shards`] restores that order
//! after the jobs finish. The "head jobs:" line counts files crossing a job boundary.
//!
//! WRITTEN HEADS (lane RH4): a head a macro wrote at module level (a derive's impl, a
//! `macro_rules!` call's struct, impl and fn, an attribute's output, a call nested in another's
//! output, an impl in a body's block that the output holds: serde's `const _: () = { impl .. }`)
//! is the head task's of the file entry its outermost call stands at, as a written head of that
//! entry ([`walk_crate`]: the walk up its calls and blocks, body_types/covered.rs
//! `written_path`, reads the crate's expansions directory alone). Its cell is [`head_cell`]'s
//! with where under the entry it was written ([`Written`]: the steps down, item-relative, rule
//! 71), so two derives at one struct and two calls of one macro are two cells; a file item's
//! cell is unchanged. The task's reads add, for each call under its entry, that call's
//! expansion record cell (blaze-scope names_cells.rs `NameCell::Expansion`: the record's key,
//! its text and column), and the freeze's own reads hold the written items' `Item` cells, whose
//! digests cover their text; an absent record refuses the task by name, the macro never run
//! again. A written head is held by the units that hold its entry's file, as a file item is.
//! A head whose walk fails or that no entry covers is [`HeadAt::Unlisted`]: its reader is
//! refused by name, never left to freeze it (rule 3).

use bstd::int::Int;
use crate::guarded::Scratch;
use blaze_ladder::Covariant;
use core::convert::Infallible;
use core::num::NonZeroU32;
use core::sync::atomic::{AtomicU32, AtomicUsize, Ordering};

use blaze_build::compiled_world::shards::SHARD_TARGET_ITEMS;
use blaze_build::compiled_world::{DagBuilder, PriorityMode, ScheduleMode, SchedulerError};
use blaze_drive::cells::Cell;
use blaze_drive::{Input, Key, Kind, Locate, Name};
use blaze_engine::{Buffer, CellId, Done, Phase, Planned, SVec, Stage, Task, View};
use blaze_ids::ContentId;
use blaze_ladder::front2::buckets::{ImplShelf, ImplTables, SharedPages, ShelfError, TableSet, file_impl_rows_chunk, finish_impl_tables, impl_tables_name, impl_tables_out, impl_tables_task};
use blaze_ladder::front2::by_origin;
use blaze_ladder::front2::heads::Want;
use blaze_ladder::front2::keys::{MemberKind, checker_of, member_key_of};
use blaze_ladder::front2::source::{NamesSource, Records};
use blaze_ladder::front2::tables::head::{ConstValues, SeededHeads, SeededHeadsOpts, cell_id as head_cell_id, want_bytes};
use blaze_ladder::front2::tables::recorder::{Recorder, RecorderOpts};
use blaze_ladder::front2::tables::task::cell_id;
use blaze_ladder::front2::tables::view::{Tables, TablesOpts};
use blaze_own::{Alloc, SharedAlloc, Vec};
use blaze_scope::items_record::{ImplRow, ItemsRecord, SelfHead};
use blaze_scope::resolve::At;
use blaze_surface::ItemIndex;
use blaze_world::crate_list::CrateGraph;
use bstd::cx::Cx;
use bstd::mem::Frame;
use bstd::sync::CachePadded;
use bstd::task::Class;
use std::alloc::Global;

use crate::CliError;
use crate::body_types::Kept;
use crate::engine_bodies::Handles;
use crate::engine_check::EngineCheckError;
use crate::engine_listing_record::{self as listing_record, name_part};
use crate::engine_names::NamesStage;
use crate::engine_records::EngineRecords;
use crate::engine_tasks::{CELLS, Outlined, WHOLE};
use crate::front_load::OpenByNeed;
use crate::names::expansion_texts::ExpansionTexts;
use crate::run_names::Crate;
use crate::work;

/// Why engine_heads.rs drops an error on purpose ([`bstd::error::ignored`]): one variant per reason.
#[derive(Clone, Copy)]
enum Ignore {
    /// The error is written into the words of the refusal returned or filed for its tasks (head
    /// notes and `CliError::Text` carry words).
    SaidInRefusal,
    /// One of several members' unread scopes: the first cause is said in the refusal, the rest
    /// counted in it (`unread_count`).
    CountedAfterFirst,
    /// A member's own records unread while listing another crate's files: the member's own head
    /// tasks and bodies are refused with this cause by name (the same `records_of`).
    SaidByItsOwnTasks,
}

impl bstd::error::Why for Ignore {
    fn id(self) -> &'static str {
        match self {
            Ignore::SaidInRefusal => "said-in-refusal: the scope's cause is written into the head task's refusal, a notes record of words by design (`refuse`, `pre_refused`: the task's stored refusal text); the task is refused, never run as if it had read",
            Ignore::CountedAfterFirst => "counted-after-first: the refusal says the first member's cause and counts every other member whose scope was not read",
            Ignore::SaidByItsOwnTasks => "said-by-its-own-tasks: the member's own head tasks and bodies are refused with this cause by name; here it only lists no file",        }
    }
}

/// A task's frame: its scope's records opened, its filing's scratch (blocks taken as used).
const HEADS_FRAME: usize = 1 << 30;

/// One `ImplBucket` task a crate of the names world (or the active scoped closure) (sorted by name).
pub(crate) fn plan<'h>(names: &NamesStage<'_>, scoped: Option<&crate::engine_check::ScopedUnits>, alloc: SharedAlloc<'h>) -> Result<SVec<'h, Planned>, CliError> {
    let mut planned = SVec::new_in(alloc);
    let Some(world) = names.names.as_ref() else { return Ok(planned) };
    for (name, source) in crate::names::parts(world).iter() {
        let at = world.crate_at(name.subject).ok_or(EngineCheckError::MissingEntry { task: *name, table: crate::engine_check::Table::WorldCrates, key: *name })?;
        if scoped.map_or(false, |s| !s.allows(at)) {
            continue;
        }
        // A crate with no check scope (refused by the list, or a dependency's proc macro kept for
        // its macros only) has no tables task: it could only fail, and no body asks a proc
        // macro's or a refused crate's impls (blaze-world check_scope.rs `has_check_scope`).
        // From the crate list (rule 78: one rule over either graph): no world is made to plan.
        if !blaze_world::check_scope::has_check_scope(world.list(), at) {
            continue;
        }
        let tables = impl_tables_name(world.list().key(at));
        planned.push(Planned { name: tables, phase: Phase::new(Stage::Heads, 0), source: *source, file: *name });
    }
    planned.sort_unstable_by_key(|one| one.name);
    Ok(planned)
}

/// One crate's tables as its task made them, all in `Global` (a worker's result crosses to the
/// coordinator, and the store's put reads it after the phase).
pub(crate) struct Made {
    pub(crate) name: Name,
    pub(crate) out: ContentId,
    /// Its read list as the store's record holds it: each read's record and digest, sorted.
    pub(crate) reads: std::vec::Vec<(Name, ContentId), Global>,
    /// The three records, [`framed`].
    pub(crate) payload: std::vec::Vec<u8, Global>,
    /// For `Kind::Signature` tasks, the listed `BDR4` `Part` carrying this task's content-addressed
    /// `BSD1` semantic dependency-prefix CAS key (`None` for `Kind::ImplBucket`).
    pub(crate) semantic_deps_part: Option<blaze_drive::Part>,
}

/// What a worker hands back for one task.
struct Worked<'p> {
    out: ContentId,
    defines: SVec<'p, (Cell, ContentId)>,
    reads: std::vec::Vec<CellId, SharedAlloc<'p>>,
    /// At cell grain: each header's head read where `Owners::place` put it (a head task's cell
    /// paired with its defining `Kind::FileItems` file, or a dependency's record whole), read as
    /// is ([`HeadsStage::run_phase`]).
    heads: std::vec::Vec<(CellId, Name), SharedAlloc<'p>>,
    payload: std::vec::Vec<u8, Global>,
}

/// One task's inputs, made on the coordinator.
struct Job<'r, 'p> {
    task: Task,
    krate: blaze_id::CrateItemKey,
    /// The crate's own `CrateScope` name: read whole.
    own: Name,
    /// The crate's own opened records (reader crate 0); every other crate in its check scope is
    /// opened by need through [`HeadsScopeRecords`] on workers.
    own_crate: Crate<'r>,
    /// Unopened crates of its check scope after crate 0, in reader order.
    rest: SVec<'p, crate::front_load::Unopened>,
    /// Each scope crate's `CrateScope` name, sorted: what a header read widens to.
    scope: SVec<'p, Name>,
    /// The cells a refusal of its tables is a function of ([`scope_cells`]).
    cells: SVec<'p, CellId>,
    /// Prior `bzimpl3` framed impl tables payload when rebuilding incrementally via
    /// [`ImplTables::delta`].
    prev_framed: Option<SVec<'p, u8>>,
    /// Modules whose impl rows or binding interfaces changed since `prev_framed`.
    changed_modules: Option<SVec<'p, blaze_id::ItemKey>>,
    /// Carried-forward reads from the prior `ImplBucket` row so Rule 21 reads of untouched rows
    /// skipped by [`ImplTables::delta`] are preserved.
    prev_reads: Option<SVec<'p, CellId>>,
}

/// One crate's check scope for the Heads stage: its own records opened, every non-member crate
/// verified present in the committed snapshot and deferred to [`HeadsScopeRecords`] on workers.
struct HeadsScope<'r, 'p> {
    own: Crate<'r>,
    own_input: Input,
    rest: SVec<'p, crate::front_load::Unopened>,
    lang: SVec<'p, usize>,
    scope: SVec<'p, Name>,
    cut: Option<(usize, crate::engine_bodies::CutWhy)>,
}

impl HeadsScope<'_, '_> {
    fn cut_name(&self, list: &blaze_world::crate_list::CrateList<'static>) -> Option<Name> {
        self.cut.as_ref().map(|(one, _)| blaze_drive::key::crate_scope_name(&list.key(*one)))
    }

    fn cut_cause(&self, list: &blaze_world::crate_list::CrateList<'static>) -> Option<crate::engine_bodies::CutCause<'_>> {
        self.cut.as_ref().map(|(one, why)| crate::engine_bodies::CutCause { krate: CrateGraph::name(list, *one), why })
    }
}

/// Keep both verification maps next to the exact borrowed records they certify.
struct HeadRecords<'r, 'p> {
    records: crate::front_load::CrateRecords<'r>,
    names: blaze_scope::names_record::VerifiedModules<'r, SharedAlloc<'p>>,
    exports: blaze_scope::names_record::VerifiedModules<'r, SharedAlloc<'p>>,
}

/// Phase-wide lazy scope records for `Heads`: serves any crate already opened in
/// [`crate::front_load::CrateRecordsCache`] (active members) directly without re-reading the
/// store, and opens every other scope crate at most once on demand from the shared request-wide
/// [`crate::front_load::ScopeRecords`].
struct HeadsScopeRecords<'r, 's, 'p> {
    preopened: &'s [Option<HeadRecords<'r, 'p>>],
    lazy: &'s dyn OpenByNeed,
}

impl<'r, 's, 'p> HeadsScopeRecords<'r, 's, 'p> {
    fn new(
        cache: &crate::front_load::CrateRecordsCache<'r>,
        lazy: &'s dyn OpenByNeed,
        preopened: &'s mut SVec<'p, Option<HeadRecords<'r, 'p>>>,
        at_phase: SharedAlloc<'p>,
    ) -> Self {
        // The phase's cache is append-only. Its second pass adds impl jobs
        // after the signature workers join and keeps their verification bits.
        preopened.resize_with(cache.slots().len(), || None);
        for (slot, loaded) in preopened.iter_mut().zip(cache.slots()) {
            if let Some((_, records)) = *loaded {
                slot.get_or_insert_with(|| HeadRecords {
                    names: records.names_proof.new_module_cache(at_phase),
                    exports: records.exports_proof.new_module_cache(at_phase),
                    records,
                });
            }
        }
        HeadsScopeRecords { preopened, lazy }
    }

    fn bound(&self, world_at: usize) -> Option<crate::front_load::CrateRecords<'_>> {
        let entry = self.preopened.get(world_at)?.as_ref()?;
        Some(crate::front_load::CrateRecords {
            names_proof: entry.records.names_proof.bind_cache(&entry.names),
            exports_proof: entry.records.exports_proof.bind_cache(&entry.exports),
            ..entry.records
        })
    }

    /// Route crate zero through the same proof table as dependency reads. Passing
    /// the planning copy directly would allocate a fresh bitmap in every worker.
    fn scope<'a>(&'a self, own: Crate<'a>, rest: &'a [crate::front_load::Unopened]) -> Result<crate::run_names::ByNeedScope<'a>, &'static str> {
        let records = self.bound(own.world_at).ok_or("planned head owner missing from the phase's opened records")?;
        let own = Crate { records, ..own };
        Ok(crate::run_names::ByNeedScope { own, rest, records: self })
    }
}

fn by_need_delta(after: crate::front_load::ByNeedCounts, before: crate::front_load::ByNeedCounts) -> crate::front_load::ByNeedCounts {
    crate::front_load::ByNeedCounts {
        asks: after.asks.saturating_sub(before.asks),
        opened: after.opened.saturating_sub(before.opened),
        bytes: after.bytes.saturating_sub(before.bytes),
    }
}

impl OpenByNeed for HeadsScopeRecords<'_, '_, '_> {
    fn open<'s>(&'s self, one: &crate::front_load::Unopened) -> Result<crate::front_load::CrateRecords<'s>, &'static str> {
        if let Some(records) = self.bound(one.world_at) {
            return Ok(records);
        }
        self.lazy.open(one)
    }

    fn pack_file_items<'s>(
        &'s self,
        world_at: usize,
        nfiles: usize,
        file: u32,
        expected_surface: ContentId,
        edition: crate::work::FileEdition,
        text: &'s str,
        verify_digest: bool,
        bump: blaze_own::Bump<'s>,
    ) -> Option<Result<blaze_scope::items_record::CurrentFile<'s>, blaze_scope::items_record::ItemsRecordError>> {
        self.lazy.pack_file_items(world_at, nfiles, file, expected_surface, edition, text, verify_digest, bump)
    }

    fn pack_file_items_with_cx<'s>(
        &'s self,
        cx: Option<&Cx>,
        world_at: usize,
        nfiles: usize,
        file: u32,
        expected_surface: ContentId,
        edition: crate::work::FileEdition,
        text: &'s str,
        known_digest: Option<ContentId>,
        verify_digest: bool,
        bump: blaze_own::Bump<'s>,
    ) -> Option<Result<blaze_scope::items_record::CurrentFile<'s>, blaze_scope::items_record::ItemsRecordError>> {
        self.lazy.pack_file_items_with_cx(cx, world_at, nfiles, file, expected_surface, edition, text, known_digest, verify_digest, bump)
    }

    fn expansion_cache(&self) -> Option<&crate::front_load::SharedExpansionCache> {
        self.lazy.expansion_cache()
    }
}

/// Builds crate `at`'s check scope lazily: opens crate `at` and any workspace member crates in
/// its scope through `cache` (catching planted-unreadable members and preparing their `ItemsRecord`s
/// for `subjects`), while verifying non-member dependencies are present in `snapshot` without
/// opening or validating their payloads until a worker actually queries them.
#[expect(clippy::too_many_arguments, reason = "lazy check-scope builder for Heads stage")]
fn scope_by_need_heads<'r, 'p>(
    cache: &mut crate::front_load::CrateRecordsCache<'r>,
    read: &mut EngineRecords<'r>,
    cx: &Cx,
    store: &mut dyn crate::store::Store<'r>,
    snapshot: &crate::store::StoreSnapshot,
    names: crate::engine_names::NamesInputs<'_, '_>,
    list: &blaze_world::crate_list::CrateList<'static>,
    at: usize,
    at_phase: SharedAlloc<'p>,
    frame: &Frame,
    heap: &'static blaze_own::Heap,
) -> Result<Result<(HeadsScope<'r, 'p>, bool), crate::engine_bodies::ScopeRefusal>, CliError> {
    let g = heap.alloc();
    let (own_input, own_records) = match cache.records_of(read, cx, store, names, list, at, g) {
        Ok(found) => found,
        Err(err) => return Ok(Err(err)),
    };
    let no_core = blaze_scope::names_record::NamesRecord::open(own_records.names_proof).crate_root().head().no_core;
    let erased = blaze_own::Erased::new(frame);
    let checked = match blaze_world::check_scope::check_scope_in(list, at, no_core, erased.handle()) {
        Ok(checked) => checked,
        Err(error) => return Ok(Err(crate::engine_bodies::ScopeRefusal::CheckScope { error })),
    };
    let own = Crate { records: own_records, name: CrateGraph::name(list, at), package: list.shown_from(at), world_at: at };
    let mut rest: SVec<'p, crate::front_load::Unopened> = SVec::with_capacity_in(checked.readers().len().saturating_sub(1), at_phase);
    let mut lang: SVec<'p, usize> = SVec::new_in(at_phase);
    crate::front_load::lang_places_of(&checked, list, |place| lang.push(place));
    let mut scope: SVec<'p, Name> = SVec::with_capacity_in(checked.readers().len(), at_phase);
    let mut whole = true;
    let mut cut = None;
    for one in checked.crates() {
        if one == at {
            scope.push(blaze_drive::key::crate_scope_name(&list.key(at)));
            continue;
        }
        if list.member(one) {
            match cache.records_of(read, cx, store, names, list, one, g) {
                Ok((input, _)) => {
                    rest.push(crate::front_load::Unopened { input, key: list.key(one), world_at: one, name: CrateGraph::name(list, one), package: list.shown_from(one) });
                    scope.push(input.name);
                }
                Err(crate::engine_bodies::ScopeRefusal::NoNamesRecord { failed, .. }) => {
                    whole = false;
                    cut = Some((one, crate::engine_bodies::CutWhy::NoNamesRecord { failed }));
                    break;
                }
                Err(crate::engine_bodies::ScopeRefusal::Records { error, .. }) => {
                    whole = false;
                    cut = Some((one, crate::engine_bodies::CutWhy::Unreadable(error)));
                    break;
                }
                Err(crate::engine_bodies::ScopeRefusal::CheckScope { error }) => return Ok(Err(crate::engine_bodies::ScopeRefusal::CheckScope { error })),
            }
        } else {
            match cache.unopened_of(snapshot, names, list, one, read.unreadable())? {
                Ok(unopened) => {
                    scope.push(unopened.input.name);
                    rest.push(unopened);
                }
                Err(why) => {
                    whole = false;
                    cut = Some((one, why));
                    break;
                }
            }
        }
    }
    scope.sort_unstable();
    Ok(Ok((HeadsScope { own, own_input, rest, lang, scope, cut }, whole)))
}

/// Builds lightweight crate labels (name, package, world index, and crate key) in `frame` for
/// `UnplacedIn` error formatting without opening any unopened dependency records.
fn scope_labels<'n>(own: Crate<'n>, rest: &[crate::front_load::Unopened], frame: &'n Frame) -> &'n [Crate<'n>] {
    let mut labels: Vec<Crate<'n>, &'n Frame> = Vec::with_capacity_in(rest.len() + 1, frame);
    labels.push(own);
    for one in rest.iter() {
        labels.push(Crate { records: crate::front_load::CrateRecords { key: one.key, ..own.records }, name: one.name, package: one.package, world_at: one.world_at });
    }
    labels.into_bump_slice()
}

fn scope_crates_labels<'n>(crates: crate::run_names::ScopeCrates<'_, 'n>, frame: &'n Frame) -> &'n [Crate<'n>] {
    match crates {
        crate::run_names::ScopeCrates::Opened(crates) => {
            let mut labels: Vec<Crate<'n>, &'n Frame> = Vec::with_capacity_in(crates.len(), frame);
            labels.extend_from_slice(crates);
            labels.into_bump_slice()
        }
        crate::run_names::ScopeCrates::ByNeed(scope) => scope_labels(scope.own, scope.rest, frame),
    }
}

/// Hash index of non-data [`Outlined`] entries by physical checkout path in phase memory for O(1)
/// lookup, preserving every outline slot when a single physical file (such as a shared `mod.rs`)
/// is planned under multiple slots (`mod rungs;` -> `tests/rungs.rs`, `#[path = "../tests/rungs/mod.rs"]`
/// -> `tests/rungs/mod.rs`; D191, matching [`crate::engine_body_plan::outline_at_path`]).
struct OutlinedByPath<'p> {
    /// Physical path -> `(head, tail)` indices into `outlined` / `next` (preserving `outlined` order).
    map: blaze_hash::Map<SVec<'p, u8>, (u32, u32), blaze_hash::FixedState, SharedAlloc<'p>>,
    /// Intrusive next-index chain for paths with >1 non-data outline (`u32::MAX` = end).
    next: SVec<'p, u32>,
    /// Sorted `(alias_slot, canonical_slot)` for non-first outlines sharing a physical path with
    /// an earlier outline in `outlined`. Empty when every physical path has one outline.
    aliases: SVec<'p, (Name, Name)>,
}

impl<'p> OutlinedByPath<'p> {
    fn build(outlined: &[Outlined<'_>], at_phase: SharedAlloc<'p>) -> Self {
        let mut map: blaze_hash::Map<SVec<'p, u8>, (u32, u32), blaze_hash::FixedState, SharedAlloc<'p>> =
            blaze_hash::Map::new(blaze_hash::MapOpts { hasher: blaze_hash::FixedState, alloc: at_phase, capacity: Some(outlined.len()) });
        let mut next: SVec<'p, u32> = SVec::with_capacity_in(outlined.len(), at_phase);
        next.resize(outlined.len(), u32::MAX);
        let mut aliases: SVec<'p, (Name, Name)> = SVec::new_in(at_phase);
        for (at, one) in outlined.iter().enumerate() {
            if crate::data_include::is_data(one.edition) {
                continue;
            }
            let Ok(at_u32) = u32::try_from(at) else { continue };
            match map.get_mut(one.path.as_slice()) {
                Some((head, tail)) => {
                    next[bstd::int::idx(*tail)] = at_u32;
                    *tail = at_u32;
                    if let Some(first) = outlined.get(bstd::int::idx(*head)) {
                        aliases.push((one.name, first.name));
                    }
                }
                None => {
                    map.insert(SVec::from_slice_in(one.path.as_slice(), at_phase), (at_u32, at_u32));
                }
            }
        }
        aliases.sort_unstable_by_key(|(alias, _)| *alias);
        Self { map, next, aliases }
    }

    /// Canonical outline slot for `slot`: the first non-data outline at the same physical path
    /// (matching [`plan_items`]'s deterministic dedup of `Signature` tasks across module slots).
    fn canonical_of(&self, slot: Name) -> Name {
        if self.aliases.is_empty() {
            return slot;
        }
        self.aliases.binary_search_by_key(&slot, |(alias, _)| *alias).ok().map_or(slot, |at| self.aliases[at].1)
    }

    /// Visits every non-data outline slot sharing the same physical path as `slot`.
    fn for_each_sibling(&self, outlined: &[Outlined<'_>], slot: Name, mut f: impl FnMut(Name)) {
        if self.aliases.is_empty() {
            f(slot);
            return;
        }
        let Ok(at) = outlined.binary_search_by(|one| one.name.cmp(&slot)) else {
            f(slot);
            return;
        };
        let Some(one) = outlined.get(at) else {
            f(slot);
            return;
        };
        let Some(&(head, tail)) = self.map.get(one.path.as_slice()) else {
            f(slot);
            return;
        };
        if head == tail {
            f(slot);
            return;
        }
        let mut cur = head;
        while cur != u32::MAX {
            let idx = bstd::int::idx(cur);
            if let Some(sibling) = outlined.get(idx) {
                f(sibling.name);
            }
            cur = self.next.get(idx).copied().unwrap_or(u32::MAX);
        }
    }

    /// Whether any non-data outline at `path` satisfies `pred`.
    #[cfg(test)]
    fn any_at(&self, path: &[u8], pred: impl FnMut(usize) -> bool) -> bool {
        self.map.get(path).is_some_and(|&(head, _)| self.any_in_chain(head, pred))
    }

    fn any_in_chain(&self, head: u32, mut pred: impl FnMut(usize) -> bool) -> bool {
        let mut cur = head;
        while cur != u32::MAX {
            let idx = bstd::int::idx(cur);
            if pred(idx) {
                return true;
            }
            cur = self.next.get(idx).copied().unwrap_or(u32::MAX);
        }
        false
    }

    /// The outline index at `path` that `reach` (sorted) reaches, matching
    /// [`crate::engine_body_plan::outline_at_path`]. Single-outline paths return in O(1) without
    /// inspecting `reach`. If `reach` names none of the outlines at `path`, tries `preferred`
    /// (sorted, e.g. entered `task_files` for a macro-expanded `mod`), then falls back to the
    /// first non-data outline at `path`.
    #[cfg(test)]
    fn find_for_reach(&self, outlined: &[Outlined<'_>], path: &[u8], reach: &[Name], preferred: &[Name]) -> Option<usize> {
        self.map.get(path).map(|&chain| self.find_in_chain(outlined, chain, reach, preferred))
    }

    fn find_in_chain(&self, outlined: &[Outlined<'_>], (head, tail): (u32, u32), reach: &[Name], preferred: &[Name]) -> usize {
        let first = bstd::int::idx(head);
        if head == tail {
            return first;
        }
        let mut cur = head;
        while cur != u32::MAX {
            let idx = bstd::int::idx(cur);
            if let Some(one) = outlined.get(idx) {
                if reach.binary_search(&one.name).is_ok() {
                    return idx;
                }
            }
            cur = self.next.get(idx).copied().unwrap_or(u32::MAX);
        }
        if !preferred.is_empty() {
            let mut cur = head;
            while cur != u32::MAX {
                let idx = bstd::int::idx(cur);
                if let Some(one) = outlined.get(idx) {
                    if preferred.binary_search(&one.name).is_ok() {
                        return idx;
                    }
                }
                cur = self.next.get(idx).copied().unwrap_or(u32::MAX);
            }
        }
        first
    }

    /// Like [`Self::find_in_chain`], computing `member_root`'s static `reached` set lazily via
    /// [`crate::engine_body_plan::reached`] only when `path` has multiple non-data outlines.
    fn find_for_member(
        &self,
        outlined: &[Outlined<'_>],
        chain: (u32, u32),
        member_root: Name,
        cached_reach: &mut Option<crate::guarded::Scratch<'static, Name>>,
        preferred: &[Name],
        g: Alloc<'static>,
    ) -> usize {
        let (head, tail) = chain;
        if head == tail {
            return bstd::int::idx(head);
        }
        let reach = cached_reach
            .get_or_insert_with(|| crate::engine_body_plan::reached(outlined, member_root, g).unwrap_or_else(|_| with alloc = g { crate::guarded::Scratch::new() }));
        self.find_in_chain(outlined, chain, reach.as_slice(), preferred)
    }
}

#[derive(Clone, Copy)]
struct MemberOutline {
    file: u32,
    chain: (u32, u32),
}

/// One path match per member file, shared by scope checks and subject selection.
/// The chain retains all alias slots so callers can still select with their own reach.
struct MemberOutlines<'p> {
    spans: SVec<'p, Option<(Key, core::ops::Range<usize>)>>,
    rows: SVec<'p, MemberOutline>,
}

impl<'p> MemberOutlines<'p> {
    fn new(alloc: SharedAlloc<'p>) -> Self {
        Self { spans: SVec::new_in(alloc), rows: SVec::new_in(alloc) }
    }

    fn rows_of(&mut self, member: usize, record: Key, load: impl FnOnce(&mut SVec<'p, MemberOutline>)) -> &[MemberOutline] {
        if self.spans.len() <= member {
            self.spans.resize(member + 1, None);
        }
        let slot = &mut self.spans[member];
        let span = match slot {
            Some((key, span)) if *key == record => span.clone(),
            Some(_) | None => {
                let start = self.rows.len();
                load(&mut self.rows);
                let span = start..self.rows.len();
                *slot = Some((record, span.clone()));
                span
            }
        };
        &self.rows[span]
    }

    fn for_items(
        &mut self,
        member: usize,
        record: Key,
        items: &ItemsRecord<'_>,
        shown_from: &str,
        by_path: &OutlinedByPath<'_>,
        fa: Alloc<'_>,
    ) -> &[MemberOutline] {
        self.rows_of(member, record, |rows| {
            for file in 0..u32::try_from(items.files()).unwrap_or(u32::MAX) {
                let Ok(Some(row)) = items.file_surface(file) else { continue };
                let Some(path) = row.path.in_package(shown_from, fa) else { continue };
                let Some(path) = path.strip_prefix("/0/") else { continue };
                if let Some(&chain) = by_path.map.get(path.as_bytes()) {
                    rows.push(MemberOutline { file, chain });
                }
            }
        })
    }
}

/// Path chains depend on the exact ordered outline slots. A member row additionally depends
/// on the particular immutable CrateScope record that supplied its file indices.
pub(crate) struct WorkspaceOutlines {
    graph: ContentId,
    outline_paths: ContentId,
    by_path: OutlinedByPath<'static>,
    members: MemberOutlines<'static>,
}

impl WorkspaceOutlines {
    fn path_key(outlined: &[Outlined<'_>]) -> ContentId {
        let mut h = blaze_ids::Hasher::new("blaze heads workspace outline paths v1");
        for one in outlined {
            name_part(&mut h, one.name);
            h.update(&[one.edition]).part(&one.path);
        }
        h.finish()
    }

    fn get<'a>(
        slot: &'a mut Option<Self>,
        graph: ContentId,
        outline_paths: ContentId,
        outlined: &[Outlined<'_>],
        heap: &'static blaze_own::Heap,
    ) -> &'a mut Self {
        if slot.as_ref().map_or(false, |w| w.graph != graph || w.outline_paths != outline_paths) {
            *slot = None;
        }
        slot.get_or_insert_with(|| {
            let alloc = heap.shared();
            Self {
                graph,
                outline_paths,
                by_path: OutlinedByPath::build(outlined, alloc),
                members: MemberOutlines::new(alloc),
            }
        })
    }
}

/// Phase-local cache of `(SignatureFile, entries_of)` per outlined file index (`0..outlined.len()`),
/// so multi-unit crates (lib + test + bin) hash each file's `FileItemsView` at most once per phase
/// and large batches fan out across all workers (rule 25 deterministic output).
struct SubjectEntries<'p> {
    cached: SVec<'p, Option<(crate::signature::SignatureFile, ContentId)>>,
}

impl<'p> SubjectEntries<'p> {
    fn new(at_phase: SharedAlloc<'p>) -> SubjectEntries<'p> {
        SubjectEntries { cached: SVec::new_in(at_phase) }
    }

    #[expect(clippy::too_many_arguments, reason = "phase-wide subject entry cache and worker pool fanout")]
    fn populate(
        &mut self,
        cx: &Cx,
        outlined: &[Outlined<'_>],
        pending: &[([u8; 8], u32, usize)],
        subjects: &mut SVec<'p, Subject>,
        max_workers: NonZeroU32,
        at_phase: SharedAlloc<'p>,
        frame: &Frame,
    ) -> Result<(), CliError> {
        if pending.is_empty() {
            return Ok(());
        }
        if self.cached.len() < outlined.len() {
            self.cached.resize(outlined.len(), None);
        }
        let mut missing: Vec<usize, &Frame> = Vec::new_in(frame);
        for &(_, _, idx) in pending.iter() {
            if self.cached.get(idx).copied().flatten().is_none() {
                missing.push(idx);
            }
        }
        if !missing.is_empty() {
            missing.sort_unstable();
            missing.dedup();
            let workers = usize::try_from(cx.workers().min(max_workers.get())).unwrap_or(1).max(1);
            if workers > 1 && missing.len() >= 32 {
                let missing_slice = missing.as_slice();
                let len = missing_slice.len();
                let chunks = workers.min(len / 16 + usize::from(len % 16 != 0)).max(1);
                let chunk_len = len / chunks + usize::from(len % chunks != 0);
                let scope = cx.scope();
                scope.narrow_workers(max_workers, Class::Foreground);
                let mut running = Vec::with_capacity_in(chunks, frame);
                for chunk in missing_slice.chunks(chunk_len) {
                    running.push(scope.may_overlap("engine heads: subject entries", bstd::mem::TASK_FRAME, move |_cx: &Cx| {
                        let mut out: SVec<'p, (usize, crate::signature::SignatureFile, ContentId)> = SVec::with_capacity_in(chunk.len(), at_phase);
                        for &idx in chunk.iter() {
                            if let Some(one) = outlined.get(idx) {
                                out.push((idx, crate::signature::SignatureFile::new(&one.path), crate::engine_listing_record::entries_of(one)));
                            }
                        }
                        Ok::<_, Infallible>(out)
                    }));
                }
                let mut stopped = None;
                for handle in running.into_iter() {
                    match handle.join(cx) {
                        Ok(part) => {
                            for (idx, sig, entries) in part.into_iter() {
                                if let Some(slot) = self.cached.get_mut(idx) {
                                    *slot = Some((sig, entries));
                                }
                            }
                        }
                        Err(error) => {
                            stopped.get_or_insert(error);
                        }
                    }
                }
                scope.join(cx).map_err(CliError::Pool)?;
                if let Some(error) = stopped {
                    return Err(CliError::Pool(error));
                }
            } else {
                for &idx in missing.iter() {
                    if let (Some(one), Some(slot)) = (outlined.get(idx), self.cached.get_mut(idx)) {
                        *slot = Some((crate::signature::SignatureFile::new(&one.path), crate::engine_listing_record::entries_of(one)));
                    }
                }
            }
        }
        subjects.reserve(pending.len());
        for &(prefix, file, idx) in pending.iter() {
            if let (Some(one), Some(Some((signature_file, entries)))) = (outlined.get(idx), self.cached.get(idx).copied()) {
                subjects.push(Subject { prefix, file, slot: one.name, signature_file: SubjectFile::Resolved(signature_file), entries });
            }
        }
        Ok(())
    }
}

/// The cells a refusal over crate `at`'s check scope is a function of (plan row A8): the
/// graph's (the crate list, the check scope and the packs are its record's), the crate's own
/// names cell, and with its `scope` each scope crate's names cell and the crate it was cut at
/// ([`HeadsScope::cut`]), each `WHOLE`. A crate whose names task failed or did
/// not run defines no cell: read ABSENT, so its task that comes, or its fix, moves the row.
/// Unsorted: `failed_with` sorts and dedups.
fn scope_cells<'p>(graph: Name, list: &blaze_world::crate_list::CrateList<'static>, at: usize, scope: Option<&HeadsScope<'_, '_>>, at_phase: SharedAlloc<'p>) -> SVec<'p, CellId> {
    let mut cells: SVec<'p, CellId> = SVec::with_capacity_in(2 + scope.map_or(1, |scope| scope.scope.len() + 1), at_phase);
    cells.push(CellId { of: graph, cell: WHOLE });
    cells.push(CellId { of: blaze_drive::key::crate_scope_name(&list.key(at)), cell: WHOLE });
    if let Some(scope) = scope {
        cells.extend(scope.scope.iter().map(|one| CellId { of: *one, cell: WHOLE }));
        cells.extend(scope.cut_name(list).map(|one| CellId { of: one, cell: WHOLE }));
    }
    cells
}

fn shelf_error_reason(err: ShelfError) -> &'static str {
    match err {
        ShelfError::Twice(_) => "its tables were put on the request's shelf twice (front2 buckets/records.rs `ImplShelf::upsert_framed`)",
        ShelfError::Malformed { .. } => "its framed impl tables were malformed (front2 buckets/records.rs `ImplShelf::upsert_framed`)",
        ShelfError::Unaligned { .. } => "its framed impl tables were unaligned (front2 buckets/records.rs `ImplShelf::upsert_framed`)",
    }
}

/// Prior-request inputs for an incremental O(delta) `ImplBucket` rebuild (`ImplTables::delta`).
struct PrevImplDelta {
    krate: blaze_id::CrateItemKey,
    prev_framed: std::vec::Vec<u8, Global>,
    changed_modules: std::vec::Vec<blaze_id::ItemKey, Global>,
    prev_reads: std::vec::Vec<CellId, Global>,
}

fn take_prev_impl_delta<'p>(
    deltas: &mut std::vec::Vec<PrevImplDelta, Global>,
    krate: blaze_id::CrateItemKey,
    shelf: &ImplShelf,
    at_phase: SharedAlloc<'p>,
) -> (Option<SVec<'p, u8>>, Option<SVec<'p, blaze_id::ItemKey>>, Option<SVec<'p, CellId>>) {
    let Some(pos) = deltas.iter().position(|d| d.krate == krate) else {
        return (None, None, None);
    };
    let entry = deltas.swap_remove(pos);
    let prev_bytes = if !entry.prev_framed.is_empty() {
        Some(SVec::from_slice_in(&entry.prev_framed, at_phase))
    } else {
        shelf.framed_bytes(krate).map(|bytes| SVec::from_slice_in(bytes, at_phase))
    };
    let Some(prev_framed) = prev_bytes else {
        return (None, None, None);
    };
    let changed_modules = SVec::from_slice_in(&entry.changed_modules, at_phase);
    let prev_reads = SVec::from_slice_in(&entry.prev_reads, at_phase);
    (Some(prev_framed), Some(changed_modules), Some(prev_reads))
}

/// The stage: each task's result and refusal.
pub(crate) struct HeadsStage {
    /// Each task entered and made, sorted by name after its phase.
    made: std::vec::Vec<Made, Global>,
    /// Each task refused, and each head a task could not freeze: which and why (rule 19).
    pub(crate) refused: std::vec::Vec<crate::engine_head_notes::Refused, Global>,
    /// Crates whose standing tables were read back from the store this request.
    pub(crate) read_back: u32,
    /// Under which units a head task freezes (the command's: [`HeadUnits::Each`]).
    pub(crate) freeze: HeadUnits,
    /// What the head tasks entered this request froze, by unit.
    pub(crate) units: UnitCounts,
    /// How the `ImplBucket` tasks' reads are kept (engine_scope_reads.rs
    /// `ScopeReads::TABLES_AT_CELLS`), the command's choice, as the bodies'.
    scope_reads: crate::engine_scope_reads::ScopeReadsAs,
    /// Which source strategy `HeadsOnce` uses (rule 78: `Sources::Job` in production).
    pub(crate) head_sources: crate::engine_heads_once::Sources,
    /// Counts folded from `HeadsOnce` when `Stage::Heads` finishes and its table/arena are dropped.
    pub(crate) once_counts: crate::engine_heads_once::OnceCounts,
    /// How a crate's head tasks are cut into pool jobs and its listing shared (the command's:
    /// [`HeadJobs::RULE`]; a test's plant otherwise).
    pub(crate) jobs: HeadJobs,
    /// The request's crate listings ([`Listings`]), each crate's once: made at the first phase
    /// that asks (a Heads phase, or a Bodies phase through [`HeadsStage::listings`]) and kept to
    /// the request's end, for every Heads job and every Bodies stretch.
    listings: Option<Listings>,
    /// Human-readable labels (`entry_name`) for entered `Signature` tasks, sorted by `Name` after
    /// each phase, so `profile.txt` can name `Heads` tasks instead of raw `Name` hex subjects.
    task_labels: std::vec::Vec<(Name, &'static str), Global>,
    /// Per-reader `(CellId, Name, ModBloom)` masks collected from entered `Signature` tasks
    /// (wired into `Answer::insert_reader_bloom` by `engine_check.rs`).
    reader_blooms: std::vec::Vec<(CellId, Name, blaze_engine::ModBloom)>,
    /// Optional incremental delta-rebuild inputs for `ImplBucket` tasks (`ImplTables::delta`).
    prev_impl_deltas: std::vec::Vec<PrevImplDelta, Global>,
    /// Command/stage-scoped expansion cache wired into `HeadsScopeRecords` -> `StoreLoad` so
    /// compressed and uncompressed macro expansions decode at most once across `Heads` and
    /// `Bodies` (zero cross-command state, rule 51).
    expansion_cache: Option<blaze_own::Arc<crate::front_load::SharedExpansionCache, SharedAlloc<'static>>>,
    /// Pending `BSD1` semantic dependency-prefix CAS puts for entered `Signature` tasks, flushed
    /// in [`HeadsStage::put_listings`] and pinned by the Signature group's answer pages.
    semantic_deps_pending: std::vec::Vec<(Key, std::vec::Vec<u8>)>,
}

impl HeadsStage {
    pub(crate) fn new(scope_reads: crate::engine_scope_reads::ScopeReadsAs) -> HeadsStage {
        HeadsStage {
            made: std::vec::Vec::new_in(Global),
            refused: std::vec::Vec::new_in(Global),
            read_back: 0,
            freeze: HeadUnits::Each,
            units: UnitCounts::default(),
            scope_reads,
            head_sources: crate::engine_heads_once::Sources::Job,
            once_counts: crate::engine_heads_once::OnceCounts::default(),
            jobs: HeadJobs::RULE,
            listings: None,
            task_labels: std::vec::Vec::new_in(Global),
            reader_blooms: std::vec::Vec::new(),
            prev_impl_deltas: std::vec::Vec::new_in(Global),
            expansion_cache: None,
            semantic_deps_pending: std::vec::Vec::new(),
        }
    }

    /// Attaches a command-scoped [`crate::front_load::SharedExpansionCache`] shared with `Bodies`
    /// (zero cross-command state, rule 51).
    pub(crate) fn set_expansion_cache(&mut self, cache: blaze_own::Arc<crate::front_load::SharedExpansionCache, SharedAlloc<'static>>) {
        self.expansion_cache = Some(cache);
    }

    /// Deduplicated, bitwise-OR-unioned `(CellId, reader, ModBloom)` triples collected from
    /// entered `Signature` tasks (hook for `engine_check.rs` -> `Answer::insert_reader_bloom`).
    pub(crate) fn reader_blooms(&mut self) -> &[(CellId, Name, blaze_engine::ModBloom)] {
        crate::engine_scope_reads::union_reader_blooms(&mut self.reader_blooms);
        self.reader_blooms.as_slice()
    }

    /// Registers prior-request inputs so an entering `ImplBucket` task for `krate` rebuilds in
    /// O(delta) via [`ImplTables::delta`] instead of refiling every untouched impl row.
    #[cfg(test)]
    fn set_prev_impl_delta(
        &mut self,
        krate: blaze_id::CrateItemKey,
        prev_framed: std::vec::Vec<u8, Global>,
        changed_modules: std::vec::Vec<blaze_id::ItemKey, Global>,
        prev_reads: std::vec::Vec<CellId, Global>,
    ) {
        if let Some(existing) = self.prev_impl_deltas.iter_mut().find(|d| d.krate == krate) {
            existing.prev_framed = prev_framed;
            existing.changed_modules = changed_modules;
            existing.prev_reads = prev_reads;
        } else {
            self.prev_impl_deltas.push(PrevImplDelta { krate, prev_framed, changed_modules, prev_reads });
        }
    }

    /// Writes a human-readable label for a `Kind::Signature` task (`entry_name`, e.g. `foo::Bar`),
    /// returning `true` when known (mirrors `BodiesStage::task_label` for `engine_check.rs`).
    pub(crate) fn task_label(&self, name: Name, into: &mut dyn core::fmt::Write) -> bool {
        self.task_labels
            .binary_search_by_key(&name, |(n, _)| *n)
            .ok()
            .and_then(|at| self.task_labels.get(at))
            .map_or(false, |(_, label)| into.write_str(label).is_ok())
    }

    /// Release scratch after the last upstream wave. The live listings and semantic
    /// dependencies are request outputs, still needed by Bodies and the answer writer.
    pub(crate) fn release_construction(&mut self) {
        drop(core::mem::take(&mut self.prev_impl_deltas));
        self.expansion_cache = None;
    }

    #[cfg(test)]
    pub(crate) fn construction_live(&self) -> bool {
        self.expansion_cache.is_some() || self.prev_impl_deltas.capacity() != 0
    }

    /// The request's crate listings over its heap (`heap`: the request's, the one the Heads
    /// phases are handed, `Handles::env.heap`), made on first ask: what the Bodies stage's
    /// stretches place their head reads by (engine_bodies.rs `run_stretch`, engine_seeds.rs
    /// `StretchHeads`), the same table the head tasks listed their crates into. `snapshot`: the
    /// committed records its listings are read from by key (`None`: each made, counted
    /// `unstored`); `tool`: the tool their keys hold (`Handles::tool`). Taken at the table's
    /// making only: a table a Heads phase made keeps that phase's.
    pub(crate) fn listings(&mut self, heap: &'static blaze_own::Heap, snapshot: Option<&crate::store::SharedSnapshot>, tool: blaze_drive::Tool) -> &Listings {
        let plant = self.jobs.listings;
        self.listings.get_or_insert_with(|| Listings::new(heap, plant, snapshot.cloned(), tool))
    }

    /// Publish the request's listing records and distinct semantic dependency sets once,
    /// after the final Bodies stretch has finished extending the shared listing table.
    pub(crate) fn put_listings(&mut self, cx: &Cx, store: &mut dyn crate::store::Store<'_>, ledger: &mut crate::engine_store::Ledger, stage: Stage) -> Result<u32, CliError> {
        let mut count = match &self.listings {
            Some(listings) => listings.put_made(cx, store, ledger, stage)?,
            None => 0,
        };
        if !self.semantic_deps_pending.is_empty() {
            let mut pending = core::mem::take(&mut self.semantic_deps_pending);
            pending.sort_unstable_by_key(|(key, _)| *key);
            pending.dedup();
            if pending.windows(2).any(|pair| pair[0].0 == pair[1].0) {
                return Err(CliError::Text { what: "two head semantic dependency sets have unequal bytes under one key" });
            }
            for (key, bytes) in pending {
                let put = store.put_record(
                    cx,
                    key,
                    blaze_keyed::kind::ReservedTag::Drive.tag(),
                    &[bytes.as_slice()],
                    bytes.as_slice(),
                )?;
                ledger.put_sidecar(stage, key, bytes.as_slice(), put);
                count = count.saturating_add(1);
            }
        }
        Ok(count)
    }

    /// The keys of the listing records this request read or put, sorted: what the answer's root
    /// names beside the member listing rows (engine_answer.rs `save_edit`'s `row_keys`), or the
    /// next command makes each again.
    pub(crate) fn listing_keys(&self, g: Alloc<'static>) -> Scratch<'static, Key> {
        match &self.listings {
            Some(listings) => listings.keys(g),
            None => with alloc = g { Scratch::new() },
        }
    }

    /// The head tasks' counts with the listings' as they stand now (the Bodies stretches ask the
    /// table after the Heads phases ran, so read at the profile, not at a phase's end).
    pub(crate) fn unit_counts(&self) -> UnitCounts {
        let mut counts = self.units;
        if let Some(listings) = &self.listings {
            counts.listings = listings.counts();
        }
        counts
    }

    /// Task `name`'s record, when it was entered and made this request.
    pub(crate) fn result(&self, name: Name) -> Option<&Made> {
        self.made.binary_search_by_key(&name, |one| one.name).ok().map(|at| &self.made[at])
    }

    /// Releases `name`'s handed payload bytes and record read list once the request world
    /// owns the payload: keeps the `Made` header so `engine_head_notes` still knows
    /// the task ran.
    pub(crate) fn release_payload(&mut self, name: Name) -> usize {
        let Ok(at) = self.made.binary_search_by_key(&name, |one| one.name) else {
            return 0;
        };
        let Some(one) = self.made.get_mut(at) else {
            return 0;
        };
        let freed = one.payload.len();
        one.payload.clear();
        one.payload.shrink_to_fit();
        one.reads.clear();
        one.reads.shrink_to_fit();
        freed
    }

    /// Drops stale `refused` and `made` entries for tasks re-entered in a later Heads wave so a
    /// task that recovers once a missing producer defines its cell never keeps an earlier wave's
    /// refusal in [`Self::refused`] (or a duplicate row in [`Self::made`]).
    fn clear_reentered_rows<'p>(&mut self, tasks: &[Task], at_phase: SharedAlloc<'p>) {
        if self.refused.is_empty() && self.made.is_empty() {
            return;
        }
        let mut reentered: SVec<'p, Name> = SVec::with_capacity_in(tasks.len(), at_phase);
        reentered.extend(tasks.iter().map(|t| t.planned.name));
        reentered.sort_unstable();
        self.refused.retain(|one| reentered.binary_search(&one.name).is_err());
        self.made.retain(|one| reentered.binary_search(&one.name).is_err());
    }

    /// The Heads phase: every task entered once, its result in `buffer`, its tables on `shelf`.
    #[expect(clippy::too_many_arguments, reason = "a phase's edge: each argument one handle of it")]
    pub(crate) fn run_phase<'a, 'p, 'r, 'l>(
        &mut self,
        cx: &Cx,
        store: &mut dyn crate::store::Store<'r>,
        read: &mut EngineRecords<'r>,
        handles: &Handles<'_, '_, '_, '_>,
        kept: &mut Kept,
        shelf: &mut ImplShelf,
        tasks: &[Task],
        view: View<'_, 'a>,
        buffer: &mut Buffer<'a>,
        times: &mut crate::engine_times::Times,
        alloc: SharedAlloc<'a>,
        at_phase: SharedAlloc<'p>,
        frame: &Frame,
        heads_snaps: &'l crate::front_load::HeadsSnaps,
        heads_lazy: &mut Option<crate::front_load::ScopeRecords<'l>>,
        once: &crate::engine_heads_once::HeadsOnce,
        outline_mode: crate::engine_body_plan::OutlineReachMode,
    ) -> Result<(), CliError> {
        let cx = cx.span("engine: the heads phase");
        let snapshot_owner = store.snapshot()?.ok_or_else(|| CliError::Text { what: "the Heads stage needs a committed store snapshot for expansion text (engine_heads.rs)" })?;
        let snapshot = snapshot_owner.as_ref();
        // Reuse the append-only snapshot pin list across all Heads waves so non-member scope
        // records (`core`, `alloc`, `std`, deps) open and validate at most once per request.
        let lazy_snap = heads_snaps.latest_or_push(handles.env.heap.alloc(), || blaze_own::Share::share(&snapshot_owner));
        let _ = self.listings(handles.env.heap, Some(&snapshot_owner), handles.tool);
        // Clear any stale refusals or prior `Made` records for tasks re-entered in a later Heads
        // wave so a task that recovers after a missing producer defines its cell never retains
        // its earlier wave's refusal in `HeadsStage::refused` (or a duplicate entry in `made`).
        self.clear_reentered_rows(tasks, at_phase);
        // The per-item head tasks first ([`HeadsStage::run_items`]), then the crates' tables.
        // Closed-dep impl tables (`!member` with no member in scope) depend only on earlier Names
        // records and overlap directly with `HeadsSetup` and `HeadsSplit` on the same worker pool.
        let mut items: SVec<'p, Task> = SVec::new_in(at_phase);
        let mut table_tasks: SVec<'p, Task> = SVec::new_in(at_phase);
        for &task in tasks.iter() {
            if task.planned.name.kind == Kind::Signature {
                items.push(task);
            } else {
                table_tasks.push(task);
            }
        }
        let tasks = &table_tasks[..];
        let heap = handles.env.heap;
        let g = heap.alloc();
        let at_cells = self.scope_reads.tables_at_cells();
        let listings_plant = self.jobs.listings;
        let mut prev_deltas = core::mem::replace(&mut self.prev_impl_deltas, std::vec::Vec::new_in(Global));
        let mut scope_cache: Option<crate::front_load::CrateRecordsCache<'r>> = None;
        let mut preopened = SVec::new_in(at_phase);
        let mut closed_jobs: SVec<'p, (usize, Job<'r, 'p>)> = SVec::new_in(at_phase);
        let mut pre_refused: SVec<'p, (usize, &'static str, SVec<'p, CellId>)> = SVec::new_in(at_phase);
        if !items.is_empty() && !tasks.is_empty() {
            if let (Some(graph), Some(names)) = (handles.graph, handles.names) {
                if let Some(list) = kept.list(&cx, store, &graph, frame)? {
                    if kept.lazy_trees(handles.env, graph.out, list).is_ok() {
                        let cache = scope_cache.get_or_insert_with(|| crate::front_load::CrateRecordsCache::new(CrateGraph::len(&list), g));
                        let mut by_name: SVec<'p, (Name, usize)> = SVec::with_capacity_in(CrateGraph::len(&list), at_phase);
                        by_name.extend((0..CrateGraph::len(&list)).map(|at| (impl_tables_name(list.key(at)), at)));
                        by_name.sort_unstable();
                        for (idx, task) in tasks.iter().enumerate() {
                            let Ok(found) = by_name.binary_search_by_key(&task.planned.name, |(name, _)| *name) else {
                                continue;
                            };
                            let Some(&(_, at)) = by_name.get(found) else {
                                continue;
                            };
                            if list.member(at) {
                                continue;
                            }
                            match scope_by_need_heads(cache, read, &cx, store, snapshot, names, &list, at, at_phase, frame, heap)? {
                                Ok((scope, true)) => {
                                    if scope.rest.iter().any(|one| list.member(one.world_at)) {
                                        continue;
                                    }
                                    let cells = scope_cells(graph.name, &list, at, Some(&scope), at_phase);
                                    let own = names.input_of(blaze_drive::key::crate_scope_name(&list.key(at))).map(|input| input.name);
                                    if let Some(own) = own {
                                        let (prev_framed, changed_modules, prev_reads) = take_prev_impl_delta(&mut prev_deltas, list.key(at), shelf, at_phase);
                                        closed_jobs.push((
                                            idx,
                                            Job { task: *task, krate: list.key(at), own, own_crate: scope.own, rest: scope.rest, scope: scope.scope, cells, prev_framed, changed_modules, prev_reads },
                                        ));
                                    } else {
                                        pre_refused.push((idx, "its crate has no names record this command (its `Names` task failed)", cells));
                                    }
                                }
                                Ok((scope, false)) => {
                                    let why = match scope.cut_cause(&list) {
                                        Some(cause) => crate::engine_head_notes::leak(g, format_args!("its crate's {cause}")),
                                        None => "its crate's check scope was cut and `scope_of` kept no cut (engine_bodies.rs `scope_of`)",
                                    };
                                    let cells = scope_cells(graph.name, &list, at, Some(&scope), at_phase);
                                    pre_refused.push((idx, why, cells));
                                }
                                Err(cause) => {
                                    let cells = scope_cells(graph.name, &list, at, None, at_phase);
                                    let why = crate::engine_head_notes::leak(g, format_args!("its crate's check scope was not read: {cause}"));
                                    bstd::error::ignored(cause, Ignore::SaidInRefusal);
                                    pre_refused.push((idx, why, cells));
                                }
                            }
                        }
                    }
                }
            }
        }
        let outline_paths = WorkspaceOutlines::path_key(handles.outlined);
        let mut subject_entries = SubjectEntries::new(at_phase);
        let mut phase_subjects: SVec<'p, Subject> = SVec::new_in(at_phase);
        let mut loaded_prefixes: SVec<'p, [u8; 8]> = SVec::new_in(at_phase);
        let done_before_items = buffer.done.len();
        let closed_worked = self.run_items(&cx, store, read, handles, kept, shelf, &items, view, buffer, times, alloc, at_phase, frame, snapshot, &snapshot_owner, &mut scope_cache, &mut preopened, &closed_jobs, at_cells, lazy_snap, heads_lazy, once, outline_paths, &mut subject_entries, &mut phase_subjects, &mut loaded_prefixes, outline_mode)?;
        let done_after_items = buffer.done.len();
        if tasks.is_empty() {
            if !prev_deltas.is_empty() {
                self.prev_impl_deltas.extend(prev_deltas);
            }
            return Ok(());
        }
        // Stopped while the head tasks ran (engine_status.rs): the crates' tables are not begun,
        // each refused and owed (no read), and the driver stops before the merge.
        if handles.board.stopping().is_some() {
            handles.board.refused(Stage::Heads, tasks.len().widen_to::<u64>());
            buffer.done.extend(tasks.iter().map(|task| crate::engine_tasks::failed(task, alloc)));
            return Ok(());
        }
        let listings: &Listings = self.listings.get_or_insert_with(|| Listings::new(heap, listings_plant, Some(snapshot_owner.clone()), handles.tool));
        let refused = &mut self.refused;
        // A refusal with the cells it is a function of, each read as the view holds it today
        // (ABSENT where no task defines it: a crate whose names task failed or did not run), so
        // its row stands until one moves (plan row A8). None: owed, entered again each request,
        // said at each such call.
        let mut refuse = |task: &Task, why: &'static str, cells: &[CellId], buffer: &mut Buffer<'a>| {
            let mut reads: SVec<'a, (CellId, ContentId)> = SVec::with_capacity_in(cells.len(), alloc);
            reads.extend(cells.iter().map(|id| (*id, view.cell(id))));
            buffer.done.push(crate::engine_tasks::failed_with(task, reads, alloc));
            refused.push(crate::engine_head_notes::Refused::whole(task.planned.name, "its crate's impl tables", why));
        };
        // 1. Each task's scope, on this thread.
        let (Some(graph), Some(names)) = (handles.graph, handles.names) else {
            // No `UnitGraph` task planned, or no names stage: no cell of this command says so,
            // so owed until the plan's inputs are cells (plan row D2).
            for task in tasks.iter() {
                refuse(task, "this command has no unit graph or no crate's names, so no crate's impl tables", &[], buffer);
            }
            return Ok(());
        };
        // The crate list, each crate's check scope and the packs are the graph record's.
        let graph_cell = CellId { of: graph.name, cell: WHOLE };
        let Some(list) = kept.list(&cx, store, &graph, frame)? else {
            for task in tasks.iter() {
                refuse(task, "the crates' inputs could not be made (names.rs `world`; the `UnitGraph` record's finding says why)", &[graph_cell], buffer);
            }
            return Ok(());
        };
        let (packs, corrected) = match kept.lazy_trees(handles.env, graph.out, list) {
            Ok(trees) => trees,
            Err(why) => {
                // The heap refused room for the tree table (body_types.rs `lazy_trees`): owed.
                for task in tasks.iter() {
                    refuse(task, why, &[], buffer);
                }
                return Ok(());
            }
        };
        let cache = scope_cache.get_or_insert_with(|| crate::front_load::CrateRecordsCache::new(CrateGraph::len(&list), g));
        // Each crate of the list by its tables' name.
        let mut by_name: SVec<'p, (Name, usize)> = SVec::with_capacity_in(CrateGraph::len(&list), at_phase);
        by_name.extend((0..CrateGraph::len(&list)).map(|at| (impl_tables_name(list.key(at)), at)));
        by_name.sort_unstable();
        let mut jobs: SVec<'p, Job<'r, 'p>> = SVec::with_capacity_in(tasks.len(), at_phase);
        let mut job_indices: SVec<'p, usize> = SVec::with_capacity_in(tasks.len(), at_phase);
        let mut closed_cursor = 0usize;
        let mut pre_refused_cursor = 0usize;
        for (idx, task) in tasks.iter().enumerate() {
            if closed_jobs.get(closed_cursor).map_or(false, |(at, _)| *at == idx) {
                closed_cursor += 1;
                continue;
            }
            if let Some(&(_, why, ref cells)) = pre_refused.get(pre_refused_cursor).filter(|(at, _, _)| *at == idx) {
                pre_refused_cursor += 1;
                refuse(task, why, cells, buffer);
                continue;
            }
            let Ok(found) = by_name.binary_search_by_key(&task.planned.name, |(name, _)| *name) else {
                // The list is the graph's: a new graph record moves it.
                refuse(task, "an `ImplBucket` task of a crate the crate list does not hold", &[graph_cell], buffer);
                continue;
            };
            let Some(&(_, at)) = by_name.get(found) else {
                refuse(task, "an `ImplBucket` task of a crate the crate list does not hold", &[graph_cell], buffer);
                continue;
            };
            match scope_by_need_heads(cache, read, &cx, store, snapshot, names, &list, at, at_phase, frame, heap)? {
                Ok((scope, true)) => {
                    let cells = scope_cells(graph.name, &list, at, Some(&scope), at_phase);
                    let own = names.input_of(blaze_drive::key::crate_scope_name(&list.key(at))).map(|input| input.name);
                    let Some(own) = own else {
                        refuse(task, "its crate has no names record this command (its `Names` task failed)", &cells, buffer);
                        continue;
                    };
                    let (prev_framed, changed_modules, prev_reads) = take_prev_impl_delta(&mut prev_deltas, list.key(at), shelf, at_phase);
                    jobs.push(Job { task: *task, krate: list.key(at), own, own_crate: scope.own, rest: scope.rest, scope: scope.scope, cells, prev_framed, changed_modules, prev_reads });
                    job_indices.push(idx);
                }
                // The crate's names cell and each scope crate's that had records, and the first
                // that had none read ABSENT (`HeadsScope::cut`): its task that comes, or its fix,
                // moves the row (engine_bodies.rs `scope_of`).
                // The cut's cause printed, typed, the crate named (rule 19).
                Ok((scope, false)) => {
                    let why = match scope.cut_cause(&list) {
                        Some(cause) => crate::engine_head_notes::leak(heap.alloc(), format_args!("its crate's {cause}")),
                        None => "its crate's check scope was cut and `scope_of` kept no cut (engine_bodies.rs `scope_of`)",
                    };
                    refuse(task, why, &scope_cells(graph.name, &list, at, Some(&scope), at_phase), buffer);
                }
                // `scope_by_need_heads` reads the crate's own names record (ABSENT when its task failed)
                // and the check scope the graph makes: both cells. Its cause printed, typed.
                Err(cause) => {
                    let why = crate::engine_head_notes::leak(heap.alloc(), format_args!("its crate's check scope was not read: {cause}"));
                    bstd::error::ignored(cause, Ignore::SaidInRefusal);
                    refuse(task, why, &scope_cells(graph.name, &list, at, None, at_phase), buffer);
                }
            }
        }
        if !prev_deltas.is_empty() {
            self.prev_impl_deltas.extend(prev_deltas);
        }
        // Source text belongs to its outline under either names-read strategy; only member crates
        // appearing in the active jobs' scopes can ever be queried by `Owners::place`. Reuse any
        // member subjects and path index already built in `run_items` for this phase.
        let subjects: &Subjects = if !jobs.is_empty() {
            let workspace = WorkspaceOutlines::get(&mut kept.head_outlines, graph.out, outline_paths, handles.outlined, heap);
            member_subjects(cache, read, &cx, store, names, &list, handles.outlined, &jobs, workspace, &mut subject_entries, &mut phase_subjects, &mut loaded_prefixes, handles.workers, at_phase, frame, heap)?;
            &phase_subjects[..]
        } else {
            &[]
        };
        for (input, records) in cache.slots().iter().copied().flatten() {
            listings.record_scope_key(records.key, input.at).map_err(|what| CliError::Text { what })?;
        }
        let exp_cache = self.expansion_cache.get_or_insert_with(|| {
            blaze_own::Arc::new_in(crate::front_load::SharedExpansionCache::new(heap), heap.shared())
        });
        let lazy = heads_lazy.get_or_insert_with(|| {
            crate::front_load::ScopeRecords::new(lazy_snap, CrateGraph::len(&list), heap)
                .with_expansion_cache(blaze_own::Share::share(exp_cache))
        });
        let lazy_before = lazy.counts();
        let scope_records = HeadsScopeRecords::new(cache, lazy, &mut preopened, at_phase);
        let scope_records = &scope_records;
        // 2. The tables, largest-first (LPT) on the workers; restored to task order below.
        let procs = names.stage().names.as_ref().and_then(|names| names.procs());
        let root = handles.root;
        let fs = &handles.env.fs;
        let outlined = handles.outlined;
        let clock = handles.clock;
        let max_workers = handles.workers;
        let mut worked: SVec<'p, (Result<Result<Worked<'p>, &'static str>, work::Panicked>, u64)> = SVec::with_capacity_in(jobs.len(), at_phase);
        if !jobs.is_empty() {
            let job_dispatch = ready_order(jobs.iter().map(|job| {
                (impl_job_weight(job, g).widen_to::<u64>(), handles.is_reachable(job.task.planned.name))
            }), g)?;
            let scope = cx.scope();
            scope.narrow_workers(handles.workers, Class::Foreground);
            let mut running = Vec::with_capacity_in(jobs.len(), g);
            for at in job_dispatch.into_iter() {
                let Some(job) = jobs.get(at) else { continue };
                let checkout = crate::source_tree::CheckoutBinding::capture();
                running.push((
                    at,
                    scope.may_overlap("engine impl tables", HEADS_FRAME, move |cx: &Cx| {
                        let _checkout = checkout.enter();
                        let began = clock.now();
                        let made = work::unwinding(|| tables_of(cx, root, fs, outlined, packs, corrected, procs, job, scope_records, subjects, at_cells, heap, listings, snapshot, max_workers, Some(once), at_phase));
                        Ok::<_, Infallible>((made, clock.now().since(began).map_or(0, crate::engine_times::ns), crate::engine_times::ns(began.since_start())))
                    }),
                ));
            }
            let mut worked_paired: SVec<'p, (usize, (Result<Result<Worked<'p>, &'static str>, work::Panicked>, u64))> = SVec::with_capacity_in(jobs.len(), at_phase);
            let mut stopped = None;
            for (at, handle) in running.into_iter() {
                match handle.join(&cx) {
                    Ok((made, ns, start)) => {
                        times.job(crate::engine_times::Step::HeadsTables, start, start.saturating_add(ns));
                        worked_paired.push((at, (made, ns)));
                    }
                    Err(error) => {
                        stopped.get_or_insert(error);
                    }
                }
            }
            scope.join(&cx).map_err(CliError::Pool)?;
            read.add_by_need(by_need_delta(lazy.counts(), lazy_before));
            if let Some(error) = stopped {
                return Err(CliError::Pool(error));
            }
            // Rule 25: restore exact original `jobs` order before merging rows and shelf tables.
            worked_paired.sort_unstable_by_key(|(at, _)| *at);
            worked.extend(worked_paired.into_iter().map(|(_, res)| res));
        }
        // 3. Each result as the engine's row, its tables on the shelf, in task order.
        // Build a lazy Name -> first Done index map so `one.heads` lookups are O(1) instead of
        // scanning all of `buffer.done` per head read.
        let mut done_index: Option<blaze_hash::HashMap<Name, usize, SharedAlloc<'p>>> = None;
        let mut closed_iter = closed_jobs.iter().zip(closed_worked.into_iter()).peekable();
        let mut rem_iter = job_indices.iter().copied().zip(jobs.iter().zip(worked.into_iter())).peekable();
        loop {
            let next_closed = closed_iter.peek().map(|((idx, _), _)| *idx);
            let next_rem = rem_iter.peek().map(|(idx, _)| *idx);
            let (job, (made, ns), already_shelved) = match (next_closed, next_rem) {
                (Some(c), Some(r)) if c <= r => {
                    let Some(((_, job), result)) = closed_iter.next() else { break };
                    (job, (result.made, result.ns), result.shelved)
                }
                (Some(_), None) => {
                    let Some(((_, job), result)) = closed_iter.next() else { break };
                    (job, (result.made, result.ns), result.shelved)
                }
                (_, Some(_)) => {
                    let Some((_, (job, result))) = rem_iter.next() else { break };
                    (job, result, false)
                }
                (None, None) => break,
            };
            let task = &job.task;
            let name = task.planned.name;
            times.push(name, ns);
            let one = match made {
                Ok(Ok(one)) => one,
                // A pack missing from the shelf or sources store is a machine failure: owed.
                Ok(Err(why)) if packs.refused().is_some() => {
                    refuse(task, why, &[], buffer);
                    continue;
                }
                // `tables_of` over the scope's records: a refusal of them is a function of the
                // graph's cell (the packs) and each scope crate's names cell.
                Ok(Err(why)) => {
                    refuse(task, why, &job.cells, buffer);
                    continue;
                }
                // A panic is not a function of reads: owed, entered again each request (rule 20).
                Err(work::Panicked) => {
                    refuse(task, "its impl tables' task panicked; that crate's tables alone failed", &[], buffer);
                    continue;
                }
            };
            if !already_shelved {
                if let Err(err) = shelf.upsert_framed(job.krate, &one.payload) {
                    // The request's shelf, filled this request: surface the exact ShelfError class.
                    refuse(task, shelf_error_reason(err), &[], buffer);
                    continue;
                }
            }
            let mut defines: SVec<'a, (Cell, ContentId)> = SVec::with_capacity_in(one.defines.len() + 1, alloc);
            defines.push((WHOLE, one.out));
            defines.extend(one.defines.iter().copied());
            defines.sort_unstable_by_key(|(cell, _)| *cell);
            defines.dedup_by_key(|(cell, _)| *cell);
            let mut reads: SVec<'a, (CellId, ContentId)> = SVec::with_capacity_in(one.reads.len() + 1, alloc);
            let own = match at_cells {
                true => names_read(view, CellId { of: job.own, cell: Cell(blaze_scope::names_cells::NameCell::ImplRows { krate: job.krate.prefix() }.key()) }),
                false => CellId { of: job.own, cell: WHOLE },
            };
            reads.push((own, view.cell(&own)));
            for id in one.reads.iter() {
                if id.of.kind == Kind::Signature {
                    for crate_scope in job.scope.iter() {
                        let whole = CellId { of: *crate_scope, cell: WHOLE };
                        reads.push((whole, view.cell(&whole)));
                    }
                } else {
                    // A names cell kept by `tables_of` (at cell grain) as its crate defines it.
                    let id = names_read(view, *id);
                    reads.push((id, view.cell(&id)));
                }
            }
            // Each header's head placed at its head task's cell (at cell grain, `tables_of`): a
            // head task of this phase, entered before these tables (`run_items`), is read at the
            // digest its row holds now, so the merge sends this task to no second wave for a
            // head it saw (as a head's read of a sibling head, `job_cells`).
            if !one.heads.is_empty() {
                let index = done_index.get_or_insert_with(|| {
                    let mut m = blaze_hash::HashMap::with_capacity_in(buffer.done.len(), at_phase);
                    for (i, d) in buffer.done.iter().enumerate() {
                        m.entry(d.name).or_insert(i);
                    }
                    m
                });
                for &(id, defining_file) in one.heads.iter() {
                    let made = index
                        .get(&id.of)
                        .and_then(|&i| buffer.done.get(i))
                        .and_then(|done| done.defines.binary_search_by_key(&id.cell, |(cell, _)| *cell).ok().and_then(|at| done.defines.get(at)).map(|(_, d)| *d));
                    if let Some(digest) = made {
                        reads.push((id, digest));
                    } else if view.row(id.of).is_some() {
                        reads.push((id, view.cell(&id)));
                    } else if view.row(defining_file).is_some() {
                        // Signature task was lazily skipped under `CheckDemand::ReachableFromEntry`:
                        // widen to the defining `Kind::FileItems` `WHOLE` cell (not `CrateScope::WHOLE`,
                        // whose `SURFACE` cell ignores type/bound/const edits) so any edit to a
                        // type alias, bound, or const in that file invalidates `ImplBucket` soundly
                        // with zero undefined reads (Rule 21).
                        let file_whole = CellId { of: defining_file, cell: WHOLE };
                        reads.push((file_whole, view.cell(&file_whole)));
                    } else {
                        for crate_scope in job.scope.iter() {
                            let whole = CellId { of: *crate_scope, cell: WHOLE };
                            reads.push((whole, view.cell(&whole)));
                        }
                    }
                }
            }
            reads.sort_unstable_by_key(|(id, _)| *id);
            reads.dedup_by_key(|(id, _)| *id);
            let unique_names = crate::adjacent_runs(&reads, |a, b| a.0.of == b.0.of).count();
            let mut record_reads: std::vec::Vec<(Name, ContentId), Global> = std::vec::Vec::with_capacity_in(unique_names, Global);
            for group in crate::adjacent_runs(&reads, |a, b| a.0.of == b.0.of) {
                if let Some((id, digest)) = group.first() {
                    record_reads.push((id.of, *digest));
                }
            }
            if let Some(index) = done_index.as_mut() {
                index.entry(name).or_insert(buffer.done.len());
            }
            buffer.done.push(Done { name, key: task.key, out: one.out, defines, reads, findings: 0, failed: false });
            self.made.push(Made { name, out: one.out, reads: record_reads, payload: one.payload, semantic_deps_part: None });
        }
        self.made.sort_unstable_by_key(|one| one.name);
        // Any `Signature` task whose `OnceConsts` evaluated through `TableSet::paged` recorded
        // `Kind::ImplBucket` reads; patch those reads with digests defined by same-phase
        // `ImplBucket` tasks (including member crates built after `run_items`) so the engine merge
        // never triggers a spurious wave-1 re-entry.
        if done_after_items > done_before_items && buffer.done.len() > done_after_items {
            let mut impl_dones: Option<blaze_hash::HashMap<Name, usize, SharedAlloc<'p>>> = None;
            let (sig_slice, impl_slice) = buffer.done.split_at_mut(done_after_items);
            for done in sig_slice[done_before_items..].iter_mut() {
                if done.failed || !done.reads.iter().any(|(id, _)| id.of.kind == Kind::ImplBucket) {
                    continue;
                }
                let index = impl_dones.get_or_insert_with(|| {
                    let mut m = blaze_hash::HashMap::with_capacity_in(impl_slice.len(), at_phase);
                    for (i, d) in impl_slice.iter().enumerate() {
                        if !d.failed && d.name.kind == Kind::ImplBucket {
                            m.entry(d.name).or_insert(i);
                        }
                    }
                    m
                });
                let mut changed = false;
                for (id, digest) in done.reads.iter_mut() {
                    if id.of.kind != Kind::ImplBucket {
                        continue;
                    }
                    if let Some(&idx) = index.get(&id.of) {
                        if let Some(impl_done) = impl_slice.get(idx) {
                            if let Ok(pos) = impl_done.defines.binary_search_by_key(&id.cell, |(c, _)| *c) {
                                if let Some(&(_, new_digest)) = impl_done.defines.get(pos) {
                                    if *digest != new_digest {
                                        *digest = new_digest;
                                        changed = true;
                                    }
                                }
                            }
                        }
                    }
                }
                if changed {
                    if let Ok(made_at) = self.made.binary_search_by_key(&done.name, |m| m.name) {
                        if let Some(made_row) = self.made.get_mut(made_at) {
                            made_row.reads.clear();
                            for group in crate::adjacent_runs(&done.reads, |a, b| a.0.of == b.0.of) {
                                if let Some((id, digest)) = group.first() {
                                    made_row.reads.push((id.of, *digest));
                                }
                            }
                        }
                    }
                }
            }
        }
        Ok(())
    }
}

/// Before a Bodies phase: the tables of each crate whose Heads task stands from the stored
/// answer (not entered this request), read back from its record in the store by the key the
/// answer keeps (`record`), so every body reads one shelf holding every crate. A crate whose
/// task failed, or that has no row, is left off: a body asking it fails naming the crate
/// (buckets/records.rs `NoTables`), never answered from less (rule 3).
pub(crate) fn complete(cx: &Cx, store: &mut dyn crate::store::Store<'_>, names: &NamesStage<'_>, scoped: Option<&crate::engine_check::ScopedUnits>, shelf: &mut ImplShelf, record: &dyn Fn(Name) -> Result<Option<Key>, CliError>, view: View<'_, '_>, frame: &Frame) -> Result<u32, CliError> {
    let Some(world) = names.names.as_ref() else { return Ok(0) };
    let mut read_back = 0u32;
    let list = world.list();
    for r in 0..blaze_world::crate_list::CrateGraph::len(list) {
        if scoped.map_or(false, |s| !s.allows(r)) {
            continue;
        }
        if !blaze_world::check_scope::has_check_scope(list, r) {
            continue;
        }
        let key = list.key(r);
        if shelf.holds(key) {
            continue;
        }
        let name = impl_tables_name(key);
        let Some(row) = view.row(name) else { continue };
        if row.failed {
            continue;
        }
        let Some(at) = record(name)? else {
            return Err(CliError::Text { what: "a standing `ImplBucket` row has no record key (pages.rs `records`; engine_heads.rs `complete`)" });
        };
        let read = work::payload(cx, store, &Input { name, at, out: row.out }, frame)?;
        shelf.put_framed(key, read.payload()).map_err(|err| CliError::Text { what: shelf_error_reason(err) })?;
        read_back += 1;
    }
    Ok(read_back)
}

/// Minimum weighted impl rows and row count before [`tables_of`] splits filing across workers
/// via dynamic work stealing (`file_impl_rows_chunk` + `finish_impl_tables`). Slow `from_text`
/// candidates (`header_unread`, `trait_unread`, or `SelfHead::Other`) carry [`IMPL_SLOW_WEIGHT`]
/// and are placed in tiny [`IMPL_SLOW_CHUNK`] chunks at the front of the queue so dense macro or
/// unparsed headers fan out across all idle cores without creating a static straggler tail.
const IMPL_TABLE_SPLIT_MIN_WEIGHT: usize = 64;
const IMPL_TABLE_SPLIT_MIN_ROWS: usize = 16;
const IMPL_SLOW_WEIGHT: usize = 8;
const IMPL_SLOW_CHUNK: usize = 8;
const IMPL_FAST_CHUNK: usize = 32;

/// Predicted impl-row cost for LPT dispatch of `ImplBucket` jobs (O(1) verified header read).
fn impl_job_weight(job: &Job<'_, '_>, g: Alloc<'static>) -> usize {
    ItemsRecord::from_verified(job.own_crate.records.items_proof, g).impls()
}

/// Whether an impl row is likely to take the slow `from_text` header-lowering path.
fn is_slow_impl_row(row: &ImplRow<'_>) -> bool {
    row.header_unread || row.trait_unread || matches!(row.head, SelfHead::Other)
}

type StolenImplChunks = (
    Vec<blaze_ladder::front2::buckets::ImplChunk<SharedAlloc<'static>>, SharedAlloc<'static>>,
    std::vec::Vec<CellId, SharedAlloc<'static>>,
    std::vec::Vec<(CellId, Name), SharedAlloc<'static>>,
);

/// Shared work-stealing loop executed by both the parent worker (reusing its already-opened
/// scope) and each helper worker (opening its scope once, lazily after stealing a first chunk).
#[expect(clippy::too_many_arguments, reason = "shared worker loop for parent and helper impl table chunks")]
fn steal_impl_chunks<'n>(
    first_slot: usize,
    opened: &crate::run_names::Opened<'n>,
    crates: crate::run_names::ScopeCrates<'n, 'n>,
    ordered_rows: &[ImplRow<'n>],
    chunk_ranges: &[(usize, usize)],
    cursor: &CachePadded<AtomicUsize>,
    subjects: &'n Subjects,
    at_cells: bool,
    listings: &'n Listings,
    frame: &'n Frame,
    g: Alloc<'static>,
    shared: SharedAlloc<'static>,
) -> Result<StolenImplChunks, TableReadRefused> {
    let rec = opened.records;
    let bump = frame.alloc(blaze_own::Erased::new(frame)).bump();
    let fa = bump.alloc();
    let recorder = Recorder::new(RecorderOpts { alloc: fa });
    let view = Tables::new(TablesOpts { records: rec, impls: None, lang_crates: &[], reads: &recorder });
    let mut local_chunks: Vec<blaze_ladder::front2::buckets::ImplChunk<SharedAlloc<'static>>, SharedAlloc<'static>> = Vec::new_in(shared);
    let mut slot = first_slot;
    while let Some(&(start, end)) = chunk_ranges.get(slot) {
        if let Some(slice) = ordered_rows.get(start..end) {
            let chunk = file_impl_rows_chunk(view, 0, slice, shared).map_err(|error| {
                TableReadRefused(crate::engine_head_notes::leak(g, format_args!(
                    "its impl tables were not written (`file_impl_rows_chunk`, rows {start}..{end}): {error}"
                )))
            })?;
            if let Some(why) = source_refusal(opened, g) {
                return Err(TableReadRefused(why));
            }
            local_chunks.push(chunk);
        }
        slot = cursor.fetch_add(1, Ordering::Relaxed);
    }
    let recorded = recorder.finish().map_err(|_| TableReadRefused("its impl tables read more names cells than the recorder holds (front2 tables/recorder.rs)"))?;
    let (local_reads, local_heads) = place_table_reads(rec, crates, subjects, at_cells, listings, &recorded, frame, g, shared)?;
    if let Some(why) = source_refusal(opened, g) {
        return Err(TableReadRefused(why));
    }
    Ok((local_chunks, local_reads, local_heads))
}

/// Typed refusal returned by [`place_table_reads`].
struct TableReadRefused(&'static str);

/// Result of one closed-dep `ImplBucket` job overlapped with `HeadsSetup` and shelved before
/// `HeadsSplit` so `OnceConsts` evaluates through `TableSet::paged` without unfiled scans.
struct ClosedWorked<'p> {
    made: Result<Result<Worked<'p>, &'static str>, work::Panicked>,
    ns: u64,
    shelved: bool,
}

/// Converts the table reads recorded during impl filing into engine `CellId` reads and head reads.
#[expect(clippy::too_many_arguments, reason = "shared read-placement helper for single and parallel impl table chunks")]
fn place_table_reads<'n, A: core::alloc::Allocator>(
    records: &'n Records<'n>,
    crates: crate::run_names::ScopeCrates<'n, 'n>,
    subjects: &'n Subjects,
    at_cells: bool,
    listings: &'n Listings,
    done_reads: &[blaze_ladder::front2::tables::recorder::TableRead],
    frame: &'n Frame,
    g: Alloc<'static>,
    out_alloc: A,
) -> Result<(std::vec::Vec<CellId, A>, std::vec::Vec<(CellId, Name), A>), TableReadRefused>
where
    A: Copy,
{
    let bump = frame.alloc(blaze_own::Erased::new(frame)).bump();
    let fa = bump.alloc();
    let unused = Recorder::new(RecorderOpts { alloc: fa });
    let view = Tables::new(TablesOpts { records, impls: None, lang_crates: &[], reads: &unused });
    let mut reads: std::vec::Vec<CellId, A> = std::vec::Vec::with_capacity_in(done_reads.len(), out_alloc);
    let mut heads: std::vec::Vec<(CellId, Name), A> = std::vec::Vec::new_in(out_alloc);
    let mut owners = at_cells.then(|| Owners::new(subjects, crates, listings, g));
    for read in done_reads.iter() {
        if read.is_source() {
            let cell = crate::engine_head_consts::source_read(records, subjects, *read).map_err(|unplaced| {
                let labels = scope_crates_labels(crates, frame);
                let shown = crate::engine_head_consts::UnplacedIn { unplaced: &unplaced, crates: labels };
                TableReadRefused(crate::engine_head_notes::leak(g, format_args!("placing the source of an impl header: {shown}")))
            })?;
            reads.extend(cell);
            continue;
        }
        match cell_id(view, *read) {
            // A names read: at cell grain keep the exact `NameCell` (per-symbol `Binding`,
            // structural `Module`, `Root`, etc. — the coordinator retains it where its crate
            // defines a cell table via `names_read`). `ImplBucket` attaches no `ModBloom` edges,
            // so coarsening onto `ModNames`/`ModExports`/`CrateMeta` would wake every downstream
            // crate's impl tables on any unrelated `pub use` / `pub mod` / private-item edit.
            Ok(Some(id)) if id.of.kind == Kind::CrateScope => reads.push(if at_cells {
                id
            } else {
                CellId { of: id.of, cell: WHOLE }
            }),
            // A header's head read: at cell grain placed as a body's is; a head of no crate the
            // records hold (or `Whole`) is left for the coordinator, which widens it.
            Ok(Some(id)) if id.of.kind == Kind::Signature => match owners.as_mut().and_then(|owners| owners.place(records, &id, g)) {
                Some(HeadAt::Cell { cell, file }) => heads.push((cell, file)),
                // A body's own item or a head no task holds: its crate's record whole (a header
                // reading the latter is refused at its body, `HeadAt::Unlisted`).
                Some(HeadAt::Dependency(scope) | HeadAt::OfTheBody(scope) | HeadAt::Unlisted { scope, .. }) => heads.push((CellId { of: scope, cell: WHOLE }, scope)),
                None => reads.push(id),
            },
            Ok(Some(id)) => reads.push(id),
            Ok(None) => {}
            Err(_) => return Err(TableReadRefused("a read of its filing names a crate its scope does not hold (front2 tables/task.rs `cell_id`)")),
        }
    }
    Ok((reads, heads))
}

/// One crate's tables on a worker: its scope's records opened in the task's frame, its rows filed.
/// Large or header-heavy crates split filing across workers via dynamic LPT work stealing on
/// `cx.scope()`, with the parent worker reusing its already-opened scope and each helper opening
/// its scope at most once (lazily after stealing a chunk). The member subjects place source reads.
/// At cell grain, each header's head read is placed too.
#[expect(clippy::too_many_arguments, reason = "a worker's edge: each argument one handle of it")]
fn tables_of<'p>(
    cx: &Cx,
    root: &bstd::fs::Dir<bstd::fs::ReadWrite>,
    fs: &bstd::fs::Fs,
    outlined: &[Outlined<'_>],
    packs: &'static crate::body_types::SyncLazyTrees<'static>,
    corrected: &'static [(u32, &'static str, &'static str)],
    procs: Option<&'static crate::proc_runner::ProcRunner<'static>>,
    job: &Job<'_, '_>,
    scope_records: &HeadsScopeRecords<'_, '_, '_>,
    subjects: &Subjects,
    at_cells: bool,
    heap: &'static blaze_own::Heap,
    listings: &Listings,
    snapshot: &crate::store::StoreSnapshot,
    max_workers: NonZeroU32,
    once: Option<&crate::engine_heads_once::HeadsOnce>,
    at_phase: SharedAlloc<'p>,
) -> Result<Worked<'p>, &'static str> {
    let frame = cx.frame();
    let g = heap.alloc();
    let scope_crates = crate::run_names::ScopeCrates::ByNeed(scope_records.scope(job.own_crate, &job.rest)?);
    let opened = open_scope_by_need(cx, root, fs, outlined, scope_crates, packs, corrected, procs, crate::run_names::Envs { owner: None, rest: None }, frame, g, snapshot).map_err(OpenScopeRefused::message)?;
    let records = opened.records;
    if let Some((framed_bytes, out, cached_defines, cached_reads)) = once.and_then(|o| o.member_impl(job.krate)) {
        let (reads, heads) = place_table_reads(records, scope_crates, subjects, at_cells, listings, cached_reads, frame, g, at_phase).map_err(|e| e.0)?;
        if let Some(why) = source_refusal(&opened, g) {
            return Err(why);
        }
        if let Some(why) = packs.refused() {
            return Err(why);
        }
        let mut defines: SVec<'p, (Cell, ContentId)> = SVec::with_capacity_in(cached_defines.len(), at_phase);
        defines.extend_from_slice(cached_defines);
        let mut payload = std::vec::Vec::with_capacity_in(framed_bytes.len(), Global);
        payload.extend_from_slice(framed_bytes);
        return Ok(Worked { out, defines, reads, heads, payload });
    }
    let mut rows: Vec<ImplRow<'_>, &Frame> = Vec::new_in(frame);
    if !NamesSource::each_impl_row(records, 0, &mut |row| rows.push(row)) {
        if let Some(why) = source_refusal(&opened, g) {
            return Err(why);
        }
        if let Some(why) = packs.refused() {
            return Err(why);
        }
        return Err("its crate's records hold no impl rows (front2 source.rs `each_impl_row`)");
    }
    // Incremental O(delta) rebuild when prior `bzimpl3` bytes and `changed_modules` are known:
    // refiles only dirty modules / changed row digests and reuses untouched buckets verbatim
    // without re-encoding or re-hashing (Rule 60).
    if let (Some(prev_framed), Some(changed_modules)) = (job.prev_framed.as_deref(), job.changed_modules.as_deref()) {
        let bump = frame.alloc(blaze_own::Erased::new(frame)).bump();
        let recorder = Recorder::new(RecorderOpts { alloc: bump.alloc() });
        let view = Tables::new(TablesOpts { records, impls: None, lang_crates: &[], reads: &recorder });
        let (written, row_idx) = ImplTables::delta(view, 0, &rows, prev_framed, changed_modules, g)
            .map_err(|error| crate::engine_head_notes::leak(g, format_args!("its impl tables were not written (`delta_impl_tables`): {error}")))?;
        if let Some(why) = source_refusal(&opened, g) {
            return Err(why);
        }
        if let Some(why) = packs.refused() {
            return Err(why);
        }
        let recorded = recorder
            .finish()
            .map_err(|_| "its impl tables read more names cells than the recorder holds (front2 tables/recorder.rs)")?;
        let (mut reads, heads) = place_table_reads(records, scope_crates, subjects, at_cells, listings, &recorded, frame, g, at_phase).map_err(|e| e.0)?;
        if let Some(prev_reads) = job.prev_reads.as_deref() {
            reads.extend_from_slice(prev_reads);
            reads.sort_unstable();
            reads.dedup();
        }
        if let Some(why) = source_refusal(&opened, g) {
            return Err(why);
        }
        if let Some(why) = packs.refused() {
            return Err(why);
        }
        let out = impl_tables_out(&written.records);
        let mut defines: SVec<'p, (Cell, ContentId)> = SVec::with_capacity_in(written.defines.len(), at_phase);
        defines.extend(written.defines.iter().map(|(cell, digest)| (Cell(*cell), *digest)));
        let payload = ImplTables::framed_with_rows(&written.records, &row_idx, Global);
        return Ok(Worked { out, defines, reads, heads, payload });
    }
    let workers = usize::try_from(cx.workers().min(max_workers.get())).unwrap_or(1);
    let total_weight: usize = rows.iter().map(|row| if is_slow_impl_row(row) { IMPL_SLOW_WEIGHT } else { 1 }).sum();
    let (out, defines, reads, heads, tables) = if workers > 1 && rows.len() >= IMPL_TABLE_SPLIT_MIN_ROWS && total_weight >= IMPL_TABLE_SPLIT_MIN_WEIGHT {
        let crate_key = NamesSource::crate_key(records, 0).ok_or("its crate has no key in its own records (front2 source.rs `crate_key`)")?;
        if impl_tables_name(crate_key) != job.task.planned.name {
            return Err("its tables' crate key is not its task's (front2 buckets/records.rs `impl_tables_name`)");
        }
        let shared = heap.shared();
        // Partition slow `from_text` candidates into small chunks at the front of the queue (LPT),
        // followed by fast rows in their original `(trait_path, module, key)` order so `RowNames`
        // keeps resolving consecutive equal `(trait_path, module)` runs once per chunk.
        let mut ordered_rows: Vec<ImplRow<'_>, &Frame> = Vec::with_capacity_in(rows.len(), frame);
        let mut chunk_ranges: Vec<(usize, usize), &Frame> = Vec::new_in(frame);
        for row in rows.iter() {
            if is_slow_impl_row(row) {
                ordered_rows.push(*row);
            }
        }
        let slow_end = ordered_rows.len();
        let mut at = 0usize;
        while at < slow_end {
            let end = at.saturating_add(IMPL_SLOW_CHUNK).min(slow_end);
            chunk_ranges.push((at, end));
            at = end;
        }
        for row in rows.iter() {
            if !is_slow_impl_row(row) {
                ordered_rows.push(*row);
            }
        }
        let fast_end = ordered_rows.len();
        at = slow_end;
        while at < fast_end {
            let end = at.saturating_add(IMPL_FAST_CHUNK).min(fast_end);
            chunk_ranges.push((at, end));
            at = end;
        }
        let ordered_slice = ordered_rows.as_slice();
        let ranges_slice = chunk_ranges.as_slice();
        let cursor = CachePadded::new(AtomicUsize::new(0));
        let cursor_ref = &cursor;
        let helper_count = workers.saturating_sub(1).min(ranges_slice.len().saturating_sub(1));
        let mut chunks: Vec<blaze_ladder::front2::buckets::ImplChunk<SharedAlloc<'static>>, Alloc<'static>> = Vec::with_capacity_in(ranges_slice.len(), g);
        let mut reads = std::vec::Vec::new_in(at_phase);
        let mut heads = std::vec::Vec::new_in(at_phase);
        let mut chunk_err: Option<&'static str> = None;
        {
            let scope = cx.scope();
            scope.narrow_workers(max_workers, Class::Foreground);
            let mut running = Vec::with_capacity_in(helper_count, frame);
            for _ in 0..helper_count {
                let checkout = crate::source_tree::CheckoutBinding::capture();
                running.push(scope.may_overlap("engine impl tables worker", HEADS_FRAME, move |cx: &Cx| {
                    let first = cursor_ref.fetch_add(1, Ordering::Relaxed);
                    if first >= ranges_slice.len() {
                        return Ok::<Result<Option<StolenImplChunks>, &'static str>, Infallible>(Ok(None));
                    }
                    let _checkout = checkout.enter();
                    let g = heap.alloc();
                    let chunk_frame = cx.frame();
                    let chunk_crates = scope_crates;
                    let opened_chunk = match open_scope_by_need(cx, root, fs, outlined, chunk_crates, packs, corrected, procs, crate::run_names::Envs { owner: None, rest: None }, chunk_frame, g, snapshot) {
                        Ok(opened_chunk) => opened_chunk,
                        Err(err) => return Ok(Err(err.message())),
                    };
                    let res = steal_impl_chunks(first, &opened_chunk, chunk_crates, ordered_slice, ranges_slice, cursor_ref, subjects, at_cells, listings, chunk_frame, g, shared)
                        .map(Some)
                        .map_err(|e| e.0);
                    Ok(res)
                }));
            }
            // Parent worker participates in the same stealing queue reusing its already-opened
            // `opened` scope (zero redundant `open_scope_by_need`, zero idle parent core).
            let parent_first = cursor_ref.fetch_add(1, Ordering::Relaxed);
            if parent_first < ranges_slice.len() {
                match steal_impl_chunks(parent_first, &opened, scope_crates, ordered_slice, ranges_slice, cursor_ref, subjects, at_cells, listings, frame, g, shared) {
                    Ok((local_chunks, local_reads, local_heads)) => {
                        chunks.extend(local_chunks.into_iter());
                        reads.extend_from_slice(&local_reads);
                        heads.extend_from_slice(&local_heads);
                    }
                    Err(why) => {
                        chunk_err.get_or_insert(why.0);
                    }
                }
            }
            for handle in running.into_iter() {
                match handle.join(cx) {
                    Ok(Ok(Some((local_chunks, local_reads, local_heads)))) => {
                        chunks.extend(local_chunks.into_iter());
                        reads.extend_from_slice(&local_reads);
                        heads.extend_from_slice(&local_heads);
                    }
                    Ok(Ok(None)) => {}
                    Ok(Err(why)) => {
                        chunk_err.get_or_insert(why);
                    }
                    Err(error) => {
                        chunk_err.get_or_insert_with(|| crate::engine_head_notes::leak(g, format_args!(
                            "its impl tables chunk failed on worker (engine_heads.rs `tables_of`): {error}"
                        )));
                    }
                }
            }
            if scope.join(cx).is_err() {
                chunk_err.get_or_insert("its impl tables chunk pool failed (engine_heads.rs `tables_of`)");
            }
        }
        if let Some(why) = source_refusal(&opened, g) {
            return Err(why);
        }
        if let Some(why) = packs.refused() {
            return Err(why);
        }
        if let Some(why) = chunk_err {
            return Err(why);
        }
        let written = finish_impl_tables(crate_key, &chunks, g)
            .map_err(|error| crate::engine_head_notes::leak(g, format_args!("its impl tables were not written (`finish_impl_tables`): {error}")))?;
        let out = impl_tables_out(&written.records);
        let mut defines: SVec<'p, (Cell, ContentId)> = SVec::with_capacity_in(written.defines.len(), at_phase);
        defines.extend(written.defines.iter().map(|(cell, digest)| (Cell(*cell), *digest)));
        reads.sort_unstable();
        reads.dedup();
        heads.sort_unstable();
        heads.dedup();
        (out, defines, reads, heads, written.records)
    } else {
        let done = impl_tables_task(records, 0, &rows, g);
        if let Some(why) = source_refusal(&opened, g) {
            return Err(why);
        }
        if let Some(why) = packs.refused() {
            return Err(why);
        }
        if let Some(failed) = done.failed {
            use blaze_ladder::front2::buckets::ImplTablesFailed;
            return Err(match failed {
                ImplTablesFailed::Tables(error) => crate::engine_head_notes::leak(g, format_args!("its impl tables were not written (`impl_tables_task`): {error}")),
                ImplTablesFailed::Reads(error) => crate::engine_head_notes::leak(g, format_args!("its impl tables' reads were not recorded: {error}")),
            });
        }
        if done.name != job.task.planned.name {
            return Err("its tables' crate key is not its task's (front2 buckets/records.rs `impl_tables_name`)");
        }
        let tables = done.records.ok_or("its impl tables' task made no records")?;
        let (reads, heads) = place_table_reads(records, scope_crates, subjects, at_cells, listings, &done.reads, frame, g, at_phase).map_err(|e| e.0)?;
        if let Some(why) = source_refusal(&opened, g) {
            return Err(why);
        }
        if let Some(why) = packs.refused() {
            return Err(why);
        }
        let mut defines: SVec<'p, (Cell, ContentId)> = SVec::with_capacity_in(done.defines.len(), at_phase);
        defines.extend(done.defines.iter().copied());
        (done.out, defines, reads, heads, tables)
    };
    let row_idx = ImplTables::row_index_of(&tables, &rows, g);
    Ok(Worked { out, defines, reads, heads, payload: ImplTables::framed_with_rows(&tables, &row_idx, Global) })
}

// ---------------------------------------------------------------------------------------------
// The head tasks: one an outline entry that has a head (module docs, "THE HEAD TASKS").

/// Lazy or already-computed physical signature file of a [`Subject`].
///
/// Storing [`SubjectFile::Path`] lets standing `Held` files construct `Subject`s in O(1) with
/// zero BLAKE3 digests; only the rare file actually queried computes `SignatureFile::new(path)`.
#[derive(Clone, Copy)]
pub(crate) enum SubjectFile {
    Resolved(crate::signature::SignatureFile),
    Path(&'static [u8]),
}

impl SubjectFile {
    pub(crate) fn resolve(self) -> crate::signature::SignatureFile {
        match self {
            SubjectFile::Resolved(sig) => sig,
            SubjectFile::Path(path) => crate::signature::SignatureFile::new(path),
        }
    }

    pub(crate) fn subject(self) -> ContentId {
        self.resolve().subject()
    }

    pub(crate) fn entry(self, outline: &blaze_zir::file_items::Outline<'_>, item: &blaze_surface::Item, text: &str) -> Name {
        self.resolve().entry(outline, item, text)
    }

    pub(crate) fn entry_from_chain(self, chain: ContentId) -> Name {
        self.resolve().entry_from_chain(chain)
    }
}

impl PartialEq for SubjectFile {
    fn eq(&self, other: &Self) -> bool {
        match (*self, *other) {
            (SubjectFile::Resolved(a), SubjectFile::Resolved(b)) => a == b,
            (SubjectFile::Path(a), SubjectFile::Path(b)) if a == b => true,
            (SubjectFile::Path(_), _) | (SubjectFile::Resolved(_), SubjectFile::Path(_)) => self.resolve() == other.resolve(),
        }
    }
}

impl Eq for SubjectFile {}

impl PartialOrd for SubjectFile {
    fn partial_cmp(&self, other: &Self) -> Option<core::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for SubjectFile {
    fn cmp(&self, other: &Self) -> core::cmp::Ordering {
        match (*self, *other) {
            (SubjectFile::Resolved(a), SubjectFile::Resolved(b)) => a.cmp(&b),
            (SubjectFile::Path(a), SubjectFile::Path(b)) if a == b => core::cmp::Ordering::Equal,
            (SubjectFile::Path(_), _) | (SubjectFile::Resolved(_), SubjectFile::Path(_)) => self.resolve().cmp(&other.resolve()),
        }
    }
}

/// A member file as its items record lists it, matched to the planner's outline. The logical
/// module slot names the item record cell, while `signature_file` names the physical file whose
/// outline supplied the signature parts. Both come from one matched outline, and so do
/// `entries`: the facts of its entries a crate's listing reads of the file's text
/// (engine_listing_record.rs `entries_of`), what its stored listing is keyed by.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) struct Subject {
    pub(crate) prefix: [u8; 8],
    pub(crate) file: u32,
    pub(crate) slot: Name,
    pub(crate) signature_file: SubjectFile,
    pub(crate) entries: ContentId,
}

impl Subject {
    pub(crate) fn new(prefix: [u8; 8], file: u32, outline: &Outlined<'_>) -> Subject {
        Subject { prefix, file, slot: outline.name, signature_file: SubjectFile::Resolved(crate::signature::SignatureFile::new(&outline.path)), entries: crate::engine_listing_record::entries_of(outline) }
    }
}

pub(crate) type Subjects = [Subject];

/// The domain of a head cell ([`head_cell`]). 3: the cell holds its unit's crate prefix.
/// 4: the cell also holds the item's enclosing module key, so one physical file mounted in
/// multiple distinct modules of the same unit (`#[path = "..."]`) freezes distinct cells per mount.
const HEAD_CELL_DOMAIN: &str = "blaze-cli engine head cell 4";
/// The domain of a head's item, of no unit ([`head_item`]). 2: includes the crate-relative module
/// path so two `#[path]` mounts of one file within one unit count as distinct items while still
/// sharing identity across units (lib vs test) of the same package.
const HEAD_ITEM_DOMAIN: &str = "blaze-cli engine head item 2";
/// The domain of a head task's source ([`plan_items`]). 2: its payload holds each run's cell
/// ([`WorkedHead::payload`]), so no record of the old form is read by its key. 3: one run a
/// (unit, cell), each frozen under its unit's records ([`HeadsStage::run_items`]).
/// 4: the signature part selects its body's contribution while outlining.
/// 5: a frozen fn record identifies whether its digest covers the signature or the whole item.
/// 7: a fn's body-held-items fact selects the names-cell dependency of its head task.
/// 8: its payload ends in its run facts (the constructors its ADTs give, [`ctor_facts`]), so no
/// record of the runs-only form is read by its key.
const HEAD_SOURCE_DOMAIN: &str = "blaze-cli engine head source 8";
/// The domain of one unit's freeze of a head task: its cells and their digests, in order.
const HEAD_OUT_DOMAIN: &str = "blaze-cli engine head entry out 1";
/// The domain of a head task's out: each unit's freeze's out, in unit order.
const HEAD_UNITS_OUT_DOMAIN: &str = "blaze-cli engine head entry units out 1";

/// The out of a head task whose file no unit holds ([`HeadsStage::run_items`]): its name's alone.
const HEAD_NO_UNIT_DOMAIN: &str = "blaze-cli engine head no unit's 1";

/// The out of the head task `name` when no unit holds its file: a function of its name alone,
/// so the heads table knows such a row without a record (engine_seeds.rs `RequestTable::build`).
pub(crate) fn no_units_out(name: Name) -> ContentId {
    ContentId::of(HEAD_NO_UNIT_DOMAIN, &name.subject.0)
}

/// The cell of a head in the task of the outline entry that covers it: by what the entry's text
/// names it (the want's kind, the item's name, an impl fn's name), never by its checker key. A
/// crate's item keys are of the unit that holds it: `b`'s view of `a` (a dependency's unit) keys
/// `a::one` apart from `a`'s own check scope, where its head task runs, so a cell by key was one
/// no task defines (lane EY, the callers test). `part`: `WHOLE`, the whole head, the only part
/// today, hashed in so a head can be split later (end-state.md D157). Two heads of one entry
/// under one cell are refused, both named ([`heads_of`]). The cell is injective over one
/// entry's heads because an entry is ONE item of its text: its own head, or an impl fn's, or
/// an `extern` block's foreign items (one namespace's names, distinct). That rests on each
/// entry having a task name of its own (signature.rs `signature_name`, lane RU3: before it, two
/// unnamed impls of one file were one entry, their two headers one cell).
///
/// ONE CELL A UNIT (lane RU1): a member's item is held by each unit whose records list its file
/// (the lib, the test harness, a bin that `mod`s it), and its keys there hold that unit's crate
/// prefix, so a head frozen under one unit's records names that unit's keys and cannot be read
/// through another's names. The cell holds the unit: its crate prefix, the first 8 bytes of
/// the want's key (front2 tables/head.rs `want_bytes`, bytes 1 to 8; front2 keys.rs
/// `checker_of`), which a head task's freeze under a unit and a reader in that unit both take
/// from their own records' want, so a reader's want places the cell of ITS unit, by
/// construction. Nothing of the machine (rule 25): a crate prefix is a hash of the crate's text.
pub(crate) fn head_cell(want: Want, module: blaze_id::ItemKey, item: &str, member: Option<&str>, part: Cell) -> Cell {
    head_cell_written(want, module, item, member, None, part)
}

/// [`head_cell`] of a head a macro (or a body's block) wrote under its entry: the cell holds
/// where it was written ([`Written`]), so the heads of two derives at one struct, of two calls of
/// one macro in an impl block or of two items of one expansion are two cells (rule 21). It also
/// holds the item's enclosing `module` key, so one file mounted in multiple modules of the same
/// unit (`#[path = "..."]`) gets one distinct cell per module mount while duplicate heads in the
/// same module still collide and are refused.
fn hash_head_text(h: &mut blaze_ids::Hasher, want: Want, item: &str, member: Option<&str>, written: Option<Written>, part: Cell) {
    h.update(&want_bytes(want)[..1]).part(item.as_bytes()).opt_part(member).update(&part.0);
    if let Some(written) = written {
        h.update(&written.steps.0).update(&written.from_entry.to_le_bytes());
    }
}

fn head_cell_written(want: Want, module: blaze_id::ItemKey, item: &str, member: Option<&str>, written: Option<Written>, part: Cell) -> Cell {
    let bytes = want_bytes(want);
    let mut h = blaze_ids::Hasher::new(HEAD_CELL_DOMAIN);
    h.update(&bytes[1..9]).update(&module.0.0);
    hash_head_text(&mut h, want, item, member, written, part);
    let digest = h.finish();
    let mut cell = [0u8; 16];
    cell.copy_from_slice(&digest.0[..16]);
    Cell(cell)
}

/// Where under its covering entry a macro (or a body's block) wrote a head: the steps down from
/// the outermost call (body_types/covered.rs `WrittenPath::steps`) and the outermost call's
/// entry relative to the covering entry (0: the entry itself, a derive or an attribute on it, or
/// the entry is the call; else its place among the entry's descendants, a call in an impl's
/// block). Item-relative (rule 71): nothing of the file outside the entry.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct Written {
    steps: ContentId,
    from_entry: u32,
}

/// A head's item as its module and entry text name it, of no unit: the crate-relative module path
/// (`module_path`), the want's kind, the item's name, an impl fn's name, the part, and where a
/// macro wrote it ([`Written`]). Two units' cells of one mounted item ([`head_cell`]) share it
/// while two `#[path]` mounts in distinct modules of the same unit get distinct identities; the
/// profile counts frozen cells and items held by 2+ units by it ([`UnitCounts`]).
fn head_item(want: Want, module_path: Option<&str>, item: &str, member: Option<&str>, written: Option<Written>, part: Cell) -> Cell {
    let mut h = blaze_ids::Hasher::new(HEAD_ITEM_DOMAIN);
    h.opt_part(module_path);
    hash_head_text(&mut h, want, item, member, written, part);
    let digest = h.finish();
    let mut cell = [0u8; 16];
    cell.copy_from_slice(&digest.0[..16]);
    Cell(cell)
}

/// Under which units a head task freezes its heads: the rule, or a test's plant (rule 23:
/// the plant removes the cause and the tests watch the effect come back).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum HeadUnits {
    /// Once for each member unit whose records hold its file (the rule, [`head_cell`]).
    Each,
    /// THE PLANT: under the first holding unit by crate prefix only (the form before lane RU1).
    #[cfg_attr(not(test), expect(dead_code, reason = "the plant: only the tests take it (rule 23)"))]
    OnlyFirst,
    /// THE PLANT: under the last holding unit by crate prefix only.
    #[cfg_attr(not(test), expect(dead_code, reason = "the plant: only the tests take it (rule 23)"))]
    OnlyLast,
    /// THE PLANT of a written head's reads: under each unit as [`HeadUnits::Each`], and no
    /// expansion record's cell read (`heads_of`'s `CrateRow::Call` reads dropped), so a
    /// `macro_rules!` body edited reruns no head task of its calls and the bodies read stale
    /// heads (tests/engine_expansion_heads_tests.rs: the oracle, a whole check, must catch it).
    NoExpansionReads,
}

/// Top-5 slowest `Signature` tasks (`path::entry_name`, worker ns) for human-readable `Heads`
/// profiling (rule 88). Ignored by `PartialEq` so deterministic `UnitCounts` comparisons in tests
/// stay unaffected by wall-clock timing variance.
#[derive(Clone, Copy, Default, Debug)]
pub(crate) struct SlowestHeads(pub(crate) [Option<(&'static str, u64)>; 5]);

impl PartialEq for SlowestHeads {
    fn eq(&self, _other: &Self) -> bool {
        true
    }
}

impl Eq for SlowestHeads {}

impl SlowestHeads {
    fn push(&mut self, label: &'static str, ns: u64) {
        if ns == 0 {
            return;
        }
        let mut insert_at = None;
        for (i, slot) in self.0.iter().enumerate() {
            if slot.map_or(true, |(_, prev)| ns > prev) {
                insert_at = Some(i);
                break;
            }
        }
        if let Some(at) = insert_at {
            for j in (at + 1..self.0.len()).rev() {
                self.0[j] = self.0[j - 1];
            }
            self.0[at] = Some((label, ns));
        }
    }

    fn merge(&mut self, other: &SlowestHeads) {
        for slot in other.0.iter().copied().flatten() {
            self.push(slot.0, slot.1);
        }
    }
}

/// What the head tasks froze this request, by unit (the profile's "heads frozen" line, rule 53).
#[derive(Clone, Copy, Default, Debug, PartialEq, Eq)]
pub(crate) struct UnitCounts {
    /// Cells defined: one a (unit, head), a head that failed too.
    pub(crate) frozen: u32,
    /// Heads by item, of no unit ([`head_item`]): each head task's items, summed.
    pub(crate) items: u32,
    /// Distinct units that froze a head.
    pub(crate) units: u32,
    /// Items frozen under two units or more (each a freeze a head form relative to "this crate"
    /// would share).
    pub(crate) shared: u32,
    /// Head tasks given to split jobs (one a (task, unit): a task two units hold, twice),
    /// summed over the phases.
    pub(crate) tasks: u32,
    /// Crate jobs (one a unit with head tasks: its setup), summed over the phases.
    pub(crate) crate_jobs: u32,
    /// Split jobs (each a run of one crate's tasks, [`split_count`]), summed over the phases.
    pub(crate) split_jobs: u32,
    /// Split jobs that ran a task, summed over the phases.
    pub(crate) busy: u32,
    /// The floor of `busy`: min(workers, head tasks to run), summed over the phases.
    pub(crate) busy_floor: u32,
    /// The most split jobs one crate's tasks were cut into, in any phase.
    pub(crate) most_splits: u32,
    /// Files in multiple splits, counted once per file within each crate job and phase.
    pub(crate) split_files: u32,
    /// The request's crate listings ([`Listings`]).
    pub(crate) listings: ListingCounts,
    /// Top-5 slowest `Signature` tasks by worker thread time (`path::entry_name`, ns).
    pub(crate) slowest: SlowestHeads,
}

/// The profile's lines of the head tasks' freezes by unit, their jobs and their listings.
pub(crate) fn unit_profile(counts: &UnitCounts, into: &mut blaze_own::String<&Frame>) {
    use core::fmt::Write as _;
    let _ = writeln!(into, "heads frozen: {} for {} items in {} units ({} items held by 2+ units)", counts.frozen, counts.items, counts.units, counts.shared);
    if counts.slowest.0.iter().any(Option::is_some) {
        let _ = write!(into, "heads slowest:");
        for (i, (label, ns)) in counts.slowest.0.iter().copied().flatten().enumerate() {
            let sep = if i == 0 { " " } else { ", " };
            let _ = write!(into, "{sep}{label} ({} ms)", ns / 1_000_000);
        }
        let _ = writeln!(into);
    }
    let _ = writeln!(
        into,
        "head jobs: {} tasks in {} split jobs over {} crate jobs, {} busy (floor min(workers, tasks) = {}: {}), at most {} splits in one crate, {} files in more than one split (floor 0)",
        counts.tasks,
        counts.split_jobs,
        counts.crate_jobs,
        counts.busy,
        counts.busy_floor,
        Hundredths::of(counts.busy, counts.busy_floor),
        counts.most_splits,
        counts.split_files
    );
    let l = &counts.listings;
    let _ = writeln!(
        into,
        "head listings: {} made and {} read by key for {} crates (made a crate: {}; floor 0 after an edit that moves no key), file parts {} made {} read, {} damaged made again, {} unstored, {} not put (records filed an error), {} twice by a race, {} unequal, {} refused full, {} asks",
        l.made,
        l.read,
        l.crates,
        Hundredths::of(l.made, l.crates),
        l.parts_made,
        l.parts_read,
        l.damaged,
        l.unstored,
        l.faulted,
        l.twice,
        l.unequal,
        l.full,
        l.asks
    );
}

/// A ratio printed to two places, `n/a` over nothing (rule 67: the ratio to the floor).
struct Hundredths(Option<u64>);

impl Hundredths {
    fn of(top: u32, floor: u32) -> Hundredths {
        Hundredths((floor > 0).then(|| u64::from(top) * 100 / u64::from(floor)))
    }
}

impl core::fmt::Display for Hundredths {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self.0 {
            Some(at) => write!(f, "ratio {}.{:02}", at / 100, at % 100),
            None => write!(f, "ratio n/a"),
        }
    }
}

/// How a crate's head tasks are cut into pool jobs ([`split_count`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum HeadSplit {
    /// Use a fixed item budget and place small files whole.
    Rule,
    /// Request this many jobs using the same whole-file rule as the command.
    #[cfg_attr(not(test), expect(dead_code, reason = "a test's knob"))]
    Jobs(NonZeroU32),
    /// Control for file ownership. Cut at evenly spaced task indexes.
    #[cfg(test)]
    Even(NonZeroU32),
}

/// How the split jobs' results are merged ([`in_split_order`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum MergePlant {
    /// The rule: each in its split's place, whatever finished first.
    Rule,
    /// As they arrived: the control of the merge's test (rule 23).
    Arrival,
}

/// The Heads stage's jobs: how a crate's tasks are split, and the listings' and the merge's
/// plants (the command's: [`HeadJobs::RULE`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct HeadJobs {
    pub(crate) split: HeadSplit,
    pub(crate) listings: ListingsPlant,
    pub(crate) merge: MergePlant,
}

impl HeadJobs {
    pub(crate) const RULE: HeadJobs = HeadJobs { split: HeadSplit::Rule, listings: ListingsPlant::Rule, merge: MergePlant::Rule };
}

/// Explicit job controls can request cuts smaller than the command's fixed item budget.
const LARGE_FILE_MIN_TASKS: usize = 64;
const LARGE_FILE_CHUNK: usize = 32;

/// The base shard count before whole-file placement. The worker pool affects dispatch only.
pub(crate) fn split_count(split: HeadSplit, tasks: usize, _total: usize, _workers: usize) -> usize {
    match split {
        HeadSplit::Rule => tasks / SHARD_TARGET_ITEMS + usize::from(tasks % SHARD_TARGET_ITEMS != 0),
        HeadSplit::Jobs(n) => usize::try_from(n.get()).unwrap_or(usize::MAX).min(tasks),
        #[cfg(test)]
        HeadSplit::Even(n) => usize::try_from(n.get()).unwrap_or(usize::MAX).min(tasks),
    }
}

/// Greedily take the longest prefix of whole files within `limit`. A file larger than
/// `target` stands alone unless it reaches [`LARGE_FILE_MIN_TASKS`] and exceeds `target` (with
/// `split_large` enabled), in which case it is cut into balanced chunks of `target.max(LARGE_FILE_CHUNK)`.
fn greedy_file_splits(files: &[usize], target: usize, limit: usize, split_large: bool) -> impl Iterator<Item = core::ops::Range<usize>> + '_ {
    let mut files = files.iter().copied().peekable();
    let mut end = 0usize;
    let mut pending: Option<(usize, usize, usize)> = None;
    core::iter::from_fn(move || {
        if let Some((cur, file_end, chunk)) = pending {
            let next_end = cur.saturating_add(chunk).min(file_end);
            pending = (next_end < file_end).then_some((next_end, file_end, chunk));
            return Some(cur..next_end);
        }
        let start = end;
        let first = files.next()?;
        end += first;
        if split_large && first >= LARGE_FILE_MIN_TASKS && first > target {
            let chunk = target.max(LARGE_FILE_CHUNK);
            let pieces = first / chunk + usize::from(first % chunk != 0);
            let balanced = first / pieces + usize::from(first % pieces != 0);
            let first_end = start.saturating_add(balanced).min(end);
            pending = (first_end < end).then_some((first_end, end, balanced));
            return Some(start..first_end);
        }
        if first <= target {
            while let Some(next) = files.next_if(|&next| next <= target && end - start + next <= limit) {
                end += next;
            }
        }
        Some(start..end)
    })
}

/// Fill toward the target, `ceil(tasks / requested)`, in sorted file order. Whole files stay whole
/// unless a single oversized file reaches [`LARGE_FILE_MIN_TASKS`] and exceeds `target` with
/// `requested > 1`, unlocking 128-core parallelism on mega-files.
pub(crate) fn file_splits(files: &[usize], tasks: usize, requested: usize) -> impl Iterator<Item = core::ops::Range<usize>> + '_ {
    let count = requested.max(1);
    let target = tasks / count + usize::from(tasks % count != 0);
    let split_large = requested > 1;
    let runs = |limit| greedy_file_splits(files, target, limit, split_large);
    let mut limit = target;
    if files.len() > requested && runs(limit).count() > requested {
        let mut upper = target.saturating_add(files.iter().copied().max().unwrap_or(0)).min(tasks);
        let budget = requested.max(runs(upper).count());
        while limit < upper {
            let mid = limit + (upper - limit) / 2;
            if runs(mid).count() <= budget {
                upper = mid;
            } else {
                limit = mid + 1;
            }
        }
    }
    runs(limit)
}

/// One prepared holder in unit-prefix order. The same signature may occur in several
/// holders. Each tier is already sorted by (file, signature name).
struct HeadWork<'a> {
    job: usize,
    tasks: &'a [Task],
    weights: &'a [usize],
    api_end: usize,
}

struct HeadShardPlan<'p> {
    shards: SVec<'p, HeadShard>,
    worker_count: usize,
    total: usize,
    most_splits: usize,
    split_files: usize,
}

/// Membership and merge ordinals are fixed before scheduling. Weights influence dispatch
/// priority only. Keep small multi-file units parallel even when they fit in one shard.
fn plan_head_shards<'a, 'p>(
    work: impl Iterator<Item = HeadWork<'a>>,
    split: HeadSplit,
    workers: usize,
    alloc: SharedAlloc<'p>,
) -> Result<HeadShardPlan<'p>, CliError> {
    let mut shards = SVec::new_in(alloc);
    let mut files = SVec::new_in(alloc);
    let mut total = 0usize;
    let mut most_splits = 0usize;
    let mut split_files = blaze_hash::HashSet::new_in(alloc);
    let ordinal = |n| u32::try_from(n).map_err(|_| CliError::Text { what: "head shard or task index exceeds u32 (engine_heads.rs `plan_head_shards`)" });
    for HeadWork { job, tasks, weights, api_end } in work {
        let len = tasks.len();
        if weights.len() != len || api_end > len {
            return Err(CliError::Text { what: "head setup did not weigh every signature (engine_heads.rs `plan_head_shards`)" });
        }
        if tasks.is_empty() {
            continue;
        }
        let job = ordinal(job)?;
        let before = shards.len();
        // Tier sorting separates a file's runs even when neither run
        // crosses an adjacent shard boundary. Count each holder/file once.
        if api_end != 0 && api_end != len {
            let (api, rest) = tasks.split_at(api_end);
            for run in crate::adjacent_runs(rest, |a, b| a.planned.file == b.planned.file) {
                let Some(first) = run.first() else { continue };
                let file = first.planned.file;
                if api.binary_search_by_key(&file, |task| task.planned.file).is_ok() {
                    split_files.insert((job, file));
                }
            }
        }
        let mut append = |range: core::ops::Range<usize>| -> Result<(), CliError> {
            let file = tasks.get(range.start).ok_or(CliError::Text { what: "head shard starts outside its tasks" })?.planned.file;
            if range.start.checked_sub(1).and_then(|i| tasks.get(i)).is_some_and(|task| task.planned.file == file) {
                split_files.insert((job, file));
            }
            let weight = weights.get(range.clone()).ok_or(CliError::Text { what: "head shard exceeds its weights" })?
                .iter().copied().fold(0usize, usize::saturating_add);
            shards.push(HeadShard {
                merge_index: ordinal(shards.len())?,
                job,
                from: ordinal(range.start)?,
                to: ordinal(range.end)?,
                weight: u64::try_from(weight).unwrap_or(u64::MAX),
                api: range.start < api_end,
            });
            Ok(())
        };
        files.clear();
        files.extend(crate::adjacent_runs(tasks, |a, b| a.planned.file == b.planned.file).map(|file| file.len()));
        let requested = split_count(split, len, len, workers);
        match split {
            HeadSplit::Rule => {
                // For a single budget of work, expose up to eight independent file groups
                // without splitting any small file. Larger units fill to the item budget.
                let limit = if requested > 1 {
                    SHARD_TARGET_ITEMS
                } else if files.len() <= 8 {
                    0
                } else {
                    len / 8 + usize::from(len % 8 != 0)
                };
                for range in greedy_file_splits(&files, SHARD_TARGET_ITEMS, limit, true) {
                    // A small mixed file must not drag its private tail into the
                    // first tier. This cut depends only on the outline, never on
                    // worker count, demand roots or completion order.
                    if range.start < api_end && api_end < range.end {
                        append(range.start..api_end)?;
                        append(api_end..range.end)?;
                    } else {
                        append(range)?;
                    }
                }
            }
            HeadSplit::Jobs(_) => {
                for range in file_splits(&files, len, requested) {
                    append(range)?;
                }
            }
            #[cfg(test)]
            HeadSplit::Even(_) => {
                for cut in 0..requested {
                    append(cut * len / requested..(cut + 1) * len / requested)?;
                }
            }
        }
        most_splits = most_splits.max(shards.len() - before);
        total = total.saturating_add(len);
    }
    Ok(HeadShardPlan { worker_count: workers.min(shards.len()), shards, total, most_splits, split_files: split_files.len() })
}

/// Why the split jobs' results could not be put in split order ([`in_split_order`]): the
/// merge's own inconsistency, named (rule 3).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum MergeError {
    /// A split's result came twice.
    Twice { split: u32 },
    /// A split's result is past the splits made.
    Past { split: u32, splits: u32 },
    /// A split's result never came.
    Missing { split: u32 },
}

impl core::fmt::Display for MergeError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            MergeError::Twice { split } => write!(f, "head split job {split}'s result came twice (engine_heads.rs `in_split_order`)"),
            MergeError::Past { split, splits } => write!(f, "head split job {split}'s result is past the {splits} split jobs made (engine_heads.rs `in_split_order`)"),
            MergeError::Missing { split } => write!(f, "head split job {split}'s result never came (engine_heads.rs `in_split_order`)"),
        }
    }
}

/// The split jobs' results (`arrived`: (split, result) as each finished) in split order, which
/// is task order: what the merge reads, so no order of completion shows in a row (rule 25).
/// Each split exactly once, or a typed refusal. Under [`MergePlant::Arrival`], as they arrived.
pub(crate) fn in_split_order<'a, T>(arrived: SVec<'a, (u32, T)>, splits: usize, plant: MergePlant, alloc: SharedAlloc<'a>) -> Result<SVec<'a, T>, MergeError> {
    let count = u32::try_from(splits).unwrap_or(u32::MAX);
    let mut slots: SVec<'a, Option<T>> = SVec::with_capacity_in(splits, alloc);
    slots.extend((0..splits).map(|_| None));
    let mut order: SVec<'a, u32> = SVec::with_capacity_in(arrived.len(), alloc);
    for (split, one) in arrived.into_iter() {
        let Some(slot) = slots.get_mut(bstd::int::idx(split)) else {
            return Err(MergeError::Past { split, splits: count });
        };
        if slot.is_some() {
            return Err(MergeError::Twice { split });
        }
        *slot = Some(one);
        order.push(split);
    }
    if let Some(split) = slots.iter().position(Option::is_none) {
        return Err(MergeError::Missing { split: u32::try_from(split).unwrap_or(u32::MAX) });
    }
    if plant == MergePlant::Arrival {
        let mut out: SVec<'a, T> = SVec::with_capacity_in(splits, alloc);
        for split in order.iter() {
            if let Some(one) = slots.get_mut(bstd::int::idx(*split)).and_then(Option::take) {
                out.push(one);
            }
        }
        return Ok(out);
    }
    let mut out: SVec<'a, T> = SVec::with_capacity_in(splits, alloc);
    out.extend(slots.into_iter().flatten());
    Ok(out)
}

/// A fn head records its signature, whether it has a definition and whether its body holds
/// items. A block that supplies other heads is tracked through the names and expansion cells the
/// entry reads.
pub(crate) fn outline_head_source(outline: &blaze_zir::file_items::Outline<'_>, at: ItemIndex, text: &str) -> ContentId {
    use blaze_surface::{AttrKind, ItemDetail, ItemKind};

    let item = outline.item(at);
    let mut h = blaze_ids::Hasher::new(HEAD_SOURCE_DOMAIN);
    h.update(&crate::signature::signature_source(outline, at, text).0);
    if let ItemDetail::Fn { body_holds_items } = item.detail {
        h.update(&[u8::from(item.body.is_some()), u8::from(body_holds_items)]);
    } else {
        let body = work::checked_body(outline, item);
        let prefix = if matches!(item.detail, ItemDetail::Static { body_holds_items: false })
            && matches!(item.visibility, blaze_surface::WrittenVis::Private)
            && !item.flags.contains(blaze_surface::ItemFlags::MACRO_CALL)
            && !work::may_expand(outline, item, text)
        {
            body.and_then(|body| static_head_prefix(item, text, body.start))
        } else {
            None
        };
        if let Some(prefix) = prefix {
            // The frozen head verifies only the declaration prefix. Readers evaluating the
            // initializer record the definition cell through read_const_body.
            h.part(prefix);
        } else if body.is_some() || work::expansion_entry(outline, item, text) {
            h.update(&item.hash.0);
        }
    }
    // A trait owns its methods' signatures, including whether each has a default.
    if item.kind() == ItemKind::Trait {
        for (_, member) in outline.children(Some(at)) {
            if let ItemDetail::Fn { body_holds_items } = member.detail {
                h.update(&[u8::from(member.body.is_some()), u8::from(body_holds_items)]);
            }
        }
    }
    // Enclosing `#[cfg]` / `#[cfg_attr]` attributes (ancestors and file `#![cfg]`): adding,
    // removing, or editing an enclosing cfg moves this entry's head key directly without
    // waking unrelated sibling heads.
    let mut parent = item.parent;
    while let Some(idx) = parent {
        let anc = outline.item(idx);
        for attr in outline.attrs(anc) {
            if matches!(attr.kind, AttrKind::Cfg | AttrKind::CfgAttr) {
                h.update(&[1, u8::from(attr.kind == AttrKind::CfgAttr)]);
                crate::engine_plan_cfg::hash_cfg_tokens(&mut h, anc.text(text, attr.range));
            }
        }
        parent = anc.parent;
    }
    for attr in outline.file_attrs() {
        if matches!(attr.kind, AttrKind::Cfg | AttrKind::CfgAttr) {
            if let Some(written) = text.get(attr.range.to_usize()) {
                h.update(&[2, u8::from(attr.kind == AttrKind::CfgAttr)]);
                crate::engine_plan_cfg::hash_cfg_tokens(&mut h, written);
            }
        }
    }
    h.finish()
}

/// The frozen static head checks the exact prefix through the initializer delimiter.
/// The outline's signature stops at the preceding token, so scan just the gap for `=`.
fn static_head_prefix<'t>(item: &blaze_surface::Item, text: &'t str, body_start: u32) -> Option<&'t [u8]> {
    use blaze_lex::{Cpu, FrontmatterAllowed, TokenKind, tokenize};

    if item.signature.end > body_start {
        return None;
    }
    let gap = item.text(text, blaze_surface::Range::new(item.signature.end, body_start));
    let mut end = item.signature.end;
    for token in tokenize(gap, FrontmatterAllowed::No, Cpu::BASELINE) {
        end = end.checked_add(token.len)?;
        if token.kind == TokenKind::Eq {
            return Some(item.text(text, blaze_surface::Range::new(0, end)).as_bytes());
        }
        if !matches!(token.kind, TokenKind::Whitespace | TokenKind::LineComment { .. } | TokenKind::BlockComment { .. }) {
            break;
        }
    }
    None
}

/// One `Signature` task an outline entry that has a head (signature.rs `is_signature_entry`), in
/// `Phase { stage: Heads, wave: 0 }`, named as the outline lists it (signature.rs
/// `signature_name`: the file and the entry's chain), so its name and key are known from text
/// before any phase runs. Its source is the persisted signature part ([`outline_head_source`])
/// and the edition.
pub(crate) fn plan_items<'h>(outlined: &[Outlined<'_>], external: &[Name], alloc: SharedAlloc<'h>) -> SVec<'h, Planned> {
    let mut planned = SVec::new_in(alloc);
    for one in outlined.iter() {
        if external.binary_search(&one.name).is_ok() {
            continue;
        }
        let Ok(record) = &one.made else { continue };
        for part in record.parts.iter() {
            let (Kind::Signature, Locate::Source(head)) = (part.name.kind, part.locate) else { continue };
            let source = crate::engine_tasks::edition_source(head, one.edition);
            planned.push(Planned { name: part.name, phase: Phase::new(Stage::Heads, 0), source, file: one.name });
        }
    }
    planned.sort_unstable_by_key(|one| (one.name, one.file));
    planned.dedup_by_key(|one| one.name);
    planned
}

/// Removes `Stage::Heads` `Kind::Signature` tasks whose defining file is in sorted
/// `skipped_files` under `CheckDemand::ReachableFromEntry`, preserving 100% untouched
/// `(name, phase, source, file)` — and therefore byte-for-byte identical store keys — on every
/// retained task (Track U66, Rule 21). `Kind::ImplBucket` tasks stay planned for all crates in the
/// active check scope so `ImplShelf` lookups never fail with `NoTables`.
pub(crate) fn prune_skipped_heads(
    planned: &mut SVec<'_, Planned>,
    skipped_files: &[Name],
) -> u32 {
    if skipped_files.is_empty() {
        return 0;
    }
    let before = planned.len();
    planned.retain(|one| {
        if one.name.kind == Kind::Signature {
            skipped_files.binary_search(&one.file).is_err()
        } else {
            true
        }
    });
    u32::try_from(before.saturating_sub(planned.len())).unwrap_or(u32::MAX)
}

/// Where a read of a head (a `Signature` cell named by its item, front2 tables/head.rs
/// `cell_id`) is read from in this engine.
#[derive(Clone, Copy)]
pub(crate) enum HeadAt {
    /// A member crate's head: the cell of the head task of the entry that covers it, and that
    /// entry's file (its outline's `FileItems` name).
    Cell { cell: CellId, file: Name },
    /// A dependency's head (its crate defines no cell table): its crate's names record, whole
    /// (nothing of a dependency moves unless its record does).
    Dependency(Name),
    /// A member crate's item declared in a body (its key's `INNER` bit, front2 locals.rs): no
    /// names row and no head task; the body that declares it makes its head in its own store
    /// (front2 tables/seeds.rs `of_the_body`), from its own text, which its key covers. A read
    /// of it from that body is placed as its crate's names record whole (engine_bodies.rs
    /// `widen`), as before this placing.
    OfTheBody(Name),
    /// A member crate's head that no head task holds, and why, named (rule 19): its walk up the
    /// calls that wrote it failed (a text that keeps no origins: a statement call's items), or no
    /// outline entry covers where it stands. A body that needs it is refused by these words
    /// (engine_seeds.rs `StretchHeads::known`), never frozen by the body (rule 3); a read of it
    /// is its crate's names record whole, the reads of the refusal.
    /// `why`: the listing's words, or the store's refusal of its record ([`ListingError`]).
    Unlisted { scope: Name, why: ListingError },
}

/// Each head of the member crates a task reads, by its item's head name: each crate's listing
/// taken from the request's table ([`Listings`]) on its first ask here, and every place after a
/// binary search in it. A reader's own table of the crates it asked of, so a place takes no
/// shared lookup; the listing itself is read from its record, or made once per key of its
/// inputs ([`Listings`]).
pub(crate) struct Owners<'s> {
    subjects: &'s Subjects,
    body_indexes: Option<(&'s SubjectDigests<'s>, &'s FirstByPrefix)>,
    /// The crates the records were opened over, in the records' order (run_names.rs
    /// `names_records`: crate `k` of the records is `crates[k]`): their expansion directories,
    /// which the walk of a written head reads; on a scope opened by need, a crate's records
    /// opened at its first place here (run_names.rs `ScopeCrates`).
    over: crate::run_names::ScopeCrates<'s, 's>,
    /// The request's listings, every crate's once.
    listings: &'s Listings,
    /// The crates (by key prefix) asked of so far, sorted by prefix: each one's listing, or the
    /// words its listing was refused with ([`HeadAt::Unlisted`]).
    filled: Covariant<'static, blaze_own::cap::Vec<([u8; 8], Result<&'static Listing, ListingError>)>>,
}

impl<'s> Owners<'s> {
    /// `over`: the crates the readers' records are opened over, in their order; `listings`: the
    /// request's table ([`HeadsStage::listings`]).
    pub(crate) fn new(subjects: &'s Subjects, over: crate::run_names::ScopeCrates<'s, 's>, listings: &'s Listings, g: Alloc<'static>) -> Owners<'s> {
        Owners { subjects, body_indexes: None, over, listings, filled: Covariant::new(blaze_own::cap::Vec::new(), g) }
    }

    /// Share the immutable file inventory and the member's reader-order prefix index.
    pub(crate) fn for_bodies(subjects: &'s SubjectDigests<'s>, over: crate::run_names::ScopeCrates<'s, 's>, listings: &'s Listings, g: Alloc<'static>, first: &'s FirstByPrefix) -> Owners<'s> {
        Owners { subjects: subjects.rows, body_indexes: Some((subjects, first)), over, listings, filled: Covariant::new(blaze_own::cap::Vec::new(), g) }
    }

    /// Pre-populates `prefix`'s already-built listing (e.g. `CrateSetup::listing`) so intra-crate
    /// head reads resolve in one `O(log H)` binary search without `place_direct_file` hashing or
    /// `SharedMap` lookups.
    pub(crate) fn seed_listing(&mut self, prefix: [u8; 8], listing: &'static Listing) {
        if let Err(at) = self.filled.binary_search_by_key(&prefix, |(p, _)| *p) {
            let owner = self.filled.get().1;
            with alloc = owner { self.filled.insert_shift(at, (prefix, Ok(listing))); }
        }
    }

    /// The physical path of a placed member's covering file. A stored file's path is
    /// package-relative, so a diagnostic must resolve it in the defining crate.
    pub(crate) fn file_path<'n, 'a>(&self, records: &'n Records<'n>, want: Want, slot: Name, alloc: Alloc<'a>) -> Option<blaze_scope::GuardedString<'a>> {
        let krate = records.crate_of(want.key())?;
        let prefix = records.crate_key(krate)?.prefix();
        let from = self.subjects.partition_point(|row| row.prefix < prefix);
        let row = self.subjects[from..].iter().take_while(|row| row.prefix == prefix).find(|row| row.slot == slot)?;
        records.file_paths(krate, row.file)?.package.in_package(self.over.package(krate)?, alloc)
    }

    /// Where the head read `id` is read from; `None`: its crate is none of `records`'. By the
    /// reader's OWN key: `id`'s crate prefix is the reader's unit's view of the item's crate,
    /// so a member's head is the cell its head task froze under THAT unit ([`head_cell`]).
    pub(crate) fn place<'n>(&mut self, records: &'n Records<'n>, id: &CellId, g: Alloc<'static>) -> Option<HeadAt>
    where
        's: 'n,
    {
        let mut prefix = [0u8; 8];
        prefix.copy_from_slice(&id.of.subject.0[..8]);
        // Preserve first-in-reader-order precedence even for colliding prefixes.
        let k = match self.body_indexes {
            Some((_, first)) => *first.get(&u64::from_ne_bytes(prefix))?,
            None => (0..NamesSource::crate_count(records)).find(|&k| NamesSource::crate_key(records, k).map_or(false, |key| key.prefix() == prefix))?,
        };
        let key = NamesSource::crate_key(records, k)?;
        let scope = blaze_drive::key::crate_scope_name(&key);
        // A crate with no file among the members' outlines (a dependency) has no head tasks.
        // Judged by the files, not by the `CELLS` mark of the scope named here: by that mark,
        // `b`'s caller of `a::one` read `a` whole and missed `one`'s new head (lane EY,
        // engine_check_rechecks_the_callers_of_an_edited_signature).
        let from = self.subjects.partition_point(|one| one.prefix < prefix);
        if self.subjects.get(from).map_or(true, |one| one.prefix != prefix) {
            return Some(HeadAt::Dependency(scope));
        }
        // `g`: the listing's lists are the request heap's, `Listings`' own (kept for the call's
        // shape, which the head tasks and the stretches share: engine_heads_once.rs `one_head`).
        let _ = g;
        if let Ok(at) = self.filled.binary_search_by_key(&prefix, |(p, _)| *p) {
            if let Some(&(_, listing)) = self.filled.as_slice().get(at) {
                return Some(match listing {
                    Ok(listing) => listing.place(id, scope),
                    Err(why) => HeadAt::Unlisted { scope, why },
                });
            }
        }
        let Some(one) = self.over.records(k).filter(|one| one.key == key) else {
            if let Err(at) = self.filled.binary_search_by_key(&prefix, |(p, _)| *p) {
                let owner = self.filled.get().1;
                with alloc = owner { self.filled.insert_shift(at, (prefix, Err(ListingError::Said(OVER_NOT_RECORDS)))); }
            }
            return Some(HeadAt::Unlisted { scope, why: ListingError::Said(OVER_NOT_RECORDS) });
        };
        // Fast path: if this crate's listing is already cached in `Listings` (e.g. built during
        // `crate_setup`), store it in `self.filled` and place via one binary search instead of
        // running `place_direct_file` (4 BLAKE3 hashes + `ItemsRecord`/`FileItemsView` lookups).
        let digest = match self.body_indexes {
            Some((subjects, _)) => subjects.digest(prefix),
            None => subjects_digest(self.subjects, prefix),
        };
        let at = ListingKey { krate: key.0.0, subjects: digest.0 };
        if let Some(listing) = self.listings.get_cached(at) {
            if let Err(at) = self.filled.binary_search_by_key(&prefix, |(p, _)| *p) {
                let owner = self.filled.get().1;
                with alloc = owner { self.filled.insert_shift(at, (prefix, Ok(listing))); }
            }
            return Some(listing.place(id, scope));
        }
        // O(1) direct placement for normal file items (`At::File(file)`): skips building or
        // reading the whole-crate `BLZLSTJ` listing on single-body edits.
        if let Some(placed) = self.place_direct_file(records, k, prefix, id) {
            return Some(placed);
        }
        // Heads registers member inputs before dispatch. BodiesLoad resolves a
        // deferred Standing input against the same NamesKeys as the by-need
        // loader. Never publish a placeholder or choose a key by arrival order.
        let registered = if self.body_indexes.is_some() {
            records.content_id(k)
                .ok_or("missing CrateScope input for a body's head listing")
                .and_then(|id| self.listings.record_scope_key(key, Key(id)))
                .map_err(ListingError::Said)
        } else {
            Ok(())
        };
        let listing = registered.and_then(|()| self.listings.listing_with_cx(None, records, &one, k, at, self.subjects));
        // Linear in the crates this reader asked of (a scope's crates, once each).
        if let Err(at) = self.filled.binary_search_by_key(&prefix, |(p, _)| *p) {
            let owner = self.filled.get().1;
            with alloc = owner { self.filled.insert_shift(at, (prefix, listing)); }
        }
        Some(match listing {
            Ok(listing) => listing.place(id, scope),
            Err(why) => HeadAt::Unlisted { scope, why },
        })
    }

    /// O(1) direct file-item head placement for non-macro items (`At::File(file)`): computes the
    /// exact `(entry, cell, slot)` from that single file's `FileItemsView` and `ItemsRecord`
    /// without building or reading the whole-crate `BLZLSTJ` listing. Returns `None` for
    /// macro-expanded items (`At::Expansion`), impl methods (`Want::MemberFn`), plants,
    /// uncovered/unlisted heads, or any ambiguity — all of which fall through to [`Listings::listing`].
    fn place_direct_file<'n>(&self, records: &'n Records<'n>, k: usize, prefix: [u8; 8], id: &CellId) -> Option<HeadAt>
    where
        's: 'n,
    {
        if self.listings.plant != ListingsPlant::Rule {
            return None;
        }
        if id.of.kind != Kind::Signature || id.of.subject.0.get(16..32) != Some([0u8; 16].as_slice()) {
            return None;
        }
        let items = records.items_record(k)?;
        let mut first = [0u8; 16];
        first.copy_from_slice(id.of.subject.0.get(..16)?);
        let blaze_scope::items_record::ItemPrefix::One(idx) = items.find_item_prefix(&first) else {
            return None;
        };
        let row = items.identity_at(idx).ok().flatten()?;
        let At::File(file) = row.at? else {
            return None;
        };
        let want = by_origin::kind_of_lib(records, row.key).and_then(|kind| by_origin::item_want(records, kind)).ok()?;
        if head_cell_id(want).of != id.of {
            return None;
        }
        let from = self.subjects.partition_point(|one| one.prefix < prefix);
        let tail = self.subjects.get(from..)?;
        let len = tail.iter().take_while(|one| one.prefix == prefix).count();
        let mine = tail.get(..len)?;
        let at = mine.binary_search_by_key(&file, |one| one.file).ok()?;
        let subject = mine.get(at)?;
        let _edition = NamesSource::edition_of(records, k)?;
        let current = records.current_file(k, file)?;
        let view = current.view;
        let top = row.outline;
        let (cover, written) = if let Some(cover) = covering_entry_view(view, top) {
            (cover, None)
        } else if let Some(cover) = holding_entry_view(view, top) {
            let from_entry = top.0.checked_sub(cover.0)?;
            (cover, Some(Written { steps: ContentId::of(IN_A_BODY_DOMAIN, b""), from_entry }))
        } else {
            return None;
        };
        let chain = crate::signature::stored_chain(view, cover);
        let entry = subject.signature_file.entry_from_chain(chain);
        let name = NamesSource::name_of(records, row.key).unwrap_or("");
        let cell = head_cell_written(want, row.module, name, None, written, WHOLE);
        Some(HeadAt::Cell { cell: CellId { of: entry, cell }, file: subject.slot })
    }
}

/// Mirrors `signature.rs` `own_head` for direct `FileItemsView` placement.
const fn own_head_kind(kind: blaze_surface::ItemKind) -> bool {
    matches!(
        kind,
        blaze_surface::ItemKind::Function
            | blaze_surface::ItemKind::Const
            | blaze_surface::ItemKind::Static
            | blaze_surface::ItemKind::Struct
            | blaze_surface::ItemKind::Enum
            | blaze_surface::ItemKind::Union
            | blaze_surface::ItemKind::Trait
            | blaze_surface::ItemKind::TraitAlias
            | blaze_surface::ItemKind::Impl
            | blaze_surface::ItemKind::TypeAlias
    )
}

/// Mirrors `signature.rs` `in_modules_only` directly over a serialized `FileItemsView`.
fn in_modules_only_view(view: blaze_surface::FileItemsView<'_>, item: &blaze_surface::Item) -> bool {
    let mut parent = item.parent;
    while let Some(at) = parent {
        let Some(up) = view.item(at) else { return false };
        if up.kind() != blaze_surface::ItemKind::Module {
            return false;
        }
        parent = up.parent;
    }
    true
}

/// Mirrors `signature.rs` `is_signature_entry` directly over a serialized `FileItemsView`.
fn is_signature_entry_view(view: blaze_surface::FileItemsView<'_>, item: &blaze_surface::Item) -> bool {
    if let Some(parent) = item.parent {
        if let Some(up) = view.item(parent) {
            if item.kind() == blaze_surface::ItemKind::Function && up.kind() == blaze_surface::ItemKind::Impl {
                return in_modules_only_view(view, &up.item);
            }
        }
    }
    if own_head_kind(item.kind()) || matches!(item.kind(), blaze_surface::ItemKind::MacroCall | blaze_surface::ItemKind::ExternBlock) {
        return in_modules_only_view(view, item);
    }
    false
}

/// Mirrors `signature.rs` `covering_entry` directly over a serialized `FileItemsView`.
fn covering_entry_view(view: blaze_surface::FileItemsView<'_>, at: ItemIndex) -> Option<ItemIndex> {
    let entry = view.item(at)?;
    if is_signature_entry_view(view, &entry.item) {
        return Some(at);
    }
    let parent = entry.parent?;
    let up = view.item(parent)?;
    (matches!(up.kind(), blaze_surface::ItemKind::Trait | blaze_surface::ItemKind::Impl | blaze_surface::ItemKind::ExternBlock)
        && in_modules_only_view(view, &up.item))
        .then_some(parent)
}

/// Mirrors [`holding_entry`] directly over a serialized `FileItemsView`.
fn holding_entry_view(view: blaze_surface::FileItemsView<'_>, at: ItemIndex) -> Option<ItemIndex> {
    let mut parent = view.item(at)?.parent;
    for _ in 0..view.len() {
        let up = parent?;
        if let Some(cover) = covering_entry_view(view, up) {
            return Some(cover);
        }
        parent = view.item(up)?.parent;
    }
    None
}

/// How many crate listings one request's table holds (rule 18): one a (crate, unit view) the
/// request reads heads of. Tempo's workspace has about 700 crates, a few views each; past this
/// a reader's head is refused by [`LISTINGS_FULL`], never listed outside the table (rule 3).
pub(crate) const MOST_LISTINGS: usize = 1 << 16;

/// [`HeadAt::Unlisted`]'s words for a crate whose listing the full table could not take.
const LISTINGS_FULL: &str = "the request's table of crate listings is full, so this crate's heads were not listed (engine_heads.rs `MOST_LISTINGS`)";

/// [`HeadAt::Unlisted`]'s words for a crate whose two listings, made at once by two jobs under
/// one key, were not equal: two values under one key (rule 21), the key short of an input.
const LISTINGS_UNEQUAL: &str = "two listings of this crate's heads made under one key (its crate key and its member files) were not equal, so its key misses an input (engine_heads.rs `Listings::listing`)";

/// [`HeadAt::Unlisted`]'s words for a reader whose records name a crate first that is not its
/// own unit's (run_names.rs `names_records` opens a job's own crate at 0).
const NOT_OWN_FIRST: &str = "its records' first crate is not the unit its head tasks freeze under (engine_heads.rs `crate_setup`)";

/// [`HeadAt::Unlisted`]'s words for a crate whose listing, made now, did not open from its own
/// bytes: the form's encoder and opener disagree (engine_listing_record.rs), the engine's own
/// fault, named.
const LISTING_NOT_OPENED: &str = "its crate's head listing, made now, did not open from its own bytes (engine_listing_record.rs `encode_join`, `open_join`)";

/// The domain of the digest of a crate's member files ([`ListingKey::subjects`]).
const LISTING_SUBJECTS_DOMAIN: &str = "blaze-cli engine heads: a listing's member files 2";

/// One head of a crate's listing ([`Listing::heads`]): a [`HeadRow`] whose words are the
/// request heap's, so it outlives the records it was read from.
#[derive(Clone, Copy)]
pub(crate) struct ListedHead {
    entry: Name,
    cell: Cell,
    sig: Name,
    file: Name,
    want: Want,
    item: Cell,
    body_holds_items: bool,
    label: HeadLabel<'static>,
}

/// A crate's heads, opened from its join record ([`Listings::listing`]; engine_listing_record.rs
/// `open_join`, whether read or made now): what its head tasks freeze, by entry, and where every
/// reader places a read of one, by head name. Every list is the request heap's and sorted, so it
/// is read in place by any worker.
pub(crate) struct Listing {
    /// Each head by (entry, cell, head name), once each; equal keys keep the least by every
    /// field (rule 25: no order of the walk shows).
    heads: &'static [ListedHead],
    /// Indexes into `heads` sorted by (head name, entry, file, cell), one a head name: the
    /// least row of each, as `Owners` placed before.
    by_sig: blaze_own::cap::Vec<u32>,
    /// (head name, why no head task holds it), sorted, one a head name.
    unlisted: &'static [(Name, &'static str)],
    /// (entry, a call whose walk ends under it), sorted: the expansion records its task reads.
    calls: blaze_own::cap::Vec<(Name, blaze_id::ItemKey)>,
    /// Of every row, in order: two makes under one key are compared by it.
    digest: ContentId,
}

impl Listing {
    /// Where the head read `id` of this crate is read from (`scope`: the crate's names record).
    fn place(&self, id: &CellId, scope: Name) -> HeadAt {
        match self.by_sig.binary_search_by(|at| self.heads[bstd::int::idx(*at)].sig.cmp(&id.of)) {
            // The only part is the whole head (`WHOLE`, front2 head.rs `cell_id`).
            Ok(at) => {
                let head = &self.heads[bstd::int::idx(self.by_sig[at])];
                HeadAt::Cell { cell: CellId { of: head.entry, cell: head.cell }, file: head.file }
            }
            // A body's own item: its subject is the checker key's bytes (front2 head.rs
            // `signature_name`), byte 8 its `INNER` mark.
            Err(_) if id.of.subject.0[8] & blaze_id::ItemKey::INNER != 0 => HeadAt::OfTheBody(scope),
            Err(_) => match self.unlisted.binary_search_by_key(&id.of, |(sig, _)| *sig) {
                Ok(at) => HeadAt::Unlisted { scope, why: ListingError::Said(self.unlisted[at].1) },
                Err(_) => HeadAt::Unlisted { scope, why: ListingError::Said(NO_HEAD_ROW) },
            },
        }
    }

    /// The heads entry `entry`'s task freezes, by cell.
    fn of_entry(&self, entry: Name) -> &'static [ListedHead] {
        let heads = self.heads;
        let from = heads.partition_point(|one| one.entry < entry);
        let len = heads[from..].iter().take_while(|one| one.entry == entry).count();
        &heads[from..from + len]
    }

    /// The calls whose walk ends under entry `entry` (`CrateRow::Call`).
    fn calls_of(&self, entry: Name) -> &[(Name, blaze_id::ItemKey)] {
        let calls = self.calls.as_slice();
        let from = calls.partition_point(|(one, _)| *one < entry);
        let len = calls[from..].iter().take_while(|(one, _)| *one == entry).count();
        &calls[from..from + len]
    }

}

/// Copy all text out of the snapshot or slab before publishing the listing.
/// The numeric columns already belong to the request heap.
fn listing_of(joined: crate::engine_listing_record::Joined<'_, 'static>, g: Alloc<'static>) -> &'static Listing {
    let crate::engine_listing_record::Joined { rows, by_sig, digest } = joined;
    // Each label leaves the record in one exact-size allocation on the request heap.
    let keep = |text: &str| &*blaze_own::Box::leak_static(blaze_own::CloneIn::clone_in(text, g).into_boxed_str());
    let mut heads: Vec<ListedHead, Alloc<'static>> = Vec::with_capacity_in(rows.heads.len(), g);
    heads.extend(rows.heads.iter().map(|one| ListedHead {
        entry: one.entry,
        cell: one.cell,
        sig: one.sig,
        file: one.file,
        want: one.want,
        item: one.item,
        body_holds_items: one.body_holds_items,
        label: HeadLabel { want: Some(one.want), name: keep(one.name), member: one.member.map(keep), entry_name: keep(one.entry_name), by: one.by.map(|by| by.map(keep)) },
    }));
    let unlisted = Vec::from_iter_in(rows.unlisted.iter().map(|&(name, why)| (name, keep(why))), g).leak_static();
    let mut one: Vec<Listing, Alloc<'static>> = Vec::with_capacity_in(1, g);
    // The permanent listing takes the two request-heap columns in place. Neither
    // borrows record text. Keep both guarded until the last allocation succeeds.
    let (by_sig, _) = by_sig.into_inner().dismiss();
    let (calls, _) = rows.calls.into_inner().dismiss();
    one.push(Listing { heads: heads.leak_static(), by_sig, unlisted, calls, digest });
    let one: &'static [Listing] = one.leak_static();
    &one[0]
}

/// What a listing is kept under: the crate's key as the reader's unit views it (its prefix is
/// what every head name of it begins with) and the digest of the crate's member files the walk
/// was given (`Subjects`' rows of that prefix: the Heads stage and the impl tables make theirs
/// apart, so the files are part of the key, never assumed one list; rule 21). A key within ONE
/// request only: no text of the crate is in it ([`Listings`]' note), so no stored record is
/// put or read under it.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct ListingKey {
    krate: [u8; 32],
    subjects: [u8; 32],
}

pub(crate) type FirstByPrefix = blaze_hash::Map<u64, usize, blaze_hash::BuildKeyHasher, SharedAlloc<'static>>;

/// Bound to one immutable Bodies inventory. Heads and subsequent requests can
/// have different rows for the same prefix and must compute their own digest.
pub(crate) struct SubjectDigests<'s> {
    rows: &'s Subjects,
    slots: blaze_core::SharedMap<[u8; 8], std::sync::OnceLock<ContentId>, SharedAlloc<'static>>,
}

impl<'s> SubjectDigests<'s> {
    pub(crate) fn new(rows: &'s Subjects, alloc: SharedAlloc<'static>) -> Self {
        Self { rows, slots: blaze_core::SharedMap::new_in("engine.bodies: member file digests", alloc) }
    }

    fn digest(&self, prefix: [u8; 8]) -> ContentId {
        let slots = self.slots.pin();
        let slot = slots.get_or_insert(prefix, std::sync::OnceLock::new());
        *slot.get_or_init(|| subjects_digest(self.rows, prefix))
    }
}

/// The file index, logical slot and physical signature file of each row of crate `prefix`.
fn subjects_digest(subjects: &Subjects, prefix: [u8; 8]) -> ContentId {
    let from = subjects.partition_point(|one| one.prefix < prefix);
    let mut h = blaze_ids::Hasher::new(LISTING_SUBJECTS_DOMAIN);
    for one in subjects[from..].iter().take_while(|one| one.prefix == prefix) {
        h.part(&one.file.to_le_bytes());
        name_part(&mut h, one.slot);
        h.part(&one.signature_file.subject().0);
    }
    h.finish()
}

/// Whether a listing is the table's (the rule) or made at each ask (the control of the test
/// that a crate is listed once a request: engine_owners_once_tests.rs, rule 23).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ListingsPlant {
    Rule,
    /// Reconstruct the covering signature from the logical slot of a directory module.
    #[cfg(test)]
    SlotSignature,
    #[cfg(test)]
    WholeItemFile,
    #[cfg(test)]
    DropItemText(CellId),
    /// Drop a body-holding head task's own names read, so a first block impl can leave it stale.
    #[cfg(test)]
    DropOwnNames,
    /// Every ask makes its own listing and neither the table nor the store is asked or put to;
    /// a head task asks for its crate's listing at each of its tasks.
    PerAsk,
}

impl ListingsPlant {
    /// The plant's byte in a stored listing's key (engine_listing_record.rs `CrateFacts::plant`):
    /// each plant its own, so a planted run never reads the rule's records nor the rule a
    /// planted one's (one that names entries otherwise, `SlotSignature`, makes other rows).
    fn key_tag(self) -> u8 {
        match self {
            ListingsPlant::Rule => 0,
            #[cfg(test)]
            ListingsPlant::SlotSignature => 1,
            #[cfg(test)]
            ListingsPlant::WholeItemFile => 2,
            #[cfg(test)]
            ListingsPlant::DropItemText(_) => 3,
            #[cfg(test)]
            ListingsPlant::DropOwnNames => 4,
            ListingsPlant::PerAsk => 5,
        }
    }
}

/// The listings' counts (the profile's "head listings" line; floor: `made + read == crates`, and
/// after an edit that moves no file's facts `made == 0`).
#[derive(Clone, Copy, Default, Debug, PartialEq, Eq)]
pub(crate) struct ListingCounts {
    /// Listings the table holds: one a (crate, unit view, member files).
    pub(crate) crates: u32,
    /// Listings made: the crate walked ([`walk_crate`]) and its parts read or made and joined.
    pub(crate) made: u32,
    /// Listings read from their join record (none walked, no text read).
    pub(crate) read: u32,
    /// Files' parts made from their text ([`file_rows`]), and read from their records.
    pub(crate) parts_made: u32,
    pub(crate) parts_read: u32,
    /// Records found at their key that did not open: each made again, counted, and not put
    /// over. A store read that failed is no count: it is the listing's error (`ListingError`).
    pub(crate) damaged: u32,
    /// Listings and parts made with no store to read or put (no snapshot was handed, or the
    /// expansion directory gave no key): made, counted, never stored.
    pub(crate) unstored: u32,
    /// Listings and parts made while their records filed an error (front2 source.rs `Log`):
    /// made, counted, never stored (what was read is void, so is what was made of it).
    pub(crate) faulted: u32,
    /// Of every listing in the table, by key: its rows' digest, and of every join held, its
    /// bytes' digest. A digest of the SET this request asked: two requests that asked other
    /// crates (an edit's request asks only the units whose reads it places) differ here with
    /// no listing differing, so a restore is compared with a fresh build by [`Self::each`],
    /// key by key (rule 26), never by these.
    pub(crate) rows: ContentId,
    pub(crate) bytes: ContentId,
    /// Each listing in the table, by key, sorted ([`ListingsShown`]).
    pub(crate) each: ListingsShown,
    /// Seconds of a race: two jobs made one key at once, the two equal, the first kept.
    pub(crate) twice: u32,
    /// Seconds of a race whose listing was not equal (refused: [`LISTINGS_UNEQUAL`]).
    pub(crate) unequal: u32,
    /// Asks: one a reader's first place in a crate, one a crate's head setup.
    pub(crate) asks: u32,
    /// Asks refused because the table was full ([`MOST_LISTINGS`]).
    pub(crate) full: u32,
}

/// THE LISTINGS: each crate's listing of heads ([`Listing`]), request-wide and insert-only, in
/// the tree's concurrent map, its lists lent from the request heap (as [`HeadsOnce`]'s cells).
/// Every Heads job (a crate's setup, each split's `Owners`) and every Bodies stretch
/// (`Owners` in engine_bodies.rs and engine_seeds.rs) asks it, so the walk is made once a crate a
/// request where before it was made by every job and every stretch that placed a read in the
/// crate. Two jobs that make one key at once: the first is kept, the second, equal, is counted;
/// unequal is refused by name (rule 21). No lock is held: the map's own pins.
///
/// ONCE PER KEY OF ITS INPUTS (rules 51 and 77; engine_listing_record.rs, D149 piece I2). A
/// listing is a pure function of the crate's records and its member files' text facts; never
/// of an expansion's bytes ([`place_by_row`]). So it is kept as records: each member file's
/// PART (its rows, made from its text alone, [`file_rows`]) and the crate's JOIN (every part's
/// rows and the walk's own refusals, sorted), each under a key of everything it is a function
/// of (engine_listing_record.rs, THE KEY). An ask reads the join by its key FIRST, before any
/// walk: a one-body edit moves none of its inputs, so the crate's listing is one read. When the
/// join's key moved, the crate is walked ([`walk_crate`]: its items rows and expansion
/// directory, no text), and each file's part is read by its key or made from its text, so an
/// item added to one file makes that file's part alone; the join is made again. What is made
/// is opened from its own bytes, the path a read takes (rule 26), and put at answer commit
/// ([`HeadsStage::put_listings`]); every key read or put is named by the answer's root
/// ([`HeadsStage::listing_keys`]). A record found damaged at its key, or a store read that
/// failed, is made again, counted, and never put over; a listing made while its records filed
/// an error is never put (what was read is void).
///
/// [`ListingKey`] is NOT a stored key: it names the crate and its member files' paths only,
/// which is sound within one request (the records are fixed for it) and stale across two, so it
/// keys this request's table alone.
///
/// [`HeadsOnce`]: crate::engine_heads_once::HeadsOnce
pub(crate) struct Listings {
    heap: &'static blaze_own::Heap,
    plant: ListingsPlant,
    /// The committed records read by key; `None`: none was handed (every listing made and
    /// counted `unstored`).
    snapshot: Option<crate::store::SharedSnapshot>,
    /// The tool every stored listing's key holds (rule 52).
    tool: blaze_drive::Tool,
    lists: blaze_core::SharedMap<ListingKey, &'static Listing, SharedAlloc<'static>>,
    /// Each listing record this request read or made (`HeldKey::Record`) and each crate's
    /// `CrateScope` CAS key (`HeldKey::Scope`, avoiding O(bytes) BLAKE3 re-hashing of `over.items`
    /// and `over.names` in `join_key`).
    held: blaze_core::SharedMap<HeldKey, HeldVal, SharedAlloc<'static>>,
    /// Hot atomic counters isolated onto separate 128-byte cache lines ([`CachePadded`], rule 86)
    /// so 128 workers querying crate listings never false-share `asks` with adjacent fields.
    made: CachePadded<AtomicU32>,
    read: CachePadded<AtomicU32>,
    parts_made: CachePadded<AtomicU32>,
    parts_read: CachePadded<AtomicU32>,
    damaged: CachePadded<AtomicU32>,
    unstored: CachePadded<AtomicU32>,
    faulted: CachePadded<AtomicU32>,
    twice: CachePadded<AtomicU32>,
    unequal: CachePadded<AtomicU32>,
    asks: CachePadded<AtomicU32>,
    full: CachePadded<AtomicU32>,
    /// Immutable records shared by Heads, Bodies and the final answer writer.
    records: std::sync::OnceLock<crate::engine_heads_once::SliceSlab<u8>>,
}

/// Key inside [`Listings::held`]: either a listing record key or a crate scope CAS key.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum HeldKey {
    Record(Key),
    Scope(blaze_id::CrateItemKey),
}

/// Value inside [`Listings::held`].
#[derive(Clone, Copy)]
enum HeldVal {
    Record(Held),
    /// A raw record borrowed from the immutable snapshot. Only the answer root's
    /// key and (for a join) the statistics digest outlive the opening borrow.
    Mapped { join_digest: Option<ContentId> },
    Scope(Key),
}

/// A listing record this request holds ([`Listings::held`]): read from the store (named by the
/// root, not put) or made now (put at answer commit), a crate's join or a file's part.
#[derive(Clone, Copy)]
struct Held {
    bytes: crate::engine_heads_once::SliceRef,
    made: bool,
    join: bool,
}

/// What a listing record's key found ([`Listings::stored`]). A read that failed is not here: it
/// is a [`ListingError`], never a cue to make the listing again (rule 3).
enum Found<'s> {
    /// Only newly encoded or decompressed records need a slot in the slab.
    Bytes { data: &'s [u8], slot: Option<crate::engine_heads_once::SliceRef> },
    /// No record at the key: made and put.
    Absent,
    /// No store to read: made, not put.
    NoStore,
}

/// Why a crate's listing could not be had ([`Listings::listing`]): plain data (`Copy`), so a
/// reader's table of listings holds it and a head placed on it carries it ([`HeadAt::Unlisted`]).
#[derive(Clone, Copy, Debug)]
pub(crate) enum ListingError {
    /// The listing's own refusal, by its words (the table full, two values under one key, a head
    /// no row lists, its crate's records not those of the walk).
    Said(&'static str),
    /// The store snapshot refused the read of the listing record at `key`: the store's reason,
    /// mirrored as plain data (front_load.rs `store_refusal`).
    StoreRead { key: Key, why: blaze_scope::items_record::OpenRefusal },
    /// The listing record at `key` is a `BZR1` envelope that does not decode.
    Decode { key: Key, why: crate::store::record_codec::RecordCodecError },
}

impl ListingError {
    /// JANK, INTERIM: the words of a heads-stage step whose own error is words (`crate_setup`,
    /// `heads_of`: `Result<_, &'static str>`, as `OpenScopeRefused::message` is): `Said` as is, a
    /// store fault said once on `g`. Goes when those steps return a typed error.
    fn words(self, g: Alloc<'static>) -> &'static str {
        match self {
            ListingError::Said(said) => said,
            ListingError::StoreRead { .. } | ListingError::Decode { .. } => crate::engine_head_notes::leak(g, format_args!("{self}")),
        }
    }
}

impl From<&'static str> for ListingError {
    fn from(said: &'static str) -> ListingError {
        ListingError::Said(said)
    }
}

impl core::fmt::Display for ListingError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            ListingError::Said(said) => f.write_str(said),
            ListingError::StoreRead { key, why } => write!(f, "the store refused the read of the listing record {key:?}: {why:?} (engine_heads.rs `Listings::stored`)"),
            ListingError::Decode { key, why } => write!(f, "the listing record {key:?} does not decode: {why} (engine_heads.rs `Listings::stored`)"),
        }
    }
}

impl Listings {
    /// An empty table over the request's heap, reading listing records from `snapshot`.
    pub(crate) fn new(heap: &'static blaze_own::Heap, plant: ListingsPlant, snapshot: Option<crate::store::SharedSnapshot>, tool: blaze_drive::Tool) -> Listings {
        Listings {
            heap,
            plant,
            snapshot,
            tool,
            lists: blaze_core::SharedMap::new_in("engine.heads: each crate's listing once a request", heap.shared()),
            held: blaze_core::SharedMap::new_in("engine.heads: each listing record and crate scope key", heap.shared()),
            made: CachePadded::new(AtomicU32::new(0)),
            read: CachePadded::new(AtomicU32::new(0)),
            parts_made: CachePadded::new(AtomicU32::new(0)),
            parts_read: CachePadded::new(AtomicU32::new(0)),
            damaged: CachePadded::new(AtomicU32::new(0)),
            unstored: CachePadded::new(AtomicU32::new(0)),
            faulted: CachePadded::new(AtomicU32::new(0)),
            twice: CachePadded::new(AtomicU32::new(0)),
            unequal: CachePadded::new(AtomicU32::new(0)),
            asks: CachePadded::new(AtomicU32::new(0)),
            full: CachePadded::new(AtomicU32::new(0)),
            records: std::sync::OnceLock::new(),
        }
    }

    fn keep_bytes(&self, bytes: Vec<u8, SharedAlloc<'static>>) -> Result<crate::engine_heads_once::SliceRef, &'static str> {
        let hint = bytes.as_ptr().addr().widen_to::<u64>() >> 6;
        self.records.get_or_init(|| crate::engine_heads_once::SliceSlab::new(self.heap.shared()))
            .push_vec(hint, bytes).ok_or("the head listing byte slab is full")
    }

    fn bytes(&self, at: crate::engine_heads_once::SliceRef) -> &[u8] {
        self.records.get_or_init(|| crate::engine_heads_once::SliceSlab::new(self.heap.shared())).get(at)
    }

    /// Records crate `key`'s `CrateScope` CAS key (`Input::at`) so [`Self::list_crate`] can
    /// derive `join_key` in O(1) without re-hashing raw `items` and `names` section bytes.
    fn record_scope_key(&self, key: blaze_id::CrateItemKey, at: Key) -> Result<(), &'static str> {
        if at == Key::default() {
            return Err("unresolved CrateScope input for a head listing");
        }
        match self.held.pin().try_insert(HeldKey::Scope(key), HeldVal::Scope(at)) {
            Ok(_) => Ok(()),
            Err(occupied) if matches!(occupied.current, HeldVal::Scope(prior) if *prior == at) => Ok(()),
            Err(_) => Err("two different CrateScope inputs for one crate's head listing"),
        }
    }

    /// Returns crate `key`'s listing if already cached in this request's table, with zero disk
    /// I/O and zero crate walk. Returns `None` under [`ListingsPlant::PerAsk`].
    fn get_cached(&self, at: ListingKey) -> Option<&'static Listing> {
        if self.plant == ListingsPlant::PerAsk {
            return None;
        }
        self.lists.pin().get(&at).copied()
    }

    /// The record at `key`: one this request holds, else the store's (transparently decoding a
    /// `BZR1` envelope when compressed), borrowed from the snapshot or the slab. Only "not there"
    /// is [`Found::Absent`]; a read the store refused, or an envelope that does not decode, is the
    /// error by key and reason (making the listing again over it would be a fallback, rule 3).
    fn stored(&self, key: Key) -> Result<Found<'_>, ListingError> {
        if let Some(HeldVal::Record(Held { bytes, .. })) = self.held.pin().get(&HeldKey::Record(key)).copied() {
            return Ok(Found::Bytes { data: self.bytes(bytes), slot: Some(bytes) });
        }
        let Some(snapshot) = self.snapshot.as_ref() else { return Ok(Found::NoStore) };
        match snapshot.get(key) {
            Ok(Some(bytes)) => {
                let raw = crate::store::record_codec::decode_if_envelope_in(
                    bytes,
                    crate::store::record_codec::DEFAULT_MAX_DECODED_BYTES,
                    self.heap.shared(),
                ).map_err(|why| ListingError::Decode { key, why })?;
                match raw {
                    crate::store::record_codec::Decoded::Borrowed(data) => Ok(Found::Bytes { data, slot: None }),
                    crate::store::record_codec::Decoded::Owned(bytes) => {
                        let slot = self.keep_bytes(bytes)?;
                        Ok(Found::Bytes { data: self.bytes(slot), slot: Some(slot) })
                    }
                }
            }
            Ok(None) => Ok(Found::Absent),
            Err(why) => Err(ListingError::StoreRead { key, why: crate::front_load::store_refusal(key, why) }),
        }
    }

    /// Register only records that opened successfully. Two mapped reads of a key
    /// necessarily refer to the same immutable snapshot owned by this table.
    fn hold_read(&self, key: Key, data: &[u8], slot: Option<crate::engine_heads_once::SliceRef>, join: bool) -> Result<(), &'static str> {
        if let Some(slot) = slot {
            return self.hold(key, slot, false, join);
        }
        let join_digest = join.then(|| listing_record::bytes_digest(data));
        match self.held.pin().try_insert(HeldKey::Record(key), HeldVal::Mapped { join_digest }) {
            Ok(_) => Ok(()),
            Err(occupied) if matches!(occupied.current, HeldVal::Mapped { join_digest: prior } if *prior == join_digest) => Ok(()),
            Err(_) => {
                self.unequal.fetch_add(1, Ordering::Relaxed);
                Err(LISTINGS_UNEQUAL)
            }
        }
    }

    /// `bytes` held under `key` (read, or `made` now and put at answer commit). Two makes of one key
    /// that are not equal are two values under one key (rule 21): refused by name.
    fn hold(&self, key: Key, bytes: crate::engine_heads_once::SliceRef, made: bool, join: bool) -> Result<(), &'static str> {
        match self.held.pin().try_insert(HeldKey::Record(key), HeldVal::Record(Held { bytes, made, join })) {
            Ok(_) => Ok(()),
            Err(occupied) if matches!(occupied.current, HeldVal::Record(held) if self.bytes(held.bytes) == self.bytes(bytes)) => Ok(()),
            Err(_) => {
                self.unequal.fetch_add(1, Ordering::Relaxed);
                Err(LISTINGS_UNEQUAL)
            }
        }
    }

    /// The errors crate `records` filed so far (front2 source.rs `Log`): a make that files one
    /// is never stored.
    fn filed<'n>(records: &'n Records<'n>) -> usize {
        records.errors().len().saturating_add(usize::try_from(records.log().dropped()).unwrap_or(usize::MAX))
    }

    /// Crate `k` of `records`' listing (`key`: its key there; `over`: its records, whose items,
    /// names and expansion directory the walk reads), from the table, from its join record, or
    /// made now; `Err`: why none (rule 3).
    fn listing<'n>(&self, records: &'n Records<'n>, over: &crate::front_load::CrateRecords<'n>, k: usize, key: blaze_id::CrateItemKey, subjects: &Subjects) -> Result<&'static Listing, ListingError> {
        let at = ListingKey { krate: key.0.0, subjects: subjects_digest(subjects, key.prefix()).0 };
        self.listing_with_cx(None, records, over, k, at, subjects)
    }

    /// Same as [`Self::listing`], parallelizing per-file part building across `cx`'s worker pool
    /// when `cx` is provided and the crate has at least 8 files to list.
    fn listing_with_cx<'n>(
        &self,
        cx: Option<&Cx>,
        records: &'n Records<'n>,
        over: &crate::front_load::CrateRecords<'n>,
        k: usize,
        at: ListingKey,
        subjects: &Subjects,
    ) -> Result<&'static Listing, ListingError> {
        self.asks.fetch_add(1, Ordering::Relaxed);
        let key = blaze_id::CrateItemKey(ContentId(at.krate));
        if self.plant != ListingsPlant::PerAsk {
            if let Some(found) = self.lists.pin().get(&at).copied() {
                return Ok(found);
            }
        }
        let made = self.list_crate(cx, records, over, k, key, subjects);
        if let Some(why) = crate::engine_head_notes::source_failure(records, self.heap.alloc()) {
            return Err(ListingError::Said(why));
        }
        let made = made?;
        if self.plant == ListingsPlant::PerAsk {
            return Ok(made);
        }
        let lists = self.lists.pin();
        if lists.len() >= MOST_LISTINGS {
            self.full.fetch_add(1, Ordering::Relaxed);
            return Err(ListingError::Said(LISTINGS_FULL));
        }
        match lists.try_insert(at, made) {
            Ok(_) => Ok(made),
            Err(occupied) => {
                let held: &'static Listing = *occupied.current;
                match held.digest == made.digest {
                    true => {
                        self.twice.fetch_add(1, Ordering::Relaxed);
                        Ok(held)
                    }
                    false => {
                        self.unequal.fetch_add(1, Ordering::Relaxed);
                        Err(ListingError::Said(LISTINGS_UNEQUAL))
                    }
                }
            }
        }
    }

    /// Crate `k`'s listing: its join read by key, or the crate walked, each file's part read by
    /// key or made from its text, and the parts joined (engine_listing_record.rs). Opened from
    /// bytes on either path, so a listing read is a listing made (rule 26).
    fn list_crate<'n>(
        &self,
        cx: Option<&Cx>,
        records: &'n Records<'n>,
        over: &crate::front_load::CrateRecords<'n>,
        k: usize,
        key: blaze_id::CrateItemKey,
        subjects: &Subjects,
    ) -> Result<&'static Listing, ListingError> {
        let g = self.heap.alloc();
        let prefix = key.prefix();
        let edition = records.edition_of(k).map(|syntax| crate::work::FileEdition {
            syntax,
            blaze: records.blaze_edition(k),
        });
        let krate = listing_record::CrateFacts { tool: self.tool, krate: key.0, edition: edition.map(|one| one.byte()), plant: self.plant.key_tag() };
        let from = subjects.partition_point(|one| one.prefix < prefix);
        let mine = &subjects[from..from + subjects[from..].iter().take_while(|one| one.prefix == prefix).count()];
        let items = records.items_record(k);
        let mut files: Scratch<'static, listing_record::FileFacts> = with alloc = g { Scratch::with_capacity(mine.len()) };
        with alloc = g { files.extend_from_iter(mine.iter().map(|one| file_facts(items, one))); }
        // The plant that takes the table away takes the store too (its control counts makes).
        let stores = self.plant != ListingsPlant::PerAsk;
        let join_key = match listing_record::directory_digest(&over.expansions) {
            Ok(directory) if stores => {
                let Some(HeldVal::Scope(at)) = self.held.pin().get(&HeldKey::Scope(key)).copied() else {
                    return Err(ListingError::Said("missing CrateScope input for a head listing"));
                };
                Some(listing_record::join_key(&listing_record::JoinKey {
                    krate,
                    items: at.0,
                    names: at.0,
                    directory,
                    files: &files,
                }))
            }
            Ok(_) => None,
            // No key without the directory's rows: made, and never stored.
            Err(_) => {
                self.unstored.fetch_add(1, Ordering::Relaxed);
                None
            }
        };
        // READ FIRST: a join at its key is the listing; no walk, no text.
        let mut put_join = join_key.is_some();
        if let Some(at) = join_key {
            match self.stored(at)? {
                Found::Bytes { data, slot } => match listing_record::open_join(data, listing_record::Check::Store, g) {
                    Ok(joined) => {
                        self.hold_read(at, data, slot, true)?;
                        self.read.fetch_add(1, Ordering::Relaxed);
                        return Ok(listing_of(joined, self.heap.alloc()));
                    }
                    Err(_) => {
                        self.damaged.fetch_add(1, Ordering::Relaxed);
                        put_join = false;
                    }
                },
                Found::Absent => {}
                Found::NoStore => {
                    self.unstored.fetch_add(1, Ordering::Relaxed);
                    put_join = false;
                }
            }
        }
        // MADE: the walk (no text), then each file's part (parallelized when `walked.files.len() >= 8`).
        let before = Self::filed(records);
        let walked = with alloc = g { walk_crate(records, &over.expansions, k) };
        let mut all = listing_record::Rows::new(g);
        with alloc = g { all.unlisted.extend_from_slice(&walked.unlisted); }
        if cx.is_some() && walked.files.len() >= 8 {
            struct PendingPart<'n, 's> {
                slot: usize,
                subject: &'s Subject,
                text: Option<&'n str>,
                heads: &'s [(u32, listing_record::PlacedHead<'n>)],
                module_paths: Vec<Option<&'n str>, SharedAlloc<'static>>,
                calls: &'s [(u32, listing_record::PlacedCall)],
                key: Option<Key>,
                faulted: bool,
            }
            let shared = self.heap.shared();
            let mut file_slots = with alloc = g { Scratch::with_capacity(walked.files.len()) };
            let mut pending: Vec<PendingPart<'n, '_>, SharedAlloc<'static>> = Vec::new_in(shared);
            for file in walked.files.iter().copied() {
                let Ok(at) = mine.binary_search_by_key(&file, |one| one.file) else { continue };
                let subject = &mine[at];
                let heads = &walked.placed[walked.placed.partition_point(|one| one.0 < file)..walked.placed.partition_point(|one| one.0 <= file)];
                let calls = &walked.calls[walked.calls.partition_point(|one| one.0 < file)..walked.calls.partition_point(|one| one.0 <= file)];
                let mut placed: Scratch<'static, listing_record::PlacedHead<'n>> = with alloc = g { Scratch::with_capacity(heads.len()) };
                with alloc = g { placed.extend_from_iter(heads.iter().map(|(_, one)| *one)); }
                let mut called: Scratch<'static, listing_record::PlacedCall> = with alloc = g { Scratch::with_capacity(calls.len()) };
                with alloc = g { called.extend_from_iter(calls.iter().map(|(_, one)| *one)); }
                let part_key = join_key.map(|_| listing_record::part_key(&listing_record::PartKey { krate, file: files[at], heads: &placed, calls: &called }));
                let slot = file_slots.len();
                let mut queued_key: Option<Option<Key>> = None;
                let stored = match part_key {
                    Some(at) => Some((at, self.stored(at)?)),
                    None => None,
                };
                match stored {
                    Some((at, Found::Bytes { data, slot })) => match listing_record::open_part(data, g) {
                        Ok(rows) => {
                            self.hold_read(at, data, slot, false)?;
                            self.parts_read.fetch_add(1, Ordering::Relaxed);
                            with alloc = g { file_slots.push(Some(rows)); }
                        }
                        Err(_) => {
                            self.damaged.fetch_add(1, Ordering::Relaxed);
                            with alloc = g { file_slots.push(None); }
                            queued_key = Some(None);
                        }
                    },
                    Some((at, Found::Absent)) => {
                        with alloc = g { file_slots.push(None); }
                        queued_key = Some(Some(at));
                    }
                    Some((_, Found::NoStore)) => {
                        self.unstored.fetch_add(1, Ordering::Relaxed);
                        with alloc = g { file_slots.push(None); }
                        queued_key = Some(None);
                    }
                    None => {
                        with alloc = g { file_slots.push(None); }
                        queued_key = Some(None);
                    }
                }
                if let Some(key) = queued_key {
                    let file_before = Self::filed(records);
                    let text = NamesSource::file_text(records, k, subject.file);
                    let mut module_paths: Vec<Option<&'n str>, SharedAlloc<'static>> = Vec::with_capacity_in(heads.len(), shared);
                    if text.is_some() && edition.is_some() {
                        for &(_, one) in heads.iter() {
                            module_paths.push(NamesSource::module_path(records, one.module));
                        }
                    }
                    let faulted = Self::filed(records) > file_before;
                    pending.push(PendingPart { slot, subject, text, heads, module_paths, calls, key, faulted });
                }
            }
            if let Some(cx) = cx.filter(|_| pending.len() >= 2) {
                let plant = self.plant;
                let heap = self.heap;
                let pending_slice = pending.as_slice();
                let next = CachePadded::new(AtomicUsize::new(0));
                let next_ref = &next;
                let mut built: Vec<bstd::sync::PublishOnce<Result<crate::engine_heads_once::SliceRef, &'static str>>, SharedAlloc<'static>> = Vec::with_capacity_in(pending_slice.len(), shared);
                for _ in 0..pending_slice.len() {
                    built.push(bstd::sync::PublishOnce::new());
                }
                let built_slice = built.as_slice();
                let duplicate = core::sync::atomic::AtomicBool::new(false);
                let duplicate_ref = &duplicate;
                let run_one = |idx: usize| {
                    let Some(part) = pending_slice.get(idx) else { return };
                    let wg = heap.alloc();
                    let bytes = encode_part_pure(
                        part.text,
                        edition,
                        part.subject,
                        part.heads,
                        part.module_paths.as_slice(),
                        part.calls,
                        plant,
                        wg,
                        shared,
                    );
                    if built_slice.get(idx).map_or(true, |slot| slot.set(self.keep_bytes(bytes)).is_err()) {
                        duplicate_ref.store(true, Ordering::Relaxed);
                    }
                };
                let workers = usize::try_from(cx.workers()).unwrap_or(1).max(1);
                let helpers = workers.saturating_sub(1).min(pending_slice.len().saturating_sub(1));
                let scope = cx.scope();
                let mut handles = Vec::with_capacity_in(helpers, g);
                for _ in 0..helpers {
                    handles.push(scope.may_overlap("engine heads list part", 4 << 20, move |_cx: &Cx| {
                        loop {
                            let idx = next_ref.fetch_add(1, Ordering::Relaxed);
                            if idx >= pending_slice.len() {
                                break;
                            }
                            run_one(idx);
                        }
                        Ok::<(), Infallible>(())
                    }));
                }
                loop {
                    let idx = next_ref.fetch_add(1, Ordering::Relaxed);
                    if idx >= pending_slice.len() {
                        break;
                    }
                    run_one(idx);
                }
                let mut pool_failed = false;
                for handle in handles.into_iter() {
                    if handle.join(cx).is_err() {
                        pool_failed = true;
                    }
                }
                if scope.join(cx).is_err() || pool_failed {
                    return Err(ListingError::Said("parallel file-part listing worker failed (engine_heads.rs `Listings::list_crate`)"));
                }
                if duplicate.load(Ordering::Relaxed) {
                    return Err(ListingError::Said("invalid or duplicate head listing assignment"));
                }
                for (idx, part) in pending.iter().enumerate() {
                    let Some(bytes) = built_slice.get(idx).and_then(|s| s.get().copied()) else {
                        return Err(ListingError::Said("parallel file-part listing missed an encoded part (engine_heads.rs `Listings::list_crate`)"));
                    };
                    let bytes = bytes?;
                    let opened = listing_record::open_part(self.bytes(bytes), g).map_err(|_| LISTING_NOT_OPENED)?;
                    self.parts_made.fetch_add(1, Ordering::Relaxed);
                    match part.key {
                        Some(_) if part.faulted => {
                            self.faulted.fetch_add(1, Ordering::Relaxed);
                        }
                        Some(at) => self.hold(at, bytes, true, false)?,
                        None => {}
                    }
                    if let Some(slot) = file_slots.get_mut(part.slot) {
                        *slot = Some(opened);
                    }
                }
            } else {
                for part in pending.iter() {
                    let bytes = self.keep_bytes(encode_part_pure(part.text, edition, part.subject, part.heads, part.module_paths.as_slice(), part.calls, self.plant, g, shared))?;
                    let opened = listing_record::open_part(self.bytes(bytes), g).map_err(|_| LISTING_NOT_OPENED)?;
                    self.parts_made.fetch_add(1, Ordering::Relaxed);
                    match part.key {
                        Some(_) if part.faulted => {
                            self.faulted.fetch_add(1, Ordering::Relaxed);
                        }
                        Some(at) => self.hold(at, bytes, true, false)?,
                        None => {}
                    }
                    if let Some(slot) = file_slots.get_mut(part.slot) {
                        *slot = Some(opened);
                    }
                }
            }
            for rows in file_slots.into_iter().flatten() {
                with alloc = g { all.append(&rows); }
            }
        } else {
            for file in walked.files.iter().copied() {
                // A file no member row holds lists nothing (its heads are a dependency's).
                let Ok(at) = mine.binary_search_by_key(&file, |one| one.file) else { continue };
                let subject = &mine[at];
                let heads = &walked.placed[walked.placed.partition_point(|one| one.0 < file)..walked.placed.partition_point(|one| one.0 <= file)];
                let calls = &walked.calls[walked.calls.partition_point(|one| one.0 < file)..walked.calls.partition_point(|one| one.0 <= file)];
                let mut placed: Scratch<'static, listing_record::PlacedHead<'n>> = with alloc = g { Scratch::with_capacity(heads.len()) };
                with alloc = g { placed.extend_from_iter(heads.iter().map(|(_, one)| *one)); }
                let mut called: Scratch<'static, listing_record::PlacedCall> = with alloc = g { Scratch::with_capacity(calls.len()) };
                with alloc = g { called.extend_from_iter(calls.iter().map(|(_, one)| *one)); }
                let part_key = join_key.map(|_| listing_record::part_key(&listing_record::PartKey { krate, file: files[at], heads: &placed, calls: &called }));
                let stored = match part_key {
                    Some(at) => Some((at, self.stored(at)?)),
                    None => None,
                };
                let rows = match stored {
                    Some((at, Found::Bytes { data, slot })) => match listing_record::open_part(data, g) {
                        Ok(rows) => {
                            self.hold_read(at, data, slot, false)?;
                            self.parts_read.fetch_add(1, Ordering::Relaxed);
                            rows
                        }
                        Err(_) => {
                            self.damaged.fetch_add(1, Ordering::Relaxed);
                            self.make_part(records, k, subject, edition, heads, calls, None)?
                        }
                    },
                    Some((at, Found::Absent)) => self.make_part(records, k, subject, edition, heads, calls, Some(at))?,
                    Some((_, Found::NoStore)) => {
                        self.unstored.fetch_add(1, Ordering::Relaxed);
                        self.make_part(records, k, subject, edition, heads, calls, None)?
                    }
                    None => self.make_part(records, k, subject, edition, heads, calls, None)?,
                };
                with alloc = g { all.append(&rows); }
            }
        }
        let joined = listing_record::join(all, g);
        let mut bytes = Vec::new_in(self.heap.shared());
        listing_record::encode_join(&joined, &mut bytes);
        let bytes = self.keep_bytes(bytes)?;
        let open_check = if cfg!(test) { listing_record::Check::Full } else { listing_record::Check::Store };
        let joined = listing_record::open_join(self.bytes(bytes), open_check, g).map_err(|_| LISTING_NOT_OPENED)?;
        self.made.fetch_add(1, Ordering::Relaxed);
        if Self::filed(records) > before {
            self.faulted.fetch_add(1, Ordering::Relaxed);
            put_join = false;
        }
        if let Some(at) = join_key.filter(|_| put_join) {
            self.hold(at, bytes, true, true)?;
        }
        Ok(listing_of(joined, self.heap.alloc()))
    }

    /// File `subject`'s part, made from its text ([`file_rows`]) and opened from its own bytes;
    /// held under `key` to be put, unless its make filed an error in `records`' log.
    #[expect(clippy::too_many_arguments, reason = "a part's inputs: each one of its key's")]
    fn make_part<'n>(
        &self,
        records: &'n Records<'n>,
        k: usize,
        subject: &Subject,
        edition: Option<crate::work::FileEdition>,
        heads: &[(u32, listing_record::PlacedHead<'n>)],
        calls: &[(u32, listing_record::PlacedCall)],
        key: Option<Key>,
    ) -> Result<listing_record::Rows<'_, 'static>, &'static str> {
        let g = self.heap.alloc();
        let before = Self::filed(records);
        let mut rows: listing_record::Rows<'n, 'static> = listing_record::Rows::new(g);
        file_rows(records, k, subject, edition, heads, calls, self.plant, g, &mut |row| {
            with alloc = g { row.append_to(&mut rows); }
        });
        let mut bytes = Vec::new_in(self.heap.shared());
        listing_record::encode_part(&rows, &mut bytes);
        let bytes = self.keep_bytes(bytes)?;
        let opened = listing_record::open_part(self.bytes(bytes), g).map_err(|_| LISTING_NOT_OPENED)?;
        self.parts_made.fetch_add(1, Ordering::Relaxed);
        match key {
            Some(_) if Self::filed(records) > before => {
                self.faulted.fetch_add(1, Ordering::Relaxed);
            }
            Some(at) => self.hold(at, bytes, true, false)?,
            None => {}
        }
        Ok(opened)
    }

    /// The answer writer visits every made record once, in key order.
    fn put_made(&self, cx: &Cx, store: &mut dyn crate::store::Store<'_>, ledger: &mut crate::engine_store::Ledger, stage: Stage) -> Result<u32, CliError> {
        let g = self.heap.alloc();
        let mut puts: Scratch<'static, (Key, &[u8])> = with alloc = g { Scratch::new() };
        with alloc = g { puts.extend_from_iter(self.held.pin().iter().filter_map(|(key, val)| match (key, val) {
            (HeldKey::Record(key), HeldVal::Record(Held { bytes, made: true, .. })) => Some((*key, self.bytes(*bytes))),
            (HeldKey::Scope(_), _) | (HeldKey::Record(_), HeldVal::Record(Held { made: false, .. }) | HeldVal::Mapped { .. } | HeldVal::Scope(_)) => None,
        })); }
        puts.sort_unstable_by_key(|(key, _)| *key);
        for (key, bytes) in puts.iter() {
            let encoded = crate::store::record_codec::encode_selective_in(
                bytes,
                crate::store::record_codec::DEFAULT_MAX_DECODED_BYTES,
                g,
            )
            .map_err(|_| CliError::Text { what: "a crate head listing record could not be compressed into BZR1 (engine_heads.rs `Listings::put_made`)" })?;
            let stored = encoded.as_slice();
            ledger.put(stage, *key, &[stored], 0);
            store.put(cx, *key, stored)?;
        }
        Ok(u32::try_from(puts.len()).unwrap_or(u32::MAX))
    }

    /// The keys of every listing record this request read, or made and put, sorted: what the
    /// answer's root names, so each lives while the answer does and the next command reads it.
    fn keys(&self, g: Alloc<'static>) -> Scratch<'static, Key> {
        with alloc = g {
            let mut keys = Scratch::with_capacity(self.held.len());
            keys.extend_from_iter(self.held.pin().iter().filter_map(|(key, val)| match (key, val) {
                (HeldKey::Record(key), HeldVal::Record(_) | HeldVal::Mapped { .. }) => Some(*key),
                (HeldKey::Scope(_), _) | (HeldKey::Record(_), HeldVal::Scope(_)) => None,
            }));
            keys.sort_unstable();
            keys
        }
    }

    /// The counts as they stand.
    pub(crate) fn counts(&self) -> ListingCounts {
        let g = self.heap.alloc();
        let mut lists: Scratch<'static, ([u8; 32], [u8; 32], ContentId)> = with alloc = g { Scratch::with_capacity(self.lists.len()) };
        with alloc = g { lists.extend_from_iter(self.lists.pin().iter().map(|(key, listing)| (key.krate, key.subjects, listing.digest))); }
        lists.sort_unstable();
        let mut rows = blaze_ids::Hasher::new(LISTINGS_ROWS_DOMAIN);
        let mut each = ListingsShown::default();
        for (krate, subjects, digest) in lists.iter() {
            rows.update(krate).update(subjects).update(&digest.0);
            each.push(ContentId(*krate), ContentId(*subjects), *digest);
        }
        let mut joins: Scratch<'static, (Key, ContentId)> = with alloc = g { Scratch::new() };
        with alloc = g { joins.extend_from_iter(self.held.pin().iter().filter_map(|(key, val)| match (key, val) {
            (HeldKey::Record(key), HeldVal::Record(held)) if held.join => Some((*key, listing_record::bytes_digest(self.bytes(held.bytes)))),
            (HeldKey::Record(key), HeldVal::Mapped { join_digest: Some(digest) }) => Some((*key, *digest)),
            (HeldKey::Scope(_), _) | (HeldKey::Record(_), HeldVal::Record(_) | HeldVal::Mapped { join_digest: None } | HeldVal::Scope(_)) => None,
        })); }
        joins.sort_unstable_by_key(|(key, _)| *key);
        let mut bytes = blaze_ids::Hasher::new(LISTINGS_BYTES_DOMAIN);
        for (key, digest) in joins.iter() {
            bytes.update(&key.0.0).update(&digest.0);
        }
        ListingCounts {
            crates: u32::try_from(self.lists.len()).unwrap_or(u32::MAX),
            made: self.made.load(Ordering::Relaxed),
            read: self.read.load(Ordering::Relaxed),
            parts_made: self.parts_made.load(Ordering::Relaxed),
            parts_read: self.parts_read.load(Ordering::Relaxed),
            damaged: self.damaged.load(Ordering::Relaxed),
            unstored: self.unstored.load(Ordering::Relaxed),
            faulted: self.faulted.load(Ordering::Relaxed),
            rows: rows.finish(),
            each,
            bytes: bytes.finish(),
            twice: self.twice.load(Ordering::Relaxed),
            unequal: self.unequal.load(Ordering::Relaxed),
            asks: self.asks.load(Ordering::Relaxed),
            full: self.full.load(Ordering::Relaxed),
        }
    }
}

/// The most listings [`ListingsShown`] holds; the rest are counted in `over`.
pub(crate) const MOST_SHOWN: usize = 16;

/// The first [`MOST_SHOWN`] listings of a request's table, by key (the crate's key as its unit
/// views it, and its member files' digest) with the digest of their rows (checked against the
/// rows at every open, engine_listing_record.rs `open_join`): what a restore and a fresh build
/// are compared by, key by key (rule 26). Inline, so the counts stay `Copy`.
#[derive(Clone, Copy, Default, Debug, PartialEq, Eq)]
pub(crate) struct ListingsShown {
    pub(crate) len: u8,
    pub(crate) over: u32,
    /// (crate, member files, rows' digest), sorted, the first `len`.
    pub(crate) rows: [(ContentId, ContentId, ContentId); MOST_SHOWN],
}

impl ListingsShown {
    fn push(&mut self, krate: ContentId, files: ContentId, digest: ContentId) {
        match self.rows.get_mut(usize::from(self.len)) {
            Some(slot) => {
                *slot = (krate, files, digest);
                self.len += 1;
            }
            None => self.over = self.over.saturating_add(1),
        }
    }

    /// The listings held, sorted by key.
    pub(crate) fn shown(&self) -> &[(ContentId, ContentId, ContentId)] {
        &self.rows[..usize::from(self.len)]
    }

    /// The listing under (`krate`, `files`): its rows' digest, if held.
    pub(crate) fn at(&self, krate: ContentId, files: ContentId) -> Option<ContentId> {
        self.shown().iter().find(|(k, f, _)| *k == krate && *f == files).map(|(_, _, digest)| *digest)
    }
}

/// The domains of [`ListingCounts::rows`] and [`ListingCounts::bytes`].
const LISTINGS_ROWS_DOMAIN: &str = "blaze-cli engine heads: the request's listings' rows 1";
const LISTINGS_BYTES_DOMAIN: &str = "blaze-cli engine heads: the request's listings' join bytes 1";

/// What member file `one` gives its crate's keys (engine_listing_record.rs `FileFacts`): its
/// `Subject` row and the surface its items row recorded (`None`: no row, or one that does not
/// read, which the items record's digest in the join's key says apart).
fn file_facts(items: Option<&ItemsRecord<'_>>, one: &Subject) -> listing_record::FileFacts {
    let recorded = items.and_then(|items| items.file_surface(one.file).ok().flatten()).map(|row| row.surface);
    listing_record::FileFacts { file: one.file, slot: one.slot, signature_file: one.signature_file.subject(), recorded, entries: one.entries }
}

/// [`HeadAt::Unlisted`]'s words for a crate the records hold and `Owners` was given no
/// directory of: the engine's own inconsistency, named.
const OVER_NOT_RECORDS: &str = "its crate is among the reader's records but not among the crates `Owners` was given (engine_heads.rs `Owners::new`: the two lists are one list, in one order)";

/// [`HeadAt::Unlisted`]'s words for a member crate's head the crate lists no head of: no item
/// of the crate's names records is the item read, or it has no head (engine_heads.rs
/// `walk_crate`).
const NO_HEAD_ROW: &str = "no item of its member crate's names records has this head (engine_heads.rs `walk_crate`: an item with no head, or a key the records do not hold)";

/// One head cell [`file_rows`] lists.
struct HeadRow<'n> {
    /// Its item's head name in the records read (front2 head.rs `cell_id`; of their unit).
    sig: Name,
    /// The task of the outline entry that covers it.
    entry: Name,
    /// Its file's outline.
    file: Name,
    /// Its cell in `entry`'s task ([`head_cell`]; of the unit of `records`' crate).
    cell: Cell,
    /// Its item, of no unit ([`head_item`]).
    item: Cell,
    want: Want,
    /// Its covering entry's body holds local items or block macros, so its head task reads the
    /// defining unit's names record and moves when the first block item appears.
    body_holds_items: bool,
    /// Its item's name and an impl fn's name, as its entry's text names them (what
    /// [`head_item`] hashed): the words a refusal of two heads under one cell prints.
    name: &'n str,
    member: Option<&'n str>,
    /// Its covering entry's name as its file writes it (item_name.rs `shown_name`).
    entry_name: &'n str,
    /// A head a macro wrote: the innermost call's macro as written (`None`: a body's block's
    /// module wrote it, no call); `None` outside: a head written in its file.
    by: Option<Option<&'n str>>,
}

/// What [`file_rows`] lists of a file of its crate.
enum CrateRow<'n> {
    /// A head, and the entry whose head task freezes it.
    Head(HeadRow<'n>),
    /// A head no head task holds, and why ([`HeadAt::Unlisted`]).
    Unlisted { sig: Name, why: &'static str },
    /// A macro call whose walk up ends under the entry `entry` (its own, or a call or body's block
    /// it stands in): the entry's head task reads its expansion record's cell (`heads_of`), so
    /// an edit of what it expands to (a `macro_rules!` body, a derive's output) reruns exactly
    /// the head tasks whose entries hold its calls.
    Call { entry: Name, call: blaze_id::ItemKey },
}

impl<'n> CrateRow<'n> {
    fn append_to(self, rows: &mut listing_record::Rows<'n, '_>) using alloc: Alloc<'_> {
        match self {
            CrateRow::Head(one) => rows.heads.push(listing_record::Head {
                entry: one.entry,
                cell: one.cell,
                sig: one.sig,
                file: one.file,
                want: one.want,
                item: one.item,
                body_holds_items: one.body_holds_items,
                name: one.name,
                member: one.member,
                entry_name: one.entry_name,
                by: one.by,
            }),
            CrateRow::Unlisted { sig, why } => rows.unlisted.push((sig, why)),
            CrateRow::Call { entry, call } => rows.calls.push((entry, call)),
        }
    }
}

/// What a head's want is, in words, for a refusal that names it ([`heads_of`]).
fn want_words(want: Want) -> &'static str {
    match want {
        Want::Head(_) => "the alias",
        Want::Adt(_) => "the type",
        Want::Impl(_) => "the impl header",
        Want::Fn(_) => "the fn, const or static",
        Want::Members(_) => "the trait",
        Want::MemberFn(..) => "the impl fn",
    }
}

/// A head as its entry's text names it, for a refusal ([`heads_of`]): its want's kind in words,
/// its item's name and an impl fn's name. `want: None`: no row of the head (never, as
/// `heads_of` asks only of its own rows; said, not hidden).
#[derive(Clone, Copy)]
struct HeadLabel<'n> {
    want: Option<Want>,
    name: &'n str,
    member: Option<&'n str>,
    /// Its covering entry's name and, for a head a macro wrote, the macro ([`HeadRow::by`]).
    entry_name: &'n str,
    by: Option<Option<&'n str>>,
}

impl core::fmt::Display for HeadLabel<'_> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        let words = self.want.map_or("a head with no row", want_words);
        // "`Point` (written by `Serialize`): the impl header": the entry the user wrote first,
        // so a head no name of its own says (an impl) is still found in the text.
        match self.by {
            Some(Some(by)) => write!(f, "`{}` (written by `{by}`): ", self.entry_name)?,
            Some(None) => write!(f, "`{}` (written in a body's block): ", self.entry_name)?,
            None => {}
        }
        match (self.member, self.name) {
            (Some(member), "") => write!(f, "{words} `{member}`"),
            (Some(member), name) => write!(f, "{words} `{name}::{member}`"),
            (None, "") => write!(f, "{words}"),
            (None, name) => write!(f, "{words} `{name}`"),
        }
    }
}

/// [`CrateRow::Unlisted`]'s words for a head whose call (or body) stands where no outline entry
/// of its file covers it, nor holds it in its body ([`holding_entry`]).
const NOT_COVERED: &str = "the call that wrote it (or the body whose block it is in) stands where no outline entry of its file has a head task, and no entry's body holds it (signature.rs `covering_entry`, engine_heads.rs `holding_entry`)";

/// The domain of the steps of a head declared in a body's text as the file holds it (no call
/// and no block step wrote it: [`Written::steps`] is this tag, `from_entry` its place).
const IN_A_BODY_DOMAIN: &str = "blaze-cli head declared in a body 1";

/// The entry whose body holds the outline entry `at`: its nearest container an outline entry
/// covers (signature.rs `covering_entry`), whose head task freezes the heads declared in its
/// body. `None`: none (a file's outline holds no such container). Bounded by the outline's
/// entries: each step goes to a parent.
fn holding_entry(outline: &blaze_zir::file_items::Outline<'_>, at: ItemIndex) -> Option<ItemIndex> {
    let mut parent = outline.items().get(bstd::int::idx(at.0))?.parent;
    for _ in 0..outline.items().len() {
        let up = parent?;
        if let Some(cover) = crate::signature::covering_entry(outline, up) {
            return Some(cover);
        }
        parent = outline.item(up).parent;
    }
    None
}

/// Whether an outline item owns local items or block macros whose names can change without
/// moving its signature source.
fn item_body_holds_items(item: &blaze_surface::Item) -> bool {
    matches!(item.detail, blaze_surface::ItemDetail::Fn { body_holds_items: true } | blaze_surface::ItemDetail::Const { body_holds_items: true } | blaze_surface::ItemDetail::Static { body_holds_items: true })
}

/// Whether the item at `from` is in a body that the covering entry `cover` owns. The same
/// ancestor walk assigns a block head to its owner in the fresh listing and marks that owner's
/// unit names read in the edit path.
fn body_holds_items(outline: &blaze_zir::file_items::Outline<'_>, from: ItemIndex, cover: ItemIndex) -> bool {
    let mut at = Some(from);
    for _ in 0..=outline.items().len() {
        let Some(index) = at else { return false };
        if item_body_holds_items(outline.item(index)) {
            return true;
        }
        if index == cover {
            return false;
        }
        at = outline.item(index).parent;
    }
    false
}

/// Where item `key` of crate `k` is written, from its items row alone: the text it is in (a file
/// or a call's expansion) and its outline entry there. The walk ([`walk_crate`]) needs no
/// more: a file head is placed in today's outline of its file, which the walk reads and checks
/// against the row's surface itself (`NamesSource::file_text`, blaze-scope items_record.rs
/// `current_file`), and a written head is walked up the crate's expansion directory
/// (body_types/covered.rs `written_path`), never up the expansion's bytes. So no expansion
/// record is read here (rule 77): `NamesSource::place_of` over records proves the text first
/// (front2 source/item_grain.rs `row_now` reads an expansion's WHOLE text through blaze-scope
/// items_record.rs `ItemsRecord::whole`), and it gives the same place (`row.text.at` is the
/// row's `at`, `row.outline` its `outline`: items_record.rs `item_at`). On tempo that proof was
/// a read of every macro-written item's expansion record on a one-body edit.
///
/// `None`: no row, or a row with no place; front2 source.rs `Records::text_at` filed why in the
/// records' log, which voids what is checked over them (never a quiet skip). The second read is
/// the very row `text_at` just read (the same crate's record: `key` is one of crate `k`'s rows,
/// `NamesSource::each_item`), so it cannot fail where the first did not.
fn place_by_row<'n>(records: &'n Records<'n>, k: usize, key: blaze_id::ItemKey) -> Option<blaze_scope::resolve::Place> {
    let at = records.text_at(key)?;
    let row = records.items_record(k)?.identity(key).ok()??;
    Some(blaze_scope::resolve::Place { krate: k, at, item: row.outline })
}

/// What [`walk_crate`] places of a crate, with no text read: the heads whose walk failed (with
/// why), and by file (sorted by file, then top entry) each head placed in it and each call whose
/// walk tops in it. Each file's part is a function of its own rows here and its text's facts
/// (engine_listing_record.rs `part_key`).
struct Walked<'n> {
    unlisted: Scratch<'static, (Name, &'static str)>,
    placed: Scratch<'static, (u32, listing_record::PlacedHead<'n>)>,
    calls: Scratch<'static, (u32, listing_record::PlacedCall)>,
    /// Every file `placed` or `calls` names, sorted, once each.
    files: Scratch<'static, u32>,
}

/// THE WALK of crate `k` of `records` (rule 30: the one listing of a crate's heads; the head
/// tasks freeze these and the readers place their reads by these, engine_seeds.rs and
/// engine_bodies.rs `widen`), no text read: every item placed by its row alone
/// ([`place_by_row`]: no expansion's text is read to place it), each member by its member row;
/// a written head walked up its calls and blocks to the file entry its outermost call stands at
/// (body_types/covered.rs `written_path`, `texts`: the crate's directory, no expansion record
/// read); every call of the crate walked to the file entry it tops at. A head whose walk fails
/// is listed unlisted with why, never left out (rule 3). What each file's entries make of these
/// is [`file_rows`].
fn walk_crate<'n>(records: &'n Records<'n>, texts: &ExpansionTexts<'n>, k: usize) -> Walked<'n> using alloc: Alloc<'static> {
    let mut unlisted: Scratch<'static, (Name, &'static str)> = Scratch::new();
    let mut keys: Scratch<'static, (blaze_id::ItemKey, blaze_id::ItemKey)> = Scratch::new();
    NamesSource::each_item(records, k, &mut |key, module| keys.push((key, module)));
    let krate = NamesSource::crate_key(records, k);
    // (its text, its entry there, its enclosing module, want, the item's name, an impl fn's name).
    let mut wanted: Scratch<'static, (At, u32, blaze_id::ItemKey, Want, &'n str, Option<&'n str>)> = Scratch::new();
    // Each item's and member's block text key, with where its body is written
    // (body_types/covered.rs `BlockHomes`): a key no block has is never asked.
    let mut blocks: Scratch<'static, (blaze_id::ItemKey, At, ItemIndex)> = Scratch::new();
    for (key, module) in keys.iter().copied() {
        let Ok(want) = by_origin::kind_of_lib(records, key).and_then(|kind| by_origin::item_want(records, kind)) else { continue };
        let Some(place) = place_by_row(records, k, key) else { continue };
        let item = NamesSource::name_of(records, key).unwrap_or("");
        wanted.push((place.at, place.item.0, module, want, item, None));
        if let Some(krate) = krate {
            blocks.push((crate::body_types::covered::block_key(krate, key), place.at, place.item));
        }
        if let Want::Impl(lib) | Want::Members(lib) = want {
            // Each member by its row alone (front2 source.rs `Records::each_member_row`): its
            // outline entry is the row's, as `member_now` gave it, and no member text (a
            // derive's expansion) is read to place it (rule 77).
            records.each_member_row(lib, &mut |m| {
                // A member a call in the container's block wrote is in that call's text.
                let text = m.written_by.map_or(place.at, At::Expansion);
                if let Some(krate) = krate {
                    blocks.push((crate::body_types::covered::block_key(krate, m.key), text, m.outline));
                }
                if let (Want::Impl(_), blaze_surface::ItemKind::Function, Some(name)) = (want, m.kind, m.name) {
                    wanted.push((text, m.outline.0, module, Want::MemberFn(lib, member_key_of(checker_of(lib), MemberKind::Fn, name)), item, Some(name)));
                }
            });
        }
    }
    blocks.sort_unstable_by_key(|(block, _, _)| *block);
    crate::guarded::dedup_sorted_by_key(&mut blocks, |(block, _, _)| *block);
    // (file, the head placed: the file entry it or its outermost call is at, module, want, name,
    // impl fn's name, the walk).
    let mut placed: Scratch<'static, (u32, listing_record::PlacedHead<'n>)> = Scratch::with_capacity(wanted.len());
    for &(at, item, module, want, name, member) in wanted.iter() {
        match at {
            At::File(file) => placed.push((file, listing_record::PlacedHead { top: item, module, want, name, member, walk: None })),
            At::Expansion(from) => match crate::body_types::covered::written_path(texts, &blocks, from, Some(ItemIndex(item)), &mut |_| {}) {
                Ok(path) => placed.push((path.top.0, listing_record::PlacedHead { top: path.top.1.0, module, want, name, member, walk: Some((path.steps, path.by)) })),
                Err(why) => unlisted.push((head_cell_id(want).of, why)),
            },
        }
    }
    // Every field in the order, so no order of the rows shows in a part's key (rule 25).
    placed.sort_unstable_by_key(|(file, one)| (*file, one.top, one.module, want_bytes(one.want), one.walk.map(|(steps, _)| steps), one.name, one.member, one.walk.map(|(_, by)| by)));
    // (file, the call: the file entry its outermost call is at, its key, its directory row).
    let mut calls: Scratch<'static, (u32, listing_record::PlacedCall)> = Scratch::with_capacity(texts.len());
    for at in 0..texts.len() {
        let Ok(call) = texts.call_at(at) else { continue };
        // A call whose walk fails (a call inside a body, whose text keeps no origins) is under
        // no head task: the heads it wrote are each listed unlisted above.
        if let Ok(path) = crate::body_types::covered::written_path(texts, &blocks, call, None, &mut |_| {}) {
            // A row that does not read gave the join no key (engine_listing_record.rs
            // `directory_digest`), so no part keyed by this is stored: the marker is the call's.
            let row = match texts.entry(call) {
                Ok(Some(entry)) => listing_record::call_row(&entry),
                Ok(None) | Err(_) => ContentId::of(NO_DIRECTORY_ROW_DOMAIN, &call.0.0),
            };
            calls.push((path.top.0, listing_record::PlacedCall { top: path.top.1.0, call, row }));
        }
    }
    calls.sort_unstable_by_key(|(file, one)| (*file, one.top, one.call));
    let mut files: Scratch<'static, u32> = Scratch::with_capacity(placed.len() + calls.len());
    files.extend_from_iter(placed.iter().map(|one| one.0));
    files.extend_from_iter(calls.iter().map(|one| one.0));
    files.sort_unstable();
    files.dedup();
    Walked { unlisted, placed, calls, files }
}

/// The marker of a call whose directory row does not read ([`walk_crate`]).
const NO_DIRECTORY_ROW_DOMAIN: &str = "blaze-cli engine heads: a call with no directory row 1";

/// ONE FILE'S PART of its crate's listing ([`walk_crate`]'s `heads` and `calls` placed in member
/// file `subject`), made from the file's text and outline alone: each head with the entry whose
/// head task freezes it and its cell there ([`Written`] for a head a call or a body's block
/// wrote), each call under the entry it tops at. A head no entry covers nor holds is listed as
/// [`CrateRow::Unlisted`] with why, never left out (rule 3). What it reads of the text is its
/// entries' facts (engine_listing_record.rs `entries_of`): covering and holding entries,
/// Pure, `Send + Sync`-input file-part encoder used by parallel `list_crate`: runs
/// `blaze_zir::file_items::outline` + row placement + `listing_record::encode_part` on pre-fetched
/// `text` and `module_paths` without touching `!Sync` `Records`.
#[expect(clippy::too_many_arguments, reason = "pure file-part encoder over pre-fetched text and module paths")]
fn encode_part_pure<'n>(
    text: Option<&'n str>,
    edition: Option<crate::work::FileEdition>,
    subject: &Subject,
    heads: &[(u32, listing_record::PlacedHead<'n>)],
    module_paths: &[Option<&'n str>],
    at_calls: &[(u32, listing_record::PlacedCall)],
    plant: ListingsPlant,
    g: Alloc<'static>,
    shared: SharedAlloc<'static>,
) -> Vec<u8, SharedAlloc<'static>> {
    let mut rows: listing_record::Rows<'n, 'static> = listing_record::Rows::new(g);
    file_rows_over(text, edition, subject, heads, module_paths, at_calls, plant, g, &mut |row| {
        with alloc = g { row.append_to(&mut rows); }
    });
    let mut bytes = Vec::new_in(shared);
    listing_record::encode_part(&rows, &mut bytes);
    bytes
}

/// Pure file-row builder over pre-fetched `text` and `module_paths` (shared by `file_rows` and
/// parallel `encode_part_pure`).
#[expect(clippy::too_many_arguments, reason = "a part's inputs: each one of its key's")]
fn file_rows_over<'n>(
    text: Option<&'n str>,
    edition: Option<crate::work::FileEdition>,
    subject: &Subject,
    heads: &[(u32, listing_record::PlacedHead<'n>)],
    module_paths: &[Option<&'n str>],
    at_calls: &[(u32, listing_record::PlacedCall)],
    plant: ListingsPlant,
    g: Alloc<'static>,
    each: &mut dyn FnMut(CrateRow<'n>),
) {
    #[cfg(not(test))]
    let _ = plant;
    let (Some(text), Some(edition)) = (text, edition) else { return };
    let outline = blaze_zir::file_items::outline_with_extensions(
        text, edition.syntax, blaze_zir::Bodies::Skipped, edition.extensions(text), g,
    );
    let entry_of = |top: u32| {
        let cover = crate::signature::covering_entry(&outline, ItemIndex(top))?;
        let item = outline.item(cover);
        #[cfg(test)]
        if plant == ListingsPlant::SlotSignature {
            return Some((cover, crate::signature::signature_name(subject.slot.subject, &outline, item, text)));
        }
        Some((cover, subject.signature_file.entry(&outline, item, text)))
    };
    for (_, one) in at_calls.iter() {
        if let Some((_, entry)) = entry_of(one.top) {
            each(CrateRow::Call { entry, call: one.call });
        }
    }
    for (idx, &(_, listing_record::PlacedHead { top, module, want, name, member, walk })) in heads.iter().enumerate() {
        let placed = match entry_of(top) {
            Some((cover, entry)) => Some((cover, entry, walk.map(|(steps, _)| Written { steps, from_entry: top - cover.0 }))),
            None => holding_entry(&outline, ItemIndex(top)).and_then(|holder| entry_of(holder.0)).map(|(cover, entry)| {
                let steps = walk.map_or_else(|| ContentId::of(IN_A_BODY_DOMAIN, b""), |(steps, _)| steps);
                (cover, entry, Some(Written { steps, from_entry: top - cover.0 }))
            }),
        };
        let Some((cover, entry, written)) = placed else {
            let why = if walk.is_some() { NOT_COVERED } else { crate::signature::uncovered_why(&outline, ItemIndex(top)) };
            each(CrateRow::Unlisted { sig: head_cell_id(want).of, why });
            continue;
        };
        let mod_path = module_paths.get(idx).copied().flatten();
        each(CrateRow::Head(HeadRow {
            sig: head_cell_id(want).of,
            entry,
            file: subject.slot,
            cell: head_cell_written(want, module, name, member, written, WHOLE),
            item: head_item(want, mod_path, name, member, written, WHOLE),
            want,
            body_holds_items: body_holds_items(&outline, ItemIndex(top), cover),
            name,
            member,
            entry_name: crate::item_name::shown_name(outline.item(cover), text),
            by: walk.map(|(_, by)| by),
        }));
    }
}

/// signature chains, bodies that hold items, an entry's name as written. No text (the records
/// filed why in their log): no rows.
#[expect(clippy::too_many_arguments, reason = "a part's inputs: each one of its key's")]
fn file_rows<'n>(
    records: &'n Records<'n>,
    k: usize,
    subject: &Subject,
    edition: Option<crate::work::FileEdition>,
    heads: &[(u32, listing_record::PlacedHead<'n>)],
    at_calls: &[(u32, listing_record::PlacedCall)],
    plant: ListingsPlant,
    g: Alloc<'static>,
    each: &mut dyn FnMut(CrateRow<'n>),
) {
    let text = NamesSource::file_text(records, k, subject.file);
    if text.is_none() || edition.is_none() {
        return;
    }
    let mut module_paths: Scratch<'static, Option<&'n str>> = with alloc = g { Scratch::with_capacity(heads.len()) };
    for &(_, one) in heads.iter() {
        with alloc = g { module_paths.push(NamesSource::module_path(records, one.module)); }
    }
    file_rows_over(text, edition, subject, heads, module_paths.as_slice(), at_calls, plant, g, each);
}

/// A names read as its crate's task defines it (engine_bodies.rs `widen`'s rule): a cell of a
/// crate with a cell table stays its cell (its lang rows one of them); any other its record whole.
pub(crate) fn names_read(view: View<'_, '_>, id: CellId) -> CellId {
    if id.of.kind == Kind::CrateScope && (id.cell == WHOLE || view.cell(&CellId { of: id.of, cell: CELLS }) == blaze_drive::key::ABSENT) {
        CellId { of: id.of, cell: WHOLE }
    } else {
        id
    }
}

/// Every member crate's files as its items record lists them, matched to the planner's outlines
/// ([`Subjects`], sorted): what [`Owners::place`] places an `ImplBucket` task's header read by,
/// at cell grain ([`HeadsStage::run_phase`]). The same match `run_items` and engine_bodies.rs
/// `groups` make in their member loops (to be this one home once lane RU1's per-unit heads land
/// there). A member whose records do not open lists no file: its heads are then placed as a
/// dependency's (its record whole), never missed.
#[expect(clippy::too_many_arguments, reason = "phase-level member subjects lookup over active jobs")]
fn member_subjects<'r, 'p, 'h>(
    cache: &mut crate::front_load::CrateRecordsCache<'r>,
    read: &mut EngineRecords<'r>,
    cx: &Cx,
    store: &mut dyn crate::store::Store<'r>,
    names: crate::engine_names::NamesInputs<'_, '_>,
    list: &blaze_world::crate_list::CrateList<'static>,
    outlined: &'h [Outlined<'_>],
    jobs: &[Job<'r, 'p>],
    workspace: &mut WorkspaceOutlines,
    subject_entries: &mut SubjectEntries<'p>,
    subjects: &mut SVec<'p, Subject>,
    loaded_prefixes: &mut SVec<'p, [u8; 8]>,
    max_workers: NonZeroU32,
    at_phase: SharedAlloc<'p>,
    frame: &Frame,
    heap: &'static blaze_own::Heap,
) -> Result<(), CliError> {
    let g = heap.alloc();
    let mut members: Vec<usize, &Frame> = Vec::new_in(frame);
    for job in jobs.iter() {
        if list.member(job.own_crate.world_at) {
            members.push(job.own_crate.world_at);
        }
        for one in job.rest.iter() {
            if list.member(one.world_at) {
                members.push(one.world_at);
            }
        }
    }
    members.sort_unstable();
    members.dedup();
    members.retain(|&member| loaded_prefixes.binary_search(&list.key(member).prefix()).is_err());
    if members.is_empty() {
        return Ok(());
    }
    let WorkspaceOutlines { by_path, members: member_outlines, .. } = workspace;
    let mut pending: Vec<([u8; 8], u32, usize), &Frame> = Vec::new_in(frame);
    let erased = blaze_own::Erased::new(frame);
    let fa = erased.handle();
    for member in members.iter().copied() {
        // A member whose own records cannot be read lists no file here (its heads placed as a
        // dependency's, coarser, never missed); its typed cause is printed by the refusal of
        // that member's own head tasks and bodies.
        let (input, own_records) = match cache.records_of(read, cx, store, names, list, member, g) {
            Ok(found) => found,
            Err(why) => {
                bstd::error::ignored(why, Ignore::SaidByItsOwnTasks);
                continue;
            }
        };
        let items = ItemsRecord::from_verified(own_records.items_proof, fa);
        let prefix = list.key(member).prefix();
        let root = list.root(member);
        let root_name = Name::file(root.strip_prefix("/0/").unwrap_or(root).as_bytes());
        let mut cached_reach: Option<crate::guarded::Scratch<'static, Name>> = None;
        loaded_prefixes.push(prefix);
        for &MemberOutline { file, chain } in member_outlines.for_items(member, input.at, &items, list.shown_from(member), by_path, fa) {
            let idx = by_path.find_for_member(outlined, chain, root_name, &mut cached_reach, &[], g);
            pending.push((prefix, file, idx));
        }
    }
    loaded_prefixes.sort_unstable();
    loaded_prefixes.dedup();
    if !pending.is_empty() {
        subject_entries.populate(cx, outlined, &pending, subjects, max_workers, at_phase, frame)?;
        subjects.sort_unstable();
        subjects.dedup();
    }
    Ok(())
}

/// One member crate's head tasks, made over its check scope's records (its own opened; every
/// non-member dependency opened by need through [`HeadsScopeRecords`]): its setup on one worker,
/// its tasks in split jobs on any.
struct ItemJob<'r, 'p> {
    prefix: [u8; 8],
    own: Crate<'r>,
    own_input: Input,
    rest: SVec<'p, crate::front_load::Unopened>,
    lang: SVec<'p, usize>,
    /// Every crate of its scope had records (else its tasks are refused by name).
    whole: bool,
    /// When not `whole`: the cut's cause in words, the crate named (engine_bodies.rs
    /// `Scope::cut_cause`), what its tasks' refusal prints.
    cut_words: Option<&'static str>,
    /// The cells a refusal of its tasks is a function of ([`scope_cells`]): at 0 the graph's,
    /// at 1 the member's own names cell.
    cells: SVec<'p, CellId>,
    /// Its tasks, sorted by (tier, file, name) before splitting.
    tasks: SVec<'p, Task>,
}

/// One head task as a worker made it.
struct WorkedHead<'p> {
    out: ContentId,
    defines: SVec<'p, (Cell, ContentId)>,
    /// Each cell's item ([`head_item`]), its cell ([`head_cell`]), and its unit's crate prefix,
    /// as `defines` lists them: what the profile counts by. Over the phase's `Sync` handle: it
    /// crosses back from the worker and is unmapped when the phase ends.
    items: SVec<'p, (Cell, Cell, [u8; 8])>,
    reads: SVec<'p, CellId>,
    /// Per-module `ModBloom` masks for `ModNames`/`ModExports` cells read by this head task.
    blooms: SVec<'p, (CellId, blaze_engine::ModBloom)>,
    /// Foreign crate prefixes (`[u8; 8]`) semantically referenced by this head task.
    semantic_deps: SVec<'p, [u8; 8]>,
    /// Each cell's want (front2 head.rs `want_bytes`), its cell ([`head_cell`], 16 bytes), its
    /// frozen bytes' length (u32 LE) and the frozen bytes, in cell order. The row's record adds
    /// the run facts after them ([`ctor_facts`]; engine_seeds.rs `runs_from`).
    payload: std::vec::Vec<u8, Global>,
    /// Each head it could not freeze: its cell, the head, why (engine_head_notes.rs).
    failed: SVec<'p, (Cell, &'static str, crate::engine_head_notes::Cause)>,
    /// The checker keys of the constructors of each ADT the task's entry holds, under this
    /// unit ([`ctors_of`]), 16 big-endian bytes each, any order: its run facts' covers. Over the
    /// phase's `Sync` handle, as `items`.
    ctors: SVec<'p, [u8; 16]>,
    /// Whether an ADT's head (`Want::Adt`) of the task did not freeze: its constructors are not
    /// run ([`ctor_facts`]).
    adt_failed: bool,
    /// Measured worker time for this head task alone (nanoseconds), accumulated across any
    /// mid-task scratch frame reset.
    ns: u64,
    /// Human-readable entry label from `Listing` (`ListedHead::label::entry_name`), if non-empty.
    label: Option<&'static str>,
}

/// The domain of a head's cell digest when it could not be frozen: of its reason, so a reader
/// moves when the reason does, and when the head is frozen at last.
const HEAD_FAILED_DOMAIN: &str = "blaze-cli engine heads: a head not frozen";

/// A head task that could not freeze a head: why (rule 19), and what it read until then.
struct HeadFailed<'p> {
    why: &'static str,
    reads: SVec<'p, CellId>,
    incomplete_reads: bool,
    ns: u64,
    label: Option<&'static str>,
}

/// The checker keys of ADT `lib`'s constructors in `names` (its unit's records; `lib` holds the
/// unit's crate prefix, so each unit's keys are its own), onto `into`: an enum's variants, each
/// by its own key (front2 heads.rs `adt`: `checker_of` of the variant's library key), else a
/// struct's or union's one constructor (`member_key_of(.., MemberKind::Ctor, "")`, as heads.rs
/// files it). A braced or unit shape is listed too: no program calls it as a fn, and a key no
/// program asks names nothing.
fn ctors_of<'n>(names: &'n Records<'n>, lib: blaze_id::ItemKey, into: &mut SVec<'_, [u8; 16]>) {
    match NamesSource::variants(names, lib) {
        Some(variants) => into.extend(variants.iter().map(|variant| checker_of(variant.key).0.to_be_bytes())),
        None => into.push(member_key_of(checker_of(lib), MemberKind::Ctor, "").0.to_be_bytes()),
    }
}

/// A head task's RUN FACTS, appended to its record's `payload` after its runs, then their
/// length (u32 LE): the payload's trailer (engine_seeds.rs `runs_from` splits it; the form is
/// `HEAD_SOURCE_DOMAIN` 8's). They are engine_body_facts.rs's form, read by its one reader as a
/// body's are (engine_run_answer.rs `facts_of`), so a constructor is gated as a body is
/// (run_ids.rs, THE JOIN): its COVERS are the constructors of every ADT its entry holds under
/// each holding unit (`ctors`, [`ctors_of`]; sorted here, one each), its CLASS `Clean`, or
/// `Untyped` with `TYPES_NOT_CHECKED` when an ADT's head of the task did not freeze
/// (`adt_failed`: a constructor of a type whose fields were not made is not run; the head's
/// finding says why), and no typed record (a constructor has no body). Each is a function of
/// what the row's out already holds (each cell's frozen digest or its failure's, each unit's
/// prefix), so the trailer moves no reader on its own. Refused by name past a 32-bit count.
fn ctor_facts(mut ctors: SVec<'_, [u8; 16]>, adt_failed: bool, payload: &mut std::vec::Vec<u8, Global>, alloc: SharedAlloc<'_>) -> Result<(), &'static str> {
    use crate::engine_body_facts::Class;
    ctors.sort_unstable();
    ctors.dedup();
    let class = match adt_failed {
        false => Class::Clean,
        true => Class::Untyped { rule: crate::body_types::TYPES_NOT_CHECKED },
    };
    let mut facts: SVec<'_, u8> = SVec::new_in(alloc);
    crate::engine_body_facts::write(class, &ctors, None, &mut facts).map_err(|_| "its entry's ADTs give more constructors than a run facts record counts (engine_heads.rs `ctor_facts`)")?;
    let len = u32::try_from(facts.len()).map_err(|_| "its run facts are longer than a head payload's 32-bit trailer length (engine_heads.rs `ctor_facts`)")?;
    payload.reserve_exact(facts.len().saturating_add(4));
    payload.extend_from_slice(&facts);
    payload.extend_from_slice(&len.to_le_bytes());
    Ok(())
}

/// One head task's freezes under each unit that holds its file, gathered in unit order (lane
/// RU1, [`head_cell`]): its row is their union, each unit's cells its own. Allocates through
/// the phase's handed `alloc` only; the first unit's [`WorkedHead`] holds the union of the
/// rest (its vectors are the worker's).
struct UnitsMade<'a> {
    alloc: SharedAlloc<'a>,
    /// Its share of each unit's worker time.
    ns: u64,
    /// First non-empty entry label reported for this task (`ListedHead::label::entry_name`).
    label: Option<&'static str>,
    /// The first unit's failure, the cells every failing unit's refusal is a function of, and
    /// whether one is owed (a panic): the task is refused whole.
    failed: Option<(&'static str, SVec<'a, CellId>, bool)>,
    /// Each unit's crate prefix and out, in unit order ([`HEAD_UNITS_OUT_DOMAIN`]).
    out: blaze_ids::Hasher,
    /// What every unit read, and the refusal cells of a holding unit that was not whole.
    reads: SVec<'a, CellId>,
    /// Union of per-module `ModBloom` masks across holding units for this head task.
    blooms: SVec<'a, (CellId, blaze_engine::ModBloom)>,
    /// Union of semantically referenced foreign crate prefixes across holding units.
    semantic_deps: SVec<'a, [u8; 8]>,
    /// The first unit's freeze, the later units' defines, items, runs and failed heads
    /// appended in unit order ([`WorkedHead::payload`]: one run a (unit, cell)).
    first: Option<WorkedHead<'a>>,
}

impl<'a> UnitsMade<'a> {
    fn new(alloc: SharedAlloc<'a>) -> UnitsMade<'a> {
        UnitsMade {
            alloc,
            ns: 0,
            label: None,
            failed: None,
            out: blaze_ids::Hasher::new(HEAD_UNITS_OUT_DOMAIN),
            reads: SVec::new_in(alloc),
            blooms: SVec::new_in(alloc),
            semantic_deps: SVec::new_in(alloc),
            first: None,
        }
    }

    /// Unit `prefix`'s freeze of the task (its items carry `prefix` already, `heads_of`).
    fn take(&mut self, prefix: [u8; 8], mut one: WorkedHead<'a>) {
        // Transfer a worker's whole column on the first contribution. Planning
        // may already have supplied reads for units that did not hold the file.
        fn merge<'p, T: Copy>(all: &mut SVec<'p, T>, part: &mut SVec<'p, T>) {
            if all.is_empty() {
                core::mem::swap(all, part);
            } else {
                all.extend_from_slice(part);
                part.clear();
                part.shrink_to_fit();
            }
        }
        self.out.update(&prefix).update(&one.out.0);
        merge(&mut self.reads, &mut one.reads);
        merge(&mut self.blooms, &mut one.blooms);
        merge(&mut self.semantic_deps, &mut one.semantic_deps);
        match &mut self.first {
            None => self.first = Some(one),
            Some(all) => {
                all.defines.extend(one.defines.iter().copied());
                all.items.extend(one.items.iter().copied());
                all.payload.extend_from_slice(&one.payload);
                all.failed.extend(one.failed.iter().copied());
                all.ctors.extend(one.ctors.iter().copied());
                all.adt_failed |= one.adt_failed;
            }
        }
    }

    /// A unit could not freeze the task: why, and the cells that is a function of.
    fn fail(&mut self, why: &'static str, cells: &[CellId], owed: bool) {
        match &mut self.failed {
            Some((_, all, was_owed)) => {
                all.extend_from_slice(cells);
                *was_owed |= owed;
            }
            None => {
                let mut all = SVec::with_capacity_in(cells.len(), self.alloc);
                all.extend_from_slice(cells);
                self.failed = Some((why, all, owed));
            }
        }
    }
}

/// A lookup in a member listing identifies the producer, but its task can still fail as
/// a whole or lose this unit. A reader may cut off at it only if the unit's cell exists.
/// Same-wave definitions include recursive groups frozen against the current snapshot.
/// An earlier definition stands until the engine's next wave if its producer moves.
fn require_producers<'p>(
    accs: &mut [(Task, UnitsMade<'p>)], tasks: &[Task], today: &[(CellId, ContentId)],
    view: View<'_, '_>, at_phase: SharedAlloc<'p>, words: Alloc<'static>,
) {
    let mut entering = SVec::with_capacity_in(tasks.len(), at_phase);
    entering.extend(tasks.iter().map(|t| t.planned.name));
    entering.sort_unstable();
    let mut missing = SVec::new_in(at_phase);
    for (at, (_, made)) in accs.iter().enumerate() {
        if made.failed.is_some() { continue; }
        if let Some(id) = made.reads.iter().copied().find(|id| match id.of.kind {
            Kind::Signature => crate::engine_scope_reads::today(today, id).is_none()
                && (entering.binary_search(&id.of).is_ok() || view.cell(id) == blaze_drive::key::ABSENT),
            Kind::FileItems => view.cell(id) == blaze_drive::key::ABSENT,
            Kind::Units | Kind::UnitGraph | Kind::Fetch | Kind::ModuleScope | Kind::Group | Kind::Expansion
            | Kind::ImplBucket | Kind::BodyCheck | Kind::Code | Kind::Test | Kind::CrateScope | Kind::MacroModule
            | Kind::Surface | Kind::Owners | Kind::Script | Kind::Links | Kind::Native | Kind::Given | Kind::Lint => false,
        }) {
            missing.push((at, id, id));
        }
    }
    if missing.is_empty() { return; }
    // Only the refusal path needs the reverse edges within this wave. A missing
    // producer also prevents any result downstream from being used as a cutoff.
    // Propagate `root_absent` onto cascaded readers' reads so a mutually recursive SCC
    // wakes together in the next wave when the root producer defines its cell instead of
    // deadlocking on each other's ABSENT cells.
    let mut readers = SVec::new_in(at_phase);
    for (at, (_, made)) in accs.iter().enumerate() {
        readers.extend(made.reads.iter().filter(|id| id.of.kind == Kind::Signature).map(|id| (id.of, at, *id)));
    }
    readers.sort_unstable();
    readers.dedup();
    while let Some((at, absent, root_absent)) = missing.pop() {
        let Some((task, made)) = accs.get_mut(at) else { continue };
        if made.failed.is_some() { continue; }
        let why = crate::engine_head_notes::leak(words, format_args!("head {:?} read {:?}, which its producer did not define", task.planned.name, absent));
        let mut reads = core::mem::replace(&mut made.reads, SVec::new_in(at_phase));
        if root_absent != absent && !reads.contains(&root_absent) {
            reads.push(root_absent);
        }
        made.failed = Some((why, reads, false));
        let name = task.planned.name;
        let from = readers.partition_point(|&(producer, _, _)| producer < name);
        if let Some(rest) = readers.get(from..) {
            missing.extend(rest.iter().take_while(|row| row.0 == name).map(|&(_, reader, id)| (reader, id, root_absent)));
        }
    }
}

impl HeadsStage {
    /// The head tasks of one Heads phase (module docs, "THE HEAD TASKS"): each member crate's
    /// setup once ([`crate_setup`]), its tasks cut into split jobs over every worker
    /// ([`split_count`]), merged in task order ([`in_split_order`]), each result its row in
    /// `buffer`. Overlaps any closed-dep `ImplBucket` jobs (`closed_jobs`) onto the same worker
    /// scope so closed-dep impl tables execute concurrently with `HeadsSetup` and `HeadsSplit`.
    #[expect(clippy::too_many_arguments, reason = "a phase's edge: each argument one handle of it")]
    fn run_items<'a, 'p, 'r, 'l, 'h>(
        &mut self,
        cx: &Cx,
        store: &mut dyn crate::store::Store<'r>,
        read: &mut EngineRecords<'r>,
        handles: &Handles<'h, '_, '_, '_>,
        kept: &mut Kept,
        shelf: &mut ImplShelf,
        tasks: &[Task],
        view: View<'_, 'a>,
        buffer: &mut Buffer<'a>,
        times: &mut crate::engine_times::Times,
        alloc: SharedAlloc<'a>,
        at_phase: SharedAlloc<'p>,
        frame: &Frame,
        snapshot: &crate::store::StoreSnapshot,
        snapshot_owner: &crate::store::SharedSnapshot,
        scope_cache: &mut Option<crate::front_load::CrateRecordsCache<'r>>,
        preopened: &mut SVec<'p, Option<HeadRecords<'r, 'p>>>,
        closed_jobs: &[(usize, Job<'r, 'p>)],
        at_cells: bool,
        lazy_snap: &'l crate::store::StoreSnapshot,
        heads_lazy: &mut Option<crate::front_load::ScopeRecords<'l>>,
        once: &crate::engine_heads_once::HeadsOnce,
        outline_paths: ContentId,
        subject_entries: &mut SubjectEntries<'p>,
        subjects: &mut SVec<'p, Subject>,
        loaded_subjects: &mut SVec<'p, [u8; 8]>,
        outline_mode: crate::engine_body_plan::OutlineReachMode,
    ) -> Result<SVec<'p, ClosedWorked<'p>>, CliError> {
        let heap = handles.env.heap;
        let g = heap.alloc();
        if tasks.is_empty() {
            return Ok(SVec::new_in(at_phase));
        }
        let interface_reads = self.scope_reads.is_interface();
        let refused = &mut self.refused;
        // A refusal with the cells it is a function of, each as the view holds it today (ABSENT
        // where no task defines it), through `failed_with` (sorted, once each): its row stands
        // until one moves (plan row A8). None: owed, said at each such call.
        let mut refuse = |task: &Task, why: &'static str, cells: &[CellId], buffer: &mut Buffer<'a>| {
            let mut reads: SVec<'a, (CellId, ContentId)> = SVec::with_capacity_in(cells.len(), alloc);
            reads.extend(cells.iter().map(|id| (*id, view.cell(id))));
            buffer.done.push(crate::engine_tasks::failed_with(task, reads, alloc));
            // The whole task failed: named by the file its entry is in.
            let file = handles
                .outlined
                .binary_search_by(|one| one.name.cmp(&task.planned.file))
                .ok()
                .and_then(|at| handles.outlined.get(at))
                .and_then(|one| core::str::from_utf8(&one.path).ok());
            let head = match file {
                Some(path) => crate::engine_head_notes::leak(g, format_args!("a head of '{path}'")),
                None => "a head of a file the outlines do not hold",
            };
            refused.push(crate::engine_head_notes::Refused::whole(task.planned.name, head, why));
        };
        let (Some(graph), Some(names)) = (handles.graph, handles.names) else {
            // No `UnitGraph` task planned, or no names stage: no cell of this command says so,
            // so owed until the plan's inputs are cells (plan row D2).
            for task in tasks.iter() {
                refuse(task, "this command has no unit graph or no crate's names, so no head", &[], buffer);
            }
            return Ok(SVec::new_in(at_phase));
        };
        // The crate list, each member's check scope and the packs are the graph record's.
        let graph_cell = CellId { of: graph.name, cell: WHOLE };
        let Some(list) = kept.list(cx, store, &graph, frame)? else {
            for task in tasks.iter() {
                refuse(task, "the crates' inputs could not be made (names.rs `world`; the `UnitGraph` record's finding says why)", &[graph_cell], buffer);
            }
            return Ok(SVec::new_in(at_phase));
        };
        let (packs, corrected) = match kept.lazy_trees(handles.env, graph.out, list) {
            Ok(trees) => trees,
            Err(why) => {
                // The heap refused room for the tree table (body_types.rs `lazy_trees`): owed.
                for task in tasks.iter() {
                    refuse(task, why, &[], buffer);
                }
                return Ok(SVec::new_in(at_phase));
            }
        };
        let cache = scope_cache.get_or_insert_with(|| crate::front_load::CrateRecordsCache::new(CrateGraph::len(&list), g));
        let workers = usize::try_from(handles.workers.get()).unwrap_or(1).max(1);
        // 1. Only members whose module tree reaches an entered task's file have their check scope
        // built up front (with non-member dependencies deferred to [`HeadsScopeRecords`]); other
        // members are touched only if an entered task's file was not held by any reaching member,
        // or if they appear as a member dependency inside an active job's scope.
        let workspace = WorkspaceOutlines::get(&mut kept.head_outlines, graph.out, outline_paths, handles.outlined, heap);
        let WorkspaceOutlines { by_path, members: member_outlines, .. } = workspace;
        let mut task_files: Vec<Name, &Frame> = Vec::with_capacity_in(tasks.len(), frame);
        // A `Signature` task is named by physical file (`SignatureFile`), so if one physical file
        // is planned under multiple module slots (`tests/rungs.rs` and `tests/rungs/mod.rs`),
        // every sibling slot reaches the task and must be included in `task_files`.
        let mut visited = blaze_hash::HashSet::new_in(frame);
        for task in tasks.iter() {
            let file = by_path.canonical_of(task.planned.file);
            if visited.insert(file) {
                by_path.for_each_sibling(handles.outlined, file, |slot| task_files.push(slot));
            }
        }
        task_files.sort_unstable();
        task_files.dedup();
        let mut jobs: SVec<'p, ItemJob<'r, 'p>> = SVec::new_in(at_phase);
        let member_count = (0..CrateGraph::len(&list)).filter(|at| list.member(*at)).count();
        let mut unvisited_members: Vec<usize, &Frame> = Vec::with_capacity_in(member_count, frame);
        // Built lazily only if a task's file is in no member crate's items record, avoiding
        // probing `view.cell` for every standing member crate on normal incremental edits.
        let mut no_member_cells: Option<Vec<CellId, &Frame>> = None;
        // Every member's items record was read: then a file none lists is no unit's (a `cfg` on
        // its `mod` cut it in every unit, engine_body_plan.rs), not a refusal.
        let mut every_member_read = true;
        // Why the first member whose records could not be read was not (its typed cause, the
        // crate named) and how many were not: what a task no unit holds then prints (rule 19).
        let mut unread: Option<&'static str> = None;
        let mut unread_count = 0u32;
        // Deduplicate cfg-blind module tree walks by crate root (lib + test share one root) and
        // fan them out across workers on large multi-member workspaces (rule 25 deterministic order).
        // Out-of-scope members are also indexed (without opening their check scopes) so any
        // `Signature` task frozen under a strict scoped subset records a read on reaching
        // out-of-scope member `CrateScope` cells (Rule 21): widening `OwnScoped -> Whole` then
        // wakes every `Signature` task whose file gained a new member unit (such as a `--test`
        // twin) while keeping unchanged in-scope `BodyCheck` cells standing.
        let mut scoped_members: Vec<(usize, usize), &Frame> = Vec::with_capacity_in(member_count, frame);
        let mut unique_roots: Vec<(Name, Option<crate::engine_body_plan::OutlineReachMode>), &Frame> = Vec::with_capacity_in(member_count, frame);
        let mut reached_root_index: blaze_hash::Map<Name, usize, blaze_hash::FixedState, &Frame> =
            blaze_hash::Map::new(blaze_hash::MapOpts { hasher: blaze_hash::FixedState, alloc: frame, capacity: None });
        for member in (0..CrateGraph::len(&list)).filter(|at| list.member(*at) && handles.scoped.map_or(true, |s| s.allows(*at))) {
            let root = list.root(member);
            let root_name = Name::file(root.strip_prefix("/0/").unwrap_or(root).as_bytes());
            let reach_idx = match reached_root_index.get(&root_name).copied() {
                Some(idx) => idx,
                None => {
                    let idx = unique_roots.len();
                    unique_roots.push((root_name, Some(outline_mode)));
                    reached_root_index.insert(root_name, idx);
                    idx
                }
            };
            scoped_members.push((member, reach_idx));
        }
        let mut unscoped_members = Vec::with_capacity_in(member_count - scoped_members.len(), frame);
        if let Some(scoped) = handles.scoped {
            for member in (0..CrateGraph::len(&list)).filter(|at| list.member(*at) && !scoped.allows(*at)) {
                let root = list.root(member);
                let root_name = Name::file(root.strip_prefix("/0/").unwrap_or(root).as_bytes());
                let reach_idx = match reached_root_index.get(&root_name).copied() {
                    Some(idx) => idx,
                    None => {
                        if handles.outlined.binary_search_by(|o| o.name.cmp(&root_name)).is_err() {
                            continue;
                        }
                        let idx = unique_roots.len();
                        unique_roots.push((root_name, None));
                        reached_root_index.insert(root_name, idx);
                        idx
                    }
                };
                unscoped_members.push((member, reach_idx));
            }
        }
        let mut reached_roots: SVec<'p, (SVec<'p, Name>, bool)> = SVec::with_capacity_in(unique_roots.len(), at_phase);
        // Bound each root by the size of its own walk, even for large batches of tasks.
        let task_files_slice = task_files.as_slice();
        let reaches_task = |reach: &[Name]| {
            let (short, long) = if task_files_slice.len() <= reach.len() {
                (task_files_slice, reach)
            } else {
                (reach, task_files_slice)
            };
            short.iter().any(|file| long.binary_search(file).is_ok())
        };
        let outlined_ref = handles.outlined;
        let active_workers = usize::try_from(cx.workers().min(handles.workers.get())).unwrap_or(1).max(1);
        if active_workers > 1 && unique_roots.len() >= 4 {
            let roots_slice = unique_roots.as_slice();
            let chunks = active_workers.min(roots_slice.len()).max(1);
            let chunk_len = roots_slice.len() / chunks + usize::from(roots_slice.len() % chunks != 0);
            let scope = cx.scope();
            scope.narrow_workers(handles.workers, Class::Foreground);
            let mut running = Vec::with_capacity_in(chunks, frame);
            for chunk in roots_slice.chunks(chunk_len) {
                running.push(scope.may_overlap("engine heads: reached roots", bstd::mem::TASK_FRAME, move |_cx: &Cx| {
                    let local_g = heap.alloc();
                    let mut out: SVec<'p, Result<(SVec<'p, Name>, bool), crate::engine_body_plan::Unoutlined>> = SVec::with_capacity_in(chunk.len(), at_phase);
                    for &(root_name, mode) in chunk.iter() {
                        let reach_opt = match mode {
                            Some(reach_mode) => match crate::engine_body_plan::reached_in_mode(outlined_ref, root_name, reach_mode, local_g) {
                                Ok(reach) => reach,
                                Err(err) => {
                                    out.push(Err(err));
                                    continue;
                                }
                            },
                            None => crate::engine_body_plan::reached(outlined_ref, root_name, local_g).ok(),
                        };
                        let Some(reach) = reach_opt else {
                            out.push(Ok((SVec::new_in(at_phase), false)));
                            continue;
                        };
                        let reaches_any = reaches_task(&reach);
                        let mut kept_reach = SVec::new_in(at_phase);
                        if reaches_any {
                            kept_reach.reserve(reach.len());
                            kept_reach.extend_from_slice(&reach);
                        }
                        out.push(Ok((kept_reach, reaches_any)));
                    }
                    Ok::<_, Infallible>(out)
                }));
            }
            let mut stopped = None;
            let mut first_unoutlined: Option<crate::engine_body_plan::Unoutlined> = None;
            for handle in running.into_iter() {
                match handle.join(cx) {
                    Ok(part) => {
                        for item in part.into_iter() {
                            match item {
                                Ok(pair) => reached_roots.push(pair),
                                Err(err) => {
                                    first_unoutlined.get_or_insert(err);
                                }
                            }
                        }
                    }
                    Err(error) => {
                        stopped.get_or_insert(error);
                    }
                }
            }
            scope.join(cx).map_err(CliError::Pool)?;
            if let Some(error) = stopped {
                return Err(CliError::Pool(error));
            }
            if let Some(err) = first_unoutlined {
                return Err(EngineCheckError::Unoutlined(err).into());
            }
        } else {
            for &(root_name, mode) in unique_roots.iter() {
                let reach_opt = match mode {
                    Some(reach_mode) => crate::engine_body_plan::reached_in_mode(outlined_ref, root_name, reach_mode, g)
                        .map_err(EngineCheckError::Unoutlined)?,
                    None => crate::engine_body_plan::reached(outlined_ref, root_name, g).ok(),
                };
                let Some(reach) = reach_opt else {
                    reached_roots.push((SVec::new_in(at_phase), false));
                    continue;
                };
                let reaches_any = reaches_task(&reach);
                let mut kept_reach = SVec::new_in(at_phase);
                if reaches_any {
                    kept_reach.reserve(reach.len());
                    kept_reach.extend_from_slice(&reach);
                }
                reached_roots.push((kept_reach, reaches_any));
            }
        }
        // Each reaching member unit's cfg-blind walk index (only units whose walk reaches at least
        // one task file can ever match `task.planned.file`).
        let mut walks: Vec<(Name, [u8; 8], usize), &Frame> = Vec::with_capacity_in(member_count, frame);
        let mut pending_subjects: Vec<([u8; 8], u32, usize), &Frame> = Vec::new_in(frame);
        let erased = blaze_own::Erased::new(frame);
        let fa = erased.handle();
        let make_job = |prefix, scope: HeadsScope<'r, 'p>, whole, cut_words, cells| ItemJob {
            prefix,
            own: scope.own,
            own_input: scope.own_input,
            rest: scope.rest,
            lang: scope.lang,
            whole,
            cut_words,
            cells,
            tasks: SVec::new_in(at_phase),
        };
        for &(member, reach_idx) in scoped_members.iter() {
            let scope_name = blaze_drive::key::crate_scope_name(&list.key(member));
            let prefix = list.key(member).prefix();
            let reaches_any = reached_roots.get(reach_idx).map_or(false, |(_, any)| *any);
            if !reaches_any {
                unvisited_members.push(member);
                continue;
            }
            walks.push((scope_name, prefix, reach_idx));
            let (scope, whole) = match scope_by_need_heads(cache, read, cx, store, snapshot, names, &list, member, at_phase, frame, heap)? {
                Ok(made) => made,
                Err(cause) => {
                    every_member_read = false;
                    unread_count = unread_count.saturating_add(1);
                    if unread.is_none() {
                        unread = Some(crate::engine_head_notes::leak(g, format_args!("its check scope was not read: {cause}")));
                    }
                    bstd::error::ignored(cause, Ignore::CountedAfterFirst);
                    continue;
                }
            };
            let cells = scope_cells(graph.name, &list, member, Some(&scope), at_phase);
            let cut_words = scope.cut_cause(&list).map(|cause| crate::engine_head_notes::leak(g, format_args!("its crate's {cause}")));
            let items = ItemsRecord::from_verified(scope.own.records.items_proof, fa);
            let reach = reached_roots.get(reach_idx).map_or(&[][..], |(r, _)| r.as_slice());
            for &MemberOutline { file, chain } in member_outlines.for_items(member, scope.own_input.at, &items, list.shown_from(member), by_path, fa) {
                let idx = by_path.find_in_chain(handles.outlined, chain, reach, &[]);
                pending_subjects.push((prefix, file, idx));
            }
            loaded_subjects.push(prefix);
            jobs.push(make_job(prefix, scope, whole, cut_words, cells));
        }
        // Out-of-scope member units whose cfg-blind walk reaches any task file (never opened here)
        // are added to `walks` so `unheld_reaching` records their `CrateScope` cells as reads on
        // the `Signature` rows they reach (Rule 21: widening `OwnScoped -> Whole` then wakes those
        // `Signature` tasks to freeze the newly-added units). Also index out-of-scope members by
        // crate root so macro-expanded `mod` files held by an in-scope sibling are covered too.
        let mut unscoped_by_root: Vec<(usize, Name, [u8; 8]), &Frame> = Vec::with_capacity_in(unscoped_members.len(), frame);
        let mut scoped_root_by_prefix: Vec<([u8; 8], usize), &Frame> = Vec::with_capacity_in(scoped_members.len(), frame);
        if !unscoped_members.is_empty() {
            for &(member, reach_idx) in unscoped_members.iter() {
                let scope_name = blaze_drive::key::crate_scope_name(&list.key(member));
                let prefix = list.key(member).prefix();
                if reached_roots.get(reach_idx).map_or(false, |(_, any)| *any) {
                    walks.push((scope_name, prefix, reach_idx));
                }
                unscoped_by_root.push((reach_idx, scope_name, prefix));
            }
            unscoped_by_root.sort_unstable();
            for &(member, reach_idx) in scoped_members.iter() {
                scoped_root_by_prefix.push((list.key(member).prefix(), reach_idx));
            }
            scoped_root_by_prefix.sort_unstable();
        }
        // Fallback: if any entered task's file was not held by any reaching member (e.g. a file
        // loaded via macro-expanded `mod`, or a file cut by `#[cfg]` where we must verify all
        // remaining members' own items records to prove no unit holds it), inspect only their own
        // items records first and open a check scope only if one actually holds a task file.
        let mut held_files = Vec::with_capacity_in(pending_subjects.len() + subjects.len(), frame);
        held_files.extend(pending_subjects.iter().filter_map(|&(_, _, idx)| handles.outlined.get(idx).map(|one| one.name)));
        held_files.extend(subjects.iter().map(|row| row.slot));
        held_files.sort_unstable();
        held_files.dedup();
        if task_files.iter().any(|file| held_files.binary_search(file).is_err()) {
            for member in unvisited_members.iter().copied() {
                let prefix = list.key(member).prefix();
                let (input, own_records) = match cache.records_of(read, cx, store, names, &list, member, g) {
                    Ok(found) => found,
                    Err(cause) => {
                        every_member_read = false;
                        unread_count = unread_count.saturating_add(1);
                        if unread.is_none() {
                            unread = Some(crate::engine_head_notes::leak(g, format_args!("its check scope was not read: {cause}")));
                        }
                        bstd::error::ignored(cause, Ignore::CountedAfterFirst);
                        continue;
                    }
                };
                let items = ItemsRecord::from_verified(own_records.items_proof, fa);
                let member_rows = member_outlines.for_items(member, input.at, &items, list.shown_from(member), by_path, fa);
                let holds_task_file = member_rows.iter().any(|row| {
                    by_path.any_in_chain(row.chain.0, |idx| {
                        handles.outlined.get(idx).map_or(false, |one| task_files.binary_search(&one.name).is_ok())
                    })
                });
                if !holds_task_file {
                    continue;
                }
                let (scope, whole) = match scope_by_need_heads(cache, read, cx, store, snapshot, names, &list, member, at_phase, frame, heap)? {
                    Ok(made) => made,
                    Err(cause) => {
                        every_member_read = false;
                        unread_count = unread_count.saturating_add(1);
                        if unread.is_none() {
                            unread = Some(crate::engine_head_notes::leak(g, format_args!("its check scope was not read: {cause}")));
                        }
                        bstd::error::ignored(cause, Ignore::CountedAfterFirst);
                        continue;
                    }
                };
                let cells = scope_cells(graph.name, &list, member, Some(&scope), at_phase);
                let cut_words = scope.cut_cause(&list).map(|cause| crate::engine_head_notes::leak(g, format_args!("its crate's {cause}")));
                let root = list.root(member);
                let root_name = Name::file(root.strip_prefix("/0/").unwrap_or(root).as_bytes());
                let mut cached_reach: Option<crate::guarded::Scratch<'static, Name>> = None;
                for &MemberOutline { file, chain } in member_rows {
                    let idx = by_path.find_for_member(handles.outlined, chain, root_name, &mut cached_reach, task_files.as_slice(), g);
                    pending_subjects.push((prefix, file, idx));
                }
                loaded_subjects.push(prefix);
                jobs.push(make_job(prefix, scope, whole, cut_words, cells));
            }
        }
        // Populate deduplicated `(SignatureFile, entries_of)` in parallel across all workers.
        subject_entries.populate(cx, handles.outlined, &pending_subjects, subjects, handles.workers, at_phase, frame)?;
        subjects.sort_unstable();
        subjects.dedup();
        jobs.sort_unstable_by_key(|job| job.prefix);
        // Each task to EVERY member unit (by prefix) whose files hold its physical file under any
        // module slot (lane RU1, `head_cell`): keyed by canonical slot so units reaching the same
        // physical file via `mod rungs;` (`tests/rungs.rs`) and `#[path = "../tests/rungs/mod.rs"]`
        // (`tests/rungs/mod.rs`) both freeze the shared `Signature` task under their own unit.
        let mut by_file: SVec<'p, (Name, [u8; 8])> = SVec::with_capacity_in(subjects.len(), at_phase);
        by_file.extend(subjects.iter().map(|row| (by_path.canonical_of(row.slot), row.prefix)));
        by_file.sort_unstable();
        by_file.dedup();
        // Flat sorted list of ONLY `(canonical_file, unit, prefix)` pairs where a unit's cfg-blind
        // walk reaches any slot of `canonical_file` yet the unit does not hold it in `by_file`.
        // Empty (zero allocations and zero per-task lookups) on the common non-cfg-cut path.
        let mut unheld_reaching: SVec<'p, (Name, Name, [u8; 8])> = SVec::new_in(at_phase);
        for &(unit, prefix, reach_idx) in walks.iter() {
            let Some((reach, _)) = reached_roots.get(reach_idx) else { continue };
            if task_files.len() <= reach.len() {
                for &file in task_files.iter() {
                    if reach.binary_search(&file).is_ok() {
                        let canon = by_path.canonical_of(file);
                        if by_file.binary_search(&(canon, prefix)).is_err() {
                            unheld_reaching.push((canon, unit, prefix));
                        }
                    }
                }
            } else {
                let mut prev: Option<Name> = None;
                for &file in reach.iter() {
                    if prev == Some(file) {
                        continue;
                    }
                    prev = Some(file);
                    if task_files.binary_search(&file).is_ok() {
                        let canon = by_path.canonical_of(file);
                        if by_file.binary_search(&(canon, prefix)).is_err() {
                            unheld_reaching.push((canon, unit, prefix));
                        }
                    }
                }
            }
        }
        if unheld_reaching.len() > 1 {
            unheld_reaching.sort_unstable();
            unheld_reaching.dedup();
        }
        // Each task that some unit runs, sorted by name, and what its units made (step 3).
        let mut accs: SVec<'p, (Task, UnitsMade<'p>)> = SVec::with_capacity_in(tasks.len(), at_phase);
        let mut holding: SVec<'p, usize> = SVec::new_in(at_phase);
        // Each task's (name, the prefix of the unit that shows it on the status board): the
        // first whole unit that holds it, so a task frozen under two units is one task started
        // and done there (engine_status.rs), as the phase's known count counts it.
        let mut shows: SVec<'p, (Name, [u8; 8])> = SVec::with_capacity_in(tasks.len(), at_phase);
        for task in tasks.iter() {
            let canon = by_path.canonical_of(task.planned.file);
            let at = by_file.partition_point(|(file, _)| *file < canon);
            holding.clear();
            if let Some(rest) = by_file.get(at..) {
                holding.extend(rest.iter().take_while(|(file, _)| *file == canon).filter_map(|(_, prefix)| jobs.binary_search_by_key(prefix, |job| job.prefix).ok()));
            }
            // The plant (`HeadUnits`): one unit alone, as before the rule.
            match self.freeze {
                HeadUnits::Each | HeadUnits::NoExpansionReads => {}
                HeadUnits::OnlyFirst => holding.truncate(1),
                HeadUnits::OnlyLast => {
                    if let Some(last) = holding.last().copied() {
                        holding.clear();
                        holding.push(last);
                    }
                }
            }
            let whole = holding.iter().copied().find(|&idx| jobs.get(idx).map_or(false, |job| job.whole));
            match (holding.first().copied(), whole) {
                // No unit holds its file under its cfg: no unit's head, a row with no finding on
                // the cells that say so (each member's names cell, the graph's), so a unit that
                // comes to hold it enters it again (engine_body_plan.rs, as its bodies).
                (None, _) if every_member_read => {
                    let no_member = no_member_cells.get_or_insert_with(|| {
                        let mut cells = Vec::new_in(frame);
                        cells.push(graph_cell);
                        for member in (0..CrateGraph::len(&list)).filter(|at| list.member(*at)) {
                            let scope_name = blaze_drive::key::crate_scope_name(&list.key(member));
                            let prefix = list.key(member).prefix();
                            cells.push(crate::engine_body_plan::file_not_held_cell(view, scope_name, prefix));
                        }
                        cells
                    });
                    let mut reads: SVec<'a, (CellId, ContentId)> = SVec::with_capacity_in(no_member.len(), alloc);
                    reads.extend(no_member.iter().map(|id| (*id, view.cell(id))));
                    reads.sort_unstable_by_key(|(id, _)| *id);
                    reads.dedup_by_key(|(id, _)| *id);
                    let out = no_units_out(task.planned.name);
                    buffer.done.push(Done { name: task.planned.name, key: task.key, out, defines: SVec::new_in(alloc), reads, findings: 0, failed: false });
                }
                (None, _) => {
                    let no_member = no_member_cells.get_or_insert_with(|| {
                        let mut cells = Vec::new_in(frame);
                        cells.push(graph_cell);
                        for member in (0..CrateGraph::len(&list)).filter(|at| list.member(*at)) {
                            let scope_name = blaze_drive::key::crate_scope_name(&list.key(member));
                            let prefix = list.key(member).prefix();
                            cells.push(crate::engine_body_plan::file_not_held_cell(view, scope_name, prefix));
                        }
                        cells
                    });
                    let why = crate::engine_head_notes::leak(
                        g,
                        format_args!(
                            "its file is in no member crate's items record, and {unread_count} member(s)' records could not be read, the first because {} (engine_heads.rs `run_items`)",
                            unread.unwrap_or("of no cause kept (engine_heads.rs `run_items` keeps the first)")
                        ),
                    );
                    refuse(task, why, no_member, buffer);
                }
                // Its member's names cell, each scope crate's that had records, and the one the
                // scope was cut at, read ABSENT: its task that comes, or its fix, moves the row.
                // The cut's cause printed, the crate named (rule 19).
                (Some(at), None) => {
                    if let Some(job) = jobs.get(at) {
                        let why = job.cut_words.unwrap_or("its crate's check scope was cut and `scope_of` kept no cut (engine_bodies.rs `scope_of`)");
                        refuse(task, why, &job.cells, buffer);
                    }
                }
                // Frozen under each whole unit; a unit whose scope lacks a names record defines
                // no cell (its readers read it ABSENT), and the row reads that unit's refusal
                // cells, so the fix that makes it whole enters the task again (rule 21).
                (Some(_), Some(first_whole)) => {
                    if let Some(job) = jobs.get(first_whole) {
                        shows.push((task.planned.name, job.prefix));
                    }
                    let mut made = UnitsMade::new(at_phase);
                    for at in holding.iter().copied() {
                        if let Some(job) = jobs.get_mut(at) {
                            match job.whole {
                                true => job.tasks.push(*task),
                                false => made.reads.extend(job.cells.iter().copied()),
                            }
                            if !unscoped_by_root.is_empty() {
                                if let Ok(idx) = scoped_root_by_prefix.binary_search_by_key(&job.prefix, |(p, _)| *p) {
                                    if let Some(&(_, reach_idx)) = scoped_root_by_prefix.get(idx) {
                                        let from = unscoped_by_root.partition_point(|(r, _, _)| *r < reach_idx);
                                        if let Some(rest) = unscoped_by_root.get(from..) {
                                            for &(_, unit, prefix) in rest.iter().take_while(|(r, _, _)| *r == reach_idx) {
                                                made.reads.push(crate::engine_body_plan::file_not_held_cell(view, unit, prefix));
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                    // The units its file is NOT frozen under though their walk reaches it: their
                    // not-held cells, so one that comes to hold the file moves the row.
                    if !unheld_reaching.is_empty() {
                        let from = unheld_reaching.partition_point(|(file, _, _)| *file < canon);
                        if let Some(rest) = unheld_reaching.get(from..) {
                            for &(_, unit, prefix) in rest.iter().take_while(|(file, _, _)| *file == canon) {
                                made.reads.push(crate::engine_body_plan::file_not_held_cell(view, unit, prefix));
                            }
                        }
                    }
                    accs.push((*task, made));
                }
            }
        }
        accs.sort_unstable_by_key(|(task, _)| task.planned.name);
        accs.dedup_by_key(|(task, _)| task.planned.name);
        shows.sort_unstable();
        shows.dedup_by_key(|(name, _)| *name);
        let shows = &shows[..];
        jobs.retain(|job| !job.tasks.is_empty());
        // Populate `subjects` for any member dependency crate appearing inside active jobs' scopes
        // so `Owners::place` and `crate_setup` identify every in-scope member crate accurately.
        loaded_subjects.sort_unstable();
        loaded_subjects.dedup();
        if !jobs.is_empty() {
            let mut dep_members: Vec<usize, &Frame> = Vec::new_in(frame);
            for job in jobs.iter() {
                for one in job.rest.iter() {
                    if list.member(one.world_at) && loaded_subjects.binary_search(&one.key.prefix()).is_err() {
                        dep_members.push(one.world_at);
                    }
                }
            }
            dep_members.sort_unstable();
            dep_members.dedup();
            if !dep_members.is_empty() {
                let mut pending_deps: Vec<([u8; 8], u32, usize), &Frame> = Vec::new_in(frame);
                for member in dep_members.iter().copied() {
                    // As in `member_subjects`: a member whose own records cannot be read lists no
                    // file here; its own head tasks and bodies are refused with the cause by name.
                    let (input, own_records) = match cache.records_of(read, cx, store, names, &list, member, g) {
                        Ok(found) => found,
                        Err(why) => {
                            bstd::error::ignored(why, Ignore::SaidByItsOwnTasks);
                            continue;
                        }
                    };
                    let items = ItemsRecord::from_verified(own_records.items_proof, fa);
                    let prefix = list.key(member).prefix();
                    let root = list.root(member);
                    let root_name = Name::file(root.strip_prefix("/0/").unwrap_or(root).as_bytes());
                    let mut cached_reach: Option<crate::guarded::Scratch<'static, Name>> = None;
                    for &MemberOutline { file, chain } in member_outlines.for_items(member, input.at, &items, list.shown_from(member), by_path, fa) {
                        let idx = by_path.find_for_member(handles.outlined, chain, root_name, &mut cached_reach, &[], g);
                        pending_deps.push((prefix, file, idx));
                    }
                    loaded_subjects.push(prefix);
                }
                loaded_subjects.sort_unstable();
                loaded_subjects.dedup();
                if !pending_deps.is_empty() {
                    subject_entries.populate(cx, handles.outlined, &pending_deps, subjects, handles.workers, at_phase, frame)?;
                    subjects.sort_unstable();
                    subjects.dedup();
                }
            }
        }
        let exp_cache = self.expansion_cache.get_or_insert_with(|| {
            blaze_own::Arc::new_in(crate::front_load::SharedExpansionCache::new(heap), heap.shared())
        });
        let lazy = heads_lazy.get_or_insert_with(|| {
            crate::front_load::ScopeRecords::new(lazy_snap, CrateGraph::len(&list), heap)
                .with_expansion_cache(blaze_own::Share::share(exp_cache))
        });
        let lazy_before = lazy.counts();
        let scope_records = HeadsScopeRecords::new(cache, lazy, preopened, at_phase);
        let scope_records = &scope_records;
        // Demand prioritizes crate setup. Once prepared, split signatures by
        // API relevance independently of the request's choice of body roots.
        let head_jobs = self.jobs;
        let private = crate::engine_check::private_heads(&task_files, handles.outlined, frame)?;
        let api = |task: &Task| head_jobs.split == HeadSplit::Rule && private.get(&task.planned.name) != Some(&true);
        for job in jobs.iter_mut() {
            job.tasks.sort_unstable_by_key(|task| (!api(task), task.planned.file, task.planned.name));
        }
        // 2. Each member's heads, at once, on the workers: first each crate's setup, once a crate
        // (`crate_setup`: its listing from the request's table, its lang index's reads, its
        // receiver pointers and theirs), then its tasks cut into split jobs (`split_count`),
        // each over a source and recorders of its own (`heads_of`), all crates' splits at once.
        let procs = names.stage().names.as_ref().and_then(|names| names.procs());
        let root = handles.root;
        let fs = &handles.env.fs;
        let outlined = handles.outlined;
        let clock = handles.clock;
        let subjects = &subjects[..];
        let expansion_reads = self.freeze != HeadUnits::NoExpansionReads;
        type Ran<'p> = HeadSplitRan<'p>;
        type Setup<'p> = CrateSetupRan<'p>;
        // The request's crate listings, lent to every worker as the frozen heads are.
        let listings: &Listings = self.listings.get_or_insert_with(|| Listings::new(heap, head_jobs.listings, Some(snapshot_owner.clone()), handles.tool));
        for (input, records) in cache.slots().iter().copied().flatten() {
            listings.record_scope_key(records.key, input.at).map_err(|what| CliError::Text { what })?;
        }
        let board = handles.board;
        // Each crate's setup, each split job, and any closed-dep `ImplBucket` jobs overlap inside
        // one worker scope so idle cores during `HeadsSetup` and `HeadsSplit` build dep tables.
        let mut setups: SVec<'p, (Setup<'p>, u64)> = SVec::with_capacity_in(jobs.len(), at_phase);
        let mut closed_worked: SVec<'p, ClosedWorked<'p>> = SVec::with_capacity_in(closed_jobs.len(), at_phase);
        let splits: SVec<'p, HeadShard>;
        let mut arrived: SVec<'p, (u32, (Ran<'p>, u64))> = SVec::new_in(at_phase);
        let (total, most_splits, split_files);
        {
            let max_workers = handles.workers;
            // Plan both lists before spawning. The stable job indices still own the outputs.
            let setup_dispatch = ready_order(jobs.iter().map(|job| {
                (job.tasks.len().widen_to::<u64>(), job.tasks.iter().any(|task| handles.is_reachable(task.planned.name)))
            }), g)?;
            let closed_dispatch = ready_order(closed_jobs.iter().map(|(_, job)| {
                (impl_job_weight(job, g).widen_to::<u64>(), handles.is_reachable(job.task.planned.name))
            }), g)?;
            let scope = cx.scope();
            scope.narrow_workers(handles.workers, Class::Foreground);
            let mut running = Vec::with_capacity_in(jobs.len(), frame);
            for at in setup_dispatch.into_iter() {
                let Some(job) = jobs.get(at) else { continue };
                let checkout = crate::source_tree::CheckoutBinding::capture();
                running.push((
                    at,
                    scope.may_overlap("engine heads: a crate's setup", HEADS_FRAME, move |cx: &Cx| {
                        let _checkout = checkout.enter();
                        let began = clock.now();
                        let made = work::unwinding(|| crate_setup(cx, root, fs, outlined, packs, corrected, procs, job, scope_records, subjects, view, heap, listings, snapshot, at_phase));
                        Ok::<_, Infallible>((made, clock.now().since(began).map_or(0, crate::engine_times::ns), crate::engine_times::ns(began.since_start())))
                    }),
                ));
            }
            let mut running_closed = Vec::with_capacity_in(closed_jobs.len(), frame);
            for at in closed_dispatch.into_iter() {
                let Some((_, job)) = closed_jobs.get(at) else { continue };
                let checkout = crate::source_tree::CheckoutBinding::capture();
                running_closed.push((
                    at,
                    scope.may_overlap("engine impl tables (closed dep)", HEADS_FRAME, move |cx: &Cx| {
                        let _checkout = checkout.enter();
                        let began = clock.now();
                        let made = if board.stopping().is_some() {
                            Ok(Err(NOT_BEGUN))
                        } else {
                            work::unwinding(|| tables_of(cx, root, fs, outlined, packs, corrected, procs, job, scope_records, &[], at_cells, heap, listings, snapshot, max_workers, None, at_phase))
                        };
                        Ok::<_, Infallible>((made, clock.now().since(began).map_or(0, crate::engine_times::ns), crate::engine_times::ns(began.since_start())))
                    }),
                ));
            }
            let mut setups_paired: Vec<(usize, (Setup<'p>, u64)), &Frame> = Vec::with_capacity_in(jobs.len(), frame);
            let mut stopped = None;
            for (at, handle) in running.into_iter() {
                match handle.join(cx) {
                    Ok((made, ns, start)) => {
                        times.job(crate::engine_times::Step::HeadsSetup, start, start.saturating_add(ns));
                        setups_paired.push((at, (made, ns)));
                    }
                    Err(error) => {
                        stopped.get_or_insert(error);
                    }
                }
            }
            // Rule 25: restore exact original `jobs` order for `setups`.
            setups_paired.sort_unstable_by_key(|(at, _)| *at);
            setups.extend(setups_paired.into_iter().map(|(_, one)| one));
            // Join closed-dep `ImplBucket` jobs (which overlapped with `HeadsSetup` from t=0) and
            // publish their tables onto `shelf` BEFORE `HeadsSplit` starts so `OnceConsts` runs
            // `Buckets::admit_tables` through `TableSet::paged` instead of scanning unfiled impls.
            let mut closed_paired: SVec<'p, (usize, ClosedWorked<'p>)> = SVec::with_capacity_in(closed_jobs.len(), at_phase);
            for (at, handle) in running_closed.into_iter() {
                match handle.join(cx) {
                    Ok((made, ns, start)) => {
                        times.job(crate::engine_times::Step::HeadsTables, start, start.saturating_add(ns));
                        closed_paired.push((at, ClosedWorked { made, ns, shelved: false }));
                    }
                    Err(error) => {
                        stopped.get_or_insert(error);
                    }
                }
            }
            // Rule 25: restore exact original `closed_jobs` order before shelving and merging rows.
            closed_paired.sort_unstable_by_key(|(at, _)| *at);
            closed_worked.extend(closed_paired.into_iter().map(|(_, worked)| worked));
            scope.join(cx).map_err(CliError::Pool)?;
            // A failed handle leaves a hole in the sorted results. Never zip
            // those rows with the full job list and shelf another crate's table.
            if let Some(error) = stopped {
                return Err(CliError::Pool(error));
            }
            // Do not fan a single stale file out into every task in its crate.
            for (setup, _) in setups.iter() {
                if let Ok(Err(HeadAbort::Incomplete(what))) = setup {
                    return Err(CliError::Text { what: *what });
                }
            }
            for ((_, job), result) in closed_jobs.iter().zip(closed_worked.iter_mut()) {
                if let Ok(Ok(one)) = &result.made {
                    match shelf.upsert_framed(job.krate, &one.payload) {
                        Ok(()) => {
                            result.shelved = true;
                        }
                        Err(err) => {
                            result.made = Ok(Err(shelf_error_reason(err)));
                            result.shelved = false;
                        }
                    }
                }
            }
            {
                let work = jobs.iter().zip(setups.iter()).enumerate().filter_map(|(job, (holder, (setup, _)))| {
                    let Ok(Ok(setup)) = setup else { return None };
                    let api_end = holder.tasks.partition_point(api);
                    Some(HeadWork { job, tasks: &holder.tasks, weights: &setup.task_weights, api_end })
                });
                let plan = plan_head_shards(work, head_jobs.split, workers, at_phase)?;
                total = plan.total;
                split_files = plan.split_files;
                most_splits = plan.most_splits;
                splits = plan.shards;
                let dispatch = ready_order(splits.iter().map(|shard| (shard.weight, shard.api)), g)?;
                // All split workers and recursive owners borrow one set of checks
                // while the shelf and the request's aligned pages are pinned.
                let pages = SharedPages::new(once);
                let split_scope = cx.scope();
                split_scope.narrow_workers(handles.workers, Class::Foreground);
                // Persistent work-stealing workers (one `FreezeScratch` and one `crate_frame` per
                // worker instead of per split), then merged in split order ([`in_split_order`]).
                arrived.reserve(splits.len());
                let worker_count = plan.worker_count;
                let steal_cursor = CachePadded::new(AtomicUsize::new(0));
                let steal_cursor_ref = &steal_cursor;
                let worker_env = HeadsWorkerEnv {
                    root,
                    fs,
                    outlined,
                    packs,
                    corrected,
                    procs,
                    list: &list,
                    jobs: jobs.as_slice(),
                    setups: &setups[..],
                    splits: splits.as_slice(),
                    dispatch: dispatch.as_slice(),
                    scope_records,
                    subjects,
                    view,
                    expansion_reads,
                    interface_reads,
                    heap,
                    once,
                    pages: &pages,
                    shelf: &*shelf,
                    listings,
                    plant: head_jobs.listings,
                    on_board: OnBoard { board, clock, shows },
                    snapshot,
                    at_phase,
                    max_workers: workers,
                };
                let mut running_workers = Vec::with_capacity_in(worker_count, frame);
                for _ in 0..worker_count {
                    let checkout = crate::source_tree::CheckoutBinding::capture();
                    running_workers.push(split_scope.may_overlap("engine heads", HEADS_FRAME, move |cx: &Cx| {
                        let _checkout = checkout.enter();
                        Ok::<_, Infallible>(steal_head_splits(cx, worker_env, steal_cursor_ref))
                    }));
                }
                for handle in running_workers.into_iter() {
                    match handle.join(cx) {
                        Ok(batch) => {
                            for (at, (made, ns), start) in batch.into_iter() {
                                times.job(crate::engine_times::Step::HeadsSplit, start, start.saturating_add(ns));
                                arrived.push((at, (made, ns)));
                            }
                        }
                        Err(error) => {
                            stopped.get_or_insert(error);
                        }
                    }
                }
                split_scope.join(cx).map_err(CliError::Pool)?;
            }
            read.add_by_need(by_need_delta(lazy.counts(), lazy_before));
            if let Some(error) = stopped {
                return Err(CliError::Pool(error));
            }
        }
        let worked = merge_head_shards(arrived, splits.len(), head_jobs.merge, at_phase, once, g)?;
        // 3. Each unit's results gathered by task (units in prefix order, a unit's splits in task
        // order), then each task as the engine's row, in task order.
        let acc = |accs: &[(Task, UnitsMade<'p>)], task: &Task| -> Option<usize> { accs.binary_search_by_key(&task.planned.name, |(one, _)| one.planned.name).ok() };
        let mut worked = worked.into_iter();
        let mut cursor = 0usize;
        let mut busy = 0usize;
        for (at, (job, (setup, setup_ns))) in jobs.iter().zip(setups.iter()).enumerate() {
            // The setup's time shared by the crate's tasks, as a job's was.
            let each = u64::try_from(job.tasks.len()).unwrap_or(1).max(1);
            for task in job.tasks.iter() {
                if let Some(i) = acc(&accs, task) {
                    accs[i].1.ns = accs[i].1.ns.saturating_add(*setup_ns / each);
                }
            }
            match setup {
                Ok(Ok(_)) => {}
                Ok(Err(HeadAbort::Incomplete(what))) => return Err(CliError::Text { what: *what }),
                // The scope's records not opened, or its lang index or listing refused
                // (`crate_setup`): a function of the graph's cell (the packs) and each scope
                // crate's names cell, unless a pack failed on the machine (owed).
                Ok(Err(HeadAbort::Refused(why))) => {
                    let why = *why;
                    let owed = packs.refused().is_some();
                    let cells: &[CellId] = if owed { &[] } else { &job.cells };
                    for task in job.tasks.iter() {
                        if let Some(i) = acc(&accs, task) {
                            accs[i].1.fail(why, cells, owed);
                        }
                    }
                    continue;
                }
                // A panic is not a function of reads: owed, entered again each request (rule 20).
                Err(work::Panicked) => {
                    for task in job.tasks.iter() {
                        if let Some(i) = acc(&accs, task) {
                            accs[i].1.fail("its crate's head setup panicked; that crate's heads alone failed", &[], true);
                        }
                    }
                    continue;
                }
            }
            while let Some(split) = splits.get(cursor).filter(|split| bstd::int::idx(split.job) == at) {
                cursor += 1;
                let (ran, ns) = worked.next().ok_or_else(|| CliError::Text {
                    what: "missing result for a planned head shard (engine_heads.rs)",
                })?;
                let tasks = job.tasks.get(bstd::int::idx(split.from)..bstd::int::idx(split.to))
                    .ok_or(CliError::Text { what: "head shard exceeds its crate's tasks" })?;
                let each = u64::try_from(tasks.len()).unwrap_or(1).max(1);
                let made = match ran {
                    Ok(Ok(made)) => made,
                    Ok(Err(HeadAbort::Incomplete(what))) => return Err(CliError::Text { what }),
                    // A shard with incomplete source or recorder reads has no reusable
                    // dependency set. Retry it even when the names keys are unchanged.
                    Ok(Err(HeadAbort::Refused(why))) => {
                        for task in tasks.iter() {
                            if let Some(i) = acc(&accs, task) {
                                accs[i].1.ns = accs[i].1.ns.saturating_add(ns / each);
                                accs[i].1.fail(why, &[], true);
                            }
                        }
                        continue;
                    }
                    // A panic fails its split's tasks alone, owed (rule 20): the crate's other
                    // splits, and every other crate's, stand.
                    Err(work::Panicked) => {
                        for task in tasks.iter() {
                            if let Some(i) = acc(&accs, task) {
                                accs[i].1.ns = accs[i].1.ns.saturating_add(ns / each);
                                accs[i].1.fail("a run of its crate's head tasks panicked; those tasks alone failed", &[], true);
                            }
                        }
                        continue;
                    }
                };
                if made.len() > tasks.len() {
                    return Err(CliError::Text { what: "a head shard returned more rows than tasks (engine_heads.rs)" });
                }
                if !made.is_empty() {
                    busy += 1;
                }
                // A stop refused the tasks from `ran` on before they began (`heads_of`): each owed
                // (no read), and the driver stops before the merge (engine_status.rs).
                let ran = made.len();
                for task in tasks.iter().skip(ran) {
                    if let Some(i) = acc(&accs, task) {
                        accs[i].1.fail(NOT_BEGUN, &[], true);
                    }
                }
                for (task, one) in tasks.iter().zip(made) {
                    let Some(i) = acc(&accs, task) else { continue };
                    let (task_ns, task_label) = match &one {
                        Ok(head) => (head.ns, head.label),
                        Err(failed) => (failed.ns, failed.label),
                    };
                    accs[i].1.ns = accs[i].1.ns.saturating_add(task_ns);
                    if accs[i].1.label.is_none() {
                        accs[i].1.label = task_label;
                    }
                    // The tests' observer of one unit's read list (engine_heads_once_tests.rs:
                    // which task and unit hold the longest list, under each strategy).
                    #[cfg(test)]
                    crate::engine_heads_once::OnceCounts::observe_unit_reads(
                        task.planned.name,
                        job.prefix,
                        match &one {
                            Ok(head) => &head.reads,
                            Err(failed) => &failed.reads,
                        },
                    );
                    match one {
                        Ok(one) => accs[i].1.take(job.prefix, one),
                        Err(failed) => accs[i].1.fail(failed.why, &failed.reads, failed.incomplete_reads),
                    }
                }
            }
        }
        // Every split was merged (`in_split_order` answered each): one left is this function's
        // bug, named (rule 3).
        if cursor != splits.len() || worked.next().is_some() {
            return Err(CliError::Text { what: "the head split jobs' results were not each merged into their crate's tasks (engine_heads.rs `run_items`)" });
        }
        let mut heads_failed: Vec<crate::engine_head_notes::Refused, &Frame> = Vec::new_in(frame);
        let mut counts = UnitCounts::default();
        let mut units: SVec<'p, [u8; 8]> = SVec::new_in(at_phase);
        // The cells this phase's head tasks define, every unit's (a refused task defines none),
        // plus already-completed closed-dep `ImplBucket` defines so `OnceConsts` `TableRead::Impls`
        // reads observe today's exact digests without a spurious wave-1 re-entry.
        let today = crate::engine_scope_reads::job_cells(
            accs.iter()
                .map(|(task, made)| (task.planned.name, made.first.as_ref().filter(|_| made.failed.is_none()).map(|one| &one.defines[..])))
                .chain(closed_jobs.iter().zip(closed_worked.iter()).map(|((_, job), res)| {
                    (job.task.planned.name, res.made.as_ref().ok().and_then(|r| r.as_ref().ok()).map(|one| &one.defines[..]))
                })),
        );
        require_producers(&mut accs, tasks, &today, view, at_phase, g);
        // Track top-5 slowest `Signature` tasks and keep human-readable labels for `profile.txt`.
        let mut top_slow: [Option<(Name, Name, Option<&'static str>, u64)>; 5] = [None; 5];
        for (task, mut made) in accs.into_iter() {
            times.push(task.planned.name, made.ns);
            if let Some(entry_name) = made.label {
                self.task_labels.push((task.planned.name, entry_name));
            }
            if made.ns > 0 {
                for i in 0..top_slow.len() {
                    if top_slow[i].map_or(true, |(_, _, _, prev)| made.ns > prev) {
                        for j in (i + 1..top_slow.len()).rev() {
                            top_slow[j] = top_slow[j - 1];
                        }
                        top_slow[i] = Some((task.planned.name, task.planned.file, made.label, made.ns));
                        break;
                    }
                }
            }
            // One unit's failure fails the task whole: its row is refused on the union of what
            // each failing unit read (owed when one panicked).
            if let Some((why, cells, owed)) = made.failed {
                let cells: &[CellId] = if owed { &[] } else { &cells };
                refuse(&task, why, cells, buffer);
                continue;
            }
            // Each whole holding unit ran it and none failed, so one froze it (`heads_of` makes
            // one result a task); none is a bug of this function, said by name (rule 3).
            let Some(one) = made.first else {
                refuse(&task, "no unit that holds its file froze it, and none failed (engine_heads.rs `run_items`)", &made.reads, buffer);
                continue;
            };
            // Its record's payload: the runs, then the run facts ([`ctor_facts`]).
            let mut payload = one.payload;
            if let Err(why) = ctor_facts(one.ctors, one.adt_failed, &mut payload, at_phase) {
                refuse(&task, why, &made.reads, buffer);
                continue;
            }
            let mut defines: SVec<'a, (Cell, ContentId)> = SVec::with_capacity_in(one.defines.len(), alloc);
            defines.extend(one.defines.iter().copied());
            if defines.len() > 1 {
                defines.sort_unstable_by_key(|(cell, _)| *cell);
                defines.dedup_by_key(|(cell, _)| *cell);
            }
            // Deduplicate `CellId`s (48 B) BEFORE resolving digests into `(CellId, ContentId)`
            // (80 B) so multi-unit duplicates never query `today`/`view.cell` twice and `reads`
            // allocates exact deduplicated capacity in `alloc` already in sorted order.
            if made.reads.len() > 1 {
                made.reads.sort_unstable();
                made.reads.dedup();
            }
            let mut reads: SVec<'a, (CellId, ContentId)> = SVec::with_capacity_in(made.reads.len(), alloc);
            reads.extend(made.reads.iter().map(|id| (*id, crate::engine_scope_reads::today(&today, id).unwrap_or_else(|| view.cell(id)))));
            let unique_names = crate::adjacent_runs(&reads, |a, b| a.0.of == b.0.of).count();
            let mut record_reads: std::vec::Vec<(Name, ContentId), Global> = std::vec::Vec::with_capacity_in(unique_names, Global);
            for group in crate::adjacent_runs(&reads, |a, b| a.0.of == b.0.of) {
                if let Some((id, digest)) = group.first() {
                    record_reads.push((id.of, *digest));
                }
            }
            let name = task.planned.name;
            // Each head it could not freeze, under each unit: a head note a cell (a reader of
            // either unit's cell quotes its own), one finding a head by path and reason.
            let findings = if one.failed.is_empty() {
                0
            } else {
                heads_failed.extend(one.failed.iter().map(|&(cell, head, cause)| crate::engine_head_notes::Refused { name, cell: Some(cell), head, cause }));
                let mut said: SVec<'p, (&'static str, &'static str)> = SVec::with_capacity_in(one.failed.len(), at_phase);
                said.extend(one.failed.iter().map(|(_, head, cause)| (*head, cause.group)));
                if said.len() > 1 {
                    said.sort_unstable();
                    said.dedup();
                }
                u32::try_from(said.len()).unwrap_or(u32::MAX)
            };
            // The counts: each (item, cell, unit) once so multiple module mounts in one unit each
            // count as a frozen cell; an item frozen under 2+ distinct units is counted shared.
            let mut items = one.items;
            if let &[(_, _, unit)] = items.as_slice() {
                counts.frozen = counts.frozen.saturating_add(1);
                counts.items = counts.items.saturating_add(1);
                if !units.contains(&unit) {
                    units.push(unit);
                }
            } else if !items.is_empty() {
                items.sort_unstable();
                items.dedup();
                counts.frozen = counts.frozen.saturating_add(u32::try_from(items.len()).unwrap_or(u32::MAX));
                for run in crate::adjacent_runs(&items, |a, b| a.0 == b.0) {
                    counts.items = counts.items.saturating_add(1);
                    let first_unit = run.first().map(|entry| entry.2);
                    if run.iter().any(|entry| Some(entry.2) != first_unit) {
                        counts.shared = counts.shared.saturating_add(1);
                    }
                }
                for &(_, _, unit) in items.iter() {
                    if !units.contains(&unit) {
                        units.push(unit);
                    }
                }
            }
            let out = made.out.finish();
            for &(cell, bloom) in made.blooms.iter() {
                if bloom.0 != 0 {
                    self.reader_blooms.push((cell, name, bloom));
                }
            }
            made.semantic_deps.sort_unstable();
            made.semantic_deps.dedup();
            let bsd1_bytes = crate::unused_deps::encode_semantic_deps(&made.semantic_deps, Global);
            let bsd1_key = crate::unused_deps::semantic_deps_key(&bsd1_bytes);
            self.semantic_deps_pending.push((bsd1_key, bsd1_bytes));
            let semantic_deps_part = Some(blaze_drive::Part {
                name: crate::unused_deps::semantic_deps_part_name(name),
                locate: blaze_drive::Locate::Source(bsd1_key.0),
                place: 0,
            });
            buffer.done.push(Done { name, key: task.key, out, defines, reads, findings, failed: false });
            self.made.push(Made { name, out, reads: record_reads, payload, semantic_deps_part });
        }
        counts.units = u32::try_from(units.len()).unwrap_or(u32::MAX);
        for (task_name, file_name, entry_label, ns) in top_slow.into_iter().flatten() {
            let file_path = handles
                .outlined
                .binary_search_by(|one| one.name.cmp(&file_name))
                .ok()
                .and_then(|at| handles.outlined.get(at))
                .and_then(|one| core::str::from_utf8(&one.path).ok());
            let label = match (file_path, entry_label) {
                (Some(path), Some(entry)) => crate::engine_head_notes::leak(g, format_args!("{path}::{entry}")),
                (Some(path), None) => crate::engine_head_notes::leak(g, format_args!("{path}")),
                (None, Some(entry)) => entry,
                (None, None) => crate::engine_head_notes::leak(g, format_args!("{task_name:?}")),
            };
            counts.slowest.push(label, ns);
        }
        let mut merged_slowest = self.units.slowest;
        merged_slowest.merge(&counts.slowest);
        // Summed over the request's Heads phases (the units: the most one phase froze under).
        // The jobs: summed over the phases, as the freezes (the most splits: the most of any).
        let count = |n: usize| u32::try_from(n).unwrap_or(u32::MAX);
        self.units = UnitCounts {
            frozen: self.units.frozen.saturating_add(counts.frozen),
            items: self.units.items.saturating_add(counts.items),
            units: self.units.units.max(counts.units),
            shared: self.units.shared.saturating_add(counts.shared),
            tasks: self.units.tasks.saturating_add(count(total)),
            crate_jobs: self.units.crate_jobs.saturating_add(count(jobs.len())),
            split_jobs: self.units.split_jobs.saturating_add(count(splits.len())),
            busy: self.units.busy.saturating_add(count(busy)),
            busy_floor: self.units.busy_floor.saturating_add(count(workers.min(total))),
            most_splits: self.units.most_splits.max(count(most_splits)),
            split_files: self.units.split_files.saturating_add(count(split_files)),
            listings: listings.counts(),
            slowest: merged_slowest,
        };
        if !self.task_labels.is_empty() {
            self.task_labels.sort_unstable_by_key(|(name, _)| *name);
            self.task_labels.dedup_by_key(|(name, _)| *name);
        }
        self.refused.extend(heads_failed);
        self.made.sort_unstable_by_key(|one| one.name);
        Ok(closed_worked)
    }
}

/// What a head task not begun because of a stop is refused for (engine_status.rs; as
/// engine_bodies.rs `run_bodies` refuses a body).
pub(crate) const NOT_BEGUN: &str = "not checked: the command was stopped by a signal before this head task began (engine_status.rs)";

/// Where a job's head tasks say they run (engine_status.rs `Board`): each task started and done
/// on the board by the one unit that shows it (`run_items`'s `shows`, by (name, prefix)), and
/// the stop asked before each task, in every unit.
#[derive(Clone, Copy)]
struct OnBoard<'b> {
    board: &'b crate::engine_status::Board<'b>,
    clock: &'b bstd::clock::Clock,
    shows: &'b [(Name, [u8; 8])],
}

impl OnBoard<'_> {
    /// Whether this unit shows task `name` on the board.
    fn shows(&self, name: Name, prefix: [u8; 8]) -> bool {
        self.shows.binary_search(&(name, prefix)).is_ok()
    }
}

/// A head task's label on the board: its entry's name as its text shows it, else the task.
fn board_label(entry_name: Option<&str>, name: Name) -> crate::engine_status::Label {
    match entry_name {
        Some(shown) if !shown.is_empty() => crate::engine_status::Label::of(shown),
        None | Some(_) => crate::engine_status::Label::debug(&name),
    }
}

/// Canonical position in a unit's sorted task list. Dispatch never changes the ordinal.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct HeadShard {
    merge_index: u32,
    job: u32,
    from: u32,
    to: u32,
    weight: u64,
    api: bool,
}

/// Independent leaves of the outer engine DAG. Equal weights use admission order.
pub(crate) fn ready_order(
    weights: impl ExactSizeIterator<Item = (u64, bool)>,
    g: Alloc<'static>,
) -> Result<Vec<usize, Alloc<'static>>, CliError> {
    let tasks = weights.len();
    if u32::try_from(tasks).is_err() {
        return Err(EngineCheckError::Schedule(SchedulerError::NodeLimit).into());
    }
    let mut order = Vec::with_capacity_in(tasks, g);
    if tasks <= 1 {
        order.extend(0..tasks);
        return Ok(order);
    }
    let mut dag = DagBuilder::new_in(g);
    let mut roots = with alloc = g { Scratch::new() };
    for (weight, reachable) in weights {
        let node = dag.add_node(weight);
        if reachable {
            with alloc = g { roots.push(node); }
        }
    }
    let mode = if roots.is_empty() || roots.len() == tasks {
        ScheduleMode::All
    } else {
        ScheduleMode::ReachableFirst { roots: &roots }
    };
    let mut scheduler = dag.build_scheduler_with_mode(PriorityMode::CriticalPathLpt, mode)
        .map_err(EngineCheckError::Schedule)?;
    while let Some(node) = scheduler.poll_ready() {
        order.push(bstd::int::idx(node.0));
        scheduler.complete(node).map_err(EngineCheckError::Schedule)?;
    }
    scheduler.check_progress().map_err(EngineCheckError::Schedule)?;
    Ok(order)
}

/// What a crate's split jobs share, made once a crate a phase by [`crate_setup`], each list
/// in phase memory so every split reads it in place on any worker and the phase's drop unmaps
/// every byte (zero `.leak_static()`). What cannot be shared: the records themselves (a reader
/// is one thread's, front2 source.rs `Records`), so a split opens them again over the same bytes
/// and borrows the setup's lang index. Its reads are included in `pointer_reads`.
struct CrateSetup<'p> {
    sized: Option<blaze_id::ItemKey>,
    /// The program's receiver pointer types (`Pointers::find`, once a crate).
    pointers: blaze_ladder::front2::receiver::Pointers,
    /// What finding the pointers and building the lang index read (engine_heads_once.rs `JobCx::pointer_reads`).
    pointer_reads: SVec<'p, CellId>,
    /// The scope names of the job's crates that are members, sorted.
    members: SVec<'p, Name>,
    /// Name-cell placement for all shards sharing this phase's view.
    crate_scopes: SVec<'p, crate::engine_heads_once::ScopeCrate>,
    /// The crate's listing, from the request's table.
    listing: &'static Listing,
    /// Owned lang-item index built once per crate setup and borrowed by every split job in
    /// `heads_of` with zero `Global` allocation and zero repeated `ItemsRecord` scans.
    index: blaze_ladder::front2::index::IndexIn,
    /// Per-task work weights (`1 + heads + calls`) computed in parallel on the setup worker.
    task_weights: SVec<'p, usize>,
}

#[derive(Debug, Clone, Copy)]
struct OpenScopeRefused;

impl OpenScopeRefused {
    const fn message(self) -> &'static str {
        "its crate's records could not be opened (run_names.rs `names_records`)"
    }
}

impl core::fmt::Display for OpenScopeRefused {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(self.message())
    }
}

/// Lazy `CrateEnv` table for head constant evaluation (`include_str!`/`include_bytes!`/`env!`):
/// builds `row_env` on demand for any crate in the split's scope that has no build script.
struct HeadEnvs<'n> {
    list: &'n blaze_world::crate_list::CrateList<'static>,
    own: usize,
    rest: &'n [crate::front_load::Unopened],
    frame: &'n Frame,
    made: Vec<core::cell::OnceCell<Option<&'n blaze_scope::crate_env::CrateEnv<'n>>>, &'n Frame>,
}

impl<'n> HeadEnvs<'n> {
    fn new(
        list: &'n blaze_world::crate_list::CrateList<'static>,
        own: usize,
        rest: &'n [crate::front_load::Unopened],
        frame: &'n Frame,
    ) -> HeadEnvs<'n> {
        let mut made = Vec::with_capacity_in(1 + rest.len(), frame);
        made.resize_with(1 + rest.len(), core::cell::OnceCell::new);
        HeadEnvs { list, own, rest, frame, made }
    }
}

impl<'n> crate::job_texts::EnvsByNeed<'n> for HeadEnvs<'n> {
    fn env_of(&self, krate: usize) -> Option<&'n blaze_scope::crate_env::CrateEnv<'n>> {
        let slot = self.made.get(krate)?;
        let world_at = if krate == 0 { self.own } else { self.rest.get(krate - 1)?.world_at };
        *slot.get_or_init(|| {
            if matches!(crate::body_types::owner_script(self.list, world_at), Ok(None)) {
                crate::body_types::row_env(self.list, world_at, None, None, self.frame).ok()
            } else {
                None
            }
        })
    }
}

/// A job's scope's records opened by need in `frame` (run_names.rs `names_records_over`): what
/// the setup, each split, and each impl tables job open, the one place a head job opens them.
#[expect(clippy::too_many_arguments, reason = "the names records' edge: each argument one input of them")]
fn open_scope_by_need<'n>(
    cx: &'n Cx,
    root: &'n bstd::fs::Dir<bstd::fs::ReadWrite>,
    fs: &'n bstd::fs::Fs,
    outlined: &'n [Outlined<'n>],
    crates: crate::run_names::ScopeCrates<'_, 'n>,
    packs: &'static crate::body_types::SyncLazyTrees<'static>,
    corrected: &'static [(u32, &'static str, &'static str)],
    procs: Option<&'static crate::proc_runner::ProcRunner<'static>>,
    envs: crate::run_names::Envs<'n>,
    frame: &'n Frame,
    g: Alloc<'static>,
    snapshot: &'n crate::store::StoreSnapshot,
) -> Result<crate::run_names::Opened<'n>, OpenScopeRefused> {
    let packs = ((packs, fs), Some(outlined));
    crate::run_names::names_records_envs(cx, root, crates, packs, corrected, crate::job_texts::Procs::of(procs), std::vec::Vec::new_in(Global), envs, Some(snapshot), None, frame, g)
        .map_err(|_| OpenScopeRefused)
}

/// Place setup reads identically for a scheduled owner and a recursive one.
fn setup_cell<'n>(
    base: Tables<'_, 'n>,
    subjects: &Subjects,
    members: &[Name],
    view: View<'_, '_>,
    labels: impl FnOnce() -> &'n [Crate<'n>],
    g: Alloc<'static>,
    read: blaze_ladder::front2::tables::recorder::TableRead,
) -> Result<Option<CellId>, &'static str> {
    let id = if read.is_source() {
        crate::engine_head_consts::source_read(base.records(), subjects, read).map_err(|unplaced| {
            let shown = crate::engine_head_consts::UnplacedIn { unplaced: &unplaced, crates: labels() };
            crate::engine_head_notes::leak(g, format_args!("placing a source read of the lang index or receiver pointer types: {shown}"))
        })?
    } else {
        cell_id(base, read).map_err(|why| crate::engine_head_notes::leak(g, format_args!("placing a read of the lang index or receiver pointer types: {why}")))?
    };
    Ok(id.map(|id| crate::engine_heads_once::coarse(members, names_read(view, id))))
}

/// One member crate's setup for its head tasks, on a worker, once a crate a phase: its records
/// opened in the job's frame, its lang rows, the `Sized` item, its lang index's reads, its
/// receiver pointers and their reads, its member crates, and its listing from the request's
/// table (made here when no job made it yet: [`Listings::listing`]).
#[expect(clippy::too_many_arguments, reason = "a worker's edge: each argument one handle of it")]
fn crate_setup<'p>(
    cx: &Cx,
    root: &bstd::fs::Dir<bstd::fs::ReadWrite>,
    fs: &bstd::fs::Fs,
    outlined: &[Outlined<'_>],
    packs: &'static crate::body_types::SyncLazyTrees<'static>,
    corrected: &'static [(u32, &'static str, &'static str)],
    procs: Option<&'static crate::proc_runner::ProcRunner<'static>>,
    job: &ItemJob<'_, '_>,
    scope_records: &HeadsScopeRecords<'_, '_, '_>,
    subjects: &Subjects,
    view: View<'_, '_>,
    heap: &'static blaze_own::Heap,
    listings: &Listings,
    snapshot: &crate::store::StoreSnapshot,
    at_phase: SharedAlloc<'p>,
) -> Result<CrateSetup<'p>, HeadAbort> {
    let frame = cx.frame();
    let g = heap.alloc();
    let crates = crate::run_names::ScopeCrates::ByNeed(scope_records.scope(job.own, &job.rest)?);
    let opened = open_scope_by_need(cx, root, fs, outlined, crates, packs, corrected, procs, crate::run_names::Envs { owner: None, rest: None }, frame, g, snapshot).map_err(OpenScopeRefused::message)?;
    let records = opened.records;
    let lang = job.lang.as_slice();
    let bump = frame.alloc(blaze_own::Erased::new(frame)).bump();
    let fa = bump.alloc();
    let unused = Recorder::new(RecorderOpts { alloc: fa });
    let base = Tables::new(TablesOpts { records, impls: None, lang_crates: lang, reads: &unused });
    // The constant evaluator's lang index; what it read is read by every head that evaluates
    // (engine_head_consts.rs).
    let lang_recorder = Recorder::new(RecorderOpts { alloc: fa });
    let index_in = blaze_ladder::front2::index::IndexIn::from_source_in(base.reading_into(&lang_recorder), lang, heap.shared());
    if let Some(why) = source_refusal(&opened, g) {
        return Err(HeadAbort::Incomplete(why));
    }
    let index_in = index_in.map_err(|_| "two crates of its scope declare one lang item, so its constants have no index (front2 index.rs `LangTwice`)")?;
    let sized = index_in.borrow().lang("sized");
    // The scope names of the job's crates that are members, sorted: every other crate's names
    // reads are kept at its record's `WHOLE` (engine_heads_once.rs `coarse`).
    let mut members: SVec<'p, Name> = SVec::new_in(at_phase);
    let mut crate_scopes = SVec::with_capacity_in(1 + job.rest.len(), at_phase);
    for key in core::iter::once(job.own.records.key).chain(job.rest.iter().map(|one| one.key)) {
        let prefix = key.prefix();
        let scope = blaze_drive::key::crate_scope_name(&key);
        let is_member = subjects.binary_search_by(|row| row.prefix.cmp(&prefix)).is_ok();
        if is_member {
            members.push(scope);
        }
        let has_cells = is_member && view.cell(&CellId { of: scope, cell: CELLS }) != blaze_drive::key::ABSENT;
        crate_scopes.push(crate::engine_heads_once::ScopeCrate { prefix, scope, is_member, has_cells });
    }
    crate_scopes.sort_unstable_by_key(|c| c.prefix);
    members.sort_unstable();
    members.dedup();
    let place_setup = |read| {
        let result = setup_cell(base, subjects, &members, view, || scope_labels(job.own, &job.rest, frame), g, read);
        result.map_err(|why| HeadAbort::Incomplete(source_refusal(&opened, g).unwrap_or(why)))
    };
    let mut pointer_reads: SVec<'p, CellId> = SVec::new_in(at_phase);
    for one in lang_recorder.finish().map_err(|_| HeadAbort::Incomplete("its lang index read more names cells than the recorder holds (front2 tables/recorder.rs)"))?.iter() {
        pointer_reads.extend(place_setup(*one)?);
    }
    // The program's receiver pointer types (`Box`, `Rc`, `Arc`, `Pin`), once a crate as front2
    // project.rs `ProjectWorld::new` finds them: without them every struct receiver
    // (`self: Pin<&mut Self>`) is a gap and `Future`'s and `Stream`'s dyn-compatibility verdicts
    // are `Gap` (lane FL2's finding, fixed by lane H9). What finding them read beyond the lang
    // index (alloc's `crate::rc::Rc` and `crate::sync::Arc` resolved from `Box`'s module) is
    // every cell's read along with the lang rows above (engine_heads_once.rs `JobCx::pointer_reads`).
    let pointer_recorder = Recorder::new(RecorderOpts { alloc: fa });
    // The borrowed view is a temporary of this statement: an `Index<'n>`'s drop glue reaches
    // its `Alloc<'n>` (front2 index.rs IndexOwned; Vec's `Drop` takes no `#[may_dangle]`
    // allocator), so a view kept in scope where `index_in` moves into the setup is E0505.
    let pointers = blaze_ladder::front2::receiver::Pointers::find(&index_in.borrow(), blaze_ladder::resolve::Paths { names: base.reading_into(&pointer_recorder) });
    if let Some(why) = source_refusal(&opened, g) {
        return Err(HeadAbort::Incomplete(why));
    }
    for one in pointer_recorder.finish().map_err(|_| HeadAbort::Incomplete("finding its receiver pointer types read more names cells than the recorder holds (front2 tables/recorder.rs)"))?.iter() {
        pointer_reads.extend(place_setup(*one)?);
    }
    pointer_reads.sort_unstable();
    pointer_reads.dedup();
    // The crate at 0 is this job's unit (run_names.rs `names_records` opens the job's own first).
    let crate_key = NamesSource::crate_key(records, 0).ok_or("its crate has no key in its own records (front2 source.rs `crate_key`)")?;
    if crate_key.prefix() != job.prefix {
        return Err(HeadAbort::Refused(NOT_OWN_FIRST));
    }
    let over = (job.own.records.key == crate_key).then_some(&job.own.records).ok_or("its crate is not the first of the crates its records were opened over (run_names.rs `names_records`)")?;
    let at = ListingKey { krate: crate_key.0.0, subjects: subjects_digest(subjects, job.prefix).0 };
    let listing = listings.listing_with_cx(Some(cx), records, over, 0, at, subjects);
    if let Some(why) = source_refusal(&opened, g) {
        return Err(HeadAbort::Incomplete(why));
    }
    let listing = listing.map_err(|why| why.words(heap.alloc()))?;
    if let Some(why) = packs.refused() {
        return Err(HeadAbort::Incomplete(why));
    }
    // Weight each Signature task by `1 + heads + calls` (from `listing`) in parallel on this
    // worker so the coordinator never does O(tasks * log(heads)) binary searches serially.
    let mut task_weights: SVec<'p, usize> = SVec::with_capacity_in(job.tasks.len(), at_phase);
    for task in job.tasks.iter() {
        let name = task.planned.name;
        let w = 1usize
            .saturating_add(listing.of_entry(name).len())
            .saturating_add(listing.calls_of(name).len());
        task_weights.push(w);
    }
    Ok(CrateSetup { sized, pointers, pointer_reads, members, crate_scopes, listing, index: index_in, task_weights })
}

/// Reset threshold for `heads_of`'s per-split bump scratch frame: once a batch's scratch
/// stores, `OwnedRecorder`s, and `SeededHeads` tables pass this mark, the batch finishes,
/// drops them cleanly, and resets the frame (trimming committed pages back to
/// [`HEADS_SCRATCH_KEEP`]). Both scale inversely past [`HEADS_FRAME_CAP_BASE_WORKERS`] cores so
/// 64–128 core machines stay within a fixed aggregate frame budget while 8–18 core Macs keep full
/// working-set caps.
const HEADS_SCRATCH_RESET_AT: usize = 128 << 20;
const HEADS_SCRATCH_KEEP: usize = 8 << 20;
const HEADS_FRAME_CAP_BASE_WORKERS: usize = 18;
const HEADS_SCRATCH_RESET_MIN: usize = 4 << 20;
const HEADS_SCRATCH_KEEP_MIN: usize = 1 << 20;

/// Returns `(reset_at, keep)` for a `heads_of` worker's scratch frame scaled inversely with
/// active worker count.
const fn heads_scratch_caps(workers: usize) -> (usize, usize) {
    let w = if workers == 0 { 1 } else { workers };
    if w <= HEADS_FRAME_CAP_BASE_WORKERS {
        return (HEADS_SCRATCH_RESET_AT, HEADS_SCRATCH_KEEP);
    }
    let reset = HEADS_SCRATCH_RESET_AT.saturating_mul(HEADS_FRAME_CAP_BASE_WORKERS) / w;
    let keep = HEADS_SCRATCH_KEEP.saturating_mul(HEADS_FRAME_CAP_BASE_WORKERS) / w;
    (
        if reset < HEADS_SCRATCH_RESET_MIN { HEADS_SCRATCH_RESET_MIN } else { reset },
        if keep < HEADS_SCRATCH_KEEP_MIN { HEADS_SCRATCH_KEEP_MIN } else { keep },
    )
}

/// The worker transfers rows and their recursive memo together. Neither borrows scratch.
struct HeadShardOutput<'p> {
    rows: HeadRows<'p>,
    outcomes: crate::engine_heads_once::ShardOutcomes<'p>,
}

/// Validate every ordinal before publishing any outcome. Both the request
/// table and the stage accumulator consume the same canonical sequence.
fn merge_head_shards<'p>(
    arrived: SVec<'p, (u32, (HeadSplitRan<'p>, u64))>,
    count: usize,
    plant: MergePlant,
    alloc: SharedAlloc<'p>,
    once: &crate::engine_heads_once::HeadsOnce,
    g: Alloc<'static>,
) -> Result<SVec<'p, (HeadRun<HeadRows<'p>>, u64)>, CliError> {
    let ordered = in_split_order(arrived, count, plant, alloc)
        .map_err(|error| CliError::Text { what: crate::engine_head_notes::leak(g, format_args!("{error}")) })?;
    // Every worker has joined. A dependency fault may have arrived after
    // another worker's final check but before publication.
    if let Some(what) = once.dependency_fault() {
        return Err(CliError::Text { what });
    }
    let mut committed = SVec::with_capacity_in(count, alloc);
    for (ran, elapsed) in ordered {
        // Release each provisional memo as soon as the request owns its unique rows.
        let rows = match ran {
            Ok(Ok(output)) => {
                // A failed placement can invalidate reads after recursion has
                // produced a provisional memo. Drop the whole shard together.
                if let Some(why) = output.rows.iter().find_map(|row| {
                    row.as_ref().err().filter(|failure| failure.incomplete_reads).map(|failure| failure.why)
                }) {
                    committed.push((Ok(Err(HeadAbort::Incomplete(why))), elapsed));
                    continue;
                }
                output.outcomes.commit(once)
                    .map_err(|error| CliError::Text { what: crate::engine_head_notes::leak(g, format_args!("{error}")) })?;
                Ok(Ok(output.rows))
            }
            Ok(Err(why)) => Ok(Err(why)),
            Err(panic) => Err(panic),
        };
        committed.push((rows, elapsed));
    }
    Ok(committed)
}

type HeadRows<'p> = SVec<'p, Result<WorkedHead<'p>, HeadFailed<'p>>>;
/// A source or recorder fault voids the evaluation. A semantic refusal
/// belongs to the tasks themselves and still follows normal placement.
enum HeadAbort {
    Incomplete(&'static str),
    Refused(&'static str),
}

impl From<&'static str> for HeadAbort {
    fn from(why: &'static str) -> Self {
        Self::Refused(why)
    }
}

type HeadRun<T> = Result<Result<T, HeadAbort>, work::Panicked>;
type HeadSplitRan<'p> = HeadRun<HeadShardOutput<'p>>;
type CrateSetupRan<'p> = HeadRun<CrateSetup<'p>>;

#[derive(Clone, Copy)]
struct HeadsWorkerEnv<'e, 'a, 'p, 'r, 'h> {
    root: &'e bstd::fs::Dir<bstd::fs::ReadWrite>,
    fs: &'e bstd::fs::Fs,
    outlined: &'e [Outlined<'h>],
    packs: &'static crate::body_types::SyncLazyTrees<'static>,
    corrected: &'static [(u32, &'static str, &'static str)],
    procs: Option<&'static crate::proc_runner::ProcRunner<'static>>,
    list: &'e blaze_world::crate_list::CrateList<'static>,
    jobs: &'e [ItemJob<'r, 'p>],
    setups: &'e [(CrateSetupRan<'p>, u64)],
    splits: &'e [HeadShard],
    dispatch: &'e [usize],
    scope_records: &'e HeadsScopeRecords<'r, 'e, 'p>,
    subjects: &'e Subjects,
    view: View<'e, 'a>,
    expansion_reads: bool,
    interface_reads: bool,
    heap: &'static blaze_own::Heap,
    once: &'e crate::engine_heads_once::HeadsOnce,
    pages: &'e SharedPages<'e>,
    shelf: &'e ImplShelf,
    listings: &'e Listings,
    plant: ListingsPlant,
    on_board: OnBoard<'e>,
    snapshot: &'e crate::store::StoreSnapshot,
    at_phase: SharedAlloc<'p>,
    max_workers: usize,
}

/// Claim one shard at a time. Only the empty frames survive between claims, so a
/// worker's dispatch history cannot affect a shard's reads or recursive outcomes.
fn steal_head_splits<'p>(
    cx: &Cx,
    env: HeadsWorkerEnv<'_, '_, 'p, '_, '_>,
    cursor: &CachePadded<AtomicUsize>,
) -> SVec<'p, (u32, (HeadSplitRan<'p>, u64), u64)> {
    let mut out: SVec<'p, (u32, (HeadSplitRan<'p>, u64), u64)> = SVec::new_in(env.at_phase);
    let active_workers = usize::try_from(cx.workers()).unwrap_or(env.max_workers).min(env.max_workers).max(1);
    let (scratch_reset_at, scratch_keep) = heads_scratch_caps(active_workers);
    let mut frames = blaze_ladder::front2::tables::head::FreezeScratch::new(HEADS_FRAME, scratch_keep, bstd::mem::Tag::Infer)
        .map_err(|_| "could not reserve heads scratch frame (engine_heads.rs `heads_of`)")
        .and_then(|scratch| {
            Frame::with_reserve(HEADS_FRAME, bstd::mem::Tag::Infer)
                .map(|frame| (scratch, frame))
                .map_err(|_| "could not reserve heads crate frame (engine_heads.rs `heads_of`)")
        });

    while let Some(&at) = env.dispatch.get(cursor.fetch_add(1, Ordering::Relaxed)) {
        let shard = &env.splits[at];
        let began = env.on_board.clock.now();
        let made = match &mut frames {
            Err(why) => Ok(Err(HeadAbort::Refused(*why))),
            Ok((scratch, frame)) => {
                if frame.used() > 0 {
                    frame.reset();
                    if frame.committed() > scratch_keep {
                        frame.trim(scratch_keep);
                    }
                }
                work::unwinding(|| heads_of(cx, env, frame, scratch, scratch_reset_at, shard))
            }
        };
        let ns = env.on_board.clock.now().since(began).map_or(0, crate::engine_times::ns);
        out.push((shard.merge_index, (made, ns), crate::engine_times::ns(began.since_start())));
    }
    out
}

/// A missing answer is only a semantic failure if every source answered.
/// Preserve the recorded source diagnostic before any secondary NoText or Needs.
pub(crate) fn source_refusal<'n>(opened: &crate::run_names::Opened<'n>, g: Alloc<'static>) -> Option<&'static str> {
    crate::engine_head_notes::source_failure(opened.records, g)
        .or_else(|| opened.load.refused().map(|(_, why)| why))
        .or_else(|| opened.load.with_first_unserved_error_since(0, |error| {
            crate::engine_head_notes::leak(g, format_args!("head expansion read failed: {error}"))
        }))
        .or_else(|| (opened.load.unserved_len() != 0).then_some("a head's source expansion was not served"))
}

/// Use the same lazy records, environments and paged impl policy whether the
/// owner is the shard's root or a dependency reached during a head freeze.
fn head_const_scope<'n>(
    cx: &'n Cx,
    env: &'n HeadsWorkerEnv<'_, '_, '_, '_, '_>,
    own: Crate<'n>,
    rest: &'n [crate::front_load::Unopened],
    lang: &'n [usize],
    frame: &'n Frame,
) -> Result<crate::engine_heads_once::ConstScope<'n>, &'static str> {
    let crates = crate::run_names::ScopeCrates::ByNeed(crate::run_names::ByNeedScope { own, rest, records: env.scope_records });
    let head_envs = blaze_own::Box::into_bump_ref(blaze_own::Box::new_in(HeadEnvs::new(env.list, own.world_at, rest, frame), frame));
    let envs = crate::run_names::Envs { owner: crate::job_texts::EnvsByNeed::env_of(head_envs, 0), rest: Some(head_envs) };
    let opened = open_scope_by_need(cx, env.root, env.fs, env.outlined, crates, env.packs, env.corrected, env.procs, envs, frame, env.heap.alloc(), env.snapshot)
        .map_err(OpenScopeRefused::message)?;
    opened.records.name_lang_crates(lang);
    let all_closed_shelved = !env.shelf.is_empty()
        && rest.iter().all(|one| {
            env.list.member(one.world_at)
                || !blaze_world::check_scope::has_check_scope(env.list, one.world_at)
                || env.shelf.holds(one.key)
        });
    let tables = all_closed_shelved.then(|| {
        let alloc = frame.alloc(blaze_own::Erased::new(frame)).bump().alloc();
        let table_set: &TableSet<'_> = blaze_own::Box::into_bump_ref(blaze_own::Box::new_in(TableSet::paged(env.shelf, env.pages, alloc), frame));
        table_set
    });
    Ok(crate::engine_heads_once::ConstScope { opened, lang, tables })
}

/// A dependency's heads and constants must see exactly the crates its own job would
/// see, even if it has no scheduled job. Reuse the parent scope's inputs.
fn owner_head_scope<'n>(
    cx: &'n Cx,
    env: &'n HeadsWorkerEnv<'_, '_, '_, '_, '_>,
    job: &ItemJob<'_, '_>,
    prefix: [u8; 8],
    frame: &'n Frame,
) -> Result<crate::engine_heads_once::ConstScope<'n>, &'static str> {
    let owner = job.rest.iter().find(|one| one.key.prefix() == prefix)
        .ok_or("head owner is absent from the requesting crate's check scope")?;
    let records = env.scope_records.open(owner)?;
    let at = owner.world_at;
    let own = Crate { records, name: owner.name, package: owner.package, world_at: at };
    let no_core = blaze_scope::names_record::NamesRecord::open(records.names_proof).crate_root().head().no_core;
    let erased = blaze_own::Erased::new(frame);
    let checked = blaze_world::check_scope::check_scope_in(env.list, at, no_core, erased.handle())
        .map_err(|error| crate::engine_head_notes::leak(env.heap.alloc(), format_args!("checking head owner {}: {error}", owner.name)))?;
    let mut lang = Vec::new_in(frame);
    crate::front_load::lang_places_of(&checked, env.list, |place| lang.push(place));
    let mut rest = Vec::with_capacity_in(checked.readers().len().saturating_sub(1), frame);
    // Both lists put the owner first and sort the remaining readers by
    // world index. In a cycle the original owner can be one of these readers.
    let mut available = job.rest.iter();
    for one in checked.crates().skip(1) {
        if one == job.own.world_at {
            rest.push(crate::front_load::Unopened {
                input: job.own_input, key: env.list.key(one), world_at: one,
                name: CrateGraph::name(env.list, one), package: env.list.shown_from(one),
            });
            continue;
        }
        let entry = available.find(|entry| entry.world_at == one).ok_or_else(|| {
            crate::engine_head_notes::leak(env.heap.alloc(), format_args!(
                "head owner {} needs {} outside the check scope of {}", owner.name, CrateGraph::name(env.list, one), job.own.name,
            ))
        })?;
        rest.push(*entry);
    }
    head_const_scope(cx, env, own, rest.into_bump_slice(), lang.into_bump_slice(), frame)
}

/// Every resumed frame must use the same name lookup, lang items and
/// receiver types as a top-level ask in the defining crate.
struct RecursiveOwner<'n> {
    scope: crate::engine_heads_once::ConstScope<'n>,
    index: blaze_ladder::front2::index::Index<'n>,
    pointer_reads: &'n [CellId],
    pointers: blaze_ladder::front2::receiver::Pointers,
}

/// Lower a single contiguous run of signatures. A panic discards this shard's
/// entire output without exposing any of its provisional heads to peers.
fn heads_of<'e, 'a, 'p, 'r, 'h>(
    cx: &Cx,
    env: HeadsWorkerEnv<'e, 'a, 'p, 'r, 'h>,
    frame: &Frame,
    scratch_frame: &mut blaze_ladder::front2::tables::head::FreezeScratch,
    scratch_reset_at: usize,
    shard: &HeadShard,
) -> Result<HeadShardOutput<'p>, HeadAbort> {
    let at = usize::try_from(shard.job).map_err(|_| "head shard job index overflow")?;
    let job = env.jobs.get(at).ok_or("head shard has no planned job")?;
    let Some((Ok(Ok(setup)), _)) = env.setups.get(at) else {
        return Err(HeadAbort::Refused("head shard has no prepared crate"));
    };
    let from = usize::try_from(shard.from).map_err(|_| "head shard start overflow")?;
    let to = usize::try_from(shard.to).map_err(|_| "head shard end overflow")?;
    let cur_tasks = job.tasks.get(from..to).ok_or("head shard exceeds its crate's tasks")?;
    let outcomes = crate::engine_heads_once::ShardOutcomes::new(env.at_phase);
    if env.on_board.board.stopping().is_some() {
        let rest = cur_tasks.iter().filter(|one| env.on_board.shows(one.planned.name, job.prefix)).count();
        env.on_board.board.refused(Stage::Heads, u64::try_from(rest).unwrap_or(u64::MAX));
        return Ok(HeadShardOutput { rows: SVec::new_in(env.at_phase), outcomes });
    }

    let g = env.heap.alloc();
    let scope = env.scope_records.scope(job.own, &job.rest)?;
    let scope_crates = crate::run_names::ScopeCrates::ByNeed(scope);
    let crate::engine_heads_once::ConstScope { opened, lang, tables } =
        head_const_scope(cx, &env, scope.own, scope.rest, &job.lang, frame)?;
    let records = opened.records;
    let body_sources: Option<&dyn blaze_ladder::front2::body_host::BodySources> = Some(opened.sources);
    let CrateSetup { sized, pointers, ref pointer_reads, ref members, listing, ref index, .. } = *setup;
    let pointer_reads = pointer_reads.as_slice();
    let members = members.as_slice();
    let bump = frame.alloc(blaze_own::Erased::new(frame)).bump();
    let fa = bump.alloc();
    // Hold the scopes across scratch resets. Each cache entry is allocated
    // separately so a new owner cannot move a live reader's records.
    let foreign = core::cell::RefCell::new(Vec::<([u8; 8], &RecursiveOwner<'_>), _>::new_in(frame));
    let owner = |prefix: [u8; 8]| {
        let mut cache = foreign.borrow_mut();
        let at = match cache.binary_search_by_key(&prefix, |row| row.0) {
            Ok(at) => return Ok(cache[at].1),
            Err(at) => at,
        };
        let scope = owner_head_scope(cx, &env, job, prefix, frame)?;
        let records = scope.opened.records;
        let recorder = Recorder::new(RecorderOpts { alloc: fa });
        let names = Tables::new(TablesOpts { records, impls: None, lang_crates: scope.lang, reads: &recorder });
        let index = blaze_ladder::front2::index::Index::from_source_in(names, scope.lang, fa);
        if let Some(why) = source_refusal(&scope.opened, g) {
            return Err(why);
        }
        let index = index.map_err(|_| "duplicate lang item in recursive head owner's scope")?;
        let pointers = blaze_ladder::front2::receiver::Pointers::find(&index, blaze_ladder::resolve::Paths { names });
        if let Some(why) = source_refusal(&scope.opened, g) {
            return Err(why);
        }
        let unused = Recorder::new(RecorderOpts { alloc: fa });
        let base = names.reading_into(&unused);
        let mut reads = Vec::new_in(frame);
        for &read in recorder.finish().map_err(|_| "recursive head owner's lang and receiver reads exceeded the recorder capacity")?.iter() {
            let placed = setup_cell(base, env.subjects, members, env.view, || scope_labels(job.own, &job.rest, frame), g, read)
                .map_err(|why| source_refusal(&scope.opened, g).unwrap_or(why))?;
            reads.extend(placed);
        }
        once_each(&mut reads);
        if let Some(why) = source_refusal(&scope.opened, g) {
            return Err(why);
        }
        let one = RecursiveOwner { scope, index, pointer_reads: reads.into_bump_slice(), pointers };
        let held: &RecursiveOwner<'_> = blaze_own::Box::into_bump_ref(blaze_own::Box::new_in(one, frame));
        cache.insert_shift(at, (prefix, held));
        Ok(held)
    };
    let owner_scope = |prefix| owner(prefix).map(|one| (&one.scope, &one.index));
    let unused = Recorder::new(RecorderOpts { alloc: fa });
    let base = Tables::new(TablesOpts { records, impls: None, lang_crates: lang, reads: &unused });
    let const_base = tables.map(|table_set| {
        (Tables::new(TablesOpts { records, impls: Some(table_set), lang_crates: lang, reads: &unused }), table_set)
    });
    // Borrow the crate setup's owned lang index with zero Global allocation and zero re-scan.
    let index = index.borrow();
    let crate_key = NamesSource::crate_key(records, 0)
        .ok_or("its crate has no key in its own records (front2 source.rs `crate_key`)")?;
    let over = (job.own.records.key == crate_key).then_some(&job.own.records)
        .ok_or("its crate is not the first of the crates its records were opened over (run_names.rs `names_records`)")?;
    let scope_name = blaze_drive::key::crate_scope_name(&crate_key);
    let labels = scope_labels(job.own, &job.rest, frame);

    struct ActiveTask<'b, 'f, 'p> {
        mine: &'static [ListedHead],
        at_head: usize,
        running: Option<crate::engine_status::Running<'b>>,
        out: blaze_ids::Hasher,
        worked: WorkedHead<'p>,
        failed: Option<&'static str>,
        incomplete_reads: bool,
        settled: usize,
        elapsed_ns: u64,
        #[cfg(test)]
        own_block_reads: Vec<CellId, Alloc<'f>>,
        #[cfg(not(test))]
        _frame: core::marker::PhantomData<&'f ()>,
    }
    let mut total_lowered = 0u32;
    let mut total_taken = 0u32;
    let mut cur_done: SVec<'p, Result<WorkedHead<'p>, HeadFailed<'p>>> = SVec::with_capacity_in(cur_tasks.len(), env.at_phase);
    let mut cur_at_task = 0usize;
    let mut active: Option<ActiveTask<'_, '_, 'p>> = None;
    let memo = outcomes.memo().map_err(HeadAbort::Incomplete)?;
    // Normally one source serves the entire shard. A single macro expansion can
    // exceed the scratch budget. On pressure, reset the source, keeping the
    // same records, task cursor and shard memo. A refusal discards the shard.
    while cur_at_task < cur_tasks.len() {
        scratch_frame.with_batch_alloc(|scratch_alloc, batch_frame| -> Result<(), HeadAbort> {
            let mut owners = Owners::new(env.subjects, scope_crates, env.listings, scratch_alloc);
            if env.plant != ListingsPlant::PerAsk {
                owners.seed_listing(job.prefix, listing);
            }
            let owners = core::cell::RefCell::new(owners);
            // Attribute every names read to the cell that made it, even across recursion.
            let owned = || blaze_ladder::front2::tables::owned_reads::OwnedRecorder::new(blaze_ladder::front2::tables::owned_reads::OwnedRecorderOpts { alloc: scratch_alloc, owning: blaze_ladder::front2::tables::owned_reads::Owning::Each });
            let (freeze_names, eval_names) = (owned(), owned());
            let both = blaze_ladder::front2::tables::owned_reads::BothOwners { names: &freeze_names, evals: &eval_names };
            let tracked = crate::engine_heads_once::TrackedOwners::new(both, env.once, env.on_board.clock, scratch_alloc, env.interface_reads);
            let shared = base.reading_into(&freeze_names);
            // Only the active frame can have made new lookups. Check it
            // before switching scopes, never scan the cache on a head hit.
            let active_source = core::cell::Cell::new(None::<&crate::run_names::Opened<'_>>);
            let refusal = || {
                let why = tracked.refused()
                    .or_else(|| active_source.get().and_then(|scope| source_refusal(scope, g)))
                    .or_else(|| source_refusal(&opened, g))
                    .or_else(|| env.packs.refused())
                    .or_else(|| env.once.dependency_fault())
                    .or_else(|| crate::engine_heads_once::job_refusal(&freeze_names, &eval_names, g));
                if let Some(why) = why {
                    tracked.refuse(why);
                }
                why
            };
            let freeze_scope = |want: Want| {
                if let Some(why) = refusal() {
                    return Err(why);
                }
                let prefix = want.key().crate_prefix();
                if prefix == job.prefix || prefix == blaze_scope::BUILTIN_PREFIX {
                    active_source.set(None);
                    return Ok((shared, sized, pointers));
                }
                let one = owner(prefix).map_err(|why| { tracked.refuse(why); why })?;
                active_source.set(Some(&one.scope.opened));
                let names = Tables::new(TablesOpts {
                    records: one.scope.opened.records, impls: None, lang_crates: one.scope.lang, reads: &freeze_names,
                });
                Ok((names, one.index.lang("sized"), one.pointers))
            };
            let reads_of = |want: Want| {
                let prefix = want.key().crate_prefix();
                if prefix == blaze_scope::BUILTIN_PREFIX {
                    return Ok(&[] as &[CellId]);
                }
                if prefix == job.prefix {
                    return Ok(pointer_reads);
                }
                owner(prefix).map(|one| one.pointer_reads).map_err(|why| { tracked.refuse(why); why })
            };
            let job_cx = crate::engine_heads_once::JobCx {
                refusal: &refusal,
                base,
                shared,
                view: env.view,
                records,
                subjects: env.subjects,
                crates: labels,
                index: &index,
                sized,
                pointers,
                pointer_reads: &reads_of,
                frame,
                g,
                once: memo.table(env.once),
                tracked: &tracked,
                names: &freeze_names,
                evals: &eval_names,
                members,
                crate_scopes: &setup.crate_scopes,
                sources: body_sources,
                texts: opened.sources.0,
            };
            let mut once_consts = crate::engine_heads_once::OnceConsts::new(base, &eval_names, job_cx.index, bump, job_cx.frame, env.once, job.prefix)
                .with_sources(job_cx.sources)
                .with_impl_tables(const_base, records, env.shelf)
                .with_context(opened.sources.0, &tracked, env.on_board.clock)
                .with_owner_scope(&owner_scope, job_cx.refusal);
            let mut source = SeededHeads::new(SeededHeadsOpts {
                names: shared,
                sized: job_cx.sized,
                pointers: job_cx.pointers,
                frame: job_cx.frame,
                scratch: scratch_alloc,
                alloc: scratch_alloc,
                consts: Some(&mut once_consts as &mut dyn ConstValues<'_>),
                known: Some(&job_cx.once),
                owners: Some(&tracked),
            }).with_owner_scope(&freeze_scope);
            'tasks: while let Some(task) = cur_tasks.get(cur_at_task) {
                let task_began = env.on_board.clock.now();
                let mut cur = if let Some(cur) = active.take() {
                    cur
                } else {
                    let name = task.planned.name;
                    // The workers' scheduling point (engine_status.rs): stopped, this task and the rest are
                    // not begun; `run_items` refuses them (owed) and the driver stops before the merge.
                    if env.on_board.board.stopping().is_some() {
                        let rest = cur_tasks[cur_at_task..].iter().filter(|one| env.on_board.shows(one.planned.name, job.prefix)).count();
                        env.on_board.board.refused(Stage::Heads, u64::try_from(rest).unwrap_or(u64::MAX));
                        cur_at_task = cur_tasks.len();
                        break;
                    }
                    // The crate's listing: the setup's, or under the plant one made for this task alone
                    // (the control of engine_owners_once_tests.rs).
                    let listing = if env.plant == ListingsPlant::PerAsk {
                        let listed = env.listings.listing(records, over, 0, crate_key, env.subjects);
                        if let Some(why) = refusal() {
                            return Err(HeadAbort::Incomplete(why));
                        }
                        listed.map_err(|why| why.words(g))?
                    } else {
                        listing
                    };
                    let mine = listing.of_entry(name);
                    // Shown on the board by the one unit that shows it, labelled by its entry's name.
                    let entry_name = mine.first().map(|one| one.label.entry_name).filter(|s| !s.is_empty());
                    let running = env.on_board.shows(name, job.prefix).then(|| {
                        env.on_board.board.show(Stage::Heads, board_label(entry_name, name), u64::try_from(frame.used()).unwrap_or(u64::MAX), env.on_board.board.now(env.on_board.clock))
                    });
                    let out_hash = blaze_ids::Hasher::new(HEAD_OUT_DOMAIN);
                    let mut worked = WorkedHead {
                        out: ContentId([0; 32]),
                        defines: SVec::new_in(env.at_phase),
                        items: SVec::new_in(env.at_phase),
                        reads: SVec::new_in(env.at_phase),
                        blooms: SVec::new_in(env.at_phase),
                        semantic_deps: SVec::new_in(env.at_phase),
                        payload: std::vec::Vec::new_in(Global),
                        failed: SVec::new_in(env.at_phase),
                        ctors: SVec::new_in(env.at_phase),
                        adt_failed: false,
                        ns: 0,
                        label: entry_name,
                    };
                    if mine.is_empty() {
                        worked.reads.push(names_read(
                            env.view,
                            CellId { of: scope_name, cell: Cell(blaze_scope::names_cells::NameCell::CfgAtoms { krate: job.prefix }.key()) },
                        ));
                    }
                    #[cfg(test)]
                    let mut own_block_reads: Vec<CellId, Alloc<'_>> = Vec::new_in(fa);
                    if mine.iter().any(|head| head.body_holds_items) {
                        let mut containers = blaze_hash::HashSet::new_in(scratch_alloc);
                        let mut pushed_any = false;
                        let mut push_block = |body: blaze_id::ItemKey| {
                            let call = crate::body_types::covered::block_key(crate_key, body);
                            let id = names_read(env.view, CellId { of: scope_name, cell: Cell(blaze_scope::names_cells::NameCell::Expansion { call }.key()) });
                            worked.reads.push(id);
                            #[cfg(test)]
                            own_block_reads.push(id);
                            pushed_any = true;
                        };
                        for head in mine.iter().filter(|head| head.body_holds_items) {
                            match head.want {
                                Want::Fn(lib) => push_block(lib),
                                Want::Impl(lib) | Want::Members(lib) | Want::MemberFn(lib, _) => {
                                    if containers.insert(lib) {
                                        records.each_member_row(lib, &mut |m| push_block(m.key));
                                    }
                                }
                                Want::Head(_) | Want::Adt(_) => {}
                            }
                        }
                        if !pushed_any {
                            let id = crate::engine_body_plan::not_held_cell(env.view, scope_name, job.prefix);
                            worked.reads.push(id);
                            #[cfg(test)]
                            own_block_reads.push(id);
                        }
                    }
                    let mut failed: Option<&'static str> = None;
                    // Two heads under one cell would be two values under one key (rule 21): the whole
                    // entry is refused, the two heads named as its text names them.
                    if let Some(two) = mine.windows(2).find(|two| two.first().zip(two.get(1)).map_or(false, |(a, b)| a.cell == b.cell)) {
                        if let (Some(first), Some(second)) = (two.first(), two.get(1)) {
                            let (one, other) = (first.label, second.label);
                            failed = Some(crate::engine_head_notes::leak(g, format_args!("two heads of its entry fall under one cell: {one} and {other}, the same kind and name (engine_heads.rs `head_cell`)")));
                        }
                    }
                    // Track the expansion cell even when the call has no head yet. A change that adds
                    // its first head must rerun this entry. Freezing a head requests its text separately.
                    for (_, call) in listing.calls_of(name).iter() {
                        if !env.expansion_reads {
                            break;
                        }
                        worked.reads.push(names_read(env.view, CellId { of: scope_name, cell: Cell(blaze_scope::names_cells::NameCell::Expansion { call: *call }.key()) }));
                    }
                    let mine = if failed.is_some() { &mine[..0] } else { mine };
                    ActiveTask {
                        mine,
                        at_head: 0,
                        running,
                        out: out_hash,
                        worked,
                        failed,
                        incomplete_reads: false,
                        settled: 0,
                        elapsed_ns: 0,
                        #[cfg(test)]
                        own_block_reads,
                        #[cfg(not(test))]
                        _frame: core::marker::PhantomData,
                    }
                };
                while let Some(head) = cur.mine.get(cur.at_head) {
                    let (cell, want) = (&head.cell, &head.want);
                    cur.worked.items.push((head.item, *cell, job.prefix));
                    // An ADT's constructors, whether its head freezes or not: a failed head's are listed
                    // as not run ([`ctor_facts`]), never left without a row's word.
                    if let Want::Adt(lib) = *want {
                        ctors_of(records, lib, &mut cur.worked.ctors);
                    }
                    // one_head checks before writing provisional results. Placing
                    // the resulting reads can itself fault, so check again here.
                    let made = crate::engine_heads_once::one_head(&job_cx, &mut source, &owners, *want, task, &mut |id| cur.worked.reads.push(id), &mut cur.failed);
                    if let Some(why) = refusal() {
                        return Err(HeadAbort::Incomplete(why));
                    }
                    crate::engine_heads_once::task_blooms(&job_cx, *want, &mut |cell, bloom| {
                        if cell.of != task.planned.name {
                            cur.worked.blooms.push((cell, bloom));
                        }
                    });
                    crate::engine_heads_once::task_semantic_deps(&job_cx, *want, job.prefix, &mut |prefix| {
                        cur.worked.semantic_deps.push(prefix);
                    });
                    cur.incomplete_reads |= cur.failed.is_some();
                    cur.at_head += 1;
                    // Each cell once so far, whenever the list has doubled since it last was.
                    if cur.worked.reads.len() > cur.settled.saturating_mul(2).max(SETTLE_AT) {
                        once_each(&mut cur.worked.reads);
                        cur.settled = cur.worked.reads.len();
                    }
                    let cell = *cell;
                    // A head not frozen fails alone (module docs): its cell the digest of its reason.
                    match made {
                        Ok(made) => {
                            cur.worked.defines.push((cell, made.out));
                            cur.out.update(&cell.0).update(&made.out.0);
                            // The cell too: a body finds a member's head by it (engine_seeds.rs `StretchHeads`).
                            let wb = want_bytes(*want);
                            let entry_bytes = wb.len().saturating_add(16).saturating_add(4).saturating_add(made.bytes.len());
                            if cur.worked.payload.is_empty() && cur.mine.len() == 1 {
                                // Form 5: 20-byte header, constructor keys, three absent
                                // option tags and a u32 length. Reserving 24 forced even a
                                // constructor-free signature to move its whole payload.
                                let trailer = 27usize.saturating_add(core::mem::size_of_val(cur.worked.ctors.as_slice()));
                                cur.worked.payload.reserve_exact(entry_bytes.saturating_add(trailer));
                            } else {
                                cur.worked.payload.reserve(entry_bytes);
                            }
                            cur.worked.payload.extend_from_slice(&wb);
                            cur.worked.payload.extend_from_slice(&cell.0);
                            cur.worked.payload.extend_from_slice(&u32::try_from(made.bytes.len()).unwrap_or(u32::MAX).to_le_bytes());
                            cur.worked.payload.extend_from_slice(&made.bytes);
                        }
                        Err(cause) => {
                            let head = crate::engine_head_consts::head_label(records, *want, g);
                            let digest = cause.digest(HEAD_FAILED_DOMAIN);
                            cur.worked.defines.push((cell, digest));
                            cur.out.update(&cell.0).update(&digest.0);
                            cur.worked.failed.push((cell, head, cause));
                            cur.worked.adt_failed |= matches!(want, Want::Adt(_));
                        }
                    }
                    // Large multi-head entries (e.g. `sol!` macro expansions with hundreds of items)
                    // can exhaust the per-worker bump scratch frame within a single task if we wait
                    // until the end of the task to reset. Yield mid-task so `scratch_frame` resets
                    // and trims cleanly between heads while preserving `cur` across batches.
                    if cur.at_head < cur.mine.len() && batch_frame.used() >= scratch_reset_at {
                        cur.elapsed_ns = cur.elapsed_ns.saturating_add(env.on_board.clock.now().since(task_began).map_or(0, crate::engine_times::ns));
                        active = Some(cur);
                        break 'tasks;
                    }
                }
                if let Some(why) = refusal() {
                    return Err(HeadAbort::Incomplete(why));
                }
                if cur.failed.is_some() {
                    // Even a refusal before the first freeze depends on its member's names record.
                    cur.worked.reads.push(job.cells[1]);
                }
                #[cfg(test)]
                match env.plant {
                    ListingsPlant::WholeItemFile => {
                        for id in &mut cur.worked.reads {
                            if id.of.kind == Kind::FileItems && id.cell != crate::engine_tasks::SURFACE && id.cell != crate::engine_tasks::HEADS {
                                id.cell = WHOLE;
                            }
                        }
                    }
                    ListingsPlant::DropItemText(missing) => cur.worked.reads.retain(|id| *id != missing),
                    ListingsPlant::DropOwnNames => cur.worked.reads.retain(|id| cur.own_block_reads.scan_for(id).is_none()),
                    ListingsPlant::Rule | ListingsPlant::SlotSignature | ListingsPlant::PerAsk => {}
                }
                once_each(&mut cur.worked.reads);
                cur.worked.reads.shrink_to_fit();
                cur.worked.semantic_deps.sort_unstable();
                cur.worked.semantic_deps.dedup();
                env.once.read_list(&cur.worked.reads);
                let task_ns = cur.elapsed_ns.saturating_add(env.on_board.clock.now().since(task_began).map_or(0, crate::engine_times::ns));
                cur.worked.ns = task_ns;
                cur_done.push(match cur.failed {
                    Some(why) => Err(HeadFailed { why, reads: cur.worked.reads, incomplete_reads: cur.incomplete_reads, ns: task_ns, label: cur.worked.label }),
                    None => {
                        cur.worked.out = cur.out.finish();
                        Ok(cur.worked)
                    }
                });
                if let Some(running) = cur.running {
                    running.end(env.on_board.board.now(env.on_board.clock));
                }
                cur_at_task += 1;
                if cur_at_task < cur_tasks.len() && batch_frame.used() >= scratch_reset_at {
                    break 'tasks;
                }
            }
            total_lowered = total_lowered.saturating_add(source.lowered).saturating_add(source.eval_lowered);
            total_taken = total_taken.saturating_add(source.taken);
            Ok(())
        })?;
    }
    drop(memo);
    env.once.job_done(total_lowered, total_taken);
    Ok(HeadShardOutput { rows: cur_done, outcomes })
}

/// The most heads one head's freeze is followed through ([`heads_of`], rule 18): past it the
/// task fails by name.
pub(crate) const MOST_HEAD_READS: usize = 1 << 12;

/// A task's reads so far, each cell once. A read list is a set (`run_items` sorts and dedups
/// its row's; a refusal's goes through `failed_with`), and a head's freeze pushes one entry a
/// names read: thousands, which land on a few records' `WHOLE` cells (`names_read`). Left as
/// pushed, the lists of a phase's tasks were 4.6 GB of the 9.0 GB live four minutes into a real
/// workspace's check (tempo, 2026-11-17: 1125 lists of about 4 MB each, growing until the
/// memory guard stopped the run).
fn once_each<A: core::alloc::Allocator>(reads: &mut Vec<CellId, A>) {
    reads.sort_unstable();
    reads.dedup();
}

/// A read list is settled ([`once_each`]) when it passes this many entries, and then each time
/// it doubles, so the sorting stays linear in what was pushed.
const SETTLE_AT: usize = 1 << 10;

#[cfg(test)]
mod heads_frame_caps_tests {
    use super::{
        Cell, CellId, CliError, ContentId, Frame, Global, HEADS_SCRATCH_KEEP, HEADS_SCRATCH_KEEP_MIN,
        HEADS_SCRATCH_RESET_AT, HEADS_SCRATCH_RESET_MIN, HeadAbort, HeadFailed, HeadShardOutput,
        HeadSplit, HeadWork, HeadsStage, IN_A_BODY_DOMAIN, ImplShelf, ItemIndex, Key, Kind, Listings,
        ListingsPlant, Made, MemberOutline, MergeError, MergePlant, Name, NonZeroU32, Outlined,
        OutlinedByPath, Phase, Planned, Records, SHARD_TARGET_ITEMS, SVec, Stage, SubjectFile, Task,
        UnitsMade, Vec, Want, WorkspaceOutlines, Written, covering_entry_view, heads_scratch_caps,
        holding_entry, holding_entry_view, in_split_order, listing_record, merge_head_shards,
        plan_head_shards, ready_order, require_producers, take_prev_impl_delta,
    };

    #[test]
    fn heads_scratch_caps_scale_inversely_for_128_cores_and_preserve_mac_caps() {
        for w in [0usize, 1, 8, 12, 18] {
            assert_eq!(heads_scratch_caps(w), (HEADS_SCRATCH_RESET_AT, HEADS_SCRATCH_KEEP));
        }
        let (r64, k64) = heads_scratch_caps(64);
        assert!(r64 < HEADS_SCRATCH_RESET_AT && r64 >= HEADS_SCRATCH_RESET_MIN);
        assert!(k64 < HEADS_SCRATCH_KEEP && k64 >= HEADS_SCRATCH_KEEP_MIN);

        let (r128, k128) = heads_scratch_caps(128);
        assert!(r128 <= r64 && r128 >= HEADS_SCRATCH_RESET_MIN);
        assert!(k128 <= k64 && k128 >= HEADS_SCRATCH_KEEP_MIN);
        assert!(128usize.saturating_mul(k128) <= 160 << 20, "128-core heads scratch keep <= 160 MiB, got {}", 128usize.saturating_mul(k128));
    }

    #[test]
    fn direct_file_placement_matches_outline_listing_byte_for_byte() {
        let heap = blaze_own::testing::heap();
        let text = r#"
pub fn f_0(x: u64) -> u64 {
    struct Local;
    impl Local { fn hidden() {} }
    fn inner() {}
    x
}
pub struct Pair(u32);
pub trait Measure { type Out; fn m(&self) -> u32; }
impl Pair {
    pub const K: u32 = 1;
    pub fn a(&self) -> u32 { 1 }
}
impl Measure for Pair {
    type Out = u32;
    fn m(&self) -> u32 { 2 }
}
unsafe extern "C" { fn ext_f(x: i32) -> i32; }
mod nested {
    pub type Alias = u64;
    pub static S: u32 = 0;
    pub const C: u32 = 1;
    pub enum E { A }
}
"#;
        let outline = blaze_zir::file_items::outline(text, blaze_surface::Edition::E2024, heap.alloc());
        let bytes = outline.to_file_items(text, ContentId::of("direct place test", text.as_bytes()), heap.alloc()).expect("outline serializes");
        let view = blaze_surface::FileItemsView::read(&bytes).expect("outline opens");
        let lazy = SubjectFile::Path(b"src/rich.rs");
        let resolved = SubjectFile::Resolved(crate::signature::SignatureFile::new(b"src/rich.rs"));
        assert!(lazy == resolved);
        assert_eq!(lazy.cmp(&resolved), core::cmp::Ordering::Equal);
        assert_eq!(lazy.subject(), resolved.subject());

        let mut covered_count = 0usize;
        let mut held_count = 0usize;
        for i in 0..outline.items().len() {
            let idx = ItemIndex(u32::try_from(i).expect("small"));
            let want_cover = crate::signature::covering_entry(&outline, idx);
            let got_cover = covering_entry_view(view, idx);
            assert_eq!(got_cover, want_cover, "covering_entry mismatch at item {i}");

            let want_hold = holding_entry(&outline, idx);
            let got_hold = holding_entry_view(view, idx);
            assert_eq!(got_hold, want_hold, "holding_entry mismatch at item {i}");

            let direct = if let Some(cover) = got_cover {
                covered_count += 1;
                Some((lazy.entry_from_chain(crate::signature::stored_chain(view, cover)), None))
            } else if let Some(cover) = got_hold {
                held_count += 1;
                let from_entry = idx.0 - cover.0;
                Some((lazy.entry_from_chain(crate::signature::stored_chain(view, cover)), Some(Written { steps: ContentId::of(IN_A_BODY_DOMAIN, b""), from_entry })))
            } else {
                None
            };

            let from_outline = if let Some(cover) = want_cover {
                Some((resolved.entry(&outline, outline.item(cover), text), None))
            } else if let Some(holder) = want_hold {
                let cover = crate::signature::covering_entry(&outline, holder).expect("holder covered");
                let from_entry = idx.0 - cover.0;
                Some((resolved.entry(&outline, outline.item(cover), text), Some(Written { steps: ContentId::of(IN_A_BODY_DOMAIN, b""), from_entry })))
            } else {
                None
            };
            assert!(direct == from_outline, "direct vs outline placement mismatch at item {i}");
        }
        assert!(covered_count > 10, "expected covered top-level/nested items");
        assert!(held_count >= 2, "expected body-held items inside f_0");
    }

    #[test]
    fn outlined_by_path_skips_data_file_shadowing_mod_rs() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.shared();
        let path = b"crates/demo/src/front2/mod.rs";
        let data_name = Name::file(path);
        let rust_name = Name::file(b"crates/demo/src/front2.rs");
        let data_outline = Outlined {
            name: data_name,
            path: SVec::from_slice_in(path, alloc),
            source: ContentId([0u8; 32]),
            outline_source: ContentId([0u8; 32]),
            edition: blaze_drive::record::DATA_FILE,
            made: Ok(crate::work::Record::new_in(data_name, alloc)),
        };
        let rust_outline = Outlined {
            name: rust_name,
            path: SVec::from_slice_in(path, alloc),
            source: ContentId([0u8; 32]),
            outline_source: ContentId([0u8; 32]),
            edition: blaze_surface::Edition::E2024.byte(),
            made: Ok(crate::work::Record::new_in(rust_name, alloc)),
        };
        let outlined = [data_outline, rust_outline];
        let by_path = OutlinedByPath::build(&outlined, alloc);
        assert_eq!(by_path.find_for_reach(&outlined, path, &[], &[]), Some(1));
        assert_eq!(crate::engine_body_plan::outline_at_path(&outlined, path, &[]), Some(1));
    }

    #[test]
    fn outlined_by_path_resolves_each_slot_for_shared_mod_rs() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.shared();
        let path = b"crates/blaze-ladder/tests/rungs/mod.rs";
        let mod_slot = Name::file(b"crates/blaze-ladder/tests/rungs.rs");
        let path_slot = Name::file(path);
        let outline_mod = Outlined {
            name: mod_slot,
            path: SVec::from_slice_in(path, alloc),
            source: ContentId([0u8; 32]),
            outline_source: ContentId([0u8; 32]),
            edition: blaze_surface::Edition::E2024.byte(),
            made: Ok(crate::work::Record::new_in(mod_slot, alloc)),
        };
        let outline_path = Outlined {
            name: path_slot,
            path: SVec::from_slice_in(path, alloc),
            source: ContentId([0u8; 32]),
            outline_source: ContentId([0u8; 32]),
            edition: blaze_surface::Edition::E2024.byte(),
            made: Ok(crate::work::Record::new_in(path_slot, alloc)),
        };
        let mut outlined = [outline_mod, outline_path];
        outlined.sort_unstable_by_key(|one| one.name);
        let first_slot = outlined[0].name;
        let second_slot = outlined[1].name;
        let by_path = OutlinedByPath::build(&outlined, alloc);
        assert_eq!(by_path.find_for_reach(&outlined, path, &[first_slot], &[]), Some(0));
        assert_eq!(by_path.find_for_reach(&outlined, path, &[second_slot], &[]), Some(1));
        assert_eq!(by_path.find_for_reach(&outlined, path, &[], &[second_slot]), Some(1));
        assert_eq!(by_path.find_for_reach(&outlined, path, &[], &[]), Some(0));
        assert!(by_path.any_at(path, |idx| outlined[idx].name == first_slot));
        assert!(by_path.any_at(path, |idx| outlined[idx].name == second_slot));
        assert_eq!(by_path.canonical_of(first_slot), first_slot);
        assert_eq!(by_path.canonical_of(second_slot), first_slot);
        let mut siblings = blaze_run::guarded::GuardedVec::new_in(alloc.local());
        by_path.for_each_sibling(&outlined, second_slot, |slot| siblings.push(slot));
        assert_eq!(siblings.as_slice(), [first_slot, second_slot]);

        let mut workspace = None;
        let graph = ContentId([1; 32]);
        let outline_paths = WorkspaceOutlines::path_key(&outlined);
        let member_record = blaze_drive::key::content_key(b"member record");
        {
            let WorkspaceOutlines { by_path, members, .. } = WorkspaceOutlines::get(&mut workspace, graph, outline_paths, &outlined, heap);
            for member in [2, 0] {
                members.rows_of(member, member_record, |rows| {
                    rows.push(MemberOutline { file: 7, chain: by_path.map[path.as_slice()] });
                });
            }
        }
        let WorkspaceOutlines { by_path, members, .. } = WorkspaceOutlines::get(&mut workspace, graph, outline_paths, &outlined, heap);
        for (member, reach) in [(0, [first_slot]), (2, [second_slot]), (0, [second_slot])] {
            let rows = members.rows_of(member, member_record, |_| panic!("member files already scanned"));
            assert_eq!(rows.len(), 1);
            assert_eq!(rows[0].file, 7);
            assert_eq!(
                Some(by_path.find_in_chain(&outlined, rows[0].chain, &reach, &[])),
                crate::engine_body_plan::outline_at_path(&outlined, path, &reach),
            );
        }
        assert_eq!(members.rows.len(), 2);
    }

    fn shard_tasks(files: &[usize]) -> std::vec::Vec<Task> {
        let mut tasks = std::vec::Vec::new();
        for (at, &len) in files.iter().enumerate() {
            let file = Name::file(&at.to_le_bytes());
            for _ in 0..len {
                let source = ContentId::of("test-head-shard", &tasks.len().to_le_bytes());
                let name = Name::new(Kind::Signature, source);
                tasks.push(Task { planned: Planned { name, phase: Phase::new(Stage::Heads, 0), source, file }, key: Key(source) });
            }
        }
        tasks.sort_unstable_by_key(|task| (task.planned.file, task.planned.name));
        tasks
    }

    #[test]
    fn mixed_file_cuts_at_api_boundary_and_dispatches_lpt_per_tier() {
        let heap = blaze_own::testing::heap();
        let tasks = shard_tasks(&[4]);
        let weights = [[2, 1, 30, 10], [4, 5, 70, 20]];
        let work = || weights.iter().enumerate().map(|(job, weights)| {
            HeadWork { job, tasks: &tasks, weights, api_end: 2 }
        });
        for workers in [1, 2, 8] {
            let plan = plan_head_shards(work(), HeadSplit::Rule, workers, heap.shared()).expect("tier cuts");
            assert_eq!(plan.split_files, 2);
            let order = ready_order(plan.shards.iter().map(|s| (s.weight, s.api)), heap.alloc()).expect("dispatch");
            assert_eq!(order.as_slice(), &[2, 0, 3, 1]);
            for (at, shard) in plan.shards.iter().enumerate() {
                assert_eq!(usize::try_from(shard.merge_index), Ok(at));
                assert_eq!((shard.from, shard.to), if shard.api { (0, 2) } else { (2, 4) });
            }
        }
        let mut mixed = shard_tasks(&[2, 2]);
        mixed.swap(1, 2);
        let work = HeadWork { job: 0, tasks: &mixed, weights: &weights[0], api_end: 2 };
        let plan = plan_head_shards(core::iter::once(work), HeadSplit::Rule, 4, heap.shared()).expect("two mixed files");
        assert_eq!(plan.split_files, 2);
        assert_eq!(plan.shards.len(), 4);
    }

    #[test]
    fn head_shards_cover_every_holder_once_in_canonical_order() {
        let alloc = blaze_own::testing::heap().shared();
        for len in [0usize, 1, 255, 256, 257, 512, 513] {
            let tasks = shard_tasks(&[len]);
            let weights = std::vec![1usize; len];
            let work = || [0usize, 2].into_iter().map(|job| HeadWork { job, tasks: &tasks, weights: &weights, api_end: 0 });
            let serial = plan_head_shards(work(), HeadSplit::Rule, 1, alloc).expect("serial plan");
            assert_eq!(serial.total, len * 2);
            assert_eq!(serial.most_splits, len / SHARD_TARGET_ITEMS + usize::from(len % SHARD_TARGET_ITEMS != 0));
            assert_eq!(serial.split_files, if len > SHARD_TARGET_ITEMS { 2 } else { 0 });
            let expected: std::vec::Vec<_> = [0u32, 2].into_iter().flat_map(|job| (0..len).map(move |at| (job, at))).collect();
            for workers in [1, 2, 4, 8] {
                let plan = plan_head_shards(work(), HeadSplit::Rule, workers, alloc).expect("parallel plan");
                assert_eq!(plan.worker_count, workers.min(serial.shards.len()));
                assert_eq!(plan.shards.as_slice(), serial.shards.as_slice());
                let actual: std::vec::Vec<_> = plan.shards.iter().enumerate().flat_map(|(index, shard)| {
                    assert_eq!(bstd::int::idx(shard.merge_index), index);
                    let range = bstd::int::idx(shard.from)..bstd::int::idx(shard.to);
                    assert!((1..=SHARD_TARGET_ITEMS).contains(&range.len()));
                    range.map(move |at| (shard.job, at))
                }).collect();
                assert_eq!(actual, expected);
                for order in 0..3 {
                    let mut arrived = SVec::new_in(alloc);
                    arrived.extend(plan.shards.iter().map(|shard| (shard.merge_index, *shard)));
                    match order {
                        0 => {}
                        1 => arrived.reverse(),
                        _ => {
                            for at in 1..arrived.len() {
                                arrived.swap(at, (at * 7 + 1) % (at + 1));
                            }
                        }
                    }
                    let merged = in_split_order(arrived, plan.shards.len(), MergePlant::Rule, alloc).expect("one output per shard");
                    assert_eq!(merged.as_slice(), serial.shards.as_slice());
                }
            }
        }
    }

    #[test]
    fn recursive_source_refusal_discards_the_shard_in_both_commit_orders() {
        use blaze_ladder::front2::source::{Load, LoadedExpansion, Log};
        use crate::engine_head_notes::{Cause, RootKind, source_failure};
        use crate::engine_heads_once::{Entry, FailedEntry, HeadsOnce, LocalHeads, OncePlant, ShardOutcomes, Sources, publish_head};

        struct MissingItems;
        impl<'n> Load<'n> for MissingItems {
            fn names(&self, _: usize) -> Option<&'n [u8]> { None }
            fn items(&self, _: usize) -> Option<&'n [u8]> { None }
            fn file(&self, _: usize, _: blaze_scope::package_path::PackagePath<'_>) -> Option<&'n str> { None }
            fn expansion(&self, _: usize, _: blaze_id::ItemKey) -> Option<LoadedExpansion<'n>> { None }
        }

        let heap = blaze_own::testing::heap();
        let alloc = heap.shared();
        let g = heap.alloc();
        let leaf = Want::Fn(blaze_id::ItemKey(ContentId([1; 32])));
        let parent = Want::Fn(blaze_id::ItemKey(ContentId([2; 32])));
        let sibling = Want::Fn(blaze_id::ItemKey(ContentId([3; 32])));
        let frozen = Entry {
            want: parent, member: true, bytes: b"clean", out: ContentId::of("head test", b"clean"),
            reads: &[], blooms: &[], semantic_deps: &[], heads: &[leaf], consts: &[], record: None,
        };
        for dirty_slot in [0u32, 1] {
            let once = HeadsOnce::new(heap, OncePlant::Rule, Sources::Job);
            let clean = ShardOutcomes::new(alloc);
            clean.memo().expect("exclusive shard writer").put(frozen).expect("clean recursive freeze");
            let dirty = ShardOutcomes::new(alloc);
            let frame = Frame::with_reserve(8 << 20, bstd::mem::Tag::Other).expect("records frame");
            let bump = frame.alloc(blaze_own::Erased::new(&frame)).handle();
            let log = frame.alloc(Log::new(&["leaf"], bump));
            let keys = [blaze_id::CrateItemKey(leaf.key().0)];
            let records: &Records<'_> = frame.alloc(Records::new(&keys, &MissingItems, log, &frame, bump));
            let refusal = || source_failure(records, g);
            let why = {
                let memo = dirty.memo().expect("exclusive shard writer");
                publish_head(&memo, &refusal, Ok(Entry { want: sibling, ..frozen }), g).expect("prior provisional head");
                assert!(records.current_file(0, 0).is_none());
                let why = refusal().expect("missing recursive source recorded");
                assert!(why.contains("no items record"));
                for (want, needs, words) in [(leaf, None, "NoText"), (parent, Some(leaf), "Needs")] {
                    let failed = FailedEntry { want, needs, cause: Cause::new(RootKind::Head, words), reads: &[], heads: &[] };
                    assert_eq!(publish_head(&memo, &refusal, Err(failed), g), Err(why));
                    assert!(memo.get(want).is_none());
                }
                why
            };
            let mut rows = SVec::new_in(alloc);
            rows.push(Err(HeadFailed { why, reads: SVec::new_in(alloc), incomplete_reads: true, ns: 0, label: None }));
            let mut arrived = SVec::new_in(alloc);
            arrived.push((dirty_slot, (Ok(Ok(HeadShardOutput { rows, outcomes: dirty })), 0)));
            arrived.push((1 - dirty_slot, (Ok(Ok(HeadShardOutput { rows: SVec::new_in(alloc), outcomes: clean })), 0)));
            let merged = merge_head_shards(arrived, 2, MergePlant::Rule, alloc, &once, g).expect("no false rule 21 conflict");
            assert!(matches!(&merged[bstd::int::idx(dirty_slot)].0, Ok(Err(HeadAbort::Incomplete(reason))) if *reason == why));
            assert_eq!(once.look(parent), Some(frozen));
            assert!(once.look_failed(parent).is_none() && once.look_failed(leaf).is_none());
            assert!(once.look(sibling).is_none());
        }
    }

    #[test]
    fn shard_commit_restores_rows_and_rejects_missing_or_duplicate_slots() {
        use crate::engine_heads_once::{HeadsOnce, OncePlant, ShardOutcomes, Sources};

        let heap = blaze_own::testing::heap();
        let alloc = heap.shared();
        let once = HeadsOnce::new(heap, OncePlant::Rule, Sources::Job);
        let merge = |slots: &[u32]| {
            let mut arrived = SVec::new_in(alloc);
            for &slot in slots {
                let mut rows = SVec::new_in(alloc);
                rows.push(Err(HeadFailed {
                    why: "test refusal", reads: SVec::new_in(alloc), incomplete_reads: false,
                    ns: u64::from(slot), label: None,
                }));
                let output = HeadShardOutput { rows, outcomes: ShardOutcomes::new(alloc) };
                arrived.push((slot, (Ok(Ok(output)), u64::from(slot))));
            }
            merge_head_shards(arrived, 3, MergePlant::Rule, alloc, &once, heap.alloc())
        };
        for slots in [[0, 1, 2], [2, 1, 0], [1, 2, 0]] {
            for (index, (result, elapsed)) in merge(&slots).expect("complete merge").into_iter().enumerate() {
                let Ok(Ok(rows)) = result else { panic!("shard failed") };
                let [Err(row)] = rows.as_slice() else { panic!("missing task result") };
                let index = u64::try_from(index).expect("test shard index fits u64");
                assert_eq!((row.ns, elapsed), (index, index));
            }
        }
        for (slots, expected) in [
            (&[0, 2][..], MergeError::Missing { split: 1 }),
            (&[0, 1, 1], MergeError::Twice { split: 1 }),
            (&[0, 1, 3], MergeError::Past { split: 3, splits: 3 }),
        ] {
            match merge(slots) {
                Err(CliError::Text { what }) => assert_eq!(what, std::format!("{expected}")),
                Err(error) => panic!("unexpected merge error for {slots:?}: {error}"),
                Ok(_) => panic!("merged invalid slots {slots:?}"),
            }
        }
    }

    #[test]
    fn small_files_run_independently_and_split_controls_remain_observable() {
        let alloc = blaze_own::testing::heap().shared();
        let tasks = shard_tasks(&[5; 8]);
        let weights = [2usize; 40];
        let plan = |split| plan_head_shards(core::iter::once(HeadWork { job: 0, tasks: &tasks, weights: &weights, api_end: 0 }), split, 8, alloc).expect("eight files");
        let rule = plan(HeadSplit::Rule);
        assert_eq!(rule.worker_count, 8);
        assert_eq!(rule.split_files, 0);
        assert_eq!(plan(HeadSplit::Jobs(NonZeroU32::MIN)).shards.len(), 1);
        let even = plan(HeadSplit::Even(NonZeroU32::new(3).expect("three")));
        assert_eq!(even.shards.len(), 3);
        assert_eq!(even.split_files, 2);
        let mut arrived = SVec::new_in(alloc);
        arrived.extend(even.shards.iter().rev().map(|shard| (shard.merge_index, shard.merge_index)));
        let planted = in_split_order(arrived, 3, MergePlant::Arrival, alloc).expect("arrival order control");
        assert_eq!(planted.as_slice(), &[2, 1, 0]);
    }

    #[test]
    fn listing_scope_identity_rejects_placeholders_and_conflicting_publication_in_either_order() {
        let heap = blaze_own::testing::heap();
        let krate = blaze_id::CrateItemKey(ContentId([1; 32]));
        let a = Key(ContentId([2; 32]));
        let b = Key(ContentId([3; 32]));
        for (first, second) in [(a, b), (b, a)] {
            let listings = Listings::new(heap, ListingsPlant::Rule, None, blaze_drive::Tool(ContentId([4; 32])));
            assert!(listings.record_scope_key(krate, Key::default()).is_err());
            listings.record_scope_key(krate, first).expect("first real scope");
            listings.record_scope_key(krate, first).expect("same input from a second reader");
            assert!(listings.record_scope_key(krate, second).is_err());
            listings.record_scope_key(krate, first).expect("conflict did not replace the input");
            assert!(listings.keys(heap.alloc()).is_empty());
        }
    }

    #[test]
    fn mapped_listing_reads_keep_root_keys_and_join_digest_without_a_slab() {
        let heap = blaze_own::testing::heap();
        let table = || Listings::new(heap, ListingsPlant::Rule, None, blaze_drive::Tool(ContentId([1; 32])));
        let mapped = table();
        let owned = table();
        let rows = listing_record::Rows::new(heap.alloc());
        let mut part = Vec::new_in(heap.shared());
        listing_record::encode_part(&rows, &mut part);
        let mut join = Vec::new_in(heap.shared());
        listing_record::encode_join(&listing_record::join(rows, heap.alloc()), &mut join);
        for (key, bytes, is_join) in [(Key(ContentId([2; 32])), part, false), (Key(ContentId([3; 32])), join, true)] {
            mapped.hold_read(key, &bytes, None, is_join).expect("mapped read");
            mapped.hold_read(key, &bytes, None, is_join).expect("same snapshot and key");
            let slot = owned.keep_bytes(bytes).expect("owned bytes");
            owned.hold(key, slot, false, is_join).expect("owned read");
        }
        assert!(mapped.records.get().is_none());
        assert_eq!(mapped.keys(heap.alloc()).as_slice(), owned.keys(heap.alloc()).as_slice());
        assert_eq!(mapped.counts().bytes, owned.counts().bytes);
    }

    #[test]
    fn heads_stage_reader_blooms_unions_and_prev_impl_delta_transfers() {
        let heap = blaze_own::testing::heap();
        let at_phase = heap.shared();
        let mut stage = HeadsStage::new(crate::engine_scope_reads::ScopeReadsAs::DEFAULT);
        assert!(stage.scope_reads.is_interface());

        let cell_a = CellId { of: Name::file(b"a.rs"), cell: Cell([1; 16]) };
        let reader_a = Name::file(b"sig_a.rs");
        let reader_b = Name::file(b"sig_b.rs");
        stage.reader_blooms.push((cell_a, reader_b, blaze_engine::ModBloom(0b1000)));
        stage.reader_blooms.push((cell_a, reader_a, blaze_engine::ModBloom(0b0011)));
        stage.reader_blooms.push((cell_a, reader_a, blaze_engine::ModBloom(0b0101)));
        let blooms = stage.reader_blooms();
        assert_eq!(blooms.len(), 2);
        assert_eq!(blooms[0], (cell_a, reader_a, blaze_engine::ModBloom(0b0111)));
        assert_eq!(blooms[1], (cell_a, reader_b, blaze_engine::ModBloom(0b1000)));

        let krate = blaze_id::CrateItemKey(ContentId([0x44; 32]));
        let mod_a = blaze_id::ItemKey(ContentId::of("heads-stage-test", b"mod_a"));
        let mut prev_bytes = std::vec::Vec::new_in(Global);
        prev_bytes.extend_from_slice(b"bzimpl3-payload");
        let mut changed_mods = std::vec::Vec::new_in(Global);
        changed_mods.push(mod_a);
        let mut prev_reads = std::vec::Vec::new_in(Global);
        prev_reads.push(cell_a);
        stage.set_prev_impl_delta(krate, prev_bytes, changed_mods, prev_reads);

        let shelf = ImplShelf::new(blaze_ladder::front2::buckets::ImplShelfOpts {});
        let (got_framed, got_mods, got_reads) = take_prev_impl_delta(&mut stage.prev_impl_deltas, krate, &shelf, at_phase);
        assert_eq!(got_framed.as_deref(), Some(&b"bzimpl3-payload"[..]));
        assert_eq!(got_mods.as_deref(), Some(&[mod_a][..]));
        assert_eq!(got_reads.as_deref(), Some(&[cell_a][..]));
        assert!(stage.prev_impl_deltas.is_empty());
    }

    #[test]
    fn reentered_heads_clear_stale_refusals_and_require_producers_propagates_root_absent_to_cycles() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let at_phase = heap.shared();
        let file = Name::file(b"src/parking_lot.rs");

        // Mutually recursive pair (A <-> B) in wave 0 where A also reads missing root C (from a
        // later wave, e.g. macro-found file bumped by `serve_found`). `require_producers` must
        // propagate C onto B's failure reads so A and B wake together when C defines its cell
        // instead of deadlocking on each other's ABSENT cells.
        let sig_a = Name::new(Kind::Signature, ContentId::of("test-sig-scc", b"ThreadData"));
        let sig_b = Name::new(Kind::Signature, ContentId::of("test-sig-scc", b"ThreadDataState"));
        let sig_c = Name::new(Kind::Signature, ContentId::of("test-sig-scc", b"ThreadParker"));
        let sig_unrelated = Name::new(Kind::Signature, ContentId::of("test-sig-scc", b"BrokenOther"));
        let cell_a = CellId { of: sig_a, cell: Cell([0xAA; 16]) };
        let cell_b = CellId { of: sig_b, cell: Cell([0xBB; 16]) };
        let cell_c = CellId { of: sig_c, cell: Cell([0xCC; 16]) };
        let mk_task = |name: Name| Task {
            planned: Planned { name, phase: Phase::new(Stage::Heads, 0), source: ContentId([0; 32]), file },
            key: Key(ContentId([0; 32])),
        };
        let task_a = mk_task(sig_a);
        let task_b = mk_task(sig_b);
        let mut made_a = UnitsMade::new(at_phase);
        made_a.reads.push(cell_b);
        made_a.reads.push(cell_c);
        let mut made_b = UnitsMade::new(at_phase);
        made_b.reads.push(cell_a);
        let mut accs = [(task_a, made_a), (task_b, made_b)];
        let wave_tasks = [task_a, task_b];
        let today = [(cell_a, ContentId([1; 32])), (cell_b, ContentId([2; 32]))];
        let answer = blaze_engine::Answer::new_in(at_phase);
        let tools = blaze_engine::Tools([blaze_drive::Tool(ContentId([0; 32])); blaze_drive::key::KINDS]);
        let edit = blaze_engine::Edit { files: &[] };
        let engine = blaze_engine::Engine::new_in(
            tools,
            answer,
            &edit,
            blaze_engine::Everything,
            blaze_engine::Plant::None,
            at_phase,
        )
        .expect("empty engine");
        require_producers(&mut accs, &wave_tasks, &today, engine.view(), at_phase, alloc);
        let reads_a = accs.first().and_then(|(_, m)| m.failed.as_ref()).map(|(_, r, _)| r.as_slice());
        let reads_b = accs.get(1).and_then(|(_, m)| m.failed.as_ref()).map(|(_, r, _)| r.as_slice());
        assert!(reads_a.is_some_and(|r| r.contains(&cell_c)), "A must record missing root C");
        assert!(
            reads_b.is_some_and(|r| r.contains(&cell_c)),
            "B (mutually recursive with A) must also record missing root C so both wake together"
        );

        // When wave 2 re-enters A and B after C defines its cell, `clear_reentered_rows` must
        // clear wave 0's stale refusals for A and B while keeping unrelated refusals intact.
        let mut stage = HeadsStage::new(crate::engine_scope_reads::ScopeReadsAs::DEFAULT);
        stage.refused.push(crate::engine_head_notes::Refused::whole(sig_a, "ThreadData", "missing C"));
        stage.refused.push(crate::engine_head_notes::Refused::whole(sig_b, "ThreadDataState", "missing A"));
        stage.refused.push(crate::engine_head_notes::Refused::whole(sig_unrelated, "BrokenOther", "genuinely broken"));
        stage.made.push(Made {
            name: sig_a,
            out: ContentId([9; 32]),
            reads: Default::default(),
            payload: Default::default(),
            semantic_deps_part: None,
        });
        stage.clear_reentered_rows(&wave_tasks, at_phase);
        bstd::test::assert_eq!(stage.refused.len(), 1, "re-entered tasks must have stale refusals cleared");
        bstd::test::assert_eq!(stage.refused.first().map(|r| r.name), Some(sig_unrelated));
        assert!(stage.made.is_empty(), "re-entered task must have prior Made row cleared");
    }
}
