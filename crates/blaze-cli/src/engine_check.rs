//! `blaze check [dir] [--stats] [--workers N]` (end-state.md D157): the one checker, driven
//! through the execution engine (crates/blaze-engine). The old machine is gone (2026-11-19,
//! check_command.rs); `engine-check` is an alias of `check` in `BLAZE_APP`.
//!
//! The command plans, then drives:
//!
//! 1. **Plan.** The store is opened as `check` opens it. The layout is laid (units.rs `lay`),
//!    the dependency graph found forward from the lock and the fetches (engine_units.rs), the
//!    names world made from it. From the members' crate roots the files are found forward in
//!    waves, each wave's files probed and outlined at once on the workers. The plan: one `Units`
//!    task a units record, fetch and the graph; one `Outlines` task a file, its source the
//!    content id its bytes have today; one `Names` task a crate of the world, at its depth
//!    (engine_names.rs).
//! 2. **Drive.** One engine over an empty answer; each phase's tasks run (the outlines on the
//!    pool, engine_pool.rs; a names wave's resolutions on the workers), merged in bulk, then the
//!    phase's records put to the store sorted by key (engine_store.rs), where the next phase's
//!    tasks read them.
//! 3. **Print.** The rows the scope prints, drawn as `check` draws them (print.rs), then the
//!    closing line, which names every stage this path does not run yet as NOT checked.
//!
//! What it does not do yet: build scripts and macro modules as a stage, the heads and bodies
//! stages, the last answer, the profile, a member's scope.

use core::convert::Infallible;
use core::fmt::{self, Write as _};
use core::num::NonZeroU32;

use blaze_drive::{Kind, Locate, Name, Why};
use blaze_engine::pages::FilePlace;
use blaze_engine::{Answer, Buffer, CellId, Done, Edit, Engine, EngineError, Everything, Phase, Planned, Pool, SMap, SSet, SVec, Stage, StoredPages, Task};
use blaze_own::{SharedAlloc, Vec};
use blaze_manifest::layout::{Entry, ExtraKind, Layout, Need, Pass};
use blaze_report::query::{Counts, Outcome, outcome};
use blaze_unit_graph::record::ScannedKind;
use blaze_world::crate_list::CrateGraph;
use bstd::entry::Status;
use bstd::fs::{Dir, ReadWrite};
use bstd::Cx;
use bstd::mem::{Frame, TASK_FRAME};
use bstd::out::Out;
use bstd::path::Path;
use bstd::task::Class;

use crate::engine_names::{Handles, NamesStage, keep_first};
use crate::engine_pool::{Workers, WorkersOpts};
use crate::engine_ready_edit::{READY_KINDS, ReadyRefused};
use crate::engine_scripts::ScriptsStage;
use crate::engine_status::CoordinatorOp;
use crate::engine_store::Put;
use crate::engine_tasks::{Outlined, Tasks, WHOLE};
use crate::engine_times::{Coordinator, ns};
use crate::fetch::FetchEnv;
use crate::journal_sweep::ChangedSince as _;
use crate::phases::Phases;
use crate::run_package::FastTestSelection;
use crate::store::Store as _;
use crate::sweep::{self, FromMeta, Rows, Stamps as _};
use crate::work::{self, Job, Unread};
use crate::{CliError, print};

/// Checkout-relative path for the latest non-certified check's causal provenance Parquet file.
pub(crate) const CAUSAL: &str = crate::clean::CheckoutEntry::Causal.path();

/// Why `engine-check` stopped, naming the thing (rule 19).
#[derive(Debug)]
pub enum EngineCheckError {
    /// The engine refused its own run (engine.rs `EngineError`).
    Engine(EngineError),
    /// The authenticated directory names a row absent from its page.
    MissingIndexedRow { name: Name },
    /// A standing producer must have a payload for the next stage to open.
    MissingRecord { name: Name },
    /// A part listed a file with no path beside it in its record.
    NoPath { name: Name },
    /// A wrapped function answered `Need`: `task` reads `read`, which its plan did not hand it.
    /// The planner's bug, never a second entry (end-state.md D157: a task in the plan is entered once).
    Unseen { task: Name, read: Name },
    /// [`EngineCheckError::Unseen`] of a file a crate's names task read (an `include!`, a
    /// `mod`'s file, a data file) that the file walk did not outline: named by the crate and the
    /// file's path in its tree, not by two hashes (rule 19; turso 2026-11-21 17:22: `core/io/unix.rs`,
    /// a `mod unix;` that `cfg_block!`'s expansion writes in `turso_core`'s `core/io/mod.rs`).
    UnseenFile { task: Name, read: Name, krate: blaze_own::String<SharedAlloc<'static>>, path: blaze_own::String<SharedAlloc<'static>> },
    /// Crate `krate`'s names read `count` files no outline of the request holds, past `cap`
    /// ([`FOUND_CAP`], rule 18): the chain named by its first and last file (engine_names.rs
    /// `unoutlined`), a macro that writes modules without end.
    FoundTooMany { task: Name, krate: blaze_own::String<SharedAlloc<'static>>, count: u32, cap: u32, first: blaze_own::String<SharedAlloc<'static>>, last: blaze_own::String<SharedAlloc<'static>> },
    /// The found file `file` is read by member units of two roots: its place keeps one root
    /// ([`blaze_engine::pages::FilePlace`]'s `unit`), so the other's edge would be lost (rule 3).
    FoundTwoRoots { file: Name, first: Name, second: Name },
    /// Two names tasks outlined the found file `file` to two outlines: its text moved between
    /// their reads (one outline a file a request, rule 21).
    FoundTwoOutlines { file: Name },
    /// The names task `task` found `file` on the ready driver. The ready driver runs no names
    /// task (engine_ready_edit.rs `admit`: `READY_KINDS` holds no `CrateScope`; an edit that
    /// enters one takes the phase path), so it finds no file, and a found file of the last
    /// answer is planned there from its place as any file is: a find here is the driver's own
    /// inconsistency, checked after its drive (rule 3), never a request it serves.
    FoundOnReady { task: Name, file: Name },
    /// A table a stage keeps for the request holds no entry for `key` where `task`'s step must
    /// find one: the stage's own inconsistency, named by the table (rule 19), never a task's
    /// need (that is [`EngineCheckError::Unseen`] alone, rule 30).
    MissingEntry { task: Name, table: Table, key: Name },
    /// A task was admitted twice or its result was filed twice in one request.
    Twice { task: Name },
    /// The crates' dependency edges do not settle to depths: a cycle through `krate`.
    Cycle { krate: Name },
    /// The dependency graph was not resolved within this many levels of the lock (rule 18).
    Levels { levels: u32 },
    /// A list whose size follows the project could not grow: its allocator refused (rule 3).
    Grow { what: &'static str, had: usize },
    /// A crate's `CrateScope` payload whose `cells` section does not read as whole sorted rows
    /// (names/sections.rs, blaze-scope names_cells.rs `TABLE_ROW`): its cells cannot be defined.
    CellTable { task: Name, what: &'static str },
    /// A file whose row stands could not have its outline read back from the store.
    OutlineBack(crate::engine_store::OutlineBack),
    /// A body's findings cannot be placed for printing (engine_bodies.rs `lines`): never dropped.
    Unplaced { body: Name, what: &'static str },
    /// A body's run facts record could not be made at the Bodies put (engine_body_facts.rs).
    BodyFacts { body: Name, why: crate::engine_body_facts::MakeError },
    /// An entry whose bodies were checked in slices could not be made one result again
    /// (engine_bodies.rs `join_slices`): the stage's own inconsistency, named.
    Sliced { body: Name, what: &'static str },
    /// Stopped by a signal at a scheduling point, in `stage` (none: before the first), `at_ms`
    /// after the check began: its status is in the profile and on stderr (engine_status.rs).
    Stopped { by: bstd::procs::By, stage: Option<Stage>, at_ms: u64 },
    /// The command's stop and status signals were not caught (blaze-core run_signals.rs `Asked`).
    Signals(bstd::procs::SignalError),
    /// The status watcher did not run (engine_status.rs `watched`).
    Watcher(crate::engine_status::StatusError),
    /// The checkout's root did not resolve at the command's edge: its path and the OS's error
    /// (engine_script_reads.rs `Served::at_edge`).
    ServedRoot(blaze_proc_macro::script_sandbox::RootUnresolved),
    /// The request's or a phase's arena could not be reserved (engine_phase_mem.rs).
    PhaseMem(crate::engine_phase_mem::PhaseMemError),
    /// A start read the answer its check had just stored, and the store holds no pointer at its
    /// root name (`Some`: one it could not read). The check's bug, never a second check.
    StartNoAnswer { why: Option<crate::engine_answer::Unreadable> },
    /// The stored answer the live root `root` names has a HOLE: `why` names the record or root
    /// the store does not hold ([`crate::engine_answer::Unreadable::is_hole`]). Impossible by
    /// construction (one commit per save; blaze-cas fate groups, core.rs `fate_head`), so a
    /// store or save bug, never answered in full in its place (rule 3; [`hole_is_an_error`]).
    AnswerHole { root: blaze_own::FixedString<96>, why: crate::engine_answer::Unreadable },
    /// A file's path in the checkout (its slot) is not UTF-8: `valid` of its `len` bytes are,
    /// `name` is the file's outline when the site knows it, `at` the site ([`slot_str`]).
    PathNotUtf8 { name: Option<Name>, valid: usize, len: usize, at: &'static str },
    /// The stored answer has no unit graph row with a record (no `Cargo.lock`, or the layout
    /// refused): no program's crates can be found, so nothing starts.
    StartNoGraph,
    /// A row a start reads (`name`) is on a page of the stored answer that was refused.
    /// `why` is the stored answer's own refusal: the page of its record (`LastError::Pages`, from
    /// engine_run_answer.rs `Records::record`) or its row (`row_facts`).
    StartPage { name: Name, why: blaze_engine::last::LastError },
    /// A pinned launch's `Kind::MacroModule` row `name` cannot give the dependency-probe identity
    /// its certificate stood with ([`seed_pinned_dep_probes`]): `why` names which link of row,
    /// record key, store record and payload is broken. Never a live probe in its place (rule 3).
    PinnedProbe { name: Name, why: PinnedProbeWhy },
    /// A standing crate's impl tables could not be read on the ready path (engine_shelf_pages.rs
    /// `StoredShelf::fault`): the request's first such fault, after its drive.
    StoredShelf(crate::engine_shelf_pages::ShelfFault),
    /// A head record the request's table read did not read (engine_seeds.rs `RequestTable`): its
    /// form, or the store snapshot's refusal by key; the request stops at the merge.
    HeadRecord(crate::engine_seeds::HeadReadFault),
    StoredHeadMissing { key: blaze_drive::Key, snapshot_gen: u64 },
    MissingAnswerPayload { name: Name, record: blaze_drive::Key, key: blaze_drive::Key },
    /// The ready driver cannot serve this request (engine_ready_edit.rs `choose_driver`,
    /// `decide_ready`, `admit`): under `--driver=ready` any refusal, under no override a refusal
    /// that is a failure (`ReadyRefused::not_ready_edit` `None`); refused by name, never run on
    /// the phases instead (rule 3).
    ReadyRefused(crate::engine_ready_edit::ReadyRefused),
    /// `choose_driver` chose the ready driver, yet `fact`, one of the facts it chose it from, is
    /// missing at the ready setup (engine_check.rs `checking`): a bug of the choice's caller.
    WakeWithout { fact: &'static str },
    /// The ready driver stopped (blaze-engine ready.rs `Error`), kept in the command's heap.
    Ready(blaze_engine::ready::Error<'static>),
    /// A ready kind's run could not give `task` its row (engine_ready_check.rs): its file or
    /// unit not in the request's outlines, its lint walk not holding it, a body that made a
    /// record inline; or the ready scope left it owed. The ready path's own inconsistency,
    /// named, never run another way.
    ReadyHost { task: Name, what: &'static str },
    /// The ready path's kinds table refused (blaze-engine kinds.rs `KindsError`).
    ReadyKinds(blaze_engine::kinds::KindsError),
    /// A task needed the names world and it could not be made from the graph's record the
    /// crate list was read with (names.rs `made_or_make`).
    NamesWorld(crate::names::WorldRefused),
    /// A build-script module lookup's source could not be made: its lock closure's files
    /// digest was not kept, or its package has no lock entry (names.rs `script_module_source`,
    /// units.rs `script_closure_digests`).
    ScriptClosure(crate::names::ScriptClosure),
    /// A block of the last lines record could not be split or searched where the tail carries
    /// its entries (engine_lines.rs `keep_split`, `has_told`): checked at its decode, so a bug.
    Lines(crate::engine_lines::LinesError),
    /// A crate's module tree reaches a file none of the request's outlines holds
    /// (engine_body_plan.rs `reached`): the plan's or the ready setup's gap, named (rule 3).
    Unoutlined(crate::engine_body_plan::Unoutlined),
    /// Writing or reading `.blaze/causal.parquet` failed (`blaze-causal`).
    Causal(blaze_causal::CausalParquetError),
    /// Admission or dispatch left a stage with work but no producer that could make progress.
    Stalled { stage: Stage, pending: usize, first: Option<Name> },
}

/// The request's tables a stage looks an entry up in, each named where it lives
/// ([`EngineCheckError::MissingEntry`]). One variant a table; a stage that keeps another adds
/// its own.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Table {
    /// The names world's crate index (names.rs `Names::crate_at`).
    WorldCrates,
    /// The names stage itself, or its world, gone while a names step needs it
    /// (engine_names.rs `NamesStage::names`, engine_check.rs `Drive::names`).
    NamesWorld,
    /// The dependencies' exports mapped for one names wave (engine_names.rs `WaveInputs::slots`).
    MappedExports,
    /// The wave's wire headers waiting for the put (engine_names.rs `NamesStage::heads`).
    WaveHeads,
    /// The pipelined names tasks running (engine_names.rs `NamesQueue::running`).
    NamesRunning,
    /// The pipelined names tasks answered and not yet filed (engine_names.rs `NamesQueue::answered`).
    NamesAnswered,
    /// The pipelined names tasks' filing order (engine_names.rs `NamesQueue::order`).
    NamesOrder,
    /// The Bodies phase's run facts, handed to its put (engine_check.rs `run_stage`, `put_phase`).
    BodyFacts,
    /// The names world's build-script module index (names.rs `script_module`).
    WorldScriptModules,
    /// Each planned script task's reads (engine_scripts.rs `ScriptsStage::reads`).
    ScriptReads,
    /// The planned script runs by name (engine_scripts.rs `ScriptsStage::runs`).
    ScriptRuns,
    /// The script tasks running on workers (engine_scripts.rs `ScriptQueue::running`).
    ScriptsRunning,
    /// A finished script worker's answer slot (engine_scripts.rs `Running::output`).
    ScriptsOutput,
    /// The script tasks' filing order (engine_scripts.rs `ScriptQueue::order`).
    ScriptsOrder,
    /// The given cells' tasks (engine_scripts.rs `ScriptsStage::given`).
    ScriptsGiven,
    /// The script tasks answered and not yet filed (engine_scripts.rs `ScriptsStage::completed`).
    ScriptsCompleted,
    /// What the names said of the found files, applied once (engine_check.rs `Served`): a found
    /// file's place, its outline's task in its plan, or the table set a second time.
    FoundServed,
}

impl fmt::Display for Table {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Table::WorldCrates => "the names world's crate index (names.rs `crate_at`)",
            Table::NamesWorld => "the names stage's world (engine_names.rs `NamesStage::names`)",
            Table::MappedExports => "the names wave's mapped dependency exports (engine_names.rs `WaveInputs::slots`)",
            Table::WaveHeads => "the names wave's headers for the put (engine_names.rs `NamesStage::heads`)",
            Table::NamesRunning => "the running names tasks (engine_names.rs `NamesQueue::running`)",
            Table::NamesAnswered => "the answered names tasks (engine_names.rs `NamesQueue::answered`)",
            Table::NamesOrder => "the names tasks' filing order (engine_names.rs `NamesQueue::order`)",
            Table::BodyFacts => "the Bodies phase's run facts (engine_check.rs `run_stage`)",
            Table::WorldScriptModules => "the names world's build-script module index (names.rs `script_module`)",
            Table::ScriptReads => "the planned script tasks' reads (engine_scripts.rs `ScriptsStage::reads`)",
            Table::ScriptRuns => "the planned script runs (engine_scripts.rs `ScriptsStage::runs`)",
            Table::ScriptsRunning => "the running script tasks (engine_scripts.rs `ScriptQueue::running`)",
            Table::ScriptsOutput => "a finished script worker's answer slot (engine_scripts.rs `Running::output`)",
            Table::ScriptsOrder => "the script tasks' filing order (engine_scripts.rs `ScriptQueue::order`)",
            Table::ScriptsGiven => "the given cells' tasks (engine_scripts.rs `ScriptsStage::given`)",
            Table::ScriptsCompleted => "the answered script tasks (engine_scripts.rs `ScriptsStage::completed`)",
            Table::FoundServed => "the found files served (engine_check.rs `Served`)",
        })
    }
}

impl From<crate::engine_phase_mem::PhaseMemError> for CliError {
    fn from(error: crate::engine_phase_mem::PhaseMemError) -> CliError {
        CliError::EngineCheck(EngineCheckError::PhaseMem(error))
    }
}

/// A list that could not grow ([`EngineCheckError::push`]): its words and its length, plain, so a
/// caller that keeps the refusal across a loop to return it after (engine_bodies.rs `groups`)
/// holds no must-handle error on the loop's other exits; `?` makes it [`EngineCheckError::Grow`].
#[derive(Clone, Copy, Debug)]
pub(crate) struct Grew {
    pub(crate) what: &'static str,
    pub(crate) had: usize,
}

impl From<Grew> for EngineCheckError {
    fn from(Grew { what, had }: Grew) -> EngineCheckError {
        EngineCheckError::Grow { what, had }
    }
}

impl EngineCheckError {
    /// `value` pushed onto `list` (`what`), or the refusal naming the list and its length.
    pub(crate) fn push<T, A: core::alloc::Allocator>(list: &mut Vec<T, A>, value: T, what: &'static str) -> Result<(), Grew> {
        let had = list.len();
        list.try_push(value).map_err(|_| Grew { what, had })
    }
}

impl fmt::Display for EngineCheckError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            EngineCheckError::Engine(error @ EngineError::Last { error: blaze_engine::last::LastError::Pages(blaze_engine::pages::PagesError::Missing { .. }) }) => {
                write!(f, "the engine: {error} (run `blaze clean` to discard this checkout's cached answer)")
            }
            EngineCheckError::Engine(error) => write!(f, "the engine: {error}"),
            EngineCheckError::MissingIndexedRow { name } => write!(f, "stored answer directory names missing row {name:?}"),
            EngineCheckError::MissingRecord { name } => write!(f, "stored answer row {name:?} has no producer record"),
            EngineCheckError::NoPath { name } => write!(f, "{name:?}: a file part with no path in its record (engine_check.rs `plan`)"),
            EngineCheckError::Unseen { task, read } => {
                write!(f, "{task:?} needs {read:?}, which its plan did not hand it: the planner did not see that read (engine_names.rs, engine_units.rs)")
            }
            EngineCheckError::UnseenFile { task, read, krate, path } => write!(
                f,
                "crate `{krate}`'s names read the file `{path}` ({task:?} needs {read:?}), which its plan did not hand it: the file walk did not outline that file, and the names did not serve it. A module file a macro writes (`cfg_if!`'s `mod unix;`, `mod $name;`, a proc macro's `mod`), or an `include!` of a computed path, is outlined by the names that read it and planned after them (engine_names.rs `Job::run`, engine_check.rs `serve_found`); this read was not served (the control's plant, engine_check.rs `without_found_serve`)"
            ),
            EngineCheckError::FoundTooMany { task, krate, count, cap, first, last } => write!(
                f,
                "crate `{krate}`'s names ({task:?}) read {count} files the file walk did not outline, from `{first}` to `{last}`: past the cap of {cap} files a crate's names may find in one request (rule 18, engine_check.rs `FOUND_CAP`, engine_names.rs `unoutlined`)"
            ),
            EngineCheckError::FoundTwoRoots { file, first, second } => write!(f, "the found file {file:?} is read by the names of member units of two roots, {first:?} and {second:?}: its place keeps one root, so the other's module tree would lose it (engine_check.rs `serve_found`, rule 3)"),
            EngineCheckError::FoundTwoOutlines { file } => write!(f, "two crates' names outlined the found file {file:?} to two outlines in one request: its text moved between their reads (engine_check.rs `serve_found`, rule 21)"),
            EngineCheckError::FoundOnReady { task, file } => write!(f, "{task:?} read {file:?}, a file no outline of the request holds, on the ready driver, which runs no names task (engine_ready_edit.rs `admit`, `READY_KINDS`): the driver's own inconsistency (engine_check.rs `FoundOnReady`)"),
            EngineCheckError::MissingEntry { task, table, key } => write!(f, "{task:?}: {table} holds no entry for {key:?}: the stage's own inconsistency, never a read the plan missed"),
            EngineCheckError::Twice { task } => write!(f, "{task:?} was admitted or filed more than once in this request"),
            EngineCheckError::Cycle { krate } => write!(f, "the crates' dependencies do not settle to depths: a cycle, seen from {krate:?} (engine_names.rs `plan`)"),
            EngineCheckError::Levels { levels } => write!(f, "the dependency graph was not resolved in {levels} levels of the lock (engine_units.rs `LEVELS`)"),
            EngineCheckError::Grow { what, had } => write!(f, "{what}: the list could not grow past {had} entries: its allocator refused (engine_*.rs)"),
            EngineCheckError::CellTable { task, what } => write!(f, "{task:?}: its record's cell table {what} (engine_names.rs `cells_of`)"),
            EngineCheckError::OutlineBack(crate::engine_store::OutlineBack::Missing { name, key }) => {
                write!(f, "{name:?}: its row stands, and the store holds no outline at {key:?}, the key the stored answer names (engine_check.rs `plan`; run `blaze clean` to discard this checkout's cached answer)")
            }
            EngineCheckError::OutlineBack(crate::engine_store::OutlineBack::Unreadable { name, key, why }) => {
                write!(f, "{name:?}: the outline at {key:?} is no whole drive record of it ({why:?}) (engine_store.rs `outline_from`)")
            }
            EngineCheckError::Unplaced { body, what } => write!(f, "{body:?}: its findings cannot be placed for printing: {what} (engine_bodies.rs `lines`)"),
            EngineCheckError::BodyFacts { body, why } => write!(f, "{body:?}: its run facts record cannot be made: {why}"),
            EngineCheckError::Sliced { body, what } => write!(f, "{body:?}: its bodies were checked in slices and cannot be made its one result again: {what} (engine_bodies.rs `join_slices`)"),
            EngineCheckError::Stopped { by, stage, at_ms } => match stage {
                Some(stage) => write!(f, "stopped by {} at {at_ms} ms in stage {stage:?}; where it stood is in {} (engine_status.rs)", by.name(), print::PROFILE),
                None => write!(f, "stopped by {} at {at_ms} ms before the first stage; where it stood is in {} (engine_status.rs)", by.name(), print::PROFILE),
            },
            EngineCheckError::Signals(error) => write!(f, "its stop and status signals: {error} (engine_check.rs `serve`)"),
            EngineCheckError::Watcher(error) => write!(f, "{error}"),
            EngineCheckError::ServedRoot(error) => write!(f, "the checkout's root: {error} (engine_script_reads.rs `Served::at_edge`)"),
            EngineCheckError::PhaseMem(error) => write!(f, "{error}"),
            EngineCheckError::StartNoAnswer { why: None } => write!(f, "the check stored no answer at the checkout's root name for the start to read (engine_check.rs `check_for_start`)"),
            EngineCheckError::StartNoAnswer { why: Some(why) } => write!(f, "the answer the check stored could not be read for the start: {why} (engine_check.rs `check_for_start`)"),
            EngineCheckError::AnswerHole { root, why } => {
                match root.text() {
                    Ok(root) => write!(f, "the stored answer the root `{root}` names has a hole: ")?,
                    Err(long) => write!(f, "the stored answer a root names has a hole (its name did not fit: {long}): ")?,
                }
                why.reason(f)?;
                write!(
                    f,
                    ". A save puts every record in the commit that names it and the store evicts and expires an answer's roots as one group (blaze-cas core.rs `fate_head`), so this is a store or save bug, not a miss (engine_check.rs `hole_is_an_error`); `blaze clean .` discards the answer"
                )
            }
            EngineCheckError::PathNotUtf8 { name, valid, len, at } => {
                f.write_str("a file's path in the checkout is not UTF-8")?;
                if let Some(name) = name {
                    write!(f, " (the outline {name:?})")?;
                }
                write!(f, ": its first {valid} of {len} bytes are (engine_check.rs `{at}`)")
            }
            EngineCheckError::StartNoGraph => write!(f, "the checkout's answer has no dependency graph (no `Cargo.lock`, or its layout was refused): no program can start (engine_check.rs `check_for_start`)"),
            EngineCheckError::StoredShelf(fault) => write!(f, "{fault}"),
            EngineCheckError::HeadRecord(fault) => write!(f, "{fault}"),
            EngineCheckError::StoredHeadMissing { key, snapshot_gen } => {
                write!(f, "head record {key} from the prior stored answer is missing in store snapshot generation {snapshot_gen}")
            }
            EngineCheckError::MissingAnswerPayload { name, record, key } => {
                if key == record {
                    write!(f, "the answer page's {:?} record {key} is missing from the store", name.kind)
                } else {
                    write!(f, "record {key} owned by the answer page's {:?} record {record} is missing from the store", name.kind)
                }
            }
            EngineCheckError::StartPage { name, why } => write!(f, "{name:?}: a page of the stored answer is refused ({why}), so the start cannot read its row (engine_run_answer.rs `Records`)"),
            EngineCheckError::PinnedProbe { name, why } => write!(f, "{name:?}: {} (engine_check.rs `seed_pinned_dep_probes`)", why.says()),
            EngineCheckError::ReadyRefused(refused) => write!(f, "{refused}"),
            EngineCheckError::WakeWithout { fact } => write!(f, "the ready driver was chosen (engine_ready_edit.rs `choose_driver`) but the ready setup has no {fact} (engine_check.rs `checking`)"),
            EngineCheckError::Ready(error) => write!(f, "the ready driver: {error}"),
            EngineCheckError::ReadyHost { task, what } => write!(f, "{task:?}: {what} (engine_ready_check.rs)"),
            EngineCheckError::ReadyKinds(error) => write!(f, "the ready path's kinds: {error} (engine_ready_check.rs `drive_edit`)"),
            EngineCheckError::NamesWorld(why) => write!(f, "{why}"),
            EngineCheckError::ScriptClosure(why) => write!(f, "{why}"),
            EngineCheckError::Lines(why) => write!(f, "{why} (engine_check.rs `lines_of`, `ready_setup`)"),
            EngineCheckError::Unoutlined(why) => write!(f, "{why}"),
            EngineCheckError::Causal(why) => write!(f, "causal provenance ({CAUSAL}): {why}"),
            EngineCheckError::Stalled { stage, pending, first } => {
                write!(f, "stage {stage:?} stalled with {pending} pending task(s) and no runnable producer")?;
                if let Some(first) = first {
                    write!(f, ". First stuck task {first:?}")?;
                }
                Ok(())
            }
        }
    }
}

/// Which link from a pinned `Kind::MacroModule` row to its dependency-probe payload is broken
/// ([`EngineCheckError::PinnedProbe`]): one variant per link, in the order they are followed.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum PinnedProbeWhy {
    /// The stored answer pins the row but holds no header for it.
    HeaderMissing,
    /// The row's header names no record key.
    NoRecordKey,
    /// The store does not hold the record the header names.
    RecordMissing,
    /// The record the store holds is not a whole `blaze_drive` record.
    RecordMalformed,
    /// The record names a task other than the row.
    RecordNamesOther,
    /// The record's payload is not empty and not a 64-byte hex probe identity.
    PayloadMalformed,
}

impl PinnedProbeWhy {
    /// The broken link, in words.
    pub fn says(self) -> &'static str {
        match self {
            PinnedProbeWhy::HeaderMissing => "a pinned MacroModule header is missing from the stored answer",
            PinnedProbeWhy::NoRecordKey => "a pinned MacroModule row has no stored record key",
            PinnedProbeWhy::RecordMissing => "a pinned MacroModule record is missing from the store",
            PinnedProbeWhy::RecordMalformed => "a pinned MacroModule record in the store is malformed",
            PinnedProbeWhy::RecordNamesOther => "a pinned MacroModule record in the store names a different task",
            PinnedProbeWhy::PayloadMalformed => "a pinned MacroModule record carries a malformed dependency-probe payload",
        }
    }
}

impl From<EngineError> for CliError {
    fn from(error: EngineError) -> CliError {
        CliError::EngineCheck(EngineCheckError::Engine(error))
    }
}

/// Why engine_check.rs drops an error on purpose ([`bstd::error::ignored`]): one variant per reason.
#[derive(Clone, Copy)]
enum Ignore {
    /// A later error of a check that already fails with an earlier one, which is returned.
    AfterFailure,
    /// The error of an attempt the check recovers from by starting again (`check`'s recovery).
    Recovered,
    /// Opening a stored answer failed for a start that can run without a standing graph.
    OptionalStartAnswer,
    /// The answer could not be cached after its findings were printed. The warning names the key.
    SaveSkipped,
    /// The start's own error when the start's graph page was refused: the page's refusal
    /// (`EngineCheckError::StartPage`) is returned, naming the row the start was given none for.
    UnderStartPage,
    /// Reading the previous outline or resplit sidecar from the snapshot failed while attempting
    /// incremental resplit: returning `None` falls through to a fresh full outline of the file.
    ResplitSnapshot,
    /// Reading a standing member crate's snapshot record during speculative pipelined Heads/Bodies
    /// readiness failed; the member stays deferred until the standard non-pipelined stage runs.
    PipelinedHeldScan,
}

impl bstd::error::Why for Ignore {
    fn id(self) -> &'static str {
        match self {
            Ignore::AfterFailure => "after-failure: the check already fails with an earlier error, which is returned; this one was met after it on the way out",
            Ignore::UnderStartPage => "under-start-page: the start's graph page was refused and that refusal (StartPage, naming the row) is returned; the start ran without the row, so its own error follows from the refusal",
            Ignore::Recovered => "recovered: the attempt's base named a record no longer in the store; the check starts again from another base or none, counted on the profile's base line (rule 78)",
            Ignore::OptionalStartAnswer => "optional-start-answer: the start can run without a standing graph",
            Ignore::SaveSkipped => "save-skipped: the prior answer lost a payload after the check printed; the warning names the missing record",
            Ignore::ResplitSnapshot => "resplit-snapshot: reading the prior outline or resplit sidecar from the snapshot failed; returning None falls through to outlining the file freshly",
            Ignore::PipelinedHeldScan => "pipelined-held-scan: reading a standing member's snapshot record during pipelined Heads/Bodies readiness failed; the member waits for the standard stage",
        }
    }
}

/// A file's slot (its path in the checkout) as text, or the typed error naming the file and
/// the site `at` ([`EngineCheckError::PathNotUtf8`]).
fn slot_str<'b>(slot: &'b [u8], name: Option<Name>, at: &'static str) -> Result<&'b str, EngineCheckError> {
    core::str::from_utf8(slot).map_err(|why| EngineCheckError::PathNotUtf8 { name, valid: why.valid_up_to(), len: slot.len(), at })
}

impl From<EngineCheckError> for CliError {
    fn from(error: EngineCheckError) -> CliError {
        CliError::EngineCheck(error)
    }
}

/// The command: its arguments are `check`'s.
#[expect(clippy::too_many_arguments, reason = "the command's edge: each argument one specific capability")]
pub(crate) fn run(
    cx: &Cx,
    args: &bstd::args::Args,
    fs: &bstd::fs::Fs,
    env: Option<&bstd::env::Env>,
    net: Option<&bstd::net::Net>,
    host: &bstd::host::Host,
    clock: &bstd::clock::Clock,
    rng: &mut bstd::rng::Rng,
    out: &Out,
    err: &Out,
    phases: &mut Phases,
    heap: &'static blaze_own::Heap,
) -> Result<Status, CliError> {
    run_with_toolchain(cx, args, fs, env, net, host, clock, rng, out, err, phases, heap, blaze_toolchain::PINNED)
}

/// Like [`run`], using an explicit [`blaze_toolchain::ToolchainId`] (for deterministic `SimWorld`
/// tests using `blaze_world::fixture::shelf` alongside the production pinned toolchain).
#[expect(clippy::too_many_arguments, reason = "the command's edge: each argument one specific capability")]
pub(crate) fn run_with_toolchain(
    cx: &Cx,
    args: &bstd::args::Args,
    fs: &bstd::fs::Fs,
    env: Option<&bstd::env::Env>,
    net: Option<&bstd::net::Net>,
    host: &bstd::host::Host,
    clock: &bstd::clock::Clock,
    rng: &mut bstd::rng::Rng,
    out: &Out,
    err: &Out,
    phases: &mut Phases,
    heap: &'static blaze_own::Heap,
    toolchain: blaze_toolchain::ToolchainId,
) -> Result<Status, CliError> {
    match serve(cx, args, fs, env, net, host, clock, rng, out, err, phases, heap, None, toolchain) {
        // Its words are on stderr and in the profile already: the status a shell gives a
        // process the signal ended (128 and its number).
        Err(CliError::EngineCheck(EngineCheckError::Stopped { by, .. })) => Ok(Status(128 + by.number())),
        other => other,
    }
}

#[derive(Clone, Copy)]
enum WhyMode<'a> {
    Summary,
    Target(&'a str),
}

/// `blaze why [<file or file::item> | --top [N] | --wasted [N]]` (engine_why.rs), in the
/// checkout blaze stands in: causal provenance summary or shortest causal chain from
/// `.blaze/causal.parquet`, falling back to the stored `Kept` walk for untouched items.
#[expect(clippy::too_many_arguments, reason = "the command's edge: each argument one specific capability")]
pub(crate) fn why(
    cx: &Cx,
    args: &bstd::args::Args,
    fs: &bstd::fs::Fs,
    env: Option<&bstd::env::Env>,
    net: Option<&bstd::net::Net>,
    host: &bstd::host::Host,
    clock: &bstd::clock::Clock,
    rng: &mut bstd::rng::Rng,
    out: &Out,
    err: &Out,
    phases: &mut Phases,
    heap: &'static blaze_own::Heap,
) -> Result<Status, CliError> {
    let parse_limit = |raw: &str, usage: &'static str| -> Result<usize, CliError> {
        let n = raw.parse::<usize>().map_err(|_| CliError::Usage(usage))?;
        if n == 0 {
            return Err(CliError::Usage(usage));
        }
        Ok(n)
    };
    let mut direct_query: Option<crate::engine_why::WhyQuery<'static>> = None;
    let first = args.get(2);
    if first.is_none() {
        direct_query = Some(crate::engine_why::WhyQuery::Summary { limit: blaze_causal::DEFAULT_SUMMARY_TOP });
    } else if matches!(first, Some("--top" | "--wasted"))
        || first.is_some_and(|w| w.starts_with("--top=") || w.starts_with("--wasted="))
    {
        let word = first.unwrap_or("");
        let mut at = 3usize;
        let query = if word == "--top" {
            let limit = match args.get(at) {
                Some(next) if !next.starts_with('-') => {
                    at += 1;
                    parse_limit(next, "`blaze why --top [N]` takes a positive integer")?
                }
                _ => blaze_causal::DEFAULT_SUMMARY_TOP,
            };
            crate::engine_why::WhyQuery::Top { limit }
        } else if let Some(raw) = word.strip_prefix("--top=") {
            crate::engine_why::WhyQuery::Top {
                limit: parse_limit(raw, "`blaze why --top=N` takes a positive integer")?,
            }
        } else if word == "--wasted" {
            let limit = match args.get(at) {
                Some(next) if !next.starts_with('-') => {
                    at += 1;
                    parse_limit(next, "`blaze why --wasted [N]` takes a positive integer")?
                }
                _ => blaze_causal::DEFAULT_SUMMARY_TOP,
            };
            crate::engine_why::WhyQuery::Wasted { limit }
        } else {
            let raw = word.strip_prefix("--wasted=").unwrap_or("");
            crate::engine_why::WhyQuery::Wasted {
                limit: parse_limit(raw, "`blaze why --wasted=N` takes a positive integer")?,
            }
        };
        if args.get(at).is_some() {
            return Err(CliError::Usage("`blaze why --top [N]` and `blaze why --wasted [N]` take no extra arguments"));
        }
        direct_query = Some(query);
    }
    if let Some(query) = direct_query {
        let frame = cx.frame();
        let located = crate::run_package::locate(cx, fs, &crate::checkout::Checkout::Here, frame)?;
        return Ok(crate::engine_why::query_causal(cx, &located.root, query, out)?.unwrap_or(Status::FAILED));
    }
    let mode = match first.filter(|word| !word.starts_with('-')) {
        Some(target) => WhyMode::Target(work::held_str(target, cx.frame())),
        None => WhyMode::Summary,
    };
    serve(cx, args, fs, env, net, host, clock, rng, out, err, phases, heap, Some(mode), blaze_toolchain::PINNED)
}

const WARM_TOOLCHAIN_USAGE: &str = "blaze warm-toolchain [--target <triple>] [--workers N] [--power auto|eco|max] [--origin <url|folder>] [--origin-key <hex>] [--fresh] [--offline] [--stats]: warm core/alloc/std/proc_macro (target and wasm32-wasip1 macro side, edition 2024), bstd (edition blaze-2026.11), and the pinned clang toolchain shelf into the shared home store";

const WARM_WORKSPACE_TOML: &[u8] = b"[workspace]\nmembers = [\"std_probe\", \"bstd_probe\", \"pm_probe\"]\nresolver = \"2\"\n";
const WARM_STD_TOML: &[u8] = b"[package]\nname = \"std_probe\"\nversion = \"0.1.0\"\nedition = \"2024\"\n";
const WARM_STD_LIB: &[u8] = b"pub fn warm_std() -> usize {\n    std::vec::Vec::<u8>::new().len()\n}\n";
const WARM_BSTD_TOML: &[u8] = b"[package]\nname = \"bstd_probe\"\nversion = \"0.1.0\"\nedition = \"blaze-2026.11\"\n";
const WARM_BSTD_LIB: &[u8] = b"pub fn warm_bstd() -> usize {\n    0\n}\n";
const WARM_PM_TOML: &[u8] = b"[package]\nname = \"pm_probe\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\n[lib]\nproc-macro = true\n";
const WARM_PM_LIB: &[u8] = b"extern crate proc_macro;\n\n#[proc_macro]\npub fn warm_pm(input: proc_macro::TokenStream) -> proc_macro::TokenStream {\n    input\n}\n";

fn write_warm_file(cx: &Cx, dir: &Dir<ReadWrite>, path: &str, bytes: &[u8], frame: &Frame) -> Result<(), CliError> {
    let p = Path::new(path)?;
    let mut existing = bstd::mem::Bytes::new_in(frame, "warm-toolchain existing");
    match dir.read_all(cx, &p, &mut existing) {
        Ok(_) if existing.as_slice() == bytes => return Ok(()),
        Ok(_) => {}
        Err(err) if matches!(err.kind, bstd::fs::FsKind::NotFound) => {}
        Err(err) => return Err(err.into()),
    }
    dir.publish(cx, &p, bstd::fs::Content::bytes(bytes), bstd::fs::Durable::No)?;
    Ok(())
}

/// Ensures the host's pinned clang shelf during `blaze warm-toolchain`, using injectable
/// transport/unpack seams so tests verify the exact production wiring without hitting GitHub.
#[cfg(test)]
pub(crate) fn warm_clang_shelf_with(
    pin_table: &str,
    home: &str,
    host: &str,
    mode: blaze_proc_macro::clang_shelf::ShelfMode,
    fetcher: &mut dyn blaze_proc_macro::clang_shelf::ArchiveFetcher,
    unpacker: &mut dyn blaze_proc_macro::clang_shelf::ArchiveUnpacker,
    heap: &'static blaze_own::Heap,
) -> Result<blaze_proc_macro::clang_shelf::EnsureOutcome, blaze_proc_macro::clang_shelf::ClangShelfError> {
    let paths = blaze_proc_macro::clang_shelf::resolve_shelf_paths_in_table(pin_table, home, host)?;
    blaze_proc_macro::clang_shelf::ensure_shelf_with(pin_table, &paths, mode, fetcher, unpacker, heap)
}

/// Formats the user-facing `blaze warm-toolchain` status line for the pinned clang shelf.
pub(crate) fn format_warm_clang_line<'f>(
    host: &str,
    outcome: &blaze_proc_macro::clang_shelf::EnsureOutcome,
    frame: &'f Frame,
) -> blaze_own::String<&'f Frame> {
    match outcome {
        blaze_proc_macro::clang_shelf::EnsureOutcome::Hit { shelf_dir } => {
            bstd::mem::format_in!(frame, "clang shelf ({host}) already present at {shelf_dir}")
        }
        blaze_proc_macro::clang_shelf::EnsureOutcome::Fetched { shelf_dir, bytes } => {
            bstd::mem::format_in!(frame, "warmed clang shelf ({host}) at {shelf_dir} ({bytes} bytes verified)")
        }
        blaze_proc_macro::clang_shelf::EnsureOutcome::Raced { shelf_dir } => {
            bstd::mem::format_in!(frame, "clang shelf ({host}) published concurrently at {shelf_dir}")
        }
    }
}

/// Formats the user-facing `blaze warm-toolchain` summary line.
///
/// Never claims the toolchain was warmed when the probe check returned a non-zero status;
/// failure lines print to stderr alongside the probe diagnostics emitted by `check_live`.
pub(crate) fn format_warm_toolchain_line<'f>(
    tc_prefix: &str,
    host: &str,
    status: Status,
    entered: u32,
    tasks: u32,
    puts: u32,
    frame: &'f Frame,
) -> blaze_own::String<&'f Frame> {
    if status == Status::OK {
        bstd::mem::format_in!(
            frame,
            "warmed toolchain {tc_prefix} ({host}): {entered} of {tasks} task(s) entered, {puts} record(s) put"
        )
    } else {
        bstd::mem::format_in!(
            frame,
            "warm-toolchain {tc_prefix} ({host}) failed (exit {}): {entered} of {tasks} task(s) entered, {puts} record(s) put",
            status.0
        )
    }
}

/// Configures diagnostic display for `blaze warm-toolchain`: stay quiet when every probe
/// succeeds cleanly, but always surface probe errors/failures instead of swallowing them.
pub(crate) fn configure_warm_toolchain_shown(shown: &mut print::Shown<'_>) {
    shown.quiet = false;
    shown.quiet_when_clean = true;
}

/// Parsed `blaze warm-toolchain` CLI arguments.
enum WarmToolchainParsed<'a> {
    Help,
    Run {
        flags: crate::Flags<'a>,
        fresh: bool,
        target: crate::graph::TargetTriple,
    },
}

fn parse_warm_toolchain_args<'a>(args: &'a bstd::args::Args) -> Result<WarmToolchainParsed<'a>, CliError> {
    let mut flags = crate::Flags::empty();
    let mut fresh = false;
    let mut at = 2;
    while let Some(arg) = args.get(at) {
        at += 1;
        if arg == "-h" {
            return Ok(WarmToolchainParsed::Help);
        }
        let Some(long) = arg.strip_prefix("--") else {
            return Err(CliError::Usage(WARM_TOOLCHAIN_USAGE));
        };
        let (name, inline_val) = match long.split_once('=') {
            Some((k, v)) => (k, Some(v)),
            None => (long, None),
        };
        match (name, inline_val) {
            ("help", None) => return Ok(WarmToolchainParsed::Help),
            ("fresh", None) => fresh = true,
            ("offline", None) => flags.offline = true,
            ("stats", None) => flags.stats = true,
            ("target", Some(raw)) => {
                if raw.is_empty() {
                    return Err(CliError::Usage(WARM_TOOLCHAIN_USAGE));
                }
                flags.target = Some(raw);
            }
            ("target", None) => {
                let raw = args.get(at).ok_or_else(|| CliError::Usage(WARM_TOOLCHAIN_USAGE))?;
                at += 1;
                flags.target = Some(raw);
            }
            ("workers", Some(raw)) => {
                let parsed = raw.parse::<NonZeroU32>().map_err(|_| CliError::Usage("--workers takes a positive integer"))?;
                flags.workers = Some(parsed);
            }
            ("workers", None) => {
                let raw = args.get(at).ok_or_else(|| CliError::Usage(WARM_TOOLCHAIN_USAGE))?;
                at += 1;
                let parsed = raw.parse::<NonZeroU32>().map_err(|_| CliError::Usage("--workers takes a positive integer"))?;
                flags.workers = Some(parsed);
            }
            ("power", Some(raw)) => flags.power = crate::parse_power(raw)?,
            ("power", None) => {
                let raw = args.get(at).ok_or_else(|| CliError::Usage("--power takes auto, eco, or max"))?;
                at += 1;
                flags.power = crate::parse_power(raw)?;
            }
            ("origin", None) => {
                let raw = args.get(at).ok_or_else(|| CliError::Usage(WARM_TOOLCHAIN_USAGE))?;
                at += 1;
                flags.origin = Some(raw);
            }
            ("origin-key", None) => {
                let raw = args.get(at).ok_or_else(|| CliError::Usage(WARM_TOOLCHAIN_USAGE))?;
                at += 1;
                flags.origin_key = Some(raw);
            }
            _ => return Err(CliError::Usage(WARM_TOOLCHAIN_USAGE)),
        }
    }
    let target = flags.target_triple()?;
    Ok(WarmToolchainParsed::Run { flags, fresh, target })
}

/// `blaze warm-toolchain`: pre-warms `core`/`alloc`/`std` (edition 2024), `bstd`
/// (edition `blaze-2026.11`), and the pinned clang shelf (`pins/clang.json`) into the shared
/// `~/.blaze` home and refreshes `tool-base.<PINNED>.<target>.<tools>` so every fresh project
/// and worktree on that target reuses them.
#[expect(clippy::too_many_arguments, reason = "the command's edge: each argument one specific capability")]
pub(crate) fn warm_toolchain(
    cx: &Cx,
    args: &bstd::args::Args,
    fs: &bstd::fs::Fs,
    env: Option<&bstd::env::Env>,
    net: Option<&bstd::net::Net>,
    host: &bstd::host::Host,
    _clock: &bstd::clock::Clock,
    rng: &mut bstd::rng::Rng,
    out: &Out,
    err: &Out,
    phases: &mut Phases,
    heap: &'static blaze_own::Heap,
) -> Result<Status, CliError> {
    let (flags, fresh, target) = match parse_warm_toolchain_args(args)? {
        WarmToolchainParsed::Help => {
            out.line(cx, WARM_TOOLCHAIN_USAGE)?;
            return Ok(Status::OK);
        }
        WarmToolchainParsed::Run { flags, fresh, target } => (flags, fresh, target),
    };
    let request = request_frame()?;
    let home_var = crate::user_home(env)?;
    let home_root = crate::store::HomeRoot::from_env(env)?;
    if !cx.is_simulated()
        && let Some(home_str) = home_var
    {
        let shelf_mode = if flags.offline {
            blaze_proc_macro::clang_shelf::ShelfMode::Offline
        } else {
            blaze_proc_macro::clang_shelf::ShelfMode::Online
        };
        let tls = blaze_proc_macro::clang_shelf::TlsCertPlaces {
            cert_file: crate::env_var(env, "SSL_CERT_FILE")?,
            cert_dir: crate::env_var(env, "SSL_CERT_DIR")?,
        };
        let clang_outcome = blaze_proc_macro::clang_shelf::ensure_clang_shelf(
            blaze_proc_macro::clang_shelf::EnsureClangShelfOpts {
                home: home_str,
                host: crate::graph::TRIPLE,
                mode: shelf_mode,
                tls,
                heap,
            },
            None,
        )
        .map_err(|error| CliError::ClangShelf(blaze_own::Box::new_in(error, heap.alloc())))?;
        let line = format_warm_clang_line(crate::graph::TRIPLE, &clang_outcome, &request);
        out.line(cx, format_args!("{}", line.as_str()))?;
    }
    let home = crate::store::Home::of(cx, fs, home_root)?;
    let rel_ws = "warm-toolchain";
    write_warm_file(cx, home.dir(), "warm-toolchain/Cargo.toml", WARM_WORKSPACE_TOML, &request)?;
    write_warm_file(cx, home.dir(), "warm-toolchain/std_probe/Cargo.toml", WARM_STD_TOML, &request)?;
    write_warm_file(cx, home.dir(), "warm-toolchain/std_probe/src/lib.rs", WARM_STD_LIB, &request)?;
    write_warm_file(cx, home.dir(), "warm-toolchain/bstd_probe/Cargo.toml", WARM_BSTD_TOML, &request)?;
    write_warm_file(cx, home.dir(), "warm-toolchain/bstd_probe/src/lib.rs", WARM_BSTD_LIB, &request)?;
    write_warm_file(cx, home.dir(), "warm-toolchain/pm_probe/Cargo.toml", WARM_PM_TOML, &request)?;
    write_warm_file(cx, home.dir(), "warm-toolchain/pm_probe/src/lib.rs", WARM_PM_LIB, &request)?;
    let ws_dir = home.dir().subdir(&Path::new(rel_ws)?);
    let abs_at = match home_root {
        Some(root) => root.format_subpath(rel_ws, &request),
        None => bstd::mem::format_in!(&request, "{}/{rel_ws}", blaze_paths::ROOT),
    };
    let located = crate::run_package::Located { root: ws_dir, at: work::held_str(abs_at.as_str(), &request), member: "", manifest: None, source_tree: None };
    edge_at(cx, fs, env, net, host, out, err, phases, heap, &flags, None, Some(located), &request, |edge, phases| {
        let Edge { root, opts, mut shown, err, frame, lazy_sdk, unsafe_policy, .. } = edge;
        configure_warm_toolchain_shown(&mut shown);
        let mut check_opts = opts();
        check_opts.fresh = fresh;
        let checked = check_live(cx, fs, host, rng, Some(args), net, root, check_opts, unsafe_policy, &mut shown, phases, out, err, None, Some(&lazy_sdk), None, None, crate::store::StoreTeardown::Drop)?;
        crate::check_cancelled()?;
        let tc_hex = blaze_toolchain::PINNED.hex();
        let line = format_warm_toolchain_line(
            &tc_hex.as_str()[..16],
            target.as_str(),
            checked.status,
            checked.entered,
            checked.tasks,
            checked.puts,
            frame,
        );
        if checked.status == Status::OK {
            out.line(cx, format_args!("{}", line.as_str()))?;
        } else {
            err.line(cx, format_args!("{}", line.as_str()))?;
        }
        if flags.stats {
            err.line(cx, format_args!("{}", stats_line(&checked, phases.in_main(), frame)))?;
        }
        Ok(checked.status)
    })
}

/// The command's edge, read once: the checkout, the tools, the places; then the check, or with
/// `why` its explanation from the stored answer.
#[expect(clippy::too_many_arguments, reason = "the command's edge: each argument one specific capability")]
fn serve(
    cx: &Cx,
    args: &bstd::args::Args,
    fs: &bstd::fs::Fs,
    env: Option<&bstd::env::Env>,
    net: Option<&bstd::net::Net>,
    host: &bstd::host::Host,
    clock: &bstd::clock::Clock,
    rng: &mut bstd::rng::Rng,
    out: &Out,
    err: &Out,
    phases: &mut Phases,
    heap: &'static blaze_own::Heap,
    why: Option<WhyMode<'_>>,
    toolchain: blaze_toolchain::ToolchainId,
) -> Result<Status, CliError> {
    let request = request_frame()?;
    let mut raw_packages: blaze_own::Vec<&str, &Frame> = blaze_own::Vec::new_in(&request);
    let mut flags = crate::parse_flags_in(args, &request, |pkg| raw_packages.push(pkg))?;
    let check_packages: &[&str] = raw_packages.into_bump_slice();
    if flags.multi_target_count() > 1 {
        let mut session = crate::multi_target::Session::new(flags.multi_target_count(), heap, clock);
        let result: Result<Status, CliError> = (|| {
            for index in 0..flags.targets().len() {
                if index > 0 {
                    phases.reset();
                }
                flags.active_target = Some(flags.targets()[index]);
                let _target = session.enter_target(index);
                let frame = request_frame()?;
                let status = serve_target(cx, args, fs, env, net, host, clock, rng, out, err, phases, heap, why, toolchain, &flags, check_packages, &frame, Some(&mut session.store))?;
                if status != Status::OK {
                    return Ok(status);
                }
            }
            Ok(Status::OK)
        })();
        let finished = session.finish(cx, phases, err);
        let status = match result {
            Ok(status) => {
                finished?;
                status
            }
            Err(error) => {
                if let Err(finish_error) = finished {
                    bstd::error::ignored(finish_error, Ignore::AfterFailure);
                }
                return Err(error);
            }
        };
        if flags.stats {
            phases.write_multi_target_stats(cx, err)?;
        }
        return Ok(status);
    }
    let status = serve_target(cx, args, fs, env, net, host, clock, rng, out, err, phases, heap, why, toolchain, &flags, check_packages, &request, None)?;
    if !cfg!(test) && !cx.is_simulated() && why.is_none() && flags.fix.is_none() {
        // The one-shot native command exits immediately. Leave its frame to the kernel.
        core::mem::forget(request);
    }
    Ok(status)
}

#[expect(clippy::too_many_arguments, reason = "one target's check with the same capabilities as the command edge")]
fn serve_target(
    cx: &Cx,
    args: &bstd::args::Args,
    fs: &bstd::fs::Fs,
    env: Option<&bstd::env::Env>,
    net: Option<&bstd::net::Net>,
    host: &bstd::host::Host,
    clock: &bstd::clock::Clock,
    rng: &mut bstd::rng::Rng,
    out: &Out,
    err: &Out,
    phases: &mut Phases,
    heap: &'static blaze_own::Heap,
    why: Option<WhyMode<'_>>,
    toolchain: blaze_toolchain::ToolchainId,
    flags: &crate::Flags<'_>,
    check_packages: &[&str],
    request: &Frame,
    shared_store: Option<&mut Option<crate::store::Opened>>,
) -> Result<Status, CliError> {
    let multi = shared_store.is_some();
    let teardown = if multi { crate::store::StoreTeardown::Drop } else { crate::store::StoreTeardown::ForgetForExit };
    edge(cx, fs, env, net, host, out, err, phases, heap, flags, why, request, |edge, phases| {
        let Edge { root, opts, mut shown, err, caps, view, shown_root, frame, lazy_sdk, member, unsafe_policy, .. } = edge;
        let Some(why_mode) = why else {
            let check_scope = if !check_packages.is_empty() {
                let raw_select = crate::run_package::Select {
                    package: check_packages.last().copied(),
                    bin: None,
                    test_packages: check_packages,
                    member,
                };
                let (select, expanded_total) = expand_select(cx, root, raw_select, frame, heap.alloc())?;
                match expanded_total {
                    Some(total_members) => {
                        if select.test_packages.len() == total_members {
                            CheckScope::Whole
                        } else {
                            CheckScope::Test { packages: select.test_packages, bin: None, bin_roots: &[] }
                        }
                    }
                    None => {
                        let selection = crate::run_package::test_selection(cx, root, select, frame)?;
                        let packages: &[_] = selection.packages.into_bump_slice();
                        if packages.len() == selection.total_members {
                            CheckScope::Whole
                        } else {
                            CheckScope::Test { packages, bin: None, bin_roots: &[] }
                        }
                    }
                }
            } else {
                CheckScope::Whole
            };
            let scoped_opts = || {
                let mut o = opts();
                o.scope = check_scope;
                o.toolchain = toolchain;
                o
            };
            let checked = match flags.fix {
                None => {
                    let mut line = crate::run_line::LineOpts::from_env(
                        env,
                        err,
                        flags.color,
                        blaze_screen::Command::Check,
                        view,
                        flags.status_every.is_some(),
                    )?;
                    if flags.quiet {
                        line.live = false;
                    }
                    let ran = crate::run_line::watched(cx, err, clock, line, |watch, bg| {
                        watch.see(blaze_screen::Step::Began(blaze_screen::Stage::Checking));
                        let live = line.live.then_some(bg);
                        let res = check_live(cx, fs, host, rng, Some(args), net, root, scoped_opts(), unsafe_policy, &mut shown, phases, out, err, live, Some(&lazy_sdk), None, shared_store, teardown);
                        watch.see(blaze_screen::Step::Says);
                        res
                    }).map_err(CliError::RunLine)??;
                    Some(ran)
                }
                // `blaze check --fix <selector>..` (fix.rs): a quiet check, its findings' fixes
                // written as one transaction, then a second check printing what is left; the
                // listed findings are in the request's frame, which outlives both.
                Some((start, end)) => {
                    let cap = (end - start).max(1);
                    let mut selectors: blaze_own::Vec<&str, &Frame> = blaze_own::Vec::with_capacity_in(cap, frame);
                    selectors.extend((start..end).filter_map(|at| args.get(at)));
                    if selectors.is_empty() {
                        selectors.push("all");
                    }
                    let mut shared_store = shared_store;
                    let mut ask = |mut shown| check_live(cx, fs, host, rng, Some(args), net, root, scoped_opts(), unsafe_policy, &mut shown, phases, out, err, None, Some(&lazy_sdk), None, shared_store.as_deref_mut(), crate::store::StoreTeardown::Drop).map(|checked| (checked, shown));
                    match crate::fix_then_check::<crate::fix::Atomic, Checked>(cx, root, &selectors, (caps, view, shown_root), frame, out, &mut ask)? {
                        crate::Fixed::Refused => None,
                        crate::Fixed::Checked(checked, _) => Some(checked),
                    }
                }
            };
            let Some(checked) = checked else { return Ok(Status::FAILED) };
            if flags.stats {
                err.line(cx, format_args!("{}", stats_line(&checked, phases.in_main(), frame)))?;
            }
            let status = checked.status;
            if !multi && !cfg!(test) && !cx.is_simulated() && flags.fix.is_none() {
                core::mem::forget(checked);
            }
            return Ok(status);
        };
        let target = match why_mode {
            WhyMode::Target(target) => Some(target),
            WhyMode::Summary => flags.dir,
        };
        match target {
            None => Ok(crate::engine_why::query_causal(
                cx,
                root,
                crate::engine_why::WhyQuery::Summary { limit: blaze_causal::DEFAULT_SUMMARY_TOP },
                out,
            )?
            .unwrap_or(Status::FAILED)),
            Some(target) => {
                if let Some(status) = crate::engine_why::query_causal(
                    cx,
                    root,
                    crate::engine_why::WhyQuery::Target(target),
                    out,
                )? {
                    return Ok(status);
                }
                crate::engine_why::explain(cx, fs, host, rng, root, &opts(), target, phases, out, err)
            }
        }
    })
}

/// The request's frame, never the command's fixed 64 MiB one (tempo panicked at 95.7 s,
/// g114729, with that one full): see [`REQUEST_FRAME`].
fn request_frame() -> Result<Frame, CliError> {
    Frame::with_reserve(REQUEST_FRAME, bstd::mem::Tag::Plane).map_err(|_| CliError::Text { what: "the request's frame could not be reserved (engine_check.rs `REQUEST_FRAME`)" })
}

/// Deferred macOS SDK resolution: skips `SDKSettings.json` / `SystemVersion.plist` / `sdk-answers`
/// I/O during `open_checkout` and `Standing` construction so certificate hits, `Driver::Ready`
/// body edits, pure-Rust `Driver::Phases` checks, cached `blaze test`, and `blaze why` pay 0 ms
/// for SDK probing; resolves at most once via `OnceCell` on demand when a workspace has build
/// scripts or when native linking / C compilation actually needs the SDK, reusing the open
/// `~/.blaze` home directory to avoid spawning a second `Fs::home` driver pool.
pub(crate) struct LazySdk<'f> {
    fs: &'f bstd::fs::Fs,
    sdkroot: Option<&'f str>,
    xcrun_env: crate::sdk::XcrunEnv<'f>,
    linux_sysroot_env: crate::sdk::LinuxSysrootEnv<'f>,
    target: crate::graph::TargetTriple,
    darwin_sysroot_env: Option<&'f str>,
    home: Option<&'f str>,
    shelf_mode: blaze_proc_macro::clang_shelf::ShelfMode,
    tls: blaze_proc_macro::clang_shelf::TlsCertPlaces<'f>,
    async_sdk: crate::sdk::AsyncSdk,
    frame: &'f Frame,
    heap: &'static blaze_own::Heap,
    resolved: core::cell::OnceCell<Result<blaze_apple_sdk::Sdk<'f>, blaze_apple_sdk::SdkRefused<'f>>>,
    linux_sysroot: core::cell::OnceCell<Result<Option<crate::sdk::LinuxHostSysroot<'f>>, crate::sdk::LinuxSysrootError<'f>>>,
    linux_sysroot_id: core::cell::OnceCell<Result<Option<crate::sdk::ResolvedLinuxHost<'f>>, &'f str>>,
}

/// Whether this command should eagerly hash the Linux host sysroot identity for `Script` keys:
/// ONLY on Linux hosts AND ONLY when at least one scoped build script is placed on
/// [`crate::scripts::RanAs::Native`]. Pure-Rust workspaces and proc-macro-only commands never pay
/// recursive `/usr/include` + GCC runtime hashing.
pub(crate) fn should_resolve_linux_sysroot(host: &str, has_native_script: bool) -> bool {
    has_native_script
        && blaze_proc_macro::native_setting::host_sysroot(host)
            == Ok(blaze_build_script::toolchain::Sysroot::LinuxHost)
}

#[cfg(test)]
mod linux_sysroot_defer_tests {
    use super::should_resolve_linux_sysroot;

    #[test]
    fn linux_sysroot_hashing_is_deferred_unless_a_native_script_is_selected() {
        assert!(!should_resolve_linux_sysroot("aarch64-unknown-linux-gnu", false));
        assert!(!should_resolve_linux_sysroot("x86_64-unknown-linux-gnu", false));
        assert!(should_resolve_linux_sysroot("aarch64-unknown-linux-gnu", true));
        // `pins/clang.json` pins `linux-host` for x86_64-unknown-linux-gnu.
        assert!(should_resolve_linux_sysroot("x86_64-unknown-linux-gnu", true));
        assert!(!should_resolve_linux_sysroot("aarch64-apple-darwin", true));
    }
}

impl<'f> LazySdk<'f> {
    fn resolve_raw(
        &self,
        cx: &Cx,
        blaze_home: Option<&Dir<ReadWrite>>,
        wall_ns: u64,
    ) -> (Result<blaze_apple_sdk::Sdk<'f>, blaze_apple_sdk::SdkRefused<'f>>, Option<&'static str>) {
        let mut phase_label: Option<&'static str> = None;
        let &sdk = self.resolved.get_or_init(|| {
            let wait_native = || {
                let (sdk, how) = self.async_sdk.wait(
                    cx,
                    self.fs,
                    blaze_home,
                    self.sdkroot,
                    &self.xcrun_env,
                    crate::sdk::SHIPPED,
                    wall_ns,
                    self.frame,
                );
                (sdk, Some(how.phase()))
            };
            let (sdk, label) = if self.target == crate::graph::TargetTriple::Aarch64AppleDarwin {
                crate::sdk::resolve_darwin_sdk_for_target(
                    self.darwin_sysroot_env,
                    self.home,
                    self.shelf_mode,
                    self.tls,
                    self.heap,
                    wall_ns,
                    self.frame,
                    wait_native,
                )
            } else {
                wait_native()
            };
            phase_label = label;
            sdk
        });
        (sdk, phase_label)
    }

    fn resolve_in_home(
        &self,
        cx: &Cx,
        blaze_home: Option<&Dir<ReadWrite>>,
        phases: &mut Phases,
    ) -> Result<blaze_apple_sdk::Sdk<'f>, blaze_apple_sdk::SdkRefused<'f>> {
        let (sdk, phase_label) = self.resolve_raw(cx, blaze_home, phases.clock().wall().as_ns());
        if let Some(label) = phase_label {
            phases.mark_cx(cx, label, self.frame);
        }
        sdk
    }

    /// Resolves the macOS SDK on demand without requiring `&mut Phases` (called lazily from
    /// [`Standing::resolve_sdk`] when native linking or deferred C tasks need it).
    fn resolve_on_demand(
        &self,
        cx: &Cx,
        blaze_home: Option<&Dir<ReadWrite>>,
        wall_ns: u64,
    ) -> Result<blaze_apple_sdk::Sdk<'f>, blaze_apple_sdk::SdkRefused<'f>> {
        self.resolve_raw(cx, blaze_home, wall_ns).0
    }

    /// Resolves the Linux host sysroot root directory lazily on first demand (at most once per
    /// command via `OnceCell`, 0 ms cost on macOS and pure-Rust checks/runs).
    fn resolve_linux_sysroot(&self) -> Result<Option<crate::sdk::LinuxHostSysroot<'f>>, crate::sdk::LinuxSysrootError<'f>> {
        *self.linux_sysroot.get_or_init(|| {
            crate::sdk::resolve_linux_host_sysroot(&self.linux_sysroot_env, self.frame)
        })
    }

    /// Resolves the Linux host sysroot and its 32-byte content identity once per command for
    /// `Script` task keys and native build-script execution (Rule 21, Rule 75).
    fn resolve_linux_sysroot_with_id(&self, alloc: blaze_own::Alloc<'_>) -> Result<Option<crate::sdk::ResolvedLinuxHost<'f>>, &'f str> {
        *self.linux_sysroot_id.get_or_init(|| {
            crate::sdk::linux_host_with_id(self.resolve_linux_sysroot(), alloc, self.frame)
        })
    }

    fn sdk_digest(&self, cx: &Cx, blaze_home: Option<&Dir<ReadWrite>>, wall_ns: u64) -> Result<[u8; 32], CliError> {
        match self.resolve_on_demand(cx, blaze_home, wall_ns) {
            Ok(sdk) => {
                let mut hex = [0u8; blaze_apple_sdk::SdkId::KEY_LEN * 2];
                for (i, byte) in sdk.identity().key().iter().enumerate() {
                    let hi = byte >> 4;
                    let lo = byte & 15;
                    if let Some(slot) = hex.get_mut(2 * i) {
                        *slot = if hi < 10 { b'0' + hi } else { b'a' + (hi - 10) };
                    }
                    if let Some(slot) = hex.get_mut(2 * i + 1) {
                        *slot = if lo < 10 { b'0' + lo } else { b'a' + (lo - 10) };
                    }
                }
                Ok(blaze_build_script::facts::sdk_id_digest(core::str::from_utf8(&hex).unwrap_or("")))
            }
            Err(blaze_apple_sdk::SdkRefused::Neither { xcrun: blaze_apple_sdk::XcrunFailed::NotMacos }) => {
                Ok(blaze_build_script::facts::sdk_id_digest(""))
            }
            Err(refused) => {
                let mut msg = blaze_own::String::new_in(self.heap.shared());
                let _ = write!(
                    msg,
                    "cannot resolve active SDK identity while following a saved c-probe read: {refused}"
                );
                Err(CliError::Sdk(msg))
            }
        }
    }
}

/// The command's edge, read once (rule 75): what `check`, `why`, `run` and `test` each take of
/// it. Handed to a continuation, since the options borrow the edge's own values (the signals
/// guard, the origin, the printer's root).
pub(crate) struct Edge<'f> {
    pub(crate) root: &'f Dir<ReadWrite>,
    /// One request's options; `--fix` asks two requests of the one edge.
    pub(crate) opts: &'f dyn Fn() -> Opts<'f>,
    pub(crate) shown: print::Shown<'f>,
    pub(crate) err: &'f Out,
    pub(crate) caps: blaze_report::frame::Caps,
    pub(crate) view: blaze_report::frame::plain::View,
    pub(crate) shown_root: &'f str,
    pub(crate) frame: &'f Frame,
    pub(crate) place: Place<'f>,
    pub(crate) lazy_sdk: LazySdk<'f>,
    pub(crate) tools: blaze_engine::Tools,
    pub(crate) workers: NonZeroU32,
    pub(crate) producers: &'f blaze_ids::producer::Producers,
    /// The member's folder the command was given, relative to the root (run_package.rs
    /// `Located::member`).
    pub(crate) member: &'f str,
    /// True when this checkout came from a remote specifier (`github:owner/repo[@rev]`,
    /// `https://github.com/owner/repo[@rev]`, or `crate:<name>[@version]`). Isolation is enforced
    /// by the fail-closed OS/capability sandbox (`blaze-cap` / Seatbelt / Landlock / seccomp) +
    /// SFI, so `unsafe_policy` defaults to [`crate::names::UnsafePolicy::Allow`] globally.
    pub(crate) is_remote: bool,
    /// Policy governing `unsafe`, FFI/ABI escapes, and `asm!` across Stages 1, 2, and 3.
    pub(crate) unsafe_policy: crate::names::UnsafePolicy,
}

/// Folds [`crate::names::UnsafePolicy`] and any active `--manifest-path` into tool identities
/// (Rule 21) so certificates (`certifies_under(&tools)`) and standing answers never collide across
/// `--allow-unsafe` or dual-workspace `--manifest-path` (e.g. `.` vs `apps/Cargo.toml`), while
/// leaving default runs unchanged.
fn tools_with_request_policy(
    mut tools: blaze_engine::Tools,
    policy: crate::names::UnsafePolicy,
    manifest_path: Option<&str>,
    target: crate::graph::TargetTriple,
) -> blaze_engine::Tools {
    let fold = |slot: &mut blaze_drive::Tool, tag: u8, entries: &[&str]| {
        let mut h = blaze_ids::Hasher::new("blaze-cli unsafe policy tool tag 1");
        h.update(&slot.0.0).update(&[tag]);
        for entry in entries {
            h.update(&u32::try_from(entry.len()).unwrap_or(u32::MAX).to_le_bytes());
            h.update(entry.as_bytes());
        }
        *slot = blaze_drive::Tool(h.finish());
    };
    if policy.forbids_non_blessed() {
        for kind in [Kind::CrateScope, Kind::BodyCheck, Kind::Lint] {
            if let Some(slot) = tools.0.get_mut(kind.index()) {
                fold(slot, policy.tag(), &[]);
            }
        }
    }
    if let Some(mp) = manifest_path {
        let entries = [mp];
        for kind in [Kind::Units, Kind::UnitGraph] {
            if let Some(slot) = tools.0.get_mut(kind.index()) {
                fold(slot, 0x40, &entries);
            }
        }
    }
    if !target.is_host() {
        let entries = [target.as_str()];
        for kind in [Kind::Units, Kind::UnitGraph, Kind::CrateScope, Kind::BodyCheck, Kind::Lint, Kind::Script] {
            if let Some(slot) = tools.0.get_mut(kind.index()) {
                fold(slot, 0x41, &entries);
            }
        }
    }
    tools
}

/// The edge of the command (`flags` parsed by its caller, `frame` the request's), then `then`.
#[expect(clippy::too_many_arguments, reason = "the command's edge: each argument one handle of it")]
fn edge<R>(
    cx: &Cx,
    fs: &bstd::fs::Fs,
    env: Option<&bstd::env::Env>,
    net: Option<&bstd::net::Net>,
    host: &bstd::host::Host,
    out: &Out,
    err: &Out,
    phases: &mut Phases,
    heap: &'static blaze_own::Heap,
    flags: &crate::Flags<'_>,
    why: Option<WhyMode<'_>>,
    frame: &Frame,
    then: impl for<'f> FnOnce(Edge<'f>, &mut Phases) -> Result<R, CliError>,
) -> Result<R, CliError> {
    edge_at(cx, fs, env, net, host, out, err, phases, heap, flags, why, None, frame, then)
}

#[expect(clippy::too_many_arguments, reason = "the command's edge: each argument one handle of it")]
fn edge_at<'l, R>(
    cx: &Cx,
    fs: &bstd::fs::Fs,
    env: Option<&bstd::env::Env>,
    net: Option<&bstd::net::Net>,
    host: &bstd::host::Host,
    out: &Out,
    err: &Out,
    phases: &mut Phases,
    heap: &'static blaze_own::Heap,
    flags: &crate::Flags<'_>,
    why: Option<WhyMode<'_>>,
    located_override: Option<crate::run_package::Located<'l>>,
    frame: &'l Frame,
    then: impl for<'f> FnOnce(Edge<'f>, &mut Phases) -> Result<R, CliError>,
) -> Result<R, CliError> {
    let var = |name: &str| -> Result<Option<&str>, CliError> { crate::env_var(env, name) };
    // The named origin, opened as `check-old` opens it (main.rs): a miss is read from it.
    // Declared before `shown`: the request's options and what it prints share one lifetime
    // (`checking` takes `&mut Shown<'f>`), so the origin must outlive the printer's state.
    let origin = crate::store::NamedOrigin::of(cx, fs, net, flags.origin, flags.origin_key, heap)?;
    // Overlap opted-in Remote CAS Ribbon and seed prefetch with workspace discovery.
    crate::store::remote_cas_client::with_remote_cas_session(
        cx,
        fs,
        env,
        flags.remote_cache,
        flags.offline || cx.is_simulated(),
        frame,
        heap,
        |remote_cas| {
    // The open checkout's parts, each a phase (rule 17): its 22 ms on tempo (score-c1725wave42)
    // was one phase until 2026-11-20. Its floor is a few opens: one manifest read and the
    // pointer. `locate` reads one manifest where the start folder's has `[workspace]`, else the
    // layout whole (every member's manifest); the SDK is xcrun's, a process started, wherever
    // SDKROOT is unset.
    phases.mark_cx(cx, "open checkout: the origin named", frame);
    // Start non-blocking macOS SDK probe (`AsyncSdk`) as early as possible so a cold `xcrun`
    // miss overlaps with `locate`, `Units`, `Outlines`, and `fetch` (0 threads on warm hit /
    // `SDKROOT` / non-macOS / simulated).
    let sdkroot = var("SDKROOT")?;
    let user_home_dir = crate::user_home(env)?;
    let blaze_home_dir = crate::blaze_home(env)?;
    let home_root = crate::store::HomeRoot::resolve(blaze_home_dir, user_home_dir);
    let xcrun_env = crate::sdk::XcrunEnv {
        path: var("PATH")?,
        developer_dir: var("DEVELOPER_DIR")?,
        home: user_home_dir,
        toolchains: var("TOOLCHAINS")?,
    };
    let async_sdk = crate::sdk::AsyncSdk::start(
        cx,
        None,
        sdkroot,
        xcrun_env,
        crate::sdk::SHIPPED,
        phases.clock().wall().as_ns(),
        heap,
        frame,
    );
    // Remote GitHub repo (`github:owner/repo[@rev]` / `https://github.com/owner/repo[@rev]`),
    // single-file `.rs` script (`blaze run script.rs`, `blaze check script.rs`, `blaze test script.rs`),
    // or a directory/workspace checkout walking up to its workspace root (run_package.rs `locate`, R3).
    let (located, is_remote) = match located_override {
        Some(located) => (located, false),
        None => match flags.dir {
            Some(raw) if why.is_none() && blaze_fetch::remote_spec::is_any_remote_spec(raw) => {
                let located = crate::remote_checkout::prepare(
                    cx,
                    fs,
                    user_home_dir,
                    var("SSL_CERT_FILE")?,
                    var("SSL_CERT_DIR")?,
                    var(crate::remote_checkout::BLAZE_CRATES_INDEX_URL_VAR)?,
                    raw,
                    err,
                    heap,
                    frame,
                )?;
                (located, true)
            }
            Some(raw) if why.is_none() && crate::single_file::is_script_arg(raw) => {
                (crate::single_file::prepare(cx, fs, home_root, raw, frame)?, false)
            }
            _ => {
                // `why`'s first word is its target, never a checkout: it stands where blaze was started.
                let checkout = crate::checkout::checkout(if why.is_some() { None } else { flags.dir }, frame)?;
                (crate::run_package::locate(cx, fs, &checkout, frame)?, false)
            }
        },
    };
    let _located_manifest_guard = located
        .manifest
        .map(|mp| crate::units::ActiveManifestGuard::enter(Some(mp), heap.shared()));
    if !flags.grants_specs.is_empty() {
        let spec_erased = blaze_own::Erased::new(frame);
        for spec_raw in flags.grants_specs.iter() {
            let _spec = crate::grant_spec::load_grants_spec(spec_raw, spec_erased.handle())
                .map_err(CliError::GrantSpec)?;
        }
    }
    // Allow `unsafe` globally by default (including remote `github:` and `crate:` runs): the
    // isolation boundary is the fail-closed OS/capability sandbox (`blaze-cap` / Seatbelt /
    // Landlock / seccomp) + SFI, not forbidding `unsafe` in source code. `--allow-unsafe` remains
    // accepted cleanly for compatibility.
    let _ = flags.allow_unsafe;
    let unsafe_policy = crate::names::UnsafePolicy::Allow;
    phases.mark_cx(cx, "open checkout: the workspace's root (run_package.rs `locate`: one manifest at a `[workspace]` root, else the layout whole)", frame);
    let (checkout_at, member): (&str, &str) = (located.at, located.member);
    let root = located.root;
    let active_source_tree = located.source_tree.unwrap_or_else(|| {
        std::sync::Arc::new(crate::source_tree::SourceTree::open_local(&root, heap))
    });
    let _source_tree_guard = crate::source_tree::ActiveSourceTreeGuard::enter(Some(active_source_tree));
    let worker_lease = crate::acquire_swarm_workers(cx, fs, flags, host, env, home_root)?;
    let workers = worker_lease.workers;
    let target = flags.target_triple()?;
    let target_given = flags.target.is_some();
    let darwin_sysroot_env = var("BLAZE_SYSROOT_AARCH64_APPLE_DARWIN")?;
    let target_sysroot_var = blaze_build_script::toolchain::pinned_sysroot_env_var(target.as_str(), heap.alloc());
    let target_sysroot_env = var(target_sysroot_var.as_str())?;
    // Keep an explicitly set empty flag variable distinct too. The graph only hashes the cfgs
    // the flags changed, while their presence alone disables declarative build scripts.
    let target_rustflags_var = blaze_manifest::rustflags::target_variable(target.as_str(), heap.alloc());
    let rustflags = blaze_manifest::rustflags::RustflagsEnv {
        encoded: var("CARGO_ENCODED_RUSTFLAGS")?,
        plain: var("RUSTFLAGS")?,
        build: var("CARGO_BUILD_RUSTFLAGS")?,
        target: var(target_rustflags_var.as_str())?,
    };
    let producers = crate::producers::table_with_reflect_patches(host.build_id()?.as_bytes(), flags.reflect_patches());
    let tools = tools_with_request_policy(
        crate::engine_store::tools(&crate::home::tools(&producers, crate::lints::Lints::NONE.rules)),
        unsafe_policy,
        crate::units::active_manifest_path(frame),
        target,
    );
    let tools = crate::engine_scripts::tools_with_script_patch_policy(tools, flags.reflect_patches(), rustflags);
    phases.mark_cx(cx, "open checkout: the host's facts and the tools' producers", frame);
    // The fetch environment's facts, read at the edge as `check` reads them (main.rs).
    let cargo_home = match (var("CARGO_HOME")?, var("HOME")?) {
        (Some(cargo), _) => Some(bstd::mem::format_in!(frame, "{cargo}")),
        (None, Some(home)) => Some(bstd::mem::format_in!(frame, "{}/.cargo", home.trim_end_matches('/'))),
        (None, None) => None,
    };
    // The running blaze's own folder, as the host names its file (bstd `Host::exe`).
    let exe_dir = match host.exe() {
        Err(missing) => Err(crate::fetch::ExeDirWhy::Unknown(missing)),
        Ok(exe) => match exe.rsplit_once('/') {
            Some(("", _)) => Ok(bstd::mem::format_in!(frame, "/")),
            Some((dir, _)) => Ok(bstd::mem::format_in!(frame, "{dir}")),
            None => Err(crate::fetch::ExeDirWhy::NotUtf8),
        },
    };
    // Defer macOS SDK joining (`AsyncSdk::wait`) until a `Driver::Phases` script plan or a
    // native `run`/`test`/`export` actually needs the SDK.
    let linux_sysroot_env = crate::sdk::LinuxSysrootEnv {
        path: var("PATH")?,
        nix_cflags_compile: var("NIX_CFLAGS_COMPILE")?,
        nix_ldflags: var("NIX_LDFLAGS")?,
    };
    let cert_file = var("SSL_CERT_FILE")?;
    let cert_dir = var("SSL_CERT_DIR")?;
    let shelf_mode = if flags.offline || cx.is_simulated() {
        blaze_proc_macro::clang_shelf::ShelfMode::Offline
    } else {
        blaze_proc_macro::clang_shelf::ShelfMode::Online
    };
    let lazy_sdk = LazySdk {
        fs,
        sdkroot,
        xcrun_env,
        linux_sysroot_env,
        target,
        darwin_sysroot_env,
        home: user_home_dir,
        shelf_mode,
        tls: blaze_proc_macro::clang_shelf::TlsCertPlaces { cert_file, cert_dir },
        async_sdk,
        frame,
        heap,
        resolved: core::cell::OnceCell::new(),
        linux_sysroot: core::cell::OnceCell::new(),
        linux_sysroot_id: core::cell::OnceCell::new(),
    };
    let sdk = Err(blaze_apple_sdk::SdkRefused::Neither { xcrun: blaze_apple_sdk::XcrunFailed::NotMacos });
    // The checkout's absolute root: the one resolution of the start folder a command makes
    // (one realpath), never `PWD` (rule 75: `env -i` leaves it unset, a shell can leave it
    // stale). Every served read takes it from `place`.
    let served = crate::engine_script_reads::Served::at_edge(cx.is_simulated(), checkout_at, frame).map_err(EngineCheckError::ServedRoot)?;
    phases.mark_cx(cx, "open checkout: the checkout's root resolved (one realpath)", frame);
    let max_store_bytes = crate::gc::budget_from_env(env)?;
    let place = Place {
        checkout: served.root_text().unwrap_or(checkout_at),
        served,
        cert_file,
        cert_dir,
        rustflags,
        home: user_home_dir,
        blaze_home: blaze_home_dir,
        max_store_bytes,
        cargo_home: cargo_home.as_ref().map(|cargo| cargo.as_str()),
        start: served.root_text(),
        sdk,
        linux_sysroot: Ok(None),
        exe_dir: exe_dir.as_ref().map(|dir| dir.as_str()).map_err(|why| *why),
        lan_peer: crate::fetch::LanPeerConfig::from_env(var("BLAZE_NO_LAN_PEER")?),
        shelf_mode,
        target,
        target_given,
        target_sysroot_env,
        darwin_sysroot_env,
    };
    let terminal = out.is_terminal();
    let caps = crate::print::report_caps(env, out, flags.color)?;
    let view = blaze_report::frame::plain::view(flags.view, terminal);
    // The checkout's root as its edge resolved it (`Served::at_edge`), never `PWD` (rule 75):
    // a finding's link is this root joined with its checkout-relative path. A simulated world
    // has no root on disk: the folder as given.
    let shown_root = match place.served.root_text() {
        Some(root) => bstd::mem::format_in!(frame, "{root}"),
        None => bstd::mem::format_in!(frame, "{}", flags.dir.unwrap_or(".")),
    };
    let mut shown = print::Shown::new(caps, view, shown_root.as_str(), frame);
    shown.command = flags.rerun_command_in(frame);
    shown.each = flags.each;
    shown.verbose = flags.verbose;
    // `check` owns stdout for the request, so a standing answer may transfer its persisted
    // rendered bytes in one write.  The first quiet pass of `--fix` remains ineligible through
    // `Shown::ready_to_replay` and therefore never publishes a view it did not print.
    shown.output_only = true;
    phases.mark_cx(cx, "open checkout: the environment and the printer", frame);
    // Read stop/status requests from the ONE unified `CommandInterrupt` installed at `main.rs`
    // entry (Rule 30: no per-command `Asked::hold()` conflicting with `test`/`run`/`build`).
    // `why` answers from the stored answer at once and leaves signal requests unwatched.
    let requests = match why {
        None => bstd::procs::CancelToken::active().requests(),
        Some(_) => None,
    };
    let status = crate::engine_status::Asking {
        requests,
        every: flags.status_every.map(|seconds| core::time::Duration::from_secs(u64::from(seconds.get()))),
        plant: crate::engine_status::Plant::None,
    };
    #[cfg(test)]
    let edge_toolchain = TEST_TOOLCHAIN.with(|cell| cell.get()).unwrap_or(blaze_toolchain::PINNED);
    #[cfg(not(test))]
    let edge_toolchain = blaze_toolchain::PINNED;
    // One request's options; `--fix` asks two requests of the one edge.
    let opts = || Opts {
        status,
        tools,
        producers,
        workers,
        toolchain: edge_toolchain,
        heap,
        place,
        fresh: false,
        heads_from: crate::engine_seeds::HeadsFrom::Frozen,
        head_units: crate::engine_heads::HeadUnits::Each,
        head_jobs: crate::engine_heads::HeadJobs::RULE,
        head_sources: crate::engine_heads_once::Sources::Job,
        frame,
        scope_reads: crate::engine_scope_reads::ScopeReadsAs::DEFAULT,
        unreadable: None,
        body_locals: blaze_ladder::front2::tables::seeds::BodyLocals::Lowered,
        origin: origin.as_ref(),
        remote_cas,
        names_oracle: flags.names_oracle,
        reflect_patches: flags.reflect_patches(),
        driver: flags.driver,
        ready_plant: crate::engine_ready_edit::CommitPlant::None,
        scope: CheckScope::Whole,
        skip_lints: false,
    };
    let edge = Edge {
        root: &root, opts: &opts, shown, err, caps, view, shown_root: shown_root.as_str(), frame, place, lazy_sdk, tools, workers, producers: &producers, member, is_remote, unsafe_policy,
    };
    then(edge, phases)
        },
    )
}

/// The one `edge` for `check_command`, `engine_start`, `build`, and `ci_command`!
#[cfg(test)]
std::thread_local! {
    static TEST_TOOLCHAIN: core::cell::Cell<Option<blaze_toolchain::ToolchainId>> = const { core::cell::Cell::new(None) };
}

/// Runs `f` with `edge(...)` resolving `toolchain` to `id` (fixture shelf) instead of
/// `blaze_toolchain::PINNED`, for hermetic in-process CLI command tests.
#[cfg(test)]
pub(crate) fn with_test_toolchain<R>(id: blaze_toolchain::ToolchainId, f: impl FnOnce() -> R) -> R {
    struct Reset(Option<blaze_toolchain::ToolchainId>);
    impl Drop for Reset {
        fn drop(&mut self) {
            TEST_TOOLCHAIN.with(|cell| cell.set(self.0));
        }
    }
    let prev = TEST_TOOLCHAIN.with(|cell| cell.replace(Some(id)));
    let _reset = Reset(prev);
    f()
}

/// Whether a downstream start command (`run` / `test` / `build` / `ci`) must skip opening
/// `CrateScope` records and return the check's failure status directly.
///
/// - Any task-level check failure (`failures > 0`, including `error[unsafe-blocked]` or a failed
///   `MacroModule` / `Script` / `CrateScope` task) leaves required `CrateScope` rows absent from
///   the answer: ALL start commands (`test`, `run`, `build`, `ci`) stop cleanly with exit code 1
///   instead of cascading into `RunNamesError::NotAnswered`.
/// - Body/lint errors with zero task failures (`errors > 0 && failures == 0`) stop `build`
///   (`stop_on_errors = true`), while `run` and `test` continue to D151's call gate
///   (`stop_on_errors = false`) so uncalled broken bodies do not block clean runs/tests.
pub(crate) const fn check_blocks_start(errors: u32, failures: u32, status: Status, stop_on_errors: bool) -> Option<Status> {
    if failures > 0 || (stop_on_errors && errors > 0) {
        Some(if status.0 == Status::OK.0 { Status::FAILED } else { status })
    } else {
        None
    }
}

/// What a start reads after its check (section R, "THE CONTRACT OF E3"): the answer the check
/// just stored, read back in place from the store, and the edge's handles the start needs. The
/// gate is the call: nothing here refuses a body; the parent refuses a body that is not
/// `Clean` when it is called (run_parent.rs `ParentError::NotChecked`).
pub(crate) struct Standing<'r, 'm> {
    pub(crate) reflect_patches: blaze_proc_macro::hook::ComptimePatch,
    /// The answer's root: the certificate of the start list and of the run tables.
    pub(crate) root: blaze_ids::ContentId,
    /// The checkout's answer root name in the CAS store (used by `build --jit` to pin
    /// `jit.<16-hex(cert)>.{answer,reach*}` roots so GC never sweeps the pinned answer); `None`
    /// when opened directly from a pinned cert via `open_pinned_standing`.
    pub(crate) answer_root: Option<&'r str>,
    /// The command's store, read in place (`'m` its mapping's borrow); its puts are committed
    /// once, after the start ([`check_for_start`]).
    pub(crate) store: &'r mut dyn crate::store::Store<'m>,
    /// The command's lent store, which the program's child reads (own_process.rs).
    pub(crate) lent: &'r crate::store::CommandLent,
    /// The stored rows (`Stored::answer`) and where each row's record is: E2's answer is made
    /// from them over [`Standing::store`] by [`Standing::answer`].
    rows: &'r blaze_engine::Answer<'r>,
    records: &'r dyn crate::engine_run_answer::Records,
    /// The unit graph's row and each crate's names row, as the run's names reader takes them.
    pub(crate) graph: blaze_drive::Input,
    pub(crate) names: &'r dyn Fn(Name) -> Option<blaze_drive::Input>,
    /// How many errors the check printed (the summary line is already out).
    pub(crate) errors: u32,
    /// How many task/check failures the check printed (e.g. `error[unsafe-blocked]`, failed
    /// `MacroModule` / `Script` / `CrateScope` tasks). When nonzero, downstream `run` / `test` /
    /// `build` / `ci` return cleanly without querying missing `CrateScope` rows.
    pub(crate) failures: u32,
    /// The check's exit status: what `run` and `test` say when nothing starts.
    pub(crate) status: Status,
    /// The edge's handles: where the command runs and with what.
    pub(crate) checkout: &'r Dir<ReadWrite>,
    pub(crate) place: Place<'r>,
    pub(crate) toolchain: blaze_toolchain::ToolchainId,
    pub(crate) tools: [blaze_drive::Tool; blaze_drive::key::KINDS],
    pub(crate) producers: &'r blaze_ids::producer::Producers,
    pub(crate) workers: NonZeroU32,
    pub(crate) err: &'r Out,
    pub(crate) heap: &'static blaze_own::Heap,
    pub(crate) frame: &'r Frame,
    /// What the program's native image needs beyond the records (engine_native.rs, R2).
    pub(crate) native: crate::engine_native::NativeAsk<'r>,
    /// The member's folder the command was given, relative to the root (run_package.rs
    /// `Select::member`): what `run` and `test` select when no `-p` is given.
    pub(crate) member: &'r str,
    /// Which workspace units the check covered (`Whole` or the selected target's closure).
    pub(crate) scope: CheckScope<'r>,
    /// Pre-resolved program for `blaze run` / `blaze export` (resolved once before checking).
    pub(crate) picked: Option<crate::run_package::Program<'r>>,
    /// Pre-resolved package list for `blaze test` (resolved once before checking).
    pub(crate) test_packages: Option<&'r [&'r str]>,
    /// Deferred macOS SDK resolver (covariant in `'r`, backed by `LazySdk`'s `OnceCell`) and
    /// already-opened `~/.blaze` directory so pure-Rust starts pay 0 ms for SDK probing.
    sdk_resolver: &'r dyn Fn(&Cx, Option<&Dir<ReadWrite>>, u64) -> Result<blaze_apple_sdk::Sdk<'r>, blaze_apple_sdk::SdkRefused<'r>>,
    /// Deferred Linux host sysroot resolver (backed by `LazySdk`'s `OnceCell`, using only the
    /// edge-injected `PATH`, `NIX_CFLAGS_COMPILE`, and `NIX_LDFLAGS`).
    linux_sysroot_resolver: crate::native_runner_c::LinuxSysrootResolver<'r>,
    home_dir: Option<&'r Dir<ReadWrite>>,
    /// Per-install 32-byte `0600` secret loaded once from `<BLAZE_HOME>/env-secret` (issue #1623).
    pub(crate) env_secret: crate::store::env_secret::EnvSecret,
    /// Check-time command probes (`SharedCommandProbes`) carried into start-time proc-macro
    /// runners (`RunProcs`) so `run`/`test`/`export` reuse the exact probe/pin snapshot that
    /// keyed and produced the `MacroModule` records.
    probes: &'r crate::scripts::SharedCommandProbes,
    /// Paged pre-built impl tables (`TableSet::paged`) over check's stored `CrateImpls` rows,
    /// handed directly into `LazyProgram` via `NamesRecords::impl_shelf`.
    pub(crate) impl_shelf: &'r dyn blaze_ladder::front2::buckets::ShelfSource,
    /// Runtime compilation target (`--target <TRIPLE>`), defaulting to [`TargetTriple::host`].
    pub(crate) target: crate::graph::TargetTriple,
    /// True when the checkout came from a remote GitHub repo (`remote_checkout.rs`).
    pub(crate) is_remote: bool,
    /// True when `check_for_start` skipped eager `Stage::Bodies` on non-target transitive
    /// workspace dependency crates (`CheckScope::Bin`), so `engine_start::body_ids` classifies
    /// those non-target workspace deps as `Place::CheckoutDep` (demand-driven via `SharedTyping`
    /// + CAS-cached `dep_typed_key`).
    pub(crate) lazy_dep_bodies: bool,
    pub(crate) defer_target_bodies: bool,
    pub(crate) eager_target_bodies_skipped: u32,
}

/// Borrowed lazy macOS SDK handle handed to start-time proc-macro runners (`RunProcs`) so
/// `run`/`test`/`export` resolve the exact same SDK identity snapshot as `check` on first
/// proc-macro demand (0 ms cost on pure-Rust starts) without borrowing `Standing::store`.
#[derive(Clone, Copy)]
pub(crate) struct RunSdk<'r> {
    place_sdk: Result<blaze_apple_sdk::Sdk<'r>, blaze_apple_sdk::SdkRefused<'r>>,
    resolver: &'r dyn Fn(&Cx, Option<&Dir<ReadWrite>>, u64) -> Result<blaze_apple_sdk::Sdk<'r>, blaze_apple_sdk::SdkRefused<'r>>,
    home_dir: Option<&'r Dir<ReadWrite>>,
    wall_ns: u64,
}

impl<'r> RunSdk<'r> {
    pub(crate) fn resolve(&self, cx: &Cx) -> Result<blaze_apple_sdk::Sdk<'r>, blaze_apple_sdk::SdkRefused<'r>> {
        if self.place_sdk.is_ok() {
            return self.place_sdk;
        }
        (self.resolver)(cx, self.home_dir, self.wall_ns)
    }
}

/// Zero-cost proof that `Store::map_all` has been called on the standing store before reading
/// cold or uncommitted segments (Rules 73, 74).
#[derive(Clone, Copy, Debug)]
pub(crate) struct StoreMapped(());

impl<'r, 'm> Standing<'r, 'm> {
    /// Maps all store segments and returns the zero-cost [`StoreMapped`] proof token (Rules 73, 74).
    pub(crate) fn map_all(&mut self, cx: &Cx) -> Result<StoreMapped, CliError> {
        self.store.map_all(cx)?;
        Ok(StoreMapped(()))
    }

    /// Returns a `Copy` lazy SDK handle borrowing only immutable fields of `Standing` so
    /// start-time `RunProcs` can resolve the exact same macOS SDK snapshot as `check`.
    pub(crate) fn sdk_for_procs(&self) -> RunSdk<'r> {
        RunSdk {
            place_sdk: self.place.sdk,
            resolver: self.sdk_resolver,
            home_dir: self.home_dir,
            wall_ns: self.lent.wall_ns(),
        }
    }

    /// Returns the check-time command probe holder (`SharedCommandProbes`) so start-time
    /// `RunProcs` reuse the exact spawn-pin, C-probe, and probe-identity snapshot from `check`.
    pub(crate) fn probes_for_procs(&self) -> &'r crate::scripts::SharedCommandProbes {
        self.probes
    }

    /// Constructs a command-scoped [`blaze_ladder::front2::program::lazy::BackingHeadsHandle`]
    /// (`StandingFrozenHeads`) over the store's committed snapshot so `LazyProgram` workers read
    /// check-frozen `BZFZ` dependency heads directly without re-lowering `core`/`alloc`/`std`/dep
    /// signatures. Returns `Ok(None)` when `list` has no closed dependency crates or no snapshot.
    pub(crate) fn frozen_heads_for(
        &self,
        list: &blaze_world::crate_list::CrateList<'_>,
    ) -> Result<Option<blaze_ladder::front2::program::lazy::BackingHeadsHandle>, CliError> {
        let crates = crate::engine_seeds::closed_crates_from_answer(list, self.names, self.heap.shared());
        if !crates.iter().any(|one| one.closed && one.names_at.is_some()) {
            return Ok(None);
        }
        let Some(snapshot) = self.store.snapshot()? else {
            return Ok(None);
        };
        let tool = crate::engine_seeds::tool_of(&blaze_engine::Tools(self.tools));
        let heads = crate::engine_seeds::StandingFrozenHeads::new(snapshot, crates, tool);
        let handle: blaze_ladder::front2::program::lazy::BackingHeadsHandle =
            std::sync::Arc::new_in(heads, self.heap.shared());
        Ok(Some(handle))
    }

    /// Resolves the macOS SDK lazily on first demand (at most once per command via `OnceCell`),
    /// reusing the already-opened `~/.blaze` home directory and caching the result into
    /// `self.place.sdk`.
    pub(crate) fn resolve_sdk(&mut self, cx: &Cx) -> Result<blaze_apple_sdk::Sdk<'r>, blaze_apple_sdk::SdkRefused<'r>> {
        if self.place.sdk.is_ok() {
            return self.place.sdk;
        }
        let sdk = (self.sdk_resolver)(cx, self.home_dir, self.lent.wall_ns());
        self.place.sdk = sdk;
        sdk
    }

    /// Returns the lazy Linux host sysroot resolver (backed by `LazySdk`'s `OnceCell`) so
    /// [`crate::native_runner_c::CTasks`] defers host-sysroot discovery until a crate actually
    /// has deferred C requests.
    pub(crate) fn linux_sysroot_resolver(&self) -> crate::native_runner_c::LinuxSysrootResolver<'r> {
        self.linux_sysroot_resolver
    }
    /// E2's answer (engine_run_answer.rs) over the stored rows and the store: what run_ids.rs
    /// walks for the body ids and reads each body's facts from.
    pub(crate) fn answer(&mut self) -> crate::engine_run_answer::EngineAnswer<'_, 'r, '_, 'm> {
        crate::engine_run_answer::EngineAnswer::new(self.rows, self.records, &mut *self.store)
    }

    /// The stored rows themselves, for as long as the standing answer ('r, not a borrow of
    /// `self`): run_ids.rs reads a workspace body's reads from them BY NEED at the call
    /// (`BodyReads`), while the store is lent to the names reader and the parent.
    pub(crate) fn rows(&self) -> &'r blaze_engine::Answer<'r> {
        self.rows
    }

    /// Where each stored row's record is, for as long as the standing answer: the run's typing
    /// finds a body's run facts record through it (engine_body_record.rs `StoreTyped`), while
    /// the store is lent to the names reader and the parent.
    pub(crate) fn records(&self) -> &'r dyn crate::engine_run_answer::Records {
        self.records
    }
}

/// The engine's check of the checkout, its answer printed to `out` (stderr for `run`, whose
/// stdout is its program's), then `start` over what it stored ([`Standing`]); the store's one
/// commit after the start returns. `flags` are the command's, parsed by its caller (main.rs:
/// `test`'s `-p` packages are collected there).
///
/// The contract's shape returns `Standing`; it is handed to `start` instead, because the store
/// borrows the lent store opened here and the answer borrows both (a returned value would
/// refer to itself). COST: the check's, then one pointer get, one root get and the snapshot.
/// What `blaze ci` reads after the engine's check completes: the placed findings (`shown`),
/// the check summary (`checked`), and optionally `standing` (present whenever `UnitGraph`
/// succeeded, so `blaze test` runs over the exact same check answer without checking twice).
pub(crate) struct CiContext<'r, 'm, 'f> {
    pub(crate) checkout: &'r Dir<ReadWrite>,
    pub(crate) shown: &'r print::Shown<'f>,
    pub(crate) checked: &'r Checked,
    pub(crate) standing: Option<Standing<'r, 'm>>,
    pub(crate) fixes_applied: u32,
    pub(crate) files_fixed: u32,
    pub(crate) frame: &'f Frame,
    pub(crate) member: &'f str,
}

/// Which workspace units a check request covers.
#[derive(Clone, Copy, Debug)]
pub(crate) enum CheckScope<'f> {
    /// The entire workspace (`blaze check`, `blaze ci`, and whole-workspace `blaze test`).
    Whole,
    /// Only the selected packages' test targets (with optional `--bin` roots) and their transitive
    /// dependency closure.
    Test { packages: &'f [&'f str], bin: Option<&'f str>, bin_roots: &'f [&'f str] },
    /// Only the selected binary target and its transitive dependency closure (`blaze run` / `blaze export`).
    Bin { package: &'f str, root: &'f str },
    /// Standalone export checks heads and checks bodies in the export command.
    Export { package: &'f str, root: &'f str },
}

impl CheckScope<'_> {
    pub(crate) fn is_whole(self) -> bool {
        matches!(self, CheckScope::Whole)
    }

    /// Whether this scope builds test/example/bench targets and activates the selected roots'
    /// `[dev-dependencies]` (`CheckScope::Whole` and `CheckScope::Test`), vs building only
    /// non-test library/binary targets (`CheckScope::Bin` and `CheckScope::Export`).
    pub(crate) fn includes_tests(self) -> bool {
        matches!(self, CheckScope::Whole | CheckScope::Test { .. })
    }
}

/// Whether this check defers eager `Stage::Bodies` on non-target transitive workspace dependency
/// crates to demand-driven `SharedTyping` during `walk` (`blaze build`/`run`/`export` via
/// `check_for_start` under `CheckScope::Bin`, where `skip_lints == true`).
///
/// Target-package units (`list.package(at) == package`) ALWAYS run eager `Stage::Bodies` so every
/// type/borrow error in the user's own crate (even in unused functions) is reported immediately,
/// while `blaze check` (`CheckScope::Whole`, `skip_lints == false`) and `blaze test` remain 100%
/// eager across all checked crates.
#[inline]
pub(crate) fn is_lazy_dep_bodies(scope: CheckScope<'_>, skip_lints: bool) -> bool {
    skip_lints && matches!(scope, CheckScope::Bin { .. } | CheckScope::Export { .. })
}

/// How a start command (`blaze run`, `blaze test`, `blaze export`) asks [`check_for_start`] to
/// resolve and scope its check before running the start closure.
#[derive(Clone, Copy, Debug)]
pub(crate) enum StartScope<'a> {
    Bin(crate::run_package::Select<'a>),
    Export(crate::run_package::Select<'a>),
    Test(crate::run_package::Select<'a>),
}

/// Transitive unit closure in a `CrateList` for a scoped check: `allowed[at]` is `true` iff crate
/// row `at` is reachable from the selected root target(s) via direct dependencies and sysroot.
pub(crate) struct ScopedUnits {
    allowed: blaze_own::Vec<bool, blaze_own::Alloc<'static>>,
}

impl ScopedUnits {
    pub(crate) fn of(scope: CheckScope<'_>, list: &blaze_world::crate_list::CrateList<'_>, alloc: blaze_own::Alloc<'static>) -> Option<ScopedUnits> {
        if scope.is_whole() {
            return None;
        }
        let n = list.len();
        let mut allowed = blaze_own::Vec::from_elem_in(false, n, alloc);
        let mut stack: blaze_own::Vec<usize, blaze_own::Alloc<'static>> = blaze_own::Vec::new_in(alloc);
        match scope {
            CheckScope::Whole => return None,
            CheckScope::Bin { package, root } | CheckScope::Export { package, root } => {
                for at in 0..n {
                    if list.member(at)
                        && list.package(at) == package
                        && list.root(at).strip_prefix("/0/") == Some(root)
                        && !list.test(at)
                        && let Some(slot) = allowed.get_mut(at)
                        && !*slot
                    {
                        *slot = true;
                        stack.push(at);
                    }
                }
            }
            CheckScope::Test { packages, bin_roots, .. } => {
                let mut expose_bins_pkgs: blaze_own::Vec<&str, blaze_own::Alloc<'static>> = blaze_own::Vec::new_in(alloc);
                for at in 0..n {
                    if !list.member(at) || packages.binary_search(&list.package(at)).is_err() {
                        continue;
                    }
                    let env = list.env_facts(at);
                    if !bin_roots.is_empty()
                        && (!(list.test(at) || env.test_or_bench)
                            || !list.root(at).strip_prefix("/0/").is_some_and(|r| bin_roots.binary_search(&r).is_ok()))
                    {
                        continue;
                    }
                    if !bin_roots.is_empty() && env.test_or_bench {
                        let pkg = list.package(at);
                        if !expose_bins_pkgs.iter().any(|&p| p == pkg) {
                            expose_bins_pkgs.push(pkg);
                        }
                    }
                    if let Some(slot) = allowed.get_mut(at)
                        && !*slot
                    {
                        *slot = true;
                        stack.push(at);
                    }
                }
                // Selected integration/bench tests expose `CARGO_BIN_EXE_<bin>` for their own
                // package's non-test `[[bin]]` targets (run_names.rs `tests_of`), so include those
                // binary crates in the scoped closure while still skipping every unchecked sibling
                // integration test and unit-test crate.
                if !expose_bins_pkgs.is_empty() {
                    for at in 0..n {
                        if list.member(at)
                            && !list.test(at)
                            && list.env_facts(at).bin.is_some()
                            && expose_bins_pkgs.iter().any(|&p| p == list.package(at))
                            && let Some(slot) = allowed.get_mut(at)
                            && !*slot
                        {
                            *slot = true;
                            stack.push(at);
                        }
                    }
                }
            }
        }
        while let Some(at) = stack.pop() {
            let toolchain = list.toolchain(at);
            let sysroot = list.sysroot().into_iter().flatten().filter(move |&g| !toolchain && g != at);
            for dep in list.deps(at).chain(sysroot) {
                if let Some(slot) = allowed.get_mut(dep)
                    && !*slot
                {
                    *slot = true;
                    stack.push(dep);
                }
            }
        }
        Some(ScopedUnits { allowed })
    }

    /// Target-package subset of `scoped` for demand-driven dependency body checking
    /// (`CheckScope::Bin`): allows ONLY workspace member units belonging to `package`
    /// (`list.member(at) && scoped.allows(at) && list.package(at) == package`).
    /// Transitive workspace dependency crates (`list.package(at) != package`) remain in `scoped`
    /// (so `Units`/`Outlines`/`Scripts`/`Names`/`Heads` run normally), while their eager
    /// `Stage::Bodies` tasks are skipped and checked on demand by `SharedTyping` during `walk`.
    pub(crate) fn of_target_package(
        scope: CheckScope<'_>,
        list: &blaze_world::crate_list::CrateList<'_>,
        scoped: Option<&ScopedUnits>,
        alloc: blaze_own::Alloc<'static>,
    ) -> Option<ScopedUnits> {
        let package = match scope {
            CheckScope::Bin { package, .. } => package,
            CheckScope::Export { .. } => return Some(Self { allowed: blaze_own::Vec::new_in(alloc) }),
            _ => return None,
        };
        let scoped = scoped?;
        let n = list.len();
        let mut allowed = blaze_own::Vec::from_elem_in(false, n, alloc);
        for at in 0..n {
            if list.member(at)
                && scoped.allows(at)
                && list.package(at) == package
                && let Some(slot) = allowed.get_mut(at)
            {
                *slot = true;
            }
        }
        Some(ScopedUnits { allowed })
    }

    pub(crate) fn allows(&self, at: usize) -> bool {
        self.allowed.get(at).copied().unwrap_or(false)
    }

    pub(crate) fn allowed_slice(&self) -> &[bool] {
        self.allowed.as_slice()
    }

    pub(crate) fn from_allowed(allowed: &[bool], alloc: blaze_own::Alloc<'static>) -> ScopedUnits {
        let mut vec = blaze_own::Vec::with_capacity_in(allowed.len(), alloc);
        vec.extend_from_slice(allowed);
        ScopedUnits { allowed: vec }
    }
}

/// Strips any leading `Entry::View` (tag `5`) prefix from a stored `engine_lines` block so
/// `lines_of` can replace it with today's reach's `VIEW` header (or omit it when fewer than two
/// units reach the body under a scoped check).
fn strip_leading_view(mut block: &[u8]) -> Result<&[u8], crate::engine_lines::LinesError> {
    const VIEW_TAG: u8 = 5;
    fn take<'b>(rest: &mut &'b [u8], total: usize, n: usize, what: &'static str) -> Result<&'b [u8], crate::engine_lines::LinesError> {
        if rest.len() < n {
            return Err(crate::engine_lines::LinesError::at(total.saturating_sub(rest.len()), what));
        }
        let (head, tail) = rest.split_at(n);
        *rest = tail;
        Ok(head)
    }
    let total = block.len();
    while block.first() == Some(&VIEW_TAG) {
        let mut rest = &block[1..];
        // base.kind (1) + base.subject (32) + at (4) + units (4)
        let _ = take(&mut rest, total, 1 + 32 + 4, "a view entry's header")?;
        let units_bytes = take(&mut rest, total, 4, "a view entry's unit count")?;
        let units = u32::from_le_bytes([units_bytes[0], units_bytes[1], units_bytes[2], units_bytes[3]]);
        for _ in 0..units {
            let _ = take(&mut rest, total, 1, "a view entry's unit flag")?;
            let len_bytes = take(&mut rest, total, 4, "a view entry's unit name length")?;
            let len = usize::try_from(u32::from_le_bytes([len_bytes[0], len_bytes[1], len_bytes[2], len_bytes[3]])).unwrap_or(usize::MAX);
            let _ = take(&mut rest, total, len, "a view entry's unit name")?;
        }
        block = rest;
    }
    Ok(block)
}

/// Parses a single leading `Entry::View` (tag `5`) from `block`, returning `(base, at, units,
/// rest)` if `block` starts with one, or `Ok(None)` otherwise.
#[expect(clippy::type_complexity, reason = "parsed leading VIEW entry parts")]
fn parse_leading_view<'b, 'a>(
    block: &'b [u8],
    alloc: SharedAlloc<'a>,
) -> Result<Option<(Name, u32, SVec<'a, crate::engine_lines::ViewUnit<'b>>, &'b [u8])>, crate::engine_lines::LinesError> {
    const VIEW_TAG: u8 = 5;
    fn take<'b>(rest: &mut &'b [u8], total: usize, n: usize, what: &'static str) -> Result<&'b [u8], crate::engine_lines::LinesError> {
        if rest.len() < n {
            return Err(crate::engine_lines::LinesError::at(total.saturating_sub(rest.len()), what));
        }
        let (head, tail) = rest.split_at(n);
        *rest = tail;
        Ok(head)
    }
    fn take_u32(rest: &mut &[u8], total: usize, what: &'static str) -> Result<u32, crate::engine_lines::LinesError> {
        let bytes = take(rest, total, 4, what)?;
        let arr: [u8; 4] = bytes.try_into().map_err(|_| crate::engine_lines::LinesError::at(total.saturating_sub(rest.len()), what))?;
        Ok(u32::from_le_bytes(arr))
    }
    let Some((&first, mut rest)) = block.split_first() else {
        return Ok(None);
    };
    if first != VIEW_TAG {
        return Ok(None);
    }
    let total = block.len();
    let kind_byte = take(&mut rest, total, 1, "a view entry's base kind")?
        .first()
        .copied()
        .ok_or(crate::engine_lines::LinesError::at(1, "a view entry's base kind"))?;
    let kind = Kind::from_u8(kind_byte).ok_or(crate::engine_lines::LinesError::at(1, "a view entry's base kind is no task kind"))?;
    let subject_bytes: [u8; 32] = take(&mut rest, total, 32, "a view entry's base subject")?
        .try_into()
        .map_err(|_| crate::engine_lines::LinesError::at(2, "a view entry's base subject"))?;
    let base = Name::new(kind, blaze_ids::ContentId(subject_bytes));
    let at = take_u32(&mut rest, total, "a view entry's place")?;
    let count = take_u32(&mut rest, total, "a view entry's unit count")?;
    let mut units = SVec::with_capacity_in(usize::try_from(count).unwrap_or(0), alloc);
    for _ in 0..count {
        let flag = take(&mut rest, total, 1, "a view entry's unit flag")?
            .first()
            .copied()
            .ok_or(crate::engine_lines::LinesError::at(total.saturating_sub(rest.len()), "a view entry's unit flag"))?;
        let len = usize::try_from(take_u32(&mut rest, total, "a view entry's unit name length")?).unwrap_or(usize::MAX);
        let name_bytes = take(&mut rest, total, len, "a view entry's unit name")?;
        let name = core::str::from_utf8(name_bytes).map_err(|_| crate::engine_lines::LinesError::at(total.saturating_sub(rest.len()), "a view entry's unit name is not UTF-8"))?;
        units.push(crate::engine_lines::ViewUnit { test: flag == 1, name });
    }
    Ok(Some((base, at, units, rest)))
}

/// Outcome of [`filter_whole_lines_for_scope`]: either the filtered lines and scoped
/// `bodies_whole` flag ready to certify directly, or the typed reason why the scoped check
/// should fall through to the phase path.
enum ScopedWholeLines<'a> {
    Filtered(crate::engine_lines::Lines<'a>, bool),
    Skipped(&'static str),
}

/// Filters a fresh whole-workspace answer's `lines` record down to `check_scope` so a 0-edit
/// scoped check (`blaze test <pkg>`, `blaze run <bin>`) can certify directly from `whole_root`
/// without running the engine or rewriting the answer, even when `whole_root` holds warnings,
/// notes, or errors in unrelated crates.
///
/// Returns `Ok(ScopedWholeLines::Filtered(filtered_lines, scoped_bodies_whole))` when every block
/// in `whole_lines` was deterministically classified as in-scope or out-of-scope; returns
/// `Ok(ScopedWholeLines::Skipped(why))` naming why on any ambiguity so the caller records it in
/// `phases` and falls through to the phase path.
#[inline(never)]
#[expect(clippy::too_many_arguments, reason = "scoped whole-lines filter: each argument one handle")]
fn filter_whole_lines_for_scope<'a, 'm, D: blaze_core::Driver, S: crate::store::Sharing>(
    cx: &Cx,
    store: &mut crate::store::CommandStore<'m, '_, D, S>,
    pointer: &crate::engine_answer::Pointer<'_>,
    leaves: &sweep::Rows<'_>,
    whole_lines: &crate::engine_lines::Last<'a, '_>,
    check_scope: CheckScope<'_>,
    alloc: SharedAlloc<'a>,
    heap_alloc: blaze_own::Alloc<'static>,
) -> Result<ScopedWholeLines<'a>, CliError> {
    if !pointer.facts.printed.names {
        return Ok(ScopedWholeLines::Skipped("whole-lines cert skipped: names not printed"));
    }
    let Ok(whole_dir) = crate::engine_answer::open_root(cx, store, pointer.root, alloc)? else {
        return Ok(ScopedWholeLines::Skipped("whole-lines cert skipped: root unreadable"));
    };
    let graph_key = {
        let snapshot = store.snapshot_in(alloc)?;
        let stored = crate::engine_answer::Stored::new(&whole_dir, &snapshot, &pointer.headers, blaze_engine::pages::Check::Store, alloc);
        let Some(header) = stored.header(Name::unit_graph()).map_err(crate::engine_answer::page_error)? else {
            return Ok(ScopedWholeLines::Skipped("whole-lines cert skipped: no unit_graph header"));
        };
        let Some(key) = header.record else {
            return Ok(ScopedWholeLines::Skipped("whole-lines cert skipped: no unit_graph record"));
        };
        key
    };
    let Ok((_view, sections)) = crate::engine_units::stored_graph_at(cx, store, graph_key)? else {
        return Ok(ScopedWholeLines::Skipped("whole-lines cert skipped: unit_graph record unreadable"));
    };
    if sections.list.is_empty() {
        return Ok(ScopedWholeLines::Skipped("whole-lines cert skipped: empty crate list"));
    }
    let mut list_bytes: SVec<'a, u8> = SVec::with_capacity_in(sections.list.len(), alloc);
    list_bytes.extend_from_slice(sections.list);
    let Ok(list) = blaze_world::crate_list::CrateList::open(&list_bytes) else {
        return Ok(ScopedWholeLines::Skipped("whole-lines cert skipped: crate list invalid"));
    };
    let Some(scoped) = ScopedUnits::of(check_scope, &list, heap_alloc) else {
        return Ok(ScopedWholeLines::Skipped("whole-lines cert skipped: whole scope"));
    };
    let n = list.len();
    let mut crate_allowed: SMap<'_, Name, bool> = SMap::new_in(alloc);
    let mut crate_index: SMap<'_, Name, usize> = SMap::new_in(alloc);
    let mut allowed_packages: SSet<'_, &str> = SSet::new_in(alloc);
    let mut allowed_labels: SSet<'_, (bool, &str)> = SSet::new_in(alloc);
    let mut disallowed_labels: SSet<'_, (bool, &str)> = SSet::new_in(alloc);
    for at in 0..n {
        let allowed = scoped.allows(at);
        let scope_name = blaze_drive::key::crate_scope_name(&list.key(at));
        crate_allowed.insert(scope_name, allowed);
        crate_index.insert(scope_name, at);
        if list.member(at) {
            if allowed {
                allowed_packages.insert(list.package(at));
            }
            let label = (list.test(at), list.name(at));
            if allowed {
                allowed_labels.insert(label);
            } else {
                disallowed_labels.insert(label);
            }
        }
    }
    let mut manifest_dirs: SVec<'_, &str> = SVec::new_in(alloc);
    let mut manifest_name_to_dir: SMap<'_, Name, &str> = SMap::new_in(alloc);
    for leaf in leaves.rows.iter() {
        if leaf.kind == sweep::LeafKind::Manifest && !leaf.absent() {
            let path = leaves.path(leaf);
            let Some(dir) = path.strip_suffix("/Cargo.toml").or_else(|| (path == "Cargo.toml").then_some("")) else {
                continue;
            };
            manifest_dirs.push(dir);
            manifest_name_to_dir.insert(Name::manifest(path.as_bytes()), dir);
        }
    }
    // Longest prefix first so nested workspace members match their deepest manifest.
    manifest_dirs.sort_unstable_by(|a, b| b.len().cmp(&a.len()).then_with(|| a.cmp(b)));
    manifest_dirs.dedup();
    let pkg_dir_of = |path: &str| -> Option<&str> {
        manifest_dirs.iter().copied().find(|&dir| {
            dir.is_empty()
                || path == dir
                || (path.starts_with(dir) && path.as_bytes().get(dir.len()) == Some(&b'/'))
        })
    };
    let mut pkg_status: SMap<'_, &str, (bool, bool)> = SMap::new_in(alloc);
    for at in 0..n {
        if list.member(at)
            && let Some(rel) = list.root(at).strip_prefix("/0/")
            && let Some(dir) = pkg_dir_of(rel)
        {
            let entry = pkg_status.entry(dir).or_insert((false, false));
            if scoped.allows(at) {
                entry.0 = true;
            } else {
                entry.1 = true;
            }
        }
    }
    let contains_bytes = |haystack: &[u8], needle: &[u8]| -> bool {
        !needle.is_empty() && haystack.windows(needle.len()).any(|w| w == needle)
    };
    let snapshot = store.snapshot_in(alloc)?;
    let stored = crate::engine_answer::Stored::new(&whole_dir, &snapshot, &pointer.headers, blaze_engine::pages::Check::Store, alloc);
    let mut filtered = crate::engine_lines::Lines::new_in(alloc);
    let mut scoped_bodies_whole = true;
    let mut slot_paths: Option<SMap<'_, Name, &str>> = None;
    let mut note_paths: Option<SMap<'_, Name, &str>> = None;
    let uncovered_note_name = crate::engine_body_plan::note_name(crate::engine_bodies::UNCOVERED_NOTE);
    for (name, block) in whole_lines.blocks() {
        match name.kind {
            Kind::UnitGraph => {
                filtered.keep(name, block);
            }
            Kind::Units => {
                if name == Name::units() {
                    filtered.keep(name, block);
                } else if let Some(&dir) = manifest_name_to_dir.get(&name) {
                    if pkg_status.get(dir).is_some_and(|&(has_allowed, _)| has_allowed) {
                        filtered.keep(name, block);
                    }
                } else {
                    return Ok(ScopedWholeLines::Skipped("whole-lines cert skipped: unknown Units manifest"));
                }
            }
            Kind::CrateScope => match crate_allowed.get(&name).copied() {
                Some(true) => filtered.keep(name, block),
                Some(false) => {}
                None => return Ok(ScopedWholeLines::Skipped("whole-lines cert skipped: unknown CrateScope")),
            },
            Kind::BodyCheck => {
                let row = stored
                    .page(name)
                    .map_err(crate::engine_answer::page_error)?
                    .map(|page| stored.row_on(page, name))
                    .transpose()
                    .map_err(crate::engine_answer::page_error)?
                    .flatten();
                let Some(row) = row else {
                    // Synthetic plan/body notes live under `Kind::BodyCheck` with no engine row:
                    // the uncovered-macro-bodies note and per-file `no unit checks this file` notes.
                    if name == uncovered_note_name {
                        filtered.keep(name, block);
                        continue;
                    }
                    if crate::engine_lines::has_told(block).unwrap_or(false) {
                        let notes = note_paths.get_or_insert_with(|| {
                            let mut map = SMap::new_in(alloc);
                            for leaf in leaves.rows.iter() {
                                if leaf.kind == sweep::LeafKind::Slot && !leaf.absent() {
                                    let p = leaves.path(leaf);
                                    map.insert(crate::engine_body_plan::note_name(p.as_bytes()), p);
                                }
                            }
                            map
                        });
                        let Some(&path) = notes.get(&name) else {
                            return Ok(ScopedWholeLines::Skipped("whole-lines cert skipped: unknown BodyCheck told note"));
                        };
                        let Some(dir) = pkg_dir_of(path) else {
                            return Ok(ScopedWholeLines::Skipped("whole-lines cert skipped: BodyCheck note outside package"));
                        };
                        if pkg_status.get(dir).is_some_and(|&(has_allowed, _)| has_allowed) {
                            filtered.keep(name, block);
                        }
                        continue;
                    }
                    return Ok(ScopedWholeLines::Skipped("whole-lines cert skipped: BodyCheck missing row"));
                };
                let mut seen_crates = 0u32;
                let mut any_disallowed = false;
                let mut unknown_crate = false;
                let mut visit_read = |id: CellId| {
                    if id.of.kind == Kind::CrateScope {
                        seen_crates = seen_crates.saturating_add(1);
                        match crate_allowed.get(&id.of).copied() {
                            Some(true) => {}
                            Some(false) => any_disallowed = true,
                            None => unknown_crate = true,
                        }
                    }
                };
                if row.is_gen_reads() {
                    let Some(tasks) = stored.task_table().map_err(crate::engine_answer::page_error)? else {
                        return Ok(ScopedWholeLines::Skipped("whole-lines cert skipped: BodyCheck missing task table"));
                    };
                    for id in row.gen_reads_with_tasks(tasks) {
                        visit_read(id);
                    }
                } else {
                    for (id, _) in row.reads() {
                        visit_read(id);
                    }
                }
                if unknown_crate {
                    return Ok(ScopedWholeLines::Skipped("whole-lines cert skipped: BodyCheck unknown crate read"));
                }
                if seen_crates == 0 {
                    // A body that stopped before recording reads (e.g. `FrameUsedUp`): classify by
                    // the `CrateScope` readers of its file when all agree on scope membership.
                    let surface = CellId { of: row.facts.file, cell: crate::engine_tasks::SURFACE };
                    let Some(file_page) = stored.page_for(blaze_engine::pages::readers_slot(&surface), blaze_engine::Ask::Readers).map_err(crate::engine_answer::page_error)? else {
                        return Ok(ScopedWholeLines::Skipped("whole-lines cert skipped: BodyCheck(0-reads) missing file readers page"));
                    };
                    let mut file_allowed = false;
                    let mut file_disallowed = false;
                    let mut unknown_reader = false;
                    stored
                        .for_each_reader_on(file_page, &surface, |reader| {
                            if reader.kind == Kind::CrateScope {
                                match crate_allowed.get(&reader).copied() {
                                    Some(true) => file_allowed = true,
                                    Some(false) => file_disallowed = true,
                                    None => unknown_reader = true,
                                }
                            }
                        })
                        .map_err(crate::engine_answer::page_error)?;
                    if unknown_reader {
                        return Ok(ScopedWholeLines::Skipped("whole-lines cert skipped: BodyCheck(0-reads) unknown reader"));
                    }
                    if !file_allowed && file_disallowed {
                        continue;
                    }
                    if !(file_allowed && !file_disallowed) {
                        return Ok(ScopedWholeLines::Skipped("whole-lines cert skipped: BodyCheck(0-reads) split file"));
                    }
                } else if any_disallowed {
                    continue;
                }
                if scoped_bodies_whole && crate::engine_lines::not_checked_whole(block).unwrap_or(true) {
                    scoped_bodies_whole = false;
                }
                match parse_leading_view(block, alloc) {
                    Ok(Some((base, at, view_units, body))) => {
                        // Prefer per-file `CrateScope` readers (ordered identically to
                        // `Reach::ranked`: `(list.test(u), u)`) so crates compiled under multiple
                        // unit rows (e.g. Target + Macro) never collide by label.
                        let mut file_units: SVec<'_, (bool, usize)> = SVec::new_in(alloc);
                        let mut allowed_file_count = 0usize;
                        let mut disallowed_file_count = 0usize;
                        let surface = CellId { of: row.facts.file, cell: crate::engine_tasks::SURFACE };
                        if let Some(file_page) = stored.page_for(blaze_engine::pages::readers_slot(&surface), blaze_engine::Ask::Readers).map_err(crate::engine_answer::page_error)? {
                            stored
                                .for_each_reader_on(file_page, &surface, |reader| {
                                    if reader.kind == Kind::CrateScope
                                        && let Some(&u) = crate_index.get(&reader)
                                        && list.member(u)
                                    {
                                        file_units.push((list.test(u), u));
                                    }
                                })
                                .map_err(crate::engine_answer::page_error)?;
                            file_units.sort_unstable();
                            file_units.dedup();
                            for &(_, u) in file_units.iter() {
                                if scoped.allows(u) {
                                    allowed_file_count += 1;
                                } else {
                                    disallowed_file_count += 1;
                                }
                            }
                        }
                        if !file_units.is_empty() && disallowed_file_count == 0 {
                            // Every unit holding this file is in scope: the VIEW header is exact.
                            filtered.keep(name, block);
                        } else if !file_units.is_empty() && allowed_file_count <= 1 {
                            // At most one unit holding this file is in scope (e.g. a workspace
                            // library dependency narrowed from lib+test to lib alone): strip VIEW.
                            let Ok(stripped) = strip_leading_view(block) else {
                                return Ok(ScopedWholeLines::Skipped("whole-lines cert skipped: strip_leading_view failed"));
                            };
                            if !stripped.is_empty() {
                                filtered.keep(name, stripped);
                            }
                        } else {
                            let exact_match = file_units.len() == view_units.len()
                                && file_units
                                    .iter()
                                    .zip(view_units.iter())
                                    .all(|(&(test, u), v)| test == v.test && list.name(u) == v.name);
                            let mut kept_units: SVec<'_, crate::engine_lines::ViewUnit<'_>> = SVec::with_capacity_in(view_units.len(), alloc);
                            let mut new_at: Option<u32> = None;
                            for (idx, unit) in view_units.iter().copied().enumerate() {
                                let in_allowed = if exact_match {
                                    file_units.get(idx).is_some_and(|&(_, u)| scoped.allows(u))
                                } else {
                                    let label = (unit.test, unit.name);
                                    let a = allowed_labels.contains(&label);
                                    let d = disallowed_labels.contains(&label);
                                    if a && d {
                                        return Ok(ScopedWholeLines::Skipped("whole-lines cert skipped: ambiguous VIEW label"));
                                    }
                                    a
                                };
                                if in_allowed {
                                    if u32::try_from(idx).ok() == Some(at) {
                                        new_at = u32::try_from(kept_units.len()).ok();
                                    }
                                    kept_units.push(unit);
                                }
                            }
                            let Some(new_at) = new_at else {
                                return Ok(ScopedWholeLines::Skipped("whole-lines cert skipped: VIEW at not kept"));
                            };
                            if kept_units.len() == view_units.len() {
                                filtered.keep(name, block);
                            } else if kept_units.len() < 2 {
                                let Ok(stripped) = strip_leading_view(block) else {
                                    return Ok(ScopedWholeLines::Skipped("whole-lines cert skipped: strip_leading_view failed"));
                                };
                                if !stripped.is_empty() {
                                    filtered.keep(name, stripped);
                                }
                            } else {
                                filtered.view(name, base, new_at, &kept_units);
                                if !body.is_empty() {
                                    filtered.keep(name, body);
                                }
                            }
                        }
                    }
                    Ok(None) => filtered.keep(name, block),
                    Err(_) => return Ok(ScopedWholeLines::Skipped("whole-lines cert skipped: parse_leading_view failed")),
                }
            }
            Kind::Signature | Kind::ImplBucket => {
                let Some(page) = stored.page(name).map_err(crate::engine_answer::page_error)? else {
                    return Ok(ScopedWholeLines::Skipped("whole-lines cert skipped: Signature/ImplBucket missing page"));
                };
                let Some(row) = stored.row_on(page, name).map_err(crate::engine_answer::page_error)? else {
                    return Ok(ScopedWholeLines::Skipped("whole-lines cert skipped: Signature/ImplBucket missing row"));
                };
                let mut any_allowed = false;
                let mut any_disallowed = false;
                let mut unknown_crate = false;
                let mut visit_read = |id: CellId| {
                    if id.of.kind == Kind::CrateScope {
                        match crate_allowed.get(&id.of).copied() {
                            Some(true) => any_allowed = true,
                            Some(false) => any_disallowed = true,
                            None => unknown_crate = true,
                        }
                    }
                };
                if row.is_gen_reads() {
                    let Some(tasks) = stored.task_table().map_err(crate::engine_answer::page_error)? else {
                        return Ok(ScopedWholeLines::Skipped("whole-lines cert skipped: Signature/ImplBucket missing task table"));
                    };
                    for id in row.gen_reads_with_tasks(tasks) {
                        visit_read(id);
                    }
                } else {
                    for (id, _) in row.reads() {
                        visit_read(id);
                    }
                }
                if unknown_crate {
                    return Ok(ScopedWholeLines::Skipped("whole-lines cert skipped: Signature/ImplBucket unknown crate"));
                }
                if any_allowed && !any_disallowed {
                    filtered.keep(name, block);
                } else if !any_allowed && any_disallowed {
                    // Out of scope.
                } else {
                    return Ok(ScopedWholeLines::Skipped("whole-lines cert skipped: Signature/ImplBucket split file"));
                }
            }
            Kind::Lint => {
                let Some(header) = stored.header(name).map_err(crate::engine_answer::page_error)? else {
                    return Ok(ScopedWholeLines::Skipped("whole-lines cert skipped: Lint missing header"));
                };
                let surface = CellId { of: header.facts.file, cell: crate::engine_tasks::SURFACE };
                let Some(file_page) = stored.page_for(blaze_engine::pages::readers_slot(&surface), blaze_engine::Ask::Readers).map_err(crate::engine_answer::page_error)? else {
                    return Ok(ScopedWholeLines::Skipped("whole-lines cert skipped: Lint missing file readers page"));
                };
                let mut any_allowed = false;
                let mut any_disallowed = false;
                let mut unknown_reader = false;
                stored
                    .for_each_reader_on(file_page, &surface, |reader| {
                        if reader.kind == Kind::CrateScope {
                            match crate_allowed.get(&reader).copied() {
                                Some(true) => any_allowed = true,
                                Some(false) => any_disallowed = true,
                                None => unknown_reader = true,
                            }
                        }
                    })
                    .map_err(crate::engine_answer::page_error)?;
                if unknown_reader {
                    return Ok(ScopedWholeLines::Skipped("whole-lines cert skipped: Lint unknown reader"));
                }
                if any_allowed {
                    filtered.keep(name, block);
                } else if any_disallowed {
                    // Out of scope.
                } else {
                    return Ok(ScopedWholeLines::Skipped("whole-lines cert skipped: Lint 0 readers"));
                }
            }
            Kind::FileItems => {
                let surface = CellId { of: name, cell: crate::engine_tasks::SURFACE };
                let file_page = stored.page_for(blaze_engine::pages::readers_slot(&surface), blaze_engine::Ask::Readers).map_err(crate::engine_answer::page_error)?;
                let mut any_allowed = false;
                let mut any_disallowed = false;
                let mut unknown_reader = false;
                if let Some(file_page) = file_page {
                    stored
                        .for_each_reader_on(file_page, &surface, |reader| {
                            if reader.kind == Kind::CrateScope {
                                match crate_allowed.get(&reader).copied() {
                                    Some(true) => any_allowed = true,
                                    Some(false) => any_disallowed = true,
                                    None => unknown_reader = true,
                                }
                            }
                        })
                        .map_err(crate::engine_answer::page_error)?;
                }
                if unknown_reader {
                    return Ok(ScopedWholeLines::Skipped("whole-lines cert skipped: FileItems unknown reader"));
                }
                if any_allowed {
                    filtered.keep(name, block);
                } else if any_disallowed {
                    // Out of scope.
                } else if crate::engine_lines::has_told(block).unwrap_or(false) && contains_bytes(block, b"is not built") {
                    // Skipped bin target note: `bin `<name>` of package `<pkg>` is not built...`
                    // (stored under the skipped target's root file with no `FileItems` row).
                    let marker = b" of package `";
                    let Some(pos) = block.windows(marker.len()).position(|w| w == marker) else {
                        return Ok(ScopedWholeLines::Skipped("whole-lines cert skipped: FileItems skipped-bin no marker"));
                    };
                    let Some(after) = block.get(pos + marker.len()..) else {
                        return Ok(ScopedWholeLines::Skipped("whole-lines cert skipped: FileItems skipped-bin truncated"));
                    };
                    let Some(end) = after.iter().position(|&b| b == b'`') else {
                        return Ok(ScopedWholeLines::Skipped("whole-lines cert skipped: FileItems skipped-bin no closing tick"));
                    };
                    let Some(pkg_bytes) = after.get(..end) else {
                        return Ok(ScopedWholeLines::Skipped("whole-lines cert skipped: FileItems skipped-bin pkg slice"));
                    };
                    let Ok(pkg) = core::str::from_utf8(pkg_bytes) else {
                        return Ok(ScopedWholeLines::Skipped("whole-lines cert skipped: FileItems skipped-bin non-utf8"));
                    };
                    if allowed_packages.contains(&pkg) {
                        // A skipped bin inside an active package: let the phase path decide
                        // whether this specific scope selects it.
                        return Ok(ScopedWholeLines::Skipped("whole-lines cert skipped: FileItems skipped-bin in allowed pkg"));
                    }
                } else {
                    let paths = slot_paths.get_or_insert_with(|| {
                        let mut map = SMap::new_in(alloc);
                        for leaf in leaves.rows.iter() {
                            if leaf.kind == sweep::LeafKind::Slot && !leaf.absent() {
                                let p = leaves.path(leaf);
                                map.insert(Name::file(p.as_bytes()), p);
                            }
                        }
                        map
                    });
                    let Some(&path) = paths.get(&name) else {
                        return Ok(ScopedWholeLines::Skipped("whole-lines cert skipped: FileItems unreached path missing"));
                    };
                    let Some(dir) = pkg_dir_of(path) else {
                        return Ok(ScopedWholeLines::Skipped("whole-lines cert skipped: FileItems outside package"));
                    };
                    let (has_allowed, has_disallowed) = pkg_status.get(dir).copied().unwrap_or((false, false));
                    if !has_allowed {
                        // File in an out-of-scope package (e.g. unreached module).
                    } else if !has_disallowed {
                        filtered.keep(name, block);
                    } else if crate::engine_lines::has_told(block).unwrap_or(false) && contains_bytes(block, b"no unit checks this file") {
                        filtered.keep(name, block);
                    } else {
                        return Ok(ScopedWholeLines::Skipped("whole-lines cert skipped: FileItems unreached partial pkg"));
                    }
                }
            }
            _ => return Ok(ScopedWholeLines::Skipped("whole-lines cert skipped: unhandled task kind")),
        }
    }
    Ok(ScopedWholeLines::Filtered(filtered, scoped_bodies_whole))
}

/// When a scoped check runs over a stored answer (such as this checkout's own whole-workspace
/// answer), member crates that share a crate root with an active scoped dependency (e.g.
/// `dep-test` beside `dep-lib`) had their `CrateScope` cells read by `dep`'s `Signature` tasks in
/// the whole answer. Dropping `CrateScope(dep-test)` moves its cells to `ABSENT` and invalidates
/// every `Signature` task in `dep` even when nothing in `dep` changed.
///
/// This builds an extended `ScopedUnits` for `Scripts` and `Names` planning alone (strict `scoped`
/// remains in force for `Heads`, `Bodies`, `ImplBucket`, `Reach`, and `run_ids`) that preserves
/// any out-of-scope sibling `CrateScope` (and its transitive `Names`/`Scripts` deps) whose stored
/// rows are strictly standing, clean (`!failed && findings == 0`, not owed), and have every single
/// read verified unchanged against today's `discovered`, `outlined`, and `followed` inputs.
#[inline(never)]
#[expect(clippy::too_many_arguments, reason = "standing sibling names check: each argument one input table")]
fn preserve_standing_sibling_names<'a, 'f, 's, 'r>(
    scoped: &ScopedUnits,
    stage: &NamesStage<'f>,
    discovered: &crate::engine_units::Discovered<'f>,
    outlined: &[Outlined<'a>],
    followed: Option<&sweep::Followed<'_>>,
    stored: &crate::engine_answer::Stored<'s>,
    start: &Answer<'r>,
    last_lines: Option<&crate::engine_lines::Last<'_, '_>>,
    tools: &blaze_engine::Tools,
    env: &FetchEnv<'_>,
    script_module_probe_tags: &[(blaze_ids::ContentId, crate::engine_scripts::PlannedProbe)],
    alloc: SharedAlloc<'a>,
    heap_alloc: blaze_own::Alloc<'static>,
) -> Result<Option<ScopedUnits>, CliError> {
    let Some(world) = stage.names.as_ref() else { return Ok(None) };
    let list = world.list();
    let n = list.len();
    if n == 0 {
        return Ok(None);
    }
    // If UnitGraph itself did not stand, no CrateScope row can stand.
    let Some(graph_pub) = discovered.get(Name::unit_graph()) else { return Ok(None) };
    let Ok(graph_made) = &graph_pub.made else { return Ok(None) };
    let graph_standing = stored
        .header(Name::unit_graph())
        .map_err(crate::engine_answer::page_error)?
        .is_some_and(|h| {
            h.facts.key == tools.key(Name::unit_graph(), &graph_pub.source)
                && h.facts.out == graph_made.out
                && !h.facts.failed
                && !start.owed_tasks.contains_key(&Name::unit_graph())
        });
    if !graph_standing {
        return Ok(None);
    }
    // Active scoped member crate roots.
    let mut active_roots: SSet<'_, Name> = SSet::new_in(alloc);
    for at in 0..n {
        if scoped.allows(at)
            && list.member(at)
            && let Some(root) = list.root(at).strip_prefix("/0/")
        {
            active_roots.insert(Name::file(root.as_bytes()));
        }
    }
    let mut candidates: SVec<'_, usize> = SVec::new_in(alloc);
    for at in 0..n {
        if !scoped.allows(at)
            && list.member(at)
            && let Some(root) = list.root(at).strip_prefix("/0/")
            && active_roots.contains(&Name::file(root.as_bytes()))
        {
            candidates.push(at);
        }
    }
    if candidates.is_empty() {
        return Ok(None);
    }
    // Never preserve a sibling unit over files that have Signature findings in `last_lines`, so
    // an out-of-scope test-only head refusal cannot survive into a clean scoped check.
    let mut sig_finding_files: SSet<'_, Name> = SSet::new_in(alloc);
    if let Some(lines) = last_lines {
        for &(name, _) in lines.blocks_of(Kind::Signature) {
            if let Some(header) = stored.header(name).map_err(crate::engine_answer::page_error)? {
                sig_finding_files.insert(header.facts.file);
            }
        }
    }
    // Source tables for CrateScope, Script, MacroModule, and Given.
    let mut crate_sources: SMap<'_, Name, blaze_ids::ContentId> = SMap::new_in(alloc);
    for &(name, source) in crate::names::parts(world).iter() {
        crate_sources.insert(name, source);
    }
    let mut script_sources: SMap<'_, Name, blaze_ids::ContentId> = SMap::new_in(alloc);
    for (name, source) in crate::scripts::parts(world.script_keys(), crate::scripts::sdk_identity(env)) {
        script_sources.insert(name, source);
    }
    let mut module_sources: SMap<'_, Name, blaze_ids::ContentId> = SMap::new_in(alloc);
    for part in graph_made.parts.iter() {
        if let (Kind::MacroModule, blaze_drive::Locate::Source(source)) = (part.name.kind, part.locate) {
            module_sources.insert(part.name, source);
        }
    }
    for subject in world.script_module_subjects() {
        let name = crate::script_modules::name(subject);
        let closure_source = world.script_module_source(graph_pub.source, subject).map_err(EngineCheckError::ScriptClosure)?;
        module_sources.insert(
            name,
            crate::engine_scripts::script_module_task_source(closure_source, subject, script_module_probe_tags),
        );
    }
    let mut given_answers: SMap<'_, Name, blaze_ids::ContentId> = SMap::new_in(alloc);
    let mut changed_slots: SSet<'_, Name> = SSet::new_in(alloc);
    let has_followed = followed.is_some();
    if let Some(followed) = followed {
        for (one, answer, _) in crate::engine_script_reads::plan(&followed.now, alloc).iter() {
            given_answers.insert(one.name, *answer);
        }
        for (at, now) in followed.now.rows.iter().enumerate() {
            if followed.changed(at) && now.kind == sweep::LeafKind::Slot {
                changed_slots.insert(Name::file(followed.now.path(now).as_bytes()));
            }
        }
    }
    // Memoized verification states: 0 = unvisited, 1 = visiting, 2 = standing & clean, 3 = rejected.
    let mut crate_state: SVec<'_, u8> = SVec::with_capacity_in(n, alloc);
    crate_state.resize(n, 0);
    let mut aux_state: SMap<'_, Name, u8> = SMap::new_in(alloc);
    // Lazily cached outline defines only for the rare edited file read by a candidate sibling.
    let mut edited_defines: SMap<'_, Name, SVec<'a, (blaze_drive::cells::Cell, blaze_ids::ContentId)>> = SMap::new_in(alloc);

    #[derive(Clone, Copy)]
    enum Node {
        Crate(usize),
        Aux(Name),
    }

    struct Checker<'c, 'a, 'f, 's, 'r> {
        scoped: &'c ScopedUnits,
        world: &'c crate::names::Names<'f>,
        discovered: &'c crate::engine_units::Discovered<'f>,
        outlined: &'c [Outlined<'a>],
        stored: &'c crate::engine_answer::Stored<'s>,
        start: &'c Answer<'r>,
        tools: &'c blaze_engine::Tools,
        sig_finding_files: &'c SSet<'a, Name>,
        crate_sources: &'c SMap<'a, Name, blaze_ids::ContentId>,
        script_sources: &'c SMap<'a, Name, blaze_ids::ContentId>,
        module_sources: &'c SMap<'a, Name, blaze_ids::ContentId>,
        given_answers: &'c SMap<'a, Name, blaze_ids::ContentId>,
        changed_slots: &'c SSet<'a, Name>,
        has_followed: bool,
        crate_state: &'c mut SVec<'a, u8>,
        aux_state: &'c mut SMap<'a, Name, u8>,
        edited_defines: &'c mut SMap<'a, Name, SVec<'a, (blaze_drive::cells::Cell, blaze_ids::ContentId)>>,
        alloc: SharedAlloc<'a>,
    }

    impl<'a> Checker<'_, 'a, '_, '_, '_> {
        fn unit_stands(&self, name: Name) -> Result<bool, CliError> {
            let Some(pub_one) = self.discovered.get(name) else { return Ok(false) };
            let Ok(made) = &pub_one.made else { return Ok(false) };
            let Some(h) = self.stored.header(name).map_err(crate::engine_answer::page_error)? else {
                return Ok(false);
            };
            Ok(h.facts.key == self.tools.key(name, &pub_one.source)
                && h.facts.out == made.out
                && !h.facts.failed
                && !self.start.owed_tasks.contains_key(&name))
        }

        fn file_cell_stands(&mut self, file: Name, cell: blaze_drive::cells::Cell, saw: blaze_ids::ContentId, forbid_sig_findings: bool) -> Result<bool, CliError> {
            if forbid_sig_findings && self.sig_finding_files.contains(&file) {
                return Ok(false);
            }
            let Ok(at) = self.outlined.binary_search_by(|one| one.name.cmp(&file)) else {
                // An absent-path probe (e.g. `mod tests;` probing `src/tests/mod.rs`) records
                // `(CellId { of: file, cell: SURFACE }, ABSENT)`: accept only when the file is
                // absent from `outlined` AND our sweep (`followed`) confirmed that slot did not
                // appear on disk since the stored answer.
                return Ok(saw == blaze_drive::key::ABSENT && self.has_followed && !self.changed_slots.contains(&file));
            };
            let Some(one) = self.outlined.get(at) else {
                return Ok(false);
            };
            let Some(h) = self.stored.header(file).map_err(crate::engine_answer::page_error)? else {
                return Ok(false);
            };
            if h.facts.failed || self.start.owed_tasks.contains_key(&file) {
                return Ok(false);
            }
            let today_key = self.tools.key(file, &one.outline_source);
            if h.facts.key == today_key {
                return Ok(true);
            }
            // File was edited: check whether this specific cell (e.g. `SURFACE`) stayed equal.
            if !self.edited_defines.contains_key(&file) {
                let task = Task {
                    planned: Planned { name: file, phase: Phase::new(Stage::Outlines, 0), source: one.outline_source, file },
                    key: today_key,
                };
                let done = Tasks { outlined: self.outlined }.outline(&task, self.alloc);
                if done.failed {
                    return Ok(false);
                }
                self.edited_defines.insert(file, done.defines);
            }
            let Some(defines) = self.edited_defines.get(&file) else {
                return Ok(false);
            };
            let now = defines
                .binary_search_by_key(&cell, |(c, _)| *c)
                .ok()
                .and_then(|i| defines.get(i))
                .map_or(blaze_drive::key::ABSENT, |(_, id)| *id);
            Ok(now == saw)
        }

        fn stored_reads(&self, name: Name) -> Result<Option<SVec<'a, (CellId, blaze_ids::ContentId)>>, CliError> {
            let Some(page) = self.stored.page(name).map_err(crate::engine_answer::page_error)? else {
                return Ok(None);
            };
            let Some(row) = self.stored.row_on(page, name).map_err(crate::engine_answer::page_error)? else {
                return Ok(None);
            };
            let mut reads = SVec::new_in(self.alloc);
            if row.is_gen_reads() {
                let Some(tasks) = self.stored.task_table().map_err(crate::engine_answer::page_error)? else {
                    return Ok(None);
                };
                let answer = self.stored.answer();
                let row_serial = blaze_answer::Serial(row.facts.serial.0);
                for id in row.gen_reads_with_tasks(tasks) {
                    if blaze_engine::LastAnswer::moved(&answer, id) > row_serial {
                        return Ok(None);
                    }
                    reads.push((id, answer.cell(&id)));
                }
                if blaze_engine::LastAnswer::refusal(&answer).is_some() {
                    return Ok(None);
                }
            } else {
                reads.extend(row.reads());
            }
            Ok(Some(reads))
        }

        fn node_state(&self, node: Node) -> u8 {
            match node {
                Node::Crate(at) => self.crate_state.get(at).copied().unwrap_or(3),
                Node::Aux(name) => self.aux_state.get(&name).copied().unwrap_or(0),
            }
        }

        fn set_node_state(&mut self, node: Node, state: u8) {
            match node {
                Node::Crate(at) => {
                    if let Some(slot) = self.crate_state.get_mut(at) {
                        *slot = state;
                    }
                }
                Node::Aux(name) => {
                    self.aux_state.insert(name, state);
                }
            }
        }

        /// Checks one node's own header, non-graph reads (`Units`/`UnitGraph`/`Fetch`/`FileItems`/
        /// `Given`), and collects its child graph nodes (`CrateScope`, `Script`, `MacroModule`)
        /// into `children`. Returns `Ok(false)` if this node fails validation.
        fn expand_node(&mut self, node: Node, children: &mut SVec<'a, Node>) -> Result<bool, CliError> {
            match node {
                Node::Aux(name) => {
                    let source = match name.kind {
                        Kind::Script => self.script_sources.get(&name).copied(),
                        Kind::MacroModule => self.module_sources.get(&name).copied(),
                        _ => None,
                    };
                    let Some(source) = source else { return Ok(false) };
                    if self.start.owed_tasks.contains_key(&name) {
                        return Ok(false);
                    }
                    let Some(header) = self.stored.header(name).map_err(crate::engine_answer::page_error)? else {
                        return Ok(false);
                    };
                    if header.facts.key != self.tools.key(name, &source) || header.facts.failed || header.facts.findings != 0 {
                        return Ok(false);
                    }
                    let Some(reads) = self.stored_reads(name)? else { return Ok(false) };
                    for &(id, saw) in reads.iter() {
                        match id.of.kind {
                            Kind::Units | Kind::UnitGraph | Kind::Fetch => {
                                if !self.unit_stands(id.of)? {
                                    return Ok(false);
                                }
                            }
                            Kind::FileItems => {
                                if !self.file_cell_stands(id.of, id.cell, saw, false)? {
                                    return Ok(false);
                                }
                            }
                            Kind::Given => {
                                if self.given_answers.get(&id.of).copied() != Some(saw) {
                                    return Ok(false);
                                }
                            }
                            Kind::Script | Kind::MacroModule => children.push(Node::Aux(id.of)),
                            Kind::CrateScope => {
                                let Some(dep_at) = self.world.crate_at(id.of.subject) else { return Ok(false) };
                                children.push(Node::Crate(dep_at));
                            }
                            _ => return Ok(false),
                        }
                    }
                    Ok(true)
                }
                Node::Crate(at) => {
                    let list = self.world.list();
                    let scope_name = blaze_drive::key::crate_scope_name(&list.key(at));
                    let Some(&source) = self.crate_sources.get(&scope_name) else { return Ok(false) };
                    if self.start.owed_tasks.contains_key(&scope_name) {
                        return Ok(false);
                    }
                    let Some(header) = self.stored.header(scope_name).map_err(crate::engine_answer::page_error)? else {
                        return Ok(false);
                    };
                    let is_strict = self.scoped.allows(at);
                    if header.facts.key != self.tools.key(scope_name, &source) || header.facts.failed || (!is_strict && header.facts.findings != 0) {
                        return Ok(false);
                    }
                    let Some(reads) = self.stored_reads(scope_name)? else { return Ok(false) };
                    // Validate every script/module task that `scripts.plan(..., names_scoped)` would
                    // plan for an out-of-scope preserved crate so none of them can enter or fail.
                    if !is_strict {
                        if list.proc_macro(at) {
                            children.push(Node::Aux(Name::new(Kind::MacroModule, crate::macros::subject_of(list.package(at), list.version(at)))));
                        }
                        if let Some(module) = self.world.script_module_of(at) {
                            children.push(Node::Aux(crate::script_modules::name(module.subject)));
                        }
                        if let Some(script) = self.world.script_of(at) {
                            let mut script_stack: SVec<'_, Name> = SVec::new_in(self.alloc);
                            let mut script_seen: SSet<'_, Name> = SSet::new_in(self.alloc);
                            script_seen.insert(script);
                            script_stack.push(script);
                            while let Some(s) = script_stack.pop() {
                                children.push(Node::Aux(s));
                                if let Some(module) = self.world.script_module_for_run(s) {
                                    children.push(Node::Aux(crate::script_modules::name(module.subject)));
                                }
                                if let Some(run) = self.world.script_run(s.subject) {
                                    for producer in run.producers() {
                                        let producer = Name::new(Kind::Script, blaze_ids::ContentId(producer));
                                        if script_seen.insert(producer) {
                                            script_stack.push(producer);
                                        }
                                    }
                                }
                            }
                        }
                    }
                    let forbid_sig = !is_strict && list.member(at);
                    for &(id, saw) in reads.iter() {
                        match id.of.kind {
                            Kind::Units | Kind::UnitGraph | Kind::Fetch => {
                                if !self.unit_stands(id.of)? {
                                    return Ok(false);
                                }
                            }
                            Kind::FileItems => {
                                if !self.file_cell_stands(id.of, id.cell, saw, forbid_sig)? {
                                    return Ok(false);
                                }
                            }
                            Kind::Given => {
                                if self.given_answers.get(&id.of).copied() != Some(saw) {
                                    return Ok(false);
                                }
                            }
                            Kind::Script | Kind::MacroModule => children.push(Node::Aux(id.of)),
                            Kind::CrateScope => {
                                let Some(dep_at) = self.world.crate_at(id.of.subject) else { return Ok(false) };
                                children.push(Node::Crate(dep_at));
                            }
                            _ => return Ok(false),
                        }
                    }
                    // Also validate all graph edges `NamesStage::plan` traverses (`deps` + sysroot)
                    // for out-of-scope crates so `names_scoped` is closed under graph dependencies.
                    if !is_strict {
                        let toolchain = list.toolchain(at);
                        let sysroot = list.sysroot().into_iter().flatten().filter(move |&g| !toolchain && g != at);
                        for dep in list.deps(at).chain(sysroot) {
                            children.push(Node::Crate(dep));
                        }
                    }
                    Ok(true)
                }
            }
        }

        fn crate_stands(&mut self, root: usize) -> Result<bool, CliError> {
            let mut stack: SVec<'a, (Node, bool)> = SVec::new_in(self.alloc);
            let mut children: SVec<'a, Node> = SVec::new_in(self.alloc);
            stack.push((Node::Crate(root), false));
            while let Some((node, finish)) = stack.pop() {
                if finish {
                    self.set_node_state(node, 2);
                    continue;
                }
                match self.node_state(node) {
                    2 => continue,
                    1 | 3 => {
                        for &(anc, is_finish) in stack.iter() {
                            if is_finish && self.node_state(anc) == 1 {
                                self.set_node_state(anc, 3);
                            }
                        }
                        return Ok(false);
                    }
                    _ => {}
                }
                children.clear();
                if !self.expand_node(node, &mut children)? {
                    self.set_node_state(node, 3);
                    for &(anc, is_finish) in stack.iter() {
                        if is_finish && self.node_state(anc) == 1 {
                            self.set_node_state(anc, 3);
                        }
                    }
                    return Ok(false);
                }
                self.set_node_state(node, 1);
                stack.push((node, true));
                for &child in children.iter() {
                    if self.node_state(child) != 2 {
                        stack.push((child, false));
                    }
                }
            }
            Ok(self.node_state(Node::Crate(root)) == 2)
        }
    }

    let mut checker = Checker {
        scoped,
        world,
        discovered,
        outlined,
        stored,
        start,
        tools,
        sig_finding_files: &sig_finding_files,
        crate_sources: &crate_sources,
        script_sources: &script_sources,
        module_sources: &module_sources,
        given_answers: &given_answers,
        changed_slots: &changed_slots,
        has_followed,
        crate_state: &mut crate_state,
        aux_state: &mut aux_state,
        edited_defines: &mut edited_defines,
        alloc,
    };

    let mut accepted: SVec<'_, usize> = SVec::new_in(alloc);
    for &u in candidates.iter() {
        if checker.crate_stands(u)? {
            accepted.push(u);
        }
    }
    if accepted.is_empty() {
        return Ok(None);
    }
    let mut allowed: SVec<'_, bool> = SVec::with_capacity_in(n, alloc);
    allowed.extend_from_slice(scoped.allowed_slice());
    let mut stack: SVec<'_, usize> = SVec::new_in(alloc);
    for &u in accepted.iter() {
        if let Some(slot) = allowed.get_mut(u)
            && !*slot
        {
            *slot = true;
            stack.push(u);
        }
    }
    while let Some(at) = stack.pop() {
        let toolchain = list.toolchain(at);
        let sysroot = list.sysroot().into_iter().flatten().filter(move |&g| !toolchain && g != at);
        for dep in list.deps(at).chain(sysroot) {
            if let Some(slot) = allowed.get_mut(dep)
                && !*slot
            {
                *slot = true;
                stack.push(dep);
            }
        }
    }
    Ok(Some(ScopedUnits::from_allowed(allowed.as_slice(), heap_alloc)))
}

/// How [`check_and_open`] configures the check and standing answer for its caller.
enum OpenMode<'a> {
    Start { quiet_when_clean: bool, scope: StartScope<'a> },
    Ci { apply_fixes: bool },
}

/// The engine's check of the checkout, its answer printed to `out` (stderr for `run`, whose
/// stdout is its program's), then `start` over what it stored ([`Standing`]); the store's one
/// commit after the start returns. `flags` are the command's, parsed by its caller (main.rs:
/// `test`'s `-p` packages are collected there).
///
/// The contract's shape returns `Standing`; it is handed to `start` instead, because the store
/// borrows the lent store opened here and the answer borrows both (a returned value would
/// refer to itself). COST: the check's, then one pointer get, one root get and the snapshot.
#[expect(clippy::too_many_arguments, reason = "the start's edge: each argument one specific capability")]
pub(crate) fn check_for_start<R>(
    cx: &Cx,
    args: Option<&bstd::args::Args>,
    fs: &bstd::fs::Fs,
    env: Option<&bstd::env::Env>,
    net: Option<&bstd::net::Net>,
    host: &bstd::host::Host,
    rng: &mut bstd::rng::Rng,
    out: &Out,
    err: &Out,
    phases: &mut Phases,
    heap: &'static blaze_own::Heap,
    flags: &crate::Flags<'_>,
    quiet_when_clean: bool,
    scope: StartScope<'_>,
    live: Option<&(dyn blaze_screen::Watch + Sync)>,
    shared_store: Option<&mut Option<crate::store::Opened>>,
    start: impl for<'r, 'm> FnOnce(Standing<'r, 'm>, &mut Phases, &mut bstd::rng::Rng) -> Result<R, CliError>,
) -> Result<R, CliError> {
    check_and_open(
        cx, args, fs, env, net, host, rng, out, err, phases, heap, flags,
        OpenMode::Start { quiet_when_clean, scope },
        live,
        shared_store,
        |ci, phases, rng| {
            let standing = ci.standing.ok_or(EngineCheckError::StartNoGraph)?;
            start(standing, phases, rng)
        },
    )
}

/// Run the engine check for `blaze ci` (quiet, structured `Shown::listed` populated even on
/// certificate hits, optional safe `--fix` pre-pass), then hand [`CiContext`] to `then` with
/// `Standing` ready for `blaze test` and commit the store once afterward.
#[expect(clippy::too_many_arguments, reason = "the CI command's edge: each argument one specific capability")]
pub(crate) fn check_for_ci<R>(
    cx: &Cx,
    args: Option<&bstd::args::Args>,
    fs: &bstd::fs::Fs,
    env: Option<&bstd::env::Env>,
    net: Option<&bstd::net::Net>,
    host: &bstd::host::Host,
    rng: &mut bstd::rng::Rng,
    out: &Out,
    err: &Out,
    phases: &mut Phases,
    heap: &'static blaze_own::Heap,
    flags: &crate::Flags<'_>,
    apply_fixes: bool,
    then: impl for<'r, 'm, 'f> FnOnce(CiContext<'r, 'm, 'f>, &mut Phases, &mut bstd::rng::Rng) -> Result<R, CliError>,
) -> Result<R, CliError> {
    check_and_open(
        cx, args, fs, env, net, host, rng, out, err, phases, heap, flags,
        OpenMode::Ci { apply_fixes },
        None,
        None,
        then,
    )
}

/// Opens an absolute directory path through `bstd::fs::Fs::home` without ambient `std::fs`.
fn open_abs_dir(cx: &Cx, fs: &bstd::fs::Fs, abs: &str) -> Result<Dir<ReadWrite>, CliError> {
    let trimmed = abs.trim_end_matches('/');
    let Some((parent, leaf)) = trimmed.rsplit_once('/') else {
        return Err(CliError::Text { what: "pinned JIT checkout path is not absolute" });
    };
    let parent = if parent.is_empty() { "/" } else { parent };
    if leaf.is_empty() || leaf == "." || leaf == ".." {
        return Err(CliError::Text { what: "pinned JIT checkout path has invalid final segment" });
    }
    let rel = Path::new(leaf)?;
    fs.home(cx, parent, &rel).map_err(|why| {
        CliError::Store(crate::store::StoreFailure::Home(why))
    })
}

/// Seeds `probes` with the dependency-probe identity tag that produced a pinned JIT certificate
/// (`cert`), checking the checkout pointer's `LeafKind::DepProbes` leaf first (when the pointer
/// still names `cert`) and falling back to any `Kind::MacroModule` record's 64-byte probe payload
/// stored inside `stood_root` (so pinned launches stay pinned to `cert`'s probe identity even after
/// subsequent workspace edits advance the checkout pointer). Zero probe I/O on workspaces with no
/// probe-dependent `MacroModule`s.
#[expect(clippy::too_many_arguments, reason = "pinned certificate probe seeding over cx, store, stored, root, cert, checkout, scope, probes, and frame")]
pub(crate) fn seed_pinned_dep_probes<D: blaze_core::Driver, S: crate::store::Sharing>(
    cx: &Cx,
    store: &mut crate::store::CommandStore<'_, '_, D, S>,
    stored: &crate::engine_answer::Stored<'_>,
    stood_root: &blaze_engine::pages::Root<'_>,
    cert: blaze_ids::ContentId,
    checkout: &str,
    scope: CheckScope<'_>,
    probes: &crate::scripts::SharedCommandProbes,
    frame: &Frame,
) -> Result<Option<crate::native_module_compile::Hex64>, CliError> {
    let scoped_root = crate::engine_answer::scoped_root_name(checkout, scope, frame);
    let whole_root = crate::engine_answer::root_name(checkout, frame);
    let roots: [&str; 2] = [scoped_root.as_str(), whole_root.as_str()];
    for (idx, root_name) in roots.iter().enumerate() {
        if idx == 1 && *root_name == scoped_root.as_str() {
            continue;
        }
        if let Some(Ok(ptr)) = crate::engine_answer::load_pointer(cx, store, root_name)?
            && ptr.root.0 == cert
        {
            for i in 0..ptr.leaves.len() {
                let leaf = ptr.leaves.row(i);
                if leaf.kind == sweep::LeafKind::DepProbes {
                    let hex = crate::native_module_compile::Hex64::from_bytes(leaf.id.0);
                    probes.publish_checked_dep_probe_hex(hex);
                    return Ok(Some(hex));
                }
            }
        }
    }
    for &name in stood_root.files.keys() {
        if name.kind != Kind::MacroModule {
            continue;
        }
        let Some(header) = stored.header(name).map_err(crate::engine_answer::page_error)? else {
            return Err(EngineCheckError::PinnedProbe { name, why: PinnedProbeWhy::HeaderMissing }
            .into());
        };
        if header.facts.failed {
            continue;
        }
        let Some(rec_key) = header.record else {
            return Err(EngineCheckError::PinnedProbe { name, why: PinnedProbeWhy::NoRecordKey }
            .into());
        };
        let Some(held) = store.get(cx, rec_key)? else {
            return Err(EngineCheckError::PinnedProbe { name, why: PinnedProbeWhy::RecordMissing }
            .into());
        };
        let Ok(blaze_drive::record::Stored::Whole(view)) = blaze_drive::record::open(held.bytes) else {
            return Err(EngineCheckError::PinnedProbe { name, why: PinnedProbeWhy::RecordMalformed }
            .into());
        };
        if view.name != name {
            return Err(EngineCheckError::PinnedProbe { name, why: PinnedProbeWhy::RecordNamesOther }
            .into());
        }
        if view.payload.is_empty() {
            continue;
        }
        let Some(hex) = crate::native_module_compile::Hex64::from_hex_bytes(view.payload) else {
            return Err(EngineCheckError::PinnedProbe { name, why: PinnedProbeWhy::PayloadMalformed }
            .into());
        };
        probes.publish_checked_dep_probe_hex(hex);
        return Ok(Some(hex));
    }
    Ok(None)
}

/// Publishes (or clears when `None`) the verified dependency-probe identity snapshot captured
/// during a certificate sweep into `command_probes` right before returning a certificate hit.
pub(crate) fn apply_cert_dep_probe_snapshot(
    command_probes: &crate::scripts::SharedCommandProbes,
    cert_hex: Option<crate::native_module_compile::Hex64>,
) {
    match cert_hex {
        Some(hex) => command_probes.publish_checked_dep_probe_hex(hex),
        None => command_probes.clear_checked_dep_probe_hex(),
    }
}

/// Prefix for CAS GC roots pinning a `--jit` binary's checked answer: `jit.<16-hex(cert)>`.
fn jit_cert_root_prefix<'f>(cert: blaze_ids::ContentId, frame: &'f Frame) -> bstd::mem::String<&'f Frame> {
    bstd::mem::format_in!(frame, "jit.{}", blaze_hex::Hex(&cert.0[..8]))
}

/// Copies a named CAS root record (`src_name`) under a new root name (`dst_name`) with
/// `ROOT_LIFE_NS`, preserving `IndexedRoot` (`root_through`) vs direct `Root` (`root_for`).
/// Returns `Ok(false)` when `src_name` does not exist in `lent`.
fn copy_named_cas_root(
    lent: &crate::store::CommandLent,
    src_name: &str,
    dst_name: &str,
    frame: &Frame,
) -> Result<bool, CliError> {
    let Some(root_key) = lent.root_named(src_name) else {
        return Ok(false);
    };
    let Some(held) = lent.get(&root_key).map_err(crate::store::PlaceError::from)? else {
        return Err(CliError::Text { what: "a named CAS root record is missing while pinning JIT cert roots" });
    };
    if held.bytes.len() % 32 != 0 {
        return Err(CliError::Text { what: "a named CAS root record is not whole 32-byte keys" });
    }
    let count = held.bytes.len() / 32;
    let mut keys: Vec<blaze_cas::Key, &Frame> = Vec::with_capacity_in(count, frame);
    for chunk in held.bytes.chunks_exact(32) {
        let mut raw = [0u8; 32];
        raw.copy_from_slice(chunk);
        keys.push(blaze_cas::Key(blaze_ids::ContentId(raw)));
    }
    if blaze_keyed::kind::reach_of(held.tag) == blaze_keyed::kind::TagReach::Indexes {
        lent.root_through(dst_name, keys.as_slice(), blaze_cas::plain::ROOT_LIFE_NS)
            .map_err(crate::store::PlaceError::from)?;
    } else {
        lent.root_for(dst_name, keys.as_slice(), blaze_cas::plain::ROOT_LIFE_NS)
            .map_err(crate::store::PlaceError::from)?;
    }
    Ok(true)
}

/// Pins `cert`'s `.answer` and `.reach*` CAS roots under `jit.<16-hex(cert)>.{answer,reach*}`
/// with `ROOT_LIFE_NS` so `blaze gc` can never sweep `UnitGraph`, pages, or task records out
/// from under a built `--jit` binary even if the checkout later advances to a newer answer.
pub(crate) fn pin_jit_cert_roots(
    lent: &crate::store::CommandLent,
    answer_root: Option<&str>,
    cert: blaze_ids::ContentId,
    frame: &bstd::mem::Frame,
) -> Result<(), CliError> {
    let prefix = jit_cert_root_prefix(cert, frame);
    let answer_dst = bstd::mem::format_in!(frame, "{}.{}", prefix.as_str(), crate::engine_answer::ANSWER_ROOT);
    let reach_dst = bstd::mem::format_in!(frame, "{}.{}", prefix.as_str(), crate::engine_answer::REACH_ROOT);
    let mut pinned_answer = false;
    if let Some(src_root) = answer_root {
        let answer_src = bstd::mem::format_in!(frame, "{src_root}.{}", crate::engine_answer::ANSWER_ROOT);
        pinned_answer = copy_named_cas_root(lent, answer_src.as_str(), answer_dst.as_str(), frame)?;
        let reach_src = bstd::mem::format_in!(frame, "{src_root}.{}", crate::engine_answer::REACH_ROOT);
        let copied_unsharded = copy_named_cas_root(lent, reach_src.as_str(), reach_dst.as_str(), frame)?;
        if !copied_unsharded {
            let delta_src = bstd::mem::format_in!(frame, "{src_root}.{}.delta", crate::engine_answer::REACH_ROOT);
            let delta_dst = bstd::mem::format_in!(frame, "{}.{}.delta", prefix.as_str(), crate::engine_answer::REACH_ROOT);
            let _ = copy_named_cas_root(lent, delta_src.as_str(), delta_dst.as_str(), frame)?;
            for shard in 0..crate::engine_answer::REACH_SHARDS_MOST {
                let shard_src = bstd::mem::format_in!(frame, "{src_root}.{}.{shard:02x}", crate::engine_answer::REACH_ROOT);
                if lent.root_named(shard_src.as_str()).is_some() {
                    let shard_dst = bstd::mem::format_in!(frame, "{}.{}.{shard:02x}", prefix.as_str(), crate::engine_answer::REACH_ROOT);
                    let _ = copy_named_cas_root(lent, shard_src.as_str(), shard_dst.as_str(), frame)?;
                }
            }
        }
    } else {
        renew_jit_cert_roots(lent, cert, frame);
        pinned_answer = lent.root_named(answer_dst.as_str()).is_some();
    }
    if !pinned_answer {
        lent.root_for(answer_dst.as_str(), &[blaze_cas::Key(cert)], blaze_cas::plain::ROOT_LIFE_NS)
            .map_err(crate::store::PlaceError::from)?;
    }
    // Pin the bare `jit.<16-hex(cert)>` fate-group head root alongside `.answer` and `.reach*`
    // so `blaze-cas` `fate_head` groups the entire pinned cert answer as one atomic eviction unit
    // and S3-FIFO/LRU can never evict individual `.reach.<shard>` roots out from under `.answer`.
    lent.root_for(prefix.as_str(), &[blaze_cas::Key(cert)], blaze_cas::plain::ROOT_LIFE_NS)
        .map_err(crate::store::PlaceError::from)?;
    Ok(())
}

/// Renews `jit.<16-hex(cert)>` and `jit.<16-hex(cert)>.{answer,reach*}` root leases in O(1) at
/// exit of `open_pinned_standing`.
fn renew_jit_cert_roots(lent: &crate::store::CommandLent, cert: blaze_ids::ContentId, frame: &Frame) {
    let prefix = jit_cert_root_prefix(cert, frame);
    lent.renew_root(prefix.as_str(), blaze_cas::plain::ROOT_LIFE_NS);
    let answer_name = bstd::mem::format_in!(frame, "{}.{}", prefix.as_str(), crate::engine_answer::ANSWER_ROOT);
    let _ = lent.renew_root(answer_name.as_str(), blaze_cas::plain::ROOT_LIFE_NS);
    let reach_name = bstd::mem::format_in!(frame, "{}.{}", prefix.as_str(), crate::engine_answer::REACH_ROOT);
    if lent.renew_root(reach_name.as_str(), blaze_cas::plain::ROOT_LIFE_NS).is_live() {
        return;
    }
    let delta_name = bstd::mem::format_in!(frame, "{}.{}.delta", prefix.as_str(), crate::engine_answer::REACH_ROOT);
    let _ = lent.renew_root(delta_name.as_str(), blaze_cas::plain::ROOT_LIFE_NS);
    for shard in 0..crate::engine_answer::REACH_SHARDS_MOST {
        let shard_name = bstd::mem::format_in!(frame, "{}.{}.{shard:02x}", prefix.as_str(), crate::engine_answer::REACH_ROOT);
        let _ = lent.renew_root(shard_name.as_str(), blaze_cas::plain::ROOT_LIFE_NS);
    }
}

/// Opens a pinned engine answer `Standing` directly from `cert` (`standing.root`) in `store_home`
/// for `blaze jit-exec` — ZERO workspace stat sweep, ZERO file hashing, and ZERO re-checking.
/// Commits the store cleanly after `start` returns (including updated `start_list`, compiled
/// `CodeRecord`s, and persisted `BPG1` PGO profile).
#[expect(clippy::too_many_arguments, reason = "pinned JIT execution edge: each argument one capability or manifest field")]
pub(crate) fn open_pinned_standing<R>(
    cx: &Cx,
    fs: &bstd::fs::Fs,
    env: Option<&bstd::env::Env>,
    host: &bstd::host::Host,
    rng: &mut bstd::rng::Rng,
    err: &Out,
    phases: &mut Phases,
    heap: &'static blaze_own::Heap,
    checkout_abs: &str,
    store_home: &str,
    manifest_cargo_home: Option<&str>,
    manifest_sdk_root: Option<&str>,
    reflect_patches: blaze_proc_macro::hook::ComptimePatch,
    cert: blaze_ids::ContentId,
    toolchain: blaze_toolchain::ToolchainId,
    scope: CheckScope<'_>,
    picked: crate::run_package::Program<'_>,
    start: impl for<'r, 'm> FnOnce(Standing<'r, 'm>, &mut Phases, &mut bstd::rng::Rng) -> Result<R, CliError>,
) -> Result<R, CliError> {
    let request = request_frame()?;
    let frame = &request;
    let var = |name: &str| -> Result<Option<&str>, CliError> { crate::env_var(env, name) };
    let root = open_abs_dir(cx, fs, checkout_abs)?;
    let cores = u32::try_from(host.cores().get()).unwrap_or(u32::MAX);
    let workers = NonZeroU32::new(cores).unwrap_or(NonZeroU32::MIN);
    let producers = crate::producers::table_with_reflect_patches(host.build_id()?.as_bytes(), reflect_patches);
    let cargo_home_buf = match manifest_cargo_home {
        Some(c) => Some(bstd::mem::format_in!(frame, "{c}")),
        None => Some(bstd::mem::format_in!(frame, "{}/.cargo", store_home.trim_end_matches('/'))),
    };
    // The running blaze's own folder, as the host names its file (bstd `Host::exe`).
    let exe_dir = match host.exe() {
        Err(missing) => Err(crate::fetch::ExeDirWhy::Unknown(missing)),
        Ok(exe) => match exe.rsplit_once('/') {
            Some(("", _)) => Ok(bstd::mem::format_in!(frame, "/")),
            Some((dir, _)) => Ok(bstd::mem::format_in!(frame, "{dir}")),
            None => Err(crate::fetch::ExeDirWhy::NotUtf8),
        },
    };
    let sdkroot = manifest_sdk_root.or(var("SDKROOT")?);
    let xcrun_env = crate::sdk::XcrunEnv {
        path: var("PATH")?,
        developer_dir: var("DEVELOPER_DIR")?,
        home: Some(store_home),
        toolchains: var("TOOLCHAINS")?,
    };
    let async_sdk = crate::sdk::AsyncSdk::start(
        cx,
        None,
        sdkroot,
        xcrun_env,
        crate::sdk::SHIPPED,
        phases.clock().wall().as_ns(),
        heap,
        frame,
    );
    let linux_sysroot_env = crate::sdk::LinuxSysrootEnv {
        path: var("PATH")?,
        nix_cflags_compile: var("NIX_CFLAGS_COMPILE")?,
        nix_ldflags: var("NIX_LDFLAGS")?,
    };
    let cert_file = var("SSL_CERT_FILE")?;
    let cert_dir = var("SSL_CERT_DIR")?;
    let shelf_mode = if cx.is_simulated() {
        blaze_proc_macro::clang_shelf::ShelfMode::Offline
    } else {
        blaze_proc_macro::clang_shelf::ShelfMode::Online
    };
    let pinned_target = crate::graph::TargetTriple::host().unwrap_or(crate::graph::TargetTriple::Aarch64AppleDarwin);
    let darwin_sysroot_env = var("BLAZE_SYSROOT_AARCH64_APPLE_DARWIN")?;
    let lazy_sdk = LazySdk {
        fs,
        sdkroot,
        xcrun_env,
        linux_sysroot_env,
        target: pinned_target,
        darwin_sysroot_env,
        home: Some(store_home),
        shelf_mode,
        tls: blaze_proc_macro::clang_shelf::TlsCertPlaces { cert_file, cert_dir },
        async_sdk,
        frame,
        heap,
        resolved: core::cell::OnceCell::new(),
        linux_sysroot: core::cell::OnceCell::new(),
        linux_sysroot_id: core::cell::OnceCell::new(),
    };
    let sdk = Err(blaze_apple_sdk::SdkRefused::Neither { xcrun: blaze_apple_sdk::XcrunFailed::NotMacos });
    let served = crate::engine_script_reads::Served::at_edge(cx.is_simulated(), checkout_abs, frame)
        .map_err(EngineCheckError::ServedRoot)?;
    let max_store_bytes = None;
    let place = Place {
        checkout: served.root_text().unwrap_or(checkout_abs),
        served,
        cert_file,
        cert_dir,
        rustflags: blaze_manifest::rustflags::RustflagsEnv::default(),
        home: Some(store_home),
        blaze_home: None,
        max_store_bytes,
        cargo_home: cargo_home_buf.as_ref().map(|c| c.as_str()),
        start: served.root_text().or(Some(checkout_abs)),
        sdk,
        linux_sysroot: Ok(None),
        exe_dir: exe_dir.as_ref().map(|dir| dir.as_str()).map_err(|why| *why),
        lan_peer: crate::fetch::LanPeerConfig::from_env(var("BLAZE_NO_LAN_PEER")?),
        shelf_mode,
        target: pinned_target,
        target_given: false,
        target_sysroot_env: None,
        darwin_sysroot_env,
    };
    let opened = crate::store::open_for_command(
        cx,
        fs,
        host,
        rng,
        place.home_root(),
        max_store_bytes,
        &root,
        place.checkout,
        phases.clock(),
        err,
        heap,
    )?;
    phases.mark_cx(cx, "pinned_store_open", frame);
    let erased = blaze_own::Erased::new(frame);
    let mut store = crate::store::CommandStore::new(cx, &opened.lent, false, opened.open_ns, None, phases.clock().clone(), err, erased.handle())?;
    let request_mem = crate::engine_phase_mem::RequestMem::new()?;
    let alloc = request_mem.shared();
    let stood_root = match crate::engine_answer::open_root(cx, &mut store, blaze_drive::Key(cert), alloc)? {
        Ok(stood_root) => stood_root,
        Err(why) => return Err(EngineCheckError::StartNoAnswer { why: Some(why) }.into()),
    };
    crate::store::Store::map_all(&mut store, cx)?;
    phases.mark_cx(cx, "pinned_open_root", frame);
    let snapshot = store.snapshot_in(alloc)?;
    let headers = blaze_engine::pages::Headers::Absent { since: blaze_engine::Gen(0) };
    let stored = crate::engine_answer::Stored::new(&stood_root, &snapshot, &headers, blaze_engine::pages::Check::Store, alloc);
    let rows = stored.answer();
    let impl_shelf = crate::engine_shelf_pages::StoredShelf::new(&stored, heap);
    let refused: core::cell::Cell<Option<(Name, blaze_engine::last::LastError)>> = core::cell::Cell::new(None);
    let input = |name: Name| -> Option<blaze_drive::Input> {
        let records: &dyn crate::engine_run_answer::Records = &stored;
        let at = match records.record(name) {
            Ok(at) => at?,
            Err(why) => {
                refused.set(Some((name, blaze_engine::last::LastError::Pages(why))));
                return None;
            }
        };
        match rows.row_facts(name) {
            Ok(Some(row)) if !row.failed => Some(blaze_drive::Input { name, at, out: row.out }),
            Ok(_) => None,
            Err(why) => {
                refused.set(Some((name, why)));
                None
            }
        }
    };
    let Some(graph) = input(Name::unit_graph()) else {
        if let Some((name, why)) = refused.get() {
            return Err(EngineCheckError::StartPage { name, why }.into());
        }
        return Err(EngineCheckError::StartNoGraph.into());
    };
    if let Some((name, why)) = refused.get() {
        return Err(EngineCheckError::StartPage { name, why }.into());
    }
    let sdk_resolver = |cx: &Cx, home_dir: Option<&Dir<ReadWrite>>, wall_ns: u64| {
        lazy_sdk.resolve_on_demand(cx, home_dir, wall_ns)
    };
    let linux_sysroot_resolver = || lazy_sdk.resolve_linux_sysroot();
    let command_probes = crate::scripts::SharedCommandProbes::new();
    let _ = seed_pinned_dep_probes(
        cx,
        &mut store,
        &stored,
        &stood_root,
        cert,
        place.checkout,
        scope,
        &command_probes,
        frame,
    )?;
    let standing = Standing {
        reflect_patches,
        root: cert,
        answer_root: None,
        store: &mut store,
        lent: &opened.lent,
        rows: &rows,
        records: &stored,
        graph,
        names: &input,
        errors: 0,
        failures: 0,
        status: Status::OK,
        checkout: &root,
        place,
        toolchain,
        tools: crate::home::tools(&producers, crate::lints::Lints::NONE.rules),
        producers: &producers,
        workers,
        err,
        heap,
        frame,
        native: crate::engine_native::NativeAsk {
            producer: producers.get::<blaze_ids::producer::Native>(),
            home: place.home,
            words: frame,
            fs: fs.clone(),
            shelf_mode: place.shelf_mode,
            tls: blaze_proc_macro::clang_shelf::TlsCertPlaces {
                cert_file: place.cert_file,
                cert_dir: place.cert_dir,
            },
        },
        member: "",
        scope,
        picked: Some(picked),
        test_packages: None,
        sdk_resolver: &sdk_resolver,
        linux_sysroot_resolver: &linux_sysroot_resolver,
        home_dir: Some(opened.home.dir()),
        env_secret: opened.env_secret,
        probes: &command_probes,
        impl_shelf: &impl_shelf,
        target: place.target,
        is_remote: false,
        lazy_dep_bodies: matches!(scope, CheckScope::Bin { .. }),
        defer_target_bodies: false,
        eager_target_bodies_skipped: 0,
    };
    let started = start(standing, phases, rng);
    if let Some(fault) = impl_shelf.fault() {
        if let Err(error) = started {
            bstd::error::ignored(error, Ignore::AfterFailure);
        }
        return Err(EngineCheckError::StoredShelf(fault).into());
    }
    if let Some((name, why)) = refused.get() {
        // The refused page is the cause returned: the start ran without its input, so its own
        // failure came of the refusal (an early return here dropped it unread).
        if let Err(error) = started {
            bstd::error::ignored(error, Ignore::AfterFailure);
        }
        return Err(EngineCheckError::StartPage { name, why }.into());
    }
    let started = started?;
    renew_jit_cert_roots(&opened.lent, cert, frame);
    crate::store::Store::after_answer(&mut store, cx, &mut blaze_drive::profile::Profile::default())?;
    drop(rows);
    drop(impl_shelf);
    drop(stored);
    drop(snapshot);
    drop(store);
    crate::store::after_answer_printed_with(
        cx,
        opened.lent,
        &opened.home,
        false,
        crate::store::StoreTeardown::ForgetForExit,
        phases.clock(),
        err,
    )?;
    Ok(started)
}

/// Verifies that `path`'s `LeafKind::Manifest` row in `leaves` is present, settled, and matches
/// today's on-disk `stat` stamp (1 syscall, 0 directory listings).
fn manifest_stamp_matches(
    cx: &Cx,
    root: &Dir<ReadWrite>,
    stamps: &FromMeta,
    leaves: &crate::sweep::Leaves<'_>,
    path: &str,
) -> Result<bool, CliError> {
    let mut found: Option<crate::sweep::Stamp> = None;
    for i in 0..leaves.len() {
        let row = leaves.row(i);
        if row.kind == crate::sweep::LeafKind::Manifest && !row.absent() && leaves.path(i) == path {
            found = row.stamp;
            break;
        }
    }
    let Some(saved) = found else { return Ok(false) };
    if !saved.settled(stamps.swept_at_ns(), stamps.granularity_ns()) {
        return Ok(false);
    }
    let Some(meta) = root.stat(cx, &Path::new(path)?)? else { return Ok(false) };
    if meta.dir {
        return Ok(false);
    }
    Ok(stamps.stamp(path, &meta) == Some(saved))
}

/// Verifies every non-absent `LeafKind::Manifest` row in `leaves` still matches its settled stamp.
fn all_manifest_stamps_match(
    cx: &Cx,
    root: &Dir<ReadWrite>,
    stamps: &FromMeta,
    leaves: &crate::sweep::Leaves<'_>,
) -> Result<bool, CliError> {
    for i in 0..leaves.len() {
        let row = leaves.row(i);
        if row.kind != crate::sweep::LeafKind::Manifest {
            continue;
        }
        let path = leaves.path(i);
        if row.absent() {
            if root.stat(cx, &Path::new(path)?)?.is_some() {
                return Ok(false);
            }
            continue;
        }
        let Some(saved) = row.stamp else { return Ok(false) };
        if !saved.settled(stamps.swept_at_ns(), stamps.granularity_ns()) {
            return Ok(false);
        }
        let Some(meta) = root.stat(cx, &Path::new(path)?)? else { return Ok(false) };
        if meta.dir || stamps.stamp(path, &meta) != Some(saved) {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Extracts every workspace member package name (sorted, deduplicated) directly from the
/// standing `UnitGraph`'s `CrateList` without walking the filesystem.
fn all_member_packages_from_graph<'f, D: blaze_core::Driver, S: crate::store::Sharing>(
    cx: &Cx,
    store: &mut crate::store::CommandStore<'_, '_, D, S>,
    graph: blaze_drive::Input,
    frame: &'f Frame,
) -> Result<Option<&'f [&'f str]>, CliError> {
    let Ok((_view, sections)) = crate::engine_units::stored_graph_at(cx, store, graph.at)? else {
        return Ok(None);
    };
    let Ok(Some(list)) = sections.crates() else {
        return Ok(None);
    };
    let mut packages: Vec<&'f str, &'f Frame> = Vec::new_in(frame);
    for at in 0..list.len() {
        if list.member(at) {
            let pkg = list.package(at);
            if !pkg.is_empty() {
                packages.push(frame.alloc_str(pkg));
            }
        }
    }
    packages.sort_unstable();
    packages.dedup();
    Ok(Some(packages.into_bump_slice()))
}

/// Warm-store fast path for `blaze test` selection (`RootPackage` workspaces like ripgrep,
/// explicit `-p <pkg>`, and subdir `blaze test <member>`): resolves `(CheckScope, packages)`
/// directly from a standing stored answer's `CrateList` after checking manifest stamps, skipping
/// `run_package::test_selection()` (`with_layout()` / `getattrlistbulk` / member manifest reads).
/// Returns `Ok(None)` when cold, when `--bin` is requested, when `default-members` applies, when
/// a manifest moved, or when a requested package/member is absent (falling back to full layout
/// selection for exact diagnostics).
#[expect(clippy::too_many_arguments, reason = "warm test selection takes checkout handles and store")]
fn try_test_selection_from_stored<'f>(
    cx: &Cx,
    root: &Dir<ReadWrite>,
    opened: &crate::store::Opened,
    checkout: &str,
    select: crate::run_package::Select<'_>,
    fast: &crate::run_package::FastTestSelection<'f>,
    clock: &bstd::clock::Clock,
    heap: &'static blaze_own::Heap,
    frame: &'f Frame,
) -> Result<Option<(CheckScope<'f>, &'f [&'f str])>, CliError> {
    if select.bin.is_some() {
        return Ok(None);
    }
    let has_root_pkg = matches!(fast, FastTestSelection::RootPackage(_));
    if !has_root_pkg && select.test_packages.is_empty() && select.member.is_empty() {
        return Ok(None);
    }
    let alloc = heap.shared();
    let stamps = FromMeta::now(clock);
    // Prepare sorted, deduplicated candidate package list for `-p` or `RootPackage`.
    let mut asked_pkgs: Vec<&'f str, &'f Frame> = Vec::new_in(frame);
    match fast {
        FastTestSelection::RootPackage(pkg) => asked_pkgs.push(*pkg),
        _ if !select.test_packages.is_empty() => {
            for &p in select.test_packages {
                asked_pkgs.push(frame.alloc_str(p));
            }
            asked_pkgs.sort_unstable();
            asked_pkgs.dedup();
        }
        _ => {}
    }
    // Try scoped root first (when known), then whole-workspace root.
    let mut candidates: Vec<bstd::mem::String<&'f Frame>, &'f Frame> = Vec::new_in(frame);
    if !asked_pkgs.is_empty() {
        let scope = CheckScope::Test { packages: asked_pkgs.as_slice(), bin: None, bin_roots: &[] };
        candidates.push(crate::engine_answer::scoped_root_name(checkout, scope, frame));
    }
    candidates.push(crate::engine_answer::root_name(checkout, frame));

    for root_name in candidates.iter() {
        let Some(Ok(pointer)) = crate::engine_answer::load_pointer_from_lent(&opened.lent, root_name.as_str())? else {
            continue;
        };
        let root_manifest = crate::units::active_manifest_path(frame).unwrap_or("Cargo.toml");
        if !manifest_stamp_matches(cx, root, &stamps, &pointer.leaves, root_manifest)? {
            continue;
        }
        let Ok(root_dir) = crate::engine_answer::open_root_from_lent(&opened.lent, pointer.root, alloc)? else {
            continue;
        };
        let snapshot = opened.lent.snapshot_in(alloc).map_err(crate::store::PlaceError::Snapshot)?;
        let stored = crate::engine_answer::Stored::new(&root_dir, &snapshot, &pointer.headers, blaze_engine::pages::Check::Store, alloc);
        let Ok(Some(header)) = stored.header(Name::unit_graph()) else { continue };
        let Some(graph_key) = header.record else { continue };
        let Some(held_graph) = opened.lent.get(&blaze_cas::Key(graph_key.0)).map_err(crate::store::PlaceError::from)? else {
            continue;
        };
        let Ok(blaze_drive::record::Stored::Whole(view)) = blaze_drive::record::open(held_graph.bytes) else {
            continue;
        };
        let Ok(sections) = crate::graph_payload::sections(view.payload) else { continue };
        let Ok(Some(list)) = sections.crates() else { continue };
        let mut members: Vec<(&str, &str), &Frame> = Vec::new_in(frame);
        for at in 0..list.len() {
            if !list.member(at) {
                continue;
            }
            let pkg = list.package(at);
            if pkg.is_empty() {
                continue;
            }
            let dir = match list.env_facts(at).seen {
                blaze_scope::crate_env::SeenRoot::Member { dir } => dir,
                // Not a member's tree: a dependency (registry or git) has no member dir.
                blaze_scope::crate_env::SeenRoot::Package | blaze_scope::crate_env::SeenRoot::Git { .. } => continue,
            };
            members.push((pkg, dir));
        }
        members.sort_unstable();
        members.dedup();
        let total_members = members.len();
        if total_members == 0 {
            continue;
        }
        let mut selected: Vec<(&'f str, &str), &'f Frame> = Vec::new_in(frame);
        if !asked_pkgs.is_empty() {
            let mut all_found = true;
            for &pkg in asked_pkgs.iter() {
                match members.iter().find(|&&(name, _)| name == pkg) {
                    Some(&(_, dir)) => selected.push((pkg, dir)),
                    None => {
                        all_found = false;
                        break;
                    }
                }
            }
            if !all_found {
                return Ok(None);
            }
        } else if !select.member.is_empty() {
            let Some(&(pkg, dir)) = members.iter().find(|&&(_, dir)| dir == select.member) else {
                return Ok(None);
            };
            selected.push((frame.alloc_str(pkg), dir));
        } else {
            return Ok(None);
        }
        // Verify every selected member's Cargo.toml still matches its settled stamp.
        let mut all_selected_valid = true;
        for &(_, dir) in selected.iter() {
            if dir.is_empty() {
                continue;
            }
            let manifest = bstd::mem::format_in!(frame, "{dir}/Cargo.toml");
            if !manifest_stamp_matches(cx, root, &stamps, &pointer.leaves, manifest.as_str())? {
                all_selected_valid = false;
                break;
            }
        }
        if !all_selected_valid {
            return Ok(None);
        }
        let mut names: Vec<&'f str, &'f Frame> = Vec::with_capacity_in(selected.len(), frame);
        for &(pkg, _) in selected.iter() {
            names.push(pkg);
        }
        let packages: &'f [&'f str] = names.into_bump_slice();
        if packages.len() == total_members {
            // Selecting every member -> `CheckScope::Whole` only when all manifests match.
            if !all_manifest_stamps_match(cx, root, &stamps, &pointer.leaves)? {
                return Ok(None);
            }
            return Ok(Some((CheckScope::Whole, packages)));
        }
        return Ok(Some((CheckScope::Test { packages, bin: None, bin_roots: &[] }, packages)));
    }
    Ok(None)
}

/// Warm-store fast path for target-scoped `blaze test` (`--lib`, `--test <name>`, `--bin <name>`):
/// resolves `(CheckScope::Test, packages)` directly from a standing stored answer's `UnitGraph` +
/// `CrateList` after checking manifest, target-directory (`src`, `src/bin`, `tests`), and target
/// root file stamps, skipping full workspace `Layout` walks. Returns `Ok(None)` when cold, when a
/// manifest/directory stamp moved, when `default-members` applies, or when a requested target is
/// not found (falling through to [`resolve_test_target_selection`] for fresh discovery / exact
/// error reporting).
#[expect(clippy::too_many_arguments, reason = "warm target-scoped test selection takes checkout handles, store, and target filter")]
fn try_test_target_selection_from_stored<'f>(
    cx: &Cx,
    root: &Dir<ReadWrite>,
    opened: &crate::store::Opened,
    checkout: &str,
    select: crate::run_package::Select<'_>,
    filter: crate::test_args::TestTargetFilter<'_>,
    clock: &bstd::clock::Clock,
    heap: &'static blaze_own::Heap,
    frame: &'f Frame,
) -> Result<Option<(CheckScope<'f>, &'f [&'f str])>, CliError> {

    if filter.is_empty() {
        return Ok(None);
    }
    let alloc = heap.shared();
    let stamps = FromMeta::now(clock);

    let whole_root = crate::engine_answer::root_name(checkout, frame);
    let scoped_prefix = bstd::mem::format_in!(frame, "{}.s.", whole_root.as_str());
    let mut candidates: Vec<bstd::mem::String<&'f Frame>, &'f Frame> = Vec::new_in(frame);
    candidates.push(whole_root);
    let mut scoped_names: Vec<bstd::mem::String<&'f Frame>, &'f Frame> = Vec::new_in(frame);
    for (name, _) in opened.lent.roots() {
        if let Some(rest) = name.as_str().strip_prefix(scoped_prefix.as_str())
            && !rest.is_empty()
            && !rest.contains('.')
        {
            scoped_names.push(bstd::mem::format_in!(frame, "{}", name.as_str()));
        }
    }
    scoped_names.sort_unstable();
    for s in scoped_names.into_iter().take(8) {
        candidates.push(s);
    }

    for root_name in candidates.iter() {
        let Some(Ok(pointer)) = crate::engine_answer::load_pointer_from_lent(&opened.lent, root_name.as_str())? else {
            continue;
        };
        let root_manifest = crate::units::active_manifest_path(frame).unwrap_or("Cargo.toml");
        if !manifest_stamp_matches(cx, root, &stamps, &pointer.leaves, root_manifest)? {
            continue;
        }
        let Ok(root_dir) = crate::engine_answer::open_root_from_lent(&opened.lent, pointer.root, alloc)? else {
            continue;
        };
        let snapshot = opened.lent.snapshot_in(alloc).map_err(crate::store::PlaceError::Snapshot)?;
        let stored = crate::engine_answer::Stored::new(&root_dir, &snapshot, &pointer.headers, blaze_engine::pages::Check::Store, alloc);
        let Ok(Some(header)) = stored.header(Name::unit_graph()) else { continue };
        let Some(graph_key) = header.record else { continue };
        let Some(held_graph) = opened.lent.get(&blaze_cas::Key(graph_key.0)).map_err(crate::store::PlaceError::from)? else {
            continue;
        };
        let Ok(blaze_drive::record::Stored::Whole(view)) = blaze_drive::record::open(held_graph.bytes) else {
            continue;
        };
        let Ok(sections) = crate::graph_payload::sections(view.payload) else { continue };
        let Ok(Some(list)) = sections.crates() else { continue };
        let erased = blaze_own::Erased::new(frame);
        let Ok(units) = blaze_unit_graph::record::scan_units(sections.graph, erased.handle()) else {
            continue;
        };

        let mut members: Vec<(&str, &str), &Frame> = Vec::new_in(frame);
        for at in 0..list.len() {
            if !list.member(at) {
                continue;
            }
            let pkg = list.package(at);
            if pkg.is_empty() {
                continue;
            }
            let dir = match list.env_facts(at).seen {
                blaze_scope::crate_env::SeenRoot::Member { dir } => dir,
                blaze_scope::crate_env::SeenRoot::Package | blaze_scope::crate_env::SeenRoot::Git { .. } => continue,
            };
            members.push((pkg, dir));
        }
        members.sort_unstable();
        members.dedup();
        if members.is_empty() {
            continue;
        }

        // Resolve candidate packages with the same precedence as `run_package::test_selection`.
        let mut selected: Vec<(&str, &str), &Frame> = Vec::new_in(frame);
        let mut need_all_manifests = false;
        if !select.test_packages.is_empty() {
            for &pkg in select.test_packages {
                let Some(&found) = members.iter().find(|&&(p, _)| p == pkg) else {
                    return Ok(None);
                };
                if !selected.iter().any(|&(p, _)| p == found.0) {
                    selected.push(found);
                }
            }
        } else if !select.member.is_empty() {
            let Some(&found) = members.iter().find(|&&(_, d)| d == select.member) else {
                return Ok(None);
            };
            selected.push(found);
        } else if let Some(&root_member) = members.iter().find(|&&(_, d)| d.is_empty()) {
            // Real workspace with a root package: check root `Cargo.toml` for `default-members`.
            let mut root_bytes = bstd::mem::Bytes::new_in(frame, "warm target test root Cargo.toml");
            if root.read_all(cx, &Path::new(root_manifest)?, &mut root_bytes).is_err() {
                return Ok(None);
            }
            let Ok(root_text) = core::str::from_utf8(root_bytes.as_slice()) else {
                return Ok(None);
            };
            let Ok(has_defaults) = blaze_toml::Document::with_parsed(root_text, blaze_toml::Limits::CARGO, frame, |doc| {
                doc.root().get("workspace").and_then(|w| w.get("default-members")).is_some()
            }) else {
                return Ok(None);
            };
            if has_defaults {
                return Ok(None);
            }
            selected.push(root_member);
        } else {
            let mut root_bytes = bstd::mem::Bytes::new_in(frame, "warm target test virtual Cargo.toml");
            if root.read_all(cx, &Path::new(root_manifest)?, &mut root_bytes).is_err() {
                return Ok(None);
            }
            let Ok(root_text) = core::str::from_utf8(root_bytes.as_slice()) else {
                return Ok(None);
            };
            let Ok(has_defaults) = blaze_toml::Document::with_parsed(root_text, blaze_toml::Limits::CARGO, frame, |doc| {
                doc.root().get("workspace").and_then(|w| w.get("default-members")).is_some()
            }) else {
                return Ok(None);
            };
            if has_defaults {
                return Ok(None);
            }
            need_all_manifests = true;
            selected.extend(members.iter().copied());
        }
        if selected.is_empty() {
            return Ok(None);
        }

        // Match target units against `filter`.
        let mut matched_lib = false;
        let mut matched_tests: Vec<bool, &Frame> = Vec::from_elem_in(false, filter.tests.len(), frame);
        let mut matched_bins: Vec<bool, &Frame> = Vec::from_elem_in(false, filter.bins.len(), frame);
        let mut matched_pkgs: Vec<(&'f str, &str), &Frame> = Vec::new_in(frame);
        let mut matched_roots: Vec<&'f str, &'f Frame> = Vec::new_in(frame);

        for unit in units.iter() {
            if unit.for_host {
                continue;
            }
            let Some(&(_, dir)) = selected.iter().find(|&&(p, _)| p == unit.name) else {
                continue;
            };
            let hit = match unit.kind {
                ScannedKind::Test { bin: None } => {
                    if filter.lib || filter.doc {
                        matched_lib = true;
                        true
                    } else {
                        false
                    }
                }
                ScannedKind::Test { bin: Some(bin_name) } => {
                    let mut any = false;
                    for (idx, &asked) in filter.bins.iter().enumerate() {
                        if bin_name == asked {
                            if let Some(slot) = matched_bins.get_mut(idx) {
                                *slot = true;
                            }
                            any = true;
                        }
                    }
                    any
                }
                ScannedKind::IntegrationTest { name, test: true, required_features_met: true, .. } => {
                    let mut any = false;
                    for (idx, &asked) in filter.tests.iter().enumerate() {
                        if name == asked {
                            if let Some(slot) = matched_tests.get_mut(idx) {
                                *slot = true;
                            }
                            any = true;
                        }
                    }
                    any
                }
                _ => false,
            };
            if !hit {
                continue;
            }
            let rel_root: &'f str = if dir.is_empty() {
                frame.alloc_str(unit.root)
            } else {
                frame.alloc_str(bstd::mem::format_in!(frame, "{dir}/{}", unit.root).as_str())
            };
            matched_roots.push(rel_root);
            let pkg_str = frame.alloc_str(unit.name);
            if !matched_pkgs.iter().any(|&(p, _)| p == pkg_str) {
                matched_pkgs.push((pkg_str, dir));
            }
        }
        if ((filter.lib || filter.doc) && !matched_lib)
            || matched_tests.iter().any(|&ok| !ok)
            || matched_bins.iter().any(|&ok| !ok)
            || matched_roots.is_empty()
        {
            return Ok(None);
        }

        // Verify stamps for manifests, target discovery directories, and matched target roots.
        if need_all_manifests {
            if !all_manifest_stamps_match(cx, root, &stamps, &pointer.leaves)? {
                return Ok(None);
            }
        } else {
            for &(_, dir) in selected.iter() {
                if dir.is_empty() {
                    continue;
                }
                let manifest = bstd::mem::format_in!(frame, "{dir}/Cargo.toml");
                if !manifest_stamp_matches(cx, root, &stamps, &pointer.leaves, manifest.as_str())? {
                    return Ok(None);
                }
            }
        }
        for &(_, dir) in matched_pkgs.iter() {
            let check_dirs: [bstd::mem::String<&Frame>; 3] = if dir.is_empty() {
                [
                    bstd::mem::format_in!(frame, "src"),
                    bstd::mem::format_in!(frame, "src/bin"),
                    bstd::mem::format_in!(frame, "tests"),
                ]
            } else {
                [
                    bstd::mem::format_in!(frame, "{dir}/src"),
                    bstd::mem::format_in!(frame, "{dir}/src/bin"),
                    bstd::mem::format_in!(frame, "{dir}/tests"),
                ]
            };
            for sub in check_dirs.iter() {
                if !listing_stamp_matches_if_tracked(cx, root, &stamps, &pointer.leaves, sub.as_str())? {
                    return Ok(None);
                }
            }
        }
        matched_roots.sort_unstable();
        matched_roots.dedup();
        for &rel_root in matched_roots.iter() {
            if !root.stat(cx, &Path::new(rel_root)?)?.is_some_and(|m| !m.dir) {
                return Ok(None);
            }
        }

        matched_pkgs.sort_unstable_by(|a, b| a.0.cmp(b.0));
        let mut pkg_names: Vec<&'f str, &'f Frame> = Vec::with_capacity_in(matched_pkgs.len(), frame);
        for &(pkg, _) in matched_pkgs.iter() {
            pkg_names.push(pkg);
        }
        let packages: &'f [&'f str] = pkg_names.into_bump_slice();
        let bin_roots: &'f [&'f str] = matched_roots.into_bump_slice();
        let single_bin: Option<&'f str> = filter.single_bin().map(|name| &*frame.alloc_str(name));
        return Ok(Some((CheckScope::Test { packages, bin: single_bin, bin_roots }, packages)));
    }
    Ok(None)
}

/// Resolves target-scoped `blaze test` (`--lib`, `--test <name>`, `--bin <name>`) from workspace
/// manifests (`Layout::with_test_targets`), returning `(CheckScope::Test, packages)` containing
/// ONLY the selected packages and matched checkout-relative target crate roots, or refusing by
/// name if any requested target does not exist in the selected package(s) (Rule 3).
fn resolve_test_target_selection<'f>(
    cx: &Cx,
    root: &Dir<ReadWrite>,
    select: crate::run_package::Select<'_>,
    filter: crate::test_args::TestTargetFilter<'_>,
    frame: &'f Frame,
) -> Result<(CheckScope<'f>, &'f [&'f str]), CliError> {

    let cx = cx.span("blaze test: target-scoped selection");
    // Reuse `run_package::test_selection` (with `bin: None`) for Cargo-exact package selection
    // (`-p`, subdir member, `workspace.default-members`, root package, virtual workspace).
    let base_select = crate::run_package::Select { bin: None, ..select };
    let base_pkgs = crate::run_package::test_selection(&cx, root, base_select, frame)?;
    let selected_pkg_names: &[&str] = base_pkgs.packages.as_slice();

    let refused = |why: &dyn core::fmt::Display| CliError::Program(crate::ManifestRefused::of(why, frame));
    let erased = blaze_own::Erased::new(frame);
    let start = match crate::units::active_manifest_path(frame) {
        Some(path) => crate::units::manifest_start_dir(path, frame)?,
        None => "",
    };
    let mut layout = Layout::new(start, erased.handle()).map_err(|e| refused(&e))?.with_test_targets();
    let units = {
        let mut done = None;
        for _ in 0..64 {
            match layout.pass().map_err(|e| refused(&e))? {
                Pass::Done(units) => {
                    done = Some(units);
                    break;
                }
                Pass::Need(needs) => {
                    for need in needs.iter() {
                        match need {
                            Need::Manifest(path) => {
                                let mut bytes = bstd::mem::Bytes::new_in(frame, "test target manifest");
                                let text: Option<&'f str> = match root.read_all(&cx, &Path::new(path.as_str())?, &mut bytes) {
                                    Ok(_) => Some(&*frame.alloc_str(
                                        core::str::from_utf8(bytes.as_slice())
                                            .map_err(|_| CliError::Text { what: "a manifest is not UTF-8" })?,
                                    )),
                                    Err(error) if error.kind == bstd::fs::FsKind::NotFound => None,
                                    Err(error) => return Err(error.into()),
                                };
                                layout.manifest(path.as_str(), text).map_err(|e| refused(&e))?;
                            }
                            Need::Listing(dir) => {
                                let listing = crate::sweep::list_dir(&cx, root, dir.as_str(), frame)?;
                                let entries: Option<Vec<Entry<'_>, &Frame>> = listing.as_ref().map(|listing| {
                                    let mut entries = Vec::with_capacity_in(listing.dirs.len(), frame);
                                    entries.extend(listing.entries().map(|(name, is_dir)| Entry { name, is_dir }));
                                    entries
                                });
                                layout.listing(dir.as_str(), entries.as_deref());
                            }
                        }
                    }
                }
            }
        }
        let Some(units) = done else {
            return Err(CliError::Text { what: "the workspace's layout asked for more than 64 passes (engine_check.rs)" });
        };
        units
    };

    let mut matched_lib = false;
    let mut matched_tests: Vec<bool, &Frame> = Vec::from_elem_in(false, filter.tests.len(), frame);
    let mut matched_bins: Vec<bool, &Frame> = Vec::from_elem_in(false, filter.bins.len(), frame);
    let mut matched_pkgs: Vec<&'f str, &'f Frame> = Vec::new_in(frame);
    let mut matched_roots: Vec<&'f str, &'f Frame> = Vec::new_in(frame);

    for member in units.members.iter() {
        if selected_pkg_names.binary_search(&member.name.as_str()).is_err() {
            continue;
        }
        let mut member_matched = false;
        if (filter.lib || filter.doc)
            && let Some(lib) = &member.lib
        {
            matched_lib = true;
            member_matched = true;
            matched_roots.push(frame.alloc_str(lib.root.as_str()));
        }
        for (idx, &asked) in filter.tests.iter().enumerate() {
            for extra in member.extras.iter() {
                if extra.kind == ExtraKind::Test && extra.name.as_str() == asked {
                    if let Some(slot) = matched_tests.get_mut(idx) {
                        *slot = true;
                    }
                    member_matched = true;
                    matched_roots.push(frame.alloc_str(extra.root.as_str()));
                }
            }
        }
        for (idx, &asked) in filter.bins.iter().enumerate() {
            for bin in member.bins.iter() {
                if bin.name.as_str() == asked {
                    if let Some(slot) = matched_bins.get_mut(idx) {
                        *slot = true;
                    }
                    member_matched = true;
                    matched_roots.push(frame.alloc_str(bin.root.as_str()));
                }
            }
        }
        if member_matched {
            matched_pkgs.push(frame.alloc_str(member.name.as_str()));
        }
    }

    if (filter.lib || filter.doc) && !matched_lib {
        let flag = if filter.lib { "--lib" } else { "--doc" };
        return Err(refused(&format_args!(
            "`blaze test {flag}`: none of the selected package(s) has a library target"
        )));
    }
    for (idx, &ok) in matched_tests.iter().enumerate() {
        if !ok && let Some(&asked) = filter.tests.get(idx) {
            return Err(refused(&format_args!(
                "`blaze test --test {asked}`: no integration test target named `{asked}` in the selected package(s)"
            )));
        }
    }
    for (idx, &ok) in matched_bins.iter().enumerate() {
        if !ok && let Some(&asked) = filter.bins.get(idx) {
            return Err(refused(&format_args!(
                "`blaze test --bin {asked}`: no binary target named `{asked}` in the selected package(s)"
            )));
        }
    }

    matched_pkgs.sort_unstable();
    matched_pkgs.dedup();
    matched_roots.sort_unstable();
    matched_roots.dedup();
    let packages: &'f [&'f str] = matched_pkgs.into_bump_slice();
    let bin_roots: &'f [&'f str] = matched_roots.into_bump_slice();
    let single_bin: Option<&'f str> = filter.single_bin().map(|name| &*frame.alloc_str(name));
    Ok((CheckScope::Test { packages, bin: single_bin, bin_roots }, packages))
}

/// Verifies that a `LeafKind::Listing` row for `dir` (if present in `leaves`) still matches
/// its settled on-disk stamp (1 `stat` syscall). Returns `Ok(true)` when `dir` is not tracked in
/// `leaves` or matches its settled stamp, `Ok(false)` if moved/racy.
fn listing_stamp_matches_if_tracked(
    cx: &Cx,
    root: &Dir<ReadWrite>,
    stamps: &FromMeta,
    leaves: &crate::sweep::Leaves<'_>,
    dir: &str,
) -> Result<bool, CliError> {
    let mut tracked: Option<(bool, Option<crate::sweep::Stamp>)> = None;
    for i in 0..leaves.len() {
        let row = leaves.row(i);
        if row.kind == crate::sweep::LeafKind::Listing && leaves.path(i) == dir {
            tracked = Some((row.absent(), row.stamp));
            break;
        }
    }
    let Some((was_absent, saved)) = tracked else {
        return Ok(true);
    };
    let meta = root.stat(cx, &Path::new(dir)?)?;
    if was_absent {
        return Ok(meta.is_none());
    }
    let Some(saved) = saved else { return Ok(false) };
    if !saved.settled(stamps.swept_at_ns(), stamps.granularity_ns()) {
        return Ok(false);
    }
    let Some(meta) = meta else { return Ok(false) };
    if !meta.dir {
        return Ok(false);
    }
    Ok(stamps.stamp(dir, &meta) == Some(saved))
}

/// Warm-store fast path for `blaze build --jit` / `blaze run` (`StartScope::Bin`): resolves
/// [`crate::run_package::Program`] directly from a standing stored answer's `UnitGraph` +
/// `CrateList` after checking `Cargo.toml` (and `src`/`src/bin` listing) stamps, skipping
/// `run_package::pick()` (`with_layout()` / `getattrlistbulk` / member manifest reads:
/// `73 ms / 1,021 stats -> < 0.5 ms`). Returns `Ok(None)` when cold, when manifests moved, when
/// `default-members` or `required-features` bin filtering applies, or when selection fails
/// (falling back to full `run_package::pick` for exact diagnostics).
#[expect(clippy::too_many_arguments, reason = "warm bin selection takes checkout handles and store")]
fn try_bin_selection_from_stored<'f>(
    cx: &Cx,
    root: &Dir<ReadWrite>,
    opened: &crate::store::Opened,
    checkout: &str,
    select: crate::run_package::Select<'_>,
    clock: &bstd::clock::Clock,
    heap: &'static blaze_own::Heap,
    frame: &'f Frame,
) -> Result<Option<crate::run_package::Program<'f>>, CliError> {
    if select.test_packages.len() > 1 {
        return Ok(None);
    }
    let alloc = heap.shared();
    let stamps = FromMeta::now(clock);

    // Check whole-workspace root first, then any scoped pointer root (`<whole>.s.<hex>`) of this
    // checkout so repeat `blaze build --jit` / `blaze run` hits even if `blaze check` never ran.
    let whole_root = crate::engine_answer::root_name(checkout, frame);
    let scoped_prefix = bstd::mem::format_in!(frame, "{}.s.", whole_root.as_str());
    let mut candidates: Vec<bstd::mem::String<&'f Frame>, &'f Frame> = Vec::new_in(frame);
    candidates.push(whole_root);
    let mut scoped_names: Vec<bstd::mem::String<&'f Frame>, &'f Frame> = Vec::new_in(frame);
    for (name, _) in opened.lent.roots() {
        if let Some(rest) = name.as_str().strip_prefix(scoped_prefix.as_str())
            && !rest.is_empty()
            && !rest.contains('.')
        {
            scoped_names.push(bstd::mem::format_in!(frame, "{}", name.as_str()));
        }
    }
    scoped_names.sort_unstable();
    for s in scoped_names.into_iter().take(8) {
        candidates.push(s);
    }

    for root_name in candidates.iter() {
        let Some(Ok(pointer)) = crate::engine_answer::load_pointer_from_lent(&opened.lent, root_name.as_str())? else {
            continue;
        };
        let root_manifest = crate::units::active_manifest_path(frame).unwrap_or("Cargo.toml");
        if !manifest_stamp_matches(cx, root, &stamps, &pointer.leaves, root_manifest)? {
            continue;
        }
        let Ok(root_dir) = crate::engine_answer::open_root_from_lent(&opened.lent, pointer.root, alloc)? else {
            continue;
        };
        let snapshot = opened.lent.snapshot_in(alloc).map_err(crate::store::PlaceError::Snapshot)?;
        let stored = crate::engine_answer::Stored::new(&root_dir, &snapshot, &pointer.headers, blaze_engine::pages::Check::Store, alloc);
        let Ok(Some(header)) = stored.header(Name::unit_graph()) else { continue };
        let Some(graph_key) = header.record else { continue };
        let Some(held_graph) = opened.lent.get(&blaze_cas::Key(graph_key.0)).map_err(crate::store::PlaceError::from)? else {
            continue;
        };
        let Ok(blaze_drive::record::Stored::Whole(view)) = blaze_drive::record::open(held_graph.bytes) else {
            continue;
        };
        let Ok(sections) = crate::graph_payload::sections(view.payload) else { continue };
        let Ok(Some(list)) = sections.crates() else { continue };
        let erased = blaze_own::Erased::new(frame);
        let Ok(decoded) = blaze_unit_graph::record::decode(sections.graph, erased.handle()) else { continue };
        if decoded.graph.left_out.iter().any(|l| l.kind == blaze_unit_graph::LeftOutKind::Bin) {
            return Ok(None);
        }

        let mut members: Vec<(&str, &str), &Frame> = Vec::new_in(frame);
        for at in 0..list.len() {
            if !list.member(at) {
                continue;
            }
            let pkg = list.package(at);
            if pkg.is_empty() {
                continue;
            }
            let dir = match list.env_facts(at).seen {
                blaze_scope::crate_env::SeenRoot::Member { dir } => dir,
                blaze_scope::crate_env::SeenRoot::Package | blaze_scope::crate_env::SeenRoot::Git { .. } => continue,
            };
            members.push((pkg, dir));
        }
        members.sort_unstable();
        members.dedup();
        if members.is_empty() {
            continue;
        }

        // Collect all workspace-member target binaries from the decoded `UnitGraph`.
        struct BinEntry<'a> {
            package: &'a str,
            dir: &'a str,
            bin: &'a str,
            root: &'a str,
            edition: edition::PackageEdition,
        }
        let mut bins: Vec<BinEntry<'_>, &Frame> = Vec::new_in(frame);
        for unit in decoded.graph.units.iter() {
            if unit.for_host {
                continue;
            }
            let blaze_unit_graph::UnitKind::Bin(ref bin_name) = unit.kind else {
                continue;
            };
            let pkg_name = unit.name.as_str();
            let Some(&(_, dir)) = members.iter().find(|&&(p, _)| p == pkg_name) else {
                continue;
            };
            let dup = bins.iter().any(|b| b.package == pkg_name && b.bin == bin_name.as_str());
            if !dup {
                bins.push(BinEntry {
                    package: pkg_name,
                    dir,
                    bin: bin_name.as_str(),
                    root: unit.root.as_str(),
                    edition: unit.edition,
                });
            }
        }

        // Match `run_package::choose` precedence exactly; return `Ok(None)` on any ambiguity or
        // error so `run_package::pick` produces exact diagnostics.
        let mut need_all_manifests = false;
        let chosen_pkg: (&str, &str) = if let Some(asked) = select.package {
            let Some(&found) = members.iter().find(|&&(p, _)| p == asked) else {
                return Ok(None);
            };
            found
        } else if !select.member.is_empty() {
            let Some(&found) = members.iter().find(|&&(_, d)| d == select.member) else {
                return Ok(None);
            };
            found
        } else if let Some(asked_bin) = select.bin {
            need_all_manifests = true;
            let mut matching_pkgs: Vec<(&str, &str), &Frame> = Vec::new_in(frame);
            for b in bins.iter() {
                if b.bin == asked_bin && !matching_pkgs.iter().any(|&(p, _)| p == b.package) {
                    matching_pkgs.push((b.package, b.dir));
                }
            }
            match matching_pkgs.as_slice() {
                [only] => *only,
                _ => return Ok(None),
            }
        } else if let Some(&root_member) = members.iter().find(|&&(_, d)| d.is_empty()) {
            root_member
        } else {
            // Virtual workspace: check root `Cargo.toml` once for `workspace.default-members`.
            let mut root_bytes = bstd::mem::Bytes::new_in(frame, "warm bin selection root Cargo.toml");
            if root.read_all(cx, &Path::new(root_manifest)?, &mut root_bytes).is_err() {
                return Ok(None);
            }
            let Ok(root_text) = core::str::from_utf8(root_bytes.as_slice()) else {
                return Ok(None);
            };
            let Ok(has_defaults) = blaze_toml::Document::with_parsed(root_text, blaze_toml::Limits::CARGO, frame, |doc| {
                doc.root().get("workspace").and_then(|w| w.get("default-members")).is_some()
            }) else {
                return Ok(None);
            };
            if has_defaults {
                return Ok(None);
            }
            need_all_manifests = true;
            let mut pkgs_with_bins: Vec<(&str, &str), &Frame> = Vec::new_in(frame);
            for b in bins.iter() {
                if !pkgs_with_bins.iter().any(|&(p, _)| p == b.package) {
                    pkgs_with_bins.push((b.package, b.dir));
                }
            }
            match pkgs_with_bins.as_slice() {
                [only] => *only,
                _ => return Ok(None),
            }
        };

        // Pick binary target within `chosen_pkg`.
        let chosen_bin = match select.bin {
            Some(asked) => match bins.iter().find(|b| b.package == chosen_pkg.0 && b.bin == asked) {
                Some(b) => b,
                None => return Ok(None),
            },
            None => {
                let mut found: Option<&BinEntry<'_>> = None;
                let mut count = 0usize;
                for b in bins.iter() {
                    if b.package == chosen_pkg.0 {
                        found = Some(b);
                        count += 1;
                    }
                }
                if count != 1 {
                    return Ok(None);
                }
                let Some(only) = found else { return Ok(None) };
                only
            }
        };

        // Verify stamps for manifests and target auto-discovery directories (`src`, `src/bin`).
        if need_all_manifests {
            if !all_manifest_stamps_match(cx, root, &stamps, &pointer.leaves)? {
                return Ok(None);
            }
        } else if !chosen_bin.dir.is_empty() {
            let member_manifest = bstd::mem::format_in!(frame, "{}/Cargo.toml", chosen_bin.dir);
            if !manifest_stamp_matches(cx, root, &stamps, &pointer.leaves, member_manifest.as_str())? {
                return Ok(None);
            }
        }
        let (src_dir, src_bin_dir) = if chosen_bin.dir.is_empty() {
            (bstd::mem::format_in!(frame, "src"), bstd::mem::format_in!(frame, "src/bin"))
        } else {
            (
                bstd::mem::format_in!(frame, "{}/src", chosen_bin.dir),
                bstd::mem::format_in!(frame, "{}/src/bin", chosen_bin.dir),
            )
        };
        if !listing_stamp_matches_if_tracked(cx, root, &stamps, &pointer.leaves, src_dir.as_str())?
            || !listing_stamp_matches_if_tracked(cx, root, &stamps, &pointer.leaves, src_bin_dir.as_str())?
        {
            return Ok(None);
        }
        // Verify the binary root file itself still exists on disk (1 stat).
        if !root.stat(cx, &Path::new(chosen_bin.root)?)?.is_some_and(|m| !m.dir) {
            return Ok(None);
        }

        let manifest_str: &'f str = if chosen_bin.dir.is_empty() {
            "Cargo.toml"
        } else {
            frame.alloc_str(bstd::mem::format_in!(frame, "{}/Cargo.toml", chosen_bin.dir).as_str())
        };
        let edition_str: &'f str = match chosen_bin.edition.blaze {
            Some(blaze) => blaze.manifest(),
            None => frame.alloc_str(bstd::mem::format_in!(frame, "{}", chosen_bin.edition.syntax).as_str()),
        };
        return Ok(Some(crate::run_package::Program {
            package: frame.alloc_str(chosen_bin.package),
            bin: frame.alloc_str(chosen_bin.bin),
            manifest: manifest_str,
            root: frame.alloc_str(chosen_bin.root),
            edition: edition_str,
        }));
    }
    Ok(None)
}

fn join_selector_specs(specs: &[&str]) -> std::boxed::Box<str> {
    let mut joined = std::string::String::new();
    for (idx, spec) in specs.iter().enumerate() {
        if idx > 0 {
            joined.push_str(", ");
        }
        joined.push_str(spec);
    }
    joined.into_boxed_str()
}

/// Expands any query/glob `-p <SPEC>` selectors on `select` via [`crate::pkg_selector::expand_package_specs`].
/// Plain literal package names return immediately with zero IO (`Ok((select, None))`); empty query
/// results fail loudly with [`crate::run_package::PickError::EmptySelector`] (Rule 3).
fn expand_select<'f>(
    cx: &Cx,
    root: &Dir<ReadWrite>,
    select: crate::run_package::Select<'f>,
    frame: &'f Frame,
    alloc: blaze_own::Alloc<'static>,
) -> Result<(crate::run_package::Select<'f>, Option<usize>), CliError> {
    let raw_specs: &[&str] = if !select.test_packages.is_empty() {
        select.test_packages
    } else if let Some(pkg) = select.package {
        frame.alloc_slice_copy(&[pkg])
    } else {
        return Ok((select, None));
    };
    match crate::pkg_selector::expand_package_specs(cx, root, raw_specs, frame, alloc)? {
        crate::pkg_selector::ExpandedPackages::Plain => Ok((select, None)),
        crate::pkg_selector::ExpandedPackages::Query { packages, total_members } => {
            if packages.is_empty() {
                return Err(CliError::RunPackage(crate::run_package::PickError::EmptySelector {
                    selector: join_selector_specs(raw_specs),
                }));
            }
            let package = if packages.len() == 1 { Some(packages[0]) } else { None };
            Ok((
                crate::run_package::Select {
                    package,
                    test_packages: packages,
                    ..select
                },
                Some(total_members),
            ))
        }
    }
}

/// Shared implementation of [`check_for_start`] and [`check_for_ci`] (rule 30).
#[expect(clippy::too_many_arguments, reason = "the start/CI edge: each argument one specific capability")]
fn check_and_open<R>(
    cx: &Cx,
    args: Option<&bstd::args::Args>,
    fs: &bstd::fs::Fs,
    env: Option<&bstd::env::Env>,
    net: Option<&bstd::net::Net>,
    host: &bstd::host::Host,
    rng: &mut bstd::rng::Rng,
    out: &Out,
    err: &Out,
    phases: &mut Phases,
    heap: &'static blaze_own::Heap,
    flags: &crate::Flags<'_>,
    mode: OpenMode<'_>,
    live: Option<&(dyn blaze_screen::Watch + Sync)>,
    shared_store: Option<&mut Option<crate::store::Opened>>,
    then: impl for<'r, 'm, 'f> FnOnce(CiContext<'r, 'm, 'f>, &mut Phases, &mut bstd::rng::Rng) -> Result<R, CliError>,
) -> Result<R, CliError> {
    let request = request_frame()?;
    edge(cx, fs, env, net, host, out, err, phases, heap, flags, None, &request, |edge, phases| {
        let Edge { root, opts, mut shown, err, caps, shown_root, frame, place, lazy_sdk, workers, producers, member, is_remote, unsafe_policy, .. } = edge;
        let mut fixes_applied: u32 = 0;
        let mut files_fixed: u32 = 0;
        // One store open shared across pre-check warm selection, `check_live`, and `Standing`
        // (eliminating the second `open_for_command` on every `blaze run`/`test`/`ci`/`export`).
        let keep_store = shared_store.is_some();
        let mut local_store = None;
        let reused_store = shared_store.unwrap_or(&mut local_store);
        let (require_graph, check_scope, picked, mut selected_packages, defer_all_packages) = match mode {
            OpenMode::Start { quiet_when_clean, scope: StartScope::Bin(sel) | StartScope::Export(sel) } => {
                shown.quiet_when_clean = quiet_when_clean;
                let raw_select = crate::run_package::Select { member, ..sel };
                let (select, _) = expand_select(cx, root, raw_select, frame, heap.alloc())?;
                let mut resolved = None;
                if !opts().fresh && select.test_packages.len() <= 1 {
                    if reused_store.is_none() {
                        *reused_store = Some(crate::store::open_for_command(cx, fs, host, rng, place.home_root(), place.max_store_bytes, root, place.checkout, phases.clock(), err, heap)?);
                        phases.mark_cx(cx, "store open", frame);
                    }
                    resolved = try_bin_selection_from_stored(cx, root, reused_store.as_ref().expect("opened store"), place.checkout, select, phases.clock(), heap, frame)?;
                }
                let picked = match resolved {
                    Some(picked) => picked,
                    None => crate::run_package::pick(cx, root, select, frame)?,
                };
                phases.mark_cx(cx, "package selected", frame);
                let scope = if matches!(mode, OpenMode::Start { scope: StartScope::Export(_), .. }) {
                    CheckScope::Export { package: picked.package, root: picked.root }
                } else {
                    CheckScope::Bin { package: picked.package, root: picked.root }
                };
                (true, scope, Some(picked), None, false)
            }
            OpenMode::Start { quiet_when_clean, scope: StartScope::Test(sel) } => {
                shown.quiet_when_clean = quiet_when_clean;
                let raw_select = crate::run_package::Select { member, ..sel };
                let (select, expanded_total) = expand_select(cx, root, raw_select, frame, heap.alloc())?;
                let sel_bin_one: [&str; 1] = [select.bin.unwrap_or("")];
                let filter_bins: &[&str] = if !flags.test_bins.is_empty() {
                    flags.test_bins.as_slice()
                } else if select.bin.is_some() {
                    &sel_bin_one[..]
                } else {
                    &[]
                };
                let target_filter = crate::test_args::TestTargetFilter {
                    lib: flags.test_lib,
                    doc: flags.test_doc,
                    tests: flags.test_targets.as_slice(),
                    bins: filter_bins,
                };
                let (check_scope, packages, defer_all) = if !target_filter.is_empty() {
                    let mut resolved = None;
                    if !opts().fresh {
                        let opened = crate::store::open_for_command(cx, fs, host, rng, place.home_root(), place.max_store_bytes, root, place.checkout, phases.clock(), err, heap)?;
                        phases.mark_cx(cx, "store open", frame);
                        resolved = try_test_target_selection_from_stored(cx, root, &opened, place.checkout, select, target_filter, phases.clock(), heap, frame)?;
                        *reused_store = Some(opened);
                    }
                    match resolved {
                        Some((scope, pkgs)) => (scope, Some(pkgs), false),
                        None => {
                            let (scope, pkgs) = resolve_test_target_selection(cx, root, select, target_filter, frame)?;
                            (scope, Some(pkgs), false)
                        }
                    }
                } else if let Some(total_members) = expanded_total && select.bin.is_none() {
                    let packages = select.test_packages;
                    let check_scope = if packages.len() == total_members {
                        CheckScope::Whole
                    } else {
                        CheckScope::Test { packages, bin: None, bin_roots: &[] }
                    };
                    (check_scope, Some(packages), false)
                } else {
                    let fast = crate::run_package::fast_test_selection(cx, root, select, frame)?;
                    match fast {
                        crate::run_package::FastTestSelection::Standalone(pkg) => {
                            let pkgs: &[_] = frame.alloc_slice_copy(&[pkg]);
                            (CheckScope::Whole, Some(pkgs), false)
                        }
                        crate::run_package::FastTestSelection::AllWorkspaceMembers => {
                            (CheckScope::Whole, None, true)
                        }
                        ref other => {
                            let mut resolved = None;
                            if !opts().fresh && select.bin.is_none() {
                                let opened = crate::store::open_for_command(cx, fs, host, rng, place.home_root(), place.max_store_bytes, root, place.checkout, phases.clock(), err, heap)?;
                                phases.mark_cx(cx, "store open", frame);
                                resolved = try_test_selection_from_stored(cx, root, &opened, place.checkout, select, other, phases.clock(), heap, frame)?;
                                *reused_store = Some(opened);
                            }
                            match resolved {
                                Some((scope, pkgs)) => (scope, Some(pkgs), false),
                                None => {
                                    let selection = crate::run_package::test_selection(cx, root, select, frame)?;
                                    let packages: &[_] = selection.packages.into_bump_slice();
                                    let bin_roots: &[_] = selection.bin_roots.into_bump_slice();
                                    let check_scope = if packages.len() == selection.total_members && select.bin.is_none() {
                                        CheckScope::Whole
                                    } else {
                                        CheckScope::Test { packages, bin: select.bin, bin_roots }
                                    };
                                    (check_scope, Some(packages), false)
                                }
                            }
                        }
                    }
                };
                phases.mark_cx(cx, "test selection", frame);
                (true, check_scope, None, packages, defer_all)
            }
            OpenMode::Ci { apply_fixes } => {
                if apply_fixes {
                    let mut first = print::Shown::new(caps, blaze_report::frame::plain::View::Agent, shown_root, frame);
                    first.quiet = true;
                    first.output_only = false;
                    let _ = check_live(cx, fs, host, rng, args, net, root, opts(), unsafe_policy, &mut first, phases, out, err, None, Some(&lazy_sdk), None, Some(&mut *reused_store), crate::store::StoreTeardown::Drop)?;
                    if first.listed.iter().any(|l| l.fix.is_some())
                        && let Ok(applied) = crate::fix::apply(cx, root, &crate::fix::Atomic, &first.listed, &["all"], frame)?
                    {
                        fixes_applied = u32::try_from(applied.fixed.len()).unwrap_or(u32::MAX);
                        files_fixed = u32::try_from(applied.files).unwrap_or(u32::MAX);
                    }
                }
                shown.view = blaze_report::frame::plain::View::Agent;
                shown.quiet = true;
                shown.output_only = false;
                (false, CheckScope::Whole, None, None, false)
            }
        };
        let skip_lints = matches!(mode, OpenMode::Start { .. });
        let command_probes = crate::scripts::SharedCommandProbes::new();
        #[cfg(test)]
        let allow_stale_fallback = crate::engine_answer::base_plant() != crate::engine_answer::BasePlant::NoStaleFallback;
        #[cfg(not(test))]
        let allow_stale_fallback = true;
        let mut start_recovery = StoredRecovery::Normal;
        let mut start_prior: Option<crate::engine_answer::Unreadable> = None;
        let mut start_recoveries: u32 = 0;
        let mut start_first_missing: Option<crate::engine_answer::UnreadableKind> = None;
        loop {
            let mut attempt_opts = opts();
            attempt_opts.scope = check_scope;
            attempt_opts.skip_lints = skip_lints;
            let toolchain = attempt_opts.toolchain;
            let opts_fresh = attempt_opts.fresh;
            let opts_driver = attempt_opts.driver;
            let checked = check_live_from(
                cx,
                fs,
                host,
                rng,
                args,
                net,
                root,
                attempt_opts,
                unsafe_policy,
                &mut shown,
                phases,
                out,
                err,
                live,
                Some(&lazy_sdk),
                Some(&command_probes),
                Some(&mut *reused_store),
                crate::store::StoreTeardown::Drop,
                start_recovery,
                start_prior.take(),
            )?;
            crate::check_cancelled()?;
            if start_recoveries > 0 {
                let line = phases.base.get_or_insert(BaseLine::NONE);
                line.recoveries = line.recoveries.saturating_add(start_recoveries);
                if line.first_missing.is_none() {
                    line.first_missing = start_first_missing;
                }
            }
            let errors = shown.counts.errors;
            // Reuse the already-open store from `check_live` (committed by `finish_store_for_check`
            // whenever puts occurred, 0-commit no-op on certified runs) so `Standing` never
            // double-opens `~/.blaze` or re-reads store manifests.
            if reused_store.is_none() {
                *reused_store = Some(crate::store::open_for_command(cx, fs, host, rng, place.home_root(), place.max_store_bytes, root, place.checkout, phases.clock(), err, heap)?);
            }
            let opened = reused_store.as_ref().expect("opened store");
            let erased = blaze_own::Erased::new(frame);
            let mut store = crate::store::CommandStore::new(cx, &opened.lent, false, opened.open_ns, None, phases.clock().clone(), err, erased.handle())?;
            let request_mem = crate::engine_phase_mem::RequestMem::new()?;
            let alloc = request_mem.shared();
            let answer_root = if checked.used_whole_root {
                crate::engine_answer::root_name_for_target(place.checkout, place.target, frame)
            } else {
                crate::engine_answer::scoped_root_name_for_target(place.checkout, check_scope, place.target, frame)
            };
            let mut start_err: Option<(CliError, Option<blaze_drive::Key>)> = None;
            let pointer = match crate::engine_answer::load_pointer(cx, &mut store, &answer_root)? {
                Some(Ok(pointer)) => Some(pointer),
                Some(Err(why)) if require_graph => {
                    start_err = Some((EngineCheckError::StartNoAnswer { why: Some(why) }.into(), None));
                    None
                }
                None if require_graph => {
                    start_err = Some((EngineCheckError::StartNoAnswer { why: None }.into(), None));
                    None
                }
                _ => None,
            };
            let stood_root = match (&start_err, &pointer) {
                (None, Some(pointer)) => match crate::engine_answer::open_root(cx, &mut store, pointer.root, alloc)? {
                    Ok(stood_root) => Some(stood_root),
                    Err(why) if require_graph => {
                        start_err = Some((EngineCheckError::StartNoAnswer { why: Some(why) }.into(), Some(pointer.key)));
                        None
                    }
                    Err(why) => {
                        bstd::error::ignored(why, Ignore::OptionalStartAnswer);
                        None
                    }
                },
                _ => None,
            };
            let snapshot = if start_err.is_none() && stood_root.is_some() {
                crate::store::Store::map_all(&mut store, cx)?;
                Some(store.snapshot_in(alloc)?)
            } else {
                None
            };
            let stored = match (&pointer, &stood_root, &snapshot) {
                (Some(pointer), Some(stood_root), Some(snapshot)) => {
                    Some(crate::engine_answer::Stored::new(stood_root, snapshot, &pointer.headers, blaze_engine::pages::Check::Store, alloc))
                }
                _ => None,
            };
            let rows = stored.as_ref().map(|s| s.answer());
            let impl_shelf = stored.as_ref().map(|s| crate::engine_shelf_pages::StoredShelf::new(s, heap));
            // A row's input: its record (the page header's) and its out (the row's), `None` for a
            // row that failed or has no record. A refused page is kept and stops the command after
            // the start (rule 3), never read as "no row".
            let refused: core::cell::Cell<Option<(Name, blaze_engine::last::LastError)>> = core::cell::Cell::new(None);
            let input = |name: Name| -> Option<blaze_drive::Input> {
                let records: &dyn crate::engine_run_answer::Records = stored.as_ref()?;
                let rows_ref = rows.as_ref()?;
                let at = match records.record(name) {
                    Ok(at) => at?,
                    Err(why) => {
                        refused.set(Some((name, blaze_engine::last::LastError::Pages(why))));
                        return None;
                    }
                };
                match rows_ref.row_facts(name) {
                    Ok(Some(row)) if !row.failed => Some(blaze_drive::Input { name, at, out: row.out }),
                    Ok(_) => None,
                    Err(why) => {
                        refused.set(Some((name, why)));
                        None
                    }
                }
            };
            let graph = if start_err.is_none() { input(Name::unit_graph()) } else { None };
            if start_err.is_none() && require_graph && let Some((name, why)) = refused.get() {
                start_err = Some((EngineCheckError::StartPage { name, why }.into(), pointer.as_ref().map(|p| p.key)));
            }
            // If opening the stored answer or reading `UnitGraph`'s page hit a missing/evicted
            // page before `then` started, recover cleanly via `StoredRecovery` (`SkipOwn -> Fresh`)
            // and rebuild the stored answer instead of bricking the command on a stale cache.
            if let Some((start_error, bad_pointer)) = start_err {
                let can_recover = !opts_fresh
                    && start_recovery != StoredRecovery::Fresh
                    && opts_driver != Some(crate::engine_ready_edit::Driver::Ready)
                    && shown.counts.errors == 0
                    && shown.counts.failures == 0
                    && shown.counts.warnings == 0
                    && shown.listed.is_empty();
                if can_recover
                    && let Some((next, unreadable)) = start_recovery.after_missing(&start_error, bad_pointer.map(|k| (k, false)), allow_stale_fallback)
                {
                    bstd::error::ignored(start_error, Ignore::Recovered);
                    drop(rows);
                    drop(impl_shelf);
                    drop(stored);
                    drop(snapshot);
                    drop(stood_root);
                    drop(pointer);
                    drop(store);
                    if !keep_store {
                        drop(reused_store.take());
                    }
                    start_recoveries += 1;
                    start_first_missing.get_or_insert(unreadable.kind());
                    start_recovery = next;
                    start_prior = Some(unreadable);
                    continue;
                }
                return Err(start_error);
            }
            if defer_all_packages && selected_packages.is_none() && let Some(graph) = graph {
                selected_packages = all_member_packages_from_graph(cx, &mut store, graph, frame)?;
            }
            let sdk_resolver = |sdk_cx: &Cx, home_dir: Option<&Dir<ReadWrite>>, wall_ns: u64| {
                lazy_sdk.resolve_on_demand(sdk_cx, home_dir, wall_ns)
            };
            let linux_sysroot_resolver = || lazy_sdk.resolve_linux_sysroot();
            let standing = match (pointer.as_ref(), rows.as_ref(), stored.as_ref(), impl_shelf.as_ref(), graph) {
                (Some(pointer), Some(rows_ref), Some(stored_ref), Some(impl_shelf_ref), Some(graph)) if refused.get().is_none() => {
                    let records: &dyn crate::engine_run_answer::Records = stored_ref;
                    let impl_shelf_dyn: &dyn blaze_ladder::front2::buckets::ShelfSource = impl_shelf_ref;
                    Some(Standing {
                        reflect_patches: flags.reflect_patches(),
                        root: pointer.root.0,
                        answer_root: Some(frame.alloc_str(answer_root.as_str())),
                        store: &mut store,
                        lent: &opened.lent,
                        rows: rows_ref,
                        records,
                        graph,
                        names: &input,
                        errors,
                        failures: checked.failures,
                        status: checked.status,
                        checkout: root,
                        place,
                        toolchain,
                        tools: crate::home::tools(producers, crate::lints::Lints::NONE.rules),
                        producers,
                        workers,
                        err,
                        heap,
                        frame,
                        native: crate::engine_native::NativeAsk {
                            producer: producers.get::<blaze_ids::producer::Native>(),
                            home: place.home,
                            words: frame,
                            fs: fs.clone(),
                            shelf_mode: place.shelf_mode,
                            tls: blaze_proc_macro::clang_shelf::TlsCertPlaces {
                                cert_file: place.cert_file,
                                cert_dir: place.cert_dir,
                            },
                        },
                        member,
                        scope: if checked.used_whole_root && matches!(check_scope, CheckScope::Export { .. }) { CheckScope::Whole } else { check_scope },
                        picked,
                        test_packages: selected_packages,
                        sdk_resolver: &sdk_resolver,
                        linux_sysroot_resolver: &linux_sysroot_resolver,
                        home_dir: Some(opened.home.dir()),
                        env_secret: opened.env_secret,
                        probes: &command_probes,
                        impl_shelf: impl_shelf_dyn,
                        target: place.target,
                        is_remote,
                        lazy_dep_bodies: is_lazy_dep_bodies(check_scope, skip_lints) && !checked.used_whole_root,
                        defer_target_bodies: matches!(check_scope, CheckScope::Export { .. }) && !checked.used_whole_root,
                        eager_target_bodies_skipped: checked.eager_target_bodies_skipped,
                    })
                }
                _ => None,
            };
            let ci_ctx = CiContext {
                checkout: root,
                shown: &shown,
                checked: &checked,
                standing,
                fixes_applied,
                files_fixed,
                frame,
                member,
            };
            if flags.stats && matches!(mode, OpenMode::Start { .. }) {
                err.line(cx, format_args!("blaze: {}", print::reflect_patch_stats_line(checked.reflect_patches)))?;
            }
            let started = then(ci_ctx, phases, rng);
            if let Some(fault) = impl_shelf.as_ref().and_then(|s| s.fault()) {
                if let Err(later) = started {
                    bstd::error::ignored(later, Ignore::UnderStartPage);
                }
                return Err(EngineCheckError::StoredShelf(fault).into());
            }
            if require_graph && let Some((name, why)) = refused.get() {
                if let Err(later) = started {
                    bstd::error::ignored(later, Ignore::UnderStartPage);
                }
                return Err(EngineCheckError::StartPage { name, why }.into());
            }
            let started = started?;
            // The store's one commit, after the start: the run tables and the native image it put.
            crate::store::Store::after_answer(&mut store, cx, &mut blaze_drive::profile::Profile::default())?;
            drop(rows);
            drop(impl_shelf);
            drop(stored);
            drop(snapshot);
            drop(store);
            if !keep_store {
                let opened = reused_store.take().expect("opened store");
                crate::store::after_answer_printed_with(
                    cx,
                    opened.lent,
                    &opened.home,
                    false,
                    crate::store::StoreTeardown::ForgetForExit,
                    phases.clock(),
                    err,
                )?;
            }
            return Ok(started);
        }
    })
}

/// `--stats`'s line on stderr, from what the check counted: "blaze: E of T task(s) entered, P
/// record(s) put, G page(s) written, certificate stood|missed; M ms in main;
/// .blaze/profile.txt", with the reflect patch counters.
pub(crate) fn stats_line<'f>(checked: &Checked, in_main_ns: u64, frame: &'f Frame) -> bstd::mem::String<&'f Frame> {
    let certificate = if checked.certified { "stood" } else { "missed" };
    let ms = in_main_ns / 1_000_000;
    let micros = (in_main_ns / 1_000) % 1_000;
    bstd::mem::format_in!(
        frame,
        "blaze: {} of {} task(s) entered, {} record(s) put, {} page(s) written, certificate {certificate}; {ms}.{micros:03} ms in main; {}; {}{}",
        checked.entered, checked.tasks, checked.puts, checked.pages_written,
        print::reflect_patch_stats_line(checked.reflect_patches), print::PROFILE,
        crate::phases::SwarmStats,
    )
}

/// Where the command runs and what the fetches and scripts read, each given by the edge (rule
/// 75; main.rs `request`'s first argument). Copied, never re-read: `--fix`'s two checks take one.
#[derive(Clone, Copy)]
pub(crate) struct Place<'f> {
    /// The checkout, relative to where blaze was started ("" for there).
    pub(crate) checkout: &'f str,
    /// The checkout's absolute root, resolved once at the edge (`Served::at_edge`).
    pub(crate) served: crate::engine_script_reads::Served<'f>,
    pub(crate) cert_file: Option<&'f str>,
    pub(crate) cert_dir: Option<&'f str>,
    /// The rustflags variables (fetch.rs `FetchEnv::rustflags`).
    pub(crate) rustflags: blaze_manifest::rustflags::RustflagsEnv<'f>,
    /// `HOME`: the store and the sources are beneath it.
    pub(crate) home: Option<&'f str>,
    /// Explicit `$BLAZE_HOME` override (when set and non-empty, used directly as the `.blaze` root).
    pub(crate) blaze_home: Option<&'f str>,
    /// `BLAZE_STORE_MAX_BYTES` / `BLAZE_STORE_MAX_GB` parsed once at the CLI edge.
    pub(crate) max_store_bytes: Option<u64>,
    pub(crate) cargo_home: Option<&'f str>,
    /// `PWD`, where the toolchain's shelf is.
    pub(crate) start: Option<&'f str>,
    pub(crate) sdk: Result<blaze_apple_sdk::Sdk<'f>, blaze_apple_sdk::SdkRefused<'f>>,
    pub(crate) linux_sysroot: Result<Option<crate::sdk::ResolvedLinuxHost<'f>>, &'f str>,
    pub(crate) exe_dir: Result<&'f str, crate::fetch::ExeDirWhy>,
    pub(crate) lan_peer: crate::fetch::LanPeerConfig,
    pub(crate) shelf_mode: blaze_proc_macro::clang_shelf::ShelfMode,
    pub(crate) target: crate::graph::TargetTriple,
    pub(crate) target_given: bool,
    pub(crate) target_sysroot_env: Option<&'f str>,
    pub(crate) darwin_sysroot_env: Option<&'f str>,
}

impl<'f> Place<'f> {
    /// Canonical `.blaze` home root (`$BLAZE_HOME` directly when set and non-empty, else `$HOME/.blaze`).
    pub(crate) fn home_root(&self) -> Option<crate::store::HomeRoot<'f>> {
        crate::store::HomeRoot::resolve(self.blaze_home, self.home)
    }

    /// The fetch environment over this place (fetch.rs): the check's stages', and the start's
    /// names readers' (engine_start.rs), made the one way.
    pub(crate) fn fetch_env(&self, clock: bstd::clock::Clock, toolchain: blaze_toolchain::ToolchainId, fs: bstd::fs::Fs, heap: &'static blaze_own::Heap) -> FetchEnv<'f> {
        FetchEnv {
            clock,
            checkout: self.checkout,
            served: self.served,
            cert_file: self.cert_file,
            cert_dir: self.cert_dir,
            rustflags: self.rustflags,
            home: self.home,
            cargo_home: self.cargo_home,
            start: self.start,
            toolchain,
            fs,
            sdk: self.sdk,
            linux_sysroot: self.linux_sysroot,
            exe_dir: self.exe_dir,
            lan_peer: self.lan_peer,
            shelf_mode: self.shelf_mode,
            target: self.target,
            target_given: self.target_given,
            target_sysroot_env: self.target_sysroot_env,
            // PHASE-MEM-DEBT(Units): the fetches' and every stage's `handles.env.heap` (fetch.rs
            // `FetchEnv::heap`, `&'static Heap`): the stages put what they make on the process
            // heap through it; each becomes the phase's handle when its stage takes one (`kept
            // past the phase` names which).
            heap,
        }
    }
}

/// What [`check`] runs with, each given by the command's edge (rule 75).
pub(crate) struct Opts<'f> {
    /// Each kind's tool in the engine's form (engine_store.rs `tools`): in every task's key.
    pub(crate) tools: blaze_engine::Tools,
    /// This binary's per-row producer identities (Rule 21, Rule 52): keys on-disk caches such as
    /// `<store>/native-sysroot-v1/<dir>/` so format bumps miss cleanly.
    pub(crate) producers: blaze_ids::producer::Producers,
    pub(crate) place: Place<'f>,
    /// At most this many tasks at once.
    pub(crate) workers: NonZeroU32,
    /// The toolchain the command opens: in the units' output.
    pub(crate) toolchain: blaze_toolchain::ToolchainId,
    /// The process's heap: the plan, the tables and the buffers are on it.
    pub(crate) heap: &'static blaze_own::Heap,
    /// Answer in full: the stored answer is not read (one is still written).
    pub(crate) fresh: bool,
    /// Where the bodies take their heads from (engine_seeds.rs `HeadsFrom`): the command's is
    /// `Frozen`; a test sets `Lowered` to compare the two (rule 78).
    pub(crate) heads_from: crate::engine_seeds::HeadsFrom,
    /// Under which units a head task freezes (engine_heads.rs `HeadUnits`): the command's is
    /// `Each`; a test plants one unit alone (rule 23).
    pub(crate) head_units: crate::engine_heads::HeadUnits,
    /// How a crate's head tasks are split into pool jobs (engine_heads.rs `HeadJobs`, lane
    /// OW1): the command's is the rule; a test sets a count (rule 78).
    pub(crate) head_jobs: crate::engine_heads::HeadJobs,
    /// What a head task freezes its heads over (engine_heads_once.rs `Sources`): the command's
    /// is `Job`; a test sets `Head` for the measure before the table (rule 78).
    pub(crate) head_sources: crate::engine_heads_once::Sources,
    /// The request's frame (its caller's, at most [`REQUEST_FRAME`]): every stage's lists and
    /// records whose size follows the project (crates, files, bodies, findings, environments,
    /// labels) are in it, never in the command's fixed frame.
    pub(crate) frame: &'f Frame,
    /// How a body's names reads are kept (engine_scope_reads.rs, rule 78): `Whole` until
    /// `Cells` is admitted on the acceptance projects.
    pub(crate) scope_reads: crate::engine_scope_reads::ScopeReadsAs,
    /// The crate (by its name) whose records a check scope reads as unreadable
    /// (engine_records.rs `EngineRecords::scope_records`): a test plants one (rule 23); the
    /// command's is `None`.
    pub(crate) unreadable: Option<&'static str>,
    /// Where a body's need of an item declared in that body is made (front2 tables/seeds.rs
    /// `BodyLocals`): the command's is `Lowered`, in the body's own store; a test plants
    /// `AskTheRequest` (rule 23, engine_body_locals_tests.rs).
    pub(crate) body_locals: blaze_ladder::front2::tables::seeds::BodyLocals,
    /// What may ask the check for its status or stop it (engine_status.rs): the command's
    /// signals and `--status-every`; a test's plant; `Asking::NONE` in the other tests.
    pub(crate) status: crate::engine_status::Asking<'f>,
    /// The named origin a miss is read from (`--origin <folder or http base> --origin-key
    /// <hex>`, store.rs `NamedOrigin`), as `check-old` opens its store; `None`: the home alone.
    pub(crate) origin: Option<&'f crate::store::NamedOrigin>,
    /// Live streaming Remote CAS session (`--remote-cache` / `BLAZE_REMOTE_CACHE`), wiring boot
    /// seed/Bloom prefetch, Bloom-filtered 1-RTT pull hydration, and green-build OIDC delta push
    /// + branch seed emission.
    pub(crate) remote_cas: Option<crate::store::remote_cas_client::RemoteCasRef<'f>>,
    /// `--names-oracle` (engine_names.rs `NamesOracle`, D158 step 1): every crate's names
    /// decided twice and compared, answered in full (as `fresh`) so every crate is entered; a
    /// disagreement fails the command. The command's default is `Off`.
    pub(crate) names_oracle: crate::engine_names::NamesOracle,
    pub(crate) reflect_patches: blaze_proc_macro::hook::ComptimePatch,
    /// `--driver=ready|phases` (engine_ready_edit.rs `Driver`, D187): the driver forced, or
    /// `None` (the command's default): chosen once by engine_ready_edit.rs `choose_driver`.
    /// Under `Some(Ready)` an edit the ready path cannot serve stops the request, naming why
    /// (`EngineCheckError::ReadyRefused`), never runs the phases.
    pub(crate) driver: Option<crate::engine_ready_edit::Driver>,
    /// The ready commit's planted bug (engine_ready_edit.rs `CommitPlant`, rule 23): the
    /// command's is `None`; the world test plants a dropped cause to see its oracle catch it.
    pub(crate) ready_plant: crate::engine_ready_edit::CommitPlant,
    /// Which workspace units to check (`Whole` for `blaze check` / `blaze ci`, or the selected
    /// target's transitive closure for scoped `blaze test` / `blaze run` / `blaze export`).
    pub(crate) scope: CheckScope<'f>,
    /// Skip optional lints when downstream consumers use `Lints::NONE`
    /// (`check_for_start` in `blaze build`/`run`/`test`/`export`), while recording
    /// `Printed::lints_skipped = true` so `blaze check` (`skip_lints = false`) never falsely
    /// certifies from a lint-skipped answer.
    pub(crate) skip_lints: bool,
}

/// The most one request's frame takes: its blocks are taken as it is used (blaze-mem
/// frame.rs `with_reserve`), so this is a cap, not a reservation. The command's own frame is
/// a fixed 64 MiB, which tempo's names alone filled (66,040,983 of 67,108,864 bytes, a
/// names-only run) before a crate environment's pairs were refused at 95.7 s (g114729): the
/// stages' lists grow with the project, so their frame is sized by the machine's memory, whose
/// limit is the kernel's (rule 50).
pub(crate) const REQUEST_FRAME: usize = 64 << 30;

/// What one [`check`] did: its exit status, and the engine's counts.
pub(crate) struct Checked {
    pub(crate) status: Status,
    /// Task-level and printed failure count (`shown.counts.failures + tally.failures`), including
    /// `error[unsafe-blocked]` refusals and failed `MacroModule` / `Script` / `CrateScope` tasks.
    pub(crate) failures: u32,
    /// The tasks planned.
    pub(crate) tasks: u32,
    /// The tasks the engine entered.
    pub(crate) entered: u32,
    /// Each phase run: its tasks planned and entered.
    pub(crate) phases: blaze_own::Vec<(Phase, u32, u32), blaze_own::Alloc<'static>>,
    /// The records put to the store, every phase's.
    pub(crate) puts: u32,
    /// Each stage's entries and how many came out the same bytes.
    pub(crate) stages: [blaze_engine::StageCount; blaze_engine::STAGES],
    /// Why tasks were entered, grouped, the most first (the profile's table, whole).
    pub(crate) because: blaze_own::Vec<(Because, u32), blaze_own::Alloc<'static>>,
    /// Each body's note in name order, and the bodies checked with no finding
    /// (engine_bodies.rs `notes`).
    pub(crate) bodies: (std::vec::Vec<std::string::String, std::alloc::Global>, u32),
    /// Each phase's time, in phase order (engine_times.rs).
    pub(crate) times: std::vec::Vec<crate::engine_times::PhaseTime, std::alloc::Global>,
    /// The certificate stood: nothing the stored answer read moved, no task entered.
    pub(crate) certified: bool,
    /// A scoped check certified directly against this checkout's own whole-workspace answer root
    /// (`root_name`) rather than its disjoint scoped root (`scoped_root_name`), so callers that
    /// open `Standing` read `root_name`.
    pub(crate) used_whole_root: bool,
    /// Whether the request started from the stored answer, and why not when one was there.
    pub(crate) from_last: bool,
    pub(crate) unreadable: Option<crate::engine_answer::Unreadable>,
    /// Rule 21's witness over the answer: each read (the reader, the cell) of a record no task
    /// has a row for, a read nothing can ever move (8 kept, all counted); then the count of
    /// such reads of a head's `Signature` cell, which no task defines yet (lane EV widens them).
    #[cfg(test)]
    pub(crate) undefined_reads: UndefinedReads,
    /// The Heads stage's rows in the answer (`Signature` and `ImplBucket`, entered or standing),
    /// the head tasks refused, and the crates whose tables standing rows put on the shelf from
    /// the store (engine_heads.rs `complete`).
    #[cfg(test)]
    pub(crate) heads: (u32, u32, u32),
    /// The Lints stage's rows in the answer, entered or standing: one a linted file, however
    /// many units it has (engine_lints.rs, sparse rows). 0 on a certified replay (no audit).
    #[cfg(test)]
    pub(crate) lint_rows: u32,
    /// `(mapped, named)` segments on the command's store before post-answer writes and commit/teardown.
    #[cfg(test)]
    pub(crate) store_segments: (u32, u32),
    /// Whether `Store::map_all` ran on this check's command store.
    #[cfg(test)]
    pub(crate) store_mapped_all: bool,
    /// The `Signature` head tasks entered this request (lane RH4's edit rows count them).
    pub(crate) signatures_entered: u32,
    /// Number of non-target transitive workspace dependency `Stage::Bodies` tasks skipped by
    /// demand-driven dependency body checking (`is_lazy_dep_bodies`, Rule 23 causal counter).
    pub(crate) eager_dep_bodies_skipped: u32,
    pub(crate) eager_target_bodies_skipped: u32,
    /// The `Lint` tasks entered this request and their findings (engine_lints.rs `seen`).
    pub(crate) lints: crate::engine_lints::LintsSeen,
    /// The bodies in files no member crate's module tree reaches (engine_bodies.rs
    /// `BodiesStage::ownerless`), and the first such files' paths: 0 on every project.
    pub(crate) ownerless: (u32, std::vec::Vec<std::string::String, std::alloc::Global>),
    /// The planner's file counts (`plan`).
    pub(crate) files: Files,
    /// The units stage: the graph read back or discovered, and the fetches run
    /// (engine_units.rs `discover`).
    pub(crate) units: crate::engine_units::Units,
    /// The plan's reads of the stored answer, its stats and bytes written (the profile's `plan:`
    /// line, engine_units.rs `PlanRows`).
    pub(crate) plan: crate::engine_units::PlanRows,
    /// The stored answer's pages this request wrote (engine_answer.rs `save`).
    pub(crate) pages_written: u32,
    /// What each stage's records cost this process, and the digest of every record put
    /// (engine_store.rs `Ledger`).
    pub(crate) records: crate::engine_store::Ledger,
    /// What the sweep cost: the journal's use, its events, the rows statted of the leaf table
    /// (journal_sweep.rs; the profile's `sweep:` line).
    pub(crate) sweep: crate::journal_sweep::SweepCounts,
    /// The request's frozen heads: the table, the dependency heads read, found and frozen, and
    /// the bodies seeded and refused (engine_seeds.rs `SeedCounts`).
    pub(crate) seeds: crate::engine_seeds::SeedCounts,
    /// Each stage's phases' arenas (their most, what their drops gave back) and the heap kept
    /// past each phase, and the arenas made and dropped (engine_phase_mem.rs).
    pub(crate) phase_mem: crate::engine_phase_mem::PhaseLedger,
    /// `--names-oracle`'s sums (engine_names.rs `OracleTotals`); `None` without it.
    pub(crate) names_oracle: Option<crate::engine_names::OracleTotals>,
    pub(crate) reflect_patches: blaze_proc_macro::comptime_patch::ComptimePatchStats,
    /// The stored answer this request wrote and what it read of the last (the world test's
    /// oracle compares two drivers' by it, engine_ready_edit_tests.rs); `None`: no answer was
    /// written (the certificate stood).
    pub(crate) stored: Option<crate::engine_answer::StoredKeys>,
    /// The bodies' setup: the members taken from the members record unvisited and the members
    /// visited (engine_members_record.rs; the profile's `bodies: world opened by need` line).
    pub(crate) members_stood: (u32, u32),
    /// The visited members' listing rows: read by key, made from the whole listing, damaged
    /// (engine_member_rows.rs `RowCounts`; the profile's `member rows read N, made M` words).
    pub(crate) member_rows: crate::engine_member_rows::RowCounts,
}

/// The check of the checkout at `root`, printed through `shown` to `out`; the store's words on
/// `err`.
#[expect(clippy::too_many_arguments, reason = "the command's edge: each argument one handle of it")]
pub(crate) fn check<'f>(
    cx: &'f Cx,
    fs: &bstd::fs::Fs,
    host: &bstd::host::Host,
    rng: &mut bstd::rng::Rng,
    args: Option<&bstd::args::Args>,
    net: Option<&bstd::net::Net>,
    root: &Dir<ReadWrite>,
    opts: Opts<'f>,
    shown: &mut print::Shown<'f>,
    phases: &mut Phases,
    out: &Out,
    err: &Out,
) -> Result<Checked, CliError> {
    check_live(cx, fs, host, rng, args, net, root, opts, crate::names::UnsafePolicy::Allow, shown, phases, out, err, None, None, None, None, crate::store::StoreTeardown::Drop)
}

/// The stored answer the live root `root` names, found unreadable at its OPEN (`why`): a hole
/// ([`crate::engine_answer::Unreadable::is_hole`]) is an error naming the root and the record,
/// never a quiet rebuild (rule 3); anything else (an older pointer form, a torn write, a record
/// that does not decode) is handed back for the caller to report and answer in full. At the
/// open the answer's group is whole or gone: its roots are set in one commit and evicted and
/// expired together (blaze-cas core.rs `fate_head`, budget_tests
/// `an_evicted_group_goes_whole_and_its_head_never_dangles`).
fn hole_is_an_error(root: &str, why: crate::engine_answer::Unreadable) -> Result<crate::engine_answer::Unreadable, CliError> {
    if !why.is_hole() {
        return Ok(why);
    }
    let mut name = blaze_own::FixedString::<96>::new();
    // A refusal is kept in `name` (sticky) and printed by the error as its length.
    let _ = name.try_push_str(root);
    Err(EngineCheckError::AnswerHole { root: name, why }.into())
}

/// Extracts an [`crate::engine_answer::Unreadable`] reason when reading a lazy page or standing
/// outline record of a prior stored answer fails MID-COMMAND because that record is no longer in
/// the store. A legitimate miss, unlike a hole at the open ([`hole_is_an_error`]): the answer was
/// whole when this command opened it, and another process replaced it since (a shared workspace
/// base whose writer moved on and unrooted its slot, a second command on this checkout saving
/// over it) and its cleanup swept the old records; no lease of this command keeps roots it only
/// reads. Matches the stated contract in `engine_answer.rs` (`Unreadable::Pages` /
/// `Unreadable::Missing`): report the unreadable prior answer visibly and answer in full once,
/// overwriting the checkout's stored answer with a complete one.
fn missing_stored_record(error: &CliError) -> Option<crate::engine_answer::Unreadable> {
    #[cfg(test)]
    if IGNORE_STORED_HEAD_MISSING.get()
        && matches!(error, CliError::EngineCheck(EngineCheckError::StoredHeadMissing { .. }))
    {
        return None;
    }
    #[cfg(test)]
    if IGNORE_STORED_START_PAGE_MISSING.get()
        && matches!(error, CliError::EngineCheck(EngineCheckError::StartPage { .. } | EngineCheckError::StartNoAnswer { .. }))
    {
        return None;
    }
    match error {
        CliError::EngineCheck(
            EngineCheckError::Engine(EngineError::Last {
                error: blaze_engine::last::LastError::Pages(missing @ blaze_engine::pages::PagesError::Missing { .. }),
            })
            | EngineCheckError::StartPage {
                why: blaze_engine::last::LastError::Pages(missing @ blaze_engine::pages::PagesError::Missing { .. }),
                ..
            },
        ) => Some(crate::engine_answer::Unreadable::Pages(*missing)),
        CliError::EngineCheck(
            EngineCheckError::Engine(EngineError::Last {
                error: blaze_engine::last::LastError::Pages(reach @ blaze_engine::pages::PagesError::Reach { .. }),
            })
            | EngineCheckError::StartPage {
                why: blaze_engine::last::LastError::Pages(reach @ blaze_engine::pages::PagesError::Reach { .. }),
                ..
            },
        ) => Some(crate::engine_answer::Unreadable::Pages(*reach)),
        CliError::EngineCheck(EngineCheckError::StartNoAnswer { why: Some(why) }) if why.is_hole() => Some(*why),
        CliError::EngineCheck(
            EngineCheckError::StoredHeadMissing { key, .. }
            | EngineCheckError::MissingAnswerPayload { key, .. }
            | EngineCheckError::OutlineBack(crate::engine_store::OutlineBack::Missing { key, .. }),
        ) => {
            Some(crate::engine_answer::Unreadable::Missing { key: *key })
        }
        _ => None,
    }
}

#[cfg(test)]
std::thread_local! {
    pub(crate) static IGNORE_STORED_HEAD_MISSING: core::cell::Cell<bool> = const { core::cell::Cell::new(false) };
    pub(crate) static IGNORE_STORED_START_PAGE_MISSING: core::cell::Cell<bool> = const { core::cell::Cell::new(false) };
}

/// How [`checking`] recovers when a prior stored answer's lazy page or standing outline is missing.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum StoredRecovery {
    /// Normal check: load this checkout's own answer (falling back to a compatible base if absent,
    /// unreadable, or from an older binary while a current-binary workspace base exists).
    Normal,
    /// Retry after a lazy missing record in this checkout's own answer: skip the checkout's own
    /// root and `exclude` pointer, try another worktree's compatible workspace base, else rebuild
    /// cleanly in full.
    SkipOwn { exclude: blaze_drive::Key },
    /// Rebuild cleanly from no stored answer.
    Fresh,
}

impl StoredRecovery {
    pub(crate) fn after_missing(
        self,
        error: &CliError,
        used_pointer: Option<(blaze_drive::Key, bool)>,
        allow_stale_fallback: bool,
    ) -> Option<(Self, crate::engine_answer::Unreadable)> {
        let unreadable = missing_stored_record(error)?;
        let next = match (self, used_pointer) {
            (Self::Normal, Some((exclude, false))) if allow_stale_fallback => Self::SkipOwn { exclude },
            _ => Self::Fresh,
        };
        Some((next, unreadable))
    }
}

/// After printing, a vanished carried payload can only prevent saving the answer.
pub(crate) fn missing_carried_save_payload(
    error: &CliError,
    had_stored: bool,
    changed: impl FnOnce(Name) -> bool,
) -> bool {
    matches!(error, CliError::EngineCheck(EngineCheckError::MissingAnswerPayload { name, .. })
        if had_stored && !changed(*name))
}

/// Where a check's stored answer came from (the profile's `base:` line). The base is chosen
/// once per attempt from facts read before any task (the own pointer, its tools, its lines, its
/// root; engine_answer.rs "THE TOOLS" and the worktree bases), and an attempt that finds a record
/// of its base missing mid-check starts again ([`StoredRecovery`], bounded: at most two). What
/// was not used, and why, is kept here, never dropped: a base adopted in place of the
/// checkout's own answer says why the own one was not read.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct BaseLine {
    pub(crate) from: BaseFrom,
    /// Why this checkout's own answer is not the base, when it is not and one was there.
    pub(crate) own_not_used: Option<OwnNotUsed>,
    /// Attempts that found a record of their base missing and started again.
    pub(crate) recoveries: u32,
    /// What the first such attempt found missing.
    pub(crate) first_missing: Option<crate::engine_answer::UnreadableKind>,
}

/// Why a check did not start from this checkout's own stored answer of its scope.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum OwnNotUsed {
    /// It could not be read (its pointer, its lines, its root or its reach roots).
    Unreadable(crate::engine_answer::UnreadableKind),
    /// It was written by other tools and a base under today's tools was found.
    ToolsMoved,
}

impl fmt::Display for OwnNotUsed {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            OwnNotUsed::Unreadable(kind) => write!(f, "unreadable ({kind})"),
            OwnNotUsed::ToolsMoved => f.write_str("written by other tools"),
        }
    }
}

impl BaseLine {
    /// The line of an attempt that has read no base yet.
    const NONE: BaseLine = BaseLine { from: BaseFrom::Nothing, own_not_used: None, recoveries: 0, first_missing: None };

    /// Records that `from` replaced this checkout's own answer for `why`.
    fn adopted(&mut self, from: FallbackFrom, why: OwnNotUsed) {
        self.from = BaseFrom::of(from);
        self.own_not_used = Some(why);
    }
}

/// Which stored answer a check's base is.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum BaseFrom {
    /// None: the check answers in full (`--fresh`, no answer anywhere, or a recovery's last step).
    Nothing,
    /// This checkout's own answer of its scope.
    Own,
    /// This checkout's whole-workspace answer, narrowed to a scoped request.
    OwnWhole,
    /// This checkout's scoped answer (e.g. from `blaze run`), widened to a whole-workspace check.
    OwnScoped,
    /// Another worktree's workspace base.
    OtherWorkspace,
    /// The home's toolchain-only base.
    Toolchain,
}

impl fmt::Display for BaseLine {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let from = match self.from {
            BaseFrom::Nothing => "none: answered in full",
            BaseFrom::Own => "this checkout's own answer",
            BaseFrom::OwnWhole => "this checkout's whole-workspace answer",
            BaseFrom::OwnScoped => "this checkout's scoped answer",
            BaseFrom::OtherWorkspace => "another worktree's workspace base",
            BaseFrom::Toolchain => "the home's toolchain base",
        };
        write!(f, "base         {from}")?;
        if let Some(why) = &self.own_not_used {
            write!(f, "; this checkout's own answer not used: {why}")?;
        }
        if self.recoveries > 0 {
            write!(f, "; started again {} time(s) after a record of the base went missing", self.recoveries)?;
            if let Some(first) = &self.first_missing {
                write!(f, ", first: {first}")?;
            }
        }
        Ok(())
    }
}

/// Which base [`checking`]'s base lookup (`open_fallback_base`) found.
#[derive(Clone, Copy, PartialEq, Eq)]
enum FallbackFrom {
    /// This checkout's own whole-workspace answer (`whole_root`) reused by a scoped check.
    OwnWhole,
    /// This checkout's own scoped answer (`<base_root>.s.<hex>[.t.<triple>]`) reused by a whole
    /// or sibling scoped check.
    OwnScoped,
    /// Another worktree's workspace base from `BASES_ROOT`.
    OtherWorkspace,
    /// The home-wide pre-warmed toolchain-only base (`tool-base.*`).
    Toolchain,
}

impl BaseFrom {
    fn of(from: FallbackFrom) -> BaseFrom {
        match from {
            FallbackFrom::OwnWhole => BaseFrom::OwnWhole,
            FallbackFrom::OwnScoped => BaseFrom::OwnScoped,
            FallbackFrom::OtherWorkspace => BaseFrom::OtherWorkspace,
            FallbackFrom::Toolchain => BaseFrom::Toolchain,
        }
    }
}

/// Lazy handle to the 79 KiB [`crate::engine_status::Board`]: allocated upfront only when an
/// eager watcher (`--status-every` or live TUI) runs beside `checking`, and deferred until after
/// certificate checks otherwise so sub-15 ms certificate hits allocate 0 bytes and spawn 0 threads.
enum BoardSlot<'b, 'f> {
    Ready(&'b crate::engine_status::Board<'f>),
    Lazy {
        slot: &'b mut Option<blaze_own::Box<crate::engine_status::Board<'f>, blaze_own::Alloc<'static>>>,
        asking: crate::engine_status::Asking<'f>,
        began: core::time::Duration,
        workers: u16,
    },
}

impl<'b, 'f> BoardSlot<'b, 'f> {
    fn get_or_init(self, heap: &'static blaze_own::Heap) -> &'b crate::engine_status::Board<'f> {
        match self {
            BoardSlot::Ready(board) => board,
            BoardSlot::Lazy { slot, asking, began, workers } => slot.get_or_insert_with(|| board_in(heap, &asking, began, workers)),
        }
    }
}

/// Finishes the store after `checking`: when `reuse_store` is `None` (`blaze check`), runs the
/// normal `after_answer_printed` (commits and drops `opened.lent`); when `Some(slot)` (`blaze run`
/// / `test` / `ci` / `export`), commits any uncommitted puts in place (`slices = 0`, 0-commit
/// no-op on certified runs) and hands `opened` back to `check_and_open` so `Standing` reuses the
/// open store without double-opening.
fn finish_store_for_check(
    cx: &Cx,
    opened: crate::store::Opened,
    reuse_store: Option<&mut Option<crate::store::Opened>>,
    teardown: crate::store::StoreTeardown,
    clock: &bstd::clock::Clock,
    err: &Out,
) -> Result<crate::store::roots::CleanupLine, CliError> {
    match reuse_store {
        None => crate::store::after_answer_printed_with(cx, opened.lent, &opened.home, false, teardown, clock, err),
        Some(slot) => {
            let cleanup = if opened.lent.needs_commit() {
                let cleanup = crate::store::plain_place::after_answer(cx, &opened.lent, 0)?.cleanup;
                // `after_answer` released the check phase's lease (`Plain::release_lease`,
                // setting `released = true`). Re-arm automatic lease acquisition before handing
                // the reused store to `Standing` (`blaze build`/`run`/`test`/`ci`) so any
                // mid-command commits (such as `HomeCodeStore` past `COMMIT_BYTES`) acquire a
                // fresh lease and cannot be swept by concurrent `blaze gc --background` before
                // the command commits its closing roots.
                opened.lent.rearm_lease();
                cleanup
            } else {
                let named = opened.lent.named();
                let before = opened.lent.put_tally();
                crate::store::roots::CleanupLine {
                    roots: named.roots,
                    keys: named.keys,
                    indexed: named.indexed,
                    swept_bytes: 0,
                    slices: 0,
                    carried: opened.lent.carried(),
                    leases: u32::try_from(opened.lent.leases_len()).unwrap_or(u32::MAX),
                    put: crate::store::roots::PutLine {
                        before_answer: before,
                        after_answer: blaze_cas::plain::PutTally::default(),
                    },
                }
            };
            *slot = Some(opened);
            Ok(cleanup)
        }
    }
}

#[expect(clippy::too_many_arguments, reason = "the command's edge: each argument one specific capability")]
fn check_live<'f, 's: 'f>(
    cx: &'f Cx,
    fs: &bstd::fs::Fs,
    host: &bstd::host::Host,
    rng: &mut bstd::rng::Rng,
    args: Option<&bstd::args::Args>,
    net: Option<&bstd::net::Net>,
    root: &Dir<ReadWrite>,
    opts: Opts<'f>,
    unsafe_policy: crate::names::UnsafePolicy,
    shown: &mut print::Shown<'f>,
    phases: &mut Phases,
    out: &Out,
    err: &Out,
    live: Option<&(dyn blaze_screen::Watch + Sync)>,
    lazy_sdk: Option<&LazySdk<'s>>,
    shared_probes: Option<&crate::scripts::SharedCommandProbes>,
    reuse_store: Option<&mut Option<crate::store::Opened>>,
    teardown: crate::store::StoreTeardown,
) -> Result<Checked, CliError> {
    check_live_from(
        cx,
        fs,
        host,
        rng,
        args,
        net,
        root,
        opts,
        unsafe_policy,
        shown,
        phases,
        out,
        err,
        live,
        lazy_sdk,
        shared_probes,
        reuse_store,
        teardown,
        StoredRecovery::Normal,
        None,
    )
}

#[expect(clippy::too_many_arguments, reason = "the command's edge: each argument one specific capability")]
fn check_live_from<'f, 's: 'f>(
    cx: &'f Cx,
    fs: &bstd::fs::Fs,
    host: &bstd::host::Host,
    rng: &mut bstd::rng::Rng,
    args: Option<&bstd::args::Args>,
    net: Option<&bstd::net::Net>,
    root: &Dir<ReadWrite>,
    opts: Opts<'f>,
    unsafe_policy: crate::names::UnsafePolicy,
    shown: &mut print::Shown<'f>,
    phases: &mut Phases,
    out: &Out,
    err: &Out,
    live: Option<&(dyn blaze_screen::Watch + Sync)>,
    lazy_sdk: Option<&LazySdk<'s>>,
    shared_probes: Option<&crate::scripts::SharedCommandProbes>,
    mut reuse_store: Option<&mut Option<crate::store::Opened>>,
    teardown: crate::store::StoreTeardown,
    initial_recovery: StoredRecovery,
    initial_unreadable: Option<crate::engine_answer::Unreadable>,
) -> Result<Checked, CliError> {
    #[cfg(test)]
    stack_probe::at("check");
    // Where the check stands, said when asked or stopped (engine_status.rs), the watcher
    // beside it only when periodic lines or a live TUI sink are active (otherwise `Board` is
    // allocated lazily after certificate checks and `watch_signals` wraps only `Driving::Phases`).
    let asking = opts.status;
    let clock = phases.clock().clone();
    let heap = opts.heap;
    let total_workers = u16::try_from(cx.workers()).unwrap_or(u16::MAX);
    let eager_watch = asking.every.is_some() || live.is_some();
    let mut board: Option<blaze_own::Box<crate::engine_status::Board<'_>, blaze_own::Alloc<'static>>> =
        eager_watch.then(|| board_in(heap, &asking, phases.now().since_start(), total_workers));
    let mut active = None;
    let mut printed = false;
    #[cfg(test)]
    let allow_stale_fallback = crate::engine_answer::base_plant() != crate::engine_answer::BasePlant::NoStaleFallback;
    #[cfg(not(test))]
    let allow_stale_fallback = true;
    let mut recovery = initial_recovery;
    let mut prior_unreadable = initial_unreadable;
    // THE RECOVERY, decided here once (rule 78), by the contract of `missing_stored_record`: a
    // check whose base names a record no longer in the store, before it printed anything,
    // starts again from another base (`SkipOwn`) and then from none (`Fresh`): at most two
    // more attempts, each counted on the profile's `base:` line with what the first found
    // missing. Nothing printed is repeated; under `--driver=ready` or `--fresh` the error stops.
    let mut recoveries: u32 = 0;
    let mut first_missing: Option<crate::engine_answer::UnreadableKind> = None;
    let (result, request_mem_slot) = loop {
        let mut used_pointer: Option<(blaze_drive::Key, bool)> = None;
        // Lazily initialized on first arena use (after certified no-op checks) so certified
        // no-op `blaze check` never issues a 64 GiB `mmap` + `munmap`; on one-shot native CLI
        // exit, forgotten after `checking` succeeds so the kernel reclaims it in one shot.
        let request_mem_slot: core::cell::OnceCell<crate::engine_phase_mem::RequestMem> = core::cell::OnceCell::new();
        let attempt = {
            let prior = prior_unreadable.take();
            let began = phases.now().since_start();
            let reuse = reuse_store.as_deref_mut();
            work::unwinding(|| {
                if let Some(board_ref) = board.as_deref() {
                    crate::engine_status::watched(cx, Some(host), root, err, &clock, board_ref, asking.every, live, || {
                        checking(
                            cx,
                            fs,
                            host,
                            rng,
                            args,
                            net,
                            root,
                            &opts,
                            unsafe_policy,
                            recovery,
                            prior,
                            &mut used_pointer,
                            &mut printed,
                            shown,
                            phases,
                            out,
                            err,
                            BoardSlot::Ready(board_ref),
                            &mut active,
                            live,
                            lazy_sdk,
                            shared_probes,
                            reuse,
                            &request_mem_slot,
                            teardown,
                        )
                    }).map_err(EngineCheckError::Watcher)?
                } else {
                    checking(
                        cx,
                        fs,
                        host,
                        rng,
                        args,
                        net,
                        root,
                        &opts,
                        unsafe_policy,
                        recovery,
                        prior,
                        &mut used_pointer,
                        &mut printed,
                        shown,
                        phases,
                        out,
                        err,
                        BoardSlot::Lazy { slot: &mut board, asking, began, workers: total_workers },
                        &mut active,
                        live,
                        lazy_sdk,
                        shared_probes,
                        reuse,
                        &request_mem_slot,
                        teardown,
                    )
                }
            })
        };
        let next_recovery = match &attempt {
            Ok(Err(error))
                if !printed
                    && !opts.fresh
                    && recovery != StoredRecovery::Fresh
                    && opts.driver != Some(crate::engine_ready_edit::Driver::Ready) =>
            {
                recovery.after_missing(error, used_pointer, allow_stale_fallback)
            }
            _ => None,
        };
        let Some((next, unreadable)) = next_recovery else {
            if recoveries > 0 {
                let line = phases.base.get_or_insert(BaseLine::NONE);
                line.recoveries = recoveries;
                line.first_missing = first_missing;
            }
            break (attempt, request_mem_slot);
        };
        // The attempt's error is the recovery's reason, counted on the profile's `base:` line
        // (`first_missing`): the check starts again, so it is ignored by name (looping dropped it).
        match attempt {
            Ok(Err(error)) => bstd::error::ignored(error, Ignore::Recovered),
            Ok(Ok(_)) | Err(work::Panicked) => {}
        }
        recoveries += 1;
        first_missing.get_or_insert(unreadable.kind());
        board = eager_watch.then(|| board_in(heap, &asking, phases.now().since_start(), total_workers));
        active = None;
        recovery = next;
        prior_unreadable = Some(unreadable);
    };
    let error = match result {
        // Unboxed once, here ([`BoxedChecked`]): the caller's return slot is the one copy.
        Ok(Ok(checked)) => {
            if !cfg!(test) && !cx.is_simulated() && teardown == crate::store::StoreTeardown::ForgetForExit {
                core::mem::forget(request_mem_slot);
            }
            return Ok(blaze_own::Box::into_inner(checked));
        }
        // The signal handler already published the stopped status.
        Ok(Err(error @ CliError::EngineCheck(EngineCheckError::Stopped { .. }))) => return Err(error),
        Ok(Err(error)) if active.is_none() && board.as_ref().is_none_or(|b| b.stage().is_none()) => return Err(error),
        Ok(Err(error)) => error,
        Err(work::Panicked) => CliError::Panicked { command: "engine-check" },
    };
    let board: &crate::engine_status::Board<'_> = board.get_or_insert_with(|| board_in(heap, &asking, phases.now().since_start(), total_workers));
    // The scope has joined. Its live counts include the phase that failed before merge.
    // Use the caller's heap here: a full request frame can itself be the reason for the stop.
    let mut text = match (active, board.stage()) {
        (Some(phase), _) => bstd::mem::format_in!(heap.alloc(), "failed in phase {:?} wave {}: {error}\n", phase.stage, phase.wave),
        (None, Some(stage)) => bstd::mem::format_in!(heap.alloc(), "failed after stage {stage:?}: {error}\n"),
        (None, None) => bstd::mem::format_in!(heap.alloc(), "failed before the first stage: {error}\n"),
    };
    let formatted = crate::engine_status::write_status(board, crate::engine_status::Heading::End, board.now(&clock), &mut text).and_then(|()| write!(text, "{phases}"));
    // The check's own error is the one returned: a failed profile of it is ignored by name (each
    // `?` here returned the profile's error and dropped the check's).
    let profiled = match formatted {
        Ok(()) => failed_profile(cx, root, err, text.as_bytes()),
        Err(core::fmt::Error) => Err(CliError::Text { what: "could not format the failed engine-check profile" }),
    };
    if let Err(also) = profiled {
        bstd::error::ignored(also, Ignore::AfterFailure);
    }
    Err(error)
}

/// The failed check's profile `text` published at the checkout's profile path, then written to
/// `err` ([`check`]'s failure path): published first, so a closed error stream still leaves it.
fn failed_profile(cx: &Cx, root: &Dir<ReadWrite>, err: &Out, text: &[u8]) -> Result<(), CliError> {
    crate::print::ensure_checkout_ignore(cx, root)?;
    root.publish(cx, &Path::new(print::PROFILE)?, bstd::fs::Content::bytes(text), bstd::fs::Durable::No)?;
    err.write_all(cx, text)?;
    err.flush(cx)?;
    Ok(())
}

/// The check's status board ([`crate::engine_status::Board`]) boxed on the process heap, made in
/// this call: its task slots are tens of KiB, so made in [`check`]'s own frame the value and its
/// move sat there twice for the whole command (rule 54: no command frame holds a fixed table by
/// value). A box, not the request's frame: the board's largest bodies own their labels, so its
/// drop must run.
#[inline(never)]
fn board_in<'f>(
    heap: &'static blaze_own::Heap,
    asking: &crate::engine_status::Asking<'f>,
    began: core::time::Duration,
    workers: u16,
) -> blaze_own::Box<crate::engine_status::Board<'f>, blaze_own::Alloc<'static>> {
    let board = blaze_own::Box::new_in(crate::engine_status::Board::new(asking, began), heap.alloc());
    board.set_workers(workers);
    board
}

/// What [`checking`] hands back through [`check`]'s wrappers (the unwind guard, the status
/// watcher and its thread scope): [`Checked`] boxed on the process heap, so each wrapper's
/// frame holds a pointer, never the 7 KiB value. By value, a debug build kept a copy of the
/// `Result` in every wrapper frame and its moves: ~199 KiB between `check` and `checking`
/// (wave-1119 t59 frames: `watched` 47 KiB, its scope 34 KiB, `check`'s closure 31 KiB,
/// `catch_unwind` 23 KiB and two `do_call`s of 16 KiB), all under every stage's frames (rule 54).
type BoxedChecked = blaze_own::Box<Checked, blaze_own::Alloc<'static>>;

/// `make`'s value boxed on the process heap, made in this call: a debug build keeps the value
/// and its move in the frame that makes it, so a stage's fixed table made inline in
/// [`checking`] sat there for the whole command (rule 54); made here, only the box's pointer
/// does. A box, not the request's frame: the value's drop must run.
#[inline(never)]
fn made_boxed<T>(heap: &'static blaze_own::Heap, make: impl FnOnce() -> T) -> blaze_own::Box<T, blaze_own::Alloc<'static>> {
    blaze_own::Box::new_in(make(), heap.alloc())
}

/// Lazily initializes `slot`'s [`crate::engine_phase_mem::RequestMem`] on first arena use so
/// certified no-op checks skip the 64 GiB virtual reservation (`mmap` + `munmap`).
fn request_mem_of(slot: &core::cell::OnceCell<crate::engine_phase_mem::RequestMem>) -> Result<&crate::engine_phase_mem::RequestMem, CliError> {
    if let Some(mem) = slot.get() {
        return Ok(mem);
    }
    let mem = crate::engine_phase_mem::RequestMem::new()?;
    let _ = slot.set(mem);
    slot.get().ok_or_else(|| CliError::Text { what: "the request's arena was not initialized" })
}

/// Whether writing `.blaze/profile.txt` needs to check/create `.blaze/.gitignore`.
#[derive(Clone, Copy, PartialEq, Eq)]
enum CheckoutIgnore {
    Ensure,
    AlreadyPresent,
}

#[inline(never)]
fn open_stored<'a>(
    root: &'a blaze_engine::pages::Root<'a>,
    snapshot: &'a blaze_cas::plain::Snapshot<SharedAlloc<'a>>,
    headers: &'a blaze_engine::pages::Headers,
    alloc: SharedAlloc<'a>,
) -> crate::engine_answer::Stored<'a> {
    crate::engine_answer::Stored::new(root, snapshot, headers, blaze_engine::pages::Check::Store, alloc)
}

struct CheckedSetup<'f, 'h> {
    elided_macros: std::vec::Vec<blaze_ids::ContentId, std::alloc::Global>,
    laid: Option<blaze_own::Box<crate::units::Laid<'f>, blaze_own::Alloc<'static>>>,
    standing_lock: Option<crate::fetch::Lockfile<'f>>,
    standing_members: Option<Vec<crate::graph::CheckoutDir, &'f Frame>>,
    rows: Rows<'f>,
    discovered: crate::engine_units::Discovered<'f>,
    outlined: SVec<'h, Outlined<'h>>,
    file_counts: Files,
    skipped: Skipped<'h>,
    file_places: SVec<'h, (Name, blaze_engine::pages::FilePlace)>,
    names: Option<NamesStage<'f>>,
    graph: Option<blaze_drive::Input>,
    deferred: SVec<'h, u32>,
    slots: Option<u32>,
    found_places: SVec<'h, (Name, blaze_engine::pages::FilePlace)>,
    planned: SVec<'h, Planned>,
    given_answers: SVec<'h, (Name, blaze_ids::ContentId)>,
    ready_woken: Option<(SVec<'h, Name>, crate::engine_ready_edit::Woke, SVec<'h, Task>)>,
    scoped: Option<ScopedUnits>,
    eager_bodies: Option<ScopedUnits>,
    eager_dep_bodies_skipped: u32,
    eager_target_bodies_skipped: u32,
    lint_texts: SVec<'h, InHandLintText>,
    resplit_sidecars: SVec<'h, ResplitSidecarEntry<'h>>,
}

fn crate_named(world: Option<&crate::names::Names<'_>>, at: usize, tail: &str, into: &mut dyn core::fmt::Write) -> bool {
    world.is_some_and(|world| into.write_fmt(format_args!("{}{tail}", world.crate_label(at).0)).is_ok())
}

#[expect(clippy::too_many_arguments, reason = "fallback base lookup helper")]
fn open_fallback_base<'m, 'f: 'm, 'a, D: blaze_core::Driver, S: crate::store::Sharing>(
    cx: &Cx,
    store: &mut crate::store::CommandStore<'m, '_, D, S>,
    lent: &blaze_cas::plain::Lent<D, crate::store::StoreAlloc>,
    root: &Dir<ReadWrite>,
    check_scope: CheckScope<'_>,
    whole_root: &str,
    answer_root: &str,
    toolchain: blaze_toolchain::ToolchainId,
    target: crate::graph::TargetTriple,
    tools: &blaze_engine::Tools,
    exclude: Option<blaze_drive::Key>,
    require_current_tools: bool,
    include_tool_base: bool,
    alloc: blaze_own::SharedAlloc<'a>,
    frame: &'f Frame,
) -> Result<Option<(crate::engine_answer::LoadedBase<'m, 'a>, FallbackFrom)>, CliError> {
    if !check_scope.is_whole()
        && let Some(loaded) = crate::engine_answer::open_named_base(
            cx,
            store,
            lent,
            whole_root,
            crate::engine_answer::ReachCheck::Sharded(whole_root),
            tools,
            exclude,
            require_current_tools,
            alloc,
            frame,
        )?
    {
        return Ok(Some((loaded, FallbackFrom::OwnWhole)));
    }
    // Reuse this checkout's richest warm scoped answer (`<base_root>.s.<hex>`, or
    // `<base_root>.s.<hex>.t.<triple>` on cross targets) when no whole-workspace answer stands
    // yet: lets `blaze check` after `blaze run`, layered `blaze check -p A -> blaze check -p B`,
    // and `blaze build -p B --bin ...` (`CheckScope::Export`) after `blaze check -p B` reuse
    // standing checked items instead of rebuilding from `tool-base`.
    let target_suffix = (!target.is_host()).then(|| bstd::mem::format_in!(frame, ".t.{}", target.as_str()));
    let base_root = match target_suffix.as_ref() {
        Some(suffix) => whole_root.strip_suffix(suffix.as_str()).unwrap_or(whole_root),
        None => whole_root,
    };
    let scoped_prefix = bstd::mem::format_in!(frame, "{base_root}.s.");
    let mut scoped_names: Vec<bstd::mem::String<&'f Frame>, &'f Frame> = Vec::new_in(frame);
    for (name, _) in lent.roots() {
        let name_str = name.as_str();
        if name_str == answer_root {
            continue;
        }
        let Some(after_prefix) = name_str.strip_prefix(scoped_prefix.as_str()) else {
            continue;
        };
        let Some(scope_hex) = (match target_suffix.as_ref() {
            Some(suffix) => after_prefix.strip_suffix(suffix.as_str()),
            None => Some(after_prefix),
        }) else {
            continue;
        };
        if !scope_hex.is_empty() && !scope_hex.contains('.') {
            scoped_names.push(bstd::mem::format_in!(frame, "{name_str}"));
        }
    }
    const MAX_SCOPED_BASE_CANDIDATES: usize = 64;
    scoped_names.sort_unstable();
    let mut ranked: Vec<(bool, u32, usize, usize), &'f Frame> = Vec::new_in(frame);
    for (idx, scoped_name) in scoped_names.iter().enumerate().take(MAX_SCOPED_BASE_CANDIDATES) {
        if let Some(Ok(ptr)) = crate::engine_answer::load_pointer_from_lent(lent, scoped_name.as_str())? {
            if exclude == Some(ptr.key) {
                continue;
            }
            let current = ptr.certifies_under(tools);
            if require_current_tools && !current {
                continue;
            }
            ranked.push((current, ptr.facts.files, ptr.leaves.len(), idx));
        }
    }
    ranked.sort_unstable_by(|a, b| {
        b.0.cmp(&a.0)
            .then_with(|| b.1.cmp(&a.1))
            .then_with(|| b.2.cmp(&a.2))
            .then_with(|| a.3.cmp(&b.3))
    });
    for (_, _, _, idx) in ranked.into_iter() {
        let scoped_name = scoped_names[idx].as_str();
        if let Some(loaded) = crate::engine_answer::open_named_base(
            cx,
            store,
            lent,
            scoped_name,
            crate::engine_answer::ReachCheck::Sharded(scoped_name),
            tools,
            exclude,
            require_current_tools,
            alloc,
            frame,
        )? {
            return Ok(Some((loaded, FallbackFrom::OwnScoped)));
        }
    }
    if let Some(loaded) = crate::engine_answer::open_base_for_tools(cx, store, lent, root, tools, exclude, require_current_tools, alloc, frame)? {
        return Ok(Some((loaded, FallbackFrom::OtherWorkspace)));
    }
    if include_tool_base
        && let Some(loaded) = crate::engine_answer::open_toolchain_base(cx, store, lent, toolchain, target, tools, alloc, frame)?
    {
        return Ok(Some((loaded, FallbackFrom::Toolchain)));
    }
    Ok(None)
}

/// [`check`] under its board.
#[expect(clippy::too_many_arguments, reason = "the command's edge: each argument one handle of it")]
fn checking<'f, 's: 'f>(
    cx: &'f Cx,
    fs: &bstd::fs::Fs,
    host: &bstd::host::Host,
    rng: &mut bstd::rng::Rng,
    args: Option<&bstd::args::Args>,
    net: Option<&bstd::net::Net>,
    root: &Dir<ReadWrite>,
    opts: &Opts<'f>,
    unsafe_policy: crate::names::UnsafePolicy,
    recovery: StoredRecovery,
    prior_unreadable: Option<crate::engine_answer::Unreadable>,
    used_pointer: &mut Option<(blaze_drive::Key, bool)>,
    printed_out: &mut bool,
    shown: &mut print::Shown<'f>,
    phases: &mut Phases,
    out: &Out,
    err: &Out,
    board_slot: BoardSlot<'_, 'f>,
    active: &mut Option<Phase>,
    live: Option<&(dyn blaze_screen::Watch + Sync)>,
    lazy_sdk: Option<&LazySdk<'s>>,
    shared_probes: Option<&crate::scripts::SharedCommandProbes>,
    mut reuse_store: Option<&mut Option<crate::store::Opened>>,
    request_mem_slot: &core::cell::OnceCell<crate::engine_phase_mem::RequestMem>,
    teardown: crate::store::StoreTeardown,
) -> Result<BoxedChecked, CliError> {
    #[cfg(test)]
    stack_probe::at("checking");
    let &Opts { tools, producers, workers, toolchain, heap, place, fresh, heads_from, head_units, head_jobs, head_sources, frame, scope_reads, unreadable: planted_unreadable, body_locals, status: _, origin, remote_cas, names_oracle, reflect_patches, driver, ready_plant, scope: check_scope, skip_lints } = opts;
    // The oracle compares every crate's names, so every crate is entered: no stored answer read.
    let fresh = fresh || recovery == StoredRecovery::Fresh || names_oracle.on();
    let erased = blaze_own::Erased::new(frame);
    // The one store, reused from `check_and_open` when already opened (warm `blaze test`
    // selection) else opened here, committed after the answer.
    let (opened, store_reused) = match reuse_store.as_deref_mut().and_then(Option::take) {
        Some(opened) => (opened, true),
        None => (
            crate::store::open_for_command(cx, fs, host, rng, place.home_root(), place.max_store_bytes, root, place.checkout, phases.clock(), err, heap)?,
            false,
        ),
    };
    crate::store::take::before_first_phase(cx, args, fs, net, &opened, toolchain, phases, err, heap)?;
    if let Some(remote_cas) = remote_cas {
        remote_cas.before_plan(cx, fs, &opened.lent, frame)?;
        phases.mark_cx(cx, "remote CAS boot seed & bloom", frame);
    }
    let mut store = crate::store::CommandStore::new(cx, &opened.lent, false, opened.open_ns, origin, phases.clock().clone(), err, erased.handle())?;
    store.set_remote_cas(remote_cas);
    if !store_reused {
        phases.mark_cx(cx, "store open", frame);
    }
    // 0. The stored answer (engine_answer.rs): its pointer, then the sweep of what it read.
    // Nothing moved, nothing owed and no findings kept: the certificate, from the pointer alone.
    let whole_root = crate::engine_answer::root_name_for_target(place.checkout, place.target, frame);
    let answer_root = crate::engine_answer::scoped_root_name_for_target(place.checkout, check_scope, place.target, frame);
    let view_slot = crate::engine_lines::ViewSlot::load(&opened.lent, answer_root.as_str(), fresh, shown, &tools, frame)?;
    #[cfg(test)]
    let allow_stale_fallback = crate::engine_answer::base_plant() != crate::engine_answer::BasePlant::NoStaleFallback;
    #[cfg(not(test))]
    let allow_stale_fallback = true;
    // The pointer and the last request's lines, in a frame of their own ([`own_frame`]).
    let (mut unreadable, mut pointer, mut last_lines, mut preopened_root, mut other_checkout, mut own_whole, mut own_scoped, mut base_aux, mut base_line) = own_frame(|| -> Result<_, CliError> {
        let mut unreadable: Option<crate::engine_answer::Unreadable> = prior_unreadable;
        let mut base_line = BaseLine::NONE;
        let mut pointer = None;
        let mut last_lines = None;
        let mut preopened_root: Option<blaze_engine::pages::Root<'_>> = None;
        let mut other_checkout = false;
        let mut own_whole = false;
        let mut own_scoped = false;
        let mut base_aux = crate::engine_answer::BaseAux::default();
        if !fresh {
            match recovery {
                StoredRecovery::SkipOwn { exclude } => {
                    if let Some((loaded, from)) = open_fallback_base(cx, &mut store, &opened.lent, root, check_scope, &whole_root, &answer_root, toolchain, place.target, &tools, Some(exclude), false, false, request_mem_of(request_mem_slot)?.shared(), frame)?
                        && from != FallbackFrom::Toolchain
                    {
                        pointer = Some(loaded.pointer);
                        last_lines = Some(loaded.lines);
                        preopened_root = Some(loaded.root);
                        base_aux = loaded.aux;
                        other_checkout = from != FallbackFrom::OwnWhole;
                        own_whole = from == FallbackFrom::OwnWhole;
                        own_scoped = from == FallbackFrom::OwnScoped;
                        // The missing record the last attempt met is said on the `base:` line
                        // (its recoveries) and as why the own answer is not read: not printed.
                        if let Some(missing) = unreadable.take() {
                            base_line.adopted(from, OwnNotUsed::Unreadable(missing.kind()));
                        } else {
                            base_line.from = BaseFrom::of(from);
                        }
                    }
                    phases.mark_cx(cx, "stored answer's pointer read", frame);
                    phases.mark_cx(cx, "stored answer's lines read", frame);
                }
                StoredRecovery::Normal => {
                    match crate::engine_answer::load_pointer(cx, &mut store, &answer_root)? {
                        // No answer of this scope's own: first check this checkout's own
                        // whole-workspace pointer (without eagerly opening its root directory so
                        // a clean 0-edit scoped check takes the zero-page certificate hot path!),
                        // else fall back to this checkout's scoped answer, another worktree's
                        // workspace base, or `tool-base`.
                        None => {
                            let mut loaded_own_whole = false;
                            // The checkout's whole answer, when it is readable; a hole in it is an
                            // error ([`hole_is_an_error`]), any other refusal leaves it unused.
                            let whole = if check_scope.is_whole() {
                                None
                            } else {
                                match crate::engine_answer::load_pointer(cx, &mut store, &whole_root)? {
                                    Some(Ok(whole_ptr)) => match crate::engine_answer::load_lines_in(cx, &mut store, whole_ptr.lines, frame, heap.shared())? {
                                        Ok(lines) => Some((whole_ptr, lines)),
                                        Err(why) => {
                                            let _not_a_hole = hole_is_an_error(whole_root.as_str(), why)?;
                                            None
                                        }
                                    },
                                    Some(Err(why)) => {
                                        let _not_a_hole = hole_is_an_error(whole_root.as_str(), why)?;
                                        None
                                    }
                                    None => None,
                                }
                            };
                            if let Some((whole_ptr, lines)) = whole {
                                pointer = Some(whole_ptr);
                                last_lines = Some(lines);
                                own_whole = true;
                                loaded_own_whole = true;
                                base_line.from = BaseFrom::OwnWhole;
                            }
                            if !loaded_own_whole
                                && let Some((loaded, from)) = open_fallback_base(cx, &mut store, &opened.lent, root, check_scope, &whole_root, &answer_root, toolchain, place.target, &tools, None, false, true, request_mem_of(request_mem_slot)?.shared(), frame)?
                            {
                                pointer = Some(loaded.pointer);
                                last_lines = Some(loaded.lines);
                                preopened_root = Some(loaded.root);
                                base_aux = loaded.aux;
                                other_checkout = from != FallbackFrom::OwnWhole;
                                own_whole = from == FallbackFrom::OwnWhole;
                                own_scoped = from == FallbackFrom::OwnScoped;
                                base_line.from = BaseFrom::of(from);
                            }
                            phases.mark_cx(cx, "stored answer's pointer read", frame);
                            phases.mark_cx(cx, "stored answer's lines read", frame);
                        }
                        // Unreadable own pointer (an older form, torn): fall back to this
                        // checkout's whole/scoped answer or another worktree's compatible workspace
                        // base instead of rebuilding from `no answer`. A pointer the live root
                        // names that the store does not hold is a hole: an error ([`hole_is_an_error`]).
                        Some(Err(why)) => {
                            let why = hole_is_an_error(answer_root.as_str(), why)?;
                            phases.mark_cx(cx, "stored answer's pointer read", frame);
                            if allow_stale_fallback
                                && let Some((loaded, from)) = open_fallback_base(cx, &mut store, &opened.lent, root, check_scope, &whole_root, &answer_root, toolchain, place.target, &tools, None, false, true, request_mem_of(request_mem_slot)?.shared(), frame)?
                            {
                                pointer = Some(loaded.pointer);
                                last_lines = Some(loaded.lines);
                                preopened_root = Some(loaded.root);
                                base_aux = loaded.aux;
                                other_checkout = from != FallbackFrom::OwnWhole;
                                own_whole = from == FallbackFrom::OwnWhole;
                                own_scoped = from == FallbackFrom::OwnScoped;
                                base_line.adopted(from, OwnNotUsed::Unreadable(why.kind()));
                                if from == FallbackFrom::Toolchain {
                                    unreadable = Some(why);
                                }
                            } else {
                                unreadable = Some(why);
                            }
                            phases.mark_cx(cx, "stored answer's lines read", frame);
                        }
                        // Readable own pointer:
                        // - If written by current tools: keep zero-overhead certificate hot path
                        //   (no `open_root`, no `BASES_ROOT` read unless lines fail).
                        // - If written by older tools (`!certifies_under(&tools)`): prefer this
                        //   checkout's whole/scoped answer or another worktree's current-binary
                        //   workspace base when one exists; otherwise keep this checkout's own
                        //   answer (`ToolsMoved`) so only moved kinds run.
                        Some(Ok(own_ptr)) => {
                            phases.mark_cx(cx, "stored answer's pointer read", frame);
                            let mut used_fallback = false;
                            if !own_ptr.certifies_under(&tools)
                                && allow_stale_fallback
                                && let Some((loaded, from)) = open_fallback_base(cx, &mut store, &opened.lent, root, check_scope, &whole_root, &answer_root, toolchain, place.target, &tools, Some(own_ptr.key), true, false, request_mem_of(request_mem_slot)?.shared(), frame)?
                                && from != FallbackFrom::Toolchain
                            {
                                pointer = Some(loaded.pointer);
                                last_lines = Some(loaded.lines);
                                preopened_root = Some(loaded.root);
                                base_aux = loaded.aux;
                                other_checkout = from != FallbackFrom::OwnWhole;
                                own_whole = from == FallbackFrom::OwnWhole;
                                own_scoped = from == FallbackFrom::OwnScoped;
                                used_fallback = true;
                                base_line.adopted(from, OwnNotUsed::ToolsMoved);
                            }
                            if !used_fallback {
                                match crate::engine_answer::load_lines_in(cx, &mut store, own_ptr.lines, frame, heap.shared())? {
                                    Ok(lines) => {
                                        pointer = Some(own_ptr);
                                        last_lines = Some(lines);
                                        base_line.from = BaseFrom::Own;
                                    }
                                    Err(why) => {
                                        let why = hole_is_an_error(answer_root.as_str(), why)?;
                                        if allow_stale_fallback
                                            && let Some((loaded, from)) = open_fallback_base(cx, &mut store, &opened.lent, root, check_scope, &whole_root, &answer_root, toolchain, place.target, &tools, Some(own_ptr.key), false, true, request_mem_of(request_mem_slot)?.shared(), frame)?
                                        {
                                            pointer = Some(loaded.pointer);
                                            last_lines = Some(loaded.lines);
                                            preopened_root = Some(loaded.root);
                                            base_aux = loaded.aux;
                                            other_checkout = from != FallbackFrom::OwnWhole;
                                            own_whole = from == FallbackFrom::OwnWhole;
                                            own_scoped = from == FallbackFrom::OwnScoped;
                                            base_line.adopted(from, OwnNotUsed::Unreadable(why.kind()));
                                            if from == FallbackFrom::Toolchain {
                                                unreadable = Some(why);
                                            }
                                        } else {
                                            unreadable = Some(why);
                                        }
                                    }
                                }
                            }
                            phases.mark_cx(cx, "stored answer's lines read", frame);
                        }
                    }
                }
                StoredRecovery::Fresh => {}
            }
        }
        Ok((unreadable, pointer, last_lines, preopened_root, other_checkout, own_whole, own_scoped, base_aux, base_line))
    })?;
    // The planted control (engine_answer.rs `RootPlant::PerTools`): an answer under other tools
    // is not read, as when the root's name held the tools.
    #[cfg(test)]
    if crate::engine_answer::ROOT_PLANT.with(core::cell::Cell::get) == crate::engine_answer::RootPlant::PerTools
        && pointer.as_ref().is_some_and(|pointer| !pointer.certifies_under(&tools))
    {
        pointer = None;
        last_lines = None;
        preopened_root = None;
        other_checkout = false;
        own_whole = false;
        own_scoped = false;
        base_aux = crate::engine_answer::BaseAux::default();
        base_line = BaseLine::NONE;
    }
    // The base as chosen, on the profile's `base:` line; the root's read below may change it.
    phases.base = Some(base_line);
    // What the stored answer is to this request: the one decision of the certificate and the
    // wake (engine_ready_edit.rs `StoredBase`). Another checkout's answer, or one under other
    // tools, is read as a base whose every row stands or is entered by its own key and reads
    // (engine_answer.rs "THE TOOLS").
    let mut base = match &pointer {
        Some(_) if other_checkout => crate::engine_ready_edit::StoredBase::OtherCheckout,
        Some(pointer) if !pointer.certifies_under(&tools) => crate::engine_ready_edit::StoredBase::ToolsMoved,
        _ => crate::engine_ready_edit::StoredBase::Own,
    };
    *used_pointer = pointer.as_ref().map(|p| (p.key, other_checkout));
    // Which root name owns `pointer`'s journal checkpoint and script sweep: `whole_root` when a
    // scoped check is reading this checkout's own whole-workspace answer, else `answer_root`.
    let pointer_root_name = if own_whole { whole_root.as_str() } else { answer_root.as_str() };
    // The places to replay from: the pointer's, each made later by the checkout's journal
    // checkpoint where one extends this very pointer (journal_checkpoint.rs). Another
    // checkout's places are its journal's, never this one's: none, so every leaf is looked at.
    let chosen = match &pointer {
        Some(pointer) if base != crate::engine_ready_edit::StoredBase::OtherCheckout => crate::journal_checkpoint::read(cx, &mut store, pointer_root_name, pointer.key, pointer.journal, frame)?,
        _ => crate::journal_checkpoint::Chosen::none(frame),
    };
    // The journal of changes replayed from the pointer's places, BEFORE any file of the
    // checkout is read (journal_sweep.rs): a write after this and before its file's read is
    // after the place this request saves, so the next request's replay names it. Moved below
    // the sweep or the plan's reads, such a write would be missed for good.
    let mut journal = {
        let me = crate::journal_ask::Me::of(&host.build_id()?, place.served.root_text(), place.home, frame);
        let exe = (!cfg!(test) && !cx.is_simulated()).then(|| host.exe().ok()).flatten();
        let start = crate::journal_ask::HelperStart::detached(host, exe.as_deref(), place.served.root_text(), place.home);
        let replay = if cx.is_simulated() {
            crate::journal_ask::ReplayPolicy::Always
        } else {
            crate::journal_ask::ReplayPolicy::Auto {
                stored_leaves: pointer.as_ref().map(|p| p.leaves.len()),
            }
        };
        let strategy = crate::journal_ask::Shipped { me, start, replay };
        strategy.changed_since(cx, fs, root, opened.home.dir(), phases.clock(), chosen.places(), frame)?
    };
    let now_places = crate::journal_checkpoint::Places::of_taken(&journal, frame);
    // The lint step and rules the root manifest names, as `check` reads them (lints.rs
    // `of_root`): the level each lint finding prints at, and what the Lints stage runs. A read
    // of the checkout, so AFTER the journal's place is taken (above; journal_sweep.rs): read
    // before it (as it was until 2026-11-20), an edit of the root manifest between the two was
    // linted under its old rules and saved under a place after the edit, a stale answer no
    // later request would enter. The end state is a type: only a `Checkout<Journaled>` reads.
    let mut linting = crate::lints::of_root(cx, root, frame)?;
    linting.rules = crate::engine_lints::rules_with_unsafe_policy(linting.rules, unsafe_policy);
    shown.lints = linting.step;
    let answer_places = pointer.as_ref().map_or(crate::journal_sweep::Stored::NONE, |pointer| pointer.journal);
    let mut journal_counts = crate::journal_checkpoint::Counts::of(answer_places, &chosen, now_places.stored());
    let mut sweep_counts = journal.counts(0, 0);
    phases.mark_cx(cx, "journal replayed", frame);
    // Each module slot the last answer read, as the sweep found it today: the planner takes a
    // slot's state from here and reads no file whose stamp proves it ([`Kept`]).
    let mut script_sweep = crate::engine_script_reads::CheckoutSweep::for_command(place.served, heap.alloc(), frame);
    // The scripts' status answers start from what the last command kept, at the journal's place.
    if let Some(sweep) = script_sweep.as_mut() { sweep.prepare(cx, &mut store, pointer_root_name, &journal, frame)?; }
    let mut followed_kept = None;
    let mut own_scoped_moved = false;
    let owned_probes = crate::scripts::SharedCommandProbes::new();
    let command_probes = shared_probes.unwrap_or(&owned_probes);
    let mut env = place.fetch_env(phases.clock().clone(), toolchain, fs.clone(), heap);
    let wall_ns = phases.clock().wall().as_ns();
    // Helper invoked ONLY when a stored pointer's leaf table carries a `LeafKind::DepProbes` row
    // (workspaces with probe-dependent `MacroModule`s): validates live derived-fact pins / SDK /
    // Linux clang closure BEFORE accepting a certificate and captures the verified digest so the
    // certificate-hit branch can publish it into `command_probes` for start-time `RunProcs`.
    let cert_dep_probe_hex: core::cell::Cell<Option<crate::native_module_compile::Hex64>> = core::cell::Cell::new(None);
    let resolve_dep_probes = |env: &FetchEnv<'_>| -> Result<blaze_ids::ContentId, CliError> {
        let resolved_sdk = match lazy_sdk {
            Some(lazy) => lazy.resolve_on_demand(cx, Some(opened.home.dir()), wall_ns),
            None => env.sdk,
        };
        let tag = match command_probes.with_env(env).with_sdk(resolved_sdk).dep_probe_identity_hex(cx) {
            Ok(hex) => {
                cert_dep_probe_hex.set(Some(hex));
                hex
            }
            Err(err) => {
                cert_dep_probe_hex.set(None);
                crate::native_module_compile::probe_error_hex(err.kind)
            }
        };
        Ok(tag.to_content_id())
    };
    if let (Some(pointer), Some(lines)) = (&pointer, &last_lines) {
        // Only the rows the journal's changes reach are looked at; all where it says nothing.
        // Another checkout's leaves: every row looked at (its journal is not this checkout's).
        let marked = match base {
            crate::engine_ready_edit::StoredBase::OtherCheckout => None,
            crate::engine_ready_edit::StoredBase::Own
            | crate::engine_ready_edit::StoredBase::ToolsMoved
            | crate::engine_ready_edit::StoredBase::ScopedNarrow => journal.marked(&pointer.leaves, frame),
        };
        let marked_for_io = if journal.is_direct_sweep() { None } else { marked.as_deref() };
        // Map every segment within `GRACE_NS` before any potentially unbounded sweep, SDK lookup,
        // or dep-probe resolution (large unjournaled disk sweep, edited leaves, tools-moved base,
        // or `DepProbes`/`FACT_MOUNT` leaves). A small direct sweep (`<= DIRECT_SWEEP_CAP`) or
        // pure journal-vouched 0-change warm hit skips this and stays lazy on the `< 12 ms`
        // certificate fast path (including cross-worktree clean adoption).
        #[cfg(test)]
        let skip_pre_sweep_map_all = SKIP_MAP_ALL_BEFORE_SWEEP.with(core::cell::Cell::get);
        #[cfg(not(test))]
        let skip_pre_sweep_map_all = false;
        if !skip_pre_sweep_map_all
            && (matches!(
                base,
                crate::engine_ready_edit::StoredBase::ToolsMoved | crate::engine_ready_edit::StoredBase::ScopedNarrow
            ) || sweep_may_do_io(&pointer.leaves, marked_for_io))
        {
            crate::store::Store::map_all(&mut store, cx)?;
        }
        #[cfg(test)]
        if let Some(delay) = SWEEP_DELAY_BEFORE_FOLLOW.with(core::cell::Cell::get) {
            let _ = phases.clock().sleep(cx, delay);
        }
        let sdk_digest_fn = || match lazy_sdk {
            Some(lazy) => lazy.sdk_digest(cx, Some(opened.home.dir()), wall_ns),
            None => Ok(blaze_build_script::facts::sdk_id_digest("")),
        };
        let dep_probes_fn = || resolve_dep_probes(&env);
        let follow = sweep::Follow { stamps: FromMeta::now(phases.clock()), plant: sweep::Plant::None };
        let follow_began = phases.clock().now();
        let sweep_workers = (journal.needs_parallel_sweep() || base == crate::engine_ready_edit::StoredBase::OtherCheckout).then_some(workers);
        let (followed, statted) = follow.follow_served_with_sdk_parallel(cx, root, Some(opened.home.dir()), place.home, &pointer.leaves, marked.as_deref(), script_sweep.as_mut(), Some(&sdk_digest_fn), Some(&dep_probes_fn), sweep_workers, frame)?;
        let follow_ns = phases.clock().now().since(follow_began).map_or(0, |it| u64::try_from(it.as_nanos()).unwrap_or(u64::MAX));
        sweep_counts = journal.counts(statted, u32::try_from(pointer.leaves.len()).unwrap_or(u32::MAX)).with_parts(journal.parts(&pointer.leaves, frame)).with_looks(followed.looks, follow_ns);
        // Set, then borrowed SHARED: `Option::insert` hands back a `&mut`, and `today_slots` below
        // keeps paths out of it, which would hold that exclusive borrow past the later readers.
        followed_kept = Some(followed);
        let followed: &sweep::Followed<'_> = followed_kept.as_ref().expect("set on the line above");
        let moved = followed.layout_moved || followed.now.rows.iter().zip(followed.was.iter()).any(|(now, was)| now.state() != *was);
        own_scoped_moved = moved;
        phases.mark_cx(cx, "sweep", frame);
        let facts = pointer.facts;
        // The certificate reads no row, so it alone needs the tools (engine_answer.rs "THE
        // TOOLS"), and it renews this checkout's own roots: it stands on this checkout's answer
        // under today's tools (`StoredBase::Own`), AND on a whole-workspace
        // `StoredBase::OtherCheckout` base whose every leaf digest matched this checkout
        // (`!moved`), whose tools match (`certifies_under(&tools)`), and that has 0 owed tasks:
        // adopting it writes this checkout's own pointer, fresh leaf stamps, journal cursor, and
        // GC reach roots without falling through to `Phases`. For a scoped check reusing this
        // checkout's own whole-workspace answer (`own_whole`), the whole answer is a strict
        // superset and certifies directly when completely clean (0 findings, 0 lines blocks,
        // names checked, bodies checked whole); if it holds any finding/note (possibly in an
        // unrelated crate outside `check_scope`), we fall through to narrow cleanly into
        // `answer_root` without re-running standing Heads or Bodies.
        let whole_base = own_whole
            || (base == crate::engine_ready_edit::StoredBase::OtherCheckout
                && !check_scope.is_whole()
                && base_line.from == BaseFrom::OtherWorkspace);
        let whole_clean_cert = !whole_base
            || (facts.findings == 0
                && facts.printed.names
                && facts.printed.bodies_whole
                && lines.blocks().next().is_none());
        let cert_reach_root = if own_whole { whole_root.as_str() } else { answer_root.as_str() };
        let own_certifies = base == crate::engine_ready_edit::StoredBase::Own
            && crate::engine_answer::reach_roots_live_without_root(&opened.lent, cert_reach_root, frame);
        let other_certifies = base == crate::engine_ready_edit::StoredBase::OtherCheckout
            && base_line.from == BaseFrom::OtherWorkspace
            && unreadable.is_none()
            && pointer.leaves.len() > 0
            && pointer.certifies_under(&tools)
            && preopened_root.is_some();
        let lints_satisfied = skip_lints || !facts.printed.lints_skipped;
        if !moved && facts.printed.replayable && lints_satisfied && facts.owed == 0 && (own_certifies || other_certifies) {
            let scoped_filtered = if whole_clean_cert {
                None
            } else {
                match filter_whole_lines_for_scope(cx, &mut store, pointer, &followed.now, lines, check_scope, request_mem_of(request_mem_slot)?.shared(), heap.alloc())? {
                    ScopedWholeLines::Filtered(filtered, bodies_whole) => Some((filtered, bodies_whole)),
                    ScopedWholeLines::Skipped(why) => {
                        phases.mark_cx(cx, why, frame);
                        None
                    }
                }
            };
            let can_certify = whole_clean_cert || scoped_filtered.is_some();
            // Adopt whole-workspace cross-worktree bases under `whole_root` (even for scoped
            // `blaze test` / `blaze run` / `blaze build` requests) so this worktree gains a clean
            // whole-workspace answer in O(1) with 0 rebuilt tasks and serves subsequent commands
            // directly from `own_whole`.
            let adopt_root = if !check_scope.is_whole() { whole_root.as_str() } else { answer_root.as_str() };
            let adopted = match preopened_root.as_ref() {
                Some(root_dir) if other_certifies && can_certify => crate::engine_answer::adopt_certified(
                    cx,
                    &mut store,
                    &opened.lent,
                    adopt_root,
                    pointer,
                    root_dir,
                    base_aux,
                    &followed.now,
                    &journal,
                    request_mem_of(request_mem_slot)?.shared(),
                    frame,
                )?,
                _ => None,
            };
            if (own_certifies && can_certify) || adopted.is_some() {
                apply_cert_dep_probe_snapshot(command_probes, cert_dep_probe_hex.get());
                // The certificate's print and commit, then its profile, each in a call of its own
                // (rule 54: no stage's temporaries in this frame).
                let used_whole = own_whole || (adopted.is_some() && !check_scope.is_whole());
                let cert_root = if used_whole { whole_root.as_str() } else { answer_root.as_str() };
                if let Some(sweep) = script_sweep.as_mut() { sweep.keep(cx, &mut store, cert_root, &followed.now, frame)?; sweep_counts.status = Some(sweep.counts()); }
                let cert_view_slot = if scoped_filtered.is_some() {
                    None
                } else if used_whole {
                    Some(crate::engine_lines::ViewSlot::load(&opened.lent, whole_root.as_str(), fresh, shown, &tools, frame)?)
                } else {
                    None
                };
                let active_view_slot = if scoped_filtered.is_some() {
                    None
                } else {
                    Some(cert_view_slot.as_ref().unwrap_or(&view_slot))
                };
                let filtered_arg = scoped_filtered.as_ref().map(|(filtered, bodies_whole)| (filtered, *bodies_whole));
                let journal = (&chosen, &now_places, &mut journal_counts);
                if let Some(live) = live {
                    live.see(blaze_screen::Step::Says);
                }
                *printed_out = true;
                #[cfg(test)]
                let store_segments = opened.lent.mapped_of_named();
                let stood = certified(cx, root, active_view_slot, pointer, lines, filtered_arg, cert_root, adopted.is_some(), journal, &mut store, (&tools, toolchain), shown, phases, (request_mem_slot, heap), frame, out)?;
                drop(scoped_filtered);
                drop(cert_view_slot);
                drop(view_slot);
                #[cfg(test)]
                let store_mapped_all = store.did_map_all();
                drop(store);
                if stood.0 == Status::OK && stood.2 == 0
                    && let Some(remote_cas) = remote_cas
                {
                    remote_cas.finish_green(cx, opened.home.dir(), &opened.lent, opened.lent.wall_ns() / 1_000_000)?;
                }
                let cleanup = finish_store_for_check(cx, opened, reuse_store, teardown, phases.clock(), err)?;
                phases.mark_cx(cx, "store committed", frame);
                let ignore = if adopted.is_some() { CheckoutIgnore::Ensure } else { CheckoutIgnore::AlreadyPresent };
                let mut checked = certificate_checked(cx, root, stood, sweep_counts, &journal_counts, &cleanup, phases, heap, frame, used_whole, ignore)?;
                #[cfg(test)]
                {
                    checked.store_segments = store_segments;
                    checked.store_mapped_all = store_mapped_all;
                }
                return Ok(checked);
            }
        }
    }
    // If a scoped check's own `answer_root` existed but was stale (`own_scoped_moved` or older
    // tools), check whether this checkout's own `whole_root` is strictly fresher (e.g. user ran
    // `blaze test -p a`, edited a file, ran `blaze check`, then ran `blaze test -p a` again).
    if !fresh
        && !check_scope.is_whole()
        && !own_whole
        && recovery == StoredRecovery::Normal
        && (own_scoped_moved || base != crate::engine_ready_edit::StoredBase::Own)
        && let Some(Ok(whole_ptr)) = crate::engine_answer::load_pointer(cx, &mut store, whole_root.as_str())?
        && crate::engine_answer::reach_roots_live_without_root(&opened.lent, whole_root.as_str(), frame)
        && whole_ptr.certifies_under(&tools)
        && whole_ptr.facts.owed == 0
        && whole_ptr.facts.printed.replayable
        && (skip_lints || !whole_ptr.facts.printed.lints_skipped)
        && let Ok(whole_lines) = crate::engine_answer::load_lines_in(cx, &mut store, whole_ptr.lines, frame, heap.shared())?
    {
        let whole_chosen = crate::journal_checkpoint::read(cx, &mut store, whole_root.as_str(), whole_ptr.key, whole_ptr.journal, frame)?;
        let whole_journal = {
            let me = crate::journal_ask::Me::of(&host.build_id()?, place.served.root_text(), place.home, frame);
            let exe = (!cfg!(test) && !cx.is_simulated()).then(|| host.exe().ok()).flatten();
            let start = crate::journal_ask::HelperStart::detached(host, exe.as_deref(), place.served.root_text(), place.home);
            let replay = if cx.is_simulated() {
                crate::journal_ask::ReplayPolicy::Always
            } else {
                crate::journal_ask::ReplayPolicy::Auto { stored_leaves: Some(whole_ptr.leaves.len()) }
            };
            let strategy = crate::journal_ask::Shipped { me, start, replay };
            strategy.changed_since(cx, fs, root, opened.home.dir(), phases.clock(), whole_chosen.places(), frame)?
        };
        let whole_marked = whole_journal.marked(&whole_ptr.leaves, frame);
        let whole_marked_for_io = if whole_journal.is_direct_sweep() { None } else { whole_marked.as_deref() };
        #[cfg(test)]
        let skip_pre_sweep_map_all = SKIP_MAP_ALL_BEFORE_SWEEP.with(core::cell::Cell::get);
        #[cfg(not(test))]
        let skip_pre_sweep_map_all = false;
        if !skip_pre_sweep_map_all && sweep_may_do_io(&whole_ptr.leaves, whole_marked_for_io) {
            crate::store::Store::map_all(&mut store, cx)?;
        }
        let sdk_digest_fn = || match lazy_sdk {
            Some(lazy) => lazy.sdk_digest(cx, Some(opened.home.dir()), wall_ns),
            None => Ok(blaze_build_script::facts::sdk_id_digest("")),
        };
        cert_dep_probe_hex.set(None);
        let dep_probes_fn = || resolve_dep_probes(&env);
        let follow = sweep::Follow { stamps: FromMeta::now(phases.clock()), plant: sweep::Plant::None };
        let follow_began = phases.clock().now();
        let whole_sweep_workers = whole_journal.needs_parallel_sweep().then_some(workers);
        let (whole_followed, whole_statted) = follow.follow_served_with_sdk_parallel(cx, root, Some(opened.home.dir()), place.home, &whole_ptr.leaves, whole_marked.as_deref(), None, Some(&sdk_digest_fn), Some(&dep_probes_fn), whole_sweep_workers, frame)?;
        let follow_ns = phases.clock().now().since(follow_began).map_or(0, |it| u64::try_from(it.as_nanos()).unwrap_or(u64::MAX));
        let whole_moved = whole_followed.layout_moved
            || whole_followed.now.rows.iter().zip(whole_followed.was.iter()).any(|(now, was)| now.state() != *was);
        if !whole_moved {
            let whole_now_places = crate::journal_checkpoint::Places::of_taken(&whole_journal, frame);
            let mut whole_journal_counts = crate::journal_checkpoint::Counts::of(whole_ptr.journal, &whole_chosen, whole_now_places.stored());
            let whole_sweep_counts = whole_journal
                .counts(whole_statted, u32::try_from(whole_ptr.leaves.len()).unwrap_or(u32::MAX))
                .with_parts(whole_journal.parts(&whole_ptr.leaves, frame))
                .with_looks(whole_followed.looks, follow_ns);
            let whole_facts = whole_ptr.facts;
            let whole_clean_cert = whole_facts.findings == 0
                && whole_facts.printed.names
                && whole_facts.printed.bodies_whole
                && whole_lines.blocks().next().is_none();
            let scoped_filtered = if whole_clean_cert {
                None
            } else {
                match filter_whole_lines_for_scope(cx, &mut store, &whole_ptr, &whole_followed.now, &whole_lines, check_scope, request_mem_of(request_mem_slot)?.shared(), heap.alloc())? {
                    ScopedWholeLines::Filtered(filtered, bodies_whole) => Some((filtered, bodies_whole)),
                    ScopedWholeLines::Skipped(why) => {
                        phases.mark_cx(cx, why, frame);
                        None
                    }
                }
            };
            if whole_clean_cert || scoped_filtered.is_some() {
                apply_cert_dep_probe_snapshot(command_probes, cert_dep_probe_hex.get());
                let whole_view_slot = if scoped_filtered.is_some() {
                    None
                } else {
                    Some(crate::engine_lines::ViewSlot::load(&opened.lent, whole_root.as_str(), fresh, shown, &tools, frame)?)
                };
                let filtered_arg = scoped_filtered.as_ref().map(|(filtered, bodies_whole)| (filtered, *bodies_whole));
                let journal_arg = (&whole_chosen, &whole_now_places, &mut whole_journal_counts);
                if let Some(live) = live {
                    live.see(blaze_screen::Step::Says);
                }
                *printed_out = true;
                #[cfg(test)]
                let store_segments = opened.lent.mapped_of_named();
                let stood = certified(cx, root, whole_view_slot.as_ref(), &whole_ptr, &whole_lines, filtered_arg, whole_root.as_str(), false, journal_arg, &mut store, (&tools, toolchain), shown, phases, (request_mem_slot, heap), frame, out)?;
                drop(scoped_filtered);
                drop(whole_view_slot);
                drop(view_slot);
                #[cfg(test)]
                let store_mapped_all = store.did_map_all();
                drop(store);
                if stood.0 == Status::OK && stood.2 == 0
                    && let Some(remote_cas) = remote_cas
                {
                    remote_cas.finish_green(cx, opened.home.dir(), &opened.lent, opened.lent.wall_ns() / 1_000_000)?;
                }
                let cleanup = finish_store_for_check(cx, opened, reuse_store, teardown, phases.clock(), err)?;
                phases.mark_cx(cx, "store committed", frame);
                let mut checked = certificate_checked(cx, root, stood, whole_sweep_counts, &whole_journal_counts, &cleanup, phases, heap, frame, true, CheckoutIgnore::AlreadyPresent)?;
                #[cfg(test)]
                {
                    checked.store_segments = store_segments;
                    checked.store_mapped_all = store_mapped_all;
                }
                return Ok(checked);
            }
            pointer = Some(whole_ptr);
            last_lines = Some(whole_lines);
            preopened_root = None;
            own_whole = true;
            own_scoped = false;
            base = crate::engine_ready_edit::StoredBase::Own;
            base_line.from = BaseFrom::OwnWhole;
            phases.base = Some(base_line);
            base_aux = crate::engine_answer::BaseAux::default();
            *used_pointer = pointer.as_ref().map(|p| (p.key, false));
            followed_kept = Some(whole_followed);
            sweep_counts = whole_sweep_counts;
            journal_counts = whole_journal_counts;
            journal = whole_journal;
        }
    }
    // Past both certificate fast paths: map every segment named by the opened generation now
    // (within `GRACE_NS`), before `open_fallback_base`, `layout`, `plan`, or any pool task can
    // run past the grace window and trip `LATE_MAP` on a cold check's first `put` (when
    // `last.is_none()` and `store.snapshot_in` is skipped). Uses parallel `CxPar` verification
    // and marks the store whole so `store.snapshot_in` below is a no-op; both certificate fast
    // paths above return before here and preserve lazy per-probe mapping.
    #[cfg(test)]
    let skip_map_all = SKIP_MAP_ALL_BEFORE_PLAN.with(core::cell::Cell::get);
    #[cfg(not(test))]
    let skip_map_all = false;
    if !skip_map_all {
        crate::store::Store::map_all(&mut store, cx)?;
    }
    // Past both certificate fast paths: materialize the request arena, phase ledger, and status
    // board once when deferred.
    let request_mem = request_mem_of(request_mem_slot)?;
    let request = request_mem.shared();
    let mut phase_mem = made_boxed(heap, crate::engine_phase_mem::PhaseLedger::new);
    let board = board_slot.get_or_init(heap);
    let last_dir = if let Some(root_dir) = preopened_root.take() {
        Some(root_dir)
    } else if let Some(ptr) = &pointer {
        let current_root_name = if own_whole { whole_root.as_str() } else { answer_root.as_str() };
        let opened_root = match crate::engine_answer::open_root(cx, &mut store, ptr.root, request)? {
            Ok(root_dir) => match crate::engine_answer::verify_reach_roots(&opened.lent, current_root_name, &root_dir, true, request, frame)? {
                Ok(()) => Ok(root_dir),
                Err(why) => Err(why),
            },
            Err(why) => Err(why),
        };
        match opened_root {
            Ok(root_dir) => Some(root_dir),
            Err(why) => {
                // A page, a page's index, the root record or a `.answer`/`.reach*` root the live
                // pointer names that the store does not hold: a hole, an error naming both
                // ([`hole_is_an_error`]; the answer's roots are one fate group, blaze-cas core.rs
                // `fate_head`). Any other refusal of its root directory (a bumped directory
                // format, a record that does not decode): fall back to another worktree's
                // compatible intact base and re-sweep its leaves instead of rebuilding every
                // task from `no answer`.
                let why = if other_checkout { why } else { hole_is_an_error(current_root_name, why)? };
                let include_tool_base = !matches!(
                    why,
                    crate::engine_answer::Unreadable::Pages(blaze_engine::pages::PagesError::Missing { .. })
                        | crate::engine_answer::Unreadable::MissingReach { .. }
                );
                let fallback = if !other_checkout && allow_stale_fallback {
                    open_fallback_base(cx, &mut store, &opened.lent, root, check_scope, &whole_root, &answer_root, toolchain, place.target, &tools, Some(ptr.key), false, include_tool_base, request, frame)?
                } else {
                    None
                };
                if let Some((loaded, from)) = fallback {
                    pointer = Some(loaded.pointer);
                    last_lines = Some(loaded.lines);
                    base_aux = loaded.aux;
                    own_whole = from == FallbackFrom::OwnWhole;
                    own_scoped = from == FallbackFrom::OwnScoped;
                    base = if own_whole {
                        if pointer.as_ref().is_some_and(|p| p.certifies_under(&tools)) {
                            crate::engine_ready_edit::StoredBase::Own
                        } else {
                            crate::engine_ready_edit::StoredBase::ToolsMoved
                        }
                    } else {
                        crate::engine_ready_edit::StoredBase::OtherCheckout
                    };
                    *used_pointer = pointer.as_ref().map(|p| (p.key, !own_whole));
                    base_line.adopted(from, OwnNotUsed::Unreadable(why.kind()));
                    phases.base = Some(base_line);
                    if from == FallbackFrom::Toolchain {
                        unreadable = Some(why);
                    }
                    if let Some(new_ptr) = &pointer {
                        let sdk_digest_fn = || match lazy_sdk {
                            Some(lazy) => lazy.sdk_digest(cx, Some(opened.home.dir()), wall_ns),
                            None => Ok(blaze_build_script::facts::sdk_id_digest("")),
                        };
                        let dep_probes_fn = || resolve_dep_probes(&env);
                        let follow = sweep::Follow { stamps: FromMeta::now(phases.clock()), plant: sweep::Plant::None };
                        let follow_began = phases.clock().now();
                        let (followed, statted) = follow.follow_served_with_sdk_parallel(cx, root, Some(opened.home.dir()), place.home, &new_ptr.leaves, None, script_sweep.as_mut(), Some(&sdk_digest_fn), Some(&dep_probes_fn), Some(workers), frame)?;
                        let follow_ns = phases.clock().now().since(follow_began).map_or(0, |it| u64::try_from(it.as_nanos()).unwrap_or(u64::MAX));
                        sweep_counts = journal.counts(statted, u32::try_from(new_ptr.leaves.len()).unwrap_or(u32::MAX)).with_parts(journal.parts(&new_ptr.leaves, frame)).with_looks(followed.looks, follow_ns);
                        followed_kept = Some(followed);
                    }
                    Some(loaded.root)
                } else {
                    base_line.from = BaseFrom::Nothing;
                    phases.base = Some(base_line);
                    unreadable = Some(why);
                    None
                }
            }
        }
    } else {
        None
    };
    let last = match (last_dir, &pointer) {
        (Some(root_dir), Some(ptr)) => Some((root_dir, &ptr.headers)),
        _ => None,
    };
    // THE DRIVER, chosen once before any task is planned (engine_ready_edit.rs `choose_driver`,
    // rule 78) from the facts read so far: the override, the stored root and what it is to this
    // request, the sweep's changed leaves and what they prove, and last whether a build script
    // reads a moved checkout fact. Under `--driver=ready` an edit the ready path cannot serve
    // stops here, naming why (rule 3: the phases never run in its place). The choice is the
    // profile's `driver:` line (`DriverLine`) every request.
    // When narrowing from this checkout's whole-workspace answer into a scoped root (`own_whole`),
    // the phase path is chosen so out-of-scope rows (and any out-of-scope findings) are dropped
    // while standing scoped Heads and Bodies are preserved.
    let changed = followed_kept.as_ref().map(|followed| crate::engine_ready_edit::changed_leaves(followed, request));
    let choose_base = if own_whole
        || own_scoped
        || (base == crate::engine_ready_edit::StoredBase::OtherCheckout && !check_scope.is_whole())
    {
        crate::engine_ready_edit::StoredBase::ScopedNarrow
    } else if base == crate::engine_ready_edit::StoredBase::OtherCheckout
        && !pointer.as_ref().is_some_and(|p| p.certifies_under(&tools))
    {
        crate::engine_ready_edit::StoredBase::ToolsMoved
    } else {
        base
    };
    let snapshot = if last.is_some() { Some(store.snapshot_in(request)?) } else { None };
    // The ready path reads no header shard (D187): the index it reads is the one its commit
    // leaves, `Absent` since this request (blaze-engine headers.rs `Headers::after` of a ready
    // commit), so every header and planner row is read from its row's page. An index already
    // absent is read as it is. Made before the choice so the choice's one stored read (a build
    // script's readers, `wakes_script`) reads as the ready path does.
    let ready_headers = match &last {
        Some((root, blaze_engine::pages::Headers::Current(_))) => Some(made_boxed(heap, || blaze_engine::pages::Headers::Absent { since: blaze_engine::Gen(root.serial.0 + 1) })),
        _ => None,
    };
    let stood = followed_kept.as_ref().and_then(crate::engine_units::Stood::of);
    let facts = crate::engine_ready_edit::DriverFacts {
        forced: driver,
        root: last.as_ref().map(|(root, _)| root),
        base: choose_base,
        changed: changed.as_deref().unwrap_or(&[]),
        stood: stood.is_some(),
        lines: last_lines.is_some(),
    };
    // A moved `by_script()` leaf (e.g. a clean-to-dirty git transition): whether a `Kind::Script`
    // reader wakes, in O(moved Given tasks) from the stored pages, before anything is planned.
    let script_wakes = || -> Result<bool, CliError> {
        match (&last, &snapshot, followed_kept.as_ref()) {
            (Some((root, headers)), Some(snapshot), Some(followed)) => {
                let headers: &blaze_engine::pages::Headers = ready_headers.as_deref().unwrap_or(*headers);
                crate::engine_ready_edit::wakes_script(&open_stored(root, snapshot, headers, request), followed, &tools, request)
            }
            _ => Ok(false),
        }
    };
    let mut chosen = crate::engine_ready_edit::choose_driver(&facts, script_wakes)?.map_err(EngineCheckError::ReadyRefused)?;
    drop(changed);
    // The stored answer as the chosen driver reads it: the ready path through the `Absent`
    // index above, the phase path through the stored header shards.
    let mut stored = match (&last, &snapshot) {
        (Some((root, headers)), Some(snapshot)) => {
            let headers: &blaze_engine::pages::Headers = match chosen {
                crate::engine_ready_edit::Chosen::Wake { .. } => ready_headers.as_deref().unwrap_or(*headers),
                crate::engine_ready_edit::Chosen::Phases(_) => *headers,
            };
            Some(open_stored(root, snapshot, headers, request))
        }
        _ => None,
    };
    let last_root = stored.as_ref().map(|source| source.root);
    let last_serial = last_root.map_or(0, |root| root.serial.0);
    if pointer.is_some() {
        phases.mark_cx(cx, "stored answer read", frame);
    }
    let read_from_last = last_root.is_some();

    // 1. Plan: the units stage, then the files, then the crates; on the ready path
    // ([`ready_setup`]) none of them: the graph's row and list, the outlines read back by their
    // rows, and the edited files outlined.
    let stamps = FromMeta::now(phases.clock());
    // The request's handle: the plan, the engine, the buffers the workers fill (merged into the
    // answer), the lines printed. Nothing over it outlives this call.
    let alloc = request;
    let mut scripts = made_boxed(heap, || ScriptsStage::new(frame));
    scripts.status_view = script_sweep.as_ref().map(crate::engine_script_reads::CheckoutSweep::view);
    let aux_read_root = if own_whole { whole_root.as_str() } else { answer_root.as_str() };
    let grains_root = bstd::mem::format_in!(frame, "{answer_root}.grains");
    let members_root = bstd::mem::format_in!(frame, "{answer_root}.members");
    let (grains_record, members_record) = if base == crate::engine_ready_edit::StoredBase::OtherCheckout {
        (base_aux.grains, base_aux.members)
    } else {
        let read_grains_root = bstd::mem::format_in!(frame, "{aux_read_root}.grains");
        let grains = store.named(read_grains_root.as_str())?.filter(|keys| keys.len() == 32).map(|keys| {
            let mut id = [0u8; 32];
            id.copy_from_slice(keys);
            blaze_drive::Key(blaze_ids::ContentId(id))
        });
        let read_members_root = bstd::mem::format_in!(frame, "{aux_read_root}.members");
        let members = store.named(read_members_root.as_str())?.filter(|keys| keys.len() == 32).map(|keys| {
            let mut id = [0u8; 32];
            id.copy_from_slice(keys);
            blaze_drive::Key(blaze_ids::ContentId(id))
        });
        (grains, members)
    };
    let pack_outlines = blaze_own::Arc::new_in(
        crate::front_load::SharedPackOutlines::new(heap),
        heap.shared(),
    );
    let expansion_cache = blaze_own::Arc::new_in(
        crate::front_load::SharedExpansionCache::new(heap),
        heap.shared(),
    );
    let mut bodies = made_boxed(heap, || crate::engine_bodies::BodiesStage::new(scope_reads));
    bodies.set_unsafe_policy(unsafe_policy);
    bodies.set_pack_outlines(blaze_own::Share::share(&pack_outlines));
    bodies.set_expansion_cache(blaze_own::Share::share(&expansion_cache));
    bodies.grains_from(grains_record, last_serial);
    bodies.members_from(members_record, last_serial);

    // 1a/1b. Setup: on the ready driver its preflight first, the second step of the choice
    // (engine_ready_edit.rs `decide_ready`), which writes nothing; else, or when it decides the
    // phase path, the phase setup. Each in a single `own_frame` returning a heap-boxed struct so
    // none of the setup's locals, closures, or 14-field outputs sit on `checking`'s debug stack
    // frame under the stages (rule 54).
    let lazy_dep_bodies = is_lazy_dep_bodies(check_scope, skip_lints);
    let mut ready_preflight = None;
    if matches!(chosen, crate::engine_ready_edit::Chosen::Wake { .. }) && !crate::engine_units::ready_lays_out() {
        let attempt = own_frame(|| -> Result<Result<blaze_own::Box<CheckedSetup<'_, '_>, blaze_own::Alloc<'static>>, crate::engine_ready_edit::ReadyRefused>, CliError> {
            #[cfg(test)]
            stack_probe::at("checking: the setup");
            // `choose_driver` chose the wake only with each of these (its facts `stood`, `root`,
            // `lines`, a changed leaf and so a sweep): one missing here is this function's bug.
            let without = |fact: &'static str| -> CliError { EngineCheckError::WakeWithout { fact }.into() };
            let Some(stood) = stood.as_ref() else { return Err(without("the sweep's proof that no layout row moved")) };
            let Some(last) = last_root else { return Err(without("the stored answer's root")) };
            let Some(last_stored) = stored.as_ref() else { return Err(without("the stored answer's snapshot")) };
            let Some(followed) = followed_kept.as_ref() else { return Err(without("the sweep of the stored answer's leaves")) };
            let Some(lines) = last_lines.as_ref() else { return Err(without("the last lines record")) };
            let pre_start = last_stored.answer();
            let pre_records = RecordKeys { base: Some(last_stored as &dyn StoredPages), changes: SMap::new_in(alloc) };
            let setup = match ready_setup(cx, root, &stamps, stood, followed, last, lines, last_stored, &pre_start, &pre_records, &tools, &mut store, &env, workers, Some(linting.rules), alloc, frame)? {
                Ok(setup) => setup,
                Err(why) => return Ok(Err(why)),
            };
            phases.mark_cx(cx, "ready setup (the graph's row and crate list, outlines read back, the edited files outlined)", frame);
            let mut discovered = crate::engine_units::Discovered::ready(stood, frame);
            discovered.plan.files_read = setup.rows_read;
            discovered.plan.files_total = setup.slots;
            let ReadySetup { rows, names, graph, outlined, deferred, slots, files: file_counts, skipped, places: file_places, rows_read: _, lint_texts, resplit_sidecars } = setup;
            // An edit may change another crate's eligibility for a synthetic module. Replan
            // those module parts before admitting any readers of the previous answer.
            if cfg!(feature = "sandbox") && !scripts.has_runner()
                && reflect_patches == blaze_proc_macro::hook::ComptimePatch::On
            {
                let list = names.list();
                if let Some(at) = (0..list.len()).find(|&at| {
                    list.proc_macro(at) && blaze_proc_macro::comptime_patch::is_patched_crate(list.package(at))
                }) {
                    let subject = crate::macros::subject_of(list.package(at), list.version(at));
                    return Ok(Err(ReadyRefused::Kind { name: Name::new(Kind::MacroModule, subject) }));
                }
            }
            let scoped = ScopedUnits::of(check_scope, names.list(), heap.alloc());
            if let Some(lazy) = lazy_sdk {
                let has_scoped_macro_or_script = {
                    let list = names.list();
                    (scoped.is_none() && list.macros().next().is_some())
                        || (0..list.len()).any(|at| {
                            scoped.as_ref().is_none_or(|s| s.allows(at))
                                && (list.proc_macro(at) || names.script_of(at).is_some())
                        })
                };
                if has_scoped_macro_or_script {
                    env.sdk = lazy.resolve_in_home(cx, Some(opened.home.dir()), phases);
                }
                if should_resolve_linux_sysroot(
                    crate::graph::TRIPLE,
                    names.has_native_script(|at| scoped.as_ref().is_none_or(|s| s.allows(at))),
                ) {
                    env.linux_sysroot = lazy.resolve_linux_sysroot_with_id(env.heap.alloc());
                }
            }
            let ready_dep_probes = crate::engine_scripts::plan_dep_probe_tags_at(
                cx,
                &names,
                &mut store,
                graph.at,
                scoped.as_ref(),
                command_probes.with_env(&env),
                scripts.has_runner(),
                &[],
                frame,
            )?;
            if !ready_dep_probes.proc_macros.is_empty() || !ready_dep_probes.script_modules.is_empty() {
                let Some(graph_header) = last_stored.header(Name::unit_graph()).map_err(crate::engine_answer::page_error)? else {
                    return Ok(Err(ReadyRefused::NoRow { name: Name::unit_graph() }));
                };
                let graph_source = graph_header.facts.source;
                if let Some(stale_module) = crate::engine_scripts::ready_dep_probe_mismatch(
                    cx,
                    |subject| names.script_module_source(graph_source, subject),
                    &mut store,
                    last_stored,
                    graph_source,
                    reflect_patches,
                    &ready_dep_probes,
                )? {
                    return Ok(Err(ReadyRefused::Kind { name: stale_module }));
                }
            }
            let mut names = names;
            names.set_unsafe_policy(unsafe_policy);
            if let Some(home) = place.home {
                let store_path = std::path::Path::new(home).join(blaze_paths::home::ROOT);
                names.configure_host_sysroot_disk_dir(&store_path, crate::graph::TRIPLE, toolchain, &producers);
            }
            let names = Some(NamesStage::new(names, frame));
            let graph = Some(graph);
            let plan_list = names.as_ref().and_then(|stage| stage.names.as_ref()).map(|world| world.list());
            let mut found_places: SVec<'_, (Name, blaze_engine::pages::FilePlace)> = SVec::new_in(alloc);
            found_places.extend(last.places.iter().filter(|(_, place)| place.flags & PLACE_FOUND != 0).map(|(file, place)| (*file, *place)));
            found_places.sort_unstable_by_key(|(file, _)| *file);
            let found_units = match plan_list {
                Some(list) if !found_places.is_empty() => crate::engine_body_plan::found_units(list, scoped.as_ref(), heap.alloc()),
                _ => with alloc = heap.alloc() { crate::guarded::Scratch::new() },
            };
            let found_edges = crate::engine_body_plan::found_edges(&found_units, &found_places, heap.alloc());
            let reach = match bodies.plan_reach(cx, &mut store, graph, plan_list, scoped.as_ref(), &outlined, &found_edges, crate::engine_bodies::ReachFrom::MembersRecord, heap.alloc()) {
                Ok(reach) => reach,
                Err(CliError::EngineCheck(EngineCheckError::ReadyRefused(why))) => return Ok(Err(why)),
                Err(error) => return Err(error),
            };
            let given_planned = crate::engine_script_reads::plan(&followed.now, alloc);
            let mut given_answers: SVec<'_, (Name, blaze_ids::ContentId)> = SVec::with_capacity_in(given_planned.len(), alloc);
            given_answers.extend(given_planned.iter().map(|(one, answer, _)| (one.name, *answer)));
            let mut planned: SVec<'_, Planned> = SVec::new_in(alloc);
            planned.extend(given_planned.iter().map(|(one, _, _)| *one));
            crate::engine_ready_edit::file_tasks(&outlined, &skipped.files, &skipped.external, names.is_some(), (!skip_lints).then_some(&linting.rules), reach, alloc, &mut planned);
            let eager_bodies = lazy_dep_bodies
                .then(|| plan_list.and_then(|list| ScopedUnits::of_target_package(check_scope, list, scoped.as_ref(), heap.alloc())))
                .flatten();
            let (eager_dep_bodies_skipped, eager_target_bodies_skipped) =
                prune_start_bodies(&mut planned, check_scope, plan_list, reach, scoped.as_ref(), eager_bodies.as_ref(), frame, heap);
            if unsafe_policy.forbids_non_blessed() {
                for one in planned.iter_mut() {
                    if one.name.kind == Kind::BodyCheck {
                        one.source = crate::engine_bodies::source_with_unsafe_policy(one.source, unsafe_policy);
                    }
                }
            }
            if scoped.is_some() && !skipped.files.is_empty() {
                planned.retain(|one| !(matches!(one.name.kind, Kind::Signature | Kind::Lint) && skipped.files.binary_search(&one.file).is_ok()));
            }
            planned.sort_unstable_by_key(|one| (one.file, one.name));
            let mut pre_files: SVec<'_, (Name, &[Planned])> = SVec::new_in(alloc);
            for group in planned.chunk_by(|a, b| a.file == b.file) {
                let file = group[0].file;
                if last.files.get(&file).copied().flatten().is_some_and(|was| was == blaze_engine::pages::plan_digest(file, group, &tools, alloc)) {
                    continue;
                }
                pre_files.push((file, group));
            }
            for &file in last.files.keys() {
                if file.kind == Kind::Given && given_answers.binary_search_by_key(&file, |(name, _)| *name).is_err() {
                    pre_files.push((file, &[]));
                }
            }
            let (mut woken, woke) = match crate::engine_ready_edit::wake(cx, &mut store, last_stored, &tools, &outlined, &given_answers, &pre_files, alloc) {
                Ok(out) => out,
                Err(CliError::EngineCheck(EngineCheckError::ReadyRefused(why))) => return Ok(Err(why)),
                Err(error) => return Err(error),
            };
            expand_woken_views(reach, &pre_files, &mut woken);
            match crate::engine_ready_edit::admit(&woken) {
                Ok(crate::engine_ready_edit::EditPath::Ready(_)) => {}
                Ok(crate::engine_ready_edit::EditPath::Phases(why)) => return Ok(Err(ReadyRefused::Root(why))),
                Err(why) => return Ok(Err(why)),
            }
            let entering_tasks = crate::engine_ready_edit::entering_tasks(last_stored, &tools, &pre_files, &woken, alloc)?;
            drop(pre_files);
            if let Some(hex) = ready_dep_probes.digest() {
                command_probes.publish_checked_dep_probe_hex(hex);
            } else {
                command_probes.clear_checked_dep_probe_hex();
            }
            phases.mark_cx(cx, "ready wake (the entering names from the stored pages, admitted, their tasks)", frame);
            Ok(Ok(blaze_own::Box::new_in(
                CheckedSetup {
                    elided_macros: std::vec::Vec::new_in(std::alloc::Global),
                    laid: None,
                    standing_lock: None,
                    standing_members: None,
                    rows,
                    discovered,
                    outlined,
                    file_counts,
                    skipped,
                    file_places,
                    names,
                    graph,
                    deferred,
                    slots: Some(slots),
                    found_places,
                    planned,
                    given_answers,
                    ready_woken: Some((woken, woke, entering_tasks)),
                    scoped,
                    eager_bodies,
                    eager_dep_bodies_skipped,
                    eager_target_bodies_skipped,
                    lint_texts,
                    resplit_sidecars,
                },
                heap.alloc(),
            )))
        })?;
        match attempt {
            Ok(preflight) => {
                // Decided: the ready driver runs. Only now is the store told the stored crate
                // list's public and toolchain crates (where this request's puts are kept).
                if let Some(world) = preflight.names.as_ref().and_then(|stage| stage.names.as_ref()) {
                    crate::names::tell_public(&mut store, world);
                }
                ready_preflight = Some(preflight);
            }
            Err(refused) => {
                // The choice's second step, once (engine_ready_edit.rs `decide_ready`): this edit
                // is not one the ready driver serves yet, so the phase path is the request's
                // driver and the `driver:` line says why; or, forced or a failure, the error.
                // The preflight wrote nothing: the stored answer is opened again as the phase
                // path reads it (through its header shards); `bodies` keeps only the members
                // record it opened (keyed by the record, the same the phase path reads), and the
                // phase setup's `plan_reach` sets its reach afresh.
                chosen = crate::engine_ready_edit::Chosen::Phases(crate::engine_ready_edit::decide_ready(driver, refused)?);
                if let (Some((root, headers)), Some(snapshot)) = (&last, &snapshot) {
                    stored = Some(open_stored(root, snapshot, headers, request));
                }
                phases.mark_cx(cx, "ready preflight (decided: the phase path, the profile's `driver:` line says why)", frame);
            }
        }
    }

    let mut start = stored.as_ref().map_or_else(|| Answer::new_in(request), |source| source.answer());
    let mut records = RecordKeys { base: stored.as_ref().map(|one| one as &dyn StoredPages), changes: SMap::new_in(request) };
    let mut setup = match ready_preflight {
        Some(pre) => pre,
        None => own_frame(|| -> Result<blaze_own::Box<CheckedSetup<'_, '_>, blaze_own::Alloc<'static>>, CliError> {
            // The phase path's setup (or a ready request under a test's `ready_lays_out` plant).
            #[cfg(test)]
            stack_probe::at("checking: the setup");
            let mut today_slots: Vec<(&str, sweep::Probed), &Frame> = Vec::new_in(frame);
            let mut dirty_slots: Option<Vec<&str, &Frame>> = None;
            if let Some(followed) = followed_kept.as_ref() {
                let track_dirty = base == crate::engine_ready_edit::StoredBase::Own;
                let mut dirty = track_dirty.then(|| Vec::new_in(frame));
                for (at, leaf) in followed.now.rows.iter().enumerate() {
                    if leaf.kind == sweep::LeafKind::Slot {
                        let path = followed.now.path(leaf);
                        today_slots.push((path, (leaf.flags, leaf.stamp, leaf.id)));
                        if let Some(dirty) = dirty.as_mut()
                            && followed.changed(at)
                        {
                            dirty.push(path);
                        }
                    }
                }
                today_slots.sort_unstable_by(|a, b| a.0.cmp(b.0));
                if let Some(mut dirty) = dirty {
                    dirty.sort_unstable();
                    dirty_slots = Some(dirty);
                }
            }
            let mut planned: SVec<'_, Planned> = SVec::new_in(alloc);
            let mut rows = Rows::new_in(frame);
            let home_dir = Some(opened.home.dir());
            #[cfg(test)]
            if let Some(delay) = PLAN_DELAY_BEFORE_LAYOUT.with(core::cell::Cell::get) {
                let _ = phases.clock().sleep(cx, delay);
            }
            // Fast path (`157 ms / 4,658 stats -> < 1 ms`): whenever the sweep proved no layout
            // row moved (`stood.is_some()`), our own stored answer stands, and no env `RUSTFLAGS`
            // override applies, read back `UnitGraph`/`CrateList`/units rows directly from `stored`
            // without running `crate::units::lay(...)` (`Layout` directory walks + member manifest
            // reads). Falls back to `units::lay` only when `!stood` or any verification misses.
            //
            // Non-test scopes (`CheckScope::Bin` / `CheckScope::Export`, where
            // `!check_scope.includes_tests()`) must NEVER read back a `whole_root` `UnitGraph`
            // (`own_whole == true`), because `whole_root` was resolved with `Ask { roots: ALL,
            // tests: true }` (unifying sibling members' optional features and test/dev deps into
            // shared library units). Once the scoped `Bin`/`Export` root has its own stored
            // answer (`!own_whole`), it hits standing read-back normally.
            let can_read_back_standing_graph = base == crate::engine_ready_edit::StoredBase::Own
                && (!own_whole || check_scope.includes_tests());
            let mut standing_read_back = match (
                stood.as_ref(),
                stored.as_ref(),
                followed_kept.as_ref(),
                last_root,
                last_lines.as_ref(),
                can_read_back_standing_graph,
            ) {
                (Some(_), Some(last_stored), Some(followed), Some(last_r), Some(lines), true) => {
                    try_read_back_units_without_layout(
                        cx,
                        root,
                        &opened,
                        &mut store,
                        toolchain,
                        tools,
                        check_scope,
                        followed,
                        last_r,
                        lines,
                        last_stored,
                        &records,
                        &env,
                        request,
                        frame,
                    )?
                }
                _ => None,
            };
            let (laid_here, standing_lock, standing_members, mut discovered) = match standing_read_back.take() {
                Some(hit) => {
                    rows = hit.rows;
                    phases.mark_cx(cx, "layout (standing read-back)", frame);
                    (None, Some(hit.lock), Some(hit.members), hit.discovered)
                }
                None => {
                    // Bind the exact active package selection and test/dev-dep policy from
                    // `check_scope` for both `units::lay` (macro/script sweep pruning) and
                    // `Graph::of` (`Ask::roots` + `Ask::tests`), even when the command selected
                    // a target without `-p` (e.g. `blaze build --bin blaze`).
                    let include_tests = check_scope.includes_tests();
                    let single_pkg = match check_scope {
                        CheckScope::Bin { package, .. } | CheckScope::Export { package, .. } => [package],
                        CheckScope::Whole | CheckScope::Test { .. } => [""],
                    };
                    let scope_packages: &[&str] = match check_scope {
                        CheckScope::Whole => &[],
                        CheckScope::Test { packages, .. } => packages,
                        CheckScope::Bin { .. } | CheckScope::Export { .. } => &single_pkg[..],
                    };
                    let _scope_guard = crate::units::ActivePackagesGuard::enter_with_tests(
                        scope_packages,
                        include_tests,
                        heap.shared(),
                    );
                    // PHASE-MEM-DEBT(Units): the layout's manifests on the process heap (units.rs `lay`, `heap:
                    // &'static Heap`): the request's, read by every stage's plan.
                    let mut laid_here = crate::units::lay(cx, root, &stamps, &mut rows, toolchain, heap, frame, erased.handle())?;
                    // Only record `~/.blaze/{proc-macro,build-script}-modules` listings in `units_source`
                    // when the previous answer held a `HomeListing` row (which happens only after a failed
                    // `MacroModule` lookup). Otherwise keep them out of `units_source` so newly
                    // self-compiled modules never invalidate certificates or `Stood` across workspaces.
                    let had_home_listing = followed_kept.as_ref().is_some_and(|followed| {
                        followed.now.rows.iter().any(|leaf| leaf.kind == sweep::LeafKind::HomeListing)
                    });
                    if had_home_listing {
                        sweep::read_home_listing(cx, home_dir, &stamps, crate::macros::MODULE_LISTING, &mut rows, frame)?;
                        sweep::read_home_listing(cx, home_dir, &stamps, crate::scripts::MODULE_LISTING, &mut rows, frame)?;
                    }
                    phases.mark_cx(cx, "layout", frame);
                    let units = sweep::units_source(rows.rows.iter().map(|leaf| (rows.path(leaf), leaf)), frame);
                    // Fast path for `UnitsCause::ReadBack`: under a standing sweep proof (`stood`), no
                    // env `RUSTFLAGS` override, and our own stored answer, verify the units/graph/fetch
                    // rows and read back the sealed crate list BEFORE invoking `dev_profile_panic`,
                    // `target_of` (×2), or `Graph::of` (each of which re-opens the
                    // toolchain manifest and hashes the entire lockfile + member package set).
                    let mut discovered = match (stood.as_ref(), stored.as_ref(), can_read_back_standing_graph) {
                        (Some(_), Some(last_stored), true) => {
                            try_read_back_units_without_graph(cx, &mut store, &laid_here, units, tools, last_stored, &records, &env, request, frame)?
                        }
                        _ => None,
                    };
                    let discovered = match discovered.take() {
                        Some(discovered) => discovered,
                        None => {
                            if let (Some(lockfile), Some(parts)) = (laid_here.lock.as_ref(), laid_here.parts.take()) {
                                let program = crate::program::dev_profile_panic(cx, root, frame)?;
                                // Each with the rustflags cargo gives its unit (graph.rs `target_of_for`): a `--cfg`
                                // of the checkout's `.cargo/config.toml` reaches every unit's cfg, while
                                // target units use the requested `--target` and host units (`BuildScript`,
                                // `ProcMacro`) remain on the host machine's triple.
                                let target = crate::graph::target_of_for(
                                    cx,
                                    &env,
                                    &laid_here.rustflags,
                                    program,
                                    &blaze_unit_graph::UnitKind::Lib,
                                    env.target,
                                    env.target_given,
                                    frame,
                                )?;
                                let host_triple = crate::graph::TargetTriple::host().unwrap_or(env.target);
                                let host = crate::graph::target_of_for(
                                    cx,
                                    &env,
                                    &laid_here.rustflags,
                                    program,
                                    &blaze_unit_graph::UnitKind::BuildScript,
                                    host_triple,
                                    env.target_given,
                                    frame,
                                )?;
                                // PHASE-MEM-DEBT(Units): the unit graph on the process heap (graph.rs `Graph::of`,
                                // `heap: &'static Heap`): the request's; the graph is a record (`discover` puts it).
                                laid_here.graph = Some(crate::graph::Graph::of(parts, lockfile, units, target, host, include_tests, heap, frame));
                            }
                            phases.mark_cx(cx, "plan (the graph's inputs: the profile's panic, the target's and the host's cfg)", frame);
                            let answer_units = AnswerUnits { stored: stored.as_ref(), records: &records, alloc: request };
                            let back = crate::engine_units::Back::new(&answer_units);
                            crate::engine_units::discover(cx, root, &mut store, &mut laid_here, units, tools, &back, stood, &env, board, workers, frame)?
                        }
                    };
                    (Some(laid_here), None, None, discovered)
                }
            };
            // After `UnitGraph` resolves, we know the exact set of `UnitKind::ProcMacro` crates
            // (including registry/git proc-macros). Emit post-graph `MacroFiles` sweep rows ONLY
            // for checkout path packages reached in `Cargo.lock` from those actual proc-macro
            // roots (tagged `POST_GRAPH_MACRO` so edits preserve `Stood` graph read-back), and
            // mix each proc-macro's own closure digest into its `MacroModule` task source
            // (rules 21 & 60).
            let lock_for_closures = laid_here.as_ref().and_then(|l| l.lock.as_ref()).or(standing_lock.as_ref());
            let members_for_closures = crate::names::member_dirs(laid_here.as_ref()).or(standing_members.as_deref());
            let closure_digests = if let (Some(lockfile), Some(members), Some(world)) = (
                lock_for_closures,
                members_for_closures,
                discovered.names.as_ref(),
            ) {
                let list = world.list();
                let proc_macros = (0..list.len())
                    .filter(|&at| list.proc_macro(at))
                    .map(|at| (list.package(at), list.version(at)));
                let standing = (discovered.cause == crate::engine_units::UnitsCause::ReadBack)
                    .then_some(followed_kept.as_ref())
                    .flatten();
                Some(crate::units::emit_proc_macro_lock_files(
                    cx, root, &stamps, proc_macros, lockfile.lock, members, standing, &mut rows, frame,
                )?)
            } else {
                None
            };
            if let Some(closure_digests) = closure_digests
                && let Some(graph_pub) = discovered.get_mut(Name::unit_graph())
                && let Ok(record) = &mut graph_pub.made
            {
                let graph_source = graph_pub.source;
                for part in record.parts.iter_mut() {
                    if part.name.kind == Kind::MacroModule {
                        let closure_digest = closure_digests
                            .binary_search_by_key(&part.name.subject, |(subject, _)| *subject)
                            .ok()
                            .and_then(|at| closure_digests.get(at))
                            .map(|(_, digest)| *digest)
                            .unwrap_or_else(crate::macro_files::empty_closure_digest);
                        part.locate = blaze_drive::Locate::Source(crate::macros::part_source_with_files(
                            graph_source,
                            closure_digest,
                            part.name.subject,
                        ));
                    }
                }
            }
            // The build scripts' module lookups likewise (rule 21): the files the checkout path
            // packages of each script's lock closure hold are the lookup's input and no fact of
            // the graph, so they key the lookup's source (names.rs `script_module_source`),
            // never the crate list sealed under the graph's key. Kept on the names before the
            // scripts are planned; a module with no digest is refused there, typed.
            if let (Some(lockfile), Some(members), Some(world)) = (
                lock_for_closures,
                members_for_closures,
                discovered.names.as_ref(),
            ) {
                let standing = (discovered.cause == crate::engine_units::UnitsCause::ReadBack)
                    .then_some(followed_kept.as_ref())
                    .flatten();
                let digests = crate::units::script_closure_digests(
                    cx, root, &stamps, world.script_module_packages(), lockfile.lock, members, standing, &mut rows, frame, heap.alloc(),
                )?
                .map_err(EngineCheckError::ScriptClosure)?;
                world.keep_script_closures(digests).map_err(EngineCheckError::ScriptClosure)?;
            }
            phases.mark_cx(cx, discovered.cause.phase(), frame);
            let kept = Kept { slots: &today_slots, answer: &start, records: &records, stored: stored.as_ref(), tools: &tools, read: core::sync::atomic::AtomicU32::new(0) };
            let mut found_last: SVec<'_, (Name, blaze_engine::pages::FilePlace)> = SVec::new_in(alloc);
            if let Some(last) = last_root {
                found_last.extend(last.places.iter().filter(|(_, place)| place.flags & PLACE_FOUND != 0).map(|(file, place)| (*file, *place)));
            }
            let scoped = discovered.names.as_ref().and_then(|world| ScopedUnits::of(check_scope, world.list(), heap.alloc()));
            let (outlined, probes, file_counts, mut skipped, mut file_places, lint_texts, resplit_sidecars) = {
                let cx = cx.span(FILE_WALK_SPAN);
                plan(
                    &cx,
                    root,
                    &stamps,
                    laid_here.as_ref(),
                    workers,
                    &kept,
                    dirty_slots.as_deref(),
                    last_root.map(|root| &root.places),
                    &mut store,
                    discovered.names.as_ref(),
                    scoped.as_ref(),
                    &found_last,
                    Some(linting.rules),
                    alloc,
                )?
            };
            discovered.plan.files_read = kept.read.load(core::sync::atomic::Ordering::Relaxed);
            discovered.plan.files_total = file_counts.read_back.saturating_add(file_counts.outlined);
            for (slot, probed) in probes.iter() {
                let slot = slot_str(slot, None, "checking")?;
                sweep::opened(slot, *probed, &mut rows);
            }
            phases.mark_cx(cx, "plan (files found and outlined)", frame);
            let elided_macros = if cfg!(feature = "sandbox") && !scripts.has_runner()
                && reflect_patches == blaze_proc_macro::hook::ComptimePatch::On
                && let Some(lockfile) = lock_for_closures
                && let Some(names) = discovered.names.as_ref()
                && (0..names.list().len()).any(|at| {
                    names.list().proc_macro(at)
                        && blaze_proc_macro::comptime_patch::is_patched_crate(names.list().package(at))
                })
            {
                let world = names
                    .made_or_make(cx, root, &mut store, &env, crate::names::NeededBy::ReflectElision)?
                    .map_err(EngineCheckError::NamesWorld)?;
                crate::macros::plan_elision(cx, root, world, &outlined, lockfile.lock, reflect_patches, heap.alloc())
            } else {
                std::vec::Vec::new_in(std::alloc::Global)
            };
            let names = discovered.names.take().map(|mut world| {
                world.set_unsafe_policy(unsafe_policy);
                if let Some(home) = place.home {
                    let store_path = std::path::Path::new(home).join(blaze_paths::home::ROOT);
                    world.configure_host_sysroot_disk_dir(&store_path, crate::graph::TRIPLE, toolchain, &producers);
                }
                NamesStage::new(world, frame)
            });
            for one in discovered.published.iter() {
                planned.push(Planned { name: one.name, phase: Phase::new(Stage::Units, one.wave), source: one.source, file: one.name });
            }
            if let Some(stage) = &names {
                if let (Some(world), Some(lazy)) = (stage.names.as_ref(), lazy_sdk) {
                    let has_scoped_macro_or_script = {
                        let list = world.list();
                        (scoped.is_none() && list.macros().next().is_some())
                            || (0..list.len()).any(|at| {
                                scoped.as_ref().is_none_or(|s| s.allows(at))
                                    && (list.proc_macro(at) || world.script_of(at).is_some())
                            })
                    };
                    if has_scoped_macro_or_script {
                        env.sdk = lazy.resolve_in_home(cx, home_dir, phases);
                    }
                    if should_resolve_linux_sysroot(
                        crate::graph::TRIPLE,
                        world.has_native_script(|at| scoped.as_ref().is_none_or(|s| s.allows(at))),
                    ) {
                        env.linux_sysroot = lazy.resolve_linux_sysroot_with_id(env.heap.alloc());
                    }
                }
                let planned_dep_probes = match (stage.names.as_ref(), discovered.get_mut(Name::unit_graph())) {
                    (Some(world), Some(graph_pub)) => crate::engine_scripts::plan_dep_probe_tags(
                        cx,
                        world,
                        &mut store,
                        graph_pub,
                        tools,
                        scoped.as_ref(),
                        command_probes.with_env(&env),
                        scripts.has_runner(),
                        reflect_patches,
                        &elided_macros,
                        frame,
                    )?,
                    _ => crate::engine_scripts::PlannedDepProbes::empty(frame),
                };
                if let Some(dep_probes_id) = planned_dep_probes.leaf_id() {
                    sweep::record_dep_probes(&mut rows, dep_probes_id);
                }
                if let Some(hex) = planned_dep_probes.digest() {
                    command_probes.publish_checked_dep_probe_hex(hex);
                } else {
                    command_probes.clear_checked_dep_probe_hex();
                }
                let _cx = cx.span(STAGES_PLAN_SPAN);
                let preserved_names = match (scoped.as_ref(), stored.as_ref()) {
                    (Some(strict), Some(last_stored)) => preserve_standing_sibling_names(
                        strict,
                        stage,
                        &discovered,
                        &outlined,
                        followed_kept.as_ref(),
                        last_stored,
                        &start,
                        last_lines.as_ref(),
                        &tools,
                        &env,
                        planned_dep_probes.script_modules.as_slice(),
                        alloc,
                        heap.alloc(),
                    )?,
                    _ => None,
                };
                let names_scoped = preserved_names.as_ref().or(scoped.as_ref());
                planned.extend(scripts.plan(stage, &discovered, tools, &env, names_scoped, planned_dep_probes, alloc, frame)?);
                let no_reads = Rows::new_in(frame);
                planned.extend(scripts.plan_reads(followed_kept.as_ref().map_or(&no_reads, |followed: &sweep::Followed<'_>| &followed.now), alloc));
                planned.extend(stage.plan(names_scoped, alloc, frame)?);
                planned.extend(crate::engine_heads::plan(stage, scoped.as_ref(), alloc)?);
            }
            phases.mark_cx(cx, "plan (the scripts, and the crates' names at their depths)", frame);
            let graph = discovered.get(Name::unit_graph()).and_then(|one| one.made.as_ref().ok().map(|record| blaze_drive::Input { name: one.name, at: tools.key(one.name, &one.source), out: record.out }));
            let plan_list = names.as_ref().and_then(|stage| stage.names.as_ref()).map(|world| world.list());
            #[cfg(test)]
            let stored_list = match (crate::engine_units::PLAN_PLANT.with(core::cell::Cell::get), graph) {
                (crate::engine_units::PlanPlant::ReachFromStore, Some(graph)) => Some(bodies.kept.list(cx, &mut store, &graph, frame)?),
                _ => None,
            };
            #[cfg(test)]
            let plan_list = match &stored_list {
                Some(stored) => stored.as_ref(),
                None => plan_list,
            };
            let mut found_places: SVec<'_, (Name, blaze_engine::pages::FilePlace)> = SVec::new_in(alloc);
            found_places.extend(file_places.iter().filter(|(_, place)| place.flags & PLACE_FOUND != 0).copied());
            found_places.sort_unstable_by_key(|(file, _)| *file);
            let found_units = match plan_list {
                Some(list) if !found_places.is_empty() => crate::engine_body_plan::found_units(list, scoped.as_ref(), heap.alloc()),
                _ => with alloc = heap.alloc() { crate::guarded::Scratch::new() },
            };
            let found_edges = crate::engine_body_plan::found_edges(&found_units, &found_places, heap.alloc());
            let reach = bodies.plan_reach(cx, &mut store, graph, plan_list, scoped.as_ref(), &outlined, &found_edges, crate::engine_bodies::ReachFrom::Walk, heap.alloc())?;
            // Cfg-blind file walking can outline a `#[cfg(test)] mod tests;` file that no active
            // unit reaches — both under a scoped check (from an active library dependency) and in
            // an unscoped check (from an example target compiled only with `test = false`, e.g.
            // `examples/tempo_pipeline.rs` -> `#[cfg(test)] mod resolve_tests;`). Mark such
            // unreached non-external files as skipped so `plan_views` plans no ownerless body
            // tasks for them (matching inline `#[cfg(test)] mod tests { ... }` having 0 rows).
            if let Some(reach) = reach {
                let mut added = false;
                for one in outlined.iter() {
                    if skipped.external.binary_search(&one.name).is_err()
                        && reach.ranks(one.name).is_empty()
                        && (scoped.is_some() || reach.is_test_cut(one.name))
                        && skipped.files.binary_search(&one.name).is_err()
                    {
                        skipped.files.push(one.name);
                        added = true;
                    }
                }
                if added {
                    skipped.files.sort_unstable();
                    skipped.files.dedup();
                    for (file, place) in file_places.iter_mut() {
                        if skipped.files.binary_search(file).is_ok() {
                            place.flags |= PLACE_SKIPPED;
                        }
                    }
                }
            }
            crate::engine_ready_edit::file_tasks(&outlined, &skipped.files, &skipped.external, names.is_some(), (!skip_lints).then_some(&linting.rules), reach, alloc, &mut planned);
            let eager_bodies = lazy_dep_bodies
                .then(|| plan_list.and_then(|list| ScopedUnits::of_target_package(check_scope, list, scoped.as_ref(), heap.alloc())))
                .flatten();
            let (eager_dep_bodies_skipped, eager_target_bodies_skipped) =
                prune_start_bodies(&mut planned, check_scope, plan_list, reach, scoped.as_ref(), eager_bodies.as_ref(), frame, heap);
            if unsafe_policy.forbids_non_blessed() {
                for one in planned.iter_mut() {
                    if one.name.kind == Kind::BodyCheck {
                        one.source = crate::engine_bodies::source_with_unsafe_policy(one.source, unsafe_policy);
                    }
                }
            }
            if scoped.is_some() && !skipped.files.is_empty() {
                planned.retain(|one| !(matches!(one.name.kind, Kind::Signature | Kind::Lint) && skipped.files.binary_search(&one.file).is_ok()));
            }
            planned.sort_unstable_by_key(|one| (one.file, one.name));
            Ok(blaze_own::Box::new_in(
                CheckedSetup {
                    elided_macros,
                    laid: laid_here.map(|laid| blaze_own::Box::new_in(laid, heap.alloc())),
                    standing_lock,
                    standing_members,
                    rows,
                    discovered,
                    outlined,
                    file_counts,
                    skipped,
                    file_places,
                    names,
                    graph,
                    deferred: SVec::new_in(alloc),
                    slots: None,
                    found_places,
                    planned,
                    given_answers: SVec::new_in(alloc),
                    ready_woken: None,
                    scoped,
                    eager_bodies,
                    eager_dep_bodies_skipped,
                    eager_target_bodies_skipped,
                    lint_texts,
                    resplit_sidecars,
                },
                heap.alloc(),
            ))
        })?,
    };
    let setup = &mut *setup;
    let elided_macros = setup.elided_macros.as_slice();
    let laid_now: Option<&crate::units::Laid<'_>> = setup.laid.as_deref();
    let ready_woken = setup.ready_woken.take();
    let rows = &mut setup.rows;
    let discovered = &mut setup.discovered;
    let outlined = &mut setup.outlined;
    let file_counts = &mut setup.file_counts;
    let skipped = &setup.skipped;
    let file_places = &setup.file_places;
    let names = &mut setup.names;
    let graph = setup.graph;
    let deferred = &setup.deferred;
    let slots = setup.slots;
    let found_places = &setup.found_places;
    let planned = &setup.planned;
    let given_answers = &mut setup.given_answers;
    let scoped = setup.scoped.as_ref();
    let eager_bodies = setup.eager_bodies.as_ref();
    let eager_dep_bodies_skipped = setup.eager_dep_bodies_skipped;
    let eager_target_bodies_skipped = setup.eager_target_bodies_skipped;
    let resplit_sidecars = &setup.resplit_sidecars;
    let mut lints = made_boxed(heap, || crate::engine_lints::LintsStage::new((!skip_lints).then_some(linting.rules), tools.0[blaze_drive::Kind::Lint.index()].0));
    for (file, source, bytes) in setup.lint_texts.drain(..) {
        if !skip_lints || outlined.binary_search_by_key(&file, |one| one.name).ok().is_some_and(|at| {
            work::FileEdition::from_byte(outlined[at].edition).is_some_and(|edition| edition.blaze.is_some())
        }) {
            lints.keep_text(file, source, bytes);
        }
    }
    let mut heads = made_boxed(heap, || crate::engine_heads::HeadsStage::new(scope_reads));
    heads.set_expansion_cache(blaze_own::Share::share(&expansion_cache));
    heads.freeze = head_units;
    heads.jobs = head_jobs;
    heads.head_sources = head_sources;
    let planned_now: &SVec<'_, Planned> = &planned;
    // The edit's files and each phase's count, in a frame of their own ([`own_frame`]).
    let (files, phase_counts) = own_frame(|| {
        let mut files: SVec<'_, (Name, &[Planned])> = SVec::new_in(alloc);
        let mut today: SSet<'_, Name> = SSet::new_in(alloc);
        let mut phase_counts = SMap::new_in(alloc);
        for group in planned_now.chunk_by(|a, b| a.file == b.file) {
            let file = group[0].file;
            today.insert(file);
            for task in group {
                let count = phase_counts.entry(task.phase).or_insert(0u32);
                *count = count.saturating_add(1);
            }
            if last_root.and_then(|root| root.files.get(&file)).copied().flatten()
                .is_some_and(|last| last == blaze_engine::pages::plan_digest(file, group, &tools, alloc))
            {
                continue;
            }
            files.push((file, group));
        }
        // A file the last answer planned and today's plan does not (deleted, or no module names it
        // now): in the edit with no tasks, so its rows go and their cells move to absent. The phase
        // path's alone: the ready path plans the edited files only, and `choose_driver` woke it because no
        // file was added or removed (engine_ready_edit.rs `PhasesWhy::FileAddedOrRemoved`).
        if let Some(root) = last_root {
            let whole_plan = matches!(chosen, crate::engine_ready_edit::Chosen::Phases(_));
            for file in root.files.keys() {
                if (whole_plan || file.kind == Kind::Given) && !today.contains(file) {
                    files.push((*file, &[]));
                }
            }
            if whole_plan && !root.owed_tasks.is_empty() {
                let mut retired_owed_files: SSet<'_, Name> = SSet::new_in(alloc);
                for planned in root.owed_tasks.values() {
                    let file = planned.file;
                    if !today.contains(&file) && !root.files.contains_key(&file) && retired_owed_files.insert(file) {
                        files.push((file, &[]));
                    }
                }
            }
        }
        (files, phase_counts)
    });
    // Restore the producer marks the current plan can consume. Only a build script needs its
    // old read list, to order this request's checkout reads and script runs. In a frame of its
    // own ([`own_frame`]): its rows' `?` results are not the stages'.
    // Also verify every standing `CrateScope` record and its owned expansion/D189 children are
    // held in `opened.lent` BEFORE `Stage::Heads` runs or any findings are printed, so a
    // stale/evicted names record triggers `StoredRecovery` cleanly instead of failing 381+ heads
    // with `NoText` and crashing `save()`.
    let mut restored_scopes: Vec<(Name, blaze_drive::Key), _> = Vec::new_in(heap.alloc());
    if ready_woken.is_none() {
        own_frame(|| -> Result<(), CliError> {
            let mut scope_check_buf: Vec<blaze_cas::Key, _> = Vec::new_in(heap.alloc());
            for task in planned.iter().filter(|one| matches!(one.phase.stage, Stage::Scripts | Stage::Names)) {
                let name = task.name;
                // One header lookup gives both `facts` and `record` when backed by `stored`
                // (records.changes is empty here before any stage runs), avoiding a second
                // `Stored::header(name)` probe per planned Scripts/Names task.
                let (row, record) = match stored.as_ref() {
                    Some(last) if records.changes.is_empty() => {
                        let Some(header) = last.header(name).map_err(crate::engine_answer::page_error)? else { continue };
                        (header.facts, header.record)
                    }
                    _ => {
                        let Some(row) = start.row_facts(name).map_err(EngineError::from)? else { continue };
                        let record = if row.failed || name.kind == Kind::Given { None } else { records.get(name)? };
                        (row, record)
                    }
                };
                if row.phase.stage != task.phase.stage {
                    continue;
                }
                let made = if row.failed || name.kind == Kind::Given {
                    None
                } else {
                    let rec = record.ok_or(EngineCheckError::MissingRecord { name })?;
                    if name.kind == Kind::CrateScope {
                        scope_check_buf.clear();
                        crate::engine_answer_rows::verify_scope_record_owned(&opened.lent, rec, &mut scope_check_buf)
                            .map_err(crate::engine_answer::reach_error)?;
                        restored_scopes.push((name, rec));
                    }
                    Some((rec, row.out))
                };
                if row.phase.stage == Stage::Scripts {
                    if name.kind == Kind::Script {
                        let script = stored.as_ref().ok_or(EngineCheckError::MissingIndexedRow { name })?
                            .planner_row(name, alloc).map_err(crate::engine_answer::page_error)?
                            .ok_or(EngineCheckError::MissingIndexedRow { name })?;
                        scripts.restore(name, made, &script, start.owed_tasks.contains_key(&name), frame);
                    } else {
                        scripts.mark(name, made);
                    }
                }
                if let Some(stage) = names.as_mut() {
                    stage.mark(name, made);
                }
            }
            Ok(())
        })?;
        // When widening from `OwnScoped` to `Whole`, if any member unit's `CrateScope` was
        // preserved in `OwnScoped` without its `ImplBucket` (from `preserve_standing_sibling_names`
        // during a prior scoped run), wake any `Signature` task whose stored reads touch that
        // preserved-only `CrateScope` so `Whole` is guaranteed to freeze that unit's heads too.
        if own_scoped
            && let (Some(last), Some(stage)) = (stored.as_ref(), names.as_ref())
            && let Some(world) = stage.names.as_ref()
        {
            own_frame(|| -> Result<(), CliError> {
                let list = world.list();
                let mut preserved_only: SVec<'_, Name> = SVec::new_in(alloc);
                for at in 0..blaze_world::crate_list::CrateGraph::len(list) {
                    if list.member(at) && blaze_world::check_scope::has_check_scope(list, at) {
                        let scope_name = blaze_drive::key::crate_scope_name(&list.key(at));
                        let tables_name = blaze_ladder::front2::buckets::impl_tables_name(list.key(at));
                        if last.header(scope_name).map_err(crate::engine_answer::page_error)?.is_some()
                            && last.header(tables_name).map_err(crate::engine_answer::page_error)?.is_none()
                        {
                            preserved_only.push(scope_name);
                        }
                    }
                }
                if !preserved_only.is_empty() {
                    preserved_only.sort_unstable();
                    for task in planned.iter().filter(|one| one.name.kind == Kind::Signature) {
                        if let Some(row) = last.planner_row(task.name, alloc).map_err(crate::engine_answer::page_error)?
                            && row.reads.iter().any(|(cell, _)| preserved_only.binary_search(&cell.of).is_ok())
                        {
                            start.owed_tasks.insert(task.name, *task);
                        }
                    }
                }
                Ok(())
            })?;
        }
    }

    // 1b. On `Ready`: the names the edit enters, found forward from what moved on the stored
    // answer's pages alone (engine_ready_edit.rs `wake`), already computed in `ready_preflight`
    // unless the test plant `ready_lays_out` ran the phase setup above.
    let (mut woken, woke, mut entering_tasks) = match ready_woken {
        Some((woken, woke, tasks)) => (woken, Some(woke), tasks),
        None => match (chosen, stored.as_ref()) {
            (crate::engine_ready_edit::Chosen::Wake { .. }, Some(last)) => {
                if let Some(followed) = followed_kept.as_ref() {
                    let planned_given = crate::engine_script_reads::plan(&followed.now, alloc);
                    given_answers.extend(planned_given.iter().map(|(one, answer, _)| (one.name, *answer)));
                }
                let (mut woken, woke) = crate::engine_ready_edit::wake(cx, &mut store, last, &tools, &outlined, given_answers.as_slice(), &files, alloc)?;
                expand_woken_views(bodies.reach(), &files, &mut woken);
                let entering_tasks = crate::engine_ready_edit::entering_tasks(last, &tools, &files, &woken, alloc)?;
                phases.mark_cx(cx, "ready wake (the entering names from the stored pages, admitted, their tasks)", frame);
                (woken, Some(woke), entering_tasks)
            }
            _ => (SVec::new_in(alloc), None, SVec::new_in(alloc)),
        },
    };
    if woke.is_some() {
        match crate::engine_ready_edit::admit(&woken).map_err(EngineCheckError::ReadyRefused)? {
            crate::engine_ready_edit::EditPath::Ready(_) => {}
            crate::engine_ready_edit::EditPath::Phases(why) => return Err(EngineCheckError::ReadyRefused(crate::engine_ready_edit::ReadyRefused::Root(why)).into()),
        }
    }
    // Then, on the ready setup (piece B2), only the outlines the edit needs read back
    // ([`read_needed`]): the members the bodies' setup will visit (engine_bodies.rs
    // `BodiesStage::ready_reads`, the one standing decision `groups` makes) and the entering
    // tasks' files; every other file's notes kept from the last lines record. In a frame of its
    // own ([`own_frame`]).
    let mut unread_notes = own_frame(|| -> Result<_, CliError> {
        if slots.is_some()
            && let (Some(last), Some(stage), Some(graph)) = (stored.as_ref(), names.as_ref(), graph)
        {
            let g = heap.alloc();
            // As `groups` makes it under `StandingMembers`: the wake's outlines and the owed bodies' files.
            let mut moved: Vec<Name, blaze_own::Alloc<'static>> = Vec::new_in(g);
            moved.extend(woken.iter().copied().filter(|name| name.kind == Kind::FileItems));
            moved.extend(entering_tasks.iter().filter(|task| task.planned.name.kind == Kind::BodyCheck).map(|task| task.planned.file));
            moved.sort_unstable();
            moved.dedup();
            let mut owed: SVec<'_, Name> = SVec::new_in(alloc);
            owed.extend(entering_tasks.iter().map(|task| task.planned.file).filter(|file| file.kind == Kind::FileItems));
            owed.sort_unstable();
            owed.dedup();
            let names_missing: bstd::sync::PublishOnce<Name> = bstd::sync::PublishOnce::new();
            let inputs = crate::engine_names::NamesInputs::stood(stage, crate::engine_names::Stood { pages: last, missing: &names_missing });
            let body_tool = tools.of(Name { kind: Kind::BodyCheck, subject: blaze_ids::ContentId([0; 32]) });
            let closed = bodies.ready_reads(cx, &mut store, graph, inputs, scoped, body_tool, &moved, outlined, ready_plant, frame, g)?;
            if let Some(&name) = names_missing.get() {
                return Err(EngineCheckError::MissingRecord { name }.into());
            }
            let kept = Kept { slots: &[], answer: &start, records: &records, stored: Some(last), tools: &tools, read: core::sync::atomic::AtomicU32::new(0) };
            // The planted control (engine_ready_edit.rs `CommitPlant::ReadsNoVisitedTree`).
            let raw_closed_empty = closed.is_empty();
            let closed: &[Name] = match ready_plant {
                crate::engine_ready_edit::CommitPlant::ReadsNoVisitedTree => &[],
                _ => &closed,
            };
            let need_unread_names = !raw_closed_empty
                || matches!(ready_plant, crate::engine_ready_edit::CommitPlant::ReadsNoVisitedTree);
            let unread = match (followed_kept.as_ref(), last_root) {
                (Some(followed), Some(root_dir)) => read_needed(
                    cx,
                    root,
                    &stamps,
                    &kept,
                    &mut store,
                    deferred,
                    followed,
                    root_dir,
                    last_lines.as_ref(),
                    (closed, owed.as_slice()),
                    need_unread_names,
                    outlined,
                    file_counts,
                    workers,
                    Some(linting.rules),
                    alloc,
                )?,
                _ => UnreadOutlines { files: SVec::new_in(alloc), notes: SVec::new_in(alloc) },
            };
            discovered.plan.files_read = discovered.plan.files_read.saturating_add(kept.read.load(core::sync::atomic::Ordering::Relaxed));
            let mut unread_files: Vec<Name, blaze_own::Alloc<'static>> = Vec::with_capacity_in(unread.files.len(), g);
            unread_files.extend_from_slice(&unread.files);
            let has_body_tasks = entering_tasks.iter().any(|task| task.planned.name.kind == Kind::BodyCheck);
            let mut unread_digests: blaze_own::Vec<(blaze_own::String<blaze_own::SharedAlloc<'static>>, blaze_ids::ContentId), blaze_own::SharedAlloc<'static>> = blaze_own::Vec::new_in(heap.shared());
            if !unread_files.is_empty()
                && has_body_tasks
                && let Some(followed) = followed_kept.as_ref()
            {
                let mut slot_count = 0usize;
                for row in followed.now.rows.iter() {
                    if row.kind == crate::sweep::LeafKind::Slot && !row.absent() {
                        slot_count += 1;
                    }
                }
                unread_digests.reserve(slot_count);
                let mut already_sorted = true;
                for row in followed.now.rows.iter() {
                    if row.kind == crate::sweep::LeafKind::Slot && !row.absent() {
                        let path = followed.now.path(row);
                        if already_sorted && let Some((prev, _)) = unread_digests.last() && prev.as_str() > path {
                            already_sorted = false;
                        }
                        unread_digests.push((blaze_own::String::from_str_in(path, heap.shared()), row.id));
                    }
                }
                if !already_sorted {
                    unread_digests.sort_unstable_by(|a, b| a.0.as_str().cmp(b.0.as_str()));
                }
            }
            bodies.unread_outlines(unread_files, (!unread_digests.is_empty()).then(|| blaze_own::Arc::new_in(unread_digests, heap.shared())));
            phases.mark_cx(cx, "ready reads (the visited members' and the entering tasks' outlines read back)", frame);
            return Ok(unread.notes);
        }
        Ok(SVec::new_in(alloc))
    })?;

    // PHASE-MEM-DEBT(CHECKED): returned in `Checked`, which has no lifetime.
    let mut ran = blaze_own::Vec::new_in(heap.alloc());
    // What each stage's records cost this process (engine_store.rs `Ledger`).
    // Boxed ([`made_boxed`]): 3.2 KiB by value (wave-1119 t59), unboxed into `Checked` at the end.
    let mut ledger = made_boxed(heap, crate::engine_store::Ledger::new);
    // The Heads and Bodies stages' reader of the crates' records, in place in the store's
    // mapping for the store's borrow (engine_records.rs): dropped with the store, never in a stage.
    let mut read = made_boxed(heap, || crate::engine_records::EngineRecords::new(heap.alloc()));
    read.plant_unreadable(planted_unreadable);
    // The same plant for a scope made by need (engine_bodies.rs `scope_by_need`).
    bodies.plant_unreadable(planted_unreadable);
    // The row key's control (engine_ready_edit.rs `CommitPlant::RowKeyUnitOnly`), on either
    // driver: the command's plant is `None`.
    bodies.plant_rows(ready_plant);
    // Each phase's wall, its tasks' times, its merge and its put (engine_times.rs).
    let clock = &env.clock;
    let mut times = made_boxed(heap, || crate::engine_times::Times::new_in(alloc));
    let mut phase_times = std::vec::Vec::new_in(std::alloc::Global);
    // The request's frozen heads, counted at the Bodies phase's merge (engine_seeds.rs).
    // Boxed ([`made_boxed`]): 2.1 KiB by value (wave-1119 t59), unboxed into `Checked` at the end.
    let mut seed_counts = made_boxed(heap, crate::engine_seeds::SeedCounts::default);
    #[cfg(test)]
    let mut planted_kept = blaze_own::Vec::new_in(heap.alloc());

    // 1c. On `Ready`, when `Signature` or `ImplBucket` tasks entered, pre-run them now (and
    // wake any second-wave caller bodies + load their deferred outlines) before creating `Drive`.
    let has_ready_heads = matches!(chosen, crate::engine_ready_edit::Chosen::Wake { .. })
        && woken.iter().any(|name| matches!(name.kind, Kind::Signature | Kind::ImplBucket));
    let (pre_heads, pre_heads_puts, outlines_already_put) = if has_ready_heads
        && let Some(last) = stored.as_ref()
    {
        let (pre, puts) = ready_pre_heads(
            cx,
            root,
            &stamps,
            board,
            phases,
            frame,
            alloc,
            heap,
            &tools,
            workers,
            &env,
            graph,
            scoped,
            names.as_ref(),
            deferred,
            slots,
            followed_kept.as_ref(),
            last_root,
            last_lines.as_ref(),
            last,
            &mut store,
            &mut *read,
            &mut records,
            &mut *bodies,
            &mut *heads,
            outlined,
            file_counts,
            &files,
            given_answers.as_slice(),
            &mut woken,
            &mut entering_tasks,
            &mut unread_notes,
            resplit_sidecars.as_slice(),
            &mut *times,
            &mut *ledger,
            &mut *phase_mem,
            request_mem,
            &pack_outlines,
            &expansion_cache,
            linting.rules,
            ready_plant,
        )?;
        (pre, puts, true)
    } else {
        (SVec::new_in(alloc), 0u32, false)
    };
    let entering = match woke {
        Some(_) => match crate::engine_ready_edit::admit(&woken).map_err(EngineCheckError::ReadyRefused)? {
            crate::engine_ready_edit::EditPath::Ready(entering) => Some(entering),
            crate::engine_ready_edit::EditPath::Phases(why) => return Err(EngineCheckError::ReadyRefused(crate::engine_ready_edit::ReadyRefused::Root(why)).into()),
        },
        None => None,
    };

    // 2. Drive: each phase run, merged, its records put; or, on the ready path, the start held
    // for the engine the wake scopes ([`ready_drive`]).
    let driving = match chosen {
        crate::engine_ready_edit::Chosen::Phases(why) => Driving::Phases(own_frame(|| Engine::new_in(tools, start, &Edit { files: &files }, Everything, blaze_engine::Plant::None, alloc).map(|engine| blaze_own::Box::new_in(engine, heap.alloc())))?, why),
        crate::engine_ready_edit::Chosen::Wake { .. } => Driving::Ready(start),
    };
    // Made in a call of its own and boxed ([`made_boxed`]): 6.6 KiB by value (its `used_all`
    // spread; wave-1119 t59 type sizes), the value and its temporary sat in this frame under
    // every stage (rule 54).
    let mut pool = made_boxed(heap, || Workers::new(WorkersOpts { cx, clock: &env.clock, workers, board, alloc }));
    let mut buffers: SVec<'_, Buffer<'_>> = SVec::new_in(alloc);
    for _ in 0..pool.runs() {
        buffers.push(Buffer::new_in(alloc));
    }
    let members = crate::names::member_dirs(laid_now).or(setup.standing_members.as_deref());
    let lock_now = laid_now.and_then(|laid| laid.lock.as_ref()).or(setup.standing_lock.as_ref());
    let side = lock_now.map(|lockfile| crate::proc_runner::MacroSide {
        reflect_patches,
        elided_macros,
        lock: lockfile,
        place: crate::macros::Place { home: env.home, checkout: env.checkout, members, rows: &rows },
        probes: command_probes.with_env(&env),
        scripts_producer: producers.get::<blaze_ids::producer::Scripts>(),
        // PHASE-MEM-DEBT(Names): the proc macros' expansions on the process heap
        // (proc_runner.rs `MacroSide::heap`, `&'static Heap`): made in a Names phase, read by
        // the Scripts and Names phases after; the record is what should cross.
        heap,
    });
    let handles = Handles {
        root,
        lock: lock_now.map(|lockfile| lockfile.lock),
        members,
        env: &env,
        producers,
        probes: command_probes.with_env(&env),
        side: side.as_ref(),
        reflect_patches,
        elided_macros,
        outlined: &outlined,
        workers,
        board,
        oracle: names_oracle,
        stamps,
        plants: OutlinePlants::now(Some(linting.rules)),
        found: &found_places,
        unsafe_policy,
    };
    let jobs = if scripts.in_plan() && let Driving::Phases(engine, _) = &driving && [Stage::Units, Stage::Outlines, Stage::Scripts].into_iter().any(|stage| engine.has_pending_stage(stage)) {
        Some(Frame::with_reserve(frame.reserved(), bstd::mem::Tag::Other)
            .map_err(|_| CliError::Text { what: "reserving the Scripts and Names jobs frame (engine_check.rs)" })?)
    } else { None };
    let job_frame = jobs.as_ref().unwrap_or(frame);
    let job_alloc = blaze_own::Erased::new(job_frame);
    // The queues share the requested worker limit. Keep the physical scope
    // threaded even when a request admits only one job at a time.
    let scope = cx.scope();
    let mut pipeline = crate::engine_scripts::Pipeline::new(&scope, job_frame, job_alloc.handle(), &handles);
    // What the names say of the found files, set once by the drive ([`serve_found`]).
    let serving = ServeFound { rules: (!skip_lints).then_some(linting.rules), unsafe_policy, skipped: &skipped.files, external: &skipped.external, places: &file_places, eager_bodies, served: core::cell::OnceCell::new() };
    // The drive's state, made once and placed in the request's frame: every stage from here is
    // a call taking it by `&mut`, so this frame holds its pointer and each stage's temporaries
    // die with its call (rule 54; [`Drive`]).
    let rq = frame.alloc(Drive {
        cx,
        root,
        err,
        board,
        active,
        phases: &mut *phases,
        frame,
        alloc,
        heap,
        tools: &tools,
        workers,
        fresh,
        heads_from,
        body_locals,
        request_mem,
        env: &env,
        graph,
        scoped,
        outlined: &outlined,
        planned: &planned,
        discovered: &discovered,
        handles: &handles,
        names,
        scripts: &mut *scripts,
        bodies: &mut *bodies,
        heads: &mut *heads,
        lints: &mut *lints,
        pool: &mut *pool,
        buffers: &mut buffers,
        times: &mut *times,
        ledger: &mut *ledger,
        ran: &mut ran,
        phase_times: &mut phase_times,
        seed_counts: &mut *seed_counts,
        phase_mem: &mut *phase_mem,
        #[cfg(test)]
        planted_kept: &mut planted_kept,
        puts: pre_heads_puts,
        pipelined: false,
        serve: &serving,
        found_served: false,
        pack_outlines: &pack_outlines,
        expansion_cache: &expansion_cache,
        resplit_sidecars: resplit_sidecars.as_slice(),
    });
    let drove = match driving.parts() {
        Ok((mut engine, why)) => {
            if opts.status.every.is_none() && live.is_none() {
                match crate::engine_status::watch_signals(cx, Some(host), root, err, clock, board, || {
                    drive(rq, &mut *engine, &mut store, &mut *read, &mut records, &mut pipeline, last_lines.as_ref(), stored.as_ref(), &files)
                }) {
                    Ok(Ok(())) => Ok(Drove::Phases(engine, why)),
                    Ok(Err(error)) => Err(error),
                    Err(error) => Err(EngineCheckError::Watcher(error).into()),
                }
            } else {
                drive(rq, &mut *engine, &mut store, &mut *read, &mut records, &mut pipeline, last_lines.as_ref(), stored.as_ref(), &files).map(|()| Drove::Phases(engine, why))
            }
        }
        Err(start) => match (stored.as_ref(), woke, entering) {
            (Some(last), Some(woke), Some(entering)) => ready_drive(rq, start, &files, (woken.as_slice(), entering, woke, entering_tasks.as_slice(), given_answers.as_slice()), pre_heads.as_slice(), outlines_already_put, last, &mut store, &mut *read, &mut records, last_lines.as_ref(), ready_plant).map(Drove::Ready),
            _ => Err(EngineCheckError::ReadyRefused(crate::engine_ready_edit::ReadyRefused::Root(crate::engine_ready_edit::PhasesWhy::NoAnswer)).into()),
        },
    };
    // The drive's last read: its borrows of this frame's stages end here.
    let puts = rq.puts;
    let drained = pipeline.drain(cx);
    drop(pipeline);
    let joined = scope.join(cx).map_err(CliError::Pool);
    // The first error in this order is returned and the later ones ignored by name (`and` dropped
    // them unread): the pipeline's drain, the pool's join, the drive.
    let drove = match (drained, joined, drove) {
        (Ok(()), Ok(()), drove) => drove?,
        (Err(first), joined, drove) => {
            if let Err(also) = joined {
                bstd::error::ignored(also, Ignore::AfterFailure);
            }
            if let Err(also) = drove {
                bstd::error::ignored(also, Ignore::AfterFailure);
            }
            return Err(first);
        }
        (Ok(()), Err(first), drove) => {
            if let Err(also) = drove {
                bstd::error::ignored(also, Ignore::AfterFailure);
            }
            return Err(first);
        }
    };
    drop(job_alloc);
    drop(jobs);
    // The ready driver runs no names task (engine_ready_edit.rs `admit`), so nothing is found
    // on it; the found files of the last answer it plans from their places as any file. A find
    // after its drive is its own inconsistency ([`EngineCheckError::FoundOnReady`]).
    if matches!(drove, Drove::Ready(_))
        && let Some((task, file)) = names.as_ref().and_then(|stage| stage.found().iter().find_map(|by| by.outlined.first().map(|one| (by.unit, one.name))))
    {
        return Err(EngineCheckError::FoundOnReady { task, file }.into());
    }
    // The request's outlines from here: the served table when the names moved the found files
    // ([`Served`]), else the walk's.
    let outlined: &[Outlined<'_>] = match serving.served.get() {
        Some(served) => &served.outlined[..],
        None => &outlined[..],
    };
    // 3. The tail, in two calls of their own ([`own_frame`]): from the drive's end through the
    // store's last write, then (after the commit) the profile and the request's counts. Under a
    // debug build every temporary of a function has a stack slot of its own for the whole call,
    // so the tail's words and `?` results sat under every stage's frames (wave-1119 t39:
    // `checking` began 564 KiB below `check`, the bodies at 783 KiB; rule 54, piece C).
    let answered = own_frame(|| -> Result<_, CliError> {
        #[cfg(test)]
        stack_probe::at("checking: the answer's tail");
        // A split wave counts every entered task in its own batch. Attribute the
        // standing tasks once, to the last batch of that wave, for the profile.
        if !ran.is_empty() {
            let mut counts = SMap::new_in(alloc);
            for (phase, planned, entered) in ran.iter_mut() {
                let left = counts.entry(*phase).or_insert_with(|| phase_counts.get(phase).copied().unwrap_or(0));
                *planned = (*left).min(*entered);
                *left -= *planned;
            }
            for (phase, planned, _) in ran.iter_mut().rev() {
                *planned = planned.saturating_add(counts.remove(phase).unwrap_or(0));
            }
        }
        // Boxed on the process heap: 7 KiB by value (wave-1119 t59 type sizes), it rode in this
        // stretch's result, whose slots are [`checking`]'s for the whole call (rule 54).
        let accounts = blaze_own::Box::new_in(blaze_own::Box::into_inner(times).finish(&mut phase_times, workers), heap.alloc());
        // Every phase's arena made and dropped by now (each ended in its iteration).
        phase_mem.counts = request_mem.counts();
        // Every expansion of this command is done: its proc-macro answers to their store, once, so
        // the next command reads them by key (proc_runner.rs `keep`, lane M14).
        // The macro modules this command loaded: compiled now, or taken from their compiled records
        // (blaze-proc-macro host.rs, "Compiled records"): the profile's `macro modules` line.
        let mut macro_modules = None;
        let mut reflect_patch_stats = blaze_proc_macro::comptime_patch::ComptimePatchStats::default();
        if let Some(procs) = names.as_ref().and_then(|stage| stage.names.as_ref()).and_then(|world| world.procs()) {
            procs.keep().map_err(CliError::ProcAnswers)?;
            macro_modules = Some(procs.module_loads());
            reflect_patch_stats = procs.reflect_patch_stats();
        }
        reflect_patch_stats.elided_crates = reflect_patch_stats.elided_crates.max(elided_macros.len() as u64);
        let finishing = clock.now();
        // The engine's answer: the phase path's finished now, the ready path's by its drive.
        let (mut finished, driver_line) = match drove {
            Drove::Phases(engine, why) => (blaze_own::Box::into_inner(engine).finish()?, DriverLine::Phases(why)),
            Drove::Ready(ReadyDrove { finished, facts }) => (finished, DriverLine::Ready(facts)),
        };
        finished.report.settle.finish_ns = clock.now().since(finishing).map_or(0, crate::engine_times::ns);
        // D169: the Outlines tasks' use on the pool's workers, beside the command's phases.
        phases.worked_used("Outlines tasks", &pool.used_all());
        phases.mark_cx(cx, "engine", frame);
        // The heap at each step of the tail (the profile's "tail heap" line): where it grows past
        // the Bodies phase is named by the step, never guessed (rule 17).
        let heap_engine = crate::engine_phase_mem::heap_now();

        // 3. Print: the whole answer's lines (engine_lines.rs), each entered task's block made from
        // its result now, each standing row's copied from the last request's record.
        let signatures_entered = u32::try_from(finished.causes.iter().filter(|one| one.name.kind == blaze_drive::Kind::Signature).count()).unwrap_or(u32::MAX);
        // Each file outlined after the walk ([`serve_found`]): its leaf row, as the walk's (`plan`).
        if let Some(served) = serving.served.get() {
            for (slot, probed) in served.probes.iter() {
                let slot = slot_str(slot, None, "checking")?;
                sweep::opened(slot, *probed, rows);
            }
        }
        // 3. Print: the whole answer's lines, in a call of their own ([`lines_of`]).
        let topology_changed = own_whole
            || base != crate::engine_ready_edit::StoredBase::Own
            || followed_kept.as_ref().is_none_or(|f| f.layout_moved)
            || serving.served.get().is_some();
        let made = lines_of(cx, root, &mut store, laid_now, topology_changed, &finished, &records, last_lines.as_ref(), (names.as_ref(), &*scripts, &mut *bodies, &*heads, &*lints), (outlined, unread_notes.as_slice()), discovered, rows, skipped, scoped, eager_bodies, heap, alloc, frame)?;
        phases.mark_cx(cx, "lines made", frame);
        let heap_lines_made = crate::engine_phase_mem::heap_now();
        // The closing line's count: every file the request has an outline of (on the ready setup,
        // those read back and those it did not need: `slots`), as the phase path's walk outlines each.
        let files_checked = slots.unwrap_or_else(|| u32::try_from(outlined.len()).unwrap_or(u32::MAX));
        if let Some(live) = live {
            live.see(blaze_screen::Step::Says);
        }
        // Re-verify carried `CrateScope` records and their owned children right before printing
        // (`*printed_out = true`), catching any mid-run concurrent compaction that swept a base
        // segment after a phase `flush_puts_par(cx)` adopted a newer manifest so `StoredRecovery` can
        // still retry cleanly before any output is emitted.
        if !restored_scopes.is_empty() {
            let mut scope_check_buf: Vec<blaze_cas::Key, _> = Vec::new_in(heap.alloc());
            for &(name, rec) in &restored_scopes {
                if records.changes.contains_key(&name) {
                    continue;
                }
                if finished.answer.row_facts(name).map_err(EngineError::from)?.is_some_and(|row| !row.failed) {
                    scope_check_buf.clear();
                    crate::engine_answer_rows::verify_scope_record_owned(&opened.lent, rec, &mut scope_check_buf)
                        .map_err(|why| crate::engine_answer::payload_error(name, rec, why))?;
                }
            }
        } else if let (crate::engine_ready_edit::Chosen::Wake { .. }, Some(prev_stored)) = (chosen, stored.as_ref())
            && let Some(work) = finished.answer.work()
        {
            prev_stored.verify_dirty_scope_records(&opened.lent, work.rows.keys().copied(), |name| records.changes.contains_key(&name), alloc)?;
        }
        *printed_out = true;
        let printed = print_answer(cx, root, &view_slot, &mut store, &made, rows, (names.as_ref(), &*bodies), &finished, (outlined, files_checked), unreadable.as_ref(), names_oracle, &*phases, shown, frame, out)?;
        let AnswerPrinted { tally, lines_key, lines_bytes, status, oracle, bodies_whole } = printed;
        let Made { unprinted, unused_dep_keys, .. } = made;
        phases.mark_cx(cx, "answer printed", frame);
        let heap_printed = crate::engine_phase_mem::heap_now();
        // The answer stored, its pointer written last, all in the store's one commit after it.
        let report = finished.report;
        let request_gen = finished.answer.serial.0;
        // The leaf rows of the checkout reads a row of the answer still reads: the scripts', and
        // the bodies' computed data includes (engine_script_reads.rs `keep_rows`). Kept while a
        // row READS the cell, not while its `Given` task has a row: a planned task always has
        // one, so a read no row makes any more would be followed forever (rule 18). One lookup
        // of the cell's readers a followed or fresh read (its readers page).
        let refused = core::cell::Cell::new(None);
        let followed_all_kept = !finished.answer.any_reader_removed_of(Kind::Given);
        scripts.script_rows(followed_kept.as_ref().map(|followed| &followed.now), bodies.data_files(), followed_all_kept, |name, from_followed| {
            let cell = CellId { of: name, cell: WHOLE };
            if from_followed && !finished.answer.reader_removed(cell) {
                return true;
            }
            match blaze_engine::LastAnswer::readers(&finished.answer, cell, blaze_own::Alloc::from(alloc)) {
                Ok(readers) => readers.iter().any(|reader| *reader != name),
                Err(error) => {
                    refused.set(Some(error));
                    false
                }
            }
        }, |kind, path| script_sweep.as_ref().is_some_and(|sweep| sweep.is_direct(kind, path)), |kind, path, answer| crate::engine_script_reads::settled_meta_stamp(cx, root, &stamps, sweep::Plant::None, kind, path, answer), rows);
        if let Some(error) = refused.into_inner() {
            return Err(EngineError::from(error).into());
        }
        // Keep `~/.blaze/{proc-macro,build-script}-modules` `HomeListing` rows ONLY when a
        // `MacroModule` task actually failed (refreshing both listings AFTER `drive()` so any
        // sibling module that self-compiled during the run never triggers a warm no-op cert miss).
        // When no `MacroModule` failed, strip all `HomeListing` rows so newly self-compiled
        // modules never invalidate certificates or `Stood` across workspaces.
        let mut macro_module_failed = false;
        if matches!(driver_line, DriverLine::Phases(_)) {
            for one in planned.iter() {
                if one.name.kind == Kind::MacroModule
                    && finished.answer.row_facts(one.name).map_err(EngineError::from)?.is_some_and(|row| row.failed)
                {
                    macro_module_failed = true;
                    break;
                }
            }
            rows.remove_home_listings();
            if macro_module_failed {
                let post_stamps = FromMeta::now(clock);
                let home_dir = Some(opened.home.dir());
                sweep::read_home_listing(cx, home_dir, &post_stamps, crate::macros::MODULE_LISTING, rows, frame)?;
                sweep::read_home_listing(cx, home_dir, &post_stamps, crate::scripts::MODULE_LISTING, rows, frame)?;
            }
        }
        let mut payloads = SMap::new_in(alloc);
        payloads.extend(records.changes.into_iter().filter_map(|(name, key)| key.map(|key| (name, key))));
        // The causes the commit keeps: every entered task's; a test's plant leaves the first out
        // (engine_ready_edit.rs `CommitPlant`, rule 23's control of the drivers' world test).
        let causes = match ready_plant {
            crate::engine_ready_edit::CommitPlant::None
            | crate::engine_ready_edit::CommitPlant::PagedHeadsMiss
            | crate::engine_ready_edit::CommitPlant::StandingDropsHeads
            | crate::engine_ready_edit::CommitPlant::ReadsNoVisitedTree
            | crate::engine_ready_edit::CommitPlant::RowKeyUnitOnly
            | crate::engine_ready_edit::CommitPlant::HoldersKeyedByText
            | crate::engine_ready_edit::CommitPlant::DeferredNeverVisited => &finished.causes[..],
            crate::engine_ready_edit::CommitPlant::DropsMovedPage => finished.causes.get(1..).unwrap_or(&[]),
        };
        let mut kept_answer = blaze_engine::pages::Kept::after(SMap::new_in(alloc), finished.answer, causes, payloads);
        for &(cell, reader, bloom) in bodies.reader_blooms() {
            crate::engine_answer::insert_changed_reader_bloom(&mut kept_answer.answer, stored.as_ref(), cell, reader, bloom)
                .map_err(crate::engine_answer::page_error)?;
        }
        if let Some(names) = names.as_mut() {
            for &(cell, reader, bloom) in names.reader_blooms() {
                crate::engine_answer::insert_changed_reader_bloom(&mut kept_answer.answer, stored.as_ref(), cell, reader, bloom)
                    .map_err(crate::engine_answer::page_error)?;
            }
        }
        for &(cell, reader, bloom) in heads.reader_blooms() {
            crate::engine_answer::insert_changed_reader_bloom(&mut kept_answer.answer, stored.as_ref(), cell, reader, bloom)
                .map_err(crate::engine_answer::page_error)?;
        }
        // Each planned file's place beside its plan digest in the root (blaze-engine pages.rs
        // `FilePlace`), the same on both drivers.
        kept_answer.places.extend(file_places.iter().copied());
        // The found files' places as the names left them ([`serve_found`]): a dropped file keeps none.
        if let Some(served) = serving.served.get() {
            for (file, place) in served.places.iter() {
                match place {
                    Some(place) => {
                        kept_answer.places.insert(*file, *place);
                    }
                    None => {
                        kept_answer.places.remove(file);
                    }
                }
            }
        }
        // Whether every line printed beyond the closing one and its coverage is in the lines record,
        // or the next certificate cannot stand (it prints that record alone).
        let replayable = unprinted == 0 && bodies.ownerless == 0;
        let printed = crate::engine_answer::Printed { names: names.is_some(), bodies_whole, replayable, lints_skipped: skip_lints };
        // Carry forward the standing `.grains` / `.members` keys when this request did not enter a
        // Bodies phase (e.g. scoped `blaze test -p` narrowing `own_whole` with zero entered bodies
        // or a Lint/FileItems-only edit) so the next request stays on `Ready` with zero
        // `ReadyRefused::Members` and whole-workspace bases propagate them to other worktrees.
        let next_grains = bodies.grains_record().or(grains_record);
        let next_members = bodies.members_record().or(members_record);
        let new_data_file = bodies.data_files().any(|(kind, path, _)| {
            followed_kept.as_ref().is_none_or(|f| {
                !f.now.rows.iter().any(|leaf| leaf.kind == kind.leaf() && f.now.path(leaf) == path)
            })
        });
        // The records the answer's root keeps beside its rows' own: each member's listing row and
        // each head listing, sorted, one each (a record the root does not name is collected and made
        // again by the next command: correct, but past the floor).
        let mut merged_beside = heads.listing_keys(heap.alloc());
        if let Some(names_stage) = names.as_ref() {
            let scope_bsd1 = names_stage.semantic_deps_keys();
            if !scope_bsd1.is_empty() {
                merged_beside.extend(scope_bsd1.iter().copied());
            }
        }
        {
            let member_keys = bodies.member_row_keys();
            if !member_keys.is_empty() {
                merged_beside.extend(member_keys.iter().copied());
            }
        }
        {
            let typed_keys = bodies.typed_record_keys();
            if !typed_keys.is_empty() {
                merged_beside.extend(typed_keys.iter().copied());
            }
        }
        if !unused_dep_keys.is_empty() {
            merged_beside.extend(unused_dep_keys.iter().copied());
        }
        drop(unused_dep_keys);
        if merged_beside.len() > 1 {
            merged_beside.sort_unstable();
            merged_beside.dedup();
        }
        let kept_beside: &[blaze_drive::Key] = merged_beside.as_slice();
        let leaf_set_changed = matches!(driver_line, DriverLine::Phases(_))
            || base == crate::engine_ready_edit::StoredBase::OtherCheckout
            || new_data_file
            || !followed_all_kept
            || file_counts.probed > 0
            || serving.served.get().is_some();
        let save_hint = crate::engine_answer::LastSaveHint {
            pointer: (base != crate::engine_ready_edit::StoredBase::OtherCheckout)
                .then(|| pointer.as_ref().map(|p| p.key))
                .flatten(),
            leaves: (!leaf_set_changed)
                .then(|| pointer.as_ref().map(|p| (&p.leaves, p.leaves_bytes)))
                .flatten(),
        };
        // One commit call for both drivers, so what follows it (the scripts' status keep) follows
        // either: the ready path's writes the pages its changed rows sit on and no header shard
        // (engine_answer.rs `save_changes`); the phase path's rewrites the shards too (`save_edit`).
        let save_base = if check_scope.is_whole() {
            crate::engine_answer::SaveBase::KeepWith(crate::engine_answer::BaseAux {
                members: next_members,
                grains: next_grains,
            })
        } else {
            crate::engine_answer::SaveBase::Skip
        };
        let save = match (chosen, stored.as_ref()) {
            (crate::engine_ready_edit::Chosen::Wake { .. }, Some(prev_stored)) => crate::engine_answer::save_changes(cx, &mut store, &opened.lent, &answer_root, toolchain, place.target, &tools, &kept_answer, printed, (lines_key, &lines_bytes), prev_stored, &rows, &journal, alloc, frame, kept_beside, (pointer.as_ref().map(|pointer| pointer.root), workers), save_base, save_hint),
            _ => crate::engine_answer::save_edit(cx, &mut store, &opened.lent, &answer_root, toolchain, place.target, &tools, &kept_answer, printed, (lines_key, &lines_bytes), stored.as_ref(), &rows, &journal, alloc, frame, kept_beside, (pointer.as_ref().map(|pointer| pointer.root), workers), save_base),
        };
        // A carried payload can disappear after diagnostics have been emitted. The page
        // preflight or reach-index build has refused publication; preserve the check's result.
        let (saved, save_skipped) = match save {
            Ok(saved) => (saved, false),
            Err(error) if missing_carried_save_payload(&error, stored.is_some(), |name| kept_answer.records.contains_key(&name)) =>
            {
                let warning = bstd::mem::format_in!(frame, "stored answer save skipped: {error}\n");
                bstd::error::ignored(error, Ignore::SaveSkipped);
                err.write_all(cx, warning.as_bytes())?;
                (crate::engine_answer::Saved::default(), true)
            }
            Err(error) => return Err(error),
        };
        if let Some(sweep) = script_sweep.as_mut() { sweep.keep(cx, &mut store, answer_root.as_str(), &rows, frame)?; sweep_counts.status = Some(sweep.counts()); }
        let stored_keys = (!save_skipped).then(|| crate::engine_answer::StoredKeys::of(&saved, stored.as_ref()));
        let (task_pages_read, header_pages_read) = stored.as_ref().map_or((0, 0), |one| one.read_counts());
        let pages_read = stored.as_ref().map(|one| one.pages_read_line()).unwrap_or_default();
        // Pin or O(1)-renew `<answer_root>.grains` and `<answer_root>.members`: skip rewriting the
        // 32-byte root record when this checkout's own root already names the exact same key, and
        // re-pin the standing key from `aux_read_root` on scoped `own_whole` / `OtherCheckout` runs.
        let same_own_root = !fresh && !own_whole && base != crate::engine_ready_edit::StoredBase::OtherCheckout;
        if !save_skipped && let Some(key) = next_grains {
            let unchanged = same_own_root && grains_record == Some(key);
            if !unchanged || !opened.lent.rely_root(grains_root.as_str(), blaze_cas::plain::ROOT_LIFE_NS).is_live() {
                store.pin(grains_root.as_str(), &[key])?;
            }
        }
        if !save_skipped && let Some(key) = next_members {
            let unchanged = same_own_root && members_record == Some(key);
            if !unchanged || !opened.lent.rely_root(members_root.as_str(), blaze_cas::plain::ROOT_LIFE_NS).is_live() {
                store.pin(members_root.as_str(), &[key])?;
            }
        }
        phases.mark_cx(cx, "answer stored", frame);
        #[cfg(test)]
        let audited = audit_answer(&kept_answer.answer, alloc, heap.alloc())?;
        #[cfg(not(test))]
        let audited = NotAudited;
        drop(kept_answer);
        let heap_stored = crate::engine_phase_mem::heap_now();
        // The store's one commit, after the answer, as `check`'s (main.rs).
        crate::store::Store::after_answer(&mut store, cx, &mut blaze_drive::profile::Profile::default())?;
        // Nothing read in place outlives the store's borrow of its `Lent` (engine_records.rs).
        drop(read);
        #[cfg(test)]
        let store_mapped_all = store.did_map_all();
        drop(store);
        #[cfg(not(test))]
        let store_mapped_all = false;
        if status == Status::OK && tally.failures == 0 && shown.counts.failures == 0
            && let Some(remote_cas) = remote_cas
        {
            remote_cas.finish_green(cx, opened.home.dir(), &opened.lent, opened.lent.wall_ns() / 1_000_000)?;
        }
        Ok(blaze_own::Box::new_in((finished.causes, report, request_gen, saved, stored_keys, (task_pages_read, header_pages_read, pages_read), (tally, status, oracle), accounts, (macro_modules, reflect_patch_stats), (heap_engine, heap_lines_made, heap_printed, heap_stored), driver_line, signatures_entered, audited, leaf_set_changed, store_mapped_all), heap.alloc()))
    })?;
    // The whole cleanup line: this profile is written after the commit (store.rs).
    #[cfg(test)]
    let store_segments = opened.lent.mapped_of_named();
    let cleanup = finish_store_for_check(cx, opened, reuse_store, teardown, phases.clock(), err)?;
    phases.mark_cx(cx, "store committed", frame);
    own_frame(|| -> Result<BoxedChecked, CliError> {
        let (causes, report, request_gen, saved, stored_keys, (task_pages_read, header_pages_read, pages_read), (tally, status, oracle), accounts, (macro_modules, reflect_patch_stats), (heap_engine, heap_lines_made, heap_printed, heap_stored), driver_line, signatures_entered, audited, _leaf_set_changed, _store_mapped_all) = blaze_own::Box::into_inner(answered);
        #[cfg(test)]
        let (undefined_reads, head_rows, lint_rows) = audited;
        #[cfg(not(test))]
        let NotAudited = audited;
        let because = entered_because(&causes, alloc);
        let mut text = profile_text(&ran, &report, &because, &causes, &outlined, phases, frame);
        bodies.profile(&outlined, workers, &mut text);
        let _ = pool.balance_line(&mut text);
        lints.profile(&mut text);
        scripts.profile(&mut text);
        crate::engine_memory::profile(&ledger, names.as_ref(), &mut text);
        if names_oracle.on() && let Some(stage) = names.as_ref() {
            stage.oracle_profile(&mut text);
        }
        // The head tasks' freezes by unit (engine_heads.rs `UnitCounts`), said beside the table's.
        seed_counts.units = heads.unit_counts();
        seed_counts.once = crate::engine_heads_once::counts(&*heads);
        crate::engine_seeds::profile(&seed_counts, &mut text);
        // A task by what it is about: a file's path, a crate's name, a script's crate, a body's item.
        let world = names.as_ref().and_then(|stage| stage.names.as_ref());
        // Written into the profile's text in place: no string a label (engine_times.rs `Label`).
        let label = |name: Name, into: &mut dyn core::fmt::Write| -> bool {
            match name.kind {
                // A body task's item, or one slice of an entry's bodies (engine_bodies.rs `task_label`).
                Kind::BodyCheck => bodies.task_label(name, into),
                Kind::Signature => heads.task_label(name, into),
                Kind::CrateScope => world.and_then(|world| world.crate_at(name.subject)).is_some_and(|at| crate_named(world, at, "", into)),
                // A build script's module lookup, by the crate whose script it is (not_checked.rs's words).
                Kind::MacroModule => world.and_then(|world| world.script_module(name.subject)).is_some_and(|module| crate_named(world, module.crate_at, " (its build script's module)", into)),
                _ => match outlined.binary_search_by(|one| one.name.cmp(&name)) {
                    Ok(at) => core::str::from_utf8(&outlined[at].path).is_ok_and(|path| into.write_str(path).is_ok()),
                    Err(_) => world.and_then(|world| world.script_readers(name).next()).is_some_and(|at| crate_named(world, at, " (its build script)", into)),
                },
            }
        };
        crate::engine_times::write(&phase_times, &accounts, workers, &label, &mut text);
        ledger.write(&mut text);
        // Each stage's tasks, times and memory, by the status's printer (engine_status.rs).
        let _ = crate::engine_status::write_status(board, crate::engine_status::Heading::End, board.now(clock), &mut text);
        {
            let from = match (read_from_last, own_whole, own_scoped, base) {
                (false, _, _, _) => "started from no answer",
                (true, true, _, crate::engine_ready_edit::StoredBase::Own) => "started from this checkout's whole-workspace stored answer",
                (true, true, _, _) => "started from this checkout's whole-workspace stored answer, written under other tools",
                (true, false, true, _) => "started from this checkout's scoped stored answer",
                (true, false, false, crate::engine_ready_edit::StoredBase::Own) => "started from the stored answer",
                (true, false, false, crate::engine_ready_edit::StoredBase::ToolsMoved) => "started from the stored answer, written under other tools",
                (true, false, false, crate::engine_ready_edit::StoredBase::OtherCheckout | crate::engine_ready_edit::StoredBase::ScopedNarrow) => "started from the stored answer of another checkout (its workspace's base)",
            };
            // A full frame cuts the profile short where it stood (as `profile_text`).
            let _ = writeln!(text, "stored answer: {from}; written: {} record(s) put, {} page(s), {} bytes", saved.puts, saved.pages, saved.bytes);
            let _ = writeln!(text, "stored answer base: {}", saved.base);
            let _ = writeln!(text, "stored answer pages read through publication: {task_pages_read} task, {header_pages_read} producer header; changed pages written: {} task ({} bytes, the largest {}), {} producer header", saved.new_pages, saved.new_page_bytes, saved.largest_new_page, saved.new_headers);
            let _ = writeln!(text, "{pages_read}");
            // The rows asked of the stored answer by kind, repeats and distinct names apart (rule
            // 17: which rows the request's reads are, before why they scale).
            if let Some(stored_keys) = &stored_keys {
                let _ = writeln!(text, "stored answer {}", stored_keys.asked);
            }
            // Which driver ran the edit (D187): the ready drive's wake and tasks by kind, or why the
            // phases ran (engine_ready_edit.rs `PhasesWhy`).
            let _ = writeln!(text, "{driver_line}");
            if let Some(stored_keys) = &stored_keys {
                let _ = writeln!(text, "{stored_keys}");
            }
            let _ = writeln!(text, "files: {} outline(s) read back from the store (file not read), {} outlined (file read), {} probed by the planner", file_counts.read_back, file_counts.outlined, file_counts.probed);
            let _ = writeln!(text, "{sweep_counts}");
            let _ = writeln!(text, "{journal_counts}");
            let _ = writeln!(text, "{}", discovered.plan);
            let _ = writeln!(text, "{cleanup}");
            let made = phase_mem.counts;
            let _ = writeln!(text, "phase arenas: {} made, {} dropped, {} bytes given back at their drops (engine_phase_mem.rs)", made.made, made.dropped, made.returned);
            let _ = writeln!(text, "{}", tally.tail.line(tally.listed, frame));
            match macro_modules {
                Some(loads) => {
                    let _ = writeln!(text, "{loads}");
                }
                None => {
                    let _ = writeln!(text, "macro modules: none (no proc-macro runner this command)");
                }
            }
            let _ = writeln!(text, "{}", print::reflect_patch_stats_line(reflect_patch_stats));
            let _ = writeln!(text, "tail heap (bytes): engine finished {heap_engine}, lines made {heap_lines_made}, answer printed {heap_printed}, answer stored {heap_stored}");
        }
        // Written in place, never synced, as `check`'s profile (print.rs `profile`).
        // Skip the redundant `.blaze/.gitignore` stat when this checkout already has its own
        // stored answer (written by an earlier command that ensured `.blaze/.gitignore`).
        if !read_from_last || other_checkout {
            crate::print::ensure_checkout_ignore(cx, root)?;
        }
        let file = root.create(cx, &Path::new(print::PROFILE)?)?;
        // The linear file is closed on every exit (a `?` on the append left it open): the
        // append's error is returned first, then the close's.
        let appended = file.append(cx, text.as_bytes(), bstd::fs::Durable::No);
        let closed = file.close(cx, bstd::fs::Durable::No);
        appended?;
        closed?;
        // Emit DuckDB-queryable causal provenance (`.blaze/causal.parquet`) ONLY when tasks
        // actually ran (`report.entered > 0`): standing certificate hits pay 0 writes and 0 allocs.
        if report.entered > 0 && !causes.is_empty() {
            write_causal_provenance(
                cx,
                root,
                request_gen,
                phases.in_main(),
                report.certified,
                &causes,
                planned.as_slice(),
                outlined,
                rows,
                world,
                &*bodies,
                &*heads,
                &phase_times,
                frame,
            )?;
        }
        // PHASE-MEM-DEBT(CHECKED): `Checked` has no lifetime and outlives the request, so its lists
        // are on the process heap.
        let mut kept = blaze_own::Vec::new_in(heap.alloc());
        kept.extend(because.iter().copied());
        Ok(blaze_own::Box::new_in(Checked {
            status,
            failures: shown.counts.failures.saturating_add(tally.failures),
            tasks: u32::try_from(planned.len()).unwrap_or(u32::MAX),
            entered: report.entered,
            phases: ran,
            puts,
            stages: report.stages,
            because: kept,
            bodies: bodies.notes(&outlined, frame),
            times: phase_times,
            certified: false,
            used_whole_root: false,
            from_last: read_from_last,
            unreadable,
            #[cfg(test)]
            undefined_reads,
            #[cfg(test)]
            heads: (head_rows, u32::try_from(heads.refused.len()).unwrap_or(u32::MAX), heads.read_back),
            #[cfg(test)]
            lint_rows,
            #[cfg(test)]
            store_segments,
            #[cfg(test)]
            store_mapped_all: _store_mapped_all,
            signatures_entered,
            eager_dep_bodies_skipped,
            eager_target_bodies_skipped,
            lints: lints.seen(&outlined),
            ownerless: (bodies.ownerless, bodies.ownerless_paths(&outlined)),
            files: *file_counts,
            units: discovered.units,
            plan: discovered.plan,
            pages_written: saved.new_pages,
            records: blaze_own::Box::into_inner(ledger),
            sweep: sweep_counts,
            seeds: blaze_own::Box::into_inner(seed_counts),
            phase_mem: blaze_own::Box::into_inner(phase_mem),
            names_oracle: oracle,
            reflect_patches: reflect_patch_stats,
            stored: stored_keys,
            members_stood: bodies.members_stood(),
            member_rows: bodies.member_row_counts(),
        }, heap.alloc()))
    })
}

/// Maximum leaf count for an unjournaled direct sweep (`marked.is_none()`) that stays well below
/// `blaze_cas::plain::GRACE_NS` (~2 ms for 200 leaves), so warm certificate hits skip eager
/// pre-sweep `Store::map_all`.
const DIRECT_SWEEP_CAP: usize = crate::journal_ask::SMALL_CHECKOUT_LEAVES;

/// Whether [`sweep::Follow::follow_served_with_sdk_parallel`] may perform unbounded filesystem
/// I/O, SDK resolution, or dependency-probe subprocesses that could exceed
/// `blaze_cas::plain::GRACE_NS`: true when `marked.is_none()` and `leaves.len() > DIRECT_SWEEP_CAP`,
/// when any non-`HomeListing` leaf is marked for re-stat/hash, or when the leaf table holds
/// `DepProbes` / `FACT_MOUNT` / `ScriptGit` rows. Small direct sweeps (`<= DIRECT_SWEEP_CAP`)
/// without such rows stay lazy on the `< 12 ms` warm certificate fast path.
fn sweep_may_do_io(leaves: &sweep::Leaves<'_>, marked: Option<&[bool]>) -> bool {
    if let Some(marks) = marked {
        return (0..leaves.len()).any(|i| {
            let row = leaves.row(i);
            if matches!(row.kind, sweep::LeafKind::HomeListing | sweep::LeafKind::MacroFiles) {
                return false;
            }
            marks.get(i).copied().unwrap_or(true)
                || row.kind == sweep::LeafKind::DepProbes
                || (row.kind == sweep::LeafKind::ScriptFile && leaves.path(i).starts_with(sweep::FACT_MOUNT))
        });
    }
    if leaves.len() > DIRECT_SWEEP_CAP {
        return true;
    }
    (0..leaves.len()).any(|i| {
        let row = leaves.row(i);
        row.kind == sweep::LeafKind::DepProbes
            || row.kind == sweep::LeafKind::ScriptGit
            || (row.kind == sweep::LeafKind::ScriptFile && leaves.path(i).starts_with(sweep::FACT_MOUNT))
    })
}

/// One stretch of [`checking`] run in a frame of its own: the stretch is a closure over the
/// request's locals, called here and nowhere else. Under a debug build every temporary of a
/// function keeps its own stack slot for the whole call, so a stretch written inline in
/// [`checking`] sat under every stage's frames however early it ended; called through here its
/// temporaries are this call's, gone when it returns (rule 54; piece C). `inline(never)`: an
/// optimized build keeps the same seam.
#[inline(never)]
fn own_frame<R>(stretch: impl FnOnce() -> R) -> R {
    stretch()
}

/// What the answer's tail hands on in place of the tests' audit ([`audit_answer`]) outside a
/// test build: nothing, by a name rather than `()`.
#[cfg(not(test))]
struct NotAudited;

/// The manifest a units record's findings are at bytes of (blaze-drive key.rs
/// `Name::text_file`): the root's `Cargo.toml` for the root's units ([`Name::units`]), else the
/// sweep row whose `Name::manifest` is `name` (a member's units are named by their manifest's
/// path, units.rs `lay`). `None`: no row is that manifest, and the finding is listed at its name.
fn manifest_path<'r>(rows: &'r Rows<'_>, name: Name) -> Option<&'r [u8]> {
    if name == Name::units() {
        return Some(b"Cargo.toml");
    }
    rows.rows.iter().map(|leaf| rows.path(leaf)).find(|path| path.ends_with("Cargo.toml") && Name::manifest(path.as_bytes()) == name).map(str::as_bytes)
}

/// The answer's lines (engine_lines.rs) and what making them found, by [`lines_of`].
struct Made<'a> {
    lines: crate::engine_lines::Lines<'a>,
    /// Rows with findings that stand and whose block the last record does not hold (a bug of
    /// the write): counted and said, never a quiet pass (rule 3).
    unprinted: u32,
    /// The first such task (by name), so the note names one (rule 19).
    first_unprinted: Option<Name>,
    /// Whether every standing body row's kept block says its body was checked whole.
    standing_bodies_whole: bool,
    /// Per-file `unused_deps` cache record keys read or written this command, pinned under
    /// `{name}.answer` so GC keeps them alive while this answer stands.
    unused_dep_keys: SVec<'a, blaze_drive::Key>,
}

/// The stages [`lines_of`] reads the entered tasks' lines from: Names (when it ran), Scripts,
/// Bodies (its head notes made on demand), Heads and Lints.
type LineStages<'x, 'f, 'b> = (
    Option<&'x NamesStage<'f>>,
    &'x ScriptsStage<'f>,
    &'x mut crate::engine_bodies::BodiesStage<'b>,
    &'x crate::engine_heads::HeadsStage,
    &'x crate::engine_lints::LintsStage,
);

/// 3. Print, its first half: the whole answer's lines (engine_lines.rs), each entered task's
/// block made from its result now, each standing row's copied from the last request's record.
/// A call of its own, so its formatted words and `?` results are never in [`checking`]'s frame
/// (rule 54, bt4 2026-11-20).
#[inline(never)]
#[expect(clippy::too_many_arguments, reason = "the request's handles this step reads, each by its own name")]
fn lines_of<'a, 'f>(
    cx: &Cx,
    root: &Dir<ReadWrite>,
    store: &mut dyn crate::store::Store<'_>,
    laid: Option<&crate::units::Laid<'_>>,
    topology_changed: bool,
    finished: &blaze_engine::Finished<'_>,
    records: &RecordKeys<'_>,
    last_lines: Option<&crate::engine_lines::Last<'a, '_>>,
    (names, scripts, bodies, heads, lints): LineStages<'_, 'f, '_>,
    // The request's outlines, and the plan notes of the files it did not read back (the ready
    // setup's, [`read_needed`]): each kept from the last record.
    (outlined, unread): (&[Outlined<'_>], &[Name]),
    discovered: &crate::engine_units::Discovered<'f>,
    // The sweep's rows: where a units record's manifest is ([`manifest_path`]).
    rows: &Rows<'_>,
    skipped: &Skipped<'_>,
    scoped: Option<&ScopedUnits>,
    eager_bodies: Option<&ScopedUnits>,
    heap: &'static blaze_own::Heap,
    alloc: SharedAlloc<'a>,
    frame: &Frame,
) -> Result<Made<'a>, CliError> {
    #[cfg(test)]
    stack_probe::at("lines_of");
    let mut entered_now: SSet<'_, Name> = SSet::new_in(alloc);
    let mut units_or_scope_entered = false;
    let mut semantic_entered = false;
    for one in finished.causes.iter() {
        entered_now.insert(one.name);
        if matches!(one.name.kind, Kind::Units | Kind::UnitGraph | Kind::CrateScope) {
            units_or_scope_entered = true;
            semantic_entered = true;
        } else if matches!(one.name.kind, Kind::Signature | Kind::BodyCheck) {
            semantic_entered = true;
        }
    }
    // Standing `Kind::BodyCheck` rows only need a `VIEW` header refresh when target/module reach
    // topology may have shifted (the Phases path with narrowing `own_whole`, another checkout's
    // base, moved layout, found files, or an entered Units/UnitGraph/CrateScope task). On the
    // `Ready` path (`laid.is_none()`) and on non-topology Phases edits, every standing body's
    // reaching unit set is unchanged, so keep its block in O(1) zero-copy without opening BEP6
    // pages (`row_facts`) or re-lexing files (`standing_view` -> `file_cuts`).
    let refresh_standing_view = bodies.reach().is_some()
        && (topology_changed || units_or_scope_entered);
    let mut lines = crate::engine_lines::Lines::new_in(alloc);
    let mut unprinted = 0u32;
    let mut first_unprinted: Option<Name> = None;
    // Whether types and borrows were checked whole is a fact of THE ANSWER, never of this
    // request's work: a standing body row (not entered now) whose kept block says its body was
    // not checked whole (refused, failed, not checked), or that has no block to say, makes the
    // stage not whole as a body entered now would (`bodies.whole()`). Read here, over the rows
    // with findings alone (a clean body has none), so O(rows with findings).
    let mut standing_bodies_whole = true;
    let mut body_scratch = Frame::new(bstd::mem::Tag::Diagnostics)
        .map_err(|_| CliError::Text { what: "the body lines scratch frame could not be reserved (engine_check.rs `lines_of`)" })?;
    for name in finished.answer.with_findings.iter() {
        if !entered_now.contains(name) {
            match last_lines.and_then(|last| last.block(*name)) {
                Some(block) => {
                    // A block that does not decode is not known to be of a whole check: not
                    // whole (a pass is never implied, rule 3); `print_all` says its error.
                    if standing_bodies_whole && name.kind == blaze_drive::Kind::BodyCheck && crate::engine_lines::not_checked_whole(block).unwrap_or(true) {
                        standing_bodies_whole = false;
                    }
                    // A file's Told note is the tail's (a target its features skip), made or
                    // carried below: kept here too, it would print twice and grow a request.
                    match name.kind {
                        blaze_drive::Kind::FileItems => {
                            lines.keep_split(*name, block, false).map_err(EngineCheckError::Lines)?;
                        }
                        blaze_drive::Kind::Units => {
                            lines.keep_split_rule(*name, block, crate::unused_deps::is_unused_dep_rule, false).map_err(EngineCheckError::Lines)?;
                        }
                        blaze_drive::Kind::BodyCheck if refresh_standing_view => {
                            let scratch = body_scratch.reset_guard(16 << 20);
                            let file = finished.answer.row_facts(*name).map_err(EngineError::from)?.map(|row| row.file);
                            match file.map(|file| bodies.standing_view(*name, outlined, file, &scratch)).transpose()? {
                                Some(Some(Some((base, row_at, units)))) => {
                                    let body = strip_leading_view(block).map_err(EngineCheckError::Lines)?;
                                    lines.view(*name, base, row_at, &units);
                                    if !body.is_empty() {
                                        lines.keep(*name, body);
                                    }
                                }
                                Some(Some(None)) => {
                                    let body = strip_leading_view(block).map_err(EngineCheckError::Lines)?;
                                    if !body.is_empty() {
                                        lines.keep(*name, body);
                                    }
                                }
                                _ => lines.keep(*name, block),
                            }
                        }
                        _ => lines.keep(*name, block),
                    }
                }
                None => {
                    if name.kind == blaze_drive::Kind::BodyCheck {
                        standing_bodies_whole = false;
                    }
                    unprinted += 1;
                    first_unprinted.get_or_insert(*name);
                }
            }
            continue;
        }
        if name.kind == blaze_drive::Kind::BodyCheck {
            let scratch = body_scratch.reset_guard(16 << 20);
            bodies.lines(*name, outlined, &mut lines, &scratch)?;
            continue;
        }
        if name.kind == blaze_drive::Kind::Lint {
            lints.lines(*name, outlined, &mut lines, frame)?;
            continue;
        }
        // A head task's heads not frozen, each with its reason (engine_head_notes.rs).
        if crate::engine_head_notes::is_head_task(*name) {
            if !bodies.heads_failed.ready {
                // PHASE-MEM-DEBT(Heads): as the Bodies phase's (`Failed::of`, `Alloc<'static>`).
                bodies.heads_failed = crate::engine_head_notes::Failed::of(heads, last_lines, heap.alloc())?;
            }
            bodies.heads_failed.note(heads, *name, &mut lines, frame);
            continue;
        }
        let Ok(at) = outlined.binary_search_by(|one| one.name.cmp(name)) else {
            let one = match discovered.get(*name) {
                Some(one) => Some(one),
                None => names.and_then(|stage| stage.results.iter().find(|one| one.name == *name)).or_else(|| scripts.result(*name)),
            };
            let Some(one) = one else {
                unprinted += 1;
                first_unprinted.get_or_insert(*name);
                continue;
            };
            match &one.made {
                Ok(record) => {
                    // A member's units record's findings are at bytes of its manifest (units.rs
                    // `member_units`: a refused target's table, a toolchain line), so they are
                    // printed in that file: its path is the sweep row whose units name it is
                    // (`Name::manifest`). The root's units record names no file of its own.
                    let manifest = match name.kind {
                        Kind::Units if !record.findings.is_empty() => manifest_path(rows, *name),
                        _ => None,
                    };
                    for &(rule, start, end, from, to) in record.findings.iter() {
                        lines.finding(*name, rule, start, end, manifest, &record.messages[from..to]);
                    }
                }
                Err(failed) => match failed.failure.why {
                    // Its words its cause's name and its crate, as the old path files a wait
                    // (work.rs `filed_answer`): the printer groups the waiters under the cause.
                    Why::Waited { on } => {
                        let label = match name.kind {
                            Kind::CrateScope => names.and_then(|stage| stage.names.as_ref()).and_then(|world| world.crate_at(name.subject).map(|at| world.crate_label(at))),
                            _ => None,
                        };
                        lines.note(*name, crate::engine_lines::Class::Waited, crate::not_checked::waited::words(on, label, frame).as_bytes());
                    }
                    _ => {
                        let words = match failed.words {
                            Some(words) => bstd::mem::format_in!(frame, "{}: {words}", failed.failure),
                            None => bstd::mem::format_in!(frame, "{}", failed.failure),
                        };
                        lines.note(*name, crate::engine_lines::Class::Failure, words.as_bytes());
                    }
                },
            }
            continue;
        };
        let one = &outlined[at];
        match &one.made {
            Ok(record) => {
                for &(rule, start, end, from, to) in record.findings.iter() {
                    lines.finding(*name, rule, start, end, Some(&one.path), &record.messages[from..to]);
                }
            }
            Err(why) => {
                let path = slot_str(&one.path, Some(*name), "lines_of")?;
                let failure = blaze_drive::TaskFailure { name: *name, why: *why };
                lines.note(*name, crate::engine_lines::Class::Failure, bstd::mem::format_in!(frame, "`{path}`: its outline failed: {failure}").as_bytes());
            }
        }
    }
    // The plan's notes (a file no unit holds), no task's: made now, or kept (engine_body_plan.rs).
    bodies.plan_lines(outlined, unread, last_lines, &mut lines, frame);
    for target in skipped.targets.iter() {
        let path = outlined.binary_search_by(|one| one.name.cmp(&target.root)).ok().and_then(|at| core::str::from_utf8(&outlined[at].path).ok()).unwrap_or("?");
        let target_name = path.rsplit('/').next().unwrap_or(path).strip_suffix(".rs").unwrap_or(path);
        let package = names.and_then(|stage| stage.names.as_ref()).and_then(|names| {
            let directory = path.rsplit_once('/').map_or("", |(directory, _)| directory);
            let list = names.list();
            (0..blaze_world::crate_list::CrateGraph::len(list))
                .find(|r| list.root(*r).strip_prefix("/0/").is_some_and(|root| root.rsplit_once('/').map_or("", |(directory, _)| directory) == directory))
                .map(|r| list.package(r))
        }).unwrap_or("?");
        lines.note(target.root, crate::engine_lines::Class::Told, bstd::mem::format_in!(frame, "bin `{target_name}` of package `{package}` is not built: its required feature is off; {} file(s) not checked", target.files).as_bytes());
    }
    // The ready path walks nothing: each skipped target's note as the last request printed it,
    // the Told entries of the last record's `FileItems` blocks (only the tail writes a file's
    // Told note), which the phase path makes again with the same words (no layout row moved).
    if skipped.carried {
        let last = last_lines.ok_or(EngineCheckError::ReadyRefused(crate::engine_ready_edit::ReadyRefused::Root(crate::engine_ready_edit::PhasesWhy::NoAnswer)))?;
        for &(name, block) in last.blocks_of(blaze_drive::Kind::FileItems) {
            lines.keep_split(name, block, true).map_err(EngineCheckError::Lines)?;
        }
    }
    // Unused-dependency warnings (unused_deps.rs): computed fresh on the Phases path where `laid`
    // holds every member's manifest metadata (hitting the per-file `BUD1` CAS cache for unchanged
    // files), and carried forward from the last lines record on the Ready path (zero extra
    // Unused-dependency semantic analysis: runs when layout ran (`laid.is_some()`) OR whenever
    // any semantic task (`Units`/`UnitGraph`/`CrateScope`/`Signature`/`BodyCheck`) entered
    // (reading `BMD1` from the store on Ready/standing-layout edits with zero manifest I/O).
    // On pure no-op cache hits (`laid.is_none() && !semantic_entered`), carry standing findings
    // from `last_lines` in O(1).
    let mut unused_dep_keys: SVec<'a, blaze_drive::Key> = SVec::new_in(alloc);
    let mut carry_standing_unused = false;
    if laid.is_some() || semantic_entered || last_lines.is_none() {
        let mut skipped_roots: Vec<&str, &Frame> = Vec::with_capacity_in(skipped.targets.len(), frame);
        for target in skipped.targets.iter() {
            if let Ok(at) = outlined.binary_search_by(|one| one.name.cmp(&target.root))
                && let Some(one) = outlined.get(at)
                && let Ok(path) = core::str::from_utf8(&one.path)
            {
                skipped_roots.push(path);
            }
        }
        let ran = crate::unused_deps::collect(cx, root, store, laid, names, finished, records, outlined, &skipped_roots, scoped, eager_bodies, last_lines, &mut lines, &mut unused_dep_keys, frame)?;
        if !ran {
            carry_standing_unused = scoped.is_none() || !topology_changed;
        }
    } else {
        carry_standing_unused = scoped.is_none() || !topology_changed;
    }
    if carry_standing_unused {
        if let Ok(Some(units_row)) = finished.answer.row_facts(Name::units()) {
            unused_dep_keys.push(crate::unused_deps::member_deps_key(units_row.key));
        }
        if let Some(last) = last_lines {
            for &(name, block) in last.blocks_of(blaze_drive::Kind::Units) {
                lines.keep_split_rule(name, block, crate::unused_deps::is_unused_dep_rule, true).map_err(EngineCheckError::Lines)?;
            }
        }
    }
    // A build script whose outputs this command uses and does not keep says so, once (lane NR2).
    // None on the ready path: such a script's row is owed (engine_scripts.rs: `buffer.owed`),
    // and `choose_driver` refuses an answer that owes (the phase path enters it and says it again).
    for (name, why) in scripts.unkept() {
        lines.note(name, crate::engine_lines::Class::Told, bstd::mem::format_in!(frame, "{}", crate::engine_scripts::UnkeptWords(name, why)).as_bytes());
    }
    Ok(Made { lines, unprinted, first_unprinted, standing_bodies_whole, unused_dep_keys })
}

/// What [`print_answer`] printed and decided.
struct AnswerPrinted<'a> {
    tally: crate::engine_lines::Tally,
    /// The lines record's key and bytes, put with the answer.
    lines_key: blaze_drive::Key,
    lines_bytes: SVec<'a, u8>,
    status: Status,
    oracle: Option<crate::engine_names::OracleTotals>,
    /// Types and borrows checked whole: every body of the answer was.
    bodies_whole: bool,
}

/// 3. Print, its second half: the lines rendered and published, the notes, the coverage, the
/// closing line, the names oracle's sums; the command's status. A call of its own, so its
/// formatted notes and `?` results are never in [`checking`]'s frame (rule 54, bt4 2026-11-20).
#[inline(never)]
#[expect(clippy::too_many_arguments, reason = "the request's handles this step reads, each by its own name")]
fn print_answer<'m, 'f, 'a>(
    cx: &Cx,
    root: &Dir<ReadWrite>,
    view_slot: &crate::engine_lines::ViewSlot<'m, 'f>,
    store: &mut crate::store::CommandStore<'m, '_, bstd::io::LentDriver>,
    made: &Made<'a>,
    rows: &mut Rows<'_>,
    (names, bodies): (Option<&NamesStage<'_>>, &crate::engine_bodies::BodiesStage<'_>),
    finished: &blaze_engine::Finished<'_>,
    (outlined, files_checked): (&[Outlined<'_>], u32),
    unreadable: Option<&crate::engine_answer::Unreadable>,
    names_oracle: crate::engine_names::NamesOracle,
    phases: &Phases,
    shown: &mut print::Shown<'f>,
    frame: &'f Frame,
    out: &Out,
) -> Result<AnswerPrinted<'a>, CliError> {
    #[cfg(test)]
    stack_probe::at("print_answer");
    let Made { lines, unprinted, first_unprinted, standing_bodies_whole, unused_dep_keys: _ } = made;
    let (unprinted, first_unprinted) = (*unprinted, *first_unprinted);
    // Render and publish the immutable view alongside the semantic lines record.  On the next
    // unchanged request `ViewSlot::certified` can transfer these bytes without decoding or
    // sorting the lines record again.
    let (tally, (lines_key, lines_bytes)) = view_slot.render(cx, root, store, lines, rows, shown, frame, out)?;
    let unchecked = tally.unchecked;
    if bodies.ownerless > 0 {
        print::note(cx, bstd::mem::format_in!(frame, "{} body(ies) in files no member crate's records hold were not checked (engine_bodies.rs)", bodies.ownerless).as_str(), shown, frame, out)?;
    }
    if unprinted > 0 {
        // The first by its kind and its file's path (the row's file: an outline's name).
        let first = if let Some(name) = first_unprinted {
            let file = finished.answer.row_facts(name).map_err(EngineError::from)?.map(|row| row.file);
            let path = file.and_then(|file| outlined.binary_search_by(|one| one.name.cmp(&file)).ok()).map_or("?", |at| core::str::from_utf8(&outlined[at].path).unwrap_or("?"));
            Some((name.kind, path))
        } else {
            None
        };
        let (kind, path) = first.unwrap_or((Kind::BodyCheck, "?"));
        print::note(
            cx,
            bstd::mem::format_in!(frame, "{unprinted} task(s) with findings, or failed, have no block in the lines record (engine_check.rs `check`, engine_lines.rs: no printer writes their kind, or the last request's record lacks it): they are not printed here; first: a {kind:?} task of `{path}`").as_str(),
            shown,
            frame,
            out,
        )?;
    }
    if let Some(why) = unreadable {
        print::note(cx, bstd::mem::format_in!(frame, "{why}").as_str(), shown, frame, out)?;
    }
    // Types and borrows are checked whole when every body of the answer was: those entered now
    // (engine_bodies.rs `whole`) and those that stand (`standing_bodies_whole`, above).
    let bodies_whole = names.is_some() && bodies.whole() && *standing_bodies_whole;
    let (ran_stages, not_stages) = crate::check_coverage(names.is_some(), bodies_whole, bodies_whole && tally.borrows == 0, frame);
    let coverage = (!not_stages.is_empty()).then_some(blaze_report::frame::Coverage { ran: &ran_stages, not: &not_stages });
    let silent_clean = shown.quiet_when_clean
        && shown.counts.failures == 0
        && shown.counts.errors == 0
        && shown.counts.warnings == 0
        && unchecked == 0
        && shown.behind.items == 0
        && unprinted == 0
        && unreadable.is_none();
    if !silent_clean {
        print::stage_notes(cx, &not_stages, shown, frame, out)?;
        // Never print "0 errors" or "no errors in" beside items blaze could not check
        // (`check_unchecked_items.rs`).
        let unchecked_only = (unchecked > 0 || shown.behind.items > 0) && shown.counts.errors == 0 && shown.counts.failures == 0;
        if !unchecked_only {
            print::closing(cx, shown, files_checked, phases.in_main(), Some(finished.report.entered), None, coverage, frame, out)?;
        }
    }
    // The bodies not checked, under one line beside the closing line, as `check` prints it.
    if let Some(words) = crate::not_checked::items::summary(unchecked, shown.behind, frame) {
        print::note(cx, words.as_str(), shown, frame, out)?;
    }
    // `--names-oracle` (D158 step 1): its sums, its first disagreements and the crates it did
    // not compare, last; its finding fails the command, and nothing else of the answer moves.
    let oracle = match (names_oracle.on(), names) {
        (true, Some(stage)) => Some(stage.oracle_totals()),
        (true, None) => Some(crate::engine_names::OracleTotals::default()),
        (false, _) => None,
    };
    if let Some(t) = oracle {
        print::note(cx, bstd::mem::format_in!(frame, "names oracle: {} cell(s) compared in {} crate(s), {} disagreement(s) ({} cell difference(s), {} crate(s) whose names records disagree); {} name(s) compared against the names records, {} glob-reached not asked; {} wait(s), {} hop(s), {} module(s); {} crate(s) not compared", t.cells, t.crates, t.disagreements(), t.differences, t.link_differ, t.link_names, t.link_capped, t.waits, t.hops, t.modules, t.not_compared).as_str(), shown, frame, out)?;
        if let Some(stage) = names {
            let (listed, more) = stage.oracle_listed();
            for line in listed {
                print::note(cx, bstd::mem::format_in!(frame, "names oracle disagreement: {line}").as_str(), shown, frame, out)?;
            }
            if more > 0 {
                print::note(cx, bstd::mem::format_in!(frame, "names oracle: {more} more disagreement(s) counted, not listed (the first {} are; a crate's check keeps its first 8 cells)", crate::engine_names::ORACLE_LISTED).as_str(), shown, frame, out)?;
            }
            // `--block-scopes=bodies` (D189): its count line always, then its verdicts.
            if let Some(b) = t.blocks {
                print::note(cx, bstd::mem::format_in!(frame, "names oracle: {b}").as_str(), shown, frame, out)?;
                let (listed, more) = stage.blocks_listed();
                for line in listed {
                    print::note(cx, bstd::mem::format_in!(frame, "names oracle disagreement: {line}").as_str(), shown, frame, out)?;
                }
                if more > 0 {
                    print::note(cx, bstd::mem::format_in!(frame, "names oracle: {more} more block-scopes verdict(s) not listed (the first {} are)", crate::engine_names::ORACLE_LISTED).as_str(), shown, frame, out)?;
                }
            }
            for krate in stage.oracle_missed() {
                print::note(cx, bstd::mem::format_in!(frame, "names oracle: crate `{krate}` was not compared (failed or refused before its check reported)").as_str(), shown, frame, out)?;
            }
        }
        if let Some(finding) = t.finding() {
            print::note(cx, bstd::mem::format_in!(frame, "{finding}").as_str(), shown, frame, out)?;
        }
    }
    let status = match oracle.and_then(|t| t.finding()) {
        Some(_) => Status::FAILED,
        None => status_of(&tally, unprinted, shown, coverage.is_some()),
    };
    Ok(AnswerPrinted { tally, lines_key, lines_bytes, status, oracle, bodies_whole })
}

/// The certificate's print and commit: nothing the stored answer read moved, so its lines are
/// replayed (or printed again) and the journal's checkpoint and roots renewed. A call of its own
/// so its temporaries (the coverage, the tally, the formatted names) are never in
/// [`checking`]'s frame (rule 54, bt4 2026-11-20). The store is committed by the caller after.
#[inline(never)]
#[expect(clippy::too_many_arguments, reason = "the certificate edge: each argument one handle of it")]
fn certified<'m, 'f, D: blaze_core::Driver, S: crate::store::Sharing>(
    cx: &Cx,
    root: &Dir<ReadWrite>,
    view_slot: Option<&crate::engine_lines::ViewSlot<'m, 'f>>,
    pointer: &crate::engine_answer::Pointer<'_>,
    lines: &crate::engine_lines::Last<'_, '_>,
    scoped_filtered: Option<(&crate::engine_lines::Lines<'_>, bool)>,
    answer_root: &str,
    adopted: bool,
    journal: (&crate::journal_checkpoint::Chosen<'_>, &crate::journal_checkpoint::Places<'_>, &mut crate::journal_checkpoint::Counts),
    store: &mut crate::store::CommandStore<'m, '_, D, S>,
    (tools, toolchain): (&blaze_engine::Tools, blaze_toolchain::ToolchainId),
    shown: &mut print::Shown<'f>,
    phases: &mut Phases,
    (request_mem, heap): (&core::cell::OnceCell<crate::engine_phase_mem::RequestMem>, &'static blaze_own::Heap),
    frame: &'f Frame,
    out: &Out,
) -> Result<(Status, crate::engine_lines::Tally, u32), CliError> {
    let (chosen, now_places, journal_counts) = journal;
    let facts = pointer.facts;
    // A rendered view is immutable under its semantic lines key and presentation.  A hit
    // transfers the stored stream in one write, avoiding a re-render of every note and finding.
    // Older answers, a different view, or a caller needing a listing take the ordinary semantic
    // printer below and publish a view on the next edit. When a scoped check certifies directly
    // from `whole_root` via `scoped_filtered`, render the filtered subset directly without
    // reading or overwriting `whole_root`'s rendered view slot.
    let (tally, view_hit, whole) = match (scoped_filtered, view_slot) {
        (Some((filtered, scoped_bodies_whole)), _) => (
            crate::engine_lines::print_all(cx, root, filtered.blocks(), shown, request_mem_of(request_mem)?.shared(), frame, out)?,
            false,
            scoped_bodies_whole,
        ),
        (None, Some(slot)) => match slot.certified(cx, pointer.lines, shown, frame, out)? {
            Some(tally) => (tally, true, facts.printed.bodies_whole),
            None => {
                let alloc = if lines.blocks().next().is_none() {
                    heap.shared()
                } else {
                    request_mem_of(request_mem)?.shared()
                };
                (slot.new_view(cx, root, store, pointer.lines, lines, shown, alloc, frame, out)?, false, facts.printed.bodies_whole)
            }
        },
        (None, None) => {
            let alloc = if lines.blocks().next().is_none() {
                heap.shared()
            } else {
                request_mem_of(request_mem)?.shared()
            };
            (
                crate::engine_lines::print_all(cx, root, lines.blocks(), shown, alloc, frame, out)?,
                false,
                facts.printed.bodies_whole,
            )
        }
    };
    let (ran_stages, not_stages) = crate::check_coverage(facts.printed.names, whole, whole && tally.borrows == 0, frame);
    let coverage = (!not_stages.is_empty()).then_some(blaze_report::frame::Coverage { ran: &ran_stages, not: &not_stages });
    let silent_clean = shown.quiet_when_clean
        && shown.counts.failures == 0
        && shown.counts.errors == 0
        && shown.counts.warnings == 0
        && tally.unchecked == 0
        && shown.behind.items == 0;
    if !silent_clean {
        print::stage_notes(cx, &not_stages, shown, frame, out)?;
        let unchecked_only = (tally.unchecked > 0 || shown.behind.items > 0) && shown.counts.errors == 0 && shown.counts.failures == 0;
        if !unchecked_only {
            print::closing(cx, shown, facts.files, phases.in_main(), Some(0), None, coverage, frame, out)?;
        }
    }
    if let Some(words) = crate::not_checked::items::summary(tally.unchecked, shown.behind, frame) {
        print::note(cx, words.as_str(), shown, frame, out)?;
    }
    phases.mark_cx(cx, "answer printed (the certificate)", frame);
    let status = status_of(&tally, 0, shown, coverage.is_some());
    // Read through, so renewed (store/roots.rs, the census).
    let seeds_root = crate::engine_seeds::root_name(tools, frame);
    if adopted {
        // `adopt_certified` already pinned `answer_root`, its reach/answer roots, and its journal
        // root with this checkout's fresh cursor; only renew shared seeds/toolchain (and view).
        let mut to_renew: blaze_own::Vec<&str, &Frame> = blaze_own::Vec::with_capacity_in(2, frame);
        if view_hit
            && let Some(slot) = view_slot
        {
            to_renew.push(slot.name.as_str());
        }
        to_renew.push(seeds_root.as_str());
        store.renew(&to_renew, toolchain)?;
    } else {
        let reach = bstd::mem::format_in!(frame, "{}.{}", answer_root, crate::engine_answer::REACH_ROOT);
        let answer_index = bstd::mem::format_in!(frame, "{}.{}", answer_root, crate::engine_answer::ANSWER_ROOT);
        // The certificate stood on this pointer at this replay's places: when due, they are kept as
        // its journal checkpoint, riding the commit after (journal_checkpoint.rs).
        journal_counts.written = crate::journal_checkpoint::after_certificate(cx, store, answer_root, pointer.key, chosen, now_places.stored(), crate::journal_checkpoint::DUE_EVENTS, frame)?;
        let journal_root = crate::journal_checkpoint::name(answer_root, frame);
        let mut reach_shards = blaze_own::Vec::new_in(frame);
        crate::engine_answer::push_reach_shards(store, answer_root, frame, &mut reach_shards)?;
        let mut to_renew: blaze_own::Vec<&str, &Frame> = blaze_own::Vec::with_capacity_in(6 + reach_shards.len(), frame);
        to_renew.push(answer_root);
        to_renew.push(reach.as_str());
        to_renew.push(answer_index.as_str());
        to_renew.push(journal_root.as_str());
        if view_hit
            && let Some(slot) = view_slot
        {
            to_renew.push(slot.name.as_str());
        }
        to_renew.push(seeds_root.as_str());
        for shard in &reach_shards {
            to_renew.push(shard.as_str());
        }
        store.renew(&to_renew, toolchain)?;
    }
    crate::store::Store::after_answer(store, cx, &mut blaze_drive::profile::Profile::default())?;
    Ok((status, tally, shown.counts.failures.saturating_add(tally.failures)))
}

/// The certificate's profile and its [`Checked`]: a call of its own, so the result's lists and
/// the profile's text are never in [`checking`]'s frame (rule 54).
#[inline(never)]
#[expect(clippy::too_many_arguments, reason = "certificate checked builder: each argument one handle")]
fn certificate_checked(
    cx: &Cx,
    root: &Dir<ReadWrite>,
    (status, tally, failures): (Status, crate::engine_lines::Tally, u32),
    sweep_counts: crate::journal_sweep::SweepCounts,
    journal_counts: &crate::journal_checkpoint::Counts,
    cleanup: &crate::store::roots::CleanupLine,
    phases: &Phases,
    heap: &'static blaze_own::Heap,
    frame: &Frame,
    used_whole_root: bool,
    ignore: CheckoutIgnore,
) -> Result<BoxedChecked, CliError> {
    let tail = tally.tail.line(tally.listed, frame);
    let reflect_patches = blaze_proc_macro::comptime_patch::ComptimePatchStats::default();
    let patch_stats = print::reflect_patch_stats_line(reflect_patches);
    let text = bstd::mem::format_in!(frame, "certificate stood: nothing the stored answer read moved; no task entered, no page read (the lines record alone), nothing written but the roots renewed (and the journal's checkpoint when due)\n{sweep_counts}\n{journal_counts}\n{cleanup}\n{tail}\n{phases}\n{patch_stats}\n");
    if ignore == CheckoutIgnore::Ensure {
        crate::print::ensure_checkout_ignore(cx, root)?;
    }
    // Published whole, as the profile is everywhere else (an open file is linear: an append's
    // `?` would have dropped it open).
    root.publish(cx, &Path::new(print::PROFILE)?, bstd::fs::Content::bytes(text.as_bytes()), bstd::fs::Durable::No)?;
    // PHASE-MEM-DEBT(CHECKED): `Checked` outlives the request (main.rs prints it, the tests read
    // it) and has no lifetime, so its lists are on the process heap; boxed there ([`BoxedChecked`]).
    Ok(blaze_own::Box::new_in(Checked {
        status,
        failures,
        tasks: 0,
        entered: 0,
        phases: blaze_own::Vec::new_in(heap.alloc()),
        puts: 0,
        stages: Default::default(),
        because: blaze_own::Vec::new_in(heap.alloc()),
        bodies: (std::vec::Vec::new_in(std::alloc::Global), 0),
        times: std::vec::Vec::new_in(std::alloc::Global),
        certified: true,
        used_whole_root,
        from_last: true,
        unreadable: None,
        #[cfg(test)]
        undefined_reads: (Vec::new_in(heap.alloc()), 0, 0),
        #[cfg(test)]
        heads: (0, 0, 0),
        #[cfg(test)]
        lint_rows: 0,
        #[cfg(test)]
        store_segments: (0, 0),
        #[cfg(test)]
        store_mapped_all: false,
        signatures_entered: 0,
        eager_dep_bodies_skipped: 0,
        eager_target_bodies_skipped: 0,
        lints: crate::engine_lints::LintsSeen::default(),
        ownerless: (0, std::vec::Vec::new_in(std::alloc::Global)),
        files: Files::default(),
        units: crate::engine_units::Units::default(),
        plan: crate::engine_units::PlanRows::default(),
        pages_written: 0,
        records: crate::engine_store::Ledger::new(),
        sweep: sweep_counts,
        seeds: crate::engine_seeds::SeedCounts::default(),
        phase_mem: crate::engine_phase_mem::PhaseLedger::new(),
        // Never under `--names-oracle`: it answers in full, so no certificate stands.
        names_oracle: None,
        reflect_patches,
        // No answer written: the roots renewed alone.
        stored: None,
        // No Bodies phase: no member set up.
        members_stood: (0, 0),
        member_rows: crate::engine_member_rows::RowCounts::default(),
    }, heap.alloc()))
}

/// The drive's state: what every stage of a request after its plan reads and writes, made once
/// and placed in the request's frame ([`checking`]), each stage a call taking it by `&mut`. So
/// [`checking`]'s own frame holds one pointer to it, and each stage's temporaries (its `?`
/// results, its struct literals, its format buffers) live in that stage's frame and die with
/// its call. The class this closes (rule 54, bt4 2026-11-20: `checking` 523 KB and its drive
/// closure 172 KB under the body checker's own 800 KB): one function whose every temporary of
/// every stage held a slot for the whole command. Only references and plain values: the frame
/// never runs a destructor, and this has none to run.
struct Drive<'d, 'f, 'r, 's, 'w> {
    cx: &'d Cx,
    root: &'d Dir<ReadWrite>,
    err: &'d Out,
    board: &'d crate::engine_status::Board<'d>,
    /// The phase running, read by [`check`] when the request fails.
    active: &'d mut Option<Phase>,
    phases: &'d mut Phases,
    frame: &'f Frame,
    /// The request's arena (engine_phase_mem.rs `RequestMem::shared`).
    alloc: SharedAlloc<'r>,
    heap: &'static blaze_own::Heap,
    /// By reference: one 32-byte tool a kind, too large to copy into each stage's frame.
    tools: &'d blaze_engine::Tools,
    workers: NonZeroU32,
    fresh: bool,
    heads_from: crate::engine_seeds::HeadsFrom,
    body_locals: blaze_ladder::front2::tables::seeds::BodyLocals,
    request_mem: &'d crate::engine_phase_mem::RequestMem,
    env: &'d FetchEnv<'d>,
    graph: Option<blaze_drive::Input>,
    scoped: Option<&'d ScopedUnits>,
    outlined: &'d [Outlined<'r>],
    planned: &'d [Planned],
    discovered: &'d crate::engine_units::Discovered<'f>,
    /// The Names and Scripts stages' handles (engine_names.rs), shared with the pipeline.
    handles: &'d Handles<'s, 'f>,
    names: &'d mut Option<NamesStage<'f>>,
    scripts: &'d mut ScriptsStage<'f>,
    bodies: &'d mut crate::engine_bodies::BodiesStage<'f>,
    heads: &'d mut crate::engine_heads::HeadsStage,
    lints: &'d mut crate::engine_lints::LintsStage,
    pool: &'d mut Workers<'w>,
    buffers: &'d mut SVec<'r, Buffer<'r>>,
    times: &'d mut crate::engine_times::Times<'r>,
    ledger: &'d mut crate::engine_store::Ledger,
    ran: &'d mut blaze_own::Vec<(Phase, u32, u32), blaze_own::Alloc<'static>>,
    phase_times: &'d mut std::vec::Vec<crate::engine_times::PhaseTime, std::alloc::Global>,
    seed_counts: &'d mut crate::engine_seeds::SeedCounts,
    phase_mem: &'d mut crate::engine_phase_mem::PhaseLedger,
    /// A test's planted heap leak (rule 23's control, engine_phase_mem.rs `with_planted_leak`):
    /// kept to the command's end, as a stage that broke the rule would keep it.
    #[cfg(test)]
    planted_kept: &'d mut blaze_own::Vec<blaze_own::Vec<u8, blaze_own::Alloc<'static>>, blaze_own::Alloc<'static>>,
    /// Records put by every phase.
    puts: u32,
    /// Scripts and Names run through the pipeline (engine_scripts.rs `Pipeline`).
    pipelined: bool,
    /// What [`serve_found`] reads and where it leaves what the names said of the found files.
    serve: &'d ServeFound<'d, 'r>,
    /// Whether [`serve_found`] ran: once a request, before the first phase after the names.
    found_served: bool,
    /// Command-scoped singleflight pack `FileItems` outline cache shared across `Heads` and
    /// `Bodies` within this command (dropped when `checking` ends; zero cross-command state,
    /// Rule 51).
    pack_outlines: &'d blaze_own::Arc<crate::front_load::SharedPackOutlines, SharedAlloc<'static>>,
    /// Command-scoped compressed + uncompressed expansion record cache shared across `Heads` and
    /// `Bodies` within this command (dropped when `checking` ends; zero cross-command state,
    /// Rule 51).
    expansion_cache: &'d blaze_own::Arc<crate::front_load::SharedExpansionCache, SharedAlloc<'static>>,
    /// Reboot-proof `resplit` sidecars (`"BFR1"`) produced for large outlined files (`>= 64 KiB`),
    /// sorted by file `Name` and persisted via `store.put_local` during `Stage::Outlines` put.
    resplit_sidecars: &'d [ResplitSidecarEntry<'r>],
}

/// What [`serve_found`] reads beside the drive's tables, made by [`checking`] before the drive,
/// and where it leaves its answer ([`Served`]) for the drive and the answer's tail. One reference
/// in [`Drive`], so the drive stays small.
struct ServeFound<'d, 'r> {
    /// The optional lint rules a file's plan names (engine_ready_edit.rs `file_tasks`).
    rules: Option<blaze_lint::RuleSet>,
    /// Policy governing `unsafe` blocks/items in dynamically found `BodyCheck` tasks (Rule 21).
    unsafe_policy: crate::names::UnsafePolicy,
    /// The files of skipped targets only, sorted (their bodies are not planned).
    skipped: &'d [Name],
    /// The files of non-member checkout path packages only, sorted (outlined for `CrateScope`,
    /// never planned for bodies or heads).
    external: &'d [Name],
    /// Each file's place from the walk ([`plan`]): a found file's names its last flags.
    places: &'d [(Name, blaze_engine::pages::FilePlace)],
    /// Target-package subset of `scoped` when demand-driven dependency body checking is active
    /// (`is_lazy_dep_bodies`), so dynamically discovered dependency files also skip eager `Stage::Bodies`.
    eager_bodies: Option<&'d ScopedUnits>,
    /// Set once, by [`serve_found`], only when what the names said moves the plan.
    served: core::cell::OnceCell<Served<'r>>,
}

/// Filters out `Kind::BodyCheck` tasks in `planned` whose file is reached ONLY by non-target
/// transitive workspace dependency crates (when `is_lazy_dep_bodies` is active for `CheckScope::Bin`),
/// returning the number of skipped `Stage::Bodies` tasks (Rule 23 causal counter).
///
/// Every target-package unit (`eager_bodies.allows(at)`) keeps 100% of its `Kind::BodyCheck` tasks
/// so all type/borrow errors in the user's own crate (even in unused functions) are still reported
/// immediately, while non-target workspace dependency crates retain their `Outlines`, `Scripts`,
/// `Names`, and `Heads` (`ImplBucket` + `Signature`) tasks and defer body checking to demand-driven
/// `SharedTyping` during `walk`.
fn prune_start_bodies(
    planned: &mut SVec<'_, Planned>,
    scope: CheckScope<'_>,
    list: Option<&blaze_world::crate_list::CrateList<'_>>,
    reach: Option<&crate::engine_body_plan::Reach>,
    scoped: Option<&ScopedUnits>,
    eager_bodies: Option<&ScopedUnits>,
    frame: &Frame,
    heap: &'static blaze_own::Heap,
) -> (u32, u32) {
    if let CheckScope::Export { package, root } = scope {
        let target = list.and_then(|list| ScopedUnits::of_target_package(
            CheckScope::Bin { package, root }, list, scoped, heap.alloc(),
        ));
        let deps = prune_lazy_dep_body_tasks(planned, list, reach, target.as_ref(), frame);
        let targets = prune_lazy_dep_body_tasks(planned, list, reach, eager_bodies, frame);
        (deps, targets)
    } else {
        (prune_lazy_dep_body_tasks(planned, list, reach, eager_bodies, frame), 0)
    }
}

fn prune_lazy_dep_body_tasks(
    planned: &mut SVec<'_, Planned>,
    list: Option<&blaze_world::crate_list::CrateList<'_>>,
    reach: Option<&crate::engine_body_plan::Reach>,
    eager_bodies: Option<&ScopedUnits>,
    frame: &Frame,
) -> u32 {
    if eager_bodies.is_some_and(|eager| eager.allowed.is_empty()) {
        let before = planned.len();
        planned.retain(|one| one.name.kind != Kind::BodyCheck);
        return u32::try_from(before - planned.len()).unwrap_or(u32::MAX);
    }
    let (Some(list), Some(reach), Some(eager_bodies)) = (list, reach, eager_bodies) else {
        return 0;
    };
    let rank_count = usize::try_from(reach.len()).unwrap_or(0);
    if rank_count == 0 {
        return 0;
    }
    let mut eager_rank = blaze_own::Vec::from_elem_in(false, rank_count, frame);
    let mut any_eager = false;
    for at in 0..list.len() {
        if eager_bodies.allows(at) {
            let scope_name = blaze_drive::key::crate_scope_name(&list.key(at));
            if let Some(rank) = reach.rank_of(scope_name)
                && let Ok(idx) = usize::try_from(rank)
                && let Some(slot) = eager_rank.get_mut(idx)
            {
                *slot = true;
                any_eager = true;
            }
        }
    }
    if !any_eager {
        return 0;
    }
    let before = planned.len();
    planned.retain(|one| {
        if one.name.kind != Kind::BodyCheck {
            return true;
        }
        let ranks = reach.ranks(one.file);
        ranks.is_empty()
            || ranks.iter().any(|&(_, rank)| {
                usize::try_from(rank)
                    .ok()
                    .and_then(|idx| eager_rank.get(idx).copied())
                    .unwrap_or(false)
            })
    });
    u32::try_from(before.saturating_sub(planned.len())).unwrap_or(u32::MAX)
}

/// What the names said of the found files (D161), applied ([`serve_found`]): the request's
/// outlines and plan from here on, and what the answer's tail keeps of them.
struct Served<'r> {
    /// Every outline of the request, sorted by name: the walk's, copied, and each found file's
    /// (a worker's, and the files its parts name), less each file dropped.
    outlined: SVec<'r, Outlined<'r>>,
    /// The request's plan, sorted by file then name: each affected file's group made again.
    planned: SVec<'r, Planned>,
    /// Each affected file's place now, sorted; `None` for a file dropped.
    places: SVec<'r, (Name, Option<blaze_engine::pages::FilePlace>)>,
    /// Each file outlined after the walk: its slot and probe, the leaf rows the next request's
    /// sweep proves it unchanged by (sweep.rs `opened`).
    probes: SVec<'r, (SVec<'r, u8>, sweep::Probed)>,
}

/// The drive stays a pointer's size in [`checking`]'s frame: its state is all references and
/// plain values (rule 54's guard; a by-value table added here is refused at compile time).
const _: () = assert!(core::mem::size_of::<Drive<'static, 'static, 'static, 'static, 'static>>() <= 640);

/// Single `O(V + E + S)` precomputed readiness snapshot for one `Stage::Heads` admission pass.
/// All slices live in a short-lived scratch `Frame` (zero stored-allocator ADTs).
struct HeadsReadiness<'f> {
    /// Indexed by crate `c in 0..crate_count`: true iff crate `c`'s transitive `Names` closure settled.
    crate_names_settled: &'f [bool],
    /// Indexed by file `fi in 0..file_members_index.len()`: true iff `Signature` tasks in file `fi`
    /// are held and their coupled member-crate component has completely settled `Names`.
    file_sig_ready: &'f [bool],
    /// Monotonic scan cursors for `O(1)` lookup when `Engine::select` iterates `BTreeSet<Name>`.
    impl_cursor: usize,
    sig_cursor: usize,
}

/// Single `O(V + E + S)` precomputed readiness snapshot for one `Stage::Bodies` admission pass.
/// All slices live in a short-lived scratch `Frame` (zero stored-allocator ADTs).
struct BodiesReadiness<'f> {
    /// Indexed by file `fi in 0..file_members_index.len()`: true iff `BodyCheck` tasks in file `fi`
    /// may enter this wave (file held, all reaching members' transitive
    /// `Names` + `ImplBucket` + held `Signature` heads settled).
    file_body_ready: &'f [bool],
    /// Monotonic scan cursor for `O(1)` lookup when `Engine::select` iterates `BTreeSet<Name>`.
    body_cursor: usize,
}

/// Looks up `name` in a sorted `(Name, u32)` table using a monotonic scan cursor.
/// `Engine::select` iterates pending tasks from a `BTreeSet<Name>` in strictly ascending `Name`
/// order, so the fast path hits in `O(1)` with sequential cache locality, while out-of-order
/// callers fall back to binary search cleanly.
#[inline]
fn lookup_sorted_cursor(table: &[(Name, u32)], cursor: &mut usize, name: Name) -> Option<u32> {
    let len = table.len();
    if len == 0 {
        return None;
    }
    let mut cur = *cursor;
    if cur < len {
        match table[cur].0.cmp(&name) {
            core::cmp::Ordering::Equal => {
                *cursor = cur + 1;
                return Some(table[cur].1);
            }
            core::cmp::Ordering::Less => {
                let probe_end = (cur + 8).min(len);
                cur += 1;
                while cur < probe_end {
                    match table[cur].0.cmp(&name) {
                        core::cmp::Ordering::Equal => {
                            *cursor = cur + 1;
                            return Some(table[cur].1);
                        }
                        core::cmp::Ordering::Greater => {
                            *cursor = cur;
                            return None;
                        }
                        core::cmp::Ordering::Less => cur += 1,
                    }
                }
                if cur < len {
                    match table[cur..].binary_search_by_key(&name, |&(n, _)| n) {
                        Ok(rel) => {
                            let at = cur + rel;
                            *cursor = at + 1;
                            return Some(table[at].1);
                        }
                        Err(rel) => {
                            *cursor = cur + rel;
                            return None;
                        }
                    }
                }
                *cursor = len;
                return None;
            }
            core::cmp::Ordering::Greater => {
                return match table[..cur].binary_search_by_key(&name, |&(n, _)| n) {
                    Ok(at) => {
                        *cursor = at + 1;
                        Some(table[at].1)
                    }
                    Err(_) => None,
                };
            }
        }
    }
    match table.binary_search_by_key(&name, |&(n, _)| n) {
        Ok(at) => {
            *cursor = at + 1;
            Some(table[at].1)
        }
        Err(_) => None,
    }
}

/// Incremental per-crate DAG readiness tracker for overlapping `Stage::Heads` (`ImplBucket` +
/// `Signature`) and `Stage::Bodies` (`BodyCheck`) with in-flight `Stage::Scripts`/`Stage::Names`
/// on the shared worker pool while preserving D161 (`serve_found` / `FoundTwoRoots` /
/// `FoundTwoOutlines`).
struct PipelinedDag {
    scope_names: blaze_own::Vec<Name, blaze_own::Alloc<'static>>,
    impl_names: blaze_own::Vec<Name, blaze_own::Alloc<'static>>,
    checkout_roots: blaze_own::Vec<Option<Name>, blaze_own::Alloc<'static>>,
    is_member: blaze_own::Vec<bool, blaze_own::Alloc<'static>>,
    is_scoped_member: blaze_own::Vec<bool, blaze_own::Alloc<'static>>,
    scope_by_name: blaze_own::Vec<(Name, u32), blaze_own::Alloc<'static>>,
    impl_by_name: blaze_own::Vec<(Name, u32), blaze_own::Alloc<'static>>,
    closure_valid: blaze_own::Vec<bool, blaze_own::Alloc<'static>>,
    closure_off: blaze_own::Vec<u32, blaze_own::Alloc<'static>>,
    closure_crates: blaze_own::Vec<u32, blaze_own::Alloc<'static>>,
    /// Sorted by `Signature` `Name`; second element is the resolved index into `file_members_index`
    /// (or `u32::MAX` if no scoped member reaches the signature's file).
    sig_to_file: blaze_own::Vec<(Name, u32), blaze_own::Alloc<'static>>,
    /// Sorted by `BodyCheck` `Name`; second element is the resolved index into `file_members_index`
    /// (or `u32::MAX` if no scoped member reaches the body's file).
    body_to_file: blaze_own::Vec<(Name, u32), blaze_own::Alloc<'static>>,
    file_members_index: blaze_own::Vec<(Name, u32, u32), blaze_own::Alloc<'static>>,
    file_members_flat: blaze_own::Vec<u32, blaze_own::Alloc<'static>>,
    member_held_scanned: blaze_own::Vec<bool, blaze_own::Alloc<'static>>,
    held_files: blaze_hash::HashSet<Name, blaze_own::Alloc<'static>>,
    probe_heads: bool,
    probe_bodies: bool,
}

impl PipelinedDag {
    fn build(
        list: &blaze_world::crate_list::CrateList<'static>,
        scoped: Option<&ScopedUnits>,
        outlined: &[Outlined<'_>],
        planned: &[Planned],
        found: &[(Name, FilePlace)],
        alloc: blaze_own::Alloc<'static>,
        frame: &Frame,
    ) -> Self {
        let crate_count = CrateGraph::len(list);
        let mut scope_names = blaze_own::Vec::with_capacity_in(crate_count, alloc);
        let mut impl_names = blaze_own::Vec::with_capacity_in(crate_count, alloc);
        let mut checkout_roots = blaze_own::Vec::with_capacity_in(crate_count, alloc);
        let mut is_member = blaze_own::Vec::with_capacity_in(crate_count, alloc);
        let mut is_scoped_member = blaze_own::Vec::with_capacity_in(crate_count, alloc);
        let mut scope_by_name = blaze_own::Vec::with_capacity_in(crate_count, alloc);
        let mut impl_by_name = blaze_own::Vec::with_capacity_in(crate_count, alloc);
        let mut closure_valid = blaze_own::Vec::with_capacity_in(crate_count, alloc);
        let mut closure_off = blaze_own::Vec::with_capacity_in(crate_count + 1, alloc);
        let mut closure_crates = blaze_own::Vec::new_in(alloc);
        let mut member_held_scanned = blaze_own::Vec::with_capacity_in(crate_count, alloc);

        let erased = blaze_own::Erased::new(frame);
        let fa = erased.handle();
        for c in 0..crate_count {
            let key = list.key(c);
            let scope = blaze_drive::key::crate_scope_name(&key);
            let impl_name = blaze_ladder::front2::buckets::impl_tables_name(key);
            let mem = list.member(c);
            let scoped_mem = mem && scoped.is_none_or(|s| s.allows(c));
            scope_names.push(scope);
            impl_names.push(impl_name);
            checkout_roots.push(list.root(c).strip_prefix("/0/").map(|path| Name::file(path.as_bytes())));
            is_member.push(mem);
            is_scoped_member.push(scoped_mem);
            if let Ok(idx) = u32::try_from(c) {
                scope_by_name.push((scope, idx));
                impl_by_name.push((impl_name, idx));
            }
            member_held_scanned.push(false);
            closure_off.push(u32::try_from(closure_crates.len()).unwrap_or(u32::MAX));
            match blaze_world::check_scope::check_scope_in(list, c, false, fa) {
                Ok(checked) => {
                    for dep in checked.crates() {
                        if let Ok(dep_u32) = u32::try_from(dep) {
                            closure_crates.push(dep_u32);
                        }
                    }
                    closure_valid.push(true);
                }
                Err(_) => {
                    closure_valid.push(false);
                }
            }
        }
        closure_off.push(u32::try_from(closure_crates.len()).unwrap_or(u32::MAX));
        scope_by_name.sort_unstable_by_key(|&(n, _)| n);
        impl_by_name.sort_unstable_by_key(|&(n, _)| n);

        let mut sig_to_file_raw: blaze_own::Vec<(Name, Name), &Frame> = blaze_own::Vec::new_in(frame);
        let mut body_to_file_raw: blaze_own::Vec<(Name, Name), &Frame> = blaze_own::Vec::new_in(frame);
        for one in planned.iter() {
            match one.name.kind {
                Kind::Signature => sig_to_file_raw.push((one.name, one.file)),
                Kind::BodyCheck => body_to_file_raw.push((one.name, one.file)),
                _ => {}
            }
        }
        sig_to_file_raw.sort_unstable_by_key(|&(n, _)| n);
        sig_to_file_raw.dedup_by_key(|(n, _)| *n);
        body_to_file_raw.sort_unstable_by_key(|&(n, _)| n);
        body_to_file_raw.dedup_by_key(|(n, _)| *n);

        // Map each physical checkout path to every non-data outline slot sharing that path
        // (matching `engine_heads.rs::OutlinedByPath::for_each_sibling`).
        let mut by_path: blaze_own::Vec<(&[u8], Name), &Frame> = blaze_own::Vec::with_capacity_in(outlined.len(), frame);
        for one in outlined.iter() {
            if !crate::data_include::is_data(one.edition) {
                by_path.push((one.path.as_slice(), one.name));
            }
        }
        by_path.sort_unstable();

        // Deduplicate static cfg-blind module tree walks by crate root (lib + test share one root).
        let mut root_walks: blaze_own::Vec<(Name, blaze_own::Vec<Name, blaze_own::Alloc<'static>>), blaze_own::Alloc<'static>> =
            blaze_own::Vec::new_in(alloc);
        let mut file_member_pairs: blaze_own::Vec<(Name, u32), &Frame> = blaze_own::Vec::new_in(frame);
        for m in 0..crate_count {
            if !is_scoped_member[m] {
                continue;
            }
            let Ok(m_u32) = u32::try_from(m) else { continue };
            let root = list.root(m);
            let root_name = Name::file(root.strip_prefix("/0/").unwrap_or(root).as_bytes());
            let walk_idx = match root_walks.iter().position(|(r, _)| *r == root_name) {
                Some(idx) => idx,
                None => {
                    let mut reached = crate::engine_body_plan::reached(outlined, root_name, alloc)
                        .unwrap_or_else(|_| blaze_own::Vec::new_in(alloc));
                    for &(file, place) in found {
                        if place.unit == root_name && !crate::data_include::is_data(place.edition)
                            && let Ok(parts) = crate::engine_body_plan::reached(outlined, file, alloc)
                        {
                            reached.extend(parts.iter().copied());
                        }
                    }
                    reached.sort_unstable();
                    reached.dedup();
                    let idx = root_walks.len();
                    root_walks.push((root_name, reached));
                    idx
                }
            };
            for &slot in root_walks[walk_idx].1.iter() {
                file_member_pairs.push((slot, m_u32));
                if let Ok(at) = outlined.binary_search_by_key(&slot, |o| o.name) {
                    let path = outlined[at].path.as_slice();
                    let from = by_path.partition_point(|&(p, _)| p < path);
                    for &(p, sib) in by_path[from..].iter() {
                        if p != path {
                            break;
                        }
                        if sib != slot {
                            file_member_pairs.push((sib, m_u32));
                        }
                    }
                }
            }
        }
        file_member_pairs.sort_unstable();
        file_member_pairs.dedup();

        let mut file_members_index = blaze_own::Vec::new_in(alloc);
        let mut file_members_flat = blaze_own::Vec::with_capacity_in(file_member_pairs.len(), alloc);
        let mut i = 0usize;
        while i < file_member_pairs.len() {
            let file = file_member_pairs[i].0;
            let start = u32::try_from(file_members_flat.len()).unwrap_or(u32::MAX);
            while i < file_member_pairs.len() && file_member_pairs[i].0 == file {
                file_members_flat.push(file_member_pairs[i].1);
                i += 1;
            }
            let len = u32::try_from(file_members_flat.len()).unwrap_or(u32::MAX).saturating_sub(start);
            file_members_index.push((file, start, len));
        }

        // Resolve each planned `Signature` and `BodyCheck` directly to its `file_members_index`
        // slot once so per-pass readiness precomputation and per-task lookups need zero file
        // binary searches.
        let mut sig_to_file = blaze_own::Vec::with_capacity_in(sig_to_file_raw.len(), alloc);
        for &(sig_name, sig_file) in sig_to_file_raw.iter() {
            let file_idx = file_members_index
                .binary_search_by_key(&sig_file, |&(f, _, _)| f)
                .ok()
                .and_then(|at| u32::try_from(at).ok())
                .unwrap_or(u32::MAX);
            sig_to_file.push((sig_name, file_idx));
        }
        let mut body_to_file = blaze_own::Vec::with_capacity_in(body_to_file_raw.len(), alloc);
        for &(body_name, body_file) in body_to_file_raw.iter() {
            let file_idx = file_members_index
                .binary_search_by_key(&body_file, |&(f, _, _)| f)
                .ok()
                .and_then(|at| u32::try_from(at).ok())
                .unwrap_or(u32::MAX);
            body_to_file.push((body_name, file_idx));
        }

        Self {
            scope_names,
            impl_names,
            checkout_roots,
            is_member,
            is_scoped_member,
            scope_by_name,
            impl_by_name,
            closure_valid,
            closure_off,
            closure_crates,
            sig_to_file,
            body_to_file,
            file_members_index,
            file_members_flat,
            member_held_scanned,
            held_files: blaze_hash::HashSet::new_in(alloc),
            probe_heads: true,
            probe_bodies: true,
        }
    }

    fn closure_slice(&self, c: usize) -> &[u32] {
        let from = self.closure_off.get(c).copied().unwrap_or(0) as usize;
        let to = self.closure_off.get(c + 1).copied().unwrap_or(0) as usize;
        self.closure_crates.get(from..to).unwrap_or(&[])
    }

    fn file_members_at(&self, fi: usize) -> &[u32] {
        let Some(&(_, off, len)) = self.file_members_index.get(fi) else {
            return &[];
        };
        let from = off as usize;
        let to = from.saturating_add(len as usize);
        self.file_members_flat.get(from..to).unwrap_or(&[])
    }

    fn note_stage_finished(&mut self, stage: Stage) {
        if matches!(stage, Stage::Names | Stage::Heads) {
            self.probe_heads = true;
            self.probe_bodies = true;
        }
    }

    /// D161 reconciles all claims for a found file together. Block its owners, the units
    /// sharing any file in its outline walk, and (through the readiness checks) their consumers.
    fn found_units<'f>(
        &self,
        old: &[(Name, FilePlace)],
        fresh: &[crate::engine_names::FoundBy],
        outlined: &[Outlined<'_>],
        frame: &'f Frame,
    ) -> &'f [bool] {
        let blocked = frame.alloc_slice_fill_with(self.scope_names.len(), |_| false);
        let mut roots = blaze_own::BTreeSet::new_in(frame);
        let mut files = blaze_own::BTreeSet::new_in(frame);
        let mut pending = Vec::new_in(frame);
        let mut new_outlines = blaze_own::BTreeMap::new_in(frame);
        for &(file, place) in old {
            roots.insert(place.unit);
            pending.push(file);
        }
        for one in fresh.iter().filter(|one| !one.read.is_empty() || !one.outlined.is_empty()) {
            if let Ok(at) = self.scope_by_name.binary_search_by_key(&one.unit, |&(name, _)| name) {
                let unit = self.scope_by_name[at].1 as usize;
                blocked[unit] = true;
                if let Some(root) = self.checkout_roots[unit] {
                    roots.insert(root);
                }
            }
            pending.extend(one.read.iter().copied());
            for outline in one.outlined.iter() {
                pending.push(outline.name);
                // Include every claimant's edges until reconciliation checks equality.
                new_outlines.entry(outline.name).or_insert_with(|| Vec::new_in(frame)).push(outline);
            }
        }
        while let Some(file) = pending.pop() {
            if !files.insert(file) {
                continue;
            }
            if let Ok(at) = self.file_members_index.binary_search_by_key(&file, |&(name, _, _)| name) {
                for &owner in self.file_members_at(at) {
                    blocked[owner as usize] = true;
                }
            }
            let old = outlined.binary_search_by_key(&file, |one| one.name).ok().map(|at| &outlined[at]);
            let news = new_outlines.get(&file).into_iter().flat_map(|rows| rows.iter().copied());
            for outline in old.into_iter().chain(news) {
                if let Ok(record) = &outline.made {
                    pending.extend(record.parts.iter().filter(|part| matches!(part.locate, Locate::File { .. })).map(|part| part.name));
                }
            }
        }
        for (c, root) in self.checkout_roots.iter().enumerate() {
            blocked[c] |= root.is_some_and(|root| roots.contains(&root));
        }
        blocked
    }

    fn ensure_member_held(
        &mut self,
        m: usize,
        stage: &NamesStage<'_>,
        snap_cache: &mut Option<crate::store::SharedSnapshot>,
        store: &crate::store::CommandStore<'_, '_, bstd::io::LentDriver>,
    ) {
        if !self.is_scoped_member.get(m).copied().unwrap_or(false)
            || self.member_held_scanned.get(m).copied().unwrap_or(true)
        {
            return;
        }
        self.member_held_scanned[m] = true;
        let scope_name = self.scope_names[m];
        if let Some(row) = stage.results.iter().rev().find(|one| one.name == scope_name) {
            if let Ok(record) = row.made.as_ref() {
                for &(read, out) in record.reads.iter() {
                    if read.kind == Kind::Surface && out != blaze_drive::key::ABSENT {
                        self.held_files.insert(Name::new(Kind::FileItems, read.subject));
                    }
                }
            }
            return;
        }
        // Standing member crate whose `CrateScope` did not enter this request: read its
        // committed `CrateScope` record header's read list once from the snapshot.
        let Some(input) = crate::engine_names::NamesInputs::ran(stage).input_of(scope_name) else {
            return;
        };
        if snap_cache.is_none() {
            match crate::store::Store::snapshot(store) {
                Ok(Some(snap)) => *snap_cache = Some(snap),
                Ok(None) => {}
                Err(error) => bstd::error::ignored(error, Ignore::PipelinedHeldScan),
            }
        }
        if let Some(snapshot) = snap_cache.as_ref() {
            match snapshot.get(input.at) {
                Ok(Some(bytes)) => match blaze_drive::record::open(bytes) {
                    Ok(blaze_drive::record::Stored::Whole(view)) => {
                        for (read, out) in view.reads() {
                            if read.kind == Kind::Surface && out != blaze_drive::key::ABSENT {
                                self.held_files.insert(Name::new(Kind::FileItems, read.subject));
                            }
                        }
                    }
                    Ok(blaze_drive::record::Stored::Shape(_)) => {}
                    Err(error) => bstd::error::ignored(error, Ignore::PipelinedHeldScan),
                },
                Ok(None) => {}
                Err(error) => bstd::error::ignored(error, Ignore::PipelinedHeldScan),
            }
        }
    }

    /// Scans newly settled scoped members ONCE using the precomputed `scope_unsettled` snapshot.
    fn scan_settled_members_from(
        &mut self,
        scope_unsettled: &[bool],
        stage: &NamesStage<'_>,
        snap_cache: &mut Option<crate::store::SharedSnapshot>,
        store: &crate::store::CommandStore<'_, '_, bstd::io::LentDriver>,
    ) {
        for m in 0..self.scope_names.len() {
            if self.is_scoped_member[m] && !self.member_held_scanned[m] && !scope_unsettled[m] {
                self.ensure_member_held(m, stage, snap_cache, store);
            }
        }
    }

    /// Single `O(V + E + S)` precomputation for one `Stage::Heads` admission pass.
    ///
    /// Computes `crate_names_settled` for every crate and `file_sig_ready` for every file via one
    /// reverse taint propagation over coupled member components (preserving the closure-complete
    /// `Signature` wave invariant without per-task BFS or repeated `Engine::unsettled` scans).
    fn prepare_heads_from_scopes<'f>(
        &self,
        scope_unsettled: &[bool],
        unsettled: &dyn Fn(Name) -> bool,
        frame: &'f Frame,
    ) -> HeadsReadiness<'f> {
        let crate_count = self.scope_names.len();
        let crate_names_settled = frame.alloc_slice_fill_with(crate_count, |c| {
            self.closure_valid.get(c).copied().unwrap_or(false)
                && self
                    .closure_slice(c)
                    .iter()
                    .all(|&u| scope_unsettled.get(u as usize).is_some_and(|&u_unsettled| !u_unsettled))
        });
        let file_count = self.file_members_index.len();
        let file_held = frame.alloc_slice_fill_with(file_count, |fi| {
            self.held_files.contains(&self.file_members_index[fi].0)
        });
        // Mark files that hold at least one unsettled `Signature` (short-circuiting per file so
        // `unsettled` is queried at most once per active file rather than per signature).
        let file_has_active_sig = frame.alloc_slice_fill_with(file_count, |_| false);
        for &(sig_name, file_idx) in self.sig_to_file.iter() {
            let fi = file_idx as usize;
            if fi < file_count && file_held[fi] && !file_has_active_sig[fi] && unsettled(sig_name) {
                file_has_active_sig[fi] = true;
            }
        }

        // Build reverse member-closure adjacency (`u -> m` where `u in closure(m)` and `is_member[u]`).
        let rev_counts = frame.alloc_slice_fill_with(crate_count, |_| 0u32);
        let mut total_rev = 0usize;
        for m in 0..crate_count {
            for &u in self.closure_slice(m).iter() {
                let u_idx = u as usize;
                if u_idx < crate_count && self.is_member[u_idx] {
                    rev_counts[u_idx] = rev_counts[u_idx].saturating_add(1);
                    total_rev += 1;
                }
            }
        }
        let rev_dep_off = frame.alloc_slice_fill_with(crate_count + 1, |_| 0u32);
        let mut rev_acc = 0u32;
        for u in 0..crate_count {
            rev_dep_off[u] = rev_acc;
            rev_acc = rev_acc.saturating_add(rev_counts[u]);
        }
        rev_dep_off[crate_count] = rev_acc;
        let rev_dep_cur = frame.alloc_slice_copy(&rev_dep_off[..crate_count]);
        let rev_dep_flat = frame.alloc_slice_fill_with(total_rev, |_| 0u32);
        for m in 0..crate_count {
            let m_u32 = u32::try_from(m).unwrap_or(u32::MAX);
            for &u in self.closure_slice(m).iter() {
                let u_idx = u as usize;
                if u_idx < crate_count && self.is_member[u_idx] {
                    let pos = rev_dep_cur[u_idx] as usize;
                    if pos < total_rev {
                        rev_dep_flat[pos] = m_u32;
                        rev_dep_cur[u_idx] = rev_dep_cur[u_idx].saturating_add(1);
                    }
                }
            }
        }

        // Build crate -> active-files adjacency for shared unsettled held files.
        let af_counts = frame.alloc_slice_fill_with(crate_count, |_| 0u32);
        let mut total_af = 0usize;
        for fi in 0..file_count {
            if !file_has_active_sig[fi] {
                continue;
            }
            for &m in self.file_members_at(fi).iter() {
                let m_idx = m as usize;
                if m_idx < crate_count {
                    af_counts[m_idx] = af_counts[m_idx].saturating_add(1);
                    total_af += 1;
                }
            }
        }
        let af_off = frame.alloc_slice_fill_with(crate_count + 1, |_| 0u32);
        let mut af_acc = 0u32;
        for c in 0..crate_count {
            af_off[c] = af_acc;
            af_acc = af_acc.saturating_add(af_counts[c]);
        }
        af_off[crate_count] = af_acc;
        let af_cur = frame.alloc_slice_copy(&af_off[..crate_count]);
        let af_flat = frame.alloc_slice_fill_with(total_af, |_| 0u32);
        for fi in 0..file_count {
            if !file_has_active_sig[fi] {
                continue;
            }
            let fi_u32 = u32::try_from(fi).unwrap_or(u32::MAX);
            for &m in self.file_members_at(fi).iter() {
                let m_idx = m as usize;
                if m_idx < crate_count {
                    let pos = af_cur[m_idx] as usize;
                    if pos < total_af {
                        af_flat[pos] = fi_u32;
                        af_cur[m_idx] = af_cur[m_idx].saturating_add(1);
                    }
                }
            }
        }

        // Single bounded reverse taint BFS (`wl_len <= crate_count`): any crate whose transitive
        // closure or coupled shared active-file component reaches an unsettled crate is blocked.
        let blocked = frame.alloc_slice_fill_with(crate_count, |c| !crate_names_settled[c]);
        let file_tainted = frame.alloc_slice_fill_with(file_count, |_| false);
        let worklist = frame.alloc_slice_fill_with(crate_count, |_| 0u32);
        let mut wl_len = 0usize;
        for c in 0..crate_count {
            if blocked[c] {
                worklist[wl_len] = u32::try_from(c).unwrap_or(u32::MAX);
                wl_len += 1;
            }
        }
        let mut wl_head = 0usize;
        while wl_head < wl_len {
            let x = worklist[wl_head] as usize;
            wl_head += 1;
            let r_from = rev_dep_off[x] as usize;
            let r_to = rev_dep_off[x + 1] as usize;
            for &m in rev_dep_flat[r_from..r_to].iter() {
                let m_idx = m as usize;
                if m_idx < crate_count && !blocked[m_idx] {
                    blocked[m_idx] = true;
                    worklist[wl_len] = m;
                    wl_len += 1;
                }
            }
            let a_from = af_off[x] as usize;
            let a_to = af_off[x + 1] as usize;
            for &fi in af_flat[a_from..a_to].iter() {
                let fi_idx = fi as usize;
                if fi_idx < file_count && !file_tainted[fi_idx] {
                    file_tainted[fi_idx] = true;
                    for &u in self.file_members_at(fi_idx).iter() {
                        let u_idx = u as usize;
                        if u_idx < crate_count && self.is_member[u_idx] && !blocked[u_idx] {
                            blocked[u_idx] = true;
                            worklist[wl_len] = u;
                            wl_len += 1;
                        }
                    }
                }
            }
        }

        let file_sig_ready = frame.alloc_slice_fill_with(file_count, |fi| {
            if !file_held[fi] {
                return false;
            }
            let reaching = self.file_members_at(fi);
            !reaching.is_empty() && reaching.iter().all(|&m| blocked.get(m as usize).is_some_and(|&b| !b))
        });
        HeadsReadiness { crate_names_settled, file_sig_ready, impl_cursor: 0, sig_cursor: 0 }
    }

    #[cfg(test)]
    fn prepare_heads_core<'f>(
        &self,
        unsettled: &dyn Fn(Name) -> bool,
        found: &[bool],
        frame: &'f Frame,
    ) -> HeadsReadiness<'f> {
        let scope_unsettled = self.unsettled_scopes(unsettled, found, frame);
        self.prepare_heads_from_scopes(scope_unsettled, unsettled, frame)
    }

    fn unsettled_scopes<'f>(
        &self,
        unsettled: &dyn Fn(Name) -> bool,
        found: &[bool],
        frame: &'f Frame,
    ) -> &'f [bool] {
        frame.alloc_slice_fill_with(self.scope_names.len(), |c| {
            found.get(c).copied().unwrap_or(false) || unsettled(self.scope_names[c])
        })
    }

    fn prepare_scopes<'f>(
        &mut self,
        unsettled: &dyn Fn(Name) -> bool,
        found: &[bool],
        stage: &NamesStage<'_>,
        snap_cache: &mut Option<crate::store::SharedSnapshot>,
        store: &crate::store::CommandStore<'_, '_, bstd::io::LentDriver>,
        frame: &'f Frame,
    ) -> &'f [bool] {
        let scope_unsettled = self.unsettled_scopes(unsettled, found, frame);
        self.scan_settled_members_from(scope_unsettled, stage, snap_cache, store);
        scope_unsettled
    }

    fn head_ready_from(&self, name: Name, snap: &mut HeadsReadiness<'_>) -> bool {
        match name.kind {
            Kind::ImplBucket => {
                let Some(c_u32) = lookup_sorted_cursor(&self.impl_by_name, &mut snap.impl_cursor, name) else {
                    return false;
                };
                let c = c_u32 as usize;
                snap.crate_names_settled.get(c).copied().unwrap_or(false)
            }
            Kind::Signature => {
                let Some(fi_u32) = lookup_sorted_cursor(&self.sig_to_file, &mut snap.sig_cursor, name) else {
                    return false;
                };
                snap.file_sig_ready.get(fi_u32 as usize).copied().unwrap_or(false)
            }
            _ => false,
        }
    }

    /// Single `O(V + E + S)` precomputation for one `Stage::Bodies` admission pass.
    fn prepare_bodies_from_scopes<'f>(
        &self,
        scope_unsettled: &[bool],
        unsettled: &dyn Fn(Name) -> bool,
        frame: &'f Frame,
    ) -> BodiesReadiness<'f> {
        let crate_count = self.scope_names.len();
        let crate_self_heads_settled = frame.alloc_slice_fill_with(crate_count, |c| {
            !scope_unsettled[c] && !unsettled(self.impl_names[c])
        });
        let file_count = self.file_members_index.len();
        let file_held = frame.alloc_slice_fill_with(file_count, |fi| {
            self.held_files.contains(&self.file_members_index[fi].0)
        });
        let file_has_active_sig = frame.alloc_slice_fill_with(file_count, |_| false);
        for &(sig_name, file_idx) in self.sig_to_file.iter() {
            let fi = file_idx as usize;
            if fi < file_count && file_held[fi] && !file_has_active_sig[fi] && unsettled(sig_name) {
                file_has_active_sig[fi] = true;
            }
        }
        for fi in 0..file_count {
            if !file_has_active_sig[fi] {
                continue;
            }
            for &m in self.file_members_at(fi).iter() {
                let m_idx = m as usize;
                if m_idx < crate_count && self.is_member[m_idx] {
                    crate_self_heads_settled[m_idx] = false;
                }
            }
        }
        let crate_heads_settled = frame.alloc_slice_fill_with(crate_count, |c| {
            self.closure_valid.get(c).copied().unwrap_or(false)
                && self
                    .closure_slice(c)
                    .iter()
                    .all(|&u| crate_self_heads_settled.get(u as usize).copied().unwrap_or(false))
        });
        let file_body_ready = frame.alloc_slice_fill_with(file_count, |fi| {
            if !file_held[fi] {
                return false;
            }
            let reaching = self.file_members_at(fi);
            !reaching.is_empty() && reaching.iter().all(|&m| crate_heads_settled.get(m as usize).copied().unwrap_or(false))
        });
        BodiesReadiness { file_body_ready, body_cursor: 0 }
    }

    #[cfg(test)]
    fn prepare_bodies_core<'f>(
        &self,
        unsettled: &dyn Fn(Name) -> bool,
        found: &[bool],
        frame: &'f Frame,
    ) -> BodiesReadiness<'f> {
        let scope_unsettled = self.unsettled_scopes(unsettled, found, frame);
        self.prepare_bodies_from_scopes(scope_unsettled, unsettled, frame)
    }

    fn body_ready_from(&self, name: Name, snap: &mut BodiesReadiness<'_>) -> bool {
        if snap.file_body_ready.is_empty() || name.kind != Kind::BodyCheck {
            return false;
        }
        let Some(fi_u32) = lookup_sorted_cursor(&self.body_to_file, &mut snap.body_cursor, name) else {
            return false;
        };
        snap.file_body_ready.get(fi_u32 as usize).copied().unwrap_or(false)
    }

    #[cfg(test)]
    fn for_test(
        crates: &[(Name, Name, bool, bool, &[u32])],
        sigs: &[(Name, Name)],
        bodies: &[(Name, Name)],
        file_members: &[(Name, &[u32])],
        alloc: blaze_own::Alloc<'static>,
    ) -> Self {
        let crate_count = crates.len();
        let mut scope_names = blaze_own::Vec::with_capacity_in(crate_count, alloc);
        let mut impl_names = blaze_own::Vec::with_capacity_in(crate_count, alloc);
        let mut checkout_roots = blaze_own::Vec::with_capacity_in(crate_count, alloc);
        let mut is_member = blaze_own::Vec::with_capacity_in(crate_count, alloc);
        let mut is_scoped_member = blaze_own::Vec::with_capacity_in(crate_count, alloc);
        let mut scope_by_name = blaze_own::Vec::with_capacity_in(crate_count, alloc);
        let mut impl_by_name = blaze_own::Vec::with_capacity_in(crate_count, alloc);
        let mut closure_valid = blaze_own::Vec::with_capacity_in(crate_count, alloc);
        let mut closure_off = blaze_own::Vec::with_capacity_in(crate_count + 1, alloc);
        let mut closure_crates = blaze_own::Vec::new_in(alloc);
        let mut member_held_scanned = blaze_own::Vec::with_capacity_in(crate_count, alloc);
        for (c, &(scope, impl_name, mem, checkout, closure)) in crates.iter().enumerate() {
            scope_names.push(scope);
            impl_names.push(impl_name);
            checkout_roots.push(checkout.then_some(scope));
            is_member.push(mem);
            is_scoped_member.push(mem);
            let c_u32 = u32::try_from(c).unwrap_or(u32::MAX);
            scope_by_name.push((scope, c_u32));
            impl_by_name.push((impl_name, c_u32));
            member_held_scanned.push(false);
            closure_off.push(u32::try_from(closure_crates.len()).unwrap_or(u32::MAX));
            for &dep in closure {
                closure_crates.push(dep);
            }
            closure_valid.push(true);
        }
        closure_off.push(u32::try_from(closure_crates.len()).unwrap_or(u32::MAX));
        scope_by_name.sort_unstable_by_key(|&(n, _)| n);
        impl_by_name.sort_unstable_by_key(|&(n, _)| n);

        let mut fm_sorted = blaze_own::Vec::new_in(alloc);
        fm_sorted.extend_from_slice(file_members);
        fm_sorted.sort_unstable_by_key(|&(f, _)| f);
        let mut file_members_index = blaze_own::Vec::new_in(alloc);
        let mut file_members_flat = blaze_own::Vec::new_in(alloc);
        for &(file, members) in fm_sorted.iter() {
            let start = u32::try_from(file_members_flat.len()).unwrap_or(u32::MAX);
            file_members_flat.extend_from_slice(members);
            file_members_index.push((file, start, u32::try_from(members.len()).unwrap_or(u32::MAX)));
        }

        let mut sig_to_file = blaze_own::Vec::with_capacity_in(sigs.len(), alloc);
        for &(sig_name, sig_file) in sigs.iter() {
            let file_idx = file_members_index
                .binary_search_by_key(&sig_file, |&(f, _, _)| f)
                .ok()
                .and_then(|at| u32::try_from(at).ok())
                .unwrap_or(u32::MAX);
            sig_to_file.push((sig_name, file_idx));
        }
        sig_to_file.sort_unstable_by_key(|&(n, _)| n);
        sig_to_file.dedup_by_key(|(n, _)| *n);
        let mut body_to_file = blaze_own::Vec::with_capacity_in(bodies.len(), alloc);
        for &(body_name, body_file) in bodies.iter() {
            let file_idx = file_members_index
                .binary_search_by_key(&body_file, |&(f, _, _)| f)
                .ok()
                .and_then(|at| u32::try_from(at).ok())
                .unwrap_or(u32::MAX);
            body_to_file.push((body_name, file_idx));
        }
        body_to_file.sort_unstable_by_key(|&(n, _)| n);
        body_to_file.dedup_by_key(|(n, _)| *n);

        Self {
            scope_names,
            impl_names,
            checkout_roots,
            is_member,
            is_scoped_member,
            scope_by_name,
            impl_by_name,
            closure_valid,
            closure_off,
            closure_crates,
            sig_to_file,
            body_to_file,
            file_members_index,
            file_members_flat,
            member_held_scanned,
            held_files: blaze_hash::HashSet::new_in(alloc),
            probe_heads: true,
            probe_bodies: true,
        }
    }

    #[cfg(test)]
    fn mark_held_for_test(&mut self, file: Name) {
        self.held_files.insert(file);
    }
}

/// Accumulates `SeedCounts` across multiple pipelined `Bodies` waves without overwriting earlier
/// waves' counters.
fn merge_seed_counts(dst: &mut crate::engine_seeds::SeedCounts, src: crate::engine_seeds::SeedCounts) {
    if dst.table == 0 && dst.taken == 0 && dst.read == 0 && dst.looked == 0 && dst.listed == 0 {
        *dst = src;
        return;
    }
    dst.table = dst.table.max(src.table);
    dst.taken = dst.taken.saturating_add(src.taken);
    dst.read = dst.read.saturating_add(src.read);
    dst.found = dst.found.saturating_add(src.found);
    dst.frozen = dst.frozen.saturating_add(src.frozen);
    dst.twice = dst.twice.saturating_add(src.twice);
    dst.listed = dst.listed.max(src.listed);
    dst.looked = dst.looked.saturating_add(src.looked);
    dst.put = dst.put.saturating_add(src.put);
    dst.unlisted = dst.unlisted.saturating_add(src.unlisted);
    dst.not_put.member = dst.not_put.member.saturating_add(src.not_put.member);
    dst.not_put.unlisted = dst.not_put.unlisted.saturating_add(src.not_put.unlisted);
    dst.not_put.no_names = dst.not_put.no_names.saturating_add(src.not_put.no_names);
    dst.fresh = src.fresh;
    dst.bodies = src.bodies;
}

/// 2. Drive: each phase run, merged, its records put, until no phase is left.
#[inline(never)]
#[expect(clippy::too_many_arguments, reason = "drive handles, each named")]
fn drive<'d, 'f, 'r, 's, 'w, 'm>(
    rq: &mut Drive<'d, 'f, 'r, 's, 'w>,
    engine: &mut Engine<'r, Everything>,
    store: &mut crate::store::CommandStore<'m, '_, bstd::io::LentDriver>,
    read: &mut crate::engine_records::EngineRecords<'m>,
    records: &mut RecordKeys<'_>,
    pipeline: &mut crate::engine_scripts::Pipeline<'s, 'r>,
    last_lines: Option<&crate::engine_lines::Last<'_, '_>>,
    stored: Option<&crate::engine_answer::Stored<'_>>,
    files: &[(Name, &[Planned])],
) -> Result<(), CliError>
where
    'r: 's,
    'f: 's,
    'm: 's,
{
    let mut heads_snaps = crate::front_load::HeadsSnaps::new();
    let mut heads_snap_stale = false;
    let mut heads_once: Option<crate::engine_heads_once::HeadsOnce> = None;
    let mut pipelined_dag: Option<PipelinedDag> = None;
    let mut upstream_sealed = false;
    loop {
        let mut heads_lazy: Option<crate::front_load::ScopeRecords<'_>> = None;
        let mut reset_heads = false;
        let mut more = true;
        while more {
            let mut ran_stage = None;
            let was_sealed = upstream_sealed;
            more = one_phase(
                rq,
                engine,
                store,
                read,
                records,
                pipeline,
                last_lines,
                stored,
                files,
                &heads_snaps,
                &mut heads_snap_stale,
                &mut heads_lazy,
                &mut heads_once,
                &mut pipelined_dag,
                &mut ran_stage,
                &mut upstream_sealed,
            )?;
            if !was_sealed && upstream_sealed {
                reset_heads = true;
                break;
            }
            if ran_stage == Some(Stage::Names) && heads_lazy.is_some() {
                // Keep `heads_lazy` alive across `Names` waves (preserving already-opened
                // `core`/`alloc`/`std`/dep `ScopeRecords` slots); `heads_phase` appends a fresh
                // snapshot to `heads_snaps` and advances `heads_lazy`'s active snapshot on the
                // next `Stage::Heads` wave without re-opening or re-validating prior crates.
                heads_snap_stale = true;
            }
        }
        drop(heads_lazy);
        if reset_heads {
            heads_snaps = crate::front_load::HeadsSnaps::new();
            heads_snap_stale = false;
        }
        if !more {
            break;
        }
    }
    Ok(())
}

/// Seal at the first scheduling point at which no upstream producer can add a head.
fn seal_upstream(
    rq: &mut Drive<'_, '_, '_, '_, '_>,
    engine: &Engine<'_, Everything>,
    pipeline: &mut crate::engine_scripts::Pipeline<'_, '_>,
    store: &mut dyn crate::store::Store<'_>,
    heads_once: &mut Option<crate::engine_heads_once::HeadsOnce>,
    heads_lazy: &mut Option<crate::front_load::ScopeRecords<'_>>,
    sealed: &mut bool,
) -> Result<(), CliError> {
    if *sealed
        || !rq.found_served
        || [Stage::Units, Stage::Outlines, Stage::Scripts, Stage::Names, Stage::Heads]
            .into_iter().any(|stage| engine.has_pending_stage(stage))
        || rq.names.as_ref().is_some_and(|stage| pipeline.first(stage).is_some())
    {
        return Ok(());
    }
    // The final upstream task can have published its answer just before its worker returned.
    // Join before releasing the world that the two queues lent their workers.
    pipeline.drain(rq.cx)?;
    share_names_trees(rq);
    #[cfg(test)]
    let before = crate::engine_memory::upstream_construction(rq.names.as_ref(), heads_once.as_ref(), rq.heads);
    if !crate::engine_memory::keep_upstream_construction() {
        *heads_lazy = None;
        if let Some(once) = heads_once.take() {
            rq.heads.finish_once(once.counts(), once.put_keys(), rq.heap.shared());
        }
        rq.heads.release_construction(store.snapshot()?, rq.heap.alloc());
        if let Some(names) = rq.names.as_mut() {
            names.release_construction();
        }
    }
    *sealed = true;
    #[cfg(test)]
    crate::engine_memory::UPSTREAM_RELEASE.set(Some(crate::engine_memory::UpstreamRelease {
        before,
        after: crate::engine_memory::upstream_construction(rq.names.as_ref(), heads_once.as_ref(), rq.heads),
        bodies_pending: engine.has_pending_stage(Stage::Bodies),
    }));
    Ok(())
}

/// The driver's scheduling point (engine_status.rs): a stop asked is the request's error.
fn stop_point(rq: &Drive<'_, '_, '_, '_, '_>) -> Result<(), CliError> {
    match rq.board.stopping() {
        Some(by) => Err(stopped(rq.cx, rq.root, rq.err, rq.board, by, &*rq.ledger, rq.names.as_ref(), &*rq.phases, &rq.env.clock, rq.frame)?),
        None => Ok(()),
    }
}

/// One phase: picked, run in its own arena, merged, its records put and committed, its arena
/// ended. `false` when no phase is left.
#[inline(never)]
#[expect(clippy::too_many_arguments, reason = "phase handles, each named")]
fn one_phase<'d, 'f, 'r, 's, 'w, 'm, 'l>(
    rq: &mut Drive<'d, 'f, 'r, 's, 'w>,
    engine: &mut Engine<'r, Everything>,
    store: &mut crate::store::CommandStore<'m, '_, bstd::io::LentDriver>,
    read: &mut crate::engine_records::EngineRecords<'m>,
    records: &mut RecordKeys<'_>,
    pipeline: &mut crate::engine_scripts::Pipeline<'s, 'r>,
    last_lines: Option<&crate::engine_lines::Last<'_, '_>>,
    stored: Option<&crate::engine_answer::Stored<'_>>,
    files: &[(Name, &[Planned])],
    heads_snaps: &'l crate::front_load::HeadsSnaps,
    heads_snap_stale: &mut bool,
    heads_lazy: &mut Option<crate::front_load::ScopeRecords<'l>>,
    heads_once: &mut Option<crate::engine_heads_once::HeadsOnce>,
    pipelined_dag: &mut Option<PipelinedDag>,
    ran_stage: &mut Option<Stage>,
    upstream_sealed: &mut bool,
) -> Result<bool, CliError>
where
    'd: 'l,
    'r: 's,
    'f: 's,
    'm: 's,
{
    #[cfg(test)]
    stack_probe::at("one_phase");
    let (cx, board, alloc, heap) = (rq.cx, rq.board, rq.alloc, rq.heap);
    let env = rq.env;
    let clock = &env.clock;
    // The coordinator's stretches (engine_times.rs `Coordinator`): from here to the phase's
    // dispatch it plans the next round.
    let planning = clock.now();
    let planning_op = board.enter_coordinator(CoordinatorOp::Planning, board.now(clock));
    stop_point(rq)?;
    let mut prior = engine.next_phase_in(Stage::Units, &mut |_, _| true)?;
    if prior.is_none() { prior = engine.next_phase_in(Stage::Outlines, &mut |_, _| true)?; }
    rq.pipelined |= rq.names.is_some() && (engine.has_pending_stage(Stage::Scripts) || engine.has_pending_stage(Stage::Names));
    let mut mixed = None;
    if prior.is_none() && rq.pipelined && !*upstream_sealed && let Some(stage) = rq.names.as_mut() {
        let _admit = board.enter_coordinator(CoordinatorOp::AdmitPipeline, board.now(clock));
        pipeline.admit(cx, &mut *engine, &mut *rq.scripts, &mut *stage, &mut *store, &mut *read, rq.handles, alloc, rq.frame)?;
        mixed = pipeline.first(stage);
        if mixed.is_none() {
            for stage in [Stage::Scripts, Stage::Names] {
                if engine.has_pending_stage(stage) {
                    let mut pending = 0;
                    let mut first = None;
                    // Visit the pending names in wave order without admitting any of them.
                    let _ = engine.next_phase_in(stage, &mut |name, _| {
                        pending += 1;
                        if first.is_none() {
                            first = Some(name);
                        }
                        false
                    })?;
                    return Err(EngineCheckError::Stalled { stage, pending, first }.into());
                }
            }
        }
    }
    // Reconcile claims in name order before releasing the affected units (D161).
    if prior.is_none()
        && mixed.is_none()
        && !rq.found_served
        && ![Stage::Units, Stage::Outlines, Stage::Scripts, Stage::Names].into_iter().any(|stage| engine.has_pending_stage(stage))
    {
        serve_found(rq, engine, store, read, records)?;
        *pipelined_dag = None;
        // Stage due Names/Outlines puts in parallel into command-private mapped segments
        // before Heads/Bodies begin (32 MiB watermark or checkpoint age); publish in `after_answer`.
        let _flush = board.enter_coordinator(CoordinatorOp::FlushStore, board.now(clock));
        store.flush_puts_par(cx)?;
    }
    if prior.is_none() && mixed.is_none() && !*upstream_sealed {
        seal_upstream(rq, engine, pipeline, store, heads_once, heads_lazy, upstream_sealed)?;
        if *upstream_sealed {
            // Return to the driver to drop the lazy scope's snapshot owners before dispatch.
            return Ok(true);
        }
    }
    // Keep using the unit frontier after Names drains. A body can be ready while
    // another unit still has a Head wave pending.
    #[cfg(test)]
    let allow_overlap = !crate::engine_scripts::runner_clock().is_some_and(|clock| clock.global_names_barrier());
    #[cfg(not(test))]
    let allow_overlap = true;
    if prior.is_none()
        && allow_overlap
        && !*upstream_sealed
        && (mixed.is_some() || rq.found_served)
        && (engine.has_pending_stage(Stage::Heads) || engine.has_pending_stage(Stage::Bodies))
        && let Some(stage) = rq.names.as_ref()
        && let Some(list) = stage.names.as_ref().map(|world| world.list())
        && pipelined_dag.as_ref().is_none_or(|dag| dag.probe_heads || dag.probe_bodies)
    {
        let scratch = Frame::new(bstd::mem::Tag::Query)
            .map_err(|_| CliError::Text { what: "the pipelined readiness frame could not be reserved (engine_check.rs)" })?;
        let dag = pipelined_dag.get_or_insert_with(|| {
            let mut found = Vec::new_in(&scratch);
            if let Some(served) = rq.serve.served.get() {
                found.extend(served.places.iter().filter_map(|&(file, place)| {
                    place.filter(|place| place.flags & PLACE_FOUND != 0).map(|place| (file, place))
                }));
            } else {
                found.extend_from_slice(rq.handles.found);
            }
            PipelinedDag::build(list, rq.scoped, rq.outlined, rq.planned, &found, heap.alloc(), &scratch)
        });
        let found = if rq.found_served { &[][..] } else { dag.found_units(rq.handles.found, stage.found(), rq.outlined, &scratch) };
        let mut snap_cache = None;
        let mut heads_ready = None;
        let mut bodies_ready = None;
        let mut try_bodies_again = false;
        prior = engine.next_consumer_phase(&mut |kind, name, unsettled| match kind {
            Stage::Heads if dag.probe_heads => {
                let ready = heads_ready.get_or_insert_with(|| {
                    let scopes = dag.prepare_scopes(unsettled, found, stage, &mut snap_cache, store, &scratch);
                    dag.prepare_heads_from_scopes(scopes, unsettled, &scratch)
                });
                let ready = dag.head_ready_from(name, ready);
                try_bodies_again |= ready;
                ready
            }
            Stage::Bodies if dag.probe_bodies => {
                let ready = bodies_ready.get_or_insert_with(|| {
                    let scopes = dag.prepare_scopes(unsettled, found, stage, &mut snap_cache, store, &scratch);
                    dag.prepare_bodies_from_scopes(scopes, unsettled, &scratch)
                });
                dag.body_ready_from(name, ready)
            }
            _ => false,
        })?;
        dag.probe_heads &= heads_ready.is_none();
        dag.probe_bodies &= bodies_ready.is_none();
        if prior.is_none() && try_bodies_again {
            // A Head candidate can settle by standing, without an entered batch to wake us.
            let mut ready = None;
            prior = engine.next_phase_in(Stage::Bodies, &mut |name, unsettled| {
                let ready = ready.get_or_insert_with(|| {
                    let scopes = dag.prepare_scopes(unsettled, found, stage, &mut snap_cache, store, &scratch);
                    dag.prepare_bodies_from_scopes(scopes, unsettled, &scratch)
                });
                dag.body_ready_from(name, ready)
            })?;
            dag.probe_bodies &= ready.is_none();
        }
        if prior.is_some() {
            mixed = None;
        } else if mixed.is_none() {
            seal_upstream(rq, engine, pipeline, store, heads_once, heads_lazy, upstream_sealed)?;
            if *upstream_sealed {
                return Ok(true);
            }
        }
    }
    let mut phase = match prior.or_else(|| mixed.map(|task| task.planned.phase)) {
        Some(phase) => phase,
        None => {
            let _next = board.enter_coordinator(CoordinatorOp::NextPhase, board.now(clock));
            match engine.next_phase()? { Some(phase) => phase, None => return Ok(false) }
        }
    };
    // The driver's scheduling point (engine_status.rs): a stop asked during the last merge or
    // put.
    stop_point(rq)?;
    *rq.active = Some(phase);
    // The phase's arena (engine_phase_mem.rs), made before its tasks run and ended once its
    // records are committed, below. A local of this call: a stop's return, an error's `?` or an
    // unwind drops it too, its pages back to the kernel.
    let request_mem = rq.request_mem;
    let mem = {
        let _arena = board.enter_coordinator(CoordinatorOp::PhaseArena, board.now(clock));
        request_mem.phase(phase.stage)?
    };
    let at_phase = mem.shared();
    #[cfg(test)]
    if let Some(leak) = crate::engine_phase_mem::planted_leak(phase.stage, heap) {
        rq.planted_kept.push(leak);
    }
    // The phase's tasks: read to its end, never after.
    let mut entered: SVec<'_, Task> = SVec::new_in(at_phase);
    if mixed.is_none() { entered.extend_from_slice(engine.tasks()); }
    let mark = board.phase_began(phase.stage, entered.len() as u64, board.now(clock));
    let began = clock.now();
    rq.times.coordinator(Coordinator::Planning, ns(planning.since_start()), ns(began.since_start()));
    drop(planning_op);
    // The Bodies phase's run facts, in this phase's arena: made by `run_phase`, copied into the
    // put below, dropped with the phase's other buffers.
    let dispatch = board.enter_coordinator(CoordinatorOp::Dispatch, board.now(clock));
    let phase_facts = run_stage(rq, engine, store, read, records, pipeline, last_lines, stored, files, &mut phase, mixed, &mut entered, at_phase, heads_snaps, heads_snap_stale, heads_lazy, heads_once)?;
    drop(dispatch);
    *ran_stage = Some(phase.stage);
    *rq.active = Some(phase);
    // Pipelined: the coordinator filed finished Scripts and Names tasks in order; else it ran
    // the phase whole (its pool joined).
    let what = if mixed.is_some() { Coordinator::Filing } else { Coordinator::Phase };
    rq.times.coordinator(what, ns(began.since_start()), ns(clock.now().since_start()));
    board.phase_ended(mark, if mixed.is_some() { 0 } else { entered.len() as u64 }, board.now(clock));
    // Stopped while the phase ran: its tasks not begun have no result, so no merge. The phase's
    // arena is dropped by the return (engine_phase_mem.rs `PhaseMem`'s drop).
    stop_point(rq)?;
    // A status asked during the phase, written here when no watcher took it first (a plant's
    // always: a planted run starts none).
    if let Some(by) = board.take_status() {
        let mut text = blaze_own::String::new_in(rq.frame);
        let _ = crate::engine_status::write_status(board, crate::engine_status::Heading::Asked { by }, board.now(clock), &mut text);
        crate::engine_status::put(cx, rq.root, rq.err, text.as_bytes())?;
    }
    let merging = clock.now();
    let merge_op = board.enter_coordinator(CoordinatorOp::Merge, board.now(clock));
    if mixed.is_some() { engine.merge_tasks(phase, &mut *rq.buffers)?; } else { engine.merge(&mut *rq.buffers)?; }
    drop(merge_op);
    let merge = clock.now().since(merging).map_or(0, ns);
    let merged_from = ns(merging.since_start());
    rq.times.coordinator(Coordinator::Merge, merged_from, merged_from.saturating_add(merge));
    let count = u32::try_from(entered.len()).unwrap_or(u32::MAX);
    // Every phase's names and tables tasks, for the read grains' facts (`grains_from`).
    rq.bodies.note_entered(entered.iter().map(|task| task.planned.name), heap.alloc());
    rq.ran.push((phase, 0, count));
    // The phase's records to the store, sorted by key, before the next phase reads them.
    let putting = clock.now();
    let put_op = board.enter_coordinator(CoordinatorOp::PutPhase, board.now(clock));
    put_phase(rq, engine, store, read, records, phase, &entered, phase_facts.as_ref(), &mem, heads_once)?;
    if let Some(dag) = pipelined_dag.as_mut() {
        dag.note_stage_finished(phase.stage);
    }
    seal_upstream(rq, engine, pipeline, store, heads_once, heads_lazy, upstream_sealed)?;
    if phase.stage == Stage::Lints && !engine.has_pending_stage(Stage::Lints) {
        rq.lints.release_priors();
    }
    let folding = clock.now();
    rq.times.coordinator(Coordinator::Put, ns(putting.since_start()), ns(folding.since_start()));
    rq.phase_times.push(rq.times.fold(phase, ns(began.since_start()), ns(merging.since_start()), merge, folding.since(putting).map_or(0, ns)));
    drop(put_op);
    // The phase's records are committed: its arena ends here. A value over `at_phase` still
    // alive at `end` is a borrow across its move, refused at compile time (engine_phase_mem.rs's
    // doc).
    let _arena = board.enter_coordinator(CoordinatorOp::PhaseArena, board.now(clock));
    drop(entered);
    drop(phase_facts);
    let row = mem.end();
    board.phase_mem(row.stage, rq.phase_mem.add(row));
    rq.times.coordinator(Coordinator::Arena, ns(folding.since_start()), ns(clock.now().since_start()));
    *rq.active = None;
    Ok(true)
}

/// THE FOUND FILES SERVED (D161, engine invariant 14): once a request on the phase path, when
/// every names task has answered and before any later phase opens. Each crate whose names ran
/// said which found files it read and outlined each file it read that no outline held
/// (engine_names.rs `FoundBy`); a crate that stood or failed said nothing, so its unit keeps its
/// flag. From that:
/// 1. each found file's flags (a unit's [`found_bit`] where its names read it) and its one root
///    ([`EngineCheckError::FoundTwoRoots`]), each new file's one outline
///    ([`EngineCheckError::FoundTwoOutlines`]); when none of it moved, nothing more is done (a
///    replay enters nothing);
/// 2. the new files' parts outlined here as the walk outlines a file's (`wants`, `outline_one`),
///    so a cfg-off child is outlined as under a literal `mod`, and every outline in one table;
/// 3. the reach made again with today's found edges (engine_body_plan.rs `found_edges`), and the
///    files' plans (engine_ready_edit.rs `file_tasks`);
/// 4. each affected file (the parts' closure of the found files then and now), in name order:
///    one no live file or root reaches is dropped (`Engine::drop_file`), a new one is filed with
///    its outline (`Engine::plan_file`), one whose plan moved is planned again with none;
/// 5. the filed outlines put as an Outlines phase's are, and the drive's tables re-pointed.
#[inline(never)]
fn serve_found<'d, 'f, 'r, 's, 'w, 'm>(
    rq: &mut Drive<'d, 'f, 'r, 's, 'w>,
    engine: &mut Engine<'r, Everything>,
    store: &mut crate::store::CommandStore<'m, '_, bstd::io::LentDriver>,
    read: &mut crate::engine_records::EngineRecords<'m>,
    records: &mut RecordKeys<'_>,
) -> Result<(), CliError> {
    let board = rq.board;
    let _serve = board.enter_coordinator(CoordinatorOp::ServeFound, board.now(&rq.env.clock));
    rq.found_served = true;
    let (cx, alloc, heap, serve) = (rq.cx, rq.alloc, rq.heap, rq.serve);
    let old: &[(Name, FilePlace)] = rq.handles.found;
    let Some(stage) = rq.names.as_ref() else { return Ok(()) };
    let by = stage.found();
    // No found file then and none now: the request of every project with no computed module.
    if old.is_empty() && by.iter().all(|one| one.outlined.is_empty()) {
        if let Some(stage) = rq.names.as_mut() {
            stage.clear_found();
        }
        return Ok(());
    }
    let Some(list) = stage.names.as_ref().map(|world| world.list()) else { return Ok(()) };
    let scratch = Frame::new(bstd::mem::Tag::Query)
        .map_err(|_| CliError::Text { what: "the serve_found scratch frame could not be reserved (engine_check.rs `serve_found`)" })?;
    let units = crate::engine_body_plan::found_units(list, rq.scoped, heap.alloc());
    // Every checkout crate in the list (workspace members and non-member checkout path packages):
    // both read files from tree 0 and may find macro-written modules or computed data includes.
    let mut checkout_units: Vec<(Name, bool, Name, bool), &Frame> = Vec::new_in(&scratch);
    for &(root, test, unit) in units.iter() {
        checkout_units.push((root, test, unit, false));
    }
    for at in 0..blaze_world::crate_list::CrateGraph::len(list) {
        if !list.member(at)
            && rq.scoped.is_none_or(|s| s.allows(at))
            && let Some(path) = list.root(at).strip_prefix("/0/")
        {
            let root = Name::file(path.as_bytes());
            let unit = blaze_drive::key::crate_scope_name(&list.key(at));
            checkout_units.push((root, list.test(at), unit, true));
        }
    }
    checkout_units.sort_unstable();
    let unit_of = |unit: Name| checkout_units.iter().find(|one| one.2 == unit).map(|one| (one.0, one.1, one.3));
    // 1. Each found file's root and flags now: a unit whose names answered gives its flag where
    // they read the file; one that stood or failed keeps its flag; one the list no longer has
    // gives none.
    let mut masks: blaze_own::BTreeMap<Name, (Name, u8), &Frame> = blaze_own::BTreeMap::new_in(&scratch);
    for one in by.iter() {
        let Some((root, test, _)) = unit_of(one.unit) else {
            // A crate no checkout unit is: a fetched or toolchain crate, whose names read its
            // pack and list no checkout read (job_texts.rs `read`), so it finds nothing. A
            // checkout read listed by one is the stop of a read no outline holds, named (rule 3).
            if let Some(file) = one.read.first() {
                return Err(EngineCheckError::Unseen { task: one.unit, read: *file }.into());
            }
            continue;
        };
        for file in one.read.iter() {
            found_mark(&mut masks, *file, root, found_bit(test))?;
        }
    }
    for (file, place) in old.iter() {
        for test in [false, true] {
            if place.flags & found_bit(test) == 0 {
                continue;
            }
            let from = checkout_units.partition_point(|one| (one.0, one.1) < (place.unit, test));
            let standing = checkout_units
                .iter()
                .skip(from)
                .take_while(|one| (one.0, one.1) == (place.unit, test))
                .any(|one| by.binary_search_by_key(&one.2, |b| b.unit).is_err());
            if standing {
                found_mark(&mut masks, *file, place.unit, found_bit(test))?;
            }
        }
    }
    // Each new file's one outline, with its probe, its finder's root and whether its finder is
    // external: two finders' (the non-test and test units of one root) must be equal.
    let mut fresh: Vec<(&Outlined<'static>, &(SVec<'static, u8>, sweep::Probed, bool), Name, bool), &Frame> = Vec::new_in(&scratch);
    for one in by.iter() {
        let Some((root, _, external)) = unit_of(one.unit) else { continue };
        fresh.extend(one.outlined.iter().zip(one.probes.iter()).map(|(outline, probe)| (outline, probe, root, external)));
    }
    fresh.sort_unstable_by_key(|(outline, _, root, external)| (outline.name, *root, *external));
    let mut news: Vec<(&Outlined<'static>, &(SVec<'static, u8>, sweep::Probed, bool), Name, bool), &Frame> = Vec::new_in(&scratch);
    for one in fresh.iter().copied() {
        if let Some(last) = news.last().copied()
            && last.0.name == one.0.name
        {
            if last.2 != one.2 {
                return Err(EngineCheckError::FoundTwoRoots { file: one.0.name, first: last.2, second: one.2 }.into());
            }
            if !same_outline(last.0, one.0) || last.1.2 != one.1.2 {
                return Err(EngineCheckError::FoundTwoOutlines { file: one.0.name }.into());
            }
            continue;
        }
        news.push(one);
    }
    let moved = !news.is_empty() || masks.len() != old.len() || old.iter().any(|(file, place)| masks.get(file) != Some(&(place.unit, place.flags & PLACE_FOUND)));
    if !moved {
        if let Some(stage) = rq.names.as_mut() {
            stage.clear_found();
        }
        return Ok(());
    }
    // 2. Every outline in one table: the walk's copied (COST: the outlines' bytes, once on a
    // request whose found files moved; the append-only table is the follow-up), each new
    // file's, and each file their parts name, outlined here.
    let mut merged: SVec<'r, Outlined<'r>> = SVec::with_capacity_in(rq.outlined.len().saturating_add(news.len()), alloc);
    for one in rq.outlined.iter() {
        merged.push(outline_copy(one, alloc)?);
    }
    let mut probes: SVec<'r, (SVec<'r, u8>, sweep::Probed)> = SVec::with_capacity_in(news.len(), alloc);
    // Each file outlined here, its place but for the found flags, sorted below.
    let mut new_places: Vec<(Name, FilePlace), &Frame> = Vec::new_in(&scratch);
    // Track Rust and `DATA_FILE` names separately so a macro-found Rust module (or one of its
    // children) upgrades an existing `DATA_FILE` outline instead of being dropped.
    let mut seen_rust: blaze_own::BTreeSet<Name, &Frame> = blaze_own::BTreeSet::new_in(&scratch);
    let mut seen_data: blaze_own::BTreeSet<Name, &Frame> = blaze_own::BTreeSet::new_in(&scratch);
    for one in merged.iter() {
        if crate::data_include::is_data(one.edition) {
            seen_data.insert(one.name);
        } else {
            seen_rust.insert(one.name);
        }
    }
    for (outline, ..) in news.iter() {
        if crate::data_include::is_data(outline.edition) {
            seen_data.insert(outline.name);
        } else {
            seen_rust.insert(outline.name);
        }
    }
    let mut upgraded: blaze_own::BTreeSet<Name, &Frame> = blaze_own::BTreeSet::new_in(&scratch);
    let mut wave: Vec<Want<'_>, &Frame> = Vec::new_in(&scratch);
    let mut pending_data: Vec<Want<'_>, &Frame> = Vec::new_in(&scratch);
    for (outline, probe, root, external) in news.iter().copied() {
        let copy = outline_copy(outline, alloc)?;
        if let Ok(record) = &copy.made {
            wants(&record.parts, &record.paths, &record.path_bytes, Some(root), external, None, &mut seen_rust, &mut seen_data, &mut wave, &mut pending_data, &scratch)?;
        }
        let flags = (if probe.2 { PLACE_MODULE } else { 0 }) | (if external { PLACE_EXTERNAL } else { 0 });
        new_places.push((copy.name, FilePlace { unit: root, edition: copy.edition, flags }));
        probes.push((SVec::from_slice_in(&probe.0, alloc), probe.1));
        if let Some(existing) = merged.iter_mut().find(|one| one.name == copy.name) {
            upgraded.insert(copy.name);
            *existing = copy;
        } else {
            merged.push(copy);
        }
    }
    let mut data_walked = false;
    if wave.is_empty() && !pending_data.is_empty() {
        data_walked = true;
        for want in core::mem::replace(&mut pending_data, Vec::new_in(&scratch)) {
            if !seen_rust.contains(&want.name) {
                wave.push(want);
            }
        }
    }
    while !wave.is_empty() {
        let mut next: Vec<Want<'_>, &Frame> = Vec::new_in(&scratch);
        for want in wave.iter() {
            let (one, probed) = outline_one(cx, rq.root, &rq.handles.stamps, want, None, rq.handles.plants.lints, alloc).map_err(|stopped| stopped.of(want))?;
            if let Ok(record) = &one.made {
                wants(&record.parts, &record.paths, &record.path_bytes, Some(want.root), want.external, None, &mut seen_rust, &mut seen_data, &mut next, &mut pending_data, &scratch)?;
            }
            let flags = (if want.module { PLACE_MODULE } else { 0 }) | (if want.external { PLACE_EXTERNAL } else { 0 });
            new_places.push((want.name, FilePlace { unit: want.root, edition: want.edition, flags }));
            probes.push((SVec::from_slice_in(want.slot, alloc), probed));
            if let Some(existing) = merged.iter_mut().find(|entry| entry.name == one.name) {
                upgraded.insert(one.name);
                *existing = one;
            } else {
                merged.push(one);
            }
        }
        wave = next;
        if wave.is_empty() && !data_walked {
            data_walked = true;
            for want in core::mem::replace(&mut pending_data, Vec::new_in(&scratch)) {
                if !seen_rust.contains(&want.name) {
                    wave.push(want);
                }
            }
        }
    }
    merged.sort_unstable_by_key(|one| one.name);
    new_places.sort_unstable_by_key(|(file, _)| *file);
    let place_of = |file: Name| -> Option<FilePlace> {
        match new_places.binary_search_by_key(&file, |(name, _)| *name) {
            Ok(at) => Some(new_places[at].1),
            Err(_) => serve.places.iter().find(|(name, _)| *name == file).map(|(_, place)| *place),
        }
    };
    // Each found file's place now, sorted: its place but for the flags, which are the names'.
    let mut found_now: Vec<(Name, FilePlace), &Frame> = Vec::new_in(&scratch);
    for (file, (root, flags)) in masks.iter() {
        let place = place_of(*file).ok_or(EngineCheckError::MissingEntry { task: *file, table: Table::FoundServed, key: *file })?;
        found_now.push((*file, FilePlace { unit: *root, edition: place.edition, flags: (place.flags & !PLACE_FOUND) | *flags }));
    }
    let edges = crate::engine_body_plan::found_edges(&units, &found_now, heap.alloc());
    // The affected files: the parts' closure of the found files then and now.
    let mut affected: blaze_own::BTreeSet<Name, &Frame> = blaze_own::BTreeSet::new_in(&scratch);
    let mut stack: Vec<Name, &Frame> = Vec::new_in(&scratch);
    stack.extend(old.iter().map(|(file, _)| *file));
    stack.extend(masks.keys().copied());
    stack.extend(new_places.iter().map(|(file, _)| *file));
    while let Some(file) = stack.pop() {
        if !affected.insert(file) {
            continue;
        }
        let Ok(at) = merged.binary_search_by_key(&file, |one| one.name) else { continue };
        if let Ok(record) = &merged[at].made {
            stack.extend(record.parts.iter().filter(|part| matches!(part.locate, Locate::File { .. })).map(|part| part.name));
        }
    }
    // Live: a found file now, a checkout root, a file a part of a file outside the affected
    // ones names, and a file a part of a live one names; an affected file with no outline is not.
    let mut live: blaze_own::BTreeSet<Name, &Frame> = blaze_own::BTreeSet::new_in(&scratch);
    live.extend(found_now.iter().map(|(file, _)| *file));
    live.extend(checkout_units.iter().map(|one| one.0).filter(|root| affected.contains(root)));
    let mut inner: Vec<(Name, Name), &Frame> = Vec::new_in(&scratch);
    for one in merged.iter() {
        let Ok(record) = &one.made else { continue };
        for part in record.parts.iter().filter(|part| matches!(part.locate, Locate::File { .. }) && affected.contains(&part.name)) {
            if affected.contains(&one.name) {
                inner.push((one.name, part.name));
            } else {
                live.insert(part.name);
            }
        }
    }
    loop {
        let before = live.len();
        for (parent, child) in inner.iter() {
            if live.contains(parent) {
                live.insert(*child);
            }
        }
        if live.len() == before {
            break;
        }
    }
    live.retain(|file| merged.binary_search_by_key(file, |one| one.name).is_ok());
    merged.retain(|one| !affected.contains(&one.name) || live.contains(&one.name));
    let mut external_now: Vec<Name, &Frame> = Vec::new_in(&scratch);
    external_now.extend(serve.external.iter().copied());
    external_now.extend(new_places.iter().filter(|(_, place)| place.flags & PLACE_EXTERNAL != 0).map(|(file, _)| *file));
    external_now.sort_unstable();
    external_now.dedup();
    // 3. The reach with today's found edges, and each affected file's plan from it.
    let reach = rq.bodies.plan_reach(cx, &mut *store, rq.graph, Some(list), rq.scoped, &merged, &edges, crate::engine_bodies::ReachFrom::Walk, heap.alloc())?;
    let mut skipped_now: Vec<Name, &Frame> = Vec::new_in(&scratch);
    skipped_now.extend(serve.skipped.iter().copied());
    if let Some(reach) = reach {
        for one in merged.iter() {
            if external_now.binary_search(&one.name).is_err()
                && reach.ranks(one.name).is_empty()
                && (rq.scoped.is_some() || reach.is_test_cut(one.name))
            {
                skipped_now.push(one.name);
            }
        }
        skipped_now.sort_unstable();
        skipped_now.dedup();
    }
    let mut plan_now: SVec<'r, Planned> = SVec::new_in(alloc);
    crate::engine_ready_edit::file_tasks(&merged, &skipped_now, &external_now, true, serve.rules.as_ref(), reach, alloc, &mut plan_now);
    let _ = prune_lazy_dep_body_tasks(&mut plan_now, Some(list), reach, serve.eager_bodies, &scratch);
    if serve.unsafe_policy.forbids_non_blessed() {
        for one in plan_now.iter_mut() {
            if one.name.kind == Kind::BodyCheck {
                one.source = crate::engine_bodies::source_with_unsafe_policy(one.source, serve.unsafe_policy);
            }
        }
    }
    if rq.scoped.is_some() && !skipped_now.is_empty() {
        plan_now.retain(|one| !(matches!(one.name.kind, Kind::Signature | Kind::Lint) && skipped_now.binary_search(&one.file).is_ok()));
    }
    // The request's plan: each affected file's tasks of the stages `file_tasks` plans are
    // today's; a dropped file has none.
    let mut planned: SVec<'r, Planned> = SVec::with_capacity_in(rq.planned.len().saturating_add(plan_now.len()), alloc);
    planned.extend(rq.planned.iter().filter(|one| !affected.contains(&one.file) || (live.contains(&one.file) && !matches!(one.phase.stage, Stage::Outlines | Stage::Heads | Stage::Bodies | Stage::Lints))).copied());
    planned.extend(plan_now.iter().filter(|one| affected.contains(&one.file) && live.contains(&one.file)).copied());
    planned.sort_unstable_by_key(|one| (one.file, one.name));
    drop(plan_now);
    let mut places: SVec<'r, (Name, Option<FilePlace>)> = SVec::with_capacity_in(affected.len(), alloc);
    for file in affected.iter().copied() {
        let mut place = match (live.contains(&file), found_now.binary_search_by_key(&file, |(name, _)| *name)) {
            (false, _) => None,
            (true, Ok(at)) => Some(found_now[at].1),
            (true, Err(_)) => Some(place_of(file).map(|place| FilePlace { unit: place.unit, edition: place.edition, flags: place.flags & !PLACE_FOUND }).ok_or(EngineCheckError::MissingEntry { task: file, table: Table::FoundServed, key: file })?),
        };
        if let Some(ref mut p) = place
            && skipped_now.binary_search(&file).is_ok()
        {
            p.flags |= PLACE_SKIPPED;
        }
        places.push((file, place));
    }
    drop(news);
    drop(fresh);
    let first = affected.first().copied().unwrap_or(Name::units());
    serve.served.set(Served { outlined: merged, planned, places, probes }).map_err(|_| EngineCheckError::Twice { task: first })?;
    let served = serve.served.get().ok_or(EngineCheckError::MissingEntry { task: first, table: Table::FoundServed, key: first })?;
    // 4. Each affected file in name order: dropped, filed, or planned again.
    let tasks = Tasks { outlined: &served.outlined };
    let mut filed: Vec<Task, &Frame> = Vec::new_in(&scratch);
    for file in affected.iter().copied() {
        let before = file_group(rq.planned, file);
        if !live.contains(&file) {
            if !before.is_empty() {
                engine.drop_file(file)?;
            }
            continue;
        }
        let now = file_group(&served.planned, file);
        let upgraded_file = upgraded.contains(&file);
        if rq.outlined.binary_search_by_key(&file, |one| one.name).is_err() || upgraded_file {
            if upgraded_file {
                engine.drop_file(file)?;
            }
            let own = now.iter().find(|one| one.name == file).copied().ok_or(EngineCheckError::MissingEntry { task: file, table: Table::FoundServed, key: file })?;
            let task = Task { planned: own, key: rq.tools.key(file, &own.source) };
            let merged_before = engine.merged().len();
            engine.plan_file(file, Some(tasks.outline(&task, alloc)), now)?;
            if engine.merged().len() > merged_before {
                filed.push(task);
            }
        } else if now != before {
            engine.plan_file(file, None, now)?;
        }
    }
    // 5. The drive reads the served tables from here; the filed outlines are put as an
    // Outlines phase's are, so a later phase and the next request read them by key.
    rq.outlined = &served.outlined[..];
    rq.planned = &served.planned[..];
    if !filed.is_empty() {
        rq.bodies.note_entered(filed.iter().map(|task| task.planned.name), heap.alloc());
        let request_mem = rq.request_mem;
        let mem = {
            let _arena = board.enter_coordinator(CoordinatorOp::PhaseArena, board.now(&rq.env.clock));
            request_mem.phase(Stage::Outlines)?
        };
        let mut no_heads_once = None;
        {
            let _put = board.enter_coordinator(CoordinatorOp::PutPhase, board.now(&rq.env.clock));
            put_phase(rq, &*engine, store, read, records, Phase::new(Stage::Outlines, 0), &filed, None, &mem, &mut no_heads_once)?;
        }
        let _arena = board.enter_coordinator(CoordinatorOp::PhaseArena, board.now(&rq.env.clock));
        drop(filed);
        let row = mem.end();
        rq.board.phase_mem(row.stage, rq.phase_mem.add(row));
    }
    if let Some(stage) = rq.names.as_mut() {
        stage.clear_found();
    }
    Ok(())
}

/// Marks `file` found by a unit of `root` ([`serve_found`]): one root a found file
/// ([`EngineCheckError::FoundTwoRoots`]).
fn found_mark(masks: &mut blaze_own::BTreeMap<Name, (Name, u8), &Frame>, file: Name, root: Name, bit: u8) -> Result<(), EngineCheckError> {
    let entry = masks.entry(file).or_insert((root, 0));
    if entry.0 != root {
        return Err(EngineCheckError::FoundTwoRoots { file, first: entry.0, second: root });
    }
    entry.1 |= bit;
    Ok(())
}

/// Whether two finders' outlines of one file are one outline: the same text, form and answer.
fn same_outline(a: &Outlined<'_>, b: &Outlined<'_>) -> bool {
    a.source == b.source
        && a.outline_source == b.outline_source
        && a.edition == b.edition
        && match (&a.made, &b.made) {
            (Ok(a), Ok(b)) => a.out == b.out,
            (Err(a), Err(b)) => a == b,
            _ => false,
        }
}

/// The tasks of `plan` (sorted by file) whose file is `file`.
fn file_group(plan: &[Planned], file: Name) -> &[Planned] {
    let from = plan.partition_point(|one| one.file < file);
    let len = plan[from..].partition_point(|one| one.file == file);
    &plan[from..from + len]
}

/// A copy of `one` in `alloc` ([`serve_found`]'s one table): its path and every list of its
/// record, its payload as built. An outline has no records beside its own; one that has is
/// refused by name (rule 3), never copied short.
fn outline_copy<'r>(one: &Outlined<'_>, alloc: SharedAlloc<'r>) -> Result<Outlined<'r>, CliError> {
    let made = match &one.made {
        Err(why) => Err(*why),
        Ok(record) => {
            if !record.extras.records.is_empty() || !record.sidecars.is_empty() {
                return Err(EngineCheckError::MissingEntry { task: one.name, table: Table::FoundServed, key: record.name }.into());
            }
            let mut copy = work::Record::new_in(record.name, alloc);
            copy.out = record.out;
            copy.parts.extend_from_slice(&record.parts);
            copy.findings.extend_from_slice(&record.findings);
            copy.messages.extend_from_slice(&record.messages);
            copy.payload.extend_from_slice(record.payload_bytes()?);
            copy.paths.extend_from_slice(&record.paths);
            copy.path_bytes.extend_from_slice(&record.path_bytes);
            copy.reads.extend_from_slice(&record.reads);
            copy.cells.extend_from_slice(&record.cells);
            copy.body_facts.extend_from_slice(&record.body_facts);
            copy.covered.extend_from_slice(&record.covered);
            Ok(copy)
        }
    };
    let mut path = SVec::new_in(alloc);
    path.extend_from_slice(&one.path);
    Ok(Outlined { name: one.name, path, source: one.source, outline_source: one.outline_source, edition: one.edition, made })
}

/// The phase's tasks run by their stage: filed from the pipeline, on the pool, or by the
/// stage's own driver. The Bodies phase hands back its run facts, in the phase's arena.
#[inline(never)]
#[expect(clippy::too_many_arguments, reason = "stage dispatch handles, each named")]
fn run_stage<'d, 'f, 'r, 's, 'w, 'm, 'p, 'l>(
    rq: &mut Drive<'d, 'f, 'r, 's, 'w>,
    engine: &mut Engine<'r, Everything>,
    store: &mut crate::store::CommandStore<'m, '_, bstd::io::LentDriver>,
    read: &mut crate::engine_records::EngineRecords<'m>,
    records: &RecordKeys<'_>,
    pipeline: &mut crate::engine_scripts::Pipeline<'s, 'r>,
    last_lines: Option<&crate::engine_lines::Last<'_, '_>>,
    stored: Option<&crate::engine_answer::Stored<'_>>,
    files: &[(Name, &[Planned])],
    phase: &mut Phase,
    mixed: Option<Task>,
    entered: &mut SVec<'_, Task>,
    at_phase: SharedAlloc<'p>,
    heads_snaps: &'l crate::front_load::HeadsSnaps,
    heads_snap_stale: &mut bool,
    heads_lazy: &mut Option<crate::front_load::ScopeRecords<'l>>,
    heads_once: &mut Option<crate::engine_heads_once::HeadsOnce>,
) -> Result<Option<crate::engine_bodies::MadeFacts<'p>>, CliError>
where
    'd: 'l,
    'r: 's,
    'f: 's,
    'm: 's,
{
    #[cfg(test)]
    stack_probe::at("run_stage");
    let (cx, alloc, frame) = (rq.cx, rq.alloc, rq.frame);
    let env = rq.env;
    let clock = &env.clock;
    if store.has_remote_cas()
        && !entered.is_empty()
        && matches!(phase.stage, Stage::Units | Stage::Outlines)
    {
        let mut prefetch_keys: blaze_own::Vec<blaze_drive::Key, &Frame> = blaze_own::Vec::with_capacity_in(entered.len(), frame);
        for task in entered.iter() {
            prefetch_keys.push(task.key);
        }
        let _ = crate::store::Store::prefetch(store, cx, prefetch_keys.as_slice())?;
    }
    match (mixed, phase.stage) {
        (Some(first), _) => {
            let stage = rq.names.as_mut().ok_or(EngineCheckError::MissingEntry { task: first.planned.name, table: Table::NamesWorld, key: first.planned.name })?;
            *phase = pipeline.collect(cx, &mut *rq.scripts, stage, &mut *store, rq.handles, entered, &mut rq.buffers[0], &mut *rq.times, alloc, frame)?;
        }
        (None, Stage::Outlines) => outlines_phase(rq, engine, &entered[..])?,
        (None, Stage::Units) => {
            let discovered = rq.discovered;
            for task in entered.iter() {
                let one = clock.now();
                // A task failed outside the checkout (a fetch, the graph that waited on it) is
                // owed to the next command (fetch.md, "The rule for a failure outside the
                // checkout"), so the certificate does not stand on it (`facts.owed`).
                rq.buffers[0].push(publish(discovered, task, alloc), discovered.stands(task.planned.name));
                rq.times.interval(task.planned.name, crate::engine_times::ns(one.since_start()), crate::engine_times::ns(clock.now().since_start()));
            }
        }
        // PHASE-MEM-DEBT(Names): the stage takes the request's handle (its `Done`s merge into
        // the answer) and no phase handle, and puts its results (`NamesStage::results`: read
        // lists, findings, expansions) on the request frame and the process heap
        // (`handles.env.heap`), kept to the command's end for the put and the print. To take
        // `at_phase: SharedAlloc<'p>` for all but its `Done`s, and read its findings back from
        // the lines record.
        (None, Stage::Names) => match rq.names.as_mut() {
            Some(stage) => stage.run_phase(cx, &mut *store, &mut *read, engine.view(), rq.handles, &entered[..], &mut rq.buffers[0], &mut *rq.times, alloc, frame)?,
            None => rq.buffers[0].done.extend(entered.iter().map(|task| crate::engine_tasks::failed(task, alloc))),
        },
        (None, Stage::Bodies) => return bodies_phase(rq, engine, store, read, records, last_lines, stored, files, &entered[..], heads_once.as_ref(), at_phase).map(Some),
        // PHASE-MEM-DEBT(Scripts): as Names': `ScriptsStage::results` on the request frame and
        // the process heap, kept to the command's end; to take `at_phase`.
        (None, Stage::Scripts) => rq.buffers[0].done.extend(entered.iter().map(|task| crate::engine_tasks::failed(task, alloc))),
        (None, Stage::Heads) => heads_phase(rq, engine, store, read, &entered[..], at_phase, heads_snaps, heads_snap_stale, heads_lazy, heads_once)?,
        // PHASE-MEM-DEBT(Lints): `LintsStage::made` on the process heap, kept to the command's
        // end for the put and the print; to take `at_phase`.
        (None, Stage::Lints) => {
            lint_priors(cx, &mut *store, records, rq.fresh, rq.workers, &entered[..], &mut *rq.lints, alloc)?;
            rq.lints.run_phase(cx, rq.root, rq.outlined, rq.workers, clock, &entered[..], &mut rq.buffers[0], &mut *rq.times, alloc)?
        }
    }
    Ok(None)
}

/// Each entered `Lint` task's last record (the stored answer's row's, by `records`, before this
/// request puts its own) handed to the stage as what its file's units may be kept by key from
/// (engine_lints.rs `Prior`, sparse rows: rule 77). A memo, never a read of the task: a fresh
/// request reads none, and a task with no last row lints every unit. A row naming a record the
/// store does not hold is a named stop (rule 3), never a task of no memo.
///
/// Decodes priors in parallel across `workers` using a committed `Store::snapshot` (each worker
/// reusing one 64 MiB frame reset per item) and merges results in deterministic task order (rule 25).
#[expect(clippy::too_many_arguments, reason = "the priors decode edge: each argument one handle of it")]
fn lint_priors<'a>(
    cx: &Cx,
    store: &mut crate::store::CommandStore<'_, '_, bstd::io::LentDriver>,
    records: &RecordKeys<'_>,
    fresh: bool,
    workers: NonZeroU32,
    tasks: &[Task],
    lints: &mut crate::engine_lints::LintsStage,
    alloc: SharedAlloc<'a>,
) -> Result<(), CliError> {
    if fresh || tasks.is_empty() {
        return Ok(());
    }
    let mut pairs: blaze_own::Vec<(Name, blaze_drive::Key), &Frame> = blaze_own::Vec::with_capacity_in(tasks.len(), cx.frame());
    for task in tasks.iter() {
        let name = task.planned.name;
        let Some(key) = records.get(name)? else { continue };
        pairs.push((name, key));
    }
    if pairs.is_empty() {
        return Ok(());
    }
    let snapshot = if pairs.len() > 1 && workers.get() > 1 { crate::store::Store::snapshot(&*store)? } else { None };
    let Some(snap) = snapshot else {
        let mut scratch = if pairs.len() > 1 {
            Some(Frame::with_reserve(64 << 20, bstd::mem::Tag::Other).map_err(|_| CliError::Text { what: "a lint prior's frame could not be reserved (engine_check.rs)" })?)
        } else {
            None
        };
        for &(name, key) in pairs.iter() {
            let decode_frame = scratch.as_ref().unwrap_or_else(|| cx.frame());
            let record = match crate::store::Store::get(&mut *store, cx, key)? {
                None => return Err(EngineCheckError::OutlineBack(crate::engine_store::OutlineBack::Missing { name, key }).into()),
                Some(held) => crate::engine_store::outline_from(name, key, held.bytes, decode_frame).map_err(EngineCheckError::OutlineBack)?,
            };
            lints.remember(name, &record);
            drop(record);
            if let Some(frame) = scratch.as_mut() {
                let _ = frame.reset();
            }
        }
        return Ok(());
    };

    enum PriorOut {
        Decoded(Name, Result<crate::engine_lints::Prior, &'static str>),
        NeedStore(Name, blaze_drive::Key),
        OutlineBack(crate::engine_store::OutlineBack),
        Snapshot(blaze_cas::plain::SnapshotError),
    }

    let pairs_slice = pairs.as_slice();
    let snap_ref = &*snap;
    let span = cx.span("engine: decode lint priors");
    let mut slots: blaze_own::Vec<Option<PriorOut>, &Frame> = blaze_own::Vec::with_capacity_in(pairs.len(), span.frame());
    for _ in 0..pairs.len() {
        slots.push(None);
    }
    let grain = crate::par_split::balanced_grain(pairs.len(), workers, 1);
    let mut frame_err = false;
    let pool_res = crate::par_split::for_each_mut_with::<_, _, bstd::task::TaskError, _, _>(
        &span,
        workers,
        slots.as_mut_slice(),
        grain,
        "engine lint prior worker",
        64 << 10,
        || Ok(Frame::with_reserve(64 << 20, bstd::mem::Tag::Other).ok()),
        |_cx: &Cx, base: usize, slice: &mut [Option<PriorOut>], scratch: &mut Option<Frame>| {
            let Some(scratch) = scratch.as_mut() else { return Ok(()) };
            for offset in 0..slice.len() {
                let slot = &mut slice[offset];
                let Some(&(name, key)) = pairs_slice.get(base + offset) else { break };
                let item = match snap_ref.get(key) {
                    Err(error) => PriorOut::Snapshot(error),
                    Ok(None) => PriorOut::NeedStore(name, key),
                    Ok(Some(bytes)) => match crate::engine_store::outline_from(name, key, bytes, &*scratch) {
                        Ok(record) => PriorOut::Decoded(name, crate::engine_lints::Prior::of(&record)),
                        Err(why) => PriorOut::OutlineBack(why),
                    },
                };
                if slot.is_none() {
                    *slot = Some(item);
                } else {
                    match item {
                        PriorOut::Decoded(..) | PriorOut::NeedStore(..) => {}
                        PriorOut::OutlineBack(why) => bstd::error::ignored(why, Ignore::AfterFailure),
                        PriorOut::Snapshot(error) => bstd::error::ignored(error, Ignore::AfterFailure),
                    }
                }
                let _ = scratch.reset();
            }
            Ok(())
        },
    );
    drop(snap);
    pool_res.map_err(CliError::Pool)?;
    for item in slots.into_iter() {
        let Some(item) = item else {
            frame_err = true;
            continue;
        };
        match item {
            PriorOut::Decoded(name, prior) => lints.remember_prior(name, prior),
            PriorOut::NeedStore(name, key) => {
                let record = match crate::store::Store::get(&mut *store, cx, key)? {
                    None => return Err(EngineCheckError::OutlineBack(crate::engine_store::OutlineBack::Missing { name, key }).into()),
                    Some(held) => crate::engine_store::outline_from(name, key, held.bytes, span.frame()).map_err(EngineCheckError::OutlineBack)?,
                };
                lints.remember(name, &record);
            }
            PriorOut::OutlineBack(why) => return Err(EngineCheckError::OutlineBack(why).into()),
            PriorOut::Snapshot(error) => return Err(crate::store::PlaceError::Snapshot(error).into()),
        }
    }
    if frame_err {
        return Err(CliError::Text { what: "a lint prior worker's frame could not be reserved (engine_check.rs)" });
    }
    let _ = alloc;
    Ok(())
}

/// An Outlines phase: its tasks on the pool's workers, each timed on its worker.
#[inline(never)]
fn outlines_phase<'r>(rq: &mut Drive<'_, '_, 'r, '_, '_>, engine: &Engine<'r, Everything>, entered: &[Task]) -> Result<(), CliError> {
    #[cfg(test)]
    stack_probe::at("outlines_phase");
    let (alloc, outlined) = (rq.alloc, rq.outlined);
    let env = rq.env;
    let clock = &env.clock;
    let runner = Tasks { outlined };
    let view = engine.view();
    let bounds = &rq.times.workers;
    rq.pool.run(entered, &mut *rq.buffers, &|cx: &Cx, task: &Task, buffer: &mut Buffer<'_>| {
        let _wall = bounds.start(clock);
        runner.work(cx, view, task, buffer, alloc)
    });
    for (task, ns) in entered.iter().zip(rq.pool.times()) {
        rq.times.push(task.planned.name, *ns);
    }
    // A pool's failure first: the merge's refusal after it is its consequence.
    rq.pool.failed().map_err(CliError::Pool)
}

/// Overlays moved/failed `ImplBucket` rows from this request onto [`crate::engine_shelf_pages::StoredShelf`]:
/// - Every crate whose `ImplBucket` task succeeded this request is already placed in
///   `rq.bodies.shelf` (`ImplShelf`), which `TableSet::paged` checks BEFORE calling
///   `ShelfSource::framed`.
/// - Any crate whose `ImplBucket` task entered this request (recorded in `superseded`) and did not
///   land in `rq.bodies.shelf` (e.g. failed or disappeared) must return `None` instead of falling
///   through to stale pre-edit bytes in `stored`.
/// - All standing crates (`core`, `alloc`, `std`, and unchanged workspace/dependency crates) fall
///   through lazily to `StoredShelf` in place from CAS mmap, eliminating the full-graph
///   `engine_heads::complete()` read-back on incremental edits.
struct StoredShelfOverlay<'p, 'a, 's> {
    stored: crate::engine_shelf_pages::StoredShelf<'p, 'a>,
    superseded: &'s [Name],
}

impl<'p, 'a: 'p, 's> StoredShelfOverlay<'p, 'a, 's> {
    fn new(stored: &'p crate::engine_answer::Stored<'a>, superseded: &'s [Name], heap: &'static blaze_own::Heap) -> StoredShelfOverlay<'p, 'a, 's> {
        StoredShelfOverlay {
            stored: crate::engine_shelf_pages::StoredShelf::new(stored, heap),
            superseded,
        }
    }

    fn fault(&self) -> Option<crate::engine_shelf_pages::ShelfFault> {
        self.stored.fault()
    }

    fn read(&self) -> u32 {
        self.stored.read()
    }
}

impl<'p, 'a: 'p, 's> blaze_ladder::front2::buckets::ShelfSource for StoredShelfOverlay<'p, 'a, 's> {
    fn framed(&self, krate: blaze_id::CrateItemKey) -> Option<&[u8]> {
        if !self.superseded.is_empty()
            && self.superseded.binary_search(&blaze_ladder::front2::buckets::impl_tables_name(krate)).is_ok()
        {
            return None;
        }
        self.stored.framed(krate)
    }
}

/// Builds a sorted slice of `Kind::ImplBucket` task names updated in `changes` during this
/// request's `Stage::Heads` so [`StoredShelfOverlay`] never serves stale pre-edit impl tables for
/// a crate whose `ImplBucket` task ran and failed.
fn build_shelf_superseded<'f>(
    changes: &SMap<'_, Name, Option<blaze_drive::Key>>,
    entered_impl_bucket: bool,
    frame: &'f Frame,
) -> blaze_own::Vec<Name, &'f Frame> {
    let mut superseded = blaze_own::Vec::new_in(frame);
    if !entered_impl_bucket {
        return superseded;
    }
    for &name in changes.keys() {
        if name.kind == Kind::ImplBucket {
            superseded.push(name);
        }
    }
    superseded
}

/// Builds a sorted in-memory overlay of the `Signature` rows updated in `changes` during this
/// request's `Stage::Heads` so `PagedHeads` stays active even when heads moved.
#[inline(never)]
fn build_heads_overlay(
    changes: &SMap<'_, Name, Option<blaze_drive::Key>>,
    view: &blaze_engine::View<'_, '_>,
    heap: &'static blaze_own::Heap,
) -> Result<blaze_own::Vec<(Name, crate::engine_seeds::HeadEntry), SharedAlloc<'static>>, CliError> {
    let mut overlay = blaze_own::Vec::new_in(heap.shared());
    for (&name, &maybe_key) in changes.iter() {
        if name.kind != Kind::Signature {
            continue;
        }
        let entry = match view.row(name) {
            None => crate::engine_seeds::HeadEntry::None,
            Some(row) if row.failed => crate::engine_seeds::HeadEntry::Failed,
            Some(row) if row.out == crate::engine_heads::no_units_out(name) => crate::engine_seeds::HeadEntry::None,
            Some(_) => match maybe_key {
                Some(key) => crate::engine_seeds::HeadEntry::Record { key, source: crate::engine_seeds::HeadSource::Overlay },
                None => return Err(CliError::Text { what: "a head task's row has no record key (pages.rs `records`; engine_seeds.rs `RequestTable::build`)" }),
            },
        };
        overlay.push((name, entry));
    }
    Ok(overlay)
}

/// Shares `NamesWorld`'s already-populated command-scoped [`crate::body_types::SyncLazyTrees`]
/// into `rq.bodies.kept` when `Names` built it lazily, so `Names`, `Heads`, and `Bodies` share
/// ONE pack and checkout file cache instead of decompressing `core`/`alloc`/`std` packs again.
fn share_names_trees(rq: &mut Drive<'_, '_, '_, '_, '_>) {
    let Some(graph) = rq.graph else { return };
    let Some(stage) = rq.names.as_ref() else { return };
    let Some(names) = stage.names.as_ref() else { return };
    let Some(packs) = names.made().and_then(crate::names::NamesWorld::lazy_trees) else { return };
    rq.bodies.kept.share_lazy_trees(graph.out, packs, names.list(), rq.heap);
}

/// A Bodies phase: the crates' tables and frozen heads made ready, then the bodies checked;
/// its run facts, in the phase's arena.
#[inline(never)]
#[expect(clippy::too_many_arguments, reason = "bodies phase handles, each named")]
fn bodies_phase<'r, 'm, 'p>(
    rq: &mut Drive<'_, '_, 'r, '_, '_>,
    engine: &Engine<'r, Everything>,
    store: &mut crate::store::CommandStore<'m, '_, bstd::io::LentDriver>,
    read: &mut crate::engine_records::EngineRecords<'m>,
    records: &RecordKeys<'_>,
    last_lines: Option<&crate::engine_lines::Last<'_, '_>>,
    stored: Option<&crate::engine_answer::Stored<'_>>,
    files: &[(Name, &[Planned])],
    entered: &[Task],
    heads_once: Option<&crate::engine_heads_once::HeadsOnce>,
    at_phase: SharedAlloc<'p>,
) -> Result<crate::engine_bodies::MadeFacts<'p>, CliError> {
    #[cfg(test)]
    stack_probe::at("bodies_phase");
    share_names_trees(rq);
    let (cx, frame, alloc, heap, tools, planned) = (rq.cx, rq.frame, rq.alloc, rq.heap, rq.tools, rq.planned);
    let body_tool = tools.of(Name { kind: blaze_drive::Kind::BodyCheck, subject: blaze_ids::ContentId([0; 32]) });
    let handles = crate::engine_bodies::Handles { root: rq.root, env: rq.env, graph: rq.graph, names: rq.names.as_ref().map(crate::engine_names::NamesInputs::ran), outlined: rq.outlined, workers: rq.workers, clock: rq.phases.clock(), board: rq.board, tool: body_tool, scoped: rq.scoped };
    // Read standing impl tables and frozen heads lazily from `stored` whenever `Units` did not
    // move: even when `ImplBucket` tasks ran this request, their freshly built tables already live
    // in `rq.bodies.shelf` (checked first by `TableSet::paged`) while `StoredShelfOverlay` blocks
    // any failed/superseded `ImplBucket` name from falling through to stale `stored` rows and
    // lazily pages all standing crates (`core`, `alloc`, `std`, and unchanged workspace/dep crates)
    // in place from CAS mmap — eliminating `engine_heads::complete()` on incremental edits; for
    // `Signature` heads, keep `PagedHeads` active via `build_heads_overlay`.
    let units_moved = rq.ran.iter().any(|(phase, _, count)| phase.stage == Stage::Units && *count > 0);
    let can_page_stored = !rq.fresh && !units_moved && rq.serve.served.get().is_none();
    let lazy_shelf_stored = stored.filter(|_| can_page_stored);
    let lazy_heads_stored = stored.filter(|_| can_page_stored);
    let superseded_shelf = build_shelf_superseded(&records.changes, can_page_stored && rq.bodies.entered_impl_bucket(), frame);
    let stored_shelf = lazy_shelf_stored.map(|stored| StoredShelfOverlay::new(stored, &superseded_shelf[..], heap));
    // The tables of crates whose Heads task stands, from the store: one shelf of all when not paged.
    if stored_shelf.is_none()
        && let Some(stage) = rq.names.as_ref()
    {
        let shelf = &mut rq.bodies.shelf;
        rq.heads.read_back += records.lookup(|record| crate::engine_heads::complete(cx, &mut *store, stage, rq.scoped, shelf, record, engine.view(), frame))?;
    }
    // The heads not frozen, a body that reads one quotes (engine_head_notes.rs).
    // PHASE-MEM-DEBT(Bodies): `Failed::of` takes `Alloc<'static>` and keeps its rows on the
    // process heap (engine_head_notes.rs), to the command's end for the print; to become the
    // lines record's head notes, read back.
    rq.bodies.heads_failed = crate::engine_head_notes::Failed::of(&*rq.heads, last_lines, heap.alloc())?;
    // The request's frozen heads, read only while the phase runs (engine_seeds.rs): the head
    // tasks' cells and the dependency heads this machine froze before.
    let seed_root = crate::engine_seeds::root_name(tools, frame);
    let seed_tool = crate::engine_seeds::tool_of(tools);
    let mut request_heads = match (rq.heads_from, rq.names.as_ref(), rq.graph) {
        (crate::engine_seeds::HeadsFrom::Frozen, Some(stage), Some(graph)) => match rq.bodies.kept.list(cx, &mut *store, &graph, frame)? {
            Some(list) => match lazy_heads_stored {
                Some(stored) => {
                    let crates = crate::engine_seeds::crates_unasked(&list);
                    let overlay = build_heads_overlay(&records.changes, &engine.view(), heap)?;
                    let paged = crate::engine_seeds::PagedHeads::with_overlay(stored, files, overlay, crate::engine_seeds::PagedPlant::None, heap);
                    let inputs = crate::engine_names::NamesInputs::ran(stage);
                    Some(crate::engine_seeds::RequestTable::paged(cx, &mut *store, paged, (crates, inputs.keys()), &seed_root, seed_tool, heap)?)
                }
                None => {
                    let crates = crate::engine_seeds::crates_of(&list, crate::engine_names::NamesInputs::ran(stage));
                    // PHASE-MEM-DEBT(Bodies): the table lives to this phase's end alone and is
                    // built on the process heap (engine_seeds.rs `RequestTable::build`, `heap:
                    // &'static Heap`): to take `&mem`'s `SharedAlloc<'p>`, when its growth is freed
                    // at the phase's end.
                    Some(records.check_refusal(crate::engine_seeds::RequestTable::build(cx, &mut *store, planned, engine.view(), records, crates, &seed_root, seed_tool, heap))?)
                }
            },
            // No crate list: no body is checked, each says why (engine_bodies.rs `groups`).
            None => None,
        },
        _ => None,
    };
    // The rule, or a test's plant (rule 23): where a body's own items are made.
    if let Some(table) = request_heads.as_mut() {
        table.body_locals = rq.body_locals;
    }
    // The dependency heads the Heads stage put by key are listed by the root too (including
    // active `heads_once` puts when a pipelined `Bodies` wave overlaps with in-flight `Heads`).
    if let Some(table) = request_heads.as_mut() {
        if !rq.heads.once_put_keys().is_empty() {
            table.list_too(rq.heads.once_put_keys());
        }
        if let Some(once) = heads_once
            && !once.put_keys().is_empty()
        {
            table.list_too(once.put_keys());
        }
    }
    // Stand unchanged members from the last request's members record (StandingMembers) on the
    // phase path too: every outline entered earlier (plus any found file affected by serve_found)
    // is passed as moved, and `stands()` verifies each member's names input/out and graph_out.
    if !rq.fresh && rq.bodies.has_members_record() {
        let mut moved = blaze_own::Vec::new_in(frame);
        moved.extend_from_slice(rq.bodies.outlines_entered());
        if let Some(served) = rq.serve.served.get() {
            moved.extend(served.places.iter().map(|(file, _)| *file));
        }
        rq.bodies.stand_members(&moved, crate::engine_ready_edit::CommitPlant::None, heap.alloc());
    }
    // PHASE-MEM-DEBT(Bodies): the stage's packs, groups and notes on the process heap
    // (`handles.env.heap`, engine_bodies.rs `run_phase`), its notes kept to the command's end
    // for the print. To take `at_phase` for what lives to the phase's end. (A run's frames are
    // no longer debt: a stretch's frame ends with its stretch, and a body's scratch is reset as
    // it ends and trimmed past `SCRATCH_KEEP`, engine_bodies.rs `run_bodies`, `run_stretch`.) The stored head listings are read by key
    // from the committed snapshot (engine_listing_record.rs): a one-body edit makes none.
    // Only treat this wave as partial when more `Stage::Bodies` tasks remain pending; when this
    // wave drains the last pending bodies (all checkout `Names` are already settled), publish the
    // full workspace `BLZMEMB` / `ReadGrains` / `uncovered_note` so nothing is omitted if no
    // subsequent `Bodies` wave runs.
    let pipelined_partial = engine.has_pending_stage(Stage::Bodies);
    let listing_snapshot = crate::store::Store::snapshot(&*store)?;
    let listings = rq.heads.listings(heap, listing_snapshot.as_ref(), handles.tool);
    let paged_source = stored_shelf.as_ref().map(|shelf| shelf as &dyn blaze_ladder::front2::buckets::ShelfSource);
    rq.bodies.set_pipelined_partial(pipelined_partial);
    let facts = rq.bodies.run_phase(cx, &mut *store, &mut *read, &handles, entered, engine.view(), &mut rq.buffers[0], &mut *rq.times, alloc, frame, request_heads.as_ref(), listings, paged_source, at_phase);
    rq.bodies.set_pipelined_partial(false);
    let facts = facts?;
    if let Some(stored) = lazy_shelf_stored.or(lazy_heads_stored) {
        if let Some(error) = StoredPages::refusal(stored) {
            return Err(crate::engine_answer::page_error(error));
        }
        if let Some(what) = request_heads.as_ref().and_then(|table| table.fault()) {
            return Err(CliError::Text { what });
        }
        if let Some(fault) = stored_shelf.as_ref().and_then(|shelf| shelf.fault()) {
            return Err(EngineCheckError::StoredShelf(fault).into());
        }
        if let Some(shelf) = stored_shelf.as_ref() {
            rq.heads.read_back += shelf.read();
        }
    }
    // The dependency heads frozen now, put sorted by key and listed by the root.
    if let Some(table) = &request_heads {
        let wave_counts = table.merge(cx, &mut *store, &seed_root, &mut *rq.ledger, rq.bodies.seeds)?;
        merge_seed_counts(rq.seed_counts, wave_counts);
    } else {
        rq.seed_counts.bodies = rq.bodies.seeds;
    }
    Ok(facts)
}

/// What [`checking`] drives, decided by engine_ready_edit.rs `choose_driver` and `decide_ready`: the phase path's engine
/// over every task, or the ready path's start, its engine made once the wake has scoped it to
/// the entering names ([`ready_drive`]).
#[expect(clippy::large_enum_variant, reason = "one value a request, moved once into its drive")]
enum Driving<'r> {
    Phases(BoxedEngine<'r>, crate::engine_ready_edit::PhasesWhy),
    Ready(Answer<'r>),
}

impl<'r> Driving<'r> {
    /// Its two cases, taken by value in a call of its own. A `match` on the value in
    /// [`checking`] copies the `Copy` reason and leaves the rest of `driving` in place, partly
    /// moved: its drop at the end of `checking` then counts as a use of everything the boxed
    /// engine borrows (the stored answer, and through it the store's `Lent`), which the commit
    /// must take before that.
    fn parts(self) -> Result<(BoxedEngine<'r>, crate::engine_ready_edit::PhasesWhy), Answer<'r>> {
        match self {
            Driving::Phases(engine, why) => Ok((engine, why)),
            Driving::Ready(start) => Err(start),
        }
    }
}

/// The phase path's engine, boxed on the process heap and made in a call of its own: 3.2 KiB
/// by value (wave-1119 t59 type sizes), it and its moves (the `?` of its making, `driving`,
/// `drove`, the drive's `map`) sat in [`checking`]'s frame under every stage (rule 54).
type BoxedEngine<'r> = blaze_own::Box<Engine<'r, Everything>, blaze_own::Alloc<'static>>;

/// What the drive left for [`checking`]'s tail: the phase path's engine, to be finished, or
/// the ready drive's finished answer.
#[expect(clippy::large_enum_variant, reason = "one value a request, moved once into the tail")]
enum Drove<'r> {
    Phases(BoxedEngine<'r>, crate::engine_ready_edit::PhasesWhy),
    Ready(ReadyDrove<'r>),
}

/// The profile's `driver:` lines: why the phases ran, or what the ready drive woke and ran.
enum DriverLine {
    Phases(crate::engine_ready_edit::PhasesWhy),
    Ready(ReadyFacts),
}

impl fmt::Display for DriverLine {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            DriverLine::Phases(why) => write!(f, "driver: phases ({})", why.words()),
            DriverLine::Ready(facts) => write!(f, "{facts}"),
        }
    }
}

/// What the ready drive hands [`checking`]'s tail: the engine's finished answer and the
/// profile's facts of the drive.
struct ReadyDrove<'r> {
    finished: blaze_engine::Finished<'r>,
    facts: ReadyFacts,
}

/// The ready drive's profile lines (`driver: ready`): the forward wake's counts, the names
/// entering, and the tasks the engine entered by kind, in engine_ready_edit.rs `READY_KINDS`'s
/// order (`FileItems`, `Given`, `Signature`, `ImplBucket`, `Lint`, `BodyCheck`).
#[derive(Clone, Copy, Default, Debug)]
struct ReadyFacts {
    woke: crate::engine_ready_edit::Woke,
    entering: u32,
    entered: [u32; 6],
}

impl fmt::Display for ReadyFacts {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let [files, given, signatures, impl_buckets, lints, bodies] = self.entered;
        writeln!(f, "driver: ready ({} tasks entering)", self.entering)?;
        writeln!(f, "{}", self.woke)?;
        write!(f, "ready tasks entered by kind: {files} FileItems")?;
        if given > 0 {
            write!(f, ", {given} Given")?;
        }
        if signatures > 0 {
            write!(f, ", {signatures} Signature")?;
        }
        if impl_buckets > 0 {
            write!(f, ", {impl_buckets} ImplBucket")?;
        }
        write!(f, ", {lints} Lint, {bodies} BodyCheck")
    }
}

/// The span of the phase path's file walk ([`plan`]): a ready request never opens it.
pub(crate) const FILE_WALK_SPAN: &str = "engine: the files found and outlined (the file walk)";
/// The span of the phase path's scripts, names and heads plans: a ready request never opens it.
pub(crate) const STAGES_PLAN_SPAN: &str = "engine: the scripts, the crates' names and heads planned";
/// The span of the ready request's setup ([`ready_setup`]), in place of the layout, the units
/// stage, the file walk and the stages' plans.
pub(crate) const READY_SETUP_SPAN: &str = "engine: the ready setup (no layout, no units stage, no file walk)";

/// What the ready setup hands the drive in place of the layout, the units stage and the file
/// plan ([`ready_setup`]).
struct ReadySetup<'f, 'h> {
    /// The leaf table: the sweep's rows as they are today (an edited file's row is its probe,
    /// which its outline took as known). The phase path makes the same reads again: the layout's
    /// rows, the home listings and every file's probe.
    rows: Rows<'f>,
    /// The names, read from the crate list the graph's record was sealed with; no maker, so no
    /// world can be made on this path (a names task is refused by its kind first).
    names: crate::names::Names<'f>,
    /// The unit graph's row as the stored answer holds it: the input a body reads.
    graph: blaze_drive::Input,
    /// The edited files' outlines (and any slot read as another kind), by name, as [`plan`]
    /// makes them; every other file is in `deferred`, read back after the wake only where the
    /// edit needs it ([`read_needed`]). Claims are by file name (engine_bodies.rs `FileClaim`),
    /// and every outline index is taken after that merge, over the one list.
    outlined: SVec<'h, Outlined<'h>>,
    /// Row indices into `followed.now.rows` for unchanged `LeafKind::Slot` leaves: zero BLAKE3
    /// digests and zero per-file `Want` allocations on setup; materialized lazily in
    /// [`read_needed`] only when `closed` or `owed` actually asks for an unread file.
    deferred: SVec<'h, u32>,
    /// How many files the request has an outline of (every slot leaf): the closing line's count,
    /// as the phase path's walk outlines each.
    slots: u32,
    files: Files,
    skipped: Skipped<'h>,
    /// The edited files' places, as the last root keeps them (nothing they are a function of
    /// moved: no manifest, no listing, no file added or removed); the root keeps the others'.
    places: SVec<'h, (Name, blaze_engine::pages::FilePlace)>,
    /// The stored file rows read ([`Kept::read`]), for the profile's `plan:` line.
    rows_read: u32,
    /// Already-verified edited file bytes kept in hand for `LintsStage::keep_text`.
    lint_texts: SVec<'h, InHandLintText>,
    /// Reboot-proof `resplit` sidecars (`"BFR1"`) for large outlined files (`>= 64 KiB`).
    resplit_sidecars: SVec<'h, ResplitSidecarEntry<'h>>,
}

/// 1. on `Ready` (`check --driver=ready`, D187), in place of the layout (units.rs `lay`), the
/// units stage (engine_units.rs `discover`), the file walk ([`plan`]) and the names, scripts and
/// heads plans: what the edit needs, from the stored answer alone. Taken under the sweep's
/// [`crate::engine_units::Stood`] (no manifest, listing or lock moved) and `choose_driver`'s
/// precondition (every changed leaf a file's text, present before and today):
///
/// 1. The unit graph's row and record, and the crate list it was sealed with (crate_list.rs
///    version 6): the names, read in place with no maker. A missing row or record, or a list
///    that does not open, is the request's typed refusal here, before any file is read (rule 3).
/// 2. The skipped files, from the places' flags; a target its features skip has its note
///    carried from the last lines record ([`Skipped::carried`]), which must hold it (else the
///    typed refusal): its count was made by [`plan`]'s walk over a layout that has not moved.
/// 3. Each file's want from its place in the last root (blaze-engine pages.rs `FilePlace`: its
///    crate root, edition and module form) and its probe the sweep's. An edited file is outlined
///    on the workers; every other file is deferred, no row or record of it read: after the wake,
///    [`read_needed`] reads back only the outlines the edit needs.
///
/// What still scales with the project: the copy of the sweep's leaf rows, one pass over the
/// root's places, and each deferred file's want (all in memory: no page and no record read).
#[inline(never)]
#[expect(clippy::too_many_arguments, reason = "the setup's edge: each argument one handle of it")]
fn ready_setup<'f, 'h, 'a>(
    cx: &Cx,
    root: &Dir<ReadWrite>,
    stamps: &FromMeta,
    // The sweep's proof that no layout row moved: what the setup stands on (rule 74).
    _stood: &crate::engine_units::Stood,
    followed: &sweep::Followed<'_>,
    last: &blaze_engine::pages::Root<'_>,
    // The last request's lines: each skipped target's note is carried from it.
    last_lines: &crate::engine_lines::Last<'_, '_>,
    stored: &crate::engine_answer::Stored<'_>,
    start: &Answer<'a>,
    records: &RecordKeys<'a>,
    tools: &blaze_engine::Tools,
    store: &mut dyn crate::store::Store<'_>,
    env: &FetchEnv<'_>,
    workers: NonZeroU32,
    // The rule set the request lints with: an edited file is outlined for it ([`outline_one`]).
    lints: Option<blaze_lint::RuleSet>,
    alloc: SharedAlloc<'h>,
    frame: &'f Frame,
) -> Result<Result<ReadySetup<'f, 'h>, crate::engine_ready_edit::ReadyRefused>, CliError> {
    let cx = cx.span(READY_SETUP_SPAN);
    // 1. The graph's row, its record and the crate list sealed in it.
    let name = Name::unit_graph();
    let Some(header) = stored.header(name).map_err(crate::engine_answer::page_error)? else { return Ok(Err(ReadyRefused::NoRow { name })) };
    let row = header.facts;
    let Some(key) = header.record else { return Ok(Err(ReadyRefused::Graph(crate::engine_units::BackRefused::NoKey))) };
    let names = {
        let _cx = cx.span("names: the crate list read back");
        let (view, sections) = match crate::engine_units::stored_graph_at(&cx, store, key)? {
            Ok(found) => found,
            Err(why) => return Ok(Err(ReadyRefused::Graph(why))),
        };
        if view.out != row.out {
            return Ok(Err(ReadyRefused::Graph(crate::engine_units::BackRefused::Out { key })));
        }
        if sections.list.is_empty() {
            return Ok(Err(ReadyRefused::NoList));
        }
        let mut held = Vec::with_capacity_in(sections.list.len(), env.heap.alloc());
        held.extend_from_slice(sections.list);
        let leaked: &'static [u8] = held.leak_static();
        match crate::names::Names::of_list(leaked, None, env.heap.alloc()) {
            Ok(names) => names,
            Err(crate::names::ListRefused::Open(why)) => return Ok(Err(ReadyRefused::Graph(crate::engine_units::BackRefused::List { key, why }))),
            Err(crate::names::ListRefused::Fact { row: at, what }) => return Ok(Err(ReadyRefused::ListFact { row: at, what })),
        }
    };
    // The store is told the list's public crates by the caller once the ready driver is decided
    // (`checking`, after `decide_ready`): this setup writes nothing.
    let graph = blaze_drive::Input { name, at: row.key, out: row.out };
    // 2. The skipped files, from the places' flags (sorted: the root's map is); and the skipped
    // targets as [`plan`] finds them: a target root (a place that is its own crate root, as
    // every member target's root is: they are the first wave) the crate list does not list.
    let mut listed: SSet<'h, Name> = SSet::new_in(alloc);
    {
        let list = names.list();
        for r in 0..blaze_world::crate_list::CrateGraph::len(list) {
            if let Some(file) = list.root(r).strip_prefix("/0/") {
                listed.insert(Name::file(file.as_bytes()));
            }
        }
    }
    // A skipped target's note is carried from the last lines record ([`lines_of`]): each target
    // root (a place that is its own crate root, as a member target's root is, the crate list
    // not listing it) must have its note there, else the request is refused before any work.
    let mut skipped_files: SVec<'h, Name> = SVec::new_in(alloc);
    let mut external_files: SVec<'h, Name> = SVec::new_in(alloc);
    let mut unnoted = 0usize;
    for (&file, place) in last.places.iter() {
        let is_listed = listed.contains(&file);
        if place.unit == file && !is_listed {
            let noted = match last_lines.block(file) {
                Some(block) => crate::engine_lines::has_told(block).map_err(EngineCheckError::Lines)?,
                None => false,
            };
            unnoted += usize::from(!noted);
        }
        if place.flags & PLACE_SKIPPED != 0 {
            skipped_files.push(file);
        }
        if place.flags & PLACE_EXTERNAL != 0 {
            external_files.push(file);
        }
    }
    if unnoted > 0 {
        return Ok(Err(ReadyRefused::SkippedTargets { targets: unnoted }));
    }
    // 3. The leaf table, and each file's want from its place: read back where its row stands,
    // else outlined below.
    let mut rows = Rows::new_in(frame);
    let mut wanted: SVec<'h, (Want<'_>, Option<sweep::Probed>)> = SVec::new_in(alloc);
    let mut places: SVec<'h, (Name, blaze_engine::pages::FilePlace)> = SVec::new_in(alloc);
    let mut outlined: SVec<'h, Outlined<'h>> = SVec::new_in(alloc);
    let mut deferred: SVec<'h, u32> = SVec::new_in(alloc);
    let mut slots = 0u32;
    let mut files = Files::default();
    let kept = Kept { slots: &[], answer: start, records, stored: Some(stored), tools, read: core::sync::atomic::AtomicU32::new(0) };
    for (at, leaf) in followed.now.rows.iter().enumerate() {
        let slot = followed.now.path(leaf);
        // Script/data read rows (`by_script`) are appended by `scripts.script_rows` in the tail
        // (matching the phase path) so retired `Given` reads are not left behind in `rows`.
        if !leaf.kind.by_script() {
            rows.push(leaf.kind, leaf.flags, slot, leaf.stamp, leaf.id);
        }
        if leaf.kind != sweep::LeafKind::Slot {
            continue;
        }
        slots = slots.saturating_add(1);
        let changed = followed.changed(at);
        // A file the sweep proved unchanged: defer by row index alone (0 BLAKE3 digests, 0 map
        // lookups, 0 `SVec<u8>` path copies, 0 sorts). Materialized in [`read_needed`] only if
        // `closed` or `owed` actually requests an unread file.
        if !changed {
            deferred.push(u32::try_from(at).unwrap_or(u32::MAX));
            continue;
        }
        let file = Name::file(slot.as_bytes());
        let Some(&place) = last.places.get(&file) else { return Ok(Err(ReadyRefused::NoPlace { file })) };
        places.push((file, place));
        let want = Want {
            name: file,
            slot: slot.as_bytes(),
            module: place.flags & PLACE_MODULE != 0,
            edition: place.edition,
            root: place.unit,
            found: place.flags & PLACE_FOUND,
            external: place.flags & PLACE_EXTERNAL != 0,
            #[cfg(test)]
            text_only_outline: TEXT_ONLY_OUTLINE.get(),
        };
        // The slot as the sweep found it today, when it was read as this kind of slot ([`Kept::slot`]).
        let Some(probed) = ((leaf.flags & sweep::MODULE != 0) == want.module).then_some((leaf.flags, leaf.stamp, leaf.id)) else {
            wanted.push((want, None));
            continue;
        };
        // Read back as [`plan`] reads a standing outline back: by its row's record key.
        let Some((key, source, outline_source)) = kept.stood(&want, probed)? else {
            wanted.push((want, Some(probed)));
            continue;
        };
        let record = match store.get(&cx, key)? {
            None => return Err(EngineCheckError::OutlineBack(crate::engine_store::OutlineBack::Missing { name: file, key }).into()),
            Some(held) => crate::engine_store::outline_from(file, key, held.bytes, alloc).map_err(EngineCheckError::OutlineBack)?,
        };
        files.read_back += 1;
        let mut path = SVec::new_in(alloc);
        path.extend_from_slice(&sweep::real_path(slot, probed.0, cx.frame()));
        outlined.push(Outlined { name: file, path, source, outline_source, edition: want.edition, made: Ok(record) });
    }
    // O(1) completeness check: only scan deferred slots if the stored root has fewer places than
    // leaf slots (which never happens on a valid answer) so `ReadyRefused::NoPlace` still fires.
    if usize::try_from(slots).unwrap_or(usize::MAX) > last.places.len() {
        for &at in deferred.iter() {
            if let Some(leaf) = followed.now.rows.get(usize::try_from(at).unwrap_or(usize::MAX)) {
                let file = Name::file(followed.now.path(leaf).as_bytes());
                if !last.places.contains_key(&file) {
                    return Ok(Err(ReadyRefused::NoPlace { file }));
                }
            }
        }
    }
    let mut lint_texts: SVec<'h, InHandLintText> = SVec::new_in(alloc);
    let mut resplit_sidecars: SVec<'h, ResplitSidecarEntry<'h>> = SVec::new_in(alloc);
    // Each file whose row does not stand (an edited file) outlined: inline on `cx` when there is
    // at most one file (or one worker) to avoid spawning a pool worker and mmap/munmap'ing a
    // 64 MiB `TASK_FRAME`, else in parallel via `par_split::for_each_mut`.
    if wanted.len() <= 1 || workers.get() <= 1 {
        for (want, known) in wanted.iter() {
            let known = *known;
            files.outlined += 1;
            files.probed += u32::from(known.is_none());
            let (one, probed, extra) = outline_one_extra(&cx, root, stamps, want, known, lints, Some(stored), workers, alloc).map_err(|why| why.of(want))?;
            if let Some(text) = extra.lint_text {
                lint_texts.push(text);
            }
            if let Some(sidecar) = extra.sidecar {
                resplit_sidecars.push(sidecar);
            }
            if known.is_none() {
                let slot = slot_str(want.slot, Some(want.name), "ready_setup")?;
                sweep::opened(slot, probed, &mut rows);
            }
            outlined.push(one);
        }
    } else {
        files.outlined += u32::try_from(wanted.len()).unwrap_or(u32::MAX);
        for (_, known) in wanted.iter() {
            files.probed += u32::from(known.is_none());
        }
        let wanted_slice = wanted.as_slice();
        let mut results: SVec<'h, Option<Result<(Outlined<'h>, sweep::Probed, OutlineExtra<'h>), Stopped>>> = SVec::with_capacity_in(wanted.len(), alloc);
        for _ in 0..wanted.len() {
            results.push(None);
        }
        let grain = crate::par_split::balanced_grain(wanted.len(), workers, 1);
        crate::par_split::for_each_mut::<_, bstd::task::TaskError, _>(
            &cx,
            workers,
            results.as_mut_slice(),
            grain,
            "outline",
            TASK_FRAME,
            |cx: &Cx, base: usize, slice: &mut [Option<Result<(Outlined<'h>, sweep::Probed, OutlineExtra<'h>), Stopped>>]| {
                for (offset, slot) in slice.iter_mut().enumerate() {
                    if let Some((want, known)) = wanted_slice.get(base + offset) {
                        *slot = Some(outline_one_extra(cx, root, stamps, want, *known, lints, Some(stored), NonZeroU32::MIN, alloc));
                    }
                }
                Ok(())
            },
        )
        .map_err(CliError::Pool)?;
        let mut stopped: Option<CliError> = None;
        for (result, (want, known)) in results.into_iter().zip(wanted.iter()) {
            let Some(result) = result else {
                keep_first(&mut stopped, CliError::Text { what: "an outline job produced no result (engine_check.rs `ready_setup`)" });
                continue;
            };
            match result.map_err(|why| why.of(want)) {
                Ok((one, probed, extra)) => {
                    if stopped.is_some() {
                        continue;
                    }
                    if let Some(text) = extra.lint_text {
                        lint_texts.push(text);
                    }
                    if let Some(sidecar) = extra.sidecar {
                        resplit_sidecars.push(sidecar);
                    }
                    if known.is_none() {
                        match slot_str(want.slot, Some(want.name), "ready_setup") {
                            Ok(slot) => {
                                sweep::opened(slot, probed, &mut rows);
                            }
                            Err(error) => keep_first(&mut stopped, error.into()),
                        }
                    }
                    outlined.push(one);
                }
                Err(error) => keep_first(&mut stopped, error),
            }
        }
        if let Some(error) = stopped {
            return Err(error);
        }
    }
    outlined.sort_unstable_by(|a, b| a.name.cmp(&b.name));
    resplit_sidecars.sort_unstable_by_key(|(name, _)| *name);
    let skipped = Skipped { files: skipped_files, external: external_files, targets: SVec::new_in(alloc), carried: true };
    Ok(Ok(ReadySetup { rows, names, graph, outlined, deferred, slots, files, skipped, places, rows_read: kept.read.load(core::sync::atomic::Ordering::Relaxed), lint_texts, resplit_sidecars }))
}

/// Whether `last_lines` holds any `Outside` plan note (`Class::Told` entry in a `Kind::BodyCheck`
/// block). When false, [`read_needed`] skips hashing `note_name` for every unread deferred file
/// and skips sorting `unread.notes` completely.
fn has_outside_notes(last_lines: Option<&crate::engine_lines::Last<'_, '_>>) -> bool {
    last_lines.is_some_and(|last| {
        last.blocks_of(Kind::BodyCheck)
            .iter()
            .any(|&(_, block)| crate::engine_lines::has_told(block).unwrap_or(true))
    })
}

/// Collects the sorted `Outside` plan note names present in `last_lines` for unread deferred
/// slots. Incurs 0 BLAKE3 digests and 0 sorts when `last_lines` has zero `Outside` notes; when
/// `K > 0` notes exist, keeps only the notes present in `last_lines` (`O(K log K)` sort).
fn unread_outside_notes<'h, 's>(
    last_lines: Option<&crate::engine_lines::Last<'_, '_>>,
    unread_slots: impl Iterator<Item = (&'s str, u8)>,
    frame: &Frame,
    alloc: SharedAlloc<'h>,
) -> SVec<'h, Name> {
    let mut notes: SVec<'h, Name> = SVec::new_in(alloc);
    if !has_outside_notes(last_lines) {
        return notes;
    }
    let Some(last) = last_lines else { return notes };
    for (slot, flags) in unread_slots {
        let note = crate::engine_body_plan::note_name(&sweep::real_path(slot, flags, frame));
        if last.block(note).is_some() {
            notes.push(note);
        }
    }
    notes.sort_unstable();
    notes
}

/// What [`read_needed`] leaves: the deferred files not read back, by name and by the name of
/// their plan note (engine_body_plan.rs `note_name`), each sorted.
struct UnreadOutlines<'h> {
    files: SVec<'h, Name>,
    notes: SVec<'h, Name>,
}

/// 1b. on `Ready`, after the wake (piece B2): the deferred outlines ([`ready_setup`]) the edit
/// needs, read back as [`ready_setup`] reads one (by its row's record key; a row that does not
/// stand, outlined here as [`plan`] outlines one), merged into `outlined` (sorted by name: every
/// outline index of the request is taken after this, over this one list). `closed`: each visited
/// member's root and recorded files (engine_bodies.rs `BodiesStage::ready_reads`), each read
/// with every file its file parts reach, so a member's module tree is whole (`reached`); `owed`:
/// the entering tasks' files, each read alone. A name no place holds is left to the readers'
/// typed refusals (`reached`'s `Unoutlined`, the bodies' `Unplaced`). The files left unread.
#[inline(never)]
#[expect(clippy::too_many_arguments, reason = "the setup's edge: each argument one handle of it")]
fn read_needed<'h>(
    cx: &Cx,
    root: &Dir<ReadWrite>,
    stamps: &FromMeta,
    kept: &Kept<'_, '_, '_>,
    store: &mut dyn crate::store::Store<'_>,
    deferred_indices: &[u32],
    followed: &sweep::Followed<'_>,
    last_root: &blaze_engine::pages::Root<'_>,
    last_lines: Option<&crate::engine_lines::Last<'_, '_>>,
    (closed, owed): (&[Name], &[Name]),
    need_unread_names: bool,
    outlined: &mut SVec<'h, Outlined<'h>>,
    files: &mut Files,
    workers: NonZeroU32,
    lints: Option<blaze_lint::RuleSet>,
    alloc: SharedAlloc<'h>,
) -> Result<UnreadOutlines<'h>, CliError> {
    let push_parts = |one: &Outlined<'_>, dest: &mut SVec<'h, Name>| {
        if let Ok(record) = &one.made {
            dest.extend(record.parts.iter().filter(|part| matches!(part.locate, blaze_drive::Locate::File { .. })).map(|part| part.name));
        }
    };

    // O(1) fast path for body-only edits where every `closed` and `owed` file is already in
    // `outlined`: skip materializing `deferred` (`0` BLAKE3 digests and `0` path allocs for
    // unchanged files) and skip `unread.notes` hashing when `last_lines` has 0 `Outside` notes.
    let mut needs_deferred = false;
    if !deferred_indices.is_empty() {
        let mut closed_outlined: SVec<'h, bool> = SVec::with_capacity_in(outlined.len(), alloc);
        closed_outlined.resize(outlined.len(), false);
        let mut pending: SVec<'h, Name> = SVec::new_in(alloc);
        pending.extend_from_slice(closed);
        while let Some(name) = pending.pop() {
            if let Ok(at) = outlined.binary_search_by(|one| one.name.cmp(&name)) {
                if let (Some(seen), Some(one)) = (closed_outlined.get_mut(at), outlined.get(at))
                    && !*seen
                {
                    *seen = true;
                    push_parts(one, &mut pending);
                }
            } else {
                needs_deferred = true;
                break;
            }
        }
        if !needs_deferred {
            for &name in owed {
                if outlined.binary_search_by(|one| one.name.cmp(&name)).is_err() {
                    needs_deferred = true;
                    break;
                }
            }
        }
    }
    if !needs_deferred {
        let mut unread_files: SVec<'h, Name> = SVec::new_in(alloc);
        if !deferred_indices.is_empty() {
            if need_unread_names {
                unread_files.reserve(deferred_indices.len());
                for &row_idx in deferred_indices {
                    if let Some(leaf) = followed.now.rows.get(usize::try_from(row_idx).unwrap_or(usize::MAX)) {
                        unread_files.push(Name::file(followed.now.path(leaf).as_bytes()));
                    }
                }
                unread_files.sort_unstable();
            } else if let Some(&row_idx) = deferred_indices.first()
                && let Some(leaf) = followed.now.rows.get(usize::try_from(row_idx).unwrap_or(usize::MAX))
            {
                // No member will be visited in `groups` (every member stands), so only
                // `has_unread_outlines` (`!unread.is_empty()`) is queried.
                unread_files.push(Name::file(followed.now.path(leaf).as_bytes()));
            }
        }
        let notes = unread_outside_notes(
            last_lines,
            deferred_indices.iter().filter_map(|&row_idx| {
                let leaf = followed.now.rows.get(usize::try_from(row_idx).unwrap_or(usize::MAX))?;
                Some((followed.now.path(leaf), leaf.flags))
            }),
            cx.frame(),
            alloc,
        );
        return Ok(UnreadOutlines { files: unread_files, notes });
    }

    // Slow path: at least one unread deferred file is requested by `closed` or `owed`.
    // Materialize `deferred` from `deferred_indices` + `followed.now` + `last_root.places`.
    let mut deferred: SVec<'h, (Want<'_>, Option<sweep::Probed>, u8)> = SVec::with_capacity_in(deferred_indices.len(), alloc);
    for &row_idx in deferred_indices {
        let Some(leaf) = followed.now.rows.get(usize::try_from(row_idx).unwrap_or(usize::MAX)) else { continue };
        let slot = followed.now.path(leaf);
        let file = Name::file(slot.as_bytes());
        let Some(&place) = last_root.places.get(&file) else { continue };
        let module = place.flags & PLACE_MODULE != 0;
        let want = Want {
            name: file,
            slot: slot.as_bytes(),
            module,
            edition: place.edition,
            root: place.unit,
            found: place.flags & PLACE_FOUND,
            external: place.flags & PLACE_EXTERNAL != 0,
            #[cfg(test)]
            text_only_outline: TEXT_ONLY_OUTLINE.get(),
        };
        let probed = ((leaf.flags & sweep::MODULE != 0) == module).then_some((leaf.flags, leaf.stamp, leaf.id));
        deferred.push((want, probed, leaf.flags));
    }
    deferred.sort_unstable_by(|a, b| a.0.name.cmp(&b.0.name));
    let deferred = deferred.as_slice();

    enum ReadErr {
        Pages(blaze_engine::pages::PagesError),
        MissingRecord(Name),
        OutlineBack(crate::engine_store::OutlineBack),
        Snapshot(blaze_cas::plain::SnapshotError),
        NotUtf8 { name: Name, valid: usize, len: usize },
    }
    impl ReadErr {
        fn into_cli(self) -> CliError {
            match self {
                ReadErr::Pages(error) => crate::engine_answer::page_error(error),
                ReadErr::MissingRecord(name) => EngineCheckError::MissingRecord { name }.into(),
                ReadErr::OutlineBack(why) => EngineCheckError::OutlineBack(why).into(),
                ReadErr::Snapshot(error) => crate::store::PlaceError::Snapshot(error).into(),
                ReadErr::NotUtf8 { name, valid, len } => EngineCheckError::PathNotUtf8 { name: Some(name), valid, len, at: "read_needed" }.into(),
            }
        }
    }
    enum ReadOut<'h> {
        Done { at: usize, close: bool, one: Outlined<'h> },
        NeedStore { at: usize, close: bool, key: blaze_drive::Key, source: blaze_ids::ContentId, outline_source: blaze_ids::ContentId, flags: u8 },
        NeedOutline { at: usize, close: bool },
        Err(ReadErr),
    }

    let mut taken: SVec<'h, bool> = SVec::with_capacity_in(deferred.len(), alloc);
    taken.resize(deferred.len(), false);
    let mut closed_deferred: SVec<'h, bool> = SVec::with_capacity_in(deferred.len(), alloc);
    closed_deferred.resize(deferred.len(), false);
    let mut got_at: SVec<'h, Option<usize>> = SVec::with_capacity_in(deferred.len(), alloc);
    got_at.resize(deferred.len(), None);
    let mut closed_outlined: SVec<'h, bool> = SVec::with_capacity_in(outlined.len(), alloc);
    closed_outlined.resize(outlined.len(), false);
    let mut got: SVec<'h, Outlined<'h>> = SVec::new_in(alloc);

    let mut wave: SVec<'h, (usize, bool)> = SVec::new_in(alloc);
    let mut pending_closed: SVec<'h, Name> = SVec::new_in(alloc);
    pending_closed.extend_from_slice(closed);

    // Enqueue all `closed` seeds first (closing through already-outlined files immediately so
    // their children land in Wave 0), then `owed` seeds (without closing).
    let drain_closed = |pending: &mut SVec<'h, Name>,
                        outlined: &[Outlined<'h>],
                        closed_outlined: &mut [bool],
                        deferred: &[(Want<'_>, Option<sweep::Probed>, u8)],
                        taken: &mut [bool],
                        closed_deferred: &mut [bool],
                        got: &[Outlined<'h>],
                        got_at: &[Option<usize>],
                        wave: &mut SVec<'h, (usize, bool)>| {
        while let Some(name) = pending.pop() {
            if let Ok(at) = outlined.binary_search_by(|one| one.name.cmp(&name)) {
                if let (Some(seen), Some(one)) = (closed_outlined.get_mut(at), outlined.get(at))
                    && !*seen
                {
                    *seen = true;
                    push_parts(one, pending);
                }
                continue;
            }
            let Ok(at) = deferred.binary_search_by(|one| one.0.name.cmp(&name)) else { continue };
            let Some(seen) = closed_deferred.get_mut(at) else { continue };
            if *seen {
                continue;
            }
            *seen = true;
            let Some(was_taken) = taken.get_mut(at) else { continue };
            if *was_taken {
                if let Some(Some(idx)) = got_at.get(at)
                    && let Some(one) = got.get(*idx)
                {
                    push_parts(one, pending);
                }
                continue;
            }
            *was_taken = true;
            wave.push((at, true));
        }
    };

    drain_closed(&mut pending_closed, outlined, &mut closed_outlined, deferred, &mut taken, &mut closed_deferred, &got, &got_at, &mut wave);
    for &name in owed {
        if outlined.binary_search_by(|one| one.name.cmp(&name)).is_ok() {
            continue;
        }
        let Ok(at) = deferred.binary_search_by(|one| one.0.name.cmp(&name)) else { continue };
        if let Some(was_taken) = taken.get_mut(at)
            && !*was_taken
        {
            *was_taken = true;
            wave.push((at, false));
        }
    }

    while !wave.is_empty() {
        let mut next_closed: SVec<'h, Name> = SVec::new_in(alloc);
        if let Some(stored) = kept.stored && wave.len() >= 4 && workers.get() > 1 {
            let tools = kept.tools;
            let read = &kept.read;
            let wave_slice = wave.as_slice();
            let mut results: SVec<'h, Option<ReadOut<'h>>> = SVec::with_capacity_in(wave.len(), alloc);
            for _ in 0..wave.len() {
                results.push(None);
            }
            let grain = crate::par_split::balanced_grain(wave.len(), workers, 2);
            crate::par_split::for_each_mut::<_, bstd::task::TaskError, _>(
                cx,
                workers,
                results.as_mut_slice(),
                grain,
                "ready reads",
                64 << 10,
                |_cx: &Cx, base: usize, slice: &mut [Option<ReadOut<'h>>]| {
                    for offset in 0..slice.len() {
                        let slot = &mut slice[offset];
                        let Some(&(at, close)) = wave_slice.get(base + offset) else { break };
                        let Some((want, probed, _)) = deferred.get(at) else { continue };
                        let item = match *probed {
                            None => ReadOut::NeedOutline { at, close },
                            Some(probed) => match stood_from_stored(stored, tools, read, want, probed, false) {
                                Ok(Some((key, source, outline_source))) => match stored.snapshot_record(key) {
                                    Ok(Some(bytes)) => match crate::engine_store::outline_from(want.name, key, bytes, alloc) {
                                        Ok(record) => match core::str::from_utf8(want.slot) {
                                            Ok(path_str) => {
                                                let path = sweep::real_path_in(path_str, probed.0, alloc);
                                                ReadOut::Done {
                                                    at,
                                                    close,
                                                    one: Outlined { name: want.name, path, source, outline_source, edition: want.edition, made: Ok(record) },
                                                }
                                            }
                                            Err(why) => ReadOut::Err(ReadErr::NotUtf8 { name: want.name, valid: why.valid_up_to(), len: want.slot.len() }),
                                        },
                                        Err(why) => ReadOut::Err(ReadErr::OutlineBack(why)),
                                    },
                                    Ok(None) => ReadOut::NeedStore { at, close, key, source, outline_source, flags: probed.0 },
                                    Err(error) => ReadOut::Err(ReadErr::Snapshot(error)),
                                },
                                Ok(None) => ReadOut::NeedOutline { at, close },
                                Err(StoodErr::Pages(error)) => ReadOut::Err(ReadErr::Pages(error)),
                                Err(StoodErr::MissingRecord(name)) => ReadOut::Err(ReadErr::MissingRecord(name)),
                            },
                        };
                        if slot.is_none() {
                            *slot = Some(item);
                        } else {
                            match item {
                                ReadOut::Err(error) => bstd::error::ignored(error, Ignore::AfterFailure),
                                ReadOut::Done { .. } | ReadOut::NeedStore { .. } | ReadOut::NeedOutline { .. } => {}
                            }
                        }
                    }
                    Ok(())
                },
            )
            .map_err(CliError::Pool)?;
            let mut stopped: Option<CliError> = None;
            for item in results.into_iter().flatten() {
                if stopped.is_some() {
                    // Past the first stop the remaining items are not read; an error among them
                    // is a later one, ignored by name (a `break` here dropped them unread).
                    match item {
                        ReadOut::Err(error) => bstd::error::ignored(error, Ignore::AfterFailure),
                        ReadOut::Done { .. } | ReadOut::NeedStore { .. } | ReadOut::NeedOutline { .. } => {}
                    }
                    continue;
                }
                match item {
                    ReadOut::Done { at, close, one } => {
                        files.read_back += 1;
                        if close {
                            push_parts(&one, &mut next_closed);
                        }
                        if let Some(slot) = got_at.get_mut(at) {
                            *slot = Some(got.len());
                        }
                        got.push(one);
                    }
                    ReadOut::NeedStore { at, close, key, source, outline_source, flags } => {
                        let Some((want, _, _)) = deferred.get(at) else { continue };
                        let record = match store.get(cx, key) {
                            Ok(Some(held)) => crate::engine_store::outline_from(want.name, key, held.bytes, alloc).map_err(|why| EngineCheckError::OutlineBack(why).into()),
                            Ok(None) => Err(EngineCheckError::OutlineBack(crate::engine_store::OutlineBack::Missing { name: want.name, key }).into()),
                            Err(error) => Err(error),
                        };
                        match record {
                            Ok(record) => match slot_str(want.slot, Some(want.name), "read_needed") {
                                Ok(slot) => {
                                    files.read_back += 1;
                                    let path = sweep::real_path_in(slot, flags, alloc);
                                    let one = Outlined { name: want.name, path, source, outline_source, edition: want.edition, made: Ok(record) };
                                    if close {
                                        push_parts(&one, &mut next_closed);
                                    }
                                    if let Some(slot) = got_at.get_mut(at) {
                                        *slot = Some(got.len());
                                    }
                                    got.push(one);
                                }
                                Err(error) => keep_first(&mut stopped, error.into()),
                            },
                            Err(error) => keep_first(&mut stopped, error),
                        }
                    }
                    ReadOut::NeedOutline { at, close } => {
                        let Some((want, probed, _)) = deferred.get(at) else { continue };
                        files.outlined += 1;
                        match outline_one(cx, root, stamps, want, *probed, lints, alloc).map_err(|why| why.of(want)) {
                            Ok((one, _)) => {
                                if close {
                                    push_parts(&one, &mut next_closed);
                                }
                                if let Some(slot) = got_at.get_mut(at) {
                                    *slot = Some(got.len());
                                }
                                got.push(one);
                            }
                            Err(error) => keep_first(&mut stopped, error),
                        }
                    }
                    ReadOut::Err(error) => keep_first(&mut stopped, error.into_cli()),
                }
            }
            if let Some(error) = stopped {
                return Err(error);
            }
        } else {
            for &(at, close) in wave.iter() {
                let Some((want, probed, _)) = deferred.get(at) else { continue };
                let slot = slot_str(want.slot, Some(want.name), "read_needed")?;
                let standing = match *probed {
                    Some(probed) => kept.stood(want, probed)?.map(|stood| (stood, probed.0)),
                    None => None,
                };
                let one = match standing {
                    Some(((key, source, outline_source), flags)) => {
                        let record = match store.get(cx, key)? {
                            None => return Err(EngineCheckError::OutlineBack(crate::engine_store::OutlineBack::Missing { name: want.name, key }).into()),
                            Some(held) => crate::engine_store::outline_from(want.name, key, held.bytes, alloc).map_err(EngineCheckError::OutlineBack)?,
                        };
                        files.read_back += 1;
                        let path = sweep::real_path_in(slot, flags, alloc);
                        Outlined { name: want.name, path, source, outline_source, edition: want.edition, made: Ok(record) }
                    }
                    None => {
                        files.outlined += 1;
                        outline_one(cx, root, stamps, want, *probed, lints, alloc).map_err(|why| why.of(want))?.0
                    }
                };
                if close {
                    push_parts(&one, &mut next_closed);
                }
                if let Some(slot) = got_at.get_mut(at) {
                    *slot = Some(got.len());
                }
                got.push(one);
            }
        }
        wave.clear();
        drain_closed(&mut next_closed, outlined, &mut closed_outlined, deferred, &mut taken, &mut closed_deferred, &got, &got_at, &mut wave);
    }

    outlined.extend(got);
    outlined.sort_unstable_by(|a, b| a.name.cmp(&b.name));
    let mut unread_files: SVec<'h, Name> = SVec::new_in(alloc);
    for ((want, _, _), was_taken) in deferred.iter().zip(taken.iter()) {
        if !*was_taken {
            unread_files.push(want.name);
        }
    }
    let notes = if has_outside_notes(last_lines) {
        let mut out: SVec<'h, Name> = SVec::new_in(alloc);
        if let Some(last) = last_lines {
            for ((want, _, flags), was_taken) in deferred.iter().zip(taken.iter()) {
                if *was_taken {
                    continue;
                }
                let slot = slot_str(want.slot, Some(want.name), "read_needed")?;
                let note = crate::engine_body_plan::note_name(&sweep::real_path(slot, *flags, cx.frame()));
                if last.block(note).is_some() {
                    out.push(note);
                }
            }
            out.sort_unstable();
        }
        out
    } else {
        SVec::new_in(alloc)
    };
    Ok(UnreadOutlines { files: unread_files, notes })
}

/// 2. on `Ready` (`check --driver=ready`, D187): the edit planned forward from what moved and
/// run on blaze-engine's ready driver, its tasks those three kinds' (engine_ready_check.rs), its
/// rows and records the phase path's own: the same outline, the same lint walk, the bodies'
/// setup made as [`bodies_phase`] makes it and THE ONE JOIN (engine_bodies.rs `join_runs`), the
/// records put as [`put_phase`] puts them ([`ready_put`]). In order:
///
/// 1. The forward wake over the stored answer's pages (engine_ready_edit.rs `wake`) and the
///    precondition's second step (`admit`): a name of another kind is the request's error.
/// 2. The engine over the last answer and the edit, scoped to the entering names (`Entering`).
/// 3. The edited files' outlines put, before the bodies' setup reads the store (as the Outlines
///    phase puts them before a Bodies phase).
/// 4. The bodies' setup over the engine's view before the drive (`BodiesStage::prepare`): the
///    rows it decides at the plan are handed to the `BodyCheck` kind, which answers them; the
///    rest it runs over the setup's runner (`Prepared::runner`).
/// 5. The drive; a run that panicked, or a task the scope left owed, is the request's error
///    (the scope's one obligation: nothing the wake did not enter is owed, rule 3).
/// 6. The lint units kept, the bodies joined, the entered tasks' records put, the frozen
///    dependency heads merged, the entered names noted for the read grains.
/// Expands woken base `BodyCheck` tasks of edited files to all their planned view rows (D191):
/// `engine_ready_edit::wake` wakes keyed parts by their outline's base `part.name`, while
/// `plan_views` plans additional view rows `at_view(part.name, UnitView::At(view))` for every
/// reaching unit beyond rank 0. Checked view rows are woken via `FileItems` cell readers, but
/// an absent/unchecked view row reads only its own unit's `CrateScope` and would otherwise be
/// missed by `wake`, leaving its moved key in `owed_tasks` and knocking the next edit off `ready`.
fn expand_woken_views(
    reach: Option<&crate::engine_body_plan::Reach>,
    files: &[(Name, &[Planned])],
    woken: &mut SVec<'_, Name>,
) {
    let Some(reach) = reach else { return };
    let initial = woken.len();
    for &(file, group) in files.iter() {
        if file.kind != Kind::FileItems {
            continue;
        }
        let ranks = reach.ranks(file);
        if ranks.len() <= 1 {
            continue;
        }
        for at in 0..initial {
            let Some(&base) = woken.get(at) else {
                continue;
            };
            if base.kind != Kind::BodyCheck {
                continue;
            }
            for &(_, rank) in ranks.iter() {
                let Some(unit) = reach.unit(rank) else { continue };
                let view_name = blaze_drive::view::at_view(base, blaze_drive::view::UnitView::At(unit.view));
                if group.binary_search_by_key(&view_name, |one| one.name).is_ok() {
                    woken.push(view_name);
                }
            }
        }
    }
    if woken.len() > initial {
        woken.sort_unstable();
        woken.dedup();
    }
}

/// Maximum pre-heads fixpoint waves on the `Ready` path when `Signature` / `ImplBucket` tasks
/// enter (rule 18: every loop bounded).
const MAX_READY_HEAD_WAVES: usize = 8;

/// Pre-runs entering `Signature` and `ImplBucket` tasks on the `Ready` path before `Bodies` setup
/// and `drive_edit`: puts edited `Stage::Outlines` records (so `HeadsStage` reads today's outlines
/// from the store snapshot), runs bounded waves of `HeadsStage::run_phase` + `Stage::Heads` puts,
/// wakes second-wave readers via `engine_ready_edit::wake_from_moved`, verifies every woken kind is
/// in `READY_KINDS`, and runs a second `read_needed` pass when new caller crates wake.
#[inline(never)]
#[expect(clippy::too_many_arguments, reason = "ready pre-heads coordinator edge, each handle named")]
fn ready_pre_heads<'f, 'r, 'm>(
    cx: &Cx,
    root: &Dir<ReadWrite>,
    stamps: &FromMeta,
    board: &crate::engine_status::Board<'_>,
    phases: &mut Phases,
    frame: &'f Frame,
    alloc: SharedAlloc<'r>,
    heap: &'static blaze_own::Heap,
    tools: &blaze_engine::Tools,
    workers: NonZeroU32,
    env: &FetchEnv<'_>,
    graph: Option<blaze_drive::Input>,
    scoped: Option<&ScopedUnits>,
    names_stage: Option<&NamesStage<'f>>,
    deferred: &[u32],
    slots: Option<u32>,
    followed: Option<&sweep::Followed<'_>>,
    last_root: Option<&blaze_engine::pages::Root<'_>>,
    last_lines: Option<&crate::engine_lines::Last<'_, '_>>,
    stored: &'r crate::engine_answer::Stored<'_>,
    store: &mut crate::store::CommandStore<'m, '_, bstd::io::LentDriver>,
    read: &mut crate::engine_records::EngineRecords<'m>,
    records: &mut RecordKeys<'_>,
    bodies: &mut crate::engine_bodies::BodiesStage<'f>,
    heads: &mut crate::engine_heads::HeadsStage,
    outlined: &mut SVec<'r, Outlined<'r>>,
    file_counts: &mut Files,
    files: &[(Name, &[Planned])],
    given_answers: &[(Name, blaze_ids::ContentId)],
    woken: &mut SVec<'r, Name>,
    entering_tasks: &mut SVec<'r, Task>,
    unread_notes: &mut SVec<'r, Name>,
    resplit_sidecars: &[ResplitSidecarEntry<'r>],
    times: &mut crate::engine_times::Times<'r>,
    ledger: &mut crate::engine_store::Ledger,
    phase_mem: &mut crate::engine_phase_mem::PhaseLedger,
    request_mem: &crate::engine_phase_mem::RequestMem,
    pack_outlines: &blaze_own::Arc<crate::front_load::SharedPackOutlines, SharedAlloc<'static>>,
    expansion_cache: &blaze_own::Arc<crate::front_load::SharedExpansionCache, SharedAlloc<'static>>,
    lint_rules: blaze_lint::RuleSet,
    ready_plant: crate::engine_ready_edit::CommitPlant,
) -> Result<(SVec<'r, crate::engine_ready_check::PreHead<'r>>, u32), CliError> {
    let mem = request_mem.phase(Stage::Heads)?;
    let at_phase = mem.shared();
    let mut puts = 0u32;

    // 1. Put edited `Stage::Outlines` records before `HeadsStage::run_phase` snapshots the store.
    {
        let mut put: Vec<Put<'_>, blaze_own::Alloc<'_>> = Vec::new_in(mem.alloc());
        for task in entering_tasks.iter() {
            if task.planned.name.kind != Kind::FileItems {
                continue;
            }
            let name = task.planned.name;
            let found = outlined
                .binary_search_by(|one| one.name.cmp(&name))
                .ok()
                .and_then(|at| outlined[at].made.as_ref().ok());
            let Some(record) = found else {
                records.changes.insert(name, None);
                continue;
            };
            let listing = Some(crate::engine_store::Listing::of(record));
            let payload = record.payload_bytes()?;
            let key = task.key;
            records.changes.insert(name, Some(key));
            put.push(Put {
                key,
                name,
                source: task.planned.source,
                out: record.out,
                reads: &record.reads[..],
                payload,
                head: crate::engine_store::PutHead::Build(listing),
                extras: None,
                sidecars: &[],
            });
            put_resplit_sidecar(cx, store, name, key, resplit_sidecars, ledger)?;
        }
        let put_now = crate::engine_store::put_all(cx, &mut *store, &mut put, Stage::Outlines, ledger, mem.alloc())?;
        drop(put);
        if put_now > 0 {
            store.commit_puts_par(cx)?;
        }
        puts += put_now;
    }

    // 2. Bounded fixpoint over entering `Signature` / `ImplBucket` tasks.
    let mut pre_heads: SVec<'r, crate::engine_ready_check::PreHead<'r>> = SVec::new_in(alloc);
    let mut ran_heads: SSet<'r, Name> = SSet::new_in(alloc);
    let initial_woken_len = woken.len();
    let names_missing: bstd::sync::PublishOnce<Name> = bstd::sync::PublishOnce::new();
    let names_stood = crate::engine_names::Stood { pages: stored, missing: &names_missing };
    let names_inputs = names_stage.map(|stage| crate::engine_names::NamesInputs::stood(stage, names_stood));
    let body_tool = tools.of(Name { kind: Kind::BodyCheck, subject: blaze_ids::ContentId([0; 32]) });
    let mut heads_once = crate::engine_heads_once::HeadsOnce::new(heap, crate::engine_heads_once::OncePlant::Rule, heads.head_sources);
    let heads_snaps = crate::front_load::HeadsSnaps::new();
    let mut heads_lazy: Option<crate::front_load::ScopeRecords<'_>> = None;

    if let (Some(inputs), Some(graph_in)) = (names_inputs, graph)
        && let Some(list) = bodies.kept.list(cx, &mut *store, &graph_in, frame)?
    {
        let snap_records = store.snapshot_in(heap.shared())?;
        let crates_global = crate::engine_seeds::crates_of(&list, inputs);
        let mut crates_vec = blaze_own::Vec::with_capacity_in(crates_global.len(), heap.shared());
        crates_vec.extend_from_slice(&crates_global);
        heads_once.find_dependencies(crate::engine_seeds::DependencyFinder::new(
            snap_records,
            crates_vec,
            crate::engine_seeds::tool_of(tools),
        ));
        if let Some(snapshot_owner) = crate::store::Store::snapshot(&*store)? {
            let lazy_snap = heads_snaps.push(snapshot_owner, heap.alloc());
            heads_lazy = Some(
                crate::front_load::ScopeRecords::with_pack_outlines(
                    lazy_snap,
                    blaze_world::crate_list::CrateGraph::len(&list),
                    blaze_own::Share::share(pack_outlines),
                    Some(&env.clock),
                    heap,
                )
                .with_expansion_cache(blaze_own::Share::share(expansion_cache)),
            );
        }
    }

    let handles = crate::engine_bodies::Handles {
        root,
        env,
        graph,
        names: names_inputs,
        outlined: &outlined[..],
        workers,
        clock: phases.clock(),
        board,
        tool: body_tool,
        scoped,
    };

    for _wave in 0..MAX_READY_HEAD_WAVES {
        let mut wave_tasks: SVec<'r, Task> = SVec::new_in(alloc);
        for task in entering_tasks.iter() {
            if matches!(task.planned.name.kind, Kind::Signature | Kind::ImplBucket)
                && !ran_heads.contains(&task.planned.name)
            {
                wave_tasks.push(*task);
            }
        }
        if wave_tasks.is_empty() {
            break;
        }
        // Build a scoped pre-engine holding today's edited `FileItems` + `Given` + already-run
        // heads so `wave_engine.view()` serves exact fresh cells beside all standing rows.
        let mut wave_scope: SVec<'r, Name> = SVec::new_in(alloc);
        for task in entering_tasks.iter() {
            if matches!(task.planned.name.kind, Kind::FileItems | Kind::Given)
                || ran_heads.contains(&task.planned.name)
            {
                wave_scope.push(task.planned.name);
            }
        }
        for task in wave_tasks.iter() {
            wave_scope.push(task.planned.name);
        }
        wave_scope.sort_unstable();
        wave_scope.dedup();
        let wave_entering = crate::engine_ready_edit::Entering::new(&wave_scope)
            .map_err(|_| EngineCheckError::ReadyHost {
                task: wave_tasks[0].planned.name,
                what: "pre-heads wave scope was not sorted and unique (engine_check.rs `ready_pre_heads`)",
            })?;
        let mut wave_engine = Engine::new_in(*tools, stored.answer(), &Edit { files }, wave_entering, blaze_engine::Plant::None, alloc)?;
        let mut wave_buf = [Buffer::new_in(alloc)];
        while let Some(phase) = wave_engine.next_phase()? {
            match phase.stage {
                Stage::Outlines => {
                    let runner = Tasks { outlined: &outlined[..] };
                    for task in wave_engine.tasks() {
                        wave_buf[0].push(runner.outline(task, alloc), blaze_engine::Stands::ByKey);
                    }
                    wave_engine.merge(&mut wave_buf)?;
                }
                Stage::Scripts => {
                    for task in wave_engine.tasks() {
                        if let Ok(at) = given_answers.binary_search_by_key(&task.planned.name, |(n, _)| *n) {
                            wave_buf[0].push(crate::engine_script_reads::given_done(task, given_answers[at].1, alloc), blaze_engine::Stands::ByKey);
                        } else {
                            wave_buf[0].push(crate::engine_tasks::failed(task, alloc), blaze_engine::Stands::ByKey);
                        }
                    }
                    wave_engine.merge(&mut wave_buf)?;
                }
                Stage::Heads => {
                    let mut already_done = false;
                    for task in wave_engine.tasks() {
                        if let Some(pre) = pre_heads.iter().find(|one| one.done.name == task.planned.name) {
                            let mut defines = SVec::with_capacity_in(pre.done.defines.len(), alloc);
                            defines.extend_from_slice(&pre.done.defines);
                            let mut reads = SVec::with_capacity_in(pre.done.reads.len(), alloc);
                            reads.extend_from_slice(&pre.done.reads);
                            let copy = Done {
                                name: pre.done.name,
                                key: task.key,
                                out: pre.done.out,
                                defines,
                                reads,
                                findings: pre.done.findings,
                                failed: pre.done.failed,
                            };
                            let stands = if pre.owed { blaze_engine::Stands::OwedNextRequest } else { blaze_engine::Stands::ByReads };
                            wave_buf[0].push(copy, stands);
                            already_done = true;
                        }
                    }
                    if already_done {
                        wave_engine.merge(&mut wave_buf)?;
                    } else {
                        break;
                    }
                }
                _ => break,
            }
        }
        let crate::engine_bodies::BodiesStage { kept, shelf, .. } = &mut *bodies;
        let mut head_buf = Buffer::new_in(alloc);
        heads.run_phase(
            cx,
            &mut *store,
            &mut *read,
            &handles,
            kept,
            shelf,
            &wave_tasks,
            wave_engine.view(),
            &mut head_buf,
            times,
            alloc,
            at_phase,
            frame,
            &heads_snaps,
            &mut heads_lazy,
            &heads_once,
        )?;
        if let Some(&name) = names_missing.get() {
            return Err(EngineCheckError::MissingRecord { name }.into());
        }
        // Put newly produced `Stage::Heads` records into `store` and record keys in `records.changes`.
        let mut put: Vec<Put<'_>, blaze_own::Alloc<'_>> = Vec::new_in(mem.alloc());
        for task in wave_tasks.iter() {
            let name = task.planned.name;
            let Some(one) = heads.result(name) else {
                records.changes.insert(name, None);
                continue;
            };
            let payload = &one.payload[..];
            let reads = &one.reads[..];
            let out = one.out;
            let key = crate::engine_store::record_key(task.key, out, reads, payload);
            records.changes.insert(name, Some(key));
            put.push(Put {
                key,
                name,
                source: task.planned.source,
                out,
                reads,
                payload,
                head: crate::engine_store::PutHead::Build(None),
                extras: None,
                sidecars: &[],
            });
        }
        let mut put_now = crate::engine_store::put_all(cx, &mut *store, &mut put, Stage::Heads, ledger, mem.alloc())?;
        drop(put);
        put_now += heads.put_listings(cx, &mut *store, ledger, Stage::Heads)?;
        put_now += heads_once.put_dependencies(cx, &mut *store, ledger)?;
        if put_now > 0 {
            store.commit_puts_par(cx)?;
            heads_once.committed(store.snapshot_in(heap.shared())?);
        }
        puts += put_now;
        for task in wave_tasks.iter() {
            let freed = heads.release_payload(task.planned.name);
            ledger.released(Stage::Heads, freed);
            ran_heads.insert(task.planned.name);
        }

        // Compute moved cells from this wave's `Done` rows against `stored` and wake readers!
        let mut wave_moved: SVec<'r, crate::engine_ready_edit::Moved> = SVec::new_in(alloc);
        for done in head_buf.done.drain(..) {
            let owed = head_buf.owed.contains(&done.name);
            let old_row = stored.planner_row(done.name, alloc).map_err(crate::engine_answer::page_error)?;
            match old_row.as_ref() {
                Some(old) => crate::engine_ready_edit::moved_cells(done.name, old.defines.iter().copied(), &done.defines, &mut wave_moved),
                None => crate::engine_ready_edit::moved_cells(done.name, core::iter::empty(), &done.defines, &mut wave_moved),
            }
            pre_heads.push(crate::engine_ready_check::PreHead { done, owed });
        }
        if !wave_moved.is_empty() {
            wave_moved.sort_unstable_by_key(|one| one.id);
            let newly = crate::engine_ready_edit::wake_from_moved(stored, &wave_moved, alloc)?;
            let mut added: SVec<'r, Name> = SVec::new_in(alloc);
            for name in newly.iter().copied() {
                if woken.binary_search(&name).is_err() {
                    added.push(name);
                }
            }
            if !added.is_empty() {
                woken.extend_from_slice(&added);
                woken.sort_unstable();
                woken.dedup();
                expand_woken_views(bodies.reach(), files, woken);
                match crate::engine_ready_edit::admit(woken).map_err(EngineCheckError::ReadyRefused)? {
                    crate::engine_ready_edit::EditPath::Ready(_) => {}
                    crate::engine_ready_edit::EditPath::Phases(why) => {
                        return Err(EngineCheckError::ReadyRefused(crate::engine_ready_edit::ReadyRefused::Root(why)).into());
                    }
                }
                let refreshed = crate::engine_ready_edit::entering_tasks(stored, tools, files, woken, alloc)?;
                *entering_tasks = refreshed;
            }
        }
    }
    drop(heads_lazy);
    drop(heads_snaps);
    heads.finish_once(heads_once.counts(), heads_once.put_keys(), heap.shared());
    drop(heads_once);
    heads.release_construction(store.snapshot()?, heap.alloc());
    drop(handles);
    pre_heads.sort_unstable_by_key(|one| one.done.name);
    let row = mem.end();
    board.phase_mem(row.stage, phase_mem.add(row));

    // 3. Wave-2 `read_needed`: if moved heads woke callers in previously unread deferred crates,
    //    load their outlines now before `BodiesStage::prepare` runs.
    if woken.len() > initial_woken_len
        && slots.is_some()
        && let (Some(stage), Some(graph_in), Some(followed), Some(root_dir)) = (names_stage, graph, followed, last_root)
    {
        let g = heap.alloc();
        let mut moved: Vec<Name, blaze_own::Alloc<'static>> = Vec::new_in(g);
        moved.extend(woken.iter().copied().filter(|name| name.kind == Kind::FileItems));
        moved.extend(entering_tasks.iter().filter(|task| task.planned.name.kind == Kind::BodyCheck).map(|task| task.planned.file));
        moved.sort_unstable();
        moved.dedup();
        let mut owed: SVec<'r, Name> = SVec::new_in(alloc);
        owed.extend(entering_tasks.iter().map(|task| task.planned.file).filter(|file| file.kind == Kind::FileItems));
        owed.sort_unstable();
        owed.dedup();
        let names_missing2: bstd::sync::PublishOnce<Name> = bstd::sync::PublishOnce::new();
        let inputs2 = crate::engine_names::NamesInputs::stood(stage, crate::engine_names::Stood { pages: stored, missing: &names_missing2 });
        let closed = bodies.ready_reads(cx, &mut *store, graph_in, inputs2, scoped, body_tool, &moved, outlined, ready_plant, frame, g)?;
        if let Some(&name) = names_missing2.get() {
            return Err(EngineCheckError::MissingRecord { name }.into());
        }
        let start_ans = stored.answer();
        let kept = Kept { slots: &[], answer: &start_ans, records, stored: Some(stored), tools, read: core::sync::atomic::AtomicU32::new(0) };
        let raw_closed_empty = closed.is_empty();
        let closed_slice: &[Name] = match ready_plant {
            crate::engine_ready_edit::CommitPlant::ReadsNoVisitedTree => &[],
            _ => &closed,
        };
        let need_unread_names = !raw_closed_empty
            || matches!(ready_plant, crate::engine_ready_edit::CommitPlant::ReadsNoVisitedTree);
        let unread = read_needed(
            cx,
            root,
            stamps,
            &kept,
            store,
            deferred,
            followed,
            root_dir,
            last_lines,
            (closed_slice, owed.as_slice()),
            need_unread_names,
            outlined,
            file_counts,
            workers,
            Some(lint_rules),
            alloc,
        )?;
        let mut unread_files: Vec<Name, blaze_own::Alloc<'static>> = Vec::with_capacity_in(unread.files.len(), g);
        unread_files.extend_from_slice(&unread.files);
        let has_body_tasks = entering_tasks.iter().any(|task| task.planned.name.kind == Kind::BodyCheck);
        let mut unread_digests: blaze_own::Vec<(blaze_own::String<SharedAlloc<'static>>, blaze_ids::ContentId), SharedAlloc<'static>> = blaze_own::Vec::new_in(heap.shared());
        if !unread_files.is_empty() && has_body_tasks {
            for row in followed.now.rows.iter() {
                if row.kind == crate::sweep::LeafKind::Slot && !row.absent() {
                    unread_digests.push((blaze_own::String::from_str_in(followed.now.path(row), heap.shared()), row.id));
                }
            }
            unread_digests.sort_unstable_by(|a, b| a.0.as_str().cmp(b.0.as_str()));
        }
        bodies.unread_outlines(unread_files, (!unread_digests.is_empty()).then(|| blaze_own::Arc::new_in(unread_digests, heap.shared())));
        *unread_notes = unread.notes;
    }

    phases.mark_cx(cx, "ready pre-heads (signature/impl-bucket wave and second-wave wake)", frame);
    Ok((pre_heads, puts))
}

#[inline(never)]
#[expect(clippy::too_many_arguments, reason = "the drive's edge: each argument one handle of it")]
fn ready_drive<'d, 'f, 'r, 's, 'w, 'm>(
    rq: &mut Drive<'d, 'f, 'r, 's, 'w>,
    start: Answer<'r>,
    files: &[(Name, &[Planned])],
    // 1. The names the edit enters, admitted, how the wake found them, each entering task's
    // plan by kind, and today's planned `Given` checkout read answers: all made by `checking`
    // before the setup's reads (piece B2: the reads are chosen from them), never a scan of the
    // checkout's plan.
    (names, entering, woke, tasks, given_answers): (&[Name], crate::engine_ready_edit::Entering<'_>, crate::engine_ready_edit::Woke, &[Task], &[(Name, blaze_ids::ContentId)]),
    pre_heads: &[crate::engine_ready_check::PreHead<'r>],
    outlines_already_put: bool,
    stored: &crate::engine_answer::Stored<'_>,
    store: &mut crate::store::CommandStore<'m, '_, bstd::io::LentDriver>,
    read: &mut crate::engine_records::EngineRecords<'m>,
    records: &mut RecordKeys<'_>,
    last_lines: Option<&crate::engine_lines::Last<'_, '_>>,
    plant: crate::engine_ready_edit::CommitPlant,
) -> Result<ReadyDrove<'r>, CliError> {
    let (cx, frame, alloc, heap, tools) = (rq.cx, rq.frame, rq.alloc, rq.heap, rq.tools);
    let env = rq.env;
    let clock = &env.clock;
    let began = clock.now();
    let of_kind = |kind: Kind| {
        let mut out: SVec<'r, Task> = SVec::new_in(alloc);
        out.extend(tasks.iter().filter(|task| task.planned.name.kind == kind).copied());
        out
    };
    let (outline_tasks, lint_tasks, body_tasks) = (of_kind(Kind::FileItems), of_kind(Kind::Lint), of_kind(Kind::BodyCheck));
    let mut given_entering: SVec<'r, Name> = SVec::new_in(alloc);
    given_entering.extend(tasks.iter().filter(|task| task.planned.name.kind == Kind::Given).map(|task| task.planned.name));
    let mut head_entering: SVec<'r, Name> = SVec::new_in(alloc);
    head_entering.extend(pre_heads.iter().map(|one| one.done.name));
    // 2. The engine, scoped to the entering names.
    let engine = Engine::new_in(*tools, start, &Edit { files }, entering, blaze_engine::Plant::None, alloc)?;
    // The drive's arena: its puts and the bodies' run facts (engine_phase_mem.rs), ended once
    // its records are committed, below.
    let request_mem = rq.request_mem;
    let mem = request_mem.phase(Stage::Bodies)?;
    // 3. The edited files' outlines, put whole as the Outlines phase puts them (unless already
    // put before `ready_pre_heads`).
    let mut puts = if outlines_already_put {
        0
    } else {
        ready_put(rq, store, records, Stage::Outlines, &outline_tasks, None, &mem)?
    };
    // 3b. Each entered file's last lint record, read before the drive (its runs read the stage,
    // never write it), so a unit its key keeps is copied, not linted.
    lint_priors(cx, &mut *store, &*records, rq.fresh, rq.workers, &lint_tasks, &mut *rq.lints, alloc)?;
    // 4. The bodies' setup, as `bodies_phase` makes a Bodies phase's, over the engine's view
    // before the drive: the cells of the stages before Bodies stand (or were pre-computed into
    // `pre_heads` + `heads_overlay`), and a decided row's reads are read again through the host
    // when its task runs.
    // Each crate's names input: no `Names` or `Scripts` task is planned or entered on this
    // driver (`admit`), so every crate's names row STANDS and is read from the stored answer by
    // need (engine_names.rs `NamesInputs::stood`), never taken as missing: a crate with no names
    // row at all is still refused by name, and a standing row naming no record is this
    // request's error below.
    let names_missing: bstd::sync::PublishOnce<Name> = bstd::sync::PublishOnce::new();
    let names_stood = crate::engine_names::Stood { pages: stored, missing: &names_missing };
    share_names_trees(rq);
    let names_inputs = rq.names.as_ref().map(|stage| crate::engine_names::NamesInputs::stood(stage, names_stood));
    let body_tool = tools.of(Name { kind: Kind::BodyCheck, subject: blaze_ids::ContentId([0; 32]) });
    let handles = crate::engine_bodies::Handles { root: rq.root, env, graph: rq.graph, names: names_inputs, outlined: rq.outlined, workers: rq.workers, clock: rq.phases.clock(), board: rq.board, tool: body_tool, scoped: rq.scoped };
    // The crates' impl tables, overlaid with any `ImplBucket` entered in `ready_pre_heads`,
    // lazily paging all standing crates in place from CAS mmap.
    let entered_impl_bucket = pre_heads.iter().any(|one| one.done.name.kind == Kind::ImplBucket);
    let superseded_shelf = build_shelf_superseded(&records.changes, entered_impl_bucket, frame);
    let stored_shelf = StoredShelfOverlay::new(stored, &superseded_shelf[..], heap);
    rq.bodies.heads_failed = crate::engine_head_notes::Failed::of(&*rq.heads, last_lines, heap.alloc())?;
    let seed_root = crate::engine_seeds::root_name(tools, frame);
    let seed_tool = crate::engine_seeds::tool_of(tools);
    // The head entries a body asks, each found on its first ask on its row's own page (or in the
    // `pre_heads` overlay when a `Signature` entered on `Ready`).
    let paged_plant = match plant {
        crate::engine_ready_edit::CommitPlant::PagedHeadsMiss => crate::engine_seeds::PagedPlant::Misses,
        crate::engine_ready_edit::CommitPlant::None
        | crate::engine_ready_edit::CommitPlant::DropsMovedPage
        | crate::engine_ready_edit::CommitPlant::StandingDropsHeads
        | crate::engine_ready_edit::CommitPlant::ReadsNoVisitedTree
        | crate::engine_ready_edit::CommitPlant::RowKeyUnitOnly
        | crate::engine_ready_edit::CommitPlant::HoldersKeyedByText
        | crate::engine_ready_edit::CommitPlant::DeferredNeverVisited => crate::engine_seeds::PagedPlant::None,
    };
    let mut request_heads = match (rq.heads_from, names_inputs, rq.graph) {
        (crate::engine_seeds::HeadsFrom::Frozen, Some(inputs), Some(graph)) => match rq.bodies.kept.list(cx, &mut *store, &graph, frame)? {
            Some(list) => {
                let crates = crate::engine_seeds::crates_unasked(&list);
                let paged = if pre_heads.is_empty() {
                    crate::engine_seeds::PagedHeads::new(stored, files, paged_plant, heap)
                } else {
                    let mut overlay = blaze_own::Vec::new_in(heap.shared());
                    for pre in pre_heads.iter() {
                        if pre.done.name.kind != Kind::Signature {
                            continue;
                        }
                        let entry = if pre.done.failed {
                            crate::engine_seeds::HeadEntry::Failed
                        } else if pre.done.out == crate::engine_heads::no_units_out(pre.done.name) {
                            crate::engine_seeds::HeadEntry::None
                        } else {
                            let Some(Some(key)) = records.changes.get(&pre.done.name).copied() else {
                                return Err(CliError::Text { what: "a ready head task's row has no record key (engine_check.rs `ready_drive`)" });
                            };
                            crate::engine_seeds::HeadEntry::Record { key, source: crate::engine_seeds::HeadSource::Overlay }
                        };
                        overlay.push((pre.done.name, entry));
                    }
                    crate::engine_seeds::PagedHeads::with_overlay(stored, files, overlay, paged_plant, heap)
                };
                Some(crate::engine_seeds::RequestTable::paged(cx, &mut *store, paged, (crates, inputs.keys()), &seed_root, seed_tool, heap)?)
            }
            None => None,
        },
        _ => None,
    };
    if let Some(table) = request_heads.as_mut() {
        table.body_locals = rq.body_locals;
    }
    if let Some(table) = request_heads.as_mut()
        && !rq.heads.once_put_keys().is_empty()
    {
        table.list_too(rq.heads.once_put_keys());
    }
    let listing_snapshot = crate::store::Store::snapshot(&*store)?;
    let listings = rq.heads.listings(heap, listing_snapshot.as_ref(), handles.tool);
    let mut decided = Buffer::new_in(alloc);
    rq.bodies.stand_members(names, plant, heap.alloc());
    let prepared = rq.bodies.prepare(cx, &mut *store, &mut *read, &handles, &body_tasks, &engine.view(), &mut decided, request_heads.as_ref(), listings, alloc, frame)?;
    // 5. The drive, on the command's workers.
    let mut pool = crate::engine_ready_check::Workers { cx, clock, start: clock.now(), workers: rq.workers };
    let by_need = prepared.scope_records();
    let stages = crate::engine_ready_check::Stages {
        lints: &*rq.lints,
        root: rq.root,
        runner: prepared.runner(rq.bodies.reads_paged(&stored_shelf), &by_need),
        decided,
        pre_heads,
        head_entering: &head_entering,
    };
    let driven = crate::engine_ready_check::drive_edit(engine, given_answers, &given_entering, rq.outlined, stages, &mut pool, alloc, heap.shared())?;
    let crate::engine_ready_check::Driven { finished, mut sunk, panicked } = driven;
    if let Some(&name) = panicked.first() {
        return Err(EngineCheckError::ReadyHost { task: name, what: "its run panicked on the ready driver's workers (engine_ready_check.rs `Workers`)" }.into());
    }
    let owed_tasks = blaze_engine::LastAnswer::owed(&finished.answer, blaze_own::Alloc::from(alloc)).map_err(EngineError::from)?;
    if let Some(planned) = owed_tasks.iter().find(|planned| names.binary_search(&planned.name).is_err()) {
        return Err(EngineCheckError::ReadyHost { task: planned.name, what: "owed by the ready scope: the forward wake did not enter it, and the edit moved its key or a cell it reads (engine_ready_edit.rs `wake`)" }.into());
    }
    let owed_cells = blaze_engine::LastAnswer::owed_cells(&finished.answer, blaze_own::Alloc::from(alloc)).map_err(EngineError::from)?;
    if let Some((cell, _)) = owed_cells.iter().find(|(cell, _)| names.binary_search(&cell.of).is_err()) {
        return Err(EngineCheckError::ReadyHost { task: cell.of, what: "a cell it defines is owed by the ready scope: the forward wake did not enter its definer (engine_ready_edit.rs `wake`)" }.into());
    }
    if let Some(error) = StoredPages::refusal(stored) {
        return Err(crate::engine_answer::page_error(error));
    }
    if let Some(&name) = names_missing.get() {
        return Err(EngineCheckError::MissingRecord { name }.into());
    }
    if let Some(what) = request_heads.as_ref().and_then(|table| table.fault()) {
        return Err(CliError::Text { what });
    }
    if let Some(fault) = stored_shelf.fault() {
        return Err(EngineCheckError::StoredShelf(fault).into());
    }
    // 6. The lint units kept, and THE ONE JOIN of the bodies' runs.
    sunk.keep_lints(&mut *rq.lints);
    rq.lints.release_priors();
    let runs = core::mem::replace(&mut sunk.bodies, SVec::new_in(alloc));
    let made = prepared.join_ready(&mut *rq.bodies, cx, &mut *store, runs, &mut *rq.times, frame, alloc, mem.shared())?;
    drop(sunk);
    rq.bodies.add_by_need(by_need.counts());
    drop(by_need);
    drop(prepared);
    rq.heads.read_back += stored_shelf.read();
    match &request_heads {
        Some(table) => *rq.seed_counts = table.merge(cx, &mut *store, &seed_root, &mut *rq.ledger, rq.bodies.seeds)?,
        None => rq.seed_counts.bodies = rq.bodies.seeds,
    }
    drop(request_heads);
    if let Some(error) = StoredPages::refusal(stored) {
        return Err(crate::engine_answer::page_error(error));
    }
    if let Some(&name) = names_missing.get() {
        return Err(EngineCheckError::MissingRecord { name }.into());
    }
    let mut entered: SVec<'r, Name> = SVec::with_capacity_in(finished.entered.len(), alloc);
    entered.extend_from_slice(&finished.entered);
    entered.sort_unstable();
    let entered_of = |tasks: &[Task]| {
        let mut out: SVec<'r, Task> = SVec::new_in(alloc);
        out.extend(tasks.iter().filter(|task| entered.binary_search(&task.planned.name).is_ok()).copied());
        out
    };
    let (lint_entered, body_entered) = (entered_of(&lint_tasks), entered_of(&body_tasks));
    puts += ready_put(rq, store, records, Stage::Lints, &lint_entered, None, &mem)?;
    puts += ready_put(rq, store, records, Stage::Bodies, &body_entered, Some((&made, &finished.answer)), &mem)?;
    rq.bodies.note_entered(finished.entered.iter().copied(), heap.alloc());
    rq.puts += puts;
    drop(made);
    let row = mem.end();
    rq.board.phase_mem(row.stage, rq.phase_mem.add(row));
    // The profile: one stretch for the drive, and each kind's entered tasks as its stage's row.
    let mut by_kind = [0u32; 6];
    for name in finished.entered.iter() {
        if let Some(at) = READY_KINDS.iter().position(|kind| *kind == name.kind) {
            by_kind[at] = by_kind[at].saturating_add(1);
        }
    }
    let heads_count = by_kind[2].saturating_add(by_kind[3]);
    for (stage, count) in [
        (Stage::Outlines, by_kind[0]),
        (Stage::Scripts, by_kind[1]),
        (Stage::Heads, heads_count),
        (Stage::Lints, by_kind[4]),
        (Stage::Bodies, by_kind[5]),
    ] {
        if count > 0 {
            rq.ran.push((Phase::new(stage, 0), 0, count));
        }
    }
    let ended = clock.now();
    rq.phase_times.push(rq.times.fold(Phase::new(Stage::Bodies, 0), ns(began.since_start()), ns(ended.since_start()), 0, 0));
    let facts = ReadyFacts { woke, entering: u32::try_from(names.len()).unwrap_or(u32::MAX), entered: by_kind };
    Ok(ReadyDrove { finished, facts })
}

/// The ready drive's records of `tasks` (entered, all of `stage`) put as [`put_phase`] puts a
/// phase's (rule 30: the same keys, the same skip of a record already held), each one's key
/// into `records` for the answer's payload column; the head listings the stage made put with
/// them, and the store's puts committed. `bodies`: the Bodies stage's run facts and the
/// finished answer whose rows' `out` the facts records carry. The puts' count.
#[inline(never)]
fn ready_put<'m>(
    rq: &mut Drive<'_, '_, '_, '_, '_>,
    store: &mut crate::store::CommandStore<'m, '_, bstd::io::LentDriver>,
    records: &mut RecordKeys<'_>,
    stage: Stage,
    tasks: &[Task],
    bodies: Option<(&crate::engine_bodies::MadeFacts<'_>, &Answer<'_>)>,
    mem: &crate::engine_phase_mem::PhaseMem<'_>,
) -> Result<u32, CliError> {
    let (cx, fresh, outlined) = (rq.cx, rq.fresh, rq.outlined);
    let mut facts_bytes: Vec<u8, blaze_own::Alloc<'_>> = Vec::new_in(mem.alloc());
    let mut facts_at: Vec<(blaze_ids::ContentId, usize, usize), blaze_own::Alloc<'_>> = Vec::new_in(mem.alloc());
    if let Some((made, answer)) = bodies {
        for task in tasks.iter() {
            let name = task.planned.name;
            let row = answer.row_facts(name).map_err(EngineError::from)?.ok_or(EngineCheckError::BodyFacts { body: name, why: crate::engine_body_facts::MakeError::NoRow })?;
            let from = facts_bytes.len();
            rq.bodies.write_facts(made, name, &mut facts_bytes).map_err(|why| EngineCheckError::BodyFacts { body: name, why })?;
            facts_at.push((row.out, from, facts_bytes.len()));
        }
    }
    let mut put: Vec<Put<'_>, blaze_own::Alloc<'_>> = Vec::new_in(mem.alloc());
    let lints = &*rq.lints;
    for (index, task) in tasks.iter().enumerate() {
        let name = task.planned.name;
        let outline = || outlined.binary_search_by(|one| one.name.cmp(&name)).ok().and_then(|at| outlined[at].made.as_ref().ok());
        let listing = match stage {
            Stage::Outlines => outline().map(crate::engine_store::Listing::of),
            _ => None,
        };
        let found = match stage {
            Stage::Outlines => outline().map(|record| (record.out, &record.reads[..], record.payload_bytes())),
            Stage::Lints => lints.result(name).map(|one| (one.record.out, &one.record.reads[..], one.record.payload_bytes())),
            Stage::Bodies => facts_at.get(index).map(|&(out, from, to)| (out, &[][..], Ok(&facts_bytes[from..to]))),
            Stage::Units | Stage::Scripts | Stage::Names | Stage::Heads => None,
        };
        let Some((out, reads, payload)) = found else {
            records.changes.insert(name, None);
            continue;
        };
        let payload = payload?;
        let key = match stage {
            Stage::Outlines => task.key,
            _ => crate::engine_store::record_key(task.key, out, reads, payload),
        };
        records.changes.insert(name, Some(key));
        if matches!(stage, Stage::Bodies | Stage::Lints) && !fresh && crate::store::Store::get(&mut *store, cx, key)?.is_some() {
            continue;
        }
        put.push(Put { key, name, source: task.planned.source, out, reads, payload, head: crate::engine_store::PutHead::Build(listing), extras: None, sidecars: &[] });
        if stage == Stage::Outlines {
            put_resplit_sidecar(cx, store, name, key, rq.resplit_sidecars, &mut *rq.ledger)?;
        }
    }
    let mut put_now = crate::engine_store::put_all(cx, &mut *store, &mut put, stage, &mut *rq.ledger, mem.alloc())?;
    drop(put);
    put_now += rq.heads.put_listings(cx, &mut *store, &mut *rq.ledger, stage)?;
    if put_now > 0 {
        let _cx = cx.span("store: a phase's commit on the command thread (batch copy, layout copy, segment digest, flip, map)");
        store.commit_puts_par(cx)?;
    }
    rq.ledger.merged(stage, crate::store::Store::kept(&*store));
    rq.board.merged(stage, rq.ledger.memory.stages[stage.index()]);
    Ok(put_now)
}

/// A Heads phase: the closed dependencies' heads found by key, then the head tasks run.
#[inline(never)]
#[expect(clippy::too_many_arguments, reason = "heads phase handles, each named")]
fn heads_phase<'d, 'r, 'm, 'p, 'l>(
    rq: &mut Drive<'d, '_, 'r, '_, '_>,
    engine: &Engine<'r, Everything>,
    store: &mut crate::store::CommandStore<'m, '_, bstd::io::LentDriver>,
    read: &mut crate::engine_records::EngineRecords<'m>,
    entered: &[Task],
    at_phase: SharedAlloc<'p>,
    heads_snaps: &'l crate::front_load::HeadsSnaps,
    heads_snap_stale: &mut bool,
    heads_lazy: &mut Option<crate::front_load::ScopeRecords<'l>>,
    heads_once: &mut Option<crate::engine_heads_once::HeadsOnce>,
) -> Result<(), CliError>
where
    'd: 'l,
{
    #[cfg(test)]
    stack_probe::at("heads_phase");
    share_names_trees(rq);
    let (cx, frame, alloc, heap, tools, pack_outlines, expansion_cache, env_clock) = (rq.cx, rq.frame, rq.alloc, rq.heap, rq.tools, rq.pack_outlines, rq.expansion_cache, &rq.env.clock);
    let body_tool = tools.of(Name { kind: blaze_drive::Kind::BodyCheck, subject: blaze_ids::ContentId([0; 32]) });
    let handles = crate::engine_bodies::Handles { root: rq.root, env: rq.env, graph: rq.graph, names: rq.names.as_ref().map(crate::engine_names::NamesInputs::ran), outlined: rq.outlined, workers: rq.workers, clock: rq.phases.clock(), board: rq.board, tool: body_tool, scoped: rq.scoped };
    let crate::engine_bodies::BodiesStage { kept, shelf, .. } = &mut *rq.bodies;
    let once = heads_once.get_or_insert_with(|| {
        crate::engine_heads_once::HeadsOnce::new(heap, crate::engine_heads_once::OncePlant::Rule, rq.heads.head_sources)
    });
    if *heads_snap_stale
        && let Some(lazy) = heads_lazy.as_mut()
        && let Some(snapshot_owner) = crate::store::Store::snapshot(&*store)?
    {
        let lazy_snap = heads_snaps.push(snapshot_owner, heap.alloc());
        lazy.advance_snapshot(lazy_snap);
        *heads_snap_stale = false;
    }
    if let (Some(stage), Some(graph)) = (rq.names.as_ref(), rq.graph) {
        if let Some(list) = kept.list(cx, &mut *store, &graph, frame)? {
            let records = store.snapshot_in(heap.shared())?;
            let crates = crate::engine_seeds::crates_in(&list, stage, heap.shared());
            once.find_dependencies(crate::engine_seeds::DependencyFinder::new(records, crates, crate::engine_seeds::tool_of(tools)));
            // Pre-initialize `heads_lazy` with the command-scoped `SharedPackOutlines` so `Heads`
            // and `Bodies` share one singleflight pack-outline cache without touching `engine_heads.rs`.
            if heads_lazy.is_none()
                && let Some(snapshot_owner) = crate::store::Store::snapshot(&*store)?
            {
                let lazy_snap = heads_snaps.push(snapshot_owner, heap.alloc());
                *heads_snap_stale = false;
                *heads_lazy = Some(
                    crate::front_load::ScopeRecords::with_pack_outlines(
                        lazy_snap,
                        blaze_world::crate_list::CrateGraph::len(&list),
                        blaze_own::Share::share(pack_outlines),
                        Some(env_clock),
                        heap,
                    )
                    .with_expansion_cache(blaze_own::Share::share(expansion_cache)),
                );
            }
        }
    }
    rq.heads.run_phase(cx, &mut *store, &mut *read, &handles, kept, shelf, entered, engine.view(), &mut rq.buffers[0], &mut *rq.times, alloc, at_phase, frame, heads_snaps, heads_lazy, once)
}

/// The phase's records to the store, sorted by key, committed before the next phase reads
/// them; each handed payload freed; each producer's mark for the phases after.
#[inline(never)]
#[expect(clippy::too_many_arguments, reason = "put phase handles, each named")]
fn put_phase<'m>(
    rq: &mut Drive<'_, '_, '_, '_, '_>,
    engine: &Engine<'_, Everything>,
    store: &mut crate::store::CommandStore<'m, '_, bstd::io::LentDriver>,
    read: &mut crate::engine_records::EngineRecords<'m>,
    records: &mut RecordKeys<'_>,
    phase: Phase,
    entered: &[Task],
    phase_facts: Option<&crate::engine_bodies::MadeFacts<'_>>,
    mem: &crate::engine_phase_mem::PhaseMem<'_>,
    heads_once: &mut Option<crate::engine_heads_once::HeadsOnce>,
) -> Result<(), CliError> {
    #[cfg(test)]
    stack_probe::at("put_phase");
    let (cx, heap, fresh, outlined, discovered) =(rq.cx, rq.heap, rq.fresh, rq.outlined, rq.discovered);
    // The Bodies stage's records: each entered body's run facts (engine_body_facts.rs), made
    // once into one buffer in the phase's arena before the puts borrow it. Each task's row `out`
    // (the verdict digest, which the facts do not change) and its bytes' range, by the task's
    // place in `entered`; empty in every other stage. A body row that stands is not entered: its
    // record stands too, found by the answer's record map.
    let mut facts_bytes: Vec<u8, blaze_own::Alloc<'_>> = Vec::new_in(mem.alloc());
    let mut facts_at: Vec<(blaze_ids::ContentId, usize, usize), blaze_own::Alloc<'_>> = Vec::new_in(mem.alloc());
    if phase.stage == Stage::Bodies {
        let made = phase_facts.ok_or(EngineCheckError::MissingEntry { task: entered.first().map_or(Name::units(), |task| task.planned.name), table: Table::BodyFacts, key: Name::units() })?;
        for task in entered.iter() {
            let name = task.planned.name;
            let row = engine.view().row(name).ok_or(EngineCheckError::BodyFacts { body: name, why: crate::engine_body_facts::MakeError::NoRow })?;
            let from = facts_bytes.len();
            rq.bodies.write_facts(made, name, &mut facts_bytes).map_err(|why| EngineCheckError::BodyFacts { body: name, why })?;
            facts_at.push((row.out, from, facts_bytes.len()));
        }
    }
    // One a task of the phase: the project's size, so in the phase's arena, gone with it.
    let mut put: Vec<Put<'_>, blaze_own::Alloc<'_>> = Vec::new_in(mem.alloc());
    let mut marks: Vec<(Name, Option<(blaze_drive::Key, blaze_ids::ContentId)>), blaze_own::Alloc<'_>> = Vec::new_in(mem.alloc());
    let names = rq.names.as_ref();
    let (scripts, heads, lints) = (&*rq.scripts, &*rq.heads, &*rq.lints);
    for (index, task) in entered.iter().enumerate() {
        let name = task.planned.name;
        // A file's outline is put whole (its parts, paths and findings): the next request that
        // finds the file unchanged reads it back and never the file (`plan`).
        let listing = match phase.stage {
            Stage::Outlines => outlined.binary_search_by(|one| one.name.cmp(&name)).ok().and_then(|at| outlined[at].made.as_ref().ok()).map(crate::engine_store::Listing::of),
            // A units record is put with its parts as well (the root's: each member's units; a
            // member's: its crate roots' `FileItems`, units.rs `run`): they are the record's
            // facts, and the start's walk from `Name::units()` down to the bodies reads them
            // (run_ids.rs `workspace_of`). Put plain, the record held none, and the walk found no
            // body. The planner reads the layout instead (`units::lay`).
            Stage::Units if name.kind == Kind::Units => discovered.get(name).and_then(|one| one.made.as_ref().ok()).map(crate::engine_store::Listing::of),
            Stage::Heads => heads.result(name).and_then(|one| one.semantic_deps_part.as_ref()).map(|part| crate::engine_store::Listing {
                parts: core::slice::from_ref(part),
                paths: &[],
                path_bytes: &[],
                findings: &[],
                messages: &[],
            }),
            _ => None,
        };
        let names_record = match phase.stage {
            Stage::Names => names.and_then(|stage| {
                let row = stage.results.iter().rev().find(|one| one.name == name)?;
                Some((stage, row.made.as_ref().ok()?))
            }),
            _ => None,
        };
        let found = match phase.stage {
            Stage::Units => discovered.get(name).and_then(|one| one.made.as_ref().ok()).map(|record| (record.out, &record.reads[..], record.payload_bytes())),
            Stage::Outlines => outlined
                .binary_search_by(|one| one.name.cmp(&name))
                .ok()
                .and_then(|at| outlined[at].made.as_ref().ok())
                .map(|record| (record.out, &record.reads[..], record.payload_bytes())),
            Stage::Names => names_record.map(|(_, record)| (record.out, &record.reads[..], record.payload_bytes())),
            Stage::Scripts => scripts.result(name).and_then(|one| one.made.as_ref().ok()).map(|record| (record.out, &record.reads[..], record.payload_bytes())),
            Stage::Heads => heads.result(name).map(|one| (one.out, &one.reads[..], Ok(&one.payload[..]))),
            Stage::Lints => lints.result(name).map(|one| (one.record.out, &one.record.reads[..], one.record.payload_bytes())),
            // A plain record: no reads of its own (its key holds the row's verdict digest and its
            // bytes), its payload the run facts.
            Stage::Bodies => facts_at.get(index).map(|&(out, from, to)| (out, &[][..], Ok(&facts_bytes[from..to]))),
        };
        let Some((out, reads, payload)) = found else {
            records.changes.insert(name, None);
            continue;
        };
        // A payload released by an earlier phase's put is refused, naming the record.
        let payload = payload?;
        // Under its bytes' key (engine_store.rs `record_key`); the units and the outlines under
        // their task keys, which the scripts stage and the outline jobs read them by
        // (engine_scripts.rs `plan`, `outline_one`) and whose bytes their keys' text makes.
        let (key, head) = match names_record {
            Some((stage, _)) => {
                let (key, head) = stage.publication(name)?;
                (key, crate::engine_store::PutHead::Prepared(head))
            }
            None => {
                let key = match phase.stage {
                    Stage::Units | Stage::Outlines => task.key,
                    Stage::Heads => match listing {
                        Some(listed) => crate::engine_store::listed_record_key(task.key, out, reads, listed.parts, payload),
                        None => crate::engine_store::record_key(task.key, out, reads, payload),
                    },
                    _ => crate::engine_store::record_key(task.key, out, reads, payload),
                };
                (key, crate::engine_store::PutHead::Build(listing))
            }
        };
        records.changes.insert(name, Some(key));
        // A body's facts record or a lint's record already held under its key (a file switched
        // away and back: the same verdict, the same bytes; both keyed by their bytes,
        // `record_key`) is found by its key, never put again (rule 77). Only asked of a command
        // that started from a stored answer: a fresh one holds none. Neither stage's mark is
        // read by a later phase (the `marks` loop below), so nothing else is skipped.
        if matches!(phase.stage, Stage::Bodies | Stage::Lints) && !fresh && crate::store::Store::contains(&mut *store, cx, key)? {
            continue;
        }
        marks.push((name, Some((key, out))));
        // A crate's expansion records and D189 sidecars, put after its record (engine_store.rs `put_all`).
        let extras = names_record.map(|(_, record)| &record.extras);
        let sidecars = names_record.map_or(&[][..], |(_, record)| record.sidecars.as_slice());
        put.push(Put { key, name, source: task.planned.source, out, reads, payload, head, extras, sidecars });
        if phase.stage == Stage::Outlines {
            put_resplit_sidecar(cx, store, name, key, rq.resplit_sidecars, &mut *rq.ledger)?;
        }
    }
    // The store borrows the Names workers' headers through the sorted put.
    let mut put_now = crate::engine_store::put_all(cx, &mut *store, &mut put, phase.stage, &mut *rq.ledger, mem.alloc())?;
    drop(put);
    // The head listings this phase made (engine_heads.rs `Listings`), put with its records.
    put_now += rq.heads.put_listings(cx, &mut *store, &mut *rq.ledger, phase.stage)?;
    if phase.stage == Stage::Names && let Some(stage) = rq.names.as_mut() {
        put_now += stage.put_semantic_deps(cx, &mut *store, &mut *rq.ledger, phase.stage)?;
        stage.put_finished();
    }
    // The closed dependency heads frozen this phase, put under their keys (lane H9).
    if phase.stage == Stage::Heads
        && let Some(once) = heads_once.as_mut()
    {
        put_now += once.put_dependencies(cx, &mut *store, &mut *rq.ledger)?;
    }
    rq.puts += put_now;
    // Parallel checkpoints and stage-boundary `store.flush_puts_par(cx)` stage due puts into
    // command-private mapped segments (32 MiB watermark or checkpoint age), freeing large
    // cold-stage `Names` / `Heads` arenas before the next stage allocates; publish in `after_answer`.
    let flush_stage_end = matches!(phase.stage, Stage::Names | Stage::Heads) && !engine.has_pending_stage(phase.stage);
    if put_now > 0 || flush_stage_end {
        {
            let board = rq.board;
            let _flush = board.enter_coordinator(CoordinatorOp::FlushStore, board.now(&rq.env.clock));
            let _cx = cx.span("store: a phase's commit on the command thread (batch copy, layout copy, segment digest, flip, map)");
            if flush_stage_end {
                store.flush_puts_par(cx)?;
            } else {
                store.commit_puts_par(cx)?;
            }
        }
        if phase.stage == Stage::Heads
            && let Some(once) = heads_once.as_mut()
        {
            once.committed(store.snapshot_in(heap.shared())?);
        }
    }
    // Each put record's handed payload freed now it is in the store (rule 51): a result keeps
    // its findings and lines, never its bytes; a later phase reads the store.
    for task in entered.iter() {
        let name = task.planned.name;
        let freed = match phase.stage {
            Stage::Names => rq.names.as_mut()
                .and_then(|stage| stage.results.iter_mut().rev().find(|one| one.name == name))
                .and_then(|one| one.made.as_mut().ok())
                .map_or(0, |record| record.release_handed()),
            Stage::Scripts => rq.scripts.results.iter_mut().find(|one| one.name == name)
                .and_then(|one| one.made.as_mut().ok())
                .map_or(0, |record| record.release_handed()),
            Stage::Heads => rq.heads.release_payload(name),
            Stage::Lints => rq.lints.release_payload(name),
            Stage::Units | Stage::Outlines | Stage::Bodies => 0,
        };
        rq.ledger.released(phase.stage, freed);
    }
    rq.ledger.merged(phase.stage, crate::store::Store::kept(&*store));
    rq.board.merged(phase.stage, rq.ledger.memory.stages[phase.stage.index()]);
    rq.ledger.read(phase.stage, read.counts());
    // What later phases read each entry by (a failed one its driver marked failed).
    for (name, made) in marks.drain(..) {
        match phase.stage {
            Stage::Scripts => {
                rq.scripts.mark(name, made);
                if let Some(stage) = rq.names.as_mut() {
                    stage.mark(name, made);
                }
            }
            Stage::Names => {
                if let Some(stage) = rq.names.as_mut() {
                    stage.mark(name, made);
                }
            }
            Stage::Units | Stage::Outlines | Stage::Heads | Stage::Bodies | Stage::Lints => {}
        }
    }
    drop(marks);
    drop(facts_at);
    drop(facts_bytes);
    Ok(())
}

/// Where each of the command's stages starts on the stack, under test: each stage function
/// marks its entry ([`stack_probe::at`]), keeping the lowest stack address it was entered at, so
/// a test of the check's stack (engine_check_tests.rs `a_whole_check_fits_its_stated_stack`)
/// names how deep each stage began beside the thread's high water. What lies between a stage's
/// depth and the high water is that stage's callees.
#[cfg(test)]
pub(crate) mod stack_probe {
    use core::cell::RefCell;

    /// More stages than the command has: a stage past the last slot is dropped by [`at`].
    const SLOTS: usize = 24;

    // A fixed table, not a vector: `Vec::new_in` is not a const fn on the pinned nightly, and
    // the probe must not allocate on the stack it measures.
    std::thread_local! {
        static ENTERED: RefCell<[(&'static str, usize); SLOTS]> = const { RefCell::new([("", 0); SLOTS]) };
    }

    /// The address of a local of a frame of its own: the stack pointer, near enough.
    #[inline(never)]
    fn here() -> usize {
        let local = 0u8;
        core::hint::black_box(&raw const local).addr()
    }

    /// `stage` was entered here; the lowest entry of each stage is kept.
    pub(crate) fn at(stage: &'static str) {
        let sp = here();
        ENTERED.with_borrow_mut(|entered| match entered.iter_mut().find(|one| one.0 == stage || one.0.is_empty()) {
            Some(one) if one.0.is_empty() => *one = (stage, sp),
            Some(one) => one.1 = one.1.min(sp),
            None => {}
        });
    }

    /// Every stage entered on this thread since the last take, with its lowest entry address.
    pub(crate) fn take() -> std::vec::Vec<(&'static str, usize)> {
        let taken = ENTERED.with_borrow_mut(|entered| core::mem::replace(entered, [("", 0); SLOTS]));
        taken.into_iter().filter(|one| !one.0.is_empty()).collect()
    }
}

#[cfg(test)]
type UndefinedReads = (blaze_own::AVec<'static, (Name, CellId)>, u32, u32);

/// The command tests inspect every read, including reads of standing tasks, and count every
/// head row. Neither observation contributes to the command's findings, status or saved answer.
#[cfg(test)]
fn audit_answer(
    answer: &Answer<'_>,
    scratch: SharedAlloc<'_>,
    alloc: blaze_own::Alloc<'static>,
) -> Result<(UndefinedReads, u32, u32), CliError> {
    let mut undefined = (Vec::new_in(alloc), 0u32, 0u32);
    let mut heads = 0u32;
    let mut lint_rows = 0u32;
    let mut names = SVec::new_in(scratch);
    answer.visit_rows(|name| { names.push(name); Ok(()) }).map_err(EngineError::from)?;
    names.sort_unstable();
    for name in names {
        let row = answer.row_facts(name).map_err(EngineError::from)?.ok_or(EngineCheckError::MissingIndexedRow { name })?;
        if row.phase.stage == Stage::Heads {
            heads = heads.saturating_add(1);
        }
        if row.phase.stage == Stage::Lints {
            lint_rows = lint_rows.saturating_add(1);
        }
        let reads = answer.read_cells(name).map_err(EngineError::from)?.ok_or(EngineCheckError::MissingIndexedRow { name })?;
        for id in reads {
            // An absent cell is observable when its defining task has a row, e.g. an empty
            // impl bucket. A read with neither a value nor a defining row has no such witness.
            if answer.has_cell(&id).map_err(EngineError::from)? || answer.row_facts(id.of).map_err(EngineError::from)?.is_some() {
                continue;
            }
            if id.of.kind == Kind::Signature {
                undefined.2 = undefined.2.saturating_add(1);
            } else {
                undefined.1 = undefined.1.saturating_add(1);
                if undefined.0.len() < 8 {
                    undefined.0.push((name, id));
                }
            }
        }
    }
    Ok((undefined, heads, lint_rows))
}

/// One group of the "entered because" table: the stage, the cause's kind, and the task that
/// defined the moved cell (a read moved; none for the other causes).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub(crate) struct Because {
    pub(crate) stage: Stage,
    pub(crate) cause: &'static str,
    pub(crate) definer: Option<Name>,
    /// The kind of the moved cell (engine_scope_reads.rs `CellKind`; a read moved; none for
    /// the other causes): `whole record` names a coarse read.
    pub(crate) cell: Option<crate::engine_scope_reads::CellKind>,
}

/// How many tasks each [`Because`] entered, the most first, then by the group (rule 25: the
/// order is the data's).
fn entered_because<'a>(causes: &[blaze_engine::Entered], alloc: SharedAlloc<'a>) -> SVec<'a, (Because, u32)> {
    let mut groups: SMap<'_, Because, u32> = SMap::new_in(alloc);
    for one in causes.iter() {
        *groups.entry(because_of(one)).or_insert(0) += 1;
    }
    let mut sorted: SVec<'a, (Because, u32)> = SVec::new_in(alloc);
    sorted.extend(groups.iter().map(|(group, count)| (*group, *count)));
    sorted.sort_unstable_by(|a, b| b.1.cmp(&a.1).then(a.0.cmp(&b.0)));
    sorted
}

/// The group one entered task falls in ([`entered_because`]): one home for the rule, so the
/// profile's tasks under a group line are exactly the group's.
fn because_of(one: &blaze_engine::Entered) -> Because {
    let (definer, cell) = match one.cause {
        blaze_engine::Cause::ReadMoved { read, .. } => (Some(read.of), Some(crate::engine_scope_reads::CellKind::of(&read))),
        _ => (None, None),
    };
    Because { stage: one.phase.stage, cause: one.cause.kind(), definer, cell }
}

/// The most groups the profile lists.
const BECAUSE_SHOWN: usize = 20;

/// The most entered tasks the profile names under one group line (their kind and subject), in
/// the order the engine entered them.
const BECAUSE_TASKS_SHOWN: usize = 3;

/// Stopped by `by` at a scheduling point: the status, each stage's memory and records and the
/// phases so far, to the profile (replaced whole by a rename) and to stderr; the typed stop.
/// When the watcher claimed the stop first (the workers were late), it writes it and ends the
/// process, so this writes nothing.
#[expect(clippy::too_many_arguments, reason = "the stop's edge: each argument one handle of it")]
fn stopped(
    cx: &Cx,
    root: &Dir<ReadWrite>,
    err: &Out,
    board: &crate::engine_status::Board<'_>,
    by: bstd::procs::By,
    ledger: &crate::engine_store::Ledger,
    names: Option<&NamesStage<'_>>,
    phases: &Phases,
    clock: &bstd::clock::Clock,
    frame: &Frame,
) -> Result<CliError, CliError> {
    let now = board.now(clock);
    let error = EngineCheckError::Stopped { by, stage: board.stage(), at_ms: now / 1_000_000 };
    if !board.claim(crate::engine_status::Claim::Driver) {
        return Ok(error.into());
    }
    let mut text = blaze_own::String::new_in(frame);
    // A report: a full frame cuts it short where it stood (as `profile_text`).
    let _ = crate::engine_status::write_status(board, crate::engine_status::Heading::Stopped { by, stuck: false }, now, &mut text);
    crate::engine_memory::profile(ledger, names, &mut text);
    ledger.write(&mut text);
    let _ = write!(text, "{phases}");
    crate::engine_status::put(cx, root, err, text.as_bytes())?;
    Ok(error.into())
}

/// The profile's text: each phase's tasks planned and entered, each stage's entries and how many
/// came out the bytes they had (a wasted entry), the top groups of why tasks were entered, then
/// the command's phases.
fn profile_text<'f>(ran: &[(Phase, u32, u32)], report: &blaze_engine::Report, because: &[(Because, u32)], causes: &[blaze_engine::Entered], outlined: &[Outlined<'_>], phases: &Phases, frame: &'f Frame) -> blaze_own::String<&'f Frame> {
    let mut text = blaze_own::String::new_in(frame);
    // A `fmt::Write` into a frame string fails only when the frame is full; the profile is a
    // report, so a full frame cuts it short where it stood.
    let _ = writeln!(text, "engine phases (stage, wave: planned, entered)");
    for (phase, planned, entered) in ran.iter() {
        let _ = writeln!(text, "  {:?} {:>4}: {planned:>7} {entered:>7}", phase.stage, phase.wave);
    }
    let _ = writeln!(text, "engine stages (entered, of which identical: the same bytes again)");
    for stage in Stage::ALL {
        let count = report.stages[stage.index()];
        if count.entered > 0 {
            let _ = writeln!(text, "  {stage:?}: {:>7} {:>7}", count.entered, count.identical);
        }
    }
    let settle = report.settle;
    let _ = writeln!(text, "finish: owed cells {}, settled {}, saw calls {}, reads compared {}, {} ms", settle.owed, settle.settled, settle.saw_calls, settle.compared, settle.finish_ns / 1_000_000);
    let index = &report.index;
    let _ = writeln!(
        text,
        "index: read edges {}, {} bytes ({} an edge, floor {}), allocations {} (at most {} a phase), runs {}, sorts {}",
        index.edges,
        index.bytes,
        index.bytes_per_edge(),
        blaze_engine::FLOOR_BYTES_PER_EDGE,
        index.allocations,
        index.phase_allocations_max,
        index.runs,
        index.seals
    );
    let _ = writeln!(text, "entered because (stage, cause, the moved cell's task and kind: tasks), top {BECAUSE_SHOWN}");
    for (group, count) in because.iter().take(BECAUSE_SHOWN) {
        let kind = group.cell.map_or("", crate::engine_scope_reads::CellKind::words);
        let _ = match group.definer {
            None => writeln!(text, "  {:?} {}: {count}", group.stage, group.cause),
            // A file's cell by its path, read as the sweep read it; any other task by its name.
            Some(name) => match outlined.binary_search_by(|one| one.name.cmp(&name)).ok().and_then(|at| core::str::from_utf8(&outlined[at].path).ok()) {
                Some(path) => writeln!(text, "  {:?} {} {:?} {path} ({kind}): {count}", group.stage, group.cause, name.kind),
                None => writeln!(text, "  {:?} {} {name:?} ({kind}): {count}", group.stage, group.cause),
            },
        };
        // Which tasks it entered, by kind and subject: the group key holds no entered task, so
        // tests that compare groups are unmoved by this detail.
        for one in causes.iter().filter(|one| because_of(one) == *group).take(BECAUSE_TASKS_SHOWN) {
            let _ = writeln!(text, "      entered {:?} {:?}", one.name.kind, one.name.subject);
        }
    }
    if because.len() > BECAUSE_SHOWN {
        let _ = writeln!(text, "  ({} groups more)", because.len() - BECAUSE_SHOWN);
    }
    let _ = write!(text, "{phases}");
    text
}

fn causal_stage(stage: Stage) -> blaze_causal::StageKind {
    match stage {
        Stage::Units => blaze_causal::StageKind::Units,
        Stage::Scripts => blaze_causal::StageKind::Scripts,
        Stage::Outlines => blaze_causal::StageKind::Outlines,
        Stage::Names => blaze_causal::StageKind::Names,
        Stage::Heads => blaze_causal::StageKind::Heads,
        Stage::Bodies => blaze_causal::StageKind::Bodies,
        Stage::Lints => blaze_causal::StageKind::Lints,
    }
}

fn causal_cause(cause: blaze_engine::Cause) -> blaze_causal::CauseKind {
    match cause {
        blaze_engine::Cause::New => blaze_causal::CauseKind::New,
        blaze_engine::Cause::KeyMoved => blaze_causal::CauseKind::KeyMoved,
        blaze_engine::Cause::ReadMoved { .. } => blaze_causal::CauseKind::ReadMoved,
        blaze_engine::Cause::Owed => blaze_causal::CauseKind::Owed,
        blaze_engine::Cause::Inline => blaze_causal::CauseKind::Inline,
    }
}

fn causal_task_id(name: Name) -> u64 {
    let kind = u64::try_from(name.kind.index()).unwrap_or(0);
    blaze_hash::fold_part(blaze_hash::digest_word(&name.subject.0), kind)
}

fn causal_digest_prefix(id: &blaze_ids::ContentId) -> u64 {
    if *id == blaze_drive::key::ABSENT {
        return 0;
    }
    let b = &id.0;
    u64::from_be_bytes([b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7]])
}

fn crate_from_path(path: &str) -> &str {
    if let Some((prefix, _)) = path.split_once("/src/") {
        prefix.rsplit('/').next().unwrap_or(prefix)
    } else {
        ""
    }
}

#[expect(clippy::too_many_arguments, reason = "causal label resolver across all task kinds")]
fn resolve_causal_label<'a>(
    name: Name,
    planned_files: &[(Name, Name)],
    outlined: &[Outlined<'_>],
    rows: &Rows<'_>,
    world: Option<&crate::names::Names<'_>>,
    bodies: &crate::engine_bodies::BodiesStage<'_>,
    heads: &crate::engine_heads::HeadsStage,
) -> (crate::guarded::Guarded<'a, blaze_own::cap::String>, crate::guarded::Guarded<'a, blaze_own::cap::String>) using alloc: blaze_own::Alloc<'a> {
    let mut label = crate::guarded::guard(blaze_own::cap::String::new(), alloc);
    let mut krate = crate::guarded::guard(blaze_own::cap::String::new(), alloc);

    let outline_path = |file: Name| -> Option<&str> {
        outlined
            .binary_search_by(|one| one.name.cmp(&file))
            .ok()
            .and_then(|at| core::str::from_utf8(&outlined[at].path).ok())
    };
    let file_path = || -> Option<&str> {
        let file = planned_files
            .binary_search_by_key(&name, |(n, _)| *n)
            .ok()
            .map(|at| planned_files[at].1)?;
        outline_path(file)
    };

    match name.kind {
        Kind::FileItems => {
            if let Some(path) = outline_path(name) {
                label.0.push_str(path);
                krate.0.push_str(crate_from_path(path));
            }
        }
        Kind::BodyCheck => {
            let path = file_path();
            if let Some(p) = path {
                krate.0.push_str(crate_from_path(p));
            }
            let mut item = blaze_own::AString::new_in(alloc);
            let has_item = bodies.task_label(name, &mut item) && !item.is_empty();
            match (path, has_item) {
                (Some(p), true) => {
                    if item.as_str().starts_with(p) {
                        label.0.push_str(item.as_str());
                    } else {
                        crate::guarded::format_into(&mut label.0, format_args!("{p}::{}", item.as_str()));
                    }
                }
                (None, true) => label.0.push_str(item.as_str()),
                (Some(p), false) => {
                    crate::guarded::format_into(&mut label.0, format_args!("{p}::body "));
                    for byte in &name.subject.0[..4] {
                        crate::guarded::format_into(&mut label.0, format_args!("{byte:02x}"));
                    }
                }
                (None, false) => {}
            }
        }
        Kind::Signature => {
            let path = file_path();
            if let Some(p) = path {
                krate.0.push_str(crate_from_path(p));
            }
            let mut item = blaze_own::AString::new_in(alloc);
            let has_item = heads.task_label(name, &mut item) && !item.is_empty();
            match (path, has_item) {
                (Some(p), true) => {
                    if item.as_str().starts_with(p) {
                        crate::guarded::format_into(&mut label.0, format_args!("{} (head)", item.as_str()));
                    } else {
                        crate::guarded::format_into(&mut label.0, format_args!("{p}::{} (head)", item.as_str()));
                    }
                }
                (None, true) => {
                    crate::guarded::format_into(&mut label.0, format_args!("{} (head)", item.as_str()));
                }
                (Some(p), false) => {
                    crate::guarded::format_into(&mut label.0, format_args!("{p} (head "));
                    for byte in &name.subject.0[..4] {
                        crate::guarded::format_into(&mut label.0, format_args!("{byte:02x}"));
                    }
                    label.0.push(')');
                }
                (None, false) => {}
            }
        }
        Kind::CrateScope => {
            if let Some((w, at)) = world.and_then(|w| w.crate_at(name.subject).map(|at| (w, at))) {
                let name_str = w.crate_label(at).0;
                crate::guarded::format_into(&mut label.0, format_args!("{name_str} (names)"));
                krate.0.push_str(name_str);
            }
        }
        Kind::ImplBucket => {
            if let Some((w, at)) = world.and_then(|w| w.crate_at(name.subject).map(|at| (w, at))) {
                let name_str = w.crate_label(at).0;
                crate::guarded::format_into(&mut label.0, format_args!("{name_str} (impls)"));
                krate.0.push_str(name_str);
            }
        }
        Kind::MacroModule => {
            if let Some((w, m)) = world.and_then(|w| w.script_module(name.subject).map(|m| (w, m))) {
                let name_str = w.crate_label(m.crate_at).0;
                crate::guarded::format_into(&mut label.0, format_args!("{name_str} (build script module)"));
                krate.0.push_str(name_str);
            }
        }
        Kind::Script => {
            if let Some((w, at)) = world.and_then(|w| w.script_readers(name).next().map(|at| (w, at))) {
                let name_str = w.crate_label(at).0;
                crate::guarded::format_into(&mut label.0, format_args!("{name_str} (build script)"));
                krate.0.push_str(name_str);
            }
        }
        Kind::Units => {
            if let Some(path) = manifest_path(rows, name).and_then(|b| core::str::from_utf8(b).ok()) {
                crate::guarded::format_into(&mut label.0, format_args!("{path} (units)"));
                if let Some((prefix, _)) = path.rsplit_once('/') {
                    krate.0.push_str(prefix.rsplit('/').next().unwrap_or(prefix));
                }
            }
        }
        Kind::UnitGraph => {
            label.0.push_str("unit-graph");
        }
        Kind::Lint => {
            if let Some(p) = file_path() {
                crate::guarded::format_into(&mut label.0, format_args!("{p} (lint)"));
                krate.0.push_str(crate_from_path(p));
            }
        }
        _ => {
            if let Some(p) = outline_path(name) {
                label.0.push_str(p);
                krate.0.push_str(crate_from_path(p));
            } else if let Some((w, at)) = world.and_then(|w| w.script_readers(name).next().map(|at| (w, at))) {
                let name_str = w.crate_label(at).0;
                crate::guarded::format_into(&mut label.0, format_args!("{name_str} (build script)"));
                krate.0.push_str(name_str);
            }
        }
    }

    if label.0.is_empty() {
        crate::guarded::format_into(&mut label.0, format_args!("{} ", name.kind.name()));
        for byte in &name.subject.0[..4] {
            crate::guarded::format_into(&mut label.0, format_args!("{byte:02x}"));
        }
    }

    (label, krate)
}

/// Attributes the latest non-certified run's entered tasks into a causal forest and publishes
/// `<checkout>/.blaze/causal.parquet` atomically using `Compression::HOT`.
#[inline(never)]
#[expect(clippy::too_many_arguments, reason = "causal provenance writer: each argument one stage handle")]
fn write_causal_provenance(
    cx: &Cx,
    root: &Dir<ReadWrite>,
    request_gen: u64,
    wall_ns: u64,
    certified: bool,
    causes: &[blaze_engine::Entered],
    planned: &[Planned],
    outlined: &[Outlined<'_>],
    rows: &Rows<'_>,
    world: Option<&crate::names::Names<'_>>,
    bodies: &crate::engine_bodies::BodiesStage<'_>,
    heads: &crate::engine_heads::HeadsStage,
    phase_times: &[crate::engine_times::PhaseTime],
    frame: &Frame,
) -> Result<(), CliError> {
    let erased = blaze_own::Erased::new(frame);
    let alloc = erased.handle();
    with alloc = alloc {
        let n = causes.len();

        let mut name_to_idx = crate::guarded::Scratch::with_capacity(n);
        for (i, one) in causes.iter().enumerate() {
            let idx = i32::try_from(i).unwrap_or(-1);
            name_to_idx.push((one.name, idx));
        }
        name_to_idx.sort_unstable_by_key(|(name, _)| *name);

        let mut planned_files = crate::guarded::Scratch::with_capacity(planned.len());
        for one in planned.iter() {
            planned_files.push((one.name, one.file));
        }
        planned_files.sort_unstable_by_key(|(name, _)| *name);

        let mut slowest_durs = crate::guarded::Scratch::new();
        let mut phase_avg_durs = crate::guarded::Scratch::with_capacity(phase_times.len());
        for pt in phase_times.iter() {
            let mut slowest_sum = 0u64;
            let mut slowest_cnt = 0u32;
            for &(name, dur) in pt.slowest.iter().flatten() {
                slowest_durs.push((name, dur));
                slowest_sum = slowest_sum.saturating_add(dur);
                slowest_cnt = slowest_cnt.saturating_add(1);
            }
            let rem_cnt = pt.timed.saturating_sub(slowest_cnt);
            let avg = if rem_cnt > 0 {
                pt.cpu.saturating_sub(slowest_sum) / u64::from(rem_cnt)
            } else {
                0
            };
            phase_avg_durs.push((pt.phase, avg));
        }
        slowest_durs.sort_unstable_by_key(|(name, _)| *name);
        phase_avg_durs.sort_unstable_by_key(|(phase, _)| *phase);

        let mut labels = crate::guarded::Scratch::with_capacity(n);
        let mut crate_names = crate::guarded::Scratch::with_capacity(n);
        let mut definer_labels = crate::guarded::Scratch::with_capacity(n);
        let mut cell_kinds = crate::guarded::Scratch::with_capacity(n);
        let mut parent_idxs = crate::guarded::Scratch::with_capacity(n);
        let mut digests = crate::guarded::Scratch::with_capacity(n);
        let mut durs = crate::guarded::Scratch::with_capacity(n);

        for one in causes.iter() {
            let (label, krate) = resolve_causal_label(
                one.name,
                planned_files.as_slice(),
                outlined,
                rows,
                world,
                bodies,
                heads,
            );
            labels.push(label);
            crate_names.push(krate);

            match one.cause {
                blaze_engine::Cause::ReadMoved { read, was, now } => {
                    let parent_idx = name_to_idx
                        .binary_search_by_key(&read.of, |(name, _)| *name)
                        .ok()
                        .map_or(-1, |at| name_to_idx[at].1);
                    parent_idxs.push(parent_idx);
                    let (def_label, _) = resolve_causal_label(
                        read.of,
                        planned_files.as_slice(),
                        outlined,
                        rows,
                        world,
                        bodies,
                        heads,
                    );
                    definer_labels.push(def_label);
                    cell_kinds.push(crate::engine_scope_reads::CellKind::of(&read).words());
                    digests.push((causal_digest_prefix(&was), causal_digest_prefix(&now)));
                }
                _ => {
                    parent_idxs.push(-1);
                    definer_labels.push(crate::guarded::guard(blaze_own::cap::String::new(), alloc));
                    cell_kinds.push("");
                    digests.push((0, 0));
                }
            }

            let dur_ns = if one.dur_ns > 0 {
                one.dur_ns
            } else if let Ok(at) = slowest_durs.binary_search_by_key(&one.name, |(name, _)| *name) {
                slowest_durs[at].1
            } else if let Ok(at) = phase_avg_durs.binary_search_by_key(&one.phase, |(phase, _)| *phase) {
                phase_avg_durs[at].1
            } else {
                0
            };
            durs.push(dur_ns);
        }

        let mut inputs = crate::guarded::Scratch::with_capacity(n);
        for i in 0..n {
            let one = &causes[i];
            inputs.push(blaze_causal::TaskInput {
                task_id: causal_task_id(one.name),
                label: labels[i].0.as_str(),
                crate_name: crate_names[i].0.as_str(),
                stage: causal_stage(one.phase.stage),
                wave: u32::from(one.phase.wave),
                cause_kind: causal_cause(one.cause),
                parent_idx: parent_idxs[i],
                definer_label: definer_labels[i].0.as_str(),
                cell_kind: cell_kinds[i],
                was_digest: digests[i].0,
                now_digest: digests[i].1,
                identical: one.identical,
                cells_moved: one.cells_moved,
                start_ns: 0,
                dur_ns: durs[i],
                worker_id: 0,
                failed: one.failed,
            });
        }

        let graph = blaze_causal::attribute_causal_forest(inputs.as_slice(), alloc);
        let meta = blaze_causal::CausalMeta::new(
            request_gen,
            wall_ns,
            u32::try_from(n).unwrap_or(u32::MAX),
            certified,
        );
        let bytes = blaze_causal::write_causal_parquet(&graph, &meta, alloc)
            .map_err(EngineCheckError::Causal)?;
        root.publish(
            cx,
            &Path::new(CAUSAL)?,
            bstd::fs::Content::bytes(bytes.as_slice()),
            bstd::fs::Durable::No,
        )?;
        Ok(())
    }
}

/// A `Units` task's result: the record the planner made, published (its reads are its fetches,
/// each a cell of an earlier wave), or its failure.
fn publish<'a>(discovered: &crate::engine_units::Discovered<'_>, task: &Task, alloc: SharedAlloc<'a>) -> Done<'a> {
    let Some(Ok(record)) = discovered.get(task.planned.name).map(|one| one.made.as_ref()) else {
        return crate::engine_tasks::failed(task, alloc);
    };
    let mut defines = SVec::new_in(alloc);
    defines.push((WHOLE, record.out));
    // The graph's crate cells (D187, engine_units.rs `crate_cells`): a settled crate's reader
    // reads its own crate's cell, so a lock bump of one dependency wakes only its readers. An
    // unreadable payload is the task's failure, never a graph without its cells (rule 3).
    if task.planned.name == Name::unit_graph() {
        let cells = record.payload_bytes().ok().map(|payload| crate::engine_units::crate_cells(payload, record.out, &mut defines));
        if !matches!(cells, Some(Ok(()))) {
            return crate::engine_tasks::failed(task, alloc);
        }
        defines.sort_unstable_by_key(|(cell, _)| *cell);
    }
    let mut reads: SVec<'a, (CellId, blaze_ids::ContentId)> = SVec::new_in(alloc);
    for (name, digest) in record.reads.iter() {
        reads.push((CellId { of: *name, cell: WHOLE }, *digest));
    }
    reads.sort_unstable_by_key(|(id, _)| *id);
    reads.dedup_by_key(|(id, _)| *id);
    Done { name: task.planned.name, key: task.key, out: record.out, defines, reads, findings: u32::try_from(record.findings.len()).unwrap_or(u32::MAX), failed: false }
}

/// The command's status from what was printed, as main.rs `close`: an error or a failure is 1;
/// items not checked 4; a stage not run, or a row's findings not printed, 3. The certificate and
/// a request that enters tasks take it from the same lines, so they exit alike.
/// The outcome is a function of the findings' tally (blaze_report::query `outcome`, D164); this
/// only maps it onto the exit statuses.
pub(crate) fn status_of(tally: &crate::engine_lines::Tally, unprinted: u32, shown: &print::Shown<'_>, partial: bool) -> Status {
    let counts = Counts {
        errors: u64::from(shown.counts.errors),
        failures: u64::from(shown.counts.failures) + u64::from(tally.failures),
        unchecked: u64::from(tally.unchecked) + u64::from(tally.heads),
    };
    match outcome(&counts, partial || unprinted > 0) {
        Outcome::Failed => Status::FAILED,
        Outcome::ItemsNotChecked => crate::UNCHECKED_ITEMS,
        Outcome::Incomplete => crate::INCOMPLETE,
        Outcome::Ok => Status::OK,
    }
}

/// A file the walk reached and has not outlined: its `FileItems` name, the slot its part named,
/// whether a `mod x;` named it (its file is at `x.rs` or `x/mod.rs`), and its edition byte.
struct Want<'h> {
    name: Name,
    slot: &'h [u8],
    module: bool,
    edition: u8,
    /// The root file of the crate target whose module tree reached it first.
    root: Name,
    /// Its place's found flags ([`PLACE_FOUND`]): a found file's, the units whose names read it
    /// (the walk took it from the last answer's place, [`plan`]), kept until the names say again
    /// ([`serve_found`]); 0 for a file a part names, a found file's parts too (each unit's reach
    /// walks them from the found file under its cuts, engine_body_plan.rs `reached_under`).
    found: u8,
    /// Whether this file belongs only to a non-member checkout path package (`PLACE_EXTERNAL`):
    /// outlined for `CrateScope` and tracked in the sweep leaf table, never linted or checked as
    /// a workspace member's bodies or heads.
    external: bool,
    #[cfg(test)]
    text_only_outline: bool,
}

struct SkippedTarget {
    root: Name,
    files: u32,
}

struct Skipped<'h> {
    files: SVec<'h, Name>,
    /// Files belonging exclusively to non-member checkout path packages (`PLACE_EXTERNAL`),
    /// sorted: outlined for `CrateScope` and sweep invalidation, never planned for bodies, heads
    /// or lints.
    external: SVec<'h, Name>,
    /// The targets the walk found skipped, each note made now ([`lines_of`]); empty on the
    /// ready path, which walks nothing.
    targets: SVec<'h, SkippedTarget>,
    /// The ready path's: each skipped target's note carried from the last lines record (its
    /// `FileItems` block's Told entries), as the phase path would make it again: no layout row
    /// moved, so the same targets skip the same files ([`ready_setup`] checks each is there).
    carried: bool,
}

impl Want<'_> {
    fn outline_source(&self, source_with_edition: blaze_ids::ContentId, flags: u8) -> blaze_ids::ContentId {
        #[cfg(test)]
        if self.text_only_outline {
            return source_with_edition;
        }
        crate::engine_tasks::outline_source(source_with_edition, flags, self.external)
    }
}

#[cfg(test)]
std::thread_local! {
    static TEXT_ONLY_OUTLINE: core::cell::Cell<bool> = const { core::cell::Cell::new(false) };
}

/// Plant the old source for a request's file wants, including those sent to workers.
#[cfg(test)]
pub(crate) fn with_text_only_outlines<R>(run: impl FnOnce() -> R) -> R {
    struct Restore(bool);
    impl Drop for Restore {
        fn drop(&mut self) {
            TEXT_ONLY_OUTLINE.set(self.0);
        }
    }
    let _restore = Restore(TEXT_ONLY_OUTLINE.replace(true));
    run()
}

#[cfg(test)]
std::thread_local! {
    static WITHOUT_FOUND_SERVE: core::cell::Cell<bool> = const { core::cell::Cell::new(false) };
    static FOUND_CAP_PLANT: core::cell::Cell<Option<usize>> = const { core::cell::Cell::new(None) };
    static SKIP_MAP_ALL_BEFORE_PLAN: core::cell::Cell<bool> = const { core::cell::Cell::new(false) };
    static PLAN_DELAY_BEFORE_LAYOUT: core::cell::Cell<Option<core::time::Duration>> = const { core::cell::Cell::new(None) };
    static SKIP_MAP_ALL_BEFORE_SWEEP: core::cell::Cell<bool> = const { core::cell::Cell::new(false) };
    static SWEEP_DELAY_BEFORE_FOLLOW: core::cell::Cell<Option<core::time::Duration>> = const { core::cell::Cell::new(None) };
}

/// Plant the pre-fix bug where `checking` skips `Store::map_all` past the certificate fast paths
/// (so a cold check with `last.is_none()` never maps segments before `layout`/`plan`).
#[cfg(test)]
pub(crate) fn with_skip_map_all_before_plan<R>(run: impl FnOnce() -> R) -> R {
    struct Restore(bool);
    impl Drop for Restore {
        fn drop(&mut self) {
            SKIP_MAP_ALL_BEFORE_PLAN.set(self.0);
        }
    }
    let _restore = Restore(SKIP_MAP_ALL_BEFORE_PLAN.replace(true));
    run()
}

/// Advance the check's clock by `delay` right before `units::lay` in phase setup to simulate a
/// large workspace whose `layout` + `plan` exceeds `blaze_cas::plain::GRACE_NS`.
#[cfg(test)]
pub(crate) fn with_plan_delay_before_layout<R>(delay: core::time::Duration, run: impl FnOnce() -> R) -> R {
    struct Restore(Option<core::time::Duration>);
    impl Drop for Restore {
        fn drop(&mut self) {
            PLAN_DELAY_BEFORE_LAYOUT.set(self.0);
        }
    }
    let _restore = Restore(PLAN_DELAY_BEFORE_LAYOUT.replace(Some(delay)));
    run()
}

/// Plant the Round-1 bug where `checking` defers `Store::map_all` until after the pre-certificate
/// sweep (`follow_served_with_sdk`) instead of mapping before an I/O-bearing sweep.
#[cfg(test)]
pub(crate) fn with_skip_map_all_before_sweep<R>(run: impl FnOnce() -> R) -> R {
    struct Restore(bool);
    impl Drop for Restore {
        fn drop(&mut self) {
            SKIP_MAP_ALL_BEFORE_SWEEP.set(self.0);
        }
    }
    let _restore = Restore(SKIP_MAP_ALL_BEFORE_SWEEP.replace(true));
    run()
}

/// Advance the check's clock by `delay` during the pre-certificate sweep (`follow_served_with_sdk`)
/// to simulate a large edited or cross-checkout sweep exceeding `blaze_cas::plain::GRACE_NS`.
#[cfg(test)]
pub(crate) fn with_sweep_delay_before_follow<R>(delay: core::time::Duration, run: impl FnOnce() -> R) -> R {
    struct Restore(Option<core::time::Duration>);
    impl Drop for Restore {
        fn drop(&mut self) {
            SWEEP_DELAY_BEFORE_FOLLOW.set(self.0);
        }
    }
    let _restore = Restore(SWEEP_DELAY_BEFORE_FOLLOW.replace(Some(delay)));
    run()
}

/// The most files one crate's names may find in one request (rule 18), each outlined on its
/// names worker and filed after the names ([`serve_found`]): the bound is a crate's module and
/// data files a macro names, so a crate's own file count, not a re-run count (the engine's
/// `NEEDS_CAP` bounds one task's cells per run, and a task past it runs again: a found file is
/// served in the run that read it, never again). Past it, [`EngineCheckError::FoundTooMany`]
/// names the crate and the count.
pub(crate) const FOUND_CAP: usize = 4096;

/// Run `run` with the found cap at `cap` (a test's: the cap's refusal with a few files, never
/// [`FOUND_CAP`] of them). Each request reads it when it starts ([`OutlinePlants::now`]).
#[cfg(test)]
pub(crate) fn with_found_cap<R>(cap: usize, run: impl FnOnce() -> R) -> R {
    struct Restore(Option<usize>);
    impl Drop for Restore {
        fn drop(&mut self) {
            FOUND_CAP_PLANT.set(self.0);
        }
    }
    let _restore = Restore(FOUND_CAP_PLANT.replace(Some(cap)));
    run()
}

/// Plant the names before they were served the files they find (D161): a crate's names that
/// read a file no outline holds stop by [`EngineCheckError::UnseenFile`], as before this piece
/// (the control that removes the cause, rule 23, engine_found_files_tests.rs).
#[cfg(test)]
pub(crate) fn without_found_serve<R>(run: impl FnOnce() -> R) -> R {
    struct Restore(bool);
    impl Drop for Restore {
        fn drop(&mut self) {
            WITHOUT_FOUND_SERVE.set(self.0);
        }
    }
    let _restore = Restore(WITHOUT_FOUND_SERVE.replace(true));
    run()
}

/// A test's plants for the outlines a names worker makes of the files its crate found
/// ([`outline_found`]): read on the command's thread when the request starts, since the worker's
/// thread has its own (each [`Want`] carries them the same way); and the rule set the request
/// lints with, for which such an outline lists its lint units as the walk's do ([`outline_one`]).
#[derive(Clone, Copy)]
pub(crate) struct OutlinePlants {
    lints: Option<blaze_lint::RuleSet>,
    #[cfg(test)]
    text_only_outline: bool,
    #[cfg(test)]
    without_found_serve: bool,
    /// The most files one crate's names may find ([`FOUND_CAP`]; a test's [`with_found_cap`]).
    found_cap: usize,
}

impl OutlinePlants {
    pub(crate) fn now(lints: Option<blaze_lint::RuleSet>) -> OutlinePlants {
        #[cfg(test)]
        let found_cap = FOUND_CAP_PLANT.get().unwrap_or(FOUND_CAP);
        #[cfg(not(test))]
        let found_cap = FOUND_CAP;
        OutlinePlants {
            lints,
            #[cfg(test)]
            text_only_outline: TEXT_ONLY_OUTLINE.get(),
            #[cfg(test)]
            without_found_serve: WITHOUT_FOUND_SERVE.get(),
            found_cap,
        }
    }

    /// The most files one crate's names may find this request ([`FOUND_CAP`]).
    pub(crate) fn found_cap(self) -> usize {
        self.found_cap
    }

    /// Whether a crate's names are served the files they find ([`without_found_serve`]).
    pub(crate) fn serves(self) -> bool {
        #[cfg(test)]
        {
            !self.without_found_serve
        }
        #[cfg(not(test))]
        {
            true
        }
    }
}

/// Every file of the members' crates, outlined, sorted by name: found forward from the crate
/// roots, a wave at a time, each wave's files outlined at once on the workers.
///
/// A file the sweep proved unchanged (its slot in [`Kept::slots`], so no stat and no read here)
/// whose stored `Outlines` row stands by today's source is not read: its outline is read back
/// from the record its row names ([`crate::engine_store::outline_from`]). Every other file is
/// probed (unless the sweep found it) and outlined on the workers.
///
/// Then the FOUND FILES (D161): each of `found_last` (the last answer's places with a found flag,
/// [`PLACE_FOUND`]) the walk from the roots did not reach is walked from as a root is, at the
/// slot the sweep followed it at, with its place's flags; what it reaches takes them too. The
/// names say after their stages whether each is still read ([`serve_found`]). One whose slot the
/// Result of [`try_read_back_units_without_layout`]: standing `Discovered`, layout leaf rows, and
/// `Cargo.lock` + member dirs (always read so `Names::of_list` always holds a `Maker`).
struct StandingUnitsReadBack<'f> {
    discovered: crate::engine_units::Discovered<'f>,
    rows: Rows<'f>,
    lock: crate::fetch::Lockfile<'f>,
    members: Vec<crate::graph::CheckoutDir, &'f Frame>,
}

/// Longest present manifest directory in `manifest_dirs` (`""` for root `"Cargo.toml"`, or
/// `"<dir>"` for `"<dir>/Cargo.toml"`) that is a path-segment prefix of checkout-relative
/// `rel_root`. Used by [`try_read_back_units_without_layout`] to reconstruct `PathKind::External`
/// checkout path package directories without re-running `units::lay`.
fn manifest_dir_for<'a>(manifest_dirs: &[&'a str], rel_root: &str) -> Option<&'a str> {
    let mut best: Option<&'a str> = None;
    for &dir in manifest_dirs {
        let matches = if dir.is_empty() {
            true
        } else {
            rel_root
                .strip_prefix(dir)
                .is_some_and(|rest| rest.starts_with('/'))
        };
        if matches && best.is_none_or(|prev| dir.len() > prev.len()) {
            best = Some(dir);
        }
    }
    best
}

/// Short-circuits `crate::units::lay(...)` (`144 ms / 4,658 stats -> < 1 ms`) whenever `stood`
/// proves no layout row moved (`Cargo.toml`, `Cargo.lock`, `.cargo/config.toml`, `blaze.lock`,
/// member dirs, pre-graph macro/script files), `toolchain` and `rustflags` match in O(1), and
/// every `Units` / `UnitGraph` / `Fetch` row in `stored.root.units` verifies cleanly under the
/// current `tools`. Handles both whole and scoped checks as well as workspaces with non-member
/// checkout path dependencies (`PathKind::External`, e.g. `vendor/*`) alongside proc-macros or
/// build scripts. Returns `Ok(None)` to fall back to full `units::lay` whenever any precondition
/// does not hold.
#[expect(clippy::too_many_arguments, reason = "standing units read-back edge bypassing full workspace layout walk")]
fn try_read_back_units_without_layout<'f, 's, 'r, 'q>(
    cx: &Cx,
    root: &Dir<ReadWrite>,
    opened: &crate::store::Opened,
    store: &mut dyn crate::store::Store<'_>,
    toolchain: blaze_toolchain::ToolchainId,
    tools: blaze_engine::Tools,
    check_scope: CheckScope<'_>,
    followed: &sweep::Followed<'_>,
    last_root: &blaze_engine::pages::Root<'_>,
    last_lines: &crate::engine_lines::Last<'_, '_>,
    stored: &crate::engine_answer::Stored<'s>,
    record_keys: &RecordKeys<'r>,
    env: &FetchEnv<'_>,
    request: SharedAlloc<'q>,
    frame: &'f Frame,
) -> Result<Option<StandingUnitsReadBack<'f>>, CliError> {
    #[cfg(test)]
    if crate::engine_units::PLAN_PLANT.with(core::cell::Cell::get) != crate::engine_units::PlanPlant::Built {
        return Ok(None);
    }
    if env.rustflags.encoded.is_some()
        || env.rustflags.plain.is_some()
        || env.rustflags.build.is_some()
        || env.rustflags.target.is_some()
    {
        return Ok(None);
    }
    // O(1) toolchain root check: if this toolchain has never been kept in the store, fall back.
    if opened
        .lent
        .root_named(crate::store::roots::RootName::toolchain(toolchain).as_str())
        .is_none()
    {
        return Ok(None);
    }
    if stored.root.units.is_empty() {
        return Ok(None);
    }

    // Reconstruct standing layout rows directly from `followed.now` (0 directory walks, 0 stats).
    // Excludes `Slot`, `by_script`, `DepProbes`, and `POST_GRAPH_MACRO` rows (each appended at
    // its own stage, matching `units::lay` + `sweep::units_source`). Also collects present
    // manifest directories for reconstructing `PathKind::External` checkout dirs below.
    let mut standing_rows = Rows::new_in(frame);
    let mut manifest_dirs: Vec<&'f str, &'f Frame> = Vec::new_in(frame);
    let mut cargo_lock_path: Option<&'f str> = None;
    let mut has_home_listing = false;
    for leaf in followed.now.rows.iter() {
        let path = followed.now.path(leaf);
        if leaf.kind == sweep::LeafKind::Manifest && !leaf.absent() {
            if path == "Cargo.lock" || path.ends_with("/Cargo.lock") {
                cargo_lock_path = Some(frame.alloc_str(path));
            } else if path == "Cargo.toml" {
                manifest_dirs.push("");
            } else if let Some(dir) = path.strip_suffix("/Cargo.toml") {
                manifest_dirs.push(frame.alloc_str(dir));
            }
        }
        if leaf.kind == sweep::LeafKind::HomeListing {
            has_home_listing = true;
        }
        if leaf.kind.by_script()
            || leaf.kind == sweep::LeafKind::Slot
            || leaf.kind == sweep::LeafKind::DepProbes
            || leaf.post_graph_macro()
        {
            continue;
        }
        standing_rows.push(leaf.kind, leaf.flags, path, leaf.stamp, leaf.id);
    }
    let units_with_home = sweep::units_source(
        standing_rows.rows.iter().map(|leaf| (standing_rows.path(leaf), leaf)),
        frame,
    );
    // When a `MacroModule` failed on the prior cold run, `checking` appended `HomeListing` rows
    // AFTER `drive()` while the stored `Units` rows were keyed without `HomeListing`. Under
    // `Stood`, every `HomeListing` leaf is already proved unchanged, so all `Kind::Units` rows
    // match either `units_with_home` or `units_without_home` consistently.
    let units_without_home = has_home_listing.then(|| {
        sweep::units_source(
            standing_rows
                .rows
                .iter()
                .filter(|leaf| leaf.kind != sweep::LeafKind::HomeListing)
                .map(|leaf| (standing_rows.path(leaf), leaf)),
            frame,
        )
    });

    let cx = cx.span(crate::engine_units::UNITS_STAGE_SPAN);
    let alloc = env.heap.alloc();
    let mut records: Vec<crate::engine_units::Published<'f>, &'f Frame> = Vec::with_capacity_in(stored.root.units.len(), frame);
    let mut units_read = 0u32;
    let mut saw_root_units = false;
    let mut chosen_units: Option<blaze_ids::ContentId> = None;
    let mut graph_info: Option<(blaze_ids::ContentId, blaze_ids::ContentId, Vec<(Name, blaze_ids::ContentId), &'f Frame>)> = None;
    let mut fetches: Vec<(Name, blaze_ids::ContentId), &Frame> = Vec::new_in(frame);

    for &name in stored.root.units.iter() {
        units_read = units_read.saturating_add(1);
        let Some(row) = stored.planner_row(name, request).map_err(crate::engine_answer::page_error)? else {
            return Err(EngineCheckError::MissingIndexedRow { name }.into());
        };
        if row.failed || row.phase.stage != Stage::Units {
            return Ok(None);
        }
        match name.kind {
            Kind::Units => {
                let matched = match chosen_units {
                    Some(u) => (row.key == tools.key(name, &u)).then_some(u),
                    None if row.key == tools.key(name, &units_with_home) => Some(units_with_home),
                    None => units_without_home.filter(|u| row.key == tools.key(name, u)),
                };
                let Some(units) = matched else {
                    return Ok(None);
                };
                chosen_units = Some(units);
                if name == Name::units() {
                    saw_root_units = true;
                }
                let mut rec = crate::work::Made::new_in(name, frame);
                rec.out = row.out;
                records.push(crate::engine_units::Published { name, source: units, wave: 0, made: Ok(rec) });
            }
            Kind::UnitGraph => {
                if name != Name::unit_graph() || row.key != tools.key(name, &row.source) {
                    return Ok(None);
                }
                let mut reads: Vec<(Name, blaze_ids::ContentId), &'f Frame> = Vec::with_capacity_in(row.reads.len(), frame);
                reads.extend(row.reads.iter().map(|(id, out)| (id.of, *out)));
                graph_info = Some((row.source, row.out, reads));
            }
            Kind::Fetch => {
                if row.key != tools.key(name, &name.subject) {
                    return Ok(None);
                }
                if row.out == name.subject {
                    fetches.push((name, name.subject));
                } else if cfg!(feature = "fetch") {
                    fetches.push((name, row.out));
                } else {
                    return Ok(None);
                }
            }
            _ => return Ok(None),
        }
    }
    if !saw_root_units {
        return Ok(None);
    }
    let Some((graph_source, graph_out, graph_reads)) = graph_info else {
        return Ok(None);
    };
    let graph_name = Name::unit_graph();
    let Some(graph_record) = record_keys.get(graph_name)? else {
        return Ok(None);
    };
    let (view, sections) = match crate::engine_units::stored_graph_at(&cx, store, graph_record)? {
        Ok(found) => found,
        Err(_) => return Ok(None),
    };
    if view.out != graph_out || sections.list.is_empty() {
        return Ok(None);
    }
    let Ok(list_view) = blaze_world::crate_list::CrateList::open(sections.list) else {
        return Ok(None);
    };

    // Synthetic test safeguard: if a test passes a non-PINNED custom toolchain ID, verify its
    // manifest packs match `CrateList`'s toolchain trees in O(1) before bypassing `units::lay`.
    #[cfg(test)]
    if toolchain != blaze_toolchain::PINNED {
        let hex_bytes = crate::fetch::key_hex(&blaze_ids::ContentId(toolchain.0));
        let Ok(hex) = core::str::from_utf8(&hex_bytes) else { return Ok(None) };
        let manifest_rel = bstd::mem::format_in!(frame, "{}/{hex}", blaze_paths::home::names::TOOLCHAIN);
        let Ok(manifest_path) = Path::new(manifest_rel.as_str()) else { return Ok(None) };
        let mut buf = bstd::mem::Bytes::new_in(frame, "standing toolchain verify");
        if opened.home.dir().read_all(&cx, &manifest_path, &mut buf).is_err() {
            return Ok(None);
        }
        let Ok(tc_view) = blaze_toolchain::ToolchainView::open(buf.as_slice(), toolchain) else {
            return Ok(None);
        };
        let mut matched_any = false;
        for k in 0..list_view.trees() {
            if let Some(tree) = list_view.tree(k)
                && let blaze_world::PackOrigin::Shelf { digest: pack } = tree.origin
            {
                if !tc_view.crates().any(|c| c.pack == pack) {
                    return Ok(None);
                }
                matched_any = true;
            }
        }
        if !matched_any && tc_view.crates().next().is_some() {
            return Ok(None);
        }
    }

    // Verify every in-scope checkout crate root has a `FilePlace` in `last_root.places` (for
    // edition) and every skipped target root has a `Told` note in `last_lines`.
    let scoped_check = ScopedUnits::of(check_scope, &list_view, alloc);
    let mut listed: blaze_own::BTreeSet<Name, &Frame> = blaze_own::BTreeSet::new_in(frame);
    for r in 0..list_view.len() {
        if let Some(file_path) = list_view.root(r).strip_prefix("/0/") {
            let file = Name::file(file_path.as_bytes());
            if scoped_check.as_ref().is_none_or(|s| s.allows(r)) && !last_root.places.contains_key(&file) {
                return Ok(None);
            }
            listed.insert(file);
        }
    }
    for (&file, place) in last_root.places.iter() {
        if place.unit == file && !listed.contains(&file) {
            let noted = match last_lines.block(file) {
                Some(block) => crate::engine_lines::has_told(block).map_err(EngineCheckError::Lines)?,
                None => false,
            };
            if !noted {
                return Ok(None);
            }
        }
    }

    // Always read ONLY `Cargo.lock` (1 file read, 0 `Cargo.toml` reads, 0 directory walks) so
    // `Names::of_list` ALWAYS receives a `Maker` (required whenever any `CrateScope` / `NamesTask`
    // runs on the `Phases` path, else `WorldWhy::NoMaker`), and `emit_proc_macro_lock_files`,
    // `script_closure_digests`, and `handles.side` work identically without `units::lay`.
    // Workspaces without a checkout `Cargo.lock` (e.g. member-only workspaces synthesized via
    // `graph::members_lock`) return `Ok(None)` so `units::lay` builds their in-memory lock cleanly.
    let Some(lock_path) = cargo_lock_path else {
        return Ok(None);
    };
    let mut lock_bytes = bstd::mem::Bytes::new_in(frame, "standing Cargo.lock");
    if root.read_all(&cx, &Path::new(lock_path)?, &mut lock_bytes).is_err() {
        return Ok(None);
    }
    let lock_slice = frame.alloc_slice_copy(lock_bytes.as_slice());
    let Ok(lockfile) = crate::fetch::Lockfile::read(lock_slice, env.heap, frame) else {
        return Ok(None);
    };
    let mut member_dirs: Vec<crate::graph::CheckoutDir, &'f Frame> = Vec::new_in(frame);
    for r in 0..list_view.len() {
        let Some(rel_root) = list_view.root(r).strip_prefix("/0/") else {
            continue;
        };
        let (dir, kind) = if list_view.member(r) {
            match list_view.env_facts(r).seen {
                blaze_scope::crate_env::SeenRoot::Member { dir } => (dir, blaze_world::PathKind::Member),
                _ => return Ok(None),
            }
        } else {
            let Some(ext_dir) = manifest_dir_for(manifest_dirs.as_slice(), rel_root) else {
                return Ok(None);
            };
            (ext_dir, blaze_world::PathKind::External)
        };
        let pkg_name = list_view.package(r);
        let pkg_ver = list_view.version(r);
        let mut matched_id: Option<blaze_manifest::lock::LockId> = None;
        for id in lockfile.lock.named(pkg_name) {
            let lp = lockfile.lock.package(id);
            if lp.source != blaze_manifest::lock::LockSource::Path {
                continue;
            }
            let ver_text = bstd::mem::format_in!(frame, "{}", lp.version);
            if ver_text.as_str() == pkg_ver {
                if matched_id.is_some() {
                    return Ok(None);
                }
                matched_id = Some(id);
            }
        }
        let Some(lock_id) = matched_id else {
            return Ok(None);
        };
        if !member_dirs.iter().any(|m| m.id == lock_id) {
            member_dirs.push(crate::graph::CheckoutDir {
                id: lock_id,
                dir: blaze_own::String::from_str_in(dir, alloc),
                kind,
            });
        }
    }

    let made = {
        let _cx = cx.span("names: the crate list read back");
        let mut held = Vec::with_capacity_in(sections.list.len(), alloc);
        held.extend_from_slice(sections.list);
        let held: &'static [u8] = held.leak_static();
        let maker = crate::names::Maker::new(
            graph_record,
            view.out,
            lockfile.lock,
            member_dirs.as_slice(),
            frame,
        );
        match crate::names::Names::of_list(held, Some(maker), alloc) {
            Ok(made) => made,
            Err(_) => return Ok(None),
        }
    };
    let macro_parts = crate::macros::parts_of_subjects(graph_source, made.list().macros().map(blaze_ids::ContentId), frame);
    crate::names::tell_public(store, &made);
    for (fetch, out) in fetches.iter() {
        let mut record = crate::work::Made::new_in(*fetch, frame);
        record.out = *out;
        records.push(crate::engine_units::Published { name: *fetch, source: fetch.subject, wave: 0, made: Ok(record) });
    }
    let mut record = crate::work::Made::new_in(graph_name, frame);
    record.out = view.out;
    record.reads.extend(graph_reads.iter().copied());
    record.parts.extend(macro_parts.iter().map(|(name, source)| blaze_drive::Part { name: *name, locate: Locate::Source(*source), place: 0 }));
    record.payload.extend_from_slice(view.payload);
    records.push(crate::engine_units::Published { name: graph_name, source: graph_source, wave: 1, made: Ok(record) });
    records.sort_unstable_by(|a, b| a.name.cmp(&b.name));

    let discovered = crate::engine_units::Discovered {
        published: records,
        names: Some(made),
        units: crate::engine_units::Units { read_back: 1, discovered: 0, fetches_run: 0 },
        cause: crate::engine_units::UnitsCause::ReadBack,
        plan: crate::engine_units::PlanRows {
            units_read,
            units_total: u32::try_from(stored.root.units.len()).unwrap_or(u32::MAX),
            stood: true,
            ..crate::engine_units::PlanRows::default()
        },
        owed: Vec::new_in(frame),
    };
    Ok(Some(StandingUnitsReadBack {
        discovered,
        rows: standing_rows,
        lock: lockfile,
        members: member_dirs,
    }))
}

/// sweep did not follow is not walked: its rows go with the last answer's plan of it, and a
/// names task that still reads it finds it again.
/// Fast path for `UnitsCause::ReadBack` that validates standing `Units`, `UnitGraph`, and
/// `Fetch` rows directly from `stored` and opens the sealed crate list BEFORE running
/// `dev_profile_panic`, `target_of` (×2), or `Graph::of`. Returns `Ok(None)` to
/// fall through to full graph construction + `engine_units::discover` whenever any precondition
/// or standing check does not hold.
#[expect(clippy::too_many_arguments, reason = "units read-back fast-path edge taking layout, store, and stored answer")]
fn try_read_back_units_without_graph<'f, 's, 'r, 'q>(
    cx: &Cx,
    store: &mut dyn crate::store::Store<'_>,
    laid: &crate::units::Laid<'f>,
    units: blaze_ids::ContentId,
    tools: blaze_engine::Tools,
    stored: &crate::engine_answer::Stored<'s>,
    record_keys: &RecordKeys<'r>,
    env: &FetchEnv<'_>,
    request: SharedAlloc<'q>,
    frame: &'f Frame,
) -> Result<Option<crate::engine_units::Discovered<'f>>, CliError> {
    #[cfg(test)]
    if crate::engine_units::PLAN_PLANT.with(core::cell::Cell::get) != crate::engine_units::PlanPlant::Built {
        return Ok(None);
    }
    if env.rustflags.encoded.is_some()
        || env.rustflags.plain.is_some()
        || env.rustflags.build.is_some()
        || env.rustflags.target.is_some()
    {
        return Ok(None);
    }
    let (Some(lockfile), Some(parts)) = (laid.lock.as_ref(), laid.parts.as_ref()) else {
        return Ok(None);
    };
    if stored.root.units.is_empty() {
        return Ok(None);
    }
    let cx = cx.span(crate::engine_units::UNITS_STAGE_SPAN);
    let alloc = env.heap.alloc();
    let mut records: Vec<crate::engine_units::Published<'f>, &'f Frame> = Vec::new_in(frame);
    let mut unit_names: Vec<Name, &Frame> = Vec::new_in(frame);
    unit_names.push(Name::units());
    unit_names.extend(laid.members.iter().map(|(name, _)| *name));
    let mut units_read = 0u32;
    for name in unit_names.iter() {
        let task = crate::engine_units::drive_task(*name, tools.key(*name, &units), units, Vec::new_in(alloc), Vec::new_in(alloc), alloc);
        let did = crate::units::run(laid, &task, frame)?;
        let made = crate::engine_units::published(*name, did)?;
        let Ok(done) = &made else {
            return Ok(None);
        };
        units_read = units_read.saturating_add(1);
        let row = stored.planner_row(*name, request).map_err(crate::engine_answer::page_error)?;
        if row.is_none() && stored.root.units.contains(name) {
            return Err(EngineCheckError::MissingIndexedRow { name: *name }.into());
        }
        let Some(row) = row else {
            return Ok(None);
        };
        if row.failed || row.key != tools.key(*name, &units) || row.out != done.out {
            return Ok(None);
        }
        records.push(crate::engine_units::Published { name: *name, source: units, wave: 0, made });
    }
    let graph_name = Name::unit_graph();
    units_read = units_read.saturating_add(1);
    let graph_row = stored.planner_row(graph_name, request).map_err(crate::engine_answer::page_error)?;
    if graph_row.is_none() && stored.root.units.contains(&graph_name) {
        return Err(EngineCheckError::MissingIndexedRow { name: graph_name }.into());
    }
    let Some(graph_row) = graph_row else {
        return Ok(None);
    };
    if graph_row.failed
        || graph_row.phase.stage != Stage::Units
        || graph_row.key != tools.key(graph_name, &graph_row.source)
    {
        return Ok(None);
    }
    let Some(graph_record) = record_keys.get(graph_name)? else {
        return Ok(None);
    };
    let graph_source = graph_row.source;
    let graph_out = graph_row.out;
    let mut graph_reads: Vec<(Name, blaze_ids::ContentId), &'f Frame> = Vec::with_capacity_in(graph_row.reads.len(), frame);
    graph_reads.extend(graph_row.reads.iter().map(|(id, out)| (id.of, *out)));

    let mut stored_fetches: Vec<Name, &Frame> = Vec::new_in(frame);
    stored_fetches.extend(stored.root.units.iter().copied().filter(|name| name.kind == Kind::Fetch));
    stored_fetches.sort_unstable();
    let mut fetches: Vec<(Name, blaze_ids::ContentId), &Frame> = Vec::with_capacity_in(stored_fetches.len(), frame);
    for fetch in stored_fetches.iter() {
        units_read = units_read.saturating_add(1);
        let Some(row) = stored.planner_row(*fetch, request).map_err(crate::engine_answer::page_error)? else {
            return Err(EngineCheckError::MissingIndexedRow { name: *fetch }.into());
        };
        if row.failed || row.phase.stage != Stage::Units || row.key != tools.key(*fetch, &fetch.subject) {
            return Ok(None);
        }
        if row.out == fetch.subject {
            fetches.push((*fetch, fetch.subject));
        } else if cfg!(feature = "fetch") {
            fetches.push((*fetch, row.out));
        } else {
            return Ok(None);
        }
    }

    let (view, sections) = match crate::engine_units::stored_graph_at(&cx, store, graph_record)? {
        Ok(found) => found,
        Err(_) => return Ok(None),
    };
    if view.out != graph_out || sections.list.is_empty() {
        return Ok(None);
    }
    if blaze_world::crate_list::CrateList::open(sections.list).is_err() {
        return Ok(None);
    }
    let made = {
        let _cx = cx.span("names: the crate list read back");
        let mut held = Vec::with_capacity_in(sections.list.len(), alloc);
        held.extend_from_slice(sections.list);
        let held: &'static [u8] = held.leak_static();
        let maker = crate::names::Maker::new(graph_record, view.out, lockfile.lock, parts.member_dirs(), frame);
        match crate::names::Names::of_list(held, Some(maker), alloc) {
            Ok(made) => made,
            Err(_) => return Ok(None),
        }
    };
    let macro_parts = crate::macros::parts_of_subjects(graph_source, made.list().macros().map(blaze_ids::ContentId), frame);
    crate::names::tell_public(store, &made);
    for (fetch, out) in fetches.iter() {
        let mut record = crate::work::Made::new_in(*fetch, frame);
        record.out = *out;
        records.push(crate::engine_units::Published { name: *fetch, source: fetch.subject, wave: 0, made: Ok(record) });
    }
    let mut record = crate::work::Made::new_in(graph_name, frame);
    record.out = view.out;
    record.reads.extend(graph_reads.iter().copied());
    record.parts.extend(macro_parts.iter().map(|(name, source)| blaze_drive::Part { name: *name, locate: Locate::Source(*source), place: 0 }));
    record.payload.extend_from_slice(view.payload);
    records.push(crate::engine_units::Published { name: graph_name, source: graph_source, wave: 1, made: Ok(record) });
    records.sort_unstable_by(|a, b| a.name.cmp(&b.name));
    Ok(Some(crate::engine_units::Discovered {
        published: records,
        names: Some(made),
        units: crate::engine_units::Units { read_back: 1, discovered: 0, fetches_run: 0 },
        cause: crate::engine_units::UnitsCause::ReadBack,
        plan: crate::engine_units::PlanRows {
            units_read,
            units_total: u32::try_from(stored.root.units.len()).unwrap_or(u32::MAX),
            stood: true,
            ..crate::engine_units::PlanRows::default()
        },
        owed: Vec::new_in(frame),
    }))
}

#[inline(never)]
fn plan<'h, 'm>(
    cx: &Cx,
    root: &Dir<ReadWrite>,
    stamps: &FromMeta,
    laid: Option<&crate::units::Laid<'_>>,
    workers: NonZeroU32,
    kept: &Kept<'_, '_, '_>,
    dirty_slots: Option<&[&str]>,
    last_places: Option<&SMap<'_, Name, blaze_engine::pages::FilePlace>>,
    store: &mut dyn crate::store::Store<'m>,
    names: Option<&crate::names::Names<'_>>,
    scoped: Option<&ScopedUnits>,
    found_last: &[(Name, blaze_engine::pages::FilePlace)],
    lints: Option<blaze_lint::RuleSet>,
    alloc: SharedAlloc<'h>,
) -> Result<(SVec<'h, Outlined<'h>>, SVec<'h, (SVec<'h, u8>, sweep::Probed)>, Files, Skipped<'h>, SVec<'h, (Name, blaze_engine::pages::FilePlace)>, SVec<'h, InHandLintText>, SVec<'h, ResplitSidecarEntry<'h>>), CliError> {
    let scratch = Frame::new(bstd::mem::Tag::Query)
        .map_err(|_| CliError::Text { what: "the plan scratch frame could not be reserved (engine_check.rs `plan`)" })?;
    let mut files = Files::default();
    let mut lint_texts: SVec<'h, InHandLintText> = SVec::new_in(alloc);
    let mut resplit_sidecars: SVec<'h, ResplitSidecarEntry<'h>> = SVec::new_in(alloc);
    // Each outlined file's place, kept in the root beside its plan digest (blaze-engine pages.rs
    // `FilePlace`): the ready edit re-plans an edited file from it alone (D187).
    let mut places: SVec<'h, (Name, blaze_engine::pages::FilePlace)> = SVec::new_in(alloc);
    // Each file's slot and what its probe found: its row in the leaf table the next request's
    // sweep follows (engine_answer.rs).
    let mut probes: SVec<'h, (SVec<'h, u8>, sweep::Probed)> = SVec::new_in(alloc);
    // Rust module files (`seen_rust`) and `DATA_FILE` includes (`seen_data`, deferred into
    // `pending_data`) are tracked separately: all Rust waves (plus `found_last`) run first so a
    // file reached BOTH via `include_str!` / `include_bytes!` AND via `mod x;` is always outlined
    // once as a Rust module (with `Surface`, bodies, heads, and raw-bytes `DATA` cell), never
    // shadowed by an earlier `DATA_FILE` wave regardless of walk order.
    let mut seen_rust: blaze_own::BTreeSet<Name, &Frame> = blaze_own::BTreeSet::new_in(&scratch);
    let mut seen_data: blaze_own::BTreeSet<Name, &Frame> = blaze_own::BTreeSet::new_in(&scratch);
    let mut wave: Vec<Want<'_>, &Frame> = Vec::new_in(&scratch);
    let mut pending_data: Vec<Want<'_>, &Frame> = Vec::new_in(&scratch);
    let mut selected_roots: blaze_own::BTreeSet<Name, &Frame> = blaze_own::BTreeSet::new_in(&scratch);
    let mut skipped_roots: blaze_own::BTreeSet<Name, &Frame> = blaze_own::BTreeSet::new_in(&scratch);
    let mut allowed_found_units: blaze_own::BTreeSet<Name, &Frame> = blaze_own::BTreeSet::new_in(&scratch);
    if let Some(laid) = laid {
        if let Some(names) = names {
            let selected: blaze_own::BTreeSet<Name, &Frame> = {
                let mut selected = blaze_own::BTreeSet::new_in(&scratch);
                let list = names.list();
                for r in 0..blaze_world::crate_list::CrateGraph::len(list) {
                    if scoped.is_some_and(|s| !s.allows(r)) {
                        continue;
                    }
                    if let Some(root) = list.root(r).strip_prefix("/0/") {
                        selected.insert(Name::file(root.as_bytes()));
                    }
                }
                selected
            };
            for (_, made) in laid.members.iter() {
                for part in made.parts.iter() {
                    // A member units record lists every target root. The names graph lists only
                    // selected units, so an unlisted root is a required-features-skipped target
                    // (for whole-workspace checks; scoped checks walk only the active target roots).
                    if part.name.kind == Kind::FileItems && !selected.contains(&part.name) {
                        if scoped.is_none() {
                            skipped_roots.insert(part.name);
                        }
                    } else if part.name.kind == Kind::FileItems {
                        selected_roots.insert(part.name);
                        allowed_found_units.insert(part.name);
                    }
                }
            }
        }
        let only_roots = scoped.is_some().then_some(&selected_roots);
        for (_, made) in laid.members.iter() {
            wants(&made.parts, &made.paths, &made.path_bytes, None, false, only_roots, &mut seen_rust, &mut seen_data, &mut wave, &mut pending_data, &scratch)?;
        }
        // Reached non-member checkout path packages (`[patch.*]` and excluded/transitive path deps):
        // walk their source trees as `PLACE_EXTERNAL` leaves so `CrateScope` reads their `Surface`
        // cells and editing them invalidates soundly without checking them as workspace members.
        if let Some(names) = names {
            let list = names.list();
            for r in 0..blaze_world::crate_list::CrateGraph::len(list) {
                if scoped.is_some_and(|s| !s.allows(r)) {
                    continue;
                }
                if !list.member(r)
                    && let Some(root_path) = list.root(r).strip_prefix("/0/")
                {
                    let file = Name::file(root_path.as_bytes());
                    allowed_found_units.insert(file);
                    if !seen_rust.insert(file) {
                        continue;
                    }
                    let edition = laid
                        .path_roots
                        .iter()
                        .find(|(path, _)| *path == root_path)
                        .map_or(blaze_surface::Edition::E2021.byte(), |(_, ed)| *ed);
                    let slot: &[u8] = scratch.alloc_slice_copy(root_path.as_bytes());
                    wave.push(Want {
                        name: file,
                        slot,
                        module: false,
                        edition,
                        root: file,
                        found: 0,
                        external: true,
                        #[cfg(test)]
                        text_only_outline: TEXT_ONLY_OUTLINE.get(),
                    });
                }
            }
        }
    } else if let Some(names) = names {
        // Standing layout read-back (`laid.is_none()`): seed active crate roots directly from
        // `CrateList` + `last_places` (0 manifest reads, 0 `Layout` walks).
        let list = names.list();
        for r in 0..blaze_world::crate_list::CrateGraph::len(list) {
            if scoped.is_some_and(|s| !s.allows(r)) {
                continue;
            }
            if let Some(root_path) = list.root(r).strip_prefix("/0/") {
                let file = Name::file(root_path.as_bytes());
                if list.member(r) {
                    selected_roots.insert(file);
                }
                allowed_found_units.insert(file);
                if !seen_rust.insert(file) {
                    continue;
                }
                let edition = last_places
                    .and_then(|places| places.get(&file))
                    .map_or(blaze_surface::Edition::E2021.byte(), |place| place.edition);
                let slot: &[u8] = scratch.alloc_slice_copy(root_path.as_bytes());
                wave.push(Want {
                    name: file,
                    slot,
                    module: false,
                    edition,
                    root: file,
                    found: 0,
                    external: !list.member(r),
                    #[cfg(test)]
                    text_only_outline: TEXT_ONLY_OUTLINE.get(),
                });
            }
        }
        // Carry required-features-skipped member target roots on whole-workspace checks.
        if scoped.is_none()
            && let Some(prev_places) = last_places
        {
            for (&file, place) in prev_places.iter() {
                if place.unit == file
                    && (place.flags & PLACE_SKIPPED != 0)
                    && !selected_roots.contains(&file)
                {
                    skipped_roots.insert(file);
                    if seen_rust.insert(file)
                        && let Some((slot_str, _)) = kept.slots.iter().find(|(s, _)| Name::file(s.as_bytes()) == file)
                    {
                        let slot: &[u8] = scratch.alloc_slice_copy(slot_str.as_bytes());
                        wave.push(Want {
                            name: file,
                            slot,
                            module: false,
                            edition: place.edition,
                            root: file,
                            found: 0,
                            external: false,
                            #[cfg(test)]
                            text_only_outline: TEXT_ONLY_OUTLINE.get(),
                        });
                    }
                }
            }
        }
    }
    let only_found = scoped.is_some().then_some(&allowed_found_units);
    let mut outlined: SVec<'h, Outlined<'h>> = SVec::new_in(alloc);
    // The found files' wants once the roots' walk is done (above): a file it reached is not one.
    // Pure data includes (`pending_data`) flush only after all Rust files (roots + found) finish.
    let mut found_walked = false;
    let mut data_walked = false;
    if wave.is_empty() {
        found_walked = true;
        found_wants(kept, found_last, only_found, &mut seen_rust, &mut seen_data, &mut wave, &mut pending_data, &scratch)?;
    }
    if wave.is_empty() && !data_walked {
        data_walked = true;
        for want in core::mem::replace(&mut pending_data, Vec::new_in(&scratch)) {
            if !seen_rust.contains(&want.name) {
                wave.push(want);
            }
        }
    }
    while !wave.is_empty() {
        let scope = cx.scope();
        scope.narrow_workers(workers, Class::Foreground);
        // One a file of the wave: project-sized, in the local plan scratch frame (dropped on exit).
        // Each want of the wave in its order: read back (in parallel chunks from the lock-free
        // snapshot when a stored answer is open), or a worker's `outline_one` handle.
        let mut handles = Vec::with_capacity_in(wave.len(), &scratch);
        let mut stopped = None;
        if let Some(stored) = kept.stored && wave.len() >= 4 && workers.get() > 1 {
            enum StandingErr {
                Pages(blaze_engine::pages::PagesError),
                MissingRecord(Name),
                OutlineBack(crate::engine_store::OutlineBack),
                Snapshot(blaze_cas::plain::SnapshotError),
                NotUtf8 { name: Name, valid: usize, len: usize },
            }
            impl StandingErr {
                fn into_cli(self) -> CliError {
                    match self {
                        StandingErr::Pages(error) => crate::engine_answer::page_error(error),
                        StandingErr::MissingRecord(name) => EngineCheckError::MissingRecord { name }.into(),
                        StandingErr::OutlineBack(why) => EngineCheckError::OutlineBack(why).into(),
                        StandingErr::Snapshot(error) => crate::store::PlaceError::Snapshot(error).into(),
                        StandingErr::NotUtf8 { name, valid, len } => EngineCheckError::PathNotUtf8 { name: Some(name), valid, len, at: "plan" }.into(),
                    }
                }
            }
            enum StandingOut<'h> {
                Done(Outlined<'h>, sweep::Probed),
                Absent(Outlined<'h>, sweep::Probed),
                NeedStore { probed: sweep::Probed, key: blaze_drive::Key, source: blaze_ids::ContentId, outline_source: blaze_ids::ContentId },
                NeedOutline { known: Option<sweep::Probed> },
                Err(StandingErr),
            }
            let slots = kept.slots;
            let tools = kept.tools;
            let read = &kept.read;
            let chunk = wave.len().div_ceil(usize::try_from(workers.get()).unwrap_or(1)).max(4);
            let mut chunk_handles = Vec::with_capacity_in(wave.len().div_ceil(chunk), &scratch);
            for slice in wave.chunks(chunk) {
                chunk_handles.push(scope.may_overlap("outline standing", 64 << 10, move |_cx: &Cx| -> Result<_, Infallible> {
                    let mut out = Vec::with_capacity_in(slice.len(), alloc);
                    for want in slice {
                        let known = slot_of(slots, want);
                        let Some(probed) = known else {
                            out.push(StandingOut::NeedOutline { known: None });
                            continue;
                        };
                        if probed.0 & sweep::ABSENT != 0 && !crate::data_include::is_data(want.edition) {
                            match core::str::from_utf8(want.slot) {
                                Ok(slot) => {
                                    let path = sweep::real_path_in(slot, probed.0, alloc);
                                    let mut made = work::Record::new_in(want.name, alloc);
                                    made.out = absent_module_out();
                                    let source = crate::engine_tasks::edition_source(probed.2, want.edition);
                                    let outline_source = want.outline_source(source, probed.0);
                                    out.push(StandingOut::Absent(Outlined { name: want.name, path, source, outline_source, edition: want.edition, made: Ok(made) }, probed));
                                }
                                Err(why) => out.push(StandingOut::Err(StandingErr::NotUtf8 { name: want.name, valid: why.valid_up_to(), len: want.slot.len() })),
                            }
                            continue;
                        }
                        let clean_standing = is_clean_standing_place(dirty_slots, last_places, want);
                        let standing = match stood_from_stored(stored, tools, read, want, probed, clean_standing) {
                            Ok(Some(one)) => one,
                            Ok(None) => {
                                out.push(StandingOut::NeedOutline { known });
                                continue;
                            }
                            Err(StoodErr::Pages(error)) => {
                                out.push(StandingOut::Err(StandingErr::Pages(error)));
                                continue;
                            }
                            Err(StoodErr::MissingRecord(name)) => {
                                out.push(StandingOut::Err(StandingErr::MissingRecord(name)));
                                continue;
                            }
                        };
                        let (key, source, outline_source) = standing;
                        match stored.snapshot_record(key) {
                            Ok(Some(bytes)) => match crate::engine_store::outline_from(want.name, key, bytes, alloc) {
                                Ok(record) => match core::str::from_utf8(want.slot) {
                                    Ok(slot) => {
                                        let path = sweep::real_path_in(slot, probed.0, alloc);
                                        out.push(StandingOut::Done(Outlined { name: want.name, path, source, outline_source, edition: want.edition, made: Ok(record) }, probed));
                                    }
                                    Err(why) => out.push(StandingOut::Err(StandingErr::NotUtf8 { name: want.name, valid: why.valid_up_to(), len: want.slot.len() })),
                                },
                                Err(why) => out.push(StandingOut::Err(StandingErr::OutlineBack(why))),
                            },
                            Ok(None) => out.push(StandingOut::NeedStore { probed, key, source, outline_source }),
                            Err(error) => out.push(StandingOut::Err(StandingErr::Snapshot(error))),
                        }
                    }
                    Ok(out)
                }));
            }
            let mut wave_iter = wave.iter();
            for chunk_handle in chunk_handles {
                let part = match chunk_handle.join(cx) {
                    Ok(part) => part,
                    Err(error) => {
                        keep_first(&mut stopped, CliError::Pool(error));
                        continue;
                    }
                };
                for item in part {
                    // Each chunk's task gives one item per file of its slice of the wave, so the
                    // wave holds a file for every item (a `break` here dropped the rest unread).
                    let Some(want) = wave_iter.next() else {
                        panic!("engine_check.rs `plan`: an outline chunk gave more items than its slice of the wave has files (invariant: one item per file)");
                    };
                    match item {
                        StandingOut::Done(one, probed) => {
                            files.read_back += 1;
                            handles.push(Err(Ok((one, probed, OutlineExtra::default()))));
                        }
                        StandingOut::Absent(one, probed) => {
                            files.outlined += 1;
                            handles.push(Err(Ok((one, probed, OutlineExtra::default()))));
                        }
                        StandingOut::NeedStore { probed, key, source, outline_source } => {
                            let back = match store.get(cx, key) {
                                Err(error) => Err(error),
                                Ok(None) => Err(EngineCheckError::OutlineBack(crate::engine_store::OutlineBack::Missing { name: want.name, key }).into()),
                                Ok(Some(held)) => crate::engine_store::outline_from(want.name, key, held.bytes, alloc).map_err(|why| EngineCheckError::OutlineBack(why).into()),
                            };
                            match back {
                                // A slot that is not UTF-8 stops the plan after the wave's
                                // workers are joined (a `?` here left `handles` unjoined).
                                Ok(record) => match slot_str(want.slot, Some(want.name), "plan") {
                                    Ok(slot) => {
                                        files.read_back += 1;
                                        let path = sweep::real_path_in(slot, probed.0, alloc);
                                        handles.push(Err(Ok((Outlined { name: want.name, path, source, outline_source, edition: want.edition, made: Ok(record) }, probed, OutlineExtra::default()))));
                                    }
                                    Err(error) => {
                                        keep_first(&mut stopped, error.into());
                                        handles.push(Err(Err(())));
                                    }
                                },
                                Err(error) => {
                                    keep_first(&mut stopped, error);
                                    handles.push(Err(Err(())));
                                }
                            }
                        }
                        StandingOut::NeedOutline { known } => {
                            files.outlined += 1;
                            files.probed += u32::from(known.is_none());
                            let stored_ref = kept.stored;
                            handles.push(Ok(scope.may_overlap("outline", TASK_FRAME, move |cx: &Cx| Ok::<_, Infallible>(outline_one_extra(cx, root, stamps, want, known, lints, stored_ref, NonZeroU32::MIN, alloc)))));
                        }
                        StandingOut::Err(error) => {
                            keep_first(&mut stopped, error.into_cli());
                            handles.push(Err(Err(())));
                        }
                    }
                }
            }
        } else {
            for want in wave.iter() {
                let known = kept.slot(want);
                if let Some(probed) = known
                    && probed.0 & sweep::ABSENT != 0
                    && !crate::data_include::is_data(want.edition)
                {
                    match slot_str(want.slot, Some(want.name), "plan") {
                        Ok(slot) => {
                            files.outlined += 1;
                            let path = sweep::real_path_in(slot, probed.0, alloc);
                            let mut made = work::Record::new_in(want.name, alloc);
                            made.out = absent_module_out();
                            let source = crate::engine_tasks::edition_source(probed.2, want.edition);
                            let outline_source = want.outline_source(source, probed.0);
                            handles.push(Err(Ok((Outlined { name: want.name, path, source, outline_source, edition: want.edition, made: Ok(made) }, probed, OutlineExtra::default()))));
                        }
                        Err(error) => {
                            keep_first(&mut stopped, error.into());
                            handles.push(Err(Err(())));
                        }
                    }
                    continue;
                }
                let clean_standing = is_clean_standing_place(dirty_slots, last_places, want);
                let standing = match known {
                    Some(probed) => match kept.stood_with(want, probed, clean_standing) {
                        Ok(standing) => standing.map(|one| (probed, one)),
                        Err(error) => {
                            keep_first(&mut stopped, error);
                            handles.push(Err(Err(())));
                            continue;
                        }
                    },
                    None => None,
                };
                match standing {
                    Some((probed, (key, source, outline_source))) => {
                        // Lock-free snapshot read first, falling back to `store.get` only if absent.
                        let snap = match kept.stored {
                            Some(stored) => match stored.snapshot_record(key) {
                                Ok(Some(bytes)) => Some(crate::engine_store::outline_from(want.name, key, bytes, alloc).map_err(|why| EngineCheckError::OutlineBack(why).into())),
                                Ok(None) => None,
                                Err(error) => Some(Err(crate::store::PlaceError::Snapshot(error).into())),
                            },
                            None => None,
                        };
                        let back = match snap {
                            Some(result) => result,
                            None => match store.get(cx, key) {
                                Err(error) => Err(error),
                                Ok(None) => Err(EngineCheckError::OutlineBack(crate::engine_store::OutlineBack::Missing { name: want.name, key }).into()),
                                Ok(Some(held)) => crate::engine_store::outline_from(want.name, key, held.bytes, alloc).map_err(|why| EngineCheckError::OutlineBack(why).into()),
                            },
                        };
                        match back {
                            // A slot that is not UTF-8 stops the plan after the wave's workers
                            // are joined (a `?` here left `handles` unjoined).
                            Ok(record) => match slot_str(want.slot, Some(want.name), "plan") {
                                Ok(slot) => {
                                    files.read_back += 1;
                                    let path = sweep::real_path_in(slot, probed.0, alloc);
                                    handles.push(Err(Ok((Outlined { name: want.name, path, source, outline_source, edition: want.edition, made: Ok(record) }, probed, OutlineExtra::default()))));
                                }
                                Err(error) => {
                                    keep_first(&mut stopped, error.into());
                                    handles.push(Err(Err(())));
                                }
                            },
                            Err(error) => {
                                keep_first(&mut stopped, error);
                                handles.push(Err(Err(())));
                            }
                        }
                    }
                    None => {
                        files.outlined += 1;
                        files.probed += u32::from(known.is_none());
                        let stored_ref = kept.stored;
                        if wave.len() <= 1 || workers.get() <= 1 {
                            match outline_one_extra(cx, root, stamps, want, known, lints, stored_ref, workers, alloc).map_err(|stopped| stopped.of(want)) {
                                Ok(triple) => handles.push(Err(Ok(triple))),
                                Err(error) => {
                                    keep_first(&mut stopped, error);
                                    handles.push(Err(Err(())));
                                }
                            }
                        } else {
                            handles.push(Ok(scope.may_overlap("outline", TASK_FRAME, move |cx: &Cx| Ok::<_, Infallible>(outline_one_extra(cx, root, stamps, want, known, lints, stored_ref, NonZeroU32::MIN, alloc)))));
                        }
                    }
                }
            }
        }
        let mut next: Vec<Want<'_>, &Frame> = Vec::new_in(&scratch);
        for (handle, want) in handles.into_iter().zip(wave.iter()) {
            let joined = match handle {
                Ok(handle) => handle.join(cx).map(|one| one.map_err(|stopped| stopped.of(want))),
                Err(Ok(back)) => Ok(Ok(back)),
                Err(Err(())) => continue,
            };
            match joined {
                Ok(Ok((one, probed, extra))) => {
                    if let Some(text) = extra.lint_text {
                        lint_texts.push(text);
                    }
                    if let Some(sidecar) = extra.sidecar {
                        resplit_sidecars.push(sidecar);
                    }
                    // A refused want stops the plan once every handle is joined (a `?` here left
                    // the rest of `handles` unjoined).
                    if let Ok(record) = &one.made
                        && let Err(error) = wants(&record.parts, &record.paths, &record.path_bytes, Some(want.root), want.external, None, &mut seen_rust, &mut seen_data, &mut next, &mut pending_data, &scratch)
                    {
                        keep_first(&mut stopped, error);
                    }
                    let flags = (if want.module { PLACE_MODULE } else { 0 }) | want.found | (if want.external { PLACE_EXTERNAL } else { 0 });
                    places.push((want.name, blaze_engine::pages::FilePlace { unit: want.root, edition: want.edition, flags }));
                    outlined.push(one);
                    let mut slot = SVec::with_capacity_in(want.slot.len(), alloc);
                    slot.extend_from_slice(want.slot);
                    probes.push((slot, probed));
                }
                Ok(Err(error)) => {
                    keep_first(&mut stopped, error);
                }
                Err(error) => {
                    keep_first(&mut stopped, CliError::Pool(error));
                }
            }
        }
        // The pool's own failure first, as before; the wave's stop is then a later one, ignored
        // by name (a `?` on the join dropped `stopped`).
        match (scope.join(cx), stopped) {
            (Err(pool), stopped) => {
                if let Some(error) = stopped {
                    bstd::error::ignored(error, Ignore::AfterFailure);
                }
                return Err(CliError::Pool(pool));
            }
            (Ok(()), Some(error)) => return Err(error),
            (Ok(()), None) => {}
        }
        wave = next;
        if wave.is_empty() && !found_walked {
            found_walked = true;
            found_wants(kept, found_last, only_found, &mut seen_rust, &mut seen_data, &mut wave, &mut pending_data, &scratch)?;
        }
        if wave.is_empty() && !data_walked {
            data_walked = true;
            for want in core::mem::replace(&mut pending_data, Vec::new_in(&scratch)) {
                if !seen_rust.contains(&want.name) {
                    wave.push(want);
                }
            }
        }
    }
    outlined.sort_unstable_by(|a, b| a.name.cmp(&b.name));
    let mut selected_files: blaze_own::BTreeSet<Name, &Frame> = blaze_own::BTreeSet::new_in(&scratch);
    let mut selected_next: Vec<Name, &Frame> = Vec::new_in(&scratch);
    selected_next.extend(selected_roots.iter().copied());
    while let Some(name) = selected_next.pop() {
        if !selected_files.insert(name) {
            continue;
        }
        let Ok(at) = outlined.binary_search_by(|one| one.name.cmp(&name)) else { continue };
        let Ok(record) = &outlined[at].made else { continue };
        selected_next.extend(record.parts.iter().filter_map(|part| match part.locate {
            Locate::File { edition } if !crate::data_include::is_data(edition) => Some(part.name),
            // A data include, source digest or keyed record: no Rust module of this target to follow.
            Locate::File { .. } | Locate::Source(_) | Locate::Key(_) => None,
        }));
    }
    let mut skipped_files: blaze_own::BTreeSet<Name, &Frame> = blaze_own::BTreeSet::new_in(&scratch);
    let mut skipped_targets: SVec<'h, SkippedTarget> = SVec::with_capacity_in(skipped_roots.len(), alloc);
    let mut roots: Vec<Name, &Frame> = Vec::with_capacity_in(skipped_roots.len(), &scratch);
    roots.extend(skipped_roots.iter().copied());
    roots.sort_unstable();
    for root_name in roots.iter().copied() {
        let before = skipped_files.len();
        let mut next: Vec<Name, &Frame> = Vec::new_in(&scratch);
        next.push(root_name);
        while let Some(name) = next.pop() {
            if selected_files.contains(&name) || !skipped_files.insert(name) {
                continue;
            }
            let Ok(at) = outlined.binary_search_by(|one| one.name.cmp(&name)) else { continue };
            let Ok(record) = &outlined[at].made else { continue };
            next.extend(record.parts.iter().filter_map(|part| match part.locate {
                Locate::File { edition } if !crate::data_include::is_data(edition) => Some(part.name),
                Locate::File { .. } | Locate::Source(_) | Locate::Key(_) => None,
            }));
        }
        skipped_targets.push(SkippedTarget { root: root_name, files: u32::try_from(skipped_files.len().saturating_sub(before)).unwrap_or(u32::MAX) });
    }
    skipped_targets.sort_unstable_by_key(|target| target.root);
    let mut skipped_file_names = SVec::with_capacity_in(skipped_files.len(), alloc);
    skipped_file_names.extend(skipped_files.iter().copied());
    skipped_file_names.sort_unstable();
    let mut external_files = SVec::new_in(alloc);
    for (file, place) in places.iter_mut() {
        if skipped_file_names.binary_search(file).is_ok() {
            place.flags |= PLACE_SKIPPED;
        }
        if place.flags & PLACE_EXTERNAL != 0 {
            external_files.push(*file);
        }
    }
    external_files.sort_unstable();
    external_files.dedup();
    resplit_sidecars.sort_unstable_by_key(|(name, _)| *name);
    Ok((outlined, probes, files, Skipped { files: skipped_file_names, external: external_files, targets: skipped_targets, carried: false }, places, lint_texts, resplit_sidecars))
}

/// A [`blaze_engine::pages::FilePlace`]'s flag: a `mod x;` named the file (its file is at
/// `x.rs` or `x/mod.rs`), the module form its outline is made in ([`Want::module`]).
pub(crate) const PLACE_MODULE: u8 = 1;
/// A [`blaze_engine::pages::FilePlace`]'s flag: the file is reached only from a target its
/// features skip ([`Skipped`]): it has an outline and no body task.
pub(crate) const PLACE_SKIPPED: u8 = 2;
/// A [`blaze_engine::pages::FilePlace`]'s flag: a non-test member unit whose root is the place's
/// `unit` read the file through its names (D161), and no `mod` the walk follows names it: a
/// module a macro wrote from a computed name, a data file of a computed path. That unit's tree
/// holds it (engine_body_plan.rs [`crate::engine_body_plan::FoundEdge`]): its resolution decided
/// every cfg on the way under the unit's own cfg.
pub(crate) const PLACE_FOUND_LIB: u8 = 4;
/// As [`PLACE_FOUND_LIB`], by the test unit of the place's root.
pub(crate) const PLACE_FOUND_TEST: u8 = 8;
/// Both found flags: a place with either is a found file's.
pub(crate) const PLACE_FOUND: u8 = PLACE_FOUND_LIB | PLACE_FOUND_TEST;
/// A [`blaze_engine::pages::FilePlace`]'s flag: the file belongs only to a non-member checkout
/// path package (`[patch.*]` or excluded/transitive path dependency): outlined for `CrateScope`
/// and sweep invalidation, never linted or checked as a workspace member's bodies or heads.
pub(crate) const PLACE_EXTERNAL: u8 = 16;

/// The found flag of a member unit by whether it is a test build.
pub(crate) const fn found_bit(test: bool) -> u8 {
    if test { PLACE_FOUND_TEST } else { PLACE_FOUND_LIB }
}

/// The stored answer's units-stage rows as the units stage reads them: one header row at a time,
/// as it asks (engine_units.rs `StoredUnits`), never the whole stage up front.
struct AnswerUnits<'s, 'k, 'a> {
    stored: Option<&'s crate::engine_answer::Stored<'a>>,
    /// Its own lifetime: the record keys borrow the stored answer for less than the answer's
    /// own `'a` (one lifetime for both asked the borrow to outlive the value it borrows).
    records: &'s RecordKeys<'k>,
    alloc: SharedAlloc<'a>,
}

impl<'a> crate::engine_units::StoredUnits<'a> for AnswerUnits<'_, '_, 'a> {
    fn names(&self) -> &[Name] {
        self.stored.map_or(&[][..], |stored| &stored.root.units[..])
    }

    fn row(&self, name: Name) -> Result<Option<blaze_engine::Row<'a>>, CliError> {
        let Some(stored) = self.stored else { return Ok(None) };
        let row = stored.planner_row(name, self.alloc).map_err(crate::engine_answer::page_error)?;
        // A row the answer's directory lists and its headers do not hold is a damaged answer
        // (rule 3), as the eager read refused it.
        if row.is_none() && stored.root.units.contains(&name) {
            return Err(EngineCheckError::MissingIndexedRow { name }.into());
        }
        Ok(row)
    }

    fn record(&self, name: Name) -> Result<Option<blaze_drive::Key>, CliError> {
        self.records.get(name)
    }
}

/// Changes to the task payload column. An entered task producing no payload shadows its
/// previous key just as a replacement payload does.
pub(crate) struct RecordKeys<'a> {
    base: Option<&'a dyn StoredPages>,
    changes: SMap<'a, Name, Option<blaze_drive::Key>>,
}

impl RecordKeys<'_> {
    pub(crate) fn head_record(&self, name: Name) -> Result<Option<crate::engine_seeds::HeadEntry>, CliError> {
        use crate::engine_seeds::{HeadEntry, HeadSource};
        let source = if self.changes.contains_key(&name) { HeadSource::Overlay } else { HeadSource::Stored };
        Ok(self.get(name)?.map(|key| HeadEntry::Record { key, source }))
    }

    pub(crate) fn get(&self, name: Name) -> Result<Option<blaze_drive::Key>, CliError> {
        if let Some(key) = self.changes.get(&name) {
            return Ok(*key);
        }
        let Some(base) = self.base else { return Ok(None) };
        // Through the stored answer's header index as it stands (blaze-engine headers.rs
        // `Headers::header`): a current index answers from its shard, which the whole-checkout
        // plan reads anyway (`Kept::stood` over every outlined file, the Scripts and Names rows),
        // so a lookup costs no page; an absent one (always on the ready path, `checking` makes it
        // so before any read: D187) answers from the row's own page, never a shard. Reading the
        // row's page here on the phase path read a page a row on top of the 128 shards (tempo's
        // edit: 141 pages became 19,096, 2.0 GB mapped).
        Ok(base.header(name).map_err(crate::engine_answer::page_error)?.and_then(|header| header.record))
    }

    /// Return any stored-page refusal before accepting the stage's result or filing a phase.
    fn lookup<T>(&self, run: impl FnOnce(&dyn Fn(Name) -> Result<Option<blaze_drive::Key>, CliError>) -> Result<T, CliError>) -> Result<T, CliError> {
        self.check_refusal(run(&|name| self.get(name)))
    }

    fn check_refusal<T>(&self, result: Result<T, CliError>) -> Result<T, CliError> {
        // A stored-page refusal is the cause returned: the stage ran with its answer read as no
        // key, so its own error came of it (an early return dropped `result` unread).
        let refusal = self.base.and_then(StoredPages::refusal).map(crate::engine_answer::page_error);
        if let Some(error) = refusal {
            if let Err(also) = result {
                bstd::error::ignored(also, Ignore::AfterFailure);
            }
            return Err(error);
        }
        result
    }
}

/// Today's state of the slots followed by the sweep and the preceding answer.
pub(crate) struct Kept<'k, 'a, 's> {
    slots: &'k [(&'k str, sweep::Probed)],
    answer: &'k Answer<'a>,
    records: &'k RecordKeys<'a>,
    /// The open stored answer (when `answer` and `records` read directly from it with no overlay),
    /// enabling a single header lookup per file and lock-free parallel standing read-backs.
    stored: Option<&'k crate::engine_answer::Stored<'s>>,
    /// Today's tools: an outline row stands only under its key from today's outliner
    /// ([`Kept::stood`]): the stored answer is read under other tools too (engine_answer.rs
    /// "THE TOOLS").
    tools: &'k blaze_engine::Tools,
    /// The stored file rows read ([`Kept::stood`]), for the profile's `plan:` line.
    read: core::sync::atomic::AtomicU32,
}

fn slot_of(slots: &[(&str, sweep::Probed)], want: &Want<'_>) -> Option<sweep::Probed> {
    let slot = core::str::from_utf8(want.slot).ok()?;
    let at = slots.binary_search_by(|(path, _)| (*path).cmp(slot)).ok()?;
    let (_, probed) = *slots.get(at)?;
    ((probed.0 & sweep::MODULE != 0) == want.module).then_some(probed)
}

enum StoodErr {
    Pages(blaze_engine::pages::PagesError),
    MissingRecord(Name),
}

fn is_clean_standing_place(
    dirty_slots: Option<&[&str]>,
    last_places: Option<&SMap<'_, Name, blaze_engine::pages::FilePlace>>,
    want: &Want<'_>,
) -> bool {
    let Some(dirty) = dirty_slots else { return false };
    let Ok(slot) = core::str::from_utf8(want.slot) else { return false };
    if dirty.binary_search(&slot).is_ok() {
        return false;
    }
    last_places.and_then(|places| places.get(&want.name)).is_some_and(|place| {
        place.edition == want.edition
            && (place.flags & PLACE_MODULE != 0) == want.module
            && (place.flags & PLACE_EXTERNAL != 0) == want.external
    })
}

fn stood_from_stored(
    stored: &crate::engine_answer::Stored<'_>,
    tools: &blaze_engine::Tools,
    read: &core::sync::atomic::AtomicU32,
    want: &Want<'_>,
    probed: sweep::Probed,
    clean_standing: bool,
) -> Result<Option<(blaze_drive::Key, blaze_ids::ContentId, blaze_ids::ContentId)>, StoodErr> {
    if probed.0 & (sweep::ABSENT | sweep::BOTH) != 0 {
        return Ok(None);
    }
    read.fetch_add(1, core::sync::atomic::Ordering::Relaxed);
    let Some(header) = stored.header(want.name).map_err(StoodErr::Pages)? else {
        return Ok(None);
    };
    let row = header.facts;
    if row.phase.stage != Stage::Outlines || row.failed {
        return Ok(None);
    }
    let source = crate::engine_tasks::edition_source(probed.2, want.edition);
    let outline_source = if clean_standing && !cfg!(test) {
        row.source
    } else {
        let outline_source = want.outline_source(source, probed.0);
        // The key too: a row an older outliner wrote (its kind's producer moved) is outlined anew,
        // as the engine would enter it (blaze-engine engine.rs `consider`, `KeyMoved`).
        if row.source != outline_source || row.key != tools.key(want.name, &outline_source) {
            return Ok(None);
        }
        outline_source
    };
    let key = header.record.ok_or(StoodErr::MissingRecord(want.name))?;
    Ok(Some((key, source, outline_source)))
}

impl Kept<'_, '_, '_> {
    /// The want's slot as the sweep found it today, when the last answer read it as this kind
    /// of slot (a `mod x;` slot or a named file).
    fn slot(&self, want: &Want<'_>) -> Option<sweep::Probed> {
        slot_of(self.slots, want)
    }

    /// A standing outline's record key, source with edition and source with placement.
    fn stood(&self, want: &Want<'_>, probed: sweep::Probed) -> Result<Option<(blaze_drive::Key, blaze_ids::ContentId, blaze_ids::ContentId)>, CliError> {
        self.stood_with(want, probed, false)
    }

    fn stood_with(&self, want: &Want<'_>, probed: sweep::Probed, clean_standing: bool) -> Result<Option<(blaze_drive::Key, blaze_ids::ContentId, blaze_ids::ContentId)>, CliError> {
        if let Some(stored) = self.stored {
            return stood_from_stored(stored, self.tools, &self.read, want, probed, clean_standing).map_err(|error| match error {
                StoodErr::Pages(error) => crate::engine_answer::page_error(error),
                StoodErr::MissingRecord(name) => EngineCheckError::MissingRecord { name }.into(),
            });
        }
        if probed.0 & (sweep::ABSENT | sweep::BOTH) != 0 {
            return Ok(None);
        }
        self.read.fetch_add(1, core::sync::atomic::Ordering::Relaxed);
        let (row, record) = match self.answer.stored() {
            Some(base) if self.answer.work().is_none() && self.answer.rows.is_empty() && self.records.changes.is_empty() => {
                let Some(header) = base.header(want.name).map_err(crate::engine_answer::page_error)? else { return Ok(None) };
                (header.facts, Some(header.record))
            }
            _ => {
                let Some(row) = self.answer.row_facts(want.name).map_err(EngineError::from)? else { return Ok(None) };
                (row, None)
            }
        };
        if row.phase.stage != Stage::Outlines || row.failed {
            return Ok(None);
        }
        let source = crate::engine_tasks::edition_source(probed.2, want.edition);
        let outline_source = want.outline_source(source, probed.0);
        // The key too: a row an older outliner wrote (its kind's producer moved) is outlined anew,
        // as the engine would enter it (blaze-engine engine.rs `consider`, `KeyMoved`).
        if row.source != outline_source || row.key != self.tools.key(want.name, &outline_source) {
            return Ok(None);
        }
        let key = match record {
            Some(record) => record,
            None => self.records.get(want.name)?,
        }
        .ok_or(EngineCheckError::MissingRecord { name: want.name })?;
        Ok(Some((key, source, outline_source)))
    }
}

/// The planner's file counts: outlines read back from the store (the file not read), files
/// outlined (each read once), and of those the ones probed here (the sweep had not found them).
#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
pub(crate) struct Files {
    pub(crate) read_back: u32,
    pub(crate) outlined: u32,
    pub(crate) probed: u32,
}

/// Each file part of a record not seen yet: Rust module/root files go into `rust_into` (deduped
/// by `seen_rust`), while `DATA_FILE` includes go into `data_into` (deduped by `seen_rust` and
/// `seen_data`, flushed only after all Rust waves finish so Rust always wins over `DATA_FILE`).
#[expect(clippy::too_many_arguments, reason = "file-walk accumulator separates Rust and deferred data wants")]
fn wants<'w>(
    parts: &[blaze_drive::Part],
    paths: &[(Name, u32, u32, bool)],
    path_bytes: &[u8],
    // The crate root of the file whose parts these are; `None` for a member's units record,
    // whose every file part is a target's root.
    root: Option<Name>,
    external: bool,
    only_roots: Option<&blaze_own::BTreeSet<Name, &'w Frame>>,
    seen_rust: &mut blaze_own::BTreeSet<Name, &'w Frame>,
    seen_data: &mut blaze_own::BTreeSet<Name, &'w Frame>,
    rust_into: &mut Vec<Want<'w>, &'w Frame>,
    data_into: &mut Vec<Want<'w>, &'w Frame>,
    scratch: &'w Frame,
) -> Result<(), CliError> {
    for part in parts {
        let Locate::File { edition } = part.locate else { continue };
        if only_roots.is_some_and(|only| !only.contains(&part.name)) {
            continue;
        }
        let is_data = crate::data_include::is_data(edition);
        if is_data {
            if seen_rust.contains(&part.name) || !seen_data.insert(part.name) {
                continue;
            }
        } else if !seen_rust.insert(part.name) {
            continue;
        }
        let Some(&(_, start, end, module)) = paths.iter().find(|(name, ..)| *name == part.name) else {
            return Err(EngineCheckError::NoPath { name: part.name }.into());
        };
        let slot: &'w [u8] = scratch.alloc_slice_copy(&path_bytes[start as usize..end as usize]);
        let want = Want {
            name: part.name, slot, module, edition, root: root.unwrap_or(part.name), found: 0, external,
            #[cfg(test)]
            text_only_outline: TEXT_ONLY_OUTLINE.get(),
        };
        if is_data {
            data_into.push(want);
        } else {
            rust_into.push(want);
        }
    }
    Ok(())
}

/// Each found file of `found_last` (sorted by name) the walk has not reached, as a [`Want`] of
/// `rust_into` (or `data_into` for `DATA_FILE`) at the slot the sweep followed it at
/// ([`Kept::slots`]), its place's crate root, edition, module form and found flags ([`plan`]).
/// One the sweep did not follow is left: no slot today.
#[expect(clippy::too_many_arguments, reason = "found-file accumulator mirrors wants")]
fn found_wants<'w>(
    kept: &Kept<'_, '_, '_>,
    found_last: &[(Name, blaze_engine::pages::FilePlace)],
    only_units: Option<&blaze_own::BTreeSet<Name, &'w Frame>>,
    seen_rust: &mut blaze_own::BTreeSet<Name, &'w Frame>,
    seen_data: &mut blaze_own::BTreeSet<Name, &'w Frame>,
    rust_into: &mut Vec<Want<'w>, &'w Frame>,
    data_into: &mut Vec<Want<'w>, &'w Frame>,
    scratch: &'w Frame,
) -> Result<(), CliError> {
    if found_last.is_empty() {
        return Ok(());
    }
    for (path, _) in kept.slots.iter() {
        let file = Name::file(path.as_bytes());
        let Ok(at) = found_last.binary_search_by(|(name, _)| name.cmp(&file)) else { continue };
        let Some(&(_, place)) = found_last.get(at) else { continue };
        if only_units.is_some_and(|only| !only.contains(&place.unit)) {
            continue;
        }
        let is_data = crate::data_include::is_data(place.edition);
        if is_data {
            if seen_rust.contains(&file) || !seen_data.insert(file) {
                continue;
            }
        } else if !seen_rust.insert(file) {
            continue;
        }
        let slot: &'w [u8] = scratch.alloc_slice_copy(path.as_bytes());
        let want = Want {
            name: file,
            slot,
            module: place.flags & PLACE_MODULE != 0,
            edition: place.edition,
            root: place.unit,
            found: place.flags & PLACE_FOUND,
            external: place.flags & PLACE_EXTERNAL != 0,
            #[cfg(test)]
            text_only_outline: TEXT_ONLY_OUTLINE.get(),
        };
        if is_data {
            data_into.push(want);
        } else {
            rust_into.push(want);
        }
    }
    Ok(())
}

/// Why a file's outline stopped the plan: sent back from its worker, so `Send` (a `CliError`
/// is made of it on the command's thread). A file that is not there is no stop: it is outlined
/// to its absent answer ([`outline_one`], [`absent_module_out`]).
enum Stopped {
    Unread(Unread),
    /// The file's slot is not UTF-8: `valid` of its `len` bytes are.
    PathNotUtf8 { valid: usize, len: usize },
}

impl Stopped {
    fn of(self, want: &Want<'_>) -> CliError {
        match self {
            Stopped::Unread(error) => error.into(),
            Stopped::PathNotUtf8 { valid, len } => EngineCheckError::PathNotUtf8 { name: Some(want.name), valid, len, at: "outline_one" }.into(),
        }
    }
}

/// The domain of [`absent_module_out`]: no file's bytes are hashed in it.
const ABSENT_MODULE_DOMAIN: &str = "blaze-cli a module file at neither of its places 1";

/// The out of a `mod x;` file that is at neither `x.rs` nor `x/mod.rs` (or a `#[path]` file
/// that is not there): an answer of its own, never an empty file's (whose outline lists its
/// `Surface`: creating an empty file moves the row) and never the drive's `ABSENT` (a cell no
/// record defines).
pub(crate) fn absent_module_out() -> blaze_ids::ContentId {
    blaze_ids::ContentId::of(ABSENT_MODULE_DOMAIN, b"")
}

/// Minimum file size (bytes) to engage incremental `blaze_zir::resplit` + `"BFR1"` CAS
/// sidecars and parallel `split_top_level` + `Assembled` outlining.
const HUGE_FILE_RESPLIT_BYTES: usize = 64 << 10;
/// Maximum file size (bytes) kept in memory between `outline_one_extra` and `LintsStage` so lints
/// borrow already-verified bytes zero-copy without re-reading disk or re-hashing BLAKE3.
const MAX_IN_HAND_LINT_BYTES: usize = 32 << 20;
/// Magic header for reboot-proof `resplit` CAS sidecars.
const RESPLIT_SIDECAR_MAGIC: &[u8; 4] = b"BFR1";
/// Domain for `resplit` sidecars bound to both the outline and its producer.
const RESPLIT_SIDECAR_DOMAIN: &str = "blaze-cli outline resplit sidecar 2";
/// Maximum number of changed parts handled on the incremental `resplit` splice fast path.
const RESPLIT_MAX_CHANGED_PARTS: usize = 16;

type InHandLintText = (Name, blaze_ids::ContentId, blaze_own::Arc<[u8], SharedAlloc<'static>>);
type ResplitSidecarEntry<'h> = (Name, blaze_own::Arc<[u8], SharedAlloc<'h>>);

/// Side outputs produced alongside an [`Outlined`] file: already-verified bytes for zero-copy
/// linting and an optional `"BFR1"` sidecar for large files.
#[derive(Default)]
struct OutlineExtra<'h> {
    lint_text: Option<InHandLintText>,
    sidecar: Option<ResplitSidecarEntry<'h>>,
}

fn resplit_sidecar_key(outline_key: blaze_drive::Key) -> blaze_drive::Key {
    // The edit path starts from the previous request's outline key. Bind today's
    // producer too so it can only reuse rows generated by the same outliner.
    let producer = crate::producers::pack_file_items_source();
    let id = blaze_ids::Hasher::new(RESPLIT_SIDECAR_DOMAIN)
        .id(&outline_key.0)
        .id(&blaze_ids::ContentId(producer))
        .finish();
    blaze_drive::Key(id)
}

fn put_resplit_sidecar<'h>(
    cx: &Cx,
    store: &mut crate::store::CommandStore<'_, '_, bstd::io::LentDriver>,
    name: Name,
    outline_key: blaze_drive::Key,
    sidecars: &[ResplitSidecarEntry<'h>],
    ledger: &mut crate::engine_store::Ledger,
) -> Result<(), CliError> {
    if sidecars.is_empty() {
        return Ok(());
    }
    if let Ok(at) = sidecars.binary_search_by_key(&name, |(one, _)| *one)
        && let Some((_, bytes)) = sidecars.get(at)
    {
        let sidecar_key = resplit_sidecar_key(outline_key);
        let put = crate::store::Store::put_record(
            store,
            cx,
            sidecar_key,
            blaze_keyed::kind::ReservedTag::Drive.tag(),
            &[],
            bytes.as_ref(),
        )?;
        ledger.put_sidecar(Stage::Outlines, sidecar_key, bytes.as_ref(), put);
    }
    Ok(())
}

#[derive(Clone, Copy)]
struct SidecarPart {
    range: blaze_surface::Range,
    digest: blaze_ids::ContentId,
    item_start: u32,
    item_end: u32,
    attr_start: u32,
    attr_end: u32,
}

const SIDECAR_HEADER_LEN: usize = 20;
const SIDECAR_PART_LEN: usize = 56;

fn read_u32_le(bytes: &[u8], at: usize) -> Option<u32> {
    let end = at.checked_add(4)?;
    let slice = bytes.get(at..end)?;
    let arr: [u8; 4] = slice.try_into().ok()?;
    Some(u32::from_le_bytes(arr))
}

fn encode_resplit_sidecar<'h>(
    edition: u8,
    flags: u8,
    text: &str,
    parts: &[SidecarPart],
    item_names: &[blaze_ids::ContentId],
    scratch: &Frame,
    alloc: SharedAlloc<'h>,
) -> Option<blaze_own::Arc<[u8], SharedAlloc<'h>>> {
    let text_len = u32::try_from(text.len()).ok()?;
    let part_count = u32::try_from(parts.len()).ok()?;
    let item_count = u32::try_from(item_names.len()).ok()?;
    let total = SIDECAR_HEADER_LEN
        .checked_add(text.len())?
        .checked_add(parts.len().checked_mul(SIDECAR_PART_LEN)?)?
        .checked_add(item_names.len().checked_mul(32)?)?;
    let mut buf: blaze_own::Vec<u8, &Frame> = blaze_own::Vec::with_capacity_in(total, scratch);
    buf.extend_from_slice(RESPLIT_SIDECAR_MAGIC);
    buf.push(edition);
    buf.push(flags);
    buf.push(0);
    buf.push(0);
    buf.extend_from_slice(&text_len.to_le_bytes());
    buf.extend_from_slice(&part_count.to_le_bytes());
    buf.extend_from_slice(&item_count.to_le_bytes());
    buf.extend_from_slice(text.as_bytes());
    for part in parts.iter() {
        buf.extend_from_slice(&part.range.start.to_le_bytes());
        buf.extend_from_slice(&part.range.end.to_le_bytes());
        buf.extend_from_slice(&part.digest.0);
        buf.extend_from_slice(&part.item_start.to_le_bytes());
        buf.extend_from_slice(&part.item_end.to_le_bytes());
        buf.extend_from_slice(&part.attr_start.to_le_bytes());
        buf.extend_from_slice(&part.attr_end.to_le_bytes());
    }
    for name in item_names.iter() {
        buf.extend_from_slice(&name.0);
    }
    blaze_own::Arc::try_from_slice_in(buf.as_slice(), alloc).ok()
}

struct DecodedSidecar<'a> {
    prev_text: &'a str,
    parts_bytes: &'a [u8],
    part_count: usize,
    names_bytes: &'a [u8],
    item_count: usize,
}

impl<'a> DecodedSidecar<'a> {
    fn parse(raw: &'a [u8], expect_edition: u8, expect_flags: u8) -> Option<DecodedSidecar<'a>> {
        if raw.len() < SIDECAR_HEADER_LEN || raw.get(0..4)? != RESPLIT_SIDECAR_MAGIC {
            return None;
        }
        if *raw.get(4)? != expect_edition || *raw.get(5)? != expect_flags {
            return None;
        }
        let text_len = usize::try_from(read_u32_le(raw, 8)?).ok()?;
        let part_count = usize::try_from(read_u32_le(raw, 12)?).ok()?;
        let item_count = usize::try_from(read_u32_le(raw, 16)?).ok()?;
        let text_end = SIDECAR_HEADER_LEN.checked_add(text_len)?;
        let parts_len = part_count.checked_mul(SIDECAR_PART_LEN)?;
        let parts_end = text_end.checked_add(parts_len)?;
        let names_len = item_count.checked_mul(32)?;
        let names_end = parts_end.checked_add(names_len)?;
        if raw.len() != names_end {
            return None;
        }
        let prev_text = core::str::from_utf8(raw.get(SIDECAR_HEADER_LEN..text_end)?).ok()?;
        let parts_bytes = raw.get(text_end..parts_end)?;
        let names_bytes = raw.get(parts_end..names_end)?;
        Some(DecodedSidecar { prev_text, parts_bytes, part_count, names_bytes, item_count })
    }

    fn part(&self, at: usize) -> Option<SidecarPart> {
        let base = at.checked_mul(SIDECAR_PART_LEN)?;
        let start = read_u32_le(self.parts_bytes, base)?;
        let end = read_u32_le(self.parts_bytes, base.checked_add(4)?)?;
        let d_start = base.checked_add(8)?;
        let d_end = d_start.checked_add(32)?;
        let digest: [u8; 32] = self.parts_bytes.get(d_start..d_end)?.try_into().ok()?;
        let item_start = read_u32_le(self.parts_bytes, base.checked_add(40)?)?;
        let item_end = read_u32_le(self.parts_bytes, base.checked_add(44)?)?;
        let attr_start = read_u32_le(self.parts_bytes, base.checked_add(48)?)?;
        let attr_end = read_u32_le(self.parts_bytes, base.checked_add(52)?)?;
        Some(SidecarPart {
            range: blaze_surface::Range::new(start, end),
            digest: blaze_ids::ContentId(digest),
            item_start,
            item_end,
            attr_start,
            attr_end,
        })
    }

    fn name_digest(&self, at: usize) -> Option<blaze_ids::ContentId> {
        let base = at.checked_mul(32)?;
        let end = base.checked_add(32)?;
        let bytes: [u8; 32] = self.names_bytes.get(base..end)?.try_into().ok()?;
        Some(blaze_ids::ContentId(bytes))
    }
}

fn shift_u32_signed(value: u32, delta: i64) -> Option<u32> {
    let shifted = i64::from(value).checked_add(delta)?;
    u32::try_from(shifted).ok()
}

fn has_file_part_item(items: &[blaze_surface::Item]) -> bool {
    items.iter().any(|item| {
        matches!(
            item.detail,
            blaze_surface::ItemDetail::Mod { inline: false, .. }
                | blaze_surface::ItemDetail::MacroCall { .. }
        )
    })
}

/// Builds a `work::Record` directly from an already-computed `Outline` and verified `text` when
/// the file has no `mod foo;`, no `MacroCall`, no `"include"`, and zero syntax errors — identical
/// bit-for-bit to `work::outline_file`, avoiding a second disk read and second BLAKE3 hash.
fn record_from_clean_outline<'h>(
    job_name: Name,
    path: &str,
    expect: blaze_ids::ContentId,
    text: &str,
    outline: &blaze_zir::file_items::Outline<'_>,
    lints: Option<blaze_lint::RuleSet>,
    scratch: &Frame,
    alloc: SharedAlloc<'h>,
) -> Option<Result<work::Record<SharedAlloc<'h>>, Why>> {
    if !outline.errors().is_empty() || has_file_part_item(outline.items()) || text.contains("include") {
        return None;
    }
    let erased = blaze_own::Erased::new(scratch);
    let mut parts = Vec::new_in(alloc);
    let file = crate::signature::SignatureFile::new(path.as_bytes());
    let surface = blaze_ids::Hasher::new(work::FILE_SURFACE_PHYSICAL_DOMAIN)
        .id(&file.subject())
        .id(&outline.surface())
        .finish();
    parts.push(blaze_drive::Part {
        name: Name::new(Kind::Surface, job_name.subject),
        locate: Locate::Source(surface),
        place: 0,
    });
    for item in outline.items() {
        if work::checked_body(outline, item).is_some() || work::expansion_entry(outline, item, text) {
            let name = work::body_name(job_name, outline, item, text);
            parts.push(blaze_drive::Part {
                name,
                locate: Locate::Source(crate::body_types::body_source(item.hash)),
                place: item.range.start,
            });
        }
    }
    for (index, item) in outline.items().iter().enumerate() {
        if crate::signature::is_signature_entry(outline, item) {
            let at = blaze_surface::ItemIndex(u32::try_from(index).ok()?);
            let name = file.entry(outline, item, text);
            parts.push(blaze_drive::Part {
                name,
                locate: Locate::Source(crate::engine_heads::outline_head_source(outline, at, text)),
                place: item.range.start,
            });
        }
    }
    if let Some(rules) = lints.as_ref()
        && let Err(what) = crate::lints::parts_in(
            outline,
            text,
            path,
            file.subject(),
            crate::lints::marks_of(text, text),
            rules,
            erased.handle(),
            &mut parts,
        )
    {
        return Some(Err(Why::Refused { what, rule: "blaze-cli lints.rs, parts" }));
    }
    parts.sort_unstable_by_key(|part| part.name);
    let record_bytes = outline.to_file_items(text, expect, erased.handle()).ok()?;
    let mut made = work::Record::new_in(job_name, alloc);
    made.out = work::parts_out(&parts);
    made.parts = parts;
    made.payload.extend_from_slice(&record_bytes);
    Some(Ok(made))
}

/// Incremental huge-file outline via `blaze_zir::resplit` + `outline_item` + `Assembled`:
/// re-parses and re-hashes ONLY the changed top-level part(s) when a reboot-proof `"BFR1"` CAS
/// sidecar and prior `FileItems` record are available and top-level item structure/surface stood.
#[expect(clippy::too_many_arguments, reason = "incremental resplit outline edge")]
fn try_resplit_outline<'h>(
    job_name: Name,
    path: &str,
    edition_byte: u8,
    edition: blaze_surface::Edition,
    flags: u8,
    expect: blaze_ids::ContentId,
    text: &str,
    lints: Option<blaze_lint::RuleSet>,
    stored: &crate::engine_answer::Stored<'_>,
    scratch: &Frame,
    alloc: SharedAlloc<'h>,
) -> Option<(work::Record<SharedAlloc<'h>>, blaze_own::Arc<[u8], SharedAlloc<'h>>)> {
    let header = stored.header(job_name).ok()??;
    if header.facts.phase.stage != Stage::Outlines || header.facts.failed {
        return None;
    }
    let prev_key = header.record?;
    let prev_rec_bytes = match stored.snapshot_record(prev_key) {
        Ok(Some(bytes)) => bytes,
        Ok(None) => return None,
        Err(error) => {
            bstd::error::ignored(error, Ignore::ResplitSnapshot);
            return None;
        }
    };
    let sidecar_bytes = match stored.snapshot_record(resplit_sidecar_key(prev_key)) {
        Ok(Some(bytes)) => bytes,
        Ok(None) => return None,
        Err(error) => {
            bstd::error::ignored(error, Ignore::ResplitSnapshot);
            return None;
        }
    };
    let sidecar = DecodedSidecar::parse(sidecar_bytes, edition_byte, flags)?;
    let prev_record = crate::engine_store::outline_from(job_name, prev_key, prev_rec_bytes, scratch).ok()?;
    let prev_payload = prev_record.payload_bytes().ok()?;
    let prev_view = blaze_surface::FileItemsView::read(prev_payload).ok()?;
    if prev_view.file_attrs().next().is_some() || prev_view.errors().next().is_some() || prev_view.len() != sidecar.item_count {
        return None;
    }
    let erased = blaze_own::Erased::new(scratch);
    let mut prev_parts: blaze_own::Vec<blaze_zir::Part, &Frame> = blaze_own::Vec::with_capacity_in(sidecar.part_count, scratch);
    let mut prev_meta: blaze_own::Vec<SidecarPart, &Frame> = blaze_own::Vec::with_capacity_in(sidecar.part_count, scratch);
    for i in 0..sidecar.part_count {
        let p = sidecar.part(i)?;
        prev_meta.push(p);
        prev_parts.push(blaze_zir::Part { range: p.range, digest: p.digest });
    }
    if prev_parts.is_empty() {
        return None;
    }
    let resplit = blaze_zir::resplit(sidecar.prev_text, prev_parts.as_slice(), text, erased.handle());
    if !resplit.synced {
        return None;
    }
    let prefix_parts = prev_meta.partition_point(|p| p.range.end <= resplit.rescanned.start);
    let delta: i64 = i64::try_from(text.len()).ok()?.checked_sub(i64::try_from(sidecar.prev_text.len()).ok()?)?;
    let old_suffix_byte = shift_u32_signed(resplit.rescanned.end, -delta)?;
    let old_suffix_start = prev_meta.binary_search_by_key(&old_suffix_byte, |p| p.range.start).ok()?;
    if old_suffix_start <= prefix_parts {
        return None;
    }
    let suffix_count = prev_meta.len().checked_sub(old_suffix_start)?;
    let new_suffix_start = resplit.parts.len().checked_sub(suffix_count)?;
    if new_suffix_start <= prefix_parts {
        return None;
    }
    let changed_new_parts = resplit.parts.get(prefix_parts..new_suffix_start)?;
    if changed_new_parts.is_empty() || changed_new_parts.len() > RESPLIT_MAX_CHANGED_PARTS {
        return None;
    }
    let old_start = prev_meta.get(prefix_parts)?.range.start;
    let old_end = prev_meta.get(old_suffix_start)?.range.start;
    let old_item_start = prev_meta.get(prefix_parts)?.item_start;
    let old_item_end = prev_meta.get(old_suffix_start)?.item_start;
    let old_attr_start = prev_meta.get(prefix_parts)?.attr_start;
    let old_attr_end = prev_meta.get(old_suffix_start)?.attr_start;
    let old_changed_text = sidecar.prev_text.get(usize::try_from(old_start).ok()?..usize::try_from(old_end).ok()?)?;
    let new_changed_text = text.get(usize::try_from(resplit.rescanned.start).ok()?..usize::try_from(resplit.rescanned.end).ok()?)?;
    if old_changed_text.contains("include") || new_changed_text.contains("include") {
        return None;
    }

    // Outline ONLY the changed part(s) and assemble them with `Assembled`.
    let mut part_outlines: blaze_own::Vec<(u32, blaze_zir::file_items::Outline<'_>), &Frame> =
        blaze_own::Vec::with_capacity_in(changed_new_parts.len(), scratch);
    for p in changed_new_parts.iter() {
        let rel_base = p.range.start.checked_sub(resplit.rescanned.start)?;
        let part_text = text.get(usize::try_from(p.range.start).ok()?..usize::try_from(p.range.end).ok()?)?;
        let out = blaze_zir::file_items::outline_item(part_text, edition, erased.handle());
        if !out.file_attrs().is_empty() || !out.own_flags().is_empty() || !out.errors().is_empty() {
            return None;
        }
        part_outlines.push((rel_base, out));
    }
    let assembled = blaze_zir::Assembled::new(
        part_outlines.iter().map(|(base, out)| (*base, out)),
        erased.handle(),
    );
    let changed_outline = assembled.to_outline(erased.handle());
    if !changed_outline.file_attrs().is_empty()
        || !changed_outline.own_flags().is_empty()
        || !changed_outline.errors().is_empty()
        || has_file_part_item(changed_outline.items())
    {
        return None;
    }
    let old_item_count = usize::try_from(old_item_end.checked_sub(old_item_start)?).ok()?;
    if changed_outline.items().len() != old_item_count {
        return None;
    }

    // Verify top-level item identity, disambiguator invariance, and surface invariance.
    let mut skip_until: usize = 0;
    let mut prev_top_end_old: usize = 0;
    let mut prev_top_end_new: usize = 0;
    let mut top_trivia_equal = true;
    for (local_idx, new_item) in changed_outline.items().iter().enumerate() {
        let old_idx_u32 = old_item_start.checked_add(u32::try_from(local_idx).ok()?)?;
        let old_fi = prev_view.item(blaze_surface::ItemIndex(old_idx_u32))?;
        let old_item = old_fi.item;
        if old_item.kind() != new_item.kind()
            || matches!(
                old_item.detail,
                blaze_surface::ItemDetail::Mod { inline: false, .. }
                    | blaze_surface::ItemDetail::MacroCall { .. }
            )
        {
            return None;
        }
        let expected_old_parent = new_item
            .parent
            .map(|p| p.0.checked_add(old_item_start).map(blaze_surface::ItemIndex));
        let expected_old_parent = match expected_old_parent {
            None => None,
            Some(Some(idx)) => Some(idx),
            Some(None) => return None,
        };
        if old_item.parent != expected_old_parent {
            return None;
        }
        if new_item.parent.is_none() {
            let new_name = new_item.name?;
            if old_item.disambiguator != 0 || old_item.name.is_none() {
                return None;
            }
            if old_fi.name != new_item.text(new_changed_text, new_name) {
                return None;
            }
            let old_rel_start = usize::try_from(old_item.range.start.checked_sub(old_start)?).ok()?;
            let old_rel_end = usize::try_from(old_item.range.end.checked_sub(old_start)?).ok()?;
            let new_rel_start = usize::try_from(new_item.range.start).ok()?;
            let new_rel_end = usize::try_from(new_item.range.end).ok()?;
            if old_changed_text.get(prev_top_end_old..old_rel_start)
                != new_changed_text.get(prev_top_end_new..new_rel_start)
            {
                top_trivia_equal = false;
            }
            prev_top_end_old = old_rel_end;
            prev_top_end_new = new_rel_end;
        }
        if local_idx >= skip_until {
            let old_names = sidecar.name_digest(usize::try_from(old_idx_u32).ok()?)?;
            let new_names = changed_outline.names_digest(blaze_surface::ItemIndex(u32::try_from(local_idx).ok()?));
            if old_names != new_names {
                return None;
            }
            if new_item.kind() == blaze_surface::ItemKind::Function {
                skip_until = new_item.end.at().max(local_idx + 1);
            }
        }
    }
    if old_changed_text.get(prev_top_end_old..) != new_changed_text.get(prev_top_end_new..) {
        top_trivia_equal = false;
    }

    // Check lint incremental preconditions when linting is enabled.
    let file_sig = crate::signature::SignatureFile::new(path.as_bytes());
    let file_subject = file_sig.subject();
    let marks = crate::lints::marks_of(text, text);
    if let Some(rules) = lints {
        if !top_trivia_equal || crate::lints::reads_own_heads(marks, path) {
            return None;
        }
        let marked_rules = marks.rules(rules);
        if marked_rules.runs(blaze_lint::Rule::UnusedImport)
            || (marked_rules.runs(blaze_lint::Rule::VariantCount) && text.contains("enum"))
            || (marked_rules.runs(blaze_lint::Rule::PreferBstdBattery)
                && changed_outline.items().iter().any(|item| {
                    item.parent.is_none()
                        && matches!(
                            item.kind(),
                            blaze_surface::ItemKind::Use
                                | blaze_surface::ItemKind::Module
                                | blaze_surface::ItemKind::ExternCrate
                        )
                }))
        {
            return None;
        }
    }

    // Splice `FileItems` items and attrs arrays.
    let old_attr_count = old_attr_end.checked_sub(old_attr_start)?;
    let mut new_changed_attrs_len = 0u32;
    for (_, part_out) in part_outlines.iter() {
        for item in part_out.items() {
            new_changed_attrs_len = new_changed_attrs_len.checked_add(u32::try_from(part_out.attrs(item).len()).ok()?)?;
        }
    }
    // Verify total attrs in `changed_outline` by scanning its items (attrs are contiguous).
    let mut changed_attrs: blaze_own::Vec<blaze_surface::Attr, &Frame> =
        blaze_own::Vec::with_capacity_in(usize::try_from(new_changed_attrs_len).ok()?, scratch);
    let mut new_items: blaze_own::Vec<blaze_surface::Item, &Frame> =
        blaze_own::Vec::with_capacity_in(prev_view.len(), scratch);
    let mut all_attrs: blaze_own::Vec<blaze_surface::Attr, &Frame> =
        blaze_own::Vec::new_in(scratch);

    let attr_delta: i64 = i64::from(new_changed_attrs_len).checked_sub(i64::from(old_attr_count))?;
    let mut prefix_items_iter = prev_view.items();
    let prefix_item_n = usize::try_from(old_item_start).ok()?;
    for _ in 0..prefix_item_n {
        let fi = prefix_items_iter.next()?;
        let start = u32::try_from(all_attrs.len()).ok()?;
        for attr in prev_view.attrs(&fi.item) {
            all_attrs.push(attr);
        }
        let end = u32::try_from(all_attrs.len()).ok()?;
        let mut item = fi.item;
        item.attrs = blaze_surface::AttrSpan { start, end };
        new_items.push(item);
    }
    for _ in 0..old_item_count {
        let _ = prefix_items_iter.next()?;
    }
    for new_item in changed_outline.items() {
        let start = u32::try_from(all_attrs.len()).ok()?;
        for &attr in changed_outline.attrs(new_item) {
            all_attrs.push(attr);
            changed_attrs.push(attr);
        }
        let end = u32::try_from(all_attrs.len()).ok()?;
        let mut item = *new_item;
        item.range = item.range.shifted(resplit.rescanned.start);
        item.parent = match item.parent {
            None => None,
            Some(p) => Some(blaze_surface::ItemIndex(p.0.checked_add(old_item_start)?)),
        };
        item.end = blaze_surface::ItemIndex(item.end.0.checked_add(old_item_start)?);
        item.attrs = blaze_surface::AttrSpan { start, end };
        new_items.push(item);
    }
    if u32::try_from(changed_attrs.len()).ok()? != new_changed_attrs_len {
        return None;
    }
    for fi in prefix_items_iter {
        let start = u32::try_from(all_attrs.len()).ok()?;
        for attr in prev_view.attrs(&fi.item) {
            all_attrs.push(attr);
        }
        let end = u32::try_from(all_attrs.len()).ok()?;
        let mut item = fi.item;
        item.range = blaze_surface::Range::new(
            shift_u32_signed(item.range.start, delta)?,
            shift_u32_signed(item.range.end, delta)?,
        );
        item.attrs = blaze_surface::AttrSpan { start, end };
        new_items.push(item);
    }

    let payload_bytes = blaze_surface::FileItems {
        file: expect,
        text,
        items: new_items.as_slice(),
        attrs: all_attrs.as_slice(),
        file_attrs: blaze_surface::AttrSpan::default(),
        errors: &[],
        messages: &[],
        file_flags: prev_view.own_flags(),
    }
    .write(erased.handle())
    .ok()?;

    // Splice `parts`: keep unchanged parts (shifting `place >= old_end` by `delta`),
    // regenerate only the changed part(s)' `BodyCheck`, `Signature`, and `Lint` unit parts.
    let file_lint_name = crate::lints::file_lints_name(file_subject);
    let unit_0_name = crate::lints::unit_name_of(file_subject, None);
    let mut parts: Vec<blaze_drive::Part, SharedAlloc<'h>> = Vec::with_capacity_in(prev_record.parts.len(), alloc);
    let mut lint_units: blaze_own::Vec<blaze_drive::Part, &Frame> = blaze_own::Vec::new_in(scratch);
    let mut kept_surface = false;

    for &part in prev_record.parts.iter() {
        match part.name.kind {
            Kind::Surface => {
                kept_surface = true;
                parts.push(part);
            }
            Kind::Lint => {
                if lints.is_none() || part.name == file_lint_name {
                    continue;
                }
                if part.name == unit_0_name {
                    lint_units.push(part);
                } else if part.place < old_start {
                    lint_units.push(part);
                } else if part.place >= old_end {
                    let mut moved = part;
                    moved.place = shift_u32_signed(moved.place, delta)?;
                    lint_units.push(moved);
                }
            }
            Kind::BodyCheck | Kind::Signature => {
                if part.place < old_start {
                    parts.push(part);
                } else if part.place >= old_end {
                    let mut moved = part;
                    moved.place = shift_u32_signed(moved.place, delta)?;
                    parts.push(moved);
                }
            }
            _ => {
                let mut moved = part;
                if moved.place >= old_end {
                    moved.place = shift_u32_signed(moved.place, delta)?;
                }
                parts.push(moved);
            }
        }
    }
    if !kept_surface {
        return None;
    }

    // Add fresh `BodyCheck` and `Signature` parts from `changed_outline`.
    for item in changed_outline.items() {
        if work::checked_body(&changed_outline, item).is_some()
            || work::expansion_entry(&changed_outline, item, new_changed_text)
        {
            let name = work::body_name(job_name, &changed_outline, item, new_changed_text);
            let place = resplit.rescanned.start.checked_add(item.range.start)?;
            parts.push(blaze_drive::Part {
                name,
                locate: Locate::Source(crate::body_types::body_source(item.hash)),
                place,
            });
        }
    }
    for (index, item) in changed_outline.items().iter().enumerate() {
        if crate::signature::is_signature_entry(&changed_outline, item) {
            let at = blaze_surface::ItemIndex(u32::try_from(index).ok()?);
            let name = file_sig.entry(&changed_outline, item, new_changed_text);
            let place = resplit.rescanned.start.checked_add(item.range.start)?;
            parts.push(blaze_drive::Part {
                name,
                locate: Locate::Source(crate::engine_heads::outline_head_source(&changed_outline, at, new_changed_text)),
                place,
            });
        }
    }

    // Add fresh `Lint` unit parts from `changed_outline` and rebuild `file_part` in exact unit order.
    if let Some(rules) = lints.as_ref() {
        let marked_rules = marks.rules(*rules);
        let file_battery_bound = if marked_rules.runs(blaze_lint::Rule::PreferBstdBattery)
            && marks.scope(crate::lints::file_scope(path)).test == blaze_lint::TestBits::NONE
        {
            blaze_lint::module_battery_bound(new_items.as_slice(), 0, text)
        } else {
            0
        };
        let mut fresh_lints: blaze_own::Vec<blaze_drive::Part, &Frame> = blaze_own::Vec::new_in(scratch);
        crate::lints::parts_with_battery_bound::<crate::lints::Keyed, _>(
            &changed_outline,
            new_changed_text,
            path,
            file_subject,
            marks,
            rules,
            file_battery_bound,
            erased.handle(),
            &mut fresh_lints,
        )
        .ok()?;
        for part in fresh_lints.into_iter().skip(1) {
            let mut moved = part;
            moved.place = resplit.rescanned.start.checked_add(moved.place)?;
            lint_units.push(moved);
        }
        lint_units.sort_unstable_by_key(|p| (p.name != unit_0_name, p.place));
        let whole_lint = crate::lints::file_part(file_subject, lint_units.as_slice());
        parts.extend(lint_units.iter().copied());
        parts.push(whole_lint);
    }

    parts.sort_unstable_by_key(|part| part.name);
    let mut made = work::Record::new_in(job_name, alloc);
    made.out = work::parts_out(&parts);
    made.parts = parts;
    made.payload.extend_from_slice(&payload_bytes);
    made.paths.extend_from_slice(&prev_record.paths);
    made.path_bytes.extend_from_slice(&prev_record.path_bytes);

    // Build updated `"BFR1"` sidecar so the next edit (even after a reboot) stays on `resplit`.
    let mut next_meta: blaze_own::Vec<SidecarPart, &Frame> = blaze_own::Vec::with_capacity_in(resplit.parts.len(), scratch);
    next_meta.extend_from_slice(&prev_meta[..prefix_parts]);
    let mut cur_item = old_item_start;
    let mut cur_attr = old_attr_start;
    for (p, (_, part_out)) in changed_new_parts.iter().zip(part_outlines.iter()) {
        let n_items = u32::try_from(part_out.items().len()).ok()?;
        let mut n_attrs = 0u32;
        for item in part_out.items() {
            n_attrs = n_attrs.checked_add(u32::try_from(part_out.attrs(item).len()).ok()?)?;
        }
        next_meta.push(SidecarPart {
            range: p.range,
            digest: p.digest,
            item_start: cur_item,
            item_end: cur_item.checked_add(n_items)?,
            attr_start: cur_attr,
            attr_end: cur_attr.checked_add(n_attrs)?,
        });
        cur_item = cur_item.checked_add(n_items)?;
        cur_attr = cur_attr.checked_add(n_attrs)?;
    }
    for (p, old_p) in resplit.parts[new_suffix_start..].iter().zip(prev_meta[old_suffix_start..].iter()) {
        next_meta.push(SidecarPart {
            range: p.range,
            digest: p.digest,
            item_start: old_p.item_start,
            item_end: old_p.item_end,
            attr_start: shift_u32_signed(old_p.attr_start, attr_delta)?,
            attr_end: shift_u32_signed(old_p.attr_end, attr_delta)?,
        });
    }
    let mut next_names: blaze_own::Vec<blaze_ids::ContentId, &Frame> = blaze_own::Vec::with_capacity_in(sidecar.item_count, scratch);
    for i in 0..sidecar.item_count {
        next_names.push(sidecar.name_digest(i)?);
    }
    let next_sidecar = encode_resplit_sidecar(edition_byte, flags, text, next_meta.as_slice(), next_names.as_slice(), scratch, alloc)?;
    Some((made, next_sidecar))
}

struct FileOutlinePool<'c, 'h> {
    cx: &'c Cx,
    workers: NonZeroU32,
    alloc: SharedAlloc<'h>,
}

impl blaze_zir::OutlinePar for FileOutlinePool<'_, '_> {
    fn shared_alloc(&self) -> SharedAlloc<'_> {
        self.alloc
    }

    fn for_each_mut<T: Send>(&self, jobs: &mut [T], work: impl Fn(&mut T, blaze_own::Alloc<'_>) + Sync) {
        let grain = crate::par_split::balanced_grain(jobs.len(), self.workers, 1);
        crate::par_split::for_each_mut_with::<_, _, bstd::task::TaskError, _, _>(
            self.cx,
            self.workers,
            jobs,
            grain,
            "outline huge-file batch",
            64 << 10,
            || Ok(Frame::new(bstd::mem::Tag::Query).expect("large-file outline worker frame")),
            |_cx, _, batch, frame| {
                for job in batch {
                    let scratch = frame.reset_guard(16 << 20);
                    let erased = blaze_own::Erased::new(&*scratch);
                    work(job, erased.handle());
                }
                Ok(())
            },
        )
        .expect("large-file outline worker batch");
    }
}

/// Cold or structural large-file outline: split, outline and hash on the live pool, then
/// build the BFR1 sidecar and the same record as the whole-file parser.
#[expect(clippy::too_many_arguments, reason = "parallel huge-file outline edge")]
fn outline_large_file_parallel<'h>(
    cx: &Cx,
    job_name: Name,
    path: &str,
    edition_byte: u8,
    edition: blaze_surface::Edition,
    flags: u8,
    expect: blaze_ids::ContentId,
    text: &str,
    lints: Option<blaze_lint::RuleSet>,
    workers: NonZeroU32,
    scratch: &Frame,
    alloc: SharedAlloc<'h>,
) -> (Option<Result<work::Record<SharedAlloc<'h>>, Why>>, Option<blaze_own::Arc<[u8], SharedAlloc<'h>>>) {
    let erased = blaze_own::Erased::new(scratch);
    let par = FileOutlinePool { cx, workers, alloc };
    let chunks = usize::try_from(workers.get()).unwrap_or(usize::MAX);
    let (whole, ranges) = blaze_zir::file_items::outline_parallel_with_ranges(
        text, edition, blaze_zir::Bodies::Skipped, blaze_zir::Extensions::NONE,
        chunks, &par, erased.handle(),
    );
    if ranges.is_empty() {
        return (None, None);
    }
    let ranges_slice = ranges.as_slice();
    let mut digests: blaze_own::Vec<blaze_ids::ContentId, &Frame> = blaze_own::Vec::with_capacity_in(ranges.len(), scratch);
    digests.resize(ranges.len(), blaze_ids::ContentId([0; 32]));
    if ranges.len() >= 16 && workers.get() > 1 {
        let grain = crate::par_split::balanced_grain(ranges.len(), workers, 8);
        let text_bytes = text.as_bytes();
        crate::par_split::for_each_mut::<_, bstd::task::TaskError, _>(
            cx,
            workers,
            digests.as_mut_slice(),
            grain,
            "outline huge-file part digests",
            64 << 10,
            |_cx: &Cx, base: usize, slice: &mut [blaze_ids::ContentId]| {
                for (offset, slot) in slice.iter_mut().enumerate() {
                    if let Some(r) = ranges_slice.get(base + offset)
                        && let (Ok(start), Ok(end)) = (usize::try_from(r.start), usize::try_from(r.end))
                        && let Some(bytes) = text_bytes.get(start..end)
                    {
                        *slot = blaze_zir::part_digest(bytes);
                    }
                }
                Ok(())
            },
        ).expect("large-file part digest batch");
    } else {
        blaze_zir::part_digests::<blaze_zir::SideBySide>(text.as_bytes(), ranges_slice, digests.as_mut_slice());
    }

    let sidecar = if whole.file_attrs().is_empty() && whole.errors().is_empty() {
        let mut meta: blaze_own::Vec<SidecarPart, &Frame> = blaze_own::Vec::with_capacity_in(ranges.len(), scratch);
        let items = whole.items();
        let mut item_cursor = 0usize;
        let mut cur_attr = 0u32;
        let mut ok = true;
        for (r, d) in ranges_slice.iter().zip(digests.iter()) {
            let Ok(item_start) = u32::try_from(item_cursor) else { ok = false; break };
            let attr_start = cur_attr;
            while let Some(item) = items.get(item_cursor) {
                if item.range.start >= r.end {
                    break;
                }
                if item.range.start < r.start || item.range.end > r.end {
                    ok = false;
                    break;
                }
                let Some(next) = u32::try_from(whole.attrs(item).len()).ok().and_then(|n| cur_attr.checked_add(n)) else {
                    ok = false;
                    break;
                };
                cur_attr = next;
                item_cursor += 1;
            }
            if !ok {
                break;
            }
            let Ok(item_end) = u32::try_from(item_cursor) else { ok = false; break };
            meta.push(SidecarPart {
                range: *r,
                digest: *d,
                item_start,
                item_end,
                attr_start,
                attr_end: cur_attr,
            });
        }
        if item_cursor != items.len() {
            ok = false;
        }
        if ok {
            let mut names: blaze_own::Vec<blaze_ids::ContentId, &Frame> = blaze_own::Vec::with_capacity_in(whole.items().len(), scratch);
            for i in 0..whole.items().len() {
                if let Ok(idx) = u32::try_from(i) {
                    names.push(whole.names_digest(blaze_surface::ItemIndex(idx)));
                }
            }
            if names.len() == whole.items().len() {
                encode_resplit_sidecar(edition_byte, flags, text, meta.as_slice(), names.as_slice(), scratch, alloc)
            } else {
                None
            }
        } else {
            None
        }
    } else {
        None
    };
    let record = record_from_clean_outline(job_name, path, expect, text, &whole, lints, scratch, alloc);
    (record, sidecar)
}

/// One file probed and outlined, on a worker, in its task's frame; the record in `alloc`.
/// `known`: the slot as the sweep found it today, so it is not probed again. `lints`: the rule
/// set the request runs (lints.rs `of_root`), for which the outline lists its lint units.
fn outline_one<'h>(cx: &Cx, root: &Dir<ReadWrite>, stamps: &FromMeta, want: &Want<'_>, known: Option<sweep::Probed>, lints: Option<blaze_lint::RuleSet>, alloc: SharedAlloc<'h>) -> Result<(Outlined<'h>, sweep::Probed), Stopped> {
    let (one, probed, _) = outline_one_extra(cx, root, stamps, want, known, lints, None, NonZeroU32::MIN, alloc)?;
    Ok((one, probed))
}

/// [`outline_one`] with incremental huge-file `blaze_zir::resplit` + `"BFR1"` sidecars and
/// zero-copy in-hand file bytes forwarded to `LintsStage`.
#[expect(clippy::too_many_arguments, reason = "file outline worker edge with optional resplit base")]
fn outline_one_extra<'h>(
    cx: &Cx,
    root: &Dir<ReadWrite>,
    stamps: &FromMeta,
    want: &Want<'_>,
    known: Option<sweep::Probed>,
    lints: Option<blaze_lint::RuleSet>,
    stored: Option<&crate::engine_answer::Stored<'_>>,
    workers: NonZeroU32,
    alloc: SharedAlloc<'h>,
) -> Result<(Outlined<'h>, sweep::Probed, OutlineExtra<'h>), Stopped> {
    let scratch = cx.frame();
    let slot = core::str::from_utf8(want.slot).map_err(|why| Stopped::PathNotUtf8 { valid: why.valid_up_to(), len: want.slot.len() })?;
    let probed = match known {
        Some(probed) => probed,
        None => sweep::probe_slot(cx, root, stamps, slot, want.module, scratch).map_err(Stopped::Unread)?,
    };
    let (flags, _, raw_source) = probed;
    let mut path = SVec::new_in(alloc);
    path.extend_from_slice(&sweep::real_path(slot, flags, scratch));
    if flags & sweep::ABSENT != 0 && !crate::data_include::is_data(want.edition) {
        let mut made = work::Record::new_in(want.name, alloc);
        made.out = absent_module_out();
        let source = crate::engine_tasks::edition_source(raw_source, want.edition);
        let outline_source = want.outline_source(source, flags);
        return Ok((Outlined { name: want.name, path, source, outline_source, edition: want.edition, made: Ok(made) }, probed, OutlineExtra::default()));
    }
    let blaze_edition = work::FileEdition::from_byte(want.edition).is_some_and(|edition| edition.blaze.is_some());
    let effective_lints = if want.external && !blaze_edition { None } else { lints };
    let edition_source_id = crate::engine_tasks::edition_source(raw_source, want.edition);
    let outline_source = want.outline_source(edition_source_id, flags);
    let mut extra = OutlineExtra::default();

    // Fast path for normal Rust source files: read & verify once in `scratch`, capture verified
    // bytes for `LintsStage::keep_text`, and engage `resplit` / parallel `Assembled` for large
    // files (`>= 64 KiB`).
    if flags & (sweep::ABSENT | sweep::BOTH) == 0
        && !crate::data_include::is_data(want.edition)
        && let Ok(real_path_str) = core::str::from_utf8(&path)
    {
        let mut bytes = bstd::mem::Bytes::new_in(scratch, "a source file");
        crate::sweep::read_checkout_file(cx, root, real_path_str, &mut bytes).map_err(Stopped::Unread)?;
        if blaze_ids::ContentId::of(crate::sweep::FILE_DOMAIN, bytes.as_slice()) != raw_source {
            return Ok((
                Outlined { name: want.name, path, source: edition_source_id, outline_source, edition: want.edition, made: Err(Why::Changed) },
                probed,
                extra,
            ));
        }
        if effective_lints.is_some()
            && bytes.as_slice().len() <= MAX_IN_HAND_LINT_BYTES
            && let Ok(arc) = blaze_own::Arc::try_from_slice_in(bytes.as_slice(), SharedAlloc::global())
        {
            extra.lint_text = Some((want.name, edition_source_id, arc));
        }
        if let Ok(text) = core::str::from_utf8(bytes.as_slice())
            && u32::try_from(text.len()).is_ok()
            && let Some(file_edition) = work::FileEdition::from_byte(want.edition)
        {
            let edition = file_edition.syntax;
            let plain_rust = file_edition.blaze.is_none()
                && blaze_zir::detect_blaze_extensions(text) == blaze_zir::Extensions::NONE;
            if text.len() >= HUGE_FILE_RESPLIT_BYTES && plain_rust {
                // Isolate large-file fast-path scratch allocations from the task's bump frame so
                // a `None` fallthrough (e.g., `mod foo;` / `include`) or unwind never leaks frame
                // headroom into `work::outline_file`.
                if let Some(last) = stored
                    && let Ok(resplit_frame) = Frame::with_reserve(scratch.reserved(), bstd::mem::Tag::Other)
                    && let Ok(Some((record, sidecar))) = work::unwinding(|| {
                        try_resplit_outline(want.name, real_path_str, want.edition, edition, flags, raw_source, text, effective_lints, last, &resplit_frame, alloc)
                    })
                {
                    extra.sidecar = Some((want.name, sidecar));
                    return Ok((
                        Outlined { name: want.name, path, source: edition_source_id, outline_source, edition: want.edition, made: Ok(record) },
                        probed,
                        extra,
                    ));
                }
                if let Ok(large_frame) = Frame::with_reserve(scratch.reserved(), bstd::mem::Tag::Other)
                    && let Ok((maybe_record, maybe_sidecar)) = work::unwinding(|| {
                        outline_large_file_parallel(cx, want.name, real_path_str, want.edition, edition, flags, raw_source, text, effective_lints, workers, &large_frame, alloc)
                    })
                {
                    if let Some(sidecar) = maybe_sidecar {
                        extra.sidecar = Some((want.name, sidecar));
                    }
                    if let Some(made) = maybe_record {
                        return Ok((
                            Outlined { name: want.name, path, source: edition_source_id, outline_source, edition: want.edition, made },
                            probed,
                            extra,
                        ));
                    }
                }
            } else if plain_rust {
                let fast = work::unwinding(|| {
                    let erased = blaze_own::Erased::new(scratch);
                    let outline = blaze_zir::file_items::outline(text, edition, erased.handle());
                    record_from_clean_outline(want.name, real_path_str, raw_source, text, &outline, effective_lints, scratch, alloc)
                });
                if let Ok(Some(made)) = fast {
                    return Ok((
                        Outlined { name: want.name, path, source: edition_source_id, outline_source, edition: want.edition, made },
                        probed,
                        extra,
                    ));
                }
            }
        }
    }

    let job = Job {
        name: want.name,
        slot,
        flags,
        edition: want.edition,
        expect: raw_source,
        lints: effective_lints,
    };
    let made = match work::unwinding(|| work::outline_file(cx, root, &job, scratch, alloc)) {
        Ok(Ok(made)) => made,
        Ok(Err(Unread::Changed)) => Err(Why::Changed),
        Ok(Err(error)) => return Err(Stopped::Unread(error)),
        Err(work::Panicked) => Err(Why::Panicked { used: scratch.peak() as u64, limit: scratch.reserved() as u64 }),
    };
    Ok((Outlined { name: want.name, path, source: edition_source_id, outline_source, edition: want.edition, made }, probed, extra))
}

/// A file a crate's names found (D161, engine_names.rs `Job::run`), as the walk would have
/// wanted it ([`Want`]): its slot (a module's `x.rs` for `x/mod.rs` too), whether a `mod` names
/// it, its edition byte (its crate's; a data file's `DATA_FILE`), and its crate's root file.
pub(crate) struct FoundWant<'p> {
    pub(crate) slot: &'p str,
    pub(crate) module: bool,
    pub(crate) edition: u8,
    pub(crate) root: Name,
    pub(crate) external: bool,
}

/// One found file probed and outlined, on the names worker that found it, in its task's frame,
/// as [`plan`] outlines a file the walk reached ([`outline_one`]: one code, so the outline, its
/// source and its key are a literal `mod`'s); the record in `alloc`. Filed after the names by
/// [`serve_found`].
pub(crate) fn outline_found<'h>(cx: &Cx, root: &Dir<ReadWrite>, stamps: &FromMeta, found: &FoundWant<'_>, plants: OutlinePlants, alloc: SharedAlloc<'h>) -> Result<(Outlined<'h>, sweep::Probed), Unread> {
    let want = Want {
        name: Name::file(found.slot.as_bytes()),
        slot: found.slot.as_bytes(),
        module: found.module,
        edition: found.edition,
        root: found.root,
        found: 0,
        external: found.external,
        #[cfg(test)]
        text_only_outline: plants.text_only_outline,
    };
    match outline_one(cx, root, stamps, &want, None, plants.lints, alloc) {
        Ok(one) => Ok(one),
        Err(Stopped::Unread(error)) => Err(error),
        // `want.slot` is the bytes of `found.slot`, a `&str`, copied above.
        Err(Stopped::PathNotUtf8 { .. }) => unreachable!("outline_found: the slot was copied from a `&str`, so it is UTF-8"),
    }
}

#[cfg(test)]
mod path_text_tests {
    use super::{EngineCheckError, slot_str};
    use blaze_drive::Name;

    /// A slot that is not UTF-8 is a typed error naming the file, how far it is text, and the
    /// site: never a fixed sentence that says which of a dozen places refused it.
    #[test]
    fn a_path_not_utf8_names_the_file_and_the_site() {
        let name = Name::file(b"a/b.rs");
        let refused = slot_str(b"a/\xffb.rs", Some(name), "plan").expect_err("not UTF-8");
        assert!(matches!(refused, EngineCheckError::PathNotUtf8 { name: Some(got), valid: 2, len: 7, at: "plan" } if got == name), "{refused:?}");
        let said = std::format!("{refused}");
        assert!(said.contains("its first 2 of 7 bytes") && said.contains("`plan`"), "{said}");
        assert_eq!(slot_str(b"a/b.rs", None, "plan").expect("UTF-8"), "a/b.rs");
    }
}

#[cfg(test)]
mod ready_notes_tests {
    use super::{has_outside_notes, unread_outside_notes};
    use blaze_drive::{Kind, Name};
    use blaze_ids::ContentId;
    use bstd::mem::Frame;

    /// When `last_lines` has zero `Outside` (`Class::Told` on `Kind::BodyCheck`) notes — even if
    /// it holds normal body findings/notes — `has_outside_notes` is false and
    /// `unread_outside_notes` returns empty without hashing unread submodules. When an `Outside`
    /// note is present, only the matching unread note(s) are returned sorted.
    #[test]
    fn unread_outside_notes_skips_when_zero_and_filters_when_present() {
        let frame = Frame::with_reserve(1 << 20, bstd::mem::Tag::Other).expect("test frame");
        let alloc = blaze_own::testing::heap().shared();
        let slots: std::vec::Vec<std::string::String> = (0..500).map(|i| std::format!("src/m{i}.rs")).collect();

        // 1. None: 0 outside notes.
        assert!(!has_outside_notes(None));
        let empty = unread_outside_notes(None, slots.iter().map(|s| (s.as_str(), 0u8)), &frame, alloc);
        assert!(empty.is_empty());

        // 2. Last lines with non-Told BodyCheck entries only: still 0 outside notes.
        let mut lines_no_outside = crate::engine_lines::Lines::new_in(alloc);
        let body = Name::new(Kind::BodyCheck, ContentId::of("body warning", b"fn_a"));
        lines_no_outside.note(body, crate::engine_lines::Class::Unchecked, b"normal body note");
        let (_, raw_no_outside) = lines_no_outside.record();
        let last_no_outside = crate::engine_lines::decode_in_frame(&raw_no_outside, &frame, alloc).expect("decode");
        assert!(!has_outside_notes(Some(&last_no_outside)), "non-Told BodyCheck note is not an Outside note");
        let skipped = unread_outside_notes(Some(&last_no_outside), slots.iter().map(|s| (s.as_str(), 0u8)), &frame, alloc);
        assert!(skipped.is_empty(), "must skip unread.notes when 0 Outside notes exist");

        // 3. Last lines with 1 Outside note (`Class::Told`) for `src/m42.rs`: returns ONLY that note.
        let mut lines_with_outside = crate::engine_lines::Lines::new_in(alloc);
        let outside_42 = crate::engine_body_plan::note_name(b"src/m42.rs");
        lines_with_outside.note(outside_42, crate::engine_lines::Class::Told, b"file `src/m42.rs`: no unit holds it");
        let (_, raw_with_outside) = lines_with_outside.record();
        let last_with_outside = crate::engine_lines::decode_in_frame(&raw_with_outside, &frame, alloc).expect("decode");
        assert!(has_outside_notes(Some(&last_with_outside)));
        let found = unread_outside_notes(Some(&last_with_outside), slots.iter().map(|s| (s.as_str(), 0u8)), &frame, alloc);
        assert_eq!(found.as_slice(), &[outside_42], "must retain only the unread Outside note present in last_lines");
    }
}

#[cfg(test)]
mod r4_tests {
    use bstd::fs::{Content, Durable};
    use bstd::io::{Io, Limits, SimWorld};
    use bstd::mem::{Frame, TASK_FRAME};
    use bstd::path::Path;
    use bstd::test::BUDGET;

    use super::{CheckScope, Opts, Place, REQUEST_FRAME, check, manifest_dir_for, resolve_test_target_selection};
    use crate::phases::Phases;
    use crate::test_args::TestTargetFilter;

    const TEST_CFG: &[(&str, Option<&str>)] = &[("panic", Some("unwind")), ("target_os", Some("macos")), ("unix", None)];

    fn write_file(io: &Io, rel: &str, text: &str) {
        write_file_in(io, "ws", rel, text);
    }

    fn write_file_in(io: &Io, checkout: &str, rel: &str, text: &str) {
        let cx = io.cx(BUDGET, TASK_FRAME).expect("cx");
        let path = Path::new(&std::format!("{checkout}/{rel}")).expect("path");
        io.need_fs()
            .expect("fs")
            .root()
            .publish(&cx, &path, Content::bytes(text.as_bytes()), Durable::No)
            .expect("write");
    }

    fn read_profile(io: &Io) -> std::string::String {
        let cx = io.cx(BUDGET, TASK_FRAME).expect("cx");
        let path = Path::new(&std::format!("ws/{}", crate::print::PROFILE)).expect("profile path");
        let mut bytes = bstd::mem::Bytes::new_in(cx.frame(), "profile");
        io.need_fs().expect("fs").root().read_all(&cx, &path, &mut bytes).expect("read profile");
        std::string::String::from_utf8(bytes.as_slice().to_vec()).expect("utf8 profile")
    }

    fn install_test_shelf(io: &Io) -> blaze_toolchain::ToolchainId {
        let (id, files) = blaze_world::fixture::shelf(
            crate::graph::TRIPLE,
            blaze_world::fixture::STD,
            TEST_CFG,
            blaze_own::testing::heap().alloc(),
        );
        for (name, bytes) in files {
            let cx = io.cx(BUDGET, TASK_FRAME).expect("cx");
            let path = Path::new(&std::format!("h/{}/{name}", crate::toolchain::SHELF)).expect("shelf path");
            io.need_fs()
                .expect("fs")
                .root()
                .publish(&cx, &path, Content::bytes(&bytes), Durable::No)
                .expect("write shelf");
        }
        id
    }

    fn run_check(io: &Io, toolchain: blaze_toolchain::ToolchainId, scope: CheckScope<'static>) -> (u32, super::Checked) {
        run_check_opts(io, toolchain, scope, false, Some(crate::engine_ready_edit::Driver::Phases))
    }

    fn run_check_opts(
        io: &Io,
        toolchain: blaze_toolchain::ToolchainId,
        scope: CheckScope<'static>,
        skip_lints: bool,
        driver: Option<crate::engine_ready_edit::Driver>,
    ) -> (u32, super::Checked) {
        run_check_in(io, "ws", toolchain, scope, skip_lints, driver)
    }

    fn run_check_in(
        io: &Io,
        checkout: &'static str,
        toolchain: blaze_toolchain::ToolchainId,
        scope: CheckScope<'static>,
        skip_lints: bool,
        driver: Option<crate::engine_ready_edit::Driver>,
    ) -> (u32, super::Checked) {
        let cx = io.cx(BUDGET, TASK_FRAME).expect("cx");
        let fs = io.need_fs().expect("fs");
        let root = fs.open_dir(&cx, &Path::new(checkout).expect("checkout")).expect("open checkout");
        let out = io.need_out().expect("out");
        let err = io.need_err().expect("err");
        let host = io.need_host().expect("host");
        let mut rng = io.need_rng().expect("rng");
        let mut phases = std::boxed::Box::new(Phases::new(io.need_clock().expect("clock")));
        let req_frame: &'static Frame = std::boxed::Box::leak(std::boxed::Box::new(
            Frame::with_reserve(REQUEST_FRAME, bstd::mem::Tag::Other).expect("request frame"),
        ));
        let producers = blaze_ids::producer::Producers::for_tests(b"r4-test");
        let opts = Opts {
            tools: crate::engine_store::tools(&crate::home::tools(&producers, crate::lints::Lints::NONE.rules)),
            producers,
            workers: core::num::NonZeroU32::new(1).expect("1 worker"),
            toolchain,
            heap: blaze_own::testing::heap(),
            place: Place {
                checkout,
                served: crate::engine_script_reads::Served::Simulated,
                cert_file: None,
                cert_dir: None,
                rustflags: blaze_manifest::rustflags::RustflagsEnv::default(),
                home: Some("/h"),
                blaze_home: None,
                max_store_bytes: None,
                cargo_home: None,
                start: Some("/"),
                sdk: crate::sdk::NONE_IN_TESTS,
                linux_sysroot: Ok(None),
                exe_dir: Err(crate::fetch::ExeDirWhy::NotRead),
                lan_peer: crate::fetch::LanPeerConfig::DISABLED,
                shelf_mode: blaze_proc_macro::clang_shelf::ShelfMode::Offline,
                target: crate::graph::TargetTriple::host().unwrap_or(crate::graph::TargetTriple::Aarch64AppleDarwin),
                target_given: false,
                target_sysroot_env: None,
                darwin_sysroot_env: None,
            },
            fresh: false,
            heads_from: crate::engine_seeds::HeadsFrom::Frozen,
            head_units: crate::engine_heads::HeadUnits::Each,
            head_jobs: crate::engine_heads::HeadJobs::RULE,
            head_sources: crate::engine_heads_once::Sources::Job,
            frame: req_frame,
            scope_reads: crate::engine_scope_reads::ScopeReadsAs::DEFAULT,
            unreadable: None,
            body_locals: blaze_ladder::front2::tables::seeds::BodyLocals::Lowered,
            status: crate::engine_status::Asking::NONE,
            origin: None,
            remote_cas: None,
            names_oracle: crate::engine_names::NamesOracle::Off,
            reflect_patches: blaze_proc_macro::hook::ComptimePatch::On,
            driver,
            ready_plant: crate::engine_ready_edit::CommitPlant::None,
            scope,
            skip_lints,
        };
        let mut shown = crate::print::Shown::new(
            blaze_report::frame::Caps::LINES,
            blaze_report::frame::plain::View::Person,
            "/ws",
            cx.frame(),
        );
        let checked = check(&cx, &fs, &host, &mut rng, None, None, &root, opts, &mut shown, &mut phases, &out, &err)
            .expect("check succeeds");
        (shown.counts.errors, checked)
    }

    #[test]
    fn manifest_dir_for_picks_longest_path_segment_prefix() {
        let dirs = ["", "vendor/foo", "vendor/foo/sub", "crates/app"];
        assert_eq!(manifest_dir_for(&dirs, "src/lib.rs"), Some(""));
        assert_eq!(manifest_dir_for(&dirs, "vendor/foo/src/lib.rs"), Some("vendor/foo"));
        assert_eq!(manifest_dir_for(&dirs, "vendor/foo/sub/src/lib.rs"), Some("vendor/foo/sub"));
        // Must NOT match `vendor/foo` as a prefix of `vendor/foobar/src/lib.rs` (segment boundary).
        assert_eq!(manifest_dir_for(&dirs, "vendor/foobar/src/lib.rs"), Some(""));
        let no_root = ["vendor/foo"];
        assert_eq!(manifest_dir_for(&no_root, "vendor/foobar/src/lib.rs"), None);
    }

    /// Target-scoped `blaze test --lib` / `--test <name>` / `--bin <name>`: resolves exact target
    /// roots, refuses missing targets by name (Rule 3), and checks ONLY the selected target(s) +
    /// deps so unchecked broken sibling integration tests are neither walked nor checked.
    #[test]
    fn target_scoped_test_selection_and_check_scope_skip_unchecked_siblings() {
        let io = Io::simulated(SimWorld::new(401, Limits::USUAL));
        let toolchain = install_test_shelf(&io);
        write_file(&io, "Cargo.toml", "[workspace]\nmembers = [\"pkg\", \"binonly\"]\nresolver = \"2\"\n");
        write_file(&io, "pkg/Cargo.toml", "[package]\nname = \"pkg\"\nversion = \"0.1.0\"\nedition = \"2024\"\n");
        write_file(&io, "pkg/src/lib.rs", "pub fn val() -> u32 { 7 }\n#[cfg(test)]\nmod tests {\n    pub fn ok() -> u32 { super::val() }\n}\n");
        write_file(&io, "pkg/src/bin/tool.rs", "fn main() { let _ = pkg::val(); }\n");
        write_file(&io, "pkg/tests/it_ok.rs", "fn it_passes() -> u32 { pkg::val() }\n");
        write_file(&io, "pkg/tests/it_broken.rs", "fn broken() { let _ = } }\n");
        write_file(&io, "binonly/Cargo.toml", "[package]\nname = \"binonly\"\nversion = \"0.1.0\"\nedition = \"2024\"\n");
        write_file(&io, "binonly/src/main.rs", "fn main() {}\n");

        let cx = io.cx(BUDGET, TASK_FRAME).expect("cx");
        let fs = io.need_fs().expect("fs");
        let root = fs.open_dir(&cx, &Path::new("ws").expect("ws")).expect("open ws");
        let frame = Frame::with_reserve(2 << 20, bstd::mem::Tag::Other).expect("frame");
        let pkg_select = crate::run_package::Select { test_packages: &["pkg"], ..crate::run_package::Select::NONE };

        let (lib_scope, lib_pkgs) = resolve_test_target_selection(
            &cx,
            &root,
            pkg_select,
            TestTargetFilter { lib: true, doc: false, tests: &[], bins: &[] },
            &frame,
        )
        .expect("--lib selection");
        assert_eq!(lib_pkgs, &["pkg"]);
        assert!(matches!(lib_scope, CheckScope::Test { packages: &["pkg"], bin: None, bin_roots: &["pkg/src/lib.rs"] }));

        let (it_scope, _) = resolve_test_target_selection(
            &cx,
            &root,
            pkg_select,
            TestTargetFilter { lib: false, doc: false, tests: &["it_ok"], bins: &[] },
            &frame,
        )
        .expect("--test it_ok selection");
        assert!(matches!(it_scope, CheckScope::Test { packages: &["pkg"], bin: None, bin_roots: &["pkg/tests/it_ok.rs"] }));

        let (bin_scope, _) = resolve_test_target_selection(
            &cx,
            &root,
            pkg_select,
            TestTargetFilter { lib: false, doc: false, tests: &[], bins: &["tool"] },
            &frame,
        )
        .expect("--bin tool selection");
        assert!(matches!(bin_scope, CheckScope::Test { packages: &["pkg"], bin: Some("tool"), bin_roots: &["pkg/src/bin/tool.rs"] }));

        // Refused by name when target does not exist (Rule 3).
        match bstd::test::expect_err(resolve_test_target_selection(
            &cx,
            &root,
            pkg_select,
            TestTargetFilter { lib: false, doc: false, tests: &["nonexistent"], bins: &[] },
            &frame,
        )) {
            crate::CliError::Program(refused) => assert!(refused.why.contains("nonexistent"), "{refused}"),
            other => panic!("expected Program(ManifestRefused) containing nonexistent, got {other}"),
        }

        let binonly_select = crate::run_package::Select { test_packages: &["binonly"], ..crate::run_package::Select::NONE };
        match bstd::test::expect_err(resolve_test_target_selection(
            &cx,
            &root,
            binonly_select,
            TestTargetFilter { lib: true, doc: false, tests: &[], bins: &[] },
            &frame,
        )) {
            crate::CliError::Program(refused) => assert!(refused.why.contains("--lib"), "{refused}"),
            other => panic!("expected Program(ManifestRefused) containing --lib, got {other}"),
        }

        // Checking `--lib` or `--test it_ok` skips `tests/it_broken.rs` (0 errors).
        let (lib_errors, _) = run_check(
            &io,
            toolchain,
            CheckScope::Test { packages: &["pkg"], bin: None, bin_roots: &["pkg/src/lib.rs"] },
        );
        assert_eq!(lib_errors, 0, "--lib must not check broken sibling integration test");

        let (it_ok_errors, _) = run_check(
            &io,
            toolchain,
            CheckScope::Test { packages: &["pkg"], bin: None, bin_roots: &["pkg/tests/it_ok.rs"] },
        );
        assert_eq!(it_ok_errors, 0, "--test it_ok must not check broken sibling integration test");

        // Control: checking `--test it_broken` DOES report the error in `it_broken.rs`.
        let (it_broken_errors, _) = run_check(
            &io,
            toolchain,
            CheckScope::Test { packages: &["pkg"], bin: None, bin_roots: &["pkg/tests/it_broken.rs"] },
        );
        assert!(it_broken_errors > 0, "control: --test it_broken must check it_broken.rs and report its error");
    }

    /// Unchanged-layout standing read-back skips `units: the workspace's layout` on a 1-body edit
    /// even when the workspace contains a non-member checkout path dependency (`vendor/ext`)
    /// alongside a proc-macro member and a `Cargo.lock` (both whole and scoped checks) — and
    /// editing a manifest (`vendor/ext/Cargo.toml`) invalidates `stood` and forces full
    /// `units::lay` recomputation (Rule 21 control).
    #[test]
    fn unchanged_layout_read_back_skips_units_lay_with_external_path_dep_and_invalidates_on_manifest_edit() {
        const LAYOUT_SPAN: &str = "units: the workspace's layout";
        let trace_mark = |io: &Io| io.trace(|trace| trace.records().len());
        let layout_opens_since = |io: &Io, mark: usize| {
            io.trace(|trace| {
                let since = trace.records().get(mark..).unwrap_or(&[]);
                since
                    .iter()
                    .filter(|record| matches!(record.kind, bstd::trace::RecordKind::Opened { .. }) && record.span == LAYOUT_SPAN)
                    .count()
            })
        };

        let limits = Limits { trace_most: 1 << 20, ..Limits::USUAL };
        let io = Io::simulated(SimWorld::new(402, limits));
        let toolchain = install_test_shelf(&io);
        write_file(
            &io,
            "Cargo.toml",
            "[workspace]\nmembers = [\"app\", \"pm\"]\nexclude = [\"vendor/ext\"]\nresolver = \"2\"\n",
        );
        write_file(
            &io,
            "app/Cargo.toml",
            "[package]\nname = \"app\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\n[dependencies]\next = { path = \"../vendor/ext\" }\n",
        );
        write_file(&io, "app/src/lib.rs", "pub fn answer() -> u32 { ext::base() + 1 }\n");
        write_file(
            &io,
            "pm/Cargo.toml",
            "[package]\nname = \"pm\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\n[lib]\nproc-macro = true\n",
        );
        write_file(&io, "pm/src/lib.rs", "pub fn helper() -> u32 { 1 }\n");
        write_file(
            &io,
            "vendor/ext/Cargo.toml",
            "[package]\nname = \"ext\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
        );
        write_file(&io, "vendor/ext/src/lib.rs", "pub fn base() -> u32 { 41 }\n");
        write_file(
            &io,
            "Cargo.lock",
            "version = 4\n\n[[package]]\nname = \"app\"\nversion = \"0.1.0\"\ndependencies = [\n \"ext\",\n]\n\n[[package]]\nname = \"ext\"\nversion = \"0.1.0\"\n\n[[package]]\nname = \"pm\"\nversion = \"0.1.0\"\n",
        );

        let cold_mark = trace_mark(&io);
        let (err0, cold) = run_check(&io, toolchain, CheckScope::Whole);
        assert_eq!(err0, 0, "cold check clean");
        assert_eq!(cold.units.discovered, 1);
        assert!(layout_opens_since(&io, cold_mark) >= 1, "cold check must open units::lay");

        // Advance simulated clock so file stamps settle, then edit 1 body in `app/src/lib.rs`.
        io.with_sim(|sim| sim.advance(core::time::Duration::from_secs(2))).expect("advance simulated clock");
        write_file(&io, "app/src/lib.rs", "pub fn answer() -> u32 { ext::base() + 2 }\n");
        let edit_mark = trace_mark(&io);
        let (err1, edit) = run_check(&io, toolchain, CheckScope::Whole);
        assert_eq!(err1, 0, "edit check clean");
        assert!(edit.plan.stood, "unchanged layout must keep `stood`");
        assert_eq!(edit.units.read_back, 1, "standing read-back must reuse stored UnitGraph");
        assert_eq!(layout_opens_since(&io, edit_mark), 0, "unchanged layout must skip units::lay");
        let prof1 = read_profile(&io);
        assert!(prof1.contains("layout (standing read-back)"), "expected standing read-back in profile:\n{prof1}");

        // Scoped `-p app` edit also hits standing read-back without falling back to `units::lay`.
        io.with_sim(|sim| sim.advance(core::time::Duration::from_secs(2))).expect("advance simulated clock");
        write_file(&io, "app/src/lib.rs", "pub fn answer() -> u32 { ext::base() + 3 }\n");
        let scoped_mark = trace_mark(&io);
        let (err_scoped, scoped_edit) = run_check(
            &io,
            toolchain,
            CheckScope::Test { packages: &["app"], bin: None, bin_roots: &["app/src/lib.rs"] },
        );
        assert_eq!(err_scoped, 0, "scoped edit check clean");
        assert!(scoped_edit.plan.stood, "scoped unchanged layout must keep `stood`");
        assert_eq!(scoped_edit.units.read_back, 1, "scoped standing read-back must reuse stored UnitGraph");
        assert_eq!(layout_opens_since(&io, scoped_mark), 0, "scoped unchanged layout must skip units::lay");
        let prof_scoped = read_profile(&io);
        assert!(prof_scoped.contains("layout (standing read-back)"), "expected scoped standing read-back:\n{prof_scoped}");

        // Rule 21 invalidation control: editing `vendor/ext/Cargo.toml` must invalidate `stood`
        // and force full `units::lay`.
        io.with_sim(|sim| sim.advance(core::time::Duration::from_secs(2))).expect("advance simulated clock");
        write_file(
            &io,
            "vendor/ext/Cargo.toml",
            "# edited manifest\n[package]\nname = \"ext\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
        );
        let manifest_mark = trace_mark(&io);
        let (err2, manifest_edit) = run_check(&io, toolchain, CheckScope::Whole);
        assert_eq!(err2, 0, "manifest edit check clean");
        assert!(!manifest_edit.plan.stood, "manifest edit must invalidate `stood`");
        assert!(layout_opens_since(&io, manifest_mark) >= 1, "manifest edit must re-run units::lay");
        assert_eq!(io.trace(|trace| trace.dropped()), 0, "trace must not drop spans");
        let prof2 = read_profile(&io);
        assert!(prof2.contains(LAYOUT_SPAN), "manifest edit must record units::lay in profile:\n{prof2}");
    }

    /// Rule 23 causal test for Front-End Speedrun Part 2 (demand-driven dependency body checking):
    /// 1. Under `CheckScope::Bin` + `skip_lints = true` (what `check_for_start` runs for
    ///    `blaze build` / `blaze run` / `--aot-experimental`), `dep_lib`'s 11 functions (`used` +
    ///    `dead_0..dead_9`) plan **0** eager `Stage::Bodies` tasks (`eager_dep_bodies_skipped == 11`),
    ///    while `app`'s own 2 bodies (`main` + `app_unused`) ARE eagerly checked.
    /// 2. Repeat start hits the fast certificate (`entered == 0`).
    /// 3. `blaze check` (`CheckScope::Whole`, `skip_lints = false`) is 100% unchanged: it NEVER
    ///    falsely certifies from the `Bin` start answer and eagerly checks ALL 11 `dep_lib` bodies.
    /// 4. Target-package Rule 4 parity: a type error AND a borrow error inside `app`'s own UNUSED
    ///    function are STILL caught eagerly by `CheckScope::Bin` + `skip_lints = true`.
    /// 5. Causal proof on `dep_lib::dead_0`: planting a type error inside unused `dep_lib::dead_0`
    ///    does NOT enter `dep_lib` bodies during `CheckScope::Bin` start (`eager_dep_bodies_skipped == 11`),
    ///    while `blaze check` (`CheckScope::Whole`) catches it eagerly.
    #[test]
    fn demand_driven_dep_bodies_skips_dep_stage_bodies_catches_target_errors_and_preserves_blaze_check() {
        let io = Io::simulated(SimWorld::new(77, Limits::USUAL));
        let toolchain = install_test_shelf(&io);

        let dep_clean = "\
pub fn used() -> u32 { 42 }
pub fn dead_0() -> u32 { 0 }
pub fn dead_1() -> u32 { 1 }
pub fn dead_2() -> u32 { 2 }
pub fn dead_3() -> u32 { 3 }
pub fn dead_4() -> u32 { 4 }
pub fn dead_5() -> u32 { 5 }
pub fn dead_6() -> u32 { 6 }
pub fn dead_7() -> u32 { 7 }
pub fn dead_8() -> u32 { 8 }
pub fn dead_9() -> u32 { 9 }
";
        let app_clean = "\
fn app_unused() -> u32 { 7 }
fn main() { let _ = dep_lib::used(); }
";

        write_file(
            &io,
            "Cargo.toml",
            "[workspace]\nmembers = [\"dep_lib\", \"app\"]\nresolver = \"2\"\n",
        );
        write_file(
            &io,
            "Cargo.lock",
            "version = 4\n\n[[package]]\nname = \"dep_lib\"\nversion = \"0.1.0\"\n\n[[package]]\nname = \"app\"\nversion = \"0.1.0\"\ndependencies = [\"dep_lib\"]\n",
        );
        write_file(
            &io,
            "dep_lib/Cargo.toml",
            "[package]\nname = \"dep_lib\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
        );
        write_file(&io, "dep_lib/src/lib.rs", dep_clean);
        write_file(
            &io,
            "app/Cargo.toml",
            "[package]\nname = \"app\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\n[dependencies]\ndep_lib = { path = \"../dep_lib\" }\n",
        );
        write_file(&io, "app/src/main.rs", app_clean);

        let bin_scope = CheckScope::Bin { package: "app", root: "app/src/main.rs" };

        // 1. Cold `check_for_start` (`CheckScope::Bin` + `skip_lints = true`):
        //    0 eager `Stage::Bodies` tasks for `dep_lib` (`eager_dep_bodies_skipped == 11`),
        //    only `app`'s 2 bodies entered, and `dep_lib` heads still ran.
        let (bin_errs, bin_cold) = run_check_opts(&io, toolchain, bin_scope, true, None);
        assert_eq!((bin_errs, bin_cold.failures), (0, 0), "cold bin start must be clean");
        assert_eq!(
            bin_cold.eager_dep_bodies_skipped, 11,
            "all 11 dep_lib bodies (used + dead_0..dead_9) must skip eager Stage::Bodies"
        );
        assert_eq!(
            bin_cold.stages[blaze_engine::Stage::Bodies.index()].entered, 2,
            "only app's 2 bodies (main + app_unused) may enter eager Stage::Bodies; dep_lib must have 0"
        );
        assert!(
            bin_cold.stages[blaze_engine::Stage::Heads.index()].entered > 0,
            "Stage::Heads must still run for scoped crates"
        );

        // 2. Repeat `check_for_start` hits the fast certificate (0 tasks entered).
        let (repeat_errs, bin_repeat) = run_check_opts(&io, toolchain, bin_scope, true, None);
        assert_eq!((repeat_errs, bin_repeat.failures), (0, 0));
        assert!(bin_repeat.certified, "repeat bin start must hit certificate");
        assert_eq!(bin_repeat.entered, 0);

        // 3. `blaze check` (`CheckScope::Whole`, `skip_lints = false`) is 100% unchanged:
        //    never certifies from `CheckScope::Bin`, skips 0 dep bodies, checks all 11 dep_lib bodies!
        let (whole_errs, whole_checked) = run_check_opts(&io, toolchain, CheckScope::Whole, false, None);
        assert_eq!((whole_errs, whole_checked.failures), (0, 0));
        assert!(!whole_checked.certified, "blaze check must never certify from a narrower Bin start answer");
        assert_eq!(whole_checked.eager_dep_bodies_skipped, 0, "blaze check must skip 0 dep bodies");
        assert!(
            whole_checked.stages[blaze_engine::Stage::Bodies.index()].entered >= 11,
            "blaze check must eagerly check all 11 dep_lib bodies (entered={})",
            whole_checked.stages[blaze_engine::Stage::Bodies.index()].entered
        );

        // 4. Target-package Rule 4 parity (type error in unused `app` fn caught eagerly).
        io.with_sim(|sim| sim.advance(core::time::Duration::from_secs(2))).expect("advance simulated clock");
        write_file(
            &io,
            "app/src/main.rs",
            "fn app_unused() -> u32 { true }\nfn main() { let _ = dep_lib::used(); }\n",
        );
        let (target_ty_errs, target_ty_checked) = run_check_opts(&io, toolchain, bin_scope, true, None);
        assert!(
            target_ty_errs > 0,
            "type error in app's own unused fn must be caught eagerly by check_for_start (errs={target_ty_errs}, status={:?})",
            target_ty_checked.status
        );

        // 5. Target-package Rule 4 parity (borrow error in unused `app` fn caught eagerly).
        io.with_sim(|sim| sim.advance(core::time::Duration::from_secs(2))).expect("advance simulated clock");
        write_file(
            &io,
            "app/src/main.rs",
            "fn app_unused() -> u32 { let mut x = 1u32; let r1 = &mut x; let r2 = &mut x; *r1 = 2; *r2 = 3; x }\nfn main() { let _ = dep_lib::used(); }\n",
        );
        let (target_bc_errs, target_bc_checked) = run_check_opts(&io, toolchain, bin_scope, true, None);
        assert!(
            target_bc_errs > 0,
            "borrow error in app's own unused fn must be caught eagerly by check_for_start (errs={target_bc_errs}, status={:?})",
            target_bc_checked.status
        );

        // 6. Causal control: restore clean `app`, plant a type error inside UNUSED `dep_lib::dead_0`.
        //    `check_for_start` (`Bin` + `skip_lints`) skips `dep_lib` bodies (`eager_dep_bodies_skipped == 11`,
        //    0 errors in `check_for_start`), while `blaze check` (`Whole`) still catches `dead_0`'s error!
        io.with_sim(|sim| sim.advance(core::time::Duration::from_secs(2))).expect("advance simulated clock");
        write_file(&io, "app/src/main.rs", app_clean);
        write_file(
            &io,
            "dep_lib/src/lib.rs",
            &dep_clean.replace("pub fn dead_0() -> u32 { 0 }", "pub fn dead_0() -> u32 { true }"),
        );
        let (dead_bin_errs, dead_bin_checked) = run_check_opts(&io, toolchain, bin_scope, true, None);
        assert_eq!(
            (dead_bin_errs, dead_bin_checked.failures),
            (0, 0),
            "unused dep_lib::dead_0 must not be eagerly body-checked during CheckScope::Bin start"
        );
        assert_eq!(
            dead_bin_checked.eager_dep_bodies_skipped, 11,
            "all 11 dep_lib bodies must remain skipped on Ready/Phases edit"
        );
        let (dead_whole_errs, _) = run_check_opts(&io, toolchain, CheckScope::Whole, false, None);
        assert!(
            dead_whole_errs > 0,
            "blaze check (CheckScope::Whole) must still eagerly catch dep_lib::dead_0's type error"
        );
    }

    /// Regression + Rule 23 causal test for false-positive `error[unused-dependency]` when a
    /// scoped `blaze test --test <it>` shares `~/.blaze/store` with a prior whole-workspace check
    /// (`own_whole` or another worktree's `BASES_ROOT`):
    ///
    /// - `dep` declares `[dev-dependencies] util` and references `util::magic()` ONLY inside a
    ///   `#[cfg(test)]` body in `dep/src/lib.rs`, while also having integration test `dep/tests/it.rs`.
    /// - After a whole-workspace check populates the shared store, `preserve_standing_sibling_names`
    ///   keeps `dep`'s unit-test `CrateScope` alive during `CheckScope::Test { bin_roots: &["dep/tests/it.rs"] }`
    ///   even though `dep`'s unit-test `Heads`/`Bodies` are outside `scoped`.
    /// - `unused_deps::member_checked_completely` MUST respect `scoped` and never falsely flag
    ///   `util` as unused (either on an edited same-checkout scoped test or on a second worktree
    ///   sharing the store), while a genuinely unused dev-dependency IS still denied under
    ///   `CheckScope::Whole`.
    #[test]
    fn scoped_test_on_shared_store_never_emits_false_positive_unused_dependency() {
        let io = Io::simulated(SimWorld::new(88, Limits::USUAL));
        let toolchain = install_test_shelf(&io);

        let seed_ws = |dir: &str| {
            write_file_in(&io, dir, "Cargo.toml", "[workspace]\nmembers = [\"util\", \"dep\"]\nresolver = \"2\"\n");
            write_file_in(
                &io,
                dir,
                "Cargo.lock",
                "version = 4\n\n[[package]]\nname = \"util\"\nversion = \"0.1.0\"\n\n[[package]]\nname = \"dep\"\nversion = \"0.1.0\"\ndependencies = [\"util\"]\n",
            );
            write_file_in(&io, dir, "util/Cargo.toml", "[package]\nname = \"util\"\nversion = \"0.1.0\"\nedition = \"2024\"\n");
            write_file_in(&io, dir, "util/src/lib.rs", "pub fn magic() -> u32 { 42 }\n");
            write_file_in(
                &io,
                dir,
                "dep/Cargo.toml",
                "[package]\nname = \"dep\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\n[dev-dependencies]\nutil = { path = \"../util\" }\n",
            );
            write_file_in(
                &io,
                dir,
                "dep/src/lib.rs",
                "pub fn value() -> u32 { 7 }\n\n#[cfg(test)]\nmod tests {\n    #[test]\n    fn unit_uses_util() {\n        let _ = util::magic();\n    }\n}\n",
            );
            write_file_in(
                &io,
                dir,
                "dep/tests/it.rs",
                "#[test]\nfn integration_ok() {\n    let _ = dep::value();\n}\n",
            );
        };

        seed_ws("wt_a");
        seed_ws("wt_b");

        // 1. Whole-workspace check in `wt_a` populates the shared store + `BASES_ROOT`.
        let (whole_errs, whole_checked) = run_check_in(&io, "wt_a", toolchain, CheckScope::Whole, false, None);
        assert_eq!((whole_errs, whole_checked.failures), (0, 0), "whole check in wt_a must pass");

        let it_scope = CheckScope::Test {
            packages: &["dep", "util"],
            bin: None,
            bin_roots: &["dep/tests/it.rs"],
        };

        // 2. Same-checkout scoped test after editing `dep/tests/it.rs` (forces Phases with
        //    `preserve_standing_sibling_names` over `wt_a`'s standing `own_whole` answer!).
        io.with_sim(|sim| sim.advance(core::time::Duration::from_secs(2))).expect("advance simulated clock");
        write_file_in(
            &io,
            "wt_a",
            "dep/tests/it.rs",
            "// edited\n#[test]\nfn integration_ok() {\n    let _ = dep::value();\n}\n",
        );
        let (same_errs, same_checked) = run_check_in(&io, "wt_a", toolchain, it_scope, false, None);
        assert_eq!(
            (same_errs, same_checked.failures),
            (0, 0),
            "scoped --test it after whole check must NEVER emit false-positive unused-dependency"
        );

        // 3. Cross-worktree (`wt_b`) scoped test sharing the store after an edit to `dep/tests/it.rs`
        //    (forces `OtherCheckout` base narrowing with `preserve_standing_sibling_names`!).
        write_file_in(
            &io,
            "wt_b",
            "dep/tests/it.rs",
            "// wt_b edit\n#[test]\nfn integration_ok() {\n    let _ = dep::value();\n}\n",
        );
        let (cross_errs, cross_checked) = run_check_in(&io, "wt_b", toolchain, it_scope, false, None);
        assert_eq!(
            (cross_errs, cross_checked.failures),
            (0, 0),
            "cross-worktree scoped --test it sharing store must NEVER emit false-positive unused-dependency"
        );

        // 4. Causal control: removing `util::magic()` from `dep/src/lib.rs` makes `util` genuinely
        //    unused, which `CheckScope::Whole` MUST still catch and deny!
        io.with_sim(|sim| sim.advance(core::time::Duration::from_secs(2))).expect("advance simulated clock");
        write_file_in(
            &io,
            "wt_a",
            "dep/src/lib.rs",
            "pub fn value() -> u32 { 7 }\n\n#[cfg(test)]\nmod tests {\n    #[test]\n    fn unit_no_util() {\n        let _ = super::value();\n    }\n}\n",
        );
        let (real_unused_errs, _) = run_check_in(&io, "wt_a", toolchain, CheckScope::Whole, false, None);
        assert!(
            real_unused_errs > 0,
            "CheckScope::Whole must still deny a genuinely unused dev-dependency"
        );
    }

    /// Rule 23 causal proof of cross-worktree shared-store cache reuse (`wt_a` -> `wt_b` / `wt_c`):
    /// - `wt_a` runs a cold `CheckScope::Whole` build (`entered > 0`).
    /// - Fresh `wt_b` (identical files, distinct checkout directory) running scoped `CheckScope::Test`
    ///   adopts `wt_a`'s whole-workspace base under `wt_b`'s `whole_root` with **100% cache reuse**
    ///   (`certified == true`, `entered == 0`, `used_whole_root == true`).
    /// - Fresh `wt_c` (identical files, distinct checkout directory) running scoped `CheckScope::Bin`
    ///   (`skip_lints = true`) likewise adopts with **100% cache reuse** (`certified == true`,
    ///   `entered == 0`, `used_whole_root == true`).
    /// - Subsequent `CheckScope::Whole` in `wt_b` hits `wt_b`'s own adopted `whole_root` directly
    ///   (`certified == true`, `entered == 0`), and a 1-file edit in `wt_b` re-enters only that
    ///   file's tasks (>90% reuse).
    #[test]
    fn cross_worktree_shared_store_achieves_100pct_reuse_across_whole_test_and_bin_scopes() {
        let io = Io::simulated(SimWorld::new(99, Limits::USUAL));
        let toolchain = install_test_shelf(&io);

        let seed_ws = |dir: &str| {
            write_file_in(&io, dir, "Cargo.toml", "[workspace]\nmembers = [\"dep\", \"app\"]\nresolver = \"2\"\n");
            write_file_in(
                &io,
                dir,
                "Cargo.lock",
                "version = 4\n\n[[package]]\nname = \"dep\"\nversion = \"0.1.0\"\n\n[[package]]\nname = \"app\"\nversion = \"0.1.0\"\ndependencies = [\"dep\"]\n",
            );
            write_file_in(&io, dir, "dep/Cargo.toml", "[package]\nname = \"dep\"\nversion = \"0.1.0\"\nedition = \"2024\"\n");
            write_file_in(&io, dir, "dep/src/lib.rs", "pub fn value() -> u32 { 7 }\n");
            write_file_in(
                &io,
                dir,
                "app/Cargo.toml",
                "[package]\nname = \"app\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\n[dependencies]\ndep = { path = \"../dep\" }\n",
            );
            write_file_in(&io, dir, "app/src/main.rs", "fn main() { let _ = dep::value(); }\n");
        };

        seed_ws("wt_a");
        seed_ws("wt_b");
        seed_ws("wt_c");

        // 1. Cold whole-workspace check in `wt_a`.
        let (errs_a, cold_a) = run_check_in(&io, "wt_a", toolchain, CheckScope::Whole, false, None);
        assert_eq!((errs_a, cold_a.failures), (0, 0));
        assert!(cold_a.entered > 0, "cold wt_a must build tasks (entered={})", cold_a.entered);

        // 2. Fresh `wt_b` running scoped `CheckScope::Test` achieves 100% reuse via `adopt_certified`.
        let test_scope = CheckScope::Test { packages: &["app"], bin: None, bin_roots: &[] };
        let (errs_b_test, b_test) = run_check_in(&io, "wt_b", toolchain, test_scope, false, None);
        assert_eq!((errs_b_test, b_test.failures), (0, 0));
        assert!(b_test.certified, "fresh wt_b scoped test must certify from wt_a's shared whole base");
        assert_eq!(b_test.entered, 0, "fresh wt_b scoped test must rebuild 0 tasks");
        assert!(b_test.used_whole_root, "fresh wt_b scoped test must adopt into wt_b's whole_root");

        // 3. Fresh `wt_c` running scoped `CheckScope::Bin` (`skip_lints = true`) achieves 100% reuse.
        let bin_scope = CheckScope::Bin { package: "app", root: "app/src/main.rs" };
        let (errs_c_bin, c_bin) = run_check_in(&io, "wt_c", toolchain, bin_scope, true, None);
        assert_eq!((errs_c_bin, c_bin.failures), (0, 0));
        assert!(c_bin.certified, "fresh wt_c scoped bin must certify from wt_a's shared whole base");
        assert_eq!(c_bin.entered, 0, "fresh wt_c scoped bin must rebuild 0 tasks");
        assert!(c_bin.used_whole_root, "fresh wt_c scoped bin must adopt into wt_c's whole_root");

        // 4. Subsequent `CheckScope::Whole` in `wt_b` hits its adopted `whole_root` with 0 rebuilt.
        let (errs_b_whole, b_whole) = run_check_in(&io, "wt_b", toolchain, CheckScope::Whole, false, None);
        assert_eq!((errs_b_whole, b_whole.failures), (0, 0));
        assert!(b_whole.certified, "wt_b whole check must hit its adopted whole_root");
        assert_eq!(b_whole.entered, 0);

        // 5. 1-file body edit in `wt_b`: only that file's tasks enter (>90% cache reuse).
        io.with_sim(|sim| sim.advance(core::time::Duration::from_secs(2))).expect("advance simulated clock");
        write_file_in(&io, "wt_b", "app/src/main.rs", "fn main() { let _ = dep::value() + 1; }\n");
        let (errs_b_edit, b_edit) = run_check_in(&io, "wt_b", toolchain, CheckScope::Whole, false, None);
        assert_eq!((errs_b_edit, b_edit.failures), (0, 0));
        assert!(b_edit.entered > 0 && b_edit.entered <= 4, "1-file edit in wt_b should enter <= 4 tasks, got {} (vs cold {})", b_edit.entered, cold_a.entered);
    }

    /// End-to-end prevent-by-construction test for pruning unreachable `[dev-dependencies]` and
    /// disabled optional `build.rs` scripts across `CheckScope::Bin`, `CheckScope::Export`, and
    /// `CheckScope::Test`:
    /// - `app` (`[[bin]] app`) depends on `dep_a` and has `[dev-dependencies] app_dev`.
    /// - `dep_a` has `[dev-dependencies] broken_dev` (with `build.rs`) and disabled optional
    ///   `opt_dep` (with `build.rs`).
    /// - `other` enables `dep_a/opt_dep`.
    ///
    /// Proves:
    /// 1. `CheckScope::Bin` (`blaze build -p app --bin app`) and `CheckScope::Export`
    ///    (`blaze build --aot-experimental -p app --bin app`) plan 0 `Stage::Scripts` tasks and
    ///    enter 0 build scripts, succeeding cleanly even when `app_dev` has a type error or
    ///    `build.rs` and `broken_dev`/`opt_dep` have `build.rs`.
    /// 2. `CheckScope::Test { packages: &["app"], .. }` (`blaze test -p app`) includes `app`'s
    ///    own `[dev-dependencies]` (`app_dev`), while STILL planning 0 `Stage::Scripts` tasks for
    ///    `dep_a`'s `[dev-dependencies]` (`broken_dev`) and disabled `opt_dep`.
    #[test]
    fn bin_scope_prunes_dev_and_disabled_opt_build_scripts_and_test_scope_keeps_only_root_dev_deps() {
        let scripts_planned = |checked: &Checked| -> u32 {
            checked
                .phases
                .iter()
                .filter(|(p, _, _)| p.stage == blaze_engine::Stage::Scripts)
                .map(|(_, planned, _)| *planned)
                .sum()
        };

        let io = Io::simulated(SimWorld::new(107, Limits::USUAL));
        let toolchain = install_test_shelf(&io);

        let seed = |dir: &str, app_dev_has_script: bool| {
            write_file_in(
                &io,
                dir,
                "Cargo.toml",
                "[workspace]\nmembers = [\"app\", \"dep_a\", \"app_dev\", \"broken_dev\", \"opt_dep\", \"other\"]\nresolver = \"2\"\n",
            );
            write_file_in(
                &io,
                dir,
                "Cargo.lock",
                "\
version = 4

[[package]]
name = \"app\"
version = \"0.1.0\"
dependencies = [\"app_dev\", \"dep_a\"]

[[package]]
name = \"app_dev\"
version = \"0.1.0\"

[[package]]
name = \"broken_dev\"
version = \"0.1.0\"

[[package]]
name = \"dep_a\"
version = \"0.1.0\"
dependencies = [\"broken_dev\", \"opt_dep\"]

[[package]]
name = \"opt_dep\"
version = \"0.1.0\"

[[package]]
name = \"other\"
version = \"0.1.0\"
dependencies = [\"dep_a\"]
",
            );
            write_file_in(
                &io,
                dir,
                "app/Cargo.toml",
                "[package]\nname = \"app\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\n[[bin]]\nname = \"app\"\npath = \"src/main.rs\"\n\n[dependencies]\ndep_a = { path = \"../dep_a\" }\n\n[dev-dependencies]\napp_dev = { path = \"../app_dev\" }\n",
            );
            write_file_in(
                &io,
                dir,
                "app/src/main.rs",
                "fn main() { let _ = dep_a::val(); }\n#[cfg(test)]\nmod tests {\n    #[test]\n    fn uses_own_dev_dep() { let _: u32 = app_dev::helper(); }\n}\n",
            );
            write_file_in(
                &io,
                dir,
                "dep_a/Cargo.toml",
                "[package]\nname = \"dep_a\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\n[dependencies]\nopt_dep = { path = \"../opt_dep\", optional = true }\n\n[dev-dependencies]\nbroken_dev = { path = \"../broken_dev\" }\n",
            );
            write_file_in(&io, dir, "dep_a/src/lib.rs", "pub fn val() -> u32 { 42 }\n");
            if app_dev_has_script {
                write_file_in(
                    &io,
                    dir,
                    "app_dev/Cargo.toml",
                    "[package]\nname = \"app_dev\"\nversion = \"0.1.0\"\nedition = \"2024\"\nbuild = \"build.rs\"\n",
                );
                write_file_in(&io, dir, "app_dev/build.rs", "fn main() {}\n");
            } else {
                write_file_in(
                    &io,
                    dir,
                    "app_dev/Cargo.toml",
                    "[package]\nname = \"app_dev\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
                );
            }
            write_file_in(&io, dir, "app_dev/src/lib.rs", "pub fn helper() -> u32 { 7 }\n");
            write_file_in(
                &io,
                dir,
                "broken_dev/Cargo.toml",
                "[package]\nname = \"broken_dev\"\nversion = \"0.1.0\"\nedition = \"2024\"\nbuild = \"build.rs\"\n",
            );
            write_file_in(&io, dir, "broken_dev/build.rs", "fn main() { panic!(\"must never run\"); }\n");
            write_file_in(&io, dir, "broken_dev/src/lib.rs", "pub fn broken() {}\n");
            write_file_in(
                &io,
                dir,
                "opt_dep/Cargo.toml",
                "[package]\nname = \"opt_dep\"\nversion = \"0.1.0\"\nedition = \"2024\"\nbuild = \"build.rs\"\n",
            );
            write_file_in(&io, dir, "opt_dep/build.rs", "fn main() { panic!(\"must never run\"); }\n");
            write_file_in(&io, dir, "opt_dep/src/lib.rs", "pub fn opt() {}\n");
            write_file_in(
                &io,
                dir,
                "other/Cargo.toml",
                "[package]\nname = \"other\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\n[dependencies]\ndep_a = { path = \"../dep_a\", features = [\"opt_dep\"] }\n",
            );
            write_file_in(&io, dir, "other/src/lib.rs", "pub fn o() -> u32 { dep_a::val() }\n");
        };

        // Workspace A: `app_dev` has no build.rs; `broken_dev` and `opt_dep` DO have build.rs.
        seed("ws_a", false);
        let bin_scope = CheckScope::Bin { package: "app", root: "app/src/main.rs" };
        let (bin_errs, bin_checked) = run_check_in(&io, "ws_a", toolchain, bin_scope, true, None);
        assert_eq!((bin_errs, bin_checked.failures), (0, 0), "build -p app --bin app must succeed cleanly");
        assert_eq!(scripts_planned(&bin_checked), 0, "build -p app --bin app must plan 0 Stage::Scripts tasks");
        assert_eq!(bin_checked.stages[blaze_engine::Stage::Scripts.index()].entered, 0);

        let export_scope = CheckScope::Export { package: "app", root: "app/src/main.rs" };
        let (exp_errs, exp_checked) = run_check_in(&io, "ws_a", toolchain, export_scope, true, None);
        assert_eq!((exp_errs, exp_checked.failures), (0, 0), "export -p app --bin app must succeed cleanly");
        assert_eq!(scripts_planned(&exp_checked), 0, "export -p app --bin app must plan 0 Stage::Scripts tasks");
        assert_eq!(exp_checked.stages[blaze_engine::Stage::Scripts.index()].entered, 0);

        // `blaze test -p app`: includes `app`'s own `[dev-dependencies]` (`app_dev` compiles cleanly
        // for `#[cfg(test)]`), while STILL planning 0 build scripts for `broken_dev` and `opt_dep`!
        let test_scope = CheckScope::Test { packages: &["app"], bin: None, bin_roots: &[] };
        let (test_errs, test_checked) = run_check_in(&io, "ws_a", toolchain, test_scope, false, None);
        assert_eq!(
            (test_errs, test_checked.failures),
            (0, 0),
            "test -p app must include app's own dev-dep `app_dev` cleanly while excluding broken_dev/opt_dep"
        );
        assert_eq!(
            scripts_planned(&test_checked),
            0,
            "test -p app must plan 0 build scripts for dep_a's broken_dev or disabled opt_dep"
        );
        assert_eq!(test_checked.stages[blaze_engine::Stage::Scripts.index()].entered, 0);

        // Workspace B: even when `app`'s OWN `[dev-dependencies]` (`app_dev`) has a `build.rs`,
        // `CheckScope::Bin` (`blaze build -p app --bin app`) still plans 0 build scripts!
        seed("ws_b", true);
        let (bin_b_errs, bin_b_checked) = run_check_in(&io, "ws_b", toolchain, bin_scope, true, None);
        assert_eq!((bin_b_errs, bin_b_checked.failures), (0, 0), "build -p app --bin app must exclude app's own dev-dep build.rs");
        assert_eq!(scripts_planned(&bin_b_checked), 0, "build -p app --bin app must plan 0 Stage::Scripts tasks even when app_dev has build.rs");
        assert_eq!(bin_b_checked.stages[blaze_engine::Stage::Scripts.index()].entered, 0);
    }
}

#[cfg(test)]
mod pipelined_dag_tests {
    use blaze_proc_macro::clang_shelf::{ArchiveFetcher, ArchiveUnpacker, ClangShelfError, EnsureOutcome, ShelfMode};
    use crate::graph::TargetTriple;
    use blaze_drive::{Kind, Name};
    use blaze_engine::Stage;
    use blaze_ids::ContentId;

    use bstd::mem::Frame;
    use super::PipelinedDag;

    fn test_name(kind: Kind, id: u8) -> Name {
        Name::new(kind, ContentId([id; 32]))
    }

    fn test_name_u32(kind: Kind, id: u32) -> Name {
        let mut bytes = [0u8; 32];
        bytes[0..4].copy_from_slice(&id.to_le_bytes());
        bytes[31] = 1;
        Name::new(kind, ContentId(bytes))
    }

    #[test]
    fn pipelined_dag_overlaps_heads_and_bodies_per_crate_preserving_d161() {
        let alloc = blaze_own::testing::heap().alloc();
        // 5-crate graph:
        //   0: core     (non-member, non-checkout, closure [0])
        //   1: dep_fast (non-member, non-checkout, closure [0, 1])
        //   2: mem_fast (checkout member, closure [0, 1, 2], files: fast_lib held, fast_win cfg-off)
        //   3: dep_slow (non-member, non-checkout, closure [0, 3])
        //   4: mem_slow (checkout member, closure [0, 3, 4], file: slow_lib held)
        let s_core = test_name(Kind::CrateScope, 1);
        let i_core = test_name(Kind::ImplBucket, 1);
        let s_dep_fast = test_name(Kind::CrateScope, 2);
        let i_dep_fast = test_name(Kind::ImplBucket, 2);
        let s_mem_fast = test_name(Kind::CrateScope, 3);
        let i_mem_fast = test_name(Kind::ImplBucket, 3);
        let s_dep_slow = test_name(Kind::CrateScope, 4);
        let i_dep_slow = test_name(Kind::ImplBucket, 4);
        let s_mem_slow = test_name(Kind::CrateScope, 5);
        let i_mem_slow = test_name(Kind::ImplBucket, 5);

        let f_fast_lib = test_name(Kind::FileItems, 10);
        let f_fast_win = test_name(Kind::FileItems, 11);
        let f_slow_lib = test_name(Kind::FileItems, 12);
        let sig_fast_lib = test_name(Kind::Signature, 20);
        let sig_fast_win = test_name(Kind::Signature, 21);
        let sig_slow_lib = test_name(Kind::Signature, 22);
        let body_fast_lib = test_name(Kind::BodyCheck, 30);
        let body_fast_win = test_name(Kind::BodyCheck, 31);
        let body_slow_lib = test_name(Kind::BodyCheck, 32);

        let mut dag = PipelinedDag::for_test(
            &[
                (s_core, i_core, false, false, &[0]),
                (s_dep_fast, i_dep_fast, false, false, &[0, 1]),
                (s_mem_fast, i_mem_fast, true, true, &[0, 1, 2]),
                (s_dep_slow, i_dep_slow, false, false, &[0, 3]),
                (s_mem_slow, i_mem_slow, true, true, &[0, 3, 4]),
            ],
            &[(sig_fast_lib, f_fast_lib), (sig_fast_win, f_fast_win), (sig_slow_lib, f_slow_lib)],
            &[(body_fast_lib, f_fast_lib), (body_fast_win, f_fast_win), (body_slow_lib, f_slow_lib)],
            &[(f_fast_lib, &[2]), (f_fast_win, &[2]), (f_slow_lib, &[4])],
            alloc,
        );

        let mut unsettled = blaze_hash::HashSet::new_in(alloc);
        for n in [
            s_core, s_dep_fast, s_mem_fast, s_dep_slow, s_mem_slow,
            i_core, i_dep_fast, i_mem_fast, i_dep_slow, i_mem_slow,
            sig_fast_lib, sig_fast_win, sig_slow_lib,
            body_fast_lib, body_fast_win, body_slow_lib,
        ] {
            unsettled.insert(n);
        }
        let frame = Frame::with_reserve(2 << 20, bstd::mem::Tag::Query).expect("test frame");

        // 1. Before `core` settles, nothing in Heads or Bodies is ready.
        let mut h1 = dag.prepare_heads_core(&|n| unsettled.contains(&n), &[], &frame);
        let mut b1 = dag.prepare_bodies_core(&|n| unsettled.contains(&n), &[], &frame);
        assert!(!dag.head_ready_from(i_core, &mut h1));
        assert!(!dag.head_ready_from(i_dep_fast, &mut h1));
        assert!(!dag.body_ready_from(body_fast_lib, &mut b1));

        // 2. `core` and `dep_fast` settle Names while `mem_fast`, `dep_slow`, `mem_slow` are still in Names.
        unsettled.remove(&s_core);
        unsettled.remove(&s_dep_fast);
        let mut h2 = dag.prepare_heads_core(&|n| unsettled.contains(&n), &[], &frame);
        assert!(dag.head_ready_from(i_core, &mut h2));
        assert!(dag.head_ready_from(i_dep_fast, &mut h2));
        assert!(!dag.head_ready_from(i_mem_fast, &mut h2));
        assert!(!dag.head_ready_from(i_dep_slow, &mut h2));

        // 3. `mem_fast` settles Names (only `fast_lib` is held; `fast_win` is cfg-disabled).
        unsettled.remove(&s_mem_fast);
        dag.mark_held_for_test(f_fast_lib);
        let slow_found = [false, false, false, false, true];
        let fast_found = [false, false, true, false, false];
        let mut h3 = dag.prepare_heads_core(&|n| unsettled.contains(&n), &slow_found, &frame);
        let mut h3_found = dag.prepare_heads_core(&|n| unsettled.contains(&n), &fast_found, &frame);
        assert!(dag.head_ready_from(i_mem_fast, &mut h3));
        assert!(dag.head_ready_from(sig_fast_lib, &mut h3));
        assert!(dag.head_ready_from(i_dep_fast, &mut h3_found));
        assert!(!dag.head_ready_from(i_mem_fast, &mut h3_found));
        assert!(!dag.head_ready_from(sig_fast_lib, &mut h3_found));
        // Unheld cfg-off file must NOT be admitted during pipelined Heads.
        assert!(!dag.head_ready_from(sig_fast_win, &mut h3));
        assert!(!dag.head_ready_from(sig_slow_lib, &mut h3));

        // 4. `mem_fast`'s Heads settle (`i_core`, `i_dep_fast`, `i_mem_fast`, `sig_fast_lib`), while
        //    `sig_fast_win` (cfg-off) and checkout crate `mem_slow` remain unsettled.
        unsettled.remove(&i_core);
        unsettled.remove(&i_dep_fast);
        unsettled.remove(&i_mem_fast);
        unsettled.remove(&sig_fast_lib);
        let mut b4 = dag.prepare_bodies_core(&|n| unsettled.contains(&n), &slow_found, &frame);
        assert!(dag.body_ready_from(body_fast_lib, &mut b4));
        assert!(!dag.body_ready_from(body_fast_win, &mut b4));
        assert!(!dag.body_ready_from(body_slow_lib, &mut b4));
        let mut b4_found = dag.prepare_bodies_core(&|n| unsettled.contains(&n), &fast_found, &frame);
        assert!(!dag.body_ready_from(body_fast_lib, &mut b4_found));
    }

    #[test]
    fn pipelined_dag_holds_coupled_signature_component_together() {
        let alloc = blaze_own::testing::heap().alloc();
        // Member 0 = `lib` (settled), Member 1 = `bench` depending on `lib` (settled),
        // Member 2 = `lib_test` sharing `f_lib` with `lib` (NOT yet settled because dev-dep).
        // `f_bench` is reached only by `bench`, while `f_lib` is reached by `[lib, lib_test]`.
        // `sig_bench` can read `sig_lib`, so `sig_bench` MUST NOT be admitted before `lib_test`
        // settles (otherwise `sig_bench` runs in a wave where `sig_lib` is absent).
        let s_lib = test_name(Kind::CrateScope, 100);
        let s_bench = test_name(Kind::CrateScope, 101);
        let s_test = test_name(Kind::CrateScope, 102);
        let i_lib = test_name(Kind::ImplBucket, 100);
        let i_bench = test_name(Kind::ImplBucket, 101);
        let i_test = test_name(Kind::ImplBucket, 102);
        let f_lib = test_name(Kind::FileItems, 110);
        let f_bench = test_name(Kind::FileItems, 111);
        let sig_lib = test_name(Kind::Signature, 120);
        let sig_bench = test_name(Kind::Signature, 121);

        let mut dag = PipelinedDag::for_test(
            &[
                (s_lib, i_lib, true, true, &[0]),
                (s_bench, i_bench, true, true, &[0, 1]),
                (s_test, i_test, true, true, &[2]),
            ],
            &[(sig_lib, f_lib), (sig_bench, f_bench)],
            &[],
            &[(f_lib, &[0, 2]), (f_bench, &[1])],
            alloc,
        );
        dag.mark_held_for_test(f_lib);
        dag.mark_held_for_test(f_bench);

        let mut unsettled = blaze_hash::HashSet::new_in(alloc);
        for n in [s_test, i_lib, i_bench, i_test, sig_lib, sig_bench] {
            unsettled.insert(n);
        }
        let frame = Frame::with_reserve(2 << 20, bstd::mem::Tag::Query).expect("test frame");

        // While `s_test` is unsettled, BOTH `sig_lib` AND `sig_bench` must stay held back!
        let mut h_blocked = dag.prepare_heads_core(&|n| unsettled.contains(&n), &[], &frame);
        assert!(!dag.head_ready_from(sig_lib, &mut h_blocked));
        assert!(
            !dag.head_ready_from(sig_bench, &mut h_blocked),
            "sig_bench depends on unsettled sig_lib (shared with unsettled lib_test) and must wait"
        );

        // Once `s_test` settles, BOTH enter the exact same Heads wave together.
        unsettled.remove(&s_test);
        let mut h_ready = dag.prepare_heads_core(&|n| unsettled.contains(&n), &[], &frame);
        assert!(dag.head_ready_from(sig_lib, &mut h_ready));
        assert!(dag.head_ready_from(sig_bench, &mut h_ready));
    }

    #[test]
    fn pipelined_dag_300_crates_6000_sigs_completes_under_20ms() {
        const CRATES: usize = 300;
        const DEPS: usize = 100;
        const MEMBERS: usize = CRATES - DEPS; // 200 member crates
        const SIGS_PER_MEMBER: usize = 30; // 200 * 30 = 6,000 signatures & 6,000 bodies

        let alloc = blaze_own::testing::heap().alloc();
        let mut closures: std::vec::Vec<std::vec::Vec<u32>> = std::vec::Vec::with_capacity(CRATES);
        let mut scope_names = std::vec::Vec::with_capacity(CRATES);
        let mut impl_names = std::vec::Vec::with_capacity(CRATES);
        for c in 0..CRATES {
            scope_names.push(test_name_u32(Kind::CrateScope, c as u32 + 1));
            impl_names.push(test_name_u32(Kind::ImplBucket, c as u32 + 1));
            let mut cl = std::vec::Vec::new();
            // Realistic transitive closures: every crate depends on up to 32 earlier crates.
            if c < DEPS {
                let start = c.saturating_sub(24);
                for d in start..=c {
                    cl.push(d as u32);
                }
            } else {
                // Non-member deps 0..24 + a chain of earlier member crates (leaving the last pair coupled).
                for d in 0..24 {
                    cl.push(d as u32);
                }
                let m = c - DEPS;
                let m_start = m.saturating_sub(16);
                for dm in m_start..=m {
                    cl.push((DEPS + dm) as u32);
                }
            }
            closures.push(cl);
        }

        let crate_defs: std::vec::Vec<(Name, Name, bool, bool, &[u32])> = (0..CRATES)
            .map(|c| {
                let is_mem = c >= DEPS;
                (scope_names[c], impl_names[c], is_mem, is_mem, closures[c].as_slice())
            })
            .collect();

        // 3 files per member crate (600 files total), 10 signatures + 10 bodies per file = 6,000 each.
        // Share the last member's lib files with sibling test target `CRATES - 1` so coupled taint runs.
        let mut file_member_vecs: std::vec::Vec<std::vec::Vec<u32>> = std::vec::Vec::new();
        let mut file_names: std::vec::Vec<Name> = std::vec::Vec::new();
        let mut sigs: std::vec::Vec<(Name, Name)> = std::vec::Vec::with_capacity(MEMBERS * SIGS_PER_MEMBER);
        let mut bodies: std::vec::Vec<(Name, Name)> = std::vec::Vec::with_capacity(MEMBERS * SIGS_PER_MEMBER);
        let mut next_sig_id = 1u32;
        let mut next_file_id = 1u32;
        for m in 0..MEMBERS {
            let c = (DEPS + m) as u32;
            for _ in 0..3usize {
                let file = test_name_u32(Kind::FileItems, next_file_id);
                next_file_id += 1;
                let mut reach = std::vec![c];
                // Pair even/odd sibling targets at the top of the DAG (`298` and `299`) on shared files.
                if m == MEMBERS - 2 {
                    reach.push((CRATES - 1) as u32);
                }
                file_names.push(file);
                file_member_vecs.push(reach);
                for _ in 0..(SIGS_PER_MEMBER / 3) {
                    sigs.push((test_name_u32(Kind::Signature, next_sig_id), file));
                    bodies.push((test_name_u32(Kind::BodyCheck, next_sig_id), file));
                    next_sig_id += 1;
                }
            }
        }
        assert_eq!(sigs.len(), 6_000);
        assert_eq!(bodies.len(), 6_000);

        let file_members: std::vec::Vec<(Name, &[u32])> = file_names
            .iter()
            .zip(file_member_vecs.iter())
            .map(|(&f, ms)| (f, ms.as_slice()))
            .collect();

        let mut dag = PipelinedDag::for_test(&crate_defs, &sigs, &bodies, &file_members, alloc);
        for &f in file_names.iter() {
            dag.mark_held_for_test(f);
        }

        let mut frame = Frame::with_reserve(8 << 20, bstd::mem::Tag::Query).expect("scale test frame");

        // Build sorted `BTreeSet<Name>` waves matching `Engine::select` iteration order.
        let mut heads_wave = blaze_own::BTreeSet::new_in(alloc);
        let mut heads_unsettled = blaze_own::BTreeSet::new_in(alloc);
        heads_unsettled.insert(scope_names[CRATES - 1]);
        for &i in impl_names.iter() {
            heads_wave.insert(i);
            heads_unsettled.insert(i);
        }
        for &(s, _) in sigs.iter() {
            heads_wave.insert(s);
            heads_unsettled.insert(s);
        }
        let mut bodies_wave = blaze_own::BTreeSet::new_in(alloc);
        let mut bodies_unsettled = blaze_own::BTreeSet::new_in(alloc);
        for &(b, _) in bodies.iter() {
            heads_unsettled.insert(b);
            bodies_wave.insert(b);
            bodies_unsettled.insert(b);
        }
        // Reuse the complete pass, including the same callback closure types and timing calls,
        // so lazy JIT compilation of a new callback or an unvisited lookup path stays outside
        // the measured pass. Sampling a few lookups with separate closures does not warm it.
        let run_pass = |frame: &Frame| {
            // 300 ImplBuckets + 6,000 Signatures, then 6,000 BodyChecks.
            let began_heads = std::time::Instant::now();
            let mut heads_snap = dag.prepare_heads_core(&|n| heads_unsettled.contains(&n), &[], frame);
            let mut ready_impls = 0usize;
            let mut ready_sigs = 0usize;
            for &task_name in heads_wave.iter() {
                if dag.head_ready_from(task_name, &mut heads_snap) {
                    match task_name.kind {
                        Kind::ImplBucket => ready_impls += 1,
                        Kind::Signature => ready_sigs += 1,
                        _ => {}
                    }
                }
            }
            let heads_elapsed = began_heads.elapsed();

            let began_bodies = std::time::Instant::now();
            let mut bodies_snap = dag.prepare_bodies_core(&|n| bodies_unsettled.contains(&n), &[], frame);
            let mut ready_bodies = 0usize;
            for &body in bodies_wave.iter() {
                if dag.body_ready_from(body, &mut bodies_snap) {
                    ready_bodies += 1;
                }
            }
            let bodies_elapsed = began_bodies.elapsed();
            ((ready_impls, ready_sigs, ready_bodies), heads_elapsed, bodies_elapsed)
        };
        let (warm_counts, _, _) = run_pass(&frame);
        frame.reset();
        let ((ready_impls, ready_sigs, ready_bodies), heads_elapsed, bodies_elapsed) = run_pass(&frame);
        let elapsed = heads_elapsed + bodies_elapsed;

        assert_eq!(warm_counts, (ready_impls, ready_sigs, ready_bodies), "warm and measured passes must admit the same tasks");
        assert_eq!(ready_impls, CRATES - 1, "all 299 settled crates' ImplBuckets must be ready");
        assert_eq!(
            ready_sigs,
            6_000 - 2 * SIGS_PER_MEMBER,
            "coupled crates 298 and 299 must be held back together while all other 5,940 sigs are ready"
        );
        assert_eq!(ready_bodies, 6_000, "all 6,000 BodyChecks must be ready once Names and Heads settle");
        assert!(
            elapsed.as_millis() < 20,
            "300-crate / 6,000-sig PipelinedDag full Heads+Bodies pass took {:?} (heads={:?}, bodies={:?}), expected < 20 ms (O(V+E+S) regression)",
            elapsed,
            heads_elapsed,
            bodies_elapsed
        );
        std::println!(
            "pipelined_dag 300-crate / 6,000-sig Heads+Bodies pass: {:?} (heads={:?}, bodies={:?})",
            elapsed,
            heads_elapsed,
            bodies_elapsed
        );
    }

    #[test]
    fn pipelined_dag_reprobes_after_one_producer_batch() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut dag = PipelinedDag::for_test(&[], &[], &[], &[], alloc);
        for stage in [Stage::Names, Stage::Heads] {
            dag.probe_heads = false;
            dag.probe_bodies = false;
            dag.note_stage_finished(stage);
            assert!(dag.probe_heads && dag.probe_bodies);
        }
    }

    #[test]
    fn offline_flag_is_accepted_on_check_build_run_test_and_warm_toolchain() {
        let frame = bstd::mem::Frame::with_reserve(1 << 20, bstd::mem::Tag::Other).expect("frame");
        let heap = blaze_own::testing::heap();
        for sub in ["check", "build", "run", "test"] {
            let arg_list = bstd::args::ArgList::from_slices_in(&["blaze", sub, "--offline"], heap.shared());
            let args = bstd::args::Args::from_list(arg_list);
            let flags = crate::parse_flags_in(&args, &frame, |_| {}).unwrap_or_else(|e| panic!("blaze {sub} --offline failed: {e}"));
            assert!(flags.offline, "blaze {sub} --offline must set flags.offline");
        }
        // `warm-toolchain` parses via `blaze_app` spec too (used by help/completions/shell_assets).
        let erased = blaze_own::Erased::new(&frame);
        let parsed = bstd::cli::parse_in(
            &blaze_cli_spec::blaze_app::BLAZE_APP,
            &["warm-toolchain", "--offline"],
            erased.handle(),
        )
        .expect("warm-toolchain --offline parses cleanly");
        match parsed {
            bstd::cli::ParseOutcome::Matched(m) => assert!(m.flag("offline"), "warm-toolchain --offline must match flag"),
            other => panic!("expected Matched, got {other:?}"),
        }
    }

    #[test]
    fn warm_toolchain_clang_shelf_offline_error_online_fetch_and_idempotent_hit() {

        struct FixedFetcher {
            bytes: std::vec::Vec<u8>,
            calls: usize,
        }
        impl ArchiveFetcher for FixedFetcher {
            fn fetch(
                &mut self,
                _url: &str,
                _expected_size: u64,
                sink: &mut dyn FnMut(&[u8]) -> Result<(), std::string::String>,
            ) -> Result<(), std::string::String> {
                self.calls += 1;
                sink(&self.bytes)
            }
        }
        struct FakeMacUnpacker {
            calls: usize,
        }
        impl ArchiveUnpacker for FakeMacUnpacker {
            fn unpack(
                &mut self,
                _archive: &std::path::Path,
                stage: &std::path::Path,
                _members: &[std::string::String],
            ) -> Result<(), std::string::String> {
                self.calls += 1;
                for member in blaze_build_script::toolchain::SHELF_MEMBERS {
                    let p = stage.join(member);
                    if member == "lib/clang" {
                        std::fs::create_dir_all(p.join("23")).map_err(|e| std::format!("{e}"))?;
                    } else {
                        std::fs::create_dir_all(p.parent().expect("parent")).map_err(|e| std::format!("{e}"))?;
                        std::fs::write(&p, member.as_bytes()).map_err(|e| std::format!("{e}"))?;
                    }
                }
                Ok(())
            }
        }

        let archive = b"warm-toolchain-test-archive";
        let sha_of = |b: &[u8]| std::format!("{}", blaze_hex::Hex(&blaze_sha256::digest(b)));
        let table = std::format!(
            r#"{{
  "version": "23.1.4",
  "release": "https://example.invalid/llvmorg-23.1.4",
  "targets": {{
    "aarch64-apple-darwin": {{
      "name": "LLVM-23.1.4-macOS-ARM64.tar.xz",
      "size": {},
      "sha256": "{}"
    }}
  }},
  "sysroots": {{ "aarch64-apple-darwin": "macos-sdk" }},
  "shelf_programs": {{
    "aarch64-apple-darwin": {{
      "clang-23": {{ "member": "LLVM-23.1.4-macOS-ARM64/bin/clang-23", "sha256": "{}" }},
      "libclang.dylib": {{ "member": "LLVM-23.1.4-macOS-ARM64/lib/libclang.dylib", "sha256": "{}" }},
      "lld": {{ "member": "LLVM-23.1.4-macOS-ARM64/bin/lld", "sha256": "{}" }},
      "llvm-ar": {{ "member": "LLVM-23.1.4-macOS-ARM64/bin/llvm-ar", "sha256": "{}" }},
      "llvm-nm": {{ "member": "LLVM-23.1.4-macOS-ARM64/bin/llvm-nm", "sha256": "{}" }},
      "names": "clang-23 libclang.dylib lld llvm-ar llvm-nm"
    }}
  }}
}}"#,
            archive.len(),
            sha_of(archive),
            sha_of(b"bin/clang-23"),
            sha_of(b"lib/libclang.dylib"),
            sha_of(b"bin/lld"),
            sha_of(b"bin/llvm-ar"),
            sha_of(b"bin/llvm-nm"),
        );

        let home = std::env::temp_dir().join(std::format!("blaze-warm-clang-test-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&home);
        std::fs::create_dir_all(&home).expect("temp home");
        let home_s = home.to_str().expect("utf8");
        let host = "aarch64-apple-darwin";
        let frame = bstd::mem::Frame::with_reserve(1 << 20, bstd::mem::Tag::Other).expect("frame");

        // 1. Offline mode on empty home fails loudly naming `blaze warm-toolchain` and exact path.
        let mut fetcher = FixedFetcher { bytes: archive.to_vec(), calls: 0 };
        let mut unpacker = FakeMacUnpacker { calls: 0 };
        let err = super::warm_clang_shelf_with(&table, home_s, host, ShelfMode::Offline, &mut fetcher, &mut unpacker, blaze_own::testing::heap())
            .expect_err("offline missing shelf must fail");
        assert!(matches!(err, ClangShelfError::Offline { .. }), "{err}");
        let err_s = err.to_string();
        assert!(err_s.contains("blaze warm-toolchain"), "{err_s}");
        assert!(err_s.contains(&sha_of(archive)), "{err_s}");
        assert_eq!((fetcher.calls, unpacker.calls), (0, 0));

        // 2. Online mode fetches, verifies SHA-256 + per-member pins, and atomically unpacks.
        let fetched = super::warm_clang_shelf_with(&table, home_s, host, ShelfMode::Online, &mut fetcher, &mut unpacker, blaze_own::testing::heap())
            .expect("online warm must succeed");
        assert!(matches!(fetched, EnsureOutcome::Fetched { bytes, .. } if bytes == archive.len() as u64), "{fetched:?}");
        assert_eq!((fetcher.calls, unpacker.calls), (1, 1));
        let line = super::format_warm_clang_line(host, &fetched, &frame);
        assert!(line.as_str().contains("warmed clang shelf (aarch64-apple-darwin)"), "{}", line.as_str());

        // 3. Second warm (even under Offline!) is an idempotent hit with zero fetch/unpack calls.
        let hit = super::warm_clang_shelf_with(&table, home_s, host, ShelfMode::Offline, &mut fetcher, &mut unpacker, blaze_own::testing::heap())
            .expect("second warm must hit");
        assert!(matches!(hit, EnsureOutcome::Hit { .. }), "{hit:?}");
        assert_eq!((fetcher.calls, unpacker.calls), (1, 1));
        let hit_line = super::format_warm_clang_line(host, &hit, &frame);
        assert!(hit_line.as_str().contains("already present"), "{}", hit_line.as_str());

        let _ = std::fs::remove_dir_all(&home);
    }

    #[test]
    fn warm_toolchain_surfaces_diagnostics_and_reports_failure_status() {
        let frame = bstd::mem::Frame::with_reserve(1 << 20, bstd::mem::Tag::Other).expect("test frame");
        let mut shown = crate::print::Shown::new(
            blaze_report::frame::Caps::LINES,
            blaze_report::frame::plain::View::Person,
            "",
            &frame,
        );
        super::configure_warm_toolchain_shown(&mut shown);
        assert!(
            !shown.quiet,
            "warm-toolchain must never set shown.quiet=true (it swallows probe failure diagnostics)"
        );
        assert!(
            shown.quiet_when_clean,
            "warm-toolchain should stay quiet when all probes pass cleanly"
        );

        let ok = super::format_warm_toolchain_line(
            "67eac2c26e4a751e",
            "x86_64-unknown-linux-gnu",
            crate::Status::OK,
            252,
            252,
            282,
            &frame,
        );
        assert_eq!(
            ok.as_str(),
            "warmed toolchain 67eac2c26e4a751e (x86_64-unknown-linux-gnu): 252 of 252 task(s) entered, 282 record(s) put"
        );

        let failed = super::format_warm_toolchain_line(
            "67eac2c26e4a751e",
            "x86_64-unknown-linux-gnu",
            crate::Status(1),
            252,
            252,
            281,
            &frame,
        );
        assert_eq!(
            failed.as_str(),
            "warm-toolchain 67eac2c26e4a751e (x86_64-unknown-linux-gnu) failed (exit 1): 252 of 252 task(s) entered, 281 record(s) put"
        );
    }

    /// Rule 23 causal test: `toolchain_base_root` keys by requested `TargetTriple::as_str()`
    /// (never hardcoding host `TRIPLE`), producing distinct roots across `aarch64-unknown-linux-gnu`,
    /// `x86_64-unknown-linux-gnu`, and `aarch64-apple-darwin`, and `blaze warm-toolchain --target`
    /// parses both `--target <triple>` and `--target=<triple>` cleanly (plus CLI spec parity).
    #[test]
    fn toolchain_base_root_and_warm_toolchain_target_parsing_are_target_keyed() {
        let frame = bstd::mem::Frame::with_reserve(1 << 20, bstd::mem::Tag::Other).expect("test frame");
        let heap = blaze_own::testing::heap();
        let producers = blaze_ids::producer::Producers::for_tests(b"cross-tool-base");
        let base_tools = crate::engine_store::tools(&crate::home::tools(&producers, crate::lints::Lints::NONE.rules));
        let tc = blaze_toolchain::PINNED;

        let targets = [
            TargetTriple::Aarch64UnknownLinuxGnu,
            TargetTriple::X86_64UnknownLinuxGnu,
            TargetTriple::Aarch64AppleDarwin,
        ];
        // Even under identical `base_tools`, each target produces a distinct target-embedded root.
        let mut same_tool_roots = std::vec::Vec::new();
        let mut policy_roots = std::vec::Vec::new();
        for target in targets {
            let r_same = crate::engine_answer::toolchain_base_root(tc, target, &base_tools, &frame);
            assert!(
                r_same.as_str().contains(&std::format!(".{}.", target.as_str())),
                "toolchain_base_root must embed requested target triple `{}`: `{}`",
                target.as_str(),
                r_same.as_str(),
            );
            same_tool_roots.push(std::string::String::from(r_same.as_str()));

            let policy_tools = super::tools_with_request_policy(base_tools, crate::names::UnsafePolicy::Allow, None, target);
            let r_policy = crate::engine_answer::toolchain_base_root(tc, target, &policy_tools, &frame);
            assert!(r_policy.as_str().contains(&std::format!(".{}.", target.as_str())));
            policy_roots.push(std::string::String::from(r_policy.as_str()));
        }
        for i in 0..targets.len() {
            for j in (i + 1)..targets.len() {
                assert_ne!(same_tool_roots[i], same_tool_roots[j], "distinct targets must have distinct tool-base roots");
                assert_ne!(policy_roots[i], policy_roots[j], "distinct policy targets must have distinct tool-base roots");
            }
        }

        // `parse_warm_toolchain_args` parses `--target <TRIPLE>` and `--target=<TRIPLE>` cleanly.
        let parse = |argv: &[&str]| -> Result<(bool, &'static str), crate::CliError> {
            let list = bstd::args::ArgList::from_slices_in(argv, heap.shared());
            let args = bstd::args::Args::from_list(list);
            match super::parse_warm_toolchain_args(&args)? {
                super::WarmToolchainParsed::Run { fresh, target, .. } => Ok((fresh, target.as_str())),
                super::WarmToolchainParsed::Help => panic!("unexpected help"),
            }
        };
        assert_eq!(
            parse(&["blaze", "warm-toolchain", "--target", "x86_64-unknown-linux-gnu"]).expect("space target"),
            (false, "x86_64-unknown-linux-gnu")
        );
        assert_eq!(
            parse(&["blaze", "warm-toolchain", "--target=aarch64-unknown-linux-gnu", "--fresh", "--offline"]).expect("eq target"),
            (true, "aarch64-unknown-linux-gnu")
        );
        assert_eq!(
            parse(&["blaze", "warm-toolchain", "--target=aarch64-apple-darwin"]).expect("darwin target"),
            (false, "aarch64-apple-darwin")
        );
        match parse(&["blaze", "warm-toolchain", "--target"]) {
            Err(crate::CliError::Usage(_)) => {}
            Err(other) => panic!("missing --target value must fail with Usage, got {other:?}"),
            Ok(parsed) => panic!("missing --target value must fail, got {parsed:?}"),
        }
        match parse(&["blaze", "warm-toolchain", "--target=bogus-triple"]) {
            Err(crate::CliError::Usage(_)) => {}
            Err(other) => panic!("unknown target triple must fail with Usage, got {other:?}"),
            Ok(parsed) => panic!("unknown target triple must fail, got {parsed:?}"),
        }

        // CLI spec (`BLAZE_APP`) also accepts `warm-toolchain --target <triple>`.
        let erased = blaze_own::Erased::new(&frame);
        let parsed = bstd::cli::parse_in(
            &blaze_cli_spec::blaze_app::BLAZE_APP,
            &["warm-toolchain", "--target", "x86_64-unknown-linux-gnu"],
            erased.handle(),
        )
        .expect("BLAZE_APP must parse warm-toolchain --target");
        match parsed {
            bstd::cli::ParseOutcome::Matched(m) => {
                assert_eq!(m.opt("target"), Some("x86_64-unknown-linux-gnu"));
            }
            other => panic!("expected Matched, got {other:?}"),
        }
    }
}
