//! The `check` edit path's kinds on `Ready` (blaze-engine ready.rs, shell.rs), D187: the drive
//! of `check --driver=ready` (engine_check.rs `ready_drive` is its coordinator). Its seams: the
//! read seam `blaze_engine::CellDigests` (engine.rs; `View` and [`HostCells`] answer it), the
//! host's unrecorded `Recorded::peek`/`row` and its `placed` (kinds.rs), `BodyRunner::run_body`
//! (engine_bodies.rs: the `Sync` part of a setup a run reads, the phase path's `Shared` but for
//! today's digests) and `Prepared::join_ready` (THE ONE JOIN both drivers call),
//! `LintsStage::lint_one`/`keep` (engine_lints.rs) and `engine_answer::save_changes` (the ready
//! commit: pages alone, the header index left `Headers::Absent`, no shard read or written).
//!
//! Here: the six kinds an edit can enter (`FileItems`, `Given`, `Signature`, `ImplBucket`, `Lint`,
//! `BodyCheck`; the precondition engine_ready_edit.rs `admit` refuses any other), the request-wide
//! [`Sink`] (the lint units kept by `Lint` runs on workers, the body rows the bodies' setup
//! decided at the plan, each body's lines and findings, each kind's typed error), the pool
//! ([`Workers`]), the drive itself ([`drive_edit`]) and the drive's stop as the command's error
//! ([`stopped`]). The commit's planted bug is engine_ready_edit.rs `CommitPlant`.
//!
//! What a kind holds is `Sync` by construction: the sink behind its one lock holds only `Send`
//! parts (a kind's failure as [`KindError`], owned and `Copy`, never the command's `CliError`),
//! and the `BodyCheck` kind holds the setup's [`BodyRunner`], never the bodies' stage, whose
//! frame-held findings are the coordinator's alone.
//!
//! What still scales with the checkout on this path (engine_check.rs `checking` runs it before
//! the drive, as the phase path does): the layout, `discover`'s read back, the whole `plan`
//! (every file's outline read back or made) and the bodies' setup (`BodiesStage::prepare`:
//! every member's group from every outline). The floor needs those per member at need, from
//! records a body edit does not move: a member's setup keyed by its files' entry digests, its
//! files' heads from their stored `FileItems` rows' cells, the uncovered note a member's own, and
//! the names world's inputs from the `CrateScope` rows' pages.

use core::sync::atomic::{AtomicUsize, Ordering};

use blaze_drive::key::Name;
use blaze_drive::{Kind, Locate};
// `Ran` here is the engine's (kinds.rs); engine_bodies.rs `Ran` is a body's row.
use blaze_engine::kinds::{Ask, Defines, Failure, KindFacts, Out, Outcome, Owed, ROW_CELL, Ran, Recorded, Refusal, TaskKind};
use blaze_engine::{CellDigests, CellId, Done, Planned, RowFacts, SVec, Stage, Stands, Task};
use blaze_ids::ContentId;
use blaze_own::SharedAlloc;
use bstd::cx::Cx;
use bstd::fs::{Dir, ReadWrite};
use bstd::sync::{CachePadded, PublishOnce};

use crate::CliError;
use crate::engine_bodies::{BodyRun, BodyRunner};
use crate::engine_check::EngineCheckError;
use crate::engine_lints::{LintsStage, UnitKept};
use crate::engine_tasks::Outlined;

/// How a run's result stands beside its kind's: `owed` when the stage said the result is right
/// for this request only (engine_bodies.rs `Buffer::owed`, a stopped slice), else `stands`.
#[derive(Clone, Copy)]
enum Standing {
    As(Stands),
    Owed,
}

/// The one conversion from a stage's `Done` to the engine's result: its read list placed with
/// the host (`Recorded::placed`: each read final for the reader and at today's digest, K1, K2),
/// then a refused read ending the run in `Need`, then its defines checked sorted and once (K3).
/// Its findings count goes on `out`, the one place the engine's row takes it from (a row's
/// count is the phase path's `Done::findings`: one number, both drivers).
fn ran_of<'a>(src: &Recorded<'_, 'a>, done: Done<'a>, standing: Standing, out: &mut Out<'a>) -> Ran<'a> {
    if let Err(refusal) = src.placed(&done.reads) {
        return Ran::Failed(refusal);
    }
    if let Some(needs) = src.need() {
        return Ran::Need(needs);
    }
    out.set_findings(done.findings);
    let reads = match src.reads() {
        Ok(reads) => reads,
        Err(refusal) => return Ran::Failed(refusal),
    };
    match (done.failed, standing) {
        // A stopped run is no refusal of its reads: the machine stopped it (the stage's frame,
        // its deadline), so it is entered again by the next request.
        (true, Standing::Owed) => Ran::Done(Outcome::failed(done.out, Failure::Owed(Owed::Machine), reads)),
        // A kind that stands by its key fails by its key (a refusal of its own text).
        (true, Standing::As(Stands::ByKey)) => Ran::Done(Outcome::failed(done.out, Failure::ByKey, reads)),
        (true, Standing::As(_)) => Ran::Done(Outcome::failed(done.out, Failure::ByReads, reads)),
        (false, standing) => match Defines::sorted(done.name, done.defines) {
            Ok(defines) => {
                let stands = match standing {
                    Standing::As(stands) => stands,
                    Standing::Owed => Stands::OwedNextRequest,
                };
                Ran::Done(Outcome::made(done.out, defines, stands, reads))
            }
            Err(refusal) => Ran::Failed(refusal),
        },
    }
}

/// The task's file's place in the planner's outlines and its outline.
fn outline_of<'o, 'h>(outlined: &'o [Outlined<'h>], file: Name) -> Option<(usize, &'o Outlined<'h>)> {
    outlined.binary_search_by(|one| one.name.cmp(&file)).ok().and_then(|at| outlined.get(at).map(|one| (at, one)))
}

/// The source of the unit `name` as its file's outline lists it.
fn unit_of(one: &Outlined<'_>, name: Name) -> Option<ContentId> {
    one.made.as_ref().ok().and_then(|record| {
        record.parts.iter().find_map(|part| match (part.name == name, part.locate) {
            (true, Locate::Source(source)) => Some(source),
            _ => None,
        })
    })
}

/// Number of 128-byte cache-line-padded lock-free lanes in [`Sink`].
const SINK_LANES: usize = 16;
/// Base geometric chunk shift (`16 << chunk`, 16 chunks => >1M items per lane, >16M total).
const SINK_CHUNK_SHIFT: u32 = 4;
const SINK_CHUNKS: usize = 16;

enum SunkItem<'a, 'f> {
    Lint(Name, UnitKept),
    Body(BodyRun<'a, 'f>),
    Failed(Name, KindError),
}

struct SinkLane<'a, 'f> {
    len: AtomicUsize,
    chunks: [PublishOnce<SVec<'a, PublishOnce<SunkItem<'a, 'f>>>>; SINK_CHUNKS],
}

impl<'a, 'f> SinkLane<'a, 'f> {
    fn new() -> Self {
        Self {
            len: AtomicUsize::new(0),
            chunks: core::array::from_fn(|_| PublishOnce::new()),
        }
    }

    #[inline]
    fn slot_coords(idx: usize) -> (usize, usize) {
        let shifted = (idx >> SINK_CHUNK_SHIFT) + 1;
        let chunk = usize::try_from(usize::BITS - 1 - shifted.leading_zeros()).unwrap_or(0);
        let base = ((1usize << chunk) - 1) << SINK_CHUNK_SHIFT;
        (chunk, idx - base)
    }

    fn push(&self, item: SunkItem<'a, 'f>, alloc: SharedAlloc<'a>) {
        let idx = self.len.fetch_add(1, Ordering::Relaxed);
        let (chunk_idx, off) = Self::slot_coords(idx);
        let Some(chunk_cell) = self.chunks.get(chunk_idx) else {
            return;
        };
        let slots = match chunk_cell.get() {
            Some(slots) => slots,
            None => {
                let cap = 1usize << (SINK_CHUNK_SHIFT + u32::try_from(chunk_idx).unwrap_or(0));
                let mut vec = SVec::with_capacity_in(cap, alloc);
                for _ in 0..cap {
                    vec.push(PublishOnce::new());
                }
                let _ = chunk_cell.set(vec);
                match chunk_cell.get() {
                    Some(slots) => slots,
                    None => return,
                }
            }
        };
        if let Some(slot) = slots.get(off) {
            let _ = slot.set(item);
        }
    }

    fn drain_into(self, out: &mut Sunk<'a, 'f>) {
        for chunk_cell in self.chunks {
            let Some(slots) = chunk_cell.into_inner() else {
                continue;
            };
            for slot in slots {
                let Some(item) = slot.into_inner() else {
                    continue;
                };
                match item {
                    SunkItem::Lint(name, kept) => out.lints.push((name, kept)),
                    SunkItem::Body(run) => out.bodies.push(run),
                    SunkItem::Failed(name, err) => out.failed.push((name, err)),
                }
            }
        }
    }
}

/// What the kinds' runs hand the coordinator beside their rows, collected lock-free across
/// [`SINK_LANES`] cache-line-padded `PublishOnce` lanes (zero locks during parallel check):
/// made before the drive, merged whole after it by [`Sink::into_sunk`], and DROPPED AT THE
/// REQUEST'S END. It is a memo within one request, nothing of it is kept or read by the next
/// (rule 70); a row is the engine's alone, so the next request reuses rows, never this.
pub(crate) struct Sink<'a, 'f> {
    lanes: SVec<'a, CachePadded<SinkLane<'a, 'f>>>,
    alloc: SharedAlloc<'a>,
    /// The `BodyCheck` rows the bodies' setup decided before any check (engine_bodies.rs
    /// `prepare`: a refusal at the plan, a body no unit holds, a file no member holds), read only:
    /// a run of such a task answers this row, its read list read again through the host (a `Need`
    /// leaves it here for the run after).
    decided: blaze_engine::Buffer<'a>,
}

/// The sink's contents, taken whole after the drive.
pub(crate) struct Sunk<'a, 'f> {
    /// Each entered lint task's kept result, pushed when its `Lint` task finishes on a worker and
    /// sorted by name in [`Sunk::keep_lints`] (rule 25).
    lints: SVec<'a, (Name, UnitKept)>,
    /// Each body run's lines, findings and frozen-head counts, its row given to the engine.
    pub(crate) bodies: SVec<'a, BodyRun<'a, 'f>>,
    /// Each run's typed error, by its task (rule 19): the engine is told [`Refusal::Host`].
    failed: SVec<'a, (Name, KindError)>,
}

/// What a kind's run could not do (rule 19), as a worker hands it to the coordinator: owned,
/// `Copy` and `Send` (a run is on any thread, and the command's `CliError` is not `Send`), made
/// the command's `EngineCheckError` when the drive stops ([`stopped`]).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum KindError {
    /// The ready path's own inconsistency: `EngineCheckError::ReadyHost`.
    Host { task: Name, what: &'static str },
    /// A body its setup did not leave to check: `EngineCheckError::Unplaced`.
    NotInSetup(crate::engine_bodies::NotInSetup),
}

impl From<KindError> for EngineCheckError {
    fn from(error: KindError) -> EngineCheckError {
        match error {
            KindError::Host { task, what } => EngineCheckError::ReadyHost { task, what },
            KindError::NotInSetup(error) => error.into(),
        }
    }
}

impl<'a, 'f> Sink<'a, 'f> {
    /// A request's sink over the body rows `prepare` decided.
    pub(crate) fn new(mut decided: blaze_engine::Buffer<'a>, alloc: SharedAlloc<'a>) -> Sink<'a, 'f> {
        decided.done.sort_unstable_by_key(|row| row.name);
        decided.owed.sort_unstable();
        let mut lanes = SVec::with_capacity_in(SINK_LANES, alloc);
        for _ in 0..SINK_LANES {
            lanes.push(CachePadded::new(SinkLane::new()));
        }
        Sink { lanes, alloc, decided }
    }

    #[inline]
    fn push(&self, name: Name, item: SunkItem<'a, 'f>) {
        let lane_idx = usize::from(name.subject.0[0]) & (SINK_LANES - 1);
        if let Some(lane) = self.lanes.get(lane_idx) {
            lane.push(item, self.alloc);
        }
    }

    #[inline]
    fn push_lint(&self, name: Name, kept: UnitKept) {
        self.push(name, SunkItem::Lint(name, kept));
    }

    #[inline]
    fn push_body(&self, name: Name, run: BodyRun<'a, 'f>) {
        self.push(name, SunkItem::Body(run));
    }

    /// `task`'s row as the bodies' setup decided it, copied into `out`'s allocator with each read
    /// digest read again through the host: `None` when the setup left the body to check. The
    /// setup read its digests before the drive, through the engine's view of the last answer; the
    /// host holds each placed read to today's digest (K1), so the list is the setup's, its digests
    /// today's (a definer not final yet ends the run in `Need`, `ran_of`). How it stands is the
    /// phase merge's: owed when the setup listed it owed, else on its reads.
    fn decided(&self, src: &Recorded<'_, 'a>, task: &Task, alloc: SharedAlloc<'a>) -> Option<(Done<'a>, Standing)> {
        let name = task.planned.name;
        let at = self.decided.done.binary_search_by_key(&name, |done| done.name).ok()?;
        let row = &self.decided.done[at];
        let mut defines = SVec::with_capacity_in(row.defines.len(), alloc);
        defines.extend_from_slice(&row.defines);
        let mut reads = SVec::with_capacity_in(row.reads.len(), alloc);
        if task.planned.phase.stage == Stage::Units {
            // Discovery already resolved these exact digests. Have placed()
            // verify them against the graph as their producers become final.
            reads.extend_from_slice(&row.reads);
        } else {
            reads.extend(row.reads.iter().map(|(id, _)| (*id, src.peek(id).unwrap_or(blaze_drive::key::ABSENT))));
        }
        let done = Done { name, key: row.key, out: row.out, defines, reads, findings: row.findings, failed: row.failed };
        let standing = match self.decided.owed.binary_search(&name).is_ok() {
            true => Standing::Owed,
            false => Standing::As(Stands::ByReads),
        };
        Some((done, standing))
    }

    /// `error` kept for `name`, and the refusal that stops the drive naming it.
    fn fail(&self, name: Name, error: KindError) -> Ran<'a> {
        self.push(name, SunkItem::Failed(name, error));
        Ran::Failed(Refusal::Host { name })
    }

    pub(crate) fn into_sunk(self) -> Sunk<'a, 'f> {
        let mut sunk = Sunk {
            lints: SVec::new_in(self.alloc),
            bodies: SVec::new_in(self.alloc),
            failed: SVec::new_in(self.alloc),
        };
        for lane in self.lanes {
            lane.into_inner().drain_into(&mut sunk);
        }
        sunk
    }
}

impl<'a, 'f> Sunk<'a, 'f> {
    /// The typed error a run kept for `name`, taken.
    pub(crate) fn failure(&mut self, name: Name) -> Option<KindError> {
        let at = self.failed.iter().position(|(one, _)| *one == name)?;
        Some(self.failed.remove_swap(at).1)
    }

    /// The lint units whose tasks ran, into the stage (`LintsStage::keep`), in name order (rule 25).
    pub(crate) fn keep_lints(&mut self, lints: &mut LintsStage) {
        self.lints.sort_unstable_by_key(|(name, _)| *name);
        for (_, kept) in self.lints.drain(..) {
            lints.keep(kept);
        }
    }
}

/// The drive's stop as the command's error: a kind's [`Refusal::Host`] is the typed error that
/// kind kept (rule 19), any other the driver's own, copied into the command's heap.
pub(crate) fn stopped(error: blaze_engine::ready::Error<'_>, sunk: &mut Sunk<'_, '_>, heap: SharedAlloc<'static>) -> CliError {
    if let blaze_engine::ready::Error::Refused { name, refusal: Refusal::Host { .. } } = &error
        && let Some(kept) = sunk.failure(*name)
    {
        return EngineCheckError::from(kept).into();
    }
    EngineCheckError::Ready(error.detach_in(heap)).into()
}

/// Discovery has resolved each manifest, graph and fetch. Publish those rows
/// when their recorded inputs settle, using the same sink as decided bodies.
struct PublishedKind<'p, 'a, 'f> {
    kind: Kind,
    sink: &'p Sink<'a, 'f>,
}

impl<'a> TaskKind<'a, Cx> for PublishedKind<'_, 'a, '_> {
    fn facts(&self) -> KindFacts {
        KindFacts { kind: self.kind, stage: Stage::Units, grows_into: None }
    }

    fn plan(&self, ask: Ask, _out: &mut SVec<'a, Planned>) -> Result<(), Refusal> {
        Err(Refusal::CannotPlan { kind: self.kind, ask })
    }

    fn run(&self, _cx: &Cx, src: &Recorded<'_, 'a>, task: &Task, out: &mut Out<'a>) -> Ran<'a> {
        let name = task.planned.name;
        match self.sink.decided(src, task, out.alloc()) {
            Some((done, standing)) => ran_of(src, done, standing, out),
            None => self.sink.fail(name, KindError::Host { task: name, what: "discovery published no row for this unit task" }),
        }
    }
}

/// `FileItems`: an edited file's outline, made by the planner and published here as the phase
/// path's `Tasks::outline` does: the same function, so the two drivers' rows are one code's.
///
/// None of the three kinds plans: an edited file's tasks are planned whole by
/// engine_ready_edit.rs `file_tasks`, the one plan of a file both drivers make (its heads too,
/// which no kind here runs: the precondition keeps a moved head on the phase path), and none of
/// them grows, so `Ask::Grown` never comes and `Ask::File` is never asked by the shell.
pub(crate) struct FileItemsKind<'p, 'h> {
    pub(crate) outlined: &'p [Outlined<'h>],
}

impl<'a> TaskKind<'a, Cx> for FileItemsKind<'_, '_> {
    fn facts(&self) -> KindFacts {
        KindFacts { kind: Kind::FileItems, stage: Stage::Outlines, grows_into: None }
    }

    fn plan(&self, ask: Ask, _out: &mut SVec<'a, Planned>) -> Result<(), Refusal> {
        Err(Refusal::CannotPlan { kind: Kind::FileItems, ask })
    }

    /// Reads nothing: it stands by its key (the file's text and edition, the module form).
    fn run(&self, _cx: &Cx, src: &Recorded<'_, 'a>, task: &Task, out: &mut Out<'a>) -> Ran<'a> {
        let done = crate::engine_tasks::Tasks { outlined: self.outlined }.outline(task, out.alloc());
        ran_of(src, done, Standing::As(Stands::ByKey), out)
    }
}

/// `Given`: one checkout read (planned by `engine_script_reads::plan` from today's leaf rows,
/// e.g. a data file read by a body via `include_str!`). Defines its `WHOLE` cell as today's
/// answer digest, reading nothing: stands by its key, identical to the phase path's `ScriptsStage`.
pub(crate) struct GivenKind<'p, 'a, 'f> {
    pub(crate) given: &'p [(Name, ContentId)],
    pub(crate) sink: &'p Sink<'a, 'f>,
}

impl<'a> TaskKind<'a, Cx> for GivenKind<'_, 'a, '_> {
    fn facts(&self) -> KindFacts {
        KindFacts { kind: Kind::Given, stage: Stage::Scripts, grows_into: None }
    }

    fn plan(&self, ask: Ask, _out: &mut SVec<'a, Planned>) -> Result<(), Refusal> {
        Err(Refusal::CannotPlan { kind: Kind::Given, ask })
    }

    fn run(&self, _cx: &Cx, src: &Recorded<'_, 'a>, task: &Task, out: &mut Out<'a>) -> Ran<'a> {
        let name = task.planned.name;
        let Some(&(_, answer)) = self.given.binary_search_by_key(&name, |(one, _)| *one).ok().and_then(|at| self.given.get(at)) else {
            return self.sink.fail(name, KindError::Host { task: name, what: "a `Given` task whose answer is not in today's planned checkout reads (engine_ready_check.rs `GivenKind`)" });
        };
        let done = crate::engine_script_reads::given_done(task, answer, out.alloc());
        ran_of(src, done, Standing::As(Stands::ByKey), out)
    }
}

/// One precomputed `Signature` or `ImplBucket` row from the coordinator's pre-heads wave
/// (`engine_check.rs::ready_pre_heads`), published through `Ready`'s [`HeadKind`] so its row,
/// defines, reads, and findings pass through `Ready`'s `Recorded::placed` (K1, K2, K3) and commit
/// identically to the phase path.
pub(crate) struct PreHead<'a> {
    pub(crate) done: Done<'a>,
    pub(crate) owed: bool,
}

impl PreHead<'_> {
    /// Refuse a missing live row before a body can see a stale standing record.
    pub(crate) fn entry(
        &self, world: &crate::engine_check::world::World<'_>, record: Option<blaze_drive::Key>,
    ) -> Result<crate::engine_seeds::HeadEntry, CliError> {
        use crate::engine_seeds::{HeadEntry, HeadSource};
        let name = self.done.name;
        if self.done.failed {
            return Ok(HeadEntry::Failed);
        }
        if self.done.out == crate::engine_heads::no_units_out(name) {
            return Ok(HeadEntry::None);
        }
        let key = record.filter(|key| world.head(*key).is_some())
            .ok_or(EngineCheckError::MissingRecord { name })?;
        Ok(HeadEntry::Record { key, source: HeadSource::Overlay })
    }
}

/// `Signature` or `ImplBucket` on `Ready`: waits until its file (for `Signature`) and every
/// definer in its precomputed read list are final, then publishes the precomputed row through
/// [`ran_of`] so `Recorded::placed` verifies every read against today's host digests.
struct HeadKind<'p, 'a, 'f> {
    kind: Kind,
    pre: &'p [PreHead<'a>],
    sink: &'p Sink<'a, 'f>,
}

impl<'a> TaskKind<'a, Cx> for HeadKind<'_, 'a, '_> {
    fn facts(&self) -> KindFacts {
        KindFacts { kind: self.kind, stage: Stage::Heads, grows_into: None }
    }

    fn plan(&self, ask: Ask, _out: &mut SVec<'a, Planned>) -> Result<(), Refusal> {
        Err(Refusal::CannotPlan { kind: self.kind, ask })
    }

    fn run(&self, _cx: &Cx, src: &Recorded<'_, 'a>, task: &Task, out: &mut Out<'a>) -> Ran<'a> {
        let name = task.planned.name;
        if self.kind == Kind::Signature {
            let _ = src.row(task.planned.file);
        }
        let Some(pre) = self.pre.binary_search_by_key(&name, |one| one.done.name).ok().and_then(|at| self.pre.get(at)) else {
            return self.sink.fail(name, KindError::Host { task: name, what: "a `Signature`/`ImplBucket` task with no precomputed row (engine_ready_check.rs `HeadKind`)" });
        };
        let alloc = out.alloc();
        let mut reads = SVec::with_capacity_in(pre.done.reads.len(), alloc);
        for &(id, _) in pre.done.reads.iter() {
            reads.push((id, src.peek(&id).unwrap_or(blaze_drive::key::ABSENT)));
        }
        if let Some(needs) = src.need() {
            return Ran::Need(needs);
        }
        let mut defines = SVec::with_capacity_in(pre.done.defines.len(), alloc);
        defines.extend_from_slice(&pre.done.defines);
        let done = Done {
            name,
            key: task.key,
            out: pre.done.out,
            defines,
            reads,
            findings: pre.done.findings,
            failed: pre.done.failed,
        };
        let standing = if pre.owed { Standing::Owed } else { Standing::As(Stands::ByReads) };
        ran_of(src, done, standing, out)
    }
}

/// `Lint`: one file's lint task (planned by `file_tasks`, engine_lints.rs `plan`).
/// Runs [`LintsStage::lint_one`] directly on the ready pool concurrently with `BodyCheck` once
/// its file's `FileItems` row is final (`Stage::Lints` depends only on `Stage::Units` and
/// `Stage::Outlines` in `blaze-engine` kinds.rs / ready.rs). Reads nothing in its recorded read
/// list: it stands by its key.
pub(crate) struct LintKind<'p, 'h, 'a, 'f> {
    pub(crate) lints: &'p LintsStage,
    pub(crate) root: &'p Dir<ReadWrite>,
    pub(crate) outlined: &'p [Outlined<'h>],
    pub(crate) sink: &'p Sink<'a, 'f>,
}

impl<'a> TaskKind<'a, Cx> for LintKind<'_, '_, 'a, '_> {
    fn facts(&self) -> KindFacts {
        KindFacts { kind: Kind::Lint, stage: Stage::Lints, grows_into: None }
    }

    fn plan(&self, ask: Ask, _out: &mut SVec<'a, Planned>) -> Result<(), Refusal> {
        Err(Refusal::CannotPlan { kind: Kind::Lint, ask })
    }

    fn run(&self, cx: &Cx, src: &Recorded<'_, 'a>, task: &Task, out: &mut Out<'a>) -> Ran<'a> {
        let name = task.planned.name;
        // Wait until this file's `FileItems` row is final (unrecorded peek): in Tick 1 `FileItems`
        // runs and merges in sub-millisecond time while `Lint` and `BodyCheck` park in O(1); in
        // Tick 2 `Lint` and `BodyCheck` wake together and execute concurrently across all workers.
        let _ = src.row(task.planned.file);
        if let Some(needs) = src.need() {
            return Ran::Need(needs);
        }
        let Some((file, outline)) = outline_of(self.outlined, task.planned.file) else {
            return self.sink.fail(name, KindError::Host { task: name, what: "a `Lint` task whose file is none of the request's outlines" });
        };
        if unit_of(outline, name).is_none() {
            return self.sink.fail(name, KindError::Host { task: name, what: "a `Lint` task its file's outline lists no unit of" });
        }
        let (done, kept) = self.lints.lint_one(cx, self.root, file, outline, task, out.alloc());
        let ran = ran_of(src, done, Standing::As(Stands::ByKey), out);
        if let Ran::Done(_) = &ran {
            self.sink.push_lint(name, kept);
        }
        ran
    }
}

/// The host as the body's read seam (`blaze_engine::CellDigests`): each digest PEEKED, not
/// recorded (a body places its own read list after reading, engine_bodies.rs `row_of`, and
/// [`ran_of`] hands that list to `Recorded::placed`, which holds each to today's digest). A read
/// the host refuses (its definer not final, K2) is remembered by the host and answered here as
/// ABSENT; [`ran_of`] asks the host's need before taking any result, so a result computed over
/// such a placeholder is never kept: the run is dropped whole and run again when the definer is
/// final.
struct HostCells<'s, 'r, 'a> {
    src: &'s Recorded<'r, 'a>,
}

impl CellDigests for HostCells<'_, '_, '_> {
    fn cell(&self, id: &CellId) -> ContentId {
        self.src.peek(id).unwrap_or(blaze_drive::key::ABSENT)
    }

    fn row_failed(&self, name: Name) -> Option<bool> {
        self.src.row(name).ok().flatten().map(|row| row.failed)
    }

    fn hit(&self, name: Name, key: blaze_drive::Key) -> Option<RowFacts> {
        self.src.hit(&CellId { of: name, cell: ROW_CELL }, key).ok().flatten()
    }
}

/// `BodyCheck`: one body, entered by the forward wake, run by `run_body` over the request's one
/// setup (the coordinator's `prepare`, its `Sync` part [`BodyRunner`]: `None` when the setup
/// stopped, every row then decided), every cell read through the host: a cell whose definer is
/// not final ends the run in `Need`, and `Ready` runs it again when it is (K2). Its lines and
/// findings go to the [`Sink`] once its result is the engine's (a `Need` drops them with the
/// run's `Out`); its typed error is kept there too (rule 19).
pub(crate) struct BodyKind<'p, 'f, 'r, 'a> {
    pub(crate) runner: Option<BodyRunner<'p, 'f, 'r>>,
    pub(crate) sink: &'p Sink<'a, 'f>,
    pub(crate) given_entering: &'p [Name],
    pub(crate) head_entering: &'p [Name],
}

impl<'a> TaskKind<'a, Cx> for BodyKind<'_, '_, '_, 'a> {
    fn facts(&self) -> KindFacts {
        KindFacts { kind: Kind::BodyCheck, stage: Stage::Bodies, grows_into: None }
    }

    fn plan(&self, ask: Ask, _out: &mut SVec<'a, Planned>) -> Result<(), Refusal> {
        Err(Refusal::CannotPlan { kind: Kind::BodyCheck, ask })
    }

    fn run(&self, cx: &Cx, src: &Recorded<'_, 'a>, task: &Task, out: &mut Out<'a>) -> Ran<'a> {
        let name = task.planned.name;
        // A row the setup decided (no check to run): the phase path's same row.
        if let Some((done, standing)) = self.sink.decided(src, task, out.alloc()) {
            return ran_of(src, done, standing, out);
        }
        let Some(runner) = self.runner.as_ref() else {
            return self.sink.fail(name, KindError::Host { task: name, what: "a body to check, but its setup stopped before any crate was read and decided every row (engine_bodies.rs `groups`)" });
        };
        // Check whether the body's own `FileItems` (`task.planned.file`), any entering `Given`
        // cells, and the member's `CrateScope` are final before opening scope crates or
        // typechecking: when an edited file's `FileItems` or `Given` is still running in Tick 1,
        // every `BodyCheck` would otherwise open its scope crates, typecheck, and discard all work
        // with `Ran::Need` at `ran_of`. Peeking finality up front fails in O(1) and parks the body
        // until Tick 1 merges so each body runs once.
        let _ = src.row(task.planned.file);
        for &given in self.given_entering {
            let _ = src.peek(&CellId { of: given, cell: crate::engine_tasks::WHOLE });
        }
        for &head in self.head_entering {
            let _ = src.row(head);
        }
        if let Some(own) = runner.own_scope_cell(name) {
            let _ = src.peek(&own);
        }
        if let Some(needs) = src.need() {
            return Ran::Need(needs);
        }
        let cells = HostCells { src };
        let mut run = match runner.run_body(cx, &cells, task, out.alloc()) {
            Ok(run) => run,
            Err(error) => return self.sink.fail(name, KindError::NotInSetup(error)),
        };
        // No body makes a record inline today (engine_script_reads.rs is the one maker); one
        // that did would need `Out::make` and its maker's read (invariant 12): refused, named.
        if !run.out.made.is_empty() {
            return self.sink.fail(name, KindError::Host { task: name, what: "a body made a record inline; the ready path carries none yet" });
        }
        let Some(at) = run.out.done.iter().position(|done| done.name == name) else {
            return self.sink.fail(name, KindError::Host { task: name, what: "its body run filed no row of it" });
        };
        let done = run.out.done.remove_swap(at);
        let standing = match run.out.owed.contains(&name) {
            true => Standing::Owed,
            false => Standing::As(Stands::ByReads),
        };
        let ran = ran_of(src, done, standing, out);
        if let Ran::Done(_) = &ran {
            self.sink.push_body(name, run);
        }
        ran
    }
}

/// What the ready drive of one edit gives the coordinator: the engine's finished answer (its
/// `causes` the tasks entered), what the kinds sank (the lint units to keep, the bodies' lines
/// and findings) and the tasks whose run panicked, each answered by the shell's fault.
pub(crate) struct Driven<'a, 'f> {
    pub(crate) finished: blaze_engine::Finished<'a>,
    pub(crate) sunk: Sunk<'a, 'f>,
    pub(crate) panicked: SVec<'a, Name>,
}

/// The stages a ready edit reads, made by the coordinator before the drive: the read-only lint
/// stage (with priors loaded, run concurrently with `BodyCheck` inside the drive) and checkout
/// root, and the bodies' one setup (`BodiesStage::prepare` over the ready engine's view before
/// the drive, which takes any `CellDigests`) as its runs read it (`Prepared::runner` over
/// `BodiesStage::reads_view`) with the rows that setup decided with no check to run (its buffer).
pub(crate) struct Stages<'p, 'f, 'r, 'a> {
    pub(crate) lints: &'p LintsStage,
    pub(crate) root: &'p Dir<ReadWrite>,
    pub(crate) runner: Option<BodyRunner<'p, 'f, 'r>>,
    pub(crate) decided: blaze_engine::Buffer<'a>,
    pub(crate) pre_heads: &'p [PreHead<'a>],
    pub(crate) head_entering: &'p [Name],
}

/// Drive the admitted scope on `Ready`. Edits enter the forward wake. An empty
/// answer enters every planned task, including the published discovery rows.
/// A stop is the command's typed error: a kind's own (rule 19) or the
/// driver's ([`stopped`]), copied into `heap`. Nothing here reads a header shard or a page beyond
/// what the host reads for a woken task's row and its reads' definers.
#[expect(clippy::too_many_arguments, reason = "the request's edge: each argument one handle of it")]
pub(crate) fn drive_edit<'a, 'f>(
    engine: blaze_engine::Engine<'a, crate::engine_ready_edit::Entering<'_>>,
    given_answers: &[(Name, ContentId)],
    given_entering: &[Name],
    outlined: &[Outlined<'_>],
    stages: Stages<'_, 'f, '_, 'a>,
    pool: &mut Workers<'_>,
    alloc: SharedAlloc<'a>,
    heap: SharedAlloc<'static>,
) -> Result<Driven<'a, 'f>, CliError> {
    let sink: Sink<'a, 'f> = Sink::new(stages.decided, alloc);
    // The kinds borrow the sink for the drive alone: it is taken whole after it.
    let drove = {
        let outlines = FileItemsKind { outlined };
        let given = GivenKind { given: given_answers, sink: &sink };
        let signatures = HeadKind { kind: Kind::Signature, pre: stages.pre_heads, sink: &sink };
        let impl_buckets = HeadKind { kind: Kind::ImplBucket, pre: stages.pre_heads, sink: &sink };
        let lint = LintKind { lints: stages.lints, root: stages.root, outlined, sink: &sink };
        let body = BodyKind { runner: stages.runner, sink: &sink, given_entering, head_entering: stages.head_entering };
        let units = PublishedKind { kind: Kind::Units, sink: &sink };
        let graph = PublishedKind { kind: Kind::UnitGraph, sink: &sink };
        let fetch = PublishedKind { kind: Kind::Fetch, sink: &sink };
        let list: [&dyn TaskKind<'a, Cx>; 9] = [&outlines, &given, &signatures, &impl_buckets, &lint, &body, &units, &graph, &fetch];
        let kinds = blaze_engine::kinds::Kinds::new(&list).map_err(EngineCheckError::ReadyKinds)?;
        // Every other kind is the plan's and stood (kinds.rs `KindTable::stood`): its rows served
        // as stored, and a name of it with no row that nothing plans or owes read as absent, as
        // the phase path reads a body's read of a head entry no head task is named for, or of the
        // impl bucket of a crate with no impl. A stood task that would move is entered by the wake
        // and refused by its kind before any run (engine_ready_edit.rs `admit`).
        let table = kinds.table().map_err(EngineCheckError::ReadyKinds)?.stood(&blaze_drive::Kind::ALL);
        // On threads the core's workers are the tick (ready.rs `Options::workers`): every task of
        // a tick starts at its opening and a tick is one batch of the pool, which narrows it to
        // the command's threads (`Workers::run`).
        let limits = blaze_engine::ready::Limits::SHIPPED;
        let options = blaze_engine::ready::Options { alloc, workers: limits.tick, kinds: table, limits };
        match blaze_engine::ready::Ready::new(engine, options, blaze_own::planted::NoPlant) {
            Ok(ready) => blaze_engine::shell::drive(ready, &kinds, pool, alloc),
            Err(error) => Err(error),
        }
    };
    let mut sunk = sink.into_sunk();
    let blaze_engine::shell::Drove { quiet, panicked } = drove.map_err(|error| stopped(error, &mut sunk, heap))?;
    let finished = quiet.finish()?;
    Ok(Driven { finished, sunk, panicked })
}

/// A ready engine task's frame: `FileItems` and `Given` use almost none, `Lint` runs in-frame for
/// small edits and reserves `LINTS_FRAME` only when needed, and `BodyCheck` reserves its own
/// stretch/scratch frames (`BODIES_FRAME`/`BODY_SCRATCH`), so a 4 MiB reserve avoids 256 MiB
/// mmap/munmap churn on every tick's jobs.
const READY_TASK_FRAME: usize = 4 << 20;

/// The command's workers as the shell's pool (blaze-engine shell.rs `Pool`): each job of a
/// batch spawned on the request's scope with its own frame, its run timed on the command's
/// clock (rule 75: the clock is handed in), a run that unwinds caught at its edge
/// (`work::unwinding`, rule 20) and its job marked panicked. The clock is in nanoseconds from
/// `start`, the units the request's deadline is given in.
pub(crate) struct Workers<'c> {
    pub(crate) cx: &'c Cx,
    pub(crate) clock: &'c bstd::clock::Clock,
    pub(crate) start: bstd::clock::Instant,
    pub(crate) workers: core::num::NonZeroU32,
}

/// `now` on the request's clock: nanoseconds from `start`.
fn at(start: bstd::clock::Instant, now: bstd::clock::Instant) -> blaze_engine::code_pool::Time {
    blaze_engine::code_pool::Time(now.since(start).map_or(0, crate::engine_times::ns))
}

impl<'a> blaze_engine::shell::Pool<'a> for Workers<'_> {
    type Cx = Cx;

    fn now(&self) -> blaze_engine::code_pool::Time {
        at(self.start, self.clock.now())
    }

    fn run(&mut self, jobs: &mut [blaze_engine::shell::Job<'a>], until: blaze_engine::code_pool::Time, work: &(dyn Fn(&Cx, &mut blaze_engine::shell::Job<'a>) + Sync)) {
        let start = self.start;
        if jobs.len() <= 1 || self.workers.get() <= 1 {
            for job in jobs.iter_mut() {
                let began = at(start, self.clock.now());
                if began.0 > until.0 {
                    continue;
                }
                if crate::work::unwinding(|| work(self.cx, job)).is_err() {
                    job.panicked();
                }
                job.timed(began, at(start, self.clock.now()));
            }
            return;
        }
        let cx = self.cx.span("engine: a ready batch");
        let clock = self.clock;
        // One job per leaf for small batches so every task overlaps cleanly; balanced grain for
        // large batches so frame reserves stay bounded by `O(workers)`. Any spawn/join failure
        // leaves its job unrun or untimed, which the shell names (`Error::Unrun`, rule 3).
        let grain = if jobs.len() <= usize::try_from(self.workers.get()).unwrap_or(1).saturating_mul(2) {
            1
        } else {
            crate::par_split::balanced_grain(jobs.len(), self.workers, 1)
        };
        let _unended_is_named_by_the_shell = crate::par_split::for_each_mut::<_, bstd::task::TaskError, _>(
            &cx,
            self.workers,
            jobs,
            grain,
            "engine ready task",
            READY_TASK_FRAME,
            |cx: &Cx, _base: usize, slice: &mut [blaze_engine::shell::Job<'a>]| {
                for job in slice.iter_mut() {
                    let began = at(start, clock.now());
                    // A job not started by the deadline is left unrun (shell.rs `Pool::run`).
                    if began.0 > until.0 {
                        continue;
                    }
                    if crate::work::unwinding(|| work(cx, job)).is_err() {
                        job.panicked();
                    }
                    job.timed(began, at(start, clock.now()));
                }
                Ok(())
            },
        );
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn empty_answer_publishes_discovered_units_on_ready() {
        use crate::engine_ready_edit::{Chosen, Driver, DriverFacts, Entering, StoredBase, choose_driver, cold_candidates};
        use bstd::io::{Io, Limits, SimWorld};
        let facts = DriverFacts { forced: Some(Driver::Ready), root: None, base: StoredBase::Own, changed: &[], stood: false, lines: false };
        let chosen = choose_driver(&facts, || panic!("no stored readers")).expect("choose ready driver");
        assert_eq!(chosen, Ok(Chosen::Wake { files: 0 }));
        let io = Io::simulated(SimWorld::new(45, Limits::USUAL));
        let cx = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME).expect("cx");
        let clock = io.need_clock().expect("clock");
        let root = io.need_fs().expect("fs").root();
        let alloc = blaze_own::testing::heap().shared();
        let source = ContentId([7; 32]);
        let tools = blaze_engine::Tools([blaze_drive::Tool(source); blaze_drive::key::KINDS]);
        let name = Name::units();
        let planned = [Planned { name, phase: blaze_engine::Phase::new(Stage::Units, 0), source, file: name }];
        let (names, tasks) = cold_candidates(&planned, &tools, alloc).expect("admitted");
        let files = [(name, planned.as_slice())];
        let engine = blaze_engine::Engine::new_in(
            tools, blaze_engine::Answer::new_in(alloc), &blaze_engine::Edit { files: &files },
            Entering::new(&names).expect("ordered"), blaze_engine::Plant::None, alloc,
        ).expect("empty answer");
        let mut decided = blaze_engine::Buffer::new_in(alloc);
        let mut defines = SVec::new_in(alloc);
        defines.push((crate::engine_tasks::WHOLE, source));
        decided.push(Done { name, key: tasks[0].key, out: source, defines, reads: SVec::new_in(alloc), findings: 0, failed: false }, Stands::ByReads);
        let lints = LintsStage::new(None, source);
        let stages = Stages { lints: &lints, root: &root, runner: None, decided, pre_heads: &[], head_entering: &[] };
        let mut workers = Workers { cx: &cx, clock: &clock, start: clock.now(), workers: core::num::NonZeroU32::MIN };
        let driven = drive_edit(engine, &[], &[], &[], stages, &mut workers, alloc, alloc).expect("ready drive");
        assert!(driven.panicked.is_empty());
        assert_eq!(driven.finished.entered.as_slice(), &[name]);
        assert_eq!(driven.finished.answer.row_facts(name).expect("answer").expect("units").out, source);
    }

    #[test]
    fn sink_lock_free_lanes_collect_across_chunk_rollovers() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.shared();
        let sink: Sink<'_, '_> = Sink::new(blaze_engine::Buffer::new_in(alloc), alloc);

        // Push 400 failures across all 16 lanes (25 per lane => crosses chunk 0..1 rollover).
        let mut names = SVec::with_capacity_in(400, alloc);
        for i in 0u32..400 {
            let mut bytes = [0u8; 32];
            bytes[0] = (i % 16) as u8;
            bytes[1..5].copy_from_slice(&i.to_le_bytes());
            let name = Name::new(Kind::BodyCheck, ContentId(bytes));
            names.push(name);
            let ran = sink.fail(name, KindError::Host { task: name, what: "test" });
            assert!(matches!(ran, Ran::Failed(Refusal::Host { name: n }) if n == name));
        }

        let mut sunk = sink.into_sunk();
        assert_eq!(sunk.failed.len(), 400);
        for name in names {
            assert_eq!(
                sunk.failure(name),
                Some(KindError::Host { task: name, what: "test" }),
                "every lock-free published failure must be recovered"
            );
        }
        assert!(sunk.failed.is_empty());
    }
}
