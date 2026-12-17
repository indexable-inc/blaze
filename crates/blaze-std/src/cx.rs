//! The task's context (docs/plan/design/std.md, "Cx: the task's context"): on whose
//! behalf code runs. Every call that can wait takes `cx: &Cx` first. It is a parameter, never
//! a thread-local.
//!
//! - The deadline, on the driver's clock: [`Cx::until`] makes a child whose deadline is the
//!   earlier of the two, so like a capability it only narrows.
//! - Cancellation: a scope that fails or is cancelled cancels its tasks; a wait under a
//!   cancelled `Cx` ends with [`Stopped::Cancelled`], and [`Cx::check`] is the one line a long
//!   computation calls.
//! - The span: the task's name, which names each of its waits (rule every-wait-says-what).
//!   [`Cx::span`] and [`Cx::event`] record into the recorder of the world the root context
//!   came from ([`crate::Io::trace`]), never into a global one.
//! - The frame: the task's bump allocator ([`blaze_mem::Frame`]), freed whole when the task
//!   and every context made from it are gone.
//! - The one wait ([`Cx::wait`]): every call in bstd that waits (IO, sleeps) waits through it,
//!   until the deadline, ending ready or in [`Stopped::Deadline`] or [`Stopped::Cancelled`].
//! - Effects: what only reads the context ([`Cx::deadline`], [`Cx::name`],
//!   [`Cx::cancelled`], [`Cx::check`]) is `#[blaze::noalloc]` and `#[blaze::nonblocking]`,
//!   checked: the one line a long computation calls never waits and never allocates.
//!   [`Cx::span`] and [`Cx::event`] take the world's lock to record, and [`Cx::wait`] is the
//!   wait; none of the three is marked.
//! - Tasks: [`Cx::scope`] makes a scope of tasks, a linear [`Scope`] value joined with
//!   [`Scope::join`] ([`crate::task`]); [`Cx::scope_with`] runs a closure as one. There is no
//!   `io.tasks()`.
//! - Where the task runs: the worker it was placed on when it started, which every wait it
//!   resumes from keeps (std.md, "Layouts": a started task never changes its thread). A debug
//!   build checks it at each resume against the OS thread the task started on.
//! - Lock order: [`Cx::lock_order`] hands the task its one [`crate::sync::ranks::Order`], the
//!   token ranked locks are taken with.
//! - Crossing threads: a `Cx` never does. A task that runs on a pool's worker gets its context
//!   from a [`Seed`] made by its spawner (std.md, "A `Seed`"): what of a context may cross,
//!   grown into the task's `Cx` on the thread that runs it.

#![blaze::bound_root = "the task's context: a task's lazy frame and a `Cx::scratch` frame are roots made at the size the task's scheduler or its caller names, the bound each allocation of the task is a share of"]

use alloc::{rc::Rc, sync::Arc};
use core::{
    cell::{Cell, OnceCell},
    sync::atomic::{AtomicBool, Ordering},
};

use blaze_core::{Done, Tag, wait::Deadline};
use blaze_mem::Frame;
use blaze_own::planted::NoPlant;

use crate::{
    Plant, Stopped,
    io::{Ends, Io},
    mem::Bytes,
    task::{
        Layout, Scope, SupervisorScope, TaskError,
        threads::{Class, Pool},
    },
    trace::RecordKind,
    telemetry::{Begun, Slot as OpenSlot, SpanPath},
    workers::{Lease, Worker, WorkerId, Workers, charge_wait_at},
};

/// A reading of the world's clock as nanoseconds: what the telemetry hooks record.
#[inline]
fn ns_of(at: core::time::Duration) -> u64 {
    u64::try_from(at.as_nanos()).unwrap_or(u64::MAX)
}

/// The end of a span opened by [`Cx::span`] (decision 1 of [`crate::telemetry`]'s doc): held
/// by the context `span` returned and by nothing else (a child of it, `until`, `scoped`, a
/// task's context, takes `None`), so the span is exactly that value's life, and its drop is
/// the close: no close call to forget (rule 76). `Cx` is not `Send`, so it drops on the thread,
/// and the worker cell, that opened it.
struct SpanEnd {
    slot: OpenSlot,
    placed: Placement,
    span: &'static str,
}

impl Drop for SpanEnd {
    fn drop(&mut self) {
        let io = self.placed.io();
        let workers = io.workers();
        let placed = self.placed.get();
        let id = placed.cell(workers, self.span);
        let wall = ns_of(io.now());
        let slot = self.slot;
        // A close the cell refuses (its world's workers were replaced while the span was
        // open: `Io::on_workers`) is counted by the cell in `unrecorded`, which the report
        // prints; a drop cannot return it, and a panic here could abort an unwind.
        workers.enter(id, |w| {
            if let Some((tally, cell)) = w.telemetry() {
                let now = cell.snapshot(tally);
                cell.span_close(slot, wall, now);
            }
        });
    }
}

/// Thread-local non-atomic handle to a scope's [`Cancel`] `Arc`: every child context on the
/// same thread (`Cx::span`, `Cx::until`) clones this via a local L1 `Rc::clone` instead of
/// bouncing the shared `Arc<Cancel>` cache line across cores.
#[derive(Clone)]
struct LocalCancel(Rc<Canceller>);

impl LocalCancel {
    fn new(cancel: Arc<Cancel>) -> LocalCancel {
        Self::from_canceller(Canceller(cancel))
    }

    fn from_canceller(cancel: Canceller) -> LocalCancel {
        // alloc: once per task/scope thread, avoids atomic refcount churn on every span/until.
        LocalCancel(Rc::new(cancel))
    }

    #[inline]
    fn arc(&self) -> &Arc<Cancel> {
        let Canceller(cancel) = core::ops::Deref::deref(&self.0);
        cancel
    }

    #[inline]
    fn is_set(&self) -> bool {
        self.0.is_set()
    }
}

/// The task's context. Not `Send`: it shares its task's frame, which is not `Sync`, and its
/// placement, an `Rc`; a task on another thread gets its own from a [`Seed`].
///
/// What a context that never uses something does not build (std.md, "What a program pays for
/// at start"): a root whose budget is unbounded has no deadline to read the clock for, a root
/// has no cancellation (nothing can cancel it), and a task's frame is made at its first use.
/// A hosted run's root context is no allocation and no atomic: its placement is held by the
/// run ([`Placement::HostedRoot`]).
#[blaze::capability]
pub struct Cx {
    /// `None`: never; no wait or check under it reads the clock for it.
    deadline: Option<Deadline>,
    /// `None`: never cancelled (a root); a scope's is `Some`, its outer chain the scopes it
    /// is in. Wrapped in a local `Rc` so `Cx::span`/`Cx::until` execute zero atomic RMWs.
    cancel: Option<LocalCancel>,
    span: &'static str,
    plant: Plant,
    /// The class of the scope the context is in: a background scope's tasks run on the
    /// pool's background queues (std.md, "`Threads`", point 5), and so do its scopes'.
    class: Class,
    /// Where its task runs, its task's lock-order token, its world handle (`Io`), and its
    /// frame: one per task, shared by the task's contexts with zero atomic refcount ops.
    placed: Placement,
    /// The span path it is in for the telemetry (from `Spans`; the root below): copied by
    /// every child and handed to the tasks it spawns, so their use is charged under it.
    path: SpanPath,
    /// The end of the span this context is (only the one [`Cx::span`] returned, and only when
    /// its worker keeps spans): dropping it closes the span.
    end: Option<SpanEnd>,
}

/// Shared allocation for a non-hosted task's placement and world handle: one `Rc` per task,
/// always carrying its `world` without an `Option`.
struct TaskPlaced {
    placed: Placed,
    world: Io,
}

/// Where a context's task placement and world handle are held.
#[derive(Clone)]
enum Placement {
    /// Shared by the task's contexts: one allocation per task; holds `world` beside `placed` so
    /// child contexts never atomically clone `Io`'s `Arc`.
    Task(Rc<TaskPlaced>),
    /// The root task of a hosted run: held by the run itself ([`crate::guest::Run`], in
    /// `bstd_hosted_start`'s frame), reached through the calling thread's run as every hosted
    /// reach is, so it needs no allocation and no atomic (`Io` is `Reach::Hosted`).
    HostedRoot(Io),
}

impl Placement {
    #[inline]
    fn get(&self) -> &Placed {
        match self {
            Placement::Task(task) => &task.placed,
            Placement::HostedRoot(_) => crate::guest::Run::current().placed(),
        }
    }

    #[inline]
    fn io(&self) -> &Io {
        match self {
            Placement::Task(task) => &core::ops::Deref::deref(task).world,
            Placement::HostedRoot(io) => io,
        }
    }
}

/// Where the code holding a context runs: worker `n` of its pool, or a thread outside the pool
/// (the entry's, a test's, or any thread of an `Inline` root).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Here {
    Outside,
    Worker(u32),
}

/// Where a task runs, kept from its start (std.md, "Layouts": a started task never changes its
/// thread), and whether its lock-order token is out.
pub(crate) struct Placed {
    /// The worker it was placed on at its start. Under `Inline` every task runs on the thread
    /// that spawned it, so the worker is the scope's count of spawns, a model of the placement
    /// a pool makes; a simulated migration is [`Plant::TaskMigrates`]. On a pool's worker it is
    /// that worker's index.
    worker: Cell<u32>,
    /// The OS thread it runs on, marked at the start of its first wait: a debug build checks
    /// each resume against it (rustc's builds only: blaze's lets a task move). Marked there,
    /// not at the task's start, because a task changes thread only across a wait: until its
    /// first, it is on the thread it started on, and a task that never waits (a hello) never
    /// asks the thread who it is.
    #[cfg(all(debug_assertions, not(blaze)))]
    thread: Cell<Option<crate::rt::ThreadMark>>,
    /// Whether [`Cx::lock_order`]'s token is out.
    order_out: Cell<bool>,
    /// The pool its tasks are spawned on: none for an `Inline` root and what is under it.
    pool: Option<Pool>,
    /// The thread it runs on, as the pool knows it: a spawn from worker `n` goes to `n`'s own
    /// queue, which only `n` pushes to.
    here: Here,
    /// The task's frame: given by its spawner (reserved there, so one that cannot be had
    /// fails the spawn), or, for a root, made at its first use with `scratch` bytes.
    frame: OnceCell<Frame>,
    scratch: usize,
    /// Which worker cell its `on_worker` holds (D171, crate::workers): read at each
    /// `on_worker`, never kept across a wait.
    seat: Seat,
}

/// Which cell of the world's [`Workers`] a task's `on_worker` holds.
enum Seat {
    /// Pool worker `at`'s: the task runs on that worker's thread for its life.
    Pool(u32),
    /// A cell taken from an enclosing task on the same thread (an `Inline` child of a root
    /// that leased a caller cell, or of a pool task): one closure holds it at a time.
    Fixed(WorkerId),
    /// A simulated world's: the simulated worker the task's model worker is on now, which
    /// changes at a resume ([`Cx::resumed`]).
    Model,
    /// A root's, or a task a thread outside the pool runs: a simulated world's model worker,
    /// else a caller cell leased at the first `on_worker` and given back with the placement.
    Root(OnceCell<Lease>),
}

impl Placed {
    fn on(worker: u32, pool: Option<Pool>, here: Here, seat: Seat, frame: Option<Frame>, scratch: usize, world: Io) -> Placement {
        // alloc: once per task, where it runs, its world handle, and its frame.
        Placement::Task(Rc::new(TaskPlaced { placed: Placed::new(worker, pool, here, seat, frame, scratch), world }))
    }

    /// A hosted run's root task's placement, held by the run: on no pool, outside, its frame
    /// of `scratch` bytes made at its first use.
    pub(crate) fn hosted_root(scratch: usize) -> Placed {
        Placed::new(0, None, Here::Outside, Seat::Root(OnceCell::new()), None, scratch)
    }

    /// The cell of `workers` (the world's) this task holds in `on_worker` now. `span` names the
    /// task in a refusal.
    fn cell(&self, workers: &Workers, span: &'static str) -> WorkerId {
        match &self.seat {
            Seat::Pool(at) => workers.pool_worker(*at),
            Seat::Fixed(id) => *id,
            Seat::Model => workers.model(self.worker.get()),
            Seat::Root(_) if workers.simulated() => workers.model(self.worker.get()),
            Seat::Root(lease) => lease
                .get_or_init(|| match workers.lease() {
                    Ok(lease) => lease,
                    Err(error) => panic!("bstd::cx {span}: no worker cell for a thread outside the pool: {error}"),
                })
                .id(),
        }
    }

    /// The seat of an `Inline` child of this task: on its thread, so the same cell, or in a
    /// simulated world a model worker of its own.
    fn child_seat(&self, workers: &Workers, span: &'static str) -> Seat {
        match &self.seat {
            Seat::Pool(at) => Seat::Pool(*at),
            Seat::Fixed(id) => Seat::Fixed(*id),
            Seat::Model => Seat::Model,
            Seat::Root(_) if workers.simulated() => Seat::Model,
            Seat::Root(_) => Seat::Fixed(self.cell(workers, span)),
        }
    }

    fn new(worker: u32, pool: Option<Pool>, here: Here, seat: Seat, frame: Option<Frame>, scratch: usize) -> Placed {
        let made = OnceCell::new();
        if let Some(frame) = frame {
            // A fresh cell takes its value: `set` cannot find one there.
            _ = made.set(frame);
        }
        Placed {
            worker: Cell::new(worker),
            #[cfg(all(debug_assertions, not(blaze)))]
            thread: Cell::new(None),
            order_out: Cell::new(false),
            pool,
            here,
            frame: made,
            scratch,
            seat,
        }
    }

    /// The task's frame, made now if this is its first use.
    #[blaze::noalloc(trusted = "Frame::with_reserve stores scratch as a limit and initializes inline cells; no blocks are reserved until the first allocation")]
    #[blaze::nonblocking(trusted = "core::cell::OnceCell is unsynchronized; Frame::empty fills inline cells and the frame ID is claimed by atomic compare-exchange")]
    fn frame(&self) -> &Frame {
        self.frame.get_or_init(|| match Frame::with_reserve(self.scratch, blaze_mem::Tag::Frames) {
            Ok(frame) => frame,
            Err(why) => panic!("bstd::cx: the task's frame of {} bytes could not be made: {why:?}", self.scratch),
        })
    }
}

/// What of a task's context crosses to the thread that runs it (std.md, "A `Seed`"), made by
/// [`Cx::seed`] on the spawner and grown into the task's `Cx` by [`Seed::grow`] there.
///
/// It carries: the deadline (a time); the scope's cancellation (an `Arc` of an atomic flag and
/// its outer chain, read and set from any thread); the task's name and its parent's span (for
/// the trace, recorded on the spawner so the order of openings is the spawner's); the task's
/// frame, reserved by the spawner (so a frame that cannot be had fails the task at its spawn,
/// as under `Inline`) and never touched by it again (`Frame` is `Send`, not `Sync`: one thread
/// at a time bumps it, and from here on that is the runner); the world (`Io` is `Send` and
/// `Sync`: one handle behind its lock); the plant; the pool; and the scope's class.
///
/// It does not carry what is one thread's: the shared owner of the frame (an `Arc` of a
/// `Frame`, which is not `Sync`), the placement and its lock-order token (one task's, made where
/// it runs, as is the debug check of its thread), and anything a closure borrowed, which is the
/// closure's to be `Send` about (both spawns take `Send` closures and results).
pub(crate) struct Seed {
    deadline: Option<Deadline>,
    cancel: Option<Arc<Cancel>>,
    span: &'static str,
    frame: Frame,
    world: Io,
    plant: Plant,
    pool: Option<Pool>,
    class: Class,
    /// The placement model's worker, for a task grown outside the pool (a joiner that runs its
    /// task itself): what the spawner would have counted under `Inline`.
    worker: u32,
    /// The spawner's span path: the task's use is charged under it (telemetry).
    path: SpanPath,
}

// A `Seed` crosses threads; the bound is stated where it is defined, so a field that is not
// `Send` fails here, naming it, rather than at a spawn far away.
const _: () = {
    const fn crosses<T: Send>() {}
    const fn shares<T: Send + Sync>() {}
    crosses::<Seed>();
    crosses::<Io>();
    shares::<CxBound>();
    shares::<CancelSource>();
    shares::<CancelToken>();
};

/// A `Send + Sync` handle carrying a caller [`Cx`]'s cancellation lineage and deadline across
/// shared boundaries so secondary [`Io`] operations obey the caller's exact cancellation and
/// earlier deadline without thread-locals (rules 18, 75).
pub struct CxBound {
    deadline: Option<Deadline>,
    cancel: Option<Canceller>,
    span: &'static str,
    world: Io,
    plant: Plant,
    class: Class,
    path: SpanPath,
}

impl Clone for CxBound {
    fn clone(&self) -> Self {
        Self {
            deadline: self.deadline,
            cancel: self.cancel.as_ref().map(blaze_own::Share::share),
            span: self.span,
            world: blaze_own::Share::share(&self.world),
            plant: self.plant,
            class: self.class,
            path: self.path,
        }
    }
}

impl blaze_own::Share for CxBound {}

impl CxBound {
    /// Returns [`Stopped::Cancelled`] if the caller's scope was cancelled, or
    /// [`Stopped::Deadline`] if the caller's deadline has already passed on its clock.
    pub fn check(&self) -> Result<(), Stopped> {
        if self.plant != Plant::WaitIgnoresCancel
            && self.cancel.as_ref().is_some_and(Canceller::is_set)
        {
            return Err(Stopped::Cancelled { span: self.span });
        }
        if let Some(deadline) = self.deadline {
            if self.plant != Plant::WaitIgnoresDeadline && deadline.passed(self.world.now()) {
                return Err(Stopped::Deadline { span: self.span, at: deadline.get() });
            }
        }
        Ok(())
    }

    /// Computes remaining budget bounded by BOTH the caller's deadline and `cap`.
    pub fn remaining(&self, cap: core::time::Duration) -> Result<core::time::Duration, Stopped> {
        self.check()?;
        let Some(deadline) = self.deadline else {
            return Ok(cap);
        };
        if self.plant == Plant::WaitIgnoresDeadline {
            return Ok(cap);
        }
        let now = self.world.now();
        let rem = deadline.get().saturating_sub(now);
        if rem.is_zero() {
            return Err(Stopped::Deadline { span: self.span, at: deadline.get() });
        }
        Ok(rem.min(cap))
    }

    /// Derives a child [`Cx`] on `world` bounded by BOTH `max_budget` and this caller's
    /// cancellation lineage and deadline.
    pub fn child_on(
        &self,
        world: &Io,
        max_budget: core::time::Duration,
        scratch: usize,
    ) -> Result<Cx, Stopped> {
        // Sample `world.now()` BEFORE `self.remaining(max_budget)` so any preemption between the
        // two clock reads can only narrow (never widen) the derived child deadline.
        let target_now = world.now();
        let rem = self.remaining(max_budget)?;
        let deadline = Deadline::after(target_now, rem);
        Ok(Cx {
            deadline: Some(deadline),
            cancel: self.cancel.as_ref().map(Canceller::to_local),
            span: self.span,
            plant: self.plant,
            class: self.class,
            placed: Placed::on(
                0,
                None,
                Here::Outside,
                Seat::Root(OnceCell::new()),
                None,
                scratch,
                blaze_own::Share::share(world),
            ),
            path: self.path,
            end: None,
        })
    }
}

impl Seed {
    /// The task's context on the thread that runs it, which is `here`: its frame shared from
    /// now on by the task's contexts on this thread, its placement made here.
    pub(crate) fn grow(self, here: Here) -> Cx {
        let Seed { deadline, cancel, span, frame, world, plant, pool, class, worker, path } = self;
        // The seat (D171): a pool worker's own cell, or, on a thread outside the pool (a
        // joiner that runs its task itself), a caller cell of the task's own.
        let (worker, seat) = match here {
            Here::Worker(at) => (at, Seat::Pool(at)),
            Here::Outside => (worker, Seat::Root(OnceCell::new())),
        };
        Cx {
            deadline,
            cancel: cancel.map(LocalCancel::new),
            span,
            plant,
            class,
            placed: Placed::on(worker, pool, here, seat, Some(frame), 0, world),
            path,
            end: None,
        }
    }
}

/// A scope's cancellation, held where a scope's state is shared with its tasks' threads.
#[derive(Clone)]
pub(crate) struct Canceller(Arc<Cancel>);

impl blaze_own::Share for Canceller {}

impl Canceller {
    /// Cancels the scope: as [`Cx::cancel`].
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub(crate) fn cancel(&self) {
        self.0.set.store(true, Ordering::Release);
    }

    fn from_local(local: &LocalCancel) -> Self {
        blaze_own::Share::share(&local.0)
    }

    fn to_local(&self) -> LocalCancel {
        LocalCancel::from_canceller(blaze_own::Share::share(self))
    }

    fn is_set(&self) -> bool {
        self.0.is_set()
    }
}

/// A cooperative cancellation node: set on itself, or set in its lexical `outer` chain or
/// an attached `linked` [`CancelToken`] chain.
struct Cancel {
    set: AtomicBool,
    outer: Option<Arc<Cancel>>,
    linked: Option<Arc<Cancel>>,
}

impl Cancel {
    fn new(outer: Option<Arc<Cancel>>) -> Arc<Cancel> {
        Self::new_linked(outer, None)
    }

    fn new_linked(outer: Option<Arc<Cancel>>, linked: Option<Arc<Cancel>>) -> Arc<Cancel> {
        // alloc: once per scope or CancelSource/with_cancel_token attachment.
        Arc::new(Cancel { set: AtomicBool::new(false), outer, linked })
    }

    #[blaze::noalloc]
    #[blaze::nonblocking]
    fn is_set(&self) -> bool {
        // Fast path: check this node once with a single Acquire load.
        if self.set.load(Ordering::Acquire) {
            return true;
        }
        // Iterative traversal with a bounded branch stack: pure `outer` chains (scopes and
        // `CancelToken::child` trees) and `linked` token trees attached via `with_cancel_token`
        // walk in O(1) stack with zero allocation and zero recursion.
        const MAX_BRANCH_STACK: usize = 64;
        let mut stack: [Option<&Cancel>; MAX_BRANCH_STACK] = [None; MAX_BRANCH_STACK];
        let mut sp: usize = 0;
        let mut cur: Option<&Cancel> = match (self.outer.as_deref(), self.linked.as_deref()) {
            (Some(o), Some(l)) => {
                let mut l_cur = Some(l);
                while let Some(ln) = l_cur {
                    if ln.set.load(Ordering::Acquire) {
                        return true;
                    }
                    if let Some(ll) = ln.linked.as_deref() {
                        if let Some(slot) = stack.get_mut(sp) {
                            *slot = Some(ll);
                            sp += 1;
                        } else if ll.is_set() {
                            return true;
                        }
                    }
                    l_cur = ln.outer.as_deref();
                }
                Some(o)
            }
            (Some(next), None) | (None, Some(next)) => Some(next),
            (None, None) => return false,
        };
        loop {
            let Some(node) = cur else {
                if sp == 0 {
                    return false;
                }
                sp -= 1;
                cur = stack.get(sp).copied().flatten();
                continue;
            };
            if node.set.load(Ordering::Acquire) {
                return true;
            }
            let outer = node.outer.as_deref();
            let linked = node.linked.as_deref();
            match (outer, linked) {
                (Some(o), Some(l)) => {
                    let mut l_cur = Some(l);
                    while let Some(ln) = l_cur {
                        if ln.set.load(Ordering::Acquire) {
                            return true;
                        }
                        if let Some(ll) = ln.linked.as_deref() {
                            if let Some(slot) = stack.get_mut(sp) {
                                *slot = Some(ll);
                                sp += 1;
                            } else if ll.is_set() {
                                return true;
                            }
                        }
                        l_cur = ln.outer.as_deref();
                    }
                    cur = Some(o);
                }
                (Some(next), None) | (None, Some(next)) => {
                    cur = Some(next);
                }
                (None, None) => {
                    cur = None;
                }
            }
        }
    }
}

/// Public cooperative cancellation authority: creates read-only [`CancelToken`] handles and
/// triggers cooperative cancellation across all tokens, child sources, [`Cx`] contexts, and
/// [`crate::actors::ActorScope`]s linked beneath it without leaking internal `Scope` handles.
///
/// Tree propagation is strictly downward: cancelling a parent [`CancelSource`] cancels every
/// descendant token and source, while cancelling a child [`CancelSource`] never cancels its
/// parent.
#[derive(Clone)]
pub struct CancelSource {
    cancel: Arc<Cancel>,
}

impl blaze_own::Share for CancelSource {}

impl CancelSource {
    /// Creates a new root cooperative cancellation source.
    pub fn new() -> Self {
        Self { cancel: Cancel::new(None) }
    }

    /// Creates a child [`CancelSource`] linked beneath `parent`: cancelling `parent` cancels
    /// this child source and its descendants, while cancelling this child never cancels `parent`.
    pub fn child_of(parent: &CancelToken) -> Self {
        Self { cancel: Cancel::new(parent.cancel.as_ref().map(Arc::clone)) }
    }

    /// Creates a child [`CancelSource`] linked beneath this source.
    pub fn child(&self) -> Self {
        Self { cancel: Cancel::new(Some(Arc::clone(&self.cancel))) }
    }

    /// Returns a read-only [`CancelToken`] observing this source and its ancestor chain.
    pub fn token(&self) -> CancelToken {
        CancelToken { cancel: Some(Arc::clone(&self.cancel)) }
    }

    /// Cooperatively cancels this source, its [`CancelToken`], and all descendant tokens/scopes.
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn cancel(&self) {
        self.cancel.set.store(true, Ordering::Release);
    }

    /// Returns `true` if this source or any ancestor in its tree has been cancelled.
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn is_cancelled(&self) -> bool {
        self.cancel.is_set()
    }
}

impl Default for CancelSource {
    fn default() -> Self {
        Self::new()
    }
}

impl core::fmt::Debug for CancelSource {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("CancelSource")
            .field("cancelled", &self.is_cancelled())
            .finish()
    }
}

/// Read-only cooperative cancellation observer (`Send + Sync + Clone`), composable across
/// [`Cx::with_cancel_token`], services, and [`crate::actors::ActorScope`] without exposing
/// cancellation write authority or internal `Scope` handles.
#[derive(Clone)]
pub struct CancelToken {
    cancel: Option<Arc<Cancel>>,
}

impl blaze_own::Share for CancelToken {}

impl CancelToken {
    /// A zero-allocation token that is never cancelled.
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub const fn never() -> Self {
        Self { cancel: None }
    }

    /// Returns `true` once this token's source or any ancestor source has been cancelled.
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn is_cancelled(&self) -> bool {
        match &self.cancel {
            Some(cancel) => cancel.is_set(),
            None => false,
        }
    }

    /// Returns [`Stopped::Cancelled`] naming `span` once this token is cancelled.
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn check(&self, span: &'static str) -> Result<(), Stopped> {
        if self.is_cancelled() {
            Err(Stopped::Cancelled { span })
        } else {
            Ok(())
        }
    }

    /// Creates an independently cancellable child [`CancelSource`] beneath this token:
    /// cancelling the returned child does NOT cancel `self`, while cancelling `self`'s ancestor
    /// source cancels the child and all of its descendants.
    pub fn child(&self) -> CancelSource {
        CancelSource::child_of(self)
    }

    /// Consumes this token and creates an independently cancellable child [`CancelSource`]
    /// beneath it with zero extra atomic reference-count clone.
    pub fn into_child(self) -> CancelSource {
        CancelSource { cancel: Cancel::new(self.cancel) }
    }
}

impl Default for CancelToken {
    fn default() -> Self {
        Self::never()
    }
}

impl core::fmt::Debug for CancelToken {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("CancelToken")
            .field("cancelled", &self.is_cancelled())
            .finish()
    }
}

/// Typed failure returned by [`with_timeout`] when a narrowed deadline passes (or another
/// [`Stopped`] cause halts the bounded operation without losing provenance, rule 19).
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum TimeoutError {
    /// The effective deadline (`min(parent_deadline, now + requested)`) elapsed first.
    Elapsed {
        /// Span of the context that timed out.
        span: &'static str,
        /// The relative timeout duration requested by the caller.
        requested: core::time::Duration,
        /// The effective monotonic deadline that expired.
        at: core::time::Duration,
        /// Whether the enclosing parent context already had a tighter deadline than `now + requested`.
        parent_tighter: bool,
    },
    /// A non-deadline stop (`Stopped::Cancelled`, `Stopped::OutOfMemory`, or `Stopped::Stalled`)
    /// halted the operation; preserved losslessly.
    Stopped(Stopped),
}

impl TimeoutError {
    /// Maps a [`Stopped`] stop into [`TimeoutError`], turning [`Stopped::Deadline`] into
    /// [`TimeoutError::Elapsed`] and preserving every other variant losslessly.
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub const fn from_stopped(
        stopped: Stopped,
        requested: core::time::Duration,
        parent_tighter: bool,
    ) -> Self {
        match stopped {
            Stopped::Deadline { span, at } => {
                Self::Elapsed { span, requested, at, parent_tighter }
            }
            other @ (Stopped::Cancelled { .. }
            | Stopped::OutOfMemory { .. }
            | Stopped::Stalled { .. }) => Self::Stopped(other),
        }
    }

    /// Returns `true` when this error is [`TimeoutError::Elapsed`].
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub const fn is_elapsed(&self) -> bool {
        matches!(self, Self::Elapsed { .. })
    }
}

impl core::fmt::Display for TimeoutError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            TimeoutError::Elapsed { span, requested, at, parent_tighter } => {
                if *parent_tighter {
                    write!(
                        f,
                        "bstd::cx {span}: timed out at {at:?} (enclosing parent deadline was tighter than requested {requested:?})"
                    )
                } else {
                    write!(
                        f,
                        "bstd::cx {span}: timed out after {requested:?} (deadline {at:?} passed)"
                    )
                }
            }
            TimeoutError::Stopped(stopped) => write!(f, "bstd::cx timeout stopped: {stopped}"),
        }
    }
}

impl core::error::Error for TimeoutError {}

/// Runs `f` under a child [`Cx`] whose deadline is monotonically narrowed to
/// `min(cx.deadline(), now + dur)` (never extending a tighter parent deadline) and maps
/// [`Stopped::Deadline`] cleanly to [`TimeoutError::Elapsed`].
pub fn with_timeout<T>(
    cx: &Cx,
    dur: core::time::Duration,
    f: impl FnOnce(&Cx) -> Result<T, Stopped>,
) -> Result<T, TimeoutError> {
    let now = cx.io().now();
    let requested = Deadline::after(now, dur);
    let parent_tighter = cx.deadline() < requested;
    let child = cx.until(requested);
    if let Err(stopped) = child.stopped(child.io()) {
        return Err(TimeoutError::from_stopped(stopped, dur, parent_tighter));
    }
    match f(&child) {
        Ok(val) => Ok(val),
        Err(stopped) => Err(TimeoutError::from_stopped(stopped, dur, parent_tighter)),
    }
}

/// Kotlin-style `withTimeoutOrNull`: runs `f` under a child [`Cx`] whose deadline is
/// monotonically narrowed to `min(cx.deadline(), now + dur)`, returning `Some(val)` on
/// completion or `None` when stopped (`Stopped::Deadline`, `Stopped::Cancelled`,
/// `Stopped::OutOfMemory`, or `Stopped::Stalled`). Use [`with_timeout`] when callers need to
/// distinguish deadline expiry from cancellation or resource stops losslessly.
pub fn with_timeout_or_none<T>(
    cx: &Cx,
    dur: core::time::Duration,
    f: impl FnOnce(&Cx) -> Result<T, Stopped>,
) -> Option<T> {
    match with_timeout(cx, dur, f) {
        Ok(val) => Some(val),
        Err(
            TimeoutError::Elapsed { .. }
            | TimeoutError::Stopped(
                Stopped::Deadline { .. }
                | Stopped::Cancelled { .. }
                | Stopped::OutOfMemory { .. }
                | Stopped::Stalled { .. },
            ),
        ) => None,
    }
}

impl Cx {
    /// The root context of `world`: ending at `deadline` (`None`: never), never cancelled,
    /// named `main`, its frame of `scratch` bytes made at its first use.
    pub(crate) fn root(deadline: Option<Deadline>, scratch: usize, world: Io) -> Cx {
        let plant = world.plant();
        world.record_trace("main", RecordKind::Opened { parent: "main" });
        Cx {
            deadline,
            cancel: None,
            span: "main",
            plant,
            class: Class::Foreground,
            placed: Placed::on(0, None, Here::Outside, Seat::Root(OnceCell::new()), None, scratch, world),
            path: SpanPath::ROOT,
            end: None,
        }
    }

    /// The root context of a hosted run, `world` its hosted `Io`: as [`Cx::root`], its
    /// placement the one the run holds ([`Placement::HostedRoot`]). Only `bstd_hosted_start`
    /// makes it, once per run; a root the program makes itself (`io.cx`) has its own.
    pub(crate) fn hosted_root(deadline: Option<Deadline>, world: Io) -> Cx {
        let plant = world.plant();
        world.record_trace("main", RecordKind::Opened { parent: "main" });
        Cx { deadline, cancel: None, span: "main", plant, class: Class::Foreground, placed: Placement::HostedRoot(world), path: SpanPath::ROOT, end: None }
    }

    /// Where its task runs: shared by the task's contexts, or the hosted run's root's.
    fn placed(&self) -> &Placed {
        self.placed.get()
    }

    /// The root context of `world` on `pool` (std.md, "`Threads`"): as [`Cx::root`], its tasks
    /// spawned on the pool's workers, its own code on the calling thread, outside the pool.
    pub(crate) fn root_on(deadline: Deadline, frame: Frame, world: Io, pool: Pool) -> Cx {
        let plant = world.plant();
        world.record_trace("main", RecordKind::Opened { parent: "main" });
        Cx {
            deadline: Some(deadline),
            // A pool's fold may cancel its root (`PerWorker`'s tally): it has one from the start.
            cancel: Some(LocalCancel::new(Cancel::new(None))),
            span: "main",
            plant,
            class: Class::Foreground,
            placed: Placed::on(0, Some(pool), Here::Outside, Seat::Root(OnceCell::new()), Some(frame), 0, world),
            path: SpanPath::ROOT,
            end: None,
        }
    }

    /// A child whose deadline is the earlier of this one's and `deadline`: never later.
    pub fn until(&self, deadline: Deadline) -> Cx {
        let deadline = match self.plant {
            Plant::UntilWidens => deadline,
            Plant::None | Plant::SubdirKeepsParent | Plant::OpenCreates | Plant::LexicalParent | Plant::WaitIgnoresDeadline | Plant::WaitIgnoresCancel | Plant::ArenaUnlimited | Plant::SyncSkipped | Plant::EnvOnlyReplaces | Plant::CancelSkipsWait | Plant::CloseSkipsSync | Plant::JoinDropsFailure | Plant::OffersIgnored | Plant::OnlyWidens | Plant::KvPutUnsynced | Plant::LocalDropsChunk | Plant::HttpOnlyIgnored | Plant::BudgetCheckedAfter | Plant::KeyIgnoresLast | Plant::MemoNeverEvicts | Plant::MemoSharesPoints | Plant::NestedUnderGrandparent | Plant::PublishBeforeRename | Plant::DurableSkipsNameSync | Plant::UnsyncedRenameSyncs | Plant::FlushedBeforeFlush | Plant::StaleFlushedCloned | Plant::ParJoinsInRunOrder | Plant::FreezeLeaks | Plant::SwapFreesAtOnce | Plant::FlightComputesTwice | Plant::ChanPassesCapacity | Plant::PublishOnceOverwrites | Plant::OrderTokenTwice | Plant::TaskMigrates | Plant::AncestorsUnbounded | Plant::SharedTemporary | Plant::ReplaceOnPublish => self.deadline().min(deadline),
        };
        Cx { deadline: Some(deadline), ..self.child() }
    }

    /// Derives a child context bound to a secondary [`Io`] (`Io::beside`) with `deadline` on
    /// `world`'s clock while preserving this context's cancellation lineage (`self.cancel`), span,
    /// and plant so parent cancellation stops waits on the secondary `Io` immediately.
    pub(crate) fn on_beside(&self, world: Io, deadline: Deadline) -> Cx {
        Cx {
            deadline: Some(deadline),
            placed: Placed::on(0, None, Here::Outside, Seat::Root(OnceCell::new()), None, crate::mem::TASK_FRAME, world),
            ..self.child()
        }
    }

    /// Captures a `Send + Sync` [`CxBound`] carrying this context's cancellation lineage and
    /// deadline so secondary `Io` operations inherit both without thread-locals (rules 18, 75).
    pub fn bound(&self) -> CxBound {
        CxBound {
            deadline: self.deadline,
            cancel: self.cancel.as_ref().map(Canceller::from_local),
            span: self.span,
            world: blaze_own::Share::share(self.io()),
            plant: self.plant,
            class: self.class,
            path: self.path,
        }
    }

    /// A child named `name`, inside this one's span: its waits say they are `name`'s, and the
    /// span's opening is recorded.
    ///
    /// For the telemetry ([`crate::telemetry`], "Spans across tasks") the span is the life of
    /// the value returned: from `Spans` its worker's cell opens it now and its drop closes it;
    /// its children and the tasks it spawns are charged under its path. At `Totals`, or on a
    /// world with no cells, nothing more than the trace's record is done.
    pub fn span(&self, name: &'static str) -> Cx {
        let io = self.io();
        io.record_trace(name, RecordKind::Opened { parent: self.span });
        let child = Cx { span: name, ..self.child() };
        let workers = io.workers();
        if !workers.telemetry_level().is_some_and(|level| level.keeps(crate::telemetry::Level::Spans)) {
            return child;
        }
        let wall = ns_of(io.now());
        let parent = self.path;
        let opened = self.on_worker(|w| {
            let (tally, cell) = w.telemetry()?;
            let at = cell.snapshot(tally);
            cell.span_open(&parent, name, wall, at)
        });
        match opened {
            Some((slot, path)) => Cx {
                path,
                end: Some(SpanEnd { slot, placed: self.placed.clone(), span: self.span }),
                ..child
            },
            None => child,
        }
    }

    /// `what` happened, in this span: recorded on the driver's clock.
    pub fn event(&self, what: &'static str) {
        self.io().record_trace(self.span, RecordKind::Event(what));
    }

    /// The deadline every wait under it ends by.
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn deadline(&self) -> Deadline {
        match self.deadline {
            Some(deadline) => deadline,
            None => Deadline::NEVER,
        }
    }

    /// The span's name.
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn name(&self) -> &'static str {
        self.span
    }

    /// Whether its scope, or a scope it is inside, was cancelled.
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn cancelled(&self) -> bool {
        match &self.cancel {
            Some(cancel) => cancel.is_set(),
            None => false,
        }
    }

    /// Whether this context belongs to a cancellable scope (a root context has none).
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub(crate) fn cancellable(&self) -> bool {
        self.cancel.is_some()
    }

    /// [`Stopped::Cancelled`] once its scope was cancelled: the line a long computation calls.
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn check(&self) -> Result<(), Stopped> {
        match self.cancelled() {
            true => Err(Stopped::Cancelled { span: self.span }),
            false => Ok(()),
        }
    }

    /// The task's frame, for `Vec::new_in(cx.frame())`: freed when the task ends. A root's is
    /// made at this first ask (it reserves nothing until it hands out bytes).
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn frame(&self) -> &Frame {
        self.placed().frame()
    }

    /// Empty bytes in the task's frame, named by the span when they run out of room.
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn bytes(&self) -> Bytes<'_> {
        Bytes::new_in(self.placed().frame(), self.span)
    }

    /// Runs `f` with a child context backed by a fresh scratch frame of at most `scratch` bytes
    /// (taken from the calling thread's warm chunk shelf, ~2 ns once warm) that is released when
    /// `f` returns or unwinds. What `f` allocates in `scratch_cx.frame()` never accumulates across
    /// iterations of a loop or batch, while still inheriting this context's deadline,
    /// cancellation, span, worker seat and telemetry path.
    ///
    /// Returns [`Stopped::OutOfMemory`] if the scratch frame cannot be reserved.
    pub fn scratch<R>(&self, scratch: usize, f: impl FnOnce(&Cx) -> R) -> Result<R, Stopped> {
        self.check()?;
        let frame = Frame::with_reserve(scratch, blaze_mem::Tag::Frames)
            .map_err(|_| Stopped::OutOfMemory { arena: self.span, asked: scratch })?;
        let placed = self.placed();
        let io = self.io();
        let seat = placed.child_seat(io.workers(), self.span);
        let child = Cx {
            deadline: self.deadline,
            // clone: local non-atomic Rc clone.
            cancel: self.cancel.clone(),
            span: self.span,
            plant: self.plant,
            class: self.class,
            placed: Placed::on(placed.worker.get(), placed.pool.clone(), placed.here, seat, Some(frame), scratch, io.clone()),
            path: self.path,
            end: None,
        };
        Ok(f(&child))
    }

    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub(crate) fn plant(&self) -> Plant {
        self.plant
    }

    /// The world it came from.
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub(crate) fn io(&self) -> &Io {
        self.placed.io()
    }

    /// A narrow `Send + Sync + Clone` handle for spawning root [`Cx`] values on background
    /// threads (e.g. tickers, status watchers, shared stores) without handing down the whole `Io`.
    pub fn spawner(&self) -> CxSpawn {
        CxSpawn::new(self.io().clone())
    }

    /// Whether this context's world is simulated (no real host OS/filesystem).
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn is_simulated(&self) -> bool {
        self.io().is_sim()
    }

    /// Returns a read-only [`CancelToken`] observing this context's cancellation chain, or
    /// [`CancelToken::never`] for a root context that cannot be cancelled.
    pub fn cancel_token(&self) -> CancelToken {
        CancelToken { cancel: self.cancel.as_ref().map(|c| Arc::clone(c.arc())) }
    }

    /// Derives a child [`Cx`] cooperatively cancelled when EITHER this context's existing chain
    /// OR `token` (or any ancestor of `token`) is cancelled. Cancelling scopes created beneath the
    /// returned child never mutates `token`.
    pub fn with_cancel_token(&self, token: &CancelToken) -> Cx {
        let Some(tok_arc) = token.cancel.as_ref() else {
            return self.child();
        };
        let outer = self.cancel.as_ref().map(|c| Arc::clone(c.arc()));
        let combined = match outer {
            Some(parent_arc) => Cancel::new_linked(Some(parent_arc), Some(Arc::clone(tok_arc))),
            None => Cancel::new(Some(Arc::clone(tok_arc))),
        };
        Cx { cancel: Some(LocalCancel::new(combined)), ..self.child() }
    }

    /// Runs `f` under a monotonically narrowed deadline (`min(self.deadline(), now + dur)`),
    /// mapping [`Stopped::Deadline`] cleanly to [`TimeoutError::Elapsed`].
    pub fn with_timeout<T>(
        &self,
        dur: core::time::Duration,
        f: impl FnOnce(&Cx) -> Result<T, Stopped>,
    ) -> Result<T, TimeoutError> {
        with_timeout(self, dur, f)
    }

    /// Kotlin-style `withTimeoutOrNull`: runs `f` under a monotonically narrowed deadline
    /// (`min(self.deadline(), now + dur)`), returning `Some(val)` on success or `None` on timeout.
    pub fn with_timeout_or_none<T>(
        &self,
        dur: core::time::Duration,
        f: impl FnOnce(&Cx) -> Result<T, Stopped>,
    ) -> Option<T> {
        with_timeout_or_none(self, dur, f)
    }

    /// A scope of tasks inside this one: spawn its tasks with [`Scope::spawn`], then
    /// [`Scope::join`] it, which returns once each has ended, with the first that failed. A
    /// task may borrow from the frame that holds the scope. The scope is linear: leaving it
    /// unjoined is a compile error (docs/plan/design/std.md, "Tasks and waiting").
    #[track_caller]
    pub fn scope(&self) -> Scope<'_> {
        Scope::new(self.scoped())
    }

    /// `body` run with a scope of tasks inside this one, which is then joined: its result,
    /// or the first of its tasks that failed. The convenience over [`Cx::scope`].
    #[track_caller]
    pub fn scope_with<'p, R>(&'p self, body: impl FnOnce(&Scope<'p>) -> R) -> Result<R, TaskError> {
        let scope = self.scope();
        let made = body(&scope);
        match scope.join(self) {
            Ok(()) => Ok(made),
            Err(failed) => Err(failed),
        }
    }

    /// A supervisor scope of tasks inside this one (Kotlin `supervisorScope`): a linear lexical
    /// child scope that cannot end until every spawned child finishes and runs cleanup, while
    /// isolating each child's error or panic so healthy siblings are NOT cancelled.
    ///
    /// Parent cancellation or an explicit [`SupervisorScope::cancel`] call still propagates
    /// cooperatively down to all children.
    #[track_caller]
    pub fn supervisor_scope(&self) -> SupervisorScope<'_> {
        SupervisorScope::new(self.scoped())
    }

    /// Runs `body` inside a lexical [`SupervisorScope`] and waits for every spawned child to
    /// finish and clean up before returning. Individual child errors/panics stay isolated on
    /// their [`crate::task::Task::join`] handles without cancelling siblings.
    #[track_caller]
    pub fn supervisor_scope_with<'p, R>(
        &'p self,
        body: impl FnOnce(&SupervisorScope<'p>) -> R,
    ) -> Result<R, TaskError> {
        let scope = self.supervisor_scope();
        let made = body(&scope);
        match scope.join(self) {
            Ok(()) => Ok(made),
            Err(failed) => Err(failed),
        }
    }

    /// Drives a sans-IO [`blaze_machine::Machine`] through `handler` under a child [`Cx::span`],
    /// checking this context's cancellation and deadline before each request and translating a
    /// [`Stopped`] into [`blaze_machine::Stopped`] so the machine may run bounded graceful cleanup
    /// ([`blaze_machine::Machine::on_cancel`]) or abandon cleanly.
    pub fn drive_machine<M, Ctx, H>(
        &self,
        span: &'static str,
        #[blaze::consumes] handler: &mut H,
        machine_cx: &mut Ctx,
        #[blaze::consumes] machine: M,
        opts: blaze_machine::DriveOpts,
    ) -> Result<M::Out, blaze_machine::DriveError<M::Err, H::Error>>
    where
        M: blaze_machine::Machine<Ctx>,
        H: blaze_machine::Handler<M::Req>,
    {
        let child = self.span(span);
        let mut guarded = CxMachineHandler {
            cx: &child,
            inner: handler,
            grace: blaze_machine::GraceBudget::DEFAULT,
            in_cleanup: false,
            performed: 0,
        };
        let result = blaze_machine::drive(&mut guarded, machine_cx, machine, opts);
        if guarded.performed == 0 && result.is_ok() {
            if let Err(stopped) = child.stopped(child.io()) {
                return Err(blaze_machine::DriveError::Stopped(stopped_to_machine(
                    stopped,
                    guarded.grace,
                )));
            }
        }
        result
    }

    /// Executes one typed [`blaze_machine::Request`] through `handler` under a child
    /// [`Cx::span`], checking this context's cancellation and deadline before dispatching and
    /// delivering the request's (possibly borrowed) answer to `deliver`.
    pub fn run_with<R, H, Out>(
        &self,
        span_name: &'static str,
        #[blaze::consumes] handler: &mut H,
        #[blaze::consumes] request: R,
        #[blaze::consumes] deliver: impl FnOnce(R::Answer<'_>) -> Out,
    ) -> Result<Out, RunError<H::Error>>
    where
        R: blaze_machine::Request,
        H: blaze_machine::Handler<R>,
    {
        let child = self.span(span_name);
        if let Err(stopped) = child.stopped(child.io()) {
            handler.discard(request).map_err(RunError::Handler)?;
            return Err(RunError::Stopped(stopped_to_machine(
                stopped,
                blaze_machine::GraceBudget::NONE,
            )));
        }
        match handler.perform(request, |perf| match perf {
            blaze_machine::Perform::Answered(ans) => Ok(deliver(ans)),
            blaze_machine::Perform::Stopped(stopped) => Err(RunError::Stopped(stopped)),
        }) {
            Ok(res) => res,
            Err(err) => Err(RunError::Handler(err)),
        }
    }

    /// Executes one typed [`blaze_machine::Request`] with an owned answer through `handler`
    /// under a child [`Cx::span`], checking this context's cancellation and deadline before
    /// dispatching. For requests whose answer borrows handler scratch bytes (such as
    /// `blaze_core::request::Read`), use [`Cx::run_with`].
    pub fn run<R, H, A>(
        &self,
        span_name: &'static str,
        #[blaze::consumes] handler: &mut H,
        #[blaze::consumes] request: R,
    ) -> Result<A, RunError<H::Error>>
    where
        R: for<'s> blaze_machine::Request<Answer<'s> = A>,
        H: blaze_machine::Handler<R>,
    {
        self.run_with(span_name, handler, request, |ans| ans)
    }

    /// The one wait: the next completion of `tag` from `io`, until this context's deadline.
    /// It ends ready, or with [`Stopped::Cancelled`] once the scope is cancelled, or
    /// [`Stopped::Deadline`] once the deadline passes on the driver's clock, or
    /// [`Stopped::Stalled`] if the driver keeps answering early (rule bounded-progress). A
    /// stopped wait gives up a one-shot tag ([`Ends::Once`]); a stream's stays its owner's.
    /// A one-shot wait stopped by cancellation first waits, heeding no cancellation and until
    /// the deadline, for its effect to end ([`Io::settle`]): nothing it does lands after the
    /// task has seen `Cancelled`.
    ///
    /// In S1's `Inline` layout it polls the driver on the calling thread ([`Io::poll`]); a
    /// fiber layout parks the task here instead.
    pub(crate) fn wait(&self, io: &Io, tag: Tag, ends: Ends) -> Result<Done, Stopped> {
        self.charged(io, self.span, None, || self.wait_now(io, tag, ends))
    }

    /// Waits for any tag in `tags` to complete, returning `(index, done)` for the first ready
    /// op, or `Err(stopped)` without abandoning any tag (so linear callers can finish or cancel
    /// every still-in-flight `Pending` explicitly).
    pub(crate) fn wait_any(&self, io: &Io, tags: &[Tag]) -> Result<(usize, Done), Stopped> {
        self.charged(io, self.span, None, || self.wait_any_now(io, tags))
    }

    fn wait_any_now(&self, io: &Io, tags: &[Tag]) -> Result<(usize, Done), Stopped> {
        let deadline = if self.plant == Plant::WaitIgnoresDeadline {
            Deadline::NEVER
        } else {
            self.deadline()
        };
        self.waits();
        // Build once outside the world lock, then reuse across every poll.
        let mut positions = blaze_own::Vec::new_in(self.frame());
        positions.try_reserve_exact(tags.len()).map_err(|_| Stopped::OutOfMemory {
            arena: self.span,
            asked: tags.len().saturating_mul(size_of::<(Tag, usize)>()),
        })?;
        for (idx, &tag) in tags.iter().enumerate() {
            positions.push((tag, idx));
        }
        positions.sort_unstable();
        positions.dedup_by_key(|pair| pair.0);
        let mut idle = 0;
        loop {
            if let Some(found) = io.take_any(positions.as_slice()) {
                return Ok(found);
            }
            if self.plant != Plant::WaitIgnoresCancel && self.cancelled() {
                return Err(Stopped::Cancelled { span: self.span });
            }
            if deadline.passed(io.now()) {
                return Err(Stopped::Deadline { span: self.span, at: deadline.get() });
            }
            if idle == io.limits().poll_fuel {
                return Err(Stopped::Stalled { span: self.span, polls: idle });
            }
            match io.take_any_or_poll(positions.as_slice(), deadline) {
                crate::io::PollStep::Found(found) => {
                    self.resumed();
                    return Ok(found);
                }
                crate::io::PollStep::Polled(0) => idle += 1,
                crate::io::PollStep::Polled(_) => idle = 0,
            }
            self.resumed();
        }
    }

    /// `f` with the cell of the worker this task is on now held, `&mut` (D171,
    /// [`crate::workers`]): its registered slots ([`Worker::slot`]), its scratch frame, its
    /// meter, its trace rows and its random stream. The closure cannot wait: it is `Send`, so
    /// it captures no `&Cx`; what it returns cannot borrow the cell. The worker is found from
    /// the task's placement, read now, so a task that moved since its last call finds the
    /// worker it is on now.
    ///
    /// # Panics
    ///
    /// When the cell is held already (an `on_worker` reached from inside another's on the
    /// same cell), a slot's make panicked, or a thread outside the pool finds every caller
    /// cell leased: the task fails naming it (rule 20).
    pub fn on_worker<R>(&self, f: impl FnOnce(&mut Worker<'_>) -> R + Send) -> R {
        let workers = self.io().workers();
        let id = self.placed().cell(workers, self.span);
        workers.enter(id, f)
    }

    /// `wait` run, and the time it took on the world's clock charged to the worker this task
    /// is on as it returns, under `on` (`id`): every wait of bstd accounts itself this way
    /// (D171), whatever it ends in.
    pub(crate) fn charged<R>(&self, io: &Io, on: &'static str, id: Option<u64>, wait: impl FnOnce() -> R) -> R {
        let began = ns_of(io.now());
        let out = wait();
        let ended = ns_of(io.now()).max(began);
        self.on_worker(|w| charge_wait_at(w, on, id, began, ended, NoPlant));
        out
    }

    fn wait_now(&self, io: &Io, tag: Tag, ends: Ends) -> Result<Done, Stopped> {
        let deadline = match self.plant {
            Plant::WaitIgnoresDeadline => Deadline::NEVER,
            Plant::None | Plant::SubdirKeepsParent | Plant::OpenCreates | Plant::LexicalParent | Plant::UntilWidens | Plant::WaitIgnoresCancel | Plant::ArenaUnlimited | Plant::SyncSkipped | Plant::EnvOnlyReplaces | Plant::CancelSkipsWait | Plant::CloseSkipsSync | Plant::JoinDropsFailure | Plant::OffersIgnored | Plant::OnlyWidens | Plant::KvPutUnsynced | Plant::LocalDropsChunk | Plant::HttpOnlyIgnored | Plant::BudgetCheckedAfter | Plant::KeyIgnoresLast | Plant::MemoNeverEvicts | Plant::MemoSharesPoints | Plant::NestedUnderGrandparent | Plant::PublishBeforeRename | Plant::DurableSkipsNameSync | Plant::UnsyncedRenameSyncs | Plant::FlushedBeforeFlush | Plant::StaleFlushedCloned | Plant::ParJoinsInRunOrder | Plant::FreezeLeaks | Plant::SwapFreesAtOnce | Plant::FlightComputesTwice | Plant::ChanPassesCapacity | Plant::PublishOnceOverwrites | Plant::OrderTokenTwice | Plant::TaskMigrates | Plant::AncestorsUnbounded | Plant::SharedTemporary | Plant::ReplaceOnPublish => self.deadline(),
        };
        self.waits();
        let mut idle = 0;
        loop {
            if let Some(done) = io.take(tag) {
                return Ok(done);
            }
            let stopped = if self.plant != Plant::WaitIgnoresCancel && self.cancelled() {
                Some(Stopped::Cancelled { span: self.span })
            } else if deadline.passed(io.now()) {
                Some(Stopped::Deadline { span: self.span, at: deadline.get() })
            } else if idle == io.limits().poll_fuel {
                Some(Stopped::Stalled { span: self.span, polls: idle })
            } else {
                None
            };
            if let Some(stopped) = stopped {
                if ends == Ends::Once {
                    let settles = matches!(stopped, Stopped::Cancelled { .. }) && self.plant != Plant::CancelSkipsWait;
                    match settles {
                        // Ended or given up: either way its tag is no longer waited on.
                        true => {
                            if let Ok(done) = io.settle(tag, deadline, self.span) {
                                io.discard_settled(tag, done);
                            }
                        }
                        false => io.forget(tag, Ends::Once),
                    }
                }
                return Err(stopped);
            }
            match io.take_or_poll(tag, deadline) {
                // A completion this poll made is a resume like any other: the placement is
                // updated (and, under the plant, moved) before the task goes on. Returning
                // before `resumed` (84f2a75157) left a timer's wait unseen by it, so
                // tests::placement's control never saw a task move.
                crate::io::PollStep::Found(done) => {
                    self.resumed();
                    return Ok(done);
                }
                crate::io::PollStep::Polled(0) => idle += 1,
                crate::io::PollStep::Polled(_) => idle = 0,
            }
            self.resumed();
        }
    }

    /// The one wait, for a condition bstd keeps itself rather than a completion of the
    /// driver's (bytes in an in-memory pipe, a key the simulated terminal will send): until
    /// `ready` gives a value, or this context's deadline or cancellation, with the same typed
    /// stops as [`Cx::wait`]. `ready` is asked before each poll of the driver.
    ///
    /// In S1's `Inline` layout nothing else runs while a task waits, so a condition only
    /// another task could make true ends here at the deadline; a fiber layout parks the task
    /// on the condition's key instead, and its maker wakes it.
    pub(crate) fn wait_for<T>(&self, io: &Io, ready: impl FnMut() -> Option<T>) -> Result<T, Stopped> {
        self.charged(io, self.span, None, || self.wait_for_now(io, ready))
    }

    fn wait_for_now<T>(&self, io: &Io, mut ready: impl FnMut() -> Option<T>) -> Result<T, Stopped> {
        let deadline = match self.plant {
            Plant::WaitIgnoresDeadline => Deadline::NEVER,
            Plant::None | Plant::SubdirKeepsParent | Plant::OpenCreates | Plant::LexicalParent | Plant::UntilWidens | Plant::WaitIgnoresCancel | Plant::ArenaUnlimited | Plant::SyncSkipped | Plant::EnvOnlyReplaces | Plant::CancelSkipsWait | Plant::CloseSkipsSync | Plant::JoinDropsFailure | Plant::OffersIgnored | Plant::OnlyWidens | Plant::KvPutUnsynced | Plant::LocalDropsChunk | Plant::HttpOnlyIgnored | Plant::BudgetCheckedAfter | Plant::KeyIgnoresLast | Plant::MemoNeverEvicts | Plant::MemoSharesPoints | Plant::NestedUnderGrandparent | Plant::PublishBeforeRename | Plant::DurableSkipsNameSync | Plant::UnsyncedRenameSyncs | Plant::FlushedBeforeFlush | Plant::StaleFlushedCloned | Plant::ParJoinsInRunOrder | Plant::FreezeLeaks | Plant::SwapFreesAtOnce | Plant::FlightComputesTwice | Plant::ChanPassesCapacity | Plant::PublishOnceOverwrites | Plant::OrderTokenTwice | Plant::TaskMigrates | Plant::AncestorsUnbounded | Plant::SharedTemporary | Plant::ReplaceOnPublish => self.deadline(),
        };
        self.waits();
        let mut idle = 0;
        loop {
            if let Some(got) = ready() {
                return Ok(got);
            }
            if self.plant != Plant::WaitIgnoresCancel && self.cancelled() {
                return Err(Stopped::Cancelled { span: self.span });
            }
            if deadline.passed(io.now()) {
                return Err(Stopped::Deadline { span: self.span, at: deadline.get() });
            }
            if idle == io.limits().poll_fuel {
                return Err(Stopped::Stalled { span: self.span, polls: idle });
            }
            match io.poll(deadline) {
                0 => idle += 1,
                _ => idle = 0,
            }
            self.resumed();
        }
    }

    /// The task resumes from a wait: on the worker, and the OS thread, it started on (std.md,
    /// "Layouts"). Under `Inline` the wait polled on the task's own thread, so this only
    /// checks; a fiber layout's park returns here, and its scheduler must put the task back
    /// where it ran. Built by blaze the rule is lifted: a task may move, because blaze refuses
    /// a value that is not `Send` live across a call that can wait, and the check goes.
    /// The task is about to wait: at its first, a debug build marks the thread it is on, which
    /// is the one it started on (it has not waited yet, so it has not moved).
    fn waits(&self) {
        #[cfg(all(debug_assertions, not(blaze)))]
        if self.placed().thread.get().is_none() {
            self.placed().thread.set(Some(crate::rt::thread_mark()));
        }
    }

    /// Where the placement is updated at a resume (D171): the next `on_worker` reads the seat
    /// again, so a task moved here finds the worker it is on now. A simulated move changes the
    /// model worker below; a fiber layout's scheduler sets the seat to the worker it resumes
    /// the fiber on, here.
    fn resumed(&self) {
        if self.plant == Plant::TaskMigrates {
            let placed = self.placed();
            placed.worker.set(placed.worker.get() + 1);
        }
        #[cfg(all(debug_assertions, not(blaze)))]
        if Some(crate::rt::thread_mark()) != self.placed().thread.get() {
            panic!(
                "bstd::cx task {}: resumed from a wait on another thread than it started on \
                 (std.md, \"Layouts\": a started task never changes its thread)",
                self.span
            );
        }
    }

    /// The worker this context's task was placed on at its start, which it keeps.
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub(crate) fn worker(&self) -> u32 {
        self.placed().worker.get()
    }

    /// Takes the task's lock-order token: `false` when it is out already.
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub(crate) fn take_order(&self) -> bool {
        let was_out = self.placed().order_out.replace(true);
        !was_out || self.plant == Plant::OrderTokenTwice
    }

    /// Gives the task's lock-order token back.
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub(crate) fn give_order(&self) {
        self.placed().order_out.set(false);
    }

    /// Whether this context stopped already at `now`: then a call asks nothing of the driver.
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub(crate) fn stopped_by(&self, now: core::time::Duration) -> Result<(), Stopped> {
        if self.plant != Plant::WaitIgnoresCancel {
            self.check()?;
        }
        if let Some(deadline) = self.deadline {
            if self.plant != Plant::WaitIgnoresDeadline && deadline.passed(now) {
                return Err(Stopped::Deadline { span: self.span, at: deadline.get() });
            }
        }
        Ok(())
    }

    /// [`Cx::stopped_by`] at `io`'s now, read only when there is a deadline to compare it
    /// with: a context with none (a hello's root) asks the clock nothing.
    #[blaze::noalloc(trusted = "Io::now reads the monotonic clock without allocating")]
    #[blaze::nonblocking(trusted = "Io::now reads the monotonic clock without blocking")]
    pub(crate) fn stopped(&self, io: &Io) -> Result<(), Stopped> {
        match self.deadline {
            Some(_) => self.stopped_by(io.now()),
            None if self.plant == Plant::WaitIgnoresCancel => Ok(()),
            None => self.check(),
        }
    }

    /// The context of a scope inside this task: its own cancellation, under this one's.
    pub(crate) fn scoped(&self) -> Cx {
        let outer = self.cancel.as_ref().map(|c| Arc::clone(c.arc()));
        Cx { cancel: Some(LocalCancel::new(Cancel::new(outer))), ..self.child() }
    }

    /// The context of a task of the scope `self` is: the scope's deadline and cancellation,
    /// its own name and frame.
    /// It is placed on `worker` and stays there (std.md, "Layouts").
    pub(crate) fn task(&self, name: &'static str, frame: Frame, worker: u32) -> Cx {
        let io = self.io();
        io.record_trace(name, RecordKind::Opened { parent: self.span });
        let seat = self.placed().child_seat(io.workers(), self.span);
        let placed = Placed::on(worker, self.placed().pool.clone(), self.placed().here, seat, Some(frame), 0, io.clone());
        Cx { span: name, placed, ..self.child() }
    }

    /// What of the context of a task of the scope `self` is crosses to the thread that will
    /// run it (std.md, "A `Seed`"): as [`Cx::task`], with the scope's `class`; `worker` is the
    /// placement model's, used if the task is grown outside the pool. The task's opening is
    /// recorded here, on the spawner, so the trace's order of openings is the spawner's.
    pub(crate) fn seed(&self, name: &'static str, frame: Frame, class: Class, worker: u32) -> Seed {
        let io = self.io();
        io.record_trace(name, RecordKind::Opened { parent: self.span });
        Seed {
            deadline: self.deadline,
            cancel: self.cancel.as_ref().map(|c| Arc::clone(c.arc())),
            span: name,
            frame,
            world: io.clone(),
            plant: self.plant,
            pool: self.placed().pool.clone(),
            class,
            worker,
            path: self.path,
        }
    }

    /// The pool its tasks are spawned on: none under `Inline`.
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub(crate) fn pool(&self) -> Option<&Pool> {
        self.placed().pool.as_ref()
    }

    /// Where the code holding this context runs, as its pool knows it.
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub(crate) fn here(&self) -> Here {
        self.placed().here
    }

    /// Which worker of its pool this context's task runs on, which it keeps to its end (std.md,
    /// "Layouts"); [`crate::task::PoolWorker::thread_name`] is its thread's name. Off the pool
    /// (the entry's thread, an `Inline` root and what is under it, a joiner that runs a task
    /// itself) it is [`crate::task::NotAWorker::Outside`] naming the span, never a made-up
    /// index. Free: one read of the task's placement.
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn worker_id(&self) -> Result<crate::task::PoolWorker, crate::task::NotAWorker> {
        match self.here() {
            Here::Worker(at) => Ok(crate::task::PoolWorker::new(at)),
            Here::Outside => Err(crate::task::NotAWorker::Outside { span: self.span }),
        }
    }

    /// How many workers its scopes run tasks on: the pool's count, one under `Inline`. What a
    /// [`crate::task::PerWorker`] is made with.
    pub fn workers(&self) -> u32 {
        self.layout().workers()
    }

    /// The class of the scope this context is in.
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub(crate) fn class(&self) -> Class {
        self.class
    }

    /// The layout a scope of this context runs: `Threads` on a pool, `Inline` without one.
    pub(crate) fn layout(&self) -> Layout {
        match &self.placed().pool {
            Some(pool) => Layout::Threads { workers: pool.workers() },
            None => Layout::Inline,
        }
    }

    /// This context's cancellation, to be set from another thread (a task's failure).
    ///
    /// # Panics
    ///
    /// On a context with no cancellation (an `Inline` root, which nothing cancels): only a
    /// scope's contexts, and a pool's root, are cancelled.
    pub(crate) fn canceller(&self) -> Canceller {
        Canceller(Arc::clone(self.cancellation()))
    }

    fn cancellation(&self) -> &Arc<Cancel> {
        match &self.cancel {
            Some(cancel) => cancel.arc(),
            None => panic!("bstd::cx {}: cancelled outside a scope (a root is never cancelled; std.md, \"Cancellation\")", self.span),
        }
    }

    /// This context, in a scope of `class`: what a narrowed scope gives the tasks it runs.
    pub(crate) fn with_class(self, class: Class) -> Cx {
        Cx { class, ..self }
    }

    /// Cancels the scope this context's cancellation is: every context sharing it, and every
    /// scope inside it.
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub(crate) fn cancel(&self) {
        self.cancellation().set.store(true, Ordering::Release);
    }

    /// The telemetry hook of a task's start, on the context the task runs in: its worker's cell
    /// counts it and, from `Spans`, makes it the worker's current task (what its waits' records
    /// name) and takes its snapshot. `None` on a world with no cells.
    pub(crate) fn task_began(&self, name: &'static str) -> Option<Begun> {
        let io = self.io();
        io.workers().telemetry_level()?;
        let wall = ns_of(io.now());
        let path = self.path;
        self.on_worker(|w| {
            let (tally, cell) = w.telemetry()?;
            let at = cell.snapshot(tally);
            Some(cell.task_open(name, &path, wall, at))
        })
    }

    /// The telemetry hook of a task's end (`failed`: its panic or error failed it), on the
    /// same context as its [`Cx::task_began`]: the pool counts it; from `Spans` its use is
    /// charged under its path and its record kept for the chain.
    pub(crate) fn task_ended(&self, begun: Option<Begun>, failed: bool) {
        let Some(begun) = begun else { return };
        let wall = ns_of(self.io().now());
        self.on_worker(|w| {
            if let Some((tally, cell)) = w.telemetry() {
                let now = cell.snapshot(tally);
                // A task's slot is its own cell's (began on this context's worker, which a
                // started task never leaves): a refusal is counted by the cell.
                cell.task_close(begun, wall, now, failed);
            }
        });
    }

    fn child(&self) -> Cx {
        Cx {
            deadline: self.deadline,
            // Zero atomic RMWs: both `LocalCancel` and `Placement` are local `Rc` clones.
            cancel: self.cancel.clone(),
            span: self.span,
            plant: self.plant,
            class: self.class,
            placed: self.placed.clone(),
            path: self.path,
            // The span's end is its own context's alone.
            end: None,
        }
    }
}

impl core::fmt::Debug for Cx {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Cx")
            .field("span", &self.span)
            .field("deadline", &self.deadline)
            .field("cancelled", &self.cancelled())
            .finish()
    }
}

/// Narrow `Send + Sync + Clone` capability that only spawns root [`Cx`] values on another thread
/// (no `Fs`, `Env`, `Net`, `Clock`, `Out`, `Args`, `Host`, or `Rng`). Obtained from [`Cx::spawner`]
/// or [`Io::spawner`].
#[derive(Clone)]
pub struct CxSpawn {
    world: Io,
}

impl CxSpawn {
    pub(crate) fn new(world: Io) -> CxSpawn {
        CxSpawn { world }
    }

    /// Creates a root [`Cx`] on the calling thread with `budget` and `scratch` frame bytes.
    pub fn cx(&self, budget: core::time::Duration, scratch: usize) -> Result<Cx, Stopped> {
        self.world.cx(budget, scratch)
    }

    /// Whether the underlying world is simulated.
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn is_simulated(&self) -> bool {
        self.world.is_sim()
    }
}

/// Failure of a single typed request run through [`Cx::run`] or [`Cx::run_with`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum RunError<H> {
    /// Context cancellation or deadline expiry, or external stop returned by the handler.
    Stopped(blaze_machine::Stopped),
    /// Driver/handler-level failure.
    Handler(H),
}

impl<H: core::fmt::Display> core::fmt::Display for RunError<H> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            RunError::Stopped(s) => write!(f, "request stopped ({:?})", s.reason),
            RunError::Handler(h) => write!(f, "handler failed: {h}"),
        }
    }
}

impl<H: core::fmt::Debug + core::fmt::Display> core::error::Error for RunError<H> {}

/// Translates a bstd [`Stopped`] into a [`blaze_machine::Stopped`] under `grace`.
#[inline]
const fn stopped_to_machine(
    stopped: Stopped,
    grace: blaze_machine::GraceBudget,
) -> blaze_machine::Stopped {
    match stopped {
        Stopped::Cancelled { .. } => blaze_machine::Stopped::cancelled(grace),
        Stopped::Deadline { .. } | Stopped::Stalled { .. } | Stopped::OutOfMemory { .. } => {
            blaze_machine::Stopped::deadline(grace)
        }
    }
}

/// Adapter that checks [`Cx`] cancellation and deadline before each request emitted to `inner`,
/// switching to passthrough once the machine enters bounded graceful cleanup (`on_cancel`).
struct CxMachineHandler<'a, H> {
    cx: &'a Cx,
    inner: &'a mut H,
    grace: blaze_machine::GraceBudget,
    in_cleanup: bool,
    performed: u32,
}

impl<R, H> blaze_machine::Handler<R> for CxMachineHandler<'_, H>
where
    R: blaze_machine::Request,
    H: blaze_machine::Handler<R>,
{
    type Error = H::Error;

    fn discard(&mut self, #[blaze::consumes] request: R) -> Result<(), Self::Error> {
        self.inner.discard(request)
    }

    fn finish_run(&mut self) -> Result<(), Self::Error> {
        self.inner.finish_run()
    }

    fn perform<#[blaze::linear] Out>(
        &mut self,
        #[blaze::consumes] request: R,
        #[blaze::consumes] deliver: impl FnOnce(blaze_machine::Perform<R::Answer<'_>>) -> Out,
    ) -> Result<Out, Self::Error> {
        self.performed = self.performed.saturating_add(1);
        if !self.in_cleanup {
            if let Err(stopped) = self.cx.stopped(self.cx.io()) {
                self.inner.discard(request)?;
                self.in_cleanup = true;
                let machine_stopped = stopped_to_machine(stopped, self.grace);
                return Ok(deliver(blaze_machine::Perform::Stopped(machine_stopped)));
            }
        }
        let in_cleanup = &mut self.in_cleanup;
        self.inner.perform(request, |outcome| {
            if matches!(&outcome, blaze_machine::Perform::Stopped(_)) {
                *in_cleanup = true;
            }
            deliver(outcome)
        })
    }
}

impl core::fmt::Debug for CxSpawn {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("CxSpawn").finish_non_exhaustive()
    }
}

#[cfg(test)]
mod cx_bound_dst {
    use core::time::Duration;

    use blaze_sim::{Broke, Config, Tape, check, control};

    use crate::{
        Plant, Stopped,
        io::{Io, Limits, SimWorld},
        mem::format_in,
    };

    /// Deterministic `blaze_sim` model check driving [`super::CxBound`] across random
    /// interleavings of caller clock advances, secondary-world clock advances, parent scope
    /// cancellation, `check()`, `remaining(cap)`, `child_on(&secondary_io, ...)`, and blocking
    /// sleeps on the derived child `Cx`.
    fn cx_bound_schedule(tape: &Tape, plant: Plant) -> Result<(), Broke> {
        let seed = *tape.one_of(&[1u64, 7, 19, 42, 99, 137], "seed");
        let caller_budget_ms = *tape.one_of(&[20u64, 50, 100, 250], "caller budget ms");
        const MAX_STEPS: usize = 24;
        let steps = *tape.one_of(&[6usize, 10, 16, MAX_STEPS], "steps");

        let caller_io = Io::planted(SimWorld::new(seed, Limits::USUAL), plant);
        let secondary_io = Io::planted(SimWorld::new(seed.wrapping_add(1), Limits::USUAL), plant);
        let caller_clock = caller_io
            .need_clock()
            .map_err(|_| Broke::Oracle("missing caller clock".into()))?;
        let secondary_clock = secondary_io
            .need_clock()
            .map_err(|_| Broke::Oracle("missing secondary clock".into()))?;

        let caller_root = caller_io
            .cx(Duration::from_secs(60), crate::mem::TASK_FRAME)
            .map_err(|_| Broke::Oracle("caller root cx failed".into()))?;
        let secondary_root = secondary_io
            .cx(Duration::from_secs(60), crate::mem::TASK_FRAME)
            .map_err(|e| Broke::Oracle(format_in!(caller_root.frame(), "secondary root cx: {e}").as_str().into()))?;

        let caller_deadline_at = caller_io.now().saturating_add(Duration::from_millis(caller_budget_ms));
        let caller_cx = caller_root.until(blaze_core::wait::Deadline::after(
            caller_io.now(),
            Duration::from_millis(caller_budget_ms),
        ));

        let mut oracle_err: Option<Broke> = None;
        let _ = caller_cx.scope_with(|scope| {
            let bound = scope.cx().bound();
            let mut parent_cancelled = false;
            // Each step creates at most one child.
            let mut active_children = blaze_own::FixedVec::<super::Cx, MAX_STEPS>::new();

            for _ in 0..steps {
                let op = *tape.one_of(&[0u8, 1, 2, 3, 4, 5, 6], "cx_bound op");
                let expired = caller_io.now() >= caller_deadline_at;
                match op {
                    0 => {
                        // Advance caller clock.
                        let dt = Duration::from_millis(*tape.one_of(&[5u64, 15, 40], "caller dt"));
                        let _ = caller_clock.sleep(&caller_root, dt);
                    }
                    1 => {
                        // Advance secondary world clock independently (skewed clocks).
                        let dt = Duration::from_millis(*tape.one_of(&[5u64, 25, 80], "secondary dt"));
                        let _ = secondary_clock.sleep(&secondary_root, dt);
                    }
                    2 => {
                        // Cancel the parent scope at an arbitrary interleaving point.
                        scope.cancel();
                        parent_cancelled = true;
                    }
                    3 => {
                        // `CxBound::check()` must report Cancelled when cancelled, Deadline when expired.
                        let res = bound.check();
                        if parent_cancelled {
                            if !matches!(res, Err(Stopped::Cancelled { .. })) {
                                oracle_err = Some(Broke::Oracle(format_in!(
                                    caller_root.frame(),
                                    "bound.check() must return cancelled after parent cancel, got {res:?}"
                                ).as_str().into()));
                                return;
                            }
                        } else if expired {
                            if !matches!(res, Err(Stopped::Deadline { .. })) {
                                oracle_err = Some(Broke::Oracle(format_in!(
                                    caller_root.frame(),
                                    "bound.check() must return deadline after caller expiry, got {res:?}"
                                ).as_str().into()));
                                return;
                            }
                        } else if res.is_err() {
                            oracle_err = Some(Broke::Oracle(format_in!(
                                caller_root.frame(),
                                "bound.check() unexpectedly failed while live: {res:?}"
                            ).as_str().into()));
                            return;
                        }
                    }
                    4 => {
                        // `CxBound::remaining(cap)` must never exceed `min(caller_rem, cap)`.
                        let cap = Duration::from_millis(*tape.one_of(&[10u64, 30, 120, 500], "cap ms"));
                        let expected_rem = caller_deadline_at.saturating_sub(caller_io.now());
                        let res = bound.remaining(cap);
                        if parent_cancelled {
                            if !matches!(res, Err(Stopped::Cancelled { .. })) {
                                oracle_err = Some(Broke::Oracle(format_in!(
                                    caller_root.frame(),
                                    "bound.remaining() must return cancelled after parent cancel, got {res:?}"
                                ).as_str().into()));
                                return;
                            }
                        } else if expected_rem.is_zero() {
                            if !matches!(res, Err(Stopped::Deadline { .. })) {
                                oracle_err = Some(Broke::Oracle(format_in!(
                                    caller_root.frame(),
                                    "bound.remaining() must return deadline after expiry, got {res:?}"
                                ).as_str().into()));
                                return;
                            }
                        } else {
                            match res {
                                Ok(rem) if rem <= cap && rem <= expected_rem => {}
                                other => {
                                    oracle_err = Some(Broke::Oracle(format_in!(
                                        caller_root.frame(),
                                        "bound.remaining({cap:?}) widened past expected {expected_rem:?}: {other:?}"
                                    ).as_str().into()));
                                    return;
                                }
                            }
                        }
                    }
                    5 => {
                        // `CxBound::child_on(&secondary_io, max_budget, ...)` must enforce
                        // cancellation, non-widening deadline rebase, and retain the child for
                        // later post-cancellation wait verification.
                        let max_budget = Duration::from_millis(*tape.one_of(&[10u64, 40, 200], "child budget ms"));
                        let sec_now_before = secondary_io.now();
                        let caller_rem_before = caller_deadline_at.saturating_sub(caller_io.now());
                        let res = bound.child_on(&secondary_io, max_budget, crate::mem::TASK_FRAME);
                        if parent_cancelled {
                            if !matches!(res, Err(Stopped::Cancelled { .. })) {
                                oracle_err = Some(Broke::Oracle(format_in!(
                                    caller_root.frame(),
                                    "bound.child_on() must return cancelled after parent cancel, got {res:?}"
                                ).as_str().into()));
                                return;
                            }
                        } else if caller_rem_before.is_zero() {
                            if !matches!(res, Err(Stopped::Deadline { .. })) {
                                oracle_err = Some(Broke::Oracle(format_in!(
                                    caller_root.frame(),
                                    "bound.child_on() must return deadline after caller expiry, got {res:?}"
                                ).as_str().into()));
                                return;
                            }
                        } else {
                            match res {
                                Ok(child) => {
                                    let max_allowed = sec_now_before
                                        .saturating_add(caller_rem_before.min(max_budget));
                                    if child.deadline().get() > max_allowed {
                                        oracle_err = Some(Broke::Oracle(format_in!(
                                            caller_root.frame(),
                                            "child_on deadline {:?} widened past {:?}",
                                            child.deadline().get(),
                                            max_allowed
                                        ).as_str().into()));
                                        return;
                                    }
                                    active_children.push(child).expect("one child per step");
                                }
                                Err(e) => {
                                    oracle_err = Some(Broke::Oracle(format_in!(
                                        caller_root.frame(),
                                        "child_on unexpectedly failed while live: {e}"
                                    ).as_str().into()));
                                    return;
                                }
                            }
                        }
                    }
                    _ => {
                        // Exercise an already-created child Cx waiting on `secondary_io` AFTER
                        // parent cancellation or deadline progression!
                        if let Some(child) = active_children.pop() {
                            let sleep_dt = Duration::from_millis(*tape.one_of(&[5u64, 50, 300], "child sleep ms"));
                            let sec_before = secondary_io.now();
                            let child_deadline = child.deadline().get();
                            let wait_res = secondary_clock.sleep(&child, sleep_dt);
                            if parent_cancelled {
                                if !matches!(wait_res, Err(crate::clock::SleepError::Stopped(Stopped::Cancelled { .. }))) {
                                    oracle_err = Some(Broke::Oracle(format_in!(
                                        caller_root.frame(),
                                        "child wait on secondary Io must observe cancelled immediately after parent cancel, got {wait_res:?}"
                                    ).as_str().into()));
                                    return;
                                }
                                if secondary_io.now() != sec_before {
                                    oracle_err = Some(Broke::Oracle(format_in!(
                                        caller_root.frame(),
                                        "cancelled child wait advanced secondary clock from {sec_before:?} to {:?}",
                                        secondary_io.now()
                                    ).as_str().into()));
                                    return;
                                }
                            } else if sec_before.saturating_add(sleep_dt) > child_deadline {
                                if !matches!(wait_res, Err(crate::clock::SleepError::Stopped(Stopped::Deadline { .. }))) {
                                    oracle_err = Some(Broke::Oracle(format_in!(
                                        caller_root.frame(),
                                        "child wait past bounded deadline must return deadline, got {wait_res:?}"
                                    ).as_str().into()));
                                    return;
                                }
                            } else if sec_before.saturating_add(sleep_dt) < child_deadline && wait_res.is_err() {
                                oracle_err = Some(Broke::Oracle(format_in!(
                                    caller_root.frame(),
                                    "child wait before deadline unexpectedly failed: {wait_res:?}"
                                ).as_str().into()));
                                return;
                            }
                        }
                    }
                }
            }
        });
        if let Some(err) = oracle_err {
            return Err(err);
        }
        Ok(())
    }

    #[test]
    fn cx_bound_dst_propagates_parent_cancellation_and_never_widens_deadline() {
        check(Config::cases(500), |tape| cx_bound_schedule(tape, Plant::None));
    }

    #[test]
    fn cx_bound_dst_negative_controls_catch_ignored_cancel_and_deadline() {
        control(
            Config::cases(500),
            Plant::None,
            Plant::WaitIgnoresCancel,
            "cancelled",
            cx_bound_schedule,
        );
        control(
            Config::cases(500),
            Plant::None,
            Plant::WaitIgnoresDeadline,
            "deadline",
            cx_bound_schedule,
        );
    }
}

#[cfg(test)]
mod drive_machine_tests {
    use core::time::Duration;

    use blaze_machine::{
        CancelAction, CancelReason, DriveError, DriveOpts, Machine, Request, Script, Stopped, Turn,
    };

    use crate::{
        io::{Io, Limits, SimWorld},
        mem::TASK_FRAME,
        trace::RecordKind,
    };

    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    enum OpReq {
        Fetch(u32),
        Close(u32),
    }

    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    enum OpAns {
        Value(u32),
        Closed,
    }

    impl Request for OpReq {
        type Answer<'s> = OpAns;
    }

    enum DemoMachine {
        Init { handle: u32, cleanup_on_cancel: bool },
        WaitingFetch { handle: u32, cleanup_on_cancel: bool },
        Closing { out: Result<u32, CancelReason> },
    }

    impl Machine for DemoMachine {
        type Req = OpReq;
        type Out = u32;
        type Err = CancelReason;

        fn start(self, _cx: &mut ()) -> Turn<Self, Self::Req, Self::Out, Self::Err> {
            match self {
                DemoMachine::Init { handle, cleanup_on_cancel } => Turn::Ask {
                    request: OpReq::Fetch(handle),
                    next: DemoMachine::WaitingFetch { handle, cleanup_on_cancel },
                },
                DemoMachine::WaitingFetch { .. } | DemoMachine::Closing { .. } => unreachable!("start called on non-Init state"),
            }
        }

        fn resume(self, answer: OpAns, _cx: &mut ()) -> Turn<Self, Self::Req, Self::Out, Self::Err> {
            match (self, answer) {
                (DemoMachine::WaitingFetch { handle, .. }, OpAns::Value(v)) => Turn::Ask {
                    request: OpReq::Close(handle),
                    next: DemoMachine::Closing { out: Ok(v) },
                },
                (DemoMachine::Closing { out: Ok(v) }, OpAns::Closed) => Turn::Done(v),
                (DemoMachine::Closing { out: Err(reason) }, OpAns::Closed) => Turn::Fail(reason),
                (DemoMachine::Init { .. }, _)
                | (DemoMachine::WaitingFetch { .. }, OpAns::Closed)
                | (DemoMachine::Closing { .. }, OpAns::Value(_)) => unreachable!("mismatched answer"),
            }
        }

        fn on_cancel(
            self,
            stopped: Stopped,
            _cx: &mut (),
        ) -> CancelAction<Turn<Self, Self::Req, Self::Out, Self::Err>> {
            match self {
                DemoMachine::WaitingFetch { handle, cleanup_on_cancel: true } => {
                    CancelAction::Cleanup(Turn::Ask {
                        request: OpReq::Close(handle),
                        next: DemoMachine::Closing { out: Err(stopped.reason) },
                    })
                }
                DemoMachine::Init { .. } | DemoMachine::Closing { .. }
                | DemoMachine::WaitingFetch { cleanup_on_cancel: false, .. } => CancelAction::Abandon,
            }
        }
    }

    #[test]
    fn drive_machine_opens_span_and_completes() {
        let io = Io::simulated(SimWorld::new(7, Limits::USUAL));
        let cx = io.cx(Duration::from_secs(10), TASK_FRAME).expect("root cx");

        let mut script = Script::new();
        script.expect_answer(OpReq::Fetch(9), OpAns::Value(42));
        script.expect_answer(OpReq::Close(9), OpAns::Closed);

        let res = cx.drive_machine(
            "demo.machine",
            &mut script,
            &mut (),
            DemoMachine::Init { handle: 9, cleanup_on_cancel: true },
            DriveOpts { max_steps: 8 },
        );
        assert_eq!(res, Ok(42));
        assert_eq!(script.finish(), Ok(()));

        let saw_span = io.trace(|t| {
            t.records().iter().any(|rec| {
                rec.span == "demo.machine"
                    && matches!(rec.kind, RecordKind::Opened { parent: "main" })
            })
        });
        assert!(saw_span, "Cx::drive_machine must open its named span in the world trace");
    }

    #[test]
    fn drive_machine_translates_cancel_and_runs_bounded_cleanup() {
        let io = Io::simulated(SimWorld::new(11, Limits::USUAL));
        let cx = io.cx(Duration::from_secs(10), TASK_FRAME).expect("root cx");

        let _ = cx.scope_with(|scope| {
            scope.cancel();
            // `OpReq::Fetch` is intercepted before reaching `script`; only `Close` cleanup runs.
            let mut script = Script::new();
            script.expect_answer(OpReq::Close(3), OpAns::Closed);

            let res = scope.cx().drive_machine(
                "demo.cancelled",
                &mut script,
                &mut (),
                DemoMachine::Init { handle: 3, cleanup_on_cancel: true },
                DriveOpts { max_steps: 8 },
            );
            assert_eq!(res, Err(DriveError::Machine(CancelReason::Cancelled)));
            assert_eq!(script.finish(), Ok(()));
        });
    }

    #[test]
    fn drive_machine_translates_expired_deadline_to_machine_stopped() {
        let io = Io::simulated(SimWorld::new(13, Limits::USUAL));
        let root = io.cx(Duration::from_secs(60), TASK_FRAME).expect("root cx");
        let clock = io.need_clock().expect("clock");
        let short = root.until(blaze_core::wait::Deadline::after(
            io.now(),
            Duration::from_millis(10),
        ));
        clock.sleep(&root, Duration::from_millis(25)).expect("advance virtual clock");

        let mut script: Script<OpReq, OpAns> = Script::new();
        let res = short.drive_machine(
            "demo.deadline",
            &mut script,
            &mut (),
            DemoMachine::Init { handle: 5, cleanup_on_cancel: false },
            DriveOpts { max_steps: 8 },
        );
        assert!(
            matches!(
                res,
                Err(DriveError::Stopped(Stopped { reason: CancelReason::Deadline, .. }))
            ),
            "expected Deadline stop, got {res:?}"
        );
        assert_eq!(script.finish(), Ok(()));
    }

    #[test]
    fn run_completes_opens_span_and_refuses_cancelled_or_expired_cx() {
        let io = Io::simulated(SimWorld::new(17, Limits::USUAL));
        let root = io.cx(Duration::from_secs(60), TASK_FRAME).expect("root cx");

        // 1. Happy path: completes, returns owned answer, and records span in trace.
        let mut ok_script = Script::new();
        ok_script.expect_answer(OpReq::Fetch(7), OpAns::Value(99));
        let got = root.run("req.fetch", &mut ok_script, OpReq::Fetch(7));
        assert_eq!(got, Ok(OpAns::Value(99)));
        assert_eq!(ok_script.finish(), Ok(()));

        let saw_span = io.trace(|t| {
            t.records().iter().any(|rec| {
                rec.span == "req.fetch" && matches!(rec.kind, RecordKind::Opened { parent: "main" })
            })
        });
        assert!(saw_span, "Cx::run must open its named span in the world trace");

        // 2. Cancelled scope: refuses before dispatching to handler.
        root.scope_with(|scope| {
            scope.cancel();
            let mut cancel_script: Script<OpReq, OpAns> = Script::new();
            let res = scope.cx().run("req.cancelled", &mut cancel_script, OpReq::Fetch(1));
            assert!(
                matches!(
                    res,
                    Err(super::RunError::Stopped(Stopped { reason: CancelReason::Cancelled, .. }))
                ),
                "expected Cancelled stop, got {res:?}"
            );
            assert_eq!(cancel_script.steps_run(), 0);
            assert_eq!(cancel_script.finish(), Ok(()));
        })
        .expect("scope ok");

        // 3. Expired deadline: refuses before dispatching to handler.
        let clock = io.need_clock().expect("clock");
        let short = root.until(blaze_core::wait::Deadline::after(
            io.now(),
            Duration::from_millis(10),
        ));
        clock.sleep(&root, Duration::from_millis(25)).expect("advance virtual clock");

        let mut expired_script: Script<OpReq, OpAns> = Script::new();
        let res = short.run("req.expired", &mut expired_script, OpReq::Fetch(2));
        assert!(
            matches!(
                res,
                Err(super::RunError::Stopped(Stopped { reason: CancelReason::Deadline, .. }))
            ),
            "expected Deadline stop, got {res:?}"
        );
        assert_eq!(expired_script.steps_run(), 0);
        assert_eq!(expired_script.finish(), Ok(()));
    }

    #[test]
    fn run_with_delivers_borrowed_answer_and_propagates_handler_stop() {
        struct BorrowRead;
        impl Request for BorrowRead {
            type Answer<'s> = &'s [u8];
        }

        struct ScratchHandler<'b> {
            data: &'b [u8],
            stop: Option<Stopped>,
        }

        impl blaze_machine::Handler<BorrowRead> for ScratchHandler<'_> {
            type Error = u32;

            fn perform<#[blaze::linear] Out>(
                &mut self,
                #[blaze::consumes] _request: BorrowRead,
                #[blaze::consumes] deliver: impl FnOnce(blaze_machine::Perform<&'_ [u8]>) -> Out,
            ) -> Result<Out, Self::Error> {
                match self.stop {
                    Some(stopped) => Ok(deliver(blaze_machine::Perform::Stopped(stopped))),
                    None => Ok(deliver(blaze_machine::Perform::Answered(self.data))),
                }
            }
        }

        let io = Io::simulated(SimWorld::new(19, Limits::USUAL));
        let cx = io.cx(Duration::from_secs(10), TASK_FRAME).expect("root cx");

        let mut ok_handler = ScratchHandler { data: b"blaze", stop: None };
        let summary = cx.run_with("req.borrow", &mut ok_handler, BorrowRead, |bytes| {
            (bytes.len(), bytes[0], bytes[4])
        });
        assert_eq!(summary, Ok((5, b'b', b'e')));

        let saw_span = io.trace(|t| {
            t.records().iter().any(|rec| {
                rec.span == "req.borrow"
                    && matches!(rec.kind, RecordKind::Opened { parent: "main" })
            })
        });
        assert!(saw_span, "Cx::run_with must open its named span in the world trace");

        let mut stopped_handler = ScratchHandler {
            data: b"blaze",
            stop: Some(Stopped::cancelled(blaze_machine::GraceBudget::NONE)),
        };
        let stopped_res = cx.run_with("req.borrow_stopped", &mut stopped_handler, BorrowRead, |b| {
            b.len()
        });
        assert!(
            matches!(
                stopped_res,
                Err(super::RunError::Stopped(Stopped { reason: CancelReason::Cancelled, .. }))
            ),
            "expected handler Stopped propagation, got {stopped_res:?}"
        );
    }
}

#[cfg(test)]
mod structured_cx_tests {
    use core::time::Duration;

    use blaze_core::wait::Deadline;
    use blaze_sim::{Broke, Config, Tape, check, control};

    use super::{CancelSource, CancelToken, TimeoutError, with_timeout, with_timeout_or_none};
    use crate::{
        Plant, Stopped,
        clock::SleepError,
        io::{Io, Limits, SimWorld},
        mem::{TASK_FRAME, format_in},
    };

    #[test]
    fn cancel_token_tree_propagates_downward_only() {
        let root_src = CancelSource::new();
        let root_tok = root_src.token();
        let child_a_src = root_tok.child();
        let child_a_tok = child_a_src.token();
        let child_b_src = root_tok.child();
        let child_b_tok = child_b_src.token();
        let grandchild_b1_src = child_b_tok.child();
        let grandchild_b1_tok = grandchild_b1_src.token();
        let grandchild_b2_src = child_b_src.child();
        let grandchild_b2_tok = grandchild_b2_src.token();

        assert!(!root_tok.is_cancelled());
        assert!(!child_a_tok.is_cancelled());
        assert!(!child_b_tok.is_cancelled());
        assert!(!grandchild_b1_tok.is_cancelled());
        assert!(!grandchild_b2_tok.is_cancelled());

        // Cancelling child A must NOT cancel parent or sibling B / grandchildren.
        child_a_src.cancel();
        assert!(child_a_src.is_cancelled());
        assert!(child_a_tok.is_cancelled());
        assert!(matches!(child_a_tok.check("child_a"), Err(Stopped::Cancelled { span: "child_a" })));
        assert!(!root_src.is_cancelled());
        assert!(!root_tok.is_cancelled());
        assert!(!child_b_tok.is_cancelled());
        assert!(!grandchild_b1_tok.is_cancelled());
        assert!(!grandchild_b2_tok.is_cancelled());

        // Cancelling parent MUST cancel all descendants (child B, grandchildren B1 & B2).
        root_src.cancel();
        assert!(root_tok.is_cancelled());
        assert!(child_b_src.is_cancelled());
        assert!(child_b_tok.is_cancelled());
        assert!(grandchild_b1_src.is_cancelled());
        assert!(grandchild_b1_tok.is_cancelled());
        assert!(grandchild_b2_src.is_cancelled());
        assert!(grandchild_b2_tok.is_cancelled());

        // `CancelToken::never()` never cancels, while its child cancels independently.
        let never = CancelToken::never();
        let never_child = never.child();
        assert!(!never.is_cancelled());
        assert!(!never_child.is_cancelled());
        never_child.cancel();
        assert!(never_child.is_cancelled());
        assert!(!never.is_cancelled());
    }

    #[test]
    fn cx_with_cancel_token_composes_parent_scope_and_external_tokens() {
        let io = Io::simulated(SimWorld::new(23, Limits::USUAL));
        let root = io.cx(Duration::from_secs(10), TASK_FRAME).expect("root cx");
        assert!(!root.cancel_token().is_cancelled());

        // 1. External token attached to a root Cx cancels derived Cx and its child scopes,
        //    while cancelling a child scope does NOT cancel the external token.
        let ext_a = CancelSource::new();
        let ext_b = CancelSource::new();
        let cx_a = root.with_cancel_token(&ext_a.token());
        let cx_ab = cx_a.with_cancel_token(&ext_b.token());

        cx_ab
            .scope_with(|inner| {
                assert!(!inner.cx().cancelled());
                inner.cancel();
                assert!(inner.cx().cancelled());
            })
            .expect("inner scope settled");
        assert!(!ext_a.is_cancelled(), "inner scope cancel must not mutate external token A");
        assert!(!ext_b.is_cancelled(), "inner scope cancel must not mutate external token B");
        assert!(!cx_ab.cancelled());

        ext_b.cancel();
        assert!(cx_ab.cancelled(), "external token B must cancel derived Cx");
        assert!(!cx_a.cancelled(), "sibling Cx without token B stays live");
        assert!(!root.cancelled(), "root Cx stays live");

        // 2. Inside a cancellable parent Scope, cancelling EITHER parent scope OR external token
        //    cancels the composed Cx.
        let ext_c = CancelSource::new();
        root.scope_with(|outer| {
            let composed = outer.cx().with_cancel_token(&ext_c.token());
            let observed = composed.cancel_token();
            assert!(!composed.cancelled());
            assert!(!observed.is_cancelled());
            outer.cancel();
            assert!(composed.cancelled(), "outer scope cancel must propagate through with_cancel_token");
            assert!(observed.is_cancelled(), "derived CancelToken must observe outer cancel");
            assert!(!ext_c.is_cancelled(), "outer scope cancel must not mutate external token C");
        })
        .expect("outer scope settled");
    }

    /// Deterministic `blaze_sim` model check for `with_timeout` and `with_timeout_or_none`:
    /// verifies monotonic deadline narrowing (`min(parent, now + dur)`), exact `TimeoutError`
    /// mapping, and `with_timeout_or_none` behavior across randomized parent/child budgets.
    fn timeout_monotonic_schedule(tape: &Tape, plant: Plant) -> Result<(), Broke> {
        let seed = *tape.one_of(&[3u64, 17, 41, 89, 131], "seed");
        let parent_ms = *tape.one_of(&[15u64, 40, 100, 250], "parent_ms");
        let req_ms = *tape.one_of(&[5u64, 20, 60, 150, 500], "req_ms");
        let work_ms = *tape.one_of(&[0u64, 10, 30, 90, 300], "work_ms");
        let advance_before_ms = *tape.one_of(&[0u64, 5, 25, 120], "advance_before_ms");

        let io = Io::planted(SimWorld::new(seed, Limits::USUAL), plant);
        let root = io
            .cx(Duration::from_secs(60), TASK_FRAME)
            .map_err(|e| Broke::Oracle(alloc::format!("root cx failed: {}", e)))?;
        let clock = io
            .need_clock()
            .map_err(|e| Broke::Oracle(format_in!(root.frame(), "missing clock: {}", e).as_str().into()))?;

        let parent_deadline = Deadline::after(io.now(), Duration::from_millis(parent_ms));
        let parent_cx = root.until(parent_deadline);

        if advance_before_ms > 0 {
            let _ = clock.sleep(&root, Duration::from_millis(advance_before_ms));
        }

        let now_before = io.now();
        let req_dur = Duration::from_millis(req_ms);
        let expected_deadline = parent_deadline.min(Deadline::after(now_before, req_dur));
        let expected_parent_tighter = parent_deadline < Deadline::after(now_before, req_dur);

        let mut observed_child_deadline: Option<Deadline> = None;
        let res = with_timeout(&parent_cx, req_dur, |child| {
            observed_child_deadline = Some(child.deadline());
            if work_ms == 0 {
                Ok(77u32)
            } else {
                match clock.sleep(child, Duration::from_millis(work_ms)) {
                    Ok(()) => Ok(77u32),
                    Err(SleepError::Stopped(stopped)) => Err(stopped),
                    Err(SleepError::Driver { .. }) => Err(Stopped::Stalled { span: child.name(), polls: 0 }),
                }
            }
        });

        if let Some(got_deadline) = observed_child_deadline.filter(|d| *d > parent_deadline) {
            return Err(Broke::Oracle(
                format_in!(
                    root.frame(),
                    "with_timeout widened child deadline {got_deadline:?} past parent {parent_deadline:?}"
                )
                .as_str()
                .into(),
            ));
        }

        if let Some(got_deadline) = observed_child_deadline.filter(|d| *d != expected_deadline) {
            return Err(Broke::Oracle(
                format_in!(
                    root.frame(),
                    "with_timeout deadline {got_deadline:?} != expected min(parent, now+dur) {expected_deadline:?}"
                )
                .as_str()
                .into(),
            ));
        }

        if expected_deadline.passed(now_before) {
            match res {
                Err(TimeoutError::Elapsed { parent_tighter, .. })
                    if parent_tighter == expected_parent_tighter => {}
                other => {
                    return Err(Broke::Oracle(
                        format_in!(
                            root.frame(),
                            "already-expired deadline must fail with TimeoutError::Elapsed, got {other:?}"
                        )
                        .as_str()
                        .into(),
                    ));
                }
            }
        } else if now_before.saturating_add(Duration::from_millis(work_ms)) > expected_deadline.get()
        {
            match res {
                Err(TimeoutError::Elapsed { at, parent_tighter, .. })
                    if at == expected_deadline.get() && parent_tighter == expected_parent_tighter => {}
                other => {
                    return Err(Broke::Oracle(
                        format_in!(
                            root.frame(),
                            "work exceeding {expected_deadline:?} must fail with TimeoutError::Elapsed, got {other:?}"
                        )
                        .as_str()
                        .into(),
                    ));
                }
            }
        } else if now_before.saturating_add(Duration::from_millis(work_ms)) < expected_deadline.get()
            && res != Ok(77u32)
        {
            return Err(Broke::Oracle(
                format_in!(
                    root.frame(),
                    "work finishing before {expected_deadline:?} must succeed, got {res:?}"
                )
                .as_str()
                .into(),
            ));
        }

        // Verify `with_timeout_or_none` returns `None` when past deadline and `Some` when within.
        let fresh_io = Io::planted(SimWorld::new(seed.wrapping_add(5), Limits::USUAL), plant);
        let fresh_clock = fresh_io
            .need_clock()
            .map_err(|e| Broke::Oracle(format_in!(root.frame(), "missing fresh clock: {}", e).as_str().into()))?;
        let fresh_root = fresh_io
            .cx(Duration::from_secs(60), TASK_FRAME)
            .map_err(|e| Broke::Oracle(format_in!(root.frame(), "fresh root cx failed: {}", e).as_str().into()))?;
        let tight_parent = fresh_root.until(Deadline::after(fresh_io.now(), Duration::from_millis(20)));

        let timed_out = with_timeout_or_none(&tight_parent, Duration::from_millis(500), |child| {
            if child.deadline() > tight_parent.deadline() {
                return Ok(999u32);
            }
            match fresh_clock.sleep(child, Duration::from_millis(50)) {
                Ok(()) => Ok(1u32),
                Err(SleepError::Stopped(stopped)) => Err(stopped),
                Err(SleepError::Driver { .. }) => Err(Stopped::Stalled { span: child.name(), polls: 0 }),
            }
        });
        if timed_out.is_some() {
            return Err(Broke::Oracle(
                "with_timeout_or_none widened past tighter parent deadline instead of returning None".into(),
            ));
        }

        let quick_io = Io::planted(SimWorld::new(seed.wrapping_add(9), Limits::USUAL), plant);
        let quick_clock = quick_io
            .need_clock()
            .map_err(|e| Broke::Oracle(format_in!(root.frame(), "missing quick clock: {}", e).as_str().into()))?;
        let quick_root = quick_io
            .cx(Duration::from_secs(60), TASK_FRAME)
            .map_err(|e| Broke::Oracle(format_in!(root.frame(), "quick root cx failed: {}", e).as_str().into()))?;
        let quick_ok = with_timeout_or_none(&quick_root, Duration::from_millis(100), |child| {
            match quick_clock.sleep(child, Duration::from_millis(10)) {
                Ok(()) => Ok(42u32),
                Err(SleepError::Stopped(stopped)) => Err(stopped),
                Err(SleepError::Driver { .. }) => Err(Stopped::Stalled { span: child.name(), polls: 0 }),
            }
        });
        if quick_ok != Some(42u32) {
            return Err(Broke::Oracle(
                format_in!(
                    root.frame(),
                    "with_timeout_or_none quick op expected Some(42), got {quick_ok:?}"
                )
                .as_str()
                .into(),
            ));
        }

        Ok(())
    }

    #[test]
    fn with_timeout_dst_is_monotonic_and_maps_errors_losslessly() {
        check(Config::cases(300), |tape| timeout_monotonic_schedule(tape, Plant::None));

        // Verify cancellation inside `with_timeout` is preserved losslessly as `TimeoutError::Stopped`.
        let io = Io::simulated(SimWorld::new(31, Limits::USUAL));
        let root = io.cx(Duration::from_secs(10), TASK_FRAME).expect("root cx");
        let cancel_src = CancelSource::new();
        cancel_src.cancel();
        let cancelled_cx = root.with_cancel_token(&cancel_src.token());
        let err = with_timeout(&cancelled_cx, Duration::from_secs(5), |_cx| Ok::<u32, Stopped>(1));
        assert!(
            matches!(err, Err(TimeoutError::Stopped(Stopped::Cancelled { .. }))),
            "cancellation must be preserved losslessly in TimeoutError::Stopped, got {err:?}"
        );
    }

    #[test]
    fn with_timeout_dst_negative_control_catches_widening_deadline() {
        control(
            Config::cases(300),
            Plant::None,
            Plant::UntilWidens,
            "widened",
            timeout_monotonic_schedule,
        );
    }
}
