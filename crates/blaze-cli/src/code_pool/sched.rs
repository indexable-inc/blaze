//! Clean scheduling and pool-driver adapters over `code_pool::worker` (Rules 14, 18, 25, 30):
//!
//! 1. [`BatchWalkDriver`]: drives [`AffinityScheduler`] for batch closure walks (`build/walk` and
//!    `native_module_compile`) with lock-free [`ActiveWorkerSlots`] and [`ProgressReporter`].
//! 2. [`TieredJitDriver`] / [`TieredJitPool`]: drives [`blaze_run::jit_sched::JitScheduler`]
//!    with affinity-routed Tier-0 workers and persistent per-epoch Tier-1 opt workers for
//!    `own_process`.
//! 3. [`MultiSuiteDriver`] / [`MultiSuitePool`]: drives [`PoolRelay`] over [`SuiteId`] for both
//!    `test_drive` (test suites) and `test_bins` (`CARGO_BIN_EXE_*` helper binaries) sharing one
//!    worker pool.

use core::cell::{Cell, RefCell};
use core::fmt;
use core::num::NonZeroUsize;
use core::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use core::time::Duration;

use blaze_engine::code_pool::relay::{self as code_relay, Relay as PoolRelay, RelayError, Reply};
use blaze_engine::code_pool::{Affinity, Child, CodeKey as EngineCodeKey, Time, Worker};
use blaze_engine::SMap;
use crate::guarded::Scratch;
use blaze_ladder::code_records::CodeKey;
use blaze_ladder::front2::program::lazy::SharedLazyFrontHandle;
use blaze_ladder::run::closure::AffinityScheduler;
use blaze_ladder::run::make_one::export_lto::ExportLtoMachine;
use blaze_mem::Arena;
use blaze_own::{Alloc, Arc, CachePadded, Heap, SharedAlloc, String, Vec};
use blaze_run::jit_sched::{JitConfig, JitWorkerId, TierUpWorkerId};
use bstd::clock::Clock;
use bstd::cx::Cx;
use bstd::fs::{Dir, ReadWrite};
use bstd::procs::{By, CancelToken, ChannelError, WakePipe};
use bstd::sync::chan::{RecvError, SendError};
use bstd::task::{Scope, Task, TaskError};

use super::{PoolQueue, pool_queue};
use crate::engine_body_record::SyncTypedFrom;
use crate::engine_status::Label;
use crate::job_texts::Procs;
use crate::code_pool::progress::{ActiveWorkerSlots, ProgressReporter, WalkProgress};
use crate::run_parent::CodeRefusal;
use crate::test_loop::SuiteId;

use super::procs::{PROCS_HAND_WAIT, PoolClock, ProcsRelayError, ProcsSide, WorkerProcsRelay};
use super::worker::{
    CachedLirWork, CompileOutcome, CompileRequest, SuiteDone, SuiteMade, SuiteRequest, SuiteSource,
    TierUpOutcome, TierUpWork, WorkerDone, WorkerSource, run_cached_lir_worker_loop,
    run_suite_worker_loop, run_tier_up_worker_loop, run_walk_worker_loop, shared_fmt,
};

/// Maximum concurrent workers in any `code_pool` mode (bounded per Rule 18).
pub(crate) const MAX_WORKERS: usize = 256;
/// Per-worker bstd task scratch reservation (1 MiB).
pub(crate) const WORKER_SCRATCH: usize = 1 << 20;
/// Default in-flight inbox depth per batch-walk worker.
pub(crate) const PER_WORKER_IN_FLIGHT: usize = 4;
/// Default work-stealing low-water mark for [`AffinityScheduler`].
pub(crate) const STEAL_LOW_WATER: usize = 2;
/// Safety backlog cap per active batch-walk worker (Rule 18).
pub(crate) const MAX_QUEUED_PER_WORKER: usize = 8192;
/// Bounded hand-off wait for batch-walk channels (Rule 18).
pub(crate) const WALK_HAND_WAIT: Duration = Duration::from_secs(120);
/// Bounded coordinator recv slice for responsive live progress and proc-macro polling.
pub(crate) const WALK_RECV_SLICE: Duration = Duration::from_millis(2);
/// Bounded join wait at batch-walk completion (Rule 18).
pub(crate) const WALK_END_WAIT: Duration = Duration::from_secs(300);
/// Bounded hand-off wait for interactive JIT and multi-suite channels (Rule 18).
pub(crate) const INTERACTIVE_HAND_WAIT: Duration = Duration::from_secs(5);
/// Default demand budget for [`MultiSuiteConfig`] (Rule 18).
pub(crate) const SUITE_MOST_ASKS: usize = 1 << 20;
/// Default kept-bytes budget for [`MultiSuiteConfig`] (Rule 18).
pub(crate) const SUITE_MOST_KEPT: usize = 1 << 30;
/// Default per-ask timeout for [`MultiSuiteConfig`] (Rule 18).
pub(crate) const SUITE_CODE_WAIT: Duration = Duration::from_secs(180);

/// stderr can be closed during shutdown. Preserve the primary failure even
/// then, and leave a trace for both the failed task and the refused report.
fn report_join(cx: &Cx, what: &'static str, err: &TaskError) {
    use std::io::Write;
    cx.event(what);
    cx.event(err.task);
    if writeln!(std::io::stderr().lock(), "blaze: {what}: {err}").is_err() {
        cx.event("code_pool: could not write join failure to stderr");
    }
}

/// Consume every task even on failure. Return the first error and report
/// additional failures that cannot be returned through this single result.
fn join_workers(tasks: &mut Scratch<'_, Task<'_, ()>>, ending: &Cx) -> Result<(), TaskError> {
    let mut joined = Ok(());
    while let Some(task) = tasks.last() {
        // Child panics are TaskErrors. Isolate failures in the join itself
        // too, so one failed wait cannot skip later tasks or unwind Drop.
        let name = task.name();
        // Borrow the queue across isolate. Only its callback owns a linear task.
        let outcome = match bstd::task::isolate(ending, |cx| {
            let Some(task) = tasks.pop() else {
                cx.event("code_pool: worker already removed before join");
                return Ok(());
            };
            task.join(cx)
        }) {
            Ok(result) => result,
            Err(panic) => Err(TaskError { scope: ending.name(), task: name, why: panic.into_why() }),
        };
        if let Err(err) = outcome {
            if joined.is_ok() {
                ending.event("code_pool: worker join failed");
                ending.event(err.task);
                joined = Err(err);
            } else {
                report_join(ending, "code_pool: additional worker join failed", &err);
            }
        }
    }
    joined
}

/// An early return can bypass explicit shutdown. Once the channels are
/// closed, consume each remaining linear task, even during unwinding.
fn join_on_drop(tasks: &mut Scratch<'_, Task<'_, ()>>, cx: &Cx, clock: PoolClock<'_>) {
    if tasks.is_empty() {
        return;
    }
    let ending = cx.until(clock.deadline_after(WALK_END_WAIT));
    if let Err(err) = join_workers(tasks, &ending) {
        report_join(cx, "code_pool: worker join failed during drop", &err);
    }
}

// ---------------------------------------------------------------------------
// Adapter 1: `BatchWalkDriver` (`AffinityScheduler` — `build/walk`, `native_module_compile`)
// ---------------------------------------------------------------------------

/// Result of preparing one row on the batch-walk coordinator.
pub(crate) enum BatchWalkBegin<G> {
    /// Row resolved synchronously on the coordinator (cached hit, inline make, or stub).
    Done,
    /// Row requires worker verification and/or compilation.
    Dispatch(CompileRequest<G>),
}

/// Coordinator-side callbacks for [`BatchWalkDriver::run`].
pub(crate) trait BatchWalkHost<G, B> {
    type Error;

    fn total_rows(&self) -> usize;
    fn done_rows(&self) -> usize;
    fn run_serial_row(&mut self, row: usize) -> Result<(), Self::Error>;
    fn begin_row(&mut self, row: usize) -> Result<BatchWalkBegin<G>, Self::Error>;
    fn finish_row(&mut self, done: CompileOutcome<B>) -> Result<(), Self::Error>;
    fn format_row_label(&self, row: usize, out: &mut Label);
    fn infra_error(&self, msg: fmt::Arguments<'_>) -> Self::Error;
    fn cancelled(&self, by: By) -> Self::Error {
        self.infra_error(format_args!("code_pool walk interrupted by {}", by.name()))
    }
    fn poll_coordinator(&mut self, _cx: &Cx) {}
}

/// Tuning parameters for [`BatchWalkDriver::run`].
#[derive(Clone, Copy, Debug)]
pub(crate) struct BatchWalkConfig {
    pub worker_budget: usize,
    pub collect_sizes: bool,
    pub enrich_refusals: bool,
    pub per_worker_in_flight: usize,
    pub steal_low_water: usize,
    pub max_queued_per_worker: usize,
    pub hand_wait: Duration,
    pub recv_slice: Duration,
    pub end_wait: Duration,
}

impl BatchWalkConfig {
    pub(crate) const fn for_workers(worker_budget: usize, collect_sizes: bool) -> Self {
        Self {
            worker_budget,
            collect_sizes,
            enrich_refusals: false,
            per_worker_in_flight: PER_WORKER_IN_FLIGHT,
            steal_low_water: STEAL_LOW_WATER,
            max_queued_per_worker: MAX_QUEUED_PER_WORKER,
            hand_wait: WALK_HAND_WAIT,
            recv_slice: WALK_RECV_SLICE,
            end_wait: WALK_END_WAIT,
        }
    }
}

/// Parallel work-stealing batch closure walk driver over [`AffinityScheduler`],
/// [`WorkerProcsRelay`], and [`ActiveWorkerSlots`].
pub(crate) struct BatchWalkDriver;

impl BatchWalkDriver {
    #[expect(
        clippy::too_many_arguments,
        reason = "batch walk driver over cx, clock, source, shared front, procs, config, progress, host, and allocators"
    )]
    pub(crate) fn run<S, H>(
        cx: &Cx,
        clock: &Clock,
        source: &S,
        shared_front: &SharedLazyFrontHandle,
        procs: Procs<'_>,
        config: BatchWalkConfig,
        next_row: &mut usize,
        progress: WalkProgress<'_>,
        host: &mut H,
        alloc: Alloc<'_>,
        heap: &'static Heap,
    ) -> Result<(), H::Error>
    where
        S: WorkerSource,
        H: BatchWalkHost<S::Grant, S::PendingBatch>,
    {
        let shared = heap.shared();
        let pool_clock = PoolClock::Bstd(clock);
        let max_workers = config.worker_budget.min(MAX_WORKERS);
        let mut reporter = ProgressReporter::new(progress, clock);
        let started_ns = pool_clock.now_ns();

        if max_workers == 0 {
            let slots = ActiveWorkerSlots::new_in(1, reporter.is_active(), shared);
            while *next_row < host.total_rows() {
                if let Some(by) = CancelToken::active().reason() {
                    return Err(host.cancelled(by));
                }
                let row = *next_row;
                *next_row += 1;
                let now_ms = if slots.is_enabled() { reporter.now_ms(clock) } else { 0 };
                slots.begin(0, row, now_ms);
                reporter.maybe_report(
                    clock,
                    &slots,
                    host.done_rows(),
                    host.total_rows(),
                    1,
                    |r, out| host.format_row_label(r, out),
                );
                let step = host.run_serial_row(row);
                slots.end(0);
                step?;
            }
            return Ok(());
        }

        let per_worker = config.per_worker_in_flight.max(1);
        let inbox_cap = NonZeroUsize::new(per_worker.saturating_mul(2)).unwrap_or(NonZeroUsize::MIN);
        let done_cap = NonZeroUsize::new(max_workers.saturating_mul(per_worker).max(16))
            .unwrap_or(NonZeroUsize::MIN);
        let inboxes = with alloc = shared.local() {
            let mut inboxes: Scratch<'_, PoolQueue<CompileRequest<S::Grant>>> = Scratch::with_capacity(max_workers);
            for _ in 0..max_workers {
                inboxes.push(pool_queue("blaze code_pool: walk worker inbox", inbox_cap, shared));
            }
            inboxes
        };
        let done_ch =
            pool_queue::<WorkerDone<S::PendingBatch>>("blaze code_pool: walk done", done_cap, shared);
        let procs_relay = WorkerProcsRelay::new(max_workers, shared);
        let procs_side = ProcsSide::of(procs);
        let active_slots = ActiveWorkerSlots::new_in(max_workers, reporter.is_active(), shared);

        let scope = cx.scope();
        let mut tasks = with alloc = heap.alloc() { Scratch::with_capacity(max_workers) };
        for worker_id in 0..max_workers {
            let Some(jobs_ref) = inboxes.get(worker_id) else {
                break;
            };
            let done_ref = &done_ch;
            let relay_ref = &procs_relay;
            let slots_ref = &active_slots;
            let hand_wait = config.hand_wait;
            let collect_sizes = config.collect_sizes;
            let enrich_refusals = config.enrich_refusals;
            match scope.must_overlap("blaze code_pool: walk worker", WORKER_SCRATCH, move |wcx| {
                run_walk_worker_loop(
                    worker_id,
                    worker_id,
                    wcx,
                    pool_clock,
                    started_ns,
                    hand_wait,
                    source,
                    shared_front,
                    procs_side,
                    relay_ref,
                    jobs_ref,
                    done_ref,
                    None,
                    None,
                    Some(slots_ref),
                    collect_sizes,
                    enrich_refusals,
                    heap,
                )
            }) {
                Ok(task) => with alloc = heap.alloc() { tasks.push(task) },
                Err(_) => break,
            }
        }

        let active_workers = tasks.len();
        let run_res: Result<(), H::Error> = (|| {
            if active_workers == 0 {
                let inline_slots = ActiveWorkerSlots::new_in(1, reporter.is_active(), shared);
                while *next_row < host.total_rows() {
                    if let Some(by) = CancelToken::active().reason() {
                        return Err(host.cancelled(by));
                    }
                    let row = *next_row;
                    *next_row += 1;
                    let now_ms =
                        if inline_slots.is_enabled() { reporter.now_ms(clock) } else { 0 };
                    inline_slots.begin(0, row, now_ms);
                    reporter.maybe_report(
                        clock,
                        &inline_slots,
                        host.done_rows(),
                        host.total_rows(),
                        1,
                        |r, out| host.format_row_label(r, out),
                    );
                    let step = host.run_serial_row(row);
                    inline_slots.end(0);
                    step?;
                }
                return Ok(());
            }

            let max_queued = active_workers.saturating_mul(config.max_queued_per_worker).max(1);
            let mut scheduler: AffinityScheduler<'_, CompileRequest<S::Grant>> =
                AffinityScheduler::new_in(active_workers, per_worker, config.steal_low_water, alloc);
            let max_in_flight = scheduler.max_in_flight();
            let drain_burst = active_workers.max(8);

            let send_job = |worker: usize,
                            job: CompileRequest<S::Grant>,
                            inboxes: &[PoolQueue<CompileRequest<S::Grant>>],
                            host: &H|
             -> Result<(), H::Error> {
                let row = job.row;
                let by = scope.cx().until(pool_clock.deadline_after(config.hand_wait));
                let sending = by.span("blaze code_pool: dispatch walk job");
                let closed = match inboxes.get(worker) {
                    Some(ch) => ch.send(&sending, job).is_err(),
                    None => true,
                };
                if closed {
                    return Err(host.infra_error(format_args!(
                        "code_pool walk worker {worker} inbox closed while dispatching row {row}"
                    )));
                }
                Ok(())
            };

            while *next_row < host.total_rows()
                || scheduler.in_flight() > 0
                || scheduler.queued() > 0
            {
                if let Some(by) = CancelToken::active().reason() {
                    return Err(host.cancelled(by));
                }
                if let Err(err) =
                    procs_relay.poll_coordinator(cx, pool_clock, config.hand_wait, procs)
                {
                    return Err(host.infra_error(format_args!("{err}")));
                }
                host.poll_coordinator(cx);
                reporter.maybe_report(
                    clock,
                    &active_slots,
                    host.done_rows(),
                    host.total_rows(),
                    scheduler.in_flight().min(active_workers),
                    |r, out| host.format_row_label(r, out),
                );

                let mut drained = 0usize;
                while drained < drain_burst {
                    let Ok(done) = done_ch.try_recv() else { break };
                    drained += 1;
                    scheduler.on_complete(done.worker);
                    while let Some(job) = scheduler.next_dispatch_for(done.worker) {
                        send_job(done.worker, job, inboxes.as_slice(), host)?;
                    }
                    host.finish_row(done.outcome)?;
                }
                while let Some((worker, job)) = scheduler.next_refill() {
                    send_job(worker, job, inboxes.as_slice(), host)?;
                }

                while *next_row < host.total_rows()
                    && scheduler.in_flight() < max_in_flight
                    && scheduler.queued() < max_queued
                {
                    let row = *next_row;
                    *next_row += 1;
                    match host.begin_row(row)? {
                        BatchWalkBegin::Done => {}
                        BatchWalkBegin::Dispatch(job) => {
                            let tabled = job.order.tabled;
                            if let Some((target_worker, dispatch_job)) =
                                scheduler.enqueue(tabled, job)
                            {
                                send_job(target_worker, dispatch_job, inboxes.as_slice(), host)?;
                            }
                        }
                    }
                }
                while let Some((worker, job)) = scheduler.next_refill() {
                    send_job(worker, job, inboxes.as_slice(), host)?;
                }

                if scheduler.in_flight() > 0
                    && (*next_row >= host.total_rows()
                        || scheduler.in_flight() >= max_in_flight
                        || scheduler.queued() >= max_queued)
                {
                    // A failed child cancels only its scope. It cannot send
                    // a completion to release its in-flight slot.
                    if scope.cx().check().is_err() {
                        return Err(host.infra_error(format_args!(
                            "code_pool walk cancelled while waiting for workers"
                        )));
                    }
                    let slice_cx = scope.cx().until(pool_clock.deadline_after(config.recv_slice));
                    match done_ch.recv(&slice_cx) {
                        Ok(done) => {
                            scheduler.on_complete(done.worker);
                            while let Some(job) = scheduler.next_dispatch_for(done.worker) {
                                send_job(done.worker, job, inboxes.as_slice(), host)?;
                            }
                            host.finish_row(done.outcome)?;
                            while let Some((worker, job)) = scheduler.next_refill() {
                                send_job(worker, job, inboxes.as_slice(), host)?;
                            }
                        }
                        Err(RecvError::Stopped { .. } | RecvError::Empty { .. }) => {}
                        Err(RecvError::Closed { .. }) => {
                            let in_flight = scheduler.in_flight();
                            return Err(host.infra_error(format_args!(
                                "code_pool walk done channel closed with {in_flight} jobs in flight"
                            )));
                        }
                    }
                }
            }
            Ok(())
        })();

        for ch in inboxes.iter() {
            ch.close();
            while ch.try_recv().is_ok() {}
        }
        done_ch.close();
        procs_relay.close();
        while done_ch.try_recv().is_ok() {}
        let ending = cx.until(pool_clock.deadline_after(config.end_wait));
        let workers = join_workers(&mut tasks, &ending);
        drop(tasks);
        let shutdown = match (workers, scope.join(&ending)) {
            (joined, Ok(())) => joined,
            (Ok(()), Err(scope)) => Err(scope),
            (Err(worker), Err(scope)) => {
                // A failed child can also be the scope's first failure.
                if scope != worker {
                    report_join(&ending, "code_pool: walk scope join failed", &scope);
                }
                Err(worker)
            }
        };
        match (run_res, shutdown) {
            (result, Ok(())) => result,
            (Ok(()), Err(err)) => Err(host.infra_error(format_args!("code_pool walk shutdown failed: {err}"))),
            (Err(primary), Err(err)) => {
                report_join(&ending, "code_pool: walk shutdown also failed", &err);
                Err(primary)
            }
        }
    }
}

// ---------------------------------------------------------------------------
// Adapter 2: `TieredJitDriver` (`JitScheduler` + affinity — `own_process`)
// ---------------------------------------------------------------------------
/// Match JitConfig::effective_reserve so the wave never spills into the
/// scheduler's bounded, evicting speculative queue.
pub(super) fn demand_reserve(config: JitConfig) -> usize {
    if config.compile_workers < 2 {
        return 0;
    }
    bstd::int::idx(config.reserve_demand_workers.clamp(1, config.compile_workers - 1))
}

/// Typed coordinator-side failure of [`TieredJitPool`].
#[derive(Debug)]
pub(crate) enum TieredJitError {
    WorkerStartup(TaskError),
    StartupStopped(bstd::Stopped),
    NoCompileWorkers { wanted: usize, scope_workers: u32 },
    InsufficientCompileWorkers { wanted: usize, spawned: usize, scope_workers: u32 },
    InvalidCompileWorker { worker: u32, spawned: usize },
    InvalidTierUpWorker { worker: u32, spawned: usize },
    WakePipe(ChannelError),
    Procs(ProcsRelayError),
    HandOff { channel: &'static str, worker: usize, why: String<SharedAlloc<'static>> },
}

impl fmt::Display for TieredJitError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            TieredJitError::WorkerStartup(err) => write!(f, "code_pool JIT worker startup failed: {err}"),
            TieredJitError::StartupStopped(err) => write!(f, "code_pool JIT startup stopped: {err}"),
            TieredJitError::NoCompileWorkers { wanted, scope_workers } => write!(
                f,
                "code_pool tiered JIT pool spawned 0 Tier-0 workers (wanted {wanted}, scope workers {scope_workers})"
            ),
            TieredJitError::InsufficientCompileWorkers { wanted, spawned, scope_workers } => write!(
                f,
                "code_pool tiered JIT pool spawned {spawned} Tier-0 workers, fewer than scheduler-expected {wanted} (scope workers {scope_workers})"
            ),
            TieredJitError::InvalidCompileWorker { worker, spawned } => write!(
                f,
                "code_pool tiered JIT dispatch requested Tier-0 worker {worker} outside spawned range 0..{spawned}"
            ),
            TieredJitError::InvalidTierUpWorker { worker, spawned } => write!(
                f,
                "code_pool tiered JIT dispatch requested Tier-1 worker {worker} outside spawned range 0..{spawned}"
            ),
            TieredJitError::WakePipe(err) => write!(
                f,
                "code_pool tiered JIT pool failed to create wake pipe: {err}"
            ),
            TieredJitError::Procs(err) => fmt::Display::fmt(err, f),
            TieredJitError::HandOff { channel, worker, why } => write!(
                f,
                "code_pool tiered JIT hand-off to worker {worker} on `{channel}` failed: {why}"
            ),
        }
    }
}

impl core::error::Error for TieredJitError {}

/// A failed scratch reservation cancels the scope but returns an Ok task.
/// Join newest first to recover that task's error before sibling cancellations.
fn check_jit_start(
    scope: &Scope<'_>,
    clock: PoolClock<'_>,
    tasks: &mut Scratch<'_, Task<'_, ()>>,
    close: impl FnOnce(),
) -> Result<(), TieredJitError> {
    if let Err(stopped) = scope.cx().check() {
        close();
        let ending = scope.cx().until(clock.deadline_after(WALK_END_WAIT));
        join_workers(tasks, &ending).map_err(TieredJitError::WorkerStartup)?;
        return Err(TieredJitError::StartupStopped(stopped));
    }
    Ok(())
}

/// Both pools share the run budget. Each outstanding compile and the sole
/// optimizer hold one active slot through receipt, including queued replies.
#[derive(Default)]
pub(super) struct TierBudget {
    active: AtomicUsize,
    attempts: AtomicUsize,
    lowerings: AtomicUsize,
}

struct OptPermit(Arc<TierBudget, SharedAlloc<'static>>);

impl Drop for OptPermit {
    fn drop(&mut self) {
        self.0.active.fetch_sub(1, Ordering::Release);
    }
}

/// Each coordinator handle owns only its pool's outstanding admissions.
/// CompileRequest carries no job class, so include speculative Tier-0 too.
struct TierAdmission {
    budget: Arc<TierBudget, SharedAlloc<'static>>,
    compiling: Cell<usize>,
    optimizing: Cell<Option<OptPermit>>,
}

impl Drop for TierAdmission {
    fn drop(&mut self) {
        // Early exit can close reply channels before the coordinator drains
        // them. The optimizer permit drops with this handle as well.
        let pending = self.compiling.get();
        if pending != 0 {
            self.budget.active.fetch_sub(pending, Ordering::Release);
        }
    }
}

impl TierAdmission {
    // JitScheduler orders runtime hot requests ahead of proactive PGO, then by
    // weight and enqueue sequence. Bound total work as well as concurrency.
    const MAX_ATTEMPTS: usize = 32;
    const MAX_LOWERINGS: usize = 8;

    fn for_pool(
        cache: Option<&super::body_cache::BlzlirBodyCache>,
        shared: SharedAlloc<'static>,
    ) -> Self {
        let budget = match cache {
            Some(cache) => Arc::clone(&cache.admission),
            None => Arc::new_in(TierBudget::default(), shared),
        };
        Self { budget, compiling: Cell::new(0), optimizing: Cell::new(None) }
    }

    fn compile_started(&self) {
        self.budget.active.fetch_add(1, Ordering::Relaxed);
        self.compiling.set(self.compiling.get() + 1);
    }

    fn compile_finished(&self) -> bool {
        let pending = self.compiling.get();
        let Some(left) = pending.checked_sub(1) else { return false };
        self.compiling.set(left);
        self.budget.active.fetch_sub(1, Ordering::Release);
        true
    }

    fn dispatch_opt(
        &self,
        lower: bool,
        send: impl FnOnce() -> Result<(), TieredJitError>,
    ) -> Result<bool, TieredJitError> {
        // Reserve only an idle pool. Never wait for demand to finish.
        // The coordinator settles a refusal as skipped for this run.
        // Acquire observes the previous permit's budget updates.
        if self.budget.active.compare_exchange(0, 1, Ordering::Acquire, Ordering::Relaxed).is_err() {
            return Ok(false);
        }
        let permit = OptPermit(Arc::clone(&self.budget));
        if self.budget.attempts.load(Ordering::Relaxed) >= Self::MAX_ATTEMPTS
            || (lower && self.budget.lowerings.load(Ordering::Relaxed) >= Self::MAX_LOWERINGS)
        {
            return Ok(false);
        }
        send()?;
        self.budget.attempts.fetch_add(1, Ordering::Relaxed);
        if lower {
            self.budget.lowerings.fetch_add(1, Ordering::Relaxed);
        }
        self.optimizing.set(Some(permit));
        Ok(true)
    }

    fn opt_finished(&self) -> bool {
        self.optimizing.take().is_some()
    }

    /// Only a short slice timeout is retryable. A cancelled or expired
    /// parent would stop every subsequent receive immediately.
    #[cfg(test)]
    fn recv_slice<'t>(
        &self,
        done: &PoolQueue<TierUpOutcome<'t>>,
        cx: &Cx,
        clock: PoolClock<'_>,
        wait: Duration,
    ) -> Result<Option<TierUpOutcome<'t>>, ()> {
        let slice = cx.until(clock.deadline_after(wait));
        match done.recv(&slice) {
            Ok(outcome) => {
                self.opt_finished();
                Ok(Some(outcome))
            }
            Err(RecvError::Stopped(_) | RecvError::Empty { .. }) => {
                if cx.cancelled() || cx.deadline().passed(clock.since_start()) {
                    return Err(());
                }
                Ok(None)
            }
            Err(RecvError::Closed { .. }) => Err(()),
        }
    }
}

struct TieredJitChannels<'t, G, B> {
    compile_inboxes: Vec<PoolQueue<CompileRequest<G>>, SharedAlloc<'static>>,
    compile_done: PoolQueue<WorkerDone<B>>,
    tier_up_inboxes: Vec<PoolQueue<TierUpWork<'t, G>>, SharedAlloc<'static>>,
    tier_up_done: PoolQueue<TierUpOutcome<'t>>,
    procs_relay: WorkerProcsRelay,
    wake: Arc<WakePipe, SharedAlloc<'static>>,
    stop: CachePadded<AtomicBool>,
}

impl<G, B> TieredJitChannels<'_, G, B> {
    fn request_stop(&self) {
        self.stop.store(true, Ordering::Release);
        for ch in self.compile_inboxes.iter() {
            ch.close();
        }
        for ch in self.tier_up_inboxes.iter() {
            ch.close();
        }
        self.procs_relay.close();
    }

    fn close(&self) {
        self.stop.store(true, Ordering::Release);
        for ch in self.compile_inboxes.iter() {
            ch.close();
        }
        self.compile_done.close();
        for ch in self.tier_up_inboxes.iter() {
            ch.close();
        }
        self.tier_up_done.close();
        self.procs_relay.close();
    }

    fn drain(&self) -> usize {
        let mut dropped = 0usize;
        for ch in self.compile_inboxes.iter() {
            while ch.try_recv().is_ok() {
                dropped += 1;
            }
        }
        while self.compile_done.try_recv().is_ok() {
            dropped += 1;
        }
        for ch in self.tier_up_inboxes.iter() {
            while ch.try_recv().is_ok() {
                dropped += 1;
            }
        }
        while self.tier_up_done.try_recv().is_ok() {
            dropped += 1;
        }
        dropped
    }
}

/// Live handle to a spawned tiered JIT worker pool (affinity-routed Tier-0 workers + persistent
/// per-epoch Tier-1 opt workers + shared [`WorkerProcsRelay`]).
///
/// Closes all channels on `Drop` so early return or panic unwind never deadlocks worker tasks.
pub(crate) struct TieredJitPool<'s, 'n, 't, G, B> {
    cx: &'s Cx,
    clock: PoolClock<'s>,
    hand_wait: Duration,
    procs: Procs<'n>,
    shared: SharedAlloc<'static>,
    channels: Arc<TieredJitChannels<'t, G, B>, SharedAlloc<'static>>,
    admission: TierAdmission,
    compile_spawned: usize,
    tier_up_spawned: usize,
    tasks: Scratch<'static, Task<'s, ()>>,
}

impl<G, B> Drop for TieredJitPool<'_, '_, '_, G, B> {
    fn drop(&mut self) {
        self.channels.close();
        join_on_drop(&mut self.tasks, self.cx, self.clock);
    }
}

impl<'s, 'n, 't, G, B> TieredJitPool<'s, 'n, 't, G, B> {
    #[inline]
    pub(crate) fn compile_workers(&self) -> usize {
        self.compile_spawned
    }

    #[inline]
    pub(crate) fn tier_up_workers(&self) -> usize {
        self.tier_up_spawned
    }

    /// Coalesced wake pipe signaled whenever a Tier-0 compile, Tier-1 opt tier-up, or worker
    /// proc-macro ask becomes ready so `drive_tiered` wakes from `poll()` in ~2 µs.
    #[inline]
    pub(crate) fn wake_pipe(&self) -> &WakePipe {
        &self.channels.wake
    }

    /// Non-blockingly answers any pending worker proc-macro runner asks on the coordinator thread.
    pub(crate) fn serve_procs(&self) -> Result<usize, TieredJitError> {
        self.channels
            .procs_relay
            .poll_coordinator(self.cx, self.clock, self.hand_wait, self.procs)
            .map_err(TieredJitError::Procs)
    }

    /// Dispatches one Tier-0 [`CompileRequest`] onto worker `worker` (bounded by `hand_wait`).
    ///
    /// Rule 3: never silently wraps `worker.0 % self.compile_spawned` — an out-of-range worker ID
    /// would report completion under a different `JitWorkerId` and orphan `JitScheduler`'s slot.
    pub(crate) fn dispatch_compile(
        &self,
        worker: JitWorkerId,
        req: CompileRequest<G>,
    ) -> Result<(), TieredJitError> {
        if self.compile_spawned == 0 {
            return Err(TieredJitError::NoCompileWorkers { wanted: 1, scope_workers: 0 });
        }
        let slot = bstd::int::idx(worker.0);
        if slot >= self.compile_spawned {
            return Err(TieredJitError::InvalidCompileWorker {
                worker: worker.0,
                spawned: self.compile_spawned,
            });
        }
        let Some(ch) = self.channels.compile_inboxes.get(slot) else {
            return Err(TieredJitError::InvalidCompileWorker {
                worker: worker.0,
                spawned: self.compile_spawned,
            });
        };
        let by = self.cx.until(self.clock.deadline_after(self.hand_wait));
        let handing = by.span("blaze code_pool: hand Tier-0 compile request");
        ch.send(&handing, req).map_err(|err| self.hand_off_err(ch.name(), slot, err))?;
        self.admission.compile_started();
        Ok(())
    }

    /// Non-blockingly receives one completed Tier-0 `(JitWorkerId, CompileOutcome<B>)`.
    pub(crate) fn try_recv_compile(&self) -> Option<(JitWorkerId, CompileOutcome<B>)> {
        self.channels.compile_done.try_recv().ok().map(|done| {
            if !self.admission.compile_finished() {
                self.cx.event("code_pool: unmatched Tier-0 completion");
            }
            (JitWorkerId(u32::try_from(done.worker).unwrap_or(0)), done.outcome)
        })
    }

    /// Dispatches one Tier-1 opt [`TierUpWork`] onto persistent worker `worker`.
    /// Returns `Ok(false)` when disabled, busy with Tier-0, or over the opt budget.
    pub(crate) fn dispatch_tier_up(
        &self,
        worker: TierUpWorkerId,
        work: TierUpWork<'t, G>,
    ) -> Result<bool, TieredJitError> {
        if self.tier_up_spawned == 0 {
            return Ok(false);
        }
        let slot = bstd::int::idx(worker.0);
        let Some(ch) = self.channels.tier_up_inboxes.get(slot) else {
            return Err(TieredJitError::InvalidTierUpWorker {
                worker: worker.0,
                spawned: self.tier_up_spawned,
            });
        };
        // A lazy scheduler already owns its worker IDs. If only part of
        // that domain spawned, skip an unavailable slot without remapping.
        if slot >= self.tier_up_spawned {
            return Ok(false);
        }
        let lower = match &work {
            TierUpWork::FromCachedLir { .. } => false,
            TierUpWork::LowerAndOptimize { .. } => true,
        };
        self.admission.dispatch_opt(lower, || {
            let by = self.cx.until(self.clock.deadline_after(self.hand_wait));
            let handing = by.span("blaze code_pool: hand Tier-1 opt request");
            ch.send(&handing, work).map_err(|err| self.hand_off_err(ch.name(), slot, err))
        })
    }

    /// Non-blockingly receives one completed Tier-1 [`TierUpOutcome`].
    pub(crate) fn try_recv_tier_up(&self) -> Option<TierUpOutcome<'t>> {
        let outcome = self.channels.tier_up_done.try_recv().ok()?;
        if !self.admission.opt_finished() {
            self.cx.event("code_pool: unmatched Tier-1 completion");
        }
        Some(outcome)
    }

    /// Cooperatively stops all workers (`stop = true`, closes worker inboxes and `procs_relay`)
    /// while keeping `tier_up_done` and `compile_done` open so any in-flight worker that finishes
    /// (or delivers captured `BLZLIR02` before exiting) never has its result dropped on the floor.
    pub(crate) fn request_stop(&self) {
        self.channels.request_stop();
    }

    /// Signals cooperative stop, joins every spawned worker within `end_wait`, delivers every
    /// completed Tier-1 opt and Tier-0 outcome produced before/during stop (never discarding
    /// completed opt / `BLZLIR02` / `WorkerTypedBatch` work), then closes remaining channels.
    pub(crate) fn join_and_drain(
        mut self,
        end_wait: Duration,
        mut on_tier_up: impl FnMut(TierUpOutcome<'t>),
        mut on_compile: impl FnMut((JitWorkerId, CompileOutcome<B>)),
    ) -> Result<(), TaskError> {
        self.request_stop();
        let ending = self.cx.until(self.clock.deadline_after(end_wait));
        let joined = join_workers(&mut self.tasks, &ending);
        while let Some(done) = self.try_recv_tier_up() {
            on_tier_up(done);
        }
        while let Some(done) = self.try_recv_compile() {
            on_compile(done);
        }
        self.channels.close();
        self.channels.drain();
        joined
    }

    fn hand_off_err<T>(&self, channel: &'static str, worker: usize, err: SendError<T>) -> TieredJitError {
        let why = match err {
            SendError::Closed(_) => shared_fmt(format_args!("channel closed"), self.shared),
            SendError::Full { .. } => shared_fmt(format_args!("channel full"), self.shared),
            SendError::Stopped { stopped, .. } => {
                shared_fmt(format_args!("bounded send stopped ({stopped})"), self.shared)
            }
        };
        TieredJitError::HandOff { channel, worker, why }
    }
}

/// Spawns a live [`TieredJitPool`] on `scope`.
pub(crate) struct TieredJitDriver;

impl TieredJitDriver {
    /// Eager startup creates its own wake pipe and the caller builds JitScheduler
    /// from the returned worker counts. Expose a single optimizer so competing
    /// candidates stay in its hot-first queue. A supplied wake pipe belongs to
    /// an already configured scheduler whose worker IDs must remain unchanged.
    fn worker_split(config: JitConfig, eager: bool) -> (usize, usize) {
        let compile = usize::try_from(config.compile_workers).unwrap_or(MAX_WORKERS).clamp(1, MAX_WORKERS);
        let opt = usize::try_from(config.tier_up_workers).unwrap_or(MAX_WORKERS).min(MAX_WORKERS);
        if eager && opt > 0 {
            ((compile + opt - 1).min(MAX_WORKERS - 1), 1)
        } else {
            (compile, opt)
        }
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "spawns Tier-0 and persistent Tier-1 opt workers over scope, source, shared front, arena, and config"
    )]
    pub(crate) fn start<'s, 'p, 'n, 't, S>(
        cx: &'s Cx,
        scope: &'s Scope<'p>,
        clock: PoolClock<'s>,
        source: &'s S,
        shared_front: &'s SharedLazyFrontHandle,
        procs: Procs<'n>,
        config: JitConfig,
        tier_arena: &'t Arena,
        blzlir_cache: Option<&'s super::body_cache::BlzlirBodyCache>,
        machine: ExportLtoMachine,
        collect_sizes: bool,
        wake_override: Option<Arc<WakePipe, SharedAlloc<'static>>>,
        heap: &'static Heap,
    ) -> Result<TieredJitPool<'s, 'n, 't, S::Grant, S::PendingBatch>, TieredJitError>
    where
        S: WorkerSource + 's,
        'n: 's,
        't: 's,
    {
        let shared = heap.shared();
        let (compile_want, tier_up_want) = Self::worker_split(config, wake_override.is_none());
        let total_slots = compile_want.saturating_add(tier_up_want).max(1);

        let inbox_cap = NonZeroUsize::new(8).unwrap_or(NonZeroUsize::MIN);
        let compile_done_cap =
            NonZeroUsize::new(compile_want.saturating_mul(4).max(16)).unwrap_or(NonZeroUsize::MIN);
        let tier_done_cap = NonZeroUsize::new(tier_up_want.saturating_mul(4).max(16))
            .unwrap_or(NonZeroUsize::MIN);

        let mut compile_inboxes = Vec::with_capacity_in(compile_want, shared);
        for _ in 0..compile_want {
            // One outstanding ticket per scheduler slot. Keep every other
            // speculative job promotable on the coordinator until handoff.
            compile_inboxes.push(pool_queue("blaze code_pool: Tier-0 inbox", NonZeroUsize::MIN, shared));
        }
        let mut tier_up_inboxes = Vec::with_capacity_in(tier_up_want, shared);
        for _ in 0..tier_up_want {
            tier_up_inboxes.push(pool_queue("blaze code_pool: Tier-1 opt inbox", inbox_cap, shared));
        }
        let wake = match wake_override {
            Some(w) => w,
            None => Arc::new_in(WakePipe::new().map_err(TieredJitError::WakePipe)?, shared),
        };
        let channels = Arc::new_in(
            TieredJitChannels {
                compile_inboxes,
                compile_done: pool_queue("blaze code_pool: Tier-0 done", compile_done_cap, shared),
                tier_up_inboxes,
                tier_up_done: pool_queue("blaze code_pool: Tier-1 opt done", tier_done_cap, shared),
                procs_relay: WorkerProcsRelay::with_wake(total_slots, Some(Arc::clone(&wake)), shared),
                wake,
                stop: CachePadded::new(AtomicBool::new(false)),
            },
            shared,
        );

        let procs_side = ProcsSide::of(procs);
        let started_ns = clock.now_ns();
        let hand_wait = INTERACTIVE_HAND_WAIT;
        let mut tasks = with alloc = heap.alloc() { Scratch::with_capacity(total_slots) };

        let mut compile_spawned = 0usize;
        for w in 0..compile_want {
            let chans = Arc::clone(&channels);
            match scope.must_overlap("blaze code_pool: Tier-0 JIT worker", WORKER_SCRATCH, move |wcx| {
                let Some(inbox) = chans.compile_inboxes.get(w) else {
                    chans.close();
                    return Err("code_pool: missing Tier-0 worker inbox");
                };
                run_walk_worker_loop(
                    w,
                    w,
                    wcx,
                    clock,
                    started_ns,
                    hand_wait,
                    source,
                    shared_front,
                    procs_side,
                    &chans.procs_relay,
                    inbox,
                    &chans.compile_done,
                    Some(&chans.wake),
                    Some(&chans.stop),
                    None,
                    collect_sizes,
                    true,
                    heap,
                ).map_err(|never| match never {})
            }) {
                Ok(task) => {
                    with alloc = heap.alloc() { tasks.push(task) };
                    check_jit_start(scope, clock, &mut tasks, || channels.close())?;
                    compile_spawned += 1;
                }
                Err(_) => break,
            }
        }

        if compile_spawned == 0 {
            channels.close();
            return Err(TieredJitError::NoCompileWorkers {
                wanted: compile_want,
                scope_workers: scope.workers(),
            });
        }

        let mut tier_up_spawned = 0usize;
        for tw in 0..tier_up_want {
            let chans = Arc::clone(&channels);
            let relay_slot = compile_want.saturating_add(tw);
            let worker_id = TierUpWorkerId(u32::try_from(tw).unwrap_or(0));
            match scope.must_overlap(
                "blaze code_pool: Tier-1 opt worker",
                WORKER_SCRATCH,
                move |wcx| {
                    let Some(inbox) = chans.tier_up_inboxes.get(tw) else {
                        chans.close();
                        return Err("code_pool: missing Tier-1 worker inbox");
                    };
                    run_tier_up_worker_loop(
                        worker_id,
                        relay_slot,
                        wcx,
                        clock,
                        source,
                        shared_front,
                        procs_side,
                        &chans.procs_relay,
                        inbox,
                        &chans.tier_up_done,
                        Some(&chans.wake),
                        Some(&chans.stop),
                        tier_arena,
                        blzlir_cache,
                        machine,
                        heap,
                    ).map_err(|never| match never {})
                },
            ) {
                Ok(task) => {
                    with alloc = heap.alloc() { tasks.push(task) };
                    check_jit_start(scope, clock, &mut tasks, || channels.close())?;
                    tier_up_spawned += 1;
                }
                Err(_) => break,
            }
        }

        Ok(TieredJitPool {
            admission: TierAdmission::for_pool(blzlir_cache, shared),
            cx,
            clock,
            hand_wait,
            procs,
            shared,
            channels,
            compile_spawned,
            tier_up_spawned,
            tasks,
        })
    }
}

// ---------------------------------------------------------------------------
// Zero-Frontend Cached-LIR Tier-1 Pool (`FromCachedLir` without waking front end)
// ---------------------------------------------------------------------------

struct CachedLirChannels<'t> {
    inboxes: Vec<PoolQueue<CachedLirWork<'t>>, SharedAlloc<'static>>,
    done: PoolQueue<TierUpOutcome<'t>>,
    wake: Arc<WakePipe, SharedAlloc<'static>>,
    stop: CachePadded<AtomicBool>,
}

impl CachedLirChannels<'_> {
    fn request_stop(&self) {
        self.stop.store(true, Ordering::Release);
        for ch in self.inboxes.iter() {
            ch.close();
        }
    }

    fn close(&self) {
        self.request_stop();
        self.done.close();
    }

    fn drain(&self) {
        for ch in self.inboxes.iter() {
            while ch.try_recv().is_ok() {}
        }
        while self.done.try_recv().is_ok() {}
    }
}

/// Lightweight Tier-1 opt worker pool for `BLZLIR02` CAS hits (`FromCachedLir`).
///
/// Spawns ONLY Tier-1 workers (0 Tier-0 workers, 0 front-end `WorkerSource` / `NamesRecords` /
/// `Maker`), so warm `Held::Today` runs with cached `BLZLIR02` stay 100% zero-frontend.
pub(crate) struct CachedLirTierPool<'s, 't> {
    cx: &'s Cx,
    clock: PoolClock<'s>,
    hand_wait: Duration,
    shared: SharedAlloc<'static>,
    channels: Arc<CachedLirChannels<'t>, SharedAlloc<'static>>,
    admission: TierAdmission,
    spawned: usize,
    tasks: Scratch<'static, Task<'s, ()>>,
}

impl Drop for CachedLirTierPool<'_, '_> {
    fn drop(&mut self) {
        self.channels.close();
        join_on_drop(&mut self.tasks, self.cx, self.clock);
    }
}

impl<'s, 't> CachedLirTierPool<'s, 't> {
    #[inline]
    pub(crate) fn workers(&self) -> usize {
        self.spawned
    }

    pub(crate) fn dispatch(
        &self,
        worker: TierUpWorkerId,
        work: CachedLirWork<'t>,
    ) -> Result<bool, TieredJitError> {
        if self.spawned == 0 {
            return Ok(false);
        }
        let slot = bstd::int::idx(worker.0);
        if slot >= self.spawned {
            return Err(TieredJitError::InvalidTierUpWorker {
                worker: worker.0,
                spawned: self.spawned,
            });
        }
        let Some(ch) = self.channels.inboxes.get(slot) else {
            return Err(TieredJitError::InvalidTierUpWorker {
                worker: worker.0,
                spawned: self.spawned,
            });
        };
        self.admission.dispatch_opt(false, || {
            let by = self.cx.until(self.clock.deadline_after(self.hand_wait));
            let handing = by.span("blaze code_pool: hand cached-LIR Tier-1 opt work");
            ch.send(&handing, work).map_err(|err| {
                let why = match err {
                    SendError::Closed(_) => shared_fmt(format_args!("channel closed"), self.shared),
                    SendError::Full { .. } => shared_fmt(format_args!("channel full"), self.shared),
                    SendError::Stopped { stopped, .. } => {
                        shared_fmt(format_args!("bounded send stopped ({stopped})"), self.shared)
                    }
                };
                TieredJitError::HandOff { channel: ch.name(), worker: slot, why }
            })
        })
    }

    pub(crate) fn try_recv_tier_up(&self) -> Option<TierUpOutcome<'t>> {
        let outcome = self.channels.done.try_recv().ok()?;
        if !self.admission.opt_finished() {
            self.cx.event("code_pool: unmatched cached Tier-1 completion");
        }
        Some(outcome)
    }

    /// Wake idle workers and cancel active ones, leaving completed replies drainable.
    pub(crate) fn request_stop(&self) {
        self.channels.request_stop();
    }

    #[cfg(test)]
    pub(crate) fn recv_tier_up_slice(&self, wait: Duration) -> Result<Option<TierUpOutcome<'t>>, ()> {
        self.admission.recv_slice(&self.channels.done, self.cx, self.clock, wait)
    }

    pub(crate) fn join_and_drain(
        mut self,
        end_wait: Duration,
        mut on_tier_up: impl FnMut(TierUpOutcome<'t>),
    ) -> Result<(), TaskError> {
        self.request_stop();
        let ending = self.cx.until(self.clock.deadline_after(end_wait));
        let joined = join_workers(&mut self.tasks, &ending);
        while let Some(done) = self.try_recv_tier_up() {
            on_tier_up(done);
        }
        self.channels.close();
        self.channels.drain();
        joined
    }
}

/// Spawns a zero-frontend [`CachedLirTierPool`] on `scope`.
pub(crate) struct CachedLirTierDriver;

impl CachedLirTierDriver {
    #[expect(
        clippy::too_many_arguments,
        reason = "spawns zero-frontend Tier-1 opt workers sharing a wake pipe over scope, arena, and BLZLIR cache"
    )]
    pub(crate) fn start<'s, 'p, 't>(
        cx: &'s Cx,
        scope: &'s Scope<'p>,
        clock: PoolClock<'s>,
        worker_want: usize,
        tier_arena: &'t Arena,
        blzlir_cache: Option<&'s super::body_cache::BlzlirBodyCache>,
        machine: ExportLtoMachine,
        wake: Arc<WakePipe, SharedAlloc<'static>>,
        heap: &'static Heap,
    ) -> Result<CachedLirTierPool<'s, 't>, TieredJitError>
    where
        't: 's,
    {
        let shared = heap.shared();
        let want = worker_want.clamp(1, MAX_WORKERS);
        let inbox_cap = NonZeroUsize::new(8).unwrap_or(NonZeroUsize::MIN);
        let done_cap = NonZeroUsize::new(want.saturating_mul(4).max(16)).unwrap_or(NonZeroUsize::MIN);
        let mut inboxes = Vec::with_capacity_in(want, shared);
        for _ in 0..want {
            inboxes.push(pool_queue("blaze code_pool: cached-LIR Tier-1 inbox", inbox_cap, shared));
        }
        let channels = Arc::new_in(
            CachedLirChannels {
                inboxes,
                done: pool_queue("blaze code_pool: cached-LIR Tier-1 done", done_cap, shared),
                wake,
                stop: CachePadded::new(AtomicBool::new(false)),
            },
            shared,
        );
        let mut tasks = with alloc = heap.alloc() { Scratch::with_capacity(want) };
        let mut spawned = 0usize;
        for tw in 0..want {
            let chans = Arc::clone(&channels);
            let worker_id = TierUpWorkerId(u32::try_from(tw).unwrap_or(0));
            match scope.must_overlap(
                "blaze code_pool: cached-LIR Tier-1 worker",
                WORKER_SCRATCH,
                move |wcx| {
                    let Some(inbox) = chans.inboxes.get(tw) else {
                        chans.close();
                        return Err("code_pool: missing cached Tier-1 worker inbox");
                    };
                    run_cached_lir_worker_loop(
                        worker_id,
                        wcx,
                        inbox,
                        &chans.done,
                        Some(&chans.wake),
                        &chans.stop,
                        tier_arena,
                        blzlir_cache,
                        machine,
                    ).map_err(|never| match never {})
                },
            ) {
                Ok(task) => {
                    with alloc = heap.alloc() { tasks.push(task) };
                    check_jit_start(scope, clock, &mut tasks, || channels.close())?;
                    spawned += 1;
                }
                Err(_) => break,
            }
        }
        Ok(CachedLirTierPool {
            admission: TierAdmission::for_pool(blzlir_cache, shared),
            cx,
            clock,
            hand_wait: INTERACTIVE_HAND_WAIT,
            shared,
            channels,
            spawned,
            tasks,
        })
    }
}

// ---------------------------------------------------------------------------
// Adapter 3: `MultiSuiteDriver` (`PoolRelay` + `SuiteId` — `test_drive` & `test_bins`)
// ---------------------------------------------------------------------------

/// Configuration for [`MultiSuiteDriver::start`].
#[derive(Clone, Copy, Debug)]
pub(crate) struct MultiSuiteConfig {
    pub children: usize,
    pub workers: usize,
    pub hash_seed: u64,
    pub code_wait: Duration,
    pub most_asks: usize,
    pub most_kept: usize,
    pub hand_wait: Duration,
}

impl MultiSuiteConfig {
    pub(crate) const fn new(children: usize, workers: usize, hash_seed: u64) -> Self {
        Self {
            children,
            workers,
            hash_seed,
            code_wait: SUITE_CODE_WAIT,
            most_asks: SUITE_MOST_ASKS,
            most_kept: SUITE_MOST_KEPT,
            hand_wait: INTERACTIVE_HAND_WAIT,
        }
    }
}

/// Typed coordinator-side error of [`MultiSuitePool`].
#[derive(Debug)]
pub(crate) enum MultiSuiteError {
    Relay(RelayError),
    Procs(ProcsRelayError),
    NoWorkers { have: u32 },
    HandOff { chan: &'static str, worker: usize, why: &'static str },
}

impl fmt::Display for MultiSuiteError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            MultiSuiteError::Relay(err) => fmt::Display::fmt(err, f),
            MultiSuiteError::Procs(err) => fmt::Display::fmt(err, f),
            MultiSuiteError::NoWorkers { have } => write!(
                f,
                "code_pool multi-suite pool needs at least one worker beside coordinator (scope has {have})"
            ),
            MultiSuiteError::HandOff { chan, worker, why } => write!(
                f,
                "code_pool multi-suite worker {worker} channel `{chan}` {why}"
            ),
        }
    }
}

impl core::error::Error for MultiSuiteError {}

struct MultiSuiteChannels {
    inboxes: Vec<PoolQueue<SuiteRequest>, SharedAlloc<'static>>,
    done: PoolQueue<SuiteDone>,
    procs_relay: WorkerProcsRelay,
}

impl MultiSuiteChannels {
    fn new(count: usize, shared: SharedAlloc<'static>) -> Self {
        let cap = count.clamp(1, MAX_WORKERS);
        let cap_nz = NonZeroUsize::new(cap).unwrap_or(NonZeroUsize::MIN);
        let mut inboxes = Vec::with_capacity_in(cap, shared);
        for _ in 0..cap {
            inboxes.push(pool_queue("blaze code_pool: suite worker inbox", NonZeroUsize::MIN, shared));
        }
        Self {
            inboxes,
            done: pool_queue("blaze code_pool: suite workers done", cap_nz, shared),
            procs_relay: WorkerProcsRelay::new(cap, shared),
        }
    }

    fn close(&self) {
        for ch in self.inboxes.iter() {
            ch.close();
        }
        self.done.close();
        self.procs_relay.close();
    }

    fn drain(&self) -> usize {
        let mut dropped = 0usize;
        while self.done.try_recv().is_ok() {
            dropped += 1;
        }
        dropped
    }
}

/// The relay creates live children. Claim that first incarnation directly, without
/// sending an artificial exit for every possible child at startup.
#[derive(Clone, Copy)]
enum SuiteSlot {
    Fresh,
    Live(Option<EngineCodeKey>),
    Exited,
}

impl SuiteSlot {
    fn claim(&mut self, child: Child, reopen: impl FnOnce() -> Result<(), RelayError>) -> Result<(), RelayError> {
        match self {
            Self::Fresh => {}
            Self::Live(_) => return Err(RelayError::ChildAlreadyLive(child)),
            Self::Exited => reopen()?,
        }
        *self = Self::Live(None);
        Ok(())
    }

    fn exit(&mut self, child: Child, notify: impl FnOnce() -> Result<(), RelayError>) -> Result<(), RelayError> {
        match self {
            Self::Fresh | Self::Exited => Err(RelayError::ExitedChild(child)),
            Self::Live(_) => {
                notify()?;
                *self = Self::Exited;
                Ok(())
            }
        }
    }
}

/// Live multi-suite code worker pool uniting `test_drive` test children and `test_bins`
/// `CARGO_BIN_EXE_*` helper binary suites over a single [`PoolRelay`] and worker set.
///
/// Closes all channels on `Drop` so early return or panic unwind never deadlocks worker tasks.
pub(crate) struct MultiSuitePool<'s, 'n> {
    cx: &'s Cx,
    clock: PoolClock<'s>,
    hand_wait: Duration,
    procs: Procs<'n>,
    worker_count: usize,
    busy: Cell<usize>,
    asks_above_reserve: Cell<usize>,
    channels: Arc<MultiSuiteChannels, SharedAlloc<'static>>,
    relay: RefCell<PoolRelay<'static, SuiteRequest, CodeRefusal, SuiteMade>>,
    entry_suite: RefCell<SMap<'static, EngineCodeKey, SuiteId>>,
    children: RefCell<Scratch<'static, SuiteSlot>>,
    fault: Cell<Option<RelayError>>,
    tasks: Scratch<'static, Task<'s, ()>>,
}

impl Drop for MultiSuitePool<'_, '_> {
    fn drop(&mut self) {
        self.channels.close();
        join_on_drop(&mut self.tasks, self.cx, self.clock);
    }
}

impl<'s, 'n> MultiSuitePool<'s, 'n> {
    #[inline]
    pub(crate) fn worker_count(&self) -> usize {
        self.worker_count
    }

    /// Consult actual dispatches, including test and binary demands. Limiting
    /// speculative children alone would still let them queue behind busy workers.
    /// Always reserve a worker for demand, even when only one worker started.
    pub(crate) fn can_prefetch(&self) -> bool {
        self.worker_count.saturating_sub(self.busy.get()) > 1 && self.asks_above_reserve.get() != 0
    }

    #[inline]
    fn now_time(&self) -> Time {
        Time(self.clock.now_ns())
    }

    /// Non-blockingly pumps worker proc-macro runner asks, completed entries, relay deadlines, and
    /// queued dispatches. Returns `true` if at least one finished entry was drained.
    pub(crate) fn pump(&self) -> Result<bool, MultiSuiteError> {
        if let Some(fault) = self.fault.get() {
            return Err(MultiSuiteError::Relay(fault));
        }
        self.channels
            .procs_relay
            .poll_coordinator(self.cx, self.clock, PROCS_HAND_WAIT, self.procs)
            .map_err(MultiSuiteError::Procs)?;

        let now = self.now_time();
        let mut relay = self.relay.borrow_mut();
        let mut drained = false;
        while let Ok((worker, result)) = self.channels.done.try_recv() {
            drained = true;
            self.busy.set(self.busy.get() - 1);
            match result {
                Ok(made) => relay.made(now, worker, made),
                Err(why) => relay.refused(now, worker, why),
            }
            .map_err(MultiSuiteError::Relay)?;
        }
        relay.tick(now).map_err(MultiSuiteError::Relay)?;
        while let Some((worker, key, job)) = relay.job() {
            if let Some(slot) = self.entry_suite.borrow_mut().get_mut(&key) {
                *slot = job.suite;
            }
            self.give_job(worker, job)?;
            self.busy.set(self.busy.get() + 1);
        }
        Ok(drained)
    }

    fn give_job(&self, worker: Worker, job: SuiteRequest) -> Result<(), MultiSuiteError> {
        let chan = "blaze code_pool: suite worker inbox";
        let Some(inbox) =
            self.channels.inboxes.get(worker.0).filter(|_| worker.0 < self.worker_count)
        else {
            return Err(MultiSuiteError::HandOff {
                chan,
                worker: worker.0,
                why: "does not exist",
            });
        };
        let by = self.cx.until(self.clock.deadline_after(self.hand_wait));
        let handing = by.span("blaze code_pool: hand multi-suite make");
        match inbox.send(&handing, job) {
            Ok(()) => Ok(()),
            Err(SendError::Closed(_)) => {
                Err(MultiSuiteError::HandOff { chan, worker: worker.0, why: "was closed" })
            }
            Err(SendError::Full { .. }) => {
                Err(MultiSuiteError::HandOff { chan, worker: worker.0, why: "had no room" })
            }
            Err(SendError::Stopped { .. }) => Err(MultiSuiteError::HandOff {
                chan,
                worker: worker.0,
                why: "stopped its hand-over (hand_wait)",
            }),
        }
    }

    /// Child `child` asks for `key` (`None`: unkeyed, private to `child`), compiled via `job`.
    pub(crate) fn ask(
        &self,
        child: Child,
        key: Option<CodeKey>,
        job: SuiteRequest,
    ) -> Result<(), MultiSuiteError> {
        if let Some(fault) = self.fault.get() {
            return Err(MultiSuiteError::Relay(fault));
        }
        let engine_key = key.map(|k| EngineCodeKey(k.0));
        let suite = job.suite;
        {
            let mut children = self.children.borrow_mut();
            let slot = children.get_mut(child.0).ok_or(MultiSuiteError::Relay(RelayError::UnknownChild(child)))?;
            let SuiteSlot::Live(pending) = slot else {
                return Err(MultiSuiteError::Relay(RelayError::ExitedChild(child)));
            };
            self.relay
                .borrow_mut()
                .ask(self.now_time(), child, engine_key, Affinity(suite.0), job)
                .map_err(MultiSuiteError::Relay)?;
            *pending = engine_key;
        }
        // Even a join or an immediate cache hit consumes a relay demand.
        self.asks_above_reserve.set(self.asks_above_reserve.get().saturating_sub(1));
        if let Some(ek) = engine_key {
            self.entry_suite.borrow_mut().entry(ek).or_insert(suite);
        }
        self.pump()?;
        Ok(())
    }

    /// Consumes `child`'s ready answer (if any), passing its producing `SuiteId` for keyed entries.
    pub(crate) fn answer<R>(
        &self,
        child: Child,
        with: impl FnOnce(Option<SuiteId>, Reply<'_, CodeRefusal, SuiteMade>) -> R,
    ) -> Result<Option<R>, MultiSuiteError> {
        if let Some(fault) = self.fault.get() {
            return Err(MultiSuiteError::Relay(fault));
        }
        let producer = match self.children.borrow().get(child.0) {
            Some(SuiteSlot::Live(Some(key))) => self.entry_suite.borrow().get(key).copied(),
            Some(SuiteSlot::Live(None)) => None,
            Some(SuiteSlot::Fresh | SuiteSlot::Exited) => {
                return Err(MultiSuiteError::Relay(RelayError::ExitedChild(child)));
            }
            None => return Err(MultiSuiteError::Relay(RelayError::UnknownChild(child))),
        };
        let answered = self
            .relay
            .borrow_mut()
            .answer(child, |reply| with(producer, reply))
            .map_err(MultiSuiteError::Relay)?;
        if answered.is_some() {
            if let Some(SuiteSlot::Live(pending)) = self.children.borrow_mut().get_mut(child.0) {
                *pending = None;
            }
        }
        Ok(answered)
    }

    /// Opens (or reopens) `child`'s slot in the relay and returns a RAII [`SuiteAsker`] guard
    /// that exits and withdraws `child` on drop.
    ///
    /// Fails loudly with [`RelayError::ChildAlreadyLive`] if another live [`SuiteAsker`] still
    /// owns `child`, while allowing sequential reuse of bounded slots (such as `test_bins`'s
    /// `MAX_CONNS` helper-binary peers) once the prior guard has dropped.
    pub(crate) fn asker(&self, child: Child) -> Result<SuiteAsker<'_, 's, 'n>, MultiSuiteError> {
        if let Some(fault) = self.fault.get() {
            return Err(MultiSuiteError::Relay(fault));
        }
        self.children
            .borrow_mut()
            .get_mut(child.0)
            .ok_or(MultiSuiteError::Relay(RelayError::UnknownChild(child)))?
            .claim(child, || self.relay.borrow_mut().reopen(self.now_time(), child))
            .map_err(MultiSuiteError::Relay)?;
        Ok(SuiteAsker { pool: self, child })
    }

    /// Closes all channels, joins every spawned worker within `end_wait`, and returns the number
    /// of unconsumed replies drained together with any final guard's exit failure.
    pub(crate) fn shutdown(mut self, end_wait: Duration) -> (Result<usize, TaskError>, Option<RelayError>) {
        self.channels.close();
        let ending = self.cx.until(self.clock.deadline_after(end_wait));
        let joined = join_workers(&mut self.tasks, &ending);
        let dropped = self.channels.drain();
        (joined.map(|()| dropped), self.fault.get())
    }
}

/// RAII child-lifetime guard for [`MultiSuitePool`]: notifies the relay on drop so no ended
/// child ever leaves an open ask behind (Rule 3).
pub(crate) struct SuiteAsker<'r, 's, 'n> {
    pool: &'r MultiSuitePool<'s, 'n>,
    child: Child,
}

impl Drop for SuiteAsker<'_, '_, '_> {
    fn drop(&mut self) {
        // Only asker() constructs a guard, and the slot array never changes length.
        let result = self.pool.children.borrow_mut().get_mut(self.child.0)
            .ok_or(RelayError::UnknownChild(self.child))
            .and_then(|slot| slot.exit(self.child, || {
                self.pool.relay.borrow_mut().exited(self.pool.now_time(), self.child)
            }));
        if let Err(fault) = result {
            // Relay::exited may already have withdrawn the ask before its pool step
            // fails. Keep the first fault sticky so no caller reuses a partial exit.
            if self.pool.fault.get().is_none() {
                self.pool.fault.set(Some(fault));
            }
        }
    }
}

/// Spawns a live [`MultiSuitePool`] on `scope`.
pub(crate) struct MultiSuiteDriver;

impl MultiSuiteDriver {
    #[expect(
        clippy::too_many_arguments,
        reason = "spawns multi-suite worker pool over scope, suites slice, typed lookup, root dir, procs, and config"
    )]
    pub(crate) fn start<'s, 'p, 'n, 't>(
        cx: &'s Cx,
        scope: &'s Scope<'p>,
        clock: PoolClock<'s>,
        root: &'s Dir<ReadWrite>,
        suites: &'s [Option<SuiteSource<'s>>],
        typed: SyncTypedFrom<'t>,
        procs: Procs<'n>,
        config: MultiSuiteConfig,
        heap: &'static Heap,
    ) -> Result<MultiSuitePool<'s, 'n>, MultiSuiteError>
    where
        'n: 's,
        't: 's,
    {
        let shared = heap.shared();
        let want_workers = config.workers.clamp(1, MAX_WORKERS);
        let channels = Arc::new_in(MultiSuiteChannels::new(want_workers, shared), shared);
        let procs_side = ProcsSide::of(procs);
        let hand_wait = config.hand_wait;

        let mut tasks = with alloc = heap.alloc() { Scratch::with_capacity(want_workers) };
        for w in 0..want_workers {
            let chans = Arc::clone(&channels);
            match scope.must_overlap(
                "blaze code_pool: multi-suite worker",
                WORKER_SCRATCH,
                move |wcx| {
                    let Some(inbox) = chans.inboxes.get(w) else {
                        chans.close();
                        return Err("code_pool: missing multi-suite worker inbox");
                    };
                    run_suite_worker_loop(
                        Worker(w),
                        wcx,
                        clock,
                        hand_wait,
                        root,
                        suites,
                        typed,
                        procs_side,
                        &chans.procs_relay,
                        inbox,
                        &chans.done,
                        heap,
                    ).map_err(|never| match never {})
                },
            ) {
                Ok(task) => with alloc = heap.alloc() { tasks.push(task) },
                Err(_) => break,
            }
        }

        let worker_count = tasks.len();
        if worker_count == 0 {
            channels.close();
            return Err(MultiSuiteError::NoWorkers { have: scope.workers() });
        }

        // The relay counts speculative asks against its lifetime demand limit.
        // When speculation is possible, share the first half, then reserve the
        // entire original budget for demand.
        let asks = if worker_count > 1 { config.most_asks.saturating_mul(2) } else { config.most_asks };
        let opts = code_relay::Options {
            alloc: shared,
            hash_seed: config.hash_seed,
            children: config.children,
            workers: worker_count,
            asks,
            deadline: Time(u64::MAX),
            code_wait: u64::try_from(config.code_wait.as_nanos()).unwrap_or(u64::MAX),
            most_bytes: config.most_kept,
        };
        let relay = match PoolRelay::new(Time(clock.now_ns()), opts) {
            Ok(relay) => relay,
            Err(err) => {
                channels.close();
                let ending = cx.until(clock.deadline_after(INTERACTIVE_HAND_WAIT));
                if let Err(join) = join_workers(&mut tasks, &ending) {
                    report_join(&ending, "code_pool: multi-suite cleanup failed after relay initialization error", &join);
                }
                return Err(MultiSuiteError::Relay(err));
            }
        };
        let children = with alloc = heap.alloc() {
            let mut slots = Scratch::with_capacity(config.children);
            slots.resize(config.children, SuiteSlot::Fresh);
            slots
        };

        Ok(MultiSuitePool {
            cx,
            clock,
            hand_wait,
            procs,
            worker_count,
            busy: Cell::new(0),
            asks_above_reserve: Cell::new(asks - config.most_asks),
            channels,
            relay: RefCell::new(relay),
            entry_suite: RefCell::new(SMap::new_in(shared)),
            children: RefCell::new(children),
            fault: Cell::new(None),
            tasks,
        })
    }
}

#[cfg(test)]
mod tests {
    use blaze_own::testing::heap;
    use blaze_run::first_call::Symbol as RunSymbol;
    use blaze_run::jit_sched::{JitEffect, JitEvent, JitScheduler, JobClass, RunId, Waiter};
    use blaze_run::{Nanos, ThreadId};
    use blaze_typeck::ItemKey;

    use super::{
        Affinity, Arc, Arena, AtomicBool, CachePadded, CachedLirChannels, CachedLirTierDriver,
        CachedLirWork, Child, CompileRequest, Cx, Duration, JitConfig, JitWorkerId,
        MAX_WORKERS, NonZeroUsize, Ordering, PoolClock, PoolRelay, Procs, RecvError, RelayError,
        SharedLazyFrontHandle, SuiteSlot, TierAdmission, TierUpWorkerId, TieredJitDriver,
        TieredJitError, Time, Vec, WALK_END_WAIT, WakePipe, WorkerSource, code_relay, pool_queue,
        run_cached_lir_worker_loop,
    };

    #[test]
    fn multi_suite_claims_fresh_slots_and_exits_each_incarnation_once() {
        const COUNT: usize = 128;
        let now = Time(0);
        let mut relay = PoolRelay::<(), ()>::new(now, code_relay::Options {
            alloc: heap().shared(),
            hash_seed: 1,
            children: COUNT,
            workers: 1,
            asks: COUNT,
            deadline: Time(100),
            code_wait: 10,
            most_bytes: 1024,
        }).expect("suite relay");
        let mut slots = [SuiteSlot::Fresh; COUNT];
        for (index, slot) in slots.iter_mut().enumerate() {
            let child = Child(index);
            slot.claim(child, || panic!("fresh child reopened")).expect("first claim");
            assert_eq!(
                slot.claim(child, || panic!("duplicate claim reached relay")),
                Err(RelayError::ChildAlreadyLive(child)),
            );
        }
        for (index, slot) in slots.iter_mut().enumerate().rev() {
            let child = Child(index);
            slot.exit(child, || relay.exited(now, child)).expect("real exit");
            assert_eq!(
                slot.exit(child, || panic!("duplicate exit reached relay")),
                Err(RelayError::ExitedChild(child)),
            );
        }
        assert!(relay.next_wait().is_none());
        let child = Child(COUNT / 2);
        let slot = &mut slots[child.0];
        slot.claim(child, || relay.reopen(now, child)).expect("reuse");
        assert!(relay.next_wait().is_some());
        relay.ask(now, child, None, Affinity(0), ()).expect("private ask");
        let (worker, _, ()) = relay.job().expect("dispatched ask");
        assert!(relay.asking(child));
        slot.exit(child, || relay.exited(now, child)).expect("reused child exit");
        assert!(!relay.asking(child));
        slot.claim(child, || relay.reopen(now, child)).expect("reuse before reply");
        relay.refused(now, worker, ()).expect("old worker reply");
        assert!(!relay.ready(child));
        slot.exit(child, || relay.exited(now, child)).expect("last exit");
        assert!(relay.next_wait().is_none());
    }

    #[cfg(unix)]
    #[test]
    fn guest_exit_cancels_queued_cached_lir_without_closing_replies() {
        let io: bstd::io::Io = bstd::test::native("/tmp".as_ref()).expect("test world");
        io.with_test_workers(core::num::NonZeroU32::MIN, |cx| {
            let shared = heap().shared();
            let arena = Arena::new(bstd::mem::Tag::Other);
            let mut inboxes = Vec::new_in(shared);
            inboxes.push(pool_queue("cached ticket", NonZeroUsize::MIN, shared));
            let channels = CachedLirChannels {
                inboxes,
                done: pool_queue("cached reply", NonZeroUsize::MIN, shared),
                wake: Arc::new_in(WakePipe::new().expect("wake pipe"), shared),
                stop: CachePadded::new(AtomicBool::new(false)),
            };
            let jobs = &channels.inboxes[0];
            let job = CachedLirWork {
                slot: blaze_launch::Slot(7), symbol: [1; 32], base_key: [2; 32], blzlir_bytes: &[],
            };
            assert!(jobs.try_send(job).is_ok());
            channels.request_stop();
            assert!(channels.stop.load(Ordering::Acquire));
            let machine = crate::own_process::portable_opt_machine(blaze_emit::Isa {
                arch: blaze_emit::Arch::Arm64, os: blaze_emit::Os::MacOs, lse: true,
            });
            run_cached_lir_worker_loop(
                TierUpWorkerId(0), cx, jobs, &channels.done, None, &channels.stop, &arena, None, machine,
            ).expect("retire queued ticket");
            let reply = channels.done.try_recv().expect("cancellation reply");
            assert_eq!(reply.slot, blaze_launch::Slot(7));
            assert!(reply.cancelled && reply.compiled.is_none());
            assert!(matches!(channels.done.try_recv(), Err(RecvError::Empty { .. })));
        });
    }

    #[test]
    fn eager_split_moves_spare_workers_to_demand_and_queues_hot_jobs_first() {
        let cfg = JitConfig::new(14, 3, Nanos(1_000_000_000));
        assert_eq!(TieredJitDriver::worker_split(cfg, false), (14, 3));
        let (compile, opt) = TieredJitDriver::worker_split(cfg, true);
        assert_eq!((compile, opt), (16, 1));
        assert_eq!(TieredJitDriver::worker_split(JitConfig::new(1, 0, Nanos(1)), true), (1, 0));
        assert_eq!(
            TieredJitDriver::worker_split(JitConfig::new(256, 3, Nanos(1)), true),
            (MAX_WORKERS - 1, 1)
        );

        let alloc = heap().alloc();
        let mut actual = cfg;
        actual.compile_workers = u32::try_from(compile).expect("worker count fits u32");
        actual.tier_up_workers = u32::try_from(opt).expect("worker count fits u32");
        let mut sched = JitScheduler::new(actual, alloc).expect("scheduler");
        let mut effects = Vec::new_in(alloc);
        let run = RunId(0);
        for (id, proactive, priority) in [(1u8, true, 500), (2, true, 900), (3, false, 64), (4, false, 128)] {
            sched.step(
                JitEvent::RequestTierUp {
                    run,
                    slot: blaze_run::SlotId(u32::from(id)),
                    symbol: RunSymbol([id; 32]),
                    priority,
                    proactive,
                    now: Nanos(u64::from(id)),
                },
                &mut effects,
            ).expect("tier-up event");
        }
        assert_eq!(effects.len(), 1);
        effects.clear();
        sched.step(
            JitEvent::TierUpFinished {
                worker: TierUpWorkerId(0),
                run,
                symbol: RunSymbol([1; 32]),
                ok: false,
                now: Nanos(5),
            },
            &mut effects,
        ).expect("tier-up event");
        assert!(matches!(
            effects.as_slice(),
            [JitEffect::DispatchTierUp { symbol, .. }] if *symbol == RunSymbol([4; 32])
        ));
    }

    #[test]
    fn demand_blocks_both_opt_paths_until_the_last_completion() {
        let shared = heap().shared();
        let cache = crate::code_pool::body_cache::BlzlirBodyCache::new_in(shared);
        let cached = TierAdmission::for_pool(Some(&cache), shared);
        let full = TierAdmission::for_pool(Some(&cache), shared);
        // A demand arriving during opt starts immediately. Explore both orders
        // of completion for the running optimizer and the first compile.
        for opt_first in [false, true] {
            assert!(cached.dispatch_opt(false, || Ok(())).expect("admission decision"));
            assert!(!full.dispatch_opt(true, || panic!("second optimizer")).expect("admission decision"));
            full.compile_started();
            full.compile_started();
            if opt_first {
                cached.opt_finished();
                full.compile_finished();
            } else {
                full.compile_finished();
                cached.opt_finished();
            }
            assert!(!cached.dispatch_opt(false, || panic!("cached opt overtook demand")).expect("admission decision"));
            assert!(!full.dispatch_opt(true, || panic!("lowering overtook demand")).expect("admission decision"));
            full.compile_finished();
            assert!(full.dispatch_opt(true, || Ok(())).expect("admission decision"));
            full.opt_finished();
        }
    }

    #[test]
    fn abandoning_one_pool_releases_only_its_own_admissions() {
        let shared = heap().shared();
        let cache = crate::code_pool::body_cache::BlzlirBodyCache::new_in(shared);
        let cached = TierAdmission::for_pool(Some(&cache), shared);
        let full = TierAdmission::for_pool(Some(&cache), shared);
        let next = TierAdmission::for_pool(Some(&cache), shared);
        assert!(cached.dispatch_opt(false, || Ok(())).expect("admission decision"));
        full.compile_started();
        full.compile_started();
        drop(cached);
        assert!(!next.dispatch_opt(false, || panic!("lost demand")).expect("admission decision"));
        drop(full);
        assert!(next.dispatch_opt(false, || Ok(())).expect("admission decision"));
        next.opt_finished();
    }

    #[test]
    fn threshold_flood_preserves_cached_lir_budget_and_stops_refilling() {
        let gate = TierAdmission::for_pool(None, heap().shared());
        let failed = gate.dispatch_opt(true, || {
            Err(TieredJitError::InvalidTierUpWorker { worker: 1, spawned: 1 })
        });
        assert!(matches!(failed, Err(TieredJitError::InvalidTierUpWorker { .. })));
        let mut admitted = 0;
        for lower in [true, false] {
            for _ in 0..3659 {
                if gate.dispatch_opt(lower, || Ok(())).expect("admission decision") {
                    admitted += 1;
                    gate.opt_finished();
                }
            }
            assert_eq!(admitted, if lower { 8 } else { 32 });
        }
    }

    #[test]
    fn tiered_jit_scheduler_reserves_demand_worker_and_routes_affinity() {
        let alloc = heap().alloc();
        let cfg = JitConfig::new(2, 1, Nanos(10_000_000_000));
        let mut sched = JitScheduler::new(cfg, alloc).expect("scheduler");
        let mut effects = Vec::new_in(alloc);

        // Speculative work may occupy at most 1 of 2 workers (1 reserved for Demand).
        sched
            .step_with_affinity(
                JitEvent::EnqueueSpeculative {
                    run: RunId(0),
                    symbol: RunSymbol([1; 32]),
                    weight: 100,
                    now: Nanos(1),
                },
                Some(99),
                &mut effects,
            )
            .expect("spec 1");
        sched
            .step(
                JitEvent::EnqueueSpeculative {
                    run: RunId(0),
                    symbol: RunSymbol([2; 32]),
                    weight: 50,
                    now: Nanos(2),
                },
                &mut effects,
            )
            .expect("spec 2");
        assert!(matches!(
            effects.as_slice(),
            [JitEffect::DispatchCompile { worker: JitWorkerId(1), class: JobClass::Speculative, .. }]
        ));

        effects.clear();
        sched
            .step_with_affinity(
                JitEvent::DemandTrap {
                    run: RunId(0),
                    symbol: RunSymbol([3; 32]),
                    waiter: Waiter {
                        run: RunId(0),
                        thread: ThreadId(0),
                        slot: None,
                        asked_at: Nanos(3),
                    },
                },
                Some(99),
                &mut effects,
            )
            .expect("demand");
        assert!(matches!(
            effects.as_slice(),
            [JitEffect::DispatchCompile { worker: JitWorkerId(0), class: JobClass::Demand, .. }]
        ));
    }

    #[test]
    fn cached_lir_pool_before_tiered_jit_preserves_exact_compile_worker_ids_and_rejects_out_of_range() {
        use core::num::NonZeroU32;
        use blaze_ids::producer::CodeBuilder;
        use blaze_ladder::body_ids::{LocalEnclosers, Order, RowKind};
        use blaze_ladder::code_records::{Builder, export_machine};
        use blaze_ladder::front2::program::lazy::SharedLazyFront;
        use blaze_ladder::front2::source::{Load, LoadedExpansion, Log, Records};
        use blaze_ladder::run::make_one::{NamesRecords, SecondCheck};
        use blaze_ladder::run::special::MakerStart;
        use blaze_ladder::run::OverflowChecks;
        use blaze_mem::Frame;
        use blaze_run::SlotId;
        use crate::code_pool::worker::{WorkerEpochParts, WorkerInitError};

        struct StubLoad;
        impl<'n> Load<'n> for StubLoad {
            fn names(&self, _krate: usize) -> Option<&'n [u8]> { None }
            fn items(&self, _krate: usize) -> Option<&'n [u8]> { None }
            fn file(&self, _krate: usize, _path: blaze_scope::package_path::PackagePath<'_>) -> Option<&'n str> { None }
            fn expansion(&self, _krate: usize, _call: blaze_id::ItemKey) -> Option<LoadedExpansion<'n>> { None }
        }

        struct StubSource {
            builder: Builder,
        }
        impl WorkerSource for StubSource {
            type Grant = ();
            type Typing<'w> = SecondCheck where Self: 'w;
            type PendingBatch = ();

            fn open_epoch<'w>(
                &'w self,
                _worker: usize,
                _wcx: &'w Cx,
                frame: &'w Frame,
                _shared_front: &SharedLazyFrontHandle,
                _procs: Procs<'w>,
            ) -> Result<WorkerEpochParts<'w, Self::Typing<'w>>, WorkerInitError> {
                let alloc = frame.alloc(blaze_own::Erased::new(frame)).handle();
                let load: &'w StubLoad = frame.alloc(StubLoad);
                let log: &'w Log<'w> = frame.alloc(Log::new(&[], alloc));
                let records: &'w Records<'w> = frame.alloc(Records::new(&[], load, log, frame, alloc));
                Ok(WorkerEpochParts {
                    names: NamesRecords {
                        records,
                        frame,
                        lang_crates: &[],
                        body_sources: None,
                        impl_shelf: None,
                    },
                    typing: SecondCheck,
                })
            }

            fn builder(&self) -> &Builder { &self.builder }
            fn maker_entry(&self) -> Option<ItemKey> { None }
            fn maker_start(&self) -> MakerStart { MakerStart::ByRule }

        }

        let heap = heap();
        let alloc = heap.alloc();
        let shared = heap.shared();
        let isa = blaze_emit::Isa { arch: blaze_emit::Arch::Arm64, os: blaze_emit::Os::MacOs, lse: true };
        let machine = export_machine(isa);
        let tier_arena = Arena::new(bstd::mem::Tag::Other);
        let cache = crate::code_pool::body_cache::BlzlirBodyCache::new_in(shared);
        let builder = match crate::run_parent::builder_for(
            "2024",
            OverflowChecks::On,
            blaze_ladder::run::Panic::Abort,
            blaze_ids::producer::Producers::for_tests(b"tiered worker id test").get::<CodeBuilder>(),
            isa,
        ) {
            Ok(b) => b,
            Err(err) => panic!("builder: {err}"),
        };
        let source = StubSource { builder };
        let shared_front: SharedLazyFrontHandle =
            std::sync::Arc::new_in(SharedLazyFront::new_in(shared), shared);

        let io: bstd::io::Io = bstd::test::native("/tmp".as_ref()).expect("native world over /tmp");
        let workers = NonZeroU32::new(6).expect("six workers");
        io.with_test_workers(workers, |cx| {
            let clock = match io.need_clock() {
                Ok(c) => c,
                Err(err) => panic!("clock: {err:?}"),
            };
            let pool_clock = PoolClock::Bstd(&clock);
            let scope = cx.scope();
            // Need at least 1 coordinator + 2 Tier-0 + 1 Tier-1 = 4 workers; adapt to host cap.
            let avail = scope.workers();
            if avail < 4 {
                if let Err(err) = scope.join(cx) {
                    panic!("scope join: {err:?}");
                }
                return;
            }
            let tier_up_want = 1u32;
            let compile_want = (avail - 1 - tier_up_want).min(4);
            scope.narrow_workers(
                NonZeroU32::MIN.saturating_add(compile_want + tier_up_want),
                bstd::task::Class::Foreground,
            );

            let wake = Arc::new_in(WakePipe::new().expect("wake"), shared);
            // 1. Spawn `CachedLirTierPool` FIRST (warm boot proactive PGO path).
            let cached = CachedLirTierDriver::start(
                cx,
                &scope,
                pool_clock,
                bstd::int::idx(tier_up_want),
                &tier_arena,
                Some(&cache),
                machine,
                Arc::clone(&wake),
                heap,
            )
            .expect("start cached lir pool");
            assert_eq!(cached.workers(), bstd::int::idx(tier_up_want));

            // Out-of-range Tier-1 worker MUST error loudly instead of silently wrapping with `%`.
            let bad_tier = cached.dispatch(
                TierUpWorkerId(tier_up_want),
                CachedLirWork {
                    slot: blaze_launch::Slot(1),
                    symbol: [0x11; 32],
                    base_key: [0x22; 32],
                    blzlir_bytes: &[],
                },
            );
            assert!(
                matches!(
                    bad_tier,
                    Err(TieredJitError::InvalidTierUpWorker { worker, spawned })
                        if worker == tier_up_want && spawned == bstd::int::idx(tier_up_want)
                ),
                "expected InvalidTierUpWorker, got {bad_tier:?}"
            );

            // 2. Spawn `TieredJitPool` AFTER `CachedLirTierPool` with `tier_up_workers = 0` and
            //    exact immutable `compile_workers = compile_want` (matching `JitScheduler`).
            let sched_cfg = JitConfig::new(compile_want, tier_up_want, Nanos(180_000_000_000));
            let mut pool_cfg = sched_cfg;
            pool_cfg.tier_up_workers = 0;
            let pool = TieredJitDriver::start(
                cx,
                &scope,
                pool_clock,
                &source,
                &shared_front,
                Procs::None,
                pool_cfg,
                &tier_arena,
                Some(&cache),
                machine,
                false,
                Some(wake),
                heap,
            )
            .expect("start tiered jit pool");
            assert_eq!(
                pool.compile_workers(),
                bstd::int::idx(sched_cfg.compile_workers),
                "Tier-0 worker count must match JitScheduler exactly even after CachedLirTierPool started"
            );

            let make_req = |sym: [u8; 32]| CompileRequest {
                row: 0,
                symbol: sym,
                order: Order { tabled: ItemKey(u128::from(sym[0])), kind: RowKind::Instance, checked_body_digest: None },
                proof: (),
                name: Vec::new_in(shared),
                enclosers: LocalEnclosers::default(),
                lir_key_spec: None,
                verify: crate::code_pool::worker::WorkerVerify::CacheMiss,
                code_flight: None,
            };

            // Out-of-range Tier-0 worker MUST error loudly instead of silently wrapping with `%`.
            let bad_compile = pool.dispatch_compile(JitWorkerId(compile_want), make_req([0xEE; 32]));
            assert!(
                matches!(
                    bad_compile,
                    Err(TieredJitError::InvalidCompileWorker { worker, spawned })
                        if worker == compile_want && spawned == bstd::int::idx(compile_want)
                ),
                "expected InvalidCompileWorker, got {bad_compile:?}"
            );

            // 3. Drive `JitScheduler` with affinity landing on the HIGHEST worker ID
            //    `JitWorkerId(compile_want - 1)` and prove it completes cleanly with 0
            //    `CompileWorkerIdle` / `CompileWorkerMismatch` errors!
            let mut sched = JitScheduler::new(sched_cfg, alloc).expect("scheduler");
            let mut effects = Vec::new_in(alloc);
            let run = RunId(0);
            let sym = [0x42u8; 32];
            let waiter = Waiter { run, thread: ThreadId(1), slot: Some(SlotId(3)), asked_at: Nanos(1) };
            let highest = compile_want - 1;
            sched
                .step_with_affinity(
                    JitEvent::DemandTrap { run, symbol: RunSymbol(sym), waiter },
                    Some(u64::from(highest)),
                    &mut effects,
                )
                .expect("demand trap");
            assert_eq!(
                effects.as_slice(),
                &[JitEffect::DispatchCompile {
                    worker: JitWorkerId(highest),
                    run,
                    symbol: RunSymbol(sym),
                    class: JobClass::Demand,
                }]
            );
            pool.dispatch_compile(JitWorkerId(highest), make_req(sym)).expect("dispatch highest worker");
            let background = CachedLirWork {
                slot: blaze_launch::Slot(1),
                symbol: [0x11; 32],
                base_key: [0x22; 32],
                blzlir_bytes: &[],
            };
            assert!(!cached.dispatch(TierUpWorkerId(0), background).expect("demand has priority"));

            // Wait boundedly for completion from worker `highest` (60 s allows cold JIT
            // compilation of the worker loop itself when running under `blaze test`).
            let deadline = pool_clock.deadline_after(Duration::from_secs(60));
            let (done_worker, outcome) = loop {
                if let Some(pair) = pool.try_recv_compile() {
                    break pair;
                }
                assert!(!deadline.passed(clock.now().since_start()), "timed out waiting for highest Tier-0 worker");
                std::thread::sleep(Duration::from_millis(2));
            };
            assert_eq!(done_worker, JitWorkerId(highest));
            assert_eq!(outcome.symbol, sym);
            assert!(outcome.result.is_err(), "empty source must refuse the requested item");

            effects.clear();
            sched
                .step(
                    JitEvent::CompileFinished {
                        worker: done_worker,
                        run,
                        symbol: RunSymbol(outcome.symbol),
                        ok: false,
                        now: Nanos(2),
                    },
                    &mut effects,
                )
                .expect("CompileFinished on highest worker must succeed with 0 CompileWorkerIdle errors");
            assert_eq!(
                effects.as_slice(),
                &[JitEffect::FailDemand {
                    run,
                    symbol: RunSymbol(sym),
                    waiter,
                    why: blaze_run::jit_sched::DemandFailWhy::CompileFailed,
                }]
            );

            pool.join_and_drain(WALK_END_WAIT, |_| {}, |_| {}).expect("join pool");
            cached.join_and_drain(WALK_END_WAIT, |_| {}).expect("join cached");
            scope.join(cx).expect("scope join");
        });
    }
}
