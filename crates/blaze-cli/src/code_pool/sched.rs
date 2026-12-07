//! Clean scheduling and pool-driver adapters over `code_pool::worker` (Rules 14, 18, 25, 30):
//!
//! 1. [`BatchWalkDriver`]: drives [`AffinityScheduler`] for batch closure walks (`build/walk` and
//!    `native_module_compile`) with lock-free [`ActiveWorkerSlots`] and [`ProgressReporter`].
//! 2. [`TieredJitDriver`] / [`TieredJitScheduler`] / [`TieredJitPool`]: drives [`JitScheduler`]
//!    with affinity-routed Tier-0 workers and persistent per-epoch Tier-1 opt workers for
//!    `own_process`.
//! 3. [`MultiSuiteDriver`] / [`MultiSuitePool`]: drives [`PoolRelay`] over [`SuiteId`] for both
//!    `test_drive` (test suites) and `test_bins` (`CARGO_BIN_EXE_*` helper binaries) sharing one
//!    worker pool.

use core::cell::{Cell, RefCell};
use core::fmt;
use core::num::NonZeroUsize;
use core::sync::atomic::{AtomicBool, Ordering};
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
use blaze_own::{AVec, Alloc, Arc, Heap, SharedAlloc, String, Vec};
use blaze_run::Nanos;
use blaze_run::jit_sched::{
    JitConfig, JitEffect, JitEvent, JitSchedError, JitScheduler, JitWorkerId, TierUpWorkerId,
};
use blaze_typeck::ItemKey;
use bstd::clock::Clock;
use bstd::cx::Cx;
use bstd::fs::{Dir, ReadWrite};
use bstd::procs::{By, CancelToken, ChannelError, WakePipe};
use bstd::sync::chan::{OwnedChan, RecvError, SendError, owned};
use bstd::task::{Scope, Task, TaskError};

use crate::engine_body_record::SyncTypedFrom;
use crate::engine_status::Label;
use crate::job_texts::Procs;
use crate::code_pool::progress::{ActiveWorkerSlots, ProgressReporter, WalkProgress};
use crate::run_parent::CodeRefusal;
use crate::test_loop::SuiteId;

use super::procs::{PROCS_HAND_WAIT, PoolClock, ProcsRelayError, ProcsSide, WorkerProcsRelay};
use super::worker::{
    CachedLirWork, CompileOutcome, CompileRequest, SuiteDone, SuiteRequest, SuiteSource,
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

/// Deterministic Knuth multiplicative hash mapping an [`ItemKey`] to a worker index in
/// `0..workers` (matching [`AffinityScheduler::home_of`]).
#[inline]
pub(crate) fn item_home_worker(tabled: ItemKey, workers: usize) -> usize {
    let workers = workers.max(1);
    let b = tabled.0.to_le_bytes();
    let lo = u64::from_le_bytes([b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7]]);
    let hi = u64::from_le_bytes([b[8], b[9], b[10], b[11], b[12], b[13], b[14], b[15]]);
    let mixed = (lo ^ hi).wrapping_mul(0x9E37_79B9_7F4A_7C15) >> 32;
    let w = u64::try_from(workers).unwrap_or(1).max(1);
    usize::try_from(mixed % w).unwrap_or(0)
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
        let mut inboxes: Vec<OwnedChan<CompileRequest<S::Grant>, SharedAlloc<'static>>, SharedAlloc<'static>> =
            Vec::with_capacity_in(max_workers, shared);
        for _ in 0..max_workers {
            inboxes.push(owned("blaze code_pool: walk worker inbox", inbox_cap, shared));
        }
        let done_ch =
            owned::<WorkerDone<S::PendingBatch>, _>("blaze code_pool: walk done", done_cap, shared);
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
                            inboxes: &[OwnedChan<CompileRequest<S::Grant>, SharedAlloc<'static>>],
                            host: &H|
             -> Result<(), H::Error> {
                let row = job.row;
                let by = cx.until(pool_clock.deadline_after(config.hand_wait));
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
                    if cx.check().is_err() {
                        return Err(host.infra_error(format_args!(
                            "code_pool walk cancelled while waiting for workers"
                        )));
                    }
                    let slice_cx = cx.until(pool_clock.deadline_after(config.recv_slice));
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
        while !tasks.is_empty() {
            let task = tasks.remove_shift(0);
            let _ = task.join(&ending);
        }
        drop(tasks);
        let _ = scope.join(&ending);
        run_res
    }
}

// ---------------------------------------------------------------------------
// Adapter 2: `TieredJitDriver` (`JitScheduler` + affinity — `own_process`)
// ---------------------------------------------------------------------------

/// Sans-IO adapter coupling [`JitScheduler`] with deterministic `ItemKey` worker affinity.
pub(crate) struct TieredJitScheduler<'a> {
    inner: JitScheduler<'a>,
    config: JitConfig,
}

impl<'a> TieredJitScheduler<'a> {
    pub(crate) fn new(config: JitConfig, alloc: Alloc<'a>) -> Result<Self, JitSchedError> {
        let inner = JitScheduler::new(config, alloc)?;
        Ok(Self { inner, config })
    }

    #[inline]
    pub(crate) fn config(&self) -> JitConfig {
        self.config
    }

    #[inline]
    pub(crate) fn step(
        &mut self,
        event: JitEvent,
        out: &mut AVec<'_, JitEffect>,
    ) -> Result<(), JitSchedError> {
        self.inner.step(event, out)
    }

    #[inline]
    pub(crate) fn has_inflight(&self) -> bool {
        self.inner.has_inflight()
    }

    #[inline]
    pub(crate) fn tier_up_inflight(&self) -> usize {
        self.inner.tier_up_inflight()
    }

    #[inline]
    pub(crate) fn next_deadline(&self) -> Option<Nanos> {
        self.inner.next_deadline()
    }

    /// Preferred Tier-0 worker id for `tabled` (routes sibling monomorphizations to one warm epoch).
    #[inline]
    pub(crate) fn home_compile_worker(&self, tabled: ItemKey) -> JitWorkerId {
        let idx = item_home_worker(tabled, self.config.compile_workers as usize);
        JitWorkerId(u32::try_from(idx).unwrap_or(0))
    }

    /// Preferred Tier-1 opt worker id for `tabled` (`None` if Tier-1 pool is disabled).
    #[inline]
    pub(crate) fn home_tier_up_worker(&self, tabled: ItemKey) -> Option<TierUpWorkerId> {
        if self.config.tier_up_workers == 0 {
            return None;
        }
        let idx = item_home_worker(tabled, self.config.tier_up_workers as usize);
        Some(TierUpWorkerId(u32::try_from(idx).unwrap_or(0)))
    }
}

/// Typed coordinator-side failure of [`TieredJitPool`].
#[derive(Debug)]
pub(crate) enum TieredJitError {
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

struct TieredJitChannels<'t, G, B> {
    compile_inboxes: Vec<OwnedChan<CompileRequest<G>, SharedAlloc<'static>>, SharedAlloc<'static>>,
    compile_done: OwnedChan<WorkerDone<B>, SharedAlloc<'static>>,
    tier_up_inboxes:
        Vec<OwnedChan<TierUpWork<'t, G>, SharedAlloc<'static>>, SharedAlloc<'static>>,
    tier_up_done: OwnedChan<TierUpOutcome<'t>, SharedAlloc<'static>>,
    procs_relay: WorkerProcsRelay,
    wake: Arc<WakePipe, SharedAlloc<'static>>,
    stop: AtomicBool,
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
    compile_spawned: usize,
    tier_up_spawned: usize,
    tasks: Scratch<'static, Task<'s, ()>>,
}

impl<G, B> Drop for TieredJitPool<'_, '_, '_, G, B> {
    fn drop(&mut self) {
        self.channels.close();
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
        let slot = worker.0 as usize;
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
        ch.send(&handing, req).map_err(|err| self.hand_off_err(ch.name(), slot, err))
    }

    /// Non-blockingly receives one completed Tier-0 `(JitWorkerId, CompileOutcome<B>)`.
    pub(crate) fn try_recv_compile(&self) -> Option<(JitWorkerId, CompileOutcome<B>)> {
        self.channels.compile_done.try_recv().ok().map(|done| {
            (JitWorkerId(u32::try_from(done.worker).unwrap_or(0)), done.outcome)
        })
    }

    /// Dispatches one Tier-1 opt [`TierUpWork`] onto persistent worker `worker`.
    /// Returns `Ok(false)` when no Tier-1 workers were spawned.
    pub(crate) fn dispatch_tier_up(
        &self,
        worker: TierUpWorkerId,
        work: TierUpWork<'t, G>,
    ) -> Result<bool, TieredJitError> {
        if self.tier_up_spawned == 0 {
            return Ok(false);
        }
        let slot = worker.0 as usize;
        if slot >= self.tier_up_spawned {
            return Err(TieredJitError::InvalidTierUpWorker {
                worker: worker.0,
                spawned: self.tier_up_spawned,
            });
        }
        let Some(ch) = self.channels.tier_up_inboxes.get(slot) else {
            return Err(TieredJitError::InvalidTierUpWorker {
                worker: worker.0,
                spawned: self.tier_up_spawned,
            });
        };
        let by = self.cx.until(self.clock.deadline_after(self.hand_wait));
        let handing = by.span("blaze code_pool: hand Tier-1 opt request");
        ch.send(&handing, work).map_err(|err| self.hand_off_err(ch.name(), slot, err))?;
        Ok(true)
    }

    /// Non-blockingly receives one completed Tier-1 [`TierUpOutcome`].
    pub(crate) fn try_recv_tier_up(&self) -> Option<TierUpOutcome<'t>> {
        self.channels.tier_up_done.try_recv().ok()
    }

    /// Closes all worker *inboxes* (`compile_inboxes` + `tier_up_inboxes`) while keeping
    /// `tier_up_done` open so already-dispatched Tier-1 opt jobs finish and can be drained
    /// within a bounded post-exit budget (Rule 18).
    pub(crate) fn close_inboxes(&self) {
        for ch in self.channels.compile_inboxes.iter() {
            ch.close();
        }
        for ch in self.channels.tier_up_inboxes.iter() {
            ch.close();
        }
    }

    /// Waits up to `wait` for one completed Tier-1 [`TierUpOutcome`] (Rule 18 bounded).
    /// Returns `Ok(Some(outcome))` on completion, `Ok(None)` if the slice elapsed, or `Err(())`
    /// if `tier_up_done` closed.
    pub(crate) fn recv_tier_up_slice(&self, wait: Duration) -> Result<Option<TierUpOutcome<'t>>, ()> {
        let slice_cx = self.cx.until(self.clock.deadline_after(wait));
        match self.channels.tier_up_done.recv(&slice_cx) {
            Ok(outcome) => Ok(Some(outcome)),
            Err(RecvError::Stopped { .. } | RecvError::Empty { .. }) => Ok(None),
            Err(RecvError::Closed { .. }) => Err(()),
        }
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
        self.channels.request_stop();
        let ending = self.cx.until(self.clock.deadline_after(end_wait));
        let mut first_err: Option<TaskError> = None;
        while let Some(task) = self.tasks.pop() {
            if let Err(err) = task.join(&ending)
                && first_err.is_none()
            {
                first_err = Some(err);
            }
        }
        while let Some(done) = self.try_recv_tier_up() {
            on_tier_up(done);
        }
        while let Some(done) = self.try_recv_compile() {
            on_compile(done);
        }
        self.channels.close();
        let _ = self.channels.drain();
        match first_err {
            Some(err) => Err(err),
            None => Ok(()),
        }
    }

    /// Closes all channels, joins every spawned worker within `end_wait`, and returns the number
    /// of unconsumed messages drained.
    #[allow(dead_code, reason = "kept for pool teardown paths that discard remaining outputs")]
    pub(crate) fn shutdown(mut self, end_wait: Duration) -> Result<usize, TaskError> {
        self.channels.close();
        let ending = self.cx.until(self.clock.deadline_after(end_wait));
        let mut first_err: Option<TaskError> = None;
        while let Some(task) = self.tasks.pop() {
            if let Err(err) = task.join(&ending)
                && first_err.is_none()
            {
                first_err = Some(err);
            }
        }
        let dropped = self.channels.drain();
        match first_err {
            Some(err) => Err(err),
            None => Ok(dropped),
        }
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
        blzlir_cache: Option<&'s super::unified::BlzlirBodyCache>,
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
        let compile_want = (config.compile_workers as usize).clamp(1, MAX_WORKERS);
        let tier_up_want = (config.tier_up_workers as usize).min(MAX_WORKERS);
        let total_slots = compile_want.saturating_add(tier_up_want).max(1);

        let inbox_cap = NonZeroUsize::new(8).unwrap_or(NonZeroUsize::MIN);
        let compile_done_cap =
            NonZeroUsize::new(compile_want.saturating_mul(4).max(16)).unwrap_or(NonZeroUsize::MIN);
        let tier_done_cap = NonZeroUsize::new(tier_up_want.saturating_mul(4).max(16))
            .unwrap_or(NonZeroUsize::MIN);

        let mut compile_inboxes = Vec::with_capacity_in(compile_want, shared);
        for _ in 0..compile_want {
            compile_inboxes.push(owned("blaze code_pool: Tier-0 inbox", inbox_cap, shared));
        }
        let mut tier_up_inboxes = Vec::with_capacity_in(tier_up_want, shared);
        for _ in 0..tier_up_want {
            tier_up_inboxes.push(owned("blaze code_pool: Tier-1 opt inbox", inbox_cap, shared));
        }
        let wake = match wake_override {
            Some(w) => w,
            None => Arc::new_in(WakePipe::new().map_err(TieredJitError::WakePipe)?, shared),
        };
        let channels = Arc::new_in(
            TieredJitChannels {
                compile_inboxes,
                compile_done: owned("blaze code_pool: Tier-0 done", compile_done_cap, shared),
                tier_up_inboxes,
                tier_up_done: owned("blaze code_pool: Tier-1 opt done", tier_done_cap, shared),
                procs_relay: WorkerProcsRelay::with_wake(total_slots, Some(Arc::clone(&wake)), shared),
                wake,
                stop: AtomicBool::new(false),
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
                let inbox = &chans.compile_inboxes[w];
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
                )
            }) {
                Ok(task) => {
                    with alloc = heap.alloc() { tasks.push(task) };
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
                    let inbox = &chans.tier_up_inboxes[tw];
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
                    )
                },
            ) {
                Ok(task) => {
                    with alloc = heap.alloc() { tasks.push(task) };
                    tier_up_spawned += 1;
                }
                Err(_) => break,
            }
        }

        Ok(TieredJitPool {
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
    inboxes: Vec<OwnedChan<CachedLirWork<'t>, SharedAlloc<'static>>, SharedAlloc<'static>>,
    done: OwnedChan<TierUpOutcome<'t>, SharedAlloc<'static>>,
    wake: Arc<WakePipe, SharedAlloc<'static>>,
    stop: AtomicBool,
}

impl CachedLirChannels<'_> {
    fn request_stop(&self) {
        self.stop.store(true, Ordering::Release);
        for ch in self.inboxes.iter() {
            ch.close();
        }
    }

    fn close(&self) {
        self.stop.store(true, Ordering::Release);
        for ch in self.inboxes.iter() {
            ch.close();
        }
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
    spawned: usize,
    tasks: Scratch<'static, Task<'s, ()>>,
}

impl Drop for CachedLirTierPool<'_, '_> {
    fn drop(&mut self) {
        self.channels.close();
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
        let slot = worker.0 as usize;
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
        })?;
        Ok(true)
    }

    pub(crate) fn try_recv_tier_up(&self) -> Option<TierUpOutcome<'t>> {
        self.channels.done.try_recv().ok()
    }

    pub(crate) fn close_inboxes(&self) {
        for ch in self.channels.inboxes.iter() {
            ch.close();
        }
    }

    pub(crate) fn recv_tier_up_slice(&self, wait: Duration) -> Result<Option<TierUpOutcome<'t>>, ()> {
        let slice_cx = self.cx.until(self.clock.deadline_after(wait));
        match self.channels.done.recv(&slice_cx) {
            Ok(outcome) => Ok(Some(outcome)),
            Err(RecvError::Stopped { .. } | RecvError::Empty { .. }) => Ok(None),
            Err(RecvError::Closed { .. }) => Err(()),
        }
    }

    pub(crate) fn join_and_drain(
        mut self,
        end_wait: Duration,
        mut on_tier_up: impl FnMut(TierUpOutcome<'t>),
    ) -> Result<(), TaskError> {
        self.channels.request_stop();
        let ending = self.cx.until(self.clock.deadline_after(end_wait));
        let mut first_err: Option<TaskError> = None;
        while let Some(task) = self.tasks.pop() {
            if let Err(err) = task.join(&ending)
                && first_err.is_none()
            {
                first_err = Some(err);
            }
        }
        while let Some(done) = self.try_recv_tier_up() {
            on_tier_up(done);
        }
        self.channels.close();
        self.channels.drain();
        match first_err {
            Some(err) => Err(err),
            None => Ok(()),
        }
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
        blzlir_cache: Option<&'s super::unified::BlzlirBodyCache>,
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
            inboxes.push(owned("blaze code_pool: cached-LIR Tier-1 inbox", inbox_cap, shared));
        }
        let channels = Arc::new_in(
            CachedLirChannels {
                inboxes,
                done: owned("blaze code_pool: cached-LIR Tier-1 done", done_cap, shared),
                wake,
                stop: AtomicBool::new(false),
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
                    let inbox = &chans.inboxes[tw];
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
                    )
                },
            ) {
                Ok(task) => {
                    with alloc = heap.alloc() { tasks.push(task) };
                    spawned += 1;
                }
                Err(_) => break,
            }
        }
        Ok(CachedLirTierPool {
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
    inboxes: Vec<OwnedChan<SuiteRequest, SharedAlloc<'static>>, SharedAlloc<'static>>,
    done: OwnedChan<SuiteDone, SharedAlloc<'static>>,
    procs_relay: WorkerProcsRelay,
}

impl MultiSuiteChannels {
    fn new(count: usize, shared: SharedAlloc<'static>) -> Self {
        let cap = count.clamp(1, MAX_WORKERS);
        let cap_nz = NonZeroUsize::new(cap).unwrap_or(NonZeroUsize::MIN);
        let mut inboxes = Vec::with_capacity_in(cap, shared);
        for _ in 0..cap {
            inboxes.push(owned("blaze code_pool: suite worker inbox", NonZeroUsize::MIN, shared));
        }
        Self {
            inboxes,
            done: owned("blaze code_pool: suite workers done", cap_nz, shared),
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
    channels: Arc<MultiSuiteChannels, SharedAlloc<'static>>,
    relay: RefCell<PoolRelay<'static, SuiteRequest, CodeRefusal>>,
    entry_suite: RefCell<SMap<'static, EngineCodeKey, SuiteId>>,
    child_key: RefCell<Scratch<'static, Option<EngineCodeKey>>>,
    fault: Cell<Option<RelayError>>,
    tasks: Scratch<'static, Task<'s, ()>>,
}

impl Drop for MultiSuitePool<'_, '_> {
    fn drop(&mut self) {
        self.channels.close();
    }
}

impl<'s, 'n> MultiSuitePool<'s, 'n> {
    #[inline]
    pub(crate) fn worker_count(&self) -> usize {
        self.worker_count
    }

    #[inline]
    fn now_time(&self) -> Time {
        Time(self.clock.now_ns())
    }

    /// Non-blockingly pumps worker proc-macro runner asks, completed entries, relay deadlines, and
    /// queued dispatches. Returns `true` if at least one finished entry was drained.
    pub(crate) fn pump(&self) -> Result<bool, MultiSuiteError> {
        if let Some(fault) = self.fault.take() {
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
            match result {
                Ok(bytes) => relay.made(now, worker, bytes),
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
        if let Some(fault) = self.fault.take() {
            return Err(MultiSuiteError::Relay(fault));
        }
        let engine_key = key.map(|k| EngineCodeKey(k.0));
        let suite = job.suite;
        self.relay
            .borrow_mut()
            .ask(self.now_time(), child, engine_key, Affinity(suite.0), job)
            .map_err(MultiSuiteError::Relay)?;
        if let Some(slot) = self.child_key.borrow_mut().get_mut(child.0) {
            *slot = engine_key;
        }
        if let Some(ek) = engine_key {
            self.entry_suite.borrow_mut().entry(ek).or_insert(suite);
        }
        let _ = self.pump()?;
        Ok(())
    }

    /// Consumes `child`'s ready answer (if any), passing its producing `SuiteId` for keyed entries.
    pub(crate) fn answer<R>(
        &self,
        child: Child,
        with: impl FnOnce(Option<SuiteId>, Reply<'_, CodeRefusal>) -> R,
    ) -> Result<Option<R>, MultiSuiteError> {
        if let Some(fault) = self.fault.take() {
            return Err(MultiSuiteError::Relay(fault));
        }
        let producer = self
            .child_key
            .borrow()
            .get(child.0)
            .copied()
            .flatten()
            .and_then(|key| self.entry_suite.borrow().get(&key).copied());
        let answered = self
            .relay
            .borrow_mut()
            .answer(child, |reply| with(producer, reply))
            .map_err(MultiSuiteError::Relay)?;
        if answered.is_some()
            && let Some(slot) = self.child_key.borrow_mut().get_mut(child.0)
        {
            *slot = None;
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
        if let Some(fault) = self.fault.take() {
            return Err(MultiSuiteError::Relay(fault));
        }
        self.relay
            .borrow_mut()
            .reopen(self.now_time(), child)
            .map_err(MultiSuiteError::Relay)?;
        Ok(SuiteAsker { pool: self, child })
    }

    /// Closes all channels, joins every spawned worker within `end_wait`, and returns the number
    /// of unconsumed replies drained.
    pub(crate) fn shutdown(mut self, end_wait: Duration) -> Result<usize, TaskError> {
        self.channels.close();
        let ending = self.cx.until(self.clock.deadline_after(end_wait));
        let mut first_err: Option<TaskError> = None;
        while let Some(task) = self.tasks.pop() {
            if let Err(err) = task.join(&ending)
                && first_err.is_none()
            {
                first_err = Some(err);
            }
        }
        let dropped = self.channels.drain();
        match first_err {
            Some(err) => Err(err),
            None => Ok(dropped),
        }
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
        if let Some(slot) = self.pool.child_key.borrow_mut().get_mut(self.child.0) {
            *slot = None;
        }
        if let Err(fault) = self.pool.relay.borrow_mut().exited(self.pool.now_time(), self.child)
            && self.pool.fault.get().is_none()
        {
            self.pool.fault.set(Some(fault));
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
                    let inbox = &chans.inboxes[w];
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
                    )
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

        let opts = code_relay::Options {
            alloc: shared,
            hash_seed: config.hash_seed,
            children: config.children,
            workers: worker_count,
            asks: config.most_asks,
            deadline: Time(u64::MAX),
            code_wait: u64::try_from(config.code_wait.as_nanos()).unwrap_or(u64::MAX),
            most_bytes: config.most_kept,
        };
        let start_time = Time(clock.now_ns());
        let mut relay = match PoolRelay::new(start_time, opts) {
            Ok(relay) => relay,
            Err(err) => {
                channels.close();
                let ending = cx.until(clock.deadline_after(INTERACTIVE_HAND_WAIT));
                while !tasks.is_empty() {
                    let task = tasks.remove_shift(0);
                    let _ = task.join(&ending);
                }
                return Err(MultiSuiteError::Relay(err));
            }
        };
        // Every child slot starts idle (`End::Exited`) and is explicitly opened via `SuiteAsker`
        // (`Relay::reopen`) on spawn and closed via `Relay::exited` on drop. Both one-shot test
        // rows and bounded reused `test_bins` helper-binary slots share this one checked lifecycle.
        for c in 0..config.children {
            if let Err(err) = relay.exited(start_time, Child(c)) {
                channels.close();
                let ending = cx.until(clock.deadline_after(INTERACTIVE_HAND_WAIT));
                while !tasks.is_empty() {
                    let task = tasks.remove_shift(0);
                    let _ = task.join(&ending);
                }
                return Err(MultiSuiteError::Relay(err));
            }
        }
        let child_key = with alloc = heap.alloc() {
            let mut keys = Scratch::with_capacity(config.children);
            keys.resize(config.children, None);
            keys
        };

        Ok(MultiSuitePool {
            cx,
            clock,
            hand_wait,
            procs,
            worker_count,
            channels,
            relay: RefCell::new(relay),
            entry_suite: RefCell::new(SMap::new_in(shared)),
            child_key: RefCell::new(child_key),
            fault: Cell::new(None),
            tasks,
        })
    }
}

#[cfg(test)]
mod tests {
    use blaze_own::testing::heap;
    use blaze_run::first_call::Symbol as RunSymbol;
    use blaze_run::jit_sched::{JobClass, RunId, Waiter};
    use blaze_run::ThreadId;

    use super::*;

    #[test]
    fn item_home_worker_is_deterministic_and_bounded() {
        let key = ItemKey(0xDEAD_BEEF_CAFE_BABE_1234_5678_9ABC_DEF0);
        let h1 = item_home_worker(key, 8);
        let h2 = item_home_worker(key, 8);
        assert_eq!(h1, h2);
        assert!(h1 < 8);
        assert_eq!(item_home_worker(key, 0), 0);
    }

    #[test]
    fn tiered_jit_scheduler_reserves_demand_worker_and_routes_affinity() {
        let alloc = heap().alloc();
        let cfg = JitConfig::new(2, 1, Nanos(10_000_000_000));
        let mut sched = TieredJitScheduler::new(cfg, alloc).expect("scheduler");
        let mut effects: AVec<'_, JitEffect> = Vec::new_in(alloc);

        // Speculative work may occupy at most 1 of 2 workers (1 reserved for Demand).
        sched
            .step(
                JitEvent::EnqueueSpeculative {
                    run: RunId(0),
                    symbol: RunSymbol([1; 32]),
                    weight: 100,
                    now: Nanos(1),
                },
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
        let spec_dispatched = effects
            .iter()
            .filter(|e| matches!(e, JitEffect::DispatchCompile { class: JobClass::Speculative, .. }))
            .count();
        assert_eq!(spec_dispatched, 1, "one worker must stay reserved for Demand");

        effects.clear();
        sched
            .step(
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
                &mut effects,
            )
            .expect("demand");
        assert!(
            effects
                .iter()
                .any(|e| matches!(e, JitEffect::DispatchCompile { class: JobClass::Demand, .. })),
            "reserved worker dispatches Demand immediately"
        );
        assert!(sched.home_compile_worker(ItemKey(99)).0 < 2);
        assert_eq!(sched.home_tier_up_worker(ItemKey(99)), Some(TierUpWorkerId(0)));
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
        use crate::code_pool::unified::{UnifiedMakeOutcome, UnifiedScratch};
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

            fn try_make_unified<'w>(
                &'w self,
                _shared_front: &SharedLazyFrontHandle,
                _records: &'w Records<'w>,
                _tabled: ItemKey,
                _name: &[u8],
                entry: &mut AVec<'_, u8>,
                _scratch: &mut UnifiedScratch,
            ) -> UnifiedMakeOutcome {
                entry.extend_from_slice(b"stub-entry");
                UnifiedMakeOutcome::Made { captured_lir: None }
            }
        }

        let heap = heap();
        let alloc = heap.alloc();
        let shared = heap.shared();
        let isa = blaze_emit::Isa { arch: blaze_emit::Arch::Arm64, os: blaze_emit::Os::MacOs, lse: true };
        let machine = export_machine(isa);
        let tier_arena = Arena::new(bstd::mem::Tag::Other);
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
                tier_up_want as usize,
                &tier_arena,
                None,
                machine,
                Arc::clone(&wake),
                heap,
            )
            .expect("start cached lir pool");
            assert_eq!(cached.workers(), tier_up_want as usize);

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
                        if worker == tier_up_want && spawned == tier_up_want as usize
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
                None,
                machine,
                false,
                Some(wake),
                heap,
            )
            .expect("start tiered jit pool");
            assert_eq!(
                pool.compile_workers(),
                sched_cfg.compile_workers as usize,
                "Tier-0 worker count must match JitScheduler exactly even after CachedLirTierPool started"
            );

            let make_req = |sym: [u8; 32]| CompileRequest {
                row: 0,
                symbol: sym,
                order: Order { tabled: ItemKey(u128::from(sym[0])), kind: RowKind::Instance },
                proof: (),
                name: Vec::new_in(shared),
                enclosers: LocalEnclosers::default(),
                lir_key_spec: None,
                verify_candidate: None,
            };

            // Out-of-range Tier-0 worker MUST error loudly instead of silently wrapping with `%`.
            let bad_compile = pool.dispatch_compile(JitWorkerId(compile_want), make_req([0xEE; 32]));
            assert!(
                matches!(
                    bad_compile,
                    Err(TieredJitError::InvalidCompileWorker { worker, spawned })
                        if worker == compile_want && spawned == compile_want as usize
                ),
                "expected InvalidCompileWorker, got {bad_compile:?}"
            );

            // 3. Drive `JitScheduler` with affinity landing on the HIGHEST worker ID
            //    `JitWorkerId(compile_want - 1)` and prove it completes cleanly with 0
            //    `CompileWorkerIdle` / `CompileWorkerMismatch` errors!
            let mut sched = JitScheduler::new(sched_cfg, alloc).expect("scheduler");
            let mut effects: AVec<'_, JitEffect> = Vec::new_in(alloc);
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
            assert!(outcome.result.is_ok(), "stub compile must succeed");

            effects.clear();
            sched
                .step(
                    JitEvent::CompileFinished {
                        worker: done_worker,
                        run,
                        symbol: RunSymbol(outcome.symbol),
                        ok: true,
                        now: Nanos(2),
                    },
                    &mut effects,
                )
                .expect("CompileFinished on highest worker must succeed with 0 CompileWorkerIdle errors");
            assert_eq!(
                effects.as_slice(),
                &[
                    JitEffect::SettleDemand { run, symbol: RunSymbol(sym) },
                    JitEffect::WakeWaiter { run, symbol: RunSymbol(sym), waiter },
                ]
            );

            pool.join_and_drain(WALK_END_WAIT, |_| {}, |_| {}).expect("join pool");
            cached.join_and_drain(WALK_END_WAIT, |_| {}).expect("join cached");
            scope.join(cx).expect("scope join");
        });
    }
}
