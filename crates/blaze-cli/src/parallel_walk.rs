//! Unified parallel work-stealing closure driver & lock-free live per-item progress reporter
//! (Rules 14, 18, 20, 30).
//!
//! One home shared by:
//! - `engine_export.rs` native AOT reachability walks (`run_native_walk` + `WalkProgress::Screen`)
//! - `engine_export.rs` `blaze build --target wasm64` (`run_wasm64_closure` + `WalkProgress::Screen`)
//! - `wasm64_compile.rs` proc-macro & `build.rs` self-compilation (`run_wasm64_closure` +
//!   `WalkProgress::Slot`)
//!
//! Scheduling, epoch memory/cache resets, and shared front-end typing live in
//! `blaze_ladder::run::closure`; this module owns the thin bstd worker-pool driver over
//! `bstd::task::Scope::must_overlap`, `work::unwinding` panic isolation (with warm-epoch retry),
//! lock-free 128-byte-padded [`ActiveWorkerSlots`], and zero-alloc [`WalkProgress`] reporting.

use core::fmt::{self, Write as _};
use core::num::NonZeroUsize;
use core::sync::atomic::{AtomicU64, AtomicUsize, Ordering};
use core::time::Duration;

use blaze_core::lock::{Lock, ReadLock, Signal};
use blaze_hash::{FixedState, Map, MapOpts};
use blaze_ladder::body_ids::{DeclaredList, Grant, LocalEnclosers, Make, Order, RowKind};
use blaze_ladder::front2::program::lazy::SharedLazyFrontHandle;
use blaze_ladder::front2::source::{NamesSource as _, Records};
use blaze_ladder::run::closure::{AffinityScheduler, EpochReset, WorkerEpochBudget};
use blaze_ladder::run::make_one::wasm64::{
    Wasm64BuildError, Wasm64Plan, Wasm64WorkItem, Wasm64WorkerOut,
};
use blaze_ladder::run::make_one::{BuiltLir, MakeSizes, Maker, RecordsProgram, Typing};
use blaze_own::{AVec, Alloc, SharedAlloc, String, Vec, VecDeque};
use blaze_screen::{ActiveGroupRef, ActiveItemRef, Activity, MAX_GROUP_ITEMS, RUN_EVERY_MS, Step, Watch, WorkKind};
use blaze_typeck::ItemKey;
use bstd::clock::{Clock, Instant};
use bstd::cx::Cx;
use bstd::mem::Frame;
use bstd::sync::CachePadded;
use bstd::sync::chan::{OwnedChan, RecvError, owned};

use crate::engine_status::{Label, SlotHandle};

/// Maximum concurrent closure workers (bounded per Rule 18).
pub(crate) const MAX_WORKERS: usize = 256;
/// Per-worker bstd task scratch reservation (1 MiB).
pub(crate) const WORKER_SCRATCH: usize = 1 << 20;
/// Per-worker in-flight inbox depth: keeping 2–4 jobs in each worker's private inbox eliminates
/// coordinator round-trip waits while keeping the bulk of queued jobs inside the coordinator's
/// stealable `AffinityScheduler` queues.
pub(crate) const PER_WORKER_IN_FLIGHT: usize = 4;
/// Work-stealing low-water mark per worker.
pub(crate) const STEAL_LOW_WATER: usize = 2;
/// Safety backlog cap per active worker before coordinator pauses frontier admission.
pub(crate) const MAX_QUEUED_PER_WORKER: usize = 8192;
/// Bounded wait for single channel handoff between coordinator and worker (Rule 18).
pub(crate) const HAND_WAIT: Duration = Duration::from_secs(120);
/// Bounded coordinator recv slice so `poll_coordinator` and live progress stay responsive.
pub(crate) const RECV_SLICE: Duration = Duration::from_millis(2);
/// Bounded wait when joining workers at walk completion (Rule 18).
pub(crate) const END_WAIT: Duration = Duration::from_secs(300);

/// One worker's active-item state: `row_plus_one == 0` means idle, `row_plus_one == row + 1`
/// means compiling `row` since `started_ms` (relative to the walk's start instant).
struct WorkerSlotAtomics {
    row_plus_one: AtomicUsize,
    started_ms: AtomicU64,
}

impl WorkerSlotAtomics {
    const fn idle() -> Self {
        Self { row_plus_one: AtomicUsize::new(0), started_ms: AtomicU64::new(0) }
    }
}

/// Lock-free per-worker active-item slots, 128-byte cache-line padded to eliminate false sharing
/// across up to 256 workers.
///
/// When `enabled == false` (unwatched run), [`Self::begin`] and [`Self::end`] return after a
/// single predictable branch with zero atomic writes, zero locks, and zero allocations.
pub(crate) struct ActiveWorkerSlots {
    enabled: bool,
    slots: Vec<CachePadded<WorkerSlotAtomics>, SharedAlloc<'static>>,
}

impl ActiveWorkerSlots {
    pub(crate) fn new_in(workers: usize, enabled: bool, alloc: SharedAlloc<'static>) -> Self {
        let cap = if enabled { workers.min(MAX_WORKERS) } else { 0 };
        let mut slots = Vec::with_capacity_in(cap, alloc);
        for _ in 0..cap {
            slots.push(CachePadded::new(WorkerSlotAtomics::idle()));
        }
        Self { enabled, slots }
    }

    #[inline]
    pub(crate) fn is_enabled(&self) -> bool {
        self.enabled
    }

    #[inline]
    pub(crate) fn begin(&self, worker: usize, row: usize, now_ms: u64) {
        if !self.enabled {
            return;
        }
        if let Some(slot) = self.slots.get(worker) {
            slot.started_ms.store(now_ms, Ordering::Relaxed);
            slot.row_plus_one.store(row.saturating_add(1), Ordering::Release);
        }
    }

    #[inline]
    pub(crate) fn end(&self, worker: usize) {
        if !self.enabled {
            return;
        }
        if let Some(slot) = self.slots.get(worker) {
            slot.row_plus_one.store(0, Ordering::Release);
        }
    }

    /// Samples up to [`MAX_GROUP_ITEMS`] slowest currently active `(row, elapsed_ms)` entries
    /// (descending by `elapsed_ms`, ties broken deterministically by lowest worker index) plus
    /// the total count of active slots.
    pub(crate) fn sample_top(&self, now_ms: u64) -> ([Option<(usize, u64)>; MAX_GROUP_ITEMS], usize) {
        let mut top: [Option<(usize, u64)>; MAX_GROUP_ITEMS] = [None; MAX_GROUP_ITEMS];
        if !self.enabled {
            return (top, 0);
        }
        let mut active = 0usize;
        for slot in self.slots.iter() {
            let raw = slot.row_plus_one.load(Ordering::Acquire);
            if raw == 0 {
                continue;
            }
            let row = raw - 1;
            let started = slot.started_ms.load(Ordering::Relaxed);
            let elapsed = now_ms.saturating_sub(started);
            active = active.saturating_add(1);
            if let Some(at) = top.iter().position(|existing| existing.is_none_or(|(_, e)| elapsed > e)) {
                top.copy_within(at..MAX_GROUP_ITEMS - 1, at + 1);
                if let Some(cell) = top.get_mut(at) {
                    *cell = Some((row, elapsed));
                }
            }
        }
        (top, active)
    }
}

/// Unified live progress sink for any closure walk (native AOT, `--target wasm64`, proc-macro,
/// `build.rs`).
pub(crate) enum WalkProgress<'a> {
    /// Unwatched: zero atomics, zero formatting, zero locks.
    None,
    /// Updates one `Board` slot in place (`<prefix> · <phase> <done>/<total> · <slowest_item>`).
    /// Used by `wasm64_compile.rs` (`proc-macro` and `build.rs` inside `engine_scripts.rs`).
    Slot {
        handle: SlotHandle<'a>,
        prefix: &'a str,
        phase: &'static str,
    },
    /// Emits multi-item [`Step::Activity`] snapshots to [`Watch`] (up to 3 active items with
    /// per-item `elapsed_ms`, `+N` extra, `(done, total)` progress bar, active worker count).
    /// Used by `engine_export.rs` (`blaze build --release` / `--standalone` / `--target wasm64`).
    Screen {
        watch: &'a dyn Watch,
        verb: &'static str,
        hint: &'static str,
        bin: &'a str,
    },
}

impl WalkProgress<'_> {
    #[inline]
    pub(crate) fn is_active(&self) -> bool {
        match self {
            WalkProgress::None => false,
            WalkProgress::Slot { handle, .. } => handle.is_watched(),
            WalkProgress::Screen { watch, .. } => watch.paths(),
        }
    }
}

/// Formats `<prefix> · <phase> <done>/<total>[ · <active_item>]` into a stack [`Label`] with zero
/// heap allocation.
pub(crate) fn format_slot_label(
    prefix: &str,
    phase: &str,
    done: usize,
    total: usize,
    active_item: Option<&str>,
) -> Label {
    let mut label = Label::EMPTY;
    match active_item.filter(|s| !s.is_empty()) {
        Some(item) => {
            let _ = write!(label, "{prefix} · {phase} {done}/{total} · {item}");
        }
        None => {
            let _ = write!(label, "{prefix} · {phase} {done}/{total}");
        }
    }
    label
}

/// Writes a concise item path into `out` while preferring to keep the leaf `name` intact within
/// `max_bytes` (zero heap allocation).
pub(crate) fn write_short_path(mod_path: Option<&str>, name: Option<&str>, max_bytes: usize, out: &mut Label) {
    let m = mod_path.filter(|s| !s.is_empty());
    let n = name.filter(|s| !s.is_empty());
    match (m, n) {
        (Some(m), Some(n)) => {
            if m.len().saturating_add(2).saturating_add(n.len()) <= max_bytes {
                let _ = write!(out, "{m}::{n}");
            } else if let Some(last) = m.rsplit("::").next()
                && !last.is_empty()
                && last.len().saturating_add(2).saturating_add(n.len()) <= max_bytes
            {
                let _ = write!(out, "{last}::{n}");
            } else {
                let _ = out.write_str(n);
            }
        }
        (None, Some(n)) => {
            let _ = out.write_str(n);
        }
        (Some(m), None) => {
            if m.len() <= max_bytes {
                let _ = out.write_str(m);
            } else if let Some(last) = m.rsplit("::").next() {
                let _ = out.write_str(last);
            } else {
                let _ = out.write_str(m);
            }
        }
        (None, None) => {}
    }
}

/// Zero-alloc short item name lookup for live progress formatting from `Records`.
pub(crate) fn format_item_short_label<'n>(
    records: &'n Records<'n>,
    tabled: ItemKey,
    max_bytes: usize,
    out: &mut Label,
) {
    let Some(lib) = records.key_beginning(tabled.0.to_be_bytes()) else {
        return;
    };
    let name = records.name_of(lib);
    let mod_path = records.home_of(lib).and_then(|m| records.module_path(m));
    write_short_path(mod_path, name, max_bytes, out);
}

/// Throttled coordinator-side live progress reporter (emits at most every [`RUN_EVERY_MS`] ms).
pub(crate) struct ProgressReporter<'a> {
    progress: WalkProgress<'a>,
    started: Instant,
    last_emit_ms: Option<u64>,
}

impl<'a> ProgressReporter<'a> {
    pub(crate) fn new(progress: WalkProgress<'a>, clock: &Clock) -> Self {
        Self { progress, started: clock.now(), last_emit_ms: None }
    }

    #[inline]
    pub(crate) fn is_active(&self) -> bool {
        self.progress.is_active()
    }

    #[inline]
    pub(crate) fn now_ms(&self, clock: &Clock) -> u64 {
        elapsed_ms_since(self.started, clock)
    }

    pub(crate) fn maybe_report(
        &mut self,
        clock: &Clock,
        slots: &ActiveWorkerSlots,
        done: usize,
        total: usize,
        in_flight: usize,
        format_row: impl FnMut(usize, &mut Label),
    ) {
        if !self.is_active() {
            return;
        }
        let now_ms = self.now_ms(clock);
        self.maybe_report_at(now_ms, slots, done, total, in_flight, format_row);
    }

    pub(crate) fn maybe_report_at(
        &mut self,
        now_ms: u64,
        slots: &ActiveWorkerSlots,
        done: usize,
        total: usize,
        in_flight: usize,
        format_row: impl FnMut(usize, &mut Label),
    ) {
        if !self.is_active() {
            return;
        }
        if self.last_emit_ms.is_some_and(|last| now_ms.saturating_sub(last) < RUN_EVERY_MS) {
            return;
        }
        self.last_emit_ms = Some(now_ms);
        self.report_at(now_ms, slots, done, total, in_flight, format_row);
    }

    pub(crate) fn report_at(
        &self,
        now_ms: u64,
        slots: &ActiveWorkerSlots,
        done: usize,
        total: usize,
        in_flight: usize,
        mut format_row: impl FnMut(usize, &mut Label),
    ) {
        let (top, active_slots) = slots.sample_top(now_ms);
        match &self.progress {
            WalkProgress::None => {}
            WalkProgress::Slot { handle, prefix, phase } => {
                let mut item_label = Label::EMPTY;
                if let Some((row, _)) = top[0] {
                    format_row(row, &mut item_label);
                }
                let active_str = (!item_label.as_str().is_empty()).then_some(item_label.as_str());
                let built = format_slot_label(prefix, phase, done, total, active_str);
                handle.set_label(|dst| {
                    *dst = built;
                });
            }
            WalkProgress::Screen { watch, verb, hint, bin } => {
                let mut labels = [Label::EMPTY; MAX_GROUP_ITEMS];
                let mut elapsed = [0u64; MAX_GROUP_ITEMS];
                let mut count = 0usize;
                for entry in top.iter().flatten() {
                    let (row, ms) = *entry;
                    if count >= MAX_GROUP_ITEMS {
                        break;
                    }
                    let Some(lbl) = labels.get_mut(count) else {
                        break;
                    };
                    format_row(row, lbl);
                    if lbl.as_str().is_empty() {
                        *lbl = Label::of(bin);
                    }
                    if let Some(slot_ms) = elapsed.get_mut(count) {
                        *slot_ms = ms;
                    }
                    count += 1;
                }
                let progress = Some((
                    u32::try_from(done).unwrap_or(u32::MAX),
                    u32::try_from(total).unwrap_or(u32::MAX),
                ));
                let active_total = u32::try_from(active_slots.max(in_flight).max(1)).unwrap_or(u32::MAX);
                if count == 0 {
                    let items = [ActiveItemRef { label: bin, elapsed_ms: now_ms }];
                    let groups = [ActiveGroupRef { kind: WorkKind::Blaze, items: &items, extra: 0 }];
                    watch.see(Step::Activity(Activity {
                        verb,
                        progress,
                        active: active_total,
                        hint: Some(hint),
                        groups: &groups,
                    }));
                } else {
                    let mut item_refs = [ActiveItemRef { label: "", elapsed_ms: 0 }; MAX_GROUP_ITEMS];
                    for i in 0..count {
                        if let (Some(dst), Some(lbl), Some(&ms)) =
                            (item_refs.get_mut(i), labels.get(i), elapsed.get(i))
                        {
                            *dst = ActiveItemRef { label: lbl.as_str(), elapsed_ms: ms };
                        }
                    }
                    let extra = u16::try_from(active_slots.saturating_sub(count)).unwrap_or(u16::MAX);
                    let groups = [ActiveGroupRef {
                        kind: WorkKind::Blaze,
                        items: item_refs.get(..count).unwrap_or(&[]),
                        extra,
                    }];
                    watch.see(Step::Activity(Activity {
                        verb,
                        progress,
                        active: active_total,
                        hint: Some(hint),
                        groups: &groups,
                    }));
                }
            }
        }
    }
}

#[inline]
fn elapsed_ms_since(started: Instant, clock: &Clock) -> u64 {
    u64::try_from(clock.now().since(started).unwrap_or_default().as_millis()).unwrap_or(u64::MAX)
}

fn shared_fmt(args: fmt::Arguments<'_>, alloc: SharedAlloc<'static>) -> String<SharedAlloc<'static>> {
    let mut s = String::new_in(alloc);
    let _ = write!(s, "{args}");
    s
}

/// Typed failure returned when a worker epoch cannot initialize its `Maker` (Rule 19).
#[derive(Debug)]
pub(crate) struct WorkerInitError {
    pub message: String<SharedAlloc<'static>>,
}

impl WorkerInitError {
    pub(crate) fn of(message: String<SharedAlloc<'static>>) -> Self {
        Self { message }
    }
}

impl fmt::Display for WorkerInitError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.message.as_str())
    }
}

impl core::error::Error for WorkerInitError {}

/// Abstracts per-epoch [`Maker`] creation across `engine_export` (from `RunCrates` +
/// `SyncTypedFrom` + `ProcsByNeed`) and `wasm64_compile` (from `FrozenKeptRecords` +
/// `FrozenWasm64Sources` + `AlwaysCheck` + `export_override_crates`).
pub(crate) trait WorkerMakerFactory: Sync {
    type Grant: Grant + Send + 'static;
    type Typing<'w>: Typing<RecordsProgram<'w>> + 'w
    where
        Self: 'w;
    type PendingBatch: Send + 'static;

    fn make_epoch<'w>(
        &'w self,
        worker: usize,
        wcx: &'w Cx,
        frame: &'w Frame,
        shared_front: &SharedLazyFrontHandle,
    ) -> Result<Maker<'w, Self::Grant, Self::Typing<'w>>, WorkerInitError>;

    fn take_pending<'w>(
        &self,
        maker: &mut Maker<'w, Self::Grant, Self::Typing<'w>>,
    ) -> Option<Self::PendingBatch>
    where
        Self: 'w;

    /// Coordinator hook polled during channel drain / recv slices (e.g. servicing `procs_asked`).
    fn poll_coordinator(&self) {}

    /// Coordinator hook called when closing channels before joining workers so any worker blocked
    /// on a coordinator reply unblocks cleanly.
    fn close_coordinator(&self) {}

    /// Worker epoch frame/cache reset budget for this walk (defaults to [`WorkerEpochBudget::EXPORT_DEFAULT`]).
    fn epoch_budget(&self) -> WorkerEpochBudget {
        WorkerEpochBudget::EXPORT_DEFAULT
    }
}

// ---------------------------------------------------------------------------
// Entrypoint 1: Native AOT closure walk (`Walk::begin` / `Order::make` / `Walk::finish`)
// ---------------------------------------------------------------------------

pub(crate) struct NativeJob<G> {
    pub row: usize,
    pub tabled: ItemKey,
    pub order: Order,
    pub proof: G,
    pub name: Vec<u8, SharedAlloc<'static>>,
    pub enclosers: LocalEnclosers,
}

pub(crate) enum NativeBegin<G> {
    /// Row resolved synchronously on the coordinator (cached hit, inline make, or stub).
    Done,
    /// Row requires worker codegen via `order.make(...)`.
    Dispatch(NativeJob<G>),
}

pub(crate) enum NativeWorkerErr {
    ScopeOne(String<SharedAlloc<'static>>),
    Fatal(String<SharedAlloc<'static>>),
}

pub(crate) struct NativeWorkerResult<B> {
    pub row: usize,
    pub result: Result<Vec<u8, SharedAlloc<'static>>, NativeWorkerErr>,
    pub pending: Option<B>,
    pub lir_bytes: Option<Vec<u8, SharedAlloc<'static>>>,
    pub sizes: Option<MakeSizes>,
}

struct NativeDone<B> {
    worker: usize,
    payload: NativeWorkerResult<B>,
}

enum EpochEnd<J> {
    Done,
    Reset(Option<J>),
}

/// Coordinator-side callbacks for [`run_native_walk`].
pub(crate) trait NativeWalkHost<G, B> {
    type Error;

    fn total_rows(&self) -> usize;
    fn done_rows(&self) -> usize;
    fn run_serial_row(&mut self, row: usize) -> Result<(), Self::Error>;
    fn begin_row(&mut self, row: usize) -> Result<NativeBegin<G>, Self::Error>;
    fn finish_row(&mut self, done: NativeWorkerResult<B>) -> Result<(), Self::Error>;
    fn format_row_label(&self, row: usize, out: &mut Label);
    fn infra_error(&self, msg: fmt::Arguments<'_>) -> Self::Error;
}

#[expect(clippy::too_many_arguments, reason = "one native worker epoch over factory, channels, active slots, budget, and frame")]
fn run_native_worker_epoch<F: WorkerMakerFactory>(
    worker: usize,
    wcx: &Cx,
    clock: &Clock,
    walk_started: Instant,
    factory: &F,
    shared_front: &SharedLazyFrontHandle,
    jobs: &OwnedChan<NativeJob<F::Grant>, SharedAlloc<'static>>,
    done: &OwnedChan<NativeDone<F::PendingBatch>, SharedAlloc<'static>>,
    active_slots: &ActiveWorkerSlots,
    worker_frame: &Frame,
    carry: &mut Option<NativeJob<F::Grant>>,
    reset_at: &mut usize,
    collect_sizes: bool,
    heap: &'static blaze_own::Heap,
) -> EpochEnd<NativeJob<F::Grant>> {
    let shared = heap.shared();
    let budget = factory.epoch_budget();
    let mut maker = match factory.make_epoch(worker, wcx, worker_frame, shared_front) {
        Ok(m) => m,
        Err(err) => {
            if let Some(job) = carry.take() {
                let _ = done.send(
                    wcx,
                    NativeDone {
                        worker,
                        payload: NativeWorkerResult {
                            row: job.row,
                            result: Err(NativeWorkerErr::Fatal(err.message)),
                            pending: None,
                            lir_bytes: None,
                            sizes: None,
                        },
                    },
                );
            }
            return EpochEnd::Done;
        }
    };
    let mut scratch: AVec<'_, u8> = Vec::new_in(heap.alloc());
    let mut makes = 0usize;

    loop {
        let job = match carry.take() {
            Some(j) => j,
            None => match jobs.recv(wcx) {
                Ok(j) => j,
                Err(_) => return EpochEnd::Done,
            },
        };
        let last_tabled = job.tabled;
        scratch.clear();
        let was_warm = makes > 0;
        let now_ms = if active_slots.is_enabled() { elapsed_ms_since(walk_started, clock) } else { 0 };
        active_slots.begin(worker, job.row, now_ms);
        let made = {
            let _span = wcx.span("blaze build: code worker makes one entry");
            crate::work::unwinding(|| {
                if let Some(prog) = maker.program() {
                    prog.attach_shared(shared_front);
                }
                maker.prepare_local(job.enclosers.locals(), job.enclosers.enclosers());
                if let Some(prog) = maker.program() {
                    prog.attach_shared(shared_front);
                }
                job.order.make(&mut maker, &job.proof, job.name.as_slice(), &mut scratch)
            })
        };
        active_slots.end(worker);
        if let Some(prog) = maker.program() {
            prog.attach_shared(shared_front);
        }
        let mut sizes = None;
        let result = match made {
            Ok(Ok(())) => {
                makes = makes.saturating_add(1);
                if makes == 1 {
                    *reset_at = budget.first_make_reset_at(worker_frame.used());
                }
                if collect_sizes {
                    sizes = maker.take_last_make();
                }
                let mut out = Vec::with_capacity_in(scratch.len(), shared);
                out.extend_from_slice(scratch.as_slice());
                Ok(out)
            }
            Ok(Err(why)) => {
                makes = makes.saturating_add(1);
                let msg = shared_fmt(format_args!("{why}"), shared);
                if why.scope() == blaze_ladder::scope::Scope::One {
                    Err(NativeWorkerErr::ScopeOne(msg))
                } else {
                    Err(NativeWorkerErr::Fatal(msg))
                }
            }
            Err(_panicked) => {
                if was_warm {
                    return EpochEnd::Reset(Some(job));
                }
                let msg = shared_fmt(
                    format_args!("code worker panicked while compiling item {:?}", job.tabled),
                    shared,
                );
                Err(NativeWorkerErr::Fatal(msg))
            }
        };
        let pending = factory.take_pending(&mut maker);
        let lir_bytes = if result.is_ok() { maker.take_captured_lir() } else { None };
        let by = wcx.until(bstd::Deadline::after(clock.now().since_start(), HAND_WAIT));
        let sending = by.span("blaze build: send compiled entry");
        let sent = done.send(
            &sending,
            NativeDone { worker, payload: NativeWorkerResult { row: job.row, result, pending, lir_bytes, sizes } },
        );
        if sent.is_err() {
            return EpochEnd::Done;
        }
        let (live_bodies, store_tys) = maker.program().map_or((0, 0), |p| p.worker_epoch_load());
        match budget.check(worker_frame.used(), *reset_at, live_bodies, store_tys) {
            EpochReset::Continue => {}
            EpochReset::Hard => return EpochEnd::Reset(None),
            EpochReset::Soft => match jobs.try_recv() {
                Ok(next_job) if next_job.tabled == last_tabled => {
                    *carry = Some(next_job);
                }
                Ok(next_job) => return EpochEnd::Reset(Some(next_job)),
                Err(_) => return EpochEnd::Reset(None),
            },
        }
    }
}

#[expect(clippy::too_many_arguments, reason = "native parallel walk driver over scope, factory, scheduler, progress, and host")]
pub(crate) fn run_native_walk<F, H>(
    cx: &Cx,
    clock: &Clock,
    factory: &F,
    shared_front: &SharedLazyFrontHandle,
    worker_budget: usize,
    next_row: &mut usize,
    collect_sizes: bool,
    progress: WalkProgress<'_>,
    host: &mut H,
    alloc: Alloc<'_>,
    heap: &'static blaze_own::Heap,
) -> Result<(), H::Error>
where
    F: WorkerMakerFactory,
    H: NativeWalkHost<F::Grant, F::PendingBatch>,
{
    let shared = heap.shared();
    let max_workers = worker_budget.min(MAX_WORKERS);
    let mut reporter = ProgressReporter::new(progress, clock);
    let walk_started = reporter.started;

    if max_workers == 0 {
        let slots = ActiveWorkerSlots::new_in(1, reporter.is_active(), shared);
        while *next_row < host.total_rows() {
            let row = *next_row;
            *next_row += 1;
            let now_ms = if slots.is_enabled() { reporter.now_ms(clock) } else { 0 };
            slots.begin(0, row, now_ms);
            reporter.maybe_report(clock, &slots, host.done_rows(), host.total_rows(), 1, |r, out| {
                host.format_row_label(r, out);
            });
            let step = host.run_serial_row(row);
            slots.end(0);
            step?;
        }
        return Ok(());
    }

    let inbox_cap = NonZeroUsize::new(PER_WORKER_IN_FLIGHT * 2).unwrap_or(NonZeroUsize::MIN);
    let done_cap = NonZeroUsize::new((max_workers * PER_WORKER_IN_FLIGHT).max(16)).unwrap_or(NonZeroUsize::MIN);
    let mut inboxes: Vec<OwnedChan<NativeJob<F::Grant>, SharedAlloc<'static>>, SharedAlloc<'static>> =
        Vec::with_capacity_in(max_workers, shared);
    for _ in 0..max_workers {
        inboxes.push(owned("blaze build: native walk inbox", inbox_cap, shared));
    }
    let done_ch = owned::<NativeDone<F::PendingBatch>, _>("blaze build: native walk done", done_cap, shared);
    let active_slots = ActiveWorkerSlots::new_in(max_workers, reporter.is_active(), shared);

    let scope = cx.scope();
    let mut tasks = Vec::with_capacity_in(max_workers, heap.alloc());
    for worker_id in 0..max_workers {
        let Some(jobs_ref) = inboxes.get(worker_id) else {
            break;
        };
        let done_ref = &done_ch;
        let slots_ref = &active_slots;
        let budget = factory.epoch_budget();
        match scope.must_overlap("blaze build: native walk worker", WORKER_SCRATCH, move |wcx: &Cx| {
            let Ok(mut worker_frame) = Frame::new(bstd::mem::Tag::Other) else {
                return Ok::<(), core::convert::Infallible>(());
            };
            let mut carry: Option<NativeJob<F::Grant>> = None;
            let mut reset_at = budget.frame_headroom;
            loop {
                worker_frame.reset();
                worker_frame.trim(budget.frame_keep);
                match run_native_worker_epoch(
                    worker_id,
                    wcx,
                    clock,
                    walk_started,
                    factory,
                    shared_front,
                    jobs_ref,
                    done_ref,
                    slots_ref,
                    &worker_frame,
                    &mut carry,
                    &mut reset_at,
                    collect_sizes,
                    heap,
                ) {
                    EpochEnd::Done => return Ok(()),
                    EpochEnd::Reset(next) => carry = next,
                }
            }
        }) {
            Ok(task) => tasks.push(task),
            Err(_) => break,
        }
    }

    let active_workers = tasks.len();
    let run_res: Result<(), H::Error> = (|| {
        if active_workers == 0 {
            let inline_slots = ActiveWorkerSlots::new_in(1, reporter.is_active(), shared);
            while *next_row < host.total_rows() {
                let row = *next_row;
                *next_row += 1;
                let now_ms = if inline_slots.is_enabled() { reporter.now_ms(clock) } else { 0 };
                inline_slots.begin(0, row, now_ms);
                reporter.maybe_report(clock, &inline_slots, host.done_rows(), host.total_rows(), 1, |r, out| {
                    host.format_row_label(r, out);
                });
                let step = host.run_serial_row(row);
                inline_slots.end(0);
                step?;
            }
            return Ok(());
        }

        let max_queued = (active_workers * MAX_QUEUED_PER_WORKER).max(1);
        let mut scheduler: AffinityScheduler<'_, NativeJob<F::Grant>> =
            AffinityScheduler::new_in(active_workers, PER_WORKER_IN_FLIGHT, STEAL_LOW_WATER, alloc);
        let max_in_flight = scheduler.max_in_flight();
        let drain_burst = active_workers.max(8);

        let send_job = |worker: usize,
                        job: NativeJob<F::Grant>,
                        inboxes: &[OwnedChan<NativeJob<F::Grant>, SharedAlloc<'static>>],
                        host: &H|
         -> Result<(), H::Error> {
            let row = job.row;
            let by = cx.until(bstd::Deadline::after(clock.now().since_start(), HAND_WAIT));
            let sending = by.span("blaze build: dispatch native walk job");
            let closed = match inboxes.get(worker) {
                Some(ch) => ch.send(&sending, job).is_err(),
                None => true,
            };
            if closed {
                return Err(host.infra_error(format_args!(
                    "export worker {worker} inbox closed while dispatching row {row}"
                )));
            }
            Ok(())
        };

        while *next_row < host.total_rows() || scheduler.in_flight() > 0 || scheduler.queued() > 0 {
            factory.poll_coordinator();
            reporter.maybe_report(
                clock,
                &active_slots,
                host.done_rows(),
                host.total_rows(),
                scheduler.in_flight(),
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
                host.finish_row(done.payload)?;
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
                    NativeBegin::Done => {}
                    NativeBegin::Dispatch(job) => {
                        let tabled = job.tabled;
                        if let Some((target_worker, dispatch_job)) = scheduler.enqueue(tabled, job) {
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
                    return Err(host.infra_error(format_args!("export cancelled while waiting for code workers")));
                }
                let slice_cx = cx.until(bstd::Deadline::after(clock.now().since_start(), RECV_SLICE));
                match done_ch.recv(&slice_cx) {
                    Ok(done) => {
                        scheduler.on_complete(done.worker);
                        while let Some(job) = scheduler.next_dispatch_for(done.worker) {
                            send_job(done.worker, job, inboxes.as_slice(), host)?;
                        }
                        host.finish_row(done.payload)?;
                        while let Some((worker, job)) = scheduler.next_refill() {
                            send_job(worker, job, inboxes.as_slice(), host)?;
                        }
                    }
                    Err(RecvError::Stopped { .. } | RecvError::Empty { .. }) => {}
                    Err(RecvError::Closed { .. }) => {
                        let in_flight = scheduler.in_flight();
                        return Err(host.infra_error(format_args!(
                            "export code worker done channel closed with {in_flight} jobs in flight"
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
    factory.close_coordinator();
    while done_ch.try_recv().is_ok() {}
    let ending = cx.until(bstd::Deadline::after(clock.now().since_start(), END_WAIT));
    for task in tasks {
        let _ = task.join(&ending);
    }
    let _ = scope.join(&ending);
    run_res
}

// ---------------------------------------------------------------------------
// Entrypoint 2: Parallel LIR -> Wasm64 closure (`Wasm64Plan`)
// ---------------------------------------------------------------------------

/// Number of cache-line-padded shards in [`Wasm64LirCache`].
const LIR_CACHE_SHARDS: usize = 64;
/// Bounded maximum cached wasm64 items per command-wave cache (Rule 18): 1,024 per shard across
/// 64 shards, large enough to hold the full shared closure of 12+ build scripts + proc macros
/// (e.g. `serde_derive` ~15k items) without premature shard saturation.
pub(crate) const MAX_WASM64_LIR_CACHE_ENTRIES: usize = 65_536;
/// Bounded wait slice when all remaining deferred items are `InFlight` on sibling threads (Rule 18).
const LIR_WAIT_SLICE: Duration = Duration::from_millis(20);

/// Content-addressed lookup key for a compiled wasm64 closure item.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) struct Wasm64LirKey {
    kind: u8,
    symbol: [u8; 32],
}

impl Wasm64LirKey {
    #[inline]
    pub(crate) fn of(kind: RowKind, symbol: [u8; 32]) -> Self {
        let tag = match kind {
            RowKind::Instance => 0,
            RowKind::Static => 1,
            RowKind::ThreadLocal => 2,
        };
        Self { kind: tag, symbol }
    }

    #[inline]
    fn shard(self) -> usize {
        (usize::from(self.kind)
            ^ usize::from(self.symbol[0])
            ^ (usize::from(self.symbol[1]) << 1)
            ^ (usize::from(self.symbol[2]) << 2))
            & (LIR_CACHE_SHARDS - 1)
    }
}

/// Returns whether `item` is eligible for wave-scoped cooperative caching in [`Wasm64LirCache`].
///
/// Algorithm / complexity (Rule 16): previously checked `item.tabled.0.to_be_bytes()[8] & INNER`
/// and `item.enclosers.locals().is_empty()`, both of which inspect byte 8 of an `ItemKey` hash;
/// for `Origin::Member` inherent/trait methods (`Option::take`, `Vec::push`, `fmt::Write::write_str`),
/// byte 8 is a BLAKE3 hash byte whose high bit is set ~50% of the time, causing a ~50% false miss
/// rate and 15x recompilation across 12 build scripts + 3 proc macros (`58,528` items / `185 s`
/// wall / `959 s` CPU in ripgrep). Trusting `item.cacheable` from [`Wasm64Plan`] achieves ~95%+
/// cross-script hit rate (O(1) per shared item across the wave instead of O(N_scripts)).
#[inline]
fn is_wasm64_cacheable(item: &Wasm64WorkItem<SharedAlloc<'static>>) -> bool {
    item.cacheable
}

#[inline]
fn copy_slice_in<T: Copy>(src: &[T], alloc: SharedAlloc<'static>) -> Vec<T, SharedAlloc<'static>> {
    let mut dst = Vec::with_capacity_in(src.len(), alloc);
    dst.extend_from_slice(src);
    dst
}

fn copy_func_in(
    src: &blaze_lir::Func<SharedAlloc<'static>>,
    alloc: SharedAlloc<'static>,
) -> blaze_lir::Func<SharedAlloc<'static>> {
    src.view().to_func_in(alloc)
}

fn copy_built_lir_in(
    src: &BuiltLir<SharedAlloc<'static>>,
    alloc: SharedAlloc<'static>,
) -> BuiltLir<SharedAlloc<'static>> {
    let mut vtable_data = Vec::with_capacity_in(src.vtable_data.len(), alloc);
    for (sym, bytes) in src.vtable_data.iter() {
        vtable_data.push((*sym, copy_slice_in(bytes.as_slice(), alloc)));
    }
    BuiltLir {
        func: copy_func_in(&src.func, alloc),
        funcs: copy_slice_in(src.funcs.as_slice(), alloc),
        statics: copy_slice_in(src.statics.as_slice(), alloc),
        c_statics: copy_slice_in(src.c_statics.as_slice(), alloc),
        vtables: copy_slice_in(src.vtables.as_slice(), alloc),
        vtable_data,
        tls: copy_slice_in(src.tls.as_slice(), alloc),
        traps: copy_slice_in(src.traps.as_slice(), alloc),
        c_text: copy_slice_in(src.c_text.as_slice(), alloc),
    }
}

fn copy_wasm64_out_in(
    src: &Wasm64WorkerOut<SharedAlloc<'static>>,
    alloc: SharedAlloc<'static>,
) -> Wasm64WorkerOut<SharedAlloc<'static>> {
    match src {
        Wasm64WorkerOut::Instance { built, declared } => {
            let mut decl_copy = Vec::with_capacity_in(declared.len(), alloc);
            for (k, name) in declared.iter() {
                decl_copy.push((*k, copy_slice_in(name.as_slice(), alloc)));
            }
            Wasm64WorkerOut::Instance {
                built: copy_built_lir_in(built, alloc),
                declared: decl_copy,
            }
        }
        Wasm64WorkerOut::StaticOrTls { entry_bytes } => Wasm64WorkerOut::StaticOrTls {
            entry_bytes: copy_slice_in(entry_bytes.as_slice(), alloc),
        },
    }
}

enum LirSlot {
    InFlight,
    Ready(Wasm64WorkerOut<SharedAlloc<'static>>),
}

struct LirShard {
    map: ReadLock<Map<Wasm64LirKey, LirSlot, FixedState, SharedAlloc<'static>>>,
    count: AtomicUsize,
}

/// Result of probing [`Wasm64LirCache::try_get_or_claim`].
enum LirClaim {
    /// Already compiled and published: immediately reusable.
    Hit(Wasm64WorkerOut<SharedAlloc<'static>>),
    /// Caller should compile this item (`true` = `InFlight` slot was inserted and must be resolved
    /// via `publish_ready` or `abandon_claim`; `false` = shard at cap, compile without caching).
    Claimed(bool),
    /// Another concurrent compile is currently compiling this exact symbol: defer locally and
    /// compile a different unclaimed symbol first (zero-deadlock cooperative parallelism).
    InFlight,
}

/// Bounded 64-shard cooperative single-flight cache of compiled [`Wasm64WorkerOut`] items shared
/// across concurrent `wasm64_compile` tasks in the same wave (Rules 11, 12, 18, 25).
///
/// Deadlock-freedom invariant: a worker or inline loop compiling a `Claimed` item NEVER waits on
/// this cache. A caller ONLY calls [`Self::wait_change`] when it holds ZERO active `InFlight`
/// claims of its own and its frontier has only deferred `InFlight` items remaining.
pub(crate) struct Wasm64LirCache {
    alloc: SharedAlloc<'static>,
    shards: Vec<CachePadded<LirShard>, SharedAlloc<'static>>,
    per_shard_cap: usize,
    publish_epoch: AtomicU64,
    waiters: AtomicUsize,
    notify_lock: Lock<()>,
    notify_sig: Signal,
}

impl Wasm64LirCache {
    pub(crate) fn new_in(cap: usize, alloc: SharedAlloc<'static>) -> Self {
        let mut shards = Vec::with_capacity_in(LIR_CACHE_SHARDS, alloc);
        for _ in 0..LIR_CACHE_SHARDS {
            let map = Map::new(MapOpts { hasher: FixedState, alloc, capacity: None });
            shards.push(CachePadded::new(LirShard {
                map: ReadLock::new("wasm64.lir_cache.shard", map),
                count: AtomicUsize::new(0),
            }));
        }
        Self {
            alloc,
            shards,
            per_shard_cap: (cap / LIR_CACHE_SHARDS).max(1),
            publish_epoch: AtomicU64::new(0),
            waiters: AtomicUsize::new(0),
            notify_lock: Lock::new("wasm64.lir_cache.notify", ()),
            notify_sig: Signal::new("wasm64.lir_cache.wait"),
        }
    }

    #[inline]
    fn epoch(&self) -> u64 {
        self.publish_epoch.load(Ordering::Acquire)
    }

    fn try_get_or_claim(&self, key: Wasm64LirKey) -> LirClaim {
        let Some(shard) = self.shards.get(key.shard()) else {
            return LirClaim::Claimed(false);
        };
        {
            let guard = shard.map.read();
            if let Some(slot) = guard.get(&key) {
                return match slot {
                    LirSlot::Ready(out) => LirClaim::Hit(copy_wasm64_out_in(out, self.alloc)),
                    LirSlot::InFlight => LirClaim::InFlight,
                };
            }
        }
        let mut guard = shard.map.write();
        if let Some(slot) = guard.get(&key) {
            return match slot {
                LirSlot::Ready(out) => LirClaim::Hit(copy_wasm64_out_in(out, self.alloc)),
                LirSlot::InFlight => LirClaim::InFlight,
            };
        }
        if shard.count.load(Ordering::Relaxed) >= self.per_shard_cap {
            return LirClaim::Claimed(false);
        }
        guard.insert(key, LirSlot::InFlight);
        shard.count.fetch_add(1, Ordering::Relaxed);
        LirClaim::Claimed(true)
    }

    fn publish_ready(&self, key: Wasm64LirKey, out: &Wasm64WorkerOut<SharedAlloc<'static>>) {
        let copy = copy_wasm64_out_in(out, self.alloc);
        if let Some(shard) = self.shards.get(key.shard()) {
            let mut guard = shard.map.write();
            match guard.get_mut(&key) {
                Some(slot) => *slot = LirSlot::Ready(copy),
                None => {
                    if shard.count.load(Ordering::Relaxed) < self.per_shard_cap {
                        guard.insert(key, LirSlot::Ready(copy));
                        shard.count.fetch_add(1, Ordering::Relaxed);
                    }
                }
            }
        }
        self.bump_and_notify();
    }

    fn abandon_claim(&self, key: Wasm64LirKey) {
        let mut removed = false;
        if let Some(shard) = self.shards.get(key.shard()) {
            let mut guard = shard.map.write();
            if matches!(guard.get(&key), Some(LirSlot::InFlight)) {
                guard.remove(&key);
                shard.count.fetch_sub(1, Ordering::Relaxed);
                removed = true;
            }
        }
        if removed {
            self.bump_and_notify();
        }
    }

    /// Lock-free epoch bump with SeqCst waiter check: avoids acquiring the global `notify_lock`
    /// and broadcasting the condvar on every `publish_ready` when zero sibling compiles are parked.
    fn bump_and_notify(&self) {
        self.publish_epoch.fetch_add(1, Ordering::SeqCst);
        if self.waiters.load(Ordering::SeqCst) > 0 {
            let _guard = self.notify_lock.lock();
            self.notify_sig.notify_all();
        }
    }

    fn wait_change(&self, seen_epoch: u64, max_wait: Duration) -> u64 {
        let cur = self.publish_epoch.load(Ordering::Acquire);
        if cur != seen_epoch {
            return cur;
        }
        let mut guard = self.notify_lock.lock();
        self.waiters.fetch_add(1, Ordering::SeqCst);
        let cur = self.publish_epoch.load(Ordering::SeqCst);
        if cur == seen_epoch {
            let _ = self.notify_sig.wait_while_for(
                &mut guard,
                |_| self.publish_epoch.load(Ordering::Acquire) == seen_epoch,
                max_wait,
            );
        }
        self.waiters.fetch_sub(1, Ordering::Release);
        self.publish_epoch.load(Ordering::Acquire)
    }
}

/// RAII guard ensuring an inline `InFlight` claim is always abandoned on error, cancel, or panic.
struct LirClaimGuard<'a> {
    cache: &'a Wasm64LirCache,
    key: Wasm64LirKey,
    armed: bool,
}

impl<'a> LirClaimGuard<'a> {
    fn new(cache: &'a Wasm64LirCache, key: Wasm64LirKey) -> Self {
        Self { cache, key, armed: true }
    }

    fn publish_and_disarm(mut self, out: &Wasm64WorkerOut<SharedAlloc<'static>>) {
        self.armed = false;
        self.cache.publish_ready(self.key, out);
    }
}

impl Drop for LirClaimGuard<'_> {
    fn drop(&mut self) {
        if self.armed {
            self.cache.abandon_claim(self.key);
        }
    }
}

/// Typed error from [`run_wasm64_closure`].
#[derive(Debug)]
pub(crate) enum Wasm64WalkError<E> {
    /// Caller's `grant_of` or `on_batch` callback failed.
    Caller(E),
    /// `Wasm64Plan::apply_done` failed.
    Plan(Wasm64BuildError),
    /// Worker failed or panicked while lowering one function/static/TLS.
    Worker {
        symbol: [u8; 32],
        message: String<SharedAlloc<'static>>,
    },
    /// Channel closure, cancellation, or worker epoch init failure.
    Infra(String<SharedAlloc<'static>>),
}

struct Wasm64Job<G> {
    item: Wasm64WorkItem<SharedAlloc<'static>>,
    grant: G,
}

struct Wasm64Done<B> {
    worker: usize,
    row: usize,
    symbol: [u8; 32],
    result: Result<Wasm64WorkerOut<SharedAlloc<'static>>, String<SharedAlloc<'static>>>,
    pending: Option<B>,
}

fn build_one_wasm64_item<'w, G, T>(
    maker: &mut Maker<'w, G, T>,
    shared_front: &SharedLazyFrontHandle,
    item: &Wasm64WorkItem<SharedAlloc<'static>>,
    grant: &G,
    reached_buf: &mut DeclaredList<'_>,
    scratch_entry: &mut AVec<'_, u8>,
    shared: SharedAlloc<'static>,
) -> Result<Wasm64WorkerOut<SharedAlloc<'static>>, blaze_ladder::run::RunError>
where
    G: Grant,
    T: Typing<RecordsProgram<'w>>,
{
    if let Some(prog) = maker.program() {
        prog.attach_shared(shared_front);
    }
    maker.prepare_local(item.enclosers.locals(), item.enclosers.enclosers());
    if let Some(prog) = maker.program() {
        prog.attach_shared(shared_front);
    }
    match item.kind {
        RowKind::Instance => {
            reached_buf.clear();
            let built = maker.build_lir_with_reach_in(
                grant,
                item.tabled,
                item.name.as_slice(),
                Some(reached_buf),
                shared,
            )?;
            let mut declared: Vec<(ItemKey, Vec<u8, SharedAlloc<'static>>), SharedAlloc<'static>> =
                Vec::with_capacity_in(reached_buf.len(), shared);
            for r in 0..reached_buf.len() {
                let (callee_item, callee_name) = reached_buf.row(r);
                let mut copy: Vec<u8, SharedAlloc<'static>> = Vec::with_capacity_in(callee_name.len(), shared);
                copy.extend_from_slice(callee_name);
                declared.push((callee_item, copy));
            }
            Ok(Wasm64WorkerOut::Instance { built, declared })
        }
        RowKind::Static => {
            scratch_entry.clear();
            Make::make_static(maker, grant, item.tabled, scratch_entry)?;
            let mut entry_bytes: Vec<u8, SharedAlloc<'static>> = Vec::with_capacity_in(scratch_entry.len(), shared);
            entry_bytes.extend_from_slice(scratch_entry.as_slice());
            Ok(Wasm64WorkerOut::StaticOrTls { entry_bytes })
        }
        RowKind::ThreadLocal => {
            scratch_entry.clear();
            Make::make_thread_local(maker, grant, item.tabled, scratch_entry)?;
            let mut entry_bytes: Vec<u8, SharedAlloc<'static>> = Vec::with_capacity_in(scratch_entry.len(), shared);
            entry_bytes.extend_from_slice(scratch_entry.as_slice());
            Ok(Wasm64WorkerOut::StaticOrTls { entry_bytes })
        }
    }
}

#[expect(clippy::too_many_arguments, reason = "one wasm64 worker epoch over factory, channels, active slots, budget, and frame")]
fn run_wasm64_worker_epoch<F: WorkerMakerFactory>(
    worker: usize,
    wcx: &Cx,
    clock: &Clock,
    walk_started: Instant,
    factory: &F,
    shared_front: &SharedLazyFrontHandle,
    jobs: &OwnedChan<Wasm64Job<F::Grant>, SharedAlloc<'static>>,
    done: &OwnedChan<Wasm64Done<F::PendingBatch>, SharedAlloc<'static>>,
    active_slots: &ActiveWorkerSlots,
    worker_frame: &Frame,
    carry: &mut Option<Wasm64Job<F::Grant>>,
    reset_at: &mut usize,
    heap: &'static blaze_own::Heap,
) -> EpochEnd<Wasm64Job<F::Grant>> {
    let shared = heap.shared();
    let budget = factory.epoch_budget();
    let mut maker = match factory.make_epoch(worker, wcx, worker_frame, shared_front) {
        Ok(m) => m,
        Err(err) => {
            if let Some(job) = carry.take() {
                let _ = done.send(
                    wcx,
                    Wasm64Done {
                        worker,
                        row: job.item.row,
                        symbol: job.item.symbol.0,
                        result: Err(err.message),
                        pending: None,
                    },
                );
            }
            return EpochEnd::Done;
        }
    };
    let mut reached_buf = DeclaredList::new_in(heap.alloc());
    let mut scratch_entry: AVec<'_, u8> = Vec::new_in(heap.alloc());
    let mut makes = 0usize;

    loop {
        let job = match carry.take() {
            Some(j) => j,
            None => match jobs.recv(wcx) {
                Ok(j) => j,
                Err(_) => return EpochEnd::Done,
            },
        };
        let last_tabled = job.item.tabled;
        let was_warm = makes > 0;
        let now_ms = if active_slots.is_enabled() { elapsed_ms_since(walk_started, clock) } else { 0 };
        active_slots.begin(worker, job.item.row, now_ms);
        let made = {
            let _span = wcx.span("wasm64 closure: worker builds item LIR");
            crate::work::unwinding(|| {
                build_one_wasm64_item(
                    &mut maker,
                    shared_front,
                    &job.item,
                    &job.grant,
                    &mut reached_buf,
                    &mut scratch_entry,
                    shared,
                )
            })
        };
        active_slots.end(worker);
        if let Some(prog) = maker.program() {
            prog.attach_shared(shared_front);
        }
        let result = match made {
            Ok(Ok(out)) => {
                makes = makes.saturating_add(1);
                if makes == 1 {
                    *reset_at = budget.first_make_reset_at(worker_frame.used());
                }
                Ok(out)
            }
            Ok(Err(why)) => {
                makes = makes.saturating_add(1);
                Err(shared_fmt(format_args!("{why}"), shared))
            }
            Err(_panicked) => {
                if was_warm {
                    return EpochEnd::Reset(Some(job));
                }
                Err(shared_fmt(
                    format_args!("wasm64 worker panicked while compiling item {:?}", job.item.tabled),
                    shared,
                ))
            }
        };
        let pending = factory.take_pending(&mut maker);
        let by = wcx.until(bstd::Deadline::after(clock.now().since_start(), HAND_WAIT));
        let sending = by.span("wasm64 closure: send worker output");
        if done
            .send(&sending, Wasm64Done { worker, row: job.item.row, symbol: job.item.symbol.0, result, pending })
            .is_err()
        {
            return EpochEnd::Done;
        }
        let (live_bodies, store_tys) = maker.program().map_or((0, 0), |p| p.worker_epoch_load());
        match budget.check(worker_frame.used(), *reset_at, live_bodies, store_tys) {
            EpochReset::Continue => {}
            EpochReset::Hard => return EpochEnd::Reset(None),
            EpochReset::Soft => match jobs.try_recv() {
                Ok(next_job) if next_job.item.tabled == last_tabled => {
                    *carry = Some(next_job);
                }
                Ok(next_job) => return EpochEnd::Reset(Some(next_job)),
                Err(_) => return EpochEnd::Reset(None),
            },
        }
    }
}

#[expect(clippy::too_many_arguments, reason = "inline wasm64 closure fallback with bounded epoch resets, cooperative LIR cache, and live progress")]
fn run_wasm64_inline<F, E>(
    cx: &Cx,
    clock: &Clock,
    plan: &mut Wasm64Plan<'_>,
    factory: &F,
    shared_front: &SharedLazyFrontHandle,
    lir_cache: Option<&Wasm64LirCache>,
    grant_of: &mut impl FnMut(ItemKey, [u8; 32]) -> Result<F::Grant, E>,
    on_batch: &mut impl FnMut(F::PendingBatch) -> Result<(), E>,
    format_short_name: &mut impl FnMut(ItemKey, &mut Label),
    reporter: &mut ProgressReporter<'_>,
    heap: &'static blaze_own::Heap,
) -> Result<(), Wasm64WalkError<E>>
where
    F: WorkerMakerFactory,
{
    let shared = heap.shared();
    let budget = factory.epoch_budget();
    let slots = ActiveWorkerSlots::new_in(1, reporter.is_active(), shared);
    let mut worker_frame = Frame::new(bstd::mem::Tag::Other)
        .map_err(|_| Wasm64WalkError::Infra(shared_fmt(format_args!("failed to reserve wasm64 inline worker frame"), shared)))?;
    let mut reached_buf = DeclaredList::new_in(heap.alloc());
    let mut scratch_entry: AVec<'_, u8> = Vec::new_in(heap.alloc());
    let mut reset_at = budget.frame_headroom;
    let mut carry: Option<Wasm64Job<F::Grant>> = None;
    let mut deferred: VecDeque<Wasm64WorkItem<SharedAlloc<'static>>, SharedAlloc<'static>> =
        VecDeque::new_in(shared);
    let mut last_epoch = lir_cache.map_or(0, Wasm64LirCache::epoch);

    'epoch: loop {
        worker_frame.reset();
        worker_frame.trim(budget.frame_keep);
        let mut maker = factory
            .make_epoch(0, cx, &worker_frame, shared_front)
            .map_err(|err| Wasm64WalkError::Infra(err.message))?;
        let mut makes = 0usize;

        loop {
            let (job, claim_key) = match carry.take() {
                Some(j) => (j, None),
                None => {
                    let next_claimed: Option<(Wasm64WorkItem<SharedAlloc<'static>>, Option<Wasm64LirKey>)> = loop {
                        if cx.check().is_err() {
                            return Err(Wasm64WalkError::Infra(shared_fmt(
                                format_args!("wasm64 compilation cancelled"),
                                shared,
                            )));
                        }
                        if let Some(cache) = lir_cache
                            && !deferred.is_empty()
                            && cache.epoch() != last_epoch
                        {
                            last_epoch = cache.epoch();
                            let n = deferred.len();
                            let mut claimed_from_deferred = None;
                            for _ in 0..n {
                                let Some(item) = deferred.pop_front() else { break };
                                let key = Wasm64LirKey::of(item.kind, item.symbol.0);
                                match cache.try_get_or_claim(key) {
                                    LirClaim::Hit(out) => {
                                        plan.apply_done(item.row, out).map_err(Wasm64WalkError::Plan)?;
                                    }
                                    LirClaim::Claimed(owns) => {
                                        claimed_from_deferred = Some((item, owns.then_some(key)));
                                        break;
                                    }
                                    LirClaim::InFlight => {
                                        deferred.push_back(item);
                                    }
                                }
                            }
                            if let Some(got) = claimed_from_deferred {
                                break Some(got);
                            }
                        }
                        if let Some(item) = plan.next_work() {
                            if let Some(cache) = lir_cache
                                && is_wasm64_cacheable(&item)
                            {
                                let key = Wasm64LirKey::of(item.kind, item.symbol.0);
                                match cache.try_get_or_claim(key) {
                                    LirClaim::Hit(out) => {
                                        plan.apply_done(item.row, out).map_err(Wasm64WalkError::Plan)?;
                                        continue;
                                    }
                                    LirClaim::Claimed(owns) => break Some((item, owns.then_some(key))),
                                    LirClaim::InFlight => {
                                        deferred.push_back(item);
                                        continue;
                                    }
                                }
                            }
                            break Some((item, None));
                        }
                        if deferred.is_empty() {
                            break None;
                        }
                        if let Some(cache) = lir_cache {
                            let cur_epoch = cache.epoch();
                            let n = deferred.len();
                            let mut progressed = false;
                            let mut claimed_from_deferred = None;
                            for _ in 0..n {
                                let Some(item) = deferred.pop_front() else { break };
                                let key = Wasm64LirKey::of(item.kind, item.symbol.0);
                                match cache.try_get_or_claim(key) {
                                    LirClaim::Hit(out) => {
                                        plan.apply_done(item.row, out).map_err(Wasm64WalkError::Plan)?;
                                        progressed = true;
                                    }
                                    LirClaim::Claimed(owns) => {
                                        claimed_from_deferred = Some((item, owns.then_some(key)));
                                        break;
                                    }
                                    LirClaim::InFlight => {
                                        deferred.push_back(item);
                                    }
                                }
                            }
                            if let Some(got) = claimed_from_deferred {
                                last_epoch = cache.epoch();
                                break Some(got);
                            }
                            if progressed {
                                last_epoch = cache.epoch();
                                continue;
                            }
                            last_epoch = cache.wait_change(cur_epoch, LIR_WAIT_SLICE);
                        } else {
                            break None;
                        }
                    };
                    match next_claimed {
                        Some((item, key)) => {
                            let guard = key.and_then(|k| lir_cache.map(|c| LirClaimGuard::new(c, k)));
                            let grant = grant_of(item.tabled, item.symbol.0).map_err(Wasm64WalkError::Caller)?;
                            (Wasm64Job { item, grant }, guard)
                        }
                        None => break 'epoch,
                    }
                }
            };
            if cx.check().is_err() {
                return Err(Wasm64WalkError::Infra(shared_fmt(
                    format_args!("wasm64 compilation cancelled"),
                    shared,
                )));
            }
            let was_warm = makes > 0;
            let now_ms = if slots.is_enabled() { reporter.now_ms(clock) } else { 0 };
            slots.begin(0, job.item.row, now_ms);
            let (done_cnt, total_cnt) = plan.counts();
            reporter.maybe_report(clock, &slots, done_cnt, total_cnt, 1, |r, out| {
                format_short_name(plan.row_tabled(r), out);
            });
            let made = {
                let _span = cx.span("wasm64 closure: worker builds item LIR");
                crate::work::unwinding(|| {
                    build_one_wasm64_item(
                        &mut maker,
                        shared_front,
                        &job.item,
                        &job.grant,
                        &mut reached_buf,
                        &mut scratch_entry,
                        shared,
                    )
                })
            };
            slots.end(0);
            if let Some(batch) = factory.take_pending(&mut maker) {
                on_batch(batch).map_err(Wasm64WalkError::Caller)?;
            }
            match made {
                Ok(Ok(out)) => {
                    makes = makes.saturating_add(1);
                    if makes == 1 {
                        reset_at = budget.first_make_reset_at(worker_frame.used());
                    }
                    if let Some(guard) = claim_key {
                        guard.publish_and_disarm(&out);
                    }
                    plan.apply_done(job.item.row, out).map_err(Wasm64WalkError::Plan)?;
                }
                Ok(Err(why)) => {
                    return Err(Wasm64WalkError::Worker {
                        symbol: job.item.symbol.0,
                        message: shared_fmt(format_args!("{why}"), shared),
                    });
                }
                Err(_panicked) => {
                    // `claim_key` drops here, abandoning any `InFlight` slot cleanly before retry.
                    drop(claim_key);
                    if was_warm {
                        carry = Some(job);
                        continue 'epoch;
                    }
                    return Err(Wasm64WalkError::Worker {
                        symbol: job.item.symbol.0,
                        message: shared_fmt(
                            format_args!("wasm64 inline worker panicked while compiling item {:?}", job.item.tabled),
                            shared,
                        ),
                    });
                }
            }
            let (live_bodies, store_tys) = maker.program().map_or((0, 0), |p| p.worker_epoch_load());
            if !matches!(budget.check(worker_frame.used(), reset_at, live_bodies, store_tys), EpochReset::Continue) {
                continue 'epoch;
            }
        }
    }
    Ok(())
}

/// Drives [`Wasm64Plan`] across up to `worker_budget` parallel workers reserved non-blockingly via
/// `cx.scope().must_overlap` (falling back seamlessly to inline epoch-resetting execution when no
/// idle pool workers are available, e.g. under nested `engine_scripts.rs` concurrency).
#[expect(clippy::too_many_arguments, reason = "parallel wasm64 closure driver shared by engine_export and wasm64_compile")]
pub(crate) fn run_wasm64_closure<F, E>(
    cx: &Cx,
    clock: &Clock,
    plan: &mut Wasm64Plan<'_>,
    factory: &F,
    shared_front: &SharedLazyFrontHandle,
    worker_budget: usize,
    grant_of: impl FnMut(ItemKey, [u8; 32]) -> Result<F::Grant, E>,
    on_batch: impl FnMut(F::PendingBatch) -> Result<(), E>,
    format_short_name: impl FnMut(ItemKey, &mut Label),
    progress: WalkProgress<'_>,
    alloc: Alloc<'_>,
    heap: &'static blaze_own::Heap,
) -> Result<(), Wasm64WalkError<E>>
where
    F: WorkerMakerFactory,
{
    run_wasm64_closure_with_cache(
        cx,
        clock,
        plan,
        factory,
        shared_front,
        None,
        worker_budget,
        grant_of,
        on_batch,
        format_short_name,
        progress,
        alloc,
        heap,
    )
}

/// Drives [`Wasm64Plan`] with an optional command-wave cooperative [`Wasm64LirCache`] shared
/// across concurrent `wasm64_compile` tasks.
#[expect(clippy::too_many_arguments, reason = "parallel wasm64 closure driver with optional cooperative LIR cache")]
pub(crate) fn run_wasm64_closure_with_cache<F, E>(
    cx: &Cx,
    clock: &Clock,
    plan: &mut Wasm64Plan<'_>,
    factory: &F,
    shared_front: &SharedLazyFrontHandle,
    lir_cache: Option<&Wasm64LirCache>,
    worker_budget: usize,
    mut grant_of: impl FnMut(ItemKey, [u8; 32]) -> Result<F::Grant, E>,
    mut on_batch: impl FnMut(F::PendingBatch) -> Result<(), E>,
    mut format_short_name: impl FnMut(ItemKey, &mut Label),
    progress: WalkProgress<'_>,
    alloc: Alloc<'_>,
    heap: &'static blaze_own::Heap,
) -> Result<(), Wasm64WalkError<E>>
where
    F: WorkerMakerFactory,
{
    let shared = heap.shared();
    let budget = factory.epoch_budget();
    let max_workers = worker_budget.min(MAX_WORKERS);
    let mut reporter = ProgressReporter::new(progress, clock);
    let walk_started = reporter.started;

    if max_workers <= 1 {
        return run_wasm64_inline(
            cx,
            clock,
            plan,
            factory,
            shared_front,
            lir_cache,
            &mut grant_of,
            &mut on_batch,
            &mut format_short_name,
            &mut reporter,
            heap,
        );
    }

    let inbox_cap = NonZeroUsize::new(PER_WORKER_IN_FLIGHT * 2).unwrap_or(NonZeroUsize::MIN);
    let done_cap = NonZeroUsize::new((max_workers * PER_WORKER_IN_FLIGHT).max(16)).unwrap_or(NonZeroUsize::MIN);
    let mut inboxes: Vec<OwnedChan<Wasm64Job<F::Grant>, SharedAlloc<'static>>, SharedAlloc<'static>> =
        Vec::with_capacity_in(max_workers, shared);
    for _ in 0..max_workers {
        inboxes.push(owned("wasm64 closure: worker inbox", inbox_cap, shared));
    }
    let done_ch = owned::<Wasm64Done<F::PendingBatch>, _>("wasm64 closure: worker done", done_cap, shared);
    let active_slots = ActiveWorkerSlots::new_in(max_workers, reporter.is_active(), shared);

    let scope = cx.scope();
    let mut tasks = Vec::with_capacity_in(max_workers, heap.alloc());
    for worker_id in 0..max_workers {
        let Some(jobs_ref) = inboxes.get(worker_id) else {
            break;
        };
        let done_ref = &done_ch;
        let slots_ref = &active_slots;
        match scope.must_overlap("wasm64 closure: worker", WORKER_SCRATCH, move |wcx: &Cx| {
            let Ok(mut worker_frame) = Frame::new(bstd::mem::Tag::Other) else {
                jobs_ref.close();
                return Ok::<(), core::convert::Infallible>(());
            };
            let mut carry: Option<Wasm64Job<F::Grant>> = None;
            let mut reset_at = budget.frame_headroom;
            loop {
                worker_frame.reset();
                worker_frame.trim(budget.frame_keep);
                match run_wasm64_worker_epoch(
                    worker_id,
                    wcx,
                    clock,
                    walk_started,
                    factory,
                    shared_front,
                    jobs_ref,
                    done_ref,
                    slots_ref,
                    &worker_frame,
                    &mut carry,
                    &mut reset_at,
                    heap,
                ) {
                    EpochEnd::Done => return Ok(()),
                    EpochEnd::Reset(next) => carry = next,
                }
            }
        }) {
            Ok(task) => tasks.push(task),
            Err(_) => break,
        }
    }

    let active_workers = tasks.len();
    let mut claimed_by_row: Map<usize, Wasm64LirKey, FixedState, Alloc<'_>> =
        Map::new(MapOpts { hasher: FixedState, alloc, capacity: None });
    let run_res: Result<(), Wasm64WalkError<E>> = (|| {
        if active_workers == 0 {
            return run_wasm64_inline(
                cx,
                clock,
                plan,
                factory,
                shared_front,
                lir_cache,
                &mut grant_of,
                &mut on_batch,
                &mut format_short_name,
                &mut reporter,
                heap,
            );
        }

        let max_queued = (active_workers * MAX_QUEUED_PER_WORKER).max(1);
        let mut scheduler: AffinityScheduler<'_, Wasm64Job<F::Grant>> =
            AffinityScheduler::new_in(active_workers, PER_WORKER_IN_FLIGHT, STEAL_LOW_WATER, alloc);
        let max_in_flight = scheduler.max_in_flight();
        let drain_burst = active_workers.max(8);
        let mut deferred: VecDeque<Wasm64WorkItem<SharedAlloc<'static>>, SharedAlloc<'static>> =
            VecDeque::new_in(shared);
        let mut last_epoch = lir_cache.map_or(0, Wasm64LirCache::epoch);

        let send_job = |worker: usize,
                        job: Wasm64Job<F::Grant>,
                        inboxes: &[OwnedChan<Wasm64Job<F::Grant>, SharedAlloc<'static>>]|
         -> Result<(), Wasm64WalkError<E>> {
            let row = job.item.row;
            let by = cx.until(bstd::Deadline::after(clock.now().since_start(), HAND_WAIT));
            let sending = by.span("wasm64 closure: dispatch job");
            let closed = match inboxes.get(worker) {
                Some(ch) => ch.send(&sending, job).is_err(),
                None => true,
            };
            if closed {
                return Err(Wasm64WalkError::Infra(shared_fmt(
                    format_args!("wasm64 worker {worker} inbox closed while dispatching row {row}"),
                    shared,
                )));
            }
            Ok(())
        };

        let mut frontier_drained = false;
        loop {
            factory.poll_coordinator();
            let (done_cnt, total_cnt) = plan.counts();
            reporter.maybe_report(
                clock,
                &active_slots,
                done_cnt,
                total_cnt,
                scheduler.in_flight(),
                |r, out| format_short_name(plan.row_tabled(r), out),
            );

            // Drain completed worker results in bounded bursts and immediately refill workers.
            let mut drained = 0usize;
            while drained < drain_burst {
                let Ok(done) = done_ch.try_recv() else { break };
                drained += 1;
                scheduler.on_complete(done.worker);
                while let Some(job) = scheduler.next_dispatch_for(done.worker) {
                    send_job(done.worker, job, inboxes.as_slice())?;
                }
                if let Some(batch) = done.pending {
                    on_batch(batch).map_err(Wasm64WalkError::Caller)?;
                }
                let claimed = claimed_by_row.remove(&done.row);
                match done.result {
                    Ok(out) => {
                        if let (Some(cache), Some(key)) = (lir_cache, claimed) {
                            cache.publish_ready(key, &out);
                        }
                        plan.apply_done(done.row, out).map_err(Wasm64WalkError::Plan)?;
                        frontier_drained = false;
                    }
                    Err(message) => {
                        if let (Some(cache), Some(key)) = (lir_cache, claimed) {
                            cache.abandon_claim(key);
                        }
                        return Err(Wasm64WalkError::Worker { symbol: done.symbol, message });
                    }
                }
            }
            while let Some((worker, job)) = scheduler.next_refill() {
                send_job(worker, job, inboxes.as_slice())?;
            }

            // Re-probe deferred `InFlight` items whenever a sibling compile published progress.
            if let Some(cache) = lir_cache
                && !deferred.is_empty()
                && cache.epoch() != last_epoch
            {
                last_epoch = cache.epoch();
                let n = deferred.len();
                for _ in 0..n {
                    if scheduler.in_flight() >= max_in_flight || scheduler.queued() >= max_queued {
                        break;
                    }
                    let Some(item) = deferred.pop_front() else { break };
                    let key = Wasm64LirKey::of(item.kind, item.symbol.0);
                    match cache.try_get_or_claim(key) {
                        LirClaim::Hit(out) => {
                            plan.apply_done(item.row, out).map_err(Wasm64WalkError::Plan)?;
                            frontier_drained = false;
                        }
                        LirClaim::Claimed(owns) => {
                            if owns {
                                claimed_by_row.insert(item.row, key);
                            }
                            let tabled = item.tabled;
                            let grant = grant_of(tabled, item.symbol.0).map_err(Wasm64WalkError::Caller)?;
                            let job = Wasm64Job { item, grant };
                            if let Some((target_worker, dispatch_job)) = scheduler.enqueue(tabled, job) {
                                send_job(target_worker, dispatch_job, inboxes.as_slice())?;
                            }
                        }
                        LirClaim::InFlight => {
                            deferred.push_back(item);
                        }
                    }
                }
            }

            // Enqueue newly discovered frontier items until workers are saturated or frontier ends.
            while scheduler.in_flight() < max_in_flight && scheduler.queued() < max_queued {
                let Some(item) = plan.next_work() else {
                    frontier_drained = true;
                    break;
                };
                if let Some(cache) = lir_cache
                    && is_wasm64_cacheable(&item)
                {
                    let key = Wasm64LirKey::of(item.kind, item.symbol.0);
                    match cache.try_get_or_claim(key) {
                        LirClaim::Hit(out) => {
                            plan.apply_done(item.row, out).map_err(Wasm64WalkError::Plan)?;
                            frontier_drained = false;
                            continue;
                        }
                        LirClaim::Claimed(owns) => {
                            if owns {
                                claimed_by_row.insert(item.row, key);
                            }
                        }
                        LirClaim::InFlight => {
                            deferred.push_back(item);
                            continue;
                        }
                    }
                }
                let tabled = item.tabled;
                let grant = grant_of(tabled, item.symbol.0).map_err(Wasm64WalkError::Caller)?;
                let job = Wasm64Job { item, grant };
                if let Some((target_worker, dispatch_job)) = scheduler.enqueue(tabled, job) {
                    send_job(target_worker, dispatch_job, inboxes.as_slice())?;
                }
            }
            while let Some((worker, job)) = scheduler.next_refill() {
                send_job(worker, job, inboxes.as_slice())?;
            }

            if frontier_drained && scheduler.in_flight() == 0 && scheduler.queued() == 0 {
                if deferred.is_empty() {
                    break;
                }
                if cx.check().is_err() {
                    return Err(Wasm64WalkError::Infra(shared_fmt(
                        format_args!("wasm64 compilation cancelled while waiting for sibling LIR"),
                        shared,
                    )));
                }
                if let Some(cache) = lir_cache {
                    let cur_epoch = cache.epoch();
                    let n = deferred.len();
                    let mut progressed = false;
                    for _ in 0..n {
                        let Some(item) = deferred.pop_front() else { break };
                        let key = Wasm64LirKey::of(item.kind, item.symbol.0);
                        match cache.try_get_or_claim(key) {
                            LirClaim::Hit(out) => {
                                plan.apply_done(item.row, out).map_err(Wasm64WalkError::Plan)?;
                                frontier_drained = false;
                                progressed = true;
                            }
                            LirClaim::Claimed(owns) => {
                                if owns {
                                    claimed_by_row.insert(item.row, key);
                                }
                                let tabled = item.tabled;
                                let grant = grant_of(tabled, item.symbol.0).map_err(Wasm64WalkError::Caller)?;
                                let job = Wasm64Job { item, grant };
                                if let Some((target_worker, dispatch_job)) = scheduler.enqueue(tabled, job) {
                                    send_job(target_worker, dispatch_job, inboxes.as_slice())?;
                                }
                                progressed = true;
                            }
                            LirClaim::InFlight => {
                                deferred.push_back(item);
                            }
                        }
                    }
                    if !progressed {
                        last_epoch = cache.wait_change(cur_epoch, LIR_WAIT_SLICE);
                    } else {
                        last_epoch = cache.epoch();
                    }
                    continue;
                }
                break;
            }

            if scheduler.in_flight() > 0
                && (frontier_drained
                    || scheduler.in_flight() >= max_in_flight
                    || scheduler.queued() >= max_queued)
            {
                if cx.check().is_err() {
                    return Err(Wasm64WalkError::Infra(shared_fmt(
                        format_args!("wasm64 compilation cancelled while waiting for workers"),
                        shared,
                    )));
                }
                let slice_cx = cx.until(bstd::Deadline::after(clock.now().since_start(), RECV_SLICE));
                match done_ch.recv(&slice_cx) {
                    Ok(done) => {
                        scheduler.on_complete(done.worker);
                        while let Some(job) = scheduler.next_dispatch_for(done.worker) {
                            send_job(done.worker, job, inboxes.as_slice())?;
                        }
                        if let Some(batch) = done.pending {
                            on_batch(batch).map_err(Wasm64WalkError::Caller)?;
                        }
                        let claimed = claimed_by_row.remove(&done.row);
                        match done.result {
                            Ok(out) => {
                                if let (Some(cache), Some(key)) = (lir_cache, claimed) {
                                    cache.publish_ready(key, &out);
                                }
                                plan.apply_done(done.row, out).map_err(Wasm64WalkError::Plan)?;
                                frontier_drained = false;
                            }
                            Err(message) => {
                                if let (Some(cache), Some(key)) = (lir_cache, claimed) {
                                    cache.abandon_claim(key);
                                }
                                return Err(Wasm64WalkError::Worker { symbol: done.symbol, message });
                            }
                        }
                        while let Some((worker, job)) = scheduler.next_refill() {
                            send_job(worker, job, inboxes.as_slice())?;
                        }
                    }
                    Err(RecvError::Stopped { .. } | RecvError::Empty { .. }) => {}
                    Err(RecvError::Closed { .. }) => {
                        let in_flight = scheduler.in_flight();
                        return Err(Wasm64WalkError::Infra(shared_fmt(
                            format_args!("wasm64 worker done channel closed with {in_flight} jobs in flight"),
                            shared,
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
    factory.close_coordinator();
    while done_ch.try_recv().is_ok() {}
    let ending = cx.until(bstd::Deadline::after(clock.now().since_start(), END_WAIT));
    for task in tasks {
        let _ = task.join(&ending);
    }
    let _ = scope.join(&ending);
    if let Some(cache) = lir_cache {
        for (_, key) in claimed_by_row.drain() {
            cache.abandon_claim(key);
        }
    }
    run_res
}

#[cfg(test)]
mod tests {
    use core::cell::RefCell;

    use blaze_engine::Stage;
    use blaze_own::testing::heap;
    use blaze_screen::{Activity, MAX_GROUP_ITEMS, RUN_EVERY_MS, Step, Watch, WorkKind};

    use super::*;
    use crate::engine_status::{Asking, Board, Heading, Label, write_status};

    #[test]
    fn active_worker_slots_ranks_slowest_three_and_noop_when_disabled() {
        let shared = heap().shared();

        // Enabled slots rank slowest-first with deterministic lowest-worker tie-breaking.
        let slots = ActiveWorkerSlots::new_in(6, true, shared);
        assert!(slots.is_enabled());
        slots.begin(0, 10, 50); // elapsed at 200ms = 150
        slots.begin(1, 11, 20); // elapsed = 180
        slots.begin(2, 12, 100); // elapsed = 100
        slots.begin(3, 13, 20); // elapsed = 180 (tie with worker 1 -> worker 1 stays ahead)
        slots.begin(4, 14, 10); // elapsed = 190 (slowest)
        slots.begin(5, 15, 180); // elapsed = 20

        let (top, active) = slots.sample_top(200);
        assert_eq!(active, 6);
        assert_eq!(top, [Some((14, 190)), Some((11, 180)), Some((13, 180))]);

        // Clearing worker 4 promotes row 10 into top 3 and decrements active count.
        slots.end(4);
        let (top2, active2) = slots.sample_top(200);
        assert_eq!(active2, 5);
        assert_eq!(top2, [Some((11, 180)), Some((13, 180)), Some((10, 150))]);

        // Control: disabled slots record nothing and allocate zero slots.
        let off = ActiveWorkerSlots::new_in(6, false, shared);
        assert!(!off.is_enabled());
        off.begin(0, 10, 50);
        let (top_off, active_off) = off.sample_top(200);
        assert_eq!(active_off, 0);
        assert_eq!(top_off, [None; MAX_GROUP_ITEMS]);
    }

    #[test]
    fn format_slot_label_and_write_short_path_fit_within_96_bytes() {
        let with_item = format_slot_label("serde_derive", "compiling", 42, 318, Some("deserialize_struct"));
        assert_eq!(with_item.as_str(), "serde_derive · compiling 42/318 · deserialize_struct");

        let without_item = format_slot_label("serde_derive", "compiling", 0, 12, None);
        assert_eq!(without_item.as_str(), "serde_derive · compiling 0/12");

        // Short path fits whole.
        let mut lbl = Label::EMPTY;
        write_short_path(Some("serde_derive::de"), Some("deserialize_struct"), 48, &mut lbl);
        assert_eq!(lbl.as_str(), "serde_derive::de::deserialize_struct");

        // Long module path collapses to `<last_mod>::<name>` so the function name is never clipped.
        let mut lbl2 = Label::EMPTY;
        write_short_path(
            Some("regex_automata::hybrid::dfa::internal::deeply::nested"),
            Some("try_search_fwd"),
            32,
            &mut lbl2,
        );
        assert_eq!(lbl2.as_str(), "nested::try_search_fwd");

        // Very tight budget falls back to bare function name.
        let mut lbl3 = Label::EMPTY;
        write_short_path(Some("very_long_module_segment_name"), Some("build_dfa"), 12, &mut lbl3);
        assert_eq!(lbl3.as_str(), "build_dfa");
    }

    #[test]
    fn walk_progress_slot_updates_board_in_place_and_preserves_start_time() {
        let shared = heap().shared();
        let board = Board::new(&Asking::NONE, Duration::ZERO);
        let running = board.show_kind(
            Stage::Scripts,
            WorkKind::ProcMacro,
            Label::of("serde_derive"),
            0,
            1_000_000_000,
        );
        let handle = running.handle();
        assert!(handle.is_watched());

        let slots = ActiveWorkerSlots::new_in(2, true, shared);
        slots.begin(0, 7, 100);
        slots.begin(1, 3, 20); // slower -> should be picked for Slot label

        let io = bstd::io::Io::simulated(bstd::io::SimWorld::new(1, bstd::io::Limits::USUAL));
        let clock = io.need_clock().expect("clock");
        let reporter = ProgressReporter::new(
            WalkProgress::Slot { handle, prefix: "serde_derive", phase: "compiling" },
            &clock,
        );
        reporter.report_at(250, &slots, 42, 318, 2, |row, out| {
            let name = if row == 3 { "deserialize_struct" } else { "helper" };
            let _ = out.write_str(name);
        });

        let mut text = std::string::String::new();
        write_status(&board, Heading::End, 6_000_000_000, &mut text).expect("write_status");
        assert!(
            text.contains("`serde_derive · compiling 42/318 · deserialize_struct`"),
            "slot label should reflect live progress and slowest item, got:\n{text}"
        );
        assert!(
            text.contains("5.0 s"),
            "SlotHandle::set_label must preserve original from_ns (6s - 1s = 5.0 s), got:\n{text}"
        );
        running.end(6_000_000_000);
    }

    struct CaptureWatch {
        want_paths: bool,
        events: RefCell<std::vec::Vec<(std::string::String, Option<(u32, u32)>, u32, u16, std::vec::Vec<(std::string::String, u64)>)>>,
    }

    impl Watch for CaptureWatch {
        fn see(&self, step: Step<'_>) {
            if let Step::Activity(Activity { verb, progress, active, groups, .. }) = step {
                let mut items = std::vec::Vec::new();
                let mut extra = 0u16;
                if let Some(g) = groups.first() {
                    extra = g.extra;
                    for it in g.items {
                        items.push((std::string::String::from(it.label), it.elapsed_ms));
                    }
                }
                self.events.borrow_mut().push((std::string::String::from(verb), progress, active, extra, items));
            }
        }

        fn paths(&self) -> bool {
            self.want_paths
        }
    }

    #[test]
    fn walk_progress_screen_emits_top_three_with_extra_and_throttles_to_run_every_ms() {
        let shared = heap().shared();
        let watch = CaptureWatch { want_paths: true, events: RefCell::new(std::vec::Vec::new()) };
        let io = bstd::io::Io::simulated(bstd::io::SimWorld::new(1, bstd::io::Limits::USUAL));
        let clock = io.need_clock().expect("clock");
        let slots = ActiveWorkerSlots::new_in(5, true, shared);
        slots.begin(0, 0, 0);
        slots.begin(1, 1, 10);
        slots.begin(2, 2, 20);
        slots.begin(3, 3, 30);
        slots.begin(4, 4, 40);

        let mut reporter = ProgressReporter::new(
            WalkProgress::Screen { watch: &watch, verb: "building", hint: "compiling", bin: "rg" },
            &clock,
        );
        assert!(reporter.is_active());

        // First call at t=100ms emits immediately.
        reporter.maybe_report_at(100, &slots, 12, 100, 5, |row, out| {
            let _ = write!(out, "fn_{row}");
        });
        // Call 20ms later (< RUN_EVERY_MS = 50ms) is throttled.
        reporter.maybe_report_at(120, &slots, 15, 100, 5, |row, out| {
            let _ = write!(out, "fn_{row}");
        });
        assert_eq!(watch.events.borrow().len(), 1);

        // Advancing past RUN_EVERY_MS emits again.
        reporter.maybe_report_at(120 + RUN_EVERY_MS, &slots, 20, 100, 5, |row, out| {
            let _ = write!(out, "fn_{row}");
        });
        let events = watch.events.borrow();
        assert_eq!(events.len(), 2);
        let (verb, progress, active, extra, items) = &events[0];
        assert_eq!(verb, "building");
        assert_eq!(*progress, Some((12, 100)));
        assert_eq!(*active, 5);
        assert_eq!(*extra, 2);
        assert_eq!(
            items.as_slice(),
            &[
                (std::string::String::from("fn_0"), 100),
                (std::string::String::from("fn_1"), 90),
                (std::string::String::from("fn_2"), 80),
            ]
        );

        // Control: unwatched Screen (`paths() == false`) is inactive and emits nothing.
        let silent = CaptureWatch { want_paths: false, events: RefCell::new(std::vec::Vec::new()) };
        let mut silent_rep = ProgressReporter::new(
            WalkProgress::Screen { watch: &silent, verb: "building", hint: "compiling", bin: "rg" },
            &clock,
        );
        assert!(!silent_rep.is_active());
        silent_rep.maybe_report_at(200, &slots, 20, 100, 5, |_, _| {});
        assert!(silent.events.borrow().is_empty());
    }

    #[test]
    fn wasm64_lir_cache_single_flight_hit_publish_and_abandon() {
        let shared = heap().shared();
        let cache = Wasm64LirCache::new_in(256, shared);
        let key = Wasm64LirKey::of(RowKind::Static, [0x42; 32]);

        // First probe claims the key (`InFlight`).
        assert!(matches!(cache.try_get_or_claim(key), LirClaim::Claimed(true)));
        // Second concurrent probe sees `InFlight` so it defers instead of duplicating work.
        assert!(matches!(cache.try_get_or_claim(key), LirClaim::InFlight));

        // Abandoning releases the slot and advances the publish epoch so waiters re-probe.
        let ep0 = cache.epoch();
        cache.abandon_claim(key);
        assert_ne!(cache.epoch(), ep0);

        // Re-claiming succeeds and publishing turns subsequent probes into `Hit`.
        assert!(matches!(cache.try_get_or_claim(key), LirClaim::Claimed(true)));
        let mut bytes = Vec::new_in(shared);
        bytes.extend_from_slice(&[1, 2, 3, 4]);
        let out = Wasm64WorkerOut::StaticOrTls { entry_bytes: bytes };
        cache.publish_ready(key, &out);
        match cache.try_get_or_claim(key) {
            LirClaim::Hit(Wasm64WorkerOut::StaticOrTls { entry_bytes }) => {
                assert_eq!(entry_bytes.as_slice(), &[1, 2, 3, 4]);
            }
            _ => panic!("expected Hit with matching StaticOrTls bytes"),
        }

        // RAII guard abandons an uncommitted claim automatically on drop.
        let key2 = Wasm64LirKey::of(RowKind::ThreadLocal, [0x99; 32]);
        assert!(matches!(cache.try_get_or_claim(key2), LirClaim::Claimed(true)));
        {
            let _guard = LirClaimGuard::new(&cache, key2);
            assert!(matches!(cache.try_get_or_claim(key2), LirClaim::InFlight));
        }
        assert!(matches!(cache.try_get_or_claim(key2), LirClaim::Claimed(true)));
        cache.abandon_claim(key2);
    }

    #[test]
    fn is_wasm64_cacheable_accepts_origin_member_with_inner_bit_and_enclosers() {
        let shared = heap().shared();
        let mut member_bytes = [0u8; 16];
        member_bytes[0] = 0xAA;
        member_bytes[8] = blaze_id::ItemKey::INNER | 0x23;
        member_bytes[15] = 0x55;
        let member_key = ItemKey(u128::from_be_bytes(member_bytes));

        let mut enclosers = LocalEnclosers::default();
        enclosers.locals[0] = member_key;
        enclosers.locals_len = 1;

        let item = Wasm64WorkItem {
            row: 0,
            kind: RowKind::Instance,
            tabled: member_key,
            symbol: blaze_code::record::Symbol([0x11; 32]),
            name: Vec::new_in(shared),
            enclosers,
            cacheable: true,
        };
        assert!(
            is_wasm64_cacheable(&item),
            "Origin::Member with INNER bit set in byte 8 and non-empty enclosers.locals() must be cacheable"
        );

        let non_cacheable = Wasm64WorkItem { cacheable: false, ..item };
        assert!(!is_wasm64_cacheable(&non_cacheable));
    }

    #[test]
    fn wasm64_lir_cache_lock_free_publish_and_wait_change_semantics() {
        let shared = heap().shared();
        let cache = Wasm64LirCache::new_in(MAX_WASM64_LIR_CACHE_ENTRIES, shared);
        assert_eq!(cache.per_shard_cap, MAX_WASM64_LIR_CACHE_ENTRIES / LIR_CACHE_SHARDS);

        let key = Wasm64LirKey::of(RowKind::Static, [0x77; 32]);
        assert!(matches!(cache.try_get_or_claim(key), LirClaim::Claimed(true)));
        let ep0 = cache.epoch();

        // Bounded timeout when no publisher advances epoch returns `ep0` and restores `waiters == 0`.
        let unchanged = cache.wait_change(ep0, Duration::from_millis(1));
        assert_eq!(unchanged, ep0);
        assert_eq!(cache.waiters.load(Ordering::Acquire), 0);

        // Lock-free `publish_ready` advances epoch with zero waiters and unblocks `wait_change`.
        let mut bytes = Vec::new_in(shared);
        bytes.extend_from_slice(&[9, 8, 7]);
        let out = Wasm64WorkerOut::StaticOrTls { entry_bytes: bytes };
        cache.publish_ready(key, &out);
        let ep1 = cache.epoch();
        assert_ne!(ep1, ep0);
        assert_eq!(cache.wait_change(ep0, Duration::from_secs(5)), ep1);
        assert_eq!(cache.waiters.load(Ordering::Acquire), 0);
    }
}
