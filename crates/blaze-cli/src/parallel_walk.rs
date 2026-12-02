//! Unified parallel work-stealing closure driver & lock-free live per-item progress reporter
//! (Rules 14, 18, 20, 30).
//!
//! One home shared by:
//! - `engine_export.rs` native AOT reachability walks (`run_native_walk` + `WalkProgress::Screen`)
//! - `native_module_compile.rs` proc-macro & `build.rs` native self-compilation (`run_native_walk` +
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

use blaze_ladder::body_ids::{Grant, LocalEnclosers, Make, Order, RowKind};
use blaze_ladder::front2::program::lazy::SharedLazyFrontHandle;
use blaze_ladder::front2::source::{NamesSource as _, Records};
use blaze_ladder::run::closure::{AffinityScheduler, EpochReset, WorkerEpochBudget};
use blaze_ladder::run::make_one::{MakeSizes, Maker, RecordsProgram, Typing};
use blaze_own::{AVec, Alloc, SharedAlloc, String, Vec};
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

/// Unified live progress sink for any closure walk (native AOT, proc-macro, `build.rs`).
pub(crate) enum WalkProgress<'a> {
    /// Unwatched: zero atomics, zero formatting, zero locks.
    None,
    /// Updates one `Board` slot in place (`<prefix> · <phase> <done>/<total> · <slowest_item>`).
    /// Used by `native_module_compile.rs` (`proc-macro` and `build.rs` inside `engine_scripts.rs`).
    Slot {
        handle: SlotHandle<'a>,
        prefix: &'a str,
        phase: &'static str,
    },
    /// Emits multi-item [`Step::Activity`] snapshots to [`Watch`] (up to 3 active items with
    /// per-item `elapsed_ms`, `+N` extra, `(done, total)` progress bar, active worker count).
    /// Used by `engine_export.rs` (`blaze build --release` / `--standalone`).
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
/// `SyncTypedFrom` + `ProcsByNeed`) and `native_module_compile` (from `FrozenKeptRecords` +
/// `FrozenNativeSources` + `AlwaysCheck` + `export_override_crates`).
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

    /// Coordinator hook called when closing channels before joining workers so any worker blocked
    /// on a coordinator reply unblocks cleanly.
    fn close_coordinator(&self) {}

    /// Worker epoch frame/cache reset budget for this walk (defaults to [`WorkerEpochBudget::EXPORT_DEFAULT`]).
    fn epoch_budget(&self) -> WorkerEpochBudget {
        WorkerEpochBudget::EXPORT_DEFAULT
    }

    /// Optional Pillar #1 hook called on a parallel native worker before `Order::make` to attempt
    /// zero-copy `BZIR01` (`UnifiedCatalog` + `MonoWorker`) lowering off the coordinator thread.
    #[expect(clippy::too_many_arguments, reason = "optional Pillar #1 unified BZIR01 fast path over shared front, records, and reusable worker frames")]
    fn try_make_unified<'w>(
        &'w self,
        _shared_front: &SharedLazyFrontHandle,
        _records: &'w Records<'w>,
        _tabled: ItemKey,
        _name: &[u8],
        _entry: &mut AVec<'_, u8>,
        _fn_frame: &mut Option<Frame>,
        _scratch_frame: &mut Option<Frame>,
    ) -> UnifiedMakeOutcome {
        UnifiedMakeOutcome::Fallback
    }

    /// Optional Pillar #1 hook called after a successful `Order::make` of a `RowKind::Instance`
    /// on a parallel native worker to encode a missing `core`/`std`/dependency `BZIR01` record.
    fn maybe_encode_dep_body_ir<'w>(
        &self,
        _maker: &mut Maker<'w, Self::Grant, Self::Typing<'w>>,
        _tabled: ItemKey,
        _shared: SharedAlloc<'static>,
    ) -> Option<NativeDepBodyIr>
    where
        Self: 'w,
    {
        None
    }
}

// ---------------------------------------------------------------------------
// Entrypoint 1: Native AOT closure walk (`Walk::begin` / `Order::make` / `Walk::finish`)
// ---------------------------------------------------------------------------

/// Cached store entry whose read-list verification (`Maker::verify`) was deferred off the
/// coordinator thread onto the parallel worker pool (Rule 16).
pub(crate) struct NativeVerifyCandidate {
    pub key: blaze_ladder::code_records::CodeKey,
    pub under: blaze_ladder::code_records::CodeKey,
    pub entry_bytes: Vec<u8, SharedAlloc<'static>>,
}

/// Newly encoded `BZIR01` unified body IR record for a `core`/`std`/dependency item, produced on
/// a parallel worker off the coordinator thread for batched post-walk CAS persistence.
pub(crate) struct NativeDepBodyIr {
    pub key: blaze_cas::Key,
    pub class: blaze_ladder::code_records::CodeClass,
    pub bytes: Vec<u8, SharedAlloc<'static>>,
}

/// Result of probing the Pillar #1 `UnifiedCatalog` / `MonoWorker` (`BZIR01`) fast path on a
/// parallel native worker before falling back to `Order::make`.
pub(crate) enum UnifiedMakeOutcome {
    /// Not handled by `BZIR01` fast path; proceed with `Order::make`.
    Fallback,
    /// Handled by `BZIR01` fast path (`entry` populated, optional captured `BLZLIR02`).
    Made { captured_lir: Option<Vec<u8, SharedAlloc<'static>>> },
}

/// Pre-fetched inputs for computing a row's `built_lir_cache_key` BLAKE3 hash directly on the
/// worker thread before sending `NativeDone`, removing cryptographic hashing from the single
/// coordinator thread (Rule 16, Rule 21).
pub(crate) struct NativeLirKeySpec {
    pub producer_digest: [u8; 32],
    pub machine: blaze_ladder::run::make_one::export_lto::ExportLtoMachine,
    pub symbol: [u8; 32],
    pub body_key: [u8; 32],
    pub reads: Vec<blaze_ladder::body_ids::Read, SharedAlloc<'static>>,
}

pub(crate) struct NativeJob<G> {
    pub row: usize,
    pub tabled: ItemKey,
    pub order: Order,
    pub proof: G,
    pub name: Vec<u8, SharedAlloc<'static>>,
    pub enclosers: LocalEnclosers,
    pub lir_key_spec: Option<NativeLirKeySpec>,
    /// Present when the row hit `CodeStore` with `reads > 0` and missed `VerifiedCache`; the
    /// worker verifies it via `Maker::verify` before falling through to `Order::make` if stale.
    pub verify_candidate: Option<NativeVerifyCandidate>,
}

pub(crate) enum NativeBegin<G> {
    /// Row resolved synchronously on the coordinator (cached hit, inline make, or stub).
    Done,
    /// Row requires worker verification and/or codegen via `Maker::verify` / `order.make(...)`.
    Dispatch(NativeJob<G>),
}

pub(crate) enum NativeWorkerErr {
    ScopeOne(String<SharedAlloc<'static>>),
    Fatal(String<SharedAlloc<'static>>),
}

/// Successful completion of one parallel native worker job.
pub(crate) enum NativeWorkerSuccess {
    /// Deferred `verify_keyed` returned `Verdict::Holds` on the worker: coordinator records
    /// `(key, under)` in `VerifiedCache` and completes the row as `Stepped::Found(under)`.
    VerifiedHit {
        key: blaze_ladder::code_records::CodeKey,
        under: blaze_ladder::code_records::CodeKey,
    },
    /// Row was lowered/compiled (store miss, or stale after deferred verify).
    Made(Vec<u8, SharedAlloc<'static>>),
}

pub(crate) struct NativeWorkerResult<B> {
    pub row: usize,
    pub result: Result<NativeWorkerSuccess, NativeWorkerErr>,
    pub pending: Option<B>,
    pub lir_bytes: Option<Vec<u8, SharedAlloc<'static>>>,
    /// Worker-computed `content_key(entry_bytes)` (BLAKE3 offloaded off coordinator).
    pub content_key: Option<blaze_ladder::code_records::CodeKey>,
    /// Worker-computed `built_lir_cache_key(...)` when `lir_bytes` and `lir_key_spec` are present.
    pub built_lir_key: Option<[u8; 32]>,
    /// Optional newly encoded `BZIR01` record for a `core`/`std`/dependency item.
    pub dep_body_ir: Option<NativeDepBodyIr>,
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
    /// Coordinator hook polled during channel drain / recv slices (e.g. servicing `procs_asked`).
    fn poll_coordinator(&mut self, _cx: &Cx) {}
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
                            content_key: None,
                            built_lir_key: None,
                            dep_body_ir: None,
                            sizes: None,
                        },
                    },
                );
            }
            return EpochEnd::Done;
        }
    };
    let mut scratch: AVec<'_, u8> = Vec::new_in(heap.alloc());
    let mut unified_fn_frame: Option<Frame> = None;
    let mut unified_scratch_frame: Option<Frame> = None;
    let mut makes = 0usize;

    enum WorkerExec {
        VerifiedHit {
            key: blaze_ladder::code_records::CodeKey,
            under: blaze_ladder::code_records::CodeKey,
        },
        Made {
            unified_lir: Option<Vec<u8, SharedAlloc<'static>>>,
            used_unified: bool,
        },
    }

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
            crate::work::unwinding(|| -> Result<WorkerExec, blaze_ladder::body_ids::WalkError<blaze_ladder::run::RunError>> {
                let mut prepared = false;
                if let Some(cand) = job.verify_candidate.as_ref() {
                    if let Some(prog) = maker.program() {
                        prog.attach_shared(shared_front);
                    }
                    maker.prepare_local(job.enclosers.locals(), job.enclosers.enclosers());
                    if let Some(prog) = maker.program() {
                        prog.attach_shared(shared_front);
                    }
                    prepared = true;
                    let verdict = Make::verify(&mut maker, job.tabled, job.name.as_slice(), cand.entry_bytes.as_slice())
                        .map_err(|why| blaze_ladder::body_ids::WalkError::Verify { tabled: job.tabled, why })?;
                    match verdict {
                        Some(blaze_ladder::code_records::reads::Verdict::Holds) => {
                            return Ok(WorkerExec::VerifiedHit { key: cand.key, under: cand.under });
                        }
                        Some(
                            blaze_ladder::code_records::reads::Verdict::Stale { .. }
                            | blaze_ladder::code_records::reads::Verdict::Needs { .. },
                        ) => {
                            // Stale cached entry: compile fresh on this worker without a coordinator round-trip.
                        }
                        None => {
                            return Err(blaze_ladder::body_ids::WalkError::Verify {
                                tabled: job.tabled,
                                why: blaze_ladder::run::RunError::OneBody {
                                    key: job.tabled,
                                    why: "code worker verifier returned no verdict (parallel_walk.rs)",
                                },
                            });
                        }
                    }
                }
                if job.order.kind == RowKind::Instance {
                    if let UnifiedMakeOutcome::Made { captured_lir } = factory.try_make_unified(
                        shared_front,
                        maker.records(),
                        job.tabled,
                        job.name.as_slice(),
                        &mut scratch,
                        &mut unified_fn_frame,
                        &mut unified_scratch_frame,
                    ) {
                        return Ok(WorkerExec::Made { unified_lir: captured_lir, used_unified: true });
                    }
                }
                if !prepared {
                    if let Some(prog) = maker.program() {
                        prog.attach_shared(shared_front);
                    }
                    maker.prepare_local(job.enclosers.locals(), job.enclosers.enclosers());
                    if let Some(prog) = maker.program() {
                        prog.attach_shared(shared_front);
                    }
                }
                job.order.make(&mut maker, &job.proof, job.name.as_slice(), &mut scratch)?;
                Ok(WorkerExec::Made { unified_lir: None, used_unified: false })
            })
        };
        active_slots.end(worker);
        if let Some(prog) = maker.program() {
            prog.attach_shared(shared_front);
        }
        let mut sizes = None;
        let mut lir_bytes: Option<Vec<u8, SharedAlloc<'static>>> = None;
        let mut dep_body_ir: Option<NativeDepBodyIr> = None;
        let result = match made {
            Ok(Ok(WorkerExec::VerifiedHit { key, under })) => {
                makes = makes.saturating_add(1);
                if makes == 1 {
                    *reset_at = budget.first_make_reset_at(worker_frame.used());
                }
                Ok(NativeWorkerSuccess::VerifiedHit { key, under })
            }
            Ok(Ok(WorkerExec::Made { unified_lir, used_unified })) => {
                makes = makes.saturating_add(1);
                if makes == 1 {
                    *reset_at = budget.first_make_reset_at(worker_frame.used());
                }
                if collect_sizes && !used_unified {
                    sizes = maker.take_last_make();
                }
                lir_bytes = if used_unified { unified_lir } else { maker.take_captured_lir() };
                if !used_unified && job.order.kind == RowKind::Instance {
                    dep_body_ir = crate::work::unwinding(|| {
                        factory.maybe_encode_dep_body_ir(&mut maker, job.tabled, shared)
                    })
                    .ok()
                    .flatten();
                }
                let mut out = Vec::with_capacity_in(scratch.len(), shared);
                out.extend_from_slice(scratch.as_slice());
                Ok(NativeWorkerSuccess::Made(out))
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
        let (content_key, built_lir_key) = match &result {
            Ok(NativeWorkerSuccess::Made(entry_bytes)) => {
                let ck = blaze_ladder::code_records::content_key(entry_bytes.as_slice());
                let blk = match (lir_bytes.as_ref(), job.lir_key_spec.as_ref()) {
                    (Some(_), Some(spec)) if !spec.reads.is_empty() => Some(
                        blaze_ladder::run::make_one::export_lto::built_lir_cache_key(
                            spec.producer_digest,
                            spec.machine,
                            blaze_code::record::Symbol(spec.symbol),
                            ck.0.0,
                            spec.body_key,
                            spec.reads.as_slice(),
                        ),
                    ),
                    _ => None,
                };
                (Some(ck), blk)
            }
            Ok(NativeWorkerSuccess::VerifiedHit { .. }) | Err(_) => (None, None),
        };
        let by = wcx.until(bstd::Deadline::after(clock.now().since_start(), HAND_WAIT));
        let sending = by.span("blaze build: send compiled entry");
        let sent = done.send(
            &sending,
            NativeDone {
                worker,
                payload: NativeWorkerResult {
                    row: job.row,
                    result,
                    pending,
                    lir_bytes,
                    content_key,
                    built_lir_key,
                    dep_body_ir,
                    sizes,
                },
            },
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
            host.poll_coordinator(cx);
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
}
