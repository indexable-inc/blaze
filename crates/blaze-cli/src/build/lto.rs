//! Whole-program all-crate bottom-up content-addressed ThinLTO + host-ISA opt emission phase
//! (`blaze build --aot-experimental`), including parallel LTO work-stealing runner, live progress
//! reporting, local content-addressed LTO cache, and post-LTO extra walk.

use blaze_code::record::Symbol as CodeSymbol;
use blaze_tier::record::read as read_record;
use blaze_ladder::body_ids::{BodyIds as _, LIR_STUB_MAGIC, LirStubView, RowKind, Scratch, Walk};
use blaze_ladder::code_records::{entry_of, statics};
use blaze_ladder::front2::builtins_shim;
use blaze_ladder::front2::program::lazy::SharedLazyFrontHandle;
use blaze_ladder::front2::source::NamesSource as _;
use blaze_ladder::run::RunError;
use blaze_ladder::run::closure::SharedTyping;
#[cfg(test)]
use blaze_ladder::run::make_one::export_lto::built_lir_cache_key;
use blaze_ladder::run::make_one::export_lto::{
    ExportLirBuilder, ExportLtoCache, ExportLtoDagOutputs, ExportLtoMachine, ExportLtoMode,
    ExportLtoSyncReader, ExportLtoTimes, LtoProducerId, LtoProgressSink, LtoRowResult,
    decode_lto_scc_header, export_lto_run_dag_sequential,
    extract_direct_calls, optimize_export_all_par_with_calls,
};
use blaze_ladder::run::make_one::{EmitMode, MOST_WALKED};
use blaze_own::{Alloc, Erased, SharedAlloc, Vec};
use blaze_run::guarded::GuardedVec;
use blaze_typeck::ItemKey;
use bstd::Cx;
use bstd::mem::Frame;

use crate::code_pool::{
    ActiveWorkerSlots, DepBodyIrPool, DepBodyIrRecord, MAX_WORKERS, SerialMaker,
    format_item_short_label,
};
use blaze_cli_store_ops::code_store::HomeCodeStore;
use crate::compile_stats::CompileTopStats;
use crate::phases::Phases;
use crate::{CliError, run_names};

use super::error::{ErrorText, ExportCliError, Ignore, LtoCacheFault, box_err, owned_fmt, owned_str};
use super::report_build_activity;
use super::walk::{EXPORT_PAR_MIN_MISSES, ExportWalkCounts, walk_remaining_parallel};
use super::walk_cache::{
    RowOutcome, WalkEdgeRecorder, export_lto_machine, flush_dep_body_ir_puts, flush_worker_typed_batches,
};

/// Virtual reservation for each parallel export LTO worker's reusable scratch frame (reset after
/// every body, trimmed ONLY when committed exceeds [`EXPORT_LTO_WORKER_TRIM`]). Untouched virtual
/// pages cost zero RSS; keeping up to 256 MiB warm eliminates per-function `madvise(MADV_FREE)` /
/// `madvise(MADV_FREE_REUSE)` kernel trap storms while still trimming after mega-function outliers
/// and releasing the entire frame once on worker exit.
const EXPORT_LTO_WORKER_FRAME: usize = 8 << 30;
const EXPORT_LTO_WORKER_KEEP: usize = 64 << 20;
const EXPORT_LTO_WORKER_TRIM: usize = 256 << 20;
/// Uncommitted arena ceiling during whole-program export LTO before issuing a parallel mid-LTO
/// commit (`Lent::commit_par`): 512 MiB eliminates the 32 MiB `COMMIT_BYTES` 68-fsync storm while
/// staying well below `blaze-cas`'s 4 GiB `ARENA_BLOCKS` reservation; remaining uncommitted puts
/// commit once at `checkpoint_export_roots` after LTO completes.
const EXPORT_LTO_COMMIT_BYTES: u64 = 512 << 20;
/// Minimum batch count to fan out export LTO work across worker threads.
const EXPORT_LTO_PAR_MIN: usize = 2;

/// Resets an export LTO worker's reusable bump scratch frame cursor with zero syscalls on the
/// common path, trimming back to [`EXPORT_LTO_WORKER_KEEP`] only when committed pages exceed
/// [`EXPORT_LTO_WORKER_TRIM`]. Returns `true` iff a trim (`madvise`) occurred.
#[inline]
pub(super) fn reset_lto_worker_scratch(scratch: &mut Frame) -> bool {
    scratch.reset();
    if scratch.committed() > EXPORT_LTO_WORKER_TRIM {
        scratch.trim(EXPORT_LTO_WORKER_KEEP);
        true
    } else {
        false
    }
}

/// Chooses the dynamic work-stealing batch size for `count` items across `worker_count` workers.
#[inline]
pub(super) const fn lto_batch_size(count: usize, worker_count: usize) -> usize {
    if count >= worker_count.saturating_mul(16) { 4 } else { 1 }
}

/// Atomically claims the next `[start, end)` batch of indices from `next`, returning `None` once
/// all `count` items have been claimed.
#[inline]
pub(super) fn steal_next_batch(
    next: &bstd::sync::CachePadded<core::sync::atomic::AtomicUsize>,
    batch: usize,
    count: usize,
) -> Option<(usize, usize)> {
    let start = next.fetch_add(batch, core::sync::atomic::Ordering::Relaxed);
    if start >= count {
        return None;
    }
    Some((start, start.saturating_add(batch).min(count)))
}

/// LPT-aware two-zone lock-free work stealer: claims 1 item at a time in the head `single_prefix`
/// (where Longest-Processing-Time-first ordering places the heaviest functions so no single worker
/// bundles multiple giant functions) and in the final `single_prefix` tail, and claims up to
/// `tail_batch` items across the light middle bulk. Every index in `0..count` is claimed by
/// exactly one worker.
#[inline]
pub(super) fn steal_next_lpt_batch(
    next: &bstd::sync::CachePadded<core::sync::atomic::AtomicUsize>,
    single_prefix: usize,
    tail_batch: usize,
    count: usize,
) -> Option<(usize, usize)> {
    let tail_batch = tail_batch.max(1);
    loop {
        let cur = next.load(core::sync::atomic::Ordering::Relaxed);
        if cur >= count {
            return None;
        }
        let rem = count.saturating_sub(cur);
        let take = if cur < single_prefix || rem <= single_prefix {
            1
        } else {
            tail_batch.min(rem)
        };
        let end = cur.saturating_add(take).min(count);
        if next
            .compare_exchange_weak(
                cur,
                end,
                core::sync::atomic::Ordering::Relaxed,
                core::sync::atomic::Ordering::Relaxed,
            )
            .is_ok()
        {
            return Some((cur, end));
        }
    }
}

/// Validates and merges out-of-order `(index, T)` worker outputs into exact ascending `0..count`
/// order (Rule 25), refusing any worker/scope failure, out-of-bounds index, duplicate index, or
/// missing index (Rule 3).
pub(super) fn collect_lto_worker_parts<T>(
    count: usize,
    parts: Vec<Result<Vec<(usize, T), SharedAlloc<'static>>, &'static str>, SharedAlloc<'static>>,
    scope_failed: bool,
    out_alloc: SharedAlloc<'static>,
) -> Result<Vec<T, SharedAlloc<'static>>, blaze_ladder::run::make_one::export_lto::ExportLtoSimplifyError> {
    use blaze_ladder::run::make_one::export_lto::ExportLtoSimplifyError;

    let mut slots: GuardedVec<'_, Option<T>> = GuardedVec::with_capacity_in(count, out_alloc.local());
    for _ in 0..count {
        slots.push(None);
    }
    let mut err_what: Option<&'static str> = None;
    for part_res in parts {
        match part_res {
            Ok(part) => {
                for (idx, item) in part {
                    let Some(slot) = slots.get_mut(idx) else {
                        err_what.get_or_insert("export LTO worker index out of range");
                        continue;
                    };
                    if slot.is_some() {
                        err_what.get_or_insert("export LTO worker duplicated index");
                        continue;
                    }
                    *slot = Some(item);
                }
            }
            Err(what) => {
                err_what.get_or_insert(what);
            }
        }
    }
    if scope_failed {
        err_what.get_or_insert("export LTO worker scope join failed");
    }
    if let Some(what) = err_what {
        return Err(ExportLtoSimplifyError::Refused { inst: 0, what });
    }
    let mut out = Vec::with_capacity_in(count, out_alloc);
    for slot in slots.iter_mut() {
        let Some(item) = slot.take() else {
            return Err(ExportLtoSimplifyError::Refused { inst: 0, what: "export LTO worker missed index" });
        };
        out.push(item);
    }
    Ok(out)
}

/// `Cx::scope`-backed parallel executor for `optimize_export_all_par_cached`: dynamically steals
/// work across `workers` with one reusable bump [`Frame`] per worker and returns results in exact
/// ascending index order (Rule 25).
struct LtoWaitClock<'a>(&'a bstd::clock::Clock);

impl blaze_core::wait::Clock for LtoWaitClock<'_> {
    fn now(&self) -> core::time::Duration {
        self.0.now().since_start()
    }
}

pub(super) struct CliLtoRunner<'c> {
    pub(super) cx: &'c Cx,
    pub(super) clock: &'c bstd::clock::Clock,
    pub(super) workers: core::num::NonZeroU32,
}

/// `PublishOnce`-backed lock-free [`ExportLtoDagOutputs`] view for [`CliLtoRunner::par_dag`].
struct PublishDagOutputs<'a, T> {
    slots: &'a [bstd::sync::PublishOnce<T>],
}

impl<T: Send + Sync> ExportLtoDagOutputs<T> for PublishDagOutputs<'_, T> {
    #[inline]
    fn get(&self, task_idx: usize) -> Option<&T> {
        self.slots.get(task_idx).and_then(bstd::sync::PublishOnce::get)
    }
}

/// Number of power-of-two LPT (Longest Processing Time first) priority buckets fitting in one
/// `AtomicU64` non-empty bitmap. Higher bucket index = heavier node = dispatched first.
const LPT_BUCKETS: usize = 64;
const LPT_EMPTY: u32 = u32::MAX;

#[inline]
fn lpt_bucket(prio: u64) -> usize {
    if prio == 0 {
        0
    } else {
        usize::try_from(63 - prio.leading_zeros()).unwrap_or(0)
    }
}

/// 100% lock-free, zero-allocation-per-push, LPT heaviest-first Kahn DAG scheduler for
/// [`CliLtoRunner::par_dag`]:
/// - Per-node `AtomicU32` in-degree decrements (`remaining_deps`)
/// - 64 power-of-two LPT priority buckets (`heads` + `AtomicU64` `non_empty_mask`) backed by an
///   intrusive index list (`next: Vec<AtomicU32>` — each DAG node is pushed at most once, so ABA
///   is impossible by construction!)
/// - Per-worker zero-lock `blaze_core::wait::Parker` for idle parking with Dekker wake fences.
struct ParDagState {
    heads: [bstd::sync::CachePadded<core::sync::atomic::AtomicU32>; LPT_BUCKETS],
    non_empty_mask: bstd::sync::CachePadded<core::sync::atomic::AtomicU64>,
    next: Vec<core::sync::atomic::AtomicU32, SharedAlloc<'static>>,
    remaining_deps: Vec<core::sync::atomic::AtomicU32, SharedAlloc<'static>>,
    remaining_tasks: bstd::sync::CachePadded<core::sync::atomic::AtomicUsize>,
    live_tasks: bstd::sync::CachePadded<core::sync::atomic::AtomicUsize>,
    done: bstd::sync::CachePadded<core::sync::atomic::AtomicBool>,
    cycle_detected: bstd::sync::CachePadded<core::sync::atomic::AtomicBool>,
    aborted: bstd::sync::CachePadded<core::sync::atomic::AtomicBool>,
    parked_count: bstd::sync::CachePadded<core::sync::atomic::AtomicUsize>,
    parked: Vec<bstd::sync::CachePadded<core::sync::atomic::AtomicBool>, SharedAlloc<'static>>,
    parkers: Vec<bstd::sync::CachePadded<blaze_core::wait::Parker>, SharedAlloc<'static>>,
}

impl ParDagState {
    fn new_in(
        node_count: usize,
        deps_count: &[u32],
        initial_ready: usize,
        worker_count: usize,
        alloc: SharedAlloc<'static>,
    ) -> Self {
        use core::sync::atomic::{AtomicBool, AtomicU32, AtomicU64, AtomicUsize};
        use bstd::sync::CachePadded;

        let mut next = Vec::with_capacity_in(node_count, alloc);
        let mut remaining_deps = Vec::with_capacity_in(node_count, alloc);
        for &deg in deps_count {
            next.push(AtomicU32::new(LPT_EMPTY));
            remaining_deps.push(AtomicU32::new(deg));
        }
        let mut parked = Vec::with_capacity_in(worker_count, alloc);
        let mut parkers = Vec::with_capacity_in(worker_count, alloc);
        for _ in 0..worker_count {
            parked.push(CachePadded::new(AtomicBool::new(false)));
            parkers.push(CachePadded::new(blaze_core::wait::Parker::new()));
        }
        Self {
            heads: core::array::from_fn(|_| CachePadded::new(AtomicU32::new(LPT_EMPTY))),
            non_empty_mask: CachePadded::new(AtomicU64::new(0)),
            next,
            remaining_deps,
            remaining_tasks: CachePadded::new(AtomicUsize::new(node_count)),
            live_tasks: CachePadded::new(AtomicUsize::new(initial_ready)),
            done: CachePadded::new(AtomicBool::new(false)),
            cycle_detected: CachePadded::new(AtomicBool::new(false)),
            aborted: CachePadded::new(AtomicBool::new(false)),
            parked_count: CachePadded::new(AtomicUsize::new(0)),
            parked,
            parkers,
        }
    }

    #[inline]
    fn is_stopped(&self) -> bool {
        use core::sync::atomic::Ordering;
        self.done.load(Ordering::Acquire) || self.aborted.load(Ordering::Acquire)
    }

    #[inline]
    fn abort(&self) {
        use core::sync::atomic::Ordering;
        self.aborted.store(true, Ordering::SeqCst);
        self.wake_all();
    }

    #[inline]
    fn push_ready(&self, u: u32, prio: u64) {
        use core::sync::atomic::Ordering;
        let b = lpt_bucket(prio);
        let head = &self.heads[b];
        let Some(next_slot) = self.next.get(usize::try_from(u).unwrap_or(usize::MAX)) else {
            return;
        };
        let mut cur = head.load(Ordering::Relaxed);
        loop {
            next_slot.store(cur, Ordering::Relaxed);
            match head.compare_exchange_weak(cur, u, Ordering::Release, Ordering::Relaxed) {
                Ok(_) => break,
                Err(actual) => cur = actual,
            }
        }
        self.non_empty_mask.fetch_or(1u64 << b, Ordering::SeqCst);
    }

    fn pop_heaviest(&self) -> Option<u32> {
        use core::sync::atomic::Ordering;
        loop {
            let mut mask = self.non_empty_mask.load(Ordering::Acquire);
            if mask == 0 {
                return None;
            }
            while mask != 0 {
                let b = usize::try_from(63 - mask.leading_zeros()).unwrap_or(0);
                let bit = 1u64 << b;
                let head_atom = &self.heads[b];
                loop {
                    let head = head_atom.load(Ordering::Acquire);
                    if head == LPT_EMPTY {
                        self.non_empty_mask.fetch_and(!bit, Ordering::AcqRel);
                        if head_atom.load(Ordering::Acquire) != LPT_EMPTY {
                            self.non_empty_mask.fetch_or(bit, Ordering::SeqCst);
                            continue;
                        }
                        mask &= !bit;
                        break;
                    }
                    let Some(next_slot) = self.next.get(usize::try_from(head).unwrap_or(usize::MAX)) else {
                        return None;
                    };
                    let nxt = next_slot.load(Ordering::Acquire);
                    if head_atom
                        .compare_exchange_weak(head, nxt, Ordering::AcqRel, Ordering::Acquire)
                        .is_ok()
                    {
                        if nxt == LPT_EMPTY {
                            self.non_empty_mask.fetch_and(!bit, Ordering::AcqRel);
                            if head_atom.load(Ordering::Acquire) != LPT_EMPTY {
                                self.non_empty_mask.fetch_or(bit, Ordering::SeqCst);
                            }
                        }
                        return Some(head);
                    }
                }
            }
            if self.non_empty_mask.load(Ordering::Acquire) == 0 {
                return None;
            }
        }
    }

    #[inline]
    fn wake_workers(&self, mut count: usize) {
        use core::sync::atomic::Ordering;
        if count == 0 || self.parked_count.load(Ordering::SeqCst) == 0 {
            return;
        }
        for (idx, flag) in self.parked.iter().enumerate() {
            if flag.swap(false, Ordering::AcqRel) {
                self.parked_count.fetch_sub(1, Ordering::AcqRel);
                if let Some(parker) = self.parkers.get(idx) {
                    parker.unpark();
                }
                count -= 1;
                if count == 0 {
                    break;
                }
            }
        }
    }

    fn wake_all(&self) {
        use core::sync::atomic::Ordering;
        for (idx, flag) in self.parked.iter().enumerate() {
            if flag.swap(false, Ordering::AcqRel) {
                self.parked_count.fetch_sub(1, Ordering::AcqRel);
            }
            if let Some(parker) = self.parkers.get(idx) {
                parker.unpark();
            }
        }
    }

    fn wait_for_work(&self, worker_idx: usize, clock: &bstd::clock::Clock) {
        use core::sync::atomic::Ordering;
        let mut spin = bstd::sync::SpinWait::new();
        for _ in 0..8 {
            if self.non_empty_mask.load(Ordering::Acquire) != 0 || self.is_stopped() {
                return;
            }
            spin.spin();
        }
        let (Some(flag), Some(parker)) = (self.parked.get(worker_idx), self.parkers.get(worker_idx)) else {
            return;
        };
        if !flag.swap(true, Ordering::SeqCst) {
            self.parked_count.fetch_add(1, Ordering::SeqCst);
        }
        if self.non_empty_mask.load(Ordering::SeqCst) != 0 || self.is_stopped() {
            if flag.swap(false, Ordering::AcqRel) {
                self.parked_count.fetch_sub(1, Ordering::AcqRel);
            }
            return;
        }
        let wait_clock = LtoWaitClock(clock);
        let deadline = blaze_core::wait::Deadline::after(
            blaze_core::wait::Clock::now(&wait_clock),
            core::time::Duration::from_millis(2),
        );
        let _ = parker.park("export: LTO DAG worker idle", Some(deadline), &wait_clock);
        if flag.swap(false, Ordering::AcqRel) {
            self.parked_count.fetch_sub(1, Ordering::AcqRel);
        }
    }
}

#[expect(clippy::too_many_arguments, reason = "worker loop for CliLtoRunner::par_map over shared work-stealing cursor")]
fn run_lto_par_map_worker<T: Send, F>(
    worker_cx: &Cx,
    next: &bstd::sync::CachePadded<core::sync::atomic::AtomicUsize>,
    single_prefix: usize,
    batch: usize,
    count: usize,
    est_per_worker: usize,
    out_alloc: SharedAlloc<'static>,
    f: &F,
) -> Result<Vec<(usize, T), SharedAlloc<'static>>, &'static str>
where
    F: Fn(usize, Alloc<'_>) -> T + Sync,
{
    let mut scratch = match Frame::with_reserve(EXPORT_LTO_WORKER_FRAME, bstd::mem::Tag::Other) {
        Ok(frame) => frame,
        Err(_) => return Err("export LTO worker scratch frame reserve failed"),
    };
    let mut local: Vec<(usize, T), SharedAlloc<'static>> = Vec::with_capacity_in(est_per_worker, out_alloc);
    while let Some((start, end)) = steal_next_lpt_batch(next, single_prefix, batch, count) {
        if worker_cx.check().is_err() || bstd::procs::CancelToken::active().is_cancelled() {
            return Err("export LTO worker stopped");
        }
        for idx in start..end {
            if bstd::procs::CancelToken::active().is_cancelled() {
                return Err("export LTO worker stopped");
            }
            reset_lto_worker_scratch(&mut scratch);
            let erased = Erased::new(&scratch);
            local.push((idx, f(idx, erased.handle())));
        }
    }
    Ok(local)
}

#[expect(clippy::too_many_arguments, reason = "worker loop for lock-free LPT Kahn DAG dispatch in CliLtoRunner::par_dag")]
fn run_lto_par_dag_worker<T: Send + Sync, F>(
    worker_idx: usize,
    worker_cx: &Cx,
    clock: &bstd::clock::Clock,
    state: &ParDagState,
    outputs: &[bstd::sync::PublishOnce<T>],
    dependents_offsets: &[u32],
    dependents: &[u32],
    priorities: &[u64],
    out_alloc: SharedAlloc<'static>,
    f: &F,
) -> Result<(), &'static str>
where
    F: Fn(usize, &dyn ExportLtoDagOutputs<T>, Alloc<'_>) -> T + Sync,
{
    use core::sync::atomic::Ordering;

    struct AbortOnDrop<'a> {
        state: &'a ParDagState,
        armed: bool,
    }
    impl Drop for AbortOnDrop<'_> {
        fn drop(&mut self) {
            if self.armed {
                self.state.abort();
            }
        }
    }

    let mut abort_guard = AbortOnDrop { state, armed: true };
    let mut scratch = match Frame::with_reserve(EXPORT_LTO_WORKER_FRAME, bstd::mem::Tag::Other) {
        Ok(frame) => frame,
        Err(_) => {
            state.abort();
            return Err("export LTO DAG worker scratch frame reserve failed");
        }
    };
    let dag_view = PublishDagOutputs { slots: outputs };
    let mut newly_ready = GuardedVec::with_capacity_in(16, out_alloc.local());
    let mut local_next: Option<u32> = None;

    loop {
        if worker_cx.check().is_err() || bstd::procs::CancelToken::active().is_cancelled() {
            state.abort();
            return Err("export LTO DAG worker stopped");
        }
        if state.aborted.load(Ordering::Acquire) {
            break;
        }
        let task_u32 = if let Some(cand) = local_next.take() {
            let cand_prio = priorities.get(usize::try_from(cand).unwrap_or(usize::MAX)).copied().unwrap_or(0);
            let top_mask = state.non_empty_mask.load(Ordering::Relaxed);
            // If a strictly heavier LPT straggler bucket is waiting in the shared stacks, defer
            // `cand` and grab the heavier straggler first; otherwise run `cand` inline (0 queue ops).
            if top_mask != 0
                && usize::try_from(63 - top_mask.leading_zeros()).unwrap_or(0) > lpt_bucket(cand_prio)
            {
                state.push_ready(cand, cand_prio);
                state.wake_workers(1);
                match state.pop_heaviest() {
                    Some(u) => u,
                    None => continue,
                }
            } else {
                cand
            }
        } else if let Some(u) = state.pop_heaviest() {
            u
        } else if state.is_stopped() {
            break;
        } else {
            state.wait_for_work(worker_idx, clock);
            continue;
        };

        let Ok(u) = usize::try_from(task_u32) else {
            state.abort();
            return Err("export LTO DAG task id out of range");
        };
        reset_lto_worker_scratch(&mut scratch);
        let erased = Erased::new(&scratch);
        let val = f(u, &dag_view, erased.handle());
        let Some(slot) = outputs.get(u) else {
            state.abort();
            return Err("export LTO DAG output slot out of range");
        };
        if slot.set(val).is_err() {
            state.abort();
            return Err("export LTO DAG duplicate task completion");
        }

        // Lock-free Kahn in-degree decrements: collect newly unlocked dependents.
        newly_ready.clear();
        // The table length was checked before spawning. Any bad edge must
        // abort the whole DAG via AbortOnDrop, even if all tasks are ready.
        let Some([start, end, ..]) = dependents_offsets.get(u..) else {
            return Err("export LTO DAG missing dependency offsets");
        };
        let start = usize::try_from(*start).map_err(|_| "export LTO DAG offset overflow")?;
        let end = usize::try_from(*end).map_err(|_| "export LTO DAG offset overflow")?;
        let deps = dependents.get(start..end).ok_or("export LTO DAG invalid edge range")?;
        for &v_u32 in deps {
            let v = usize::try_from(v_u32).map_err(|_| "export LTO DAG dependent id overflow")?;
            let rem = state.remaining_deps.get(v).ok_or("export LTO DAG dependent out of range")?;
            let before = rem.fetch_update(Ordering::AcqRel, Ordering::Acquire, |cur| cur.checked_sub(1))
                .map_err(|_| "export LTO DAG dependency count underflow")?;
            if before == 1 {
                newly_ready.push(v_u32);
            }
        }

        let k = newly_ready.len();
        if k > 1 {
            // Increment `live_tasks` BEFORE publishing newly ready tasks so `live_tasks` can
            // never transiently drop to 0 while any task is queued or in-flight.
            state.live_tasks.fetch_add(k - 1, Ordering::AcqRel);
        }
        let prev_rem = state.remaining_tasks.fetch_sub(1, Ordering::AcqRel);
        if prev_rem == 1 {
            state.done.store(true, Ordering::SeqCst);
            state.wake_all();
            break;
        }

        if k > 0 {
            if k == 1 {
                local_next = Some(newly_ready[0]);
            } else {
                // Sort ascending by `(priority, Reverse(node))` so the heaviest dependent runs
                // immediately inline (`pop()`) and remaining dependents push into LPT buckets
                // heaviest-on-top!
                newly_ready.sort_unstable_by(|&a, &b| {
                    let pa = priorities.get(usize::try_from(a).unwrap_or(usize::MAX)).copied().unwrap_or(0);
                    let pb = priorities.get(usize::try_from(b).unwrap_or(usize::MAX)).copied().unwrap_or(0);
                    pa.cmp(&pb).then_with(|| b.cmp(&a))
                });
                let heaviest = newly_ready.pop();
                for &v_u32 in newly_ready.iter() {
                    let prio = priorities.get(usize::try_from(v_u32).unwrap_or(usize::MAX)).copied().unwrap_or(0);
                    state.push_ready(v_u32, prio);
                }
                state.wake_workers(newly_ready.len());
                local_next = heaviest;
            }
        } else {
            let prev_live = state.live_tasks.fetch_sub(1, Ordering::AcqRel);
            if prev_live == 1 {
                // Zero tasks queued or in-flight while `prev_rem > 1` => exact cycle/unreachable.
                state.cycle_detected.store(true, Ordering::SeqCst);
                state.done.store(true, Ordering::SeqCst);
                state.wake_all();
                break;
            }
        }
    }
    abort_guard.armed = false;
    Ok(())
}

impl blaze_ladder::run::make_one::export_lto::ExportLtoRunner for CliLtoRunner<'_> {
    fn max_workers(&self) -> usize {
        usize::try_from(self.workers.get().min(self.cx.workers())).unwrap_or(1).max(1)
    }

    fn par_map<T: Send, F>(
        &self,
        count: usize,
        out_alloc: SharedAlloc<'static>,
        f: F,
    ) -> Result<Vec<T, SharedAlloc<'static>>, blaze_ladder::run::make_one::export_lto::ExportLtoSimplifyError>
    where
        F: Fn(usize, Alloc<'_>) -> T + Sync,
    {
        use blaze_ladder::run::make_one::export_lto::ExportLtoSimplifyError;

        let mut out = Vec::with_capacity_in(count, out_alloc);
        if count == 0 {
            return Ok(out);
        }
        let active_workers = self.workers.get().min(self.cx.workers());
        if count < EXPORT_LTO_PAR_MIN || active_workers <= 1 {
            let mut scratch = Frame::with_reserve(EXPORT_LTO_WORKER_FRAME, bstd::mem::Tag::Other)
                .map_err(|_| ExportLtoSimplifyError::Refused { inst: 0, what: "export LTO scratch frame reserve failed" })?;
            for idx in 0..count {
                if self.cx.check().is_err() {
                    return Err(ExportLtoSimplifyError::Refused { inst: 0, what: "export LTO worker stopped" });
                }
                reset_lto_worker_scratch(&mut scratch);
                let erased = Erased::new(&scratch);
                out.push(f(idx, erased.handle()));
            }
            return Ok(out);
        }

        let worker_count = usize::try_from(active_workers).unwrap_or(1).min(count);
        let batch = lto_batch_size(count, worker_count);
        let single_prefix = worker_count.saturating_mul(4);
        let next = bstd::sync::CachePadded::new(core::sync::atomic::AtomicUsize::new(0));
        let next_ref = &next;
        let f_ref = &f;
        let est_per_worker = (count / worker_count).saturating_add(batch);

        let run_worker_next = next_ref;
        let scope = self.cx.scope();
        scope.narrow_workers(self.workers, bstd::task::Class::Foreground);
        let helpers = worker_count.saturating_sub(1);
        let mut handles = Vec::with_capacity_in(helpers, out_alloc);
        for _ in 0..helpers {
            handles.push(scope.may_overlap(
                "export: LTO worker",
                4 << 20,
                move |worker_cx: &Cx| -> Result<_, core::convert::Infallible> {
                    Ok(run_lto_par_map_worker(
                        worker_cx,
                        run_worker_next,
                        single_prefix,
                        batch,
                        count,
                        est_per_worker,
                        out_alloc,
                        f_ref,
                    ))
                },
            ));
        }

        // Run one worker inline on the calling thread so all `worker_count` cores saturate at
        // `t = 0` without waiting on deque stealing.
        let mut parts: Vec<Result<Vec<(usize, T), SharedAlloc<'static>>, &'static str>, SharedAlloc<'static>> =
            Vec::with_capacity_in(worker_count, out_alloc);
        parts.push(run_lto_par_map_worker(
            self.cx,
            next_ref,
            single_prefix,
            batch,
            count,
            est_per_worker,
            out_alloc,
            f_ref,
        ));
        for handle in handles {
            match handle.join(self.cx) {
                Ok(Ok(part)) => parts.push(Ok(part)),
                Ok(Err(what)) => parts.push(Err(what)),
                Err(_) => parts.push(Err("export LTO worker task panicked or stopped")),
            }
        }
        let scope_failed = scope.join(self.cx).is_err();
        collect_lto_worker_parts(count, parts, scope_failed, out_alloc)
    }

    #[expect(clippy::too_many_arguments, reason = "Kahn DAG dispatch over task count, CSR reverse edges, LPT priorities, allocator, and task closure")]
    fn par_dag<T: Send + Sync, F>(
        &self,
        node_count: usize,
        deps_count: &[u32],
        dependents_offsets: &[u32],
        dependents: &[u32],
        priorities: &[u64],
        out_alloc: SharedAlloc<'static>,
        f: F,
    ) -> Result<Vec<T, SharedAlloc<'static>>, blaze_ladder::run::make_one::export_lto::ExportLtoSimplifyError>
    where
        F: Fn(usize, &dyn ExportLtoDagOutputs<T>, Alloc<'_>) -> T + Sync,
    {
        use blaze_ladder::run::make_one::export_lto::ExportLtoSimplifyError;

        if node_count == 0 {
            return Ok(Vec::new_in(out_alloc));
        }
        let edge_count = u32::try_from(dependents.len()).map_err(|_| ExportLtoSimplifyError::Refused {
            inst: 0, what: "export LTO DAG edge count exceeds u32",
        })?;
        if deps_count.len() != node_count
            || priorities.len() != node_count
            || dependents_offsets.len().checked_sub(1) != Some(node_count)
            || dependents_offsets.first() != Some(&0)
            || dependents_offsets.last() != Some(&edge_count)
        {
            return Err(ExportLtoSimplifyError::Refused { inst: 0, what: "export LTO DAG table length mismatch" });
        }
        let active_workers = self.workers.get().min(self.cx.workers());
        if node_count < EXPORT_LTO_PAR_MIN || active_workers <= 1 {
            // The sequential scheduler skips unusable edges. Ensure every
            // edge is needed to finish, so a skipped edge cannot yield success.
            let edges = deps_count.iter().try_fold(0u32, |sum, &degree| sum.checked_add(degree));
            if edges != Some(edge_count) || !dependents_offsets.windows(2).all(|pair| matches!(pair, [a, b] if a <= b)) {
                return Err(ExportLtoSimplifyError::Refused { inst: 0, what: "export LTO DAG inconsistent edges" });
            }
            return export_lto_run_dag_sequential(
                node_count,
                deps_count,
                dependents_offsets,
                dependents,
                priorities,
                out_alloc,
                f,
            );
        }

        let mut initial_roots = GuardedVec::new_in(out_alloc.local());
        for (u, &deg) in deps_count.iter().enumerate() {
            if deg == 0 {
                let prio = priorities.get(u).copied().unwrap_or(0);
                let Ok(u_u32) = u32::try_from(u) else {
                    return Err(ExportLtoSimplifyError::Refused { inst: 0, what: "export LTO DAG task id overflow" });
                };
                initial_roots.push((prio, u_u32));
            }
        }
        if initial_roots.is_empty() {
            return Err(ExportLtoSimplifyError::Refused { inst: 0, what: "export LTO DAG has no ready roots (cycle)" });
        }

        let mut outputs: Vec<bstd::sync::PublishOnce<T>, SharedAlloc<'static>> =
            Vec::with_capacity_in(node_count, out_alloc);
        for _ in 0..node_count {
            outputs.push(bstd::sync::PublishOnce::new());
        }

        let worker_count = usize::try_from(active_workers).unwrap_or(1).min(node_count);
        let state = ParDagState::new_in(node_count, deps_count, initial_roots.len(), worker_count, out_alloc);
        // Sort ascending by `(priority, Reverse(node))` so LIFO bucket push puts the heaviest
        // straggler root at the very top of its LPT bucket.
        initial_roots.sort_unstable_by(|&(pa, a), &(pb, b)| pa.cmp(&pb).then_with(|| b.cmp(&a)));
        for &(prio, u_u32) in initial_roots.iter() {
            state.push_ready(u_u32, prio);
        }
        drop(initial_roots);

        let state_ref = &state;
        let outputs_ref = outputs.as_slice();
        let f_ref = &f;

        let scope = self.cx.scope();
        scope.narrow_workers(self.workers, bstd::task::Class::Foreground);
        let helpers = worker_count.saturating_sub(1);
        let mut handles = Vec::with_capacity_in(helpers, out_alloc);
        let clock_ref = self.clock;
        for helper_idx in 0..helpers {
            let worker_idx = helper_idx + 1;
            handles.push(scope.may_overlap(
                "export: LTO DAG worker",
                4 << 20,
                move |worker_cx: &Cx| -> Result<_, core::convert::Infallible> {
                    Ok(run_lto_par_dag_worker(
                        worker_idx,
                        worker_cx,
                        clock_ref,
                        state_ref,
                        outputs_ref,
                        dependents_offsets,
                        dependents,
                        priorities,
                        out_alloc,
                        f_ref,
                    ))
                },
            ));
        }

        let mut err_what: Option<&'static str> = None;
        if let Err(what) = run_lto_par_dag_worker(
            0,
            self.cx,
            clock_ref,
            state_ref,
            outputs_ref,
            dependents_offsets,
            dependents,
            priorities,
            out_alloc,
            f_ref,
        ) {
            err_what.get_or_insert(what);
            state.abort();
        }
        for handle in handles {
            match handle.join(self.cx) {
                Ok(Ok(())) => {}
                Ok(Err(what)) => {
                    err_what.get_or_insert(what);
                    state.abort();
                }
                Err(_) => {
                    err_what.get_or_insert("export LTO DAG worker task panicked or stopped");
                    state.abort();
                }
            }
        }
        if scope.join(self.cx).is_err() {
            err_what.get_or_insert("export LTO DAG worker scope join failed");
        }
        if state.cycle_detected.load(core::sync::atomic::Ordering::Acquire) {
            err_what.get_or_insert("export LTO DAG contains cycle or unreachable task");
        }
        if let Some(what) = err_what {
            return Err(ExportLtoSimplifyError::Refused { inst: 0, what });
        }

        let mut out = Vec::with_capacity_in(node_count, out_alloc);
        for slot in outputs {
            let Some(val) = slot.into_inner() else {
                return Err(ExportLtoSimplifyError::Refused { inst: 0, what: "export LTO DAG missed task output" });
            };
            out.push(val);
        }
        Ok(out)
    }
}

/// Lock-free live progress sink for whole-program all-crate ThinLTO + opt host-ISA emission:
/// tracks active functions across all parallel LTO workers via `ActiveWorkerSlots` and emits
/// 50ms-throttled `Step::Activity` frames (`lto`, `(done, total)`, top-3 slowest active functions)
/// so `--release` builds never freeze at `0/N` during LTO/emit (Rule 16).
pub(super) struct CliLtoProgress<'a> {
    watch: &'a (dyn blaze_screen::Watch + Sync),
    clock: &'a bstd::clock::Clock,
    started: bstd::clock::Instant,
    bin: &'a str,
    row_labels: Vec<crate::engine_status::Label, SharedAlloc<'static>>,
    slots: ActiveWorkerSlots,
    slot_busy: Vec<bstd::sync::CachePadded<core::sync::atomic::AtomicBool>, SharedAlloc<'static>>,
    slot_cursor: core::sync::atomic::AtomicUsize,
    total: core::sync::atomic::AtomicUsize,
    completed: core::sync::atomic::AtomicUsize,
    last_emit_ms: core::sync::atomic::AtomicU64,
}

impl<'a> CliLtoProgress<'a> {
    #[expect(clippy::too_many_arguments, reason = "pre-formats row labels once when live TUI is active so LTO workers never touch non-Sync Records")]
    pub(super) fn new<'n>(
        watch: &'a (dyn blaze_screen::Watch + Sync),
        clock: &'a bstd::clock::Clock,
        started: bstd::clock::Instant,
        bin: &'a str,
        walk: &Walk<'_>,
        records: &'n blaze_ladder::front2::source::Records<'n>,
        workers: usize,
        shared: SharedAlloc<'static>,
    ) -> Self {
        let enabled = watch.paths();
        let slot_cap = if enabled {
            workers.clamp(1, MAX_WORKERS)
        } else {
            0
        };
        let mut slot_busy = Vec::with_capacity_in(slot_cap, shared);
        for _ in 0..slot_cap {
            slot_busy.push(bstd::sync::CachePadded::new(core::sync::atomic::AtomicBool::new(false)));
        }
        let mut row_labels = Vec::with_capacity_in(if enabled { walk.len() } else { 0 }, shared);
        if enabled {
            for row in 0..walk.len() {
                let mut lbl = crate::engine_status::Label::EMPTY;
                format_item_short_label(records, walk.tabled(row), 48, &mut lbl);
                row_labels.push(lbl);
            }
        }
        Self {
            watch,
            clock,
            started,
            bin,
            row_labels,
            slots: ActiveWorkerSlots::new_in(slot_cap, enabled, shared),
            slot_busy,
            slot_cursor: core::sync::atomic::AtomicUsize::new(0),
            total: core::sync::atomic::AtomicUsize::new(0),
            completed: core::sync::atomic::AtomicUsize::new(0),
            last_emit_ms: core::sync::atomic::AtomicU64::new(0),
        }
    }

    fn now_ms(&self) -> u64 {
        u64::try_from(
            self.clock.now().since(self.started).unwrap_or_default().as_millis(),
        )
        .unwrap_or(u64::MAX)
    }

    fn maybe_emit(&self, force: bool) {
        if !self.watch.paths() {
            return;
        }
        let now_ms = self.now_ms();
        if force {
            self.last_emit_ms.store(now_ms, core::sync::atomic::Ordering::Release);
        } else {
            let prev = self.last_emit_ms.load(core::sync::atomic::Ordering::Relaxed);
            if now_ms < prev.saturating_add(blaze_screen::RUN_EVERY_MS) {
                return;
            }
            if self
                .last_emit_ms
                .compare_exchange(
                    prev,
                    now_ms,
                    core::sync::atomic::Ordering::AcqRel,
                    core::sync::atomic::Ordering::Relaxed,
                )
                .is_err()
            {
                return;
            }
        }
        let total = self.total.load(core::sync::atomic::Ordering::Relaxed);
        let done = self.completed.load(core::sync::atomic::Ordering::Relaxed).min(total);
        let (top, active_slots) = self.slots.sample_top(now_ms);
        let mut item_refs = [blaze_screen::ActiveItemRef { label: "", elapsed_ms: 0 }; blaze_screen::MAX_GROUP_ITEMS];
        let mut count = 0usize;
        for entry in top {
            let Some((row, elapsed_ms)) = entry else {
                continue;
            };
            let label = self
                .row_labels
                .get(row)
                .map(crate::engine_status::Label::as_str)
                .filter(|s| !s.is_empty())
                .unwrap_or(self.bin);
            if let Some(dst) = item_refs.get_mut(count) {
                *dst = blaze_screen::ActiveItemRef { label, elapsed_ms };
                count += 1;
            }
        }
        let progress = Some((
            u32::try_from(done).unwrap_or(u32::MAX),
            u32::try_from(total).unwrap_or(u32::MAX),
        ));
        let active_u32 = u32::try_from(active_slots.max(1)).unwrap_or(u32::MAX);
        if count == 0 {
            let items = [blaze_screen::ActiveItemRef { label: self.bin, elapsed_ms: now_ms }];
            let groups = [blaze_screen::ActiveGroupRef {
                kind: blaze_screen::WorkKind::Blaze,
                items: &items,
                extra: 0,
            }];
            self.watch.see(blaze_screen::Step::Activity(blaze_screen::Activity {
                verb: "lto",
                progress,
                active: active_u32,
                hint: Some("thin-lto"),
                groups: &groups,
            }));
        } else {
            let extra = u16::try_from(active_slots.saturating_sub(count)).unwrap_or(u16::MAX);
            let groups = [blaze_screen::ActiveGroupRef {
                kind: blaze_screen::WorkKind::Blaze,
                items: item_refs.get(..count).unwrap_or(&[]),
                extra,
            }];
            self.watch.see(blaze_screen::Step::Activity(blaze_screen::Activity {
                verb: "lto",
                progress,
                active: active_u32,
                hint: Some("thin-lto"),
                groups: &groups,
            }));
        }
    }
}

impl LtoProgressSink for CliLtoProgress<'_> {
    fn set_total(&self, total: usize) {
        self.total.store(total, core::sync::atomic::Ordering::Relaxed);
        self.maybe_emit(true);
    }

    fn add_completed(&self, delta: usize) {
        if delta > 0 {
            self.completed.fetch_add(delta, core::sync::atomic::Ordering::Relaxed);
            self.maybe_emit(false);
        }
    }

    fn begin_row(&self, row: usize) -> Option<usize> {
        if !self.slots.is_enabled() || self.slot_busy.is_empty() {
            return None;
        }
        let cap = self.slot_busy.len();
        let start = self.slot_cursor.fetch_add(1, core::sync::atomic::Ordering::Relaxed) % cap;
        let mut chosen = None;
        for probe in 0..cap {
            let idx = (start + probe) % cap;
            if !self.slot_busy[idx].swap(true, core::sync::atomic::Ordering::AcqRel) {
                chosen = Some(idx);
                break;
            }
        }
        if let Some(slot) = chosen {
            self.slots.begin(slot, row, self.now_ms());
            self.maybe_emit(false);
        }
        chosen
    }

    fn end_row(&self, slot: Option<usize>, completed: bool) {
        if let Some(slot) = slot {
            if let Some(flag) = self.slot_busy.get(slot) {
                self.slots.end(slot);
                flag.store(false, core::sync::atomic::Ordering::Release);
            }
        }
        if completed {
            self.completed.fetch_add(1, core::sync::atomic::Ordering::Relaxed);
        }
        self.maybe_emit(false);
    }
}

/// Parallel snapshot probes stay lock-free on hits and misses. Only faults take the lock.
struct HomeLtoSyncReader {
    snapshot: blaze_cas::plain::Snapshot<blaze_own::SharedAlloc<'static>>,
    // ErrorText owns a thread-local Alloc. Send the first diagnostic through the shared heap.
    shared: SharedAlloc<'static>,
    fault: blaze_core::lock::Lock<Option<([u8; 32], blaze_own::String<SharedAlloc<'static>>)>>,
    clock: bstd::clock::Clock,
    began: bstd::clock::Instant,
}

impl ExportLtoSyncReader for HomeLtoSyncReader {
    fn now_ns(&self) -> u64 {
        self.clock.now().since(self.began).map_or(0, |elapsed| {
            u64::try_from(elapsed.as_nanos()).unwrap_or(u64::MAX)
        })
    }

    fn get_slice_with(&self, key: [u8; 32], on_hit: &mut dyn FnMut(&[u8])) -> bool {
        let cas_key = blaze_cas::Key(blaze_ids::ContentId(key));
        // Snapshot::get rejects pointers. The snapshot's tagged probe is private.
        match self.snapshot.get(&cas_key) {
            Ok(Some(bytes)) => {
                on_hit(bytes);
                true
            }
            Ok(None) => false,
            Err(why) => {
                let mut fault = self.fault.lock();
                if fault.is_none() {
                    *fault = Some((key, blaze_own::text::format(self.shared, core::format_args!("{why}"))));
                    bstd::error::ignored(why, Ignore::KeptAsWords);
                } else {
                    bstd::error::ignored(why, Ignore::SnapshotProbe);
                }
                false
            }
        }
    }
}

/// Content-addressed LTO cache over the command's plain store. Trusted builders publish
/// toolchain records to `Namespace::PUBLIC`. All other writes use `Namespace::LOCAL`.
/// Stores pre-LTO [`blaze_ladder::run::make_one::BuiltLir`] and emitted host-ISA bodies
/// under `ReservedTag::Code`, exposing a [`HomeLtoSyncReader`] snapshot for parallel
/// worker reads, batching writes via `Lent::put_batch_with_crc` + coarse
/// parallel commits (`EXPORT_LTO_COMMIT_BYTES`), and tracking every read/written key so
/// `checkpoint_export_roots` roots them against GC (Rule 16, Rule 21, Rule 51).
pub(super) struct HomeLtoCache<'c, 'm, 'w, 'o, 'i, 'id, 'p, 'f, 'r, 'g, D: blaze_core::Driver> {
    cx: &'c Cx,
    workers: core::num::NonZeroU32,
    lent: &'m blaze_cas::plain::Lent<D, crate::store::plain_place::StoreAlloc>,
    sync_reader: Option<HomeLtoSyncReader>,
    walk: &'w Walk<'w>,
    outcomes: &'o [RowOutcome],
    ids: &'i crate::run_ids::RunIds<'id>,
    producer: LtoProducerId,
    phases: &'p Phases,
    began: bstd::clock::Instant,
    frame: &'f Frame,
    heap: &'static blaze_own::Heap,
    row_lir_machine: ExportLtoMachine,
    row_lir_keys: &'r [Option<[u8; 32]>],
    progress: Option<&'g CliLtoProgress<'g>>,
    touched_program: core::cell::RefCell<GuardedVec<'static, blaze_cas::Key>>,
    touched_toolchain: core::cell::RefCell<GuardedVec<'static, blaze_cas::Key>>,
    io_error: core::cell::RefCell<Option<LtoCacheFault>>,
}

impl<'c, 'm, 'w, 'o, 'i, 'id, 'p, 'f, 'r, 'g, D: blaze_core::Driver>
    HomeLtoCache<'c, 'm, 'w, 'o, 'i, 'id, 'p, 'f, 'r, 'g, D>
{
    #[expect(clippy::too_many_arguments, reason = "local LTO cache borrows cx, worker cap, store, walk, outcomes, ids, precomputed keys, progress sink, producer digest, clock, and allocators")]
    pub(super) fn new(
        cx: &'c Cx,
        workers: core::num::NonZeroU32,
        lent: &'m blaze_cas::plain::Lent<D, crate::store::plain_place::StoreAlloc>,
        walk: &'w Walk<'w>,
        outcomes: &'o [RowOutcome],
        ids: &'i crate::run_ids::RunIds<'id>,
        producer: LtoProducerId,
        phases: &'p Phases,
        began: bstd::clock::Instant,
        frame: &'f Frame,
        heap: &'static blaze_own::Heap,
        row_lir_machine: ExportLtoMachine,
        row_lir_keys: &'r [Option<[u8; 32]>],
        progress: Option<&'g CliLtoProgress<'g>>,
    ) -> Self {
        let mut init_fault: Option<LtoCacheFault> = None;
        let par = crate::store::CxPar::with_workers(cx, workers);
        let sync_reader = match lent.map_all_par_for_maintenance(&par) {
            Ok(()) => match lent.snapshot_in(heap.shared()) {
                Ok(snapshot) => Some(HomeLtoSyncReader {
                    snapshot,
                    shared: heap.shared(),
                    fault: blaze_core::lock::Lock::new("export LTO snapshot fault", None),
                    clock: phases.clock().clone(),
                    began,
                }),
                Err(why) => {
                    let shown = Self::format_display_in(&why, frame, heap);
                    bstd::error::ignored(why, Ignore::KeptAsWords);
                    init_fault = Some(LtoCacheFault::Read { key: [0u8; 32], why: shown });
                    None
                }
            },
            Err(why) => {
                let shown = Self::format_display_in(&why, frame, heap);
                bstd::error::ignored(why, Ignore::KeptAsWords);
                init_fault = Some(LtoCacheFault::Read { key: [0u8; 32], why: shown });
                None
            }
        };
        Self {
            cx,
            workers,
            lent,
            sync_reader,
            walk,
            outcomes,
            ids,
            producer,
            phases,
            began,
            frame,
            heap,
            row_lir_machine,
            row_lir_keys,
            progress,
            touched_program: core::cell::RefCell::new(GuardedVec::new_in(*lent.alloc())),
            touched_toolchain: core::cell::RefCell::new(GuardedVec::new_in(*lent.alloc())),
            io_error: core::cell::RefCell::new(init_fault),
        }
    }

    pub(super) fn take_error(&self) -> Option<LtoCacheFault> {
        // A failed probe can lead to a second error writing the same key.
        if let Some((key, why)) = self.sync_reader.as_ref().and_then(|r| r.fault.lock().take()) {
            return Some(LtoCacheFault::Read { key, why: owned_str(why.as_str(), self.heap.alloc()) });
        }
        self.io_error.borrow_mut().take()
    }

    fn format_display_in(
        why: &dyn core::fmt::Display,
        frame: &Frame,
        heap: &'static blaze_own::Heap,
    ) -> super::error::ErrorText {
        owned_fmt(format_args!("{why}"), frame, heap.alloc())
    }

    fn format_lent(&self, why: blaze_cas::plain::LentError) -> super::error::ErrorText {
        let shown = Self::format_display_in(&why, self.frame, self.heap);
        bstd::error::ignored(why, Ignore::KeptAsWords);
        shown
    }

    /// Keep the first coordinator fault. [`HomeLtoCache::take_error`] gives a worker's
    /// snapshot fault priority over a subsequent coordinator failure.
    fn keep_fault(&self, fault: LtoCacheFault) {
        let mut slot = self.io_error.borrow_mut();
        if slot.is_none() {
            *slot = Some(fault);
        }
    }

    pub(super) fn into_touched_keys(self) -> (GuardedVec<'static, blaze_cas::Key>, GuardedVec<'static, blaze_cas::Key>) {
        (self.touched_program.into_inner(), self.touched_toolchain.into_inner())
    }

    fn record_touched(&self, is_toolchain: bool, cas_key: blaze_cas::Key) {
        if is_toolchain {
            self.touched_toolchain.borrow_mut().push(cas_key);
        } else {
            self.touched_program.borrow_mut().push(cas_key);
        }
    }
}

impl<D: blaze_core::Driver> ExportLtoCache for HomeLtoCache<'_, '_, '_, '_, '_, '_, '_, '_, '_, '_, D> {
    fn lir_key(&self, row: usize, machine: ExportLtoMachine) -> Option<[u8; 32]> {
        if machine == self.row_lir_machine {
            if let Some(Some(precomputed)) = self.row_lir_keys.get(row).copied() {
                return Some(precomputed);
            }
        }
        let content_key = match *self.outcomes.get(row)? {
            RowOutcome::Keyed(key) | RowOutcome::LirStubKeyed(key) => key,
            RowOutcome::Unkeyed(_) | RowOutcome::LirStub { .. } | RowOutcome::Lto { .. }
            | RowOutcome::LtoCached(_) | RowOutcome::UnbuiltStub(_) | RowOutcome::DeadStripped
            | RowOutcome::SkippedColdLazy | RowOutcome::Failed => return None,
        };
        let tabled = self.walk.tabled(row);
        let body = self.ids.body_check(tabled)?;
        if body.reads.is_empty() {
            return None;
        }
        let ctx = crate::code_pool::LirKeyCtx::from_body(self.producer, machine, self.walk.symbol(row), body);
        Some(ctx.key_for(content_key))
    }

    fn unkeyed_lir(&self, row: usize) -> Option<&[u8]> {
        match self.outcomes.get(row)? {
            RowOutcome::LirStub { lir: Some(bytes), .. } => Some(bytes.as_slice()),
            RowOutcome::LirStub { lir: None, .. } | RowOutcome::Keyed(_) | RowOutcome::LirStubKeyed(_)
            | RowOutcome::Unkeyed(_) | RowOutcome::Lto { .. } | RowOutcome::LtoCached(_)
            | RowOutcome::UnbuiltStub(_) | RowOutcome::DeadStripped | RowOutcome::SkippedColdLazy
            | RowOutcome::Failed => None,
        }
    }

    fn producer_digest(&self) -> Option<LtoProducerId> {
        Some(self.producer)
    }

    fn sync_reader(&self) -> Option<&dyn ExportLtoSyncReader> {
        if self.io_error.borrow().is_some() {
            return None;
        }
        self.sync_reader.as_ref().map(|r| r as &dyn ExportLtoSyncReader)
    }

    fn get(&self, key: [u8; 32], alloc: SharedAlloc<'static>) -> Option<Vec<u8, SharedAlloc<'static>>> {
        let mut out = None;
        if self.get_slice_with(key, &mut |bytes| {
            let mut copy = Vec::with_capacity_in(bytes.len(), alloc);
            copy.extend_from_slice(bytes);
            out = Some(copy);
        })? {
            self.touch_with_class(false, key);
        }
        out
    }

    fn get_slice_with(&self, key: [u8; 32], on_hit: &mut dyn FnMut(&[u8])) -> Option<bool> {
        if self.io_error.borrow().is_some() {
            return Some(false);
        }
        let cas_key = blaze_cas::Key(blaze_ids::ContentId(key));
        let mut bad_tag: Option<blaze_keyed::kind::Tag> = None;
        // Use `with_bytes` (non-lending) so reading an uncommitted put never pins the shared arena
        // past commit.
        match self.lent.with_bytes(&cas_key, |tag, _ns, bytes| {
            if !blaze_keyed::kind::ReservedTag::Code.is(tag) {
                bad_tag = Some(tag);
                return;
            }
            on_hit(bytes);
        }) {
            Ok(Some(())) => {
                if let Some(tag) = bad_tag {
                    self.keep_fault(LtoCacheFault::Tag { key, tag });
                    return Some(false);
                }
                Some(true)
            }
            Ok(None) => Some(false),
            Err(why) => {
                let why = self.format_lent(why);
                self.keep_fault(LtoCacheFault::Read { key, why });
                Some(false)
            }
        }
    }

    fn put(&self, key: [u8; 32], bytes: &[u8]) {
        self.put_with_class(false, key, bytes);
    }

    fn put_with_class(&self, is_toolchain: bool, key: [u8; 32], bytes: &[u8]) {
        self.put_batch(&[(is_toolchain, key, bytes)]);
    }

    fn put_batch(&self, items: &[(bool, [u8; 32], &[u8])]) {
        if items.is_empty()
            || self.io_error.borrow().is_some()
            || self.sync_reader.as_ref().map_or(false, |r| r.fault.lock().is_some())
        {
            return;
        }
        let par = crate::store::CxPar::with_workers(self.cx, self.workers);
        if self.lent.uncommitted_bytes() > EXPORT_LTO_COMMIT_BYTES {
            if let Err(why) = self.lent.commit_par(&par) {
                let why = self.format_lent(why);
                self.keep_fault(LtoCacheFault::Commit { why });
                return;
            }
        }
        let code_tag = blaze_keyed::kind::ReservedTag::Code.tag();
        let shared = self.heap.shared();
        use blaze_cas::plain::Par as _;
        let crc_chunks = par.map_range(items.len(), 64, shared, |lo, hi| {
            let mut local: Vec<u32, SharedAlloc<'static>> =
                Vec::with_capacity_in(hi.saturating_sub(lo), shared);
            if let Some(slice) = items.get(lo..hi) {
                for &(_, key, bytes) in slice {
                    local.push(blaze_cas::plain::record_crc(
                        &blaze_ids::ContentId(key),
                        code_tag,
                        bytes,
                    ));
                }
            }
            local
        });
        let mut local_items = GuardedVec::with_capacity_in(items.len(), shared.local());
        let mut public_items = GuardedVec::new_in(shared.local());
        let mut idx = 0usize;
        for chunk in crc_chunks {
            for crc in chunk {
                if let Some(&(is_toolchain, key, bytes)) = items.get(idx) {
                    let cas_key = blaze_cas::Key(blaze_ids::ContentId(key));
                    if is_toolchain && crate::store::TRUSTED_BUILDER {
                        public_items.push((cas_key, code_tag, bytes, crc));
                    } else {
                        local_items.push((cas_key, code_tag, bytes, crc));
                    }
                }
                idx = idx.saturating_add(1);
            }
        }
        for (namespace, batch) in [
            (blaze_cas::plain::Namespace::LOCAL, local_items.as_slice()),
            (blaze_cas::plain::Namespace::PUBLIC, public_items.as_slice()),
        ] {
            if let Err((fail_idx, why)) = self.lent.put_batch_with_crc(namespace, batch, &par) {
                let fail_key = batch.get(fail_idx).map_or([0u8; 32], |it| it.0.0.0);
                let why = self.format_lent(why);
                self.keep_fault(LtoCacheFault::Write { key: fail_key, why });
                return;
            }
        }
        for &(is_toolchain, key, _) in items {
            self.record_touched(is_toolchain, blaze_cas::Key(blaze_ids::ContentId(key)));
        }
    }

    fn touch_with_class(&self, is_toolchain: bool, key: [u8; 32]) {
        self.record_touched(is_toolchain, blaze_cas::Key(blaze_ids::ContentId(key)));
    }

    fn progress_sink(&self) -> Option<&dyn LtoProgressSink> {
        self.progress.map(|p| p as &dyn LtoProgressSink)
    }

    fn now_ns(&self) -> u64 {
        self.phases.since(self.began)
    }
}

/// Every emitted-code key hashes this table. Use the same export roots as
/// `LazyProgram::from_records` even when the walk never constructed a serial program.
fn resolve_export_bound_routines<'n>(
    records: &'n blaze_ladder::front2::source::Records<'n>,
    alloc: Alloc<'_>,
    shared_alloc: Alloc<'static>,
) -> Result<builtins_shim::Bound, blaze_ladder::symbols::SymbolError> {
    let roots = if records.crate_count() > 0 { &[0usize][..] } else { &[][..] };
    let found = builtins_shim::find(records, roots, alloc);
    let ground = blaze_typeck::PortableTys::new_in(alloc);
    builtins_shim::Bound::new(found, &ground, shared_alloc)
}

/// Zero-fallback [`ExportLirBuilder`] for `blaze build --release` / `--standalone` (Rule 3):
/// `export_walk` persists every keyed `BLZLIR03` atomically before its `BLZLRS01` stub and
/// carries every unkeyed `BLZLIR03` in `RowOutcome::LirStub::lir`, so export LTO must never
/// silently re-lower on a cache miss.
struct NoFallbackLirBuilder<'w> {
    walk: &'w Walk<'w>,
    bound_routines: builtins_shim::Bound,
}

impl ExportLirBuilder for NoFallbackLirBuilder<'_> {
    fn build_lir_batch(
        &mut self,
        rows: &[usize],
        _machine: ExportLtoMachine,
        _shared: SharedAlloc<'static>,
        _alloc: Alloc<'_>,
    ) -> Result<
        Vec<
            (
                blaze_ladder::run::make_one::BuiltLir<SharedAlloc<'static>>,
                Vec<(ItemKey, Vec<u8, SharedAlloc<'static>>), SharedAlloc<'static>>,
            ),
            SharedAlloc<'static>,
        >,
        blaze_ladder::run::make_one::export_lto::ExportLtoError,
    > {
        let symbol = rows.first().map_or([0u8; 32], |&row| self.walk.symbol(row).0);
        Err(blaze_ladder::run::make_one::export_lto::ExportLtoError::MissingBuiltLir { symbol })
    }

    fn prepare_routines(
        &self,
    ) -> Result<Option<blaze_ladder::front2::builtins_shim::BoundRef<'_>>, blaze_ladder::code_records::CodeRecordError> {
        Ok(Some(self.bound_routines.as_ref()))
    }
}

/// Resolves the effective [`AotTierPolicy`] for standalone AOT export (Rule 3, Rule 16):
/// - `--opt-all` always optimizes every non-`#[cold]`, non-`#[noreturn]` function with `EmitProfile::Opt`.
/// - With a persisted `BPG1` profile, `PgoGated` promotes bodies at or above the 95% cumulative
///   PGO weight cutoff to `EmitProfile::Opt`. The configured threshold caps the cutoff.
/// - Below the cutoff, eligible static hot-loop cores take `EmitProfile::Opt` and eligible
///   simple loops take `EmitProfile::MidOpt`.
/// - Without a profile, `NoPgoBehavior::StaticLoopsOnly` promotes static hot-loop cores to
///   `EmitProfile::Opt` and simple loops to `EmitProfile::MidOpt`. Other bodies use the baseline tier.
pub(super) const fn select_export_tier_policy(
    opt_all: bool,
    fast_dev: bool,
    has_pgo: bool,
) -> blaze_ladder::run::make_one::export_lto::AotTierPolicy {
    use blaze_ladder::run::make_one::export_lto::AotTierPolicy;
    if opt_all {
        AotTierPolicy::OptAll
    } else if fast_dev {
        AotTierPolicy::fast_dev().resolve(has_pgo)
    } else {
        AotTierPolicy::pgo_gated_default().resolve(has_pgo)
    }
}

/// Distinguish an invalid record from valid code with unresolved position slots.
fn positionless_opt_record(bytes: &[u8]) -> Result<bool, blaze_tier::record::FormError> {
    Ok(read_record(bytes)?.position_slots() == 0)
}

#[cfg(test)]
pub(super) fn is_positionless_opt_record(bytes: &[u8]) -> bool {
    matches!(positionless_opt_record(bytes), Ok(true))
}

/// Persists a position-free `bzcode10` (V2) or `bzcode09` (V1) toolchain opt record into
/// `Namespace::PUBLIC` CAS at `opt_key` and records the saved key in `dep_typed_toolchain` for
/// GC rooting. Returns `Ok(true)` when the key was persisted or confirmed already present under
/// `ReservedTag::Code`, and `Ok(false)` for unresolved position slots. Invalid code is an error.
pub(super) fn persist_public_toolchain_opt_record<D: blaze_core::Driver>(
    lent: &blaze_cas::plain::Lent<D, crate::store::plain_place::StoreAlloc>,
    opt_key: blaze_cas::Key,
    record: &[u8],
    dep_typed_toolchain: &mut crate::guarded::Scratch<'_, blaze_cas::Key>,
    heap: &'static blaze_own::Heap,
) -> Result<bool, CliError> {
    let positionless = positionless_opt_record(record).map_err(|why| {
        let shown = ErrorText::format(format_args!("invalid public toolchain opt record {:?}: {why}", opt_key.0), heap.alloc());
        box_err(ExportCliError::Lto { shown }, heap)
    })?;
    if !positionless {
        return Ok(false);
    }
    if lent.uncommitted_bytes() > EXPORT_LTO_COMMIT_BYTES {
        lent.commit().map_err(|why| {
            box_err(ExportCliError::KeepStore { class: "public toolchain opt commit", why }, heap)
        })?;
    }
    let (saved, _) = crate::own_process::save_opt_cas_public(lent, opt_key, record).map_err(|why| {
        box_err(ExportCliError::KeepStore { class: "public toolchain opt code", why }, heap)
    })?;
    with alloc = heap.alloc() { dep_typed_toolchain.push(saved); }
    Ok(true)
}

/// Borrow the verified store bytes until a profile merge or stale remap supplies
/// a new buffer from the BPG1 encoder.
pub(super) enum ResolvedBpg1<'pgo, 'a> {
    Original(&'pgo [u8]),
    Encoded(Vec<u8, Alloc<'a>>),
}

impl ResolvedBpg1<'_, '_> {
    #[inline]
    pub(super) fn as_slice(&self) -> &[u8] {
        match self {
            ResolvedBpg1::Original(bytes) => bytes,
            ResolvedBpg1::Encoded(bytes) => bytes.as_slice(),
        }
    }
}

/// Export PGO inputs resolved prior to whole-program ThinLTO:
/// - `bpg1`: validated `BPG1` bytes (with 2-tier stale matching applied when stale hits occurred).
/// - `stale_stats`: causal hit/miss counters from 2-tier stale resolution (Rule 23).
/// - `bpg2_loaded`: whether a verified `BPG2` branch-entropy / value-specialization sidecar was
///   loaded from CAS and rooted in `dep_typed_program`.
pub(super) struct PreparedExportPgo<'pgo, 'a> {
    pub(super) bpg1: Option<ResolvedBpg1<'pgo, 'a>>,
    pub(super) stale_stats: blaze_lir::pgo::StaleMatchStats,
    pub(super) bpg2_loaded: bool,
}

/// Loads and strictly validates any persisted `BPG2` sidecar alongside `BPG1` under `build_shape`
/// (rooting its CAS keys in `dep_typed_program` and refusing corrupt bytes loudly, Rule 3), and
/// applies 2-tier Wax/BOLT-style stale-profile matching to `persisted_pgo` against
/// `current_identities`.
pub(super) fn prepare_export_pgo<'pgo, 'a, D: blaze_core::Driver>(
    lent: &blaze_cas::plain::Lent<D, crate::store::plain_place::StoreAlloc>,
    build_shape: blaze_ids::ContentId,
    persisted_pgo: Option<ResolvedBpg1<'pgo, 'a>>,
    current_identities: &[blaze_lir::pgo::BodyIdentity],
    dep_typed_program: &mut crate::guarded::Scratch<'_, blaze_cas::Key>,
    alloc: Alloc<'a>,
    heap: &'static blaze_own::Heap,
) -> Result<PreparedExportPgo<'pgo, 'a>, CliError> {
    let bpg2_ptr = crate::pgo_store::bpg2_ptr_key(build_shape);
    let bpg2_loaded = match crate::pgo_store::load_bpg2(lent, &bpg2_ptr, alloc) {
        Ok(Some((bpg2_rec_key, _bpg2_bytes))) => {
            with alloc = heap.alloc() { dep_typed_program.push(bpg2_ptr); }
            with alloc = heap.alloc() { dep_typed_program.push(bpg2_rec_key); }
            true
        }
        Ok(None) => false,
        Err(why) => return Err(box_err(ExportCliError::Pgo(why), heap)),
    };

    let mut stale_stats = blaze_lir::pgo::StaleMatchStats::ZERO;
    let bpg1 = match persisted_pgo {
        Some(raw_bytes) => {
            if current_identities.is_empty() {
                let _ = blaze_lir::pgo::PgoSiteTable::decode(raw_bytes.as_slice(), alloc)
                    .map_err(|why| {
                        box_err(
                            ExportCliError::Pgo(crate::pgo_store::PgoStoreError::Decode(why)),
                            heap,
                        )
                    })?;
                Some(raw_bytes)
            } else {
                let (resolved_bytes, stats) = crate::pgo_store::resolve_bpg1_with_stale(
                    raw_bytes.as_slice(),
                    current_identities,
                    blaze_lir::pgo::StaleMatchPolicy::DEFAULT,
                    alloc,
                )
                .map_err(|why| {
                    box_err(
                        ExportCliError::Pgo(crate::pgo_store::PgoStoreError::Decode(why)),
                        heap,
                    )
                })?;
                stale_stats = stats;
                if stats.total_stale_hits() > 0 {
                    Some(ResolvedBpg1::Encoded(resolved_bytes))
                } else {
                    Some(raw_bytes)
                }
            }
        }
        None => None,
    };

    Ok(PreparedExportPgo { bpg1, stale_stats, bpg2_loaded })
}

/// Outputs of whole-program all-crate ThinLTO + post-LTO extra walk ([`run_export_lto_phase`]).
pub(super) struct ExportLtoPhaseOut {
    pub(super) lto_times: ExportLtoTimes,
    pub(super) lto_bodies: usize,
    pub(super) lto_inlined: usize,
    pub(super) lto_hot_symbols: blaze_ladder::Covariant<'static, blaze_own::cap::Vec<CodeSymbol>>,
    pub(super) lto_profile_digest: [u8; 32],
    pub(super) lto_touched_keys: GuardedVec<'static, blaze_cas::Key>,
    pub(super) lto_touched_toolchain_any: bool,
    pub(super) extra_walked: bool,
}

enum ToolchainOpt<'r> {
    Cached(blaze_cas::Key),
    Inline(&'r [u8]),
}

enum DirectCallSource<'r> {
    Record(&'r [u8]),
    LirStub(LirStubView<'r>),
}

/// Both graph callbacks are infallible. Validate their common input before admitting
/// an instance, so a malformed entry cannot change its LIR-only status or erase edges.
fn direct_call_source<'r>(
    codes: &'r dyn blaze_ladder::code_records::CodeStore,
    outcome: &'r RowOutcome,
    symbol: [u8; 32],
    frame: &Frame,
    heap: &'static blaze_own::Heap,
) -> Result<Option<DirectCallSource<'r>>, CliError> {
    let decode = |what, why: &dyn core::fmt::Display| {
        let shown = owned_fmt(format_args!("{why}"), frame, heap.alloc());
        box_err(ExportCliError::Decode { symbol, what, shown }, heap)
    };
    let stub = |bytes: &'r [u8]| {
        LirStubView::read(bytes)
            .map(DirectCallSource::LirStub)
            .map_err(|why| decode("LIR stub", &why))
    };
    let unexpected = |state: &str| {
        let shown = owned_fmt(
            format_args!("unexpected {state} outcome for LTO instance {symbol:02x?}"),
            frame,
            heap.alloc(),
        );
        box_err(ExportCliError::Lto { shown }, heap)
    };
    let record = match outcome {
        RowOutcome::Keyed(key) | RowOutcome::LirStubKeyed(key) => {
            let entry = entry_of(codes, *key)
                .map_err(|why| {
                    let shown = owned_fmt(format_args!("{why}"), frame, heap.alloc());
                    box_err(ExportCliError::Store { symbol, shown }, heap)
                })?
                .ok_or_else(|| box_err(ExportCliError::MissingEntry { symbol }, heap))?;
            if matches!(outcome, RowOutcome::LirStubKeyed(_)) || entry.starts_with(LIR_STUB_MAGIC) {
                return stub(entry).map(Some);
            }
            statics::entry_record(entry).map_err(|why| decode("code entry", &why))?
        }
        RowOutcome::Unkeyed(bytes) => {
            statics::entry_record(bytes.as_slice()).map_err(|why| decode("code entry", &why))?
        }
        RowOutcome::LirStub { stub: bytes, .. } => return stub(bytes.as_slice()).map(Some),
        RowOutcome::Lto { record, .. } => record.as_slice(),
        RowOutcome::UnbuiltStub(_) => return Ok(None),
        RowOutcome::LtoCached(_) => return Err(unexpected("LtoCached")),
        RowOutcome::DeadStripped => return Err(unexpected("DeadStripped")),
        RowOutcome::SkippedColdLazy => return Err(unexpected("SkippedColdLazy")),
        RowOutcome::Failed => return Err(unexpected("Failed")),
    };
    read_record(record).map_err(|why| decode("code record", &why))?;
    Ok(Some(DirectCallSource::Record(record)))
}

/// Phase 2 of `export_program`: runs whole-program all-crate ThinLTO + host-ISA opt emission,
/// persists walk-built `BLZLIR03` payloads, walks any post-LTO newly discovered symbols, flushes
/// pending dep/toolchain records, and releases walk-only buffers before assembly/linking.
#[inline(never)]
#[expect(clippy::too_many_arguments, reason = "export LTO phase borrows command-scoped build tables and consumes walk-only state before assembly")]
pub(super) fn run_export_lto_phase<'a, 'f, 'p, 'n, D: blaze_core::Driver>(
    cx: &Cx,
    workers: core::num::NonZeroU32,
    clock: &bstd::clock::Clock,
    root: &bstd::fs::Dir<bstd::fs::ReadWrite>,
    crates: run_names::RunCrates<'_>,
    sync_typed: crate::engine_body_record::SyncTypedFrom<'_>,
    dep_air_pool: &DepBodyIrPool,
    shared_front: &SharedLazyFrontHandle,
    impl_shelf: Option<&dyn blaze_ladder::front2::buckets::ShelfSource>,
    records: &'n blaze_ladder::front2::source::Records<'n>,
    maker_procs: &dyn crate::job_texts::ProcsByNeed<'p>,
    list: &blaze_world::crate_list::CrateList<'_>,
    ids: &crate::run_ids::RunIds<'_>,
    builder: &blaze_ladder::code_records::Builder,
    isa: blaze_emit::Isa,
    opt_all: bool,
    fast_dev: bool,
    failure_policy: crate::code_pool::FailurePolicy,
    lto_mode: blaze_api::LtoMode,
    maker_entry: Option<ItemKey>,
    maker_start: blaze_ladder::run::special::MakerStart,
    roots_entry: CodeSymbol,
    export_workers: usize,
    root_count: usize,
    build_shape: blaze_ids::ContentId,
    today: &crate::start_list::Today,
    closed_crates_digest: [u8; 32],
    lto_producer: LtoProducerId,
    lto_began: bstd::clock::Instant,
    walk: &mut Walk<'a>,
    next_row: &mut usize,
    lent: &blaze_cas::plain::Lent<D, crate::store::plain_place::StoreAlloc>,
    codes: &mut HomeCodeStore<'_, D>,
    row_lir_keys: crate::guarded::Scratch<'static, Option<[u8; 32]>>,
    persisted_pgo: Option<ResolvedBpg1<'_, 'static>>,
    mut pending_typed_batches: Vec<crate::engine_body_record::WorkerTypedBatch, SharedAlloc<'static>>,
    mut pending_body_ir_puts: Vec<DepBodyIrRecord, SharedAlloc<'static>>,
    dep_typed_program: &mut crate::guarded::Scratch<'a, blaze_cas::Key>,
    dep_typed_toolchain: &mut crate::guarded::Scratch<'a, blaze_cas::Key>,
    maker: &mut SerialMaker<'n, crate::run_ids::Runnable, SharedTyping<crate::engine_body_record::StoreTyped<'n>>>,
    mut verified: crate::test_cache::VerifiedCache,
    mut edge_recorder: WalkEdgeRecorder<'a>,
    mut scratch: Scratch<'a>,
    mut row_scratch: Frame,
    outcomes: &mut crate::guarded::Scratch<'a, RowOutcome>,
    counts: &mut ExportWalkCounts,
    top_stats: Option<&mut CompileTopStats>,
    phases: &Phases,
    err: &bstd::out::Out,
    watch: &(dyn blaze_screen::Watch + Sync),
    bin_label: &str,
    frame: &'f Frame,
    heap: &'static blaze_own::Heap,
) -> Result<ExportLtoPhaseOut, CliError> {
    // Whole-program all-crate bottom-up content-addressed ThinLTO + host-ISA opt emission across
    // `Workspace`, `Locked` third-party dependencies, and `Toolchain` (`core`/`alloc`/`std`)
    // (cached in `Namespace::LOCAL` under Merkle SCC keys `BLZOLT01`, never polluting portable
    // `HomeCodeStore`).
    let lto_workers = usize::try_from(workers.get().min(cx.workers())).unwrap_or(1).max(1);
    let _opt_phase = crate::code_pool::enter_active_phase(
        crate::code_pool::BuildPhase::Opt,
        u32::try_from(lto_workers).unwrap_or(u32::MAX),
        "export_lto",
    );
    watch.see(blaze_screen::Step::Began(blaze_screen::Stage::Lto));
    let lto_hint = match lto_mode {
        blaze_api::LtoMode::Thin => "thin-lto",
        blaze_api::LtoMode::Full => "full-lto",
    };
    report_build_activity(
        watch,
        "lto",
        bin_label,
        Some((0, outcomes.len())),
        lto_workers,
        lto_hint,
        0,
    );
    let alloc = heap.alloc();
    let mut eligible_rows = with alloc = alloc { crate::guarded::Scratch::with_capacity(outcomes.len()) };
    let mut row_call_sources = with alloc = alloc { crate::guarded::Scratch::with_capacity(outcomes.len()) };
    for (row, outcome) in outcomes.iter().enumerate() {
        let call_src = if walk.kind(row) == RowKind::Instance {
            direct_call_source(&*codes, outcome, walk.symbol(row).0, frame, heap)?
        } else {
            None
        };
        if call_src.is_some() {
            with alloc = alloc { eligible_rows.push(row); }
        }
        with alloc = alloc { row_call_sources.push(call_src); }
    }
    let mut current_pgo_identities = with alloc = alloc {
        crate::guarded::Scratch::with_capacity(if persisted_pgo.is_some() { eligible_rows.len() } else { 0 })
    };
    if persisted_pgo.is_some() {
        for &row in eligible_rows.as_slice() {
            let sym = walk.symbol(row).0;
            with alloc = alloc {
                current_pgo_identities.push(blaze_lir::pgo::BodyIdentity {
                    body: blaze_lir::body::BodyId(sym),
                    item_path_hash: sym,
                    cfg_shape_digest: [0u8; 32],
                });
            }
        }
    }
    let prepared_pgo = prepare_export_pgo(
        lent,
        build_shape,
        persisted_pgo,
        current_pgo_identities.as_slice(),
        dep_typed_program,
        heap.alloc(),
        heap,
    )?;
    drop(current_pgo_identities);
    let _ = (prepared_pgo.stale_stats.total_stale_hits(), prepared_pgo.bpg2_loaded);
    let mut lto_opts = blaze_ladder::run::make_one::export_lto::ExportLtoOpts::for_export(isa);
    lto_opts.lto_mode = match lto_mode {
        blaze_api::LtoMode::Thin => ExportLtoMode::Thin,
        blaze_api::LtoMode::Full => ExportLtoMode::Full,
    };
    lto_opts.tier_policy = select_export_tier_policy(opt_all, fast_dev, prepared_pgo.bpg1.is_some());
    lto_opts.machine = export_lto_machine(isa);
    let lto_machine_features = lto_opts.machine.features;
    // The plain JIT key cannot represent a profile, a baseline tier, or whole-program
    // calling conventions. Keep those artifacts under their own LTO keys.
    let publish_plain = crate::store::TRUSTED_BUILDER && opt_all
        && prepared_pgo.bpg1.is_none() && lto_mode == blaze_api::LtoMode::Thin;
    lto_opts.pgo_bytes = prepared_pgo.bpg1.as_ref().map(ResolvedBpg1::as_slice);
    let lto_runner = CliLtoRunner { cx, clock, workers };
    let lto_progress = CliLtoProgress::new(
        watch,
        clock,
        lto_began,
        bin_label,
        &*walk,
        records,
        lto_workers,
        heap.shared(),
    );
    let lto_cache = HomeLtoCache::new(
        cx,
        workers,
        lent,
        &*walk,
        outcomes.as_slice(),
        ids,
        lto_producer,
        phases,
        lto_began,
        frame,
        heap,
        lto_opts.machine,
        row_lir_keys.as_slice(),
        Some(&lto_progress),
    );
    let lto_out = {
        let _lto_span = cx.span("export: all-crate LTO");
        let bound_routines = resolve_export_bound_routines(records, alloc, heap.alloc())
            .map_err(|why| {
                let shown = owned_fmt(format_args!("binding export routines: {why}"), frame, heap.alloc());
                box_err(ExportCliError::Lto { shown }, heap)
            })?;
        let mut lir_builder = NoFallbackLirBuilder { walk: &*walk, bound_routines };
        let row_sources_slice = row_call_sources.as_slice();
        let arch = lto_opts.machine.arch;
        let result = optimize_export_all_par_with_calls(
            &*walk,
            eligible_rows.as_slice(),
            |row| ids.grain(walk.tabled(row)) == Some(crate::run_ids::Grain::Workspace),
            |row| ids.grain(walk.tabled(row)) == Some(crate::run_ids::Grain::Toolchain),
            |row| matches!(row_sources_slice.get(row), Some(Some(DirectCallSource::LirStub(_)))),
            |row, node_by_sym, out, scratch| match row_sources_slice.get(row).and_then(Option::as_ref) {
                Some(DirectCallSource::Record(rec_bytes)) => {
                    with alloc = scratch { extract_direct_calls(rec_bytes, arch, node_by_sym, out); }
                }
                Some(DirectCallSource::LirStub(view)) => {
                    out.clear();
                    view.each_direct_call(|sym| {
                        if let Some(&node_idx) = node_by_sym.get(&sym) {
                            if let Ok(node_u32) = u32::try_from(node_idx) {
                                with alloc = scratch { out.push(node_u32); }
                            }
                        }
                    });
                }
                None => out.clear(),
            },
            &mut lir_builder,
            lto_opts,
            heap.shared(),
            heap.alloc(),
            &lto_runner,
            &lto_cache,
        );
        if let Some(cache_err) = lto_cache.take_error() {
            return Err(box_err(ExportCliError::LtoCache(cache_err), heap));
        }
        result.map_err(|why| {
            if let Some(by) = bstd::procs::CancelToken::active().reason() {
                return box_err(ExportCliError::Interrupted(by), heap);
            }
            let shown = if let blaze_ladder::run::make_one::export_lto::ExportLtoError::Record { symbol, .. } = &why {
                let item = walk.row_of(&CodeSymbol(*symbol))
                    .and_then(|r| records.key_beginning(walk.tabled(r).0.to_be_bytes()))
                    .map(|lib| blaze_ladder::front2::item_shown::ItemShown::of_lib(records, lib));
                if let Some(path) = item.as_ref().and_then(|item| item.path()) {
                    owned_fmt(format_args!("{why} (item `{path}`)"), frame, heap.alloc())
                } else {
                    owned_fmt(format_args!("{why}"), frame, heap.alloc())
                }
            } else {
                owned_fmt(format_args!("{why}"), frame, heap.alloc())
            };
            box_err(ExportCliError::Lto { shown }, heap)
        })?
    };
    crate::check_cancelled()?;
    drop(row_call_sources);
    drop(eligible_rows);
    drop(prepared_pgo);
    let (lto_touched_keys, lto_touched_toolchain) = lto_cache.into_touched_keys();
    drop(lto_progress);
    drop(row_lir_keys);
    let lto_touched_toolchain_any = !lto_touched_toolchain.is_empty();
    with alloc = heap.alloc() { dep_typed_toolchain.extend_from_slice(lto_touched_toolchain.as_slice()); }
    let lto_times = lto_out.times;
    let lto_bodies = lto_out.optimized_bodies;
    let lto_inlined = lto_out.total_inlined;
    let lto_hot_symbols = lto_out.hot_symbols;
    let lto_profile_digest = lto_out.profile_digest;
    let mut extra_roots: GuardedVec<'_, (Option<usize>, ItemKey, Vec<u8, SharedAlloc<'static>>)> =
        GuardedVec::new_in(heap.alloc());
    let mut publish_toolchain = |row, inlined_bodies: usize, source: ToolchainOpt<'_>| -> Result<(), CliError> {
        // An LTO row carries only a count, not the callee identities needed for BZSI.
        if !publish_plain || inlined_bodies != 0
            || ids.grain(walk.tabled(row)) != Some(crate::run_ids::Grain::Toolchain)
        {
            return Ok(());
        }
        let Some(base_key) = walk.key(row) else { return Ok(()) };
        let symbol = walk.symbol(row).0;
        let opt_key = crate::own_process::opt_ptr_key(symbol, base_key.0.0, isa, lto_machine_features, lto_producer);
        let record = match source {
            ToolchainOpt::Inline(record) => record,
            ToolchainOpt::Cached(cas_key) => {
                let held = lent.get(&cas_key)
                    .map_err(|why| {
                        box_err(ExportCliError::KeepStore { class: "public toolchain opt code read", why }, heap)
                    })?
                    .ok_or_else(|| box_err(ExportCliError::MissingEntry { symbol }, heap))?;
                if !blaze_keyed::kind::ReservedTag::Code.is(held.tag) {
                    let fault = LtoCacheFault::Tag { key: cas_key.0.0, tag: held.tag };
                    return Err(box_err(ExportCliError::LtoCache(fault), heap));
                }
                decode_lto_scc_header(held.bytes)
                    .ok_or_else(|| {
                        let shown = owned_str("corrupt BLZOLT01 record", heap.alloc());
                        box_err(ExportCliError::Decode { symbol, what: "BLZOLT01 header", shown }, heap)
                    })?
                    .record
            }
        };
        persist_public_toolchain_opt_record(lent, opt_key, record, dep_typed_toolchain, heap)?;
        Ok(())
    };
    for row_res in lto_out.rows {
        let index = match &row_res {
            LtoRowResult::Cached { row, .. } | LtoRowResult::DeadStripped { row, .. } => *row,
            LtoRowResult::Inline(body) => body.row,
        };
        let slot = outcomes.get_mut(index).ok_or_else(|| {
            let shown = owned_fmt(format_args!("LTO returned out-of-range walk row {index}"), frame, heap.alloc());
            box_err(ExportCliError::Lto { shown }, heap)
        })?;
        match row_res {
            LtoRowResult::Cached { row, cache_key, inlined_bodies, .. } => {
                let cas_key = blaze_cas::Key(blaze_ids::ContentId(cache_key));
                publish_toolchain(row, inlined_bodies, ToolchainOpt::Cached(cas_key))?;
                *slot = RowOutcome::LtoCached(cas_key);
            }
            LtoRowResult::Inline(body) => {
                publish_toolchain(body.row, body.inlined_bodies, ToolchainOpt::Inline(body.record.as_slice()))?;
                *slot = RowOutcome::Lto {
                    record: body.record,
                    vtable_data: body.vtable_data,
                };
                for (tabled, name_bytes) in body.extra_declared {
                    extra_roots.push((None, tabled, name_bytes));
                }
            }
            LtoRowResult::DeadStripped { .. } => *slot = RowOutcome::DeadStripped,
        }
    }
    for (declarer_row, tabled, name_bytes) in lto_out.extra_walk_instances {
        extra_roots.push((Some(declarer_row), tabled, name_bytes));
    }
    // LPT ordering for post-LTO discovered roots (largest generic instance name first,
    // deterministic tie-break by `(tabled, name_bytes, declarer_row)`, Rule 25).
    extra_roots.sort_unstable_by(|a, b| {
        b.2.len()
            .cmp(&a.2.len())
            .then_with(|| a.1.cmp(&b.1))
            .then_with(|| a.2.as_slice().cmp(b.2.as_slice()))
            .then_with(|| a.0.cmp(&b.0))
    });
    for (declarer_row, tabled, name_bytes) in extra_roots {
        let reached = match declarer_row {
            Some(parent) => walk.root_from::<RunError>(parent, (tabled, name_bytes.as_slice()), MOST_WALKED),
            None => walk.root::<RunError>((tabled, name_bytes.as_slice()), MOST_WALKED),
        };
        reached.map_err(|why| {
            box_err(
                ExportCliError::Walk { symbol: roots_entry.0, shown: owned_fmt(format_args!("{why}"), frame, heap.alloc()) },
                heap,
            )
        })?;
    }
    for item in lto_out.extra_walk_statics {
        walk.root_static::<RunError>(item, MOST_WALKED).map_err(|why| {
            box_err(
                ExportCliError::Walk { symbol: roots_entry.0, shown: owned_fmt(format_args!("{why}"), frame, heap.alloc()) },
                heap,
            )
        })?;
    }
    for item in lto_out.extra_walk_tls {
        walk.root_thread_local::<RunError>(item, MOST_WALKED).map_err(|why| {
            box_err(
                ExportCliError::Walk { symbol: roots_entry.0, shown: owned_fmt(format_args!("{why}"), frame, heap.alloc()) },
                heap,
            )
        })?;
    }
    maker.set_emit_mode(EmitMode::Full);
    let mut extra_walked = false;
    if *next_row < walk.len() {
        extra_walked = true;
        let extra_workers = if walk.len().saturating_sub(*next_row) >= EXPORT_PAR_MIN_MISSES {
            export_workers
        } else {
            0
        };
        let mut extra_row_lir_keys = with alloc = heap.alloc() { crate::guarded::Scratch::new() };
        let mut extra_row_depths = GuardedVec::new_in(heap.alloc());
        let extra_failures = crate::code_pool::WalkFailureCollector::new_in(heap.shared());
        walk_remaining_parallel(
            cx,
            clock,
            root,
            crates,
            sync_typed,
            dep_air_pool,
            shared_front,
            impl_shelf,
            maker_procs,
            list,
            ids,
            builder,
            maker_entry,
            maker_start,
            extra_workers,
            root_count,
            walk,
            next_row,
            lent,
            codes,
            &mut extra_row_lir_keys,
            &mut pending_typed_batches,
            &mut pending_body_ir_puts,
            dep_typed_program,
            dep_typed_toolchain,
            maker,
            &mut verified,
            &mut edge_recorder,
            &mut scratch,
            outcomes,
            &mut counts.compiled,
            &mut counts.cached,
            &mut counts.unkeyed,
            &mut counts.stubs,
            &mut counts.failed,
            &mut counts.verify_ns,
            &mut counts.hot_selected,
            &mut counts.cold_skipped,
            &mut counts.pgo_hot_hits,
            &mut counts.fast_dev_bodies,
            &mut counts.balanced_bodies,
            None,
            &mut extra_row_depths,
            failure_policy,
            &extra_failures,
            top_stats,
            None,
            watch,
            bin_label,
            &mut row_scratch,
            frame,
            heap,
        )?;
        if !extra_failures.is_empty() {
            let mut report = blaze_own::String::new_in(heap.shared());
            let (total, unique_signatures) = extra_failures
                .format_dedup_report(failure_policy, &mut report)
                .unwrap_or((extra_failures.len(), 0));
            watch.see(blaze_screen::Step::Says);
            for line in report.as_str().lines() {
                err.line(cx, line)?;
            }
            return Err(box_err(
                ExportCliError::WalkFailures {
                    total,
                    unique_signatures,
                    policy: failure_policy,
                },
                heap,
            ));
        }
        flush_worker_typed_batches(
            lent,
            &mut pending_typed_batches,
            dep_typed_program,
            dep_typed_toolchain,
            frame,
            heap,
        )?;
        flush_dep_body_ir_puts(
            lent,
            &mut pending_body_ir_puts,
            dep_typed_program,
            dep_typed_toolchain,
            frame,
            heap,
        )?;
        edge_recorder.save_into(
            lent,
            build_shape,
            *today.certificate.bytes(),
            closed_crates_digest,
            *lto_producer.as_bytes(),
            dep_typed_program,
            frame,
            heap,
        )?;
    }
    drop(edge_recorder);
    drop(scratch);
    drop(row_scratch);
    drop(verified);
    drop(pending_typed_batches);
    drop(pending_body_ir_puts);
    Ok(ExportLtoPhaseOut {
        lto_times,
        lto_bodies,
        lto_inlined,
        lto_hot_symbols,
        lto_profile_digest,
        lto_touched_keys,
        lto_touched_toolchain_any,
        extra_walked,
    })
}

#[cfg(test)]
mod tests {
    use blaze_bpg2::BranchEntropyEntry;
    use blaze_cas::plain::{Liveness, Namespace, Settings as StoreSettings};
    use blaze_core::FileName;
    use blaze_core::sim::{Faults, Sim};
    use blaze_ids::ContentId;
    use blaze_keyed::kind::ReservedTag;
    use blaze_lir::body::BodyId;
    use blaze_lir::pgo::{BodyIdentity, BodyWeight, PgoSiteTable};

    use crate::store::plain_place::{Facts, config, open};

    use super::{
        CliLtoRunner, CodeSymbol, EXPORT_LTO_WORKER_KEEP, EXPORT_LTO_WORKER_TRIM, Erased,
        ExportLtoCache as _, ExportLtoMode, Frame, HomeLtoCache, ItemKey, LtoCacheFault,
        LtoProducerId, LtoRowResult, NoFallbackLirBuilder, ParDagState, Phases, ResolvedBpg1,
        RowOutcome, SharedAlloc, Vec, Walk, built_lir_cache_key, builtins_shim, decode_lto_scc_header,
        export_lto_machine, optimize_export_all_par_with_calls, prepare_export_pgo,
        reset_lto_worker_scratch, resolve_export_bound_routines, select_export_tier_policy,
    };

    fn empty_bound() -> builtins_shim::Bound {
        use blaze_ladder::front2::source::{Load, LoadedExpansion, Log, Records};

        struct Empty;
        impl<'n> Load<'n> for Empty {
            fn names(&self, _: usize) -> Option<&'n [u8]> { None }
            fn items(&self, _: usize) -> Option<&'n [u8]> { None }
            fn file(&self, _: usize, _: blaze_scope::package_path::PackagePath<'_>) -> Option<&'n str> {
                None
            }
            fn expansion(&self, _: usize, _: blaze_id::ItemKey) -> Option<LoadedExpansion<'n>> {
                None
            }
        }

        let frame = Frame::with_reserve(8 << 20, bstd::mem::Tag::Other).expect("records frame");
        let alloc = frame.alloc(Erased::new(&frame)).handle();
        let log = frame.alloc(Log::new(&[], alloc));
        let records = frame.alloc(Records::new(&[], &Empty, log, &frame, alloc));
        resolve_export_bound_routines(records, alloc, blaze_own::testing::heap().alloc())
            .expect("resolve empty export roots")
    }

    #[test]
    fn fresh_export_routine_bindings_hash_identically() {
        let digest = |bound: &builtins_shim::Bound| {
            let mut hash = blaze_ids::Hasher::new("blaze test export bound routines");
            bound.as_ref().hash_into(&mut hash);
            hash.finish()
        };
        let first = empty_bound();
        let second = empty_bound();
        assert_eq!(digest(&first), digest(&second));
    }

    fn lto_store() -> blaze_cas::plain::Lent<Sim, crate::store::plain_place::StoreAlloc> {
        let alloc = blaze_own::testing::heap().alloc();
        let cfg = config(
            FileName::new("store").expect("store directory"),
            &StoreSettings::default(),
            Facts { boot: Some(1), nonce: 7 },
            alloc,
        );
        open(Sim::new(79, Faults::default()), cfg, alloc).expect("open simulated LTO store")
    }

    #[test]
    fn snapshot_pointer_fault_reaches_home_cache_but_absence_is_a_miss() {
        use bstd::io::{Io, Limits, SimWorld};

        let lent = lto_store();
        let tag = ReservedTag::Code.tag();
        let target = blaze_cas::Key(ContentId([1; 32]));
        let first = blaze_cas::Key(ContentId([2; 32]));
        let second = blaze_cas::Key(ContentId([3; 32]));
        lent.put(&target, Namespace::LOCAL, tag, b"target").expect("put pointer target");
        lent.point(tag, &first, &target).expect("plant first pointer");
        lent.point(tag, &second, &target).expect("plant second pointer");
        lent.commit().expect("commit pointers");

        let heap = blaze_own::testing::heap();
        let io = Io::simulated(SimWorld::new(80, Limits::USUAL));
        let phases = Phases::new(io.clock().expect("sim clock"));
        let workers = core::num::NonZeroU32::MIN;
        io.with_test_workers(workers, |cx| {
            let walk = Walk::new_in(heap.alloc());
            let ids = crate::run_ids::RunIds::empty_for_tests();
            let machine = export_lto_machine(blaze_emit::Isa {
                arch: blaze_emit::Arch::Arm64, os: blaze_emit::Os::MacOs, lse: true,
            });
            let cache = HomeLtoCache::new(
                cx, workers, &lent, &walk, &[], &ids, LtoProducerId::for_tests(b"pointer"),
                &phases, phases.now(), cx.frame(), heap, machine, &[], None,
            );
            let reader = cache.sync_reader().expect("snapshot reader");
            assert!(!reader.get_slice_with([4; 32], &mut |_| panic!("absent key hit")));
            assert!(cache.take_error().is_none());
            for pointer in [first, second] {
                assert!(!reader.get_slice_with(pointer.0.0, &mut |_| panic!("pointer hit")));
            }
            assert!(matches!(
                cache.take_error(),
                Some(LtoCacheFault::Read { key, .. }) if key == first.0.0
            ));
            assert!(cache.take_error().is_none(), "first fault must drain exactly once");
        });
    }

    fn encoded_leaf(addend: u128, shared: SharedAlloc<'static>) -> Vec<u8, SharedAlloc<'static>> {
        use blaze_ladder::run::make_one::{BuiltLir, export_lto::encode_built_lir};
        use blaze_lir::{BlockKind, Builder, Flags, Full, Op, Ty, builder::{Param, Variadic}, func::Conv};

        let mut b: Builder<_, Full> = Builder::new_in(64, shared);
        let params = [Param::of(Ty::I64)];
        let sig = b.sig(Conv::C, Variadic::No, &params, &params);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let x = b.param(Ty::I64);
        let k = b.iconst(Ty::I64, addend);
        let y = b.binary(Op::Add, Flags::NONE, x, k);
        b.ret(&[y]);
        let leaf = BuiltLir {
            func: b.finish_checked().expect("valid leaf"),
            funcs: Vec::new_in(shared),
            statics: Vec::new_in(shared),
            c_statics: Vec::new_in(shared),
            vtables: Vec::new_in(shared),
            vtable_data: Vec::new_in(shared),
            tls: Vec::new_in(shared),
            traps: Vec::new_in(shared),
            c_text: Vec::new_in(shared),
        };
        encode_built_lir(&leaf, &[], shared).expect("encode leaf")
    }

    #[test]
    fn fresh_home_snapshot_hits_every_emitted_body_in_full_and_thin_lto() {
        use blaze_ladder::run::make_one::export_lto::{AotTierPolicy, ExportLtoOpts};
        use bstd::io::{Io, Limits, SimWorld};

        // Both SCC and Thin summary probes switch to the parallel snapshot at 16 nodes.
        // Distinct constants keep Full LTO from folding the leaves together.
        const N: usize = 16;
        let heap = blaze_own::testing::heap();
        let shared = heap.shared();
        let mut walk = Walk::new_in(heap.alloc());
        let mut rows = [0usize; N];
        let mut keys = [None; N];
        let mut outcomes = Vec::with_capacity_in(N, heap.alloc());
        let mut payloads = Vec::with_capacity_in(N, heap.alloc());
        for (i, row) in rows.iter_mut().enumerate() {
            let n = u8::try_from(i + 1).expect("leaf index");
            *row = walk.root::<()>((ItemKey(u128::from(n)), &[b'f', b'A' + n]), N).expect("root");
            assert_eq!(*row, i);
            let payload = encoded_leaf(u128::from(n), shared);
            let key = ContentId::of("blaze test leaf LIR", payload.as_slice());
            keys[i] = Some(key.0);
            payloads.push((blaze_cas::Key(key), payload));
            outcomes.push(RowOutcome::LirStubKeyed(blaze_ladder::code_records::CodeKey(
                ContentId::of("blaze test leaf stub", &[n]),
            )));
        }
        let ids = crate::run_ids::RunIds::empty_for_tests();
        let producer = LtoProducerId::for_tests(b"home LTO repeat");
        let isa = blaze_emit::Isa { arch: blaze_emit::Arch::Arm64, os: blaze_emit::Os::MacOs, lse: true };
        let io = Io::simulated(SimWorld::new(81, Limits::USUAL));
        let phases = Phases::new(io.clock().expect("sim clock"));
        let workers = core::num::NonZeroU32::new(2).expect("two workers");
        io.with_test_workers(workers, |cx| {
            let runner = CliLtoRunner { cx, clock: phases.clock(), workers };
            for mode in [ExportLtoMode::Full, ExportLtoMode::Thin] {
                let lent = lto_store();
                for (key, bytes) in payloads.iter() {
                    lent.put(key, Namespace::LOCAL, ReservedTag::Code.tag(), bytes.as_slice())
                        .expect("seed built LIR");
                }
                lent.commit().expect("commit built LIR");
                let mut opts = ExportLtoOpts::for_export(isa);
                opts.lto_mode = mode;
                opts.tier_policy = AotTierPolicy::OptAll;
                let run = || {
                    let cache = HomeLtoCache::new(
                        cx, workers, &lent, &walk, outcomes.as_slice(), &ids, producer,
                        &phases, phases.now(), cx.frame(), heap, opts.machine, &keys, None,
                    );
                    assert!(cache.sync_reader().is_some());
                    let mut builder = NoFallbackLirBuilder { walk: &walk, bound_routines: empty_bound() };
                    let out = optimize_export_all_par_with_calls(
                        &walk, &rows, |_| true, |_| false, |_| true, |_, _, calls, _| calls.clear(),
                        &mut builder, opts, shared, heap.alloc(), &runner, &cache,
                    ).expect("optimize LIR-only leaves");
                    assert!(cache.take_error().is_none());
                    assert_eq!(out.rows.len(), N);
                    out
                };
                let cold = run();
                assert_eq!(cold.times.emit_hits, 0);
                assert_eq!(cold.times.emit_misses, N);
                lent.commit().expect("commit emitted code");
                for row in cold.rows.iter() {
                    let LtoRowResult::Cached { cache_key, .. } = row else {
                        panic!("leaf must have an emitted-code cache key");
                    };
                    let key = blaze_cas::Key(ContentId(*cache_key));
                    let bytes = lent.get(&key).expect("read emitted code").expect("stored BLZOLT01");
                    assert!(decode_lto_scc_header(bytes.bytes).is_some());
                }
                let before = lent.counts().gets;
                let warm = run();
                assert_eq!(warm.times.emit_hits, N);
                assert_eq!(warm.times.emit_misses, 0);
                assert_eq!(warm.times.lir_hits, 0);
                assert_eq!(warm.times.lir_misses, 0);
                assert_eq!(lent.counts().gets, before, "all warm probes must use the snapshot");
            }
        });
    }

    #[derive(Clone, Copy)]
    struct CorruptPgoRefused;

    impl bstd::error::Why for CorruptPgoRefused {
        fn id(self) -> &'static str {
            "corrupt-pgo-refused: the test verified that corrupt profile data was rejected"
        }
    }

    #[test]
    fn lto_worker_scratch_reset_avoids_madvise_trim_below_ceiling() {
        // Rule 23 causal proof: allocating 48 MiB (well past the old 32 MiB trim cliff, below
        // the new 256 MiB ceiling) and resetting 50 times MUST trigger 0 `madvise` trims while
        // keeping the warm working set committed.
        let mut scratch = Frame::with_reserve(512 << 20, bstd::mem::Tag::Other).expect("reserve frame");
        let warm_bytes = 48usize << 20;
        let mut trims = 0usize;
        for _ in 0..50 {
            if reset_lto_worker_scratch(&mut scratch) {
                trims += 1;
            }
            let erased = Erased::new(&scratch);
            with alloc = erased.handle() {
                let mut buf = crate::guarded::Scratch::with_capacity(warm_bytes);
                buf.resize(warm_bytes, 0x5Au8);
                core::hint::black_box(buf.as_slice());
            }
        }
        bstd::test::assert_eq!(trims, 0, "worker scratch reset below 256 MiB must trigger zero per-fn madvise trims");
        assert!(
            scratch.committed() >= warm_bytes,
            "warm working set must remain committed without purge/reuse churn (committed={})",
            scratch.committed()
        );

        // Outlier past 256 MiB MUST trim once back to EXPORT_LTO_WORKER_KEEP (64 MiB).
        {
            let erased = Erased::new(&scratch);
            let outlier = EXPORT_LTO_WORKER_TRIM.saturating_add(8 << 20);
            with alloc = erased.handle() {
                let mut buf = crate::guarded::Scratch::with_capacity(outlier);
                buf.resize(outlier, 0xA5u8);
                core::hint::black_box(buf.as_slice());
            }
        }
        assert!(
            reset_lto_worker_scratch(&mut scratch),
            "outlier > 256 MiB must trim once to bound peak RSS"
        );
        assert!(
            scratch.committed() <= EXPORT_LTO_WORKER_KEEP.saturating_add(1 << 20),
            "post-trim committed bytes must drop near EXPORT_LTO_WORKER_KEEP (got {})",
            scratch.committed()
        );
    }

    #[test]
    fn lto_select_export_tier_policy_defaults_to_static_loops_only() {
        use blaze_ladder::run::make_one::export_lto::{AotTierPolicy, NoPgoBehavior};

        bstd::test::assert_eq!(
            select_export_tier_policy(false, false, false),
            AotTierPolicy::PgoGated {
                min_pgo_weight: 100,
                promote_unprofiled_loops: true,
                without_pgo: NoPgoBehavior::StaticLoopsOnly,
            }
        );
        bstd::test::assert_eq!(
            select_export_tier_policy(false, true, false),
            AotTierPolicy::PgoGated {
                min_pgo_weight: 100,
                promote_unprofiled_loops: false,
                without_pgo: NoPgoBehavior::FastOnly,
            }
        );
        bstd::test::assert_eq!(select_export_tier_policy(true, false, false), AotTierPolicy::OptAll);
        bstd::test::assert_eq!(select_export_tier_policy(true, false, true), AotTierPolicy::OptAll);
    }

    #[test]
    fn prepare_export_pgo_resolves_stale_bpg1_loads_bpg2_and_refuses_corrupt() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let sim = Sim::new(55, Faults::default());
        let mut cfg = config(
            FileName::new("store").expect("dir"),
            &StoreSettings::default(),
            Facts { boot: Some(1), nonce: 5 },
            alloc,
        );
        cfg.liveness = Liveness::Reached;
        let Ok(lent) = open(sim, cfg, alloc) else {
            panic!("open store");
        };

        let shape = ContentId::of("lto prepare export pgo", b"demo");
        let bpg2_ptr = crate::pgo_store::bpg2_ptr_key(shape);
        let foo_v1 = BodyId([0x10; 32]);
        let foo_v2 = BodyId([0x11; 32]);
        let bar_exact = BodyId([0x20; 32]);
        let sym_foo = [0xA1; 32];
        let sym_bar = [0xB2; 32];
        let shape_foo = [0x51; 32];
        let shape_bar = [0x52; 32];

        let Ok(Some((_, bpg2_rec))) = crate::pgo_store::save_bpg2(
            &lent,
            &bpg2_ptr,
            &[BranchEntropyEntry {
                body: foo_v2.0,
                br_inst: 3,
                taken: 500,
                not_taken: 500,
                mispredicts: 100,
            }],
            &[],
            alloc,
        ) else {
            panic!("save bpg2");
        };

        let bpg1_table = PgoSiteTable::new_with_identities_in(
            &[],
            &[
                BodyWeight { body: foo_v1, weight: 1000 },
                BodyWeight { body: bar_exact, weight: 250 },
            ],
            &[],
            &[
                BodyIdentity {
                    body: foo_v1,
                    item_path_hash: sym_foo,
                    cfg_shape_digest: shape_foo,
                },
                BodyIdentity {
                    body: bar_exact,
                    item_path_hash: sym_bar,
                    cfg_shape_digest: shape_bar,
                },
            ],
            1,
            alloc,
        );
        let bpg1_bytes = bpg1_table.encode(alloc);

        let current_ids = [
            BodyIdentity {
                body: foo_v2,
                item_path_hash: sym_foo,
                cfg_shape_digest: shape_foo,
            },
            BodyIdentity {
                body: bar_exact,
                item_path_hash: sym_bar,
                cfg_shape_digest: shape_bar,
            },
        ];
        // An unchanged store profile must remain a borrow all the way to ThinLTO.
        {
            let mut rooted = with alloc = alloc { crate::guarded::Scratch::new() };
            let Ok(prepared) = prepare_export_pgo(
                &lent,
                shape,
                Some(ResolvedBpg1::Original(bpg1_bytes.as_slice())),
                &[],
                &mut rooted,
                alloc,
                heap,
            ) else {
                panic!("prepare borrowed export pgo");
            };
            let unchanged = prepared.bpg1.as_ref().expect("borrowed BPG1").as_slice();
            assert!(core::ptr::eq(unchanged, bpg1_bytes.as_slice()));
        }
        let mut rooted = with alloc = alloc { crate::guarded::Scratch::new() };
        let Ok(prepared) = prepare_export_pgo(
            &lent,
            shape,
            Some(ResolvedBpg1::Encoded(bpg1_bytes)),
            &current_ids,
            &mut rooted,
            alloc,
            heap,
        ) else {
            panic!("prepare export pgo");
        };

        assert!(prepared.bpg2_loaded, "valid BPG2 sidecar must be loaded");
        assert_eq!(rooted.as_slice(), &[bpg2_ptr, bpg2_rec]);
        assert_eq!(prepared.stale_stats.exact_hits, 1);
        assert_eq!(prepared.stale_stats.stale_shape_hits, 1);
        let resolved_slice = prepared.bpg1.as_ref().expect("bpg1 present").as_slice();
        let resolved_table = PgoSiteTable::decode(resolved_slice, alloc).expect("decode resolved");
        assert_eq!(resolved_table.body_weight(foo_v2), 750, "edited foo decays to 75%");
        assert_eq!(resolved_table.body_weight(bar_exact), 250, "exact bar stays 100%");

        // Corrupt BPG1 must fail loudly.
        let bad_bpg1 = ResolvedBpg1::Original(b"NOPE_CORRUPT");
        let Err(error) =
            prepare_export_pgo(&lent, shape, Some(bad_bpg1), &current_ids, &mut rooted, alloc, heap)
        else {
            panic!("corrupt BPG1 must fail loudly");
        };
        bstd::error::ignored(error, CorruptPgoRefused);

        // Corrupt BPG2 sidecar in CAS must fail loudly rather than being silently ignored.
        let corrupt_bpg2 = b"BPG2_CORRUPT_SIDECAR_BYTES_INVALID_DIGEST_0000000000000000";
        let corrupt_key = blaze_cas::Key(ContentId::of("corrupt bpg2 lto test", corrupt_bpg2));
        let tag = ReservedTag::Drive.tag();
        let Ok(_) = lent.put(&corrupt_key, Namespace::LOCAL, tag, corrupt_bpg2) else {
            panic!("put corrupt");
        };
        let Ok(_) = lent.point(tag, &bpg2_ptr, &corrupt_key) else {
            panic!("point corrupt");
        };
        let Err(error) = prepare_export_pgo(&lent, shape, None, &current_ids, &mut rooted, alloc, heap)
        else {
            panic!("corrupt BPG2 sidecar must fail loudly");
        };
        bstd::error::ignored(error, CorruptPgoRefused);
    }

    #[test]
    fn par_dag_lock_free_lpt_dispatches_heaviest_first_and_detects_cycles() {
        use blaze_ladder::run::make_one::export_lto::ExportLtoRunner as _;
        use core::sync::atomic::{AtomicUsize, Ordering};

        let shared = blaze_own::testing::heap().shared();
        // Verify LPT bucket pop order directly on `ParDagState`: heaviest stragglers MUST come out first!
        {
            let deps = [0u32; 5];
            let prios = [10u64, 50_000, 100, 1_000_000, 50_000];
            let state = ParDagState::new_in(5, &deps, 5, 1, shared);
            let mut roots = Vec::with_capacity_in(5, shared);
            for (u, &p) in prios.iter().enumerate() {
                roots.push((p, u32::try_from(u).expect("priority index fits u32")));
            }
            roots.sort_unstable_by(|&(pa, a), &(pb, b)| pa.cmp(&pb).then_with(|| b.cmp(&a)));
            for (p, u) in roots {
                state.push_ready(u, p);
            }
            let mut popped = Vec::with_capacity_in(5, shared);
            while let Some(u) = state.pop_heaviest() {
                popped.push(u);
            }
            // Node 3 (1_000_000) first, then 1 (50_000, smaller id), 4 (50_000), 2 (100), 0 (10).
            assert_eq!(popped.as_slice(), &[3, 1, 4, 2, 0]);
        }

        // Parallel diamond + fan-in DAG across 4 workers:
        // 0 -> {2, 3}, 1 -> {3, 4}, {2, 3, 4} -> 5
        let io = bstd::test::native("/tmp".as_ref()).expect("native world");
        let clock = io.need_clock().expect("clock");
        let workers = core::num::NonZeroU32::new(4).expect("four workers");
        io.with_test_workers(workers, |cx| {
            let runner = CliLtoRunner { cx, clock: &clock, workers };
            let deps_count = [0u32, 0, 1, 2, 1, 3];
            let offsets = [0u32, 2, 4, 5, 6, 7, 7];
            let dependents = [2u32, 3, 3, 4, 5, 5, 5];
            let priorities = [10u64, 10_000, 50, 500, 200, 1];
            let started = AtomicUsize::new(0);
            let out = runner
                .par_dag(
                    6,
                    &deps_count,
                    &offsets,
                    &dependents,
                    &priorities,
                    shared,
                    |idx, prev, _alloc| {
                        let _order = started.fetch_add(1, Ordering::Relaxed);
                        match idx {
                            0 => 10u64,
                            1 => 20u64,
                            2 => prev.get(0).copied().unwrap() + 1,
                            3 => prev.get(0).copied().unwrap() + prev.get(1).copied().unwrap(),
                            4 => prev.get(1).copied().unwrap() + 2,
                            5 => {
                                prev.get(2).copied().unwrap()
                                    + prev.get(3).copied().unwrap()
                                    + prev.get(4).copied().unwrap()
                            }
                            _ => unreachable!(),
                        }
                    },
                )
                .expect("acyclic DAG completes");
            assert_eq!(out.as_slice(), &[10, 20, 11, 30, 22, 63]);

            // All nodes start ready. Dropping an invalid dependent or a
            // decrement below zero would otherwise appear to finish cleanly.
            for edge in [1u32, 2] {
                let result = runner.par_dag(
                    2, &[0, 0], &[0, 1, 1], &[edge], &[1, 1], shared, |idx, _, _| idx,
                );
                assert!(result.is_err());
            }

            // Partial cycle: 0 is ready, 1 <-> 2 cycle -> MUST detect cycle cleanly without hanging!
            let cyc_deps = [0u32, 1, 1];
            let cyc_offsets = [0u32, 0, 1, 2];
            let cyc_dependents = [2u32, 1];
            let cyc_prios = [1u64, 1, 1];
            let err = runner
                .par_dag(3, &cyc_deps, &cyc_offsets, &cyc_dependents, &cyc_prios, shared, |idx, _, _| idx)
                .expect_err("cycle must fail cleanly");
            assert!(matches!(
                err,
                blaze_ladder::run::make_one::export_lto::ExportLtoSimplifyError::Refused { .. }
            ));
        });
    }

    /// Rule 23 + Rule 54 causal proof: `HomeLtoCache` keys (`lir_key` / `built_lir_cache_key` and
    /// `producer_digest`) for the exact same LIR body are strictly disjoint across two different
    /// compiler producer IDs (different `CodeBuilder`, different `LTO_DRIVER_SOURCE`, or different
    /// `CARGO_PKG_VERSION`), preventing cross-version `~/.blaze/store` `TwoValues` collisions.
    #[test]
    fn home_lto_cache_keys_are_disjoint_across_producer_ids_for_same_lir_body() {
        use blaze_emit::{Arch, Isa, Os};
        use blaze_ids::producer::{CodeBuilder, Producers};
        use blaze_ladder::body_ids::Read;
        use blaze_ladder::run::{OverflowChecks, Panic};

        assert_ne!(
            crate::producers::lto_driver_source().expect("LTO producer"),
            [0u8; 32],
            "lto_driver_source() must be a non-zero binary-bound digest"
        );
        let isa = Isa { arch: Arch::Arm64, os: Os::MacOs, lse: true };
        let machine = export_lto_machine(isa);
        let b1 = crate::run_parent::builder_for(
            "2024",
            OverflowChecks::Off,
            Panic::Abort,
            Producers::for_tests(b"blaze-binary-v1").get::<CodeBuilder>(),
            isa,
        )
        .expect("builder v1");
        let b2 = crate::run_parent::builder_for(
            "2024",
            OverflowChecks::Off,
            Panic::Abort,
            Producers::for_tests(b"blaze-binary-v2").get::<CodeBuilder>(),
            isa,
        )
        .expect("builder v2");

        let p_live_1 = crate::producers::lto_producer_id(&b1).expect("LTO producer");
        let p_live_2 = crate::producers::lto_producer_id(&b2).expect("LTO producer");
        let p_alt_driver = LtoProducerId::derive(&b1, b"alt-lto-driver-source", env!("CARGO_PKG_VERSION").as_bytes());
        let p_alt_ver = LtoProducerId::derive(&b1, &crate::producers::lto_driver_source().expect("LTO producer"), b"0.99.0-next");

        assert_ne!(p_live_1, p_live_2, "different CodeBuilder producer MUST change HomeLtoCache LtoProducerId");
        assert_ne!(p_live_1, p_alt_driver, "different LTO driver source MUST change HomeLtoCache LtoProducerId");
        assert_ne!(p_live_1, p_alt_ver, "different compiler version MUST change HomeLtoCache LtoProducerId");

        let sym = CodeSymbol::of_name("shared_lir_body");
        let content_key = [0x31; 32];
        let body_key = [0x42; 32];
        let reads = [Read { fact: [0x11; 32], digest: [0x22; 32] }];

        let k1 = built_lir_cache_key(p_live_1, machine, sym, content_key, body_key, &reads);
        let k2 = built_lir_cache_key(p_live_2, machine, sym, content_key, body_key, &reads);
        let k_drv = built_lir_cache_key(p_alt_driver, machine, sym, content_key, body_key, &reads);
        let k_ver = built_lir_cache_key(p_alt_ver, machine, sym, content_key, body_key, &reads);

        assert_ne!(k1, k2, "two producer IDs MUST produce distinct HomeLtoCache keys for the same LIR body");
        assert_ne!(k1, k_drv, "two LTO driver builds MUST produce distinct HomeLtoCache keys");
        assert_ne!(k1, k_ver, "two blaze versions MUST produce distinct HomeLtoCache keys");
    }
}
