//! [`JitScheduler`]: sans-IO multi-threaded tiered JIT scheduler (Optimal-Architecture Piece 4).
//!
//! Coordinates a parallel Tier-0 compile worker pool and a parallel Tier-1 opt optimization
//! worker pool across one or more live runs (`RunId`), with zero ambient state, zero `unsafe`,
//! and explicit allocation (`Alloc<'a>`):
//!
//! - **Singleflight deduplication** per `(RunId, Symbol)`: concurrent `DemandTrap`s for the same
//!   symbol attach as waiters to the single in-flight compile, and a `DemandTrap` for a symbol
//!   already queued or running as `Speculative` upgrades that entry to `Demand` in-place with
//!   zero duplicate compiles.
//! - **Demand worker reservation**: whenever `compile_workers >= 2`, at least
//!   `reserve_demand_workers` (>= 1) Tier-0 compile workers are never occupied by `Speculative`
//!   work, so speculation can never starve trapped child threads.
//! - **PGO-weighted speculative priority queue** (`EnqueueSpeculative`): bounded by
//!   `max_speculative_queued` (Rule 18), dispatching highest-weight symbols first and evicting
//!   the lowest-weight queued entry (emitting [`JitEffect::EvictSpeculative`]) when full.
//! - **Shared-static dependency blocking** (`BlockDemandOn`): when multiple demanded functions
//!   need the same uncompiled static or forward-walk row, each blocks on the single in-flight
//!   compile of that dependency and resumes via [`JitEffect::ResumeBlockedDemand`] once it lands
//!   (or fails transitively if the dependency fails).
//! - **Bounded demand deadlines** (`Tick`, Rule 18): any trapped waiter past `demand_bound`
//!   fails with [`DemandFailWhy::Overran`] rather than hanging indefinitely.
//! - **Tier-1 opt singleflight & skip accounting**: bounded by `max_tier_up_inflight` (Rule 18);
//!   non-proactive tier-up requests that fail or exceed capacity emit [`JitEffect::EmitTierUpSkip`]
//!   so the child frees its `MAX_INFLIGHT_TIERUP` slot without leaking.

#![blaze::sans_io]

use core::fmt;

use blaze_hash::{FixedState, OrderMap, OrderMapOpts, OrderSet, OrderSetOpts};
use blaze_own::blaze_int;
use blaze_own::cap::{Vec as CapVec, VecDeque};
use blaze_own::{Alloc, DropWith, LinearGuard};

use crate::first_call::Symbol;
use crate::guarded::{Guard, GuardedVec, guard};
use crate::{Nanos, SlotId, ThreadId};

/// Maximum 3-bit V8-style OSR urgency (`0..=7`).
///
/// Urgency starts at one for outermost loops. Saturation admits every depth.
pub const OSR_URGENCY_MAX: u8 = 7;

fn osr_eligible(urgency: u8, loop_depth: u8) -> bool {
    urgency == OSR_URGENCY_MAX || urgency > loop_depth
}

/// Identifies one live child process / JIT run managed by [`JitScheduler`].
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct RunId(pub u32);

/// Identifies one Tier-0 baseline compile worker (`0..config.compile_workers`).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct JitWorkerId(pub u32);

/// Identifies one Tier-1 background opt optimization worker (`0..config.tier_up_workers`).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct TierUpWorkerId(pub u32);

/// Singleflight key for one symbol within one run.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct JobKey {
    pub run: RunId,
    pub symbol: Symbol,
}

/// Priority class of a Tier-0 compile job.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum JobClass {
    /// A child thread is actively trapped waiting for this symbol (or a dependent blocked on it).
    Demand = 0,
    /// Speculative pre-warm or callee prefetch; never starves a reserved Demand worker.
    Speculative = 1,
}

/// One trapped child thread waiting on a symbol's Tier-0 compilation.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Waiter {
    pub run: RunId,
    pub thread: ThreadId,
    pub slot: Option<SlotId>,
    pub asked_at: Nanos,
}

/// Configuration and hard resource bounds (Rule 18) for [`JitScheduler`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct JitConfig {
    /// Number of parallel Tier-0 compile workers (must be >= 1).
    pub compile_workers: u32,
    /// Number of parallel Tier-1 background opt tier-up workers (may be 0).
    pub tier_up_workers: u32,
    /// Minimum Tier-0 workers reserved exclusively for `Demand` traps when `compile_workers >= 2`.
    pub reserve_demand_workers: u32,
    /// Maximum speculative Tier-0 jobs kept queued awaiting a worker (Rule 18).
    pub max_speculative_queued: usize,
    /// Maximum concurrent queued + running Tier-1 opt tier-up jobs (Rule 18).
    pub max_tier_up_inflight: usize,
    /// Maximum wall-clock duration a trapped waiter may wait before failing with `Overran` (Rule 18).
    pub demand_bound: Nanos,
}

impl JitConfig {
    /// Standard bounded configuration reserving >= 1 Demand worker whenever `compile_workers >= 2`.
    pub const fn new(compile_workers: u32, tier_up_workers: u32, demand_bound: Nanos) -> JitConfig {
        let reserve_demand_workers = if compile_workers >= 2 { 1 } else { 0 };
        JitConfig {
            compile_workers,
            tier_up_workers,
            reserve_demand_workers,
            max_speculative_queued: 64,
            max_tier_up_inflight: 32,
            demand_bound,
        }
    }

    /// Core-scaled bounded configuration: reserves 1 core for the child/coordinator, scales
    /// Tier-0 baseline workers up to `max_workers`, reserves >= 1 Demand worker when
    /// `compile_workers >= 2`, and scales `max_speculative_queued` to 8x workers within `[64, 512]`
    /// (Rule 18).
    pub fn for_cores(avail_cores: usize, max_workers: usize, demand_bound: Nanos) -> JitConfig {
        let cap = max_workers.clamp(1, blaze_int::idx(u32::MAX));
        let compile_workers_usize = avail_cores.saturating_sub(1).clamp(1, cap);
        let compile_workers = u32::try_from(compile_workers_usize).unwrap_or(u32::MAX);
        let tier_up_workers = if avail_cores <= 2 {
            0
        } else {
            u32::try_from((avail_cores / 6).clamp(1, 3)).unwrap_or(3)
        };
        let reserve_demand_workers = if compile_workers >= 2 { 1 } else { 0 };
        let max_speculative_queued = compile_workers_usize.saturating_mul(8).clamp(64, 512);
        JitConfig {
            compile_workers,
            tier_up_workers,
            reserve_demand_workers,
            max_speculative_queued,
            max_tier_up_inflight: 32,
            demand_bound,
        }
    }

    const fn effective_reserve(self) -> usize {
        if self.compile_workers < 2 {
            return 0;
        }
        let min_one = if self.reserve_demand_workers == 0 { 1 } else { self.reserve_demand_workers };
        let max_allowed = self.compile_workers - 1;
        let clamped = if min_one > max_allowed { max_allowed } else { min_one };
        blaze_int::idx(clamped)
    }
}

/// Why a demanded symbol failed for its waiting thread(s).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum DemandFailWhy {
    /// The Tier-0 compile (or a static dependency it blocked on) failed or panicked.
    CompileFailed,
    /// The trapped waiter exceeded `JitConfig::demand_bound` without completion (Rule 18).
    Overran { bound: Nanos },
}

/// Why a Tier-1 opt tier-up request emitted `TierUpDown::Skip`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum TierUpSkipWhy {
    /// Background LIR lowering or opt emission failed or was ineligible (e.g. positions/panic).
    Failed,
    /// Tier-1 pool is disabled (`tier_up_workers == 0`) or at `max_tier_up_inflight`.
    OverCapacity,
    /// The run ended before the tier-up completed.
    RunClosed,
}

/// Protocol error returned when the driver feeds an out-of-range or out-of-step event.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum JitSchedError {
    ZeroCompileWorkers,
    InvalidCompileWorker { worker: JitWorkerId, count: u32 },
    CompileWorkerIdle { worker: JitWorkerId },
    CompileWorkerMismatch { worker: JitWorkerId, assigned: JobKey, reported: JobKey },
    InvalidTierUpWorker { worker: TierUpWorkerId, count: u32 },
    TierUpWorkerIdle { worker: TierUpWorkerId },
    TierUpWorkerMismatch { worker: TierUpWorkerId, assigned: JobKey, reported: JobKey },
}

impl fmt::Display for JitSchedError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let prefix = |Symbol([hi, lo, ..])| u16::from_be_bytes([hi, lo]);
        match *self {
            JitSchedError::ZeroCompileWorkers => {
                write!(f, "JitScheduler requires at least 1 Tier-0 compile worker")
            }
            JitSchedError::InvalidCompileWorker { worker, count } => {
                write!(f, "compile worker {} is out of range (count {count})", worker.0)
            }
            JitSchedError::CompileWorkerIdle { worker } => {
                write!(f, "compile worker {} reported completion while idle", worker.0)
            }
            JitSchedError::CompileWorkerMismatch { worker, assigned, reported } => write!(
                f,
                "compile worker {} reported completion for run {} ({:04x}..) while assigned run {} ({:04x}..)",
                worker.0,
                reported.run.0,
                prefix(reported.symbol),
                assigned.run.0,
                prefix(assigned.symbol),
            ),
            JitSchedError::InvalidTierUpWorker { worker, count } => {
                write!(f, "tier-up worker {} is out of range (count {count})", worker.0)
            }
            JitSchedError::TierUpWorkerIdle { worker } => {
                write!(f, "tier-up worker {} reported completion while idle", worker.0)
            }
            JitSchedError::TierUpWorkerMismatch { worker, assigned, reported } => write!(
                f,
                "tier-up worker {} reported completion for run {} ({:04x}..) while assigned run {} ({:04x}..)",
                worker.0,
                reported.run.0,
                prefix(reported.symbol),
                assigned.run.0,
                prefix(assigned.symbol),
            ),
        }
    }
}

impl core::error::Error for JitSchedError {}

/// Planted-bug controls for deterministic simulation verification (Rule 43).
#[cfg(test)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum JitPlant {
    None,
    /// Dispatches a second concurrent compile when a `DemandTrap` hits an already-in-flight symbol.
    DuplicateCompile,
    /// Drops subsequent waiters attaching to an already-in-flight or blocked `Demand` symbol.
    DropExtraWaiters,
    /// Ignores `reserve_demand_workers` and lets `Speculative` jobs occupy all compile workers.
    StarveDemandWorker,
    /// Fails to release `tier_up_inflight` or emit `EmitTierUpSkip` when a tier-up compile fails.
    LeakTierUpInflight,
}

#[cfg(test)]
impl blaze_own::planted::Plants for JitPlant {}

/// Input events fed into [`JitScheduler::step`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum JitEvent {
    /// A child thread trapped on `symbol`: attaches to any in-flight/blocked entry, upgrades
    /// `Speculative -> Demand` in-place, or enqueues & dispatches a new `Demand` compile.
    DemandTrap {
        run: RunId,
        symbol: Symbol,
        waiter: Waiter,
    },
    /// `symbol` cannot compile or publish until `dep` (e.g. a shared static or forward-walk row)
    /// finishes compiling. Attaches optional `waiter` to `symbol`, links `symbol` onto `dep`, and
    /// schedules `dep` at `Demand` priority (singleflight across all symbols sharing `dep`).
    BlockDemandOn {
        run: RunId,
        symbol: Symbol,
        dep: Symbol,
        waiter: Option<Waiter>,
        now: Nanos,
    },
    /// Speculatively enqueue `symbol` at PGO weight `weight` (bounded by `max_speculative_queued`).
    EnqueueSpeculative {
        run: RunId,
        symbol: Symbol,
        weight: u64,
        now: Nanos,
    },
    /// Tier-0 worker `worker` finished compiling `(run, symbol)`.
    CompileFinished {
        worker: JitWorkerId,
        run: RunId,
        symbol: Symbol,
        ok: bool,
        now: Nanos,
    },
    /// Request background Tier-1 opt optimization for `(run, slot, symbol)`.
    /// Set `proactive = true` for PGO startup pre-promotions (child did not consume an inflight
    /// slot) and `proactive = false` for child `TierUpUp::Request` frames (child consumed an
    /// inflight slot and must receive `EmitTierUpReady` or `EmitTierUpSkip`).
    RequestTierUp {
        run: RunId,
        slot: SlotId,
        symbol: Symbol,
        priority: u64,
        proactive: bool,
        now: Nanos,
    },
    /// Tier-1 opt worker `worker` finished optimizing `(run, symbol)`.
    TierUpFinished {
        worker: TierUpWorkerId,
        run: RunId,
        symbol: Symbol,
        ok: bool,
        now: Nanos,
    },
    /// Request mid-loop OSR compilation for loop `header` (at nesting depth `loop_depth`)
    /// inside hot `(run, slot, symbol)`. Outermost loops compile first and inner loops
    /// escalate on subsequent ticks until all depths qualify at maximum urgency.
    RequestOsr {
        run: RunId,
        slot: SlotId,
        symbol: Symbol,
        header: u32,
        loop_depth: u8,
        now: Nanos,
    },
    /// Background OSR loop-entry variant compilation for `(run, symbol, header)` finished.
    OsrFinished {
        run: RunId,
        symbol: Symbol,
        header: u32,
        ok: bool,
        now: Nanos,
    },
    /// Advances virtual/monotonic clock and enforces `demand_bound` on all waiting threads.
    Tick {
        now: Nanos,
    },
    /// Run `run` exited or closed: evicts queued work and clears waiters for `run`.
    RunEnded {
        run: RunId,
    },
}

/// Ordered side effects emitted by [`JitScheduler`] for the driver to execute.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum JitEffect {
    /// Dispatch Tier-0 compile of `(run, symbol)` onto idle worker `worker`.
    DispatchCompile {
        worker: JitWorkerId,
        run: RunId,
        symbol: Symbol,
        class: JobClass,
    },
    /// A demanded Tier-0 compile succeeded and is ready for publication before waking waiters.
    SettleDemand {
        run: RunId,
        symbol: Symbol,
    },
    /// Wake one trapped waiter after `SettleDemand` (or after a resumed blocked demand settles).
    WakeWaiter {
        run: RunId,
        symbol: Symbol,
        waiter: Waiter,
    },
    /// Fail one trapped waiter because compilation failed or overran `demand_bound`.
    FailDemand {
        run: RunId,
        symbol: Symbol,
        waiter: Waiter,
        why: DemandFailWhy,
    },
    /// A purely speculative Tier-0 compile succeeded (0 waiters); stage into ahead/store.
    FinishSpeculative {
        run: RunId,
        symbol: Symbol,
    },
    /// A purely speculative Tier-0 compile failed (0 waiters); abandon/hold error per symbol.
    AbandonSpeculative {
        run: RunId,
        symbol: Symbol,
    },
    /// A queued speculative job was evicted due to `max_speculative_queued` or `RunEnded`;
    /// abandon its `How::Making` walk row cleanly.
    EvictSpeculative {
        run: RunId,
        symbol: Symbol,
    },
    /// A queued demand job whose waiters all timed out or whose run ended was cancelled before
    /// dispatch; abandon its `How::Making` walk row cleanly.
    AbandonQueued {
        run: RunId,
        symbol: Symbol,
    },
    /// Dependency `dep` completed successfully; re-probe `symbol` in `Lazy` and call one of
    /// `settle_resumed_demand`, `promote_resumed_to_compile`, `BlockDemandOn`, or
    /// `fail_resumed_demand`.
    ResumeBlockedDemand {
        run: RunId,
        symbol: Symbol,
    },
    /// Dispatch Tier-1 opt optimization of `(run, slot, symbol)` onto idle worker `worker`.
    DispatchTierUp {
        worker: TierUpWorkerId,
        run: RunId,
        slot: SlotId,
        symbol: Symbol,
    },
    /// Deliver compiled opt code record to the child for `(run, slot, symbol)`.
    EmitTierUpReady {
        run: RunId,
        slot: SlotId,
        symbol: Symbol,
    },
    /// Notify the child to skip opt tier-up for `(run, slot, symbol)` so it frees its
    /// `MAX_INFLIGHT_TIERUP` slot.
    EmitTierUpSkip {
        run: RunId,
        slot: SlotId,
        symbol: Symbol,
        why: TierUpSkipWhy,
    },
    /// Dispatch mid-loop OSR variant compilation for `(run, slot, symbol, header)`.
    DispatchOsr {
        run: RunId,
        slot: SlotId,
        symbol: Symbol,
        header: u32,
    },
    /// Deliver the compiled OSR loop-entry variant to the child for `(run, slot, symbol, header)`.
    EmitOsrReady {
        run: RunId,
        slot: SlotId,
        symbol: Symbol,
        header: u32,
    },
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum CompileStatus {
    Queued,
    Running { worker: JitWorkerId, started_at: Nanos },
}

impl CompileStatus {
    const fn started_at(self) -> Option<Nanos> {
        match self {
            CompileStatus::Queued => None,
            CompileStatus::Running { started_at, .. } => Some(started_at),
        }
    }
}

/// Hard total wall-clock bound (queue wait + execution) for one demanded symbol:
/// `1.5 * demand_bound` (saturating). With `DEMAND_BOUND = 180s`, total bound is `270s`
/// (strictly below the child launcher's `ASK_BOUND = 300s`, Rule 18).
const fn hard_total_bound(demand_bound: Nanos) -> Nanos {
    Nanos(demand_bound.0.saturating_add(demand_bound.0 / 2))
}

/// Computes `(deadline, effective_bound)` for one trapped waiter:
/// - While the compile job is still `Queued` (`started_at == None`), queue time under bursts does
///   not falsely trip `demand_bound`; the hard total Rule-18 ceiling (`hard_total_bound`) still
///   guarantees bounded progress.
/// - Once a worker starts compiling (`started_at == Some(s)`), the worker gets up to `demand_bound`
///   from `max(s, asked_at)`, capped by `asked_at + hard_total_bound`.
fn waiter_deadline(started_at: Option<Nanos>, asked_at: Nanos, demand_bound: Nanos) -> (Nanos, Nanos) {
    let total_bound = hard_total_bound(demand_bound);
    let hard_dl = asked_at.after(total_bound);
    match started_at {
        Some(s) => {
            let exec_anchor = if s.0 > asked_at.0 { s } else { asked_at };
            let exec_dl = exec_anchor.after(demand_bound);
            if exec_dl.0 <= hard_dl.0 {
                (exec_dl, demand_bound)
            } else {
                (hard_dl, total_bound)
            }
        }
        None => (hard_dl, total_bound),
    }
}

struct CompileJobState<'a> {
    class: JobClass,
    status: CompileStatus,
    weight: u64,
    seq: u64,
    affinity: Option<u64>,
    waiters: GuardedVec<'a, Waiter>,
    // One edge per blocked symbol, in first-attachment order even when a shared
    // static has many callers or a symbol reattaches after a timeout.
    dependents: OrderSet<JobKey, FixedState, Alloc<'a>>,
}

struct BlockedDemand<'a> {
    waiting_on: Option<JobKey>,
    waiters: GuardedVec<'a, Waiter>,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum TierUpStatus {
    Queued,
    Running(TierUpWorkerId),
    /// Run ended while `worker` was still compiling; retains its inflight slot until `worker`
    /// finishes so `max_tier_up_inflight` is preserved and late completion cannot collide with a
    /// replacement entry, then removes itself completely.
    Closing(TierUpWorkerId),
    Done,
    Skipped,
}

#[derive(Clone, Copy, Debug)]
struct TierUpEntry {
    slot: SlotId,
    priority: u64,
    seq: u64,
    proactive: bool,
    status: TierUpStatus,
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
struct OsrJobKey {
    run: RunId,
    symbol: Symbol,
    header: u32,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum OsrJobStatus {
    InFlight,
    Ready,
    Failed,
}

#[derive(Clone, Copy, Debug)]
struct OsrJobEntry {
    slot: SlotId,
    status: OsrJobStatus,
}

#[derive(Clone, Copy, Debug)]
struct DeferredOsr {
    key: OsrJobKey,
    slot: SlotId,
    loop_depth: u8,
    seq: u64,
}

// Compact in logical FIFO order, including across the ring boundary.
// JobKey is Copy, so moving a survivor never invalidates a later read.
fn retain_demand(queue: &mut VecDeque<JobKey>, mut keep: impl FnMut(&JobKey) -> bool) {
    let mut write = 0;
    for read in 0..queue.len() {
        let Some(&key) = queue.get(read) else { return };
        if keep(&key) {
            if write != read {
                let Some(slot) = queue.get_mut(write) else { return };
                *slot = key;
            }
            write += 1;
        }
    }
    queue.truncate(write);
}

/// Sans-IO multi-threaded tiered JIT scheduler. See module documentation.
pub struct JitScheduler<'a> {
    config: JitConfig,
    alloc: Alloc<'a>,
    compile_idle: GuardedVec<'a, JitWorkerId>,
    compile_busy: GuardedVec<'a, Option<JobKey>>,
    // Tick and shutdown emit effects in dense row order, independent of hash buckets.
    jobs: OrderMap<JobKey, CompileJobState<'a>, FixedState, Alloc<'a>>,
    demand_queue: Guard<'a, VecDeque<JobKey>>,
    spec_queue: GuardedVec<'a, JobKey>,
    blocked: OrderMap<JobKey, BlockedDemand<'a>, FixedState, Alloc<'a>>,
    busy_demand_count: usize,
    busy_spec_count: usize,
    tier_up_idle: GuardedVec<'a, TierUpWorkerId>,
    tier_up_busy: GuardedVec<'a, Option<JobKey>>,
    tier_up_jobs: OrderMap<JobKey, TierUpEntry, FixedState, Alloc<'a>>,
    tier_up_queue: GuardedVec<'a, JobKey>,
    tier_up_inflight: usize,
    osr_urgency: OrderMap<JobKey, u8, FixedState, Alloc<'a>>,
    osr_jobs: OrderMap<OsrJobKey, OsrJobEntry, FixedState, Alloc<'a>>,
    osr_deferred: GuardedVec<'a, DeferredOsr>,
    osr_inflight: usize,
    next_seq: u64,
    last_now: Nanos,
    #[cfg(test)]
    plant: JitPlant,
}

impl<'a> JitScheduler<'a> {
    /// Creates a new [`JitScheduler`] with `config`, allocating all tables in `alloc`.
    pub fn new(config: JitConfig, alloc: Alloc<'a>) -> Result<JitScheduler<'a>, JitSchedError> {
        #[cfg(test)]
        {
            JitScheduler::new_planted(config, JitPlant::None, alloc)
        }
        #[cfg(not(test))]
        {
            with alloc = alloc { JitScheduler::build(config) }
        }
    }

    #[cfg(test)]
    pub fn new_planted(config: JitConfig, plant: JitPlant, alloc: Alloc<'a>) -> Result<JitScheduler<'a>, JitSchedError> {
        let mut sched = with alloc = alloc { JitScheduler::build(config) }?;
        sched.plant = plant;
        Ok(sched)
    }

    fn build(config: JitConfig) -> Result<JitScheduler<'a>, JitSchedError> using alloc: Alloc<'a> {
        if config.compile_workers == 0 {
            return Err(JitSchedError::ZeroCompileWorkers);
        }
        // Each pool indexes parallel idle-ID and busy-job arrays. The larger
        // element bounds both lengths, including on 32-bit targets.
        let capacity = isize::MAX.unsigned_abs() / core::mem::size_of::<Option<JobKey>>();
        let limit = u32::try_from(capacity).unwrap_or(u32::MAX);
        let cw = blaze_int::idx(config.compile_workers);
        let tw = blaze_int::idx(config.tier_up_workers);
        if cw > capacity {
            return Err(JitSchedError::InvalidCompileWorker {
                worker: JitWorkerId(config.compile_workers - 1),
                count: limit,
            });
        }
        if tw > capacity {
            return Err(JitSchedError::InvalidTierUpWorker {
                worker: TierUpWorkerId(config.tier_up_workers - 1),
                count: limit,
            });
        }
        let mut compile_idle = GuardedVec::with_capacity(cw);
        let mut compile_busy = GuardedVec::with_capacity(cw);
        for w in (0..config.compile_workers).rev() {
            compile_idle.push(JitWorkerId(w));
            compile_busy.push(None);
        }

        let mut tier_up_idle = GuardedVec::with_capacity(tw);
        let mut tier_up_busy = GuardedVec::with_capacity(tw);
        for w in (0..config.tier_up_workers).rev() {
            tier_up_idle.push(TierUpWorkerId(w));
            tier_up_busy.push(None);
        }

        Ok(JitScheduler {
            config,
            alloc,
            compile_idle,
            compile_busy,
            jobs: OrderMap::new(OrderMapOpts { hasher: FixedState, alloc, capacity: None }),
            demand_queue: guard(VecDeque::new(), alloc),
            spec_queue: GuardedVec::new(),
            blocked: OrderMap::new(OrderMapOpts { hasher: FixedState, alloc, capacity: None }),
            busy_demand_count: 0,
            busy_spec_count: 0,
            tier_up_idle,
            tier_up_busy,
            tier_up_jobs: OrderMap::new(OrderMapOpts { hasher: FixedState, alloc, capacity: None }),
            tier_up_queue: GuardedVec::new(),
            tier_up_inflight: 0,
            osr_urgency: OrderMap::new(OrderMapOpts { hasher: FixedState, alloc, capacity: None }),
            osr_jobs: OrderMap::new(OrderMapOpts { hasher: FixedState, alloc, capacity: None }),
            osr_deferred: GuardedVec::new(),
            osr_inflight: 0,
            next_seq: 0,
            last_now: Nanos(0),
            #[cfg(test)]
            plant: JitPlant::None,
        })
    }

    /// Returns `true` whenever any Tier-0 compile, Tier-1 opt tier-up, or OSR job is queued,
    /// deferred, or running, or any blocked demand is active. Drivers use this to select
    /// `ACTIVE_POLL_TICK`.
    pub fn has_inflight(&self) -> bool {
        self.busy_demand_count > 0
            || self.busy_spec_count > 0
            || !self.demand_queue.0.is_empty()
            || !self.spec_queue.is_empty()
            || !self.blocked.is_empty()
            || self.tier_up_inflight > 0
            || self.osr_inflight > 0
            || !self.osr_deferred.is_empty()
    }

    /// Current 3-bit V8-style OSR urgency (`0..=OSR_URGENCY_MAX`) for `(run, symbol)`.
    pub fn osr_urgency(&self, run: RunId, symbol: Symbol) -> u8 {
        self.osr_urgency.get(&JobKey { run, symbol }).copied().unwrap_or(0)
    }

    /// Current number of in-flight mid-loop OSR compilations.
    pub fn osr_inflight(&self) -> usize {
        self.osr_inflight
    }

    /// Returns `true` if `(run, symbol)` is currently tracked in the Tier-0 pool or blocked table.
    pub fn is_compile_active(&self, run: RunId, symbol: Symbol) -> bool {
        let key = JobKey { run, symbol };
        self.jobs.contains_key(&key) || self.blocked.contains_key(&key)
    }

    /// Returns `true` if `(run, symbol)` is already queued, running, promoted, or skipped in Tier-1.
    pub fn is_tier_up_known(&self, run: RunId, symbol: Symbol) -> bool {
        self.tier_up_jobs
            .get(&JobKey { run, symbol })
            .is_some_and(|entry| match entry.status {
                TierUpStatus::Queued
                | TierUpStatus::Running(_)
                | TierUpStatus::Done
                | TierUpStatus::Skipped => true,
                TierUpStatus::Closing(_) => false,
            })
    }

    /// Current number of queued + running Tier-1 opt tier-up jobs.
    pub fn tier_up_inflight(&self) -> usize {
        self.tier_up_inflight
    }

    /// Number of Tier-0 workers currently running `Demand` jobs.
    pub fn demand_busy(&self) -> usize {
        self.busy_demand_count
    }

    /// Number of Tier-0 workers currently running `Speculative` jobs.
    pub fn speculative_busy(&self) -> usize {
        self.busy_spec_count
    }

    /// Number of idle Tier-0 workers.
    pub fn compile_idle_count(&self) -> usize {
        self.compile_idle.len()
    }

    /// Earliest `demand_bound` / hard-total deadline across all waiting threads, if any.
    pub fn next_deadline(&self) -> Option<Nanos> {
        let bound = self.config.demand_bound;
        let mut earliest: Option<Nanos> = None;
        for (_, job) in self.jobs.iter() {
            let started_at = job.status.started_at();
            for waiter in job.waiters.iter() {
                let (dl, _) = waiter_deadline(started_at, waiter.asked_at, bound);
                earliest = Some(earliest.map_or(dl, |cur| cur.min(dl)));
            }
        }
        for (_, blk) in self.blocked.iter() {
            let dep_started = blk
                .waiting_on
                .and_then(|dep| self.jobs.get(&dep))
                .and_then(|dep_job| dep_job.status.started_at());
            for waiter in blk.waiters.iter() {
                let (dl, _) = waiter_deadline(dep_started, waiter.asked_at, bound);
                earliest = Some(earliest.map_or(dl, |cur| cur.min(dl)));
            }
        }
        earliest
    }

    fn observe_now(&mut self, now: Nanos) {
        if now.0 > self.last_now.0 {
            self.last_now = now;
        }
    }

    fn alloc_seq(&mut self) -> u64 {
        let s = self.next_seq;
        self.next_seq = self.next_seq.wrapping_add(1);
        s
    }

    #[cfg(test)]
    fn is_plant(&self, p: JitPlant) -> bool {
        self.plant == p
    }

    /// Deterministic preferred Tier-0 worker `(affinity % compile_workers)` for `affinity`
    /// (e.g. `u64::from(tabled.0)` so monomorphizations of the same generic item warm one worker's caches).
    pub fn home_worker(&self, affinity: u64) -> JitWorkerId {
        let cw = u64::from(self.config.compile_workers);
        JitWorkerId(u32::try_from(affinity % cw).unwrap_or(0))
    }

    /// Feeds one event into the scheduler and appends all resulting effects to `out` in order.
    pub fn step(&mut self, event: JitEvent, out: &mut impl Extend<JitEffect>) -> Result<(), JitSchedError> {
        self.step_with_affinity(event, None, out)
    }

    /// Like [`Self::step`], attaching an optional Tier-0 worker affinity hint (`affinity`, e.g.
    /// `u64::from(tabled.0)`) to any compile job created or queued by `event`.
    ///
    /// When dispatching, `JitScheduler` prefers idle home worker `(affinity % compile_workers)`
    /// and deterministically falls back to the nearest clockwise idle worker when the home worker
    /// is busy (zero starvation).
    pub fn step_with_affinity(
        &mut self,
        event: JitEvent,
        affinity: Option<u64>,
        out: &mut impl Extend<JitEffect>,
    ) -> Result<(), JitSchedError> {
        self.feed(affinity, event, out)
    }

    // The driver owns its effect buffer. Emit directly into it, preserving order even on errors.
    fn feed(
        &mut self,
        affinity: Option<u64>,
        event: JitEvent,
        out: &mut impl Extend<JitEffect>,
    ) -> Result<(), JitSchedError> {
        match event {
            JitEvent::DemandTrap { run, symbol, waiter } => {
                self.observe_now(waiter.asked_at);
                self.on_demand_trap(JobKey { run, symbol }, waiter, affinity, out);
            }
            JitEvent::BlockDemandOn { run, symbol, dep, waiter, now } => {
                self.observe_now(now);
                self.on_block_demand_on(JobKey { run, symbol }, JobKey { run, symbol: dep }, waiter, now, affinity, out);
            }
            JitEvent::EnqueueSpeculative { run, symbol, weight, now } => {
                self.observe_now(now);
                self.on_enqueue_speculative(JobKey { run, symbol }, weight, affinity, out);
            }
            JitEvent::CompileFinished { worker, run, symbol, ok, now } => {
                self.observe_now(now);
                self.on_compile_finished(worker, JobKey { run, symbol }, ok, out)?;
            }
            JitEvent::RequestTierUp { run, slot, symbol, priority, proactive, now } => {
                self.observe_now(now);
                self.on_request_tier_up(JobKey { run, symbol }, slot, priority, proactive, out);
            }
            JitEvent::TierUpFinished { worker, run, symbol, ok, now } => {
                self.observe_now(now);
                self.on_tier_up_finished(worker, JobKey { run, symbol }, ok, out)?;
            }
            JitEvent::RequestOsr { run, slot, symbol, header, loop_depth, now } => {
                self.observe_now(now);
                self.on_request_osr(JobKey { run, symbol }, slot, header, loop_depth, out);
            }
            JitEvent::OsrFinished { run, symbol, header, ok, now } => {
                self.observe_now(now);
                self.on_osr_finished(OsrJobKey { run, symbol, header }, ok, out);
            }
            JitEvent::Tick { now } => {
                self.observe_now(now);
                with alloc = self.alloc { self.on_tick(now, out); }
            }
            JitEvent::RunEnded { run } => {
                with alloc = self.alloc { self.on_run_ended(run, out); }
            }
        }
        Ok(())
    }

    /// Driver callback after [`JitEffect::ResumeBlockedDemand`]: `symbol` is now ready in `Lazy`
    /// and settled; emits [`JitEffect::WakeWaiter`] for every accumulated waiter.
    pub fn settle_resumed_demand(&mut self, run: RunId, symbol: Symbol, out: &mut impl Extend<JitEffect>) {
        self.wake_resumed(run, symbol, out);
    }

    fn wake_resumed(&mut self, run: RunId, symbol: Symbol, out: &mut impl Extend<JitEffect>) {
        let key = JobKey { run, symbol };
        if let Some(blk) = self.blocked.swap_remove(&key) {
            for waiter in blk.waiters.iter().copied() {
                out.extend([JitEffect::WakeWaiter { run, symbol, waiter }]);
            }
        }
    }

    /// Driver callback after [`JitEffect::ResumeBlockedDemand`]: `symbol` failed while re-probing
    /// in `Lazy`; emits [`JitEffect::FailDemand`] for every accumulated waiter.
    pub fn fail_resumed_demand(
        &mut self,
        run: RunId,
        symbol: Symbol,
        why: DemandFailWhy,
        out: &mut impl Extend<JitEffect>,
    ) {
        let key = JobKey { run, symbol };
        if let Some(blk) = self.blocked.swap_remove(&key) {
            for waiter in blk.waiters.iter().copied() {
                out.extend([JitEffect::FailDemand { run, symbol, waiter, why }]);
            }
        }
    }

    /// Driver callback after [`JitEffect::ResumeBlockedDemand`]: `symbol` now needs its own
    /// Tier-0 code compiled; transfers all its accumulated waiters into the `Demand` compile queue
    /// (attaching if already in-flight) and dispatches immediately.
    pub fn promote_resumed_to_compile(
        &mut self,
        run: RunId,
        symbol: Symbol,
        out: &mut impl Extend<JitEffect>,
    ) {
        self.queue_resumed(run, symbol, None, out);
    }

    /// Like [`Self::promote_resumed_to_compile`], attaching an optional Tier-0 worker `affinity` hint.
    pub fn promote_resumed_to_compile_with_affinity(
        &mut self,
        run: RunId,
        symbol: Symbol,
        affinity: Option<u64>,
        out: &mut impl Extend<JitEffect>,
    ) {
        self.queue_resumed(run, symbol, affinity, out);
    }

    fn queue_resumed(
        &mut self,
        run: RunId,
        symbol: Symbol,
        affinity: Option<u64>,
        out: &mut impl Extend<JitEffect>,
    ) {
        let key = JobKey { run, symbol };
        let Some(blk) = self.blocked.swap_remove(&key) else {
            return;
        };
        if let Some(job) = self.jobs.get_mut(&key) {
            let was_spec = job.class == JobClass::Speculative;
            job.class = JobClass::Demand;
            if job.affinity.is_none() {
                job.affinity = affinity;
            }
            for waiter in blk.waiters.iter().copied() {
                job.waiters.push(waiter);
            }
            if was_spec {
                match job.status {
                    CompileStatus::Queued => {
                        remove_from_vec(&mut self.spec_queue, key);
                        with alloc = self.alloc { self.demand_queue.0.push_back(key); }
                    }
                    CompileStatus::Running { .. } => {
                        self.busy_spec_count = self.busy_spec_count.saturating_sub(1);
                        self.busy_demand_count += 1;
                    }
                }
            }
        } else {
            let seq = self.alloc_seq();
            let state = CompileJobState {
                class: JobClass::Demand,
                status: CompileStatus::Queued,
                weight: u64::MAX,
                seq,
                affinity,
                waiters: blk.waiters,
                dependents: OrderSet::new(OrderSetOpts { hasher: FixedState, alloc: self.alloc, capacity: None }),
            };
            self.jobs.insert(key, state);
            with alloc = self.alloc { self.demand_queue.0.push_back(key); }
        }
        self.dispatch_compile(out);
    }

    fn on_demand_trap(&mut self, key: JobKey, waiter: Waiter, affinity: Option<u64>, out: &mut impl Extend<JitEffect>) {
        #[cfg(test)]
        let drop_extra_plant = self.is_plant(JitPlant::DropExtraWaiters);
        #[cfg(test)]
        let dup_compile_plant = self.is_plant(JitPlant::DuplicateCompile);

        // 1. Already blocked on a dependency: attach waiter to the blocked entry.
        if let Some(blk) = self.blocked.get_mut(&key) {
            #[cfg(test)]
            if drop_extra_plant && !blk.waiters.is_empty() {
                return;
            }
            blk.waiters.push(waiter);
            return;
        }

        // 2. Already queued or running in Tier-0 pool: singleflight attach + Speculative->Demand upgrade!
        if let Some(job) = self.jobs.get_mut(&key) {
            #[cfg(test)]
            if let Some(dup_worker) = dup_compile_plant.then(|| self.compile_idle.pop()).flatten() {
                let index = blaze_int::idx(dup_worker.0);
                let Some(busy) = self.compile_busy.get_mut(index) else { return };
                *busy = Some(key);
                self.busy_demand_count += 1;
                out.extend([JitEffect::DispatchCompile {
                    worker: dup_worker,
                    run: key.run,
                    symbol: key.symbol,
                    class: JobClass::Demand,
                }]);
            }

            let was_spec = job.class == JobClass::Speculative;
            job.class = JobClass::Demand;
            if job.affinity.is_none() {
                job.affinity = affinity;
            }
            #[cfg(test)]
            let skip_waiter = drop_extra_plant && !job.waiters.is_empty();
            #[cfg(not(test))]
            let skip_waiter = false;
            if !skip_waiter {
                job.waiters.push(waiter);
            }
            if was_spec {
                match job.status {
                    CompileStatus::Queued => {
                        remove_from_vec(&mut self.spec_queue, key);
                        with alloc = self.alloc { self.demand_queue.0.push_back(key); }
                        self.dispatch_compile(out);
                    }
                    CompileStatus::Running { .. } => {
                        self.busy_spec_count = self.busy_spec_count.saturating_sub(1);
                        self.busy_demand_count += 1;
                    }
                }
            }
            return;
        }

        // 3. Brand-new Demand compile.
        let seq = self.alloc_seq();
        let mut waiters = GuardedVec::with_capacity_in(1, self.alloc);
        waiters.push(waiter);
        self.jobs.insert(
            key,
            CompileJobState {
                class: JobClass::Demand,
                status: CompileStatus::Queued,
                weight: u64::MAX,
                seq,
                affinity,
                waiters,
                dependents: OrderSet::new(OrderSetOpts { hasher: FixedState, alloc: self.alloc, capacity: None }),
            },
        );
        with alloc = self.alloc { self.demand_queue.0.push_back(key); }
        self.dispatch_compile(out);
    }

    fn on_block_demand_on(
        &mut self,
        symbol_key: JobKey,
        dep_key: JobKey,
        waiter: Option<Waiter>,
        _now: Nanos,
        dep_affinity: Option<u64>,
        out: &mut impl Extend<JitEffect>,
    ) {
        // Guard against self-block cycles.
        if symbol_key == dep_key {
            if let Some(w) = waiter {
                self.on_demand_trap(symbol_key, w, dep_affinity, out);
            }
            // A re-probe after ResumeBlockedDemand already has waiters and
            // need not supply a new one. No dependency remains to wake them.
            if self.blocked.get(&symbol_key).is_some_and(|blk| blk.waiting_on.is_none()) {
                self.queue_resumed(symbol_key.run, symbol_key.symbol, dep_affinity, out);
            }
            return;
        }

        // Ensure `symbol_key` exists in `blocked` and attach `waiter` (preserving any existing waiters).
        #[cfg(test)]
        let drop_extra_plant = self.is_plant(JitPlant::DropExtraWaiters);
        if let Some(blk) = self.blocked.get_mut(&symbol_key) {
            // A re-probe may redirect a live demand before its old dependency
            // starts. No waiter need expire to make that queued job orphaned.
            if let Some(old) = blk.waiting_on.replace(dep_key).filter(|old| *old != dep_key) {
                if let Some(job) = self.jobs.get_mut(&old).filter(|job| job.status == CompileStatus::Queued) {
                    job.dependents.shift_remove(&symbol_key);
                    if job.dependents.is_empty() && job.waiters.is_empty() {
                        self.jobs.swap_remove(&old);
                        retain_demand(&mut self.demand_queue.0, |key| *key != old);
                        out.extend([JitEffect::AbandonQueued { run: old.run, symbol: old.symbol }]);
                    }
                }
            }
            if let Some(w) = waiter {
                #[cfg(test)]
                let drop_extra = drop_extra_plant && !blk.waiters.is_empty();
                #[cfg(not(test))]
                let drop_extra = false;
                if !drop_extra {
                    blk.waiters.push(w);
                }
            }
        } else {
            let mut waiters = GuardedVec::with_capacity_in(usize::from(waiter.is_some()), self.alloc);
            if let Some(w) = waiter {
                waiters.push(w);
            }
            self.blocked.insert(symbol_key, BlockedDemand { waiting_on: Some(dep_key), waiters });
        }

        // Schedule or upgrade `dep_key` as a Demand job and link `symbol_key` as a dependent.
        if let Some(dep_job) = self.jobs.get_mut(&dep_key) {
            if dep_job.affinity.is_none() {
                dep_job.affinity = dep_affinity;
            }
            dep_job.dependents.insert(symbol_key);
            if dep_job.class == JobClass::Speculative {
                dep_job.class = JobClass::Demand;
                match dep_job.status {
                    CompileStatus::Queued => {
                        remove_from_vec(&mut self.spec_queue, dep_key);
                        with alloc = self.alloc { self.demand_queue.0.push_back(dep_key); }
                        self.dispatch_compile(out);
                    }
                    CompileStatus::Running { .. } => {
                        self.busy_spec_count = self.busy_spec_count.saturating_sub(1);
                        self.busy_demand_count += 1;
                    }
                }
            }
        } else {
            let seq = self.alloc_seq();
            let mut dependents = OrderSet::new(OrderSetOpts { hasher: FixedState, alloc: self.alloc, capacity: Some(1) });
            dependents.insert(symbol_key);
            self.jobs.insert(
                dep_key,
                CompileJobState {
                    class: JobClass::Demand,
                    status: CompileStatus::Queued,
                    weight: u64::MAX,
                    seq,
                    affinity: dep_affinity,
                    waiters: GuardedVec::new_in(self.alloc),
                    dependents,
                },
            );
            with alloc = self.alloc { self.demand_queue.0.push_back(dep_key); }
            self.dispatch_compile(out);
        }
    }

    fn on_enqueue_speculative(
        &mut self,
        key: JobKey,
        weight: u64,
        affinity: Option<u64>,
        out: &mut impl Extend<JitEffect>,
    ) {
        if self.blocked.contains_key(&key) {
            return;
        }
        if let Some(job) = self.jobs.get_mut(&key) {
            if job.class == JobClass::Speculative && weight > job.weight {
                job.weight = weight;
            }
            if job.affinity.is_none() {
                job.affinity = affinity;
            }
            return;
        }
        if self.config.max_speculative_queued == 0 {
            out.extend([JitEffect::EvictSpeculative { run: key.run, symbol: key.symbol }]);
            return;
        }
        if self.spec_queue.len() >= self.config.max_speculative_queued {
            // Find the lowest-priority queued speculative job (lowest weight, then newest seq).
            let mut worst_idx: Option<usize> = None;
            let mut worst_score: (u64, u64) = (u64::MAX, 0);
            for (idx, cand) in self.spec_queue.iter().enumerate() {
                if let Some(job) = self.jobs.get(cand) {
                    let score = (job.weight, job.seq);
                    if worst_idx.is_none() || score.0 < worst_score.0 || (score.0 == worst_score.0 && score.1 > worst_score.1) {
                        worst_idx = Some(idx);
                        worst_score = score;
                    }
                }
            }
            let evicted = worst_idx.filter(|_| weight > worst_score.0).and_then(|idx| self.spec_queue.remove_swap(idx));
            if let Some(evicted) = evicted {
                self.jobs.swap_remove(&evicted);
                out.extend([JitEffect::EvictSpeculative { run: evicted.run, symbol: evicted.symbol }]);
            } else {
                out.extend([JitEffect::EvictSpeculative { run: key.run, symbol: key.symbol }]);
                return;
            }
        }

        let seq = self.alloc_seq();
        self.jobs.insert(
            key,
            CompileJobState {
                class: JobClass::Speculative,
                status: CompileStatus::Queued,
                weight,
                seq,
                affinity,
                waiters: GuardedVec::new_in(self.alloc),
                dependents: OrderSet::new(OrderSetOpts { hasher: FixedState, alloc: self.alloc, capacity: None }),
            },
        );
        self.spec_queue.push(key);
        self.dispatch_compile(out);
    }

    /// Selects and removes one idle Tier-0 compile worker:
    /// - When `affinity` is `Some(key)`, prefers the idle home worker `(key % compile_workers)`
    ///   and otherwise deterministically selects the nearest clockwise idle worker (zero starvation).
    /// - When `affinity` is `None`, pops the most recently idle worker (LIFO cache locality).
    fn take_idle_compile_worker(&mut self, affinity: Option<u64>) -> Option<JitWorkerId> {
        if self.compile_idle.is_empty() {
            return None;
        }
        let Some(key) = affinity else {
            return self.compile_idle.pop();
        };
        let cw = self.config.compile_workers;
        let home = self.home_worker(key).0;
        let mut best_pos = 0usize;
        let mut best_dist = u32::MAX;
        for (pos, &worker) in self.compile_idle.iter().enumerate() {
            let dist = if worker.0 >= home {
                worker.0 - home
            } else {
                (cw - home) + worker.0
            };
            if dist < best_dist {
                best_dist = dist;
                best_pos = pos;
                if dist == 0 {
                    break;
                }
            }
        }
        self.compile_idle.remove_shift(best_pos)
    }

    fn dispatch_compile(&mut self, out: &mut impl Extend<JitEffect>) {
        // 1. Always dispatch Demand jobs first to any idle worker (honoring affinity when idle).
        while !self.compile_idle.is_empty() {
            let Some(key) = self.demand_queue.0.pop_front() else {
                break;
            };
            let Some((is_queued, affinity)) =
                self.jobs.get(&key).map(|job| (job.status == CompileStatus::Queued, job.affinity))
            else {
                continue;
            };
            if !is_queued {
                continue;
            }
            let Some(worker) = self.take_idle_compile_worker(affinity) else {
                with alloc = self.alloc { self.demand_queue.0.push_front(key); }
                break;
            };
            if let Some(job) = self.jobs.get_mut(&key) {
                let Some(busy) = self.compile_busy.get_mut(blaze_int::idx(worker.0)) else {
                    self.compile_idle.push(worker);
                    with alloc = self.alloc { self.demand_queue.0.push_front(key); }
                    break;
                };
                job.status = CompileStatus::Running { worker, started_at: self.last_now };
                *busy = Some(key);
                self.busy_demand_count += 1;
                out.extend([JitEffect::DispatchCompile {
                    worker,
                    run: key.run,
                    symbol: key.symbol,
                    class: JobClass::Demand,
                }]);
            } else {
                self.compile_idle.push(worker);
            }
        }

        // 2. Dispatch Speculative jobs by descending PGO weight (FIFO tie-break), strictly
        //    preserving `effective_reserve` idle workers for Demand traps when `compile_workers >= 2`.
        #[cfg(test)]
        let reserve = if self.is_plant(JitPlant::StarveDemandWorker) {
            0
        } else {
            self.config.effective_reserve()
        };
        #[cfg(not(test))]
        let reserve = self.config.effective_reserve();

        while self.compile_idle.len() > reserve && !self.spec_queue.is_empty() {
            let mut best_idx: Option<usize> = None;
            let mut best_weight = 0u64;
            let mut best_seq = u64::MAX;
            for (idx, cand) in self.spec_queue.iter().enumerate() {
                let Some(job) = self.jobs.get(cand) else { continue };
                if job.status == CompileStatus::Queued
                    && (best_idx.is_none()
                        || job.weight > best_weight
                        || (job.weight == best_weight && job.seq < best_seq))
                {
                    best_idx = Some(idx);
                    best_weight = job.weight;
                    best_seq = job.seq;
                }
            }
            let Some(idx) = best_idx else {
                self.spec_queue.clear();
                break;
            };
            let Some(key) = self.spec_queue.remove_swap(idx) else { break };
            let affinity = self.jobs.get(&key).and_then(|job| job.affinity);
            let Some(worker) = self.take_idle_compile_worker(affinity) else {
                self.spec_queue.push(key);
                break;
            };
            if let Some(job) = self.jobs.get_mut(&key) {
                let Some(busy) = self.compile_busy.get_mut(blaze_int::idx(worker.0)) else {
                    self.compile_idle.push(worker);
                    self.spec_queue.push(key);
                    break;
                };
                job.status = CompileStatus::Running { worker, started_at: self.last_now };
                *busy = Some(key);
                self.busy_spec_count += 1;
                out.extend([JitEffect::DispatchCompile {
                    worker,
                    run: key.run,
                    symbol: key.symbol,
                    class: JobClass::Speculative,
                }]);
            } else {
                self.compile_idle.push(worker);
            }
        }
    }

    fn on_compile_finished(
        &mut self,
        worker: JitWorkerId,
        key: JobKey,
        ok: bool,
        out: &mut impl Extend<JitEffect>,
    ) -> Result<(), JitSchedError> {
        let invalid = JitSchedError::InvalidCompileWorker { worker, count: self.config.compile_workers };
        let index = blaze_int::idx(worker.0);
        let slot = self.compile_busy.get_mut(index).ok_or(invalid)?;
        let Some(assigned) = *slot else {
            return Err(JitSchedError::CompileWorkerIdle { worker });
        };
        if assigned != key {
            return Err(JitSchedError::CompileWorkerMismatch { worker, assigned, reported: key });
        }
        *slot = None;
        self.compile_idle.push(worker);

        let completed_key = assigned;
        if let Some(job) = self.jobs.swap_remove(&completed_key) {
            match job.class {
                JobClass::Demand => self.busy_demand_count = self.busy_demand_count.saturating_sub(1),
                JobClass::Speculative => self.busy_spec_count = self.busy_spec_count.saturating_sub(1),
            }
            let has_waiters = !job.waiters.is_empty();
            let has_deps = !job.dependents.is_empty();
            if ok {
                if has_waiters {
                    out.extend([JitEffect::SettleDemand {
                        run: completed_key.run,
                        symbol: completed_key.symbol,
                    }]);
                    for waiter in job.waiters.iter().copied() {
                        out.extend([JitEffect::WakeWaiter {
                            run: completed_key.run,
                            symbol: completed_key.symbol,
                            waiter,
                        }]);
                    }
                } else if !has_deps {
                    out.extend([JitEffect::FinishSpeculative {
                        run: completed_key.run,
                        symbol: completed_key.symbol,
                    }]);
                }
                for dep_key in job.dependents.iter().copied() {
                    if let Some(blk) = self.blocked.get_mut(&dep_key).filter(|blk| blk.waiting_on == Some(completed_key)) {
                        blk.waiting_on = None;
                        out.extend([JitEffect::ResumeBlockedDemand {
                            run: dep_key.run,
                            symbol: dep_key.symbol,
                        }]);
                    }
                }
            } else {
                if has_waiters {
                    for waiter in job.waiters.iter().copied() {
                        out.extend([JitEffect::FailDemand {
                            run: completed_key.run,
                            symbol: completed_key.symbol,
                            waiter,
                            why: DemandFailWhy::CompileFailed,
                        }]);
                    }
                } else if !has_deps {
                    out.extend([JitEffect::AbandonSpeculative {
                        run: completed_key.run,
                        symbol: completed_key.symbol,
                    }]);
                }
                for dep_key in job.dependents.iter().copied() {
                    // A timed-out demand can be replaced while its old dependency still runs.
                    let Some((index, _, entry)) = self.blocked.get_full(&dep_key) else { continue };
                    if entry.waiting_on != Some(completed_key) {
                        continue;
                    }
                    if let Some((_, blk)) = self.blocked.swap_remove_index(index) {
                        for waiter in blk.waiters.iter().copied() {
                            out.extend([JitEffect::FailDemand {
                                run: dep_key.run,
                                symbol: dep_key.symbol,
                                waiter,
                                why: DemandFailWhy::CompileFailed,
                            }]);
                        }
                    }
                }
            }
        } else {
            // Duplicate-compile plant or RunEnded already removed the entry from `jobs`.
            self.busy_demand_count = self.busy_demand_count.saturating_sub(1);
        }

        self.dispatch_compile(out);
        Ok(())
    }

    fn on_request_tier_up(
        &mut self,
        key: JobKey,
        slot: SlotId,
        priority: u64,
        proactive: bool,
        out: &mut impl Extend<JitEffect>,
    ) {
        if let Some(entry) = self.tier_up_jobs.get_mut(&key) {
            match entry.status {
                TierUpStatus::Queued | TierUpStatus::Running(_) => {
                    // Singleflight: upgrade proactive -> runtime notification without duplicate compile.
                    if !proactive {
                        entry.proactive = false;
                        entry.slot = slot;
                    }
                    if priority > entry.priority {
                        entry.priority = priority;
                    }
                }
                TierUpStatus::Closing(_) => {
                    if !proactive {
                        out.extend([JitEffect::EmitTierUpSkip {
                            run: key.run,
                            slot,
                            symbol: key.symbol,
                            why: TierUpSkipWhy::RunClosed,
                        }]);
                    }
                }
                TierUpStatus::Done | TierUpStatus::Skipped => {
                    if !proactive {
                        out.extend([JitEffect::EmitTierUpSkip {
                            run: key.run,
                            slot,
                            symbol: key.symbol,
                            why: TierUpSkipWhy::Failed,
                        }]);
                    }
                }
            }
            return;
        }

        if self.config.tier_up_workers == 0 || self.tier_up_inflight >= self.config.max_tier_up_inflight {
            if !proactive {
                out.extend([JitEffect::EmitTierUpSkip {
                    run: key.run,
                    slot,
                    symbol: key.symbol,
                    why: TierUpSkipWhy::OverCapacity,
                }]);
            }
            return;
        }

        let seq = self.alloc_seq();
        self.tier_up_jobs.insert(
            key,
            TierUpEntry {
                slot,
                priority,
                seq,
                proactive,
                status: TierUpStatus::Queued,
            },
        );
        self.tier_up_inflight += 1;
        self.tier_up_queue.push(key);
        self.dispatch_tier_up(out);
    }

    fn dispatch_tier_up(&mut self, out: &mut impl Extend<JitEffect>) {
        while !self.tier_up_idle.is_empty() && !self.tier_up_queue.is_empty() {
            // Runtime (!proactive) requests ahead of proactive PGO pre-promotions; then highest
            // priority weight; then FIFO seq.
            let mut best_idx: Option<usize> = None;
            let mut best_runtime = false;
            let mut best_priority = 0u64;
            let mut best_seq = u64::MAX;
            for (idx, cand) in self.tier_up_queue.iter().enumerate() {
                if let Some(entry) = self.tier_up_jobs.get(cand).filter(|entry| entry.status == TierUpStatus::Queued) {
                    let runtime = !entry.proactive;
                    let better = match best_idx {
                        None => true,
                        Some(_) => {
                            (runtime && !best_runtime)
                                || (runtime == best_runtime
                                    && (entry.priority > best_priority
                                        || (entry.priority == best_priority && entry.seq < best_seq)))
                        }
                    };
                    if better {
                        best_idx = Some(idx);
                        best_runtime = runtime;
                        best_priority = entry.priority;
                        best_seq = entry.seq;
                    }
                }
            }
            let Some(idx) = best_idx else {
                self.tier_up_queue.clear();
                break;
            };
            let Some(key) = self.tier_up_queue.remove_swap(idx) else { break };
            let Some(worker) = self.tier_up_idle.pop() else {
                self.tier_up_queue.push(key);
                break;
            };
            if let Some(entry) = self.tier_up_jobs.get_mut(&key) {
                let Some(busy) = self.tier_up_busy.get_mut(blaze_int::idx(worker.0)) else {
                    self.tier_up_idle.push(worker);
                    self.tier_up_queue.push(key);
                    break;
                };
                entry.status = TierUpStatus::Running(worker);
                *busy = Some(key);
                out.extend([JitEffect::DispatchTierUp {
                    worker,
                    run: key.run,
                    slot: entry.slot,
                    symbol: key.symbol,
                }]);
            } else {
                self.tier_up_idle.push(worker);
            }
        }
    }

    fn on_tier_up_finished(
        &mut self,
        worker: TierUpWorkerId,
        key: JobKey,
        ok: bool,
        out: &mut impl Extend<JitEffect>,
    ) -> Result<(), JitSchedError> {
        let invalid = JitSchedError::InvalidTierUpWorker { worker, count: self.config.tier_up_workers };
        let index = blaze_int::idx(worker.0);
        let slot_ref = self.tier_up_busy.get_mut(index).ok_or(invalid)?;
        let Some(assigned) = *slot_ref else {
            return Err(JitSchedError::TierUpWorkerIdle { worker });
        };
        if assigned != key {
            return Err(JitSchedError::TierUpWorkerMismatch { worker, assigned, reported: key });
        }
        *slot_ref = None;
        self.tier_up_idle.push(worker);

        #[cfg(test)]
        let leak_tier_up_plant = self.is_plant(JitPlant::LeakTierUpInflight);
        let is_closing = self
            .tier_up_jobs
            .get(&assigned)
            .is_some_and(|entry| matches!(entry.status, TierUpStatus::Closing(_)));
        if is_closing {
            self.tier_up_jobs.swap_remove(&assigned);
            self.tier_up_inflight = self.tier_up_inflight.saturating_sub(1);
        } else if let Some(entry) = self.tier_up_jobs.get_mut(&assigned) {
            if ok {
                entry.status = TierUpStatus::Done;
                self.tier_up_inflight = self.tier_up_inflight.saturating_sub(1);
                out.extend([JitEffect::EmitTierUpReady {
                    run: assigned.run,
                    slot: entry.slot,
                    symbol: assigned.symbol,
                }]);
            } else {
                #[cfg(test)]
                if leak_tier_up_plant {
                    // Planted bug: leak `tier_up_inflight` and drop `EmitTierUpSkip`.
                    entry.status = TierUpStatus::Skipped;
                    self.dispatch_tier_up(out);
                    return Ok(());
                }
                entry.status = TierUpStatus::Skipped;
                self.tier_up_inflight = self.tier_up_inflight.saturating_sub(1);
                if !entry.proactive {
                    out.extend([JitEffect::EmitTierUpSkip {
                        run: assigned.run,
                        slot: entry.slot,
                        symbol: assigned.symbol,
                        why: TierUpSkipWhy::Failed,
                    }]);
                }
            }
        }

        self.dispatch_tier_up(out);
        Ok(())
    }

    fn on_request_osr(
        &mut self,
        job_key: JobKey,
        slot: SlotId,
        header: u32,
        loop_depth: u8,
        out: &mut impl Extend<JitEffect>,
    ) {
        let osr_key = OsrJobKey { run: job_key.run, symbol: job_key.symbol, header };
        if self.osr_jobs.contains_key(&osr_key) {
            return;
        }

        // V8's 3-bit `osr_urgency` (`0..=7`): first hot loop sets urgency = 1 so outermost
        // loops (`loop_depth == 0`) trigger immediately (`1 > 0`) while inner loops
        // (`loop_depth >= 1`) defer. A repeat request for an already-deferred loop escalates
        // urgency by +1 (clamped to `OSR_URGENCY_MAX`).
        let existing_deferred = self.osr_deferred.iter_mut().find(|d| d.key == osr_key);
        let urgency = match self.osr_urgency.get_mut(&job_key) {
            Some(u) => {
                if existing_deferred.is_some() && *u < OSR_URGENCY_MAX {
                    *u += 1;
                }
                *u
            }
            None => {
                self.osr_urgency.insert(job_key, 1);
                1
            }
        };

        if let Some(entry) = existing_deferred {
            // A repeat can unlock several depths at saturation. Keep it in the
            // queue so all newly eligible loops dispatch outermost-first.
            entry.slot = slot;
            entry.loop_depth = entry.loop_depth.min(loop_depth);
            self.dispatch_eligible_osr_for(job_key, out);
        } else if osr_eligible(urgency, loop_depth) {
            self.dispatch_osr_job(osr_key, slot, out);
        } else {
            let max_deferred = self.config.max_tier_up_inflight.max(16);
            if self.osr_deferred.len() < max_deferred {
                let seq = self.alloc_seq();
                self.osr_deferred.push(DeferredOsr { key: osr_key, slot, loop_depth, seq });
            }
        }
    }

    fn dispatch_osr_job(&mut self, osr_key: OsrJobKey, slot: SlotId, out: &mut impl Extend<JitEffect>) {
        if self.osr_jobs.contains_key(&osr_key) {
            return;
        }
        self.osr_jobs.insert(osr_key, OsrJobEntry { slot, status: OsrJobStatus::InFlight });
        self.osr_inflight += 1;
        out.extend([JitEffect::DispatchOsr {
            run: osr_key.run,
            slot,
            symbol: osr_key.symbol,
            header: osr_key.header,
        }]);
    }

    fn dispatch_eligible_osr_for(&mut self, job_key: JobKey, out: &mut impl Extend<JitEffect>) {
        let urgency = self.osr_urgency.get(&job_key).copied().unwrap_or(0);
        loop {
            let mut best_idx: Option<usize> = None;
            let mut best_depth = u8::MAX;
            let mut best_seq = u64::MAX;
            for (idx, d) in self.osr_deferred.iter().enumerate() {
                if d.key.run == job_key.run
                    && d.key.symbol == job_key.symbol
                    && osr_eligible(urgency, d.loop_depth)
                    && (best_idx.is_none()
                        || d.loop_depth < best_depth
                        || (d.loop_depth == best_depth && d.seq < best_seq))
                {
                    best_idx = Some(idx);
                    best_depth = d.loop_depth;
                    best_seq = d.seq;
                }
            }
            let Some(idx) = best_idx else {
                break;
            };
            let Some(chosen) = self.osr_deferred.remove_swap(idx) else { break };
            self.dispatch_osr_job(chosen.key, chosen.slot, out);
        }
    }

    fn escalate_deferred_osr_on_tick(&mut self, out: &mut impl Extend<JitEffect>) using alloc: Alloc<'_> {
        if self.osr_deferred.is_empty() {
            return;
        }
        // Collect unique `(run, symbol)` keys that have deferred OSR loops so each hot symbol
        // escalates by exactly +1 per tick (capped at `OSR_URGENCY_MAX = 7`), then dispatch
        // newly eligible loops outermost-first (`loop_depth` ascending, `seq` ascending).
        // Preserve first encounter order even as dispatch swap-removes loops.
        // Eligibility is monotone in depth, so the shallowest loop decides
        // whether this symbol needs a dispatch scan at all.
        let mut syms = OrderMap::new(OrderMapOpts { hasher: FixedState, alloc, capacity: None });
        for d in self.osr_deferred.iter() {
            let jk = JobKey { run: d.key.run, symbol: d.key.symbol };
            let (_, depth) = syms.get_or_insert_with(jk, || d.loop_depth);
            *depth = (*depth).min(d.loop_depth);
        }
        for (&jk, &depth) in syms.iter() {
            let (_, urgency) = self.osr_urgency.get_or_insert_with(jk, || 0);
            if *urgency < OSR_URGENCY_MAX {
                *urgency += 1;
            }
            if osr_eligible(*urgency, depth) {
                self.dispatch_eligible_osr_for(jk, out);
            }
        }
    }

    fn on_osr_finished(&mut self, osr_key: OsrJobKey, ok: bool, out: &mut impl Extend<JitEffect>) {
        if let Some(entry) = self.osr_jobs.get_mut(&osr_key).filter(|entry| entry.status == OsrJobStatus::InFlight) {
            self.osr_inflight = self.osr_inflight.saturating_sub(1);
            if ok {
                entry.status = OsrJobStatus::Ready;
                out.extend([JitEffect::EmitOsrReady {
                    run: osr_key.run,
                    slot: entry.slot,
                    symbol: osr_key.symbol,
                    header: osr_key.header,
                }]);
            } else {
                entry.status = OsrJobStatus::Failed;
            }
        }
    }

    fn on_tick(&mut self, now: Nanos, out: &mut impl Extend<JitEffect>) using alloc: Alloc<'_> {
        let bound = self.config.demand_bound;
        let mut keys = LinearGuard::new(CapVec::<JobKey>::new(), |v| v.drop_with(alloc));

        for (&key, job) in self.jobs.iter_mut() {
            if job.waiters.is_empty() {
                continue;
            }
            let started_at = job.status.started_at();
            job.waiters.retain(|&w| {
                let (dl, effective_bound) = waiter_deadline(started_at, w.asked_at, bound);
                if now.0 >= dl.0 {
                    out.extend([JitEffect::FailDemand {
                        run: key.run,
                        symbol: key.symbol,
                        waiter: w,
                        why: DemandFailWhy::Overran { bound: effective_bound },
                    }]);
                }
                now.0 < dl.0
            });
            if job.class == JobClass::Demand
                && job.status == CompileStatus::Queued
                && job.waiters.is_empty()
                && job.dependents.is_empty()
            {
                keys.push(key);
            }
        }

        for key in keys.as_slice().iter().copied() {
            self.jobs.swap_remove(&key);
            out.extend([JitEffect::AbandonQueued { run: key.run, symbol: key.symbol }]);
        }

        if !keys.as_slice().is_empty() {
            let jobs = &self.jobs;
            retain_demand(&mut self.demand_queue.0, |key| jobs.contains_key(key));
        }

        keys.clear();
        for (&key, blk) in self.blocked.iter_mut() {
            let dep_started = blk
                .waiting_on
                .and_then(|dep| self.jobs.get(&dep))
                .and_then(|dep_job| dep_job.status.started_at());
            blk.waiters.retain(|&w| {
                let (dl, effective_bound) = waiter_deadline(dep_started, w.asked_at, bound);
                if now.0 >= dl.0 {
                    out.extend([JitEffect::FailDemand {
                        run: key.run,
                        symbol: key.symbol,
                        waiter: w,
                        why: DemandFailWhy::Overran { bound: effective_bound },
                    }]);
                }
                now.0 < dl.0
            });
            if blk.waiters.is_empty() {
                keys.push(key);
            }
        }
        for key in keys.as_slice().iter().copied() {
            self.blocked.swap_remove(&key);
        }

        // A queued dependency can have no direct waiters. Drop its stale edges
        // in one pass after expiry, before a free worker can pick up orphan work.
        if !keys.as_slice().is_empty() {
            let jobs = &mut self.jobs;
            let blocked = &self.blocked;
            retain_demand(&mut self.demand_queue.0, |key| {
                let Some(job) = jobs.get_mut(key) else {
                    out.extend([JitEffect::AbandonQueued { run: key.run, symbol: key.symbol }]);
                    return false;
                };
                job.dependents.retain(|symbol| blocked.get(symbol).is_some_and(|blk| blk.waiting_on == Some(*key)));
                if job.waiters.is_empty() && job.dependents.is_empty() {
                    jobs.swap_remove(key);
                    out.extend([JitEffect::AbandonQueued { run: key.run, symbol: key.symbol }]);
                    return false;
                }
                true
            });
        }

        self.escalate_deferred_osr_on_tick(out);
    }

    fn on_run_ended(&mut self, run: RunId, out: &mut impl Extend<JitEffect>) using alloc: Alloc<'_> {
        // Evict queued speculative jobs for `run`.
        let mut keys = LinearGuard::new(CapVec::<JobKey>::new(), |v| v.drop_with(alloc));
        self.spec_queue.retain(|&key| {
            if key.run == run {
                keys.push(key);
            }
            key.run != run
        });
        for key in keys.as_slice().iter().copied() {
            self.jobs.swap_remove(&key);
            out.extend([JitEffect::EvictSpeculative { run: key.run, symbol: key.symbol }]);
        }

        // Cancel queued demand jobs for `run`.
        let jobs = &mut self.jobs;
        retain_demand(&mut self.demand_queue.0, |key| {
            if key.run == run {
                jobs.swap_remove(key);
                out.extend([JitEffect::AbandonQueued { run: key.run, symbol: key.symbol }]);
            }
            key.run != run
        });

        // Clear waiters/dependents on running compile jobs for `run`.
        for (_, job) in self.jobs.iter_mut() {
            job.waiters.retain(|w| w.run != run);
            job.dependents.retain(|d| d.run != run);
        }

        // Remove blocked demands for `run`.
        keys.clear();
        for (&key, _) in self.blocked.iter() {
            if key.run == run {
                keys.push(key);
            }
        }
        for key in keys.as_slice().iter().copied() {
            self.blocked.swap_remove(&key);
        }

        // Retire queued and terminal (`Done`/`Skipped`) tier-up entries for `run` immediately;
        // transition still-running worker entries to `Closing` so `tier_up_inflight` stays
        // accurate until the worker actually completes and removes the entry.
        self.tier_up_queue.retain(|key| key.run != run);
        keys.clear();
        for (&key, entry) in self.tier_up_jobs.iter_mut() {
            if key.run == run {
                match entry.status {
                    TierUpStatus::Queued => {
                        self.tier_up_inflight = self.tier_up_inflight.saturating_sub(1);
                        if !entry.proactive {
                            out.extend([JitEffect::EmitTierUpSkip {
                                run: key.run,
                                slot: entry.slot,
                                symbol: key.symbol,
                                why: TierUpSkipWhy::RunClosed,
                            }]);
                        }
                        keys.push(key);
                    }
                    TierUpStatus::Running(worker) => {
                        entry.status = TierUpStatus::Closing(worker);
                        if !entry.proactive {
                            entry.proactive = true;
                            out.extend([JitEffect::EmitTierUpSkip {
                                run: key.run,
                                slot: entry.slot,
                                symbol: key.symbol,
                                why: TierUpSkipWhy::RunClosed,
                            }]);
                        }
                    }
                    TierUpStatus::Done | TierUpStatus::Skipped => {
                        keys.push(key);
                    }
                    TierUpStatus::Closing(_) => {}
                }
            }
        }
        for key in keys.as_slice().iter().copied() {
            self.tier_up_jobs.swap_remove(&key);
        }

        // Clear OSR urgency, deferred requests, and in-flight/ready entries for `run`.
        self.osr_deferred.retain(|d| d.key.run != run);
        keys.clear();
        for (&key, _) in self.osr_urgency.iter() {
            if key.run == run {
                keys.push(key);
            }
        }
        for key in keys.as_slice().iter().copied() {
            self.osr_urgency.swap_remove(&key);
        }
        let mut dead_osr = LinearGuard::new(CapVec::<OsrJobKey>::new(), |v| v.drop_with(alloc));
        for (&key, entry) in self.osr_jobs.iter() {
            if key.run == run {
                if entry.status == OsrJobStatus::InFlight {
                    self.osr_inflight = self.osr_inflight.saturating_sub(1);
                }
                dead_osr.push(key);
            }
        }
        for key in dead_osr.as_slice().iter().copied() {
            self.osr_jobs.swap_remove(&key);
        }
    }
}

fn remove_from_vec<T: PartialEq>(vec: &mut GuardedVec<'_, T>, target: T) {
    if let Some(pos) = vec.iter().position(|item| *item == target) {
        let _removed = vec.remove_swap(pos);
    }
}

#[cfg(test)]
mod tests {
    use std::collections::{BTreeMap, BTreeSet};
    use std::fmt;

    use blaze_sim::{Broken, Config, Tape, check, controls, plants};

    use super::{
        DemandFailWhy, JitConfig, JitEffect, JitEvent, JitPlant, JitSchedError, JitScheduler,
        JitWorkerId, JobClass, JobKey, OSR_URGENCY_MAX, RunId, TierUpSkipWhy, TierUpWorkerId, Waiter,
    };
    use blaze_own::blaze_int;
    use crate::first_call::Symbol;
    use crate::guarded::GuardedVec;
    use crate::test_support::{must_ok, must_some};
    use crate::{Nanos, SlotId, ThreadId};

    #[derive(Debug)]
    enum JitBroken {
        DuplicateCompile { run: u32, sym: u8 },
        LostWaiter { run: u32, thread: u64, sym: u8 },
        DoubleAnswer { run: u32, thread: u64, sym: u8 },
        DemandStarved { compile_workers: u32, busy_spec: usize, idle: usize },
        LeakedTierUpInflight { reported: usize, expected: usize },
        MissingTierUpReply { run: u32, sym: u8 },
        WorkerOverbooked { worker: u32 },
        InvalidDeadlineTimeout { asked_at: u64, failed_at: u64, bound: u64 },
        MissingFinishSpeculative { expected: usize, got: usize },
    }

    impl fmt::Display for JitBroken {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            match *self {
                JitBroken::DuplicateCompile { run, sym } => {
                    write!(f, "run {run} symbol {sym} was compiled more than once concurrently")
                }
                JitBroken::LostWaiter { run, thread, sym } => {
                    write!(f, "run {run} thread {thread} waiting on symbol {sym} was never answered")
                }
                JitBroken::DoubleAnswer { run, thread, sym } => {
                    write!(f, "run {run} thread {thread} waiting on symbol {sym} was answered twice")
                }
                JitBroken::DemandStarved { compile_workers, busy_spec, idle } => {
                    write!(
                        f,
                        "speculative work starved demand worker: workers={compile_workers}, busy_spec={busy_spec}, idle={idle}"
                    )
                }
                JitBroken::LeakedTierUpInflight { reported, expected } => {
                    write!(f, "tier_up_inflight leaked: reported={reported}, expected={expected}")
                }
                JitBroken::MissingTierUpReply { run, sym } => {
                    write!(f, "non-proactive tier-up for run {run} symbol {sym} got neither Ready nor Skip")
                }
                JitBroken::WorkerOverbooked { worker } => {
                    write!(f, "worker {worker} received a second job while busy")
                }
                JitBroken::InvalidDeadlineTimeout { asked_at, failed_at, bound } => {
                    write!(f, "waiter timed out early: asked_at={asked_at}, failed_at={failed_at}, bound={bound}")
                }
                JitBroken::MissingFinishSpeculative { expected, got } => {
                    write!(f, "expected {expected} FinishSpeculative effects, observed {got}")
                }
            }
        }
    }

    plants! {
        impl JitPlant breaks JitBroken {
            None,
            DuplicateCompile => JitBroken::DuplicateCompile { .. },
            DropExtraWaiters => JitBroken::LostWaiter { .. },
            StarveDemandWorker => JitBroken::DemandStarved { .. },
            LeakTierUpInflight => JitBroken::LeakedTierUpInflight { .. },
        }
    }

    fn sym(id: u8) -> Symbol {
        Symbol([id; 32])
    }

    fn broke(b: JitBroken) -> Broken<JitBroken> {
        Broken::Oracle(b)
    }

    fn harness(why: impl fmt::Display) -> Broken<JitBroken> {
        Broken::Harness(why.to_string())
    }

    fn jit_case(tape: &Tape, plant: JitPlant) -> Result<(), Broken<JitBroken>> {
        let compile_workers = must_ok(u32::try_from(tape.range(2..7, "compile_workers")), "small");
        let tier_up_workers = must_ok(u32::try_from(tape.range(1..4, "tier_up_workers")), "small");
        let max_tier_up = must_ok(usize::try_from(tape.range(2..8, "max_tier_up_inflight")), "small");
        let bound_ns = tape.range(50..200, "demand_bound") * 10;
        let cfg = JitConfig {
            compile_workers,
            tier_up_workers,
            reserve_demand_workers: 1,
            max_speculative_queued: 12,
            max_tier_up_inflight: max_tier_up,
            demand_bound: Nanos(bound_ns),
        };

        let alloc = blaze_own::testing::heap().alloc();
        let mut sched = JitScheduler::new_planted(cfg, plant, alloc).map_err(harness)?;
        let mut effects: GuardedVec<'_, JitEffect> = GuardedVec::new_in(alloc);

        let mut compile_busy: GuardedVec<'_, Option<(RunId, Symbol)>> =
            with alloc = alloc { GuardedVec::from_elem(None, blaze_int::idx(compile_workers)) };
        let mut tier_up_busy: GuardedVec<'_, Option<(RunId, Symbol)>> =
            with alloc = alloc { GuardedVec::from_elem(None, blaze_int::idx(tier_up_workers)) };
        // Active in-flight compiles per (run, sym) to catch DuplicateCompile.
        let mut active_compiles: BTreeMap<(u32, u8), usize> = BTreeMap::new();
        // Settled symbols (compiled OK once) per (run, sym).
        let mut settled: BTreeSet<(u32, u8)> = BTreeSet::new();
        // Pending waiters: (run, thread, sym) -> asked_at.
        let mut pending_waiters: BTreeMap<(u32, u64, u8), u64> = BTreeMap::new();
        let mut answered_waiters: BTreeSet<(u32, u64, u8)> = BTreeSet::new();
        // Runtime tier-up requests expecting Ready or Skip.
        let mut runtime_tier_up_pending: BTreeSet<(u32, u8)> = BTreeSet::new();
        let mut runtime_tier_up_replied: BTreeSet<(u32, u8)> = BTreeSet::new();
        let mut tier_up_tracked_inflight = 0usize;

        let mut now = 0u64;
        let mut next_thread = 1u64;
        let steps = must_ok(usize::try_from(tape.range(30..90, "steps")), "small");

        for _ in 0..steps {
            now += tape.below(15, "dt");
            let choice = tape.below(7, "event_kind");
            effects.clear();
            let run = RunId(must_ok(u32::try_from(tape.below(2, "run")), "small"));
            let s_id = must_ok(u8::try_from(tape.range(1..14, "sym")), "small");

            match choice {
                // Speculative enqueue (weighted).
                0 | 1 => {
                    if !settled.contains(&(run.0, s_id)) {
                        let weight = tape.range(1..1200, "pgo_weight");
                        sched
                            .feed(
                                None,
                                JitEvent::EnqueueSpeculative {
                                    run,
                                    symbol: sym(s_id),
                                    weight,
                                    now: Nanos(now),
                                },
                                &mut effects,
                            )
                            .map_err(harness)?;
                    }
                }
                // Demand trap from a child thread (may hit speculative, in-flight demand, or fresh).
                2 | 3 => {
                    if !settled.contains(&(run.0, s_id)) {
                        let tid = next_thread;
                        next_thread += 1;
                        let waiter = Waiter {
                            run,
                            thread: ThreadId(tid),
                            slot: Some(SlotId(u32::from(s_id))),
                            asked_at: Nanos(now),
                        };
                        pending_waiters.insert((run.0, tid, s_id), now);
                        // Occasionally model a shared-static dependency on sym(20 + (s_id % 3)).
                        let use_static_dep = tape.one_in(4, "shared_static")
                            && !sched.is_compile_active(run, sym(s_id));
                        if use_static_dep {
                            let dep_id = 20u8 + (s_id % 3);
                            if !settled.contains(&(run.0, dep_id)) {
                                sched
                                    .feed(
                                        None,
                                        JitEvent::BlockDemandOn {
                                            run,
                                            symbol: sym(s_id),
                                            dep: sym(dep_id),
                                            waiter: Some(waiter),
                                            now: Nanos(now),
                                        },
                                        &mut effects,
                                    )
                                    .map_err(harness)?;
                            } else {
                                sched
                                    .feed(
                                        None,
                                        JitEvent::DemandTrap { run, symbol: sym(s_id), waiter },
                                        &mut effects,
                                    )
                                    .map_err(harness)?;
                            }
                        } else {
                            sched
                                .feed(
                                    None,
                                    JitEvent::DemandTrap { run, symbol: sym(s_id), waiter },
                                    &mut effects,
                                )
                                .map_err(harness)?;
                        }
                    }
                }
                // Complete one busy Tier-0 compile worker.
                4 => {
                    let busy_workers: GuardedVec<'static, usize> = compile_busy
                        .iter()
                        .enumerate()
                        .filter_map(|(i, slot)| slot.map(|_| i))
                        .collect();
                    if let Some(&w) = tape.pick(&busy_workers, "finish_compile_worker") {
                        let (r, s) = must_some(compile_busy[w].take(), "busy");
                        let key = (r.0, s.0[0]);
                        if let Some(c) = active_compiles.get_mut(&key) {
                            *c = c.saturating_sub(1);
                            if *c == 0 {
                                active_compiles.remove(&key);
                            }
                        }
                        let ok = !tape.one_in(6, "compile_fail");
                        if ok {
                            settled.insert(key);
                        }
                        sched
                            .feed(
                                None,
                                JitEvent::CompileFinished {
                                    worker: JitWorkerId(u32::try_from(w).map_err(harness)?),
                                    run: r,
                                    symbol: s,
                                    ok,
                                    now: Nanos(now),
                                },
                                &mut effects,
                            )
                            .map_err(harness)?;
                    }
                }
                // Request Tier-1 opt tier-up (proactive or runtime).
                5 => {
                    let proactive = tape.one_in(3, "proactive_tierup");
                    let prio = tape.range(100..2000, "tierup_prio");
                    let was_known = sched.is_tier_up_known(run, sym(s_id));
                    let had_room = tier_up_tracked_inflight < max_tier_up;
                    if !proactive && !runtime_tier_up_pending.contains(&(run.0, s_id)) {
                        runtime_tier_up_pending.insert((run.0, s_id));
                    }
                    if !was_known && had_room {
                        tier_up_tracked_inflight += 1;
                    }
                    sched
                        .feed(
                            None,
                            JitEvent::RequestTierUp {
                                run,
                                slot: SlotId(u32::from(s_id)),
                                symbol: sym(s_id),
                                priority: prio,
                                proactive,
                                now: Nanos(now),
                            },
                            &mut effects,
                        )
                        .map_err(harness)?;
                }
                // Complete a Tier-1 worker or advance Tick.
                _ => {
                    let busy_tu: GuardedVec<'static, usize> = tier_up_busy
                        .iter()
                        .enumerate()
                        .filter_map(|(i, slot)| slot.map(|_| i))
                        .collect();
                    if let Some(&w) = tape.pick(&busy_tu, "finish_tierup_worker") {
                        let (r, s) = must_some(tier_up_busy[w].take(), "busy tu");
                        let ok = !tape.one_in(3, "tierup_fail");
                        tier_up_tracked_inflight = tier_up_tracked_inflight.saturating_sub(1);
                        sched
                            .feed(
                                None,
                                JitEvent::TierUpFinished {
                                    worker: TierUpWorkerId(u32::try_from(w).map_err(harness)?),
                                    run: r,
                                    symbol: s,
                                    ok,
                                    now: Nanos(now),
                                },
                                &mut effects,
                            )
                            .map_err(harness)?;
                    } else {
                        sched.feed(None, JitEvent::Tick { now: Nanos(now) }, &mut effects).map_err(harness)?;
                    }
                }
            }

            apply_effects(
                &mut sched,
                &mut effects,
                &mut compile_busy,
                &mut tier_up_busy,
                &mut active_compiles,
                &mut settled,
                &mut pending_waiters,
                &mut answered_waiters,
                &mut runtime_tier_up_replied,
                now,
                bound_ns,
            )?;

            // Check invariants after every step!
            if compile_workers >= 2 {
                let max_spec = blaze_int::idx(compile_workers) - cfg.effective_reserve();
                if sched.speculative_busy() > max_spec {
                    return Err(broke(JitBroken::DemandStarved {
                        compile_workers,
                        busy_spec: sched.speculative_busy(),
                        idle: sched.compile_idle_count(),
                    }));
                }
            }
            if sched.tier_up_inflight() != tier_up_tracked_inflight {
                return Err(broke(JitBroken::LeakedTierUpInflight {
                    reported: sched.tier_up_inflight(),
                    expected: tier_up_tracked_inflight,
                }));
            }
        }

        // Drain all remaining busy compile and tier-up workers to completion.
        let mut drain_guard = 0usize;
        while compile_busy.iter().any(Option::is_some) || tier_up_busy.iter().any(Option::is_some) {
            drain_guard += 1;
            if drain_guard > 2_000 {
                return Err(harness("drain exceeded 2000 iterations"));
            }
            now += 1;
            effects.clear();
            if let Some(w) = compile_busy.iter().position(Option::is_some) {
                let (r, s) = must_some(compile_busy[w].take(), "busy");
                let key = (r.0, s.0[0]);
                if let Some(c) = active_compiles.get_mut(&key) {
                    *c = c.saturating_sub(1);
                    if *c == 0 {
                        active_compiles.remove(&key);
                    }
                }
                settled.insert(key);
                sched
                    .feed(
                        None,
                        JitEvent::CompileFinished {
                            worker: JitWorkerId(u32::try_from(w).map_err(harness)?),
                            run: r,
                            symbol: s,
                            ok: true,
                            now: Nanos(now),
                        },
                        &mut effects,
                    )
                    .map_err(harness)?;
            } else if let Some(w) = tier_up_busy.iter().position(Option::is_some) {
                let (r, s) = must_some(tier_up_busy[w].take(), "busy tu");
                tier_up_tracked_inflight = tier_up_tracked_inflight.saturating_sub(1);
                sched
                    .feed(
                        None,
                        JitEvent::TierUpFinished {
                            worker: TierUpWorkerId(u32::try_from(w).map_err(harness)?),
                            run: r,
                            symbol: s,
                            ok: true,
                            now: Nanos(now),
                        },
                        &mut effects,
                    )
                    .map_err(harness)?;
            }
            apply_effects(
                &mut sched,
                &mut effects,
                &mut compile_busy,
                &mut tier_up_busy,
                &mut active_compiles,
                &mut settled,
                &mut pending_waiters,
                &mut answered_waiters,
                &mut runtime_tier_up_replied,
                now,
                bound_ns,
            )?;
        }

        // End-of-case oracle checks:
        // 1. Every trapped waiter was answered exactly once (none dropped!).
        if let Some((&(r, tid, s), _)) = pending_waiters.iter().next() {
            return Err(broke(JitBroken::LostWaiter { run: r, thread: tid, sym: s }));
        }
        // 2. Tier-1 inflight count drained back to 0 (no leak!).
        if sched.tier_up_inflight() != 0 {
            return Err(broke(JitBroken::LeakedTierUpInflight {
                reported: sched.tier_up_inflight(),
                expected: 0,
            }));
        }
        // 3. Every non-proactive tier-up request got Ready or Skip.
        for &(r, s) in runtime_tier_up_pending.iter() {
            if !runtime_tier_up_replied.contains(&(r, s)) {
                return Err(broke(JitBroken::MissingTierUpReply { run: r, sym: s }));
            }
        }
        Ok(())
    }

    #[expect(clippy::too_many_arguments, reason = "DST effect verifier helper")]
    fn apply_effects(
        sched: &mut JitScheduler<'_>,
        effects: &mut GuardedVec<'_, JitEffect>,
        compile_busy: &mut [Option<(RunId, Symbol)>],
        tier_up_busy: &mut [Option<(RunId, Symbol)>],
        active_compiles: &mut BTreeMap<(u32, u8), usize>,
        settled: &mut BTreeSet<(u32, u8)>,
        pending_waiters: &mut BTreeMap<(u32, u64, u8), u64>,
        answered_waiters: &mut BTreeSet<(u32, u64, u8)>,
        runtime_tier_up_replied: &mut BTreeSet<(u32, u8)>,
        now: u64,
        bound_ns: u64,
    ) -> Result<(), Broken<JitBroken>> {
        let mut idx = 0;
        while idx < effects.len() {
            let eff = effects[idx];
            idx += 1;
            match eff {
                JitEffect::DispatchCompile { worker, run, symbol, class: _ } => {
                    let slot = compile_busy
                        .get_mut(blaze_int::idx(worker.0))
                        .ok_or_else(|| harness("invalid compile worker"))?;
                    if slot.is_some() {
                        return Err(broke(JitBroken::WorkerOverbooked { worker: worker.0 }));
                    }
                    *slot = Some((run, symbol));
                    let k = (run.0, symbol.0[0]);
                    let count = active_compiles.entry(k).or_insert(0);
                    *count += 1;
                    if *count > 1 {
                        return Err(broke(JitBroken::DuplicateCompile { run: k.0, sym: k.1 }));
                    }
                }
                JitEffect::WakeWaiter { run, symbol, waiter } => {
                    let wk = (run.0, waiter.thread.0, symbol.0[0]);
                    if !answered_waiters.insert(wk) {
                        return Err(broke(JitBroken::DoubleAnswer {
                            run: wk.0,
                            thread: wk.1,
                            sym: wk.2,
                        }));
                    }
                    pending_waiters.remove(&wk);
                }
                JitEffect::FailDemand { run, symbol, waiter, why } => {
                    let wk = (run.0, waiter.thread.0, symbol.0[0]);
                    if !answered_waiters.insert(wk) {
                        return Err(broke(JitBroken::DoubleAnswer {
                            run: wk.0,
                            thread: wk.1,
                            sym: wk.2,
                        }));
                    }
                    if matches!(why, DemandFailWhy::Overran { bound } if now.saturating_sub(waiter.asked_at.0) < bound.0) {
                        return Err(broke(JitBroken::InvalidDeadlineTimeout {
                            asked_at: waiter.asked_at.0,
                            failed_at: now,
                            bound: bound_ns,
                        }));
                    }
                    pending_waiters.remove(&wk);
                }
                JitEffect::ResumeBlockedDemand { run, symbol } => {
                    if settled.contains(&(run.0, symbol.0[0])) {
                        sched.wake_resumed(run, symbol, effects);
                    } else {
                        sched.promote_resumed_to_compile(run, symbol, effects);
                    }
                }
                JitEffect::DispatchTierUp { worker, run, slot: _, symbol } => {
                    let slot = tier_up_busy
                        .get_mut(blaze_int::idx(worker.0))
                        .ok_or_else(|| harness("invalid tier-up worker"))?;
                    if slot.is_some() {
                        return Err(broke(JitBroken::WorkerOverbooked { worker: worker.0 }));
                    }
                    *slot = Some((run, symbol));
                }
                JitEffect::EmitTierUpReady { run, slot: _, symbol }
                | JitEffect::EmitTierUpSkip { run, slot: _, symbol, why: _ } => {
                    runtime_tier_up_replied.insert((run.0, symbol.0[0]));
                }
                JitEffect::SettleDemand { .. }
                | JitEffect::FinishSpeculative { .. }
                | JitEffect::AbandonSpeculative { .. }
                | JitEffect::EvictSpeculative { .. }
                | JitEffect::AbandonQueued { .. }
                | JitEffect::DispatchOsr { .. }
                | JitEffect::EmitOsrReady { .. } => {}
            }
        }
        Ok(())
    }

    #[test]
    fn jit_scheduler_64_seed_dst_and_planted_bug_controls() {
        controls(Config::cases(64), jit_case);
    }

    #[test]
    fn jit_scheduler_pgo_weight_ordering_and_deadline_expiry() {
        let alloc = blaze_own::testing::heap().alloc();
        let cfg = JitConfig {
            compile_workers: 2,
            tier_up_workers: 1,
            reserve_demand_workers: 1,
            max_speculative_queued: 2,
            max_tier_up_inflight: 2,
            demand_bound: Nanos(100),
        };
        let mut sched = must_ok(JitScheduler::new(cfg, alloc), "scheduler");
        let mut out: GuardedVec<'_, JitEffect> = GuardedVec::new_in(alloc);
        let run = RunId(0);

        // With 2 compile workers and 1 reserved for Demand, 1st speculative dispatches immediately
        // to worker 0; 2nd & 3rd stay queued, and a 4th higher-weight job evicts the lowest-weight.
        must_ok(
            sched.feed(None, JitEvent::EnqueueSpeculative { run, symbol: sym(1), weight: 100, now: Nanos(0) }, &mut out),
            "spec 1",
        );
        assert_eq!(out.as_slice(), &[JitEffect::DispatchCompile { worker: JitWorkerId(0), run, symbol: sym(1), class: JobClass::Speculative }]);
        assert_eq!(sched.compile_idle_count(), 1, "worker 1 stays reserved for Demand");
        out.clear();

        must_ok(
            sched.feed(None, JitEvent::EnqueueSpeculative { run, symbol: sym(2), weight: 200, now: Nanos(1) }, &mut out),
            "spec 2",
        );
        must_ok(
            sched.feed(None, JitEvent::EnqueueSpeculative { run, symbol: sym(3), weight: 900, now: Nanos(2) }, &mut out),
            "spec 3",
        );
        assert!(out.is_empty(), "worker 1 must stay free for Demand");

        // 4th speculative with weight 500 evicts sym(2) (weight 200), keeping sym(3) (900) and sym(4) (500).
        must_ok(
            sched.feed(None, JitEvent::EnqueueSpeculative { run, symbol: sym(4), weight: 500, now: Nanos(3) }, &mut out),
            "spec 4",
        );
        assert_eq!(out.as_slice(), &[JitEffect::EvictSpeculative { run, symbol: sym(2) }]);
        out.clear();

        // Finishing worker 0 dispatches sym(3) (highest PGO weight 900) before sym(4) (500).
        must_ok(
            sched.feed(
                None,
                JitEvent::CompileFinished { worker: JitWorkerId(0), run, symbol: sym(1), ok: true, now: Nanos(10) },
                &mut out,
            ),
            "finish 1",
        );
        assert!(out.contains(&JitEffect::DispatchCompile {
            worker: JitWorkerId(0),
            run,
            symbol: sym(3),
            class: JobClass::Speculative,
        }));
        out.clear();

        // Demand trap for sym(9) claims reserved worker 1 IMMEDIATELY, then times out on Tick(110).
        let waiter = Waiter { run, thread: ThreadId(7), slot: Some(SlotId(9)), asked_at: Nanos(10) };
        must_ok(
            sched.feed(None, JitEvent::DemandTrap { run, symbol: sym(9), waiter }, &mut out),
            "demand 9",
        );
        assert_eq!(
            out.as_slice(),
            &[JitEffect::DispatchCompile { worker: JitWorkerId(1), run, symbol: sym(9), class: JobClass::Demand }]
        );
        assert_eq!(sched.next_deadline(), Some(Nanos(110)));
        out.clear();

        must_ok(sched.feed(None, JitEvent::Tick { now: Nanos(109) }, &mut out), "tick before bound");
        assert!(out.is_empty());

        must_ok(sched.feed(None, JitEvent::Tick { now: Nanos(110) }, &mut out), "tick at bound");
        assert_eq!(
            out.as_slice(),
            &[JitEffect::FailDemand {
                run,
                symbol: sym(9),
                waiter,
                why: DemandFailWhy::Overran { bound: Nanos(100) },
            }]
        );
    }

    #[test]
    fn next_free_worker_takes_fresh_or_promoted_demand_before_max_weight_prefetch() {
        // A single slot leaves no demand reserve to mask a priority inversion.
        let alloc = blaze_own::testing::heap().alloc();
        let run = RunId(0);
        let worker = JitWorkerId(0);
        for promote in [false, true] {
            let mut sched = must_ok(JitScheduler::new(JitConfig::new(1, 0, Nanos(100)), alloc), "scheduler");
            let mut out = GuardedVec::new_in(alloc);
            for (symbol, weight) in [(sym(1), 1), (sym(2), u64::MAX), (sym(3), 0)] {
                if !promote && symbol == sym(3) {
                    continue;
                }
                must_ok(
                    sched.step(JitEvent::EnqueueSpeculative { run, symbol, weight, now: Nanos(1) }, &mut out),
                    "prefetch",
                );
            }
            let waiter = Waiter { run, thread: ThreadId(7), slot: None, asked_at: Nanos(2) };
            must_ok(sched.step(JitEvent::DemandTrap { run, symbol: sym(3), waiter }, &mut out), "demand");
            assert_eq!(
                out.as_slice(),
                &[JitEffect::DispatchCompile { worker, run, symbol: sym(1), class: JobClass::Speculative }]
            );
            out.clear();
            must_ok(
                sched.step(JitEvent::CompileFinished { worker, run, symbol: sym(1), ok: true, now: Nanos(3) }, &mut out),
                "free worker",
            );
            assert_eq!(
                out.as_slice(),
                &[
                    JitEffect::FinishSpeculative { run, symbol: sym(1) },
                    JitEffect::DispatchCompile { worker, run, symbol: sym(3), class: JobClass::Demand },
                ]
            );
        }
    }

    #[test]
    fn jit_scheduler_demand_bound_queue_vs_execution_and_hard_cap() {
        let alloc = blaze_own::testing::heap().alloc();
        let cfg = JitConfig {
            compile_workers: 1,
            tier_up_workers: 0,
            reserve_demand_workers: 0,
            max_speculative_queued: 4,
            max_tier_up_inflight: 0,
            demand_bound: Nanos(100),
        };
        let mut sched = must_ok(JitScheduler::new(cfg, alloc), "scheduler");
        let mut out: GuardedVec<'_, JitEffect> = GuardedVec::new_in(alloc);
        let run = RunId(0);

        // 1. Burst at t=0 on 1 worker: sym(1) starts immediately (started_at=0),
        //    sym(2) queues behind it, sym(3) stays queued behind sym(2).
        let w1 = Waiter { run, thread: ThreadId(1), slot: Some(SlotId(1)), asked_at: Nanos(0) };
        let w2 = Waiter { run, thread: ThreadId(2), slot: Some(SlotId(2)), asked_at: Nanos(0) };
        let w3 = Waiter { run, thread: ThreadId(3), slot: Some(SlotId(3)), asked_at: Nanos(0) };
        must_ok(sched.feed(None, JitEvent::DemandTrap { run, symbol: sym(1), waiter: w1 }, &mut out), "w1");
        out.clear();
        must_ok(sched.feed(None, JitEvent::DemandTrap { run, symbol: sym(2), waiter: w2 }, &mut out), "w2");
        assert!(out.is_empty(), "sym(2) must queue while worker 0 is busy");
        must_ok(sched.feed(None, JitEvent::DemandTrap { run, symbol: sym(3), waiter: w3 }, &mut out), "w3");
        assert!(out.is_empty(), "sym(3) must queue while worker 0 is busy");

        // 2. At t=40, sym(1) completes -> worker 0 picks up sym(2) with started_at=40.
        must_ok(
            sched.feed(
                None,
                JitEvent::CompileFinished { worker: JitWorkerId(0), run, symbol: sym(1), ok: true, now: Nanos(40) },
                &mut out,
            ),
            "finish sym(1)",
        );
        assert!(out.contains(&JitEffect::DispatchCompile {
            worker: JitWorkerId(0),
            run,
            symbol: sym(2),
            class: JobClass::Demand,
        }));
        out.clear();

        // sym(2) started at t=40 so its execution deadline is 40+100=140 (<= hard cap 150).
        // sym(3) is still queued so its hard cap deadline is 0+150=150.
        assert_eq!(sched.next_deadline(), Some(Nanos(140)));

        // At t=100 (asked_at + demand_bound), NEITHER sym(2) nor queued sym(3) expires!
        must_ok(sched.feed(None, JitEvent::Tick { now: Nanos(100) }, &mut out), "tick 100");
        assert!(out.is_empty(), "queue time must not falsely trip demand_bound at t=100");

        // At t=139 still alive; at t=140 sym(2) expires with execution bound 100, while sym(3) stays queued.
        must_ok(sched.feed(None, JitEvent::Tick { now: Nanos(139) }, &mut out), "tick 139");
        assert!(out.is_empty());
        must_ok(sched.feed(None, JitEvent::Tick { now: Nanos(140) }, &mut out), "tick 140");
        assert_eq!(
            out.as_slice(),
            &[JitEffect::FailDemand {
                run,
                symbol: sym(2),
                waiter: w2,
                why: DemandFailWhy::Overran { bound: Nanos(100) },
            }]
        );
        out.clear();

        // 3. Queued sym(3) still obeys the hard total Rule-18 bound at t=150 (1.5 * demand_bound).
        assert_eq!(sched.next_deadline(), Some(Nanos(150)));
        must_ok(sched.feed(None, JitEvent::Tick { now: Nanos(149) }, &mut out), "tick 149");
        assert!(out.is_empty());
        must_ok(sched.feed(None, JitEvent::Tick { now: Nanos(150) }, &mut out), "tick 150");
        assert_eq!(
            out.as_slice(),
            &[
                JitEffect::FailDemand {
                    run,
                    symbol: sym(3),
                    waiter: w3,
                    why: DemandFailWhy::Overran { bound: Nanos(150) },
                },
                JitEffect::AbandonQueued { run, symbol: sym(3) },
            ]
        );
        out.clear();

        // 4. Late pickup: if a queued job starts at t=260 after asking at t=160 (100ns queued),
        //    its deadline is capped at asked_at + 150 = 310 (not 260 + 100 = 360).
        must_ok(
            sched.feed(
                None,
                JitEvent::CompileFinished { worker: JitWorkerId(0), run, symbol: sym(2), ok: false, now: Nanos(160) },
                &mut out,
            ),
            "finish sym(2)",
        );
        out.clear();
        let w4 = Waiter { run, thread: ThreadId(4), slot: Some(SlotId(4)), asked_at: Nanos(160) };
        let w5 = Waiter { run, thread: ThreadId(5), slot: Some(SlotId(5)), asked_at: Nanos(160) };
        must_ok(sched.feed(None, JitEvent::DemandTrap { run, symbol: sym(4), waiter: w4 }, &mut out), "w4");
        out.clear();
        must_ok(sched.feed(None, JitEvent::DemandTrap { run, symbol: sym(5), waiter: w5 }, &mut out), "w5");
        out.clear();
        must_ok(
            sched.feed(
                None,
                JitEvent::CompileFinished { worker: JitWorkerId(0), run, symbol: sym(4), ok: true, now: Nanos(250) },
                &mut out,
            ),
            "finish sym(4) at 250",
        );
        out.clear();
        // sym(5) started at 250; exec_dl = 350 > hard_dl = 160 + 150 = 310 -> capped at 310!
        assert_eq!(sched.next_deadline(), Some(Nanos(310)));
        must_ok(sched.feed(None, JitEvent::Tick { now: Nanos(309) }, &mut out), "tick 309");
        assert!(out.is_empty());
        must_ok(sched.feed(None, JitEvent::Tick { now: Nanos(310) }, &mut out), "tick 310");
        assert_eq!(
            out.as_slice(),
            &[JitEffect::FailDemand {
                run,
                symbol: sym(5),
                waiter: w5,
                why: DemandFailWhy::Overran { bound: Nanos(150) },
            }]
        );
    }

    fn sym_u16(id: u16) -> Symbol {
        let mut bytes = [0u8; 32];
        let le = id.to_le_bytes();
        bytes[0] = le[0];
        bytes[1] = le[1];
        Symbol(bytes)
    }

    #[test]
    fn jit_config_for_cores_18_core_and_bounds() {
        let bound = Nanos(180_000_000_000);
        let mac18 = JitConfig::for_cores(18, 256, bound);
        assert_eq!(mac18.compile_workers, 17);
        assert_eq!(mac18.tier_up_workers, 3);
        assert_eq!(mac18.reserve_demand_workers, 1);
        assert_eq!(mac18.max_speculative_queued, 136);
        assert_eq!(mac18.max_tier_up_inflight, 32);
        assert_eq!(mac18.demand_bound, bound);

        let tiny1 = JitConfig::for_cores(1, 256, bound);
        assert_eq!(tiny1.compile_workers, 1);
        assert_eq!(tiny1.tier_up_workers, 0);
        assert_eq!(tiny1.reserve_demand_workers, 0);
        assert_eq!(tiny1.max_speculative_queued, 64);

        let tiny2 = JitConfig::for_cores(2, 256, bound);
        assert_eq!(tiny2.compile_workers, 1);
        assert_eq!(tiny2.tier_up_workers, 0);
        assert_eq!(tiny2.reserve_demand_workers, 0);
        assert_eq!(tiny2.max_speculative_queued, 64);

        let small3 = JitConfig::for_cores(3, 256, bound);
        assert_eq!(small3.compile_workers, 2);
        assert_eq!(small3.tier_up_workers, 1);
        assert_eq!(small3.reserve_demand_workers, 1);
        assert_eq!(small3.max_speculative_queued, 64);

        let server128 = JitConfig::for_cores(128, 256, bound);
        assert_eq!(server128.compile_workers, 127);
        assert_eq!(server128.tier_up_workers, 3);
        assert_eq!(server128.reserve_demand_workers, 1);
        assert_eq!(server128.max_speculative_queued, 512);

        let capped = JitConfig::for_cores(18, 4, bound);
        assert_eq!(capped.compile_workers, 4);
        assert_eq!(capped.tier_up_workers, 3);
        assert_eq!(capped.reserve_demand_workers, 1);
        assert_eq!(capped.max_speculative_queued, 64);

        let zero_cap = JitConfig::for_cores(0, 0, bound);
        assert_eq!(zero_cap.compile_workers, 1);
        assert_eq!(zero_cap.tier_up_workers, 0);
        assert_eq!(zero_cap.reserve_demand_workers, 0);
        assert_eq!(zero_cap.max_speculative_queued, 64);
    }

    fn eighteen_core_saturation_case(tape: &Tape, plant: JitPlant) -> Result<(), Broken<JitBroken>> {
        let bound_ns = tape.range(100..400, "demand_bound") * 10;
        let cfg = JitConfig::for_cores(18, 256, Nanos(bound_ns));
        let cw = blaze_int::idx(cfg.compile_workers);
        let max_spec_workers = cw - cfg.effective_reserve();
        let alloc = blaze_own::testing::heap().alloc();
        let mut sched = JitScheduler::new_planted(cfg, plant, alloc).map_err(harness)?;
        let mut effects: GuardedVec<'_, JitEffect> = GuardedVec::new_in(alloc);

        let run = RunId(0);
        let mut compile_busy: GuardedVec<'_, Option<(Symbol, JobClass)>> = with alloc = alloc { GuardedVec::from_elem(None, cw) };
        let mut pending_waiters: BTreeMap<(u64, [u8; 32]), u64> = BTreeMap::new();
        let mut answered_waiters: BTreeSet<(u64, [u8; 32])> = BTreeSet::new();
        let mut spec_finished = 0usize;
        let mut spec_completed_ok = 0usize;
        let mut now = 0u64;
        let mut next_thread = 1u64;

        // 1. Saturate the 18-core pool with a PGO speculative burst (> 16 workers, up to > 136 queue).
        let burst = must_ok(u16::try_from(tape.range(24..170, "spec_burst")), "small");
        for i in 0..burst {
            now += tape.below(3, "dt_spec");
            let weight = tape.range(1..2000, "pgo_weight");
            effects.clear();
            sched
                .feed(
                    None,
                    JitEvent::EnqueueSpeculative {
                        run,
                        symbol: sym_u16(i + 1),
                        weight,
                        now: Nanos(now),
                    },
                    &mut effects,
                )
                .map_err(harness)?;
            for eff in effects.iter().copied() {
                if let JitEffect::DispatchCompile { worker, run: _, symbol, class } = eff {
                    let w_idx = blaze_int::idx(worker.0);
                    let slot = compile_busy
                        .get_mut(w_idx)
                        .ok_or_else(|| harness("invalid compile worker"))?;
                    if slot.is_some() {
                        return Err(broke(JitBroken::WorkerOverbooked { worker: worker.0 }));
                    }
                    *slot = Some((symbol, class));
                }
            }
            if sched.speculative_busy() > max_spec_workers {
                return Err(broke(JitBroken::DemandStarved {
                    compile_workers: cfg.compile_workers,
                    busy_spec: sched.speculative_busy(),
                    idle: sched.compile_idle_count(),
                }));
            }
        }

        if sched.speculative_busy() != max_spec_workers || sched.compile_idle_count() < 1 {
            return Err(broke(JitBroken::DemandStarved {
                compile_workers: cfg.compile_workers,
                busy_spec: sched.speculative_busy(),
                idle: sched.compile_idle_count(),
            }));
        }

        // 2. Interleave fresh DemandTraps with random worker completions while saturated.
        let mut next_demand_sym = 1000u16;
        let interleave_steps = must_ok(usize::try_from(tape.range(12..40, "interleave_steps")), "small");
        for step_idx in 0..interleave_steps {
            now += tape.below(5, "dt_step");
            effects.clear();
            let do_demand = step_idx == 0 || tape.one_in(4, "inject_demand");
            if do_demand {
                let d_sym = sym_u16(next_demand_sym);
                next_demand_sym += 1;
                let tid = next_thread;
                next_thread += 1;
                let waiter = Waiter {
                    run,
                    thread: ThreadId(tid),
                    slot: Some(SlotId(u32::from(next_demand_sym))),
                    asked_at: Nanos(now),
                };
                let demand_idle_before = sched.demand_busy() == 0;
                pending_waiters.insert((tid, d_sym.0), now);
                sched
                    .feed(None, JitEvent::DemandTrap { run, symbol: d_sym, waiter }, &mut effects)
                    .map_err(harness)?;
                let mut dispatched_demand = false;
                for eff in effects.iter().copied() {
                    if let JitEffect::DispatchCompile { worker, run: _, symbol, class } = eff {
                        let w_idx = blaze_int::idx(worker.0);
                        let slot = compile_busy
                            .get_mut(w_idx)
                            .ok_or_else(|| harness("invalid compile worker"))?;
                        if slot.is_some() {
                            return Err(broke(JitBroken::WorkerOverbooked { worker: worker.0 }));
                        }
                        *slot = Some((symbol, class));
                        if symbol == d_sym && class == JobClass::Demand {
                            dispatched_demand = true;
                        }
                    }
                }
                if demand_idle_before && !dispatched_demand {
                    return Err(broke(JitBroken::DemandStarved {
                        compile_workers: cfg.compile_workers,
                        busy_spec: sched.speculative_busy(),
                        idle: sched.compile_idle_count(),
                    }));
                }
            } else {
                let busy_workers: GuardedVec<'static, usize> = compile_busy
                    .iter()
                    .enumerate()
                    .filter_map(|(i, slot)| slot.map(|_| i))
                    .collect();
                if let Some(&w) = tape.pick(&busy_workers, "finish_worker") {
                    let (s, class) = must_some(compile_busy[w].take(), "busy");
                    if class == JobClass::Speculative {
                        spec_completed_ok += 1;
                    }
                    sched
                        .feed(
                            None,
                            JitEvent::CompileFinished {
                                worker: JitWorkerId(must_ok(u32::try_from(w), "small")),
                                run,
                                symbol: s,
                                ok: true,
                                now: Nanos(now),
                            },
                            &mut effects,
                        )
                        .map_err(harness)?;
                    for eff in effects.iter().copied() {
                        match eff {
                            JitEffect::DispatchCompile { worker, run: _, symbol, class } => {
                                let w_idx = blaze_int::idx(worker.0);
                                let slot = compile_busy
                                    .get_mut(w_idx)
                                    .ok_or_else(|| harness("invalid compile worker"))?;
                                if slot.is_some() {
                                    return Err(broke(JitBroken::WorkerOverbooked { worker: worker.0 }));
                                }
                                *slot = Some((symbol, class));
                            }
                            JitEffect::FinishSpeculative { .. } => {
                                spec_finished += 1;
                            }
                            JitEffect::WakeWaiter { run: _, symbol, waiter } => {
                                let wk = (waiter.thread.0, symbol.0);
                                if !answered_waiters.insert(wk) {
                                    return Err(broke(JitBroken::DoubleAnswer {
                                        run: run.0,
                                        thread: waiter.thread.0,
                                        sym: symbol.0[0],
                                    }));
                                }
                                pending_waiters.remove(&wk);
                            }
                            JitEffect::SettleDemand { .. }
                            | JitEffect::FailDemand { .. }
                            | JitEffect::AbandonSpeculative { .. }
                            | JitEffect::EvictSpeculative { .. }
                            | JitEffect::AbandonQueued { .. }
                            | JitEffect::ResumeBlockedDemand { .. }
                            | JitEffect::DispatchTierUp { .. }
                            | JitEffect::EmitTierUpReady { .. }
                            | JitEffect::EmitTierUpSkip { .. }
                            | JitEffect::DispatchOsr { .. }
                            | JitEffect::EmitOsrReady { .. } => {}
                        }
                    }
                }
            }

            if sched.speculative_busy() > max_spec_workers {
                return Err(broke(JitBroken::DemandStarved {
                    compile_workers: cfg.compile_workers,
                    busy_spec: sched.speculative_busy(),
                    idle: sched.compile_idle_count(),
                }));
            }
        }

        // 3. Drain all remaining busy/queued workers to completion.
        let mut drain_guard = 0usize;
        while compile_busy.iter().any(Option::is_some) {
            drain_guard += 1;
            if drain_guard > 1_000 {
                return Err(harness("18-core saturation drain exceeded 1000 iterations"));
            }
            now += 1;
            effects.clear();
            let w = must_some(compile_busy.iter().position(Option::is_some), "busy");
            let (s, class) = must_some(compile_busy[w].take(), "busy");
            if class == JobClass::Speculative {
                spec_completed_ok += 1;
            }
            sched
                .feed(
                    None,
                    JitEvent::CompileFinished {
                        worker: JitWorkerId(must_ok(u32::try_from(w), "small")),
                        run,
                        symbol: s,
                        ok: true,
                        now: Nanos(now),
                    },
                    &mut effects,
                )
                .map_err(harness)?;
            for eff in effects.iter().copied() {
                match eff {
                    JitEffect::DispatchCompile { worker, run: _, symbol, class } => {
                        let w_idx = blaze_int::idx(worker.0);
                        let slot = compile_busy
                            .get_mut(w_idx)
                            .ok_or_else(|| harness("invalid compile worker"))?;
                        if slot.is_some() {
                            return Err(broke(JitBroken::WorkerOverbooked { worker: worker.0 }));
                        }
                        *slot = Some((symbol, class));
                    }
                    JitEffect::FinishSpeculative { .. } => {
                        spec_finished += 1;
                    }
                    JitEffect::WakeWaiter { run: _, symbol, waiter } => {
                        let wk = (waiter.thread.0, symbol.0);
                        if !answered_waiters.insert(wk) {
                            return Err(broke(JitBroken::DoubleAnswer {
                                run: run.0,
                                thread: waiter.thread.0,
                                sym: symbol.0[0],
                            }));
                        }
                        pending_waiters.remove(&wk);
                    }
                    JitEffect::SettleDemand { .. }
                    | JitEffect::FailDemand { .. }
                    | JitEffect::AbandonSpeculative { .. }
                    | JitEffect::EvictSpeculative { .. }
                    | JitEffect::AbandonQueued { .. }
                    | JitEffect::ResumeBlockedDemand { .. }
                    | JitEffect::DispatchTierUp { .. }
                    | JitEffect::EmitTierUpReady { .. }
                    | JitEffect::EmitTierUpSkip { .. }
                    | JitEffect::DispatchOsr { .. }
                    | JitEffect::EmitOsrReady { .. } => {}
                }
            }
            if sched.speculative_busy() > max_spec_workers {
                return Err(broke(JitBroken::DemandStarved {
                    compile_workers: cfg.compile_workers,
                    busy_spec: sched.speculative_busy(),
                    idle: sched.compile_idle_count(),
                }));
            }
        }

        if let Some((&(tid, s), _)) = pending_waiters.iter().next() {
            return Err(broke(JitBroken::LostWaiter { run: run.0, thread: tid, sym: s[0] }));
        }
        if spec_finished == 0 || spec_finished != spec_completed_ok {
            return Err(broke(JitBroken::MissingFinishSpeculative {
                expected: spec_completed_ok,
                got: spec_finished,
            }));
        }
        Ok(())
    }

    #[test]
    fn jit_scheduler_18_core_speculative_saturation_dst() {
        check(Config::cases(64), |tape| eighteen_core_saturation_case(tape, JitPlant::None));
    }

    #[test]
    fn jit_scheduler_affinity_prefers_home_worker_without_starvation() {
        let alloc = blaze_own::testing::heap().alloc();
        let cfg = JitConfig {
            compile_workers: 4,
            tier_up_workers: 0,
            reserve_demand_workers: 1,
            max_speculative_queued: 8,
            max_tier_up_inflight: 0,
            demand_bound: Nanos(1000),
        };
        let mut sched = must_ok(JitScheduler::new(cfg, alloc), "scheduler");
        let mut out: GuardedVec<'_, JitEffect> = GuardedVec::new_in(alloc);
        let run = RunId(0);

        assert_eq!(sched.home_worker(6), JitWorkerId(2));
        assert_eq!(sched.home_worker(10), JitWorkerId(2));

        // 1. Demand with affinity 6 -> home worker 2 (idle) must be selected.
        let w1 = Waiter { run, thread: ThreadId(1), slot: Some(SlotId(1)), asked_at: Nanos(0) };
        must_ok(
            sched.feed(Some(6), JitEvent::DemandTrap { run, symbol: sym(1), waiter: w1 }, &mut out),
            "demand 1",
        );
        assert_eq!(
            out.as_slice(),
            &[JitEffect::DispatchCompile {
                worker: JitWorkerId(2),
                run,
                symbol: sym(1),
                class: JobClass::Demand,
            }],
            "idle home worker 2 must be picked for affinity 6"
        );
        out.clear();

        // 2. While home worker 2 is busy, second Demand with affinity 10 (home 2) must NOT starve;
        //    it deterministically falls back to nearest clockwise idle worker 3.
        let w2 = Waiter { run, thread: ThreadId(2), slot: Some(SlotId(2)), asked_at: Nanos(1) };
        must_ok(
            sched.feed(Some(10), JitEvent::DemandTrap { run, symbol: sym(2), waiter: w2 }, &mut out),
            "demand 2",
        );
        assert_eq!(
            out.as_slice(),
            &[JitEffect::DispatchCompile {
                worker: JitWorkerId(3),
                run,
                symbol: sym(2),
                class: JobClass::Demand,
            }],
            "busy home worker 2 must fall back clockwise to idle worker 3 with zero starvation"
        );
        out.clear();

        // 3. While workers 2 and 3 are busy, Speculative with affinity 2 (home 2) wraps clockwise
        //    to idle worker 0 (leaving worker 1 idle for Demand reserve).
        must_ok(
            sched.feed(
                Some(2),
                JitEvent::EnqueueSpeculative { run, symbol: sym(3), weight: 500, now: Nanos(2) },
                &mut out,
            ),
            "spec 3",
        );
        assert_eq!(
            out.as_slice(),
            &[JitEffect::DispatchCompile {
                worker: JitWorkerId(0),
                run,
                symbol: sym(3),
                class: JobClass::Speculative,
            }],
            "speculative job must wrap clockwise to idle worker 0 without starving"
        );
        assert_eq!(sched.compile_idle_count(), 1, "worker 1 remains reserved for Demand");
        out.clear();

        // 4. Once worker 2 finishes, a new job with affinity 14 (home 2) re-acquires home worker 2.
        must_ok(
            sched.feed(
                None,
                JitEvent::CompileFinished { worker: JitWorkerId(2), run, symbol: sym(1), ok: true, now: Nanos(10) },
                &mut out,
            ),
            "finish 1",
        );
        out.clear();

        let w4 = Waiter { run, thread: ThreadId(4), slot: Some(SlotId(4)), asked_at: Nanos(11) };
        must_ok(
            sched.feed(Some(14), JitEvent::DemandTrap { run, symbol: sym(4), waiter: w4 }, &mut out),
            "demand 4",
        );
        assert_eq!(
            out.as_slice(),
            &[JitEffect::DispatchCompile {
                worker: JitWorkerId(2),
                run,
                symbol: sym(4),
                class: JobClass::Demand,
            }],
            "newly freed home worker 2 must be re-acquired by affinity 14"
        );
    }

    #[test]
    fn jit_scheduler_affinity_64_seed_dst() {
        check(Config::cases(64), |tape| -> Result<(), Broken<JitBroken>> {
            let cw = must_ok(u32::try_from(tape.range(2..8, "compile_workers")), "small");
            let cfg = JitConfig {
                compile_workers: cw,
                tier_up_workers: 0,
                reserve_demand_workers: 1,
                max_speculative_queued: 16,
                max_tier_up_inflight: 0,
                demand_bound: Nanos(10_000),
            };
            let alloc = blaze_own::testing::heap().alloc();
            let mut sched = JitScheduler::new(cfg, alloc).map_err(harness)?;
            let mut effects: GuardedVec<'_, JitEffect> = GuardedVec::new_in(alloc);
            let mut busy: GuardedVec<'_, Option<Symbol>> = with alloc = alloc { GuardedVec::from_elem(None, blaze_int::idx(cw)) };
            let mut pending_waiters: BTreeMap<(u64, [u8; 32]), ()> = BTreeMap::new();
            let run = RunId(0);
            let mut now = 0u64;
            let mut next_sym = 1u16;
            let mut next_thread = 1u64;

            let nearest_clockwise_idle = |busy: &[Option<Symbol>], home: usize| -> Option<usize> {
                let n = busy.len();
                (0..n).map(|d| (home + d) % n).find(|&w| busy[w].is_none())
            };

            let steps = must_ok(usize::try_from(tape.range(25..70, "steps")), "small");
            for _ in 0..steps {
                now += 1;
                effects.clear();
                let action = tape.below(3, "action");
                match action {
                    0 => {
                        let s = sym_u16(next_sym);
                        next_sym += 1;
                        let aff = tape.range(0..64, "affinity");
                        let tid = next_thread;
                        next_thread += 1;
                        let waiter = Waiter { run, thread: ThreadId(tid), slot: None, asked_at: Nanos(now) };
                        pending_waiters.insert((tid, s.0), ());
                        let home = blaze_int::idx(sched.home_worker(aff).0);
                        let expected_worker = nearest_clockwise_idle(&busy, home);
                        sched
                            .feed(Some(aff), JitEvent::DemandTrap { run, symbol: s, waiter }, &mut effects)
                            .map_err(harness)?;
                        let mut dispatched_worker = None;
                        for eff in effects.iter().copied() {
                            if let JitEffect::DispatchCompile { worker, symbol, .. } = eff {
                                let w = blaze_int::idx(worker.0);
                                if busy[w].is_some() {
                                    return Err(broke(JitBroken::WorkerOverbooked { worker: worker.0 }));
                                }
                                busy[w] = Some(symbol);
                                if symbol == s {
                                    dispatched_worker = Some(w);
                                }
                            }
                        }
                        if let Some(expected) = expected_worker.filter(|&worker| dispatched_worker != Some(worker)) {
                            return Err(harness(format!(
                                "demand affinity {aff} (home {home}): expected worker {expected}, got {dispatched_worker:?}"
                            )));
                        }
                    }
                    1 => {
                        let s = sym_u16(next_sym);
                        next_sym += 1;
                        let aff = tape.range(0..64, "spec_affinity");
                        let weight = tape.range(1..1000, "weight");
                        let home = blaze_int::idx(sched.home_worker(aff).0);
                        let idle_before = busy.iter().filter(|x| x.is_none()).count();
                        let expected_worker = (idle_before > cfg.effective_reserve())
                            .then(|| nearest_clockwise_idle(&busy, home))
                            .flatten();
                        sched
                            .feed(
                                Some(aff),
                                JitEvent::EnqueueSpeculative { run, symbol: s, weight, now: Nanos(now) },
                                &mut effects,
                            )
                            .map_err(harness)?;
                        let mut dispatched_worker = None;
                        for eff in effects.iter().copied() {
                            if let JitEffect::DispatchCompile { worker, symbol, .. } = eff {
                                let w = blaze_int::idx(worker.0);
                                if busy[w].is_some() {
                                    return Err(broke(JitBroken::WorkerOverbooked { worker: worker.0 }));
                                }
                                busy[w] = Some(symbol);
                                if symbol == s {
                                    dispatched_worker = Some(w);
                                }
                            }
                        }
                        if let Some(expected) = expected_worker.filter(|&worker| dispatched_worker != Some(worker)) {
                            return Err(harness(format!(
                                "spec affinity {aff} (home {home}): expected worker {expected}, got {dispatched_worker:?}"
                            )));
                        }
                    }
                    _ => {
                        let busy_workers: GuardedVec<'static, usize> = busy
                            .iter()
                            .enumerate()
                            .filter_map(|(i, s)| s.map(|_| i))
                            .collect();
                        if let Some(&w) = tape.pick(&busy_workers, "finish_w") {
                            let s = must_some(busy[w].take(), "busy");
                            sched
                                .feed(
                                    None,
                                    JitEvent::CompileFinished {
                                        worker: JitWorkerId(must_ok(u32::try_from(w), "small")),
                                        run,
                                        symbol: s,
                                        ok: true,
                                        now: Nanos(now),
                                    },
                                    &mut effects,
                                )
                                .map_err(harness)?;
                            for eff in effects.iter().copied() {
                                match eff {
                                    JitEffect::DispatchCompile { worker, symbol, .. } => {
                                        let wi = blaze_int::idx(worker.0);
                                        if busy[wi].is_some() {
                                            return Err(broke(JitBroken::WorkerOverbooked { worker: worker.0 }));
                                        }
                                        busy[wi] = Some(symbol);
                                    }
                                    JitEffect::WakeWaiter { symbol, waiter, .. } => {
                                        pending_waiters.remove(&(waiter.thread.0, symbol.0));
                                    }
                                    JitEffect::SettleDemand { .. }
                                    | JitEffect::FailDemand { .. }
                                    | JitEffect::FinishSpeculative { .. }
                                    | JitEffect::AbandonSpeculative { .. }
                                    | JitEffect::EvictSpeculative { .. }
                                    | JitEffect::AbandonQueued { .. }
                                    | JitEffect::ResumeBlockedDemand { .. }
                                    | JitEffect::DispatchTierUp { .. }
                                    | JitEffect::EmitTierUpReady { .. }
                                    | JitEffect::EmitTierUpSkip { .. }
                                    | JitEffect::DispatchOsr { .. }
                                    | JitEffect::EmitOsrReady { .. } => {}
                                }
                            }
                        }
                    }
                }
            }

            // Drain all remaining busy workers.
            let mut guard = 0usize;
            while let Some(w) = busy.iter().position(Option::is_some) {
                guard += 1;
                if guard > 1_000 {
                    return Err(harness("affinity DST drain exceeded 1000 steps"));
                }
                now += 1;
                effects.clear();
                let s = must_some(busy[w].take(), "busy");
                sched
                    .feed(
                        None,
                        JitEvent::CompileFinished {
                            worker: JitWorkerId(must_ok(u32::try_from(w), "small")),
                            run,
                            symbol: s,
                            ok: true,
                            now: Nanos(now),
                        },
                        &mut effects,
                    )
                    .map_err(harness)?;
                for eff in effects.iter().copied() {
                    match eff {
                        JitEffect::DispatchCompile { worker, symbol, .. } => {
                            let wi = blaze_int::idx(worker.0);
                            if busy[wi].is_some() {
                                return Err(broke(JitBroken::WorkerOverbooked { worker: worker.0 }));
                            }
                            busy[wi] = Some(symbol);
                        }
                        JitEffect::WakeWaiter { symbol, waiter, .. } => {
                            pending_waiters.remove(&(waiter.thread.0, symbol.0));
                        }
                        JitEffect::SettleDemand { .. }
                        | JitEffect::FailDemand { .. }
                        | JitEffect::FinishSpeculative { .. }
                        | JitEffect::AbandonSpeculative { .. }
                        | JitEffect::EvictSpeculative { .. }
                        | JitEffect::AbandonQueued { .. }
                        | JitEffect::ResumeBlockedDemand { .. }
                        | JitEffect::DispatchTierUp { .. }
                        | JitEffect::EmitTierUpReady { .. }
                        | JitEffect::EmitTierUpSkip { .. }
                        | JitEffect::DispatchOsr { .. }
                        | JitEffect::EmitOsrReady { .. } => {}
                    }
                }
            }
            if let Some((&(tid, s), _)) = pending_waiters.iter().next() {
                return Err(broke(JitBroken::LostWaiter { run: run.0, thread: tid, sym: s[0] }));
            }
            Ok(())
        });
    }

    #[test]
    fn shared_static_resumes_each_symbol_once_in_attachment_order() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut sched = must_ok(JitScheduler::new(JitConfig::new(1, 0, Nanos(10)), alloc), "scheduler");
        let mut out = GuardedVec::new_in(alloc);
        let run = RunId(1);
        let dep = sym(255);
        for i in (0..256u16).rev() {
            let symbol = sym_u16(i);
            for thread in [2 * u64::from(i), 2 * u64::from(i) + 1] {
                let waiter = Waiter { run, thread: ThreadId(thread), slot: None, asked_at: Nanos(0) };
                must_ok(
                    sched.step(JitEvent::BlockDemandOn {
                        run, symbol, dep, waiter: Some(waiter), now: Nanos(0),
                    }, &mut out),
                    "attach waiter",
                );
            }
        }
        assert_eq!(out.len(), 1);
        let job = must_some(sched.jobs.get(&JobKey { run, symbol: dep }), "shared job");
        assert_eq!(job.dependents.len(), 256);
        out.clear();
        must_ok(
            sched.step(JitEvent::CompileFinished {
                worker: JitWorkerId(0), run, symbol: dep, ok: true, now: Nanos(1),
            }, &mut out),
            "finish dependency",
        );
        assert_eq!(out.len(), 256);
        for (i, &effect) in (0..256u16).rev().zip(out.iter()) {
            assert_eq!(effect, JitEffect::ResumeBlockedDemand { run, symbol: sym_u16(i) });
        }
    }

    #[test]
    fn queued_static_is_abandoned_only_after_its_last_dependent_expires() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut sched = must_ok(JitScheduler::new(JitConfig::new(1, 0, Nanos(10)), alloc), "scheduler");
        let mut out = GuardedVec::new_in(alloc);
        let run = RunId(1);
        let dep = sym(3);
        must_ok(
            sched.step(JitEvent::EnqueueSpeculative {
                run, symbol: sym(4), weight: 1, now: Nanos(0),
            }, &mut out),
            "occupy worker",
        );
        out.clear();
        for id in [1u8, 2] {
            let now = Nanos(u64::from(id));
            let waiter = Waiter { run, thread: ThreadId(now.0), slot: None, asked_at: now };
            must_ok(
                sched.step(JitEvent::BlockDemandOn {
                    run, symbol: sym(id), dep, waiter: Some(waiter), now,
                }, &mut out),
                "queue dependency",
            );
        }
        let redirected = sym(5);
        must_ok(
            sched.step(JitEvent::BlockDemandOn {
                run, symbol: sym(1), dep: redirected, waiter: None, now: Nanos(3),
            }, &mut out),
            "leave second caller on original dependency",
        );
        assert!(out.is_empty());
        must_ok(
            sched.step(JitEvent::BlockDemandOn {
                run, symbol: sym(1), dep, waiter: None, now: Nanos(4),
            }, &mut out),
            "return to original dependency",
        );
        assert_eq!(out.as_slice(), &[JitEffect::AbandonQueued { run, symbol: redirected }]);
        assert!(!sched.is_compile_active(run, redirected));
        out.clear();
        must_ok(sched.step(JitEvent::Tick { now: Nanos(16) }, &mut out), "expire first");
        assert_eq!(out.len(), 1);
        assert!(sched.is_compile_active(run, dep));
        out.clear();
        must_ok(sched.step(JitEvent::Tick { now: Nanos(17) }, &mut out), "expire last");
        assert_eq!(out.len(), 2);
        assert_eq!(out[1], JitEffect::AbandonQueued { run, symbol: dep });
        assert!(!sched.is_compile_active(run, dep));
        assert!(sched.demand_queue.0.is_empty());
    }

    #[test]
    fn stale_dependency_failure_preserves_reblocked_demand() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut sched = must_ok(JitScheduler::new(JitConfig::new(1, 0, Nanos(10)), alloc), "scheduler");
        let mut out = GuardedVec::new_in(alloc);
        let run = RunId(1);
        let symbol = sym(1);
        let old = Waiter { run, thread: ThreadId(1), slot: Some(SlotId(1)), asked_at: Nanos(1) };
        let waiter = Waiter { thread: ThreadId(2), asked_at: Nanos(12), ..old };
        let block = |dep, w: Waiter| JitEvent::BlockDemandOn {
            run,
            symbol,
            dep,
            waiter: Some(w),
            now: w.asked_at,
        };
        must_ok(sched.step(block(sym(2), old), &mut out), "block first waiter");
        out.clear();
        must_ok(sched.step(JitEvent::Tick { now: Nanos(11) }, &mut out), "expire first waiter");
        assert_eq!(
            out.as_slice(),
            &[JitEffect::FailDemand { run, symbol, waiter: old, why: DemandFailWhy::Overran { bound: Nanos(10) } }]
        );
        out.clear();
        must_ok(sched.step(block(sym(3), waiter), &mut out), "block new waiter");
        let worker = JitWorkerId(0);
        let finish = |symbol, ok, now| JitEvent::CompileFinished { worker, run, symbol, ok, now };
        must_ok(sched.step(finish(sym(2), false, Nanos(13)), &mut out), "stale failure");
        assert_eq!(
            out.as_slice(),
            &[JitEffect::DispatchCompile { worker, run, symbol: sym(3), class: JobClass::Demand }]
        );
        out.clear();
        must_ok(sched.step(finish(sym(3), true, Nanos(14)), &mut out), "current dependency ready");
        assert_eq!(out.as_slice(), &[JitEffect::ResumeBlockedDemand { run, symbol }]);
        out.clear();
        sched.settle_resumed_demand(run, symbol, &mut out);
        assert_eq!(out.as_slice(), &[JitEffect::WakeWaiter { run, symbol, waiter }]);
    }

    #[test]
    fn run_ended_retires_all_tier_up_states_before_late_completion() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut sched = must_ok(JitScheduler::new(JitConfig::new(1, 1, Nanos(100)), alloc), "scheduler");
        let mut out = GuardedVec::new_in(alloc);
        let run = RunId(1);
        let other = RunId(2);
        let worker = TierUpWorkerId(0);
        let request = |run, id: u8, proactive| JitEvent::RequestTierUp {
            run,
            slot: SlotId(u32::from(id)),
            symbol: sym(id),
            priority: 1,
            proactive,
            now: Nanos(1),
        };
        let finish = |run, id, ok| JitEvent::TierUpFinished { worker, run, symbol: sym(id), ok, now: Nanos(1) };
        for (id, ok) in [(1, true), (2, false)] {
            must_ok(sched.step(request(run, id, false), &mut out), "dispatch");
            must_ok(sched.step(finish(run, id, ok), &mut out), "terminal job");
        }
        must_ok(sched.step(request(run, 3, false), &mut out), "running");
        must_ok(sched.step(request(run, 4, false), &mut out), "queued");
        must_ok(sched.step(request(run, 5, true), &mut out), "queued proactive");
        must_ok(sched.step(request(other, 3, false), &mut out), "other run queued");
        assert_eq!(sched.tier_up_inflight(), 4);
        for id in 1..=5 {
            assert!(sched.is_tier_up_known(run, sym(id)));
        }
        out.clear();
        must_ok(sched.step(JitEvent::RunEnded { run }, &mut out), "close run");
        assert_eq!(out.len(), 2);
        for id in [3, 4] {
            assert!(out.contains(&JitEffect::EmitTierUpSkip {
                run,
                slot: SlotId(u32::from(id)),
                symbol: sym(id),
                why: TierUpSkipWhy::RunClosed,
            }));
        }
        for id in 1..=5 {
            assert!(!sched.is_tier_up_known(run, sym(id)));
        }
        assert!(sched.is_tier_up_known(other, sym(3)));
        // The still-running worker retains its inflight slot until `TierUpFinished`, while
        // `Queued`, `Done`, and `Skipped` entries for `run` are removed immediately.
        assert_eq!(sched.tier_up_inflight(), 2);
        assert_eq!(sched.tier_up_jobs.len(), 2);
        assert_eq!(sched.tier_up_queue.as_slice(), &[JobKey { run: other, symbol: sym(3) }]);
        out.clear();
        must_ok(sched.step(finish(run, 3, true), &mut out), "late worker");
        assert_eq!(
            out.as_slice(),
            &[JitEffect::DispatchTierUp { worker, run: other, slot: SlotId(3), symbol: sym(3) }]
        );
        assert!(!sched.is_tier_up_known(run, sym(3)));
        assert_eq!(sched.tier_up_jobs.len(), 1);
        assert_eq!(sched.tier_up_inflight(), 1);
        must_ok(sched.step(finish(other, 3, true), &mut out), "finish surviving run");
        assert_eq!(sched.tier_up_inflight(), 0);
    }

    #[test]
    fn compile_and_tier_up_finished_reject_mismatched_job_key_without_corrupting_worker_slot() {
        let alloc = blaze_own::testing::heap().alloc();
        let cfg = JitConfig::new(14, 3, Nanos(180_000_000_000));
        let mut sched = must_ok(JitScheduler::new(cfg, alloc), "scheduler");
        // Exercise the driver's public effect-buffer boundary, including both error paths.
        let mut out = GuardedVec::new_in(alloc);
        let run = RunId(0);
        let w = Waiter { run, thread: ThreadId(1), slot: Some(SlotId(7)), asked_at: Nanos(1) };

        // Dispatch a Demand job with affinity landing on the highest worker id (13).
        must_ok(
            sched.step_with_affinity(
                JitEvent::DemandTrap { run, symbol: sym(10), waiter: w },
                Some(13),
                &mut out,
            ),
            "demand trap",
        );
        assert_eq!(
            out.as_slice(),
            &[JitEffect::DispatchCompile {
                worker: JitWorkerId(13),
                run,
                symbol: sym(10),
                class: JobClass::Demand,
            }]
        );
        out.clear();

        // Regression for wrapped worker IDs (13 % 11 == 2): completing on idle worker 2 MUST fail
        // with `CompileWorkerIdle` and leave worker 13 intact.
        let idle_err = sched.step(
            JitEvent::CompileFinished {
                worker: JitWorkerId(2),
                run,
                symbol: sym(10),
                ok: true,
                now: Nanos(5),
            },
            &mut out,
        );
        assert_eq!(idle_err, Err(JitSchedError::CompileWorkerIdle { worker: JitWorkerId(2) }));
        assert!(out.is_empty());

        // Completing worker 13 with a DIFFERENT symbol MUST fail with `CompileWorkerMismatch`
        // without releasing worker 13 or dropping sym(10)'s waiter.
        let mismatch_err = sched.step(
            JitEvent::CompileFinished {
                worker: JitWorkerId(13),
                run,
                symbol: sym(99),
                ok: true,
                now: Nanos(6),
            },
            &mut out,
        );
        assert_eq!(
            mismatch_err,
            Err(JitSchedError::CompileWorkerMismatch {
                worker: JitWorkerId(13),
                assigned: JobKey { run, symbol: sym(10) },
                reported: JobKey { run, symbol: sym(99) },
            })
        );
        assert!(out.is_empty());
        assert_eq!(sched.demand_busy(), 1);
        assert_eq!(sched.compile_idle_count(), 13);

        // Now completing worker 13 with the exact assigned key settles and wakes cleanly.
        must_ok(
            sched.step(
                JitEvent::CompileFinished {
                    worker: JitWorkerId(13),
                    run,
                    symbol: sym(10),
                    ok: true,
                    now: Nanos(7),
                },
                &mut out,
            ),
            "exact compile finish",
        );
        assert_eq!(
            out.as_slice(),
            &[
                JitEffect::SettleDemand { run, symbol: sym(10) },
                JitEffect::WakeWaiter { run, symbol: sym(10), waiter: w },
            ]
        );
        assert_eq!(sched.demand_busy(), 0);
        assert_eq!(sched.compile_idle_count(), 14);
        out.clear();

        // Same invariant for Tier-1 opt workers: mismatched key returns `TierUpWorkerMismatch`
        // without freeing the worker slot; exact key succeeds.
        must_ok(
            sched.step(
                JitEvent::RequestTierUp {
                    run,
                    slot: SlotId(7),
                    symbol: sym(10),
                    priority: 500,
                    proactive: false,
                    now: Nanos(8),
                },
                &mut out,
            ),
            "request tier-up",
        );
        let tier_worker = match out.as_slice() {
            [JitEffect::DispatchTierUp { worker, .. }] => *worker,
            other => panic!("expected DispatchTierUp, got {other:?}"),
        };
        out.clear();

        let tier_mismatch = sched.step(
            JitEvent::TierUpFinished {
                worker: tier_worker,
                run,
                symbol: sym(88),
                ok: true,
                now: Nanos(9),
            },
            &mut out,
        );
        assert_eq!(
            tier_mismatch,
            Err(JitSchedError::TierUpWorkerMismatch {
                worker: tier_worker,
                assigned: JobKey { run, symbol: sym(10) },
                reported: JobKey { run, symbol: sym(88) },
            })
        );
        assert!(out.is_empty());
        assert_eq!(sched.tier_up_inflight(), 1);

        must_ok(
            sched.step(
                JitEvent::TierUpFinished {
                    worker: tier_worker,
                    run,
                    symbol: sym(10),
                    ok: true,
                    now: Nanos(10),
                },
                &mut out,
            ),
            "exact tier-up finish",
        );
        assert_eq!(
            out.as_slice(),
            &[JitEffect::EmitTierUpReady { run, slot: SlotId(7), symbol: sym(10) }]
        );
        assert_eq!(sched.tier_up_inflight(), 0);
    }

    #[test]
    fn osr_urgency_prefers_outermost_loop_and_escalates_inner_on_tick() {
        let alloc = blaze_own::testing::heap().alloc();
        let cfg = JitConfig::new(2, 1, Nanos(10_000));
        let mut sched = must_ok(JitScheduler::new(cfg, alloc), "scheduler");
        let mut out: GuardedVec<'_, JitEffect> = GuardedVec::new_in(alloc);
        let run = RunId(1);
        let s = sym(42);
        let slot = SlotId(9);

        assert_eq!(sched.osr_urgency(run, s), 0);

        // 1. Inner loop (`loop_depth = 1`, header 2) arrives first: urgency arms at `1`.
        //    Because `1 > 1` is false, inner loop MUST defer rather than OSR immediately.
        must_ok(
            sched.feed(
                None,
                JitEvent::RequestOsr {
                    run,
                    slot,
                    symbol: s,
                    header: 2,
                    loop_depth: 1,
                    now: Nanos(10),
                },
                &mut out,
            ),
            "inner request",
        );
        assert!(out.is_empty(), "inner loop (depth 1) must defer at urgency=1, got {out:?}");
        assert_eq!(sched.osr_urgency(run, s), 1);
        assert_eq!(sched.osr_inflight(), 0);
        assert!(sched.has_inflight(), "deferred OSR keeps scheduler active for tick escalation");

        // 2. Outer loop (`loop_depth = 0`, header 0) arrives: `urgency (1) > 0` dispatches outer FIRST!
        must_ok(
            sched.feed(
                None,
                JitEvent::RequestOsr {
                    run,
                    slot,
                    symbol: s,
                    header: 0,
                    loop_depth: 0,
                    now: Nanos(20),
                },
                &mut out,
            ),
            "outer request",
        );
        assert_eq!(
            out.as_slice(),
            &[JitEffect::DispatchOsr { run, slot, symbol: s, header: 0 }]
        );
        assert_eq!(sched.osr_inflight(), 1);
        out.clear();

        // 3. Duplicate request for outer loop (header 0) is singleflight-deduplicated.
        must_ok(
            sched.feed(
                None,
                JitEvent::RequestOsr {
                    run,
                    slot,
                    symbol: s,
                    header: 0,
                    loop_depth: 0,
                    now: Nanos(25),
                },
                &mut out,
            ),
            "dup outer request",
        );
        assert!(out.is_empty());

        // 4. Deepest loop (`loop_depth = 2`, header 3) also defers at urgency=1.
        must_ok(
            sched.feed(
                None,
                JitEvent::RequestOsr {
                    run,
                    slot,
                    symbol: s,
                    header: 3,
                    loop_depth: 2,
                    now: Nanos(30),
                },
                &mut out,
            ),
            "deep request",
        );
        assert!(out.is_empty());

        // 5. Outer loop finishes -> `EmitOsrReady`.
        must_ok(
            sched.feed(
                None,
                JitEvent::OsrFinished { run, symbol: s, header: 0, ok: true, now: Nanos(35) },
                &mut out,
            ),
            "outer finish",
        );
        assert_eq!(
            out.as_slice(),
            &[JitEffect::EmitOsrReady { run, slot, symbol: s, header: 0 }]
        );
        assert_eq!(sched.osr_inflight(), 0);
        out.clear();

        // 6. First heat tick escalates urgency `1 -> 2`: depth 1 (`2 > 1`) dispatches while depth 2 (`2 > 2` false) stays deferred!
        must_ok(sched.feed(None, JitEvent::Tick { now: Nanos(40) }, &mut out), "tick 1");
        assert_eq!(sched.osr_urgency(run, s), 2);
        assert_eq!(
            out.as_slice(),
            &[JitEffect::DispatchOsr { run, slot, symbol: s, header: 2 }]
        );
        assert_eq!(sched.osr_inflight(), 1);
        out.clear();

        // 7. Second heat tick escalates urgency `2 -> 3`: depth 2 (`3 > 2`) now dispatches!
        must_ok(sched.feed(None, JitEvent::Tick { now: Nanos(50) }, &mut out), "tick 2");
        assert_eq!(sched.osr_urgency(run, s), 3);
        assert_eq!(
            out.as_slice(),
            &[JitEffect::DispatchOsr { run, slot, symbol: s, header: 3 }]
        );
        assert_eq!(sched.osr_inflight(), 2);
        out.clear();

        // 8. Inner loop succeeds, deepest loop fails (no `EmitOsrReady` on failure).
        must_ok(
            sched.feed(
                None,
                JitEvent::OsrFinished { run, symbol: s, header: 2, ok: true, now: Nanos(60) },
                &mut out,
            ),
            "inner finish",
        );
        assert_eq!(
            out.as_slice(),
            &[JitEffect::EmitOsrReady { run, slot, symbol: s, header: 2 }]
        );
        out.clear();

        must_ok(
            sched.feed(
                None,
                JitEvent::OsrFinished { run, symbol: s, header: 3, ok: false, now: Nanos(65) },
                &mut out,
            ),
            "deep fail",
        );
        assert!(out.is_empty());
        assert_eq!(sched.osr_inflight(), 0);
        assert!(!sched.has_inflight());

        // 9. `RunEnded` clears all OSR state for `run`.
        must_ok(sched.feed(None, JitEvent::RunEnded { run }, &mut out), "run ended");
        assert_eq!(sched.osr_urgency(run, s), 0);
        assert!(!sched.has_inflight());
    }

    #[test]
    fn osr_saturation_drains_deep_loops_and_admits_new_requests() {
        let alloc = blaze_own::testing::heap().alloc();
        let run = RunId(1);
        let symbol = sym(42);
        let slot = SlotId(9);
        let request = |header, loop_depth, now| JitEvent::RequestOsr { run, slot, symbol, header, loop_depth, now };
        for last in [JitEvent::Tick { now: Nanos(7) }, request(1, 200, Nanos(7))] {
            let mut sched = must_ok(JitScheduler::new(JitConfig::new(2, 1, Nanos(10_000)), alloc), "scheduler");
            let mut out: GuardedVec<'_, JitEffect> = GuardedVec::new_in(alloc);
            must_ok(sched.feed(None, request(1, 200, Nanos(0)), &mut out), "deep loop");
            must_ok(sched.feed(None, request(2, OSR_URGENCY_MAX, Nanos(1)), &mut out), "boundary loop");
            for urgency in 2..OSR_URGENCY_MAX {
                must_ok(sched.feed(None, JitEvent::Tick { now: Nanos(u64::from(urgency)) }, &mut out), "tick");
                assert_eq!(sched.osr_urgency(run, symbol), urgency);
            }
            assert!(out.is_empty());
            assert_eq!(sched.osr_deferred.len(), 2);
            must_ok(sched.feed(None, last, &mut out), "saturate");
            assert_eq!(sched.osr_urgency(run, symbol), OSR_URGENCY_MAX);
            assert!(sched.osr_deferred.is_empty());
            must_ok(sched.feed(None, request(3, u8::MAX, Nanos(10)), &mut out), "already saturated");
            assert_eq!(
                out.as_slice(),
                &[
                    JitEffect::DispatchOsr { run, slot, symbol, header: 2 },
                    JitEffect::DispatchOsr { run, slot, symbol, header: 1 },
                    JitEffect::DispatchOsr { run, slot, symbol, header: 3 },
                ]
            );
            assert_eq!(sched.osr_inflight(), 3);
            for header in 1..=3 {
                must_ok(
                    sched.feed(None, JitEvent::OsrFinished { run, symbol, header, ok: true, now: Nanos(11) }, &mut out),
                    "finish",
                );
            }
            assert!(!sched.has_inflight());
        }
    }
}
