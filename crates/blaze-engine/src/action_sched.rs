//! 2040 hardware-floor unified work-stealing `Action` scheduler and O(p) per-worker delta commit.
//!
//! Replaces the single-threaded coordinator (`CoordinatorOp::Merge` / `Engine::merge`) and the
//! four redundant phase drivers (`Outline`, `Names`, `Heads`, `Bodies`) with one barrierless,
//! lock-free forward-wake DAG scheduler obeying the Partition-Invariance Law:
//! `T_p(G, Π) = O(W(I)/p + T_∞(G_item))` and `T_inc(Δ, Π) = O(|Cone_G(Δ)|)`.
//!
//! # Architecture
//!
//! - **Uniform [`ActionKind`]:** `OutlineChunk | ResolveItem | CheckHead | CheckBody | LowerAir |
//!   EmitCode`, each identified by a dense [`ActionId`] and prioritized heaviest-first by
//!   `weight_bytes` (LPT).
//! - **AArch64 weak-memory Chase-Lev work-stealing deques ([`ChaseLevDeque`]):** strict
//!   implementation of Lê et al. (PPoPP 2013, *"Correct and Efficient Work-Stealing for Weak
//!   Memory Models"*) with `#![forbid(unsafe_code)]`, 128-byte Apple Silicon cache-line padding,
//!   `AtomicU32` slots (data-race-free speculative read before CAS), and mandatory `SeqCst`
//!   `dmb ish` fences between `bottom`/`top` accesses.
//! - **Local LIFO cache warmth + power-of-two-choices heaviest-first stealing:** newly woken
//!   dependents are pushed onto the waking worker's own LIFO bottom so the consumer reads the
//!   producer's output while hot in L1/L2. Idle thieves probe randomized victims (deterministic
//!   SplitMix64 seed for `blaze-sim` replay) and steal from the heaviest FIFO top.
//! - **Lock-free CSR forward-wake DAG ([`ActionGraph`]):** flat CSR adjacency + per-node
//!   `AtomicU32` `in_degree`. Completing producer `u` executes `in_degree[v].fetch_sub(1, AcqRel)`;
//!   the sole worker observing `1 -> 0` schedules `v` immediately — zero central coordinator, zero
//!   global phase barriers (`Max`, never `Sum`).
//! - **O(p) per-worker delta slabs ([`WorkerDeltaSlab`] -> [`FinalizedDeltas`]):** each worker
//!   appends `(ActionId, ResultDigest, PayloadSlice)` entries strictly to its own exclusively
//!   owned slab via disjoint `&mut` slice ownership (zero cross-worker contention). Finalization
//!   returns all `p` slabs in O(p) with optional linear-time dense `ActionId` indexing.
//! - **Clean cutover seam ([`ActionExecutor`] + [`BridgePlan`]):** allows `blaze-cli`'s
//!   `engine_check.rs` to cut over its 4 legacy phase loops + `CoordinatorOp::Merge` in one
//!   subtraction port.

#![blaze::sans_io]

use core::hint;
use core::sync::atomic::{self, AtomicBool, AtomicI64, AtomicU32, AtomicU64, Ordering};

use blaze_id::ContentId;
use blaze_own::brand::replace_linear;
use blaze_own::cap::Vec;
use blaze_own::planted::{NoPlant, Planted, Plants};
use blaze_own::{Alloc, AllocFailure, DropWith, LinearGuard, SharedAlloc};

/// Default deterministic PRNG seed for victim selection when none is overridden.
pub const DEFAULT_SCHED_SEED: u64 = 0x517C_C1B7_2722_0A95;

/// Default maximum per-worker Chase-Lev ring capacity when auto-sizing (64 Ki actions / worker).
pub const DEFAULT_MAX_DEQUE_CAPACITY: usize = 64 * 1024;

/// Default minimum per-worker Chase-Lev ring capacity when auto-sizing.
pub const DEFAULT_MIN_DEQUE_CAPACITY: usize = 64;

/// Default bounded idle stall checks before refusing with [`SchedError::Stalled`] (Rule 18).
pub const DEFAULT_MAX_IDLE_ROUNDS: u64 = 4096;

/// Dense action identifier within one [`ActionGraph`] (`0..graph.len()`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ActionId(pub u32);

/// Uniform compiler action kind scheduled by [`ActionScheduler`] with zero phase barriers.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
pub enum ActionKind {
    OutlineChunk,
    ResolveItem,
    CheckHead,
    CheckBody,
    LowerAir,
    EmitCode,
}

impl ActionKind {
    /// Total number of distinct action kinds.
    pub const COUNT: usize = 6;

    /// Dense index `0..Self::COUNT` without casts or wildcard arms.
    #[inline]
    pub const fn index(self) -> usize {
        match self {
            ActionKind::OutlineChunk => 0,
            ActionKind::ResolveItem => 1,
            ActionKind::CheckHead => 2,
            ActionKind::CheckBody => 3,
            ActionKind::LowerAir => 4,
            ActionKind::EmitCode => 5,
        }
    }
}

/// One node in an [`ActionGraph`].
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct ActionNode {
    pub id: ActionId,
    pub kind: ActionKind,
    /// Heaviest-first LPT priority weight (typically chunk/item/IR size in bytes).
    pub weight_bytes: u32,
    /// Caller-defined opaque identifier (file/chunk/item/def key handle).
    pub payload_tag: u64,
}

/// Content digest emitted by an executed action.
pub type ResultDigest = ContentId;

/// Byte range inside the owning worker's contiguous [`WorkerDeltaSlab::payload_bytes`] buffer.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct PayloadSlice {
    pub offset: u32,
    pub len: u32,
}

/// One completed action record appended strictly to its executing worker's private slab.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct DeltaEntry {
    pub action: ActionId,
    pub kind: ActionKind,
    pub digest: ResultDigest,
    pub payload: PayloadSlice,
    pub duration_ns: u64,
}

/// Coordinate pointing directly to one [`DeltaEntry`] inside [`FinalizedDeltas`].
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct DeltaRef {
    pub worker_id: u32,
    pub entry_index: u32,
}

/// Typed failure returned by [`ActionExecutor::execute`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ActionFailCode {
    Code(u32),
    Allocation(AllocFailure),
}

/// Typed refusal returned by graph construction or scheduler execution (no panics in core).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SchedError {
    /// Worker count must be at least 1.
    ZeroWorkers,
    /// Configured deque capacity was non-zero but smaller than 2 or overflowed power-of-two.
    InvalidDequeCapacity { requested: usize },
    /// An edge referenced the same node as both producer and consumer.
    SelfLoop { action: ActionId },
    /// An edge referenced an [`ActionId`] outside `0..node_count`.
    InvalidEndpoint { producer: ActionId, consumer: ActionId, node_count: u32 },
    /// A delta refers to an action outside the requested index.
    InvalidDelta { action: ActionId, action_count: usize },
    /// More than one delta claims the same action.
    DuplicateDelta { action: ActionId },
    /// Node count exceeded `u32::MAX - 1`.
    TooManyNodes,
    /// Edge count exceeded `u32::MAX`.
    TooManyEdges,
    /// Graph contains a dependency cycle; `remaining_nodes` could never reach `in_degree == 0`.
    CycleDetected { remaining_nodes: u32 },
    /// Worker payload slab exceeded `u32::MAX` bytes while recording `action`.
    PayloadOverflow { action: ActionId, bytes: usize },
    /// [`ActionExecutor::execute`] refused `action` with `code`.
    ActionFailed { action: ActionId, code: ActionFailCode },
    /// Bounded progress tripped: all workers idle with `remaining` actions still unfinished.
    Stalled { remaining: u32, executed: u64 },
    /// Allocator refused to allocate or grow scheduler state.
    AllocFailed(AllocFailure),
    /// Neither queue accepted this action.
    QueueFull(ActionId),
    /// The named count does not fit its scheduler representation.
    CountOverflow { what: &'static str, count: usize },
    /// The host cannot represent this action index.
    InvalidIndex(ActionId),
    /// The planted duplicate-claim decrement refused this remaining count.
    RemainingUpdate(u32),
}

fn sched_count(count: usize, what: &'static str) -> Result<u32, SchedError> {
    let Ok(value) = u32::try_from(count) else {
        return Err(SchedError::CountOverflow { what, count });
    };
    Ok(value)
}

/// Planted concurrency faults for Rule-43 (`dst-not-review`) negative controls.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum SchedPlant {
    /// Shipped clean behavior.
    None,
    /// Drops the first `1 -> 0` forward wake transition (must trip [`SchedError::Stalled`]).
    LostWake,
    /// Schedules the first `1 -> 0` forward wake transition twice (must trip duplicate oracle).
    DuplicateClaim,
}

impl Plants for SchedPlant {}

/// Configuration for [`ActionScheduler`], with every policy explicitly named (Rule 75).
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct SchedConfig {
    /// Number of parallel workers (`>= 1`).
    pub workers: usize,
    /// Explicit per-worker Chase-Lev deque capacity (`0` = auto-size power-of-two).
    pub deque_capacity: usize,
    /// Deterministic PRNG seed for randomized victim probing (replayable under `blaze-sim`).
    pub seed: u64,
    /// Maximum consecutive empty+inactive rounds before returning [`SchedError::Stalled`].
    pub max_idle_rounds: u64,
}

impl SchedConfig {
    /// Default configuration for `workers` workers.
    pub const fn new(workers: usize) -> Self {
        Self {
            workers,
            deque_capacity: 0,
            seed: DEFAULT_SCHED_SEED,
            max_idle_rounds: DEFAULT_MAX_IDLE_ROUNDS,
        }
    }
}

/// Explicit scheduler telemetry returned with every completed [`RunOutput`].
#[derive(Clone, Copy, PartialEq)]
pub struct SchedStats {
    pub actions_executed: u64,
    pub local_lifo_hits: u64,
    pub steals: u64,
    pub failed_steals: u64,
    pub global_pops: u64,
    pub max_single_action_ns: u64,
    pub total_work_ns: u64,
    pub wall_ns: u64,
    /// Fraction of wall time occupied by the single longest action (`max_single_action_ns / wall_ns`).
    pub critical_path_ratio: f64,
    /// Number of per-worker delta slabs merged in O(p) (always equals `config.workers`).
    pub delta_slabs_merged: usize,
}

/// 128-byte alignment eliminates false sharing on Apple Silicon (128 B lines) and x86-64 (64 B).
#[repr(align(128))]
struct CachePadded<T> {
    value: T,
}

impl<T> CachePadded<T> {
    #[inline]
    const fn new(value: T) -> Self {
        Self { value }
    }
}

/// Outcome of a thief's [`ChaseLevDeque::steal`] attempt.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Steal {
    /// Deque observed empty (`top >= bottom`).
    Empty,
    /// Concurrent steal or single-element owner `pop` won the `top` CAS; caller should retry.
    Retry,
    /// Successfully stole one [`ActionId`] from the FIFO top end.
    Success(ActionId),
}

/// Lock-free, `#![forbid(unsafe_code)]` Chase-Lev work-stealing deque following Lê et al. (PPoPP
/// 2013, *"Correct and Efficient Work-Stealing for Weak Memory Models"*) for AArch64 correctness.
///
/// - **Owner end (`bottom`):** LIFO [`push`](Self::push) / [`pop`](Self::pop) maximizes L1/L2
///   cache warmth for producer -> consumer chains. Only one owner may call these methods.
///   Handing off ownership requires a happens-before edge to the next owner.
/// - **Thief end (`top`):** FIFO [`steal`](Self::steal) claims older / heavier work.
/// - **Safe speculative loads:** slots are [`AtomicU32`] so a thief's load of `slots[t & mask]`
///   before the `SeqCst` CAS on `top` is 100% data-race-free under Rust's memory model even if
///   the thief is preempted across a full ring wraparound (64-bit monotonic `top` guarantees the
///   stale CAS fails and the speculative load is discarded).
pub struct ChaseLevDeque {
    top: CachePadded<AtomicI64>,
    bottom: CachePadded<AtomicI64>,
    slots: Vec<AtomicU32>,
    cap_i64: i64,
    mask_i64: i64,
}

impl ChaseLevDeque {
    /// Allocates a fixed power-of-two ring of at least `min_capacity` slots (`>= 2`).
    pub fn try_with_capacity(min_capacity: usize) -> Result<Self, SchedError>
    using alloc: Alloc<'_> {
        // A graph cannot contain more distinct actions than its u32 identifiers.
        if u32::try_from(min_capacity).is_err() {
            return Err(SchedError::InvalidDequeCapacity { requested: min_capacity });
        }
        let Some(cap) = min_capacity.max(2).checked_next_power_of_two() else {
            return Err(SchedError::InvalidDequeCapacity { requested: min_capacity });
        };
        let Ok(cap_i64) = i64::try_from(cap) else {
            return Err(SchedError::InvalidDequeCapacity { requested: min_capacity });
        };
        let mut slots = Vec::try_with_capacity(cap).map_err(SchedError::AllocFailed)?;
        for _ in 0..cap {
            if let Err(refused) = slots.try_push(AtomicU32::new(0)) {
                slots.drop_with(alloc);
                return Err(SchedError::AllocFailed(refused.why));
            }
        }
        Ok(Self {
            top: CachePadded::new(AtomicI64::new(0)),
            bottom: CachePadded::new(AtomicI64::new(0)),
            slots,
            cap_i64,
            mask_i64: cap_i64 - 1,
        })
    }

    /// Ring capacity (always a power of two `>= 2`).
    #[inline]
    pub fn capacity(&self) -> usize {
        self.slots.len()
    }

    #[inline]
    fn slot(&self, cursor: i64) -> Option<&AtomicU32> {
        let Ok(index) = usize::try_from(cursor & self.mask_i64) else { return None };
        self.slots.as_slice().get(index)
    }

    /// Owner-only LIFO push. Returns `Err(action)` if full or the next cursor would overflow.
    #[blaze::max_complexity(O(1))]
    pub fn push(&self, action: ActionId) -> Result<(), ActionId> {
        // MEMORY ORDERING (Lê et al. 2013, Fig. 4 / push):
        // - `bottom` is written exclusively by the owner, so `Relaxed` load sees our latest write.
        // - `top` uses `Acquire` to synchronize with thieves' `SeqCst` CAS on `top`, ensuring any
        //   thief that stole from `b - cap` has already completed its slot load before we reuse
        //   that slot index.
        // - `bottom.store(b + 1, Release)` publishes the slot write above to any thief whose
        //   `Acquire` load of `bottom` observes `b + 1`.
        let b = self.bottom.value.load(Ordering::Relaxed);
        let t = self.top.value.load(Ordering::Acquire);
        // Both cursors are nonnegative between owner calls. Never recycle a top value
        // while a suspended thief might still hold it. A run has at most u32::MAX pushes.
        let next = b.checked_add(1).ok_or(action)?;
        if b.checked_sub(t).ok_or(action)? >= self.cap_i64 {
            return Err(action);
        }
        self.slot(b).ok_or(action)?.store(action.0, Ordering::Relaxed);
        self.bottom.value.store(next, Ordering::Release);
        Ok(())
    }

    /// Owner-only LIFO pop from the `bottom` end.
    #[blaze::max_complexity(O(1))]
    pub fn pop(&self) -> Option<ActionId> {
        // MEMORY ORDERING (Lê et al. 2013, Fig. 4 / pop):
        // 1. A thief can acquire the decrement instead of the preceding push. Publish the
        //    surviving slots here too: a plain store does not extend a release sequence.
        // 2. Mandatory `SeqCst` store-load fence (`dmb ish` on AArch64): prevents ARM64's weak
        //    memory model from hoisting `top.load` above `bottom.store`. Without this barrier,
        //    both owner `pop` and a concurrent thief `steal` can observe the sole remaining item.
        // 3. On single-element contention (`t == b`), `top.compare_exchange(SeqCst, Acquire)`
        //    arbitrates the unique winner, and `bottom` is unconditionally restored to `b + 1`
        //    (`== t + 1`) so the deque returns to the canonical empty state `top == bottom`.
        // Only an empty pop at zero can reach -1. It restores zero without loading a slot.
        let bottom = self.bottom.value.load(Ordering::Relaxed);
        let b = bottom.checked_sub(1)?;
        let slot = self.slot(b)?;
        self.bottom.value.store(b, Ordering::Release);
        atomic::fence(Ordering::SeqCst);
        // An idle scan may see our temporary decrement hide the last item. If a thief
        // wins, acquire its activation on either loss path (t > b or failed CAS) so
        // the owner's subsequent deactivation publishes it to the scan's second read.
        let t = self.top.value.load(Ordering::Acquire);
        if t <= b {
            let val = slot.load(Ordering::Relaxed);
            if t == b {
                let won = self
                    .top
                    .value
                    .compare_exchange(
                        t,
                        bottom,
                        Ordering::SeqCst,
                        Ordering::Acquire,
                    )
                    .is_ok();
                self.bottom.value.store(bottom, Ordering::Release);
                if won { Some(ActionId(val)) } else { None }
            } else {
                Some(ActionId(val))
            }
        } else {
            self.bottom.value.store(bottom, Ordering::Release);
            None
        }
    }

    /// Multi-thief FIFO steal from the `top` end.
    #[blaze::max_complexity(O(1))]
    pub fn steal(&self) -> Steal {
        // MEMORY ORDERING (Lê et al. 2013, Fig. 4 / steal):
        // 1. `top.load(Acquire)` orders with previous successful CAS increments of `top`.
        // 2. Mandatory `SeqCst` fence (`dmb ish` on AArch64) before loading `bottom` prevents
        //    speculative reordering of `bottom` before `top`, pairing with `pop`'s `SeqCst` fence.
        // 3. `bottom.load(Acquire)` synchronizes with owner's `bottom.store(Release)` in push or pop,
        //    guaranteeing the slot write at `t & mask` happens-before step 4.
        // 4. Speculatively read `AtomicU32` slot BEFORE `top.compare_exchange(SeqCst, Relaxed)`:
        //    the `SeqCst` CAS has Release semantics so AArch64 cannot reorder the load past the
        //    CAS, and an owner's `push` cannot overwrite the slot until it observes `t + 1`.
        let t = self.top.value.load(Ordering::Acquire);
        atomic::fence(Ordering::SeqCst);
        let b = self.bottom.value.load(Ordering::Acquire);
        if t < b {
            let Some(slot) = self.slot(t) else { return Steal::Empty };
            let val = slot.load(Ordering::Relaxed);
            if self
                .top
                .value
                .compare_exchange(
                    t,
                    t + 1,
                    Ordering::SeqCst,
                    Ordering::Relaxed,
                )
                .is_ok()
            {
                Steal::Success(ActionId(val))
            } else {
                Steal::Retry
            }
        } else {
            Steal::Empty
        }
    }

    /// Best-effort lock-free peek at the FIFO top item's LPT weight for heaviest-first stealing.
    #[inline]
    #[blaze::max_complexity(O(1))]
    pub fn peek_top_weight(&self, nodes: &[ActionNode]) -> Option<u32> {
        let t = self.top.value.load(Ordering::Acquire);
        let b = self.bottom.value.load(Ordering::Acquire);
        if t < b {
            let raw_id = self.slot(t)?.load(Ordering::Relaxed);
            action_weight(nodes, ActionId(raw_id))
        } else {
            None
        }
    }

    /// Best-effort emptiness check used only by bounded stall detection.
    #[inline]
    #[blaze::max_complexity(O(1))]
    pub fn is_approx_empty(&self) -> bool {
        let t = self.top.value.load(Ordering::Acquire);
        let b = self.bottom.value.load(Ordering::Acquire);
        t >= b
    }
}

impl DropWith<Alloc<'_>> for ChaseLevDeque {
    #[inline]
    fn drop_with(self, alloc: Alloc<'_>) {
        self.slots.drop_with(alloc);
    }
}

struct MpmcSlot {
    seq: AtomicU64,
    val: AtomicU32,
}

/// Bounded Vyukov MPMC overflow ring. Each DAG action enters at most once, so neither
/// u64 cursor wraps. A producer paused between reservation and publication blocks FIFO
/// progress at that slot and remains active until the release store to `seq`.
struct GlobalInjector {
    head: CachePadded<AtomicU64>,
    tail: CachePadded<AtomicU64>,
    slots: Vec<MpmcSlot>,
    cap_u64: u64,
    mask_u64: u64,
}

impl GlobalInjector {
    fn try_with_capacity(min_capacity: usize) -> Result<Self, SchedError>
    using alloc: Alloc<'_> {
        let Some(cap) = min_capacity.max(4).checked_next_power_of_two() else {
            return Err(SchedError::TooManyNodes);
        };
        let Ok(cap_u64) = u64::try_from(cap) else {
            return Err(SchedError::TooManyNodes);
        };
        let mut slots = Vec::try_with_capacity(cap).map_err(SchedError::AllocFailed)?;
        for i in 0..cap {
            let Ok(seq_init) = u64::try_from(i) else {
                slots.drop_with(alloc);
                return Err(SchedError::TooManyNodes);
            };
            if let Err(refused) = slots.try_push(MpmcSlot { seq: AtomicU64::new(seq_init), val: AtomicU32::new(0) }) {
                slots.drop_with(alloc);
                return Err(SchedError::AllocFailed(refused.why));
            }
        }
        Ok(Self {
            head: CachePadded::new(AtomicU64::new(0)),
            tail: CachePadded::new(AtomicU64::new(0)),
            slots,
            cap_u64,
            mask_u64: cap_u64 - 1,
        })
    }

    #[inline]
    fn slot(&self, pos: u64) -> Option<&MpmcSlot> {
        let Ok(index) = usize::try_from(pos & self.mask_u64) else { return None };
        self.slots.as_slice().get(index)
    }

    fn try_push(&self, action: ActionId) -> Result<(), ActionId> {
        let mut pos = self.tail.value.load(Ordering::Relaxed);
        loop {
            let slot = self.slot(pos).ok_or(action)?;
            let seq = slot.seq.load(Ordering::Acquire);
            match seq.cmp(&pos) {
                core::cmp::Ordering::Equal => match self.tail.value.compare_exchange_weak(
                    pos,
                    pos.wrapping_add(1),
                    Ordering::Relaxed,
                    Ordering::Relaxed,
                ) {
                    Ok(_) => {
                        slot.val.store(action.0, Ordering::Relaxed);
                        // MEMORY ORDERING: Release store publishes `slot.val` to the consumer
                        // whose Acquire load of `slot.seq` observes `pos + 1`.
                        slot.seq.store(pos.wrapping_add(1), Ordering::Release);
                        return Ok(());
                    }
                    Err(actual) => pos = actual,
                },
                core::cmp::Ordering::Less => return Err(action),
                core::cmp::Ordering::Greater => pos = self.tail.value.load(Ordering::Relaxed),
            }
        }
    }

    fn try_pop(&self) -> Option<ActionId> {
        let mut pos = self.head.value.load(Ordering::Relaxed);
        loop {
            let slot = self.slot(pos)?;
            let seq = slot.seq.load(Ordering::Acquire);
            let expected = pos.wrapping_add(1);
            match seq.cmp(&expected) {
                core::cmp::Ordering::Equal => match self.head.value.compare_exchange_weak(
                    pos,
                    expected,
                    // An idle scan that sees this claim must also see our activation.
                    Ordering::Release,
                    Ordering::Relaxed,
                ) {
                    Ok(_) => {
                        let val = slot.val.load(Ordering::Relaxed);
                        // MEMORY ORDERING: Release store recycles this slot for a future producer
                        // whose Acquire load of `slot.seq` observes `pos + cap`.
                        slot.seq.store(pos.wrapping_add(self.cap_u64), Ordering::Release);
                        return Some(ActionId(val));
                    }
                    Err(actual) => pos = actual,
                },
                core::cmp::Ordering::Less => return None,
                core::cmp::Ordering::Greater => pos = self.head.value.load(Ordering::Relaxed),
            }
        }
    }

    #[inline]
    fn is_approx_empty(&self) -> bool {
        let pos = self.head.value.load(Ordering::Acquire);
        let Some(slot) = self.slot(pos) else { return true };
        slot.seq.load(Ordering::Acquire) < pos.wrapping_add(1)
    }
}

impl DropWith<Alloc<'_>> for GlobalInjector {
    #[inline]
    fn drop_with(self, alloc: Alloc<'_>) {
        self.slots.drop_with(alloc);
    }
}

/// Builder for a validated, acyclic CSR [`ActionGraph`].
pub struct ActionGraphBuilder {
    nodes: Vec<ActionNode>,
    raw_edges: Vec<(ActionId, ActionId)>,
}

impl ActionGraphBuilder {
    /// Creates an empty builder with zero allocation.
    #[inline]
    pub const fn new() -> Self {
        Self { nodes: Vec::new(), raw_edges: Vec::new() }
    }

    /// Number of actions added so far.
    #[inline]
    pub fn len(&self) -> usize {
        self.nodes.len()
    }

    /// Whether no actions have been added yet.
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.nodes.is_empty()
    }

    /// Adds a new action node and returns its dense [`ActionId`].
    pub fn add_action(
        &mut self,
        kind: ActionKind,
        weight_bytes: u32,
        payload_tag: u64,
    ) -> Result<ActionId, SchedError>
    using alloc: Alloc<'_> {
        let Ok(raw_id) = u32::try_from(self.nodes.len()) else {
            return Err(SchedError::TooManyNodes);
        };
        if raw_id == u32::MAX {
            return Err(SchedError::TooManyNodes);
        }
        let id = ActionId(raw_id);
        self.nodes
            .try_push(ActionNode { id, kind, weight_bytes, payload_tag }).map_err(|refused| SchedError::AllocFailed(refused.why))?;
        Ok(id)
    }

    /// Adds a directed dependency edge `producer -> consumer` (`consumer` wakes once every
    /// producer completes). Rejects self-loops immediately by construction.
    pub fn add_dep(&mut self, producer: ActionId, consumer: ActionId) -> Result<(), SchedError>
    using alloc: Alloc<'_> {
        if producer == consumer {
            return Err(SchedError::SelfLoop { action: producer });
        }
        self.raw_edges
            .try_push((producer, consumer)).map_err(|refused| SchedError::AllocFailed(refused.why))?;
        Ok(())
    }

    /// Validates endpoints, deduplicates edges, builds the flat CSR adjacency list (each
    /// producer's outgoing edges ordered ascending by consumer `weight_bytes` so local LIFO pushes
    /// surface the heaviest dependent first), and verifies acyclicity via Kahn's algorithm.
    pub fn build(self) -> Result<ActionGraph, SchedError>
    using alloc: Alloc<'_> {
        let Self { nodes, mut raw_edges } = self;
        let node_count = nodes.len();
        let Ok(node_count_u32) = u32::try_from(node_count) else {
            nodes.drop_with(alloc);
            raw_edges.drop_with(alloc);
            return Err(SchedError::TooManyNodes);
        };

        // 1. Validate every edge endpoint before sorting.
        for &(producer, consumer) in raw_edges.as_slice() {
            if producer == consumer {
                nodes.drop_with(alloc);
                raw_edges.drop_with(alloc);
                return Err(SchedError::SelfLoop { action: producer });
            }
            if producer.0 >= node_count_u32 || consumer.0 >= node_count_u32 {
                nodes.drop_with(alloc);
                raw_edges.drop_with(alloc);
                return Err(SchedError::InvalidEndpoint {
                    producer,
                    consumer,
                    node_count: node_count_u32,
                });
            }
        }

        // 2. Sort & deduplicate edges so `in_degree` counts unique producers exactly.
        raw_edges
            .as_mut_slice()
            .sort_unstable_by_key(|&(p, c)| (p.0, c.0));
        raw_edges.dedup();
        let nodes = LinearGuard::new(nodes, |v: Vec<ActionNode>| v.drop_with(alloc));
        let raw_edges = LinearGuard::new(raw_edges, |v: Vec<(ActionId, ActionId)>| v.drop_with(alloc));
        let unique_edges = raw_edges.len();
        let edge_count = sched_count(unique_edges, "edges")?;

        // 3. Emit one sorted row per producer, including producers without outgoing edges.
        let offsets_cap = node_count.checked_add(1).ok_or(SchedError::TooManyNodes)?;
        let offsets = Vec::try_with_capacity(offsets_cap).map_err(SchedError::AllocFailed)?;
        let mut offsets = LinearGuard::new(offsets, |v: Vec<u32>| v.drop_with(alloc));
        let edges = Vec::try_with_capacity(unique_edges).map_err(SchedError::AllocFailed)?;
        let mut edges = LinearGuard::new(edges, |v: Vec<ActionId>| v.drop_with(alloc));
        let degrees = Vec::try_with_capacity(node_count).map_err(SchedError::AllocFailed)?;
        let mut degrees = LinearGuard::new(degrees, |v: Vec<u32>| v.drop_with(alloc));
        for _ in 0..node_count {
            degrees.try_push(0).map_err(|refused| SchedError::AllocFailed(refused.why))?;
        }

        let mut pending = raw_edges.as_slice();
        for producer in nodes.as_slice() {
            let start = edges.len();
            let offset = sched_count(start, "edge offset")?;
            offsets.try_push(offset).map_err(|refused| SchedError::AllocFailed(refused.why))?;
            while let Some((&(id, consumer), rest)) = pending.split_first() {
                if id != producer.id {
                    break;
                }
                let Ok(idx) = usize::try_from(consumer.0) else {
                    return Err(SchedError::InvalidIndex(consumer));
                };
                let degree = degrees.get_mut_at(idx).ok_or(SchedError::InvalidEndpoint {
                    producer: id, consumer, node_count: node_count_u32,
                })?;
                *degree = degree.checked_add(1).ok_or(SchedError::TooManyEdges)?;
                edges.try_push(consumer).map_err(|refused| SchedError::AllocFailed(refused.why))?;
                pending = rest;
            }
            // Push heaviest last so a local LIFO pop takes it first.
            let row = edges.as_mut_slice().get_mut(start..).ok_or(SchedError::TooManyEdges)?;
            row.sort_unstable_by_key(|&c| (action_weight(nodes.as_slice(), c), c.0));
        }
        if !pending.is_empty() {
            return Err(SchedError::TooManyEdges);
        }
        offsets.try_push(edge_count).map_err(|refused| SchedError::AllocFailed(refused.why))?;
        drop(raw_edges);

        // 4. Prevent-by-construction acyclicity proof via O(V + E) Kahn's walk.
        verify_acyclic(node_count, offsets.as_slice(), edges.as_slice(), degrees.as_slice())?;
        Ok(ActionGraph {
            nodes: LinearGuard::dismiss(nodes),
            offsets: LinearGuard::dismiss(offsets),
            edges: LinearGuard::dismiss(edges),
            initial_in_degree: LinearGuard::dismiss(degrees),
        })
    }
}

impl Default for ActionGraphBuilder {
    #[inline]
    fn default() -> Self {
        Self::new()
    }
}

impl DropWith<Alloc<'_>> for ActionGraphBuilder {
    #[inline]
    fn drop_with(self, alloc: Alloc<'_>) {
        self.nodes.drop_with(alloc);
        self.raw_edges.drop_with(alloc);
    }
}

#[inline]
fn action_weight(nodes: &[ActionNode], id: ActionId) -> Option<u32> {
    let Ok(idx) = usize::try_from(id.0) else { return None };
    nodes.get(idx).map(|node| node.weight_bytes)
}

#[inline]
fn dependent_row<'a>(offsets: &[u32], edges: &'a [ActionId], id: ActionId) -> Option<&'a [ActionId]> {
    let Ok(idx) = usize::try_from(id.0) else { return None };
    let [start, end, ..] = offsets.get(idx..)? else { return None };
    let Ok(start) = usize::try_from(*start) else { return None };
    let Ok(end) = usize::try_from(*end) else { return None };
    edges.get(start..end)
}

fn verify_acyclic(
    node_count: usize,
    offsets: &[u32],
    edges: &[ActionId],
    initial_in_degree: &[u32],
) -> Result<(), SchedError>
using alloc: Alloc<'_> {
    let deg = Vec::try_from_slice(initial_in_degree).map_err(SchedError::AllocFailed)?;
    let mut deg = LinearGuard::new(deg, |v: Vec<u32>| v.drop_with(alloc));
    let queue = Vec::try_with_capacity(node_count).map_err(SchedError::AllocFailed)?;
    let mut queue = LinearGuard::new(queue, |v: Vec<ActionId>| v.drop_with(alloc));
    for (idx, &d) in deg.as_slice().iter().enumerate() {
        if d == 0 {
            let id = sched_count(idx, "node index")?;
            queue.try_push(ActionId(id)).map_err(|refused| SchedError::AllocFailed(refused.why))?;
        }
    }
    let mut visited = 0usize;
    while let Some(&u) = queue.as_slice().get(visited) {
        visited += 1;
        let row = dependent_row(offsets, edges, u).ok_or(SchedError::TooManyEdges)?;
        for &dep in row {
            let Ok(idx) = usize::try_from(dep.0) else {
                return Err(SchedError::InvalidIndex(dep));
            };
            let d = deg.get_mut_at(idx).ok_or(SchedError::TooManyNodes)?;
            *d = d.checked_sub(1).ok_or(SchedError::TooManyEdges)?;
            if *d == 0 {
                queue.try_push(dep).map_err(|refused| SchedError::AllocFailed(refused.why))?;
            }
        }
    }
    if visited < node_count {
        let remaining_nodes = sched_count(node_count - visited, "remaining nodes")?;
        return Err(SchedError::CycleDetected { remaining_nodes });
    }
    Ok(())
}

/// Immutable, validated, acyclic flat CSR action DAG ready for lock-free forward-wake execution.
pub struct ActionGraph {
    nodes: Vec<ActionNode>,
    offsets: Vec<u32>,
    edges: Vec<ActionId>,
    initial_in_degree: Vec<u32>,
}

impl ActionGraph {
    /// Total number of actions in the graph.
    #[inline]
    pub fn len(&self) -> usize {
        self.nodes.len()
    }

    /// Whether the graph has zero actions.
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.nodes.is_empty()
    }

    /// All action nodes indexed by `ActionId::0`.
    #[inline]
    pub fn nodes(&self) -> &[ActionNode] {
        self.nodes.as_slice()
    }

    /// CSR outgoing offsets (`len == self.len() + 1`).
    #[inline]
    pub fn offsets(&self) -> &[u32] {
        self.offsets.as_slice()
    }

    /// Flat CSR outgoing dependency edges.
    #[inline]
    pub fn edges(&self) -> &[ActionId] {
        self.edges.as_slice()
    }

    /// Initial producer counts (`in_degree`) for each node.
    #[inline]
    pub fn initial_in_degrees(&self) -> &[u32] {
        self.initial_in_degree.as_slice()
    }

    /// Outgoing dependent slice for `action`.
    #[inline]
    pub fn dependents_of(&self, action: ActionId) -> &[ActionId] {
        match dependent_row(self.offsets(), self.edges(), action) {
            Some(row) => row,
            None => &[],
        }
    }
}

impl DropWith<Alloc<'_>> for ActionGraph {
    #[inline]
    fn drop_with(self, alloc: Alloc<'_>) {
        self.nodes.drop_with(alloc);
        self.offsets.drop_with(alloc);
        self.edges.drop_with(alloc);
        self.initial_in_degree.drop_with(alloc);
    }
}

/// Private per-worker append-only delta output slab: zero cross-worker contention, zero locks.
pub struct WorkerDeltaSlab {
    pub worker_id: u32,
    pub entries: Vec<DeltaEntry>,
    pub payload_bytes: Vec<u8>,
}

impl WorkerDeltaSlab {
    /// Creates an empty slab for `worker_id` with zero allocation.
    #[inline]
    pub const fn new(worker_id: u32) -> Self {
        Self { worker_id, entries: Vec::new(), payload_bytes: Vec::new() }
    }

    /// Creates a slab for `worker_id` with pre-sized `entries` capacity to avoid repeated
    /// geometric growth during execution.
    fn try_with_entries_capacity(worker_id: u32, entries_cap: usize) -> Result<Self, SchedError>
    using alloc: Alloc<'_> {
        let entries = Vec::try_with_capacity(entries_cap).map_err(SchedError::AllocFailed)?;
        Ok(Self { worker_id, entries, payload_bytes: Vec::new() })
    }

    /// Borrows the raw payload bytes for `slice` in O(1).
    #[inline]
    pub fn payload_slice(&self, slice: PayloadSlice) -> Option<&[u8]> {
        let Ok(start) = usize::try_from(slice.offset) else { return None };
        let Ok(len) = usize::try_from(slice.len) else { return None };
        let end = start.checked_add(len)?;
        self.payload_bytes.as_slice().get(start..end)
    }
}

impl DropWith<Alloc<'_>> for WorkerDeltaSlab {
    #[inline]
    fn drop_with(self, alloc: Alloc<'_>) {
        self.entries.drop_with(alloc);
        self.payload_bytes.drop_with(alloc);
    }
}

/// O(p) finalized view across all `p` per-worker delta slabs (replaces single-threaded
/// `CoordinatorOp::Merge` / 151k-row `Engine::merge`).
pub struct FinalizedDeltas {
    slabs: Vec<WorkerDeltaSlab>,
    slab_offsets: Vec<u32>,
    total_entries: usize,
}

impl FinalizedDeltas {
    /// Concatenates `slabs` in **O(p)** by computing only prefix-sum offsets (zero entry copying).
    #[blaze::max_complexity(O(N))]
    pub fn finalize(slabs: Vec<WorkerDeltaSlab>) -> Result<Self, SchedError>
    using alloc: Alloc<'_> {
        let p = slabs.len();
        let Some(capacity) = p.checked_add(1) else {
            slabs.drop_with_alloc_elems(alloc);
            return Err(SchedError::TooManyNodes);
        };
        let mut slab_offsets = match Vec::try_with_capacity(capacity) {
            Ok(v) => v,
            Err(cause) => {
                slabs.drop_with_alloc_elems(alloc);
                return Err(SchedError::AllocFailed(cause));
            }
        };
        let mut total: u32 = 0;
        for slab in slabs.as_slice() {
            if let Err(refused) = slab_offsets.try_push(total) {
                slabs.drop_with_alloc_elems(alloc);
                slab_offsets.drop_with(alloc);
                return Err(SchedError::AllocFailed(refused.why));
            }
            let Ok(count) = u32::try_from(slab.entries.len()) else {
                slabs.drop_with_alloc_elems(alloc);
                slab_offsets.drop_with(alloc);
                return Err(SchedError::TooManyNodes);
            };
            let Some(next_total) = total.checked_add(count) else {
                slabs.drop_with_alloc_elems(alloc);
                slab_offsets.drop_with(alloc);
                return Err(SchedError::TooManyNodes);
            };
            total = next_total;
        }
        if let Err(refused) = slab_offsets.try_push(total) {
            slabs.drop_with_alloc_elems(alloc);
            slab_offsets.drop_with(alloc);
            return Err(SchedError::AllocFailed(refused.why));
        }
        let Ok(total_entries) = usize::try_from(total) else {
            slabs.drop_with_alloc_elems(alloc);
            slab_offsets.drop_with(alloc);
            return Err(SchedError::TooManyNodes);
        };
        Ok(Self { slabs, slab_offsets, total_entries })
    }

    /// Number of worker slabs merged (`== config.workers`).
    #[inline]
    pub fn slab_count(&self) -> usize {
        self.slabs.len()
    }

    /// Direct zero-copy slice of all `p` worker slabs.
    #[inline]
    pub fn slabs(&self) -> &[WorkerDeltaSlab] {
        self.slabs.as_slice()
    }

    /// Prefix-sum entry offsets across the `p` slabs (`len == p + 1`).
    #[inline]
    pub fn slab_offsets(&self) -> &[u32] {
        self.slab_offsets.as_slice()
    }

    /// Total number of completed delta entries across all slabs.
    #[inline]
    pub fn total_entries(&self) -> usize {
        self.total_entries
    }

    /// Zero-copy slice view iterator over each worker's `(entries, payload_bytes)`.
    #[inline]
    pub fn iter_slab_views(&self) -> impl Iterator<Item = (&[DeltaEntry], &[u8])> {
        self.slabs
            .as_slice()
            .iter()
            .map(|slab| (slab.entries.as_slice(), slab.payload_bytes.as_slice()))
    }

    /// Resolves a [`DeltaRef`] to its [`DeltaEntry`] in O(1).
    #[inline]
    pub fn entry_by_ref(&self, r: DeltaRef) -> Option<&DeltaEntry> {
        let Ok(w) = usize::try_from(r.worker_id) else { return None };
        let Ok(i) = usize::try_from(r.entry_index) else { return None };
        self.slabs.as_slice().get(w)?.entries.as_slice().get(i)
    }

    /// Resolves a `(worker_id, PayloadSlice)` pair to its zero-copy payload bytes in O(1).
    #[inline]
    pub fn payload_of(&self, worker_id: usize, slice: PayloadSlice) -> Option<&[u8]> {
        self.slabs.as_slice().get(worker_id)?.payload_slice(slice)
    }

    /// Builds a deterministic dense `ActionId`-ordered lookup table (`index[action.0]`) in one
    /// O(N) pass without sorting.
    pub fn build_action_index(&self, action_count: usize) -> Result<Vec<Option<DeltaRef>>, SchedError>
    using alloc: Alloc<'_> {
        sched_count(action_count, "actions")?;
        let mut index = Vec::try_with_capacity(action_count).map_err(SchedError::AllocFailed)?;
        for _ in 0..action_count {
            if let Err(refused) = index.try_push(None) {
                index.drop_with(alloc);
                return Err(SchedError::AllocFailed(refused.why));
            }
        }
        for (w, slab) in self.slabs.as_slice().iter().enumerate() {
            let Ok(worker_id) = u32::try_from(w) else {
                index.drop_with(alloc);
                return Err(SchedError::TooManyNodes);
            };
            for (e_idx, entry) in slab.entries.as_slice().iter().enumerate() {
                let Ok(entry_index) = u32::try_from(e_idx) else {
                    index.drop_with(alloc);
                    return Err(SchedError::TooManyNodes);
                };
                let action = entry.action;
                let Ok(action_idx) = usize::try_from(action.0) else {
                    index.drop_with(alloc);
                    return Err(SchedError::InvalidDelta { action, action_count });
                };
                let Some(slot) = index.get_mut_at(action_idx) else {
                    index.drop_with(alloc);
                    return Err(SchedError::InvalidDelta { action, action_count });
                };
                if slot.is_some() {
                    index.drop_with(alloc);
                    return Err(SchedError::DuplicateDelta { action });
                }
                *slot = Some(DeltaRef { worker_id, entry_index });
            }
        }
        Ok(index)
    }
}

impl DropWith<Alloc<'_>> for FinalizedDeltas {
    #[inline]
    fn drop_with(self, alloc: Alloc<'_>) {
        self.slabs.drop_with_alloc_elems(alloc);
        self.slab_offsets.drop_with(alloc);
    }
}

/// Output of one [`ActionScheduler`] execution: O(p) finalized deltas plus scheduler telemetry.
pub struct RunOutput {
    pub deltas: FinalizedDeltas,
    pub stats: SchedStats,
}

impl DropWith<Alloc<'_>> for RunOutput {
    #[inline]
    fn drop_with(self, alloc: Alloc<'_>) {
        self.deltas.drop_with(alloc);
    }
}

/// Minimal execution adapter implemented by a compiler host (e.g. `blaze-cli/src/engine_check.rs`)
/// so all six [`ActionKind`]s execute through one unified scheduler.
pub trait ActionExecutor: Sync {
    /// Execute `node` on `worker_id`, appending any output bytes to `payload_out` using `alloc`,
    /// and returning the action's content digest.
    fn execute(
        &self,
        worker_id: usize,
        node: ActionNode,
        payload_out: &mut Vec<u8>,
        alloc: Alloc<'_>,
    ) -> Result<ResultDigest, ActionFailCode>;
}

/// Host-supplied worker pool seam (Rule 14 & Rule 75: no ambient `std::thread` in sans-IO core).
pub trait ParallelScope {
    /// Executes `worker_fn(worker_id, slot)` once per element of `slots` (potentially concurrently
    /// on OS threads) and returns only after every worker completes.
    fn run_workers<#[blaze::linear] S, F>(&self, slots: &mut [S], worker_fn: F)
    where
        S: Send,
        F: Fn(usize, &mut S) + Sync;
}

/// Host-supplied monotonic nanosecond clock seam (Rule 75: no ambient clock).
pub trait Clock: Sync {
    fn now_ns(&self) -> u64;
}

/// Zero-overhead no-op clock for deterministic simulations where wall time is not measured.
pub struct ZeroClock;

impl Clock for ZeroClock {
    #[inline]
    fn now_ns(&self) -> u64 {
        0
    }
}

/// Host-supplied thread yield strategy when a worker temporarily finds no ready work (Rule 75).
pub trait YieldPolicy: Sync {
    fn yield_now(&self);
}

/// Pure CPU spin-hint yield policy for `#![no_std]` or short waits.
pub struct SpinYield;

impl YieldPolicy for SpinYield {
    #[inline]
    fn yield_now(&self) {
        hint::spin_loop();
    }
}

/// Adversarial deterministic worker chooser for [`ActionScheduler::execute_interleaved`] (`blaze-sim`).
pub trait WorkerPicker {
    /// Selects which worker `0..num_workers` takes the next scheduling step.
    fn pick_worker(&mut self, num_workers: usize) -> usize;
}

/// Legacy phase names in `crates/blaze-cli/src/engine_check.rs` mapped cleanly onto [`ActionKind`].
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum LegacyPhase {
    Outline,
    Names,
    Heads,
    Bodies,
}

/// Adapter builder that lets `crates/blaze-cli/src/engine_check.rs` replace its 4 separate phase
/// loops (`Outline` / `Names` / `Heads` / `Bodies` + `CoordinatorOp::Merge`) with one barrierless
/// [`ActionGraph`] in a single subtraction port.
pub struct BridgePlan {
    builder: ActionGraphBuilder,
}

impl BridgePlan {
    /// Creates an empty bridge plan with zero allocation.
    #[inline]
    pub const fn new() -> Self {
        Self { builder: ActionGraphBuilder::new() }
    }

    /// Maps a legacy `engine_check` phase onto its canonical [`ActionKind`].
    #[inline]
    pub const fn from_legacy_phase(phase: LegacyPhase) -> ActionKind {
        match phase {
            LegacyPhase::Outline => ActionKind::OutlineChunk,
            LegacyPhase::Names => ActionKind::ResolveItem,
            LegacyPhase::Heads => ActionKind::CheckHead,
            LegacyPhase::Bodies => ActionKind::CheckBody,
        }
    }

    /// Registers one file chunk outline action (root action; weight = chunk byte length).
    pub fn add_outline_chunk(
        &mut self,
        chunk_tag: u64,
        chunk_bytes: u32,
    ) -> Result<ActionId, SchedError>
    using alloc: Alloc<'_> {
        self.builder
            .add_action(ActionKind::OutlineChunk, chunk_bytes, chunk_tag)
    }

    /// A refused edge must never leave a dependency-free action in the plan.
    fn add_dependent(
        &mut self,
        kind: ActionKind,
        item_tag: u64,
        producer: ActionId,
        weight_bytes: u32,
    ) -> Result<ActionId, SchedError>
    using alloc: Alloc<'_> {
        let before = self.builder.len();
        let id = self.builder.add_action(kind, weight_bytes, item_tag)?;
        if let Err(error) = self.builder.add_dep(producer, id) {
            self.builder.nodes.truncate(before);
            return Err(error);
        }
        Ok(id)
    }

    /// Registers one item name-resolution action dependent on `outline_dep`.
    pub fn add_resolve_item(
        &mut self,
        item_tag: u64,
        outline_dep: ActionId,
        weight_bytes: u32,
    ) -> Result<ActionId, SchedError>
    using alloc: Alloc<'_> {
        self.add_dependent(ActionKind::ResolveItem, item_tag, outline_dep, weight_bytes)
    }

    /// Registers one item signature/head-check action dependent on `resolve_dep`.
    pub fn add_check_head(
        &mut self,
        item_tag: u64,
        resolve_dep: ActionId,
        weight_bytes: u32,
    ) -> Result<ActionId, SchedError>
    using alloc: Alloc<'_> {
        self.add_dependent(ActionKind::CheckHead, item_tag, resolve_dep, weight_bytes)
    }

    /// Registers one item body-check action dependent on `head_dep`.
    pub fn add_check_body(
        &mut self,
        item_tag: u64,
        head_dep: ActionId,
        weight_bytes: u32,
    ) -> Result<ActionId, SchedError>
    using alloc: Alloc<'_> {
        self.add_dependent(ActionKind::CheckBody, item_tag, head_dep, weight_bytes)
    }

    /// Registers one AIR lowering action dependent on `body_dep`.
    pub fn add_lower_air(
        &mut self,
        item_tag: u64,
        body_dep: ActionId,
        weight_bytes: u32,
    ) -> Result<ActionId, SchedError>
    using alloc: Alloc<'_> {
        self.add_dependent(ActionKind::LowerAir, item_tag, body_dep, weight_bytes)
    }

    /// Registers one code emission action dependent on `lower_dep`.
    pub fn add_emit_code(
        &mut self,
        item_tag: u64,
        lower_dep: ActionId,
        weight_bytes: u32,
    ) -> Result<ActionId, SchedError>
    using alloc: Alloc<'_> {
        self.add_dependent(ActionKind::EmitCode, item_tag, lower_dep, weight_bytes)
    }

    /// Adds any additional cross-item dependency edge (`producer -> consumer`).
    pub fn add_edge(&mut self, producer: ActionId, consumer: ActionId) -> Result<(), SchedError>
    using alloc: Alloc<'_> {
        self.builder.add_dep(producer, consumer)
    }

    /// Consumes the bridge plan and validates/builds the immutable CSR [`ActionGraph`].
    pub fn into_graph(self) -> Result<ActionGraph, SchedError>
    using alloc: Alloc<'_> {
        self.builder.build()
    }
}

impl Default for BridgePlan {
    #[inline]
    fn default() -> Self {
        Self::new()
    }
}

impl DropWith<Alloc<'_>> for BridgePlan {
    #[inline]
    fn drop_with(self, alloc: Alloc<'_>) {
        self.builder.drop_with(alloc);
    }
}

/// Per-worker private mutable execution slot (exclusively owned by worker `w` inside
/// [`ParallelScope::run_workers`]: zero locks, zero cross-worker contention, 128-byte aligned to
/// eliminate false sharing across Apple Silicon cache lines).
#[repr(align(128))]
struct WorkerSlot {
    worker_id: usize,
    slab: WorkerDeltaSlab,
    actions_executed: u64,
    local_lifo_hits: u64,
    steals: u64,
    failed_steals: u64,
    global_pops: u64,
    max_single_action_ns: u64,
    total_work_ns: u64,
    error: Option<SchedError>,
}

impl DropWith<Alloc<'_>> for WorkerSlot {
    #[inline]
    fn drop_with(self, alloc: Alloc<'_>) {
        self.slab.drop_with(alloc);
    }
}

/// Shared lock-free runtime state accessed by all `p` workers during one scheduler run.
struct SharedState {
    deques: Vec<ChaseLevDeque>,
    global: GlobalInjector,
    in_degree: Vec<AtomicU32>,
    remaining: CachePadded<AtomicU32>,
    /// Low 32 bits count active workers (strictly fewer than u32::MAX). High 32 bits
    /// count productive intervals ending. Failed probes are unbounded, but each productive
    /// interval consumes at least one distinct action, so the epoch cannot wrap.
    active_state: CachePadded<AtomicU64>,
    aborted: AtomicBool,
    planted_once: AtomicBool,
}

impl DropWith<Alloc<'_>> for SharedState {
    fn drop_with(self, alloc: Alloc<'_>) {
        self.deques.drop_with_alloc_elems(alloc);
        self.global.drop_with(alloc);
        self.in_degree.drop_with(alloc);
    }
}

// A worker only exits normally after completion or cancellation. If host code unwinds
// mid-action, peers must stop even though that action can never decrement remaining.
struct WorkerExit<'a> {
    state: &'a SharedState,
    active: bool,
    productive: bool,
    finished: bool,
}

impl WorkerExit<'_> {
    fn activate(&mut self) {
        self.state.active_state.value.fetch_add(1, Ordering::SeqCst);
        self.active = true;
    }

    fn deactivate(&mut self) -> u64 {
        self.active = false;
        if self.productive {
            self.productive = false;
            // Count is positive. Subtract one and advance the epoch in the same RMW.
            let delta = (1u64 << 32) - 1;
            self.state.active_state.value.fetch_add(delta, Ordering::SeqCst).wrapping_add(delta)
        } else {
            self.state.active_state.value.fetch_sub(1, Ordering::SeqCst).wrapping_sub(1)
        }
    }
}

impl Drop for WorkerExit<'_> {
    fn drop(&mut self) {
        if !self.finished {
            // Publish cancellation before a peer can acquire the last active -> idle RMW.
            self.state.aborted.store(true, Ordering::Release);
        }
        if self.active {
            self.deactivate();
        }
    }
}

/// Unified lock-free work-stealing scheduler executing any [`ActionGraph`].
pub struct ActionScheduler;

impl ActionScheduler {
    /// Executes `graph` across `cfg.workers` parallel workers with zero planted faults.
    pub fn execute<E, S, C, Y>(
        graph: &ActionGraph,
        executor: &E,
        scope: &S,
        clock: &C,
        yielder: &Y,
        cfg: SchedConfig,
        shared: SharedAlloc<'_>,
    ) -> Result<RunOutput, SchedError>
    where
        E: ActionExecutor,
        S: ParallelScope,
        C: Clock,
        Y: YieldPolicy,
    {
        Self::execute_planted(graph, executor, scope, clock, yielder, cfg, shared, NoPlant)
    }

    /// Executes `graph` across `cfg.workers` parallel workers with a compile-time `Planted` seam
    /// (`NoPlant` in shipped code; `SchedPlant` in Rule-43 negative controls).
    pub fn execute_planted<E, S, C, Y, P>(
        graph: &ActionGraph,
        executor: &E,
        scope: &S,
        clock: &C,
        yielder: &Y,
        cfg: SchedConfig,
        shared: SharedAlloc<'_>,
        plant: P,
    ) -> Result<RunOutput, SchedError>
    where
        E: ActionExecutor,
        S: ParallelScope,
        C: Clock,
        Y: YieldPolicy,
        P: Planted<SchedPlant> + Sync,
    {
        if cfg.workers == 0 {
            return Err(SchedError::ZeroWorkers);
        }
        let alloc = shared.local();
        let start_ns = clock.now_ns();

        if graph.is_empty() {
            return with alloc = alloc {
                empty_run_output(cfg.workers, clock.now_ns().saturating_sub(start_ns))
            };
        }

        let (state, slots) = with alloc = alloc {
            init_run_state(graph, cfg)
        }?;
        // Keep allocator cleanup on the calling thread, across scope and clock unwinds.
        let run = LinearGuard::new(state, |s: SharedState| s.drop_with(alloc));
        let mut slots = LinearGuard::new(slots, |v: Vec<WorkerSlot>| v.drop_with_alloc_elems(alloc));
        let state = &*run;

        let p = cfg.workers;
        let max_idle_rounds = cfg.max_idle_rounds.max(1);
        let nodes = graph.nodes();
        let exec_ctx = ExecCtx { graph, executor, clock, state, plant };

        scope.run_workers(slots.as_mut_slice(), |_, slot| {
            let mut exit = WorkerExit {
                state, active: false, productive: false, finished: false,
            };
            // The exclusive slot, not a host-supplied callback index, owns this bottom.
            let worker_id = slot.worker_id;
            let worker_alloc = shared.local();
            let mut rng = splitmix64(
                cfg.seed
                    ^ u64::from(slot.slab.worker_id)
                        .wrapping_add(1)
                        .wrapping_mul(0x9E37_79B9_7F4A_7C15),
            );
            let mut idle_stall_rounds: u64 = 0;
            let mut probe_cursor: usize = (worker_id + 1) % p;
            // Edge-triggered active tracking: stay registered in `active_state` across
            // consecutive claimed actions (zero global atomic RMWs per productive action), and
            // while idle only probe O(1) queues read-only without writing `active_state` until
            // work appears.
            const ACTIVE_COUNT_MASK: u64 = 0xFFFF_FFFF;
            exit.activate();

            while !state.aborted.load(Ordering::Acquire)
                && state.remaining.value.load(Ordering::Acquire) > 0
            {
                if !exit.active {
                    let s1 = state.active_state.value.load(Ordering::SeqCst);
                    let active_now = s1 & ACTIVE_COUNT_MASK;
                    let saw_work = if active_now == 0 {
                        !all_queues_approx_empty(state)
                    } else {
                        has_work_o1_probe(worker_id, p, &mut probe_cursor, &mut rng, state)
                    };
                    if !saw_work {
                        let rem = state.remaining.value.load(Ordering::Acquire);
                        if rem == 0 {
                            break;
                        }
                        if active_now == 0 {
                            // s1 acquires all prior deactivations. If a later claim
                            // hides work, the scan acquires its release on top, bottom
                            // or head, ordering activation before s2. That worker must
                            // still be active, have advanced the epoch, or have aborted.
                            atomic::fence(Ordering::SeqCst);
                            let s2 = state.active_state.value.load(Ordering::SeqCst);
                            if s2 == s1 && !state.aborted.load(Ordering::Acquire)
                                && state.remaining.value.load(Ordering::Acquire) > 0
                            {
                                idle_stall_rounds = idle_stall_rounds.saturating_add(1);
                                if idle_stall_rounds >= max_idle_rounds {
                                    slot.error = Some(SchedError::Stalled {
                                        remaining: rem,
                                        executed: slot.actions_executed,
                                    });
                                    state.aborted.store(true, Ordering::Release);
                                    break;
                                }
                            } else {
                                idle_stall_rounds = 0;
                            }
                        } else {
                            idle_stall_rounds = 0;
                        }
                        yielder.yield_now();
                        continue;
                    }
                    exit.activate();
                }

                let claimed = claim_next_action(
                    worker_id,
                    p,
                    &mut rng,
                    state,
                    nodes,
                    slot,
                );

                match claimed {
                    Some(action) => {
                        idle_stall_rounds = 0;
                        let res = execute_and_wake(
                            worker_id,
                            action,
                            &exec_ctx,
                            slot,
                            worker_alloc,
                        );
                        if let Err(err) = res {
                            slot.error = Some(err);
                            state.aborted.store(true, Ordering::Release);
                            break;
                        }
                        exit.productive = true;
                    }
                    None => {
                        let s1 = exit.deactivate();
                        let rem = state.remaining.value.load(Ordering::Acquire);
                        if rem == 0 {
                            break;
                        }
                        if (s1 & ACTIVE_COUNT_MASK) == 0 && all_queues_approx_empty(state) {
                            atomic::fence(Ordering::SeqCst);
                            let s2 = state.active_state.value.load(Ordering::SeqCst);
                            if s2 == s1 && !state.aborted.load(Ordering::Acquire)
                                && state.remaining.value.load(Ordering::Acquire) > 0
                            {
                                idle_stall_rounds = idle_stall_rounds.saturating_add(1);
                                if idle_stall_rounds >= max_idle_rounds {
                                    slot.error = Some(SchedError::Stalled {
                                        remaining: rem,
                                        executed: slot.actions_executed,
                                    });
                                    state.aborted.store(true, Ordering::Release);
                                    break;
                                }
                            } else {
                                idle_stall_rounds = 0;
                            }
                        } else {
                            idle_stall_rounds = 0;
                        }
                        yielder.yield_now();
                    }
                }
            }
            exit.finished = true;
        });

        let wall_ns = clock.now_ns().saturating_sub(start_ns);
        with alloc = alloc {
            finish_run(LinearGuard::dismiss(run), LinearGuard::dismiss(slots), wall_ns, p)
        }
    }

    /// Deterministic single-threaded adversarial interleaving driver over the exact same
    /// [`ChaseLevDeque`]s, [`GlobalInjector`], atomic `in_degree` table, and [`WorkerDeltaSlab`]s
    /// for `blaze-sim` Rule-43 testing and shrinking.
    pub fn execute_interleaved<E, C, K, P>(
        graph: &ActionGraph,
        executor: &E,
        clock: &C,
        picker: &mut K,
        cfg: SchedConfig,
        shared: SharedAlloc<'_>,
        plant: P,
    ) -> Result<RunOutput, SchedError>
    where
        E: ActionExecutor,
        C: Clock,
        K: WorkerPicker,
        P: Planted<SchedPlant>,
    {
        if cfg.workers == 0 {
            return Err(SchedError::ZeroWorkers);
        }
        let alloc = shared.local();
        let start_ns = clock.now_ns();

        if graph.is_empty() {
            return with alloc = alloc {
                empty_run_output(cfg.workers, clock.now_ns().saturating_sub(start_ns))
            };
        }

        let (state, slots) = with alloc = alloc {
            init_run_state(graph, cfg)
        }?;
        let run = LinearGuard::new(state, |s: SharedState| s.drop_with(alloc));
        let mut slots = LinearGuard::new(slots, |v: Vec<WorkerSlot>| v.drop_with_alloc_elems(alloc));
        let state = &*run;

        let p = cfg.workers;
        let nodes = graph.nodes();
        let rngs = with alloc = alloc { init_rngs(p, cfg.seed) }?;
        let mut rngs = LinearGuard::new(rngs, |v: Vec<u64>| v.drop_with(alloc));

        let exec_ctx = ExecCtx { graph, executor, clock, state, plant };
        let mut consecutive_misses: u64 = 0;
        let Ok(workers) = u64::try_from(p) else {
            return Err(SchedError::CountOverflow { what: "workers", count: p });
        };
        let stall_limit = cfg.max_idle_rounds.max(workers.saturating_mul(4));

        while !state.aborted.load(Ordering::Acquire)
            && state.remaining.value.load(Ordering::Acquire) > 0
        {
            let worker_id = picker.pick_worker(p) % p;
            let slot = slots.get_mut_at(worker_id).ok_or(SchedError::TooManyNodes)?;
            let rng = rngs.get_mut_at(worker_id).ok_or(SchedError::TooManyNodes)?;

            match claim_next_action(worker_id, p, rng, state, nodes, slot) {
                Some(action) => {
                    consecutive_misses = 0;
                    if let Err(err) = execute_and_wake(
                        worker_id,
                        action,
                        &exec_ctx,
                        slot,
                        alloc,
                    ) {
                        slot.error = Some(err);
                        state.aborted.store(true, Ordering::Release);
                        break;
                    }
                }
                None => {
                    consecutive_misses = consecutive_misses.saturating_add(1);
                    if consecutive_misses >= stall_limit {
                        let rem = state.remaining.value.load(Ordering::Acquire);
                        let mut total_exec: u64 = 0;
                        for s in slots.as_slice() {
                            total_exec = total_exec.saturating_add(s.actions_executed);
                        }
                        let stalled = slots.get_mut_at(worker_id).ok_or(SchedError::TooManyNodes)?;
                        stalled.error = Some(SchedError::Stalled {
                            remaining: rem,
                            executed: total_exec,
                        });
                        state.aborted.store(true, Ordering::Release);
                        break;
                    }
                }
            }
        }

        drop(rngs);
        let wall_ns = clock.now_ns().saturating_sub(start_ns);
        with alloc = alloc {
            finish_run(LinearGuard::dismiss(run), LinearGuard::dismiss(slots), wall_ns, p)
        }
    }
}

fn init_rngs(p: usize, seed: u64) -> Result<Vec<u64>, SchedError>
using alloc: Alloc<'_> {
    let mut v = Vec::try_with_capacity(p).map_err(SchedError::AllocFailed)?;
    for w in (0u64..).take(p) {
        let s = splitmix64(
            seed ^ w
                .wrapping_add(1)
                .wrapping_mul(0x9E37_79B9_7F4A_7C15),
        );
        if let Err(refused) = v.try_push(s) {
            v.drop_with(alloc);
            return Err(SchedError::AllocFailed(refused.why));
        }
    }
    Ok(v)
}

fn empty_run_output(workers: usize, wall_ns: u64) -> Result<RunOutput, SchedError>
using alloc: Alloc<'_> {
    // Empty graphs bypass init_run_state. Reject unrepresentable worker counts
    // before reserving or touching a slab for each worker.
    if sched_count(workers, "workers")? == u32::MAX {
        return Err(SchedError::TooManyNodes);
    }
    let mut slabs = Vec::try_with_capacity(workers).map_err(SchedError::AllocFailed)?;
    for w in 0..workers {
        let Ok(w_u32) = u32::try_from(w) else {
            slabs.drop_with_alloc_elems(alloc);
            return Err(SchedError::TooManyNodes);
        };
        if let Err(refused) = slabs.try_push(WorkerDeltaSlab::new(w_u32)) {
            refused.value.drop_with(alloc);
            slabs.drop_with_alloc_elems(alloc);
            return Err(SchedError::AllocFailed(refused.why));
        }
    }
    let deltas = FinalizedDeltas::finalize(slabs)?;
    let stats = SchedStats {
        actions_executed: 0,
        local_lifo_hits: 0,
        steals: 0,
        failed_steals: 0,
        global_pops: 0,
        max_single_action_ns: 0,
        total_work_ns: 0,
        wall_ns,
        critical_path_ratio: 0.0,
        delta_slabs_merged: workers,
    };
    Ok(RunOutput { deltas, stats })
}

fn init_run_state(
    graph: &ActionGraph,
    cfg: SchedConfig,
) -> Result<(SharedState, Vec<WorkerSlot>), SchedError>
using alloc: Alloc<'_> {
    let p = cfg.workers;
    if sched_count(p, "workers")? == u32::MAX {
        return Err(SchedError::TooManyNodes);
    }
    let n = graph.len();
    let Ok(n_u32) = u32::try_from(n) else {
        return Err(SchedError::TooManyNodes);
    };

    let deque_cap = if cfg.deque_capacity == 0 {
        n.clamp(DEFAULT_MIN_DEQUE_CAPACITY, DEFAULT_MAX_DEQUE_CAPACITY)
    } else if cfg.deque_capacity < 2 || u32::try_from(cfg.deque_capacity).is_err()
        || cfg.deque_capacity.checked_next_power_of_two().is_none()
    {
        return Err(SchedError::InvalidDequeCapacity { requested: cfg.deque_capacity });
    } else {
        // At most n actions can coexist in a queue, even with maximal fan-out.
        cfg.deque_capacity.min(n.max(2))
    };

    let mut deques = Vec::try_with_capacity(p).map_err(SchedError::AllocFailed)?;
    for _ in 0..p {
        let deque = match ChaseLevDeque::try_with_capacity(deque_cap) {
            Ok(d) => d,
            Err(err) => {
                deques.drop_with_alloc_elems(alloc);
                return Err(err);
            }
        };
        if let Err(refused) = deques.try_push(deque) {
            refused.value.drop_with(alloc);
            deques.drop_with_alloc_elems(alloc);
            return Err(SchedError::AllocFailed(refused.why));
        }
    }

    let global = match GlobalInjector::try_with_capacity(n.saturating_add(4)) {
        Ok(g) => g,
        Err(err) => {
            deques.drop_with_alloc_elems(alloc);
            return Err(err);
        }
    };

    let mut in_degree = match Vec::try_with_capacity(n) {
        Ok(v) => v,
        Err(cause) => {
            deques.drop_with_alloc_elems(alloc);
            global.drop_with(alloc);
            return Err(SchedError::AllocFailed(cause));
        }
    };
    for &deg in graph.initial_in_degrees() {
        if let Err(refused) = in_degree.try_push(AtomicU32::new(deg)) {
            deques.drop_with_alloc_elems(alloc);
            global.drop_with(alloc);
            in_degree.drop_with(alloc);
            return Err(SchedError::AllocFailed(refused.why));
        }
    }

    // Seed roots with LPT (heaviest-first) priority:
    // Sort roots descending by `weight_bytes`. Assign the top-`p` heaviest roots LAST onto each
    // worker's LIFO end so every worker starts immediately on a heaviest root, while pushing the
    // remaining roots in descending order beforehand so the FIFO steal end holds the next heaviest
    // roots for thieves!
    let mut roots = match Vec::try_with_capacity(n) {
        Ok(v) => v,
        Err(cause) => {
            deques.drop_with_alloc_elems(alloc);
            global.drop_with(alloc);
            in_degree.drop_with(alloc);
            return Err(SchedError::AllocFailed(cause));
        }
    };
    for (idx, &deg) in graph.initial_in_degrees().iter().enumerate() {
        if deg == 0 {
            let Ok(id_u32) = u32::try_from(idx) else {
                roots.drop_with(alloc);
                deques.drop_with_alloc_elems(alloc);
                global.drop_with(alloc);
                in_degree.drop_with(alloc);
                return Err(SchedError::TooManyNodes);
            };
            if let Err(refused) = roots.try_push(ActionId(id_u32)) {
                roots.drop_with(alloc);
                deques.drop_with_alloc_elems(alloc);
                global.drop_with(alloc);
                in_degree.drop_with(alloc);
                return Err(SchedError::AllocFailed(refused.why));
            }
        }
    }

    let nodes = graph.nodes();
    roots.as_mut_slice().sort_unstable_by(|&a, &b| {
        let wa = action_weight(nodes, a);
        let wb = action_weight(nodes, b);
        wb.cmp(&wa).then_with(|| a.0.cmp(&b.0))
    });

    let top_p = roots.len().min(p);
    // Reserve the last local slot for each worker's heaviest root. Otherwise a
    // full deque spills that root into the injector, behind all local work.
    let queues = deques.as_slice();
    let ordered = roots.as_slice();
    let local_limit = queues.first().map_or(0, |q| p.saturating_mul(q.capacity() - 1));
    let overflow = ordered.iter().skip(top_p).zip(queues.iter().cycle()).enumerate()
        .map(|(rank, (root, deque))| (root, (rank < local_limit).then_some(deque)));
    let heaviest = ordered.iter().take(top_p).zip(queues.iter().map(Some));
    for (&root, local) in overflow.chain(heaviest) {
        let pushed = match local {
            Some(deque) => deque.push(root),
            None => global.try_push(root),
        };
        if let Err(action) = pushed {
            roots.drop_with(alloc);
            deques.drop_with_alloc_elems(alloc);
            global.drop_with(alloc);
            in_degree.drop_with(alloc);
            return Err(SchedError::QueueFull(action));
        }
    }
    roots.drop_with(alloc);

    let mut slots = match Vec::try_with_capacity(p) {
        Ok(v) => v,
        Err(cause) => {
            deques.drop_with_alloc_elems(alloc);
            global.drop_with(alloc);
            in_degree.drop_with(alloc);
            return Err(SchedError::AllocFailed(cause));
        }
    };
    let entries_hint = (n / p).saturating_add(16).min(n.max(1));
    for w in 0..p {
        let Ok(w_u32) = u32::try_from(w) else {
            slots.drop_with_alloc_elems(alloc);
            deques.drop_with_alloc_elems(alloc);
            global.drop_with(alloc);
            in_degree.drop_with(alloc);
            return Err(SchedError::TooManyNodes);
        };
        let slab = match WorkerDeltaSlab::try_with_entries_capacity(w_u32, entries_hint) {
            Ok(slab) => slab,
            Err(err) => {
                slots.drop_with_alloc_elems(alloc);
                deques.drop_with_alloc_elems(alloc);
                global.drop_with(alloc);
                in_degree.drop_with(alloc);
                return Err(err);
            }
        };
        let slot = WorkerSlot {
            worker_id: w,
            slab,
            actions_executed: 0,
            local_lifo_hits: 0,
            steals: 0,
            failed_steals: 0,
            global_pops: 0,
            max_single_action_ns: 0,
            total_work_ns: 0,
            error: None,
        };
        if let Err(refused) = slots.try_push(slot) {
            refused.value.drop_with(alloc);
            slots.drop_with_alloc_elems(alloc);
            deques.drop_with_alloc_elems(alloc);
            global.drop_with(alloc);
            in_degree.drop_with(alloc);
            return Err(SchedError::AllocFailed(refused.why));
        }
    }

    let state = SharedState {
        deques,
        global,
        in_degree,
        remaining: CachePadded::new(AtomicU32::new(n_u32)),
        active_state: CachePadded::new(AtomicU64::new(0)),
        aborted: AtomicBool::new(false),
        planted_once: AtomicBool::new(false),
    };
    Ok((state, slots))
}

fn claim_next_action(
    worker_id: usize,
    p: usize,
    rng: &mut u64,
    state: &SharedState,
    nodes: &[ActionNode],
    slot: &mut WorkerSlot,
) -> Option<ActionId> {
    // 1. Hot path: pop own local LIFO deque (L1/L2 cache-warm producer -> consumer locality).
    if let Some(action) = state.deques.as_slice().get(worker_id)?.pop() {
        slot.local_lifo_hits = slot.local_lifo_hits.saturating_add(1);
        return Some(action);
    }

    // 2. Drain global overflow injector if any fan-out burst spilled out of a local deque.
    if let Some(action) = state.global.try_pop() {
        slot.global_pops = slot.global_pops.saturating_add(1);
        return Some(action);
    }

    // 3. Work-stealing from busy victims (power-of-two-choices heaviest-first + randomized scan).
    if p <= 1 {
        return None;
    }
    let action = try_steal_heaviest_first(
        worker_id,
        p,
        rng,
        state.deques.as_slice(),
        nodes,
        &mut slot.failed_steals,
    )?;
    slot.steals = slot.steals.saturating_add(1);
    Some(action)
}

fn try_steal_heaviest_first(
    worker_id: usize,
    p: usize,
    rng: &mut u64,
    deques: &[ChaseLevDeque],
    nodes: &[ActionNode],
    failed_steals: &mut u64,
) -> Option<ActionId> {
    let others = p.checked_sub(1)?;
    let first_victim = pick_other_worker(worker_id, p, rng)?;
    let best_victim = if others >= 2 {
        let second_victim = pick_other_worker(worker_id, p, rng)?;
        let w1 = deques.get(first_victim)?.peek_top_weight(nodes);
        let w2 = deques.get(second_victim)?.peek_top_weight(nodes);
        // Option orders an empty deque below every weight, including zero.
        if w2 > w1 {
            second_victim
        } else {
            first_victim
        }
    } else {
        first_victim
    };

    // Probe the heaviest choice first, then sweep remaining peers cyclically without repeating.
    let mut victim = best_victim;
    for _ in 0..others {
        let deque = deques.get(victim)?;
        match deque.steal() {
            Steal::Success(action) => return Some(action),
            Steal::Retry => {
                *failed_steals = failed_steals.saturating_add(1);
                // Immediate retry on contended non-empty victim once before moving on.
                match deque.steal() {
                    Steal::Success(action) => return Some(action),
                    Steal::Retry | Steal::Empty => {
                        *failed_steals = failed_steals.saturating_add(1);
                    }
                }
            }
            Steal::Empty => {
                *failed_steals = failed_steals.saturating_add(1);
            }
        }
        victim = (victim + 1) % p;
        if victim == worker_id {
            victim = (victim + 1) % p;
        }
    }
    None
}

#[inline]
fn pick_other_worker(worker_id: usize, p: usize, rng: &mut u64) -> Option<usize> {
    *rng = splitmix64(*rng);
    let Ok(span) = u64::try_from(p.checked_sub(1)?) else { return None };
    let Ok(pick) = usize::try_from(rng.checked_rem(span)?) else { return None };
    if pick >= worker_id { pick.checked_add(1) } else { Some(pick) }
}

fn push_local_or_global(worker_id: usize, action: ActionId, state: &SharedState) -> Result<(), SchedError> {
    state.deques.as_slice().get(worker_id).ok_or(SchedError::TooManyNodes)?.push(action)
        .or_else(|id| state.global.try_push(id))
        .map_err(SchedError::QueueFull)
}

/// Read-only shared execution context passed by reference to each worker step.
struct ExecCtx<'a, E, C, P> {
    graph: &'a ActionGraph,
    executor: &'a E,
    clock: &'a C,
    state: &'a SharedState,
    plant: P,
}

fn execute_and_wake<E, C, P>(
    worker_id: usize,
    action: ActionId,
    ctx: &ExecCtx<'_, E, C, P>,
    slot: &mut WorkerSlot,
    alloc: Alloc<'_>,
) -> Result<(), SchedError>
where
    E: ActionExecutor,
    C: Clock,
    P: Planted<SchedPlant>,
{
    let Ok(node_idx) = usize::try_from(action.0) else {
        return Err(SchedError::TooManyNodes);
    };
    let Some(&node) = ctx.graph.nodes().get(node_idx) else {
        return Err(SchedError::TooManyNodes);
    };

    let payload_size = |bytes: usize| {
        let Ok(size) = u32::try_from(bytes) else {
            return Err(SchedError::PayloadOverflow { action, bytes });
        };
        Ok(size)
    };
    let payload_offset = payload_size(slot.slab.payload_bytes.len())?;

    let t0 = ctx.clock.now_ns();
    let digest = ctx
        .executor
        .execute(worker_id, node, &mut slot.slab.payload_bytes, alloc)
        .map_err(|code| SchedError::ActionFailed { action, code })?;
    let duration_ns = ctx.clock.now_ns().saturating_sub(t0);

    let payload_end = payload_size(slot.slab.payload_bytes.len())?;
    let payload_len = payload_end.checked_sub(payload_offset)
        .ok_or(SchedError::PayloadOverflow { action, bytes: slot.slab.payload_bytes.len() })?;

    let entry = DeltaEntry {
        action,
        kind: node.kind,
        digest,
        payload: PayloadSlice { offset: payload_offset, len: payload_len },
        duration_ns,
    };
    let push_res = with alloc = alloc { slot.slab.entries.try_push(entry) };
    if let Err(refused) = push_res {
        return Err(SchedError::AllocFailed(refused.why));
    }

    slot.actions_executed = slot.actions_executed.saturating_add(1);
    slot.total_work_ns = slot.total_work_ns.saturating_add(duration_ns);
    slot.max_single_action_ns = slot.max_single_action_ns.max(duration_ns);

    // Lock-free CSR forward wake: publish ALL newly ready dependents BEFORE decrementing
    // `remaining` so idle workers never observe `remaining == 0` prematurely.
    for &dep in ctx.graph.dependents_of(action) {
        let Ok(dep_idx) = usize::try_from(dep.0) else {
            return Err(SchedError::TooManyNodes);
        };
        // MEMORY ORDERING: AcqRel ensures all producer delta writes happen-before the sole
        // worker observing `prev == 1` (transition 1 -> 0) pushes `dep` onto its LIFO deque.
        let degree = ctx.state.in_degree.as_slice().get(dep_idx).ok_or(SchedError::TooManyNodes)?;
        let prev = if ctx.plant.has(SchedPlant::DuplicateClaim) {
            // A repeated producer can visit a dependent that already reached zero.
            match degree.fetch_update(Ordering::AcqRel, Ordering::Acquire, |d| d.checked_sub(1)) {
                Ok(d) | Err(d) => d,
            }
        } else {
            degree.fetch_sub(1, Ordering::AcqRel)
        };
        if prev == 1 {
            if ctx.plant.has(SchedPlant::LostWake)
                && !ctx.state.planted_once.swap(true, Ordering::AcqRel)
            {
                continue;
            }
            push_local_or_global(worker_id, dep, ctx.state)?;
            if ctx.plant.has(SchedPlant::DuplicateClaim)
                && !ctx.state.planted_once.swap(true, Ordering::AcqRel)
            {
                push_local_or_global(worker_id, dep, ctx.state)?;
            }
        }
    }

    if ctx.plant.has(SchedPlant::DuplicateClaim) {
        // Saturating decrement prevents underflow to `u32::MAX` under planted `DuplicateClaim`.
        ctx.state
            .remaining
            .value
            .fetch_update(Ordering::AcqRel, Ordering::Acquire, |rem| Some(rem.saturating_sub(1)))
            .map_err(SchedError::RemainingUpdate)?;
    } else {
        // Direct atomic decrement instead of a `fetch_update` CAS loop on the shipped path
        // (single `ldaddal` instruction on AArch64 LSE / Apple Silicon).
        ctx.state.remaining.value.fetch_sub(1, Ordering::AcqRel);
    }
    Ok(())
}

/// O(1) read-only work probe used by idle workers while peers are active, avoiding O(P^2)
/// full-deque polling storms across P idle workers.
#[inline]
#[blaze::max_complexity(O(1))]
fn has_work_o1_probe(
    worker_id: usize,
    p: usize,
    probe_cursor: &mut usize,
    rng: &mut u64,
    state: &SharedState,
) -> bool {
    let busy = |id: usize| state.deques.as_slice().get(id).map_or(false, |q| !q.is_approx_empty());
    if busy(worker_id) || !state.global.is_approx_empty() {
        return true;
    }
    if p > 1 {
        let mut peer = *probe_cursor;
        if peer == worker_id {
            peer = (peer + 1) % p;
        }
        *probe_cursor = (peer + 1) % p;
        if busy(peer) {
            return true;
        }
        let Some(rand_peer) = pick_other_worker(worker_id, p, rng) else { return false };
        if rand_peer != peer && busy(rand_peer) {
            return true;
        }
    }
    false
}

#[blaze::max_complexity(O(N))]
fn all_queues_approx_empty(state: &SharedState) -> bool {
    if !state.global.is_approx_empty() {
        return false;
    }
    for deque in state.deques.as_slice() {
        if !deque.is_approx_empty() {
            return false;
        }
    }
    true
}

fn finish_run(
    state: SharedState,
    mut slots: Vec<WorkerSlot>,
    wall_ns: u64,
    workers: usize,
) -> Result<RunOutput, SchedError>
using alloc: Alloc<'_> {
    let mut first_error: Option<SchedError> = None;
    let mut actions_executed: u64 = 0;
    let mut local_lifo_hits: u64 = 0;
    let mut steals: u64 = 0;
    let mut failed_steals: u64 = 0;
    let mut global_pops: u64 = 0;
    let mut max_single_action_ns: u64 = 0;
    let mut total_work_ns: u64 = 0;

    for slot in slots.as_slice() {
        if first_error.is_none() {
            first_error = slot.error;
        }
        actions_executed = actions_executed.saturating_add(slot.actions_executed);
        local_lifo_hits = local_lifo_hits.saturating_add(slot.local_lifo_hits);
        steals = steals.saturating_add(slot.steals);
        failed_steals = failed_steals.saturating_add(slot.failed_steals);
        global_pops = global_pops.saturating_add(slot.global_pops);
        max_single_action_ns = max_single_action_ns.max(slot.max_single_action_ns);
        total_work_ns = total_work_ns.saturating_add(slot.total_work_ns);
    }

    // A host scope can catch a worker unwind. Never publish its partial result as success.
    let remaining = state.remaining.value.load(Ordering::Acquire);
    let aborted = state.aborted.load(Ordering::Acquire);
    state.drop_with(alloc);

    if let Some(err) = first_error {
        slots.drop_with_alloc_elems(alloc);
        return Err(err);
    }
    if aborted || remaining != 0 {
        slots.drop_with_alloc_elems(alloc);
        return Err(SchedError::Stalled { remaining, executed: actions_executed });
    }

    let mut slabs = match Vec::try_with_capacity(workers) {
        Ok(v) => v,
        Err(cause) => {
            slots.drop_with_alloc_elems(alloc);
            return Err(SchedError::AllocFailed(cause));
        }
    };
    for slot in slots.as_mut_slice() {
        let worker_id = slot.slab.worker_id;
        let taken = replace_linear(&mut slot.slab, WorkerDeltaSlab::new(worker_id));
        if let Err(refused) = slabs.try_push(taken) {
            refused.value.drop_with(alloc);
            slabs.drop_with_alloc_elems(alloc);
            slots.drop_with_alloc_elems(alloc);
            return Err(SchedError::AllocFailed(refused.why));
        }
    }
    slots.drop_with_alloc_elems(alloc);

    let deltas = FinalizedDeltas::finalize(slabs)?;
    let critical_path_ratio = if wall_ns == 0 {
        0.0
    } else {
        u64_to_f64(max_single_action_ns) / u64_to_f64(wall_ns)
    };
    let stats = SchedStats {
        actions_executed,
        local_lifo_hits,
        steals,
        failed_steals,
        global_pops,
        max_single_action_ns,
        total_work_ns,
        wall_ns,
        critical_path_ratio,
        delta_slabs_merged: deltas.slab_count(),
    };
    Ok(RunOutput { deltas, stats })
}

#[inline]
fn splitmix64(mut x: u64) -> u64 {
    x = x.wrapping_add(0x9E37_79B9_7F4A_7C15);
    x = (x ^ (x >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    x = (x ^ (x >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    x ^ (x >> 31)
}

#[inline]
pub(crate) fn u64_to_f64(v: u64) -> f64 {
    const TWO_POW_32: f64 = 4_294_967_296.0;
    let [a, b, c, d, e, f, g, h] = v.to_le_bytes();
    let hi = u32::from_le_bytes([e, f, g, h]);
    let lo = u32::from_le_bytes([a, b, c, d]);
    f64::from(hi) * TWO_POW_32 + f64::from(lo)
}

#[cfg(test)]
mod tests {
    use ::alloc::format;
    use ::alloc::string::String as StdString;
    use ::alloc::vec::Vec as StdVec;
    use core::fmt;
    use std::thread;
    use std::time::Instant;

    use blaze_drive::key;
    use blaze_own::testing::heap;
    use blaze_sim::{Broken, Config as SimConfig, Tape, check, controls};

    use super::{
        ActionExecutor, ActionFailCode, ActionGraph, ActionGraphBuilder, ActionId, ActionKind, ActionNode,
        ActionScheduler, Alloc, AtomicBool, AtomicU32, AtomicU64, BridgePlan, ChaseLevDeque, Clock,
        DeltaEntry, DropWith, FinalizedDeltas, Ordering, ParallelScope, PayloadSlice, ResultDigest,
        SchedConfig, SchedError, SchedPlant, SharedAlloc, Steal, Vec, WorkerDeltaSlab, WorkerPicker,
        YieldPolicy, ZeroClock, hint, init_run_state,
    };
    use crate::test_support::Require;

    struct StdThreadScope;

    impl ParallelScope for StdThreadScope {
        fn run_workers<#[blaze::linear] S, F>(&self, slots: &mut [S], worker_fn: F)
        where
            S: Send,
            F: Fn(usize, &mut S) + Sync,
        {
            thread::scope(|s| {
                for (worker_id, slot) in slots.iter_mut().enumerate() {
                    let f = &worker_fn;
                    s.spawn(move || f(worker_id, slot));
                }
            });
        }
    }

    struct StdYield;

    impl YieldPolicy for StdYield {
        fn yield_now(&self) {
            thread::yield_now();
        }
    }

    struct MonotonicClock {
        origin: Instant,
    }

    impl MonotonicClock {
        fn new() -> Self {
            Self { origin: Instant::now() }
        }
    }

    impl Clock for MonotonicClock {
        fn now_ns(&self) -> u64 {
            u64::try_from(self.origin.elapsed().as_nanos()).unwrap_or(u64::MAX)
        }
    }

    fn shared_alloc() -> SharedAlloc<'static> {
        heap().shared()
    }

    fn action_digest(kind: ActionKind, item_idx: u32) -> ResultDigest {
        let mut buf = [0u8; 8];
        buf[0] = u8::try_from(kind.index()).require("kind index fits u8");
        buf[4..8].copy_from_slice(&item_idx.to_le_bytes());
        key::digest("action_sched_test_digest", &buf)
    }

    /// Builds an identical 1,000-action DAG (200 items x 5 stages: OutlineChunk -> ResolveItem ->
    /// CheckHead -> CheckBody -> EmitCode + cross-item CheckHead -> CheckBody edges), either
    /// tagged as 1 mega-crate/mega-file (`partition_count == 1`) or 20 small crates/files
    /// (`partition_count == 20`). Payload tag encodes `(partition_id << 32) | item_idx`.
    fn build_1000_item_dag(partition_count: u32, alloc: Alloc<'_>) -> ActionGraph {
        with alloc = alloc {
            let mut b = ActionGraphBuilder::new();
            let items: u32 = 200;
            let mut outlines = StdVec::with_capacity(usize::try_from(items).require("fits"));
            let mut heads = StdVec::with_capacity(usize::try_from(items).require("fits"));
            let mut bodies = StdVec::with_capacity(usize::try_from(items).require("fits"));

            for i in 0..items {
                let partition = i % partition_count;
                let tag = (u64::from(partition) << 32) | u64::from(i);
                let weight = 512u32.saturating_add((i.wrapping_mul(97)) % 8192);
                let o = b.add_action(ActionKind::OutlineChunk, weight, tag).require("o");
                let r = b.add_action(ActionKind::ResolveItem, weight / 2 + 1, tag).require("r");
                let h = b.add_action(ActionKind::CheckHead, weight / 2 + 1, tag).require("h");
                let bd = b.add_action(ActionKind::CheckBody, weight, tag).require("bd");
                let em = b.add_action(ActionKind::EmitCode, weight * 2, tag).require("em");
                b.add_dep(o, r).require("o->r");
                b.add_dep(r, h).require("r->h");
                b.add_dep(h, bd).require("h->bd");
                b.add_dep(bd, em).require("bd->em");
                outlines.push(o);
                heads.push(h);
                bodies.push(bd);
            }

            // Cross-item dependencies (item i's body depends on item (i - 1)'s head and
            // item (i / 2)'s head) plus a fan-out root edge from outline 0 to force stealing!
            for i in 1..usize::try_from(items).require("fits") {
                b.add_dep(heads[i - 1], bodies[i]).require("cross head->body");
                if i >= 2 {
                    b.add_dep(heads[i / 2], bodies[i]).require("tree head->body");
                }
                // Concentrate wake fan-out on outline 0 so worker 0 pushes a burst and idle
                // peers deterministically steal from its deque.
                if i < 64 {
                    b.add_dep(outlines[0], outlines[i]).require("burst root");
                }
            }
            b.build().require("valid 1000-action DAG")
        }
    }

    struct PartitionInvariantExecutor {
        seen_counts: StdVec<AtomicU32>,
    }

    impl PartitionInvariantExecutor {
        fn new(n: usize) -> Self {
            let mut seen_counts = StdVec::with_capacity(n);
            for _ in 0..n {
                seen_counts.push(AtomicU32::new(0));
            }
            Self { seen_counts }
        }
    }

    impl ActionExecutor for PartitionInvariantExecutor {
        fn execute(
            &self,
            _worker_id: usize,
            node: ActionNode,
            payload_out: &mut Vec<u8>,
            alloc: Alloc<'_>,
        ) -> Result<ResultDigest, ActionFailCode> {
            let idx = usize::try_from(node.id.0).require("fits");
            self.seen_counts[idx].fetch_add(1, Ordering::AcqRel);
            // Semantic identity depends ONLY on `(kind, item_idx)` (low 32 bits of tag),
            // never on which crate/file partition hosted the item!
            let item_idx = u32::try_from(node.payload_tag & 0xFFFF_FFFF).require("masked u32");
            let digest = action_digest(node.kind, item_idx);
            // Small deterministic spin so multi-threaded peers overlap and steal work reliably.
            let mut acc = u64::from(item_idx).wrapping_mul(0x9E37_79B9_7F4A_7C15);
            for _ in 0..128 {
                acc = acc.wrapping_mul(6364136223846793005).wrapping_add(1);
                hint::black_box(acc);
            }
            with alloc = alloc {
                payload_out.try_extend_from_slice(&digest.0[..8])
            }
            .map_err(ActionFailCode::Allocation)?;
            Ok(digest)
        }
    }

    #[test]
    fn partition_invariance_1000_item_dag_mega_vs_20_small_crates() {
        let shared = shared_alloc();
        let alloc = shared.local();
        let workers = 4usize;

        let mega_graph = build_1000_item_dag(1, alloc);
        let split_graph = build_1000_item_dag(20, alloc);
        assert_eq!(mega_graph.len(), 1000);
        assert_eq!(split_graph.len(), 1000);

        let mega_exec = PartitionInvariantExecutor::new(1000);
        let split_exec = PartitionInvariantExecutor::new(1000);
        let clock = MonotonicClock::new();
        let cfg = SchedConfig::new(workers);

        let mega_out = match ActionScheduler::execute(
            &mega_graph,
            &mega_exec,
            &StdThreadScope,
            &clock,
            &StdYield,
            cfg,
            shared,
        ) {
            Ok(out) => out,
            Err(_) => panic!("mega-crate run must succeed"),
        };

        let split_out = match ActionScheduler::execute(
            &split_graph,
            &split_exec,
            &StdThreadScope,
            &clock,
            &StdYield,
            cfg,
            shared,
        ) {
            Ok(out) => out,
            Err(_) => panic!("20-crate run must succeed"),
        };

        // Causal assertions on both partitionings.
        for (label, out, exec) in [
            ("mega-crate", &mega_out, &mega_exec),
            ("20-small-crates", &split_out, &split_exec),
        ] {
            assert_eq!(out.stats.actions_executed, 1000, "{label}: exact execution count");
            assert_eq!(out.deltas.total_entries(), 1000, "{label}: exact delta count");
            assert_eq!(
                out.stats.delta_slabs_merged, workers,
                "{label}: O(p) slab merge must equal num_workers"
            );
            assert_eq!(out.deltas.slab_count(), workers);
            assert!(out.stats.local_lifo_hits > 0, "{label}: must hit local LIFO fast path");
            assert!(out.stats.steals > 0, "{label}: idle workers must steal work");
            for (i, c) in exec.seen_counts.iter().enumerate() {
                assert_eq!(
                    c.load(Ordering::Acquire),
                    1,
                    "{label}: action {i} must execute strictly once (zero lost wakes / zero duplicates)"
                );
            }
        }

        // Exact byte-for-byte Partition Invariance across ActionId-ordered delta outputs!
        let mega_idx = with alloc = alloc {
            mega_out.deltas.build_action_index(1000)
        };
        let split_idx = with alloc = alloc {
            split_out.deltas.build_action_index(1000)
        };
        let Ok(mega_idx) = mega_idx else {
            mega_out.drop_with(alloc);
            split_out.drop_with(alloc);
            mega_graph.drop_with(alloc);
            split_graph.drop_with(alloc);
            if let Ok(idx) = split_idx {
                idx.drop_with(alloc);
            }
            panic!("mega action index build must succeed");
        };
        let Ok(split_idx) = split_idx else {
            mega_idx.drop_with(alloc);
            mega_out.drop_with(alloc);
            split_out.drop_with(alloc);
            mega_graph.drop_with(alloc);
            split_graph.drop_with(alloc);
            panic!("split action index build must succeed");
        };
        for id in 0..1000usize {
            let m_ref = mega_idx[id].require("mega action indexed");
            let s_ref = split_idx[id].require("split action indexed");
            let m_entry = mega_out.deltas.entry_by_ref(m_ref).require("mega entry");
            let s_entry = split_out.deltas.entry_by_ref(s_ref).require("split entry");
            assert_eq!(m_entry.action, s_entry.action);
            assert_eq!(m_entry.kind.index(), s_entry.kind.index());
            assert_eq!(m_entry.digest, s_entry.digest, "action {id} digest must be partition-invariant");
            let m_bytes = mega_out
                .deltas
                .payload_of(usize::try_from(m_ref.worker_id).require("fits"), m_entry.payload)
                .require("mega payload");
            let s_bytes = split_out
                .deltas
                .payload_of(usize::try_from(s_ref.worker_id).require("fits"), s_entry.payload)
                .require("split payload");
            assert_eq!(m_bytes, s_bytes, "action {id} payload bytes must be partition-invariant");
        }

        mega_idx.drop_with(alloc);
        split_idx.drop_with(alloc);
        mega_out.drop_with(alloc);
        split_out.drop_with(alloc);
        mega_graph.drop_with(alloc);
        split_graph.drop_with(alloc);
    }

    struct BarrierlessStreamingExecutor {
        fast_emit_done: AtomicU32,
        slow_outline_done: AtomicBool,
        fast_beat_slow: AtomicU32,
    }

    impl ActionExecutor for BarrierlessStreamingExecutor {
        fn execute(
            &self,
            _worker_id: usize,
            node: ActionNode,
            payload_out: &mut Vec<u8>,
            alloc: Alloc<'_>,
        ) -> Result<ResultDigest, ActionFailCode> {
            let chain = node.payload_tag;
            if chain == 0 && node.kind == ActionKind::OutlineChunk {
                // Slow head: wait (bounded) until all 7 fast chains completely finish `EmitCode`!
                // If any global phase barrier existed, this would hit the bound and fail.
                let mut yields: u32 = 0;
                while self.fast_emit_done.load(Ordering::Acquire) < 7 && yields < 5_000_000 {
                    yields += 1;
                    thread::yield_now();
                }
                self.slow_outline_done.store(true, Ordering::Release);
            } else if chain != 0 && node.kind == ActionKind::EmitCode {
                if !self.slow_outline_done.load(Ordering::Acquire) {
                    self.fast_beat_slow.fetch_add(1, Ordering::AcqRel);
                }
                self.fast_emit_done.fetch_add(1, Ordering::AcqRel);
            }

            let digest = action_digest(node.kind, u32::try_from(chain).require("small chain"));
            with alloc = alloc {
                payload_out.try_extend_from_slice(&digest.0[..4])
            }
            .map_err(ActionFailCode::Allocation)?;
            Ok(digest)
        }
    }

    #[test]
    fn barrierless_streaming_8_chains_with_slow_head() {
        let shared = shared_alloc();
        let alloc = shared.local();

        let graph = with alloc = alloc {
            let mut plan = BridgePlan::new();
            for chain in 0u64..8 {
                let w = if chain == 0 { 100_000 } else { 1_000 };
                let o = plan.add_outline_chunk(chain, w).require("o");
                let r = plan.add_resolve_item(chain, o, w).require("r");
                let h = plan.add_check_head(chain, r, w).require("h");
                let b = plan.add_check_body(chain, h, w).require("b");
                let l = plan.add_lower_air(chain, b, w).require("l");
                let _e = plan.add_emit_code(chain, l, w).require("e");
            }
            plan.into_graph().require("valid 8-chain graph")
        };
        assert_eq!(graph.len(), 48);

        let exec = BarrierlessStreamingExecutor {
            fast_emit_done: AtomicU32::new(0),
            slow_outline_done: AtomicBool::new(false),
            fast_beat_slow: AtomicU32::new(0),
        };
        let clock = MonotonicClock::new();
        let out = match ActionScheduler::execute(
            &graph,
            &exec,
            &StdThreadScope,
            &clock,
            &StdYield,
            SchedConfig::new(4),
            shared,
        ) {
            Ok(out) => out,
            Err(_) => panic!("8-chain streaming run must succeed"),
        };

        assert_eq!(out.stats.actions_executed, 48);
        assert_eq!(
            exec.fast_beat_slow.load(Ordering::Acquire),
            7,
            "all 7 fast chains must complete OutlineChunk->ResolveItem->CheckHead->CheckBody->LowerAir->EmitCode BEFORE chain 0 finishes OutlineChunk"
        );
        assert_eq!(out.stats.delta_slabs_merged, 4);

        out.drop_with(alloc);
        graph.drop_with(alloc);
    }

    #[test]
    fn aarch64_chase_lev_deque_multithreaded_owner_pop_vs_thief_steal_stress() {
        const TOTAL_ITEMS: u32 = 10_000;
        const THIEVES: usize = 4;

        let shared = shared_alloc();
        let alloc = shared.local();
        let deque = with alloc = alloc {
            ChaseLevDeque::try_with_capacity(64)
        };
        let Ok(deque) = deque else {
            panic!("deque allocation must succeed");
        };

        let mut claims = StdVec::with_capacity(usize::try_from(TOTAL_ITEMS).require("fits"));
        for _ in 0..TOTAL_ITEMS {
            claims.push(AtomicU32::new(0));
        }
        let owner_done = AtomicBool::new(false);
        let owner_pops = AtomicU64::new(0);
        let thief_steals = AtomicU64::new(0);

        // The scope joins thieves even if spawning or the owner loop unwinds.
        struct OwnerDone<'a>(&'a AtomicBool);
        impl Drop for OwnerDone<'_> {
            fn drop(&mut self) {
                self.0.store(true, Ordering::Release);
            }
        }

        thread::scope(|s| {
            let _done = OwnerDone(&owner_done);
            // Guarantee both paths even if the owner runs uninterrupted.
            deque.push(ActionId(0)).require("initial slot");
            assert_eq!(deque.pop(), Some(ActionId(0)));
            claims[0].fetch_add(1, Ordering::AcqRel);
            owner_pops.fetch_add(1, Ordering::Relaxed);

            // Spawn 4 thief threads hammering `steal()` concurrently on AArch64.
            for _ in 0..THIEVES {
                s.spawn(|| {
                    loop {
                        match deque.steal() {
                            Steal::Success(id) => {
                                let idx = usize::try_from(id.0).require("fits");
                                claims[idx].fetch_add(1, Ordering::AcqRel);
                                thief_steals.fetch_add(1, Ordering::Relaxed);
                            }
                            Steal::Retry => {
                                hint::spin_loop();
                            }
                            Steal::Empty => {
                                if owner_done.load(Ordering::Acquire) && deque.is_approx_empty() {
                                    match deque.steal() {
                                        Steal::Success(id) => {
                                            let idx = usize::try_from(id.0).require("fits");
                                            claims[idx].fetch_add(1, Ordering::AcqRel);
                                            thief_steals.fetch_add(1, Ordering::Relaxed);
                                            continue;
                                        }
                                        Steal::Retry => continue,
                                        Steal::Empty => break,
                                    }
                                }
                                thread::yield_now();
                            }
                        }
                    }
                });
            }

            // Owner pushes small bursts of 1..=3 items and pops aggressively to maximize
            // single-element `t == b` contention against the 4 thieves!
            let mut next: u32 = 1;
            while next < TOTAL_ITEMS - 1 {
                let burst = 1 + (next % 3);
                for _ in 0..burst {
                    if next >= TOTAL_ITEMS - 1 {
                        break;
                    }
                    let id = ActionId(next);
                    while deque.push(id).is_err() {
                        if let Some(popped) = deque.pop() {
                            let idx = usize::try_from(popped.0).require("fits");
                            claims[idx].fetch_add(1, Ordering::AcqRel);
                            owner_pops.fetch_add(1, Ordering::Relaxed);
                        } else {
                            thread::yield_now();
                        }
                    }
                    next += 1;
                }
                if let Some(popped) = deque.pop() {
                    let idx = usize::try_from(popped.0).require("fits");
                    claims[idx].fetch_add(1, Ordering::AcqRel);
                    owner_pops.fetch_add(1, Ordering::Relaxed);
                }
            }
            while let Some(popped) = deque.pop() {
                let idx = usize::try_from(popped.0).require("fits");
                claims[idx].fetch_add(1, Ordering::AcqRel);
                owner_pops.fetch_add(1, Ordering::Relaxed);
            }
            // Only thieves can claim this item, published before OwnerDone's release.
            deque.push(ActionId(TOTAL_ITEMS - 1)).require("drained deque");
        });

        for (i, claim) in claims.iter().enumerate() {
            let count = claim.load(Ordering::Acquire);
            assert_eq!(
                count, 1,
                "AArch64 Chase-Lev invariant violated at item {i}: claimed {count} times"
            );
        }
        assert!(owner_pops.load(Ordering::Relaxed) > 0, "owner must pop items");
        assert!(thief_steals.load(Ordering::Relaxed) > 0, "thieves must steal items");

        deque.drop_with(alloc);
    }

    #[derive(Clone, PartialEq, Eq, Debug)]
    enum SchedBroken {
        LostWake { text: StdString },
        DuplicateClaim { text: StdString },
        OrderViolation { text: StdString },
        DigestMismatch { text: StdString },
    }

    impl fmt::Display for SchedBroken {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            match self {
                SchedBroken::LostWake { text } => write!(f, "lost wake: {text}"),
                SchedBroken::DuplicateClaim { text } => write!(f, "duplicate claim: {text}"),
                SchedBroken::OrderViolation { text } => write!(f, "order violation: {text}"),
                SchedBroken::DigestMismatch { text } => write!(f, "digest mismatch: {text}"),
            }
        }
    }

    blaze_sim::plants! {
        enum SchedSimPlant breaks SchedBroken {
            None,
            LostWake => SchedBroken::LostWake { .. },
            DuplicateClaim => SchedBroken::DuplicateClaim { .. },
        }
    }

    impl SchedSimPlant {
        fn core(self) -> SchedPlant {
            match self {
                SchedSimPlant::None => SchedPlant::None,
                SchedSimPlant::LostWake => SchedPlant::LostWake,
                SchedSimPlant::DuplicateClaim => SchedPlant::DuplicateClaim,
            }
        }
    }

    struct TapeWorkerPicker<'t> {
        tape: &'t Tape,
    }

    impl WorkerPicker for TapeWorkerPicker<'_> {
        fn pick_worker(&mut self, num_workers: usize) -> usize {
            self.tape.index(num_workers, "adversarial worker step")
        }
    }

    struct SimDagExecutor {
        order_seq: AtomicU32,
        exec_order: StdVec<AtomicU32>,
        exec_count: StdVec<AtomicU32>,
    }

    impl SimDagExecutor {
        fn new(n: usize) -> Self {
            let mut exec_order = StdVec::with_capacity(n);
            let mut exec_count = StdVec::with_capacity(n);
            for _ in 0..n {
                exec_order.push(AtomicU32::new(0));
                exec_count.push(AtomicU32::new(0));
            }
            Self { order_seq: AtomicU32::new(1), exec_order, exec_count }
        }
    }

    impl ActionExecutor for SimDagExecutor {
        fn execute(
            &self,
            _worker_id: usize,
            node: ActionNode,
            payload_out: &mut Vec<u8>,
            alloc: Alloc<'_>,
        ) -> Result<ResultDigest, ActionFailCode> {
            let idx = usize::try_from(node.id.0).require("fits");
            let seq = self.order_seq.fetch_add(1, Ordering::AcqRel);
            self.exec_order[idx].store(seq, Ordering::Release);
            self.exec_count[idx].fetch_add(1, Ordering::AcqRel);
            let digest = action_digest(node.kind, node.id.0);
            with alloc = alloc {
                payload_out.try_extend_from_slice(&digest.0[..4])
            }
            .map_err(ActionFailCode::Allocation)?;
            Ok(digest)
        }
    }

    const ALL_KINDS: [ActionKind; ActionKind::COUNT] = [
        ActionKind::OutlineChunk,
        ActionKind::ResolveItem,
        ActionKind::CheckHead,
        ActionKind::CheckBody,
        ActionKind::LowerAir,
        ActionKind::EmitCode,
    ];

    fn run_sim_case(tape: &Tape, plant: SchedSimPlant) -> Result<(), Broken<SchedBroken>> {
        let shared = shared_alloc();
        let alloc = shared.local();

        // Draw small-to-medium random DAGs (at least 4 nodes with >= 1 edge so every planted
        // control always triggers a `1 -> 0` wake transition).
        let n_u64 = 4 + tape.below(24, "action count");
        let n = usize::try_from(n_u64).require("small");
        let workers = 1 + tape.index(5, "workers");
        // Tiny hostile deque capacities (2 or 4) force GlobalInjector spilling every seed!
        let deque_cap = if tape.coin("tiny hostile deque cap") { 2 } else { 4 };
        let seed = tape.below(1 << 24, "steal rng seed");

        let graph = with alloc = alloc {
            let mut b = ActionGraphBuilder::new();
            for i in 0..n {
                let kind = ALL_KINDS[tape.index(ALL_KINDS.len(), "action kind")];
                let weight = u32::try_from(1 + tape.below(4096, "weight")).require("small");
                b.add_action(kind, weight, u64::try_from(i).require("fits"))
                    .require("add_action");
            }
            // Guarantee at least one forward edge 0 -> 1 so planted controls always fire.
            b.add_dep(ActionId(0), ActionId(1)).require("guaranteed edge");
            // Add random forward edges `u < v` (guaranteed acyclic).
            for v in 1..n {
                let fan_in = tape.index(3.min(v) + 1, "fan-in");
                for _ in 0..fan_in {
                    let u = tape.index(v, "producer");
                    let pu = ActionId(u32::try_from(u).require("fits"));
                    let cv = ActionId(u32::try_from(v).require("fits"));
                    b.add_dep(pu, cv).require("add_dep");
                }
            }
            b.build().require("acyclic graph")
        };

        let cfg = SchedConfig { workers, deque_capacity: deque_cap, seed, max_idle_rounds: 64 };
        let exec = SimDagExecutor::new(n);
        let mut picker = TapeWorkerPicker { tape };

        let res = ActionScheduler::execute_interleaved(
            &graph,
            &exec,
            &ZeroClock,
            &mut picker,
            cfg,
            shared,
            plant.core(),
        );

        let out = match res {
            Ok(out) => out,
            Err(SchedError::Stalled { remaining, executed }) => {
                graph.drop_with(alloc);
                return Err(Broken::Oracle(SchedBroken::LostWake {
                    text: format!("stalled with {remaining} remaining after {executed} executed"),
                }));
            }
            Err(_) => {
                graph.drop_with(alloc);
                return Err(Broken::Harness(StdString::from("unexpected scheduler error")));
            }
        };

        // 1. Check duplicate claims across ALL actions first (before missing checks) so planted
        //    `DuplicateClaim` always reports `SchedBroken::DuplicateClaim` even if the extra run
        //    decremented `remaining` to 0 before another action ran.
        for i in 0..n {
            let count = exec.exec_count[i].load(Ordering::Acquire);
            if count > 1 {
                out.drop_with(alloc);
                graph.drop_with(alloc);
                return Err(Broken::Oracle(SchedBroken::DuplicateClaim {
                    text: format!("action {i} executed {count} times"),
                }));
            }
        }
        for i in 0..n {
            let count = exec.exec_count[i].load(Ordering::Acquire);
            if count == 0 {
                out.drop_with(alloc);
                graph.drop_with(alloc);
                return Err(Broken::Oracle(SchedBroken::LostWake {
                    text: format!("action {i} was never executed"),
                }));
            }
        }

        // 2. Causal topological order: every producer finished strictly before every consumer.
        for u in 0..n {
            let u_seq = exec.exec_order[u].load(Ordering::Acquire);
            let u_id = ActionId(u32::try_from(u).require("fits"));
            for &dep in graph.dependents_of(u_id) {
                let v = usize::try_from(dep.0).require("fits");
                let v_seq = exec.exec_order[v].load(Ordering::Acquire);
                if u_seq >= v_seq {
                    out.drop_with(alloc);
                    graph.drop_with(alloc);
                    return Err(Broken::Oracle(SchedBroken::OrderViolation {
                        text: format!("producer {u} (seq {u_seq}) ran after consumer {v} (seq {v_seq})"),
                    }));
                }
            }
        }

        // 3. Exact delta count, O(p) slabs, and deterministic digests.
        if out.stats.delta_slabs_merged != workers || out.deltas.total_entries() != n {
            let got = out.deltas.total_entries();
            let slabs = out.stats.delta_slabs_merged;
            out.drop_with(alloc);
            graph.drop_with(alloc);
            return Err(Broken::Oracle(SchedBroken::DuplicateClaim {
                text: format!("expected {n} entries across {workers} slabs, got {got} across {slabs}"),
            }));
        }

        let index = with alloc = alloc { out.deltas.build_action_index(n) };
        let Ok(index) = index else {
            out.drop_with(alloc);
            graph.drop_with(alloc);
            return Err(Broken::Harness(StdString::from("index allocation failed")));
        };
        for i in 0..n {
            let Some(dref) = index[i] else {
                index.drop_with(alloc);
                out.drop_with(alloc);
                graph.drop_with(alloc);
                return Err(Broken::Oracle(SchedBroken::LostWake {
                    text: format!("action {i} missing from finalized delta index"),
                }));
            };
            let entry = out.deltas.entry_by_ref(dref).require("valid delta ref");
            let expected = action_digest(graph.nodes()[i].kind, u32::try_from(i).require("fits"));
            if entry.digest != expected {
                index.drop_with(alloc);
                out.drop_with(alloc);
                graph.drop_with(alloc);
                return Err(Broken::Oracle(SchedBroken::DigestMismatch {
                    text: format!("action {i} digest diverged from deterministic oracle"),
                }));
            }
        }

        index.drop_with(alloc);
        out.drop_with(alloc);
        graph.drop_with(alloc);
        Ok(())
    }

    #[test]
    fn blaze_sim_adversarial_interleaving_zero_lost_wakes_zero_duplicates() {
        check(SimConfig::cases(128), |tape| run_sim_case(tape, SchedSimPlant::None));
    }

    #[test]
    fn blaze_sim_planted_controls_catch_lost_wake_and_duplicate_claim() {
        controls(SimConfig::cases(64), |tape, plant: SchedSimPlant| run_sim_case(tape, plant));
    }

    #[test]
    fn overflow_preserves_heaviest_roots_and_id_ties() {
        let alloc = shared_alloc().local();
        with alloc = alloc {
            let mut builder = ActionGraphBuilder::new();
            for weight in [3, 9, 9, 1, 2, 4] {
                builder.add_action(ActionKind::OutlineChunk, weight, 0).require("root");
            }
            let graph = builder.build().require("roots");
            let cfg = SchedConfig { deque_capacity: 2, ..SchedConfig::new(2) };
            let (state, slots) = init_run_state(&graph, cfg).require("queues");
            for (deque, (first, second)) in state.deques.as_slice().iter().zip([(1, 5), (2, 0)]) {
                assert_eq!(deque.pop(), Some(ActionId(first)));
                assert_eq!(deque.pop(), Some(ActionId(second)));
            }
            assert_eq!(state.global.try_pop(), Some(ActionId(4)));
            assert_eq!(state.global.try_pop(), Some(ActionId(3)));
            assert_eq!(state.global.try_pop(), None);
            slots.drop_with_alloc_elems(alloc);
            state.drop_with(alloc);
            graph.drop_with(alloc);
        }
    }

    #[test]
    fn refused_bridge_edge_leaves_no_runnable_action() {
        let alloc = shared_alloc().local();
        with alloc = alloc {
            let mut plan = BridgePlan::new();
            assert_eq!(plan.add_resolve_item(1, ActionId(0), 1), Err(SchedError::SelfLoop { action: ActionId(0) }));
            let outline = plan.add_outline_chunk(2, 1).require("outline");
            assert_eq!(outline, ActionId(0));
            let graph = plan.into_graph().require("recovered plan");
            assert_eq!(graph.len(), 1);
            graph.drop_with(alloc);
        }
    }

    #[test]
    fn delta_index_refuses_truncation_and_duplicate_claims() {
        let alloc = shared_alloc().local();
        with alloc = alloc {
            let mut slab = WorkerDeltaSlab::new(0);
            let entry = DeltaEntry {
                action: ActionId(1),
                kind: ActionKind::OutlineChunk,
                digest: action_digest(ActionKind::OutlineChunk, 1),
                payload: PayloadSlice { offset: 0, len: 0 },
                duration_ns: 0,
            };
            assert!(slab.entries.try_push(entry).is_ok());
            assert!(slab.entries.try_push(entry).is_ok());
            let mut slabs = Vec::new();
            if let Err(refused) = slabs.try_push(slab) {
                refused.value.drop_with(alloc);
                slabs.drop_with_alloc_elems(alloc);
                panic!("slab allocation failed");
            }
            let deltas = FinalizedDeltas::finalize(slabs).require("slabs");
            for (count, expected) in [
                (1, SchedError::InvalidDelta { action: ActionId(1), action_count: 1 }),
                (2, SchedError::DuplicateDelta { action: ActionId(1) }),
            ] {
                match deltas.build_action_index(count) {
                    Err(error) => assert_eq!(error, expected),
                    Ok(index) => {
                        index.drop_with(alloc);
                        deltas.drop_with(alloc);
                        panic!("malformed deltas indexed");
                    }
                }
            }
            deltas.drop_with(alloc);
        }
    }

    #[test]
    fn graph_builder_rejects_self_loop_and_cycle_by_construction() {
        let alloc = shared_alloc().local();

        let self_loop_res = with alloc = alloc {
            let mut b = ActionGraphBuilder::new();
            let a = b.add_action(ActionKind::OutlineChunk, 64, 0).require("a");
            let res = b.add_dep(a, a);
            b.drop_with(alloc);
            res
        };
        assert!(matches!(self_loop_res, Err(SchedError::SelfLoop { action }) if action == ActionId(0)));

        let cycle_res = with alloc = alloc {
            let mut b = ActionGraphBuilder::new();
            let a = b.add_action(ActionKind::OutlineChunk, 64, 0).require("a");
            let c = b.add_action(ActionKind::ResolveItem, 64, 1).require("c");
            let d = b.add_action(ActionKind::CheckHead, 64, 2).require("d");
            b.add_dep(a, c).require("a->c");
            b.add_dep(c, d).require("c->d");
            b.add_dep(d, a).require("d->a");
            b.build()
        };
        match cycle_res {
            Ok(graph) => {
                graph.drop_with(alloc);
                panic!("cyclic graph must be rejected at build time");
            }
            Err(SchedError::CycleDetected { remaining_nodes }) => {
                assert_eq!(remaining_nodes, 3);
            }
            Err(_) => panic!("expected CycleDetected"),
        }
    }
}
