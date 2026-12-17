//! In-process Tier-0 dispatch policy, lock-free slot state machine, and persistent-store
//! background promotion adapter (`BackgroundPromoteService`).
//!
//! Replaces Blaze's synchronous 1-at-a-time blocking Unix-socket `Up::Need` path for cold
//! functions with a 1-process HotSpot + persistent content-addressed store runtime:
//!
//! 1. **Cold 1-shot functions execute immediately in-process at Tier-0 (`0` blocking IPC, `0`
//!    native compile wait):** `on_cold_call` increments the slot's hit counter and dispatches
//!    straight into the Tier-0 interpreter (`Tier0Interpreter`).
//! 2. **Non-blocking hotness promotion (`ShmPromoteRing`):** only when a slot reaches
//!    `HOT_PROMOTE_THRESHOLD` (default `64`) or a loop backedge reaches `OSR_BACKEDGE_THRESHOLD`
//!    (default `256`) does the runtime claim the pending bit and push a non-blocking
//!    [`PromoteReq`] into [`ShmPromoteRing`]. Callers keep running immediately in Tier-0 with zero
//!    stalls — even if the promotion ring is full.
//! 3. **Persistent `~/.blaze/store` lookup + atomic `Release`/`Acquire` OSR slot swap:**
//!    [`BackgroundPromoteService`] pops requests on background cores, checks `~/.blaze/store`
//!    (`PersistentCodeStore`) for an existing `CodeRecord` first (instant cross-process reuse),
//!    compiles only on cache misses, commits the `CodeRecord` once, and posts [`PromoteDone`].
//!    Foreground draining patches `slot_words[slot_idx]` with `Ordering::Release`, so subsequent
//!    calls observe the native address via 1 `Ordering::Acquire` load and jump directly to native
//!    machine code.

use core::fmt;
use core::sync::atomic::{AtomicU32, AtomicU64, AtomicUsize, Ordering};

use blaze_own::{SharedAlloc, cap::Vec};

use crate::shm_jit_ring::{
    DonePushStatus, DrainReport, EnqueueStatus, PromoteDone, PromoteKind, PromoteReq,
    ShmPromoteRing, ShmRingConfig, ShmRingError,
};

/// Default function call count before enqueuing non-blocking background native promotion.
pub const HOT_PROMOTE_THRESHOLD: u32 = 64;

/// Default loop backedge count before enqueuing non-blocking OSR native promotion.
pub const OSR_BACKEDGE_THRESHOLD: u32 = 256;

/// Default upper bound on ready completions drained per foreground dispatch check (Rule 18).
pub const DEFAULT_DRAIN_BATCH_LIMIT: usize = 64;

/// Typed per-slot runtime state in the 2040 1-process JIT runtime.
///
/// A pending claim marks `Promoting` until native publication. Failed enqueue or worker
/// failure releases the claim and returns the slot to `ColdTier0` for a later retry.
pub enum SlotRuntimeState {
    /// Cold function executing in-process via the Tier-0 interpreter (`0` blocking IPC).
    ColdTier0 { hits: AtomicU32 },
    /// Hot threshold reached; background native promotion claimed while callers
    /// continue executing immediately in Tier-0.
    Promoting { hits: AtomicU32 },
    /// Native machine code installed and published via `Release`; callers jump directly via
    /// `Acquire` load with zero interpreter overhead.
    Native { addr: AtomicUsize },
}

impl SlotRuntimeState {
    /// Returns the coarse state variant without exposing interior atomics.
    #[inline]
    #[must_use]
    pub fn kind(&self) -> SlotStateKind {
        match self {
            SlotRuntimeState::ColdTier0 { .. } => SlotStateKind::ColdTier0,
            SlotRuntimeState::Promoting { .. } => SlotStateKind::Promoting,
            SlotRuntimeState::Native { .. } => SlotStateKind::Native,
        }
    }

    /// Returns the recorded hit count when in `ColdTier0` or `Promoting`, or `None` when `Native`.
    #[inline]
    #[must_use]
    pub fn cold_hits(&self) -> Option<u32> {
        match self {
            SlotRuntimeState::ColdTier0 { hits } | SlotRuntimeState::Promoting { hits } => {
                Some(hits.load(Ordering::Relaxed))
            }
            SlotRuntimeState::Native { .. } => None,
        }
    }

    /// Returns the published native entry address when `Native`, or `None` while in Tier-0.
    #[inline]
    #[must_use]
    pub fn native_addr(&self) -> Option<usize> {
        match self {
            SlotRuntimeState::Native { addr } => Some(addr.load(Ordering::Acquire)),
            SlotRuntimeState::ColdTier0 { .. } | SlotRuntimeState::Promoting { .. } => None,
        }
    }
}

/// Copyable coarse state tag for [`SlotRuntimeState`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SlotStateKind {
    ColdTier0,
    Promoting,
    Native,
}

/// Threshold configuration governing Tier-0 execution and non-blocking native promotion.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Tier0DispatchConfig {
    /// Call count at which a cold Tier-0 slot enqueues non-blocking native promotion.
    pub hot_promote_threshold: u32,
    /// Loop backedge count at which a cold loop enqueues non-blocking OSR promotion.
    pub osr_backedge_threshold: u32,
    /// Upper bound on completed slots drained per dispatch check (Rule 18).
    pub drain_batch_limit: usize,
}

impl Tier0DispatchConfig {
    /// Default balanced thresholds (`HOT_PROMOTE_THRESHOLD = 64`, `OSR_BACKEDGE_THRESHOLD = 256`).
    pub const DEFAULT: Self = Self {
        hot_promote_threshold: HOT_PROMOTE_THRESHOLD,
        osr_backedge_threshold: OSR_BACKEDGE_THRESHOLD,
        drain_batch_limit: DEFAULT_DRAIN_BATCH_LIMIT,
    };

    /// Validates that all thresholds and bounds are strictly positive.
    pub const fn validate(self) -> Result<(), DispatchInitError> {
        if self.hot_promote_threshold == 0 {
            return Err(DispatchInitError::ZeroConfigField { field: "hot_promote_threshold" });
        }
        if self.osr_backedge_threshold == 0 {
            return Err(DispatchInitError::ZeroConfigField { field: "osr_backedge_threshold" });
        }
        if self.drain_batch_limit == 0 {
            return Err(DispatchInitError::ZeroConfigField { field: "drain_batch_limit" });
        }
        Ok(())
    }
}

/// Typed initialization error for [`Tier0DispatchRuntime`] (Rule 19).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum DispatchInitError {
    /// A required threshold or batch bound was zero.
    ZeroConfigField { field: &'static str },
    /// Executable native base address must be non-zero.
    ZeroNativeBase,
    /// Underlying shared-memory promotion ring creation failed.
    Ring(ShmRingError),
    /// Reserving a per-slot dispatch array failed.
    Allocation { what: &'static str, slots: usize },
}

impl fmt::Display for DispatchInitError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            DispatchInitError::ZeroConfigField { field } => {
                write!(f, "tier0_dispatch: config field `{field}` must be > 0")
            }
            DispatchInitError::ZeroNativeBase => {
                write!(f, "tier0_dispatch: native_base address must be non-zero")
            }
            DispatchInitError::Ring(err) => write!(f, "tier0_dispatch: {err}"),
            DispatchInitError::Allocation { what, slots } => {
                write!(f, "tier0_dispatch: could not reserve {what} for {slots} slots")
            }
        }
    }
}

impl core::error::Error for DispatchInitError {}

/// Which execution tier actually ran a call dispatched through [`Tier0DispatchRuntime::on_cold_call`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ExecutedTier {
    /// Executed immediately in-process via the Tier-0 interpreter (`0` blocking IPC).
    Tier0Interp { hits: u32 },
    /// Executed directly via native machine code installed at `addr`.
    Native { addr: usize },
}

/// Result of one call routed through [`Tier0DispatchRuntime::on_cold_call`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct CallOutcome<V> {
    pub tier: ExecutedTier,
    pub value: V,
}

/// Lossless error union returned by [`Tier0DispatchRuntime::on_cold_call`] (Rule 19).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum DispatchError<IE, NE> {
    /// `slot_idx` was out of range for the configured slot table.
    SlotOutOfRange { slot_idx: u32, slot_count: u32 },
    /// In-process Tier-0 interpreter returned an error.
    Tier0Eval(IE),
    /// Installed native invoker returned an error.
    NativeInvoke(NE),
}

/// Outcome of a loop-backedge OSR hotness check (`on_loop_backedge`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[must_use]
pub enum OsrPollOutcome {
    /// Native code is already installed at `addr`; loop may OSR-transfer immediately.
    NativeReady { addr: usize },
    /// Backedge count is still below `osr_backedge_threshold`; continue in Tier-0.
    BelowThreshold,
    /// Non-blocking OSR promotion request enqueued into `ShmPromoteRing`.
    Enqueued,
    /// Promotion for this slot is already pending or in-flight.
    AlreadyPending,
    /// Promotion ring was full; dropped without blocking so the loop continues in Tier-0.
    RingFullDropped,
    /// `slot_idx` exceeded the runtime's `slot_count`.
    SlotOutOfRange { slot_idx: u32, slot_count: u32 },
}

/// Exact causal runtime telemetry snapshot for Rule-23 verification.
#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
pub struct DispatchMetricsSnapshot {
    /// Calls executed in-process on the Tier-0 interpreter.
    pub tier0_executions: u64,
    /// Calls dispatched directly to installed native machine code.
    pub native_executions: u64,
    /// Non-blocking `PromoteReq` entries enqueued into `ShmPromoteRing`.
    pub promote_enqueued: u64,
    /// Promotion attempts deduplicated against an already-pending slot.
    pub promote_deduped: u64,
    /// Promotion attempts dropped non-blockingly because the request ring was full.
    pub promote_dropped_ring_full: u64,
    /// Loop-backedge OSR promotion requests enqueued.
    pub osr_enqueued: u64,
    /// Atomic `Release`/`Acquire` slot swaps from Tier-0 to Native.
    pub slot_swaps_to_native: u64,
    /// Blocking IPC waits taken on the cold/promoting path (invariant: ALWAYS 0).
    pub blocking_waits: u64,
}

/// Callers can adapt `blaze_lir::interp` to this trait without adding a runtime dependency on LIR.
pub trait Tier0Interpreter {
    type Args;
    type Output;
    type Error;

    /// Executes `slot_idx` (`item_key`) immediately in-process at Tier-0 with zero blocking IPC.
    fn eval_tier0(
        &self,
        slot_idx: u32,
        item_key: [u8; 16],
        args: Self::Args,
    ) -> Result<Self::Output, Self::Error>;
}

/// Native machine-code invoker seam used once a slot word has been swapped to a native address.
pub trait NativeSlotInvoker {
    type Args;
    type Output;
    type Error;

    /// Invokes native machine code published at `native_addr` for `slot_idx`.
    fn invoke_native(
        &self,
        slot_idx: u32,
        native_addr: usize,
        args: Self::Args,
    ) -> Result<Self::Output, Self::Error>;
}

/// Cache-line-isolated per-slot metadata paired with `slot_words[slot_idx]`.
///
/// `slot_words[slot_idx]` is the single atomic linearization point for `Native`:
/// a non-zero `Acquire` load guarantees native code and `epoch` were published with `Release`.
#[repr(C, align(64))]
struct SlotPromoteMeta {
    hits: AtomicU32,
    epoch: AtomicU32,
    promote_attempts: AtomicU32,
}

impl SlotPromoteMeta {
    fn cold() -> Self {
        Self {
            hits: AtomicU32::new(0),
            epoch: AtomicU32::new(0),
            promote_attempts: AtomicU32::new(0),
        }
    }
}

struct DispatchMetrics {
    tier0_executions: AtomicU64,
    native_executions: AtomicU64,
    promote_enqueued: AtomicU64,
    promote_deduped: AtomicU64,
    promote_dropped_ring_full: AtomicU64,
    osr_enqueued: AtomicU64,
    slot_swaps_to_native: AtomicU64,
    blocking_waits: AtomicU64,
}

impl DispatchMetrics {
    const fn new() -> Self {
        Self {
            tier0_executions: AtomicU64::new(0),
            native_executions: AtomicU64::new(0),
            promote_enqueued: AtomicU64::new(0),
            promote_deduped: AtomicU64::new(0),
            promote_dropped_ring_full: AtomicU64::new(0),
            osr_enqueued: AtomicU64::new(0),
            slot_swaps_to_native: AtomicU64::new(0),
            blocking_waits: AtomicU64::new(0),
        }
    }

    fn snapshot(&self) -> DispatchMetricsSnapshot {
        DispatchMetricsSnapshot {
            tier0_executions: self.tier0_executions.load(Ordering::Relaxed),
            native_executions: self.native_executions.load(Ordering::Relaxed),
            promote_enqueued: self.promote_enqueued.load(Ordering::Relaxed),
            promote_deduped: self.promote_deduped.load(Ordering::Relaxed),
            promote_dropped_ring_full: self.promote_dropped_ring_full.load(Ordering::Relaxed),
            osr_enqueued: self.osr_enqueued.load(Ordering::Relaxed),
            slot_swaps_to_native: self.slot_swaps_to_native.load(Ordering::Relaxed),
            blocking_waits: self.blocking_waits.load(Ordering::Relaxed),
        }
    }
}

/// 1-process lock-free Tier-0 interpreter dispatch table + shared-memory async promotion ring.
pub struct Tier0DispatchRuntime<'a> {
    alloc: SharedAlloc<'a>,
    ring: ShmPromoteRing,
    native_base: usize,
    config: Tier0DispatchConfig,
    slot_words: Vec<AtomicUsize>,
    slot_meta: Vec<SlotPromoteMeta>,
    metrics: DispatchMetrics,
}

impl Drop for Tier0DispatchRuntime<'_> {
    fn drop(&mut self) {
        with alloc = self.alloc.local() {
            self.slot_words.clear_and_free();
            self.slot_meta.clear_and_free();
        }
    }
}

impl<'a> Tier0DispatchRuntime<'a> {
    /// Creates a new [`Tier0DispatchRuntime`] backed by an anonymous shared-memory promotion ring.
    pub fn try_new(
        ring_config: ShmRingConfig,
        native_base: usize,
        dispatch_config: Tier0DispatchConfig,
        alloc: SharedAlloc<'a>,
    ) -> Result<Self, DispatchInitError> {
        dispatch_config.validate()?;
        if native_base == 0 {
            return Err(DispatchInitError::ZeroNativeBase);
        }
        let ring = ShmPromoteRing::create_anonymous(ring_config).map_err(DispatchInitError::Ring)?;
        Self::try_from_ring(ring, native_base, dispatch_config, alloc)
    }

    /// Creates a [`Tier0DispatchRuntime`] over an existing [`ShmPromoteRing`] (for example, one
    /// mapped from a shared file descriptor shared with a background compiler daemon).
    pub fn try_from_ring(
        ring: ShmPromoteRing,
        native_base: usize,
        dispatch_config: Tier0DispatchConfig,
        alloc: SharedAlloc<'a>,
    ) -> Result<Self, DispatchInitError> {
        dispatch_config.validate()?;
        if native_base == 0 {
            return Err(DispatchInitError::ZeroNativeBase);
        }
        let slot_count = blaze_own::blaze_int::idx(ring.slot_count());
        // The validated ring bounds this count by the launcher slot limit.
        // Install the owner before the first reservation so both failure paths
        // release the ring and any storage already allocated.
        let mut runtime = Self {
            alloc,
            ring,
            native_base,
            config: dispatch_config,
            slot_words: Vec::new(),
            slot_meta: Vec::new(),
            metrics: DispatchMetrics::new(),
        };
        with alloc = alloc.local() {
            runtime.slot_words.try_reserve_exact(slot_count)
                .map_err(|_| DispatchInitError::Allocation { what: "dispatch words", slots: slot_count })?;
            runtime.slot_meta.try_reserve_exact(slot_count)
                .map_err(|_| DispatchInitError::Allocation { what: "promotion metadata", slots: slot_count })?;
            for _ in 0..slot_count {
                runtime.slot_words.push(AtomicUsize::new(0));
                runtime.slot_meta.push(SlotPromoteMeta::cold());
            }
        }
        Ok(runtime)
    }

    /// Borrows the underlying lock-free shared-memory promotion ring for background workers.
    #[inline]
    #[must_use]
    pub fn ring(&self) -> &ShmPromoteRing {
        &self.ring
    }

    /// Borrows the contiguous atomic slot-word table (one `AtomicUsize` native entry pointer per
    /// slot; `0` means Tier-0).
    #[inline]
    #[must_use]
    pub fn slot_table(&self) -> &[AtomicUsize] {
        self.slot_words.as_slice()
    }

    /// Returns the configured promotion thresholds and drain batch bound.
    #[inline]
    #[must_use]
    pub const fn config(&self) -> Tier0DispatchConfig {
        self.config
    }

    /// Returns a lock-free snapshot of causal dispatch metrics.
    #[inline]
    #[must_use]
    pub fn metrics(&self) -> DispatchMetricsSnapshot {
        self.metrics.snapshot()
    }

    /// Returns the published epoch for `slot_idx` (`0` until native code is installed), or `None`
    /// if `slot_idx` is out of range.
    #[inline]
    #[must_use]
    pub fn slot_epoch(&self, slot_idx: u32) -> Option<u32> {
        let idx = usize::try_from(slot_idx).ok()?;
        let word = self.slot_words.as_slice().get(idx)?;
        let meta = self.slot_meta.as_slice().get(idx)?;
        // Acquire on `slot_words[idx]` pairs with `drain_ready_slots`'s `Release`, guaranteeing
        // `meta.epoch` written in `before_swap` is visible whenever `slot_word != 0`.
        if word.load(Ordering::Acquire) == 0 {
            return Some(0);
        }
        Some(meta.epoch.load(Ordering::Relaxed))
    }

    /// Returns how many non-blocking promotion requests have been enqueued for `slot_idx`, or
    /// `None` if `slot_idx` is out of range.
    #[inline]
    #[must_use]
    pub fn slot_promote_attempts(&self, slot_idx: u32) -> Option<u32> {
        let idx = usize::try_from(slot_idx).ok()?;
        Some(self.slot_meta.as_slice().get(idx)?.promote_attempts.load(Ordering::Relaxed))
    }

    /// Returns the current typed [`SlotRuntimeState`] for `slot_idx`, or `None` if out of range.
    #[must_use]
    pub fn slot_state(&self, slot_idx: u32) -> Option<SlotRuntimeState> {
        let idx = usize::try_from(slot_idx).ok()?;
        let word = self.slot_words.as_slice().get(idx)?;
        let meta = self.slot_meta.as_slice().get(idx)?;

        // A drainer publishes the native word before clearing pending. Sample
        // pending first so that observing the clear also makes the word visible.
        let pending = self.ring.is_slot_pending(slot_idx);
        let addr = word.load(Ordering::Acquire);
        if addr != 0 {
            return Some(SlotRuntimeState::Native { addr: AtomicUsize::new(addr) });
        }

        let hits = meta.hits.load(Ordering::Relaxed);
        if pending {
            Some(SlotRuntimeState::Promoting { hits: AtomicU32::new(hits) })
        } else {
            Some(SlotRuntimeState::ColdTier0 { hits: AtomicU32::new(hits) })
        }
    }

    /// Drains ready [`PromoteDone`] completions from [`ShmPromoteRing`], atomically patches
    /// `slot_words[slot_idx]` with `Ordering::Release`, and transitions slot metadata to `Native`.
    #[must_use]
    pub fn drain_ready_slots(&self) -> DrainReport {
        let report = self.ring.drain_checked(
            self.slot_words.as_slice(),
            self.native_base,
            self.config.drain_batch_limit,
            |done, _native_addr| {
                // Written BEFORE `slot_words[slot_idx].store(addr, Release)` so any reader
                // observing `slot_word != 0` via `Acquire` is guaranteed to see `done.epoch`.
                let Ok(idx) = usize::try_from(done.slot_idx) else { return false };
                let Some(meta) = self.slot_meta.as_slice().get(idx) else { return false };
                meta.epoch.store(done.epoch, Ordering::Relaxed);
                true
            },
            |_, _| {},
        );
        if report.swapped > 0 {
            self.metrics
                .slot_swaps_to_native
                .fetch_add(u64::from(report.swapped), Ordering::Relaxed);
        }
        report
    }

    /// Dispatches a function call without ever blocking on IPC or native compilation.
    ///
    /// 1. Fast path: 1 atomic `Acquire` load of `slot_words[slot_idx]`; if non-zero, invokes
    ///    native machine code immediately.
    /// 2. Cheap OSR completion probe: if `ShmPromoteRing::has_ready_completions()` is true, drains
    ///    ready slots and re-checks `slot_words[slot_idx]`.
    /// 3. Tier-0 path: increments hit count; if `hits` crosses `hot_promote_threshold` (or a
    ///    retry stride after a ring-full drop), enqueues a non-blocking [`PromoteReq`] into
    ///    `ShmPromoteRing`; then executes immediately in-process via `interp.eval_tier0(...)`.
    pub fn on_cold_call<I, N>(
        &self,
        slot_idx: u32,
        item_key: [u8; 16],
        args: I::Args,
        interp: &I,
        native: &N,
    ) -> Result<CallOutcome<I::Output>, DispatchError<I::Error, N::Error>>
    where
        I: Tier0Interpreter,
        N: NativeSlotInvoker<Args = I::Args, Output = I::Output>,
    {
        let Ok(idx) = usize::try_from(slot_idx) else {
            return Err(DispatchError::SlotOutOfRange {
                slot_idx,
                slot_count: self.ring.slot_count(),
            });
        };
        let (Some(slot_word), Some(meta)) = (self.slot_words.as_slice().get(idx), self.slot_meta.as_slice().get(idx))
        else {
            return Err(DispatchError::SlotOutOfRange {
                slot_idx,
                slot_count: self.ring.slot_count(),
            });
        };

        // Fast path: 1 `Acquire` load (`LDAR` on AArch64) pairs with `drain_ready_slots`'s
        // `Release` store (`STLR`).
        let mut native_addr = slot_word.load(Ordering::Acquire);
        if native_addr == 0 && self.ring.has_ready_completions() {
            let drained = self.drain_ready_slots();
            if drained.swapped > 0 {
                native_addr = slot_word.load(Ordering::Acquire);
            }
        }
        if native_addr != 0 {
            self.metrics.native_executions.fetch_add(1, Ordering::Relaxed);
            let value = native
                .invoke_native(slot_idx, native_addr, args)
                .map_err(DispatchError::NativeInvoke)?;
            return Ok(CallOutcome { tier: ExecutedTier::Native { addr: native_addr }, value });
        }

        // Cold/Promoting path: increment hits and opportunistically enqueue non-blocking promotion.
        let prev_hits = meta.hits.fetch_add(1, Ordering::Relaxed);
        let new_hits = prev_hits.saturating_add(1);
        let threshold = self.config.hot_promote_threshold;
        if new_hits >= threshold && new_hits % threshold == 0 {
            let status = self.try_trigger_promotion(
                slot_idx,
                item_key,
                new_hits,
                PromoteKind::HotCall,
                slot_word,
                meta,
            );
            self.record_enqueue_metrics(status, PromoteKind::HotCall);
        }

        // Execute immediately in-process on the Tier-0 interpreter (`0` blocking waits!).
        let value = interp
            .eval_tier0(slot_idx, item_key, args)
            .map_err(DispatchError::Tier0Eval)?;
        self.metrics.tier0_executions.fetch_add(1, Ordering::Relaxed);
        Ok(CallOutcome { tier: ExecutedTier::Tier0Interp { hits: new_hits }, value })
    }

    /// Loop-backedge OSR hotness hook called at `#[blaze::hot_loop]` safepoints.
    ///
    /// Never blocks: returns `NativeReady` if native code is already swapped in (draining ready
    /// completions cheaply when present), or enqueues a non-blocking `PromoteKind::LoopBackedgeOsr`
    /// request once `backedge_count >= osr_backedge_threshold`.
    pub fn on_loop_backedge(
        &self,
        slot_idx: u32,
        item_key: [u8; 16],
        backedge_count: u32,
    ) -> OsrPollOutcome {
        let Ok(idx) = usize::try_from(slot_idx) else {
            return OsrPollOutcome::SlotOutOfRange { slot_idx, slot_count: self.ring.slot_count() };
        };
        let (Some(slot_word), Some(meta)) = (self.slot_words.as_slice().get(idx), self.slot_meta.as_slice().get(idx))
        else {
            return OsrPollOutcome::SlotOutOfRange { slot_idx, slot_count: self.ring.slot_count() };
        };

        let mut native_addr = slot_word.load(Ordering::Acquire);
        if native_addr == 0 && self.ring.has_ready_completions() {
            let drained = self.drain_ready_slots();
            if drained.swapped > 0 {
                native_addr = slot_word.load(Ordering::Acquire);
            }
        }
        if native_addr != 0 {
            return OsrPollOutcome::NativeReady { addr: native_addr };
        }
        if backedge_count < self.config.osr_backedge_threshold {
            return OsrPollOutcome::BelowThreshold;
        }

        let status = self.try_trigger_promotion(
            slot_idx,
            item_key,
            backedge_count,
            PromoteKind::LoopBackedgeOsr,
            slot_word,
            meta,
        );
        self.record_enqueue_metrics(status, PromoteKind::LoopBackedgeOsr);
        match status {
            EnqueueStatus::Queued => OsrPollOutcome::Enqueued,
            EnqueueStatus::AlreadyPending => {
                // The ring also deduplicates against a native word published after
                // this poll's initial load. In that case there is no pending work.
                let addr = slot_word.load(Ordering::Acquire);
                if addr == 0 {
                    OsrPollOutcome::AlreadyPending
                } else {
                    OsrPollOutcome::NativeReady { addr }
                }
            }
            EnqueueStatus::RingFullDropped => OsrPollOutcome::RingFullDropped,
            EnqueueStatus::SlotOutOfRange { slot_idx, slot_count } => {
                OsrPollOutcome::SlotOutOfRange { slot_idx, slot_count }
            }
        }
    }

    fn record_enqueue_metrics(&self, status: EnqueueStatus, kind: PromoteKind) {
        match status {
            EnqueueStatus::Queued => {
                self.metrics.promote_enqueued.fetch_add(1, Ordering::Relaxed);
                if matches!(kind, PromoteKind::LoopBackedgeOsr) {
                    self.metrics.osr_enqueued.fetch_add(1, Ordering::Relaxed);
                }
            }
            EnqueueStatus::AlreadyPending => {
                self.metrics.promote_deduped.fetch_add(1, Ordering::Relaxed);
            }
            EnqueueStatus::RingFullDropped => {
                self.metrics.promote_dropped_ring_full.fetch_add(1, Ordering::Relaxed);
            }
            EnqueueStatus::SlotOutOfRange { .. } => {}
        }
    }

    fn try_trigger_promotion(
        &self,
        slot_idx: u32,
        item_key: [u8; 16],
        priority_hits: u32,
        kind: PromoteKind,
        slot_word: &AtomicUsize,
        meta: &SlotPromoteMeta,
    ) -> EnqueueStatus {
        // Avoid a contended RMW on every hot backedge. The ring owns the
        // actual claim and rechecks the word after any preceding clear.
        if self.ring.is_slot_pending(slot_idx) {
            return EnqueueStatus::AlreadyPending;
        }

        let req = PromoteReq { slot_idx, item_key, priority_hits, kind };
        let status = self.ring.try_enqueue_if_cold(req, slot_word);
        if status == EnqueueStatus::Queued {
            meta.promote_attempts.fetch_add(1, Ordering::Relaxed);
        }
        status
    }
}

/// Content-addressed native code record loaded from `~/.blaze/store` or freshly compiled.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct CompiledCodeRecord {
    /// Byte offset of the compiled native entry point relative to the executable slab base.
    pub native_offset: u64,
    /// Byte length of the compiled native machine code (`> 0`).
    pub code_len: u32,
    /// Monotonic publication epoch.
    pub epoch: u32,
}

/// Persistent `~/.blaze/store` seam checked before compiling any promoted function.
pub trait PersistentCodeStore {
    type Error;

    /// Looks up an existing verified `CodeRecord` in `~/.blaze/store` for `item_key` and places
    /// it into the executable slab if present (instant cross-process persistence!).
    fn lookup_code_record(
        &self,
        item_key: [u8; 16],
    ) -> Result<Option<CompiledCodeRecord>, Self::Error>;

    /// Commits a freshly compiled `CodeRecord` once into `~/.blaze/store` so subsequent processes
    /// inherit native code straight from the kernel page cache.
    fn commit_code_record_once(
        &self,
        item_key: [u8; 16],
        record: CompiledCodeRecord,
    ) -> Result<(), Self::Error>;
}

/// Background native compiler seam invoked strictly on `~/.blaze/store` cache misses.
pub trait NativePromoteCompiler {
    type Error;

    /// Compiles `req` into native machine code, flushes icache, and returns its placed record.
    fn compile_to_native(&self, req: PromoteReq) -> Result<CompiledCodeRecord, Self::Error>;
}

/// Provenance of a completed native promotion (Rule-23 causal verification).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum PromoteSource {
    /// Served directly from `~/.blaze/store` with zero native compilation.
    StoreHit,
    /// Compiled on a store miss and committed once to `~/.blaze/store`.
    CompiledAndCommitted,
}

/// Lossless outcome of one [`BackgroundPromoteService::poll_once`] step.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum PollPromoteOutcome<SE, CE> {
    /// No pending promotion requests were present in `ShmPromoteRing`.
    Idle,
    /// Popped `req`, resolved or compiled native code, and posted `done` to the completion ring.
    Promoted { req: PromoteReq, done: PromoteDone, source: PromoteSource },
    /// Code was resolved/compiled (and persisted to store on miss), but the completion ring was
    /// full; pending bit cleared so the next hot check gets an instant store hit.
    DoneRingFull { req: PromoteReq, done: PromoteDone },
    /// `~/.blaze/store` lookup failed; pending bit cleared so the slot is not wedged.
    StoreLookupFailed { req: PromoteReq, error: SE },
    /// Background native compilation failed; pending bit cleared so the slot is not wedged.
    CompileFailed { req: PromoteReq, error: CE },
    /// Persisting the compiled `CodeRecord` to `~/.blaze/store` failed; pending bit cleared.
    StoreCommitFailed { req: PromoteReq, record: CompiledCodeRecord, error: SE },
}

/// Summary returned by [`BackgroundPromoteService::poll_batch`].
#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
pub struct PromoteBatchReport {
    pub store_hits: u32,
    pub compiled_misses: u32,
    pub done_ring_full: u32,
    pub errors: u32,
}

/// Cumulative telemetry snapshot for [`BackgroundPromoteService`].
#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
pub struct BackgroundPromoteStats {
    pub store_hits: u64,
    pub compiled_misses: u64,
    pub store_commits: u64,
    pub done_posted: u64,
    pub done_ring_full: u64,
    pub errors: u64,
}

/// Background compiler worker adapter driving [`ShmPromoteRing`] against `~/.blaze/store`.
///
/// For each popped [`PromoteReq`]:
/// 1. Checks `store.lookup_code_record(req.item_key)` first for instant cross-process reuse.
/// 2. On cache miss, invokes `compiler.compile_to_native(req)` and commits the resulting
///    `CodeRecord` once via `store.commit_code_record_once(...)`.
/// 3. Posts [`PromoteDone`] lock-free into `ring.try_push_done(...)` so foreground threads
///    atomically swap the slot word to native code via `Release`/`Acquire`.
pub struct BackgroundPromoteService<'a, S, C> {
    ring: &'a ShmPromoteRing,
    store: S,
    compiler: C,
    store_hits: AtomicU64,
    compiled_misses: AtomicU64,
    store_commits: AtomicU64,
    done_posted: AtomicU64,
    done_ring_full: AtomicU64,
    errors: AtomicU64,
}

impl<'a, S, C> BackgroundPromoteService<'a, S, C>
where
    S: PersistentCodeStore,
    C: NativePromoteCompiler,
{
    /// Constructs a background promotion worker attached to `ring`, `store`, and `compiler`.
    #[must_use]
    pub fn new(ring: &'a ShmPromoteRing, store: S, compiler: C) -> Self {
        Self {
            ring,
            store,
            compiler,
            store_hits: AtomicU64::new(0),
            compiled_misses: AtomicU64::new(0),
            store_commits: AtomicU64::new(0),
            done_posted: AtomicU64::new(0),
            done_ring_full: AtomicU64::new(0),
            errors: AtomicU64::new(0),
        }
    }

    /// Returns a lock-free snapshot of background promotion statistics.
    #[inline]
    #[must_use]
    pub fn stats(&self) -> BackgroundPromoteStats {
        BackgroundPromoteStats {
            store_hits: self.store_hits.load(Ordering::Relaxed),
            compiled_misses: self.compiled_misses.load(Ordering::Relaxed),
            store_commits: self.store_commits.load(Ordering::Relaxed),
            done_posted: self.done_posted.load(Ordering::Relaxed),
            done_ring_full: self.done_ring_full.load(Ordering::Relaxed),
            errors: self.errors.load(Ordering::Relaxed),
        }
    }

    /// Pops and serves at most one pending [`PromoteReq`] from `ShmPromoteRing`.
    #[must_use]
    pub fn poll_once(&self) -> PollPromoteOutcome<S::Error, C::Error> {
        let Some(req) = self.ring.try_pop_request() else {
            return PollPromoteOutcome::Idle;
        };

        let (record, source) = match self.store.lookup_code_record(req.item_key) {
            Ok(Some(existing)) => {
                self.store_hits.fetch_add(1, Ordering::Relaxed);
                (existing, PromoteSource::StoreHit)
            }
            Ok(None) => {
                let compiled = match self.compiler.compile_to_native(req) {
                    Ok(record) => record,
                    Err(error) => {
                        self.ring.clear_pending(req.slot_idx);
                        self.errors.fetch_add(1, Ordering::Relaxed);
                        return PollPromoteOutcome::CompileFailed { req, error };
                    }
                };
                self.compiled_misses.fetch_add(1, Ordering::Relaxed);
                if let Err(error) = self.store.commit_code_record_once(req.item_key, compiled) {
                    self.ring.clear_pending(req.slot_idx);
                    self.errors.fetch_add(1, Ordering::Relaxed);
                    return PollPromoteOutcome::StoreCommitFailed { req, record: compiled, error };
                }
                self.store_commits.fetch_add(1, Ordering::Relaxed);
                (compiled, PromoteSource::CompiledAndCommitted)
            }
            Err(error) => {
                self.ring.clear_pending(req.slot_idx);
                self.errors.fetch_add(1, Ordering::Relaxed);
                return PollPromoteOutcome::StoreLookupFailed { req, error };
            }
        };

        let done = PromoteDone {
            slot_idx: req.slot_idx,
            native_offset: record.native_offset,
            code_len: record.code_len,
            epoch: record.epoch,
        };
        match self.ring.try_push_done(done) {
            DonePushStatus::Pushed => {
                self.done_posted.fetch_add(1, Ordering::Relaxed);
                PollPromoteOutcome::Promoted { req, done, source }
            }
            DonePushStatus::RingFull => {
                // `CodeRecord` is already committed in `~/.blaze/store`; clearing the pending bit
                // allows a subsequent hot stride to re-enqueue and resolve as an instant StoreHit.
                self.ring.clear_pending(req.slot_idx);
                self.done_ring_full.fetch_add(1, Ordering::Relaxed);
                PollPromoteOutcome::DoneRingFull { req, done }
            }
        }
    }

    /// Serves up to `max_items` pending promotion requests in one bounded pass (Rule 18).
    #[must_use]
    pub fn poll_batch(&self, max_items: usize) -> PromoteBatchReport {
        let mut report = PromoteBatchReport::default();
        for _ in 0..max_items {
            match self.poll_once() {
                PollPromoteOutcome::Idle => break,
                PollPromoteOutcome::Promoted { source: PromoteSource::StoreHit, .. } => {
                    report.store_hits = report.store_hits.saturating_add(1);
                }
                PollPromoteOutcome::Promoted {
                    source: PromoteSource::CompiledAndCommitted,
                    ..
                } => {
                    report.compiled_misses = report.compiled_misses.saturating_add(1);
                }
                PollPromoteOutcome::DoneRingFull { .. } => {
                    report.done_ring_full = report.done_ring_full.saturating_add(1);
                }
                PollPromoteOutcome::StoreLookupFailed { .. }
                | PollPromoteOutcome::CompileFailed { .. }
                | PollPromoteOutcome::StoreCommitFailed { .. } => {
                    report.errors = report.errors.saturating_add(1);
                }
            }
        }
        report
    }
}

#[cfg(test)]
mod tests {
    use core::sync::atomic::{AtomicBool, AtomicU8, AtomicU32, AtomicU64, Ordering};
    use core::time::Duration;

    use blaze_core::wait::{Clock, Deadline, Monotonic};

    use crate::shm_jit_ring::{PromoteReq, ShmRingConfig};

    use super::{
        BackgroundPromoteService, CompiledCodeRecord, ExecutedTier, HOT_PROMOTE_THRESHOLD,
        NativePromoteCompiler, NativeSlotInvoker, OsrPollOutcome, PersistentCodeStore,
        PollPromoteOutcome, PromoteSource, SlotStateKind, Tier0DispatchConfig,
        Tier0DispatchRuntime, Tier0Interpreter,
    };

    const TEST_NATIVE_BASE: usize = 0x2000_0000;
    const TEST_DEADLINE: Duration = Duration::from_secs(10);

    fn item_key_for(id: u32) -> [u8; 16] {
        let mut key = [0u8; 16];
        let a = id.to_le_bytes();
        let b = id.wrapping_mul(0x9E37_79B9).to_le_bytes();
        key[0..4].copy_from_slice(&a);
        key[4..8].copy_from_slice(&b);
        key[8..12].copy_from_slice(&a);
        key[12..16].copy_from_slice(&b);
        key
    }

    fn split_key(key: [u8; 16]) -> (u64, u64) {
        let lo = u64::from_le_bytes([
            key[0], key[1], key[2], key[3], key[4], key[5], key[6], key[7],
        ]);
        let hi = u64::from_le_bytes([
            key[8], key[9], key[10], key[11], key[12], key[13], key[14], key[15],
        ]);
        (lo, hi)
    }

    struct DeterministicInterp {
        calls: AtomicU64,
    }

    impl DeterministicInterp {
        const fn new() -> Self {
            Self { calls: AtomicU64::new(0) }
        }
    }

    impl Tier0Interpreter for DeterministicInterp {
        type Args = u64;
        type Output = u64;
        type Error = &'static str;

        fn eval_tier0(
            &self,
            slot_idx: u32,
            _item_key: [u8; 16],
            args: u64,
        ) -> Result<u64, &'static str> {
            self.calls.fetch_add(1, Ordering::Relaxed);
            Ok(args.wrapping_mul(3).wrapping_add(u64::from(slot_idx)))
        }
    }

    struct DeterministicNativeInvoker {
        calls: AtomicU64,
    }

    impl DeterministicNativeInvoker {
        const fn new() -> Self {
            Self { calls: AtomicU64::new(0) }
        }
    }

    impl NativeSlotInvoker for DeterministicNativeInvoker {
        type Args = u64;
        type Output = u64;
        type Error = &'static str;

        fn invoke_native(
            &self,
            slot_idx: u32,
            native_addr: usize,
            args: u64,
        ) -> Result<u64, &'static str> {
            assert!(native_addr >= TEST_NATIVE_BASE, "native address must lie inside code slab");
            self.calls.fetch_add(1, Ordering::Relaxed);
            // Observational equivalence with Tier-0 interpreter!
            Ok(args.wrapping_mul(3).wrapping_add(u64::from(slot_idx)))
        }
    }

    /// Lock-free atomic test store simulating `~/.blaze/store` across multiple processes/runtimes.
    struct AtomicTestCodeStore {
        entries: [AtomicStoreEntry; 32],
        lookups: AtomicU64,
        hits: AtomicU64,
        commits: AtomicU64,
    }

    struct AtomicStoreEntry {
        /// 0 = empty, 1 = writing, 2 = published.
        state: AtomicU8,
        key_lo: AtomicU64,
        key_hi: AtomicU64,
        native_offset: AtomicU64,
        code_len: AtomicU32,
        epoch: AtomicU32,
    }

    impl AtomicStoreEntry {
        const fn empty() -> Self {
            Self {
                state: AtomicU8::new(0),
                key_lo: AtomicU64::new(0),
                key_hi: AtomicU64::new(0),
                native_offset: AtomicU64::new(0),
                code_len: AtomicU32::new(0),
                epoch: AtomicU32::new(0),
            }
        }
    }

    impl AtomicTestCodeStore {
        const fn new() -> Self {
            Self {
                entries: [const { AtomicStoreEntry::empty() }; 32],
                lookups: AtomicU64::new(0),
                hits: AtomicU64::new(0),
                commits: AtomicU64::new(0),
            }
        }
    }

    impl PersistentCodeStore for &AtomicTestCodeStore {
        type Error = &'static str;

        fn lookup_code_record(
            &self,
            item_key: [u8; 16],
        ) -> Result<Option<CompiledCodeRecord>, &'static str> {
            self.lookups.fetch_add(1, Ordering::Relaxed);
            let (lo, hi) = split_key(item_key);
            for entry in &self.entries {
                if entry.state.load(Ordering::Acquire) == 2
                    && entry.key_lo.load(Ordering::Relaxed) == lo
                    && entry.key_hi.load(Ordering::Relaxed) == hi
                {
                    self.hits.fetch_add(1, Ordering::Relaxed);
                    return Ok(Some(CompiledCodeRecord {
                        native_offset: entry.native_offset.load(Ordering::Relaxed),
                        code_len: entry.code_len.load(Ordering::Relaxed),
                        epoch: entry.epoch.load(Ordering::Relaxed),
                    }));
                }
            }
            Ok(None)
        }

        fn commit_code_record_once(
            &self,
            item_key: [u8; 16],
            record: CompiledCodeRecord,
        ) -> Result<(), &'static str> {
            let (lo, hi) = split_key(item_key);
            for entry in &self.entries {
                if entry
                    .state
                    .compare_exchange(0, 1, Ordering::AcqRel, Ordering::Acquire)
                    .is_ok()
                {
                    entry.key_lo.store(lo, Ordering::Relaxed);
                    entry.key_hi.store(hi, Ordering::Relaxed);
                    entry.native_offset.store(record.native_offset, Ordering::Relaxed);
                    entry.code_len.store(record.code_len, Ordering::Relaxed);
                    entry.epoch.store(record.epoch, Ordering::Relaxed);
                    entry.state.store(2, Ordering::Release);
                    self.commits.fetch_add(1, Ordering::Relaxed);
                    return Ok(());
                }
            }
            Err("test persistent store full")
        }
    }

    struct DeterministicCompiler {
        compiles: AtomicU64,
        next_epoch: AtomicU32,
    }

    impl DeterministicCompiler {
        const fn new() -> Self {
            Self { compiles: AtomicU64::new(0), next_epoch: AtomicU32::new(1) }
        }
    }

    impl NativePromoteCompiler for &DeterministicCompiler {
        type Error = &'static str;

        fn compile_to_native(&self, req: PromoteReq) -> Result<CompiledCodeRecord, &'static str> {
            self.compiles.fetch_add(1, Ordering::Relaxed);
            let epoch = self.next_epoch.fetch_add(1, Ordering::Relaxed);
            Ok(CompiledCodeRecord {
                native_offset: u64::from(req.slot_idx + 1) * 0x400,
                code_len: 256,
                epoch,
            })
        }
    }

    #[test]
    fn cold_1_shot_function_executes_zero_ipc_zero_native_compile() {
        let runtime = Tier0DispatchRuntime::try_new(
            ShmRingConfig { req_capacity: 8, done_capacity: 8, slot_count: 64 },
            TEST_NATIVE_BASE,
            Tier0DispatchConfig::DEFAULT,
            blaze_own::testing::heap().shared(),
        )
        .expect("tier0 dispatch runtime");

        let interp = DeterministicInterp::new();
        let native = DeterministicNativeInvoker::new();
        let store = AtomicTestCodeStore::new();
        let compiler = DeterministicCompiler::new();
        let service = BackgroundPromoteService::new(runtime.ring(), &store, &compiler);

        let slot_idx = 3u32;
        let key = item_key_for(slot_idx);

        // Execute a cold function 10 times (well below HOT_PROMOTE_THRESHOLD = 64).
        for call_no in 1u32..=10 {
            let outcome = runtime
                .on_cold_call(slot_idx, key, u64::from(call_no), &interp, &native)
                .expect("cold Tier-0 call must succeed");
            assert_eq!(outcome.tier, ExecutedTier::Tier0Interp { hits: call_no });
            assert_eq!(outcome.value, u64::from(call_no) * 3 + u64::from(slot_idx));
        }

        // Background compiler service sees zero work because nothing crossed hotness threshold.
        assert_eq!(service.poll_once(), PollPromoteOutcome::Idle);

        let metrics = runtime.metrics();
        assert_eq!(metrics.tier0_executions, 10);
        assert_eq!(metrics.native_executions, 0);
        assert_eq!(metrics.promote_enqueued, 0);
        assert_eq!(metrics.blocking_waits, 0);
        assert_eq!(metrics.slot_swaps_to_native, 0);
        assert_eq!(interp.calls.load(Ordering::Relaxed), 10);
        assert_eq!(native.calls.load(Ordering::Relaxed), 0);
        assert_eq!(compiler.compiles.load(Ordering::Relaxed), 0);
        assert_eq!(store.lookups.load(Ordering::Relaxed), 0);

        let state = runtime.slot_state(slot_idx).expect("valid slot state");
        assert_eq!(state.kind(), SlotStateKind::ColdTier0);
        assert_eq!(state.cold_hits(), Some(10));
        assert_eq!(state.native_addr(), None);
    }

    #[test]
    fn hot_function_promotes_nonblockingly_and_atomically_swaps_slot_to_native() {
        let runtime = Tier0DispatchRuntime::try_new(
            ShmRingConfig { req_capacity: 8, done_capacity: 8, slot_count: 64 },
            TEST_NATIVE_BASE,
            Tier0DispatchConfig::DEFAULT,
            blaze_own::testing::heap().shared(),
        )
        .expect("tier0 dispatch runtime");

        let interp = DeterministicInterp::new();
        let native = DeterministicNativeInvoker::new();
        let store = AtomicTestCodeStore::new();
        let compiler = DeterministicCompiler::new();
        let service = BackgroundPromoteService::new(runtime.ring(), &store, &compiler);

        let slot_idx = 5u32;
        let key = item_key_for(slot_idx);

        // First HOT_PROMOTE_THRESHOLD - 1 calls stay strictly in ColdTier0 with 0 promotions.
        for call_no in 1..HOT_PROMOTE_THRESHOLD {
            let out = runtime
                .on_cold_call(slot_idx, key, u64::from(call_no), &interp, &native)
                .expect("cold call");
            assert_eq!(out.tier, ExecutedTier::Tier0Interp { hits: call_no });
        }
        assert_eq!(runtime.metrics().promote_enqueued, 0);
        assert_eq!(runtime.slot_state(slot_idx).unwrap().kind(), SlotStateKind::ColdTier0);

        // Hit #64 crosses HOT_PROMOTE_THRESHOLD: enqueues non-blockingly AND still runs in Tier-0
        // without waiting on the background compiler!
        let trigger_out = runtime
            .on_cold_call(slot_idx, key, u64::from(HOT_PROMOTE_THRESHOLD), &interp, &native)
            .expect("trigger call");
        assert_eq!(trigger_out.tier, ExecutedTier::Tier0Interp { hits: HOT_PROMOTE_THRESHOLD });
        assert_eq!(runtime.metrics().promote_enqueued, 1);
        assert_eq!(runtime.metrics().blocking_waits, 0);
        assert_eq!(runtime.slot_state(slot_idx).unwrap().kind(), SlotStateKind::Promoting);

        // Additional calls while background compilation has NOT finished keep running immediately
        // in Tier-0 with zero blocking and zero duplicate promotion requests.
        for extra in 1u32..=5 {
            let out = runtime
                .on_cold_call(slot_idx, key, 1000 + u64::from(extra), &interp, &native)
                .expect("call while promoting");
            assert_eq!(
                out.tier,
                ExecutedTier::Tier0Interp { hits: HOT_PROMOTE_THRESHOLD + extra }
            );
        }
        assert_eq!(runtime.metrics().promote_enqueued, 1);
        assert_eq!(runtime.metrics().blocking_waits, 0);

        // Background compiler pops the request, misses store, compiles once, commits to store once,
        // and posts PromoteDone into the shared completion ring.
        let poll = service.poll_once();
        let expected_offset = u64::from(slot_idx + 1) * 0x400;
        let expected_addr = TEST_NATIVE_BASE + usize::try_from(expected_offset).unwrap();
        match poll {
            PollPromoteOutcome::Promoted { req, done, source } => {
                assert_eq!(req.slot_idx, slot_idx);
                assert_eq!(req.item_key, key);
                assert_eq!(done.slot_idx, slot_idx);
                assert_eq!(done.native_offset, expected_offset);
                assert_eq!(done.code_len, 256);
                assert_eq!(source, PromoteSource::CompiledAndCommitted);
            }
            other => panic!("expected Promoted(CompiledAndCommitted), got {other:?}"),
        }

        // Next call observes ready completion, atomically swaps slot via Release/Acquire, and
        // dispatches directly to native code with identical return value!
        for n in 0u64..8 {
            let out = runtime
                .on_cold_call(slot_idx, key, 2000 + n, &interp, &native)
                .expect("native call after OSR swap");
            assert_eq!(out.tier, ExecutedTier::Native { addr: expected_addr });
            assert_eq!(out.value, (2000 + n) * 3 + u64::from(slot_idx));
        }

        let metrics = runtime.metrics();
        assert_eq!(metrics.tier0_executions, u64::from(HOT_PROMOTE_THRESHOLD) + 5);
        assert_eq!(metrics.native_executions, 8);
        assert_eq!(metrics.slot_swaps_to_native, 1);
        assert_eq!(metrics.blocking_waits, 0);
        assert_eq!(runtime.slot_state(slot_idx).unwrap().kind(), SlotStateKind::Native);
        assert_eq!(runtime.slot_state(slot_idx).unwrap().native_addr(), Some(expected_addr));
        assert_eq!(runtime.slot_epoch(slot_idx), Some(1));
        assert_eq!(runtime.slot_promote_attempts(slot_idx), Some(1));
        assert_eq!(
            runtime.slot_table()[usize::try_from(slot_idx).unwrap()].load(Ordering::Acquire),
            expected_addr
        );

        // Process #2 simulation: a fresh runtime sharing the SAME persistent store hits the
        // committed CodeRecord with ZERO native compilation!
        let runtime2 = Tier0DispatchRuntime::try_new(
            ShmRingConfig { req_capacity: 8, done_capacity: 8, slot_count: 64 },
            TEST_NATIVE_BASE,
            Tier0DispatchConfig {
                hot_promote_threshold: 4,
                osr_backedge_threshold: 16,
                drain_batch_limit: 8,
            },
            blaze_own::testing::heap().shared(),
        )
        .expect("second process runtime");
        let service2 = BackgroundPromoteService::new(runtime2.ring(), &store, &compiler);
        let compiles_before = compiler.compiles.load(Ordering::Relaxed);
        for call_no in 1u32..=4 {
            let out = runtime2
                .on_cold_call(slot_idx, key, u64::from(call_no), &interp, &native)
                .expect("process #2 warm call");
            assert_eq!(out.tier, ExecutedTier::Tier0Interp { hits: call_no });
        }
        match service2.poll_once() {
            PollPromoteOutcome::Promoted { source, .. } => {
                assert_eq!(source, PromoteSource::StoreHit, "second process must reuse persisted CodeRecord");
            }
            other => panic!("expected Promoted(StoreHit), got {other:?}"),
        }
        assert_eq!(
            compiler.compiles.load(Ordering::Relaxed),
            compiles_before,
            "store hit must incur zero native recompilation"
        );
        assert_eq!(store.commits.load(Ordering::Relaxed), 1);
        assert_eq!(store.hits.load(Ordering::Relaxed), 1);
        let warm_native = runtime2
            .on_cold_call(slot_idx, key, 42, &interp, &native)
            .expect("process #2 native call");
        assert_eq!(warm_native.tier, ExecutedTier::Native { addr: expected_addr });
    }

    #[test]
    fn retry_after_worker_failure_cannot_requeue_a_drained_slot() {
        let runtime = Tier0DispatchRuntime::try_new(
            ShmRingConfig { req_capacity: 2, done_capacity: 2, slot_count: 1 },
            TEST_NATIVE_BASE,
            Tier0DispatchConfig::DEFAULT,
            blaze_own::testing::heap().shared(),
        ).expect("dispatch runtime");
        let key = item_key_for(0);
        let hits = runtime.config().osr_backedge_threshold;
        assert_eq!(runtime.on_loop_backedge(0, key, hits), OsrPollOutcome::Enqueued);
        let ring = runtime.ring();
        let req = ring.try_pop_request().expect("first request");
        ring.clear_pending(req.slot_idx);
        assert_eq!(runtime.slot_state(0).unwrap().kind(), SlotStateKind::ColdTier0);
        assert_eq!(runtime.on_loop_backedge(0, key, hits), OsrPollOutcome::Enqueued);
        assert_eq!(ring.try_pop_request(), Some(req));
        let done = super::PromoteDone { slot_idx: 0, native_offset: 64, code_len: 16, epoch: 7 };
        assert_eq!(ring.try_push_done(done), super::DonePushStatus::Pushed);
        assert_eq!(runtime.drain_ready_slots().swapped, 1);

        // Resume a second mutator that observed a cold slot before the drain.
        assert_eq!(
            ring.try_enqueue_if_cold(req, &runtime.slot_table()[0]),
            super::EnqueueStatus::AlreadyPending,
        );
        assert!(!ring.is_slot_pending(0));
        assert_eq!(ring.try_pop_request(), None);
        assert_eq!(runtime.slot_epoch(0), Some(7));
    }

    #[test]
    fn ring_full_resets_slot_to_cold_tier0_and_retries_at_next_stride() {
        // Hostile tiny request ring capacity = 2 so slot 2 hits RingFullDropped on threshold 4.
        let runtime = Tier0DispatchRuntime::try_new(
            ShmRingConfig { req_capacity: 2, done_capacity: 4, slot_count: 16 },
            TEST_NATIVE_BASE,
            Tier0DispatchConfig {
                hot_promote_threshold: 4,
                osr_backedge_threshold: 8,
                drain_batch_limit: 4,
            },
            blaze_own::testing::heap().shared(),
        )
        .expect("tiny-ring dispatch runtime");
        let interp = DeterministicInterp::new();
        let native = DeterministicNativeInvoker::new();
        let store = AtomicTestCodeStore::new();
        let compiler = DeterministicCompiler::new();
        let service = BackgroundPromoteService::new(runtime.ring(), &store, &compiler);

        // Fill both cells of the cap=2 request ring with slots 0 and 1.
        for slot in 0u32..2 {
            for _ in 0..4 {
                let out = runtime
                    .on_cold_call(slot, item_key_for(slot), 1, &interp, &native)
                    .expect("fill slot");
                assert_eq!(out.value, 3 + u64::from(slot));
            }
        }
        assert_eq!(runtime.metrics().promote_enqueued, 2);

        // Slot 2 hits threshold 4 while ring is full -> non-blocking drop, resets to ColdTier0!
        for _ in 0..4 {
            let out = runtime
                .on_cold_call(2, item_key_for(2), 1, &interp, &native)
                .expect("slot 2 call");
            assert_eq!(out.value, 5);
        }
        assert_eq!(runtime.metrics().promote_dropped_ring_full, 1);
        assert_eq!(runtime.metrics().blocking_waits, 0);
        assert_eq!(
            runtime.slot_state(2).unwrap().kind(),
            SlotStateKind::ColdTier0,
            "ring-full drop must reset slot from Promoting back to ColdTier0"
        );

        // Drain slots 0 and 1 on background service to free ring capacity.
        let batch = service.poll_batch(4);
        assert_eq!(batch.compiled_misses, 2);

        // Slot 2 reaches next hot stride (hit 8) and now enqueues cleanly!
        for _ in 0..4 {
            let out = runtime
                .on_cold_call(2, item_key_for(2), 1, &interp, &native)
                .expect("slot 2 retry stride");
            assert_eq!(out.value, 5);
        }
        assert_eq!(runtime.metrics().promote_enqueued, 3);
        assert_eq!(runtime.slot_state(2).unwrap().kind(), SlotStateKind::Promoting);
    }

    #[test]
    fn loop_backedge_osr_enqueues_nonblockingly_and_swaps_to_native() {
        let runtime = Tier0DispatchRuntime::try_new(
            ShmRingConfig { req_capacity: 4, done_capacity: 4, slot_count: 16 },
            TEST_NATIVE_BASE,
            Tier0DispatchConfig {
                hot_promote_threshold: 64,
                osr_backedge_threshold: 32,
                drain_batch_limit: 4,
            },
            blaze_own::testing::heap().shared(),
        )
        .expect("osr runtime");
        let store = AtomicTestCodeStore::new();
        let compiler = DeterministicCompiler::new();
        let service = BackgroundPromoteService::new(runtime.ring(), &store, &compiler);

        let slot = 9u32;
        let key = item_key_for(slot);
        assert_eq!(runtime.on_loop_backedge(slot, key, 31), OsrPollOutcome::BelowThreshold);
        assert_eq!(runtime.on_loop_backedge(slot, key, 32), OsrPollOutcome::Enqueued);
        assert_eq!(runtime.on_loop_backedge(slot, key, 64), OsrPollOutcome::AlreadyPending);

        let batch = service.poll_batch(4);
        assert_eq!(batch.compiled_misses, 1);

        let expected_addr = TEST_NATIVE_BASE + usize::try_from(u64::from(slot + 1) * 0x400).unwrap();
        assert_eq!(
            runtime.on_loop_backedge(slot, key, 96),
            OsrPollOutcome::NativeReady { addr: expected_addr }
        );
        assert_eq!(runtime.metrics().osr_enqueued, 1);
        assert_eq!(runtime.metrics().blocking_waits, 0);
    }

    #[test]
    fn concurrent_hot_calls_and_background_promotion_osr_swap_never_block() {
        let runtime = Tier0DispatchRuntime::try_new(
            ShmRingConfig { req_capacity: 4, done_capacity: 4, slot_count: 32 },
            TEST_NATIVE_BASE,
            Tier0DispatchConfig {
                hot_promote_threshold: 8,
                osr_backedge_threshold: 16,
                drain_batch_limit: 8,
            },
            blaze_own::testing::heap().shared(),
        )
        .expect("concurrent runtime");
        let interp = DeterministicInterp::new();
        let native = DeterministicNativeInvoker::new();
        let store = AtomicTestCodeStore::new();
        let compiler = DeterministicCompiler::new();
        let service = BackgroundPromoteService::new(runtime.ring(), &store, &compiler);
        let stop_bg = AtomicBool::new(false);

        std::thread::scope(|scope| {
            let bg = scope.spawn(|| {
                let clock = Monotonic::new();
                let deadline = Deadline::after(clock.now(), TEST_DEADLINE);
                while !stop_bg.load(Ordering::Acquire) {
                    let batch = service.poll_batch(4);
                    if batch.store_hits == 0 && batch.compiled_misses == 0 {
                        assert!(!deadline.passed(clock.now()), "background promote thread deadline");
                        std::thread::yield_now();
                    }
                }
            });

            // 4 foreground mutator threads calling slots 0..4 until every slot transitions to Native.
            for slot_idx in 0u32..4 {
                let rt = &runtime;
                let interp_ref = &interp;
                let native_ref = &native;
                scope.spawn(move || {
                    let clock = Monotonic::new();
                    let deadline = Deadline::after(clock.now(), TEST_DEADLINE);
                    let key = item_key_for(slot_idx);
                    let mut iter = 0u64;
                    loop {
                        let out = rt
                            .on_cold_call(slot_idx, key, iter, interp_ref, native_ref)
                            .expect("concurrent call");
                        assert_eq!(out.value, iter * 3 + u64::from(slot_idx));
                        if matches!(out.tier, ExecutedTier::Native { .. }) {
                            break;
                        }
                        iter = iter.saturating_add(1);
                        if iter >= 16 {
                            assert!(
                                !deadline.passed(clock.now()),
                                "slot {slot_idx} never transitioned to Native within deadline"
                            );
                            std::thread::yield_now();
                        }
                    }
                });
            }

            // Wait for all 4 mutator threads by ending their scope first? We joined them implicitly
            // at scope exit; stop `bg` once all 4 slots are Native.
            let clock = Monotonic::new();
            let deadline = Deadline::after(clock.now(), TEST_DEADLINE);
            loop {
                let all_native = (0u32..4)
                    .all(|s| runtime.slot_state(s).is_some_and(|st| st.kind() == SlotStateKind::Native));
                if all_native {
                    break;
                }
                assert!(!deadline.passed(clock.now()), "coordinator wait for all 4 native slots");
                std::thread::yield_now();
            }
            stop_bg.store(true, Ordering::Release);
            bg.join().expect("background promote worker join");
        });

        let metrics = runtime.metrics();
        assert_eq!(metrics.blocking_waits, 0);
        assert!(metrics.native_executions >= 4);
        assert_eq!(metrics.slot_swaps_to_native, 4);
    }
}
