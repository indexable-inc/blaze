//! Checkpointed Time-Travel & Reverse-Stepping Engine.
//!
//! Generic over any deterministic sans-IO target implementing [`ReplayableState`], designed for
//! direct compatibility with `LinuxSentry` (`SentrySnapshot`), `bstd::actors` (`SimActorRuntime`),
//! and `blaze-core::sim` with **zero heap allocation** and **O(1) COW snapshot restores**.
//!
//! # Bounded Memory on Million-Event Traces
//! [`CheckpointRing`] captures periodic checkpoints every `K` events (`checkpoint_interval`) and
//! applies logarithmic/binary thinning when full: checkpoint `0` (initial state) is permanently
//! anchored, the recent tail stays dense for instant `step_back(1..K)`, and older checkpoints thin
//! by merging the smallest adjacent gap (`K -> 2K -> 4K -> 8K -> ...`).

#![blaze::sans_io]

use core::fmt;

use crate::log::{BoundaryEvent, EventSeq, HEADER_LEN, ReplayError, ReplayReader, VerifiedLog};
use crate::tab::{
    CheckpointSummary, TabBuf, WatchChange, format_timeline_tab, format_watch_tab,
};

/// Default periodic checkpoint interval (every 16 events).
pub const DEFAULT_CHECKPOINT_INTERVAL: u64 = 16;

/// Default maximum checkpoints held in [`CheckpointRing`] (64 slots covers multi-million-event
/// traces via logarithmic thinning with strictly bounded memory).
pub const DEFAULT_MAX_CHECKPOINTS: usize = 64;

/// Execution outcome returned by [`ReplayableState::apply`] for a single boundary event.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum StepOutcome {
    /// Execution remains live and ready for the next boundary event.
    Continue,
    /// Execution exited cleanly with exit code `code`.
    Halted { code: i32 },
    /// Execution trapped (e.g. panic, assertion failure, fault) with typed trap code `code`.
    Trapped { code: u32 },
}

impl StepOutcome {
    /// Canonical `blaze-tab` label for this outcome.
    #[inline]
    #[must_use]
    pub const fn label(self) -> &'static str {
        match self {
            StepOutcome::Continue => "Continue",
            StepOutcome::Halted { .. } => "Halted",
            StepOutcome::Trapped { .. } => "Trapped",
        }
    }
}

/// Deterministic sans-IO target state driven by [`ReplayEngine`].
///
/// Matches `LinuxSentry`'s `snapshot()`/`restore_from()` COW snapshot contract, `SimActorRuntime`,
/// and `blaze-core::sim` worlds.
pub trait ReplayableState {
    /// O(1) COW or compact value snapshot of the full deterministic target state.
    type Snapshot;

    /// Deterministically applies boundary event `ev` at sequence number `seq`.
    fn apply(&mut self, seq: EventSeq, ev: &BoundaryEvent<'_>) -> StepOutcome;

    /// Captures a snapshot of the current target state.
    fn snapshot(&self) -> Self::Snapshot;

    /// Restores the target state bit-for-bit from a previously captured snapshot.
    fn restore(&mut self, snap: &Self::Snapshot);

    /// Returns a 32-byte deterministic BLAKE3 digest of the full target state for bit-for-bit
    /// divergence detection and O(log N) bisection.
    fn state_digest(&self) -> [u8; 32];
}

/// Configuration for [`ReplayEngine`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ReplayConfig {
    /// Periodic checkpoint cadence in events (clamped to `>= 1`).
    pub checkpoint_interval: u64,
}

impl ReplayConfig {
    /// Default replay engine configuration (`checkpoint_interval = 16`).
    pub const DEFAULT: ReplayConfig = ReplayConfig { checkpoint_interval: DEFAULT_CHECKPOINT_INTERVAL };

    /// Creates a configuration with explicit checkpoint interval (clamped to `>= 1`).
    #[inline]
    #[must_use]
    pub const fn new(checkpoint_interval: u64) -> Self {
        let interval = if checkpoint_interval == 0 { 1 } else { checkpoint_interval };
        Self { checkpoint_interval: interval }
    }
}

impl Default for ReplayConfig {
    fn default() -> Self {
        Self::DEFAULT
    }
}

/// One stored checkpoint inside [`CheckpointRing`].
#[derive(Clone, Debug)]
pub struct Checkpoint<Snap> {
    /// Number of events applied when this checkpoint was captured (`0` = initial state).
    pub applied_count: u64,
    /// Byte offset in the `BZRL01` buffer where the next event starts (`HEADER_LEN` at `0`).
    pub byte_offset: usize,
    /// BLAKE3 chain hash immediately prior to event `applied_count`.
    pub chain_hash: [u8; 32],
    /// State digest returned by [`ReplayableState::state_digest`] at `applied_count`.
    pub state_digest: [u8; 32],
    /// Most recent [`StepOutcome`] at this checkpoint.
    pub last_outcome: StepOutcome,
    /// Captured O(1) COW snapshot of the target state.
    pub snapshot: Snap,
}

/// Fixed-capacity checkpoint ring with logarithmic/binary thinning.
///
/// Maintains strictly ascending `applied_count` order, permanently anchors `applied_count == 0`,
/// preserves a dense recent tail for fast `step_back`, and thins older checkpoints by merging
/// adjacent pairs with the smallest span (`K -> 2K -> 4K -> 8K -> ...`).
#[derive(Debug)]
pub struct CheckpointRing<Snap, const MAX_CHECKPOINTS: usize = DEFAULT_MAX_CHECKPOINTS> {
    slots: [Option<Checkpoint<Snap>>; MAX_CHECKPOINTS],
    len: usize,
    evictions: u64,
}

impl<Snap, const MAX_CHECKPOINTS: usize> CheckpointRing<Snap, MAX_CHECKPOINTS> {
    /// Creates an empty checkpoint ring (`MAX_CHECKPOINTS >= 2`).
    #[must_use]
    pub const fn new() -> Self {
        const {
            assert!(MAX_CHECKPOINTS >= 2, "MAX_CHECKPOINTS must be at least 2");
        }
        Self { slots: [const { None }; MAX_CHECKPOINTS], len: 0, evictions: 0 }
    }

    /// Number of live checkpoints currently stored.
    #[inline]
    #[must_use]
    pub const fn len(&self) -> usize {
        self.len
    }

    /// True if no checkpoints have been inserted yet.
    #[inline]
    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Total number of interior checkpoints evicted by logarithmic thinning.
    #[inline]
    #[must_use]
    pub const fn evictions(&self) -> u64 {
        self.evictions
    }

    /// Returns the checkpoint at sorted index `idx`.
    #[inline]
    #[must_use]
    pub fn get(&self, idx: usize) -> Option<&Checkpoint<Snap>> {
        if idx < self.len {
            self.slots[idx].as_ref()
        } else {
            None
        }
    }

    /// Finds the sorted index of the highest checkpoint with `applied_count <= target_applied`.
    #[must_use]
    pub fn index_at_or_before(&self, target_applied: u64) -> Option<usize> {
        if self.len == 0 {
            return None;
        }
        let mut lo = 0usize;
        let mut hi = self.len;
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            let count = match &self.slots[mid] {
                Some(cp) => cp.applied_count,
                None => return None,
            };
            if count <= target_applied {
                lo = mid + 1;
            } else {
                hi = mid;
            }
        }
        lo.checked_sub(1)
    }

    /// Returns the highest checkpoint with `applied_count <= target_applied`.
    #[inline]
    #[must_use]
    pub fn nearest_at_or_before(&self, target_applied: u64) -> Option<&Checkpoint<Snap>> {
        let idx = self.index_at_or_before(target_applied)?;
        self.get(idx)
    }

    /// Inserts `cp` in strictly ascending `applied_count` order, deduplicating exact matches and
    /// applying logarithmic/binary thinning when at capacity.
    pub fn insert(&mut self, cp: Checkpoint<Snap>) {
        // Binary search for exact match or insertion position.
        let mut lo = 0usize;
        let mut hi = self.len;
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            let existing = match &self.slots[mid] {
                Some(entry) => entry.applied_count,
                None => break,
            };
            if existing == cp.applied_count {
                // Already checkpointed at this exact event count.
                return;
            }
            if existing < cp.applied_count {
                lo = mid + 1;
            } else {
                hi = mid;
            }
        }

        if self.len == MAX_CHECKPOINTS {
            let evict_idx = self.pick_thinning_victim();
            for j in evict_idx..(self.len - 1) {
                self.slots[j] = self.slots[j + 1].take();
            }
            self.len -= 1;
            self.evictions = self.evictions.saturating_add(1);
            if evict_idx < lo {
                lo -= 1;
            }
        }

        let mut j = self.len;
        while j > lo {
            self.slots[j] = self.slots[j - 1].take();
            j -= 1;
        }
        self.slots[lo] = Some(cp);
        self.len += 1;
    }

    /// Selects an interior checkpoint index to evict under logarithmic/binary thinning:
    /// - Index `0` (`applied_count == 0`) is NEVER evicted.
    /// - The newest tail (`recent_keep`) stays dense for fast `step_back`.
    /// - Among older interior entries, the slot whose removal creates the smallest merged gap
    ///   `slots[i + 1].applied_count - slots[i - 1].applied_count` is evicted (ties broken toward
    ///   smaller/older `i`), yielding power-of-two spacing across long traces.
    fn pick_thinning_victim(&self) -> usize {
        if self.len <= 2 {
            return self.len.saturating_sub(1);
        }
        let recent_keep = (MAX_CHECKPOINTS / 4).min(self.len.saturating_sub(2));
        let search_end = (self.len - 1).saturating_sub(recent_keep);
        let upper = if search_end > 1 { search_end } else { self.len - 1 };

        let mut best_idx = 1usize;
        let mut best_merged_gap = u64::MAX;
        for i in 1..upper {
            let prev_count = match &self.slots[i - 1] {
                Some(cp) => cp.applied_count,
                None => continue,
            };
            let next_count = match &self.slots[i + 1] {
                Some(cp) => cp.applied_count,
                None => continue,
            };
            let merged_gap = next_count.saturating_sub(prev_count);
            if merged_gap < best_merged_gap {
                best_merged_gap = merged_gap;
                best_idx = i;
            }
        }
        best_idx
    }
}

impl<Snap, const MAX_CHECKPOINTS: usize> Default for CheckpointRing<Snap, MAX_CHECKPOINTS> {
    fn default() -> Self {
        Self::new()
    }
}

/// Result of [`ReplayEngine::bisect_divergence`] pinpointing the exact first diverging event.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct DivergenceReport {
    /// Exact first [`EventSeq`] where actual state digest diverged from expected.
    pub seq: EventSeq,
    /// Expected 32-byte state digest at `seq`.
    pub expected_digest: [u8; 32],
    /// Actual 32-byte state digest produced at `seq`.
    pub actual_digest: [u8; 32],
    /// Number of binary-search state-digest probes executed (`O(log N)`).
    pub probes: u32,
}

/// Result returned by [`ReplayEngine::watch_expr`], surfacing both recorded and total changes so
/// callers can detect when `out_changes` saturated.
#[derive(Clone, Debug)]
pub struct WatchResult<const N: usize> {
    /// Number of transitions stored into the caller's `out_changes` slice.
    pub recorded: usize,
    /// Total number of value transitions observed across `from_seq..=to_seq`.
    pub total_changes: usize,
    /// Formatted `blaze-tab` watchpoint report covering the recorded transitions.
    pub tab: TabBuf<N>,
}

/// Checkpointed time-travel & reverse-stepping replay engine over a verified `BZRL01` trace.
pub struct ReplayEngine<'a, S: ReplayableState, const MAX_CHECKPOINTS: usize = DEFAULT_MAX_CHECKPOINTS> {
    log: VerifiedLog<'a>,
    state: S,
    reader: ReplayReader<'a>,
    applied_count: u64,
    last_outcome: StepOutcome,
    checkpoint_interval: u64,
    checkpoints: CheckpointRing<S::Snapshot, MAX_CHECKPOINTS>,
}

impl<S, const MAX_CHECKPOINTS: usize> fmt::Debug for ReplayEngine<'_, S, MAX_CHECKPOINTS>
where
    S: ReplayableState + fmt::Debug,
    S::Snapshot: fmt::Debug,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ReplayEngine")
            .field("applied_count", &self.applied_count)
            .field("total_events", &self.log.event_count())
            .field("last_outcome", &self.last_outcome)
            .field("checkpoint_interval", &self.checkpoint_interval)
            .field("checkpoint_count", &self.checkpoints.len())
            .field("state", &self.state)
            .finish()
    }
}

impl<'a, S: ReplayableState, const MAX_CHECKPOINTS: usize> ReplayEngine<'a, S, MAX_CHECKPOINTS> {
    /// Constructs a replay engine at initial state (`applied_events() == 0`) with default settings.
    #[must_use]
    pub fn new(log: VerifiedLog<'a>, initial_state: S) -> Self {
        Self::with_config(log, initial_state, ReplayConfig::DEFAULT)
    }

    /// Constructs a replay engine with explicit [`ReplayConfig`], capturing the permanent anchor
    /// checkpoint at `applied_count == 0`.
    #[must_use]
    pub fn with_config(log: VerifiedLog<'a>, initial_state: S, config: ReplayConfig) -> Self {
        let interval = if config.checkpoint_interval == 0 { 1 } else { config.checkpoint_interval };
        let initial_digest = initial_state.state_digest();
        let initial_snap = initial_state.snapshot();
        let mut checkpoints = CheckpointRing::<S::Snapshot, MAX_CHECKPOINTS>::new();
        checkpoints.insert(Checkpoint {
            applied_count: 0,
            byte_offset: HEADER_LEN,
            chain_hash: log.header().header_digest,
            state_digest: initial_digest,
            last_outcome: StepOutcome::Continue,
            snapshot: initial_snap,
        });
        let reader = log.reader();
        Self {
            log,
            state: initial_state,
            reader,
            applied_count: 0,
            last_outcome: StepOutcome::Continue,
            checkpoint_interval: interval,
            checkpoints,
        }
    }

    /// Shared reference to the current target state.
    #[inline]
    #[must_use]
    pub const fn state(&self) -> &S {
        &self.state
    }

    /// Current deterministic 32-byte state digest.
    #[inline]
    #[must_use]
    pub fn state_digest(&self) -> [u8; 32] {
        self.state.state_digest()
    }

    /// Underlying verified `BZRL01` log.
    #[inline]
    #[must_use]
    pub const fn log(&self) -> &VerifiedLog<'a> {
        &self.log
    }

    /// Total number of boundary events in the log.
    #[inline]
    #[must_use]
    pub const fn total_events(&self) -> u64 {
        self.log.event_count()
    }

    /// Number of boundary events applied so far (`0..=total_events()`).
    #[inline]
    #[must_use]
    pub const fn applied_events(&self) -> u64 {
        self.applied_count
    }

    /// Most recently applied [`EventSeq`], or `None` when positioned at the initial state (`0`).
    #[inline]
    #[must_use]
    pub const fn current_seq(&self) -> Option<EventSeq> {
        match self.applied_count.checked_sub(1) {
            Some(seq) => Some(EventSeq(seq)),
            None => None,
        }
    }

    /// Most recent [`StepOutcome`] returned by [`ReplayableState::apply`].
    #[inline]
    #[must_use]
    pub const fn last_outcome(&self) -> StepOutcome {
        self.last_outcome
    }

    /// Number of live checkpoints retained in the checkpoint ring.
    #[inline]
    #[must_use]
    pub const fn checkpoint_count(&self) -> usize {
        self.checkpoints.len()
    }

    /// Number of checkpoints thinned/evicted by logarithmic thinning so far.
    #[inline]
    #[must_use]
    pub const fn checkpoint_evictions(&self) -> u64 {
        self.checkpoints.evictions()
    }

    /// Replays forward from the current position until the end of the trace.
    pub fn replay_all(&mut self) -> Result<StepOutcome, ReplayError> {
        let total = self.log.event_count();
        self.goto_applied(total)
    }

    /// Restores the initial state before event `#0` (`applied_events() == 0`).
    pub fn goto_initial(&mut self) -> Result<(), ReplayError> {
        self.restore_checkpoint_slot(0)
    }

    /// Moves deterministically to the exact state immediately after applying `target_seq`
    /// (`applied_events() == target_seq.0 + 1`).
    pub fn goto_seq(&mut self, target_seq: EventSeq) -> Result<StepOutcome, ReplayError> {
        let total = self.log.event_count();
        if target_seq.0 >= total {
            return Err(ReplayError::SeqOutOfBounds { requested: target_seq.0, total_events: total });
        }
        let target_applied = target_seq
            .0
            .checked_add(1)
            .ok_or(ReplayError::SequenceOverflow)?;
        self.goto_applied(target_applied)
    }

    /// Moves deterministically to `target_applied` applied events (`0..=total_events()`),
    /// jumping to the nearest checkpoint at or before `target_applied` and replaying forward.
    pub fn goto_applied(&mut self, target_applied: u64) -> Result<StepOutcome, ReplayError> {
        let total = self.log.event_count();
        if target_applied > total {
            return Err(ReplayError::SeqOutOfBounds { requested: target_applied, total_events: total });
        }
        if target_applied == self.applied_count {
            return Ok(self.last_outcome);
        }

        if target_applied < self.applied_count {
            let slot_idx = self.checkpoints.index_at_or_before(target_applied).unwrap_or(0);
            self.restore_checkpoint_slot(slot_idx)?;
        } else if let Some(slot_idx) = self.checkpoints.index_at_or_before(target_applied)
            && let Some(cp) = self.checkpoints.get(slot_idx)
            && cp.applied_count > self.applied_count
        {
            self.restore_checkpoint_slot(slot_idx)?;
        }

        while self.applied_count < target_applied {
            self.step_one_internal()?;
        }
        Ok(self.last_outcome)
    }

    /// Advances forward by up to `n` events (clamped to end of trace), returning the number of
    /// events actually stepped.
    pub fn step_forward(&mut self, n: u64) -> Result<u64, ReplayError> {
        let total = self.log.event_count();
        let target = self.applied_count.saturating_add(n).min(total);
        let moved = target.saturating_sub(self.applied_count);
        let _ = self.goto_applied(target)?;
        Ok(moved)
    }

    /// Steps backward by up to `n` events (clamped to initial state `0`) by restoring the nearest
    /// prior checkpoint and replaying forward deterministically. Returns events stepped backward.
    pub fn step_back(&mut self, n: u64) -> Result<u64, ReplayError> {
        let target = self.applied_count.saturating_sub(n);
        let moved = self.applied_count.saturating_sub(target);
        let _ = self.goto_applied(target)?;
        Ok(moved)
    }

    /// Reverse-searches from the current position for a predicate transition or prior match:
    ///
    /// - If `predicate(&self.state)` is currently **`true`** (the canonical monotonic/latched
    ///   invariant-broken or fault-flag case): uses O(log C) binary search across checkpoints
    ///   followed by a single checkpoint-interval scan to pinpoint the **exact `false -> true`
    ///   transition [`EventSeq`]** (for monotonic predicates, this is the unique earliest
    ///   violation), positioning the engine at that exact event. Returns `Ok(None)` (restoring
    ///   original position) if `predicate` was already `true` at initial state `0`.
    /// - If `predicate(&self.state)` is currently **`false`** (transient condition): scans
    ///   checkpoint intervals backwards from the current position and positions the engine at the
    ///   **latest prior [`EventSeq`]** where `predicate` evaluated to `true` (or restores original
    ///   position and returns `Ok(None)` if it never held).
    pub fn reverse_until<P>(&mut self, mut predicate: P) -> Result<Option<EventSeq>, ReplayError>
    where
        P: FnMut(&S) -> bool,
    {
        let start_applied = self.applied_count;
        if start_applied == 0 {
            return Ok(None);
        }

        if predicate(&self.state) {
            // Currently true: locate exact false -> true transition via O(log C) checkpoint bisection.
            self.restore_checkpoint_slot(0)?;
            if predicate(&self.state) {
                let _ = self.goto_applied(start_applied)?;
                return Ok(None);
            }

            let cp_max = self.checkpoints.index_at_or_before(start_applied).unwrap_or(0);
            let (bracket_lo_slot, bracket_hi_applied) = if cp_max == 0 {
                (0usize, start_applied)
            } else {
                self.restore_checkpoint_slot(cp_max)?;
                if !predicate(&self.state) {
                    // Transition happened strictly after the latest checkpoint <= start_applied.
                    (cp_max, start_applied)
                } else {
                    // Binary search checkpoints in [0, cp_max] where pred(0)==false, pred(cp_max)==true.
                    let mut lo = 0usize;
                    let mut hi = cp_max;
                    while lo + 1 < hi {
                        let mid = lo + (hi - lo) / 2;
                        self.restore_checkpoint_slot(mid)?;
                        if predicate(&self.state) {
                            hi = mid;
                        } else {
                            lo = mid;
                        }
                    }
                    let hi_applied = self
                        .checkpoints
                        .get(hi)
                        .map(|cp| cp.applied_count)
                        .unwrap_or(start_applied);
                    (lo, hi_applied)
                }
            };

            self.restore_checkpoint_slot(bracket_lo_slot)?;
            while self.applied_count < bracket_hi_applied {
                let seq = self.step_one_internal()?;
                if predicate(&self.state) {
                    return Ok(Some(seq));
                }
            }

            // Non-monotonic fallback (predicate was true at start_applied, false across bracket):
            let _ = self.goto_applied(start_applied)?;
            return Ok(self.current_seq());
        }

        // Currently false: scan backwards chunk-by-chunk across checkpoint intervals.
        let mut seg_end = start_applied;

        loop {
            let cp_idx = self.checkpoints.index_at_or_before(seg_end.saturating_sub(1)).unwrap_or(0);
            let cp_applied = self.checkpoints.get(cp_idx).map(|cp| cp.applied_count).unwrap_or(0);
            self.restore_checkpoint_slot(cp_idx)?;
            let mut last_match: Option<EventSeq> = None;
            while self.applied_count < seg_end {
                let seq = self.step_one_internal()?;
                if predicate(&self.state) {
                    last_match = Some(seq);
                }
            }
            if let Some(found) = last_match {
                let _ = self.goto_seq(found)?;
                return Ok(Some(found));
            }
            if cp_applied == 0 {
                let _ = self.goto_applied(start_applied)?;
                return Ok(None);
            }
            seg_end = cp_applied;
        }
    }

    /// Reverse-watchpoint: finds the exact [`EventSeq`] that most recently changed `extract(&state)`
    /// to its current value, positioning the engine at that event.
    ///
    /// Returns `Ok(None)` (leaving the engine at its original position) if `extract` has held the
    /// same value since the initial state `0`.
    pub fn reverse_until_changed<V, F>(&mut self, mut extract: F) -> Result<Option<EventSeq>, ReplayError>
    where
        V: PartialEq,
        F: FnMut(&S) -> V,
    {
        let start_applied = self.applied_count;
        if start_applied == 0 {
            return Ok(None);
        }
        let target_val = extract(&self.state);
        let mut seg_end = start_applied;

        loop {
            let cp_idx = self.checkpoints.index_at_or_before(seg_end.saturating_sub(1)).unwrap_or(0);
            let cp_applied = self.checkpoints.get(cp_idx).map(|cp| cp.applied_count).unwrap_or(0);
            self.restore_checkpoint_slot(cp_idx)?;
            let mut last_diff_applied: Option<u64> = None;
            if extract(&self.state) != target_val {
                last_diff_applied = Some(self.applied_count);
            }
            while self.applied_count < seg_end {
                let _ = self.step_one_internal()?;
                if self.applied_count < start_applied && extract(&self.state) != target_val {
                    last_diff_applied = Some(self.applied_count);
                }
            }
            if let Some(diff_applied) = last_diff_applied {
                // `diff_applied` was the latest state with value != target_val, so applying
                // `EventSeq(diff_applied)` transitioned it to `target_val`.
                let change_seq = EventSeq(diff_applied);
                let _ = self.goto_seq(change_seq)?;
                return Ok(Some(change_seq));
            }
            if cp_applied == 0 {
                let _ = self.goto_applied(start_applied)?;
                return Ok(None);
            }
            seg_end = cp_applied;
        }
    }

    /// Binary-searches `O(log N)` points against `expected_digests` (where `expected_digests[i]`
    /// is the expected 32-byte `state_digest()` immediately after applying `EventSeq(i)`) to
    /// pinpoint the exact first event where two executions diverged.
    pub fn bisect_divergence(
        &mut self,
        expected_digests: &[[u8; 32]],
    ) -> Result<Option<DivergenceReport>, ReplayError> {
        if expected_digests.is_empty() {
            return Ok(None);
        }
        let count_u64 = u64::try_from(expected_digests.len()).map_err(|_| ReplayError::SequenceOverflow)?;
        let total = self.log.event_count();
        if count_u64 > total {
            return Err(ReplayError::SeqOutOfBounds { requested: count_u64 - 1, total_events: total });
        }
        let end_seq = EventSeq(count_u64 - 1);
        self.bisect_divergence_with(end_seq, |seq| {
            let idx = usize::try_from(seq.0).unwrap_or(0);
            expected_digests[idx]
        })
    }

    /// Binary-searches `O(log N)` points across `EventSeq(0)..=end_seq` against an expected-digest
    /// oracle `expected_at` to pinpoint the exact first diverging [`EventSeq`].
    ///
    /// Assumes deterministic full-state digests where divergence persists through `end_seq`.
    pub fn bisect_divergence_with<F>(
        &mut self,
        end_seq: EventSeq,
        mut expected_at: F,
    ) -> Result<Option<DivergenceReport>, ReplayError>
    where
        F: FnMut(EventSeq) -> [u8; 32],
    {
        let total = self.log.event_count();
        if end_seq.0 >= total {
            return Err(ReplayError::SeqOutOfBounds { requested: end_seq.0, total_events: total });
        }

        let mut probes: u32 = 0;

        // Probe endpoint first: if identical, no divergence at `end_seq`.
        let _ = self.goto_seq(end_seq)?;
        probes = probes.saturating_add(1);
        let mut actual_at_hi = self.state.state_digest();
        let mut expected_at_hi = expected_at(end_seq);
        if actual_at_hi == expected_at_hi {
            return Ok(None);
        }

        // Probe event #0: if already divergent, event #0 is the first divergence.
        let _ = self.goto_seq(EventSeq::ZERO)?;
        probes = probes.saturating_add(1);
        let actual_at_zero = self.state.state_digest();
        let expected_at_zero = expected_at(EventSeq::ZERO);
        if actual_at_zero != expected_at_zero {
            return Ok(Some(DivergenceReport {
                seq: EventSeq::ZERO,
                expected_digest: expected_at_zero,
                actual_digest: actual_at_zero,
                probes,
            }));
        }

        // Invariant: digest(lo) == expected(lo), digest(hi) != expected(hi).
        let mut lo = 0u64;
        let mut hi = end_seq.0;
        while lo + 1 < hi {
            let mid = lo + (hi - lo) / 2;
            let mid_seq = EventSeq(mid);
            let _ = self.goto_seq(mid_seq)?;
            probes = probes.saturating_add(1);
            let actual = self.state.state_digest();
            let expected = expected_at(mid_seq);
            if actual == expected {
                lo = mid;
            } else {
                hi = mid;
                actual_at_hi = actual;
                expected_at_hi = expected;
            }
        }

        let diverge_seq = EventSeq(hi);
        let _ = self.goto_seq(diverge_seq)?;
        Ok(Some(DivergenceReport {
            seq: diverge_seq,
            expected_digest: expected_at_hi,
            actual_digest: actual_at_hi,
            probes,
        }))
    }

    /// Evaluates watched integer expression `extract` across `from_seq..=to_seq`, capturing up to
    /// `out_changes.len()` value transitions into `out_changes` and returning a [`WatchResult`]
    /// with both `recorded` and `total_changes` (so saturation is always observable) plus the
    /// formatted `blaze-tab` report.
    pub fn watch_expr<F, const N: usize>(
        &mut self,
        expr_name: &str,
        from_seq: EventSeq,
        to_seq: EventSeq,
        mut extract: F,
        out_changes: &mut [WatchChange],
    ) -> Result<WatchResult<N>, ReplayError>
    where
        F: FnMut(&S) -> i64,
    {
        let total = self.log.event_count();
        if to_seq.0 >= total {
            return Err(ReplayError::SeqOutOfBounds { requested: to_seq.0, total_events: total });
        }
        if from_seq > to_seq {
            return Ok(WatchResult {
                recorded: 0,
                total_changes: 0,
                tab: format_watch_tab::<N>(expr_name, &[]),
            });
        }

        // Position right before `from_seq` (`applied_count = from_seq.0`).
        let _ = self.goto_applied(from_seq.0)?;
        let mut prev_value = extract(&self.state);
        let mut recorded = 0usize;
        let mut total_changes = 0usize;

        let target_applied = to_seq.0.checked_add(1).ok_or(ReplayError::SequenceOverflow)?;
        while self.applied_count < target_applied {
            let (seq, kind) = self.step_one_with_kind()?;
            let new_value = extract(&self.state);
            if new_value != prev_value {
                total_changes = total_changes.saturating_add(1);
                if recorded < out_changes.len() {
                    out_changes[recorded] = WatchChange {
                        seq,
                        event_kind: kind,
                        prev_value,
                        new_value,
                        state_digest: self.state.state_digest(),
                    };
                    recorded += 1;
                }
                prev_value = new_value;
            }
        }

        let tab = format_watch_tab::<N>(expr_name, &out_changes[..recorded]);
        Ok(WatchResult { recorded, total_changes, tab })
    }

    /// Renders a crisp `blaze-tab` timeline summary of the current replay position, state digest,
    /// current & final chain hashes, and retained checkpoint table.
    #[must_use]
    pub fn timeline_summary<const N: usize>(&self) -> TabBuf<N> {
        let mut rows = [CheckpointSummary {
            applied_count: 0,
            byte_offset: 0,
            state_digest: [0u8; 32],
            outcome: "Continue",
        }; MAX_CHECKPOINTS];
        let mut count = 0usize;
        while count < self.checkpoints.len() {
            if let Some(cp) = self.checkpoints.get(count) {
                rows[count] = CheckpointSummary {
                    applied_count: cp.applied_count,
                    byte_offset: cp.byte_offset,
                    state_digest: cp.state_digest,
                    outcome: cp.last_outcome.label(),
                };
            }
            count += 1;
        }
        let digest = self.state.state_digest();
        let cur_chain = self.reader.chain_hash();
        format_timeline_tab::<N>(&self.log, self.applied_count, &cur_chain, &digest, &rows[..count])
    }

    fn step_one_internal(&mut self) -> Result<EventSeq, ReplayError> {
        let (seq, _) = self.step_one_with_kind()?;
        Ok(seq)
    }

    fn step_one_with_kind(&mut self) -> Result<(EventSeq, &'static str), ReplayError> {
        let Some(rec) = self.reader.next_event()? else {
            return Err(ReplayError::UnexpectedEndOfLog { expected_seq: EventSeq(self.applied_count) });
        };
        let kind = rec.event.kind_name();
        let outcome = self.state.apply(rec.seq, &rec.event);
        self.applied_count = self.applied_count.checked_add(1).ok_or(ReplayError::SequenceOverflow)?;
        self.last_outcome = outcome;

        if self.applied_count % self.checkpoint_interval == 0 {
            let cp = Checkpoint {
                applied_count: self.applied_count,
                byte_offset: rec.next_offset,
                chain_hash: rec.chain_hash,
                state_digest: self.state.state_digest(),
                last_outcome: outcome,
                snapshot: self.state.snapshot(),
            };
            self.checkpoints.insert(cp);
        }
        Ok((rec.seq, kind))
    }

    fn restore_checkpoint_slot(&mut self, slot_idx: usize) -> Result<(), ReplayError> {
        let Some(cp) = self.checkpoints.get(slot_idx) else {
            return Err(ReplayError::InvalidCheckpointOffset {
                offset: slot_idx,
                log_len: self.log.as_bytes().len(),
            });
        };
        let applied_count = cp.applied_count;
        let byte_offset = cp.byte_offset;
        let chain_hash = cp.chain_hash;
        let last_outcome = cp.last_outcome;
        let new_reader = self.log.reader_at(byte_offset, applied_count, chain_hash)?;
        self.state.restore(&cp.snapshot);
        self.reader = new_reader;
        self.applied_count = applied_count;
        self.last_outcome = last_outcome;
        Ok(())
    }
}
