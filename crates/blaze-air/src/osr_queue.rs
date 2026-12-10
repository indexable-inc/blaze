//! Zero-stall async background tier-up queue and lock-free loop-safepoint OSR swap table.
//!
//! Pure `#![no_std]`, `#![forbid(unsafe_code)]`, `#![blaze::sans_io]` design:
//! - [`CompiledSlot`] packs `(tier, persist_pending, osr_ready, osr_entry, code_id, version)` into
//!   a single 8-byte `AtomicU64` (8 slots per cache line), so a foreground `#[blaze::hot_loop]`
//!   safepoint checks [`BackgroundTierQueue::poll_osr_swap`] in **1 atomic Acquire load** with
//!   zero locks and zero heap allocations.
//! - [`BackgroundTierQueue`] is a bounded LPT/hottest-first priority queue that deduplicates
//!   in-flight and pending compile requests by `(FnId, ExecTier)`, pops the highest-heat
//!   (`backedges * 16 + calls`) function first, publishes completed code atomically, and flags
//!   the compiled `CodeRecord` as `persist_ready` for persistent store writeback so run #2 starts
//!   immediately at Tier-2.
#![forbid(unsafe_code)]
#![blaze::sans_io]

use core::fmt;
use core::sync::atomic::{AtomicU64, Ordering};

use blaze_own::cap::Vec;
use blaze_own::{Alloc, AllocFailure, DropWith, LinearGuard};

use crate::tier_policy::{ExecTier, FnId, LoopId};

/// 24-bit compiled `CodeRecord` table identifier packed inside [`CompiledSlot`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(transparent)]
pub struct CodeId(pub u32);

impl CodeId {
    /// Largest value representable in [`CompiledSlot`]'s 24-bit `code_id` field (`16_777_215`).
    pub const MAX_PACKED: u32 = (1 << 24) - 1;
}

/// 20-bit OSR entry point index packed inside [`CompiledSlot`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(transparent)]
pub struct OsrEntry(pub u32);

impl OsrEntry {
    /// Largest value representable in [`CompiledSlot`]'s 20-bit `osr_entry` field (`1_048_575`).
    pub const MAX_PACKED: u32 = (1 << 20) - 1;
}

/// Identifies a loop safepoint (`#[blaze::hot_loop]`) eligible for on-stack replacement.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct OsrSafePointId {
    pub fn_id: FnId,
    pub loop_id: LoopId,
}

/// Decoded atomic snapshot of a [`CompiledSlot`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SlotSnapshot {
    pub tier: ExecTier,
    pub persist_pending: bool,
    pub osr_ready: bool,
    pub osr_entry: OsrEntry,
    pub code_id: CodeId,
    pub version: u16,
}

/// Published OSR transfer target observed by a foreground loop safepoint.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OsrTarget {
    pub safepoint: OsrSafePointId,
    pub tier: ExecTier,
    pub code_id: CodeId,
    pub osr_entry: OsrEntry,
    pub version: u16,
    /// `true` when the newly compiled `CodeRecord` is queued for persistent store writeback.
    pub persist_ready: bool,
}

const TIER_MASK: u64 = 0x3;
const PERSIST_PENDING_BIT: u64 = 1 << 2;
const OSR_READY_BIT: u64 = 1 << 3;
const OSR_ENTRY_SHIFT: u32 = 4;
const OSR_ENTRY_MASK: u64 = 0xF_FFFF;
const CODE_ID_SHIFT: u32 = 24;
const CODE_ID_MASK: u64 = 0xFF_FFFF;
const VERSION_SHIFT: u32 = 48;
const VERSION_MASK: u64 = 0xFFFF;

#[inline]
const fn low_u32(masked: u64) -> u32 {
    let b = masked.to_le_bytes();
    u32::from_le_bytes([b[0], b[1], b[2], b[3]])
}

#[inline]
const fn low_u16(masked: u64) -> u16 {
    let b = masked.to_le_bytes();
    u16::from_le_bytes([b[0], b[1]])
}

#[inline]
const fn pack_slot(snap: SlotSnapshot) -> u64 {
    let tier = u64::from(snap.tier.to_u8()) & TIER_MASK;
    let persist = if snap.persist_pending { PERSIST_PENDING_BIT } else { 0 };
    let ready = if snap.osr_ready { OSR_READY_BIT } else { 0 };
    let entry = (u64::from(snap.osr_entry.0) & OSR_ENTRY_MASK) << OSR_ENTRY_SHIFT;
    let code = (u64::from(snap.code_id.0) & CODE_ID_MASK) << CODE_ID_SHIFT;
    let ver = (u64::from(snap.version) & VERSION_MASK) << VERSION_SHIFT;
    tier | persist | ready | entry | code | ver
}

#[inline]
const fn unpack_slot(raw: u64) -> SlotSnapshot {
    let tier_byte = raw.to_le_bytes()[0] & 0x3;
    let tier = match ExecTier::from_u8(tier_byte) {
        Some(t) => t,
        None => ExecTier::Tier0Interp,
    };
    let persist_pending = (raw & PERSIST_PENDING_BIT) != 0;
    let osr_ready = (raw & OSR_READY_BIT) != 0;
    let osr_entry = OsrEntry(low_u32((raw >> OSR_ENTRY_SHIFT) & OSR_ENTRY_MASK));
    let code_id = CodeId(low_u32((raw >> CODE_ID_SHIFT) & CODE_ID_MASK));
    let version = low_u16((raw >> VERSION_SHIFT) & VERSION_MASK);
    SlotSnapshot { tier, persist_pending, osr_ready, osr_entry, code_id, version }
}

/// Lock-free 8-byte atomic slot storing active tier, `CodeId`, OSR entry index, `persist_pending`
/// flag, and monotonic 16-bit publication version in one `AtomicU64`.
#[repr(transparent)]
pub struct CompiledSlot(AtomicU64);

impl fmt::Debug for CompiledSlot {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("CompiledSlot").field(&self.load_snapshot()).finish()
    }
}

impl CompiledSlot {
    /// Creates an empty Tier-0 slot with `osr_ready == false` and `persist_pending == false`.
    #[inline]
    #[must_use]
    pub const fn empty() -> Self {
        Self(AtomicU64::new(0))
    }

    /// Reads the entire slot atomically in **1 `Acquire` load**.
    #[inline]
    #[must_use]
    pub fn load_snapshot(&self) -> SlotSnapshot {
        unpack_slot(self.0.load(Ordering::Acquire))
    }

    /// Polls this slot for an OSR swap target in **1 atomic `Acquire` load**.
    #[inline]
    #[must_use]
    pub fn poll_osr_swap(&self, safepoint: OsrSafePointId) -> Option<OsrTarget> {
        let snap = self.load_snapshot();
        if !snap.osr_ready {
            return None;
        }
        Some(OsrTarget {
            safepoint,
            tier: snap.tier,
            code_id: snap.code_id,
            osr_entry: snap.osr_entry,
            version: snap.version,
            persist_ready: snap.persist_pending,
        })
    }

    /// Polls this slot for an OSR swap strictly above `current_tier` in **1 atomic `Acquire` load**.
    #[inline]
    #[must_use]
    pub fn poll_osr_swap_from(
        &self,
        safepoint: OsrSafePointId,
        current_tier: ExecTier,
    ) -> Option<OsrTarget> {
        let snap = self.load_snapshot();
        if !snap.osr_ready || snap.tier <= current_tier {
            return None;
        }
        Some(OsrTarget {
            safepoint,
            tier: snap.tier,
            code_id: snap.code_id,
            osr_entry: snap.osr_entry,
            version: snap.version,
            persist_ready: snap.persist_pending,
        })
    }

    /// Atomically publishes a compiled tier entry into this slot via lock-free CAS.
    ///
    /// Refuses downgrading an already-published higher tier and rejects out-of-range packed IDs.
    pub fn publish(
        &self,
        tier: ExecTier,
        code_id: CodeId,
        osr_entry: OsrEntry,
        persist_pending: bool,
    ) -> Result<SlotSnapshot, QueueError> {
        if matches!(tier, ExecTier::Tier0Interp) {
            return Err(QueueError::InvalidTargetTier(tier));
        }
        if code_id.0 > CodeId::MAX_PACKED {
            return Err(QueueError::CodeIdOutOfRange(code_id));
        }
        if osr_entry.0 > OsrEntry::MAX_PACKED {
            return Err(QueueError::OsrEntryOutOfRange(osr_entry));
        }
        let mut current = self.0.load(Ordering::Acquire);
        loop {
            let cur_snap = unpack_slot(current);
            if cur_snap.osr_ready && cur_snap.tier > tier {
                return Err(QueueError::StaleTierPublish {
                    active: cur_snap.tier,
                    attempted: tier,
                });
            }
            let next_snap = SlotSnapshot {
                tier,
                persist_pending,
                osr_ready: true,
                osr_entry,
                code_id,
                version: cur_snap.version.wrapping_add(1),
            };
            let next_raw = pack_slot(next_snap);
            match self.0.compare_exchange_weak(
                current,
                next_raw,
                Ordering::AcqRel,
                Ordering::Acquire,
            ) {
                Ok(_) => return Ok(next_snap),
                Err(observed) => current = observed,
            }
        }
    }

    /// Atomically clears `persist_pending` once the persistent store has written `expected_code_id`.
    ///
    /// Returns `true` if cleared, or `false` if already persisted or superseded by a newer code ID.
    pub fn clear_persist_pending(&self, expected_code_id: CodeId) -> bool {
        let mut current = self.0.load(Ordering::Acquire);
        loop {
            let cur_snap = unpack_slot(current);
            if !cur_snap.persist_pending || cur_snap.code_id != expected_code_id {
                return false;
            }
            let next_snap = SlotSnapshot { persist_pending: false, ..cur_snap };
            match self.0.compare_exchange_weak(
                current,
                pack_slot(next_snap),
                Ordering::AcqRel,
                Ordering::Acquire,
            ) {
                Ok(_) => return true,
                Err(observed) => current = observed,
            }
        }
    }
}

/// Computes the deterministic LPT/hottest-first scheduling score `backedges * 16 + calls`.
#[inline]
#[must_use]
pub const fn heat_score(backedges: u32, calls: u32) -> u64 {
    u64::from(backedges).saturating_mul(16).saturating_add(u64::from(calls))
}

#[inline]
const fn tier_bit(tier: ExecTier) -> u8 {
    match tier {
        ExecTier::Tier0Interp => 0,
        ExecTier::Tier1FastJit => 1 << 0,
        ExecTier::Tier2OptJit => 1 << 1,
    }
}

/// One queued background compilation request popped by a worker in hottest-first LPT order.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CompileJob {
    pub fn_id: FnId,
    pub target_tier: ExecTier,
    pub backedges: u32,
    pub calls: u32,
    pub heat: u64,
    pub enqueue_seq: u64,
}

/// Explicit outcome returned by [`BackgroundTierQueue::enqueue`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EnqueueOutcome {
    /// Newly queued into the bounded LPT priority queue.
    Enqueued { heat: u64 },
    /// Queue was full, so the coldest pending job was evicted to make room for this hotter job.
    EnqueuedEvictedColdest { evicted_fn: FnId, heat: u64 },
    /// Deduplicated against an already-pending job for `(fn_id, target_tier)` and refreshed heat.
    UpdatedExisting { new_heat: u64 },
    /// Deduplicated because `(fn_id, target_tier)` is already being compiled by a background worker.
    AlreadyInFlight,
    /// Skipped because the slot already holds compiled code at or above `target_tier`.
    AlreadyCompiled { active_tier: ExecTier },
}

/// Typed errors returned by [`BackgroundTierQueue`] and [`CompiledSlot`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum QueueError {
    /// Capacity (`max_slots` or `max_pending`) was zero.
    InvalidCapacity,
    /// Allocation failed while initializing the bounded queue buffers.
    Alloc(AllocFailure),
    /// Caller attempted to queue or publish `ExecTier::Tier0Interp` as compiled native code.
    InvalidTargetTier(ExecTier),
    /// `fn_id` exceeded the pre-allocated dense slot table bounds.
    SlotOutOfRange { fn_id: FnId, max_slots: usize },
    /// `code_id` exceeded [`CodeId::MAX_PACKED`] (24 bits).
    CodeIdOutOfRange(CodeId),
    /// `osr_entry` exceeded [`OsrEntry::MAX_PACKED`] (20 bits).
    OsrEntryOutOfRange(OsrEntry),
    /// Attempted to publish a lower tier over an already-active higher tier.
    StaleTierPublish { active: ExecTier, attempted: ExecTier },
    /// Bounded queue is full and the incoming job is not hotter than the coldest pending job.
    QueueFull { capacity: usize },
}

impl fmt::Display for QueueError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::InvalidCapacity => {
                write!(f, "background tier queue requires non-zero slot and pending capacities")
            }
            Self::Alloc(failure) => write!(f, "background tier queue allocation failed: {failure}"),
            Self::InvalidTargetTier(tier) => {
                write!(f, "cannot queue or publish non-compiled tier {}", tier.as_str())
            }
            Self::SlotOutOfRange { fn_id, max_slots } => {
                write!(f, "function id {} out of range for slot table of size {max_slots}", fn_id.0)
            }
            Self::CodeIdOutOfRange(code_id) => {
                write!(f, "code id {} exceeds 24-bit packed limit {}", code_id.0, CodeId::MAX_PACKED)
            }
            Self::OsrEntryOutOfRange(entry) => {
                write!(f, "OSR entry {} exceeds 20-bit packed limit {}", entry.0, OsrEntry::MAX_PACKED)
            }
            Self::StaleTierPublish { active, attempted } => write!(
                f,
                "refused stale publish of {} over active {}",
                attempted.as_str(),
                active.as_str()
            ),
            Self::QueueFull { capacity } => {
                write!(f, "background tier queue full at capacity {capacity}")
            }
        }
    }
}

impl core::error::Error for QueueError {}

/// Exact causal counters tracked by [`BackgroundTierQueue`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct QueueStats {
    pub enqueued_count: u64,
    pub duplicates_collapsed: u64,
    pub evicted_count: u64,
    pub dequeued_count: u64,
    pub published_count: u64,
}

/// Pure sans-IO bounded LPT/hottest-first background tier-up queue + lock-free OSR slot table.
///
/// Pre-allocates all buffers once in [`BackgroundTierQueue::try_new`] so `enqueue`, `pop_hottest`,
/// `publish_compiled`, and `poll_osr_swap` perform **zero allocations** after construction.
pub struct BackgroundTierQueue {
    slots: Vec<CompiledSlot>,
    in_flight_mask: Vec<u8>,
    pending: Vec<Option<CompileJob>>,
    pending_len: usize,
    in_flight_count: usize,
    next_seq: u64,
    stats: QueueStats,
}

impl DropWith<Alloc<'_>> for BackgroundTierQueue {
    fn drop_with(self, alloc: Alloc<'_>) {
        self.slots.drop_with(alloc);
        self.in_flight_mask.drop_with(alloc);
        self.pending.drop_with(alloc);
    }
}

impl fmt::Debug for BackgroundTierQueue {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("BackgroundTierQueue")
            .field("max_slots", &self.slots.len())
            .field("max_pending", &self.pending.len())
            .field("pending_len", &self.pending_len)
            .field("in_flight_count", &self.in_flight_count)
            .field("stats", &self.stats)
            .finish()
    }
}

impl BackgroundTierQueue {
    /// Initializes a bounded background tier queue and pre-allocated atomic [`CompiledSlot`] table.
    pub fn try_new(max_slots: usize, max_pending: usize) -> Result<Self, QueueError>
    using alloc: Alloc<'_>
    {
        if max_slots == 0 || max_pending == 0 {
            return Err(QueueError::InvalidCapacity);
        }
        let mut slots = LinearGuard::new(
            Vec::try_with_capacity(max_slots).map_err(QueueError::Alloc)?,
            |v: Vec<CompiledSlot>| v.drop_with(alloc),
        );
        for _ in 0..max_slots {
            slots.try_push(CompiledSlot::empty()).map_err(|r| QueueError::Alloc(r.why))?;
        }

        let in_flight_mask = LinearGuard::new(
            Vec::try_from_elem(0u8, max_slots).map_err(QueueError::Alloc)?,
            |v: Vec<u8>| v.drop_with(alloc),
        );
        let pending = LinearGuard::new(
            Vec::try_from_elem(None, max_pending).map_err(QueueError::Alloc)?,
            |v: Vec<Option<CompileJob>>| v.drop_with(alloc),
        );

        Ok(Self {
            slots: LinearGuard::dismiss(slots),
            in_flight_mask: LinearGuard::dismiss(in_flight_mask),
            pending: LinearGuard::dismiss(pending),
            pending_len: 0,
            in_flight_count: 0,
            next_seq: 0,
            stats: QueueStats {
                enqueued_count: 0,
                duplicates_collapsed: 0,
                evicted_count: 0,
                dequeued_count: 0,
                published_count: 0,
            },
        })
    }

    /// Number of jobs currently waiting to be popped by background workers.
    #[inline]
    #[must_use]
    pub const fn pending_len(&self) -> usize {
        self.pending_len
    }

    /// Number of jobs currently in flight on background compilation workers.
    #[inline]
    #[must_use]
    pub const fn in_flight_len(&self) -> usize {
        self.in_flight_count
    }

    /// Exact causal counters for deduplication, LPT ordering, and publication.
    #[inline]
    #[must_use]
    pub const fn stats(&self) -> QueueStats {
        self.stats
    }

    /// Direct shared handle to `fn_id`'s atomic [`CompiledSlot`] for zero-lock foreground polling.
    #[inline]
    #[must_use]
    pub fn slot(&self, fn_id: FnId) -> Option<&CompiledSlot> {
        let idx = usize::try_from(fn_id.0).ok()?;
        self.slots.as_slice().get(idx)
    }

    #[inline]
    fn slot_index(&self, fn_id: FnId) -> Result<usize, QueueError> {
        let max_slots = self.slots.len();
        let Ok(idx) = usize::try_from(fn_id.0) else {
            return Err(QueueError::SlotOutOfRange { fn_id, max_slots });
        };
        if idx >= max_slots {
            return Err(QueueError::SlotOutOfRange { fn_id, max_slots });
        }
        Ok(idx)
    }

    #[inline]
    fn clear_in_flight_bit(&mut self, idx: usize, tier: ExecTier) -> bool {
        let bit = tier_bit(tier);
        if bit != 0
            && let Some(mask) = self.in_flight_mask.as_mut_slice().get_mut(idx)
            && (*mask & bit) != 0
        {
            *mask &= !bit;
            self.in_flight_count = self.in_flight_count.saturating_sub(1);
            return true;
        }
        false
    }

    fn prune_superseded_pending(&mut self, fn_id: FnId, tier: ExecTier) {
        for entry in self.pending.as_mut_slice().iter_mut() {
            let superseded =
                matches!(entry, Some(job) if job.fn_id == fn_id && job.target_tier <= tier);
            if superseded {
                *entry = None;
                self.pending_len = self.pending_len.saturating_sub(1);
            }
        }
    }

    /// Enqueues `(fn_id, target_tier)` with heat `backedges * 16 + calls`.
    ///
    /// Deduplicates by `(FnId, ExecTier)` across both in-flight workers and pending jobs so the
    /// same hot function is never compiled twice concurrently.
    pub fn enqueue(
        &mut self,
        fn_id: FnId,
        target_tier: ExecTier,
        backedges: u32,
        calls: u32,
    ) -> Result<EnqueueOutcome, QueueError> {
        if matches!(target_tier, ExecTier::Tier0Interp) {
            return Err(QueueError::InvalidTargetTier(target_tier));
        }
        let idx = self.slot_index(fn_id)?;

        if let Some(slot) = self.slots.as_slice().get(idx) {
            let snap = slot.load_snapshot();
            if snap.osr_ready && snap.tier >= target_tier {
                return Ok(EnqueueOutcome::AlreadyCompiled { active_tier: snap.tier });
            }
        }

        let bit = tier_bit(target_tier);
        if let Some(&mask) = self.in_flight_mask.as_slice().get(idx)
            && (mask & bit) != 0
        {
            self.stats.duplicates_collapsed = self.stats.duplicates_collapsed.saturating_add(1);
            return Ok(EnqueueOutcome::AlreadyInFlight);
        }

        let heat = heat_score(backedges, calls);
        let mut free_pos: Option<usize> = None;
        let mut coldest: Option<(usize, FnId, u64, u64)> = None;

        for (pos, entry) in self.pending.as_mut_slice().iter_mut().enumerate() {
            match entry {
                Some(existing) => {
                    if existing.fn_id == fn_id && existing.target_tier == target_tier {
                        existing.backedges = existing.backedges.max(backedges);
                        existing.calls = existing.calls.max(calls);
                        existing.heat = heat_score(existing.backedges, existing.calls);
                        self.stats.duplicates_collapsed =
                            self.stats.duplicates_collapsed.saturating_add(1);
                        return Ok(EnqueueOutcome::UpdatedExisting { new_heat: existing.heat });
                    }
                    let replace_coldest = match coldest {
                        None => true,
                        Some((_, _, c_heat, c_seq)) => {
                            existing.heat < c_heat
                                || (existing.heat == c_heat && existing.enqueue_seq > c_seq)
                        }
                    };
                    if replace_coldest {
                        coldest = Some((pos, existing.fn_id, existing.heat, existing.enqueue_seq));
                    }
                }
                None => {
                    if free_pos.is_none() {
                        free_pos = Some(pos);
                    }
                }
            }
        }

        let seq = self.next_seq;
        self.next_seq = self.next_seq.saturating_add(1);
        let job = CompileJob { fn_id, target_tier, backedges, calls, heat, enqueue_seq: seq };

        if let Some(pos) = free_pos {
            if let Some(cell) = self.pending.as_mut_slice().get_mut(pos) {
                *cell = Some(job);
            }
            self.pending_len = self.pending_len.saturating_add(1);
            self.stats.enqueued_count = self.stats.enqueued_count.saturating_add(1);
            return Ok(EnqueueOutcome::Enqueued { heat });
        }

        if let Some((cold_pos, evicted_fn, cold_heat, _)) = coldest
            && heat > cold_heat
        {
            if let Some(cell) = self.pending.as_mut_slice().get_mut(cold_pos) {
                *cell = Some(job);
            }
            self.stats.evicted_count = self.stats.evicted_count.saturating_add(1);
            self.stats.enqueued_count = self.stats.enqueued_count.saturating_add(1);
            return Ok(EnqueueOutcome::EnqueuedEvictedColdest { evicted_fn, heat });
        }

        Err(QueueError::QueueFull { capacity: self.pending.len() })
    }

    /// Pops the highest-heat (`backedges * 16 + calls`) job for background worker compilation
    /// (LPT/hottest-first, FIFO tie-breaking by `enqueue_seq`) and marks `(fn_id, tier)` in flight.
    pub fn pop_hottest(&mut self) -> Option<CompileJob> {
        let mut best: Option<(usize, u64, u64)> = None;
        for (pos, entry) in self.pending.as_slice().iter().enumerate() {
            if let Some(job) = entry {
                let is_better = match best {
                    None => true,
                    Some((_, b_heat, b_seq)) => {
                        job.heat > b_heat || (job.heat == b_heat && job.enqueue_seq < b_seq)
                    }
                };
                if is_better {
                    best = Some((pos, job.heat, job.enqueue_seq));
                }
            }
        }
        let (best_pos, _, _) = best?;
        let job = self.pending.as_mut_slice().get_mut(best_pos)?.take()?;
        self.pending_len = self.pending_len.saturating_sub(1);

        if let Ok(idx) = self.slot_index(job.fn_id)
            && let Some(mask) = self.in_flight_mask.as_mut_slice().get_mut(idx)
        {
            let bit = tier_bit(job.target_tier);
            if (*mask & bit) == 0 {
                *mask |= bit;
                self.in_flight_count = self.in_flight_count.saturating_add(1);
            }
        }
        self.stats.dequeued_count = self.stats.dequeued_count.saturating_add(1);
        Some(job)
    }

    /// Clears an in-flight worker claim if a background compilation aborted without publishing.
    pub fn cancel_in_flight(&mut self, fn_id: FnId, tier: ExecTier) -> bool {
        let Ok(idx) = self.slot_index(fn_id) else {
            return false;
        };
        self.clear_in_flight_bit(idx, tier)
    }

    /// Atomically publishes compiled native code for `(fn_id, tier)` into its [`CompiledSlot`],
    /// marks `persist_pending = true` for persistent store writeback, clears the in-flight claim,
    /// and prunes any superseded lower-tier pending requests for `fn_id`.
    ///
    /// If a higher tier already published while this worker was compiling, the stale worker's
    /// in-flight claim is still released before returning [`QueueError::StaleTierPublish`].
    pub fn publish_compiled(
        &mut self,
        fn_id: FnId,
        tier: ExecTier,
        code_id: CodeId,
        osr_entry: OsrEntry,
    ) -> Result<SlotSnapshot, QueueError> {
        let idx = self.slot_index(fn_id)?;
        let Some(slot) = self.slots.as_slice().get(idx) else {
            return Err(QueueError::SlotOutOfRange { fn_id, max_slots: self.slots.len() });
        };
        match slot.publish(tier, code_id, osr_entry, true) {
            Ok(snap) => {
                self.clear_in_flight_bit(idx, tier);
                self.prune_superseded_pending(fn_id, tier);
                self.stats.published_count = self.stats.published_count.saturating_add(1);
                Ok(snap)
            }
            Err(QueueError::StaleTierPublish { active, attempted }) => {
                self.clear_in_flight_bit(idx, tier);
                self.prune_superseded_pending(fn_id, active);
                Err(QueueError::StaleTierPublish { active, attempted })
            }
            Err(other) => Err(other),
        }
    }

    /// Seeds a pre-compiled `CodeRecord` loaded from persistent store on warm run #2 startup
    /// (`osr_ready == true`, `persist_pending == false`) and prunes any superseded pending jobs.
    pub fn seed_persisted(
        &mut self,
        fn_id: FnId,
        tier: ExecTier,
        code_id: CodeId,
        osr_entry: OsrEntry,
    ) -> Result<SlotSnapshot, QueueError> {
        let idx = self.slot_index(fn_id)?;
        let Some(slot) = self.slots.as_slice().get(idx) else {
            return Err(QueueError::SlotOutOfRange { fn_id, max_slots: self.slots.len() });
        };
        let snap = slot.publish(tier, code_id, osr_entry, false)?;
        self.prune_superseded_pending(fn_id, tier);
        Ok(snap)
    }

    /// Foreground `#[blaze::hot_loop]` safepoint check in **1 atomic `Acquire` load**.
    ///
    /// Returns `None` while compiling (zero foreground stall!) and `Some(OsrTarget)` on the exact
    /// next safepoint after [`Self::publish_compiled`].
    #[inline]
    #[must_use]
    pub fn poll_osr_swap(&self, fn_id: FnId, loop_id: LoopId) -> Option<OsrTarget> {
        self.slot(fn_id)?.poll_osr_swap(OsrSafePointId { fn_id, loop_id })
    }

    /// Foreground loop safepoint check that only returns targets strictly above `current_tier`,
    /// performed in **1 atomic `Acquire` load**.
    #[inline]
    #[must_use]
    pub fn poll_osr_swap_from(
        &self,
        fn_id: FnId,
        loop_id: LoopId,
        current_tier: ExecTier,
    ) -> Option<OsrTarget> {
        self.slot(fn_id)?.poll_osr_swap_from(OsrSafePointId { fn_id, loop_id }, current_tier)
    }

    /// Marks `fn_id`'s published `code_id` as persisted to the content-addressed store.
    #[must_use]
    pub fn mark_persisted(&self, fn_id: FnId, code_id: CodeId) -> bool {
        match self.slot(fn_id) {
            Some(slot) => slot.clear_persist_pending(code_id),
            None => false,
        }
    }

    /// Returns whether `fn_id`'s active slot is awaiting persistent store writeback.
    #[must_use]
    pub fn is_persist_ready(&self, fn_id: FnId) -> bool {
        match self.slot(fn_id) {
            Some(slot) => slot.load_snapshot().persist_pending,
            None => false,
        }
    }
}

#[cfg(test)]
mod tests {
    use blaze_own::testing::heap;
    use blaze_own::{DropWith, LinearGuard};

    use crate::tier_policy::{ExecTier, FnId, LoopId};

    use super::{
        BackgroundTierQueue, CodeId, EnqueueOutcome, OsrEntry, OsrSafePointId, OsrTarget,
        QueueError, heat_score,
    };

    /// Rule 23 causal test:
    /// - duplicate enqueue collapses to 1 job (both pending and in-flight);
    /// - hotter function (`backedges * 16 + calls`) dequeues ahead of colder function;
    /// - `poll_osr_swap` returns `None` while compiling (zero foreground stall!) and returns
    ///   `Some(OsrTarget)` on the exact next loop safepoint after `publish_compiled`, with
    ///   `persist_ready == true` until flushed to persistent store.
    #[test]
    fn dedup_hottest_first_pop_and_zero_stall_osr_publish_swap() {
        let alloc = heap().alloc();
        let mut queue = LinearGuard::new(
            with alloc = alloc {
                BackgroundTierQueue::try_new(32, 8).expect("bounded queue init")
            },
            |q: BackgroundTierQueue| q.drop_with(alloc),
        );

        let cold_fn = FnId(1);
        let hot_fn = FnId(2);
        let loop_id = LoopId(3);

        // Enqueue colder function first, then hotter function, then duplicate hotter function
        // with complementary (backedges, calls) maxima so combined heat recomputes cleanly.
        let r1 = queue
            .enqueue(cold_fn, ExecTier::Tier2OptJit, 100, 20)
            .expect("enqueue cold");
        assert_eq!(r1, EnqueueOutcome::Enqueued { heat: heat_score(100, 20) });

        let r2 = queue
            .enqueue(hot_fn, ExecTier::Tier2OptJit, 5000, 10)
            .expect("enqueue hot");
        assert_eq!(r2, EnqueueOutcome::Enqueued { heat: heat_score(5000, 10) });

        let dup = queue
            .enqueue(hot_fn, ExecTier::Tier2OptJit, 4096, 250)
            .expect("duplicate enqueue collapses");
        assert_eq!(dup, EnqueueOutcome::UpdatedExisting { new_heat: heat_score(5000, 250) });
        assert_eq!(queue.pending_len(), 2, "duplicate must collapse to 1 job");
        assert_eq!(queue.stats().duplicates_collapsed, 1);

        // Pop must return the hotter function ahead of the colder function.
        let first = queue.pop_hottest().expect("pop hottest");
        assert_eq!(first.fn_id, hot_fn);
        assert_eq!(first.target_tier, ExecTier::Tier2OptJit);
        assert_eq!(first.heat, heat_score(5000, 250));
        assert_eq!(queue.pending_len(), 1);
        assert_eq!(queue.in_flight_len(), 1);

        // Re-enqueueing while in-flight must also collapse with zero duplicate work.
        let dup_in_flight = queue
            .enqueue(hot_fn, ExecTier::Tier2OptJit, 9000, 50)
            .expect("in-flight duplicate collapses");
        assert_eq!(dup_in_flight, EnqueueOutcome::AlreadyInFlight);
        assert_eq!(queue.pending_len(), 1);
        assert_eq!(queue.stats().duplicates_collapsed, 2);

        // While background worker is still compiling, foreground safepoint poll returns None.
        assert_eq!(queue.poll_osr_swap(hot_fn, loop_id), None);
        assert!(!queue.is_persist_ready(hot_fn));

        // Background worker completes compilation and atomically publishes into CompiledSlot.
        let snap = queue
            .publish_compiled(hot_fn, ExecTier::Tier2OptJit, CodeId(0x42_1337), OsrEntry(77))
            .expect("publish compiled");
        assert_eq!(snap.tier, ExecTier::Tier2OptJit);
        assert!(snap.osr_ready);
        assert!(snap.persist_pending);
        assert_eq!(snap.version, 1);
        assert_eq!(queue.in_flight_len(), 0);

        // Exact next loop safepoint sees the Tier-2 OSR target in 1 atomic load with persist_ready!
        let target = queue
            .poll_osr_swap(hot_fn, loop_id)
            .expect("OSR target visible immediately after publish");
        assert_eq!(
            target,
            OsrTarget {
                safepoint: OsrSafePointId { fn_id: hot_fn, loop_id },
                tier: ExecTier::Tier2OptJit,
                code_id: CodeId(0x42_1337),
                osr_entry: OsrEntry(77),
                version: 1,
                persist_ready: true,
            }
        );
        assert!(queue.is_persist_ready(hot_fn));

        // Tier-1 loop sees upgrade; once at Tier-2, poll_osr_swap_from returns None (no re-swap).
        assert!(queue.poll_osr_swap_from(hot_fn, loop_id, ExecTier::Tier1FastJit).is_some());
        assert_eq!(queue.poll_osr_swap_from(hot_fn, loop_id, ExecTier::Tier2OptJit), None);

        // Persistent store writeback clears persist_pending atomically.
        assert!(queue.mark_persisted(hot_fn, CodeId(0x42_1337)));
        assert!(!queue.is_persist_ready(hot_fn));

        // Second pop returns the remaining colder function.
        let second = queue.pop_hottest().expect("pop colder");
        assert_eq!(second.fn_id, cold_fn);
        assert_eq!(queue.pop_hottest(), None);
    }

    #[test]
    fn refuses_tier_downgrade_clears_stale_in_flight_and_evicts_coldest_when_full() {
        let alloc = heap().alloc();
        let mut queue = LinearGuard::new(
            with alloc = alloc {
                BackgroundTierQueue::try_new(8, 2).expect("small bounded queue")
            },
            |q: BackgroundTierQueue| q.drop_with(alloc),
        );

        // Fill bounded capacity 2 with cold jobs (FnId 0 and FnId 1), then push hotter FnId 2.
        assert_eq!(
            queue.enqueue(FnId(0), ExecTier::Tier2OptJit, 10, 1).expect("fn 0"),
            EnqueueOutcome::Enqueued { heat: heat_score(10, 1) }
        );
        assert_eq!(
            queue.enqueue(FnId(1), ExecTier::Tier2OptJit, 50, 1).expect("fn 1"),
            EnqueueOutcome::Enqueued { heat: heat_score(50, 1) }
        );
        assert_eq!(
            queue.enqueue(FnId(2), ExecTier::Tier2OptJit, 500, 1).expect("fn 2 evicts fn 0"),
            EnqueueOutcome::EnqueuedEvictedColdest {
                evicted_fn: FnId(0),
                heat: heat_score(500, 1),
            }
        );
        assert_eq!(
            queue.enqueue(FnId(3), ExecTier::Tier2OptJit, 20, 1),
            Err(QueueError::QueueFull { capacity: 2 })
        );

        // Drain FnId 1 & FnId 2, then test stale Tier-1 in-flight finishing after Tier-2 seeded.
        let _ = queue.pop_hottest();
        let _ = queue.pop_hottest();
        assert_eq!(queue.pending_len(), 0);
        let base_in_flight = queue.in_flight_len();

        let _ = queue.enqueue(FnId(4), ExecTier::Tier1FastJit, 100, 5).expect("enqueue tier1");
        let popped = queue.pop_hottest().expect("pop tier1");
        assert_eq!(popped.fn_id, FnId(4));
        assert_eq!(queue.in_flight_len(), base_in_flight + 1);

        // Seed warm run #2 Tier-2 from persistent store; stale Tier-1 publish must be refused AND
        // must release its in-flight claim without leaking `in_flight_len`.
        let seeded = queue
            .seed_persisted(FnId(4), ExecTier::Tier2OptJit, CodeId(99), OsrEntry(12))
            .expect("seed persisted tier2");
        assert!(seeded.osr_ready);
        assert!(!seeded.persist_pending);
        assert_eq!(
            queue.publish_compiled(FnId(4), ExecTier::Tier1FastJit, CodeId(100), OsrEntry(1)),
            Err(QueueError::StaleTierPublish {
                active: ExecTier::Tier2OptJit,
                attempted: ExecTier::Tier1FastJit,
            })
        );
        assert_eq!(queue.in_flight_len(), base_in_flight, "stale publish must clear in-flight bit");

        // Packed bit-width bounds enforced loudly (zero silent truncation).
        assert_eq!(
            queue.publish_compiled(
                FnId(5),
                ExecTier::Tier1FastJit,
                CodeId(CodeId::MAX_PACKED + 1),
                OsrEntry(0),
            ),
            Err(QueueError::CodeIdOutOfRange(CodeId(CodeId::MAX_PACKED + 1)))
        );
        assert_eq!(
            queue.publish_compiled(
                FnId(5),
                ExecTier::Tier1FastJit,
                CodeId(1),
                OsrEntry(OsrEntry::MAX_PACKED + 1),
            ),
            Err(QueueError::OsrEntryOutOfRange(OsrEntry(OsrEntry::MAX_PACKED + 1)))
        );
    }
}
