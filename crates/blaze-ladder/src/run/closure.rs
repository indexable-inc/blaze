#![blaze::sans_io]
#![forbid(unsafe_code)]
//! Unified sans-IO parallel closure scheduling, worker epoch budget policy, and shared front-end
//! typing adapters (Rules 14, 18, 25, 30).
//!
//! One home shared by native AOT export walks, LTO LIR collection,
//! proc-macro self-compilation, and `build.rs` self-compilation:
//!
//! - [`AffinityScheduler`]: affinity-first LIFO-home + FIFO deepest-victim work stealing with
//!   deterministic lowest-worker tie-breaking.
//! - [`WorkerEpochBudget`] / [`EpochReset`]: bounded worker frame memory and cache reset policy.
//! - [`SharedTyping`] / [`AlwaysCheck`]: attaches a command-scoped [`SharedLazyFrontHandle`] to
//!   [`RecordsProgram`] and deduplicates typechecked `Checked` records across parallel workers and
//!   epoch resets.

use blaze_own::Alloc;
use blaze_own::cap::{Vec, VecDeque};
use blaze_typeck::{Checked, ItemKey};

use crate::front2::program::lazy::SharedLazyFrontHandle;
use crate::front2::program::lazy::shared::{SharedLazyFront, SingleflightClaim, TYPED_SINGLEFLIGHT_WAIT};
use crate::front2::program::lazy::typed::{BodySource, Given, KeptBodies, RunChecked, TypedGap, is_local};
use crate::guarded::Covariant;
use crate::run::make_one::{RecordsProgram, Typing, TypingCounts};
use crate::run::RunError;
use crate::seam::FrontEnd as _;

/// Sans-IO affinity-first work-stealing scheduler for parallel closure walks (Rule 14, Rule 25).
///
/// - **Affinity fast path (LIFO per home deque)**: sibling monomorphizations of the same `tabled`
///   fn route to [`Self::home_of`] and pop LIFO from the back of its deque so the lowered body and
///   worker caches stay warm in that worker's epoch.
/// - **Zero-starvation work stealing (FIFO front-steal from deepest victim)**: whenever any worker
///   falls below `steal_low_water` while `queued > 0`, it steals from the **front** (oldest
///   unrelated `tabled` cluster) of the deepest non-empty queue, breaking ties deterministically by
///   lowest worker index (Rule 25).
pub struct AffinityScheduler<'a, J> {
    active_workers: usize,
    per_worker_cap: usize,
    steal_low_water: usize,
    worker_in_flight: Covariant<'a, Vec<usize>>,
    worker_queues: Covariant<'a, Vec<Covariant<'a, VecDeque<(ItemKey, J)>>>>,
    in_flight: usize,
    queued: usize,
    steals: u64,
    allow_steal: bool,
}

impl<'a, J> AffinityScheduler<'a, J> {
    /// Creates a scheduler for `active_workers` (clamped to `>= 1`), with at most
    /// `per_worker_cap` (clamped to `>= 1`) jobs in flight per worker and stealing triggered
    /// whenever a worker has fewer than `steal_low_water` jobs in flight.
    pub fn new_in(active_workers: usize, per_worker_cap: usize, steal_low_water: usize, alloc: Alloc<'a>) -> Self {
        let active_workers = active_workers.max(1);
        let per_worker_cap = per_worker_cap.max(1);
        let steal_low_water = steal_low_water.clamp(1, per_worker_cap);
        let worker_in_flight = with alloc = alloc {
            Covariant::new(Vec::from_elem(0, active_workers), alloc)
        };
        let worker_queues = with alloc = alloc {
            let mut queues = Covariant::new(Vec::with_capacity(active_workers), alloc);
            for _ in 0..active_workers {
                queues.push(Covariant::new(VecDeque::new(), alloc));
            }
            queues
        };
        Self {
            active_workers,
            per_worker_cap,
            steal_low_water,
            worker_in_flight,
            worker_queues,
            in_flight: 0,
            queued: 0,
            steals: 0,
            allow_steal: true,
        }
    }

    /// Disables cross-worker work stealing (used by planted-bug control tests, Rule 23).
    #[doc(hidden)]
    pub fn disable_stealing_for_test(&mut self) {
        self.allow_steal = false;
    }

    /// Deterministic home worker index for `tabled` (all monomorphizations of the same fn map to
    /// the same home worker so warm owner caches are reused).
    #[inline]
    pub fn home_of(&self, tabled: ItemKey) -> usize {
        let [a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p] = tabled.0.to_le_bytes();
        let lo = u64::from_le_bytes([a, b, c, d, e, f, g, h]);
        let hi = u64::from_le_bytes([i, j, k, l, m, n, o, p]);
        let mixed = (lo ^ hi).wrapping_mul(0x9E37_79B9_7F4A_7C15) >> 32;
        let workers = u64::try_from(self.active_workers).unwrap_or(1).max(1);
        usize::try_from(mixed % workers).unwrap_or(0)
    }

    #[inline]
    pub fn active_workers(&self) -> usize {
        self.active_workers
    }

    #[inline]
    pub fn in_flight(&self) -> usize {
        self.in_flight
    }

    #[inline]
    pub fn queued(&self) -> usize {
        self.queued
    }

    #[inline]
    pub fn steals(&self) -> u64 {
        self.steals
    }

    #[inline]
    pub fn max_in_flight(&self) -> usize {
        self.active_workers.saturating_mul(self.per_worker_cap).max(1)
    }

    /// Enqueues `job` for `tabled`, returning an immediate `(worker, job)` dispatch when either
    /// `home` has capacity or an idle/underloaded peer can immediately steal work.
    pub fn enqueue(&mut self, tabled: ItemKey, job: J) -> Option<(usize, J)> {
        let home = self.home_of(tabled);
        let load = self.worker_in_flight.as_mut_slice().get_mut(home)?;
        if *load == 0 {
            *load = 1;
            self.in_flight += 1;
            return Some((home, job));
        }
        // Never queue a second job behind a busy worker (which may be compiling a giant function)
        // while any peer is completely idle.
        if self.allow_steal {
            if let Some(idle) = self.least_loaded_below(1) {
                *self.worker_in_flight.as_mut_slice().get_mut(idle)? = 1;
                self.in_flight += 1;
                self.steals = self.steals.saturating_add(1);
                return Some((idle, job));
            }
        }
        let target_cap = if self.allow_steal && self.least_loaded_below(self.steal_low_water).is_some() {
            self.steal_low_water
        } else {
            self.per_worker_cap
        };
        let load = self.worker_in_flight.as_mut_slice().get_mut(home)?;
        if *load < target_cap {
            *load += 1;
            self.in_flight += 1;
            return Some((home, job));
        }
        let alloc = self.worker_queues.get().1;
        let queue = self.worker_queues.as_mut_slice().get_mut(home)?;
        with alloc = alloc { queue.push_back((tabled, job)); }
        self.queued += 1;
        if self.allow_steal {
            if let Some(thief) = self.least_loaded_below(self.steal_low_water) {
                if let Some(stolen) = self.next_dispatch_for(thief) {
                    return Some((thief, stolen));
                }
            }
        }
        None
    }

    /// Records completion of one job on `worker`.
    pub fn on_complete(&mut self, worker: usize) {
        self.in_flight = self.in_flight.saturating_sub(1);
        if let Some(slot) = self.worker_in_flight.as_mut_slice().get_mut(worker) {
            *slot = slot.saturating_sub(1);
        }
    }

    /// Pops the next job to dispatch to `worker`: own deque LIFO first, then FIFO front-steal from
    /// the deepest non-empty peer queue when the worker's load is below `steal_low_water`.
    pub fn next_dispatch_for(&mut self, worker: usize) -> Option<J> {
        let load = self.worker_in_flight.as_mut_slice().get_mut(worker)?;
        if *load >= self.per_worker_cap {
            return None;
        }
        if let Some((_, job)) = self.worker_queues.as_mut_slice().get_mut(worker)?.pop_back() {
            self.queued -= 1;
            *load += 1;
            self.in_flight += 1;
            return Some(job);
        }
        if self.allow_steal && *load < self.steal_low_water && self.queued > 0 {
            let victim = self.deepest_queue()?;
            let load = self.worker_in_flight.as_mut_slice().get_mut(worker)?;
            let (_, job) = self.worker_queues.as_mut_slice().get_mut(victim)?.pop_front()?;
            self.queued -= 1;
            *load += 1;
            self.in_flight += 1;
            self.steals = self.steals.saturating_add(1);
            return Some(job);
        }
        None
    }

    /// Selects the next `(worker, job)` pair to refill any starved worker (`< steal_low_water`)
    /// or any worker with a non-empty own queue below `per_worker_cap`.
    pub fn next_refill(&mut self) -> Option<(usize, J)> {
        if self.queued == 0 {
            return None;
        }
        if self.allow_steal {
            if let Some(starved) = self.least_loaded_below(self.steal_low_water) {
                if let Some(job) = self.next_dispatch_for(starved) {
                    return Some((starved, job));
                }
            }
        }
        let worker = self.worker_queues.iter().zip(self.worker_in_flight.iter())
            .position(|(queue, &load)| !queue.is_empty() && load < self.per_worker_cap)?;
        self.next_dispatch_for(worker).map(|job| (worker, job))
    }

    fn least_loaded_below(&self, limit: usize) -> Option<usize> {
        let mut best: Option<(usize, usize)> = None;
        for (w, &load) in self.worker_in_flight.iter().enumerate() {
            if load < limit && best.map_or(true, |(_, best_load)| load < best_load) {
                best = Some((w, load));
                if load == 0 {
                    break;
                }
            }
        }
        best.map(|(w, _)| w)
    }

    fn deepest_queue(&self) -> Option<usize> {
        let mut best: Option<(usize, usize)> = None;
        for (w, q) in self.worker_queues.iter().enumerate() {
            let len = q.len();
            if len > 0 && best.map_or(true, |(_, best_len)| len > best_len) {
                best = Some((w, len));
            }
        }
        best.map(|(w, _)| w)
    }
}

/// Shared worker epoch memory and front-end cache reset policy (Rule 18).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct WorkerEpochBudget {
    /// Additional bump-frame headroom allowed above the first-make baseline before soft reset.
    pub frame_headroom: usize,
    /// Hard bump-frame byte ceiling forcing an immediate epoch reset.
    pub frame_hard_reset_at: usize,
    /// Committed bump-frame bytes retained across `Frame::reset()` / `Frame::trim()`.
    pub frame_keep: usize,
    /// Live lowered bodies in a worker's `LazyProgram` triggering a soft reset on fn switch.
    pub soft_live_bodies: usize,
    /// Live lowered bodies forcing an immediate hard reset.
    pub hard_live_bodies: usize,
    /// Interned `Store` types triggering a soft reset on fn switch.
    pub soft_store_tys: usize,
    /// Interned `Store` types forcing an immediate hard reset.
    pub hard_store_tys: usize,
}

/// Action returned by [`WorkerEpochBudget::check`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum EpochReset {
    /// Continue reusing the current worker epoch.
    Continue,
    /// Soft threshold crossed: preserve warm bursts of sibling monomorphizations of the same
    /// `tabled` fn, and reset as soon as the next job switches functions or the inbox is empty.
    Soft,
    /// Hard ceiling crossed: reset the worker frame and `LazyProgram` epoch immediately.
    Hard,
}

impl WorkerEpochBudget {
    /// Default epoch budget for parallel codegen / LIR closure workers (512 MiB soft headroom,
    /// 1024 MiB hard ceiling, 64 MiB trimmed warm keep, 2048/4096 bodies, 1M/2M store types).
    pub const EXPORT_DEFAULT: Self = Self {
        frame_headroom: 512 << 20,
        frame_hard_reset_at: 1024 << 20,
        frame_keep: 64 << 20,
        soft_live_bodies: 2048,
        hard_live_bodies: 4096,
        soft_store_tys: 1_048_576,
        hard_store_tys: 2_097_152,
    };

    /// Computes the soft frame reset threshold after a worker completes its first make in an epoch.
    #[inline]
    pub fn first_make_reset_at(&self, frame_used: usize) -> usize {
        frame_used.saturating_add(self.frame_headroom).min(self.frame_hard_reset_at)
    }

    /// Evaluates whether the worker should continue, soft-reset, or hard-reset its epoch.
    #[inline]
    pub fn check(&self, frame_used: usize, reset_at: usize, live_bodies: usize, store_tys: usize) -> EpochReset {
        if frame_used >= self.frame_hard_reset_at
            || live_bodies >= self.hard_live_bodies
            || store_tys >= self.hard_store_tys
        {
            return EpochReset::Hard;
        }
        if frame_used >= reset_at
            || live_bodies >= self.soft_live_bodies
            || store_tys >= self.soft_store_tys
        {
            return EpochReset::Soft;
        }
        EpochReset::Continue
    }
}

/// RAII singleflight guard for checking one uncached non-local body in [`SharedTyping`]:
/// guarantees [`SharedLazyFront::abandon_typed_claim`] runs on any error, early return, or unwind
/// path unless the caller published via [`SharedLazyFront::put_typed_bytes`] (Rule 18).
struct TypedClaimGuard<'a> {
    shared: &'a SharedLazyFront,
    key: ItemKey,
}

impl Drop for TypedClaimGuard<'_> {
    fn drop(&mut self) {
        self.shared.abandon_typed_claim(self.key);
    }
}

/// Unified [`Typing`] adapter shared across native AOT export, LTO LIR,
/// proc-macro self-compilation, and `build.rs` self-compilation (Rule 30).
///
/// 1. Attaches the command-scoped [`SharedLazyFrontHandle`] to the worker's [`RecordsProgram`] on
///    every body check (zero thread-locals or ambient state).
/// 2. Deduplicates concurrent checks of uncached dependency/toolchain bodies via bounded
///    singleflight ([`SharedLazyFront::claim_or_wait_typed`] + RAII [`TypedClaimGuard`]) so 13+
///    workers never thundering-herd `program.check_one(key)` on the same body.
/// 3. Shares canonical `checked_record::encode` bytes for both freshly checked bodies and
///    `BodySource::Read` records in [`SharedLazyFront`] so sibling workers and epoch resets skip
///    redundant CAS reads and decompression.
pub struct SharedTyping<K> {
    pub kept: K,
    shared: SharedLazyFrontHandle,
    alloc: Alloc<'static>,
    counts: TypingCounts,
}

impl<K> SharedTyping<K> {
    pub fn new(kept: K, shared: &SharedLazyFrontHandle, alloc: Alloc<'static>) -> Self {
        Self {
            kept,
            shared: SharedLazyFrontHandle::clone(shared),
            alloc,
            counts: TypingCounts::default(),
        }
    }

    /// The typing counts accumulated by this worker epoch.
    #[inline]
    pub fn counts(&self) -> TypingCounts {
        self.counts
    }

    /// Borrow of the shared front-end cache handle attached by this adapter.
    #[inline]
    pub fn shared(&self) -> &SharedLazyFrontHandle {
        &self.shared
    }

    /// Executes the singleflight-deduplicated check/read state machine for `key`:
    /// - Fast path (`!is_local(key)`): hits [`SharedLazyFront::get_typed_bytes`] before touching
    ///   `self.kept` (skipping CAS read and decompression on sibling workers / epoch resets).
    /// - `BodySource::Run(Dependency | Toolchain)` (non-local): claims bounded singleflight via
    ///   [`SharedLazyFront::claim_or_wait_typed`] with [`TYPED_SINGLEFLIGHT_WAIT`] and a RAII
    ///   [`TypedClaimGuard`], so sibling workers wait and reuse the published bytes instead of
    ///   re-running `run_check`.
    /// - `BodySource::Read(checked)`: publishes canonical encoded bytes into `self.shared` for
    ///   non-local keys so sibling workers skip CAS decompression, then hands `checked` to
    ///   `use_typed`.
    fn check_one_with<FRun, FTyped>(
        &mut self,
        key: ItemKey,
        run_check: FRun,
        use_typed: FTyped,
    ) -> Result<Option<(usize, Checked<'static>)>, RunError>
    where
        K: KeptBodies,
        FRun: FnOnce(ItemKey) -> Result<Option<(usize, Checked<'static>)>, RunError>,
        FTyped: FnOnce(ItemKey, Result<Checked<'static>, TypedGap>) -> Result<Option<(usize, Checked<'static>)>, RunError>,
    {
        self.check_one_with_ctx(&mut (), key, |(), k| run_check(k), |(), k, got| use_typed(k, got))
    }

    fn check_one_with_ctx<C, FRun, FTyped>(
        &mut self,
        ctx: &mut C,
        key: ItemKey,
        run_check: FRun,
        use_typed: FTyped,
    ) -> Result<Option<(usize, Checked<'static>)>, RunError>
    where
        K: KeptBodies,
        FRun: FnOnce(&mut C, ItemKey) -> Result<Option<(usize, Checked<'static>)>, RunError>,
        FTyped: FnOnce(&mut C, ItemKey, Result<Checked<'static>, TypedGap>) -> Result<Option<(usize, Checked<'static>)>, RunError>,
    {
        if !is_local(key) {
            if let Some(bytes) = self.shared.get_typed_bytes(key) {
                if let Ok(checked) = blaze_typeck::checked_record::decode(bytes.as_slice(), self.alloc) {
                    let made = use_typed(ctx, key, Ok(checked))?;
                    if made.is_some() {
                        self.counts.read += 1;
                    }
                    return Ok(made);
                }
            }
        }
        match self.kept.source(key) {
            Ok(BodySource::Run(kind)) => {
                let shareable = !is_local(key) && matches!(kind, RunChecked::Dependency | RunChecked::Toolchain);
                let _claim_guard = if shareable {
                    match self.shared.claim_or_wait_typed(key, TYPED_SINGLEFLIGHT_WAIT) {
                        SingleflightClaim::Hit(bytes) | SingleflightClaim::WaitedHit(bytes) => {
                            if let Ok(checked) = blaze_typeck::checked_record::decode(bytes.as_slice(), self.alloc) {
                                let made = use_typed(ctx, key, Ok(checked))?;
                                if made.is_some() {
                                    self.counts.read += 1;
                                }
                                return Ok(made);
                            }
                            None
                        }
                        SingleflightClaim::Claimed => Some(TypedClaimGuard { shared: &self.shared, key }),
                        SingleflightClaim::TimedOut => None,
                    }
                } else {
                    None
                };
                let made = run_check(ctx, key)?;
                if let Some((_, ref checked)) = made {
                    let count = self.counts.checked.get_mut(kind.index()).ok_or(RunError::OneBody {
                        key, why: "checked body kind outside the typing counters",
                    })?;
                    *count += 1;
                    if let Err(gap) = self.kept.keep_checked(key, kind, checked) {
                        return use_typed(ctx, key, Err(gap));
                    }
                    if shareable {
                        if let Ok(encoded) = blaze_typeck::checked_record::encode(checked, self.alloc) {
                            self.shared.put_typed_bytes(key, encoded.as_slice());
                        }
                    }
                }
                Ok(made)
            }
            Ok(BodySource::Read(checked)) => {
                if !is_local(key) {
                    if let Ok(encoded) = blaze_typeck::checked_record::encode(&checked, self.alloc) {
                        let _ = self.shared.put_typed_bytes(key, encoded.as_slice());
                    }
                }
                let made = use_typed(ctx, key, Ok(checked))?;
                if made.is_some() {
                    self.counts.read += 1;
                }
                Ok(made)
            }
            Err(gap) => use_typed(ctx, key, Err(gap)),
        }
    }
}

impl<'n, K: KeptBodies> Typing<RecordsProgram<'n>> for SharedTyping<K> {
    fn check_one(
        &mut self,
        program: &mut RecordsProgram<'n>,
        key: ItemKey,
    ) -> Result<Option<(usize, Checked<'static>)>, RunError> {
        program.attach_shared(&self.shared);
        self.check_one_with_ctx(
            program,
            key,
            |prog, k| prog.check_one(k),
            |prog, k, got| {
                let checked = got.map_err(|gap| gap.at(prog.item_shown(k).boxed()))?;
                prog.check_one_typed(k, &mut Given { key: k, got: Some(Ok(checked)) })
            },
        )
    }

    fn counts(&self) -> Option<TypingCounts> {
        Some(self.counts)
    }
}

/// [`KeptBodies`] implementation for pure-demand walks (such as proc-macro and `build.rs`
/// self-compilation) that have no pre-walk CAS body-record table: checks each uncached body once
/// on demand and lets [`SharedTyping`] share its encoded [`Checked`] bytes across all workers and
/// epoch resets via [`SharedLazyFrontHandle`].
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct AlwaysCheck;

impl KeptBodies for AlwaysCheck {
    fn source(&mut self, key: ItemKey) -> Result<BodySource, TypedGap> {
        if is_local(key) {
            Ok(BodySource::Run(RunChecked::Local))
        } else {
            Ok(BodySource::Run(RunChecked::Dependency))
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{
        AffinityScheduler, Alloc, AlwaysCheck, BodySource, Checked, EpochReset, ItemKey,
        KeptBodies, RunChecked, RunError, SharedLazyFront, SharedTyping, TypedGap, WorkerEpochBudget,
        is_local,
    };
    use blaze_own::testing::heap;

    #[test]
    fn affinity_scheduler_routes_siblings_lifo_and_steals_fifo_deterministically() {
        let alloc = heap().alloc();
        let mut sched = AffinityScheduler::<u32>::new_in(4, 3, 2, alloc);
        assert_eq!(sched.active_workers(), 4);
        assert_eq!(sched.max_in_flight(), 12);

        // Pick a key and find its deterministic home worker.
        let key_a = ItemKey(0x1111_2222_3333_4444_5555_6666_7777_8888);
        let home_a = sched.home_of(key_a);

        // First enqueue goes straight to `home_a` (it is idle).
        assert_eq!(sched.enqueue(key_a, 10), Some((home_a, 10)));
        assert_eq!(sched.in_flight(), 1);
        assert_eq!(sched.steals(), 0);

        // Next 3 enqueues steal onto the remaining 3 completely idle peers deterministically
        // in ascending worker index order (never starving an idle worker behind a busy home).
        let idle_expected = || (0..4).filter(|&w| w != home_a);
        for (i, w) in idle_expected().enumerate() {
            let job = 20 + u32::try_from(i).unwrap_or(0);
            assert_eq!(sched.enqueue(key_a, job), Some((w, job)));
        }
        assert_eq!(sched.in_flight(), 4);
        assert_eq!(sched.steals(), 3);

        // Now every worker has 1 in flight (< steal_low_water = 2). Enqueue another job for
        // `key_a`: home has 1 < target_cap (2), so it stays on `home_a` with no steal!
        assert_eq!(sched.enqueue(key_a, 30), Some((home_a, 30)));
        assert_eq!(sched.in_flight(), 5);
        assert_eq!(sched.steals(), 3);

        // Enqueue 3 more for `key_a`: home is at target_cap (2), so each queues on home and is
        // immediately stolen onto the least-loaded peer (< steal_low_water = 2) in lowest-worker order.
        for (i, w) in idle_expected().enumerate() {
            let job = 40 + u32::try_from(i).unwrap_or(0);
            assert_eq!(sched.enqueue(key_a, job), Some((w, job)));
        }
        assert_eq!(sched.in_flight(), 8);
        assert_eq!(sched.queued(), 0);

        // Now every worker has 2 in flight (== steal_low_water). Next job for `key_a` goes to
        // `home_a` (reaching per_worker_cap = 3), then subsequent jobs queue on `home_a`.
        assert_eq!(sched.enqueue(key_a, 50), Some((home_a, 50)));
        assert_eq!(sched.enqueue(key_a, 60), None);
        assert_eq!(sched.enqueue(key_a, 61), None);
        assert_eq!(sched.enqueue(key_a, 62), None);
        assert_eq!(sched.queued(), 3);

        // Home completes one job -> pops LIFO (62, the newest sibling) from its own deque.
        sched.on_complete(home_a);
        assert_eq!(sched.next_dispatch_for(home_a), Some(62));
        assert_eq!(sched.queued(), 2);

        // Another worker drops below steal_low_water (2 -> 1) -> steals FIFO (60, the oldest)
        // from `home_a` (the deepest queue).
        let peer = crate::must_some(idle_expected().next(), "idle peer");
        sched.on_complete(peer);
        assert_eq!(sched.next_dispatch_for(peer), Some(60));
        assert_eq!(sched.queued(), 1);

        // Remaining job 61 refills on `next_refill`.
        sched.on_complete(home_a);
        assert_eq!(sched.next_refill(), Some((home_a, 61)));
        assert_eq!(sched.queued(), 0);
        assert_eq!(sched.next_refill(), None);
    }

    #[test]
    fn affinity_scheduler_planted_control_no_steal_keeps_home_only() {
        let alloc = heap().alloc();
        let mut sched = AffinityScheduler::<u32>::new_in(4, 2, 1, alloc);
        sched.disable_stealing_for_test();
        let key = ItemKey(0xDEAD_BEEF);
        let home = sched.home_of(key);

        assert_eq!(sched.enqueue(key, 1), Some((home, 1)));
        assert_eq!(sched.enqueue(key, 2), Some((home, 2)));
        assert_eq!(sched.enqueue(key, 3), None);
        assert_eq!(sched.steals(), 0);
        // Idle peer cannot steal when stealing is disabled (Rule 23 control).
        let peer = (home + 1) % 4;
        assert_eq!(sched.next_dispatch_for(peer), None);
        assert_eq!(sched.queued(), 1);
    }

    #[test]
    fn affinity_scheduler_clamps_zero_inputs_safely() {
        let alloc = heap().alloc();
        let mut sched = AffinityScheduler::<u32>::new_in(0, 0, 0, alloc);
        assert_eq!(sched.active_workers(), 1);
        assert_eq!(sched.max_in_flight(), 1);
        assert_eq!(sched.enqueue(ItemKey(7), 99), Some((0, 99)));
        assert_eq!(sched.enqueue(ItemKey(8), 100), None);
        sched.on_complete(0);
        assert_eq!(sched.next_refill(), Some((0, 100)));
    }

    #[test]
    fn worker_epoch_budget_transitions_and_caps() {
        let b = WorkerEpochBudget::EXPORT_DEFAULT;

        // First-make reset_at adds headroom and saturates at frame_hard_reset_at.
        assert_eq!(b.first_make_reset_at(10 << 20), (10 << 20) + b.frame_headroom);
        assert_eq!(b.first_make_reset_at(900 << 20), b.frame_hard_reset_at);
        assert_eq!(b.first_make_reset_at(usize::MAX), b.frame_hard_reset_at);

        let reset_at = b.first_make_reset_at(16 << 20);
        assert_eq!(b.check(16 << 20, reset_at, 10, 100), EpochReset::Continue);

        // Soft triggers on each dimension independently.
        assert_eq!(b.check(reset_at, reset_at, 10, 100), EpochReset::Soft);
        assert_eq!(b.check(16 << 20, reset_at, b.soft_live_bodies, 100), EpochReset::Soft);
        assert_eq!(b.check(16 << 20, reset_at, 10, b.soft_store_tys), EpochReset::Soft);

        // Hard overrides soft on every dimension independently.
        assert_eq!(b.check(b.frame_hard_reset_at, reset_at, 0, 0), EpochReset::Hard);
        assert_eq!(b.check(0, reset_at, b.hard_live_bodies, 0), EpochReset::Hard);
        assert_eq!(b.check(0, reset_at, 0, b.hard_store_tys), EpochReset::Hard);
    }

    #[test]
    fn always_check_classifies_local_and_non_local_keys() {
        let mut ac = AlwaysCheck;
        let non_local = ItemKey(0x0000_0001_0000_0000_0000_0000_0000_0042);
        assert!(!is_local(non_local));
        assert!(matches!(ac.source(non_local), Ok(BodySource::Run(RunChecked::Dependency))));

        let mut bytes = non_local.0.to_be_bytes();
        bytes[8] |= blaze_id::ItemKey::INNER;
        let local = ItemKey(u128::from_be_bytes(bytes));
        assert!(is_local(local));
        assert!(matches!(ac.source(local), Ok(BodySource::Run(RunChecked::Local))));
    }

    fn empty_checked(alloc: Alloc<'static>) -> Checked<'static> {
        use blaze_own::{Soa, Vec};
        use blaze_typeck::{Needs, PortableTys, ReadList, suggest::Suggests};
        Checked {
            types: PortableTys::new_in(alloc),
            expr_ty: Vec::new_in(alloc),
            pat_ty: Vec::new_in(alloc),
            local_ty: Vec::new_in(alloc),
            adjusts: Soa::new_in(alloc),
            callees: Soa::new_in(alloc),
            expr_defs: Soa::new_in(alloc),
            const_args: Soa::new_in(alloc),
            pat_const_args: Soa::new_in(alloc),
            pat_defs: Soa::new_in(alloc),
            union_pats: Soa::new_in(alloc),
            fields: Soa::new_in(alloc),
            captures: Soa::new_in(alloc),
            capture_places: Soa::new_in(alloc),
            capture_projs: Soa::new_in(alloc),
            closures: Soa::new_in(alloc),
            diags: Vec::new_in(alloc),
            why: Vec::new_in(alloc),
            reads: ReadList { rows: Soa::new_in(alloc) },
            needs: Needs::new_in(alloc),
            suggests: Suggests::new_in(alloc),
            hidden: Vec::new_in(alloc),
            promoted: Vec::new_in(alloc),
            stalled: Vec::new_in(alloc),
            coroutine_witnesses: Vec::new_in(alloc),
            awaited: Vec::new_in(alloc),
            selected: Vec::new_in(alloc),
            fru_fields: Soa::new_in(alloc),
            default_fields: Soa::new_in(alloc),
            index_mut: Vec::new_in(alloc),
            bounds_elided: Vec::new_in(alloc),
            findings: Vec::new_in(alloc),
            undecided: Vec::new_in(alloc),
            inferred_output: None,
            suspends: false,
            call_using_args: Vec::new_in(alloc),
            local_region_owners: Vec::new_in(alloc),
        }
    }

    #[test]
    fn shared_typing_failed_write_releases_claim_without_publishing() {
        use crate::front2::program::{Front2Refusal, lazy::LazyRefusal};
        use std::sync::Arc;

        struct FailWrite;
        impl KeptBodies for FailWrite {
            fn source(&mut self, _: ItemKey) -> Result<BodySource, TypedGap> {
                Ok(BodySource::Run(RunChecked::Dependency))
            }

            fn keep_checked(&mut self, key: ItemKey, _: RunChecked, _: &Checked<'static>) -> Result<(), TypedGap> {
                Err(TypedGap::Write { key, why: Box::new(core::fmt::Error) })
            }
        }

        let alloc = heap().alloc();
        let shared = Arc::new_in(SharedLazyFront::new_in(heap().shared()), heap().shared());
        let key = ItemKey(7);
        let mut writer = SharedTyping::new(FailWrite, &shared, alloc);
        let result = writer.check_one_with(
            key,
            |_| Ok(Some((0, empty_checked(alloc)))),
            |_, got| got.map(|checked| Some((0, checked))).map_err(|gap| gap.at("test_body".into())),
        );
        assert!(matches!(result, Err(RunError::Front2(Front2Refusal::Lazy(LazyRefusal::Typed {
            gap: TypedGap::Write { key: failed, .. }, ..
        }))) if failed == key));
        assert_eq!(shared.typed_len(), 0);
        assert!(matches!(shared.claim_or_wait_typed(key, core::time::Duration::ZERO), super::SingleflightClaim::Claimed));
        shared.abandon_typed_claim(key);
    }

    #[test]
    fn shared_typing_singleflight_deduplicates_concurrent_check_one_and_caches_read() {
        use core::sync::atomic::{AtomicUsize, Ordering};
        use core::time::Duration;
        use std::sync::{Arc, Barrier};

        let shared_alloc = blaze_own::testing::heap().shared();
        let alloc = blaze_own::testing::heap().alloc();
        let shared = Arc::new_in(SharedLazyFront::new_in(shared_alloc), shared_alloc);

        // 1. Concurrent thundering herd of 8 workers on one uncached dependency body:
        //    `run_check` (`program.check_one`) must execute ONCE across all 8 threads!
        let dep_key = ItemKey(0x0000_0001_0000_0000_0000_0000_0000_0A01);
        let threads = 8usize;
        let barrier = Barrier::new(threads);
        let check_calls = AtomicUsize::new(0);
        let keep_calls = AtomicUsize::new(0);
        let read_counts = AtomicUsize::new(0);
        let checked_counts = AtomicUsize::new(0);

        struct CountingDepKept<'a> {
            keeps: &'a AtomicUsize,
        }
        impl KeptBodies for CountingDepKept<'_> {
            fn source(&mut self, _key: ItemKey) -> Result<BodySource, TypedGap> {
                Ok(BodySource::Run(RunChecked::Dependency))
            }
            fn keep_checked(&mut self, _key: ItemKey, _kind: RunChecked, _checked: &Checked<'static>) -> Result<(), TypedGap> {
                self.keeps.fetch_add(1, Ordering::SeqCst);
                Ok(())
            }
        }

        std::thread::scope(|scope| {
            for _ in 0..threads {
                let s = Arc::clone(&shared);
                let b = &barrier;
                let checks = &check_calls;
                let keeps = &keep_calls;
                let reads = &read_counts;
                let checked = &checked_counts;
                scope.spawn(move || {
                    let thread_alloc = blaze_own::testing::heap().alloc();
                    let mut typing = SharedTyping::new(CountingDepKept { keeps }, &s, thread_alloc);
                    b.wait();
                    let out = crate::must_ok(
                        typing.check_one_with(
                            dep_key,
                            |_k| {
                                checks.fetch_add(1, Ordering::SeqCst);
                                std::thread::sleep(Duration::from_millis(8));
                                Ok(Some((1, empty_checked(thread_alloc))))
                            },
                            |_k, got| Ok(Some((1, crate::must_ok(got, "typed bytes decoded")))),
                        ),
                        "check_one_with succeeds",
                    );
                    assert!(out.is_some());
                    reads.fetch_add(crate::must_ok(usize::try_from(typing.counts().read), "one read per thread"), Ordering::SeqCst);
                    checked.fetch_add(
                        crate::must_ok(
                            usize::try_from(typing.counts().checked[RunChecked::Dependency.index()]),
                            "one check per thread",
                        ),
                        Ordering::SeqCst,
                    );
                });
            }
        });

        assert_eq!(check_calls.load(Ordering::SeqCst), 1, "singleflight must call check_one exactly once across 8 concurrent threads");
        assert_eq!(keep_calls.load(Ordering::SeqCst), 1, "keep_checked must persist once");
        assert_eq!(checked_counts.load(Ordering::SeqCst), 1);
        assert_eq!(read_counts.load(Ordering::SeqCst), threads - 1);
        assert_eq!(shared.typed_len(), 1);
        assert!(shared.stats().typed_singleflight_hits >= 1);

        // 2. RAII abandon guard releases singleflight claim immediately when `run_check` fails.
        let fail_key = ItemKey(0x0000_0001_0000_0000_0000_0000_0000_0A02);
        let mut failing_typing = SharedTyping::new(AlwaysCheck, &shared, alloc);
        let err = failing_typing.check_one_with(
            fail_key,
            |k| Err(RunError::OneBody { key: k, why: "synthetic check error" }),
            |_k, _| panic!("unexpected use_typed on error"),
        );
        assert!(err.is_err());

        // A sibling thread immediately claims and succeeds without waiting for lease expiry.
        let s2 = Arc::clone(&shared);
        let recovery = std::thread::spawn(move || {
            let thread_alloc = blaze_own::testing::heap().alloc();
            let mut typing = SharedTyping::new(AlwaysCheck, &s2, thread_alloc);
            typing
                .check_one_with(
                    fail_key,
                    |_k| Ok(Some((2, empty_checked(thread_alloc)))),
                    |_k, _| panic!("should run check after prior owner abandoned"),
                )
                .is_ok()
        })
        .join();
        let recovered = crate::must_ok(recovery, "recovery thread");
        assert!(recovered, "RAII TypedClaimGuard must abandon claim on error");

        // 3. `BodySource::Read` caches canonical encoded bytes in `SharedLazyFront` so sibling
        //    workers hit `SharedLazyFront` and never call `KeptBodies::source` again.
        let read_key = ItemKey(0x0000_0001_0000_0000_0000_0000_0000_0A03);
        let source_calls = AtomicUsize::new(0);
        struct CountingReadKept<'a> {
            calls: &'a AtomicUsize,
            alloc: Alloc<'static>,
        }
        impl KeptBodies for CountingReadKept<'_> {
            fn source(&mut self, _key: ItemKey) -> Result<BodySource, TypedGap> {
                self.calls.fetch_add(1, Ordering::SeqCst);
                Ok(BodySource::Read(empty_checked(self.alloc)))
            }
        }

        let mut worker1 = SharedTyping::new(CountingReadKept { calls: &source_calls, alloc }, &shared, alloc);
        let r1 = crate::must_ok(
            worker1.check_one_with(
                read_key,
                |_k| panic!("BodySource::Read must not run check_one"),
                |_k, got| Ok(Some((3, crate::must_ok(got, "read checked")))),
            ),
            "worker1 read",
        );
        assert!(r1.is_some());
        assert_eq!(source_calls.load(Ordering::SeqCst), 1);

        let mut worker2 = SharedTyping::new(CountingReadKept { calls: &source_calls, alloc }, &shared, alloc);
        let r2 = crate::must_ok(
            worker2.check_one_with(
                read_key,
                |_k| panic!("cached BodySource::Read must not run check_one"),
                |_k, got| Ok(Some((3, crate::must_ok(got, "shared cached checked")))),
            ),
            "worker2 shared hit",
        );
        assert!(r2.is_some());
        assert_eq!(
            source_calls.load(Ordering::SeqCst),
            1,
            "sibling worker must hit SharedLazyFront cached BodySource::Read without calling KeptBodies::source"
        );
        assert_eq!(worker2.counts().read, 1);
    }
}
