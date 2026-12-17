//! [`ShardedFlight`]: bounded, cache-line-sharded singleflight coordination for deduplicating
//! concurrent cold computations across 18–128 workers without deadlocks (Rules 11, 12, 18, 75).
//!
//! Unlike [`crate::sync::Flight`] (which owns a single-lock cached value table and waits via
//! `Cx`), `ShardedFlight` coordinates *in-flight claims* alongside any external lock-free or
//! sharded backing table probed via `probe_ready`:
//! - `SHARDS` [`CachePadded`] buckets (default `64`, non-zero power of two) eliminate cross-core
//!   false sharing.
//! - Each shard caps concurrent tracked keys at `per_shard_cap` (Rule 18).
//! - Every waiter bounds its wait to `max_wait` (Rule 18) and requires an explicit caller-supplied
//!   acyclicity predicate `may_wait` (zero ambient TLS, Rule 75) before parking.
//! - Provides both RAII [`FlightGuard`] (`claim_or_wait`, unwind-safe automatic release on drop)
//!   and explicit token (`claim_token` / `release_token`) APIs with monotonic non-zero `u64`
//!   tokens preventing ABA releases.

use core::alloc::Allocator;
use core::{
    fmt,
    hash::{BuildHasher, Hash},
    sync::atomic::{AtomicU64, AtomicUsize, Ordering},
    time::Duration,
};

use blaze_hash::FixedState;
use blaze_own::Vec as OwnVec;

use crate::sync::{CachePadded, Lock, Signal};

/// Outcome of probing a [`ShardedFlight`] table via [`ShardedFlight::claim_or_wait`] or
/// [`ShardedFlight::claim_token`].
#[derive(Debug, PartialEq, Eq)]
pub enum ClaimResult<V, G> {
    /// Key was already published in the backing store on the lock-free fast path (or right before
    /// acquiring the flight claim).
    Hit(V),
    /// Key was in flight on a sibling worker, which finished and published it within `max_wait`.
    WaitedHit(V),
    /// Caller claimed exclusive flight ownership for this key; `G` is the RAII [`FlightGuard`]
    /// (for [`ShardedFlight::claim_or_wait`]) or the raw non-zero `u64` token (for
    /// [`ShardedFlight::claim_token`]).
    Claimed(G),
    /// A sibling worker was in flight for this key, but did not publish within `max_wait` (or
    /// another worker took over after abandonment); caller may compute independently without
    /// deadlocking.
    TimedOut,
    /// Singleflight wait/tracking was bypassed because `may_wait` was `false` (acyclicity guard)
    /// or the shard capacity or unique token space was exhausted. The caller computes independently without
    /// holding a flight slot.
    Bypassed,
}

struct Entry<K> {
    key: K,
    token: u64,
}

struct Shard<K, A: Allocator> {
    entries: Lock<OwnVec<Entry<K>, A>>,
    active: AtomicUsize,
    waiters: AtomicUsize,
    signal: Signal,
}

/// Bounded, cache-line-sharded singleflight coordinator over an explicit allocator `A`.
pub struct ShardedFlight<K, A: Allocator + Copy, const SHARDS: usize = 64> {
    shards: OwnVec<CachePadded<Shard<K, A>>, A>,
    per_shard_cap: usize,
    next_token: CachePadded<AtomicU64>,
}

/// RAII guard returned by [`ShardedFlight::claim_or_wait`]: automatically releases the in-flight
/// claim and wakes waiting siblings on drop (including unwinds).
#[must_use = "dropping a FlightGuard immediately releases the singleflight claim"]
pub struct FlightGuard<'a, K, A: Allocator + Copy, const SHARDS: usize = 64> {
    flight: &'a ShardedFlight<K, A, SHARDS>,
    shard_idx: usize,
    token: u64,
}

impl<K, A: Allocator + Copy, const SHARDS: usize> FlightGuard<'_, K, A, SHARDS> {
    /// The monotonic non-zero token identifying this claim.
    #[inline]
    pub const fn token(&self) -> u64 {
        self.token
    }

    /// Explicitly releases the claim and wakes any waiting siblings on this shard.
    #[inline]
    pub fn release(mut self) {
        self.release_claim();
    }

    fn release_claim(&mut self) {
        let tok = core::mem::take(&mut self.token);
        if tok != 0 {
            self.flight.release_in_shard(self.shard_idx, tok, |_| true);
        }
    }
}

impl<K, A: Allocator + Copy, const SHARDS: usize> Drop for FlightGuard<'_, K, A, SHARDS> {
    fn drop(&mut self) {
        self.release_claim();
    }
}

impl<K, A: Allocator + Copy, const SHARDS: usize> fmt::Debug for FlightGuard<'_, K, A, SHARDS> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("FlightGuard")
            .field("shard_idx", &self.shard_idx)
            .field("token", &self.token)
            .finish()
    }
}

#[inline]
fn shard_index<K: Hash, const SHARDS: usize>(key: &K) -> usize {
    let h = BuildHasher::hash_one(&FixedState, key);
    let mask = u64::try_from(SHARDS.wrapping_sub(1)).unwrap_or(0);
    usize::try_from(h & mask).unwrap_or(0)
}

impl<K, A: Allocator + Copy, const SHARDS: usize> ShardedFlight<K, A, SHARDS> {
    /// Creates a new `ShardedFlight` with `SHARDS` cache-line-padded shards in `alloc`, each
    /// tracking at most `per_shard_cap` concurrent in-flight keys (Rule 18).
    ///
    /// Compile-time asserts that `SHARDS` is a non-zero power of two.
    pub fn new_in(
        lock_name: &'static str,
        wait_name: &'static str,
        per_shard_cap: usize,
        alloc: A,
    ) -> Self {
        const {
            assert!(
                SHARDS > 0 && SHARDS.is_power_of_two(),
                "ShardedFlight: SHARDS must be a non-zero power of two"
            );
        }
        let mut shards = OwnVec::with_capacity_in(SHARDS, alloc);
        for _ in 0..SHARDS {
            shards.push(CachePadded::new(Shard {
                entries: Lock::new(lock_name, OwnVec::new_in(alloc)),
                active: AtomicUsize::new(0),
                waiters: AtomicUsize::new(0),
                signal: Signal::new(wait_name),
            }));
        }
        Self {
            shards,
            per_shard_cap,
            next_token: CachePadded::new(AtomicU64::new(0)),
        }
    }

    /// Number of cache-line-padded shards.
    #[inline]
    pub const fn shard_count(&self) -> usize {
        SHARDS
    }

    /// Maximum concurrent in-flight keys tracked per shard.
    #[inline]
    pub const fn per_shard_cap(&self) -> usize {
        self.per_shard_cap
    }

    /// Total number of currently active in-flight claims across all shards.
    pub fn active(&self) -> usize {
        let mut total = 0usize;
        for shard in self.shards.iter() {
            total = total.saturating_add(shard.active.load(Ordering::Acquire));
        }
        total
    }

    #[inline]
    fn next_token(&self) -> Option<u64> {
        match self.next_token.try_update(Ordering::Relaxed, Ordering::Relaxed, |n| n.checked_add(1)) {
            Ok(previous) => previous.checked_add(1),
            Err(_) => None,
        }
    }

    fn release_in_shard(&self, shard_idx: usize, token: u64, matches_key: impl Fn(&K) -> bool) -> bool {
        let Some(shard) = self.shards.get(shard_idx) else {
            return false;
        };
        if shard.active.load(Ordering::Acquire) == 0 {
            return false;
        }
        let mut guard = shard.entries.lock_briefly();
        let Some(pos) = guard.iter().position(|e| e.token == token && matches_key(&e.key)) else {
            return false;
        };
        let removed = guard.remove_swap(pos);
        shard.active.store(guard.len(), Ordering::Release);
        if shard.waiters.load(Ordering::SeqCst) > 0 {
            shard.signal.notify_all();
        }
        drop(guard);
        // K::drop may re-enter this shard or panic. Finish the release first.
        drop(removed);
        true
    }
}

impl<K: Eq + Hash, A: Allocator + Copy, const SHARDS: usize> ShardedFlight<K, A, SHARDS> {
    /// Probes `probe_ready` and, on miss, either waits for an active sibling computing `key`
    /// (when `may_wait` is `true`, bounded by `max_wait`) or claims exclusive flight ownership
    /// returning an RAII [`FlightGuard`] that releases automatically on drop (including unwinds).
    pub fn claim_or_wait<V>(
        &self,
        key: K,
        may_wait: bool,
        max_wait: Duration,
        probe_ready: impl FnMut() -> Option<V>,
    ) -> ClaimResult<V, FlightGuard<'_, K, A, SHARDS>> {
        let shard_idx = shard_index::<K, SHARDS>(&key);
        match self.claim_token_in_shard(shard_idx, key, may_wait, max_wait, probe_ready) {
            ClaimResult::Hit(v) => ClaimResult::Hit(v),
            ClaimResult::WaitedHit(v) => ClaimResult::WaitedHit(v),
            ClaimResult::Claimed(token) => {
                ClaimResult::Claimed(FlightGuard { flight: self, shard_idx, token })
            }
            ClaimResult::TimedOut => ClaimResult::TimedOut,
            ClaimResult::Bypassed => ClaimResult::Bypassed,
        }
    }

    /// Token-based counterpart of [`Self::claim_or_wait`] for trait/FFI boundaries that cannot
    /// carry a lifetime-bound [`FlightGuard`]. Pass the returned non-zero `u64` token to
    /// [`Self::release_token`] once finished (on both success and error paths).
    pub fn claim_token<V>(
        &self,
        key: K,
        may_wait: bool,
        max_wait: Duration,
        probe_ready: impl FnMut() -> Option<V>,
    ) -> ClaimResult<V, u64> {
        let shard_idx = shard_index::<K, SHARDS>(&key);
        self.claim_token_in_shard(shard_idx, key, may_wait, max_wait, probe_ready)
    }

    fn claim_token_in_shard<V>(
        &self,
        shard_idx: usize,
        key: K,
        may_wait: bool,
        max_wait: Duration,
        mut probe_ready: impl FnMut() -> Option<V>,
    ) -> ClaimResult<V, u64> {
        if let Some(hit) = probe_ready() {
            return ClaimResult::Hit(hit);
        }
        let Some(shard) = self.shards.get(shard_idx) else {
            return ClaimResult::Bypassed;
        };
        let mut waited = false;
        loop {
            let mut guard = shard.entries.lock_briefly();
            if let Some(hit) = probe_ready() {
                drop(guard);
                return if waited { ClaimResult::WaitedHit(hit) } else { ClaimResult::Hit(hit) };
            }
            if let Some(existing) = guard.iter().find(|e| e.key == key) {
                if !may_wait || waited {
                    drop(guard);
                    return if waited { ClaimResult::TimedOut } else { ClaimResult::Bypassed };
                }
                if max_wait.is_zero() {
                    drop(guard);
                    return ClaimResult::TimedOut;
                }
                waited = true;
                let target_token = existing.token;
                shard.waiters.fetch_add(1, Ordering::SeqCst);
                let timed_out = shard.signal.wait_while_for(
                    &mut guard,
                    |entries| entries.iter().any(|e| e.token == target_token),
                    max_wait,
                );
                shard.waiters.fetch_sub(1, Ordering::Release);
                drop(guard);
                if let Some(hit) = probe_ready() {
                    return ClaimResult::WaitedHit(hit);
                }
                if timed_out {
                    return ClaimResult::TimedOut;
                }
                // Sibling released without publishing (e.g. error or unwind): loop once to take
                // over ownership cleanly so waiters make forward progress.
                continue;
            }
            if guard.len() >= self.per_shard_cap {
                drop(guard);
                return ClaimResult::Bypassed;
            }
            let Some(token) = self.next_token() else {
                drop(guard);
                return ClaimResult::Bypassed;
            };
            guard.push(Entry { key, token });
            shard.active.store(guard.len(), Ordering::Release);
            drop(guard);
            // Captures can panic on drop before the caller receives the token.
            let mut owner = FlightGuard { flight: self, shard_idx, token };
            drop(probe_ready);
            let token = core::mem::take(&mut owner.token);
            return ClaimResult::Claimed(token);
        }
    }

    /// Releases an in-flight claim previously returned by [`Self::claim_token`] and wakes any
    /// waiting siblings on the same shard. Returns `true` if a matching `(key, token)` entry was
    /// removed, or `false` if already released or mismatched.
    pub fn release_token(&self, key: &K, token: u64) -> bool {
        if token == 0 {
            return false;
        }
        self.release_in_shard(shard_index::<K, SHARDS>(key), token, |claimed| claimed == key)
    }
}

impl<K, A: Allocator + Copy, const SHARDS: usize> fmt::Debug for ShardedFlight<K, A, SHARDS> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ShardedFlight")
            .field("shards", &SHARDS)
            .field("per_shard_cap", &self.per_shard_cap)
            .field("active", &self.active())
            .finish()
    }
}

#[cfg(test)]
mod tests {
    use core::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
    use core::time::Duration;

    use blaze_own::{Arc, Vec as OwnVec, testing::heap};

    use super::{ClaimResult, ShardedFlight};
    use crate::sync::Lock;

    #[cfg(panic = "unwind")]
    #[test]
    fn release_finishes_before_dropping_the_key() {
        #[derive(PartialEq, Eq, Hash)]
        struct Key;
        impl Drop for Key {
            fn drop(&mut self) {
                panic!("key destructor failed");
            }
        }
        let flight: ShardedFlight<Key, _, 1> =
            ShardedFlight::new_in("test.sf.drop.lock", "test.sf.drop.wait", 1, heap().alloc());
        let ClaimResult::Claimed(owner) = flight.claim_or_wait(Key, true, Duration::ZERO, || None::<()>) else {
            panic!("a fresh key must be claimed");
        };
        let failed = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| drop(owner)));
        assert!(failed.is_err());
        assert_eq!(flight.active(), 0);
    }

    #[test]
    fn claim_hit_bypass_and_token_release_invariants() {
        let h = heap();
        let flight: ShardedFlight<u64, _, 64> =
            ShardedFlight::new_in("test.sf.lock", "test.sf.wait", 16, h.alloc());
        assert_eq!(flight.shard_count(), 64);
        assert_eq!(flight.per_shard_cap(), 16);
        assert_eq!(flight.active(), 0);

        let backing: Lock<Option<u64>> = Lock::new("test.sf.backing", None);

        // Cold claim returns RAII guard.
        let guard = match flight.claim_or_wait(7u64, true, Duration::from_secs(1), || {
            *backing.lock_briefly()
        }) {
            ClaimResult::Claimed(g) => g,
            other => panic!("expected Claimed, got {other:?}"),
        };
        assert_ne!(guard.token(), 0);
        assert_eq!(flight.active(), 1);

        // While in flight, `may_wait = false` (acyclicity guard) bypasses without deadlocking.
        let bypassed = flight.claim_or_wait(7u64, false, Duration::from_secs(1), || {
            *backing.lock_briefly()
        });
        assert!(matches!(bypassed, ClaimResult::Bypassed));

        // Publish into backing store and release via explicit `release`.
        *backing.lock_briefly() = Some(777);
        guard.release();
        assert_eq!(flight.active(), 0);

        // Subsequent probe takes fast-path Hit.
        let hit = flight.claim_or_wait(7u64, true, Duration::from_secs(1), || {
            *backing.lock_briefly()
        });
        assert!(matches!(hit, ClaimResult::Hit(777)));

        // Token API: wrong token does not release, matching token releases once.
        let tok = match flight.claim_token(99u64, true, Duration::from_secs(1), || None::<u64>) {
            ClaimResult::Claimed(t) => t,
            other => panic!("expected Claimed token, got {other:?}"),
        };
        assert_eq!(flight.active(), 1);
        assert!(!flight.release_token(&99u64, tok.wrapping_add(1)));
        assert!(!flight.release_token(&99u64, 0));
        assert_eq!(flight.active(), 1);
        assert!(flight.release_token(&99u64, tok));
        assert_eq!(flight.active(), 0);
        assert!(!flight.release_token(&99u64, tok));
    }

    #[test]
    fn per_shard_cap_bypasses_and_recovers_after_release() {
        let h = heap();
        let flight: ShardedFlight<u64, _, 1> =
            ShardedFlight::new_in("test.sf.cap.lock", "test.sf.cap.wait", 2, h.alloc());

        let g1 = match flight.claim_or_wait(1u64, true, Duration::from_secs(1), || None::<u64>) {
            ClaimResult::Claimed(g) => g,
            other => panic!("expected Claimed for key 1, got {other:?}"),
        };
        let g2 = match flight.claim_or_wait(2u64, true, Duration::from_secs(1), || None::<u64>) {
            ClaimResult::Claimed(g) => g,
            other => panic!("expected Claimed for key 2, got {other:?}"),
        };
        assert_eq!(flight.active(), 2);

        // Third distinct key on full single shard bypasses cleanly.
        let overflow = flight.claim_or_wait(3u64, true, Duration::from_secs(1), || None::<u64>);
        assert!(matches!(overflow, ClaimResult::Bypassed));
        assert_eq!(flight.active(), 2);

        drop(g1);
        assert_eq!(flight.active(), 1);

        let g3 = match flight.claim_or_wait(3u64, true, Duration::from_secs(1), || None::<u64>) {
            ClaimResult::Claimed(g) => g,
            other => panic!("expected Claimed for key 3 after release, got {other:?}"),
        };
        assert_eq!(flight.active(), 2);
        drop(g2);
        drop(g3);
        assert_eq!(flight.active(), 0);
    }

    #[test]
    fn guard_drop_releases_claim_on_unwind() {
        let h = heap();
        let flight: ShardedFlight<u64, _, 8> =
            ShardedFlight::new_in("test.sf.unwind.lock", "test.sf.unwind.wait", 8, h.alloc());

        let unwound = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            let _guard = match flight.claim_or_wait(11u64, true, Duration::from_secs(1), || {
                None::<u64>
            }) {
                ClaimResult::Claimed(g) => g,
                other => panic!("expected Claimed, got {other:?}"),
            };
            assert_eq!(flight.active(), 1);
            panic!("simulated worker failure");
        }));
        assert!(unwound.is_err());
        assert_eq!(flight.active(), 0);

        let reclaimed = flight.claim_or_wait(11u64, true, Duration::from_secs(1), || None::<u64>);
        assert!(matches!(reclaimed, ClaimResult::Claimed(_)));
        drop(reclaimed);
        assert_eq!(flight.active(), 0);
    }

    #[test]
    fn concurrent_workers_deduplicate_and_wake_waiters() {
        let h = heap();
        let shared = h.shared();
        struct State<A: core::alloc::Allocator + Copy> {
            flight: ShardedFlight<u64, A, 16>,
            backing: Lock<Option<u64>>,
            computes: AtomicUsize,
            waited_hits: AtomicUsize,
            ready_gate: AtomicBool,
        }
        let state = Arc::new_in(
            State {
                flight: ShardedFlight::new_in(
                    "test.sf.conc.lock",
                    "test.sf.conc.wait",
                    16,
                    shared,
                ),
                backing: Lock::new("test.sf.conc.backing", None),
                computes: AtomicUsize::new(0),
                waited_hits: AtomicUsize::new(0),
                ready_gate: AtomicBool::new(false),
            },
            shared,
        );

        let mut handles = OwnVec::with_capacity_in(8, h.alloc());
        for _ in 0..8 {
            let st = Arc::clone(&state);
            handles.push(std::thread::spawn(move || {
                while !st.ready_gate.load(Ordering::Acquire) {
                    core::hint::spin_loop();
                }
                match st.flight.claim_or_wait(42u64, true, Duration::from_secs(5), || {
                    *st.backing.lock_briefly()
                }) {
                    ClaimResult::Hit(v) => v,
                    ClaimResult::WaitedHit(v) => {
                        st.waited_hits.fetch_add(1, Ordering::Relaxed);
                        v
                    }
                    ClaimResult::Claimed(guard) => {
                        st.computes.fetch_add(1, Ordering::Relaxed);
                        std::thread::sleep(Duration::from_millis(10));
                        *st.backing.lock_briefly() = Some(999);
                        drop(guard);
                        999
                    }
                    other => panic!("unexpected ClaimResult in concurrent test: {other:?}"),
                }
            }));
        }

        state.ready_gate.store(true, Ordering::Release);
        for handle in handles {
            let Ok(val) = handle.join() else {
                panic!("worker thread panicked");
            };
            assert_eq!(val, 999);
        }
        assert_eq!(state.computes.load(Ordering::Relaxed), 1);
        assert_eq!(state.flight.active(), 0);
    }

    #[test]
    fn waiter_times_out_or_takes_over_after_abandonment() {
        let h = heap();
        let shared = h.shared();
        let flight = Arc::new_in(
            ShardedFlight::<u64, _, 8>::new_in(
                "test.sf.to.lock",
                "test.sf.to.wait",
                8,
                shared,
            ),
            shared,
        );

        // Timeout when owner holds past `max_wait`.
        let owner_guard =
            match flight.claim_or_wait(5u64, true, Duration::from_secs(1), || None::<u64>) {
                ClaimResult::Claimed(g) => g,
                other => panic!("expected owner Claimed, got {other:?}"),
            };
        let f_to = Arc::clone(&flight);
        let timeout_thread = std::thread::spawn(move || {
            matches!(f_to.claim_or_wait(5u64, true, Duration::from_millis(5), || None::<u64>), ClaimResult::TimedOut)
        });
        let Ok(timed_out) = timeout_thread.join() else {
            panic!("timeout thread panicked");
        };
        assert!(timed_out);

        // Takeover when owner abandons without publishing.
        let f_take = Arc::clone(&flight);
        let takeover_thread = std::thread::spawn(move || {
            match f_take.claim_or_wait(5u64, true, Duration::from_secs(2), || None::<u64>) {
                ClaimResult::Claimed(g) => {
                    drop(g);
                    true
                }
                ClaimResult::Hit(_) | ClaimResult::WaitedHit(_) | ClaimResult::TimedOut | ClaimResult::Bypassed => false,
            }
        });
        std::thread::sleep(Duration::from_millis(10));
        drop(owner_guard);
        let Ok(took_over) = takeover_thread.join() else {
            panic!("takeover thread panicked");
        };
        assert!(took_over, "waiter should claim ownership after owner abandoned");
        assert_eq!(flight.active(), 0);
    }
}
