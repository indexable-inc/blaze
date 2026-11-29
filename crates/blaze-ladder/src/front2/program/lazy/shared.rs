//! Command-scoped shared immutable/sharded front-end cache for parallel [`super::LazyProgram`]
//! workers (Phase 3: 128-core scaling).
//!
//! Each parallel export worker runs its own small, resettable [`super::LazyProgram`] epoch over a
//! bounded bump [`blaze_mem::Frame`] while sharing ONE [`SharedLazyFront`] across all workers and
//! all worker epochs:
//!
//! 1. **Frozen heads (`BZFZ`)**: canonical position-independent head records keyed by
//!    `want_bytes(cell)` (same canonical form as `front2/tables/head.rs`), so no head is parsed or
//!    lowered more than once across 128 workers or after worker frame resets.
//! 2. **Evaluated const-generic / array-length bit patterns (`const_bits`)**: `LibKey -> u128`,
//!    eliminating redundant `eval_len` evaluations across workers.
//! 3. **Pure evaluated constants (`pure_consts`) and statics (`pure_statics`)**: self-contained
//!    [`DataRecord`] values whose relocations reference only `DataTarget::Local` or
//!    `DataTarget::Static` (no evaluator-local `InstanceKey` or `VtableKey`), eliminating 12x–128x
//!    re-evaluation of giant lookup/Unicode/PHF `const` tables (`Consts::check_as`).
//! 4. **Per-crate member & lang-member indexes (`crate_members`, `lang_members`)**: built once per
//!    `CrateItemKey` via `MemberWant::NameOnly` and shared via `Arc<SharedMemberIndex>`.
//! 5. **On-the-fly checked dependency/toolchain `Typed` (`Checked`) records (`typed`)**: canonical
//!    `checked_record::encode` bytes keyed by non-local `ItemKey`, so dependency/toolchain bodies
//!    not yet in the pre-walk store snapshot are typechecked at most once across all workers.
//!
//! Concurrency & determinism invariants:
//! - Every concurrent table is partitioned into [`SHARDS`] (64) 128-byte cache-line-padded shards
//!   guarded by named [`blaze_core::lock::ReadLock`]s (Rule 12), held ONLY for O(1) map lookup /
//!   `Arc::clone` / insert and NEVER across lowering, typechecking, or allocation-heavy work.
//! - Every table is strictly bounded (Rule 18): once a cap is reached, additional puts are cleanly
//!   dropped without panicking or growing unboundedly.
//! - Append-only, canonical-value semantics (Rule 25): every cached value is a pure function of
//!   its key and immutable crate records, so program output never depends on worker scheduling.
//! - Command-scoped lifetime (Rule 70): owned by the command and dropped cleanly at command end.

use core::sync::atomic::{AtomicU64, AtomicUsize, Ordering};
use core::time::Duration;
use std::alloc::Global;
use std::sync::Arc;

use blaze_build::data::{DataAlloc, DataRecord, DataReloc, DataTarget};
use blaze_build::StaticItem;
use blaze_core::lock::{Lock, ReadLock, Signal};
use blaze_core::wait::{Clock as _, Monotonic};
use blaze_hash::{FixedState, Map, MapOpts};
use blaze_id::{CrateItemKey, ItemKey as LibKey};
use blaze_own::{SharedAlloc, String as OwnString, Vec as OwnVec};
use blaze_typeck::ItemKey;

use crate::front2::keys::MemberKind;
use crate::front2::tables::head::WANT_BYTES;

/// Number of cache-line-padded shards per hot concurrent table. Power of two so shard selection is
/// a single bitmask with zero division and zero false sharing across 128-core ARM64 servers and
/// Apple Silicon M-series (128-byte cache lines).
pub const SHARDS: usize = 64;

/// Maximum frozen head cells retained in one command's [`SharedLazyFront`] (Rule 18).
pub const MAX_FROZEN_HEADS: usize = 512_000;
/// Maximum evaluated constant bit patterns (`LibKey -> u128`) retained (Rule 18).
pub const MAX_CONST_BITS: usize = 256_000;
/// Maximum pure constant [`DataRecord`]s retained (Rule 18).
pub const MAX_PURE_CONSTS: usize = 131_072;
/// Maximum pure static [`DataRecord`]s retained (Rule 18).
pub const MAX_PURE_STATICS: usize = 65_536;
/// Maximum freshly checked dependency/toolchain `Typed` records retained (Rule 18).
pub const MAX_TYPED_BODIES: usize = 131_072;
/// Maximum converged polymorphization usage summaries retained across parallel workers (Rule 18).
pub const MAX_POLY_USAGE: usize = 131_072;
/// Maximum per-crate member indexes retained (Rule 18).
pub const MAX_CRATE_MEMBER_INDEXES: usize = 4_096;
/// Maximum concurrent in-flight singleflight claims tracked per shard (Rule 18).
pub const MAX_SINGLEFLIGHT_PER_SHARD: usize = 256;
/// Bounded wait for a sibling worker finishing an in-flight `typed` body check (Rule 18).
pub const TYPED_SINGLEFLIGHT_WAIT: Duration = Duration::from_millis(40);
/// Bounded wait for a sibling worker finishing an in-flight `heads` freeze (Rule 18).
pub const HEAD_SINGLEFLIGHT_WAIT: Duration = Duration::from_millis(15);
/// Lease expiry for an in-flight singleflight claim whose owner errored, hit CAS, or panicked
/// without publishing (Rule 18: guarantees zero permanent stalls).
pub const SINGLEFLIGHT_LEASE: Duration = Duration::from_millis(250);

/// Immutable shared byte buffer allocated in [`SharedAlloc`], returned from shard lookups with an
/// O(1) atomic refcount increment so shard locks are dropped immediately.
pub type SharedBytes = Arc<OwnVec<u8, SharedAlloc<'static>>, SharedAlloc<'static>>;

/// 128-byte cache-line-padded wrapper preventing false sharing across 128-core NUMA/SMP servers
/// and Apple Silicon P/E clusters.
#[repr(align(128))]
struct CachePadded<T>(T);

impl<T> CachePadded<T> {
    const fn new(value: T) -> Self {
        Self(value)
    }
}

/// Snapshot of [`SharedLazyFront`] cache telemetry for `blaze build --stats` and tests.
#[derive(Clone, Copy, Default, Debug, PartialEq, Eq)]
pub struct SharedLazyFrontStats {
    pub head_hits: u64,
    pub head_misses: u64,
    pub head_puts: u64,
    pub head_singleflight_waits: u64,
    pub head_singleflight_hits: u64,
    pub const_bit_hits: u64,
    pub const_bit_misses: u64,
    pub pure_const_hits: u64,
    pub pure_const_misses: u64,
    pub pure_static_hits: u64,
    pub pure_static_misses: u64,
    pub member_index_hits: u64,
    pub member_index_misses: u64,
    pub typed_hits: u64,
    pub typed_misses: u64,
    pub typed_puts: u64,
    pub typed_singleflight_waits: u64,
    pub typed_singleflight_hits: u64,
    pub poly_usage_hits: u64,
    pub poly_usage_misses: u64,
    pub poly_usage_puts: u64,
    pub poly_generic_calls: u64,
    pub poly_canonicalized_calls: u64,
}

struct ShardCounterRow {
    head_hits: AtomicU64,
    head_misses: AtomicU64,
    head_puts: AtomicU64,
    head_singleflight_waits: AtomicU64,
    head_singleflight_hits: AtomicU64,
    const_bit_hits: AtomicU64,
    const_bit_misses: AtomicU64,
    pure_const_hits: AtomicU64,
    pure_const_misses: AtomicU64,
    pure_static_hits: AtomicU64,
    pure_static_misses: AtomicU64,
    member_index_hits: AtomicU64,
    member_index_misses: AtomicU64,
    typed_hits: AtomicU64,
    typed_misses: AtomicU64,
    typed_puts: AtomicU64,
    typed_singleflight_waits: AtomicU64,
    typed_singleflight_hits: AtomicU64,
    poly_usage_hits: AtomicU64,
    poly_usage_misses: AtomicU64,
    poly_usage_puts: AtomicU64,
    poly_generic_calls: AtomicU64,
    poly_canonicalized_calls: AtomicU64,
}

impl ShardCounterRow {
    const fn new() -> Self {
        Self {
            head_hits: AtomicU64::new(0),
            head_misses: AtomicU64::new(0),
            head_puts: AtomicU64::new(0),
            head_singleflight_waits: AtomicU64::new(0),
            head_singleflight_hits: AtomicU64::new(0),
            const_bit_hits: AtomicU64::new(0),
            const_bit_misses: AtomicU64::new(0),
            pure_const_hits: AtomicU64::new(0),
            pure_const_misses: AtomicU64::new(0),
            pure_static_hits: AtomicU64::new(0),
            pure_static_misses: AtomicU64::new(0),
            member_index_hits: AtomicU64::new(0),
            member_index_misses: AtomicU64::new(0),
            typed_hits: AtomicU64::new(0),
            typed_misses: AtomicU64::new(0),
            typed_puts: AtomicU64::new(0),
            typed_singleflight_waits: AtomicU64::new(0),
            typed_singleflight_hits: AtomicU64::new(0),
            poly_usage_hits: AtomicU64::new(0),
            poly_usage_misses: AtomicU64::new(0),
            poly_usage_puts: AtomicU64::new(0),
            poly_generic_calls: AtomicU64::new(0),
            poly_canonicalized_calls: AtomicU64::new(0),
        }
    }
}

struct ShardCounters {
    rows: [CachePadded<ShardCounterRow>; SHARDS],
}

impl ShardCounters {
    const fn new() -> Self {
        Self { rows: [const { CachePadded::new(ShardCounterRow::new()) }; SHARDS] }
    }

    #[inline]
    fn row(&self, shard: usize) -> &ShardCounterRow {
        &self.rows[shard & (SHARDS - 1)].0
    }

    fn snapshot(&self) -> SharedLazyFrontStats {
        let mut out = SharedLazyFrontStats::default();
        for padded in self.rows.iter() {
            let r = &padded.0;
            out.head_hits += r.head_hits.load(Ordering::Relaxed);
            out.head_misses += r.head_misses.load(Ordering::Relaxed);
            out.head_puts += r.head_puts.load(Ordering::Relaxed);
            out.head_singleflight_waits += r.head_singleflight_waits.load(Ordering::Relaxed);
            out.head_singleflight_hits += r.head_singleflight_hits.load(Ordering::Relaxed);
            out.const_bit_hits += r.const_bit_hits.load(Ordering::Relaxed);
            out.const_bit_misses += r.const_bit_misses.load(Ordering::Relaxed);
            out.pure_const_hits += r.pure_const_hits.load(Ordering::Relaxed);
            out.pure_const_misses += r.pure_const_misses.load(Ordering::Relaxed);
            out.pure_static_hits += r.pure_static_hits.load(Ordering::Relaxed);
            out.pure_static_misses += r.pure_static_misses.load(Ordering::Relaxed);
            out.member_index_hits += r.member_index_hits.load(Ordering::Relaxed);
            out.member_index_misses += r.member_index_misses.load(Ordering::Relaxed);
            out.typed_hits += r.typed_hits.load(Ordering::Relaxed);
            out.typed_misses += r.typed_misses.load(Ordering::Relaxed);
            out.typed_puts += r.typed_puts.load(Ordering::Relaxed);
            out.typed_singleflight_waits += r.typed_singleflight_waits.load(Ordering::Relaxed);
            out.typed_singleflight_hits += r.typed_singleflight_hits.load(Ordering::Relaxed);
            out.poly_usage_hits += r.poly_usage_hits.load(Ordering::Relaxed);
            out.poly_usage_misses += r.poly_usage_misses.load(Ordering::Relaxed);
            out.poly_usage_puts += r.poly_usage_puts.load(Ordering::Relaxed);
            out.poly_generic_calls += r.poly_generic_calls.load(Ordering::Relaxed);
            out.poly_canonicalized_calls += r.poly_canonicalized_calls.load(Ordering::Relaxed);
        }
        out
    }
}

struct MapShard<K, V> {
    map: ReadLock<Map<K, V, FixedState, SharedAlloc<'static>>>,
    count: AtomicUsize,
}

/// Bounded append-only 64-shard concurrent map using named [`ReadLock`]s and explicit
/// [`SharedAlloc`] (Rules 11, 12, 18).
struct ShardedMap<K, V> {
    shards: OwnVec<CachePadded<MapShard<K, V>>, SharedAlloc<'static>>,
    cap: usize,
    per_shard_cap: usize,
}

impl<K: Eq + core::hash::Hash, V> ShardedMap<K, V> {
    fn new_in(lock_name: &'static str, cap: usize, alloc: SharedAlloc<'static>) -> Self {
        let mut shards = OwnVec::with_capacity_in(SHARDS, alloc);
        for _ in 0..SHARDS {
            let map = Map::new(MapOpts { hasher: FixedState, alloc, capacity: None });
            shards.push(CachePadded::new(MapShard {
                map: ReadLock::new(lock_name, map),
                count: AtomicUsize::new(0),
            }));
        }
        Self { shards, cap, per_shard_cap: cap / SHARDS }
    }

    #[inline]
    fn get_cloned(&self, shard: usize, key: &K) -> Option<V>
    where
        V: Clone,
    {
        let bucket = self.shards.get(shard & (SHARDS - 1))?;
        let guard = bucket.0.map.read();
        guard.get(key).cloned()
    }

    #[inline]
    fn contains(&self, shard: usize, key: &K) -> bool {
        let Some(bucket) = self.shards.get(shard & (SHARDS - 1)) else {
            return false;
        };
        let guard = bucket.0.map.read();
        guard.contains_key(key)
    }

    #[inline]
    fn at_cap(&self, shard_entry: &MapShard<K, V>) -> bool {
        if self.per_shard_cap > 0 {
            shard_entry.count.load(Ordering::Relaxed) >= self.per_shard_cap
        } else {
            self.len() >= self.cap
        }
    }

    /// Inserts `(key, value)` if absent and under [`Self::cap`]. Returns `true` iff newly inserted.
    fn insert_if_absent(&self, shard: usize, key: K, make_val: impl FnOnce() -> V) -> bool {
        let Some(bucket) = self.shards.get(shard & (SHARDS - 1)) else {
            return false;
        };
        let entry = &bucket.0;
        // Fast pre-check under read lock avoids write-lock acquisition on duplicates.
        {
            let guard = entry.map.read();
            if guard.contains_key(&key) {
                return false;
            }
        }
        if self.at_cap(entry) {
            return false;
        }
        let val = make_val();
        let mut guard = entry.map.write();
        if guard.contains_key(&key) {
            return false;
        }
        if self.at_cap(entry) {
            return false;
        }
        guard.insert(key, val);
        entry.count.fetch_add(1, Ordering::Relaxed);
        true
    }

    fn len(&self) -> usize {
        self.shards.iter().map(|s| s.0.count.load(Ordering::Relaxed)).sum()
    }
}

/// Outcome of probing a key-sharded bounded singleflight table (`claim_or_wait`).
#[derive(Debug)]
pub enum SingleflightClaim {
    /// Key was already present in the shared table (zero wait).
    Hit(SharedBytes),
    /// Key was in flight on a sibling worker, which published it before the bounded wait elapsed.
    WaitedHit(SharedBytes),
    /// Caller claimed ownership to compute and publish this key.
    Claimed,
    /// A sibling worker did not publish within the bounded wait (Rule 18): caller may proceed
    /// independently without blocking or deadlocking.
    TimedOut,
}

#[derive(Clone, Copy)]
struct InFlightEntry {
    owner: u64,
    since: Duration,
}

struct SingleflightShard<K> {
    state: Lock<Map<K, InFlightEntry, FixedState, SharedAlloc<'static>>>,
    active: AtomicUsize,
    waiters: AtomicUsize,
    sig: Signal,
}

/// 64-shard cache-line-padded bounded singleflight table (Rules 11, 12, 18) preventing 18–128
/// workers from redundantly typechecking the same dependency body or freezing the same head cell
/// in parallel, while guaranteeing zero deadlocks via same-thread re-entry checks, bounded waits,
/// and lease expiry.
struct ShardedSingleflight<K> {
    shards: OwnVec<CachePadded<SingleflightShard<K>>, SharedAlloc<'static>>,
    clock: Monotonic,
}

impl<K: Copy + Eq + core::hash::Hash> ShardedSingleflight<K> {
    fn new_in(lock_name: &'static str, sig_name: &'static str, alloc: SharedAlloc<'static>) -> Self {
        let mut shards = OwnVec::with_capacity_in(SHARDS, alloc);
        for _ in 0..SHARDS {
            let map = Map::new(MapOpts { hasher: FixedState, alloc, capacity: None });
            shards.push(CachePadded::new(SingleflightShard {
                state: Lock::new(lock_name, map),
                active: AtomicUsize::new(0),
                waiters: AtomicUsize::new(0),
                sig: Signal::new(sig_name),
            }));
        }
        Self { shards, clock: Monotonic::new() }
    }

    fn claim_or_wait(
        &self,
        shard: usize,
        key: K,
        max_wait: Duration,
        probe_ready: impl Fn() -> Option<SharedBytes>,
    ) -> SingleflightClaim {
        if let Some(hit) = probe_ready() {
            return SingleflightClaim::Hit(hit);
        }
        let Some(bucket) = self.shards.get(shard & (SHARDS - 1)) else {
            return SingleflightClaim::Claimed;
        };
        let sf = &bucket.0;
        let tid = blaze_sys::posix::thread::thread_id();
        let now = self.clock.now();

        let mut guard = sf.state.lock();
        if let Some(&entry) = guard.get(&key) {
            if entry.owner == tid {
                return SingleflightClaim::Claimed;
            }
            let elapsed = now.saturating_sub(entry.since);
            if elapsed < SINGLEFLIGHT_LEASE {
                let wait = max_wait.min(SINGLEFLIGHT_LEASE.saturating_sub(elapsed));
                sf.waiters.fetch_add(1, Ordering::SeqCst);
                let _ = sf.sig.wait_while_for(
                    &mut guard,
                    |m| m.get(&key).is_some_and(|e| e.owner != tid),
                    wait,
                );
                sf.waiters.fetch_sub(1, Ordering::Release);
                drop(guard);
                return match probe_ready() {
                    Some(hit) => SingleflightClaim::WaitedHit(hit),
                    None => SingleflightClaim::TimedOut,
                };
            }
            // Expired lease: take over ownership cleanly.
            guard.insert(key, InFlightEntry { owner: tid, since: now });
            sf.active.store(guard.len(), Ordering::Release);
        } else if guard.len() < MAX_SINGLEFLIGHT_PER_SHARD {
            guard.insert(key, InFlightEntry { owner: tid, since: now });
            sf.active.store(guard.len(), Ordering::Release);
        }
        drop(guard);

        // Close the narrow race where a publisher wrote into the value map and called `finish`
        // between the initial fast-path probe and inserting our in-flight claim.
        if let Some(hit) = probe_ready() {
            self.finish(shard, &key);
            return SingleflightClaim::Hit(hit);
        }
        SingleflightClaim::Claimed
    }

    fn finish(&self, shard: usize, key: &K) {
        let Some(bucket) = self.shards.get(shard & (SHARDS - 1)) else {
            return;
        };
        let sf = &bucket.0;
        if sf.active.load(Ordering::Acquire) == 0 {
            return;
        }
        let mut guard = sf.state.lock();
        if guard.remove(key).is_some() {
            sf.active.store(guard.len(), Ordering::Release);
            if sf.waiters.load(Ordering::SeqCst) > 0 {
                sf.sig.notify_all();
            }
        }
    }
}

/// Self-contained [`DataRecord`] allocation stored in [`SharedAlloc`] (only relocations targeting
/// `DataTarget::Local` or `DataTarget::Static`, never evaluator-local `Fn`/`Vtable` indices).
struct SharedDataAlloc {
    bytes: OwnVec<u8, SharedAlloc<'static>>,
    align: u8,
    mutable: bool,
    relocs: OwnVec<DataReloc, SharedAlloc<'static>>,
}

/// Immutable self-contained constant or static [`DataRecord`] shared across all workers.
pub struct SharedDataRecord {
    allocs: OwnVec<SharedDataAlloc, SharedAlloc<'static>>,
}

/// Returns `true` iff `record` has zero evaluator-local relocations (`DataTarget::Fn` or
/// `DataTarget::Vtable`) and zero body-local static relocations (`DataTarget::Static` with
/// `is_body_local`), so its bytes + relocations can be reused safely on any worker without
/// consulting the producing worker's `Consts` table or body-local `Keys` entries.
pub fn is_self_contained_data_record<A: core::alloc::Allocator>(record: &DataRecord<A>) -> bool {
    for alloc in record.allocs.iter() {
        for reloc in alloc.relocs.iter() {
            match reloc.target {
                DataTarget::Local(_) => {}
                DataTarget::Static(k) => {
                    if is_body_local(k) {
                        return false;
                    }
                }
                DataTarget::Fn(_) | DataTarget::Vtable(_) => return false,
            }
        }
    }
    true
}

impl SharedDataRecord {
    fn from_record(record: &DataRecord<Global>, shared: SharedAlloc<'static>) -> Self {
        let mut allocs = OwnVec::with_capacity_in(record.allocs.len(), shared);
        for a in record.allocs.iter() {
            let mut bytes = OwnVec::with_capacity_in(a.bytes.len(), shared);
            bytes.extend_from_slice(a.bytes.as_slice());
            let mut relocs = OwnVec::with_capacity_in(a.relocs.len(), shared);
            relocs.extend_from_slice(a.relocs.as_slice());
            allocs.push(SharedDataAlloc { bytes, align: a.align, mutable: a.mutable, relocs });
        }
        Self { allocs }
    }

    /// Materializes a local `DataRecord<Global>` copy for a worker's `LazyProgram::const_values` /
    /// `statics` table.
    pub fn to_global_record(&self) -> DataRecord<Global> {
        let mut allocs = std::vec::Vec::with_capacity_in(self.allocs.len(), Global);
        for a in self.allocs.iter() {
            let mut bytes = std::vec::Vec::with_capacity_in(a.bytes.len(), Global);
            bytes.extend_from_slice(a.bytes.as_slice());
            let mut relocs = std::vec::Vec::with_capacity_in(a.relocs.len(), Global);
            relocs.extend_from_slice(a.relocs.as_slice());
            allocs.push(DataAlloc { bytes, align: a.align, mutable: a.mutable, relocs });
        }
        DataRecord { allocs }
    }
}

/// One indexed member row inside [`SharedMemberIndex`] referencing a slice of its flat name buffer.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct SharedMemberRow {
    pub container: LibKey,
    pub kind: MemberKind,
    name_at: u32,
    name_len: u32,
}

/// Immutable per-crate member index shared via `Arc` across all workers and worker epochs,
/// eliminating 128× redundant crate-wide `each_item` / `each_member_matching` scans.
pub(super) struct SharedMemberIndex {
    rows: Map<ItemKey, Option<SharedMemberRow>, FixedState, SharedAlloc<'static>>,
    names: OwnString<SharedAlloc<'static>>,
    pub containers: u32,
}

impl SharedMemberIndex {
    pub(super) fn new_in(containers: u32, alloc: SharedAlloc<'static>) -> Self {
        Self {
            rows: Map::new(MapOpts { hasher: FixedState, alloc, capacity: None }),
            names: OwnString::new_in(alloc),
            containers,
        }
    }

    pub(super) fn put(&mut self, key: ItemKey, container: LibKey, kind: MemberKind, name: &str) {
        if let Some(existing) = self.rows.get(&key).copied() {
            match existing {
                Some(first) => {
                    let same = first.container == container
                        && first.kind == kind
                        && self.name_of(first) == name;
                    if !same {
                        self.rows.insert(key, None);
                    }
                }
                None => {}
            }
            return;
        }
        let Ok(name_at) = u32::try_from(self.names.len()) else { return };
        let Ok(name_len) = u32::try_from(name.len()) else { return };
        self.names.push_str(name);
        self.rows.insert(key, Some(SharedMemberRow { container, kind, name_at, name_len }));
    }

    pub(super) fn get(&self, key: ItemKey) -> Option<Option<(LibKey, MemberKind, &str)>> {
        self.rows.get(&key).map(|opt| opt.map(|row| (row.container, row.kind, self.name_of(row))))
    }

    pub(super) fn len(&self) -> usize {
        self.rows.len()
    }

    pub(super) fn find_member_fn(&self, mut f: impl FnMut(ItemKey) -> Option<(ItemKey, bool)>) -> Option<(ItemKey, bool)> {
        for (&fk, row) in self.rows.iter() {
            let Some(row) = *row else { continue };
            if row.kind != MemberKind::Fn {
                continue;
            }
            if let Some(hit) = f(fk) {
                return Some(hit);
            }
        }
        None
    }

    #[inline]
    fn name_of(&self, row: SharedMemberRow) -> &str {
        let start = row.name_at as usize;
        let end = start.saturating_add(row.name_len as usize);
        self.names.as_str().get(start..end).unwrap_or("")
    }
}

/// Returns `true` iff checker key `key` is a body-local item (`LibKey::INNER` set in byte 8).
#[inline]
pub fn is_body_local(key: ItemKey) -> bool {
    key.0.to_be_bytes()[8] & LibKey::INNER != 0
}

#[inline]
fn shard_of_want(key: &[u8; WANT_BYTES]) -> usize {
    // Bytes 0 is tag, bytes 1..9 are crate prefix, bytes 9..33 are item hash, bytes 33..49 are
    // member key hash. Mix high-entropy hash bytes so items in the same crate spread across all
    // 64 shards uniformly.
    (usize::from(key[0]) ^ usize::from(key[9]) ^ (usize::from(key[10]) << 1) ^ usize::from(key[33]) ^ (usize::from(key[34]) << 2))
        & (SHARDS - 1)
}

#[inline]
fn shard_of_lib_key(key: LibKey) -> usize {
    // Bytes 0..8 are crate prefix; bytes 8..32 are item hash.
    (usize::from(key.0.0[8]) ^ (usize::from(key.0.0[9]) << 1) ^ (usize::from(key.0.0[10]) << 2)) & (SHARDS - 1)
}

#[inline]
fn shard_of_item_key(key: ItemKey) -> usize {
    // High 64 bits are crate prefix; low 64 bits are item hash.
    let lo = key.0 as u64;
    ((lo as usize) ^ ((lo >> 8) as usize) ^ ((lo >> 16) as usize)) & (SHARDS - 1)
}

/// Non-local origin of a checker [`ItemKey`] stored alongside cached [`SharedPolyUsage`] entries
/// so sibling compiles and fresh worker epochs can register every transitive callee and ADT into
/// their local `Keys` table without scanning crate member indexes or failing with `NoAdt`.
#[derive(Debug, PartialEq, Eq)]
pub enum SharedKeyOrigin {
    /// A module-level library item (ADT, free fn, enum variant, etc.).
    Item(LibKey),
    /// A member of a non-local trait, impl, or struct container (keyed by container's [`LibKey`]).
    Member {
        container: LibKey,
        kind: MemberKind,
        name: OwnString<SharedAlloc<'static>>,
    },
}

impl SharedKeyOrigin {
    /// Constructs a [`SharedKeyOrigin::Member`] with `name` allocated in `alloc`.
    pub fn member_in(container: LibKey, kind: MemberKind, name: &str, alloc: SharedAlloc<'static>) -> Self {
        let mut owned = OwnString::with_capacity_in(name.len(), alloc);
        owned.push_str(name);
        Self::Member { container, kind, name: owned }
    }

    /// Returns `true` iff this origin's backing `LibKey` has the body-local `INNER` bit set.
    #[inline]
    pub fn is_body_local(&self) -> bool {
        let lib = match self {
            Self::Item(lib) => *lib,
            Self::Member { container, .. } => *container,
        };
        lib.0.0[8] & LibKey::INNER != 0
    }

    /// Verifies that `key` is the exact checker [`ItemKey`] derived from this origin.
    #[inline]
    pub fn matches_key(&self, key: ItemKey) -> bool {
        match self {
            Self::Item(lib) => crate::front2::keys::checker_of(*lib) == key,
            Self::Member { container, kind, name } => {
                let container_ck = crate::front2::keys::checker_of(*container);
                crate::front2::keys::member_key_of(container_ck, *kind, name.as_str()) == key
            }
        }
    }
}

/// One dependency (`dep` or `adt_dep`) in [`SharedPolyUsage`] paired with its verified non-local
/// [`SharedKeyOrigin`].
#[derive(Debug, PartialEq, Eq)]
pub struct SharedPolyItem {
    pub key: ItemKey,
    pub origin: SharedKeyOrigin,
}

/// Immutable converged polymorphization summary shared across parallel workers for one non-local
/// generic function `ItemKey`.
pub struct SharedPolyUsage {
    pub usage: OwnVec<crate::front2::poly_canon::ParamUse, SharedAlloc<'static>>,
    /// Function items (self + any analyzed transitive callees) whose `ReadKind::PolyBodyText`
    /// must be logged whenever a caller canonicalizes a call to this function, paired with their
    /// verified non-local [`SharedKeyOrigin`]s.
    pub deps: OwnVec<SharedPolyItem, SharedAlloc<'static>>,
    /// ADTs whose layout/drop summaries contributed to `usage` (so callers log `ReadKind::Adt`
    /// / `ReadKind::DropImpl` when canonicalizing), paired with their verified non-local
    /// [`SharedKeyOrigin::Item`]s.
    pub adt_deps: OwnVec<SharedPolyItem, SharedAlloc<'static>>,
    pub can_canon: bool,
}

/// Command-scoped shared immutable/sharded front-end cache shared across all parallel export
/// workers and across worker epoch resets (module docs).
pub struct SharedLazyFront {
    alloc: SharedAlloc<'static>,
    heads: ShardedMap<[u8; WANT_BYTES], SharedBytes>,
    heads_flight: ShardedSingleflight<[u8; WANT_BYTES]>,
    const_bits: ShardedMap<LibKey, (u128, Option<blaze_typeck::PNode>)>,
    pure_consts: ShardedMap<ItemKey, Arc<SharedDataRecord, SharedAlloc<'static>>>,
    pure_statics: ShardedMap<ItemKey, (Arc<SharedDataRecord, SharedAlloc<'static>>, StaticItem)>,
    typed: ShardedMap<ItemKey, SharedBytes>,
    typed_flight: ShardedSingleflight<ItemKey>,
    poly_usage: ShardedMap<ItemKey, Arc<SharedPolyUsage, SharedAlloc<'static>>>,
    crate_members: CachePadded<ReadLock<Map<CrateItemKey, Arc<SharedMemberIndex, SharedAlloc<'static>>, FixedState, SharedAlloc<'static>>>>,
    lang_members: CachePadded<ReadLock<Map<CrateItemKey, Arc<SharedMemberIndex, SharedAlloc<'static>>, FixedState, SharedAlloc<'static>>>>,
    counters: ShardCounters,
}

// Compile-time proof that `SharedLazyFront` is `Send + Sync` for multi-threaded worker sharing.
const _: fn() = || {
    fn assert_send_sync<T: Send + Sync>() {}
    assert_send_sync::<SharedLazyFront>();
};

impl SharedLazyFront {
    /// Creates an empty command-scoped [`SharedLazyFront`] backed by explicit `alloc` (Rule 11).
    pub fn new_in(alloc: SharedAlloc<'static>) -> Self {
        Self::with_caps_in(
            alloc,
            MAX_FROZEN_HEADS,
            MAX_CONST_BITS,
            MAX_PURE_CONSTS,
            MAX_PURE_STATICS,
            MAX_TYPED_BODIES,
        )
    }

    /// Creates a [`SharedLazyFront`] with explicit per-table entry caps (for boundedness tests).
    pub(crate) fn with_caps_in(
        alloc: SharedAlloc<'static>,
        max_heads: usize,
        max_const_bits: usize,
        max_pure_consts: usize,
        max_pure_statics: usize,
        max_typed: usize,
    ) -> Self {
        Self {
            alloc,
            heads: ShardedMap::new_in("lazy.shared.heads", max_heads, alloc),
            heads_flight: ShardedSingleflight::new_in("lazy.shared.heads.flight", "lazy.shared.heads.wait", alloc),
            const_bits: ShardedMap::new_in("lazy.shared.const_bits", max_const_bits, alloc),
            pure_consts: ShardedMap::new_in("lazy.shared.pure_consts", max_pure_consts, alloc),
            pure_statics: ShardedMap::new_in("lazy.shared.pure_statics", max_pure_statics, alloc),
            typed: ShardedMap::new_in("lazy.shared.typed", max_typed, alloc),
            typed_flight: ShardedSingleflight::new_in("lazy.shared.typed.flight", "lazy.shared.typed.wait", alloc),
            poly_usage: ShardedMap::new_in("lazy.shared.poly_usage", MAX_POLY_USAGE, alloc),
            crate_members: CachePadded::new(ReadLock::new(
                "lazy.shared.crate_members",
                Map::new(MapOpts { hasher: FixedState, alloc, capacity: None }),
            )),
            lang_members: CachePadded::new(ReadLock::new(
                "lazy.shared.lang_members",
                Map::new(MapOpts { hasher: FixedState, alloc, capacity: None }),
            )),
            counters: ShardCounters::new(),
        }
    }

    /// Shared allocator used by this front-end cache.
    #[inline]
    pub fn alloc(&self) -> SharedAlloc<'static> {
        self.alloc
    }

    /// Snapshot of hit/miss/put telemetry across all shared tables.
    pub fn stats(&self) -> SharedLazyFrontStats {
        self.counters.snapshot()
    }

    /// Number of distinct frozen head cells currently stored.
    pub fn heads_len(&self) -> usize {
        self.heads.len()
    }

    /// Number of distinct `const_bits` entries currently stored.
    pub fn const_bits_len(&self) -> usize {
        self.const_bits.len()
    }

    /// Number of distinct pure constant [`DataRecord`]s currently stored.
    pub fn pure_consts_len(&self) -> usize {
        self.pure_consts.len()
    }

    /// Number of distinct `Typed` records currently stored.
    pub fn typed_len(&self) -> usize {
        self.typed.len()
    }

    // ---- Frozen heads (`BZFZ`) ----

    /// Looks up a previously frozen `BZFZ` head cell by `want_bytes(cell)`, coalescing concurrent
    /// workers via key-sharded bounded singleflight (Rule 18) so identical heads are frozen once.
    pub fn get_head(&self, key: &[u8; WANT_BYTES]) -> Option<SharedBytes> {
        match self.claim_or_wait_head(key, HEAD_SINGLEFLIGHT_WAIT) {
            SingleflightClaim::Hit(bytes) | SingleflightClaim::WaitedHit(bytes) => Some(bytes),
            SingleflightClaim::Claimed | SingleflightClaim::TimedOut => None,
        }
    }

    /// Explicit key-sharded bounded singleflight probe for frozen head `key` (Rule 18).
    pub fn claim_or_wait_head(&self, key: &[u8; WANT_BYTES], max_wait: Duration) -> SingleflightClaim {
        let shard = shard_of_want(key);
        let row = self.counters.row(shard);
        let outcome = self.heads_flight.claim_or_wait(shard, *key, max_wait, || {
            self.heads.get_cloned(shard, key)
        });
        match &outcome {
            SingleflightClaim::Hit(_) => {
                row.head_hits.fetch_add(1, Ordering::Relaxed);
            }
            SingleflightClaim::WaitedHit(_) => {
                row.head_singleflight_waits.fetch_add(1, Ordering::Relaxed);
                row.head_singleflight_hits.fetch_add(1, Ordering::Relaxed);
                row.head_hits.fetch_add(1, Ordering::Relaxed);
            }
            SingleflightClaim::Claimed => {
                row.head_misses.fetch_add(1, Ordering::Relaxed);
            }
            SingleflightClaim::TimedOut => {
                row.head_singleflight_waits.fetch_add(1, Ordering::Relaxed);
                row.head_misses.fetch_add(1, Ordering::Relaxed);
            }
        }
        outcome
    }

    /// Releases an in-flight head singleflight claim without publishing (e.g. on error).
    pub fn abandon_head_claim(&self, key: &[u8; WANT_BYTES]) {
        self.heads_flight.finish(shard_of_want(key), key);
    }

    /// Fast read-only probe used before encoding a freshly lowered cell.
    pub fn contains_head(&self, key: &[u8; WANT_BYTES]) -> bool {
        self.heads.contains(shard_of_want(key), key)
    }

    /// Publishes canonical `BZFZ` frozen head bytes for `key`. Returns `true` if newly inserted.
    pub fn put_head(&self, key: [u8; WANT_BYTES], bytes: &[u8]) -> bool {
        let alloc = self.alloc;
        let shard = shard_of_want(&key);
        let inserted = self.heads.insert_if_absent(shard, key, || {
            let mut buf = OwnVec::with_capacity_in(bytes.len(), alloc);
            buf.extend_from_slice(bytes);
            Arc::new_in(buf, alloc)
        });
        self.heads_flight.finish(shard, &key);
        if inserted {
            self.counters.row(shard).head_puts.fetch_add(1, Ordering::Relaxed);
        }
        inserted
    }

    // ---- Evaluated const-generic / array-length bit patterns ----

    pub fn get_const_bit(&self, key: LibKey) -> Option<(u128, Option<blaze_typeck::PNode>)> {
        let shard = shard_of_lib_key(key);
        let found = self.const_bits.get_cloned(shard, &key);
        let row = self.counters.row(shard);
        if found.is_some() {
            row.const_bit_hits.fetch_add(1, Ordering::Relaxed);
        } else {
            row.const_bit_misses.fetch_add(1, Ordering::Relaxed);
        }
        found
    }

    pub fn put_const_bit(&self, key: LibKey, bits: u128, ty: Option<blaze_typeck::PNode>) -> bool {
        self.const_bits.insert_if_absent(shard_of_lib_key(key), key, || (bits, ty))
    }

    // ---- Pure evaluated constant `DataRecord`s ----

    pub fn get_pure_const(&self, key: ItemKey) -> Option<DataRecord<Global>> {
        if is_body_local(key) {
            return None;
        }
        let shard = shard_of_item_key(key);
        let found = self.pure_consts.get_cloned(shard, &key);
        let row = self.counters.row(shard);
        if let Some(rec) = found {
            row.pure_const_hits.fetch_add(1, Ordering::Relaxed);
            Some(rec.to_global_record())
        } else {
            row.pure_const_misses.fetch_add(1, Ordering::Relaxed);
            None
        }
    }

    pub fn put_pure_const(&self, key: ItemKey, record: &DataRecord<Global>) -> bool {
        if is_body_local(key) || !is_self_contained_data_record(record) {
            return false;
        }
        let alloc = self.alloc;
        self.pure_consts.insert_if_absent(shard_of_item_key(key), key, || {
            Arc::new_in(SharedDataRecord::from_record(record, alloc), alloc)
        })
    }

    // ---- Pure evaluated static `DataRecord`s ----

    pub fn get_pure_static(&self, key: ItemKey) -> Option<(DataRecord<Global>, StaticItem)> {
        if is_body_local(key) {
            return None;
        }
        let shard = shard_of_item_key(key);
        let found = self.pure_statics.get_cloned(shard, &key);
        let row = self.counters.row(shard);
        if let Some((rec, kind)) = found {
            row.pure_static_hits.fetch_add(1, Ordering::Relaxed);
            Some((rec.to_global_record(), kind))
        } else {
            row.pure_static_misses.fetch_add(1, Ordering::Relaxed);
            None
        }
    }

    pub fn put_pure_static(&self, key: ItemKey, record: &DataRecord<Global>, kind: StaticItem) -> bool {
        if is_body_local(key) || !is_self_contained_data_record(record) {
            return false;
        }
        let alloc = self.alloc;
        self.pure_statics.insert_if_absent(shard_of_item_key(key), key, || {
            (Arc::new_in(SharedDataRecord::from_record(record, alloc), alloc), kind)
        })
    }

    // ---- Shared per-crate member & lang-member indexes ----

    pub(super) fn get_crate_members(&self, krate: CrateItemKey) -> Option<Arc<SharedMemberIndex, SharedAlloc<'static>>> {
        let guard = self.crate_members.0.read();
        let found = guard.get(&krate).cloned();
        drop(guard);
        let row = self.counters.row(usize::from(krate.0.0[0]));
        if found.is_some() {
            row.member_index_hits.fetch_add(1, Ordering::Relaxed);
        } else {
            row.member_index_misses.fetch_add(1, Ordering::Relaxed);
        }
        found
    }

    pub(super) fn put_crate_members(
        &self,
        krate: CrateItemKey,
        ix: SharedMemberIndex,
    ) -> Arc<SharedMemberIndex, SharedAlloc<'static>> {
        let mut guard = self.crate_members.0.write();
        if let Some(existing) = guard.get(&krate) {
            return Arc::clone(existing);
        }
        let shared = Arc::new_in(ix, self.alloc);
        if guard.len() < MAX_CRATE_MEMBER_INDEXES {
            guard.insert(krate, Arc::clone(&shared));
        }
        shared
    }

    pub(super) fn get_lang_members(&self, krate: CrateItemKey) -> Option<Arc<SharedMemberIndex, SharedAlloc<'static>>> {
        let guard = self.lang_members.0.read();
        let found = guard.get(&krate).cloned();
        drop(guard);
        let row = self.counters.row(usize::from(krate.0.0[0]));
        if found.is_some() {
            row.member_index_hits.fetch_add(1, Ordering::Relaxed);
        } else {
            row.member_index_misses.fetch_add(1, Ordering::Relaxed);
        }
        found
    }

    pub(super) fn put_lang_members(
        &self,
        krate: CrateItemKey,
        ix: SharedMemberIndex,
    ) -> Arc<SharedMemberIndex, SharedAlloc<'static>> {
        let mut guard = self.lang_members.0.write();
        if let Some(existing) = guard.get(&krate) {
            return Arc::clone(existing);
        }
        let shared = Arc::new_in(ix, self.alloc);
        if guard.len() < MAX_CRATE_MEMBER_INDEXES {
            guard.insert(krate, Arc::clone(&shared));
        }
        shared
    }

    // ---- Shared on-the-fly checked dependency/toolchain `Typed` (`Checked`) records ----

    /// Looks up canonical `checked_record::encode` bytes for non-local body `key`, coalescing
    /// concurrent workers via key-sharded bounded singleflight (Rule 18) so identical dep/toolchain
    /// bodies are typechecked once instead of redundantly across workers.
    pub fn get_typed_bytes(&self, key: ItemKey) -> Option<SharedBytes> {
        match self.claim_or_wait_typed(key, TYPED_SINGLEFLIGHT_WAIT) {
            SingleflightClaim::Hit(bytes) | SingleflightClaim::WaitedHit(bytes) => Some(bytes),
            SingleflightClaim::Claimed | SingleflightClaim::TimedOut => None,
        }
    }

    /// Explicit key-sharded bounded singleflight probe for non-local `Typed` record `key` (Rule 18).
    pub fn claim_or_wait_typed(&self, key: ItemKey, max_wait: Duration) -> SingleflightClaim {
        if is_body_local(key) {
            return SingleflightClaim::Claimed;
        }
        let shard = shard_of_item_key(key);
        let row = self.counters.row(shard);
        let outcome = self.typed_flight.claim_or_wait(shard, key, max_wait, || {
            self.typed.get_cloned(shard, &key)
        });
        match &outcome {
            SingleflightClaim::Hit(_) => {
                row.typed_hits.fetch_add(1, Ordering::Relaxed);
            }
            SingleflightClaim::WaitedHit(_) => {
                row.typed_singleflight_waits.fetch_add(1, Ordering::Relaxed);
                row.typed_singleflight_hits.fetch_add(1, Ordering::Relaxed);
                row.typed_hits.fetch_add(1, Ordering::Relaxed);
            }
            SingleflightClaim::Claimed => {
                row.typed_misses.fetch_add(1, Ordering::Relaxed);
            }
            SingleflightClaim::TimedOut => {
                row.typed_singleflight_waits.fetch_add(1, Ordering::Relaxed);
                row.typed_misses.fetch_add(1, Ordering::Relaxed);
            }
        }
        outcome
    }

    /// Releases an in-flight `Typed` singleflight claim without publishing (e.g. on error).
    pub fn abandon_typed_claim(&self, key: ItemKey) {
        if !is_body_local(key) {
            self.typed_flight.finish(shard_of_item_key(key), &key);
        }
    }

    /// Publishes canonical `checked_record::encode` bytes for non-local body `key`.
    /// Returns `true` iff this caller was the first to insert `key`.
    pub fn put_typed_bytes(&self, key: ItemKey, bytes: &[u8]) -> bool {
        if is_body_local(key) {
            return false;
        }
        let alloc = self.alloc;
        let shard = shard_of_item_key(key);
        let inserted = self.typed.insert_if_absent(shard, key, || {
            let mut buf = OwnVec::with_capacity_in(bytes.len(), alloc);
            buf.extend_from_slice(bytes);
            Arc::new_in(buf, alloc)
        });
        self.typed_flight.finish(shard, &key);
        if inserted {
            self.counters.row(shard).typed_puts.fetch_add(1, Ordering::Relaxed);
        }
        inserted
    }

    // ---- Shared converged polymorphization parameter-usage summaries ----

    /// Looks up the converged polymorphization summary for non-local generic function `key`.
    ///
    /// Note: we intentionally do NOT filter `key` by `is_body_local(key)` here because non-local
    /// `Origin::Member` keys (trait/impl methods) have a BLAKE3 hash in byte 8 whose high bit is
    /// set ~50% of the time; body-local entries are strictly rejected on insert in
    /// [`Self::put_poly_usage`] via `root_origin.is_body_local()`.
    pub fn get_poly_usage(&self, key: ItemKey) -> Option<Arc<SharedPolyUsage, SharedAlloc<'static>>> {
        let shard = shard_of_item_key(key);
        let found = self.poly_usage.get_cloned(shard, &key);
        let row = self.counters.row(shard);
        if found.is_some() {
            row.poly_usage_hits.fetch_add(1, Ordering::Relaxed);
        } else {
            row.poly_usage_misses.fetch_add(1, Ordering::Relaxed);
        }
        found
    }

    /// Publishes the converged polymorphization summary for non-local generic function `key`.
    ///
    /// Rejects caching (returns `false`) if:
    /// - `root_origin` is body-local or does not derive `key`;
    /// - any `dep` has a body-local origin or mismatched key;
    /// - any `adt_dep` is body-local, is not a `SharedKeyOrigin::Item`, or has a mismatched key.
    pub fn put_poly_usage(
        &self,
        key: ItemKey,
        root_origin: &SharedKeyOrigin,
        usage: &[crate::front2::poly_canon::ParamUse],
        deps: OwnVec<SharedPolyItem, SharedAlloc<'static>>,
        adt_deps: OwnVec<SharedPolyItem, SharedAlloc<'static>>,
        can_canon: bool,
    ) -> bool {
        if root_origin.is_body_local() || !root_origin.matches_key(key) {
            return false;
        }
        for dep in deps.iter() {
            if dep.origin.is_body_local() || !dep.origin.matches_key(dep.key) {
                return false;
            }
        }
        for adt in adt_deps.iter() {
            if is_body_local(adt.key)
                || !matches!(adt.origin, SharedKeyOrigin::Item(_))
                || adt.origin.is_body_local()
                || !adt.origin.matches_key(adt.key)
            {
                return false;
            }
        }
        let alloc = self.alloc;
        let shard = shard_of_item_key(key);
        let inserted = self.poly_usage.insert_if_absent(shard, key, || {
            let mut u = OwnVec::with_capacity_in(usage.len(), alloc);
            u.extend_from_slice(usage);
            Arc::new_in(SharedPolyUsage { usage: u, deps, adt_deps, can_canon }, alloc)
        });
        if inserted {
            self.counters.row(shard).poly_usage_puts.fetch_add(1, Ordering::Relaxed);
        }
        inserted
    }

    /// Records one generic call-site canonicalization attempt across parallel workers.
    #[inline]
    pub fn record_poly_call(&self, canonicalized: bool) {
        let row = self.counters.row(0);
        row.poly_generic_calls.fetch_add(1, Ordering::Relaxed);
        if canonicalized {
            row.poly_canonicalized_calls.fetch_add(1, Ordering::Relaxed);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use blaze_build::InstanceKey;
    use blaze_ids::ContentId;

    fn make_pure_record(val: u8) -> DataRecord<Global> {
        let mut bytes = std::vec::Vec::new_in(Global);
        bytes.extend_from_slice(&[val; 16]);
        let mut relocs = std::vec::Vec::new_in(Global);
        relocs.push(DataReloc { offset: 0, target: DataTarget::Local(0) });
        relocs.push(DataReloc { offset: 8, target: DataTarget::Static(ItemKey(0x1111)) });
        let mut allocs = std::vec::Vec::new_in(Global);
        allocs.push(DataAlloc { bytes, align: 3, mutable: false, relocs });
        DataRecord { allocs }
    }

    fn make_fn_reloc_record() -> DataRecord<Global> {
        let mut bytes = std::vec::Vec::new_in(Global);
        bytes.extend_from_slice(&[0u8; 8]);
        let mut relocs = std::vec::Vec::new_in(Global);
        relocs.push(DataReloc { offset: 0, target: DataTarget::Fn(InstanceKey(ContentId([7; 32]))) });
        let mut allocs = std::vec::Vec::new_in(Global);
        allocs.push(DataAlloc { bytes, align: 3, mutable: false, relocs });
        DataRecord { allocs }
    }

    #[test]
    fn pure_const_filter_rejects_fn_relocs_and_body_locals() {
        let shared = SharedLazyFront::new_in(blaze_own::testing::heap().shared());
        let pure = make_pure_record(0xAB);
        let with_fn = make_fn_reloc_record();
        assert!(is_self_contained_data_record(&pure));
        assert!(!is_self_contained_data_record(&with_fn));

        let global_key = ItemKey(0x0000_0000_0000_0001_0000_0000_0000_0042);
        assert!(!is_body_local(global_key));
        assert!(shared.put_pure_const(global_key, &pure));
        assert!(!shared.put_pure_const(global_key, &pure), "duplicate insert returns false");
        let got = shared.get_pure_const(global_key).expect("pure const hit");
        assert_eq!(got.allocs.len(), 1);
        assert_eq!(got.allocs[0].bytes.as_slice(), &[0xAB; 16]);
        assert_eq!(got.allocs[0].relocs.len(), 2);

        let fn_key = ItemKey(0x0000_0000_0000_0001_0000_0000_0000_0043);
        assert!(!shared.put_pure_const(fn_key, &with_fn), "evaluator-local Fn reloc must not be cached");
        assert!(shared.get_pure_const(fn_key).is_none());

        // Set `LibKey::INNER` bit in byte 8.
        let mut local_bytes = global_key.0.to_be_bytes();
        local_bytes[8] |= LibKey::INNER;
        let local_key = ItemKey(u128::from_be_bytes(local_bytes));
        assert!(is_body_local(local_key));
        assert!(!shared.put_pure_const(local_key, &pure), "body-local const must never be shared");
        assert!(!shared.put_typed_bytes(local_key, b"typed"), "body-local typed record must never be shared");
    }

    #[test]
    fn shared_front_enforces_bounded_caps() {
        let shared = SharedLazyFront::with_caps_in(blaze_own::testing::heap().shared(), 4, 3, 2, 2, 2);
        for i in 0..10u8 {
            let mut key = [0u8; WANT_BYTES];
            key[0] = 1;
            key[9] = i;
            let _ = shared.put_head(key, &[i; 8]);
            let lib = LibKey(ContentId([i; 32]));
            let _ = shared.put_const_bit(lib, u128::from(i), None);
            let ik = ItemKey(u128::from(i) + 1);
            let _ = shared.put_pure_const(ik, &make_pure_record(i));
            let _ = shared.put_typed_bytes(ik, &[i; 4]);
        }
        assert_eq!(shared.heads_len(), 4, "heads table must respect cap");
        assert_eq!(shared.const_bits_len(), 3, "const_bits table must respect cap");
        assert_eq!(shared.pure_consts_len(), 2, "pure_consts table must respect cap");
        assert_eq!(shared.typed_len(), 2, "typed table must respect cap");
    }

    #[test]
    fn shared_member_index_handles_lookup_and_collision() {
        let alloc = blaze_own::testing::heap().shared();
        let mut ix = SharedMemberIndex::new_in(2, alloc);
        let c1 = LibKey(ContentId([1; 32]));
        let c2 = LibKey(ContentId([2; 32]));
        let k1 = ItemKey(101);
        let k2 = ItemKey(202);
        ix.put(k1, c1, MemberKind::Fn, "push");
        ix.put(k1, c1, MemberKind::Fn, "push"); // idempotent duplicate
        assert_eq!(ix.get(k1), Some(Some((c1, MemberKind::Fn, "push"))));

        // Conflicting second member under the same key marks collision (`Some(None)`).
        ix.put(k2, c1, MemberKind::Fn, "foo");
        ix.put(k2, c2, MemberKind::Fn, "bar");
        assert_eq!(ix.get(k2), Some(None));
        assert_eq!(ix.get(ItemKey(999)), None);
    }

    #[test]
    fn shared_front_multithreaded_concurrent_inserts_and_reads_are_deterministic() {
        let alloc = blaze_own::testing::heap().shared();
        let shared = Arc::new_in(SharedLazyFront::new_in(alloc), alloc);
        let threads = 8usize;
        let items = 128usize;

        std::thread::scope(|scope| {
            for t in 0..threads {
                let s = Arc::clone(&shared);
                scope.spawn(move || {
                    for i in 0..items {
                        let idx = (i + t * 17) % items;
                        let mut head_key = [0u8; WANT_BYTES];
                        head_key[0] = 2;
                        head_key[9..17].copy_from_slice(&(idx as u64).to_le_bytes());
                        let payload = (idx as u64).to_le_bytes();
                        let _ = s.put_head(head_key, &payload);
                        let got = s.get_head(&head_key).expect("head present after put");
                        assert_eq!(got.as_slice(), &payload);

                        let ik = ItemKey((idx as u128) + 1000);
                        let _ = s.put_typed_bytes(ik, &payload);
                        let got_t = s.get_typed_bytes(ik).expect("typed present after put");
                        assert_eq!(got_t.as_slice(), &payload);
                    }
                });
            }
        });

        let stats = shared.stats();
        assert_eq!(shared.heads_len(), items);
        assert_eq!(shared.typed_len(), items);
        assert_eq!(stats.head_puts, items as u64, "each head key inserted exactly once");
        assert_eq!(stats.typed_puts, items as u64, "each typed key inserted exactly once");
        assert_eq!(stats.head_hits, (threads * items) as u64);
        assert_eq!(stats.typed_hits, (threads * items) as u64);
    }

    #[test]
    fn poly_usage_round_trips_origins_and_rejects_body_locals() {
        use crate::front2::keys::{checker_of, member_key_of};
        use crate::front2::poly_canon::ParamUse;

        let alloc = blaze_own::testing::heap().shared();
        let shared = SharedLazyFront::new_in(alloc);

        // Non-local container and ADT LibKeys (byte 8 bit 7 = 0).
        let mut impl_bytes = [0u8; 32];
        impl_bytes[0] = 1;
        impl_bytes[15] = 0x10;
        let impl_lib = LibKey(ContentId(impl_bytes));
        let impl_ck = checker_of(impl_lib);

        let mut adt_bytes = [0u8; 32];
        adt_bytes[0] = 1;
        adt_bytes[15] = 0x20;
        let adt_lib = LibKey(ContentId(adt_bytes));
        let adt_ck = checker_of(adt_lib);

        let mut helper_bytes = [0u8; 32];
        helper_bytes[0] = 1;
        helper_bytes[15] = 0x30;
        let helper_lib = LibKey(ContentId(helper_bytes));
        let helper_ck = checker_of(helper_lib);

        // Method key derived from non-local impl container.
        let root_key = member_key_of(impl_ck, MemberKind::Fn, "take");
        let root_origin = SharedKeyOrigin::member_in(impl_lib, MemberKind::Fn, "take", alloc);

        let mut deps = OwnVec::new_in(alloc);
        deps.push(SharedPolyItem {
            key: root_key,
            origin: SharedKeyOrigin::member_in(impl_lib, MemberKind::Fn, "take", alloc),
        });
        deps.push(SharedPolyItem {
            key: helper_ck,
            origin: SharedKeyOrigin::Item(helper_lib),
        });
        let mut adt_deps = OwnVec::new_in(alloc);
        adt_deps.push(SharedPolyItem {
            key: adt_ck,
            origin: SharedKeyOrigin::Item(adt_lib),
        });

        let usage = [ParamUse::BY_VALUE];
        assert!(shared.put_poly_usage(root_key, &root_origin, &usage, deps, adt_deps, true));
        let got = shared.get_poly_usage(root_key).expect("poly_usage hit");
        assert!(got.can_canon);
        assert_eq!(got.usage.as_slice(), &usage);
        assert_eq!(got.deps.len(), 2);
        assert_eq!(got.deps[0].key, root_key);
        assert_eq!(got.deps[0].origin, root_origin);
        assert_eq!(got.deps[1].key, helper_ck);
        assert_eq!(got.deps[1].origin, SharedKeyOrigin::Item(helper_lib));
        assert_eq!(got.adt_deps.len(), 1);
        assert_eq!(got.adt_deps[0].key, adt_ck);
        assert_eq!(got.adt_deps[0].origin, SharedKeyOrigin::Item(adt_lib));

        // Body-local ADT dependency (`LibKey::INNER` set in byte 8) must be rejected.
        let mut local_adt_bytes = [0u8; 32];
        local_adt_bytes[0] = 1;
        local_adt_bytes[8] = LibKey::INNER;
        local_adt_bytes[15] = 0x44;
        let local_adt_lib = LibKey(ContentId(local_adt_bytes));
        let local_adt_ck = checker_of(local_adt_lib);
        assert!(is_body_local(local_adt_ck));

        let other_root = member_key_of(impl_ck, MemberKind::Fn, "with_local_adt");
        let other_origin = SharedKeyOrigin::member_in(impl_lib, MemberKind::Fn, "with_local_adt", alloc);
        let mut bad_adts = OwnVec::new_in(alloc);
        bad_adts.push(SharedPolyItem {
            key: local_adt_ck,
            origin: SharedKeyOrigin::Item(local_adt_lib),
        });
        assert!(
            !shared.put_poly_usage(other_root, &other_origin, &usage, OwnVec::new_in(alloc), bad_adts, true),
            "body-local adt_deps must never be published to SharedLazyFront"
        );
        assert!(shared.get_poly_usage(other_root).is_none());

        // Body-local root function must be rejected.
        let local_root_origin = SharedKeyOrigin::Item(local_adt_lib);
        assert!(
            !shared.put_poly_usage(
                local_adt_ck,
                &local_root_origin,
                &usage,
                OwnVec::new_in(alloc),
                OwnVec::new_in(alloc),
                false,
            ),
            "body-local root key must never be published to SharedLazyFront"
        );

        // Body-local DataTarget::Static relocation must be rejected by is_self_contained_data_record.
        let mut bytes = std::vec::Vec::new_in(alloc);
        bytes.extend_from_slice(&[0u8; 8]);
        let mut relocs = std::vec::Vec::new_in(alloc);
        relocs.push(DataReloc { offset: 0, target: DataTarget::Static(local_adt_ck) });
        let mut allocs = std::vec::Vec::new_in(alloc);
        allocs.push(DataAlloc { bytes, align: 3, mutable: false, relocs });
        let local_static_rec = DataRecord { allocs };
        assert!(
            !is_self_contained_data_record(&local_static_rec),
            "body-local static relocation must not be cached in SharedLazyFront"
        );
    }

    #[derive(Clone, Copy)]
    enum PlantedConstBitBug {
        None,
        DropPrimTy,
        SwapPrimTy,
    }

    fn xorshift64(state: &mut u64) -> u64 {
        let mut x = *state;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        *state = x;
        x
    }

    fn oracle_const_entry(idx: usize) -> (LibKey, u128, Option<blaze_typeck::PNode>) {
        use blaze_typeck::{IntTy, PNode, UintTy};
        let mut bytes = [0u8; 32];
        bytes[0..8].copy_from_slice(&(idx as u64).to_le_bytes());
        bytes[8] = (idx as u8).wrapping_mul(37).wrapping_add(11);
        let key = LibKey(ContentId(bytes));
        let ty = match idx % 7 {
            0 => Some(PNode::Bool),
            1 => Some(PNode::Char),
            2 => Some(PNode::Uint(UintTy::U8)),
            3 => Some(PNode::Uint(UintTy::Usize)),
            4 => Some(PNode::Int(IntTy::I32)),
            5 => Some(PNode::Int(IntTy::Isize)),
            _ => None,
        };
        let bits = match idx % 7 {
            0 => u128::from(((idx / 7) & 1) as u64),
            1 => u128::from(b'a' + (idx % 26) as u8),
            2 => u128::from(((idx * 13) & 0xff) as u64),
            _ => (u128::from(idx as u64) << 16) ^ 0xA55A_1234,
        };
        (key, bits, ty)
    }

    #[derive(Debug)]
    enum ConstBitDstErr {
        BeforeInsert { seed: u64, step: usize, idx: usize },
        StepMismatch {
            seed: u64,
            step: usize,
            idx: usize,
            got_bits: u128,
            got_ty: Option<blaze_typeck::PNode>,
            bits: u128,
            expected_ty: Option<blaze_typeck::PNode>,
        },
        CapExceeded { seed: u64, step: usize, len: usize, cap: usize },
        SweepMismatch {
            seed: u64,
            idx: usize,
            got_bits: u128,
            got_ty: Option<blaze_typeck::PNode>,
            bits: u128,
            expected_ty: Option<blaze_typeck::PNode>,
        },
    }

    impl core::fmt::Display for ConstBitDstErr {
        fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
            match self {
                Self::BeforeInsert { seed, step, idx } => write!(f, "seed {seed} step {step}: key {idx} returned before any insert"),
                Self::StepMismatch { seed, step, idx, got_bits, got_ty, bits, expected_ty } => write!(
                    f,
                    "seed {seed} step {step}: key {idx} mismatch: got ({got_bits:#x}, {got_ty:?}), expected ({bits:#x}, {expected_ty:?})"
                ),
                Self::CapExceeded { seed, step, len, cap } => write!(f, "seed {seed} step {step}: len {len} exceeded cap {cap}"),
                Self::SweepMismatch { seed, idx, got_bits, got_ty, bits, expected_ty } => write!(
                    f,
                    "seed {seed} sweep: key {idx} mismatch: got ({got_bits:#x}, {got_ty:?}), expected ({bits:#x}, {expected_ty:?})"
                ),
            }
        }
    }

    fn run_const_bit_dst_schedule(seed: u64, cap: usize, universe: usize, steps: usize, planted: PlantedConstBitBug) -> Result<(), ConstBitDstErr> {
        let alloc = blaze_own::testing::heap().shared();
        let shared = SharedLazyFront::with_caps_in(alloc, 16, cap, 16, 16, 16);
        let mut rng = seed ^ 0x9E37_79B9_7F4A_7C15;
        let mut inserted_any = OwnVec::with_capacity_in(universe, alloc);
        inserted_any.resize(universe, false);

        for step in 0..steps {
            let idx = (xorshift64(&mut rng) as usize) % universe;
            let op = xorshift64(&mut rng) % 3;
            let (key, bits, expected_ty) = oracle_const_entry(idx);
            if op == 0 {
                let stored_ty = match planted {
                    PlantedConstBitBug::None => expected_ty,
                    PlantedConstBitBug::DropPrimTy => None,
                    PlantedConstBitBug::SwapPrimTy => oracle_const_entry((idx + 1) % universe).2,
                };
                let _ = shared.put_const_bit(key, bits, stored_ty);
                inserted_any[idx] = true;
            } else if let Some((got_bits, got_ty)) = shared.get_const_bit(key) {
                if !inserted_any[idx] {
                    return Err(ConstBitDstErr::BeforeInsert { seed, step, idx });
                }
                if got_bits != bits || got_ty != expected_ty {
                    return Err(ConstBitDstErr::StepMismatch { seed, step, idx, got_bits, got_ty, bits, expected_ty });
                }
            }
            if shared.const_bits_len() > cap {
                return Err(ConstBitDstErr::CapExceeded { seed, step, len: shared.const_bits_len(), cap });
            }
        }
        // Final full-universe sweep verifying every cached entry matches the oracle exactly.
        for idx in 0..universe {
            let (key, bits, expected_ty) = oracle_const_entry(idx);
            if let Some((got_bits, got_ty)) = shared.get_const_bit(key)
                && (got_bits != bits || got_ty != expected_ty)
            {
                return Err(ConstBitDstErr::SweepMismatch { seed, idx, got_bits, got_ty, bits, expected_ty });
            }
        }
        Ok(())
    }

    #[test]
    fn shared_const_bits_dst_preserves_bits_and_prim_ty_with_planted_bug_controls() {
        let seeds = [1u64, 7, 42, 0xDEAD_BEEF, 0xCAFE_BABE, 2026_1128];
        for &seed in &seeds {
            run_const_bit_dst_schedule(seed, 24, 96, 2000, PlantedConstBitBug::None)
                .unwrap_or_else(|e| panic!("clean schedule failed: {e}"));
        }
        // Planted-bug controls: the oracle must catch dropped or swapped `prim_ty`.
        let dropped = run_const_bit_dst_schedule(42, 24, 96, 2000, PlantedConstBitBug::DropPrimTy);
        assert!(dropped.is_err(), "planted DropPrimTy bug must be caught by the DST oracle");
        let swapped = run_const_bit_dst_schedule(42, 24, 96, 2000, PlantedConstBitBug::SwapPrimTy);
        assert!(swapped.is_err(), "planted SwapPrimTy bug must be caught by the DST oracle");

        // Concurrent multi-worker storm across shards under bounded capacity.
        let alloc = blaze_own::testing::heap().shared();
        let cap = 32usize;
        let universe = 96usize;
        let shared = Arc::new_in(SharedLazyFront::with_caps_in(alloc, 16, cap, 16, 16, 16), alloc);
        std::thread::scope(|scope| {
            for t in 0..4u64 {
                let s = Arc::clone(&shared);
                scope.spawn(move || {
                    let mut rng = (t + 1).wrapping_mul(0x517C_C1B7_2722_0A95);
                    for _ in 0..1500 {
                        let idx = (xorshift64(&mut rng) as usize) % universe;
                        let (key, bits, expected_ty) = oracle_const_entry(idx);
                        if xorshift64(&mut rng) & 1 == 0 {
                            let _ = s.put_const_bit(key, bits, expected_ty);
                        }
                        if let Some((got_bits, got_ty)) = s.get_const_bit(key) {
                            assert_eq!(
                                (got_bits, got_ty),
                                (bits, expected_ty),
                                "concurrent worker observed torn or mismatched (bits, prim_ty) for key {idx}"
                            );
                        }
                    }
                });
            }
        });
        assert!(shared.const_bits_len() <= cap, "concurrent const_bits table must respect cap");
    }

    #[test]
    fn singleflight_coalesces_concurrent_typed_and_head_misses_and_bounds_waits() {
        use std::sync::Barrier;

        let alloc = blaze_own::testing::heap().shared();
        let shared = Arc::new_in(SharedLazyFront::new_in(alloc), alloc);

        // 1. Concurrent typed-body storm on one key: exactly 1 worker runs the producer while
        //    siblings wait via bounded singleflight and receive the published bytes.
        let key = ItemKey(0x0000_0000_0000_0002_0000_0000_0000_0777);
        let threads = 6usize;
        let barrier = Barrier::new(threads);
        let producers = AtomicUsize::new(0);
        std::thread::scope(|scope| {
            for _ in 0..threads {
                let s = Arc::clone(&shared);
                let b = &barrier;
                let p = &producers;
                scope.spawn(move || {
                    b.wait();
                    match s.claim_or_wait_typed(key, Duration::from_millis(200)) {
                        SingleflightClaim::Hit(bytes) | SingleflightClaim::WaitedHit(bytes) => {
                            assert_eq!(bytes.as_slice(), b"typed-payload");
                        }
                        SingleflightClaim::Claimed => {
                            p.fetch_add(1, Ordering::SeqCst);
                            std::thread::sleep(Duration::from_millis(10));
                            let _ = s.put_typed_bytes(key, b"typed-payload");
                        }
                        SingleflightClaim::TimedOut => panic!("bounded wait should not time out when owner publishes"),
                    }
                });
            }
        });
        assert_eq!(producers.load(Ordering::SeqCst), 1, "singleflight must run producer exactly once");
        let stats = shared.stats();
        assert_eq!(stats.typed_singleflight_hits, (threads - 1) as u64);

        // 2. Concurrent head freeze storm on one key: exactly 1 worker freezes the head.
        let mut head_key = [0u8; WANT_BYTES];
        head_key[0] = 3;
        head_key[9] = 0x55;
        let barrier2 = Barrier::new(threads);
        let head_producers = AtomicUsize::new(0);
        std::thread::scope(|scope| {
            for _ in 0..threads {
                let s = Arc::clone(&shared);
                let b = &barrier2;
                let p = &head_producers;
                scope.spawn(move || {
                    b.wait();
                    match s.claim_or_wait_head(&head_key, Duration::from_millis(200)) {
                        SingleflightClaim::Hit(bytes) | SingleflightClaim::WaitedHit(bytes) => {
                            assert_eq!(bytes.as_slice(), b"head-payload");
                        }
                        SingleflightClaim::Claimed => {
                            p.fetch_add(1, Ordering::SeqCst);
                            std::thread::sleep(Duration::from_millis(10));
                            let _ = s.put_head(head_key, b"head-payload");
                        }
                        SingleflightClaim::TimedOut => panic!("head singleflight should not time out"),
                    }
                });
            }
        });
        assert_eq!(head_producers.load(Ordering::SeqCst), 1, "head singleflight must freeze once");
        let stats2 = shared.stats();
        assert_eq!(stats2.head_singleflight_hits, (threads - 1) as u64);

        // 3. Same-thread re-entry and bounded wait timeout when owner abandons or stalls never deadlock.
        let stalled_key = ItemKey(0x0000_0000_0000_0002_0000_0000_0000_0888);
        assert!(matches!(
            shared.claim_or_wait_typed(stalled_key, Duration::from_millis(50)),
            SingleflightClaim::Claimed
        ));
        assert!(
            matches!(
                shared.claim_or_wait_typed(stalled_key, Duration::from_millis(50)),
                SingleflightClaim::Claimed
            ),
            "same-thread re-entry must never block"
        );
        let s2 = Arc::clone(&shared);
        let timed_out = std::thread::spawn(move || {
            matches!(
                s2.claim_or_wait_typed(stalled_key, Duration::from_millis(5)),
                SingleflightClaim::TimedOut
            )
        })
        .join()
        .expect("waiter thread");
        assert!(timed_out, "sibling must exit cleanly after bounded wait (Rule 18)");
        shared.abandon_typed_claim(stalled_key);
    }
}
