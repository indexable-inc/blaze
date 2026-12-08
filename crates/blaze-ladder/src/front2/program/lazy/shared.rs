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
use blaze_ids::ContentId;
use blaze_own::{SharedAlloc, String as OwnString, Vec as OwnVec};
use blaze_typeck::ItemKey;

use crate::front2::keys::MemberKind;
use crate::front2::poly_canon::{OptTier, PolyShapeKey};
use crate::front2::tables::head::{WANT_BYTES, VerifiedTextCache, VerifiedTextKey};
use crate::front_words::{At, FnKind};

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
/// Maximum canonical poly code entries retained across workers in one command.
pub const MAX_POLY_CODE_ENTRIES: usize = 8192;
/// Maximum per-crate member indexes retained (Rule 18).
pub const MAX_CRATE_MEMBER_INDEXES: usize = 4_096;
/// Maximum verified read-list answers shared across parallel workers and epochs (Rule 18).
pub const MAX_VERIFY_ANSWERS: usize = 1_048_576;
/// Maximum verified fn-text proofs shared across `FrozenImportCache` instances (Rules 18, 74).
pub const MAX_VERIFIED_TEXTS: usize = 524_288;
/// Maximum immutable `FnRow` head-fact entries shared across parallel workers (Rule 18).
pub const MAX_FN_ROW_FACTS: usize = 262_144;
/// Maximum canonical `resolve` query entries shared across parallel workers (Rule 18).
pub const MAX_RESOLVE_CACHE: usize = 262_144;
/// Maximum `adt_drop_impl` query entries shared across parallel workers (Rule 18).
pub const MAX_DROP_IMPL_CACHE: usize = 262_144;
/// Maximum `track_caller` query entries shared across parallel workers (Rule 18).
pub const MAX_TRACK_CALLER_CACHE: usize = 262_144;
/// Maximum concurrent in-flight singleflight claims tracked per shard (Rule 18).
pub const MAX_SINGLEFLIGHT_PER_SHARD: usize = 256;
/// Bounded wait for a sibling worker finishing an in-flight `typed` body check (Rule 18).
pub const TYPED_SINGLEFLIGHT_WAIT: Duration = Duration::from_millis(40);
/// Bounded wait for a sibling worker finishing an in-flight `heads` freeze (Rule 18).
pub const HEAD_SINGLEFLIGHT_WAIT: Duration = Duration::from_millis(15);
/// Bounded wait for a sibling worker building a per-crate member index (Rule 18).
pub const CRATE_MEMBERS_SINGLEFLIGHT_WAIT: Duration = Duration::from_millis(250);
/// Lease expiry for an in-flight singleflight claim whose owner errored, hit CAS, or panicked
/// without publishing (Rule 18: guarantees zero permanent stalls).
pub const SINGLEFLIGHT_LEASE: Duration = Duration::from_millis(250);

/// Immutable shared byte buffer allocated in [`SharedAlloc`], returned from shard lookups with an
/// O(1) atomic refcount increment so shard locks are dropped immediately.
pub type SharedBytes = Arc<OwnVec<u8, SharedAlloc<'static>>, SharedAlloc<'static>>;

/// Command-scoped read-only backing store of pre-frozen `BZFZ` dependency heads produced during
/// `blaze check` (e.g. `StandingFrozenHeads` over the committed CAS snapshot).
///
/// Implementations verify every record once (Rules 21, 74) and return canonical `BZFZ` bytes in
/// `alloc` (decompressed if stored in a `BZR1` envelope), or `None` on miss. [`SharedLazyFront`]
/// caches every returned head in its sharded in-memory map so subsequent workers and epochs hit
/// memory directly without re-probing CAS.
pub trait FrozenHeadSource: Send + Sync {
    fn load_head(&self, cell: crate::front2::heads::Want, alloc: SharedAlloc<'static>) -> Option<SharedBytes>;
}

/// Shared handle to a command-scoped [`FrozenHeadSource`].
pub type BackingHeadsHandle = Arc<dyn FrozenHeadSource, SharedAlloc<'static>>;

/// Verified canonical bytes together with their content key for retention.
pub struct LoadedPolyCode {
    pub target: crate::code_records::CodeKey,
    pub bytes: SharedBytes,
}

/// Command-scoped source of canonical poly entries from a verified store snapshot.
pub trait PolyCodeBacking: Send + Sync {
    fn load_poly_code(&self, key: crate::code_records::CodeKey, alloc: SharedAlloc<'static>) -> Option<LoadedPolyCode>;
    fn fault(&self) -> Option<crate::code_records::StoreError> {
        None
    }
}

/// Shared handle to a command-scoped canonical poly code source.
pub type BackingPolyCodeHandle = Arc<dyn PolyCodeBacking, SharedAlloc<'static>>;

/// Every input needed to share canonical code between workers before binding its symbol.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct SharedPolyCodeKey {
    pub sink_variant: u8,
    pub item: ItemKey,
    pub shape_key: PolyShapeKey,
    pub opt_tier: OptTier,
    pub body_digest: ContentId,
    pub config_digest: ContentId,
}

/// Immutable canonical code and its verification inputs, with optional captured LIR.
pub struct SharedPolyCodeEntry {
    pub prefix: SharedBytes,
    pub reads: OwnVec<(SharedBytes, ContentId), SharedAlloc<'static>>,
    pub lir: Option<SharedBytes>,
    /// The canonical entry to publish or retain when an instance using this code finishes.
    pub artifact: Option<crate::code_records::PolyCanonicalArtifact>,
}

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
    pub head_backing_hits: u64,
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
    pub poly_witness_hits: u64,
    pub poly_witness_misses: u64,
    pub poly_witness_puts: u64,
    pub adt_param_use_hits: u64,
    pub adt_param_use_misses: u64,
    pub adt_param_use_puts: u64,
    pub poly_generic_calls: u64,
    pub poly_canonicalized_calls: u64,
    pub poly_dedup_hits: u64,
    pub poly_dedup_saved_items: u64,
    pub verified_text_hits: u64,
    pub verified_text_misses: u64,
    pub verified_text_puts: u64,
    pub fn_row_facts_hits: u64,
    pub fn_row_facts_misses: u64,
    pub fn_row_facts_puts: u64,
    pub resolve_hits: u64,
    pub resolve_misses: u64,
    pub resolve_puts: u64,
    pub drop_impl_hits: u64,
    pub drop_impl_misses: u64,
    pub drop_impl_puts: u64,
    pub track_caller_hits: u64,
    pub track_caller_misses: u64,
    pub track_caller_puts: u64,
}

struct ShardCounterRow {
    head_hits: AtomicU64,
    head_backing_hits: AtomicU64,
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
    poly_witness_hits: AtomicU64,
    poly_witness_misses: AtomicU64,
    poly_witness_puts: AtomicU64,
    adt_param_use_hits: AtomicU64,
    adt_param_use_misses: AtomicU64,
    adt_param_use_puts: AtomicU64,
    poly_generic_calls: AtomicU64,
    poly_canonicalized_calls: AtomicU64,
    poly_dedup_hits: AtomicU64,
    poly_dedup_saved_items: AtomicU64,
    verified_text_hits: AtomicU64,
    verified_text_misses: AtomicU64,
    verified_text_puts: AtomicU64,
    fn_row_facts_hits: AtomicU64,
    fn_row_facts_misses: AtomicU64,
    fn_row_facts_puts: AtomicU64,
    resolve_hits: AtomicU64,
    resolve_misses: AtomicU64,
    resolve_puts: AtomicU64,
    drop_impl_hits: AtomicU64,
    drop_impl_misses: AtomicU64,
    drop_impl_puts: AtomicU64,
    track_caller_hits: AtomicU64,
    track_caller_misses: AtomicU64,
    track_caller_puts: AtomicU64,
}

impl ShardCounterRow {
    const fn new() -> Self {
        Self {
            head_hits: AtomicU64::new(0),
            head_backing_hits: AtomicU64::new(0),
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
            poly_witness_hits: AtomicU64::new(0),
            poly_witness_misses: AtomicU64::new(0),
            poly_witness_puts: AtomicU64::new(0),
            adt_param_use_hits: AtomicU64::new(0),
            adt_param_use_misses: AtomicU64::new(0),
            adt_param_use_puts: AtomicU64::new(0),
            poly_generic_calls: AtomicU64::new(0),
            poly_canonicalized_calls: AtomicU64::new(0),
            poly_dedup_hits: AtomicU64::new(0),
            poly_dedup_saved_items: AtomicU64::new(0),
            verified_text_hits: AtomicU64::new(0),
            verified_text_misses: AtomicU64::new(0),
            verified_text_puts: AtomicU64::new(0),
            fn_row_facts_hits: AtomicU64::new(0),
            fn_row_facts_misses: AtomicU64::new(0),
            fn_row_facts_puts: AtomicU64::new(0),
            resolve_hits: AtomicU64::new(0),
            resolve_misses: AtomicU64::new(0),
            resolve_puts: AtomicU64::new(0),
            drop_impl_hits: AtomicU64::new(0),
            drop_impl_misses: AtomicU64::new(0),
            drop_impl_puts: AtomicU64::new(0),
            track_caller_hits: AtomicU64::new(0),
            track_caller_misses: AtomicU64::new(0),
            track_caller_puts: AtomicU64::new(0),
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
            out.head_backing_hits += r.head_backing_hits.load(Ordering::Relaxed);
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
            out.poly_witness_hits += r.poly_witness_hits.load(Ordering::Relaxed);
            out.poly_witness_misses += r.poly_witness_misses.load(Ordering::Relaxed);
            out.poly_witness_puts += r.poly_witness_puts.load(Ordering::Relaxed);
            out.adt_param_use_hits += r.adt_param_use_hits.load(Ordering::Relaxed);
            out.adt_param_use_misses += r.adt_param_use_misses.load(Ordering::Relaxed);
            out.adt_param_use_puts += r.adt_param_use_puts.load(Ordering::Relaxed);
            out.poly_generic_calls += r.poly_generic_calls.load(Ordering::Relaxed);
            out.poly_canonicalized_calls += r.poly_canonicalized_calls.load(Ordering::Relaxed);
            out.poly_dedup_hits += r.poly_dedup_hits.load(Ordering::Relaxed);
            out.poly_dedup_saved_items += r.poly_dedup_saved_items.load(Ordering::Relaxed);
            out.verified_text_hits += r.verified_text_hits.load(Ordering::Relaxed);
            out.verified_text_misses += r.verified_text_misses.load(Ordering::Relaxed);
            out.verified_text_puts += r.verified_text_puts.load(Ordering::Relaxed);
            out.fn_row_facts_hits += r.fn_row_facts_hits.load(Ordering::Relaxed);
            out.fn_row_facts_misses += r.fn_row_facts_misses.load(Ordering::Relaxed);
            out.fn_row_facts_puts += r.fn_row_facts_puts.load(Ordering::Relaxed);
            out.resolve_hits += r.resolve_hits.load(Ordering::Relaxed);
            out.resolve_misses += r.resolve_misses.load(Ordering::Relaxed);
            out.resolve_puts += r.resolve_puts.load(Ordering::Relaxed);
            out.drop_impl_hits += r.drop_impl_hits.load(Ordering::Relaxed);
            out.drop_impl_misses += r.drop_impl_misses.load(Ordering::Relaxed);
            out.drop_impl_puts += r.drop_impl_puts.load(Ordering::Relaxed);
            out.track_caller_hits += r.track_caller_hits.load(Ordering::Relaxed);
            out.track_caller_misses += r.track_caller_misses.load(Ordering::Relaxed);
            out.track_caller_puts += r.track_caller_puts.load(Ordering::Relaxed);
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
    fn get_cloned_ref<Q: ?Sized + Eq + core::hash::Hash>(&self, shard: usize, key: &Q) -> Option<V>
    where
        K: core::borrow::Borrow<Q>,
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
    fn contains_ref<Q: ?Sized + Eq + core::hash::Hash>(&self, shard: usize, key: &Q) -> bool
    where
        K: core::borrow::Borrow<Q>,
    {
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

    /// Returns a shared handle to the existing value for `key`, or constructs `make_val()` outside
    /// the shard write lock, caches it if under [`Self::cap`], and returns the canonical value.
    fn get_or_insert(&self, shard: usize, key: K, make_val: impl FnOnce() -> V, share: impl Fn(&V) -> V) -> V {
        let Some(bucket) = self.shards.get(shard & (SHARDS - 1)) else {
            return make_val();
        };
        let entry = &bucket.0;
        {
            let guard = entry.map.read();
            if let Some(existing) = guard.get(&key) {
                return share(existing);
            }
        }
        let val = make_val();
        let mut guard = entry.map.write();
        if let Some(existing) = guard.get(&key) {
            return share(existing);
        }
        if !self.at_cap(entry) {
            guard.insert(key, share(&val));
            entry.count.fetch_add(1, Ordering::Relaxed);
        }
        val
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

enum FlightResult<V> {
    Hit(V),
    WaitedHit(V),
    Claimed,
    TimedOut,
}

enum ProbeResult<V> {
    Hit(V),
    WaitedHit(V),
    Miss,
    TimedOut,
}

#[inline]
fn current_thread_id() -> u64 {
    blaze_sys::host::current_thread_id()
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
        match self.claim_or_wait_val(shard, key, max_wait, probe_ready) {
            FlightResult::Hit(bytes) => SingleflightClaim::Hit(bytes),
            FlightResult::WaitedHit(bytes) => SingleflightClaim::WaitedHit(bytes),
            FlightResult::Claimed => SingleflightClaim::Claimed,
            FlightResult::TimedOut => SingleflightClaim::TimedOut,
        }
    }

    fn claim_or_wait_val<V>(
        &self,
        shard: usize,
        key: K,
        max_wait: Duration,
        probe_ready: impl Fn() -> Option<V>,
    ) -> FlightResult<V> {
        if let Some(hit) = probe_ready() {
            return FlightResult::Hit(hit);
        }
        let Some(bucket) = self.shards.get(shard & (SHARDS - 1)) else {
            return FlightResult::Claimed;
        };
        let sf = &bucket.0;
        let tid = current_thread_id();
        let now = self.clock.now();

        let mut guard = sf.state.lock();
        if let Some(&entry) = guard.get(&key) {
            if entry.owner == tid {
                return FlightResult::Claimed;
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
                    Some(hit) => FlightResult::WaitedHit(hit),
                    None => FlightResult::TimedOut,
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
            return FlightResult::Hit(hit);
        }
        FlightResult::Claimed
    }

    /// Non-claiming probe that waits only if a sibling worker currently holds an active claim for
    /// `key`. Never inserts an in-flight claim on miss, so callers that return `Option<V>` can
    /// never leak a stuck singleflight lease on error or miss paths.
    fn probe_or_wait<V>(
        &self,
        shard: usize,
        key: &K,
        max_wait: Duration,
        probe_ready: impl Fn() -> Option<V>,
    ) -> ProbeResult<V> {
        if let Some(hit) = probe_ready() {
            return ProbeResult::Hit(hit);
        }
        let Some(bucket) = self.shards.get(shard & (SHARDS - 1)) else {
            return ProbeResult::Miss;
        };
        let sf = &bucket.0;
        if sf.active.load(Ordering::Acquire) == 0 {
            return ProbeResult::Miss;
        }
        let tid = current_thread_id();
        let now = self.clock.now();
        let mut guard = sf.state.lock();
        if let Some(&entry) = guard.get(key)
            && entry.owner != tid
        {
            let elapsed = now.saturating_sub(entry.since);
            if elapsed < SINGLEFLIGHT_LEASE {
                let wait = max_wait.min(SINGLEFLIGHT_LEASE.saturating_sub(elapsed));
                sf.waiters.fetch_add(1, Ordering::SeqCst);
                let _ = sf.sig.wait_while_for(
                    &mut guard,
                    |m| m.get(key).is_some_and(|e| e.owner != tid),
                    wait,
                );
                sf.waiters.fetch_sub(1, Ordering::Release);
                drop(guard);
                return match probe_ready() {
                    Some(hit) => ProbeResult::WaitedHit(hit),
                    None => ProbeResult::TimedOut,
                };
            }
        }
        ProbeResult::Miss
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

    fn abandon_owned(&self, shard: usize, key: &K) {
        let Some(bucket) = self.shards.get(shard & (SHARDS - 1)) else {
            return;
        };
        let sf = &bucket.0;
        if sf.active.load(Ordering::Acquire) == 0 {
            return;
        }
        let tid = current_thread_id();
        let mut guard = sf.state.lock();
        if guard.get(key).is_some_and(|e| e.owner == tid) {
            guard.remove(key);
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

#[inline]
fn shard_of_poly_code(key: &SharedPolyCodeKey) -> usize {
    (shard_of_item_key(key.item)
        ^ shard_of_bytes(&key.shape_key.0.0)
        ^ shard_of_bytes(&key.body_digest.0)
        ^ shard_of_bytes(&key.config_digest.0)
        ^ usize::from(key.sink_variant)
        ^ key.opt_tier as usize)
        & (SHARDS - 1)
}

#[inline]
fn shard_of_crate_key(key: CrateItemKey) -> usize {
    (usize::from(key.0.0[0]) ^ (usize::from(key.0.0[1]) << 1) ^ (usize::from(key.0.0[2]) << 2)) & (SHARDS - 1)
}

#[inline]
fn shard_of_bytes(bytes: &[u8]) -> usize {
    let n = bytes.len();
    let a = bytes.first().copied().unwrap_or(0);
    let b = bytes.get(n / 2).copied().unwrap_or(0);
    let c = bytes.last().copied().unwrap_or(0);
    let d = bytes.get(n.saturating_sub(2)).copied().unwrap_or(0);
    (usize::from(a) ^ (usize::from(b) << 1) ^ (usize::from(c) << 2) ^ (usize::from(d) << 3) ^ n) & (SHARDS - 1)
}

#[inline]
fn shard_of_verified_text(key: &VerifiedTextKey) -> usize {
    (shard_of_item_key(key.0) ^ usize::from(key.2[0]) ^ (usize::from(key.2[1]) << 1)) & (SHARDS - 1)
}

#[inline]
fn shard_of_resolve_key(bytes: &[u8]) -> usize {
    // Bytes 0..16 hold `ItemKey` in little-endian (low 64 bits are item hash); bytes 16.. hold
    // canonical ground argument forest bytes. Mix both so different monomorphizations of the same
    // trait method spread uniformly across all 64 shards.
    let n = bytes.len();
    let k0 = bytes.first().copied().unwrap_or(0);
    let k1 = bytes.get(1).copied().unwrap_or(0);
    let k8 = bytes.get(8).copied().unwrap_or(0);
    let mid = bytes.get(n / 2).copied().unwrap_or(0);
    let tail0 = bytes.last().copied().unwrap_or(0);
    let tail1 = bytes.get(n.saturating_sub(2)).copied().unwrap_or(0);
    (usize::from(k0)
        ^ (usize::from(k1) << 1)
        ^ (usize::from(k8) << 2)
        ^ (usize::from(mid) << 3)
        ^ (usize::from(tail0) << 1)
        ^ usize::from(tail1)
        ^ n)
        & (SHARDS - 1)
}

/// 64-shard bounded cache of verified fn-text proofs shared across all parallel workers and
/// worker epochs (`FrozenImportCache::with_shared_verified`, Rules 18, 74).
pub struct SharedVerifiedTexts {
    entries: ShardedMap<VerifiedTextKey, ()>,
}

impl SharedVerifiedTexts {
    pub fn new_in(cap: usize, alloc: SharedAlloc<'static>) -> Self {
        Self { entries: ShardedMap::new_in("lazy.shared.verified_texts", cap, alloc) }
    }

    pub fn len(&self) -> usize {
        self.entries.len()
    }

    pub fn is_empty(&self) -> bool {
        self.entries.len() == 0
    }

    #[inline]
    pub fn insert_checked(&self, entry: VerifiedTextKey) -> bool {
        self.entries.insert_if_absent(shard_of_verified_text(&entry), entry, || ())
    }
}

impl VerifiedTextCache for SharedVerifiedTexts {
    #[inline]
    fn contains(&self, entry: VerifiedTextKey) -> bool {
        self.entries.contains(shard_of_verified_text(&entry), &entry)
    }

    #[inline]
    fn insert(&self, entry: VerifiedTextKey) {
        let _ = self.insert_checked(entry);
    }
}

/// Immutable head and attribute facts for one non-local function row shared across all parallel
/// workers and worker epochs, avoiding repeated `RowPath::of`, `symbols_of`, `placed_of`,
/// `head_abi`, and intrinsic classification in `LazyProgram::row`.
pub struct SharedFnRowFacts {
    pub kind: FnKind,
    pub abi: blaze_build::Abi,
    pub nounwind: bool,
    pub track_caller: bool,
    pub fn_attrs: blaze_lir::func::FnAttrs,
    pub at: At,
    pub path: OwnString<SharedAlloc<'static>>,
    pub symbol: OwnString<SharedAlloc<'static>>,
    pub export: Option<OwnString<SharedAlloc<'static>>>,
    pub intrinsic: Option<blaze_build::Intrinsic>,
}

/// RAII singleflight guard for freezing one frozen head cell into [`SharedLazyFront::heads`]:
/// guarantees [`SharedLazyFront::abandon_head_claim`] runs on any error, miss, early return, or
/// unwind path unless the caller published via [`SharedLazyFront::put_head`].
pub(super) struct HeadClaimGuard<'a> {
    shared: &'a SharedLazyFront,
    key: [u8; WANT_BYTES],
}

impl Drop for HeadClaimGuard<'_> {
    fn drop(&mut self) {
        self.shared.abandon_head_claim(&self.key);
    }
}

/// Outcome of [`SharedLazyFront::claim_head_guard`].
pub(super) enum HeadGuardOutcome<'a> {
    Hit(SharedBytes),
    Claimed(HeadClaimGuard<'a>),
    TimedOut,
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

/// Immutable witness-free (`Unused`, `OpaquePtr`, `LayoutOnly`, `Concrete`) polymorphization
/// summary derived purely from immutable head/signature/item-text/impl-header/ADT-fields and
/// shared across parallel workers (zero `check_one`, zero `try_ensure`, 100% worker-order
/// independent; Rule 25).
pub struct SharedWitnessFreeUsage {
    pub usage: OwnVec<crate::front2::poly_canon::ParamUse, SharedAlloc<'static>>,
    /// Transitive generic ADT `ItemKey`s (in BFS order from signature roots) whose `AdtParamUse`
    /// informed `usage`, so callers record `ReadKind::Adt` on canonical rewrite (Rule 21).
    pub adt_deps: OwnVec<ItemKey, SharedAlloc<'static>>,
    pub can_canon: bool,
}

/// Immutable per-ADT generic parameter layout usage (`analyze_adt_graph`) shared across parallel
/// workers so `impl<T>` witness-free analysis reads `AdtParamUse` lock-free/once (zero `check_one`,
/// 100% worker-order independent; Rule 25).
pub struct SharedAdtParamUse {
    pub uses: OwnVec<crate::front2::poly_canon::AdtParamUse, SharedAlloc<'static>>,
    pub has_drop_impl: bool,
    /// Transitive ADT `ItemKey`s in BFS order from this ADT (including `self`) whose field
    /// definitions contributed to `uses`, so callers record `ReadKind::Adt` for each (Rule 21).
    pub adt_deps: OwnVec<ItemKey, SharedAlloc<'static>>,
}

/// Command-scoped shared immutable/sharded front-end cache shared across all parallel export
/// workers and across worker epoch resets (module docs).
pub struct SharedLazyFront {
    alloc: SharedAlloc<'static>,
    profile_witness_calls: bool,
    witness_specializations: OwnVec<crate::run::make_one::CallContextKey, SharedAlloc<'static>>,
    witness_specializations_digest: ContentId,
    backing_heads: Option<BackingHeadsHandle>,
    backing_poly_code: Option<BackingPolyCodeHandle>,
    heads: ShardedMap<[u8; WANT_BYTES], SharedBytes>,
    heads_flight: ShardedSingleflight<[u8; WANT_BYTES]>,
    const_bits: ShardedMap<LibKey, (u128, Option<blaze_typeck::PNode>)>,
    pure_consts: ShardedMap<ItemKey, Arc<SharedDataRecord, SharedAlloc<'static>>>,
    pure_statics: ShardedMap<ItemKey, (Arc<SharedDataRecord, SharedAlloc<'static>>, StaticItem)>,
    typed: ShardedMap<ItemKey, SharedBytes>,
    typed_flight: ShardedSingleflight<ItemKey>,
    poly_usage: ShardedMap<ItemKey, Arc<SharedPolyUsage, SharedAlloc<'static>>>,
    poly_witness_free: ShardedMap<ItemKey, Arc<SharedWitnessFreeUsage, SharedAlloc<'static>>>,
    poly_code_entries: ShardedMap<SharedPolyCodeKey, Arc<SharedPolyCodeEntry, SharedAlloc<'static>>>,
    adt_param_use: ShardedMap<ItemKey, Arc<SharedAdtParamUse, SharedAlloc<'static>>>,
    crate_members: ShardedMap<CrateItemKey, Arc<SharedMemberIndex, SharedAlloc<'static>>>,
    crate_members_flight: ShardedSingleflight<CrateItemKey>,
    lang_members: ShardedMap<CrateItemKey, Arc<SharedMemberIndex, SharedAlloc<'static>>>,
    verify_answers: ShardedMap<OwnVec<u8, SharedAlloc<'static>>, ContentId>,
    verified_texts: SharedVerifiedTexts,
    fn_row_facts: ShardedMap<(ItemKey, bool), Arc<SharedFnRowFacts, SharedAlloc<'static>>>,
    resolve_cache: ShardedMap<OwnVec<u8, SharedAlloc<'static>>, SharedBytes>,
    drop_impl_cache: ShardedMap<ItemKey, Option<ItemKey>>,
    track_caller_cache: ShardedMap<ItemKey, bool>,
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
            profile_witness_calls: false,
            witness_specializations: OwnVec::new_in(alloc),
            witness_specializations_digest: ContentId([0; 32]),
            backing_heads: None,
            backing_poly_code: None,
            heads: ShardedMap::new_in("lazy.shared.heads", max_heads, alloc),
            heads_flight: ShardedSingleflight::new_in("lazy.shared.heads.flight", "lazy.shared.heads.wait", alloc),
            const_bits: ShardedMap::new_in("lazy.shared.const_bits", max_const_bits, alloc),
            pure_consts: ShardedMap::new_in("lazy.shared.pure_consts", max_pure_consts, alloc),
            pure_statics: ShardedMap::new_in("lazy.shared.pure_statics", max_pure_statics, alloc),
            typed: ShardedMap::new_in("lazy.shared.typed", max_typed, alloc),
            typed_flight: ShardedSingleflight::new_in("lazy.shared.typed.flight", "lazy.shared.typed.wait", alloc),
            poly_usage: ShardedMap::new_in("lazy.shared.poly_usage", MAX_POLY_USAGE, alloc),
            poly_witness_free: ShardedMap::new_in("lazy.shared.poly_witness_free", MAX_POLY_USAGE, alloc),
            poly_code_entries: ShardedMap::new_in("lazy.shared.poly_code_entries", MAX_POLY_CODE_ENTRIES, alloc),
            adt_param_use: ShardedMap::new_in("lazy.shared.adt_param_use", MAX_POLY_USAGE, alloc),
            crate_members: ShardedMap::new_in("lazy.shared.crate_members", MAX_CRATE_MEMBER_INDEXES, alloc),
            crate_members_flight: ShardedSingleflight::new_in(
                "lazy.shared.crate_members.flight",
                "lazy.shared.crate_members.wait",
                alloc,
            ),
            lang_members: ShardedMap::new_in("lazy.shared.lang_members", MAX_CRATE_MEMBER_INDEXES, alloc),
            verify_answers: ShardedMap::new_in("lazy.shared.verify_answers", MAX_VERIFY_ANSWERS, alloc),
            verified_texts: SharedVerifiedTexts::new_in(MAX_VERIFIED_TEXTS, alloc),
            fn_row_facts: ShardedMap::new_in("lazy.shared.fn_row_facts", MAX_FN_ROW_FACTS, alloc),
            resolve_cache: ShardedMap::new_in("lazy.shared.resolve_cache", MAX_RESOLVE_CACHE, alloc),
            drop_impl_cache: ShardedMap::new_in("lazy.shared.drop_impl_cache", MAX_DROP_IMPL_CACHE, alloc),
            track_caller_cache: ShardedMap::new_in("lazy.shared.track_caller_cache", MAX_TRACK_CALLER_CACHE, alloc),
            counters: ShardCounters::new(),
        }
    }

    /// Shared allocator used by this front-end cache.
    #[inline]
    pub fn alloc(&self) -> SharedAlloc<'static> {
        self.alloc
    }

    /// Attaches a read-only backing store of pre-frozen `BZFZ` dependency heads (e.g. `check`'s
    /// CAS dependency heads) consulted on in-memory miss before any worker lowers the head.
    pub fn with_backing_heads(mut self, backing: impl Into<Option<BackingHeadsHandle>>) -> Self {
        self.backing_heads = backing.into();
        self
    }

    /// Attaches canonical poly code from the command's verified store snapshot.
    pub fn with_backing_poly_code(mut self, backing: impl Into<Option<BackingPolyCodeHandle>>) -> Self {
        self.backing_poly_code = backing.into();
        self
    }

    /// Loads canonical bytes for verification and publication into the shared entry table.
    pub fn load_backing_poly_code(&self, key: crate::code_records::CodeKey) -> Option<LoadedPolyCode> {
        self.backing_poly_code.as_ref()?.load_poly_code(key, self.alloc)
    }

    pub(crate) fn backing_poly_fault(&self) -> Option<crate::code_records::StoreError> {
        self.backing_poly_code.as_ref()?.fault()
    }

    /// Returns an immutable shared entry, releasing the shard lock before verification.
    pub fn get_poly_code_entry(&self, key: &SharedPolyCodeKey) -> Option<Arc<SharedPolyCodeEntry, SharedAlloc<'static>>> {
        self.poly_code_entries.get_cloned(shard_of_poly_code(key), key)
    }

    /// Publishes an immutable entry if its key is absent and the shard is below its cap.
    pub fn put_poly_code_entry(&self, key: SharedPolyCodeKey, entry: SharedPolyCodeEntry) -> bool {
        self.put_poly_code_handle(key, Arc::new_in(entry, self.alloc))
    }

    pub(crate) fn put_poly_code_handle(
        &self,
        key: SharedPolyCodeKey,
        entry: Arc<SharedPolyCodeEntry, SharedAlloc<'static>>,
    ) -> bool {
        self.poly_code_entries.insert_if_absent(shard_of_poly_code(&key), key, || entry)
    }

    /// Records a verified reuse; `saved_item` distinguishes a new instance from a repeat.
    pub fn record_poly_dedup_hit(&self, saved_item: bool) {
        let row = self.counters.row(current_thread_id() as usize);
        row.poly_dedup_hits.fetch_add(1, Ordering::Relaxed);
        if saved_item {
            row.poly_dedup_saved_items.fetch_add(1, Ordering::Relaxed);
        }
    }

    /// Supplies the approved call contexts for this command's code builder.
    pub fn with_witness_specializations(mut self, selected: &[crate::run::make_one::CallContextKey]) -> Self {
        self.witness_specializations.extend_from_slice(selected);
        self.witness_specializations.sort_unstable();
        let mut digest = blaze_ids::Hasher::new("blaze-ladder witness specializations 1");
        for context in &self.witness_specializations {
            digest.id(&context.caller_body_digest);
            digest.id(&context.callee_body_digest);
            digest.id(&context.type_arg_shape_digest);
        }
        self.witness_specializations_digest = digest.finish();
        self
    }

    pub(crate) fn witness_specializations_digest(&self) -> ContentId {
        self.witness_specializations_digest
    }

    pub fn witness_specializations(&self) -> &[crate::run::make_one::CallContextKey] {
        self.witness_specializations.as_slice()
    }

    pub fn with_witness_profiling(mut self) -> Self {
        self.profile_witness_calls = true;
        self
    }

    pub fn profiles_witness_calls(&self) -> bool {
        self.profile_witness_calls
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

    /// Looks up a previously frozen `BZFZ` head cell by `want_bytes(cell)`, waiting if a sibling
    /// worker holds an active singleflight claim, without leaving a stuck claim on miss/error.
    pub fn get_head(&self, key: &[u8; WANT_BYTES]) -> Option<SharedBytes> {
        let shard = shard_of_want(key);
        let row = self.counters.row(shard);
        match self.heads_flight.probe_or_wait(shard, key, HEAD_SINGLEFLIGHT_WAIT, || {
            self.heads.get_cloned(shard, key)
        }) {
            ProbeResult::Hit(bytes) => {
                row.head_hits.fetch_add(1, Ordering::Relaxed);
                Some(bytes)
            }
            ProbeResult::WaitedHit(bytes) => {
                row.head_singleflight_waits.fetch_add(1, Ordering::Relaxed);
                row.head_singleflight_hits.fetch_add(1, Ordering::Relaxed);
                row.head_hits.fetch_add(1, Ordering::Relaxed);
                Some(bytes)
            }
            ProbeResult::TimedOut => {
                row.head_singleflight_waits.fetch_add(1, Ordering::Relaxed);
                row.head_misses.fetch_add(1, Ordering::Relaxed);
                None
            }
            ProbeResult::Miss => {
                row.head_misses.fetch_add(1, Ordering::Relaxed);
                None
            }
        }
    }

    /// Looks up a previously frozen `BZFZ` head cell by [`crate::front2::heads::Want`], checking
    /// the in-memory sharded table first and consulting [`Self::backing_heads`] on miss (caching
    /// any backing hit in memory so subsequent lookups never re-probe CAS).
    pub fn get_head_want(&self, cell: crate::front2::heads::Want) -> Option<SharedBytes> {
        let key = crate::front2::tables::head::want_bytes(cell);
        let shard = shard_of_want(&key);
        let row = self.counters.row(shard);
        match self.heads_flight.probe_or_wait(shard, &key, HEAD_SINGLEFLIGHT_WAIT, || {
            self.heads.get_cloned(shard, &key)
        }) {
            ProbeResult::Hit(bytes) => {
                row.head_hits.fetch_add(1, Ordering::Relaxed);
                Some(bytes)
            }
            ProbeResult::WaitedHit(bytes) => {
                row.head_singleflight_waits.fetch_add(1, Ordering::Relaxed);
                row.head_singleflight_hits.fetch_add(1, Ordering::Relaxed);
                row.head_hits.fetch_add(1, Ordering::Relaxed);
                Some(bytes)
            }
            ProbeResult::TimedOut => {
                row.head_singleflight_waits.fetch_add(1, Ordering::Relaxed);
                row.head_misses.fetch_add(1, Ordering::Relaxed);
                None
            }
            ProbeResult::Miss => {
                if let Some(ref backing) = self.backing_heads
                    && let Some(bytes) = backing.load_head(cell, self.alloc)
                {
                    let inserted = self.heads.insert_if_absent(shard, key, || Arc::clone(&bytes));
                    if inserted {
                        row.head_puts.fetch_add(1, Ordering::Relaxed);
                    }
                    row.head_backing_hits.fetch_add(1, Ordering::Relaxed);
                    row.head_hits.fetch_add(1, Ordering::Relaxed);
                    return Some(bytes);
                }
                row.head_misses.fetch_add(1, Ordering::Relaxed);
                None
            }
        }
    }

    /// Acquires a RAII singleflight guard for frozen head `(cell, key)`, consulting
    /// [`Self::backing_heads`] under the singleflight claim before returning
    /// [`HeadGuardOutcome::Claimed`] so sibling workers coalesce on the backing CAS read too.
    pub(super) fn claim_head_guard_for(
        &self,
        cell: crate::front2::heads::Want,
        key: &[u8; WANT_BYTES],
    ) -> HeadGuardOutcome<'_> {
        let shard = shard_of_want(key);
        let row = self.counters.row(shard);
        match self.heads_flight.claim_or_wait(shard, *key, HEAD_SINGLEFLIGHT_WAIT, || {
            self.heads.get_cloned(shard, key)
        }) {
            SingleflightClaim::Hit(bytes) => {
                row.head_hits.fetch_add(1, Ordering::Relaxed);
                HeadGuardOutcome::Hit(bytes)
            }
            SingleflightClaim::WaitedHit(bytes) => {
                row.head_singleflight_waits.fetch_add(1, Ordering::Relaxed);
                row.head_singleflight_hits.fetch_add(1, Ordering::Relaxed);
                row.head_hits.fetch_add(1, Ordering::Relaxed);
                HeadGuardOutcome::Hit(bytes)
            }
            SingleflightClaim::Claimed => {
                let guard = HeadClaimGuard { shared: self, key: *key };
                if let Some(ref backing) = self.backing_heads
                    && let Some(bytes) = backing.load_head(cell, self.alloc)
                {
                    let inserted = self.heads.insert_if_absent(shard, *key, || Arc::clone(&bytes));
                    self.heads_flight.finish(shard, key);
                    if inserted {
                        row.head_puts.fetch_add(1, Ordering::Relaxed);
                    }
                    row.head_backing_hits.fetch_add(1, Ordering::Relaxed);
                    row.head_hits.fetch_add(1, Ordering::Relaxed);
                    drop(guard);
                    return HeadGuardOutcome::Hit(bytes);
                }
                row.head_misses.fetch_add(1, Ordering::Relaxed);
                HeadGuardOutcome::Claimed(guard)
            }
            SingleflightClaim::TimedOut => {
                row.head_singleflight_waits.fetch_add(1, Ordering::Relaxed);
                row.head_misses.fetch_add(1, Ordering::Relaxed);
                HeadGuardOutcome::TimedOut
            }
        }
    }

    /// Acquires a RAII singleflight guard for frozen head `key`, guaranteeing
    /// [`Self::abandon_head_claim`] runs on any error/miss/unwind path.
    #[allow(dead_code, reason = "raw-key singleflight helper retained for unit tests")]
    pub(super) fn claim_head_guard(&self, key: &[u8; WANT_BYTES]) -> HeadGuardOutcome<'_> {
        match self.claim_or_wait_head(key, HEAD_SINGLEFLIGHT_WAIT) {
            SingleflightClaim::Hit(bytes) | SingleflightClaim::WaitedHit(bytes) => HeadGuardOutcome::Hit(bytes),
            SingleflightClaim::Claimed => HeadGuardOutcome::Claimed(HeadClaimGuard { shared: self, key: *key }),
            SingleflightClaim::TimedOut => HeadGuardOutcome::TimedOut,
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
        self.heads_flight.abandon_owned(shard_of_want(key), key);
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
        let shard = shard_of_crate_key(krate);
        let found = self.crate_members.get_cloned(shard, &krate);
        let row = self.counters.row(shard);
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
        let shard = shard_of_crate_key(krate);
        let alloc = self.alloc;
        let out = self.crate_members.get_or_insert(shard, krate, || Arc::new_in(ix, alloc), Arc::clone);
        self.crate_members_flight.finish(shard, &krate);
        out
    }

    /// Singleflight-protected lookup/build for per-crate member indexes so 16–128 parallel workers
    /// never thundering-herd `build_shared_crate_member_index(core)`. Guarantees the singleflight
    /// claim is released on any error or unwind path via a RAII guard.
    pub(super) fn get_or_build_crate_members<E>(
        &self,
        krate: CrateItemKey,
        build: impl FnOnce() -> Result<SharedMemberIndex, E>,
    ) -> Result<Arc<SharedMemberIndex, SharedAlloc<'static>>, E> {
        struct CrateMembersClaimGuard<'a> {
            shared: &'a SharedLazyFront,
            shard: usize,
            krate: CrateItemKey,
        }
        impl Drop for CrateMembersClaimGuard<'_> {
            fn drop(&mut self) {
                self.shared.crate_members_flight.abandon_owned(self.shard, &self.krate);
            }
        }
        let shard = shard_of_crate_key(krate);
        let row = self.counters.row(shard);
        let outcome = self.crate_members_flight.claim_or_wait_val(
            shard,
            krate,
            CRATE_MEMBERS_SINGLEFLIGHT_WAIT,
            || self.crate_members.get_cloned(shard, &krate),
        );
        match outcome {
            FlightResult::Hit(ix) | FlightResult::WaitedHit(ix) => {
                row.member_index_hits.fetch_add(1, Ordering::Relaxed);
                Ok(ix)
            }
            FlightResult::Claimed => {
                let _guard = CrateMembersClaimGuard { shared: self, shard, krate };
                row.member_index_misses.fetch_add(1, Ordering::Relaxed);
                let built = build()?;
                Ok(self.put_crate_members(krate, built))
            }
            FlightResult::TimedOut => {
                row.member_index_misses.fetch_add(1, Ordering::Relaxed);
                let built = build()?;
                Ok(self.put_crate_members(krate, built))
            }
        }
    }

    pub(super) fn get_lang_members(&self, krate: CrateItemKey) -> Option<Arc<SharedMemberIndex, SharedAlloc<'static>>> {
        let shard = shard_of_crate_key(krate);
        let found = self.lang_members.get_cloned(shard, &krate);
        let row = self.counters.row(shard);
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
        let shard = shard_of_crate_key(krate);
        let alloc = self.alloc;
        self.lang_members.get_or_insert(shard, krate, || Arc::new_in(ix, alloc), Arc::clone)
    }

    // ---- Shared on-the-fly checked dependency/toolchain `Typed` (`Checked`) records ----

    /// Looks up canonical `checked_record::encode` bytes for non-local body `key`, waiting if a
    /// sibling worker holds an active singleflight claim, without leaving a stuck claim on miss.
    pub fn get_typed_bytes(&self, key: ItemKey) -> Option<SharedBytes> {
        if is_body_local(key) {
            return None;
        }
        let shard = shard_of_item_key(key);
        let row = self.counters.row(shard);
        match self.typed_flight.probe_or_wait(shard, &key, TYPED_SINGLEFLIGHT_WAIT, || {
            self.typed.get_cloned(shard, &key)
        }) {
            ProbeResult::Hit(bytes) => {
                row.typed_hits.fetch_add(1, Ordering::Relaxed);
                Some(bytes)
            }
            ProbeResult::WaitedHit(bytes) => {
                row.typed_singleflight_waits.fetch_add(1, Ordering::Relaxed);
                row.typed_singleflight_hits.fetch_add(1, Ordering::Relaxed);
                row.typed_hits.fetch_add(1, Ordering::Relaxed);
                Some(bytes)
            }
            ProbeResult::TimedOut => {
                row.typed_singleflight_waits.fetch_add(1, Ordering::Relaxed);
                row.typed_misses.fetch_add(1, Ordering::Relaxed);
                None
            }
            ProbeResult::Miss => {
                row.typed_misses.fetch_add(1, Ordering::Relaxed);
                None
            }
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
            self.typed_flight.abandon_owned(shard_of_item_key(key), &key);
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

    /// Looks up the witness-free polymorphization summary for non-local generic function `key`.
    ///
    /// Kept strictly separate from [`Self::poly_usage`] (checked depth-0 instance-side summaries)
    /// so caller-side witness-free rewriting is 100% independent of whether any worker has
    /// compiled or checked `key` yet (Rule 25).
    pub fn get_poly_witness_free(
        &self,
        key: ItemKey,
    ) -> Option<Arc<SharedWitnessFreeUsage, SharedAlloc<'static>>> {
        let shard = shard_of_item_key(key);
        let found = self.poly_witness_free.get_cloned(shard, &key);
        let row = self.counters.row(shard);
        if found.is_some() {
            row.poly_witness_hits.fetch_add(1, Ordering::Relaxed);
        } else {
            row.poly_witness_misses.fetch_add(1, Ordering::Relaxed);
        }
        found
    }

    /// Publishes a witness-free polymorphization summary (covering all 4 lattice levels:
    /// `Unused`, `OpaquePtr`, `LayoutOnly`, `Concrete`) for non-local generic function `key`.
    ///
    /// Rejects caching (returns `false`) if `root_origin` is body-local or does not derive `key`.
    pub fn put_poly_witness_free(
        &self,
        key: ItemKey,
        root_origin: &SharedKeyOrigin,
        usage: &[crate::front2::poly_canon::ParamUse],
        adt_deps: &[ItemKey],
        can_canon: bool,
    ) -> bool {
        if root_origin.is_body_local() || !root_origin.matches_key(key) {
            return false;
        }
        let alloc = self.alloc;
        let shard = shard_of_item_key(key);
        let inserted = self.poly_witness_free.insert_if_absent(shard, key, || {
            let mut u = OwnVec::with_capacity_in(usage.len(), alloc);
            u.extend_from_slice(usage);
            let mut deps = OwnVec::with_capacity_in(adt_deps.len(), alloc);
            deps.extend_from_slice(adt_deps);
            Arc::new_in(SharedWitnessFreeUsage { usage: u, adt_deps: deps, can_canon }, alloc)
        });
        if inserted {
            self.counters.row(shard).poly_witness_puts.fetch_add(1, Ordering::Relaxed);
        }
        inserted
    }

    /// Looks up the cached per-ADT [`crate::front2::poly_canon::AdtParamUse`] summary for
    /// non-local generic ADT `key`.
    pub fn get_adt_param_use(
        &self,
        key: ItemKey,
    ) -> Option<Arc<SharedAdtParamUse, SharedAlloc<'static>>> {
        let shard = shard_of_item_key(key);
        let found = self.adt_param_use.get_cloned(shard, &key);
        let row = self.counters.row(shard);
        if found.is_some() {
            row.adt_param_use_hits.fetch_add(1, Ordering::Relaxed);
        } else {
            row.adt_param_use_misses.fetch_add(1, Ordering::Relaxed);
        }
        found
    }

    /// Publishes the converged [`crate::front2::poly_canon::AdtParamUse`] summary for non-local
    /// generic ADT `key` (derived from `analyze_adt_graph` over immutable ADT heads).
    ///
    /// Rejects caching (returns `false`) if `root_origin` is body-local or does not derive `key`.
    pub fn put_adt_param_use(
        &self,
        key: ItemKey,
        root_origin: &SharedKeyOrigin,
        uses: &[crate::front2::poly_canon::AdtParamUse],
        has_drop_impl: bool,
        adt_deps: &[ItemKey],
    ) -> bool {
        if root_origin.is_body_local() || !root_origin.matches_key(key) {
            return false;
        }
        let alloc = self.alloc;
        let shard = shard_of_item_key(key);
        let inserted = self.adt_param_use.insert_if_absent(shard, key, || {
            let mut u = OwnVec::with_capacity_in(uses.len(), alloc);
            u.extend_from_slice(uses);
            let mut deps = OwnVec::with_capacity_in(adt_deps.len(), alloc);
            deps.extend_from_slice(adt_deps);
            Arc::new_in(SharedAdtParamUse { uses: u, has_drop_impl, adt_deps: deps }, alloc)
        });
        if inserted {
            self.counters.row(shard).adt_param_use_puts.fetch_add(1, Ordering::Relaxed);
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

    // ---- Shared verified read-list answers (`verify_instance`) ----

    /// Looks up a previously verified pure read-list answer digest by raw question bytes (zero
    /// allocation, zero decoding).
    #[inline]
    pub fn get_verify_answer(&self, question: &[u8]) -> Option<ContentId> {
        let shard = shard_of_bytes(question);
        self.verify_answers.get_cloned_ref(shard, question)
    }

    /// Publishes a verified pure read-list answer digest for `question` into the bounded shared
    /// table. Returns `true` iff newly inserted.
    pub fn put_verify_answer(&self, question: &[u8], answer: ContentId) -> bool {
        let shard = shard_of_bytes(question);
        if self.verify_answers.contains_ref(shard, question) {
            return false;
        }
        let mut owned = OwnVec::with_capacity_in(question.len(), self.alloc);
        owned.extend_from_slice(question);
        self.verify_answers.insert_if_absent(shard, owned, || answer)
    }

    // ---- Shared verified fn-text proofs (`FrozenImportCache::with_shared_verified`) ----

    /// Borrow of the 64-shard bounded [`SharedVerifiedTexts`] cache implementing
    /// [`VerifiedTextCache`].
    #[inline]
    pub fn verified_texts(&self) -> &SharedVerifiedTexts {
        &self.verified_texts
    }

    /// Number of verified fn-text proofs currently retained.
    pub fn verified_texts_len(&self) -> usize {
        self.verified_texts.len()
    }

    // ---- Shared immutable `FnRow` head facts ----

    /// Number of immutable `FnRow` head-fact entries currently retained.
    pub fn fn_row_facts_len(&self) -> usize {
        self.fn_row_facts.len()
    }

    /// Looks up cached immutable head facts for `(key, of_trait)`.
    #[inline]
    pub fn get_fn_row_facts(
        &self,
        key: ItemKey,
        of_trait: bool,
    ) -> Option<Arc<SharedFnRowFacts, SharedAlloc<'static>>> {
        let shard = shard_of_item_key(key);
        let found = self.fn_row_facts.get_cloned(shard, &(key, of_trait));
        let row = self.counters.row(shard);
        if found.is_some() {
            row.fn_row_facts_hits.fetch_add(1, Ordering::Relaxed);
        } else {
            row.fn_row_facts_misses.fetch_add(1, Ordering::Relaxed);
        }
        found
    }

    /// Publishes immutable head facts for non-local `(key, of_trait)`. Returns `true` iff newly
    /// inserted.
    #[allow(clippy::too_many_arguments)]
    pub fn put_fn_row_facts(
        &self,
        key: ItemKey,
        of_trait: bool,
        kind: FnKind,
        abi: blaze_build::Abi,
        nounwind: bool,
        track_caller: bool,
        fn_attrs: blaze_lir::func::FnAttrs,
        at: At,
        path: &str,
        symbol: &str,
        export: Option<&str>,
        intrinsic: Option<blaze_build::Intrinsic>,
    ) -> bool {
        let alloc = self.alloc;
        let shard = shard_of_item_key(key);
        let inserted = self.fn_row_facts.insert_if_absent(shard, (key, of_trait), || {
            let mut owned_path = OwnString::with_capacity_in(path.len(), alloc);
            owned_path.push_str(path);
            let mut owned_symbol = OwnString::with_capacity_in(symbol.len(), alloc);
            owned_symbol.push_str(symbol);
            let owned_export = export.map(|e| {
                let mut s = OwnString::with_capacity_in(e.len(), alloc);
                s.push_str(e);
                s
            });
            Arc::new_in(
                SharedFnRowFacts {
                    kind,
                    abi,
                    nounwind,
                    track_caller,
                    fn_attrs,
                    at,
                    path: owned_path,
                    symbol: owned_symbol,
                    export: owned_export,
                    intrinsic,
                },
                alloc,
            )
        });
        if inserted {
            self.counters.row(shard).fn_row_facts_puts.fetch_add(1, Ordering::Relaxed);
        }
        inserted
    }

    // ---- Shared canonical front-end query caches (`resolve`, `drop_impl`, `track_caller`) ----

    /// Number of canonical `resolve` entries currently retained.
    pub fn resolve_cache_len(&self) -> usize {
        self.resolve_cache.len()
    }

    /// Looks up a canonical encoded resolved instance by canonical `encode_instance(item, args)`
    /// key bytes (zero allocation on lookup).
    #[inline]
    pub fn get_resolve(&self, key_bytes: &[u8]) -> Option<SharedBytes> {
        let shard = shard_of_resolve_key(key_bytes);
        let found = self.resolve_cache.get_cloned_ref(shard, key_bytes);
        let row = self.counters.row(shard);
        if found.is_some() {
            row.resolve_hits.fetch_add(1, Ordering::Relaxed);
        } else {
            row.resolve_misses.fetch_add(1, Ordering::Relaxed);
        }
        found
    }

    /// Publishes canonical encoded resolved instance bytes (`encode_instance(resolved_item,
    /// resolved_args)`) keyed by `encode_instance(called_item, called_args)`. Returns `true` iff
    /// newly inserted.
    pub fn put_resolve(&self, key_bytes: &[u8], val_bytes: &[u8]) -> bool {
        let shard = shard_of_resolve_key(key_bytes);
        if self.resolve_cache.contains_ref(shard, key_bytes) {
            return false;
        }
        let alloc = self.alloc;
        let mut owned_key = OwnVec::with_capacity_in(key_bytes.len(), alloc);
        owned_key.extend_from_slice(key_bytes);
        let inserted = self.resolve_cache.insert_if_absent(shard, owned_key, || {
            let mut owned_val = OwnVec::with_capacity_in(val_bytes.len(), alloc);
            owned_val.extend_from_slice(val_bytes);
            Arc::new_in(owned_val, alloc)
        });
        if inserted {
            self.counters.row(shard).resolve_puts.fetch_add(1, Ordering::Relaxed);
        }
        inserted
    }

    /// Number of `adt_drop_impl` entries currently retained.
    pub fn drop_impl_cache_len(&self) -> usize {
        self.drop_impl_cache.len()
    }

    /// Looks up the cached `Drop` impl key (or `Some(None)` if cached as having no `Drop` impl)
    /// for non-body-local ADT `adt`.
    #[inline]
    pub fn get_drop_impl(&self, adt: ItemKey) -> Option<Option<ItemKey>> {
        if is_body_local(adt) {
            return None;
        }
        let shard = shard_of_item_key(adt);
        let found = self.drop_impl_cache.get_cloned(shard, &adt);
        let row = self.counters.row(shard);
        if found.is_some() {
            row.drop_impl_hits.fetch_add(1, Ordering::Relaxed);
        } else {
            row.drop_impl_misses.fetch_add(1, Ordering::Relaxed);
        }
        found
    }

    /// Publishes the `Drop` impl resolution for non-body-local ADT `adt`. Rejects body-local ADTs
    /// and body-local impl keys. Returns `true` iff newly inserted.
    pub fn put_drop_impl(&self, adt: ItemKey, impl_key: Option<ItemKey>) -> bool {
        if is_body_local(adt) || impl_key.is_some_and(is_body_local) {
            return false;
        }
        let shard = shard_of_item_key(adt);
        let inserted = self.drop_impl_cache.insert_if_absent(shard, adt, || impl_key);
        if inserted {
            self.counters.row(shard).drop_impl_puts.fetch_add(1, Ordering::Relaxed);
        }
        inserted
    }

    /// Number of `track_caller` entries currently retained.
    pub fn track_caller_cache_len(&self) -> usize {
        self.track_caller_cache.len()
    }

    /// Looks up the cached `#[track_caller]` answer for function item `key`.
    #[inline]
    pub fn get_track_caller(&self, key: ItemKey) -> Option<bool> {
        let shard = shard_of_item_key(key);
        let found = self.track_caller_cache.get_cloned(shard, &key);
        let row = self.counters.row(shard);
        if found.is_some() {
            row.track_caller_hits.fetch_add(1, Ordering::Relaxed);
        } else {
            row.track_caller_misses.fetch_add(1, Ordering::Relaxed);
        }
        found
    }

    /// Publishes the `#[track_caller]` answer for function item `key`. Returns `true` iff newly
    /// inserted.
    pub fn put_track_caller(&self, key: ItemKey, track_caller: bool) -> bool {
        let shard = shard_of_item_key(key);
        let inserted = self.track_caller_cache.insert_if_absent(shard, key, || track_caller);
        if inserted {
            self.counters.row(shard).track_caller_puts.fetch_add(1, Ordering::Relaxed);
        }
        inserted
    }
}

impl VerifiedTextCache for SharedLazyFront {
    #[inline]
    fn contains(&self, entry: VerifiedTextKey) -> bool {
        let shard = shard_of_verified_text(&entry);
        let hit = self.verified_texts.contains(entry);
        let row = self.counters.row(shard);
        if hit {
            row.verified_text_hits.fetch_add(1, Ordering::Relaxed);
        } else {
            row.verified_text_misses.fetch_add(1, Ordering::Relaxed);
        }
        hit
    }

    #[inline]
    fn insert(&self, entry: VerifiedTextKey) {
        let shard = shard_of_verified_text(&entry);
        if self.verified_texts.insert_checked(entry) {
            self.counters.row(shard).verified_text_puts.fetch_add(1, Ordering::Relaxed);
        }
    }
}

#[cfg(test)]
mod tests {
    use std::thread;
    use super::*;
    use blaze_build::InstanceKey;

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

        // Witness-free table round-trips non-local keys (including LayoutOnly + adt_deps) and rejects body-locals.
        let wf_usage = [ParamUse::OPAQUE_PTR];
        assert!(shared.get_poly_witness_free(root_key).is_none());
        assert!(shared.put_poly_witness_free(root_key, &root_origin, &wf_usage, &[adt_ck], true));
        let got_wf = shared.get_poly_witness_free(root_key).expect("poly_witness_free hit");
        assert!(got_wf.can_canon);
        assert_eq!(got_wf.usage.as_slice(), &wf_usage);
        assert_eq!(got_wf.adt_deps.as_slice(), &[adt_ck]);
        assert!(
            !shared.put_poly_witness_free(local_adt_ck, &local_root_origin, &wf_usage, &[], true),
            "body-local key must be rejected by poly_witness_free"
        );
        assert!(
            shared.put_poly_witness_free(other_root, &other_origin, &[ParamUse::BY_VALUE], &[adt_ck], true),
            "LayoutOnly witness-free usage must be cached in poly_witness_free"
        );
        let got_layout = shared.get_poly_witness_free(other_root).expect("LayoutOnly poly_witness_free hit");
        assert_eq!(got_layout.usage.as_slice(), &[ParamUse::BY_VALUE]);
        assert_eq!(got_layout.adt_deps.as_slice(), &[adt_ck]);
        let wf_stats = shared.stats();
        assert_eq!(wf_stats.poly_witness_puts, 2);
        assert_eq!(wf_stats.poly_witness_hits, 2);
        assert_eq!(wf_stats.poly_witness_misses, 1);

        // SharedAdtParamUse round-trips non-local ADTs and rejects body-locals.
        use crate::front2::poly_canon::AdtParamUse;
        let adt_origin = SharedKeyOrigin::Item(adt_lib);
        assert!(shared.get_adt_param_use(adt_ck).is_none());
        assert!(shared.put_adt_param_use(adt_ck, &adt_origin, &[AdtParamUse::OpaquePtr], false, &[adt_ck]));
        let got_adt = shared.get_adt_param_use(adt_ck).expect("adt_param_use hit");
        assert_eq!(got_adt.uses.as_slice(), &[AdtParamUse::OpaquePtr]);
        assert!(!got_adt.has_drop_impl);
        assert_eq!(got_adt.adt_deps.as_slice(), &[adt_ck]);
        assert!(
            !shared.put_adt_param_use(local_adt_ck, &local_root_origin, &[AdtParamUse::Unused], false, &[]),
            "body-local ADT key must be rejected by adt_param_use"
        );
        let adt_stats = shared.stats();
        assert_eq!(adt_stats.adt_param_use_puts, 1);
        assert_eq!(adt_stats.adt_param_use_hits, 1);
        assert_eq!(adt_stats.adt_param_use_misses, 1);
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

        // 4. `get_head` / `get_typed_bytes` misses must never leave stuck singleflight claims.
        let uncached_typed = ItemKey(0x0000_0000_0000_0002_0000_0000_0000_0999);
        assert!(shared.get_typed_bytes(uncached_typed).is_none());
        let s3 = Arc::clone(&shared);
        let immediate_claim = std::thread::spawn(move || {
            matches!(
                s3.claim_or_wait_typed(uncached_typed, Duration::from_millis(50)),
                SingleflightClaim::Claimed
            )
        })
        .join()
        .expect("claim thread");
        assert!(immediate_claim, "get_typed_bytes miss must never leave a stuck singleflight claim");
        shared.abandon_typed_claim(uncached_typed);

        let mut uncached_head = [0u8; WANT_BYTES];
        uncached_head[0] = 4;
        uncached_head[9] = 0x77;
        assert!(shared.get_head(&uncached_head).is_none());
        let s4 = Arc::clone(&shared);
        let immediate_head_claim = std::thread::spawn(move || {
            matches!(
                s4.claim_or_wait_head(&uncached_head, Duration::from_millis(50)),
                SingleflightClaim::Claimed
            )
        })
        .join()
        .expect("head claim thread");
        assert!(immediate_head_claim, "get_head miss must never leave a stuck singleflight claim");
        shared.abandon_head_claim(&uncached_head);
    }

    #[test]
    fn crate_members_singleflight_coalesces_concurrent_builders_and_releases_on_error() {
        use std::sync::Barrier;

        let alloc = blaze_own::testing::heap().shared();
        let shared = Arc::new_in(SharedLazyFront::new_in(alloc), alloc);
        let krate = CrateItemKey(ContentId([0x42; 32]));

        // Error path must release claim immediately so subsequent callers rebuild cleanly.
        let err: Result<_, ()> = shared.get_or_build_crate_members(krate, || Err(()));
        assert!(err.is_err());

        // Concurrent storm: 6 workers miss on `krate` simultaneously; only 1 runs `build`.
        let threads = 6usize;
        let barrier = Barrier::new(threads);
        let builds = AtomicUsize::new(0);
        std::thread::scope(|scope| {
            for _ in 0..threads {
                let s = Arc::clone(&shared);
                let b = &barrier;
                let cnt = &builds;
                scope.spawn(move || {
                    b.wait();
                    let ix = s
                        .get_or_build_crate_members(krate, || -> Result<_, ()> {
                            cnt.fetch_add(1, Ordering::SeqCst);
                            std::thread::sleep(Duration::from_millis(10));
                            Ok(SharedMemberIndex::new_in(7, s.alloc()))
                        })
                        .expect("crate member index built");
                    assert_eq!(ix.containers, 7);
                });
            }
        });
        assert_eq!(builds.load(Ordering::SeqCst), 1, "crate_members singleflight must build once");
    }

    #[test]
    fn backing_heads_loads_once_caches_in_memory_and_tracks_backing_hits() {
        use crate::front2::heads::Want;
        use crate::front2::tables::head::want_bytes;

        struct StubBacking {
            target: Want,
            payload: &'static [u8],
            loads: AtomicU64,
        }

        impl FrozenHeadSource for StubBacking {
            fn load_head(&self, cell: Want, alloc: SharedAlloc<'static>) -> Option<SharedBytes> {
                self.loads.fetch_add(1, Ordering::SeqCst);
                if cell != self.target {
                    return None;
                }
                let mut buf = OwnVec::with_capacity_in(self.payload.len(), alloc);
                buf.extend_from_slice(self.payload);
                Some(Arc::new_in(buf, alloc))
            }
        }

        let alloc = blaze_own::testing::heap().shared();
        let target = Want::Head(LibKey(ContentId([0x41; 32])));
        let missing = Want::Head(LibKey(ContentId([0x42; 32])));
        let backing = Arc::new_in(
            StubBacking { target, payload: b"BZFZ-stub-payload", loads: AtomicU64::new(0) },
            alloc,
        );
        let backing_dyn: BackingHeadsHandle = Arc::clone(&backing) as BackingHeadsHandle;
        let shared = SharedLazyFront::new_in(alloc).with_backing_heads(backing_dyn);

        // First lookup hits backing and populates the sharded in-memory map.
        let got1 = shared.get_head_want(target).expect("backing hit");
        assert_eq!(got1.as_slice(), b"BZFZ-stub-payload");
        assert_eq!(backing.loads.load(Ordering::SeqCst), 1);

        // Second lookup and claim_head_guard_for hit in-memory map with zero extra backing loads.
        let got2 = shared.get_head_want(target).expect("in-memory hit");
        assert_eq!(got2.as_slice(), b"BZFZ-stub-payload");
        assert_eq!(backing.loads.load(Ordering::SeqCst), 1);
        let key = want_bytes(target);
        assert!(matches!(shared.claim_head_guard_for(target, &key), HeadGuardOutcome::Hit(_)));
        assert_eq!(backing.loads.load(Ordering::SeqCst), 1);

        // Missing cell probes backing once and returns Claimed guard.
        let miss_key = want_bytes(missing);
        let guard = match shared.claim_head_guard_for(missing, &miss_key) {
            HeadGuardOutcome::Claimed(g) => g,
            _ => panic!("expected Claimed for missing cell"),
        };
        drop(guard);
        assert_eq!(backing.loads.load(Ordering::SeqCst), 2);

        let stats = shared.stats();
        assert_eq!(stats.head_backing_hits, 1);
        assert_eq!(stats.head_hits, 3);
        assert_eq!(stats.head_misses, 1);
        assert_eq!(stats.head_puts, 1);
    }

    #[test]
    fn verified_texts_shares_proofs_across_threads_and_bounds_cap() {
        let alloc = blaze_own::testing::heap().shared();
        let shared = Arc::new_in(SharedLazyFront::new_in(alloc), alloc);

        let entry_a: VerifiedTextKey = (ItemKey(0x101), Some(4), [0xAA; 32], 64, 0x1122_3344_5566_7788);
        let entry_b: VerifiedTextKey = (ItemKey(0x202), None, [0xBB; 32], 128, 0x9988_7766_5544_3322);

        // Before insert, both direct `SharedVerifiedTexts` and `&dyn VerifiedTextCache` miss.
        let as_dyn: &dyn VerifiedTextCache = &*shared;
        assert!(!as_dyn.contains(entry_a));
        assert!(!shared.verified_texts().contains(entry_b));

        // Insert through `&dyn VerifiedTextCache` from thread 1, observe hit across sibling threads.
        as_dyn.insert(entry_a);
        as_dyn.insert(entry_a); // idempotent duplicate
        std::thread::scope(|scope| {
            for t in 0..6u64 {
                let s = Arc::clone(&shared);
                scope.spawn(move || {
                    let cache: &dyn VerifiedTextCache = &*s;
                    assert!(cache.contains(entry_a), "sibling thread {t} must hit shared verified text proof");
                    cache.insert(entry_b);
                    assert!(cache.contains(entry_b));
                });
            }
        });

        assert_eq!(shared.verified_texts_len(), 2);
        let stats = shared.stats();
        assert_eq!(stats.verified_text_puts, 2);
        assert_eq!(stats.verified_text_misses, 1);
        assert_eq!(stats.verified_text_hits, 12);

        // Bounded cap enforcement on `SharedVerifiedTexts` (Rule 18).
        let tiny = SharedVerifiedTexts::new_in(4, alloc);
        for i in 0..16u128 {
            tiny.insert((ItemKey(i + 1), None, [i as u8; 32], 16, i as u64));
        }
        assert_eq!(tiny.len(), 4, "SharedVerifiedTexts must strictly enforce its entry cap");
    }

    #[test]
    fn fn_row_facts_shares_immutable_head_facts_and_distinguishes_of_trait() {
        let alloc = blaze_own::testing::heap().shared();
        let shared = Arc::new_in(SharedLazyFront::new_in(alloc), alloc);

        let key = ItemKey(0x0000_0001_0000_0000_0000_0000_0000_1234);
        assert!(shared.get_fn_row_facts(key, false).is_none());
        assert!(shared.get_fn_row_facts(key, true).is_none());

        let attrs = blaze_lir::func::FnAttrs::default();
        let at = At { file: 7, place: 42 };
        assert!(shared.put_fn_row_facts(
            key,
            false,
            FnKind::Free,
            blaze_build::Abi::Rust,
            true,
            true,
            attrs,
            at,
            "core::option::Option::unwrap",
            "",
            Some("exported_unwrap"),
            None,
        ));
        // Duplicate insert returns false.
        assert!(!shared.put_fn_row_facts(
            key,
            false,
            FnKind::Free,
            blaze_build::Abi::Rust,
            true,
            true,
            attrs,
            at,
            "core::option::Option::unwrap",
            "",
            Some("exported_unwrap"),
            None,
        ));
        // Same key with `of_trait = true` (default trait method called through trait path) stays distinct.
        assert!(shared.put_fn_row_facts(
            key,
            true,
            FnKind::Trait(0),
            blaze_build::Abi::Rust,
            false,
            false,
            attrs,
            at,
            "core::option::Option::unwrap",
            "",
            None,
            None,
        ));

        std::thread::scope(|scope| {
            for _ in 0..4 {
                let s = Arc::clone(&shared);
                scope.spawn(move || {
                    let free_row = s.get_fn_row_facts(key, false).expect("free row hit");
                    assert_eq!(free_row.kind, FnKind::Free);
                    assert_eq!(free_row.abi, blaze_build::Abi::Rust);
                    assert!(free_row.nounwind);
                    assert!(free_row.track_caller);
                    assert_eq!(free_row.at, at);
                    assert_eq!(free_row.path.as_str(), "core::option::Option::unwrap");
                    assert_eq!(free_row.symbol.as_str(), "");
                    assert_eq!(free_row.export.as_ref().map(|e| e.as_str()), Some("exported_unwrap"));
                    assert_eq!(free_row.intrinsic, None);

                    let trait_row = s.get_fn_row_facts(key, true).expect("trait row hit");
                    assert_eq!(trait_row.kind, FnKind::Trait(0));
                    assert!(!trait_row.nounwind);
                    assert!(!trait_row.track_caller);
                    assert!(trait_row.export.is_none());
                });
            }
        });

        assert_eq!(shared.fn_row_facts_len(), 2);
        let stats = shared.stats();
        assert_eq!(stats.fn_row_facts_puts, 2);
        assert_eq!(stats.fn_row_facts_misses, 2);
        assert_eq!(stats.fn_row_facts_hits, 8);
    }

    #[test]
    fn canonical_query_caches_share_resolve_drop_impl_and_track_caller_concurrently() {
        let alloc = blaze_own::testing::heap().shared();
        let shared = Arc::new_in(SharedLazyFront::new_in(alloc), alloc);

        // 1. `resolve_cache`: canonical byte-keyed lookup & concurrent sharing.
        let req_key = b"\x01\x02\x03\x04\x05\x06\x07\x08\x09\x0a\x0b\x0c\x0d\x0e\x0f\x10args-u32";
        let res_val = b"\x21\x22\x23\x24\x25\x26\x27\x28\x29\x2a\x2b\x2c\x2d\x2e\x2f\x30impl-u32";
        assert!(shared.get_resolve(req_key).is_none());
        assert!(shared.put_resolve(req_key, res_val));
        assert!(!shared.put_resolve(req_key, res_val), "duplicate resolve put returns false");

        // 2. `drop_impl_cache`: caches both `Some(impl_key)` and `None`, rejects body-locals.
        let adt_with_drop = ItemKey(0x0000_0001_0000_0000_0000_0000_0000_00AA);
        let adt_no_drop = ItemKey(0x0000_0001_0000_0000_0000_0000_0000_00BB);
        let drop_impl_key = ItemKey(0x0000_0001_0000_0000_0000_0000_0000_00CC);
        assert_eq!(shared.get_drop_impl(adt_with_drop), None);
        assert!(shared.put_drop_impl(adt_with_drop, Some(drop_impl_key)));
        assert!(shared.put_drop_impl(adt_no_drop, None));

        let mut local_bytes = adt_with_drop.0.to_be_bytes();
        local_bytes[8] |= LibKey::INNER;
        let local_adt = ItemKey(u128::from_be_bytes(local_bytes));
        assert!(is_body_local(local_adt));
        assert!(!shared.put_drop_impl(local_adt, Some(drop_impl_key)), "body-local ADT must not be cached");
        assert!(!shared.put_drop_impl(ItemKey(0x0000_0001_0000_0000_0000_0000_0000_00DD), Some(local_adt)), "body-local Drop impl must not be cached");
        assert_eq!(shared.get_drop_impl(local_adt), None);

        // 3. `track_caller_cache`: caches both `true` and `false`.
        let tc_yes = ItemKey(0x0000_0002_0000_0000_0000_0000_0000_0011);
        let tc_no = ItemKey(0x0000_0002_0000_0000_0000_0000_0000_0022);
        assert_eq!(shared.get_track_caller(tc_yes), None);
        assert!(shared.put_track_caller(tc_yes, true));
        assert!(shared.put_track_caller(tc_no, false));

        thread::scope(|scope| {
            for _ in 0..6 {
                let s = Arc::clone(&shared);
                scope.spawn(move || {
                    let resolved = s.get_resolve(req_key).expect("resolve hit");
                    assert_eq!(resolved.as_slice(), res_val);
                    assert_eq!(s.get_drop_impl(adt_with_drop), Some(Some(drop_impl_key)));
                    assert_eq!(s.get_drop_impl(adt_no_drop), Some(None));
                    assert_eq!(s.get_track_caller(tc_yes), Some(true));
                    assert_eq!(s.get_track_caller(tc_no), Some(false));
                });
            }
        });

        assert_eq!(shared.resolve_cache_len(), 1);
        assert_eq!(shared.drop_impl_cache_len(), 2);
        assert_eq!(shared.track_caller_cache_len(), 2);
        let stats = shared.stats();
        assert_eq!(stats.resolve_puts, 1);
        assert_eq!(stats.resolve_hits, 6);
        assert_eq!(stats.resolve_misses, 1);
        assert_eq!(stats.drop_impl_puts, 2);
        assert_eq!(stats.drop_impl_hits, 12);
        assert_eq!(stats.drop_impl_misses, 1);
        assert_eq!(stats.track_caller_puts, 2);
        assert_eq!(stats.track_caller_hits, 12);
        assert_eq!(stats.track_caller_misses, 1);
    }

    #[test]
    fn sharded_crate_and_lang_members_share_canonical_arcs_concurrently() {
        let alloc = blaze_own::testing::heap().shared();
        let shared = SharedLazyFront::new_in(alloc);
        let threads = 8usize;
        let crates = 96usize;
        let arrived = AtomicUsize::new(0);

        thread::scope(|scope| {
            for _ in 0..threads {
                let s = &shared;
                let a = &arrived;
                scope.spawn(move || {
                    a.fetch_add(1, Ordering::AcqRel);
                    while a.load(Ordering::Acquire) < threads {
                        core::hint::spin_loop();
                    }
                    for i in 0..crates {
                        let krate = CrateItemKey(ContentId::of("sharded-members-test", &i.to_le_bytes()));
                        let count = i as u32;
                        let cm = s.put_crate_members(krate, SharedMemberIndex::new_in(count, s.alloc()));
                        assert!(cm.containers == count);
                        let cm_got = s.get_crate_members(krate).expect("crate_members hit");
                        assert!(core::ptr::eq(&*cm, &*cm_got));

                        let lm = s.put_lang_members(krate, SharedMemberIndex::new_in(count + 1000, s.alloc()));
                        assert!(lm.containers == count + 1000);
                        let lm_got = s.get_lang_members(krate).expect("lang_members hit");
                        assert!(core::ptr::eq(&*lm, &*lm_got));
                    }
                });
            }
        });

        let stats = shared.stats();
        assert!(stats.member_index_hits == (threads * crates * 2) as u64);
        assert!(stats.member_index_misses == 0);
    }
}
