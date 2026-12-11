//! Content-Addressed Proven-Impl Cache (`src/cache.rs`).
//!
//! Computes canonical BLAKE3 keys
//! `ProvenImplKey = BLAKE3("blaze-decl-synth-v1" || canonical_spec || target_chip || objective)`
//! mapping directly to verified [`ProvenImplRecord`] entries in a zero-allocation,
//! SoA-split open-addressed table for O(1) lookup on future builds.
//!
//! Pure `#![no_std]`, `#![forbid(unsafe_code)]`, zero heap allocation, zero `as` casts.

use blaze_blake3::Hasher;

use crate::decl::{SpecOnlyFn, hash_spec_canonical};
use crate::rel_plan::{PhysicalPlan, RelQuery, hash_rel_query_canonical};

/// Domain-separation prefix for every content-addressed synthesis key.
pub const CACHE_DOMAIN_TAG: &[u8] = b"blaze-decl-synth-v1";

/// Default slot count for [`ProvenImplCache`].
pub const DEFAULT_CACHE_SLOTS: usize = 64;

/// 256-bit BLAKE3 content-addressed key binding spec contract, target chip, and objective.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct ProvenImplKey(pub [u8; 32]);

impl ProvenImplKey {
    /// Zero sentinel key.
    #[inline]
    pub const fn zero() -> Self {
        Self([0u8; 32])
    }

    /// Computes `BLAKE3("blaze-decl-synth-v1" || 0x00 || canonical_spec || target_chip || objective)`.
    pub fn compute(spec: &SpecOnlyFn) -> Self {
        Self::compute_for_request(spec, None)
    }

    /// Computes a content-addressed key binding `spec` (including `target_chip` and `objective`)
    /// plus an optional canonical [`RelQuery`].
    pub fn compute_for_request(spec: &SpecOnlyFn, rel_query: Option<&RelQuery>) -> Self {
        let mut h = Hasher::new();
        h.update(CACHE_DOMAIN_TAG);
        h.update(&[0u8]);
        hash_spec_canonical(&mut h, spec);
        if let Some(q) = rel_query {
            h.update(&[1u8]);
            hash_rel_query_canonical(&mut h, q);
        } else {
            h.update(&[0u8]);
        }
        Self(h.finalize())
    }

    /// Raw 32-byte BLAKE3 digest.
    #[inline]
    pub const fn as_bytes(&self) -> &[u8; 32] {
        &self.0
    }

    /// Maps the uniform BLAKE3 key prefix to a starting table bucket in `0..capacity`.
    pub fn bucket_index(&self, capacity: usize) -> usize {
        if capacity == 0 {
            return 0;
        }
        let prefix = u64::from_le_bytes([
            self.0[0], self.0[1], self.0[2], self.0[3], self.0[4], self.0[5], self.0[6], self.0[7],
        ]);
        let cap_u64 = u64::try_from(capacity).unwrap_or(u64::MAX);
        usize::try_from(prefix % cap_u64).unwrap_or(0)
    }
}

/// Strategy that produced a verified candidate implementation.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SynthStrategy {
    /// Declarative `Table<T>` relational cost-based physical planner.
    RelationalPlanner,
    /// Built-in enumerative algorithmic skeleton synthesizer.
    Enumerative,
    /// External LLM/oracle synthesis proposal hook verified locally.
    ExternalLlmHook,
}

impl SynthStrategy {
    /// Canonical string identifier.
    #[inline]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::RelationalPlanner => "relational_planner",
            Self::Enumerative => "enumerative",
            Self::ExternalLlmHook => "external_llm_hook",
        }
    }
}

/// Compact analytical silicon cost summary stored inside a [`ProvenImplRecord`].
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct SiliconCostSummary {
    pub cycles_est: u64,
    pub cache_lines: u64,
    pub code_bytes: u32,
    pub simd_lanes: u16,
}

impl SiliconCostSummary {
    /// Zero sentinel cost summary.
    #[inline]
    pub const fn zero() -> Self {
        Self { cycles_est: 0, cache_lines: 0, code_bytes: 0, simd_lanes: 0 }
    }
}

/// Content-addressed record of a synthesized, verified, Lean-proved, and benchmarked implementation.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ProvenImplRecord {
    pub key: ProvenImplKey,
    pub strategy: SynthStrategy,
    pub impl_ir_hash: [u8; 32],
    pub lean_proof_digest: [u8; 32],
    /// Measured/analytical A/B speedup vs baseline in basis points (`+2500` = +25% faster).
    pub bench_speedup_bps: i32,
    pub silicon_cost: SiliconCostSummary,
    pub physical_plan: Option<PhysicalPlan>,
}

impl ProvenImplRecord {
    /// Empty sentinel for zero-allocation SoA table storage.
    #[inline]
    pub const fn sentinel() -> Self {
        Self {
            key: ProvenImplKey::zero(),
            strategy: SynthStrategy::Enumerative,
            impl_ir_hash: [0u8; 32],
            lean_proof_digest: [0u8; 32],
            bench_speedup_bps: 0,
            silicon_cost: SiliconCostSummary::zero(),
            physical_plan: None,
        }
    }
}

/// Errors returned by [`ProvenImplCache`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum CacheError {
    ZeroCapacity,
    CacheFull { capacity: usize },
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum SlotState {
    Empty,
    Occupied,
}

/// Zero-allocation SoA open-addressed table mapping [`ProvenImplKey`] to [`ProvenImplRecord`].
///
/// Achieves expected O(1) lookup under bounded load factor (linear O(N) worst-case when saturated)
/// and maintains clean probe chains via backward-shift deletion (zero tombstones).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ProvenImplCache<const N: usize = DEFAULT_CACHE_SLOTS> {
    states: [SlotState; N],
    keys: [ProvenImplKey; N],
    records: [ProvenImplRecord; N],
    len: usize,
    hits: u64,
    misses: u64,
}

impl<const N: usize> Default for ProvenImplCache<N> {
    #[inline]
    fn default() -> Self {
        Self::new()
    }
}

impl<const N: usize> ProvenImplCache<N> {
    /// Creates an empty content-addressed cache.
    pub const fn new() -> Self {
        Self {
            states: [SlotState::Empty; N],
            keys: [ProvenImplKey::zero(); N],
            records: [ProvenImplRecord::sentinel(); N],
            len: 0,
            hits: 0,
            misses: 0,
        }
    }

    /// Number of live cached proven implementations.
    #[inline]
    pub const fn len(&self) -> usize {
        self.len
    }

    /// True if no records are stored.
    #[inline]
    pub const fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Total slot capacity of the cache.
    #[inline]
    pub const fn capacity(&self) -> usize {
        N
    }

    /// Cumulative O(1) cache hits observed via [`Self::lookup`].
    #[inline]
    pub const fn hits(&self) -> u64 {
        self.hits
    }

    /// Cumulative cache misses observed via [`Self::lookup`].
    #[inline]
    pub const fn misses(&self) -> u64 {
        self.misses
    }

    /// Immutable probe that does not mutate hit/miss statistics.
    pub fn peek(&self, key: ProvenImplKey) -> Option<&ProvenImplRecord> {
        if N == 0 {
            return None;
        }
        let start = key.bucket_index(N);
        for offset in 0..N {
            let slot = (start + offset) % N;
            match self.states[slot] {
                SlotState::Empty => return None,
                SlotState::Occupied => {
                    if self.keys[slot] == key {
                        return Some(&self.records[slot]);
                    }
                }
            }
        }
        None
    }

    /// Expected O(1) lookup by [`ProvenImplKey`], updating hit/miss telemetry.
    pub fn lookup(&mut self, key: ProvenImplKey) -> Option<&ProvenImplRecord> {
        if N == 0 {
            self.misses = self.misses.saturating_add(1);
            return None;
        }
        let start = key.bucket_index(N);
        for offset in 0..N {
            let slot = (start + offset) % N;
            match self.states[slot] {
                SlotState::Empty => {
                    self.misses = self.misses.saturating_add(1);
                    return None;
                }
                SlotState::Occupied => {
                    if self.keys[slot] == key {
                        self.hits = self.hits.saturating_add(1);
                        return Some(&self.records[slot]);
                    }
                }
            }
        }
        self.misses = self.misses.saturating_add(1);
        None
    }

    /// Inserts or updates a [`ProvenImplRecord`] keyed by `record.key`.
    pub fn insert(&mut self, record: ProvenImplRecord) -> Result<(), CacheError> {
        if N == 0 {
            return Err(CacheError::ZeroCapacity);
        }
        let start = record.key.bucket_index(N);

        for offset in 0..N {
            let slot = (start + offset) % N;
            match self.states[slot] {
                SlotState::Occupied => {
                    if self.keys[slot] == record.key {
                        self.records[slot] = record;
                        return Ok(());
                    }
                }
                SlotState::Empty => {
                    self.states[slot] = SlotState::Occupied;
                    self.keys[slot] = record.key;
                    self.records[slot] = record;
                    self.len += 1;
                    return Ok(());
                }
            }
        }

        Err(CacheError::CacheFull { capacity: N })
    }

    /// Removes the entry for `key` using backward-shift deletion (zero tombstones),
    /// returning `true` if it was present.
    pub fn invalidate(&mut self, key: ProvenImplKey) -> bool {
        if N == 0 {
            return false;
        }
        let start = key.bucket_index(N);
        for offset in 0..N {
            let slot = (start + offset) % N;
            match self.states[slot] {
                SlotState::Empty => return false,
                SlotState::Occupied => {
                    if self.keys[slot] == key {
                        let mut hole = slot;
                        let mut curr = (hole + 1) % N;
                        while curr != slot && matches!(self.states[curr], SlotState::Occupied) {
                            let home = self.keys[curr].bucket_index(N);
                            let dist_curr = (curr + N - home) % N;
                            let dist_hole = (hole + N - home) % N;
                            if dist_hole < dist_curr {
                                self.keys[hole] = self.keys[curr];
                                self.records[hole] = self.records[curr];
                                hole = curr;
                            }
                            curr = (curr + 1) % N;
                        }
                        self.states[hole] = SlotState::Empty;
                        self.keys[hole] = ProvenImplKey::zero();
                        self.records[hole] = ProvenImplRecord::sentinel();
                        self.len = self.len.saturating_sub(1);
                        return true;
                    }
                }
            }
        }
        false
    }
}
