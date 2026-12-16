//! PGO site and body weight tables for [`crate::inline::inline_guided`] and [`crate::lto`].
//!
//! Pure sans-IO, `#![forbid(unsafe_code)]`, explicit allocator only.

use core::alloc::Allocator;
use core::fmt;

use blaze_own::Vec as OwnVec;

use crate::{
    Block, Op, View,
    body::BodyId,
    func::BlockKind,
    inline::SiteWeights,
    lto::ModuleBody,
    op::CallKind,
    summary::FnSummary,
};

/// Magic bytes for the persistent cross-run PGO binary record (`BPG1`).
pub const PGO_MAGIC: [u8; 4] = *b"BPG1";
/// Binary schema version of `BPG1` (v3 adds [`BodyIdentity`] rows for 2-tier stale-profile matching).
pub const PGO_VERSION: u32 = 3;
/// Hash domain for sealing and verifying `BPG1` v3 PGO binary records.
const PGO_RECORD_DOMAIN: &str = "blaze v2 lir pgo record 3";
/// Hash domain for deterministic structural CFG shape digests ([`cfg_shape_digest_of`]).
const CFG_SHAPE_DOMAIN: &str = "blaze v2 lir cfg shape 1";

/// Maximum number of top targets retained per indirect/vtable call site (mono/bimorphic PIC).
pub const MAX_INDIRECT_TARGETS: usize = 2;
/// Explicit upper bound on direct call-site entries decoded from one `BPG1` record (Rule 18).
pub const MAX_PGO_SITES: usize = 1 << 20;
/// Explicit upper bound on body weight entries decoded from one `BPG1` record (Rule 18).
pub const MAX_PGO_BODIES: usize = 1 << 20;
/// Explicit upper bound on indirect/vtable call-site entries decoded from one `BPG1` record (Rule 18).
pub const MAX_PGO_INDIRECT_SITES: usize = 1 << 19;
/// Explicit upper bound on body-identity rows decoded from one `BPG1` record (Rule 18).
pub const MAX_PGO_IDENTITIES: usize = 1 << 20;

/// Coarse PGO tier bucket joined into content-addressed JIT/export code keys so hot functions
/// compiled in run N are reused straight from disk in run N+1 without warm-up.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[repr(u8)]
pub enum PgoTier {
    Cold = 0,
    Warm = 1,
    Hot = 2,
}

/// Error returned when decoding a persisted `BPG1` PGO record.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum PgoRecordError {
    TooShort,
    BadMagic,
    BadVersion(u32),
    LimitExceeded,
    LengthMismatch,
    BadDigest,
    MalformedEntry,
}

impl fmt::Display for PgoRecordError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            PgoRecordError::TooShort => write!(f, "PGO record truncated"),
            PgoRecordError::BadMagic => write!(f, "PGO record missing BPG1 magic"),
            PgoRecordError::BadVersion(v) => write!(f, "unsupported PGO record version {v}"),
            PgoRecordError::LimitExceeded => write!(f, "PGO record entry count exceeds safety limit"),
            PgoRecordError::LengthMismatch => write!(f, "PGO record length does not match header counts"),
            PgoRecordError::BadDigest => write!(f, "PGO record BLAKE3 integrity check failed"),
            PgoRecordError::MalformedEntry => write!(f, "PGO record contains malformed entry"),
        }
    }
}

impl core::error::Error for PgoRecordError {}

/// One call-site execution weight observation: instruction `site_inst` inside `caller`.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct SiteEntry {
    pub caller: BodyId,
    pub site_inst: u32,
    pub weight: u64,
}

/// One body-level execution weight observation (for leaf bodies and JIT tier-up ranking).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct BodyWeight {
    pub body: BodyId,
    pub weight: u64,
}

/// Stable symbol and CFG-shape identity associated with one [`BodyId`] for 2-tier Wax/BOLT-style
/// stale-profile matching across source edits.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct BodyIdentity {
    /// Exact body identity (`BodyId`) recorded when the profile was collected.
    pub body: BodyId,
    /// Stable item identity hash (`item_path_hash` / symbol digest) surviving body edits.
    pub item_path_hash: [u8; 32],
    /// Structural CFG shape digest computed by [`cfg_shape_digest_of`].
    pub cfg_shape_digest: [u8; 32],
}

impl BodyIdentity {
    /// Returns `true` iff at least one stale-matching key (`item_path_hash` or `cfg_shape_digest`)
    /// is non-zero.
    #[inline]
    pub fn is_valid(&self) -> bool {
        self.item_path_hash != [0u8; 32] || self.cfg_shape_digest != [0u8; 32]
    }
}

/// Confidence tier assigned by the 2-tier Wax/BOLT-style stale-profile matcher.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[repr(u8)]
pub enum MatchConfidence {
    /// Tier 1: exact `(item_body_digest, cfg_shape_digest)` (or exact `BodyId`) match — 100% weight.
    Exact = 0,
    /// Tier 2a: stale body digest after an edit, matched by stable item identity + exact
    /// `cfg_shape_digest` (or unambiguous unique `cfg_shape_digest`) — decayed weight (default 75%).
    StaleShapeExact = 1,
    /// Tier 2b: stale body digest / CFG shape, matched by stable item/symbol identity alone
    /// with bounded decay (default 50%).
    StaleSymbol = 2,
}

/// Deterministic integer permille confidence-decay policy for 2-tier stale-profile matching.
///
/// - Tier 1 ([`MatchConfidence::Exact`]): `1000‰` (100%).
/// - Tier 2a ([`MatchConfidence::StaleShapeExact`]): `stale_shape_permille` (default `750‰` = 75%).
/// - Tier 2b ([`MatchConfidence::StaleSymbol`]): `stale_symbol_permille` (default `500‰` = 50%).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct StaleMatchPolicy {
    /// Weight multiplier in permille (`0..=1000`) retained on Tier 2a exact-CFG-shape hits.
    pub stale_shape_permille: u32,
    /// Weight multiplier in permille (`0..=1000`) retained on Tier 2b symbol-only hits.
    pub stale_symbol_permille: u32,
    /// When `true`, Tier 2a may match an unambiguous unique `cfg_shape_digest` in the profile
    /// when no prior symbol-to-key mapping is known; ambiguous shapes (2+ bodies) are never
    /// guessed (Rule 3).
    pub allow_unique_shape_fallback: bool,
}

impl StaleMatchPolicy {
    /// Default Wax/BOLT-style confidence decay: 100% exact, 75% stale-shape-exact, 50% stale-symbol.
    pub const DEFAULT: Self = Self {
        stale_shape_permille: 750,
        stale_symbol_permille: 500,
        allow_unique_shape_fallback: true,
    };

    /// Strict exact-only matching (disables Tier 2 stale fallbacks).
    pub const STRICT: Self = Self {
        stale_shape_permille: 0,
        stale_symbol_permille: 0,
        allow_unique_shape_fallback: false,
    };

    /// Permille weight multiplier (`0..=1000`) for `confidence`.
    #[inline]
    pub const fn permille(self, confidence: MatchConfidence) -> u32 {
        match confidence {
            MatchConfidence::Exact => 1_000,
            MatchConfidence::StaleShapeExact => {
                if self.stale_shape_permille > 1_000 {
                    1_000
                } else {
                    self.stale_shape_permille
                }
            }
            MatchConfidence::StaleSymbol => {
                if self.stale_symbol_permille > 1_000 {
                    1_000
                } else {
                    self.stale_symbol_permille
                }
            }
        }
    }

    /// Deterministic integer confidence decay (`weight * permille / 1000`), preserving a minimum
    /// weight of `1` whenever `weight > 0` and `permille > 0`.
    #[inline]
    pub fn decay_weight(self, weight: u64, confidence: MatchConfidence) -> u64 {
        if weight == 0 {
            return 0;
        }
        let pm = self.permille(confidence);
        if pm == 0 {
            return 0;
        }
        if pm >= 1_000 {
            return weight;
        }
        scale_count(weight, u64::from(pm), 1_000).max(1)
    }
}

/// Multiply at full precision. Saturation belongs after division, even for identity decay.
#[inline]
fn scale_count(count: u64, numerator: u64, denominator: u128) -> u64 {
    let scaled = u128::from(count) * u128::from(numerator) / denominator.max(1);
    u64::try_from(scaled).unwrap_or(u64::MAX)
}

impl Default for StaleMatchPolicy {
    #[inline]
    fn default() -> Self {
        Self::DEFAULT
    }
}

/// Causal lookup telemetry for 2-tier stale-profile matching (Rule 23).
#[derive(Clone, Copy, Default, PartialEq, Eq, Hash, Debug)]
pub struct StaleMatchStats {
    /// Tier 1 exact `(item_body_digest, cfg_shape_digest)` (or exact `BodyId`) hits.
    pub exact_hits: u64,
    /// Tier 2a stale hits where body digest changed but `cfg_shape_digest` matched.
    pub stale_shape_hits: u64,
    /// Tier 2b stale hits where only stable item/symbol identity matched.
    pub stale_symbol_hits: u64,
    /// Queries that matched no exact or stale entry.
    pub misses: u64,
}

impl StaleMatchStats {
    pub const ZERO: Self = Self {
        exact_hits: 0,
        stale_shape_hits: 0,
        stale_symbol_hits: 0,
        misses: 0,
    };

    #[inline]
    pub fn record_hit(&mut self, confidence: MatchConfidence) {
        match confidence {
            MatchConfidence::Exact => {
                self.exact_hits = self.exact_hits.saturating_add(1);
            }
            MatchConfidence::StaleShapeExact => {
                self.stale_shape_hits = self.stale_shape_hits.saturating_add(1);
            }
            MatchConfidence::StaleSymbol => {
                self.stale_symbol_hits = self.stale_symbol_hits.saturating_add(1);
            }
        }
    }

    #[inline]
    pub fn record_miss(&mut self) {
        self.misses = self.misses.saturating_add(1);
    }

    #[inline]
    pub const fn total_hits(&self) -> u64 {
        self.exact_hits
            .saturating_add(self.stale_shape_hits)
            .saturating_add(self.stale_symbol_hits)
    }

    #[inline]
    pub const fn total_stale_hits(&self) -> u64 {
        self.stale_shape_hits.saturating_add(self.stale_symbol_hits)
    }

    #[inline]
    pub const fn total_queries(&self) -> u64 {
        self.total_hits().saturating_add(self.misses)
    }

    #[inline]
    pub fn merge(&mut self, other: Self) {
        self.exact_hits = self.exact_hits.saturating_add(other.exact_hits);
        self.stale_shape_hits = self.stale_shape_hits.saturating_add(other.stale_shape_hits);
        self.stale_symbol_hits = self.stale_symbol_hits.saturating_add(other.stale_symbol_hits);
        self.misses = self.misses.saturating_add(other.misses);
    }
}

/// Result of 2-tier stale-profile matching against a [`PgoSiteTable`].
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct PgoBodyMatch {
    /// Historical `BodyId` in the table that matched (`query` body on Tier 1 exact hits).
    pub matched_body: BodyId,
    /// Un-decayed weight stored in the table.
    pub raw_weight: u64,
    /// Effective weight after applying [`StaleMatchPolicy`] confidence decay.
    pub decayed_weight: u64,
    /// Confidence tier that produced this hit.
    pub confidence: MatchConfidence,
}

/// Computes a deterministic, zero-allocation structural CFG shape digest over `view`: hashes
/// block count, per-block [`BlockKind`], terminator opcode, ordered successor topology, and
/// direct/indirect call-site counts while ignoring intra-block constants, arithmetic tweaks, and
/// local edits that leave CFG structure intact.
pub fn cfg_shape_digest_of(view: View<'_>) -> [u8; 32] {
    let mut h = blaze_ids::Hasher::new(CFG_SHAPE_DOMAIN);
    let blocks = view.blocks();
    let blocks_u32 = u32::try_from(blocks).unwrap_or(u32::MAX);
    h.update(&blocks_u32.to_le_bytes());
    for b in 0..blocks {
        let b_u32 = u32::try_from(b).unwrap_or(u32::MAX);
        let block = Block(b_u32);
        let kind_tag: u8 = match view.block_kind(block) {
            BlockKind::Normal => 0,
            BlockKind::Cold => 1,
            BlockKind::Cleanup => 2,
            BlockKind::Catch => 3,
            BlockKind::Terminate => 4,
        };
        let range = view.block(block);
        let term_op: u8 = if range.is_empty() {
            0
        } else {
            view.ops.get(range.end.saturating_sub(1)).copied().unwrap_or(0)
        };
        h.update(&[kind_tag, term_op]);
        let mut direct_calls: u32 = 0;
        let mut indirect_calls: u32 = 0;
        for at in range {
            match view.op(at).call_kind() {
                CallKind::DirectCall | CallKind::DirectInvoke | CallKind::DirectTailCall => {
                    direct_calls = direct_calls.saturating_add(1);
                }
                CallKind::IndirectCall | CallKind::IndirectInvoke | CallKind::IndirectTailCall => {
                    indirect_calls = indirect_calls.saturating_add(1);
                }
                CallKind::None => {}
            }
        }
        h.update(&direct_calls.to_le_bytes());
        h.update(&indirect_calls.to_le_bytes());
        crate::cfg::for_each_succ(&view, b_u32, |succ| {
            h.update(&succ.to_le_bytes());
        });
        h.update(&u32::MAX.to_le_bytes());
    }
    h.finish().0
}

/// One observed concrete callee target `(target, count)` for an indirect / vtable call site.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct IndirectTargetCount {
    pub target: BodyId,
    pub count: u64,
}

impl IndirectTargetCount {
    pub const EMPTY: Self = Self { target: BodyId([0u8; 32]), count: 0 };
}

impl Default for IndirectTargetCount {
    #[inline]
    fn default() -> Self {
        Self::EMPTY
    }
}

/// One indirect-call / vtable-site execution profile observation inside `caller` at `site_inst`:
/// captures up to two hottest targets (`top_targets`) alongside `total_count` so monomorphic
/// (`>= 90%`) and bimorphic (`<= 2` hot targets) PIC devirtualization runs directly from
/// persisted `BPG1` profiles.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct IndirectSiteEntry {
    pub caller: BodyId,
    pub site_inst: u32,
    /// Top-2 observed targets sorted descending by `count` (tie-broken ascending by `target`);
    /// unused slots hold [`IndirectTargetCount::EMPTY`].
    pub top_targets: [IndirectTargetCount; MAX_INDIRECT_TARGETS],
    /// Total dynamic executions observed across all targets at `(caller, site_inst)`.
    pub total_count: u64,
}

impl IndirectSiteEntry {
    /// Constructs a canonicalized monomorphic indirect-call profile entry.
    pub fn monomorphic(
        caller: BodyId,
        site_inst: u32,
        target: BodyId,
        count: u64,
        total_count: u64,
    ) -> Self {
        let mut e = Self {
            caller,
            site_inst,
            top_targets: [
                IndirectTargetCount { target, count },
                IndirectTargetCount::EMPTY,
            ],
            total_count,
        };
        e.normalize();
        e
    }

    /// Constructs a canonicalized bimorphic (`<= 2` targets) indirect-call profile entry.
    pub fn bimorphic(
        caller: BodyId,
        site_inst: u32,
        target0: BodyId,
        count0: u64,
        target1: BodyId,
        count1: u64,
        total_count: u64,
    ) -> Self {
        let mut e = Self {
            caller,
            site_inst,
            top_targets: [
                IndirectTargetCount { target: target0, count: count0 },
                IndirectTargetCount { target: target1, count: count1 },
            ],
            total_count,
        };
        e.normalize();
        e
    }

    /// Canonicalizes `top_targets` (merging duplicates, zeroing unused slots, ordering descending
    /// by `count` with ascending `target` tie-break) and ensures `total_count >= sum(top_targets)`.
    pub fn normalize(&mut self) {
        for slot in &mut self.top_targets {
            if slot.count == 0 {
                *slot = IndirectTargetCount::EMPTY;
            }
        }
        if self.top_targets[0].count > 0
            && self.top_targets[1].count > 0
            && self.top_targets[0].target == self.top_targets[1].target
        {
            self.top_targets[0].count =
                self.top_targets[0].count.saturating_add(self.top_targets[1].count);
            self.top_targets[1] = IndirectTargetCount::EMPTY;
        }
        let a = self.top_targets[0];
        let b = self.top_targets[1];
        let swap = b.count > a.count || (b.count == a.count && b.count > 0 && b.target < a.target);
        if swap {
            self.top_targets.swap(0, 1);
        }
        let first = self.top_targets[0].count;
        let second = self.top_targets[1].count;
        if let Some(sum) = first.checked_add(second) {
            self.total_count = self.total_count.max(sum);
        } else {
            // Two valid portable counters can exceed the BPG1 total. Preserve their
            // ratio within the saturated total, assigning the remainder to the leader.
            let sum = u128::from(first) + u128::from(second);
            let runner_up = scale_count(second, u64::MAX, sum).max(1);
            self.top_targets[0].count = u64::MAX - runner_up;
            self.top_targets[1].count = runner_up;
            self.total_count = u64::MAX;
        }
    }

    /// Returns true iff this entry obeys the canonical on-disk invariants (used to reject corrupt
    /// `BPG1` records without silent repair, Rule 3).
    #[inline]
    pub fn is_canonical(&self) -> bool {
        let t0 = self.top_targets[0];
        let t1 = self.top_targets[1];
        if self.total_count == 0 || t0.count == 0 {
            return false;
        }
        if t1.count == 0 && t1.target != BodyId([0u8; 32]) {
            return false;
        }
        if t1.count > t0.count {
            return false;
        }
        if t1.count > 0 && t0.target == t1.target {
            return false;
        }
        if t1.count == t0.count && t1.target < t0.target {
            return false;
        }
        let Some(sum) = t0.count.checked_add(t1.count) else {
            return false;
        };
        self.total_count >= sum
    }

    /// Integer hit percentage (`0..=100`) of target slot `idx` (`0` or `1`).
    #[inline]
    pub fn hit_percent(&self, idx: usize) -> u8 {
        let Some(slot) = self.top_targets.get(idx) else {
            return 0;
        };
        if self.total_count == 0 || slot.count == 0 {
            return 0;
        }
        let pct = (u128::from(slot.count).saturating_mul(100)) / u128::from(self.total_count);
        u8::try_from(pct.min(100)).unwrap_or(100)
    }

    /// Merges `other` (for the same `(caller, site_inst)`) into `self`, preserving the top 2
    /// hottest targets deterministically.
    pub fn merge_with(&mut self, other: &Self) {
        let mut targets = [
            self.top_targets[0], self.top_targets[1], other.top_targets[0], other.top_targets[1],
        ];
        self.merge_targets(&mut targets, u128::from(self.total_count) + u128::from(other.total_count));
    }

    // Rank once per site. Scaling or discarding any target before gathering all
    // its observations makes the result depend on the order of equal site keys.
    fn merge_targets(&mut self, targets: &mut [IndirectTargetCount], total: u128) {
        targets.sort_unstable_by_key(|t| t.target);
        let mut best = [(0u128, BodyId([0; 32])); MAX_INDIRECT_TARGETS];
        let mut i = 0;
        while i < targets.len() {
            let target = targets[i].target;
            let mut count = 0u128;
            while i < targets.len() && targets[i].target == target {
                count += u128::from(targets[i].count);
                i += 1;
            }
            // Strict comparisons retain ascending BodyId on ties.
            if count > best[0].0 {
                best[1] = best[0];
                best[0] = (count, target);
            } else if count > best[1].0 {
                best[1] = (count, target);
            }
        }
        let total = total.max(best[0].0 + best[1].0);
        self.total_count = u64::try_from(total).unwrap_or(u64::MAX);
        for (slot, (count, target)) in self.top_targets.iter_mut().zip(best) {
            let scaled = if total <= u128::from(u64::MAX) {
                u64::try_from(count).expect("target count bounded by total")
            } else if let Ok(n) = u64::try_from(count) {
                scale_count(n, u64::MAX, total).max(u64::from(n != 0))
            } else {
                // Long division of count * (2^64 - 1) by total. A slice of
                // entries fits in isize bytes, so 3 * total fits in u128.
                let mut quotient = 0u128;
                let mut rem = 0u128;
                for _ in 0..64 {
                    rem = rem * 2 + count;
                    quotient = quotient * 2 + rem / total;
                    rem %= total;
                }
                u64::try_from(quotient).expect("scaled count bounded by u64::MAX")
            };
            *slot = IndirectTargetCount { target, count: scaled };
        }
        if total > u128::from(u64::MAX) && total == best[0].0 + best[1].0 {
            self.top_targets[0].count = u64::MAX - self.top_targets[1].count;
        }
        self.normalize();
    }

    /// Exponentially decays all counts by `decay_num / decay_den`, returning `None` if all
    /// targets decay to `0`.
    pub fn decayed(&self, decay_num: u64, decay_den: u64) -> Option<Self> {
        let den = u128::from(decay_den);
        let mut out = *self;
        for slot in &mut out.top_targets {
            slot.count = scale_count(slot.count, decay_num, den);
            if slot.count == 0 {
                slot.target = BodyId([0u8; 32]);
            }
        }
        out.total_count = scale_count(out.total_count, decay_num, den);
        out.normalize();
        if out.total_count == 0 || out.top_targets[0].count == 0 {
            None
        } else {
            Some(out)
        }
    }
}

/// Sorted, deterministic PGO table driving [`SiteWeights`] (per-call-site inlining), body-level
/// hotness (bottom-up LTO and JIT tier-up planning), and [`crate::lto::IndirectProfiles`]
/// (vtable/indirect-call PIC devirtualization).
pub struct PgoSiteTable<A: Allocator> {
    sites: OwnVec<SiteEntry, A>,
    bodies: OwnVec<BodyWeight, A>,
    indirect_sites: OwnVec<IndirectSiteEntry, A>,
    identities: OwnVec<BodyIdentity, A>,
    default_weight: u64,
    total_site_weight: u64,
    total_body_weight: u64,
}

impl<A: Allocator + Copy> PgoSiteTable<A> {
    /// Builds a sorted, deduplicated PGO table from raw call-site and body weight entries.
    ///
    /// Duplicate `(caller, site_inst)` or `body` entries are summed saturatingly.
    /// `default_weight` is returned by [`SiteWeights::weight`] for call sites not present in
    /// `raw_sites` (pass `1` for partial profiles or `0` when an unsampled site is known cold).
    pub fn new_in(
        raw_sites: &[SiteEntry],
        raw_bodies: &[BodyWeight],
        default_weight: u64,
        alloc: A,
    ) -> PgoSiteTable<A> {
        Self::new_with_identities_in(raw_sites, raw_bodies, &[], &[], default_weight, alloc)
    }

    /// Builds a sorted, deduplicated PGO table including indirect / vtable call-site observations
    /// (`raw_indirect`) for PIC devirtualization.
    pub fn new_with_indirect_in(
        raw_sites: &[SiteEntry],
        raw_bodies: &[BodyWeight],
        raw_indirect: &[IndirectSiteEntry],
        default_weight: u64,
        alloc: A,
    ) -> PgoSiteTable<A> {
        Self::new_with_identities_in(raw_sites, raw_bodies, raw_indirect, &[], default_weight, alloc)
    }

    /// Builds a sorted, deduplicated PGO table including indirect / vtable call-site observations
    /// and [`BodyIdentity`] metadata for persistent 2-tier stale-profile matching across edits.
    pub fn new_with_identities_in(
        raw_sites: &[SiteEntry],
        raw_bodies: &[BodyWeight],
        raw_indirect: &[IndirectSiteEntry],
        raw_identities: &[BodyIdentity],
        default_weight: u64,
        alloc: A,
    ) -> PgoSiteTable<A> {
        let mut sites = OwnVec::with_capacity_in(raw_sites.len(), alloc);
        sites.extend_from_slice(raw_sites);
        sites.sort_unstable_by(|a, b| a.caller.cmp(&b.caller).then_with(|| a.site_inst.cmp(&b.site_inst)));
        // Coalesce duplicate `(caller, site_inst)` keys in-place.
        let mut write = 0usize;
        for read in 0..sites.len() {
            let entry = sites[read];
            if write > 0
                && sites[write - 1].caller == entry.caller
                && sites[write - 1].site_inst == entry.site_inst
            {
                sites[write - 1].weight = sites[write - 1].weight.saturating_add(entry.weight);
            } else {
                sites[write] = entry;
                write += 1;
            }
        }
        sites.truncate(write);

        let mut total_site_weight = 0u64;
        for e in sites.iter() {
            total_site_weight = total_site_weight.saturating_add(e.weight);
        }

        let mut bodies = OwnVec::with_capacity_in(raw_bodies.len(), alloc);
        bodies.extend_from_slice(raw_bodies);
        bodies.sort_unstable_by(|a, b| a.body.cmp(&b.body));
        let mut bwrite = 0usize;
        for read in 0..bodies.len() {
            let entry = bodies[read];
            if bwrite > 0 && bodies[bwrite - 1].body == entry.body {
                bodies[bwrite - 1].weight = bodies[bwrite - 1].weight.saturating_add(entry.weight);
            } else {
                bodies[bwrite] = entry;
                bwrite += 1;
            }
        }
        bodies.truncate(bwrite);

        let mut total_body_weight = 0u64;
        for b in bodies.iter() {
            total_body_weight = total_body_weight.saturating_add(b.weight);
        }

        let mut indirect_sites = OwnVec::with_capacity_in(raw_indirect.len(), alloc);
        for &(mut entry) in raw_indirect {
            entry.normalize();
            if entry.total_count > 0 && entry.top_targets[0].count > 0 {
                indirect_sites.push(entry);
            }
        }
        indirect_sites.sort_unstable_by(|a, b| {
            a.caller.cmp(&b.caller).then_with(|| a.site_inst.cmp(&b.site_inst))
        });
        let mut iwrite = 0usize;
        let mut candidates = OwnVec::<IndirectTargetCount, A>::new_in(alloc);
        let mut read = 0;
        while read < indirect_sites.len() {
            let mut entry = indirect_sites[read];
            let start = read;
            read += 1;
            while read < indirect_sites.len()
                && indirect_sites[read].caller == entry.caller
                && indirect_sites[read].site_inst == entry.site_inst
            {
                read += 1;
            }
            if read - start == 2 {
                entry.merge_with(&indirect_sites[start + 1]);
            } else if read - start > 2 {
                candidates.clear();
                let mut total = 0u128;
                for row in &indirect_sites.as_slice()[start..read] {
                    total += u128::from(row.total_count);
                    candidates.extend_from_slice(&row.top_targets);
                }
                entry.merge_targets(candidates.as_mut_slice(), total);
            }
            indirect_sites[iwrite] = entry;
            iwrite += 1;
        }
        indirect_sites.truncate(iwrite);

        let mut identities = OwnVec::with_capacity_in(raw_identities.len(), alloc);
        for &id in raw_identities {
            if id.is_valid() {
                identities.push(id);
            }
        }
        identities.sort_unstable_by(|a, b| {
            a.body
                .cmp(&b.body)
                .then_with(|| a.item_path_hash.cmp(&b.item_path_hash))
                .then_with(|| a.cfg_shape_digest.cmp(&b.cfg_shape_digest))
        });
        let mut id_write = 0usize;
        for read in 0..identities.len() {
            let entry = identities[read];
            if id_write > 0 && identities[id_write - 1].body == entry.body {
                if identities[id_write - 1].item_path_hash == [0u8; 32]
                    && entry.item_path_hash != [0u8; 32]
                {
                    identities[id_write - 1].item_path_hash = entry.item_path_hash;
                }
                if identities[id_write - 1].cfg_shape_digest == [0u8; 32]
                    && entry.cfg_shape_digest != [0u8; 32]
                {
                    identities[id_write - 1].cfg_shape_digest = entry.cfg_shape_digest;
                }
            } else {
                identities[id_write] = entry;
                id_write += 1;
            }
        }
        identities.truncate(id_write);

        PgoSiteTable {
            sites,
            bodies,
            indirect_sites,
            identities,
            default_weight,
            total_site_weight,
            total_body_weight,
        }
    }

    /// Returns the recorded body-level weight of `body`, falling back to the sum of its call-site
    /// weights if no explicit body weight was supplied.
    pub fn body_weight(&self, body: BodyId) -> u64 {
        if let Ok(idx) = self.bodies.binary_search_by_key(&body, |b| b.body) {
            return self.bodies[idx].weight;
        }
        // Sum recorded call-site weights belonging to `body`.
        let start = self.sites.partition_point(|e| e.caller < body);
        let mut sum = 0u64;
        let mut i = start;
        while i < self.sites.len() && self.sites[i].caller == body {
            sum = sum.saturating_add(self.sites[i].weight);
            i += 1;
        }
        sum
    }

    #[inline]
    pub fn total_site_weight(&self) -> u64 {
        self.total_site_weight
    }

    #[inline]
    pub fn total_body_weight(&self) -> u64 {
        self.total_body_weight
    }

    #[inline]
    pub fn site_entries(&self) -> &[SiteEntry] {
        &self.sites
    }

    #[inline]
    pub fn body_entries(&self) -> &[BodyWeight] {
        &self.bodies
    }

    #[inline]
    pub fn indirect_site_entries(&self) -> &[IndirectSiteEntry] {
        &self.indirect_sites
    }

    #[inline]
    pub fn identity_entries(&self) -> &[BodyIdentity] {
        &self.identities
    }

    /// Looks up the recorded [`BodyIdentity`] metadata for `body`, if present.
    #[inline]
    pub fn identity_of(&self, body: BodyId) -> Option<BodyIdentity> {
        let idx = self.identities.binary_search_by_key(&body, |id| id.body).ok()?;
        self.identities.get(idx).copied()
    }

    /// Deterministic, zero-allocation 2-tier Wax/BOLT-style stale-profile matcher over this
    /// [`PgoSiteTable`]:
    /// - **Tier 1 (`Exact`):** exact `body` lookup -> 100% weight.
    /// - **Tier 2a (`StaleShapeExact`):** matching `(item_path_hash, cfg_shape_digest)` (or
    ///   unambiguous unique `cfg_shape_digest` when `policy.allow_unique_shape_fallback`) -> decayed weight.
    /// - **Tier 2b (`StaleSymbol`):** matching `item_path_hash` alone (either via `identities` or
    ///   a symbol-keyed body entry) -> bounded decay.
    pub fn match_body(
        &self,
        body: BodyId,
        item_path_hash: Option<[u8; 32]>,
        cfg_shape_digest: Option<[u8; 32]>,
        policy: StaleMatchPolicy,
        stats: &mut StaleMatchStats,
    ) -> Option<PgoBodyMatch> {
        // Tier 1: exact `BodyId` ALWAYS wins (O(log N), 100%).
        let exact_w = self.body_weight(body);
        if exact_w > 0 {
            stats.record_hit(MatchConfidence::Exact);
            return Some(PgoBodyMatch {
                matched_body: body,
                raw_weight: exact_w,
                decayed_weight: policy.decay_weight(exact_w, MatchConfidence::Exact),
                confidence: MatchConfidence::Exact,
            });
        }

        let target_sym = item_path_hash.filter(|&s| s != [0u8; 32]);
        let target_cfg = cfg_shape_digest.filter(|&c| c != [0u8; 32]);

        // Tier 2a: stale body digest, exact CFG shape match (default 75% decay).
        if let Some(cfg) = target_cfg.filter(|_| policy.stale_shape_permille > 0) {
            if let Some(sym) = target_sym {
                let mut best: Option<(BodyId, u64)> = None;
                for &id in self.identities.iter() {
                    if id.item_path_hash != sym || id.cfg_shape_digest != cfg {
                        continue;
                    }
                    let w = self.body_weight(id.body);
                    if w == 0 {
                        continue;
                    }
                    let replace = match best {
                        None => true,
                        Some((pb, pw)) => w > pw || (w == pw && id.body < pb),
                    };
                    if replace {
                        best = Some((id.body, w));
                    }
                }
                if let Some((matched_body, raw_weight)) = best {
                    stats.record_hit(MatchConfidence::StaleShapeExact);
                    return Some(PgoBodyMatch {
                        matched_body,
                        raw_weight,
                        decayed_weight: policy
                            .decay_weight(raw_weight, MatchConfidence::StaleShapeExact),
                        confidence: MatchConfidence::StaleShapeExact,
                    });
                }
            }

            if policy.allow_unique_shape_fallback {
                let mut unique: Option<(BodyId, u64)> = None;
                for &id in self.identities.iter() {
                    if id.cfg_shape_digest != cfg {
                        continue;
                    }
                    if id.item_path_hash != [0u8; 32]
                        && target_sym.is_some_and(|sym| id.item_path_hash != sym)
                    {
                        continue;
                    }
                    let w = self.body_weight(id.body);
                    if w == 0 {
                        continue;
                    }
                    if unique.is_some() {
                        unique = None;
                        break;
                    }
                    unique = Some((id.body, w));
                }
                if let Some((matched_body, raw_weight)) = unique {
                    stats.record_hit(MatchConfidence::StaleShapeExact);
                    return Some(PgoBodyMatch {
                        matched_body,
                        raw_weight,
                        decayed_weight: policy
                            .decay_weight(raw_weight, MatchConfidence::StaleShapeExact),
                        confidence: MatchConfidence::StaleShapeExact,
                    });
                }
            }
        }

        // Tier 2b: symbol-only fallback with stronger bounded decay (default 50%).
        if let Some(sym) = target_sym.filter(|_| policy.stale_symbol_permille > 0) {
            let mut best: Option<(BodyId, u64)> = None;
            for &id in self.identities.iter() {
                if id.item_path_hash != sym {
                    continue;
                }
                let w = self.body_weight(id.body);
                if w == 0 {
                    continue;
                }
                let replace = match best {
                    None => true,
                    Some((pb, pw)) => w > pw || (w == pw && id.body < pb),
                };
                if replace {
                    best = Some((id.body, w));
                }
            }
            let sym_body = BodyId(sym);
            if sym_body != body {
                let w = self.body_weight(sym_body);
                if w > 0 {
                    let replace = match best {
                        None => true,
                        Some((pb, pw)) => w > pw || (w == pw && sym_body < pb),
                    };
                    if replace {
                        best = Some((sym_body, w));
                    }
                }
            }
            if let Some((matched_body, raw_weight)) = best {
                stats.record_hit(MatchConfidence::StaleSymbol);
                return Some(PgoBodyMatch {
                    matched_body,
                    raw_weight,
                    decayed_weight: policy.decay_weight(raw_weight, MatchConfidence::StaleSymbol),
                    confidence: MatchConfidence::StaleSymbol,
                });
            }
        }

        stats.record_miss();
        None
    }

    /// Resolves stale profile entries for `current` build functions using 2-tier matching,
    /// producing an updated [`PgoSiteTable`] (retaining untouched entries for bodies not in
    /// `current` and remapping call/indirect sites on `Exact`/`StaleShapeExact` hits with
    /// confidence decay) alongside causal [`StaleMatchStats`] (Rule 23).
    pub fn resolve_for_identities_in(
        &self,
        current: &[BodyIdentity],
        policy: StaleMatchPolicy,
        alloc: A,
    ) -> (PgoSiteTable<A>, StaleMatchStats) {
        let mut stats = StaleMatchStats::ZERO;
        let mut current_bodies = OwnVec::with_capacity_in(current.len(), alloc);
        let mut matched = OwnVec::with_capacity_in(current.len(), alloc);
        let mut old_to_new: OwnVec<(BodyId, BodyId), A> =
            OwnVec::with_capacity_in(current.len(), alloc);

        let mut raw_bodies = OwnVec::with_capacity_in(self.bodies.len().saturating_add(current.len()), alloc);
        let mut raw_sites = OwnVec::with_capacity_in(self.sites.len(), alloc);
        let mut raw_indirect = OwnVec::with_capacity_in(self.indirect_sites.len(), alloc);
        let mut raw_identities =
            OwnVec::with_capacity_in(self.identities.len().saturating_add(current.len()), alloc);

        for &cur in current {
            current_bodies.push(cur.body);
            if cur.is_valid() {
                raw_identities.push(cur);
            }
            let sym = (cur.item_path_hash != [0u8; 32]).then_some(cur.item_path_hash);
            let cfg = (cur.cfg_shape_digest != [0u8; 32]).then_some(cur.cfg_shape_digest);
            let hit = self.match_body(cur.body, sym, cfg, policy, &mut stats);
            if let Some(m) = hit.filter(|m| m.decayed_weight > 0) {
                raw_bodies.push(BodyWeight { body: cur.body, weight: m.decayed_weight });
                matched.push((cur.body, m));
                old_to_new.push((m.matched_body, cur.body));
            }
        }

        current_bodies.sort_unstable();
        current_bodies.dedup();
        old_to_new.sort_unstable_by(|a, b| a.0.cmp(&b.0).then_with(|| a.1.cmp(&b.1)));

        // Remap direct & indirect call sites for matched bodies whose CFG shape stayed identical.
        for &(cur_body, m) in matched.iter() {
            if !matches!(m.confidence, MatchConfidence::Exact | MatchConfidence::StaleShapeExact) {
                continue;
            }
            let s_start = self.sites.partition_point(|e| e.caller < m.matched_body);
            let mut s_i = s_start;
            while s_i < self.sites.len() && self.sites[s_i].caller == m.matched_body {
                let s = self.sites[s_i];
                let w = policy.decay_weight(s.weight, m.confidence);
                if w > 0 {
                    raw_sites.push(SiteEntry { caller: cur_body, site_inst: s.site_inst, weight: w });
                }
                s_i += 1;
            }

            let pm = u64::from(policy.permille(m.confidence));
            for ind in self.indirect_sites_for(m.matched_body) {
                if let Some(mut remapped) = ind.decayed(pm, 1_000) {
                    remapped.caller = cur_body;
                    for slot in remapped.top_targets.iter_mut().filter(|s| s.count > 0) {
                        if let Ok(idx) = old_to_new.binary_search_by_key(&slot.target, |row| row.0) {
                            slot.target = old_to_new[idx].1;
                        }
                    }
                    remapped.normalize();
                    raw_indirect.push(remapped);
                }
            }
        }

        // Retain untouched entries for bodies not overwritten by `current`.
        for &b in self.bodies.iter() {
            if current_bodies.binary_search(&b.body).is_err() {
                raw_bodies.push(b);
            }
        }
        for &s in self.sites.iter() {
            if current_bodies.binary_search(&s.caller).is_err() {
                raw_sites.push(s);
            }
        }
        for &ind in self.indirect_sites.iter() {
            if current_bodies.binary_search(&ind.caller).is_err() {
                raw_indirect.push(ind);
            }
        }
        for &id in self.identities.iter() {
            if current_bodies.binary_search(&id.body).is_err() {
                raw_identities.push(id);
            }
        }

        let table = PgoSiteTable::new_with_identities_in(
            raw_sites.as_slice(),
            raw_bodies.as_slice(),
            raw_indirect.as_slice(),
            raw_identities.as_slice(),
            self.default_weight,
            alloc,
        );
        (table, stats)
    }

    /// Returns the sorted slice of indirect / vtable call-site profiles belonging to `caller`.
    pub fn indirect_sites_for(&self, caller: BodyId) -> &[IndirectSiteEntry] {
        let start = self.indirect_sites.partition_point(|e| e.caller < caller);
        let mut end = start;
        while end < self.indirect_sites.len() && self.indirect_sites[end].caller == caller {
            end += 1;
        }
        &self.indirect_sites[start..end]
    }

    /// Looks up one indirect / vtable call-site observation for `(caller, site_inst)`.
    pub fn indirect_site(&self, caller: BodyId, site_inst: u32) -> Option<&IndirectSiteEntry> {
        let idx = self
            .indirect_sites
            .binary_search_by(|e| e.caller.cmp(&caller).then_with(|| e.site_inst.cmp(&site_inst)))
            .ok()?;
        self.indirect_sites.get(idx)
    }

    /// Coarse PGO tier bucket of `body` (for joining into content-addressed JIT/export code keys).
    pub fn tier_of(&self, body: BodyId) -> PgoTier {
        let w = self.body_weight(body);
        if w == 0 {
            return PgoTier::Cold;
        }
        let denom = self.total_body_weight.max(self.total_site_weight).max(1);
        let ppm = w.saturating_mul(1_000_000) / denom;
        if ppm >= 10_000 || w >= 100 {
            PgoTier::Hot
        } else if ppm >= 1_000 || w >= 10 {
            PgoTier::Warm
        } else {
            PgoTier::Cold
        }
    }

    /// Cold-start static PGO estimator for run #1 (before any runtime profile exists):
    /// assigns higher weights to call sites and bodies with loops, baseline weights to normal
    /// code, and `0` to `#[cold]` bodies and unwind/landing blocks.
    pub fn estimate_static(module: &[ModuleBody<A>], alloc: A) -> PgoSiteTable<A> {
        let mut raw_sites = OwnVec::new_in(alloc);
        let mut raw_bodies = OwnVec::with_capacity_in(module.len(), alloc);
        for mb in module {
            let view = mb.func.view();
            let summary = FnSummary::compute(view, &alloc);
            let is_cold = summary.is_cold;
            let body_w = if is_cold {
                0
            } else if summary.has_loops {
                100
            } else {
                10
            };
            raw_bodies.push(BodyWeight { body: mb.id, weight: body_w });

            let blocks = view.blocks();
            for b in 0..blocks {
                let block = Block(b as u32);
                let kind = view.block_kind(block);
                let site_w = if is_cold || kind != BlockKind::Normal {
                    0
                } else if summary.has_loops {
                    100
                } else {
                    10
                };
                for at in view.block(block) {
                    if view.op(at) == Op::Call {
                        raw_sites.push(SiteEntry {
                            caller: mb.id,
                            site_inst: at as u32,
                            weight: site_w,
                        });
                    }
                }
            }
        }
        PgoSiteTable::new_in(&raw_sites, &raw_bodies, 1, alloc)
    }

    /// Parallel [`Self::estimate_static`]: computes per-body summaries and call-site weights
    /// across `runner` and merges deterministically into a byte-identical [`PgoSiteTable`] (Rule 25).
    pub fn estimate_static_par<R: crate::lto::LtoRunner>(
        module: &[ModuleBody<blaze_own::SharedAlloc<'static>>],
        alloc: blaze_own::SharedAlloc<'static>,
        runner: &R,
    ) -> Result<PgoSiteTable<blaze_own::SharedAlloc<'static>>, crate::simplify::SimplifyError> {
        let per_body = runner.par_map(module.len(), alloc, |idx, scratch| {
            let mb = &module[idx];
            let view = mb.func.view();
            let summary = FnSummary::compute(view, &scratch);
            let is_cold = summary.is_cold;
            let body_w = if is_cold {
                0
            } else if summary.has_loops {
                100
            } else {
                10
            };
            let body_entry = BodyWeight { body: mb.id, weight: body_w };
            let mut sites = OwnVec::new_in(alloc);
            let blocks = view.blocks();
            for b in 0..blocks {
                let block = Block(b as u32);
                let kind = view.block_kind(block);
                let site_w = if is_cold || kind != BlockKind::Normal {
                    0
                } else if summary.has_loops {
                    100
                } else {
                    10
                };
                for at in view.block(block) {
                    if view.op(at) == Op::Call {
                        sites.push(SiteEntry {
                            caller: mb.id,
                            site_inst: at as u32,
                            weight: site_w,
                        });
                    }
                }
            }
            (body_entry, sites)
        })?;
        let mut total_sites = 0usize;
        for (_, sites) in per_body.iter() {
            total_sites = total_sites.saturating_add(sites.len());
        }
        let mut raw_sites = OwnVec::with_capacity_in(total_sites, alloc);
        let mut raw_bodies = OwnVec::with_capacity_in(module.len(), alloc);
        for (body_entry, sites) in per_body {
            raw_bodies.push(body_entry);
            raw_sites.extend_from_slice(sites.as_slice());
        }
        Ok(PgoSiteTable::new_in(&raw_sites, &raw_bodies, 1, alloc))
    }

    /// Cross-run exponential moving decay merge: `new_w = old_w * decay_num / decay_den + fresh_w`.
    /// Entries whose combined weight decays to `0` are dropped, keeping the persisted table compact.
    pub fn merge_decayed(
        &self,
        fresh: &PgoSiteTable<A>,
        decay_num: u64,
        decay_den: u64,
        alloc: A,
    ) -> PgoSiteTable<A> {
        let den = u128::from(decay_den);
        let mut merged_sites = OwnVec::with_capacity_in(self.sites.len() + fresh.sites.len(), alloc);
        for s in self.sites.iter() {
            let decayed = scale_count(s.weight, decay_num, den);
            if decayed > 0 {
                merged_sites.push(SiteEntry { caller: s.caller, site_inst: s.site_inst, weight: decayed });
            }
        }
        merged_sites.extend_from_slice(&fresh.sites);

        let mut merged_bodies = OwnVec::with_capacity_in(self.bodies.len() + fresh.bodies.len(), alloc);
        for b in self.bodies.iter() {
            let decayed = scale_count(b.weight, decay_num, den);
            if decayed > 0 {
                merged_bodies.push(BodyWeight { body: b.body, weight: decayed });
            }
        }
        merged_bodies.extend_from_slice(&fresh.bodies);

        let mut merged_indirect =
            OwnVec::with_capacity_in(self.indirect_sites.len() + fresh.indirect_sites.len(), alloc);
        for ind in self.indirect_sites.iter() {
            if let Some(decayed) = ind.decayed(decay_num, decay_den) {
                merged_indirect.push(decayed);
            }
        }
        merged_indirect.extend_from_slice(&fresh.indirect_sites);

        let mut merged_identities =
            OwnVec::with_capacity_in(self.identities.len() + fresh.identities.len(), alloc);
        merged_identities.extend_from_slice(&fresh.identities);
        for &id in self.identities.iter() {
            if fresh.identity_of(id.body).is_none() {
                merged_identities.push(id);
            }
        }

        PgoSiteTable::new_with_identities_in(
            &merged_sites,
            &merged_bodies,
            &merged_indirect,
            &merged_identities,
            fresh.default_weight,
            alloc,
        )
    }

    /// Encodes this table into a deterministic, reboot-persistent `BPG1` v3 binary record sealed
    /// with a 32-byte BLAKE3 integrity digest (shared across runs, worktrees, and `blaze export`).
    pub fn encode(&self, alloc: A) -> OwnVec<u8, A> {
        const HEADER_BYTES: usize = 32; // magic(4) + version(4) + default_weight(8) + nsites(4) + nbodies(4) + nindirect(4) + nidentities(4)
        const SITE_BYTES: usize = 44; // BodyId(32) + site_inst(4) + weight(8)
        const BODY_BYTES: usize = 40; // BodyId(32) + weight(8)
        const INDIRECT_BYTES: usize = 124; // caller(32) + site_inst(4) + 2*(target(32) + count(8)) + total_count(8)
        const IDENTITY_BYTES: usize = 96; // body(32) + item_path_hash(32) + cfg_shape_digest(32)
        const TRAILER_BYTES: usize = 32;

        let total = HEADER_BYTES
            + self.sites.len() * SITE_BYTES
            + self.bodies.len() * BODY_BYTES
            + self.indirect_sites.len() * INDIRECT_BYTES
            + self.identities.len() * IDENTITY_BYTES
            + TRAILER_BYTES;
        let mut out = OwnVec::with_capacity_in(total, alloc);
        out.extend_from_slice(&PGO_MAGIC);
        out.extend_from_slice(&PGO_VERSION.to_le_bytes());
        out.extend_from_slice(&self.default_weight.to_le_bytes());
        out.extend_from_slice(&u32::try_from(self.sites.len()).unwrap_or(u32::MAX).to_le_bytes());
        out.extend_from_slice(&u32::try_from(self.bodies.len()).unwrap_or(u32::MAX).to_le_bytes());
        out.extend_from_slice(
            &u32::try_from(self.indirect_sites.len()).unwrap_or(u32::MAX).to_le_bytes(),
        );
        out.extend_from_slice(
            &u32::try_from(self.identities.len()).unwrap_or(u32::MAX).to_le_bytes(),
        );
        for s in self.sites.iter() {
            out.extend_from_slice(&s.caller.0);
            out.extend_from_slice(&s.site_inst.to_le_bytes());
            out.extend_from_slice(&s.weight.to_le_bytes());
        }
        for b in self.bodies.iter() {
            out.extend_from_slice(&b.body.0);
            out.extend_from_slice(&b.weight.to_le_bytes());
        }
        for ind in self.indirect_sites.iter() {
            out.extend_from_slice(&ind.caller.0);
            out.extend_from_slice(&ind.site_inst.to_le_bytes());
            for t in ind.top_targets.iter() {
                out.extend_from_slice(&t.target.0);
                out.extend_from_slice(&t.count.to_le_bytes());
            }
            out.extend_from_slice(&ind.total_count.to_le_bytes());
        }
        for id in self.identities.iter() {
            out.extend_from_slice(&id.body.0);
            out.extend_from_slice(&id.item_path_hash);
            out.extend_from_slice(&id.cfg_shape_digest);
        }
        let mut hasher = blaze_ids::Hasher::new(PGO_RECORD_DOMAIN);
        hasher.update(&out);
        let digest = hasher.finish().0;
        out.extend_from_slice(&digest);
        out
    }

    /// Decodes and verifies a persisted `BPG1` v3 PGO record, checking magic, version, explicit
    /// entry caps (Rule 18), exact length, BLAKE3 integrity digest, `IndirectSiteEntry`, and
    /// `BodyIdentity` invariants (Rule 3) before trusting any bytes.
    pub fn decode(bytes: &[u8], alloc: A) -> Result<PgoSiteTable<A>, PgoRecordError> {
        const HEADER: usize = 32;
        const SITE_BYTES: usize = 44;
        const BODY_BYTES: usize = 40;
        const INDIRECT_BYTES: usize = 124;
        const IDENTITY_BYTES: usize = 96;
        const TRAILER: usize = 32;

        if bytes.len() < HEADER + TRAILER {
            return Err(PgoRecordError::TooShort);
        }
        if bytes[0..4] != PGO_MAGIC {
            return Err(PgoRecordError::BadMagic);
        }
        let version = u32::from_le_bytes([bytes[4], bytes[5], bytes[6], bytes[7]]);
        if version != PGO_VERSION {
            return Err(PgoRecordError::BadVersion(version));
        }
        let default_weight = u64::from_le_bytes([
            bytes[8], bytes[9], bytes[10], bytes[11], bytes[12], bytes[13], bytes[14], bytes[15],
        ]);
        let nsites = usize::try_from(u32::from_le_bytes([bytes[16], bytes[17], bytes[18], bytes[19]]))
            .map_err(|_| PgoRecordError::LimitExceeded)?;
        let nbodies = usize::try_from(u32::from_le_bytes([bytes[20], bytes[21], bytes[22], bytes[23]]))
            .map_err(|_| PgoRecordError::LimitExceeded)?;
        let nindirect = usize::try_from(u32::from_le_bytes([bytes[24], bytes[25], bytes[26], bytes[27]]))
            .map_err(|_| PgoRecordError::LimitExceeded)?;
        let nidentities = usize::try_from(u32::from_le_bytes([bytes[28], bytes[29], bytes[30], bytes[31]]))
            .map_err(|_| PgoRecordError::LimitExceeded)?;
        if nsites > MAX_PGO_SITES
            || nbodies > MAX_PGO_BODIES
            || nindirect > MAX_PGO_INDIRECT_SITES
            || nidentities > MAX_PGO_IDENTITIES
        {
            return Err(PgoRecordError::LimitExceeded);
        }
        let site_bytes = nsites.checked_mul(SITE_BYTES).ok_or(PgoRecordError::LengthMismatch)?;
        let body_bytes = nbodies.checked_mul(BODY_BYTES).ok_or(PgoRecordError::LengthMismatch)?;
        let indirect_bytes =
            nindirect.checked_mul(INDIRECT_BYTES).ok_or(PgoRecordError::LengthMismatch)?;
        let identity_bytes =
            nidentities.checked_mul(IDENTITY_BYTES).ok_or(PgoRecordError::LengthMismatch)?;
        let expected = HEADER
            .checked_add(site_bytes)
            .and_then(|n| n.checked_add(body_bytes))
            .and_then(|n| n.checked_add(indirect_bytes))
            .and_then(|n| n.checked_add(identity_bytes))
            .and_then(|n| n.checked_add(TRAILER))
            .ok_or(PgoRecordError::LengthMismatch)?;
        if bytes.len() != expected {
            return Err(PgoRecordError::LengthMismatch);
        }
        let payload = &bytes[..bytes.len() - TRAILER];
        let mut hasher = blaze_ids::Hasher::new(PGO_RECORD_DOMAIN);
        hasher.update(payload);
        if hasher.finish().0 != bytes[bytes.len() - TRAILER..] {
            return Err(PgoRecordError::BadDigest);
        }

        let mut cur = HEADER;
        let mut raw_sites = OwnVec::with_capacity_in(nsites, alloc);
        for _ in 0..nsites {
            let mut caller = [0u8; 32];
            caller.copy_from_slice(&bytes[cur..cur + 32]);
            cur += 32;
            let site_inst = u32::from_le_bytes([bytes[cur], bytes[cur + 1], bytes[cur + 2], bytes[cur + 3]]);
            cur += 4;
            let weight = u64::from_le_bytes([
                bytes[cur], bytes[cur + 1], bytes[cur + 2], bytes[cur + 3],
                bytes[cur + 4], bytes[cur + 5], bytes[cur + 6], bytes[cur + 7],
            ]);
            cur += 8;
            raw_sites.push(SiteEntry { caller: BodyId(caller), site_inst, weight });
        }
        let mut raw_bodies = OwnVec::with_capacity_in(nbodies, alloc);
        for _ in 0..nbodies {
            let mut body = [0u8; 32];
            body.copy_from_slice(&bytes[cur..cur + 32]);
            cur += 32;
            let weight = u64::from_le_bytes([
                bytes[cur], bytes[cur + 1], bytes[cur + 2], bytes[cur + 3],
                bytes[cur + 4], bytes[cur + 5], bytes[cur + 6], bytes[cur + 7],
            ]);
            cur += 8;
            raw_bodies.push(BodyWeight { body: BodyId(body), weight });
        }
        let mut raw_indirect = OwnVec::with_capacity_in(nindirect, alloc);
        for _ in 0..nindirect {
            let mut caller = [0u8; 32];
            caller.copy_from_slice(&bytes[cur..cur + 32]);
            cur += 32;
            let site_inst = u32::from_le_bytes([bytes[cur], bytes[cur + 1], bytes[cur + 2], bytes[cur + 3]]);
            cur += 4;
            let mut top_targets = [IndirectTargetCount::EMPTY; MAX_INDIRECT_TARGETS];
            for slot in &mut top_targets {
                let mut target = [0u8; 32];
                target.copy_from_slice(&bytes[cur..cur + 32]);
                cur += 32;
                let count = u64::from_le_bytes([
                    bytes[cur], bytes[cur + 1], bytes[cur + 2], bytes[cur + 3],
                    bytes[cur + 4], bytes[cur + 5], bytes[cur + 6], bytes[cur + 7],
                ]);
                cur += 8;
                *slot = IndirectTargetCount { target: BodyId(target), count };
            }
            let total_count = u64::from_le_bytes([
                bytes[cur], bytes[cur + 1], bytes[cur + 2], bytes[cur + 3],
                bytes[cur + 4], bytes[cur + 5], bytes[cur + 6], bytes[cur + 7],
            ]);
            cur += 8;
            let entry = IndirectSiteEntry {
                caller: BodyId(caller),
                site_inst,
                top_targets,
                total_count,
            };
            if !entry.is_canonical() {
                return Err(PgoRecordError::MalformedEntry);
            }
            raw_indirect.push(entry);
        }
        let mut raw_identities = OwnVec::with_capacity_in(nidentities, alloc);
        for _ in 0..nidentities {
            let mut body = [0u8; 32];
            body.copy_from_slice(&bytes[cur..cur + 32]);
            cur += 32;
            let mut item_path_hash = [0u8; 32];
            item_path_hash.copy_from_slice(&bytes[cur..cur + 32]);
            cur += 32;
            let mut cfg_shape_digest = [0u8; 32];
            cfg_shape_digest.copy_from_slice(&bytes[cur..cur + 32]);
            cur += 32;
            let identity = BodyIdentity {
                body: BodyId(body),
                item_path_hash,
                cfg_shape_digest,
            };
            if !identity.is_valid() {
                return Err(PgoRecordError::MalformedEntry);
            }
            raw_identities.push(identity);
        }
        Ok(PgoSiteTable::new_with_identities_in(
            &raw_sites,
            &raw_bodies,
            &raw_indirect,
            &raw_identities,
            default_weight,
            alloc,
        ))
    }
}

impl<A: Allocator> SiteWeights for PgoSiteTable<A> {
    #[inline]
    fn weight(&self, caller: BodyId, site_inst: u32) -> u64 {
        match self.sites.binary_search_by(|e| e.caller.cmp(&caller).then_with(|| e.site_inst.cmp(&site_inst))) {
            Ok(idx) => self.sites[idx].weight,
            Err(_) => self.default_weight,
        }
    }
}

impl<A: Allocator + Copy> crate::lto::IndirectProfiles for PgoSiteTable<A> {
    #[inline]
    fn indirect_sites(&self, body: BodyId) -> &[IndirectSiteEntry] {
        self.indirect_sites_for(body)
    }
}

#[cfg(test)]
mod tests {
    use blaze_own::testing::TestHeap;

    use super::*;
    use crate::builder::{Param, Variadic};
    use crate::func::Conv;
    use crate::{Builder, Flags, Full, IntCond, Ty};

    fn make_straight_fn(const_val: u128) -> crate::Func<TestHeap> {
        let mut b = Builder::<_, Full>::new_in(64, TestHeap);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let x = b.param(Ty::I64);
        let k = b.iconst(Ty::I64, const_val);
        let y = b.binary(Op::Add, Flags::NONE, x, k);
        b.ret(&[y]);
        b.finish_checked().expect("valid straight fn")
    }

    fn make_branch_fn(const_val: u128) -> crate::Func<TestHeap> {
        let mut b = Builder::<_, Full>::new_in(64, TestHeap);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        let then_blk = b.create_block(BlockKind::Normal);
        let else_blk = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let x = b.param(Ty::I64);
        let zero = b.iconst(Ty::I64, 0);
        let cond = b.icmp(IntCond::Eq, x, zero);
        b.br(Flags::NONE, cond, (then_blk, &[]), (else_blk, &[]));
        b.begin(then_blk);
        let k = b.iconst(Ty::I64, const_val);
        b.ret(&[k]);
        b.begin(else_blk);
        b.ret(&[x]);
        b.finish_checked().expect("valid branch fn")
    }

    #[test]
    fn cfg_shape_digest_survives_body_edit_and_changes_on_cfg_edit() {
        let v1 = make_straight_fn(1);
        let v2 = make_straight_fn(42);
        let branched = make_branch_fn(1);

        let shape_v1 = cfg_shape_digest_of(v1.view());
        let shape_v2 = cfg_shape_digest_of(v2.view());
        let shape_br = cfg_shape_digest_of(branched.view());

        assert_eq!(shape_v1, shape_v2, "1-line constant edit must preserve CFG shape digest");
        assert_ne!(shape_v1, shape_br, "adding a branch must change CFG shape digest");
    }

    #[test]
    fn pgo_site_table_two_tier_stale_matching_decay_and_exact_precedence() {
        let foo_v1 = BodyId([0x01; 32]);
        let foo_v2 = BodyId([0x11; 32]);
        let bar_stale = BodyId([0x02; 32]);
        let bar_exact = BodyId([0x22; 32]);
        let baz_v1 = BodyId([0x03; 32]);
        let baz_v2 = BodyId([0x33; 32]);
        let untouched = BodyId([0x77; 32]);

        let sym_foo = [0xA1; 32];
        let sym_bar = [0xB2; 32];
        let sym_baz = [0xC3; 32];
        let shape_foo = [0x51; 32];
        let shape_bar = [0x52; 32];
        let shape_baz_old = [0x53; 32];
        let shape_baz_new = [0x54; 32];

        let table = PgoSiteTable::new_with_identities_in(
            &[SiteEntry { caller: foo_v1, site_inst: 4, weight: 800 }],
            &[
                BodyWeight { body: foo_v1, weight: 1000 },
                BodyWeight { body: bar_stale, weight: 5000 },
                BodyWeight { body: bar_exact, weight: 300 },
                BodyWeight { body: baz_v1, weight: 600 },
                BodyWeight { body: untouched, weight: 900 },
            ],
            &[IndirectSiteEntry::monomorphic(foo_v1, 9, bar_exact, 400, 400)],
            &[
                BodyIdentity {
                    body: foo_v1,
                    item_path_hash: sym_foo,
                    cfg_shape_digest: shape_foo,
                },
                BodyIdentity {
                    body: bar_stale,
                    item_path_hash: sym_bar,
                    cfg_shape_digest: shape_bar,
                },
                BodyIdentity {
                    body: bar_exact,
                    item_path_hash: sym_bar,
                    cfg_shape_digest: shape_bar,
                },
                BodyIdentity {
                    body: baz_v1,
                    item_path_hash: sym_baz,
                    cfg_shape_digest: shape_baz_old,
                },
            ],
            1,
            TestHeap,
        );

        // Encode -> decode round-trip preserves BodyIdentity metadata across restarts.
        let encoded = table.encode(TestHeap);
        let decoded = PgoSiteTable::decode(encoded.as_slice(), TestHeap).expect("decode v3 BPG1");
        assert_eq!(decoded.identity_entries().len(), 4);
        assert_eq!(decoded.identity_of(foo_v1).map(|i| i.cfg_shape_digest), Some(shape_foo));

        let (resolved, stats) = decoded.resolve_for_identities_in(
            &[
                // 1-line edit: BodyId changed, (sym_foo, shape_foo) preserved -> StaleShapeExact (75%).
                BodyIdentity {
                    body: foo_v2,
                    item_path_hash: sym_foo,
                    cfg_shape_digest: shape_foo,
                },
                // Exact match: MUST win over 5000-weight bar_stale at 100% (300).
                BodyIdentity {
                    body: bar_exact,
                    item_path_hash: sym_bar,
                    cfg_shape_digest: shape_bar,
                },
                // CFG edited: BodyId + shape changed, sym_baz preserved -> StaleSymbol (50%).
                BodyIdentity {
                    body: baz_v2,
                    item_path_hash: sym_baz,
                    cfg_shape_digest: shape_baz_new,
                },
                // Brand new unknown function -> Miss.
                BodyIdentity {
                    body: BodyId([0x99; 32]),
                    item_path_hash: [0xEE; 32],
                    cfg_shape_digest: [0xFF; 32],
                },
            ],
            StaleMatchPolicy::DEFAULT,
            TestHeap,
        );

        assert_eq!(stats.exact_hits, 1);
        assert_eq!(stats.stale_shape_hits, 1);
        assert_eq!(stats.stale_symbol_hits, 1);
        assert_eq!(stats.misses, 1);

        assert_eq!(resolved.body_weight(foo_v2), 750, "75% of 1000");
        assert_eq!(resolved.body_weight(bar_exact), 300, "exact match must win over hotter stale");
        assert_eq!(resolved.body_weight(baz_v2), 300, "50% of 600");
        assert_eq!(resolved.body_weight(untouched), 900, "untouched bodies must be preserved");
        assert_eq!(SiteWeights::weight(&resolved, foo_v2, 4), 600, "direct site decays 75% of 800");
        assert_eq!(
            resolved.indirect_site(foo_v2, 9).map(|e| e.total_count),
            Some(300),
            "indirect site decays 75% of 400"
        );
    }

    #[test]
    fn rank_indirect_targets_before_scaling_the_whole_site() {
        let caller = BodyId([1; 32]);
        let row = |id| IndirectSiteEntry::monomorphic(caller, 2, BodyId([id; 32]), u64::MAX, u64::MAX);
        let mut rows = [row(4), row(3), row(2), row(4)];
        let table = PgoSiteTable::new_with_indirect_in(&[], &[], &rows, 0, TestHeap);
        let entry = table.indirect_site(caller, 2).expect("merged site");
        assert!(entry.is_canonical());
        assert_eq!(entry.top_targets[0], IndirectTargetCount { target: BodyId([4; 32]), count: u64::MAX / 2 });
        assert_eq!(entry.top_targets[1], IndirectTargetCount { target: BodyId([2; 32]), count: u64::MAX / 4 });
        rows.rotate_left(1);
        let rotated = PgoSiteTable::new_with_indirect_in(&[], &[], &rows, 0, TestHeap);
        assert_eq!(rotated.indirect_site_entries(), table.indirect_site_entries());
    }

    #[test]
    fn full_width_counts_survive_merge_identity_decay_and_wire_round_trip() {
        let caller = BodyId([1; 32]);
        let table = PgoSiteTable::new_with_indirect_in(
            &[SiteEntry { caller, site_inst: 1, weight: u64::MAX }],
            &[BodyWeight { body: caller, weight: u64::MAX }],
            &[
                IndirectSiteEntry::monomorphic(caller, 2, BodyId([2; 32]), u64::MAX, u64::MAX),
                IndirectSiteEntry::monomorphic(caller, 2, BodyId([3; 32]), u64::MAX, u64::MAX),
            ],
            0,
            TestHeap,
        );
        let merged = table.indirect_site(caller, 2).expect("merged indirect site");
        assert!(merged.is_canonical());
        assert_eq!(merged.top_targets[1].count, u64::MAX / 2);
        assert_eq!(merged.top_targets[0].count, u64::MAX / 2 + 1);
        let empty = PgoSiteTable::new_in(&[], &[], 0, TestHeap);
        let decayed = table.merge_decayed(&empty, 1_000, 1_000, TestHeap);
        let bytes = decayed.encode(TestHeap);
        let decoded = PgoSiteTable::decode(&bytes, TestHeap).expect("canonical BPG1");
        assert_eq!(decoded.indirect_site_entries(), table.indirect_site_entries());
        assert_eq!(decoded.site_entries(), table.site_entries());
        assert_eq!(decoded.body_entries(), table.body_entries());
    }

    #[test]
    fn bpg1_v3_refuses_corrupt_and_invalid_bytes_loudly() {
        let foo = BodyId([0x0A; 32]);
        let table = PgoSiteTable::new_with_identities_in(
            &[],
            &[BodyWeight { body: foo, weight: 500 }],
            &[],
            &[BodyIdentity {
                body: foo,
                item_path_hash: [0x11; 32],
                cfg_shape_digest: [0x22; 32],
            }],
            1,
            TestHeap,
        );
        let encoded = table.encode(TestHeap);

        let copy_bytes = |src: &[u8]| -> OwnVec<u8, TestHeap> {
            let mut v = OwnVec::with_capacity_in(src.len(), TestHeap);
            v.extend_from_slice(src);
            v
        };

        // 1. TooShort
        assert_eq!(PgoSiteTable::decode(&[0u8; 8], TestHeap).err(), Some(PgoRecordError::TooShort));

        // 2. BadMagic
        let mut bad_magic = copy_bytes(encoded.as_slice());
        bad_magic[0] = b'X';
        assert_eq!(
            PgoSiteTable::decode(bad_magic.as_slice(), TestHeap).err(),
            Some(PgoRecordError::BadMagic)
        );

        // 3. BadVersion
        let mut bad_ver = copy_bytes(encoded.as_slice());
        bad_ver[4..8].copy_from_slice(&2u32.to_le_bytes());
        assert_eq!(
            PgoSiteTable::decode(bad_ver.as_slice(), TestHeap).err(),
            Some(PgoRecordError::BadVersion(2))
        );

        // 4. LengthMismatch
        let truncated = &encoded.as_slice()[..encoded.len() - 1];
        assert_eq!(
            PgoSiteTable::decode(truncated, TestHeap).err(),
            Some(PgoRecordError::LengthMismatch)
        );

        // 5. BadDigest
        let mut bad_digest = copy_bytes(encoded.as_slice());
        let last = bad_digest.len() - 1;
        bad_digest[last] ^= 0xFF;
        assert_eq!(
            PgoSiteTable::decode(bad_digest.as_slice(), TestHeap).err(),
            Some(PgoRecordError::BadDigest)
        );

        // 6. MalformedEntry: all-zero BodyIdentity with re-sealed valid BLAKE3 digest MUST fail!
        let mut bad_id = copy_bytes(encoded.as_slice());
        let id_start = 32 + 40; // header(32) + 1 body(40)
        for b in &mut bad_id[id_start + 32..id_start + 96] {
            *b = 0;
        }
        let payload_len = bad_id.len() - 32;
        let mut h = blaze_ids::Hasher::new(PGO_RECORD_DOMAIN);
        h.update(&bad_id[..payload_len]);
        let digest = h.finish().0;
        bad_id[payload_len..].copy_from_slice(&digest);
        assert_eq!(
            PgoSiteTable::decode(bad_id.as_slice(), TestHeap).err(),
            Some(PgoRecordError::MalformedEntry)
        );
    }
}
