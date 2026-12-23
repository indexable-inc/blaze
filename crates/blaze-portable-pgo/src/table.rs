//! Local profile tables shared by portable projection and the compiler.

use core::alloc::Allocator;
use core::fmt;

use blaze_own::cap::Vec;
use blaze_own::{Alloc, AllocFailure, DropWith, Erased, LinearGuard, SharedAlloc, Vec as OwnVec};

use crate::{PortableBodyKey, ProjectedPortableWeights, StaleBodyQuery};

/// Opaque identity of a function in the current build.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct BodyId(pub [u8; 32]);

/// Magic bytes for the persistent cross-run PGO binary record (`BPG1`).
pub const PGO_MAGIC: [u8; 4] = *b"BPG1";
/// Binary schema version of `BPG1` (v3 adds [`BodyIdentity`] rows for 2-tier stale-profile matching).
pub const PGO_VERSION: u32 = 3;
/// Hash domain for sealing and verifying `BPG1` v3 PGO binary records.
const PGO_RECORD_DOMAIN: &str = "blaze v2 lir pgo record 3";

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

impl PgoTier {
    pub(crate) fn classify(weight: u64, total: u64) -> Self {
        // 1% and 0.1% respectively. The absolute thresholds bound each product.
        let total = total.max(1);
        if weight >= 100 || weight.strict_mul(100) >= total {
            Self::Hot
        } else if weight >= 10 || weight.strict_mul(1_000) >= total {
            Self::Warm
        } else {
            Self::Cold
        }
    }
}

/// Error returned when decoding a persisted `BPG1` PGO record.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum PgoRecordError {
    TooShort,
    BadMagic,
    BadVersion(u32),
    LimitExceeded,
    Allocation(AllocFailure),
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
            PgoRecordError::Allocation(cause) => write!(f, "PGO record allocation failed for {cause}"),
            PgoRecordError::LengthMismatch => write!(f, "PGO record length does not match header counts"),
            PgoRecordError::BadDigest => write!(f, "PGO record BLAKE3 integrity check failed"),
            PgoRecordError::MalformedEntry => write!(f, "PGO record contains malformed entry"),
        }
    }
}

impl core::error::Error for PgoRecordError {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        if let Self::Allocation(cause) = self {
            return Some(cause);
        }
        None
    }
}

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
    /// Structural CFG shape digest computed by `blaze_lir::pgo::cfg_shape_digest_of`.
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
    let scaled = u128::from(count).strict_mul(u128::from(numerator)).strict_div(denominator.max(1));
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
    // An unresolved target still contributes executions to the denominator.
    // Only the projection scratch rows may have no known target.
    fn projected(caller: BodyId, site_inst: u32, target: Option<BodyId>, count: u64) -> Self {
        let slot = target.map_or(IndirectTargetCount::EMPTY, |target| IndirectTargetCount {
            target,
            count,
        });
        Self {
            caller,
            site_inst,
            top_targets: [slot, IndirectTargetCount::EMPTY],
            total_count: count,
        }
    }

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
        let [a, b] = &mut self.top_targets;
        if a.count > 0 && b.count > 0 && a.target == b.target {
            a.count = a.count.saturating_add(b.count);
            *b = IndirectTargetCount::EMPTY;
        }
        let swap = b.count > a.count || (b.count == a.count && b.count > 0 && b.target < a.target);
        if swap {
            core::mem::swap(a, b);
        }
        let first = a.count;
        let second = b.count;
        if let Some(sum) = first.checked_add(second) {
            self.total_count = self.total_count.max(sum);
        } else {
            // Two valid portable counters can exceed the BPG1 total. Preserve their
            // ratio within the saturated total, assigning the remainder to the leader.
            let sum = u128::from(first).strict_add(u128::from(second));
            let runner_up = scale_count(second, u64::MAX, sum).max(1);
            a.count = u64::MAX.strict_sub(runner_up);
            b.count = runner_up;
            self.total_count = u64::MAX;
        }
    }

    /// Returns true iff this entry obeys the canonical on-disk invariants (used to reject corrupt
    /// `BPG1` records without silent repair, Rule 3).
    #[inline]
    pub fn is_canonical(&self) -> bool {
        let [t0, t1] = &self.top_targets;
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
        let pct = scale_count(slot.count, 100, u128::from(self.total_count));
        u8::try_from(pct.min(100)).unwrap_or(100)
    }

    /// Merges `other` (for the same `(caller, site_inst)`) into `self`, preserving the top 2
    /// hottest targets deterministically.
    pub fn merge_with(&mut self, other: &Self) {
        let [a, b] = self.top_targets;
        let [c, d] = other.top_targets;
        let mut targets = [a, b, c, d];
        self.merge_targets(&mut targets, u128::from(self.total_count).strict_add(u128::from(other.total_count)));
    }

    // Rank once per site. Scaling or discarding any target before gathering all
    // its observations makes the result depend on the order of equal site keys.
    fn merge_targets(&mut self, targets: &mut [IndirectTargetCount], total: u128) {
        targets.sort_unstable_by_key(|t| t.target);
        let mut first = (0u128, BodyId([0; 32]));
        let mut second = first;
        let mut observations = targets.iter().peekable();
        while let Some(entry) = observations.next() {
            let target = entry.target;
            let mut count = u128::from(entry.count);
            while let Some(next) = observations.next_if(|next| next.target == target) {
                count = count.strict_add(u128::from(next.count));
            }
            // Strict comparisons retain ascending BodyId on ties.
            if count > first.0 {
                second = first;
                first = (count, target);
            } else if count > second.0 {
                second = (count, target);
            }
        }
        let top_sum = first.0.strict_add(second.0);
        let total = total.max(top_sum);
        self.total_count = u64::try_from(total).unwrap_or(u64::MAX);
        for (slot, (count, target)) in self.top_targets.iter_mut().zip([first, second]) {
            let scaled = if total <= u128::from(u64::MAX) {
                u64::try_from(count).unwrap_or(u64::MAX)
            } else if let Ok(n) = u64::try_from(count) {
                scale_count(n, u64::MAX, total).max(u64::from(n != 0))
            } else {
                // Long division of count * (2^64 - 1) by total. A slice of
                // entries fits in isize bytes, so 3 * total fits in u128.
                let mut quotient = 0u128;
                let mut rem = 0u128;
                for _ in 0..64 {
                    rem = rem.strict_mul(2).strict_add(count);
                    quotient = quotient.strict_mul(2).strict_add(rem.strict_div(total));
                    rem = rem.strict_rem(total);
                }
                u64::try_from(quotient).unwrap_or(u64::MAX)
            };
            *slot = IndirectTargetCount { target, count: scaled };
        }
        if total > u128::from(u64::MAX) && total == top_sum {
            let [leader, runner_up] = &mut self.top_targets;
            leader.count = u64::MAX.strict_sub(runner_up.count);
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
        let [leader, _] = &out.top_targets;
        if out.total_count == 0 || leader.count == 0 {
            None
        } else {
            Some(out)
        }
    }
}

/// Static profile estimates supplied by the compiler that owns the function bodies.
pub trait StaticProfile<A: Allocator + Copy>: Sized {
    fn estimate(module: &[Self], alloc: A) -> PgoSiteTable<A>;
}

/// Parallel estimation keeps the compiler's runner and error type outside the profile format.
pub trait ParallelStaticProfile<R>: Sized {
    type Error;

    fn estimate_parallel(
        module: &[Self],
        alloc: SharedAlloc<'static>,
        runner: &R,
    ) -> Result<PgoSiteTable<SharedAlloc<'static>>, Self::Error>;
}

/// Sorted, deterministic weights for inlining, tiering and indirect call promotion.
pub struct PgoSiteTable<A: Allocator> {
    // The table owns the grant for all four columns so callers can drop it normally.
    alloc: A,
    sites: Vec<SiteEntry>,
    bodies: Vec<BodyWeight>,
    indirect_sites: Vec<IndirectSiteEntry>,
    identities: Vec<BodyIdentity>,
    default_weight: u64,
    total_site_weight: u64,
    total_body_weight: u64,
}

impl<A: Allocator> Drop for PgoSiteTable<A> {
    fn drop(&mut self) {
        let owner = Erased::new(&self.alloc);
        with alloc = owner.handle() {
            self.sites.clear_and_free();
            self.bodies.clear_and_free();
            self.indirect_sites.clear_and_free();
            self.identities.clear_and_free();
        }
    }
}

fn scratch<'a, T>(capacity: usize, cx: Alloc<'a>) -> LinearGuard<Vec<T>, impl FnOnce(Vec<T>) + 'a> {
    let rows = with alloc = cx { Vec::with_capacity(capacity) };
    LinearGuard::new(rows, move |rows: Vec<T>| rows.drop_with(cx))
}

// One historical caller can match many current functions with the same CFG.
// Copying its sites to every candidate multiplies both weights and storage.
// Keep only a unique strongest destination, including for indirect targets.
fn unique_remaps<K: Copy + Ord>(
    rows: &mut Vec<(K, MatchConfidence, Option<BodyId>, u64)>,
) {
    rows.sort_unstable();
    crate::coalesce_sorted(rows, |a, b| a.0 == b.0, |best, next| {
        if best.1 == next.1 && best.2 != next.2 {
            best.2 = None;
        }
    });
    rows.retain_mut(|row| row.2.is_some());
}

impl<A: Allocator + Copy> PgoSiteTable<A> {
    fn empty(default_weight: u64, alloc: A) -> Self {
        Self {
            alloc,
            sites: Vec::new(),
            bodies: Vec::new(),
            indirect_sites: Vec::new(),
            identities: Vec::new(),
            default_weight,
            total_site_weight: 0,
            total_body_weight: 0,
        }
    }

    /// Builds a sorted, deduplicated PGO table from raw call-site and body weight entries.
    ///
    /// Duplicate `(caller, site_inst)` or `body` entries are summed saturatingly.
    /// `default_weight` is returned by [`Self::site_weight`] for call sites not present in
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
        let owner = Erased::new(alloc);
        let mut table = Self::empty(default_weight, alloc);
        with alloc = owner.handle() {
            table.sites.extend_from_slice(raw_sites);
            table.bodies.extend_from_slice(raw_bodies);
            table.indirect_sites.reserve_exact(raw_indirect.len());
            for &raw in raw_indirect {
                let mut entry = raw;
                entry.normalize();
                let [first, _] = entry.top_targets;
                if entry.total_count > 0 && first.count > 0 {
                    table.indirect_sites.push(entry);
                }
            }
            table.identities.reserve_exact(raw_identities.len());
            for &id in raw_identities {
                if id.is_valid() {
                    table.identities.push(id);
                }
            }
        }
        table.finish()
    }

    fn finish(self) -> Self {
        let owner = Erased::new(self.alloc);
        let cx = owner.handle();
        match self.canonicalize::<core::convert::Infallible>(cx, |candidates, targets| {
            with alloc = cx { candidates.extend_from_slice(targets) };
            Ok(())
        }) {
            Ok(table) => table,
            Err(never) => match never {},
        }
    }

    fn try_finish(self, cx: Alloc<'_>) -> Result<Self, AllocFailure> {
        self.canonicalize(cx, |candidates, targets| {
            with alloc = cx { candidates.try_extend_from_slice(targets) }
        })
    }

    // Projection may supply rows with a total but no resolved target.
    fn canonicalize<E>(
        mut self,
        cx: Alloc<'_>,
        mut append: impl FnMut(&mut Vec<IndirectTargetCount>, &[IndirectTargetCount]) -> Result<(), E>,
    ) -> Result<Self, E> {
        let Self { sites, bodies, indirect_sites, identities, .. } = &mut self;
        sites.sort_unstable_by(|a, b| a.caller.cmp(&b.caller).then_with(|| a.site_inst.cmp(&b.site_inst)));
        // Coalesce duplicate `(caller, site_inst)` keys in-place.
        crate::coalesce_sorted(
            sites,
            |a, b| (a.caller, a.site_inst) == (b.caller, b.site_inst),
            |kept, entry| kept.weight = kept.weight.saturating_add(entry.weight),
        );

        let mut total_site_weight = 0u64;
        for e in sites.iter() {
            total_site_weight = total_site_weight.saturating_add(e.weight);
        }

        bodies.sort_unstable_by(|a, b| a.body.cmp(&b.body));
        crate::coalesce_sorted(bodies, |a, b| a.body == b.body, |kept, entry| {
            kept.weight = kept.weight.saturating_add(entry.weight);
        });

        let mut total_body_weight = 0u64;
        for b in bodies.iter() {
            total_body_weight = total_body_weight.saturating_add(b.weight);
        }

        indirect_sites.sort_unstable_by(|a, b| {
            a.caller.cmp(&b.caller).then_with(|| a.site_inst.cmp(&b.site_inst))
        });
        // Rank the whole run in its first row before discarding any candidates.
        let mut candidates = scratch::<IndirectTargetCount>(0, cx);
        let mut rows = indirect_sites.as_mut_slice().iter_mut().peekable();
        while let Some(entry) = rows.next() {
            let key = (entry.caller, entry.site_inst);
            let same_site = |row: &&mut IndirectSiteEntry| (row.caller, row.site_inst) == key;
            if let Some(second) = rows.next_if(same_site) {
                if rows.peek().is_some_and(same_site) {
                    candidates.clear();
                    append(&mut candidates, &entry.top_targets)?;
                    append(&mut candidates, &second.top_targets)?;
                    let mut total = u128::from(entry.total_count).strict_add(u128::from(second.total_count));
                    while let Some(row) = rows.next_if(same_site) {
                        total = total.strict_add(u128::from(row.total_count));
                        append(&mut candidates, &row.top_targets)?;
                    }
                    entry.merge_targets(candidates.as_mut_slice(), total);
                } else {
                    entry.merge_with(second);
                }
            }
        }
        crate::coalesce_sorted(
            indirect_sites,
            |a, b| (a.caller, a.site_inst) == (b.caller, b.site_inst),
            |_, _| {},
        );
        indirect_sites.retain_mut(|entry| entry.top_targets.iter().any(|t| t.count > 0));

        identities.sort_unstable_by(|a, b| {
            a.body
                .cmp(&b.body)
                .then_with(|| a.item_path_hash.cmp(&b.item_path_hash))
                .then_with(|| a.cfg_shape_digest.cmp(&b.cfg_shape_digest))
        });
        crate::coalesce_sorted(identities, |a, b| a.body == b.body, |kept, entry| {
            if kept.item_path_hash == [0u8; 32] {
                kept.item_path_hash = entry.item_path_hash;
            }
            if kept.cfg_shape_digest == [0u8; 32] {
                kept.cfg_shape_digest = entry.cfg_shape_digest;
            }
        });

        self.total_site_weight = total_site_weight;
        self.total_body_weight = total_body_weight;
        Ok(self)
    }

    /// Returns the recorded body-level weight of `body`, falling back to the sum of its call-site
    /// weights if no explicit body weight was supplied.
    pub fn body_weight(&self, body: BodyId) -> u64 {
        let idx = self.bodies.partition_point(|b| b.body < body);
        if let Some(entry) = self.bodies.get(idx).filter(|b| b.body == body) {
            return entry.weight;
        }
        // Sum recorded call-site weights belonging to `body`.
        let start = self.sites.partition_point(|e| e.caller < body);
        self.sites
            .iter()
            .skip(start)
            .take_while(|s| s.caller == body)
            .fold(0u64, |sum, s| sum.saturating_add(s.weight))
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
        let idx = self.identities.partition_point(|id| id.body < body);
        self.identities.get(idx).filter(|id| id.body == body).copied()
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
        // Zero is a recorded cold weight. Indirect-only callers also have
        // exact site evidence even though body_weight sums direct calls only.
        if exact_w > 0
            || self.bodies.binary_search_by_key(&body, |row| row.body).is_ok()
            || self.sites.binary_search_by_key(&body, |row| row.caller).is_ok()
            || self.indirect_sites.binary_search_by_key(&body, |row| row.caller).is_ok()
        {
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
        let owner = Erased::new(alloc);
        let cx = owner.handle();
        let mut current_bodies = scratch::<BodyId>(current.len(), cx);
        let mut old_to_new = scratch::<(BodyId, MatchConfidence, Option<BodyId>, u64)>(current.len(), cx);
        let mut table = Self::empty(self.default_weight, alloc);
        with alloc = cx {
            table.bodies.reserve_exact(self.bodies.len().saturating_add(current.len()));
            table.sites.reserve_exact(self.sites.len());
            table.indirect_sites.reserve_exact(self.indirect_sites.len());
            table.identities.reserve_exact(self.identities.len().saturating_add(current.len()));

            for &cur in current {
                current_bodies.push(cur.body);
                if cur.is_valid() {
                    table.identities.push(cur);
                }
                let sym = (cur.item_path_hash != [0u8; 32]).then_some(cur.item_path_hash);
                let cfg = (cur.cfg_shape_digest != [0u8; 32]).then_some(cur.cfg_shape_digest);
                let hit = self.match_body(cur.body, sym, cfg, policy, &mut stats);
                if let Some(m) = hit {
                    old_to_new.push((m.matched_body, m.confidence, Some(cur.body), m.decayed_weight));
                }
            }

            current_bodies.sort_unstable();
            current_bodies.dedup();
            unique_remaps(&mut old_to_new);

            // Remap direct & indirect call sites for matched bodies whose CFG shape stayed identical.
            for &(old, confidence, destination, weight) in old_to_new.iter() {
                let cur_body = match destination {
                    Some(body) => body,
                    None => continue,
                };
                table.bodies.push(BodyWeight { body: cur_body, weight });
                if confidence == MatchConfidence::StaleSymbol {
                    continue;
                }
                let s_start = self.sites.partition_point(|e| e.caller < old);
                for s in self.sites.iter().skip(s_start).take_while(|s| s.caller == old) {
                    let w = policy.decay_weight(s.weight, confidence);
                    if w > 0 || confidence == MatchConfidence::Exact {
                        table.sites.push(SiteEntry { caller: cur_body, site_inst: s.site_inst, weight: w });
                    }
                }

                let pm = u64::from(policy.permille(confidence));
                for ind in self.indirect_sites_for(old) {
                    if let Some(mut remapped) = ind.decayed(pm, 1_000) {
                        remapped.caller = cur_body;
                        for slot in remapped.top_targets.iter_mut().filter(|s| s.count > 0) {
                            let idx = old_to_new.partition_point(|row| row.0 < slot.target);
                            if let Some(target) = old_to_new.get(idx)
                                .filter(|row| row.0 == slot.target)
                                .and_then(|row| row.2)
                            {
                                slot.target = target;
                            }
                        }
                        remapped.normalize();
                        table.indirect_sites.push(remapped);
                    }
                }
            }

            // Retain untouched entries for bodies not overwritten by `current`.
            for &b in self.bodies.iter() {
                if current_bodies.binary_search(&b.body).is_err() {
                    table.bodies.push(b);
                }
            }
            for &s in self.sites.iter() {
                if current_bodies.binary_search(&s.caller).is_err() {
                    table.sites.push(s);
                }
            }
            for &ind in self.indirect_sites.iter() {
                if current_bodies.binary_search(&ind.caller).is_err() {
                    table.indirect_sites.push(ind);
                }
            }
            for &id in self.identities.iter() {
                if current_bodies.binary_search(&id.body).is_err() {
                    table.identities.push(id);
                }
            }
        }
        (table.finish(), stats)
    }

    /// Returns the sorted slice of indirect / vtable call-site profiles belonging to `caller`.
    pub fn indirect_sites_for(&self, caller: BodyId) -> &[IndirectSiteEntry] {
        let start = self.indirect_sites.partition_point(|e| e.caller < caller);
        let end = self.indirect_sites.partition_point(|e| e.caller <= caller);
        self.indirect_sites.get(start..end).unwrap_or_default()
    }

    /// Looks up one indirect / vtable call-site observation for `(caller, site_inst)`.
    pub fn indirect_site(&self, caller: BodyId, site_inst: u32) -> Option<&IndirectSiteEntry> {
        let key = (caller, site_inst);
        let idx = self.indirect_sites.partition_point(|e| (e.caller, e.site_inst) < key);
        self.indirect_sites.get(idx).filter(|e| (e.caller, e.site_inst) == key)
    }

    /// Coarse PGO tier bucket of `body` (for joining into content-addressed JIT/export code keys).
    pub fn tier_of(&self, body: BodyId) -> PgoTier {
        PgoTier::classify(self.body_weight(body), self.total_body_weight.max(self.total_site_weight))
    }

    /// Cold-start static PGO estimator for run #1 (before any runtime profile exists):
    /// assigns higher weights to call sites and bodies with loops, baseline weights to normal
    /// code, and `0` to `#[cold]` bodies and unwind/landing blocks.
    pub fn estimate_static<M: StaticProfile<A>>(module: &[M], alloc: A) -> Self {
        M::estimate(module, alloc)
    }

    /// Parallel [`Self::estimate_static`]: computes per-body summaries and call-site weights
    /// across `runner` and merges deterministically into a byte-identical [`PgoSiteTable`] (Rule 25).
    pub fn estimate_static_par<R, M: ParallelStaticProfile<R>>(
        module: &[M],
        alloc: SharedAlloc<'static>,
        runner: &R,
    ) -> Result<PgoSiteTable<SharedAlloc<'static>>, M::Error> {
        M::estimate_parallel(module, alloc, runner)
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
        let owner = Erased::new(alloc);
        let mut table = Self::empty(fresh.default_weight, alloc);
        with alloc = owner.handle() {
            table.sites.reserve_exact(self.sites.len().saturating_add(fresh.sites.len()));
            for s in self.sites.iter() {
                let decayed = scale_count(s.weight, decay_num, den);
                if decayed > 0 {
                    table.sites.push(SiteEntry { caller: s.caller, site_inst: s.site_inst, weight: decayed });
                }
            }
            table.sites.extend_from_slice(&fresh.sites);

            table.bodies.reserve_exact(self.bodies.len().saturating_add(fresh.bodies.len()));
            for b in self.bodies.iter() {
                let decayed = scale_count(b.weight, decay_num, den);
                if decayed > 0 {
                    table.bodies.push(BodyWeight { body: b.body, weight: decayed });
                }
            }
            table.bodies.extend_from_slice(&fresh.bodies);

            table.indirect_sites.reserve_exact(
                self.indirect_sites.len().saturating_add(fresh.indirect_sites.len()),
            );
            for ind in self.indirect_sites.iter() {
                if let Some(decayed) = ind.decayed(decay_num, decay_den) {
                    table.indirect_sites.push(decayed);
                }
            }
            table.indirect_sites.extend_from_slice(&fresh.indirect_sites);

            table.identities.reserve_exact(self.identities.len().saturating_add(fresh.identities.len()));
            table.identities.extend_from_slice(&fresh.identities);
            for &id in self.identities.iter() {
                if fresh.identity_of(id.body).is_none() {
                    table.identities.push(id);
                }
            }
        }
        table.finish()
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
            .saturating_add(self.sites.len().saturating_mul(SITE_BYTES))
            .saturating_add(self.bodies.len().saturating_mul(BODY_BYTES))
            .saturating_add(self.indirect_sites.len().saturating_mul(INDIRECT_BYTES))
            .saturating_add(self.identities.len().saturating_mul(IDENTITY_BYTES))
            .saturating_add(TRAILER_BYTES);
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
        let digest = hasher.update(&out).finish().0;
        out.extend_from_slice(&digest);
        out
    }

    /// Decodes and verifies a persisted `BPG1` v3 PGO record, checking magic, version, explicit
    /// entry caps (Rule 18), exact length, BLAKE3 integrity digest, strictly increasing
    /// column keys, and `IndirectSiteEntry` and `BodyIdentity` invariants (Rule 3).
    pub fn decode(bytes: &[u8], alloc: A) -> Result<PgoSiteTable<A>, PgoRecordError> {
        const HEADER: usize = 32;
        const SITE_BYTES: usize = 44;
        const BODY_BYTES: usize = 40;
        const INDIRECT_BYTES: usize = 124;
        const IDENTITY_BYTES: usize = 96;
        const TRAILER: usize = 32;

        fn take<const N: usize>(input: &mut &[u8]) -> Result<[u8; N], PgoRecordError> {
            if input.len() < N {
                return Err(PgoRecordError::TooShort);
            }
            let (field, rest) = input.split_at(N);
            let mut bytes = [0u8; N];
            bytes.copy_from_slice(field);
            *input = rest;
            Ok(bytes)
        }

        if bytes.len() < HEADER + TRAILER {
            return Err(PgoRecordError::TooShort);
        }
        let (payload, trailer) = bytes.split_at(bytes.len() - TRAILER);
        let mut input = payload;
        if take::<4>(&mut input)? != PGO_MAGIC {
            return Err(PgoRecordError::BadMagic);
        }
        let version = u32::from_le_bytes(take(&mut input)?);
        if version != PGO_VERSION {
            return Err(PgoRecordError::BadVersion(version));
        }
        let default_weight = u64::from_le_bytes(take(&mut input)?);
        let mut read_count = || {
            let Ok(count) = usize::try_from(u32::from_le_bytes(take(&mut input)?)) else {
                return Err(PgoRecordError::LimitExceeded);
            };
            Ok(count)
        };
        let nsites = read_count()?;
        let nbodies = read_count()?;
        let nindirect = read_count()?;
        let nidentities = read_count()?;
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
        let mut hasher = blaze_ids::Hasher::new(PGO_RECORD_DOMAIN);
        if hasher.update(payload).finish().0.as_slice() != trailer {
            return Err(PgoRecordError::BadDigest);
        }

        let owner = Erased::new(alloc);
        let mut table = Self::empty(default_weight, alloc);
        with alloc = owner.handle() {
            table.sites.try_reserve_exact(nsites).map_err(PgoRecordError::Allocation)?;
            for _ in 0..nsites {
                let caller = BodyId(take(&mut input)?);
                let site_inst = u32::from_le_bytes(take(&mut input)?);
                let weight = u64::from_le_bytes(take(&mut input)?);
                if table.sites.last().is_some_and(|prev| (prev.caller, prev.site_inst) >= (caller, site_inst)) {
                    return Err(PgoRecordError::MalformedEntry);
                }
                table.total_site_weight = table.total_site_weight.saturating_add(weight);
                table.sites.push(SiteEntry { caller, site_inst, weight });
            }
            table.bodies.try_reserve_exact(nbodies).map_err(PgoRecordError::Allocation)?;
            for _ in 0..nbodies {
                let body = BodyId(take(&mut input)?);
                let weight = u64::from_le_bytes(take(&mut input)?);
                if table.bodies.last().is_some_and(|prev| prev.body >= body) {
                    return Err(PgoRecordError::MalformedEntry);
                }
                table.total_body_weight = table.total_body_weight.saturating_add(weight);
                table.bodies.push(BodyWeight { body, weight });
            }
            table.indirect_sites.try_reserve_exact(nindirect).map_err(PgoRecordError::Allocation)?;
            for _ in 0..nindirect {
                let caller = take(&mut input)?;
                let site_inst = u32::from_le_bytes(take(&mut input)?);
                let mut top_targets = [IndirectTargetCount::EMPTY; MAX_INDIRECT_TARGETS];
                for slot in &mut top_targets {
                    let target = take(&mut input)?;
                    let count = u64::from_le_bytes(take(&mut input)?);
                    *slot = IndirectTargetCount { target: BodyId(target), count };
                }
                let total_count = u64::from_le_bytes(take(&mut input)?);
                let entry = IndirectSiteEntry {
                    caller: BodyId(caller),
                    site_inst,
                    top_targets,
                    total_count,
                };
                if !entry.is_canonical() || table.indirect_sites.last().is_some_and(|prev| {
                    (prev.caller, prev.site_inst) >= (entry.caller, entry.site_inst)
                }) {
                    return Err(PgoRecordError::MalformedEntry);
                }
                table.indirect_sites.push(entry);
            }
            table.identities.try_reserve_exact(nidentities).map_err(PgoRecordError::Allocation)?;
            for _ in 0..nidentities {
                let identity = BodyIdentity {
                    body: BodyId(take(&mut input)?),
                    item_path_hash: take(&mut input)?,
                    cfg_shape_digest: take(&mut input)?,
                };
                if !identity.is_valid() || table.identities.last().is_some_and(|prev| prev.body >= identity.body) {
                    return Err(PgoRecordError::MalformedEntry);
                }
                table.identities.push(identity);
            }
            if !input.is_empty() {
                return Err(PgoRecordError::LengthMismatch);
            }
        }
        Ok(table)
    }
}

impl<A: Allocator> PgoSiteTable<A> {
    /// Weight of a direct call, or the configured default for an unobserved site.
    #[inline]
    pub fn site_weight(&self, caller: BodyId, site_inst: u32) -> u64 {
        let key = (caller, site_inst);
        let idx = self.sites.partition_point(|e| (e.caller, e.site_inst) < key);
        self.sites
            .get(idx)
            .filter(|e| (e.caller, e.site_inst) == key)
            .map_or(self.default_weight, |e| e.weight)
    }
}

impl ProjectedPortableWeights<'_> {
    /// Build the local profile in its final columns, skipping unresolved bodies.
    pub fn to_pgo_site_table<A: Allocator + Copy>(
        &self,
        resolve_body: impl Fn(PortableBodyKey) -> Option<BodyId>,
        default_weight: u64,
        alloc: A,
    ) -> Result<PgoSiteTable<A>, AllocFailure> {
        let owner = Erased::new(alloc);
        let cx = owner.handle();
        let mut table = PgoSiteTable::empty(default_weight, alloc);
        with alloc = cx {
            table.bodies.try_reserve_exact(self.bodies.len())?;
            for b in self.bodies() {
                if let Some(body) = resolve_body(b.key) {
                    table.bodies.try_push(BodyWeight { body, weight: b.weight }).map_err(|e| e.why)?;
                }
            }
            table.sites.try_reserve_exact(self.calls.len())?;
            for c in self.calls() {
                if let Some(caller) = resolve_body(c.key.caller) {
                    table.sites.try_push(SiteEntry {
                        caller,
                        site_inst: c.key.site_ordinal,
                        weight: c.weight,
                    }).map_err(|e| e.why)?;
                }
            }
            table.indirect_sites.try_reserve_exact(self.indirects.len())?;
            for ind in self.indirects() {
                if let Some(caller) = resolve_body(ind.key.caller) {
                    let entry = IndirectSiteEntry::projected(
                        caller, ind.key.site_ordinal, resolve_body(ind.key.target), ind.weight,
                    );
                    table.indirect_sites.try_push(entry).map_err(|e| e.why)?;
                }
            }
        }
        table.try_finish(cx)
    }

    /// Resolve a local profile against current identities and return stale-match statistics.
    pub fn to_pgo_site_table_with_stale<A: Allocator + Copy>(
        &self,
        targets: &[(BodyId, StaleBodyQuery)],
        symbol_of_key: impl Fn(PortableBodyKey) -> Option<[u8; 32]>,
        policy: StaleMatchPolicy,
        default_weight: u64,
        alloc: A,
    ) -> Result<(PgoSiteTable<A>, StaleMatchStats), AllocFailure> {
        let owner = Erased::new(alloc);
        let cx = owner.handle();
        let mut table = PgoSiteTable::empty(default_weight, alloc);
        let mut stats = StaleMatchStats::ZERO;
        let mut old_to_new = scratch::<(PortableBodyKey, MatchConfidence, Option<BodyId>, u64)>(0, cx);
        with alloc = cx {
            table.bodies.try_reserve_exact(targets.len())?;
            table.identities.try_reserve_exact(targets.len())?;
            old_to_new.try_reserve_exact(targets.len())?;
            for &(body, query) in targets {
                let id = BodyIdentity {
                    body,
                    item_path_hash: query.item_path_hash.unwrap_or(query.key.item_body_digest),
                    cfg_shape_digest: query.key.cfg_shape_digest,
                };
                if id.is_valid() {
                    table.identities.try_push(id).map_err(|e| e.why)?;
                }
                // Body observations are optional. Give exact site evidence
                // precedence over stale rows instead of adding both profiles.
                let exact_sites = self.calls.binary_search_by_key(&query.key, |c| c.key.caller).is_ok()
                    || self.indirects.binary_search_by_key(&query.key, |i| i.key.caller).is_ok();
                if exact_sites {
                    stats.record_hit(MatchConfidence::Exact);
                    let weight = self.body_weight(query.key);
                    old_to_new.try_push((query.key, MatchConfidence::Exact, Some(body), weight))
                        .map_err(|e| e.why)?;
                    continue;
                }
                let hit = self.match_body_with_symbol_map(query, &symbol_of_key, policy, &mut stats);
                if let Some(m) = hit {
                    old_to_new.try_push((m.matched_key, m.confidence, Some(body), m.decayed_weight))
                        .map_err(|e| e.why)?;
                }
                // The wire sections are independent. An exact caller or target
                // can appear in site observations without any body observation.
                if !hit.is_some_and(|m| m.confidence == MatchConfidence::Exact) {
                    old_to_new.try_push((query.key, MatchConfidence::Exact, Some(body), 0))
                        .map_err(|e| e.why)?;
                }
            }
            unique_remaps(&mut old_to_new);
            for &(old, confidence, destination, weight) in old_to_new.as_slice() {
                let body = match destination {
                    Some(body) => body,
                    None => continue,
                };
                if weight > 0 {
                    table.bodies.try_push(BodyWeight { body, weight }).map_err(|e| e.why)?;
                }
                // Symbol-only matches may have shifted site ordinals.
                if confidence == MatchConfidence::StaleSymbol {
                    continue;
                }
                let start = self.calls.partition_point(|c| c.key.caller < old);
                for c in self.calls.iter().skip(start).take_while(|c| c.key.caller == old) {
                    let weight = policy.decay_weight(c.weight, confidence);
                    if weight > 0 {
                        table.sites.try_push(SiteEntry {
                            caller: body,
                            site_inst: c.key.site_ordinal,
                            weight,
                        }).map_err(|e| e.why)?;
                    }
                }
                let start = self.indirects.partition_point(|ind| ind.key.caller < old);
                for ind in self.indirects.iter().skip(start).take_while(|ind| ind.key.caller == old) {
                    let idx = old_to_new.partition_point(|row| row.0 < ind.key.target);
                    let target = old_to_new.get(idx)
                        .filter(|row| row.0 == ind.key.target)
                        .and_then(|row| row.2);
                    let w = policy.decay_weight(ind.weight, confidence);
                    if w > 0 {
                        let entry = IndirectSiteEntry::projected(body, ind.key.site_ordinal, target, w);
                        table.indirect_sites.try_push(entry).map_err(|e| e.why)?;
                    }
                }
            }
        }
        Ok((table.try_finish(cx)?, stats))
    }
}

#[cfg(test)]
mod tests {
    use blaze_own::testing::TestHeap;

    use super::*;

    #[test]
    fn tier_boundaries_are_inclusive_for_shares_and_counts() {
        assert_eq!(PgoTier::classify(0, 0), PgoTier::Cold);
        assert_eq!(PgoTier::classify(1, 100), PgoTier::Hot);
        assert_eq!(PgoTier::classify(1, 101), PgoTier::Warm);
        assert_eq!(PgoTier::classify(1, 1_000), PgoTier::Warm);
        assert_eq!(PgoTier::classify(1, 1_001), PgoTier::Cold);
        assert_eq!(PgoTier::classify(9, u64::MAX), PgoTier::Cold);
        assert_eq!(PgoTier::classify(10, u64::MAX), PgoTier::Warm);
        assert_eq!(PgoTier::classify(99, u64::MAX), PgoTier::Warm);
        assert_eq!(PgoTier::classify(100, u64::MAX), PgoTier::Hot);
        assert_eq!(PgoTier::classify(u64::MAX, u64::MAX), PgoTier::Hot);
    }

    #[test]
    fn bpg1_rejects_resealed_duplicate_and_descending_column_keys() {
        let a = BodyId([1; 32]);
        let b = BodyId([2; 32]);
        let table = PgoSiteTable::new_with_identities_in(
            &[a, b].map(|caller| SiteEntry { caller, site_inst: 7, weight: u64::MAX }),
            &[a, b].map(|body| BodyWeight { body, weight: u64::MAX }),
            &[a, b].map(|caller| IndirectSiteEntry::monomorphic(caller, 7, a, 1, 1)),
            &[a, b].map(|body| BodyIdentity {
                body,
                item_path_hash: body.0,
                cfg_shape_digest: [3; 32],
            }),
            1,
            TestHeap,
        );
        let bytes = table.encode(TestHeap);
        let decoded = PgoSiteTable::decode(&bytes, TestHeap).expect("canonical profile");
        assert_eq!(decoded.total_site_weight(), u64::MAX);
        assert_eq!(decoded.total_body_weight(), u64::MAX);
        let mut start = 32usize;
        for width in [44, 40, 124, 96] {
            for replacement in [a, BodyId([0; 32])] {
                let mut corrupt = table.encode(TestHeap);
                let second = start + width;
                corrupt[second..second + 32].copy_from_slice(&replacement.0);
                let end = corrupt.len() - 32;
                let mut hasher = blaze_ids::Hasher::new(PGO_RECORD_DOMAIN);
                let digest = hasher.update(&corrupt[..end]).finish().0;
                corrupt[end..].copy_from_slice(&digest);
                assert_eq!(
                    PgoSiteTable::decode(&corrupt, TestHeap).err(),
                    Some(PgoRecordError::MalformedEntry)
                );
            }
            start += width * 2;
        }
    }

    #[test]
    fn exact_cold_and_indirect_only_callers_survive_resolution() {
        let cold = BodyId([1; 32]);
        let indirect = BodyId([2; 32]);
        let hot = BodyId([3; 32]);
        let identity = |body| BodyIdentity {
            body,
            item_path_hash: [1; 32],
            cfg_shape_digest: [2; 32],
        };
        let table = PgoSiteTable::new_with_identities_in(
            &[SiteEntry { caller: cold, site_inst: 4, weight: 0 }],
            &[BodyWeight { body: cold, weight: 0 }, BodyWeight { body: hot, weight: 100 }],
            &[IndirectSiteEntry::monomorphic(indirect, 5, cold, 10, 10)],
            &[identity(hot)],
            1,
            TestHeap,
        );
        let (out, stats) = table.resolve_for_identities_in(
            &[identity(cold), identity(indirect)],
            StaleMatchPolicy::DEFAULT,
            TestHeap,
        );
        assert_eq!(stats.exact_hits, 2);
        assert_eq!(out.body_weight(cold), 0);
        assert_eq!(out.site_weight(cold, 4), 0);
        assert_eq!(out.indirect_site_entries(), table.indirect_site_entries());
    }

    #[test]
    fn stale_sites_require_one_strongest_destination() {
        let old = BodyId([1; 32]);
        let a = BodyId([2; 32]);
        let b = BodyId([3; 32]);
        let identity = |body| BodyIdentity {
            body,
            item_path_hash: [0; 32],
            cfg_shape_digest: [4; 32],
        };
        let table = PgoSiteTable::new_with_identities_in(
            &[SiteEntry { caller: old, site_inst: 7, weight: 100 }],
            &[],
            &[IndirectSiteEntry::monomorphic(old, 8, a, 90, 100)],
            &[identity(old)],
            0,
            TestHeap,
        );
        for current in [[identity(a), identity(b)], [identity(a), identity(old)]] {
            let (out, _) = table.resolve_for_identities_in(&current, StaleMatchPolicy::DEFAULT, TestHeap);
            assert_eq!(out.site_entries(), table.site_entries());
            assert_eq!(out.indirect_site_entries(), table.indirect_site_entries());
            assert_eq!(out.body_weight(a), 0);
        }
    }

    #[test]
    fn bpg1_refuses_oversized_and_truncated_columns_before_allocation() {
        use blaze_own::testing::FailAt;

        for (offset, cap) in [
            (16usize, MAX_PGO_SITES),
            (20, MAX_PGO_BODIES),
            (24, MAX_PGO_INDIRECT_SITES),
            (28, MAX_PGO_IDENTITIES),
        ] {
            let mut bytes = [0u8; 64];
            bytes[..4].copy_from_slice(&PGO_MAGIC);
            bytes[4..8].copy_from_slice(&PGO_VERSION.to_le_bytes());
            for (count, error) in [
                (u32::MAX, PgoRecordError::LimitExceeded),
                (u32::try_from(cap).expect("wire cap"), PgoRecordError::LengthMismatch),
                (1, PgoRecordError::LengthMismatch),
            ] {
                bytes[offset..offset + 4].copy_from_slice(&count.to_le_bytes());
                let mut hasher = blaze_ids::Hasher::new(PGO_RECORD_DOMAIN);
                let digest = hasher.update(&bytes[..32]).finish().0;
                bytes[32..].copy_from_slice(&digest);
                let fail = FailAt::at(TestHeap, 0);
                assert_eq!(PgoSiteTable::decode(&bytes, &fail).err(), Some(error));
                assert_eq!(fail.seen(), 0);
            }
        }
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
        let events = blaze_own::testing::every_failure(&TestHeap, |alloc| {
            PgoSiteTable::decode(&encoded, alloc).map(drop).map_err(|err| {
                assert!(matches!(err, PgoRecordError::Allocation(AllocFailure::Refused { .. })));
                err
            })
        }).expect("decode must release partially allocated columns on refusal");
        assert!(events >= 2);

        // 1. TooShort
        assert_eq!(PgoSiteTable::decode(&[0u8; 8], TestHeap).err(), Some(PgoRecordError::TooShort));

        // 2. BadMagic
        let mut bad_magic = table.encode(TestHeap);
        bad_magic[0] = b'X';
        assert_eq!(
            PgoSiteTable::decode(bad_magic.as_slice(), TestHeap).err(),
            Some(PgoRecordError::BadMagic)
        );

        // 3. BadVersion
        let mut bad_ver = table.encode(TestHeap);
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
        let mut bad_digest = table.encode(TestHeap);
        let last = bad_digest.len() - 1;
        bad_digest[last] ^= 0xFF;
        assert_eq!(
            PgoSiteTable::decode(bad_digest.as_slice(), TestHeap).err(),
            Some(PgoRecordError::BadDigest)
        );

        // 6. MalformedEntry: all-zero BodyIdentity with re-sealed valid BLAKE3 digest MUST fail!
        let mut bad_id = table.encode(TestHeap);
        let id_start = 32 + 40; // header(32) + 1 body(40)
        for b in &mut bad_id[id_start + 32..id_start + 96] {
            *b = 0;
        }
        let payload_len = bad_id.len() - 32;
        let mut h = blaze_ids::Hasher::new(PGO_RECORD_DOMAIN);
        let digest = h.update(&bad_id[..payload_len]).finish().0;
        bad_id[payload_len..].copy_from_slice(&digest);
        assert_eq!(
            PgoSiteTable::decode(bad_id.as_slice(), TestHeap).err(),
            Some(PgoRecordError::MalformedEntry)
        );
    }
}
