//! PGO site and body weight tables for [`crate::inline::inline_guided`] and [`crate::lto`].
//!
//! Pure sans-IO, `#![forbid(unsafe_code)]`, explicit allocator only.

use core::alloc::Allocator;
use core::fmt;

use blaze_own::Vec as OwnVec;

use crate::{
    Block, Op,
    body::BodyId,
    func::BlockKind,
    inline::SiteWeights,
    lto::ModuleBody,
    summary::FnSummary,
};

/// Magic bytes for the persistent cross-run PGO binary record (`BPG1`).
pub const PGO_MAGIC: [u8; 4] = *b"BPG1";
/// Binary schema version of `BPG1` (v2 adds `IndirectSiteEntry` vtable/indirect-call site profiles).
pub const PGO_VERSION: u32 = 2;
/// Hash domain for sealing and verifying `BPG1` v2 PGO binary records.
const PGO_RECORD_DOMAIN: &str = "blaze v2 lir pgo record 2";

/// Maximum number of top targets retained per indirect/vtable call site (mono/bimorphic PIC).
pub const MAX_INDIRECT_TARGETS: usize = 2;
/// Explicit upper bound on direct call-site entries decoded from one `BPG1` record (Rule 18).
pub const MAX_PGO_SITES: usize = 1 << 20;
/// Explicit upper bound on body weight entries decoded from one `BPG1` record (Rule 18).
pub const MAX_PGO_BODIES: usize = 1 << 20;
/// Explicit upper bound on indirect/vtable call-site entries decoded from one `BPG1` record (Rule 18).
pub const MAX_PGO_INDIRECT_SITES: usize = 1 << 19;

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
            PgoRecordError::MalformedEntry => write!(f, "PGO record contains malformed indirect-site entry"),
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
        let sum = self.top_targets[0].count.saturating_add(self.top_targets[1].count);
        if self.total_count < sum {
            self.total_count = sum;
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
        let mut cands = [IndirectTargetCount::EMPTY; 4];
        let mut len = 0usize;
        for &src in self.top_targets.iter().chain(other.top_targets.iter()) {
            if src.count == 0 {
                continue;
            }
            if let Some(existing) = cands[..len].iter_mut().find(|c| c.target == src.target) {
                existing.count = existing.count.saturating_add(src.count);
            } else if len < cands.len() {
                cands[len] = src;
                len += 1;
            }
        }
        cands[..len].sort_unstable_by(|a, b| {
            b.count.cmp(&a.count).then_with(|| a.target.cmp(&b.target))
        });
        self.top_targets[0] = if len > 0 { cands[0] } else { IndirectTargetCount::EMPTY };
        self.top_targets[1] = if len > 1 { cands[1] } else { IndirectTargetCount::EMPTY };
        self.total_count = self.total_count.saturating_add(other.total_count);
        self.normalize();
    }

    /// Exponentially decays all counts by `decay_num / decay_den`, returning `None` if all
    /// targets decay to `0`.
    pub fn decayed(&self, decay_num: u64, decay_den: u64) -> Option<Self> {
        let den = decay_den.max(1);
        let mut out = *self;
        for slot in &mut out.top_targets {
            slot.count = slot.count.saturating_mul(decay_num) / den;
            if slot.count == 0 {
                slot.target = BodyId([0u8; 32]);
            }
        }
        out.total_count = out.total_count.saturating_mul(decay_num) / den;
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
        Self::new_with_indirect_in(raw_sites, raw_bodies, &[], default_weight, alloc)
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
        for read in 0..indirect_sites.len() {
            let entry = indirect_sites[read];
            if iwrite > 0
                && indirect_sites[iwrite - 1].caller == entry.caller
                && indirect_sites[iwrite - 1].site_inst == entry.site_inst
            {
                indirect_sites[iwrite - 1].merge_with(&entry);
            } else {
                indirect_sites[iwrite] = entry;
                iwrite += 1;
            }
        }
        indirect_sites.truncate(iwrite);

        PgoSiteTable {
            sites,
            bodies,
            indirect_sites,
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
        let den = decay_den.max(1);
        let mut merged_sites = OwnVec::with_capacity_in(self.sites.len() + fresh.sites.len(), alloc);
        for s in self.sites.iter() {
            let decayed = s.weight.saturating_mul(decay_num) / den;
            if decayed > 0 {
                merged_sites.push(SiteEntry { caller: s.caller, site_inst: s.site_inst, weight: decayed });
            }
        }
        merged_sites.extend_from_slice(&fresh.sites);

        let mut merged_bodies = OwnVec::with_capacity_in(self.bodies.len() + fresh.bodies.len(), alloc);
        for b in self.bodies.iter() {
            let decayed = b.weight.saturating_mul(decay_num) / den;
            if decayed > 0 {
                merged_bodies.push(BodyWeight { body: b.body, weight: decayed });
            }
        }
        merged_bodies.extend_from_slice(&fresh.bodies);

        let mut merged_indirect =
            OwnVec::with_capacity_in(self.indirect_sites.len() + fresh.indirect_sites.len(), alloc);
        for ind in self.indirect_sites.iter() {
            if let Some(decayed) = ind.decayed(decay_num, den) {
                merged_indirect.push(decayed);
            }
        }
        merged_indirect.extend_from_slice(&fresh.indirect_sites);

        PgoSiteTable::new_with_indirect_in(
            &merged_sites,
            &merged_bodies,
            &merged_indirect,
            fresh.default_weight,
            alloc,
        )
    }

    /// Encodes this table into a deterministic, reboot-persistent `BPG1` v2 binary record sealed
    /// with a 32-byte BLAKE3 integrity digest (shared across runs, worktrees, and `blaze export`).
    pub fn encode(&self, alloc: A) -> OwnVec<u8, A> {
        const HEADER_BYTES: usize = 28; // magic(4) + version(4) + default_weight(8) + nsites(4) + nbodies(4) + nindirect(4)
        const SITE_BYTES: usize = 44; // BodyId(32) + site_inst(4) + weight(8)
        const BODY_BYTES: usize = 40; // BodyId(32) + weight(8)
        const INDIRECT_BYTES: usize = 124; // caller(32) + site_inst(4) + 2*(target(32) + count(8)) + total_count(8)
        const TRAILER_BYTES: usize = 32;

        let total = HEADER_BYTES
            + self.sites.len() * SITE_BYTES
            + self.bodies.len() * BODY_BYTES
            + self.indirect_sites.len() * INDIRECT_BYTES
            + TRAILER_BYTES;
        let mut out = OwnVec::with_capacity_in(total, alloc);
        out.extend_from_slice(&PGO_MAGIC);
        out.extend_from_slice(&PGO_VERSION.to_le_bytes());
        out.extend_from_slice(&self.default_weight.to_le_bytes());
        out.extend_from_slice(&(self.sites.len() as u32).to_le_bytes());
        out.extend_from_slice(&(self.bodies.len() as u32).to_le_bytes());
        out.extend_from_slice(&(self.indirect_sites.len() as u32).to_le_bytes());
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
        let mut hasher = blaze_ids::Hasher::new(PGO_RECORD_DOMAIN);
        hasher.update(&out);
        let digest = hasher.finish().0;
        out.extend_from_slice(&digest);
        out
    }

    /// Decodes and verifies a persisted `BPG1` v2 PGO record, checking magic, version, explicit
    /// entry caps (Rule 18), exact length, BLAKE3 integrity digest, and `IndirectSiteEntry`
    /// invariants (Rule 3) before trusting any bytes.
    pub fn decode(bytes: &[u8], alloc: A) -> Result<PgoSiteTable<A>, PgoRecordError> {
        const HEADER: usize = 28;
        const SITE_BYTES: usize = 44;
        const BODY_BYTES: usize = 40;
        const INDIRECT_BYTES: usize = 124;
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
        let nsites = u32::from_le_bytes([bytes[16], bytes[17], bytes[18], bytes[19]]) as usize;
        let nbodies = u32::from_le_bytes([bytes[20], bytes[21], bytes[22], bytes[23]]) as usize;
        let nindirect = u32::from_le_bytes([bytes[24], bytes[25], bytes[26], bytes[27]]) as usize;
        if nsites > MAX_PGO_SITES || nbodies > MAX_PGO_BODIES || nindirect > MAX_PGO_INDIRECT_SITES {
            return Err(PgoRecordError::LimitExceeded);
        }
        let site_bytes = nsites.checked_mul(SITE_BYTES).ok_or(PgoRecordError::LengthMismatch)?;
        let body_bytes = nbodies.checked_mul(BODY_BYTES).ok_or(PgoRecordError::LengthMismatch)?;
        let indirect_bytes =
            nindirect.checked_mul(INDIRECT_BYTES).ok_or(PgoRecordError::LengthMismatch)?;
        let expected = HEADER
            .checked_add(site_bytes)
            .and_then(|n| n.checked_add(body_bytes))
            .and_then(|n| n.checked_add(indirect_bytes))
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
        Ok(PgoSiteTable::new_with_indirect_in(
            &raw_sites,
            &raw_bodies,
            &raw_indirect,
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

pub use crate::portable_pgo::{
    BODY_OBS_WIRE_SIZE, BRANCH_OBS_WIRE_SIZE, BodyObservation, BranchObservation,
    CALL_OBS_WIRE_SIZE, CallSiteObservation, INDIRECT_OBS_WIRE_SIZE, IndirectObservation,
    MAX_PORTABLE_BODY_OBS, MAX_PORTABLE_BRANCH_OBS, MAX_PORTABLE_CALL_OBS,
    MAX_PORTABLE_INDIRECT_OBS, MAX_PORTABLE_PGO_BYTES, PORTABLE_PGO_HEADER_SIZE,
    PORTABLE_PGO_MAGIC, PORTABLE_PGO_TRAILER_SIZE, PORTABLE_PGO_VERSION, PgoSourceBucket,
    PortableBodyKey, PortableBranchKey, PortableCallSiteKey, PortableIndirectKey, PortablePgo,
    PortablePgoError, ProjectedBodyWeight, ProjectedBranchWeight, ProjectedCallWeight,
    ProjectedIndirectWeight, ProjectedPortableWeights, SourceBucketWeights, VerifiedBodyIter,
    VerifiedBranchIter, VerifiedCallIter, VerifiedIndirectIter, VerifiedPortablePgo,
    decode_blzpgo, encode_blzpgo, project_verified_weights, project_weights,
};
