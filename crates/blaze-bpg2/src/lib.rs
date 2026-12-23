//! BPG2 Branch-Entropy & Value-Specialization Profile (`Bpg2Profile`).
//!
//! Extended profile record (`BPG2`) companion to `BPG1`:
//! - [`BranchEntropyEntry`]: per-branch `(taken, not_taken, mispredicts)` hardware PMU/profile
//!   counts driving [`BranchEntropyEntry::should_if_convert`] (convert unpredictable branches
//!   `>= 30‰` = 3% mispredict rate into branchless `csel`/SIMD masks to avoid 14-cycle M5
//!   flushes, while keeping `>= 97%`-predictable branches speculative).
//! - [`ValueProfileEntry`]: per-parameter invariant value histogram driving
//!   [`ValueProfileEntry::should_specialize`] (`>= 800‰` = 80%+ invariant `stride == 1` /
//!   constant divisor -> guarded specialization).
//! - [`Bpg2Profile`]: deterministically sorted & coalesced table with zero-trust BLAKE3-sealed
//!   [`Bpg2Profile::encode_bytes`] / [`Bpg2Profile::decode_bytes`] persistence (Rule 26).
//!
//! Pure sans-IO, `#![no_std]` compatible, deterministic (Rule 25), bounded
//! (Rule 18), explicit allocator only.

#![no_std]
#![feature(allocator_api, register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![blaze::sans_io]
#![deny(blaze::sans_io_core)]
#![deny(blaze::std_use)]
#![deny(blaze::implicit_allocator)]
#![deny(blaze::process_static)]
#![forbid(unsafe_code)]

use core::fmt;

use blaze_blake3::Hasher;
use blaze_code::record::Symbol;
use blaze_lir::{Block, Op, View, body::BodyId};
use blaze_own::{Alloc, DropWith, LinearGuard, cap::Vec};

/// Magic bytes for persisted `BPG2` branch-entropy & value-specialization profile records.
pub const BPG2_MAGIC: [u8; 4] = *b"BPG2";
/// Binary schema version of `BPG2`.
pub const BPG2_VERSION: u32 = 1;
/// BLAKE3 key-derivation domain for sealing and verifying `BPG2` records.
const BPG2_RECORD_DOMAIN: &str = "blaze v2 emit bpg2 record 1";

/// Default misprediction rate threshold (30‰ = 3.0%) above which if-conversion (`csel`/mask)
/// beats a 14-cycle Apple M5 branch mispredict flush.
pub const DEFAULT_IF_CONVERT_PERMILLE: u32 = 30;
/// Default dominant-value hit rate threshold (800‰ = 80.0%) for guarded value specialization.
pub const DEFAULT_VALUE_SPEC_PERMILLE: u32 = 800;

/// Header size of an encoded `BPG2` record (`magic(4) + version(4) + n_br(4) + n_val(4)`).
const BPG2_HEADER_BYTES: usize = 16;
/// Encoded byte width of one [`BranchEntropyEntry`] (`32 + 4 + 8 + 8 + 8`).
const BPG2_BRANCH_BYTES: usize = 60;
/// Encoded byte width of one [`ValueProfileEntry`] (`32 + 2 + 8 + 8 + 8`).
const BPG2_VALUE_BYTES: usize = 58;
/// BLAKE3 integrity digest trailer size in bytes.
const BPG2_TRAILER_BYTES: usize = 32;

#[inline]
fn record_len(branches: usize, values: usize) -> Option<usize> {
    BPG2_HEADER_BYTES
        .checked_add(branches.checked_mul(BPG2_BRANCH_BYTES)?)?
        .checked_add(values.checked_mul(BPG2_VALUE_BYTES)?)?
        .checked_add(BPG2_TRAILER_BYTES)
}

#[inline]
fn set_at<T>(s: &mut [T], i: usize, v: T) {
    if let Some(slot) = s.get_mut(i) {
        *slot = v;
    }
}

/// Error returned when decoding or verifying a persisted `BPG2` profile record.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Bpg2Error {
    TooShort,
    BadMagic,
    BadVersion(u32),
    LengthMismatch,
    NonCanonicalBranch(usize),
    NonCanonicalValue(usize),
    Allocation(blaze_own::AllocFailure),
    BadDigest,
}

impl fmt::Display for Bpg2Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Bpg2Error::TooShort => write!(f, "BPG2 profile record truncated"),
            Bpg2Error::BadMagic => write!(f, "BPG2 profile record missing BPG2 magic"),
            Bpg2Error::BadVersion(v) => write!(f, "unsupported BPG2 profile record version {v}"),
            Bpg2Error::LengthMismatch => write!(f, "BPG2 profile record length does not match header counts"),
            Bpg2Error::NonCanonicalBranch(row) => write!(f, "BPG2 branch key repeated or out of order at row {row}"),
            Bpg2Error::NonCanonicalValue(row) => write!(f, "BPG2 value key repeated or out of order at row {row}"),
            Bpg2Error::Allocation(cause) => write!(f, "BPG2 table allocation failed: {cause}"),
            Bpg2Error::BadDigest => write!(f, "BPG2 profile record BLAKE3 integrity check failed"),
        }
    }
}

impl core::error::Error for Bpg2Error {}

/// Per-branch runtime outcome and misprediction telemetry for entropy-guided if-conversion.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct BranchEntropyEntry {
    pub body: [u8; 32],
    pub br_inst: u32,
    pub taken: u64,
    pub not_taken: u64,
    pub mispredicts: u64,
}

// Two full u64 counters still fit before scaling, as does any numerator times 1,000.
fn permille(hits: u64, total: u128) -> u32 {
    let Some(den) = core::num::NonZeroU128::new(total) else { return 0 };
    let count = u128::from(hits).min(total);
    u32::try_from(count.strict_mul(1_000) / den).unwrap_or(1_000)
}

impl BranchEntropyEntry {
    fn exact_total(&self) -> u128 {
        u128::from(self.taken).strict_add(u128::from(self.not_taken))
    }

    /// Total observed dynamic executions (`taken + not_taken`, saturating).
    #[inline]
    pub const fn total(&self) -> u64 {
        self.taken.saturating_add(self.not_taken)
    }

    /// Observed misprediction rate in permille (`0..=1000`: `mispredicts * 1000 / total`).
    #[inline]
    pub fn mispredict_permille(&self) -> u32 {
        permille(self.mispredicts, self.exact_total())
    }

    /// Observed branch-taken probability in permille (`0..=1000`: `taken * 1000 / total`).
    #[inline]
    pub fn taken_permille(&self) -> u32 {
        permille(self.taken, self.exact_total())
    }

    /// Returns `Some((taken, not_taken))` when at least one dynamic branch outcome was observed.
    #[inline]
    pub const fn counts(&self) -> Option<(u64, u64)> {
        if self.total() > 0 {
            Some((self.taken, self.not_taken))
        } else {
            None
        }
    }

    /// Returns `true` when this branch should be if-converted (`csel` / SIMD mask) instead of
    /// kept speculative (`mispredict_permille >= threshold_permille`).
    #[inline]
    pub fn should_if_convert(&self, threshold_permille: u32) -> bool {
        self.total() > 0 && self.mispredict_permille() >= threshold_permille
    }
}

/// Per-parameter hot-value observation driving guarded value specialization (e.g. `stride == 1`).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct ValueProfileEntry {
    pub body: [u8; 32],
    pub param_idx: u16,
    pub hot_value: u64,
    pub hits: u64,
    pub total: u64,
}

impl ValueProfileEntry {
    /// Observed hit rate of `hot_value` in permille (`0..=1000`: `hits * 1000 / total`).
    #[inline]
    pub fn hit_rate_permille(&self) -> u32 {
        permille(self.hits, u128::from(self.total))
    }

    /// Returns `true` when `hot_value` dominates parameter `param_idx` strongly enough to justify
    /// guarded specialization (`hit_rate_permille >= min_permille`, e.g. `>= 800‰`).
    #[inline]
    pub fn should_specialize(&self, min_permille: u32) -> bool {
        self.total > 0 && self.hit_rate_permille() >= min_permille
    }
}

/// 32-byte function identity key accepted by [`Bpg2Profile`] and [`Bpg2View`] lookup helpers
/// (`[u8; 32]`, [`BodyId`], or [`Symbol`]).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Bpg2BodyKey(pub [u8; 32]);

impl From<[u8; 32]> for Bpg2BodyKey {
    #[inline]
    fn from(bytes: [u8; 32]) -> Self {
        Self(bytes)
    }
}

impl From<BodyId> for Bpg2BodyKey {
    #[inline]
    fn from(id: BodyId) -> Self {
        Self(id.0)
    }
}

impl From<Symbol> for Bpg2BodyKey {
    #[inline]
    fn from(sym: Symbol) -> Self {
        Self(sym.0)
    }
}

/// Borrowed view over a sorted, coalesced [`Bpg2Profile`].
///
/// Allows `layout`, `misel`, `x86_64`, and `opt/mod.rs` to query branch-taken ratios, if-conversion
/// entropy gates, and value-specialization hints with zero duplication and zero allocator
/// generic plumbing.
#[derive(Clone, Copy, Debug)]
pub struct Bpg2View<'a> {
    branches: &'a [BranchEntropyEntry],
    values: &'a [ValueProfileEntry],
}

impl<'a> Bpg2View<'a> {
    /// Empty borrowed `BPG2` view with zero branch or value entries.
    #[inline]
    pub const fn empty() -> Self {
        Self { branches: &[], values: &[] }
    }

    #[inline]
    pub const fn branches(self) -> &'a [BranchEntropyEntry] {
        self.branches
    }

    #[inline]
    pub const fn values(self) -> &'a [ValueProfileEntry] {
        self.values
    }

    /// Returns the sorted slice of [`BranchEntropyEntry`] rows recorded for `body`.
    pub fn body_branches(self, body: impl Into<Bpg2BodyKey>) -> &'a [BranchEntropyEntry] {
        let key: [u8; 32] = body.into().0;
        let start: usize = self.branches.partition_point(|e| e.body < key);
        let end: usize = self.branches.partition_point(|e| e.body <= key);
        self.branches.get(start..end).unwrap_or(&[])
    }

    /// Looks up the branch-entropy entry for `Op::Br` instruction `br_inst` in `body`.
    pub fn branch_policy(
        self,
        body: impl Into<Bpg2BodyKey>,
        br_inst: u32,
    ) -> Option<BranchEntropyEntry> {
        let key: [u8; 32] = body.into().0;
        let idx: usize = self
            .branches
            .binary_search_by(|e| e.body.cmp(&key).then_with(|| e.br_inst.cmp(&br_inst)))
            .ok()?;
        self.branches.get(idx).copied()
    }

    /// Returns observed `(taken, not_taken)` counts for `br_inst` in `body` when `total() > 0`.
    #[inline]
    pub fn branch_counts(self, body: impl Into<Bpg2BodyKey>, br_inst: u32) -> Option<(u64, u64)> {
        self.branch_policy(body, br_inst).and_then(|e| e.counts())
    }

    /// Returns observed branch-taken probability in permille (`0..=1000`) for `br_inst` in `body`.
    #[inline]
    pub fn branch_taken_permille(self, body: impl Into<Bpg2BodyKey>, br_inst: u32) -> Option<u32> {
        self.branch_policy(body, br_inst)
            .filter(|e| e.total() > 0)
            .map(|e| e.taken_permille())
    }

    /// Resolves basic block `block` in `view` to its `Op::Br` terminator and looks up its
    /// [`BranchEntropyEntry`] in `body`. Returns `None` if `block` is out of bounds, does not
    /// terminate in `Op::Br`, or has no recorded entry.
    pub fn block_branch_policy(
        self,
        view: &View<'_>,
        body: impl Into<Bpg2BodyKey>,
        block: usize,
    ) -> Option<BranchEntropyEntry> {
        if block >= view.blocks() {
            return None;
        }
        let Ok(block) = u32::try_from(block) else { return None };
        let term: usize = view.block(Block(block)).next_back()?;
        if *view.ops.get(term)? != Op::Br.to_byte() {
            return None;
        }
        let Ok(br_inst) = u32::try_from(term) else { return None };
        self.branch_policy(body, br_inst)
    }

    /// Returns observed `(taken, not_taken)` counts for basic block `block`'s `Op::Br` terminator.
    #[inline]
    pub fn block_branch_counts(
        self,
        view: &View<'_>,
        body: impl Into<Bpg2BodyKey>,
        block: usize,
    ) -> Option<(u64, u64)> {
        self.block_branch_policy(view, body, block).and_then(|e| e.counts())
    }

    /// Returns observed branch-taken probability in permille (`0..=1000`) for `block`'s `Op::Br`.
    #[inline]
    pub fn block_taken_permille(
        self,
        view: &View<'_>,
        body: impl Into<Bpg2BodyKey>,
        block: usize,
    ) -> Option<u32> {
        self.block_branch_policy(view, body, block)
            .filter(|e| e.total() > 0)
            .map(|e| e.taken_permille())
    }

    /// Returns `true` when `br_inst` in `body` should be if-converted at `threshold_permille`.
    #[inline]
    pub fn should_if_convert(
        self,
        body: impl Into<Bpg2BodyKey>,
        br_inst: u32,
        threshold_permille: u32,
    ) -> bool {
        self.branch_policy(body, br_inst)
            .is_some_and(|e| e.should_if_convert(threshold_permille))
    }

    /// Returns `true` when `block`'s `Op::Br` terminator in `body` should be if-converted at
    /// `threshold_permille`.
    #[inline]
    pub fn should_if_convert_block(
        self,
        view: &View<'_>,
        body: impl Into<Bpg2BodyKey>,
        block: usize,
        threshold_permille: u32,
    ) -> bool {
        self.block_branch_policy(view, body, block)
            .is_some_and(|e| e.should_if_convert(threshold_permille))
    }

    /// Returns the sorted slice of value-specialization hints recorded for `body`.
    pub fn hot_value_hints(self, body: impl Into<Bpg2BodyKey>) -> &'a [ValueProfileEntry] {
        let key: [u8; 32] = body.into().0;
        let start: usize = self.values.partition_point(|e| e.body < key);
        let end: usize = self.values.partition_point(|e| e.body <= key);
        self.values.get(start..end).unwrap_or(&[])
    }

    /// Returns the dominant [`ValueProfileEntry`] for `(body, param_idx)` iff its hit rate meets
    /// `min_permille` (e.g. [`DEFAULT_VALUE_SPEC_PERMILLE`] = 800‰). When multiple candidate values
    /// exist for `(body, param_idx)`, selects the highest-hit entry deterministically (breaking
    /// ties by smallest `hot_value`).
    pub fn should_specialize(
        self,
        body: impl Into<Bpg2BodyKey>,
        param_idx: u16,
        min_permille: u32,
    ) -> Option<ValueProfileEntry> {
        let key: [u8; 32] = body.into().0;
        let start: usize = self
            .values
            .partition_point(|e| e.body < key || (e.body == key && e.param_idx < param_idx));
        let end: usize = self
            .values
            .partition_point(|e| e.body < key || (e.body == key && e.param_idx <= param_idx));
        let mut best: Option<ValueProfileEntry> = None;
        for &e in self.values.get(start..end).unwrap_or(&[]) {
            if !e.should_specialize(min_permille) {
                continue;
            }
            let take: bool = match best {
                None => true,
                Some(prev) => e.hits > prev.hits,
            };
            if take {
                best = Some(e);
            }
        }
        best
    }
}

/// Sorted, deterministic, BLAKE3-sealed `BPG2` branch-entropy & value-specialization profile.
#[derive(Debug)]
#[blaze::linear]
pub struct Bpg2Profile {
    branches: Vec<BranchEntropyEntry>,
    values: Vec<ValueProfileEntry>,
}

impl<'a> DropWith<Alloc<'a>> for Bpg2Profile {
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        self.values.drop_with(cx);
        self.branches.drop_with(cx);
    }
}

impl Bpg2Profile {
    /// Returns a zero-copy allocator-agnostic [`Bpg2View`] over this profile.
    #[inline]
    pub fn as_view(&self) -> Bpg2View<'_> {
        Bpg2View {
            branches: self.branches.as_slice(),
            values: self.values.as_slice(),
        }
    }

    #[inline]
    pub fn branches(&self) -> &[BranchEntropyEntry] {
        self.branches.as_slice()
    }

    #[inline]
    pub fn values(&self) -> &[ValueProfileEntry] {
        self.values.as_slice()
    }

    /// Returns the sorted slice of [`BranchEntropyEntry`] rows recorded for `body`
    /// (`[u8; 32]`, [`BodyId`], or [`Symbol`]).
    #[inline]
    pub fn body_branches(&self, body: impl Into<Bpg2BodyKey>) -> &[BranchEntropyEntry] {
        self.as_view().body_branches(body)
    }

    /// Looks up the branch-entropy entry for instruction `br_inst` in `body`.
    #[inline]
    pub fn branch_policy(&self, body: [u8; 32], br_inst: u32) -> Option<BranchEntropyEntry> {
        self.as_view().branch_policy(body, br_inst)
    }

    /// Looks up the branch-entropy entry for `br_inst` in `body` (`[u8; 32]`, [`BodyId`], or [`Symbol`]).
    #[inline]
    pub fn branch_policy_for(
        &self,
        body: impl Into<Bpg2BodyKey>,
        br_inst: u32,
    ) -> Option<BranchEntropyEntry> {
        self.as_view().branch_policy(body, br_inst)
    }

    /// Returns observed `(taken, not_taken)` counts for `br_inst` in `body` when `total() > 0`.
    #[inline]
    pub fn branch_counts(&self, body: impl Into<Bpg2BodyKey>, br_inst: u32) -> Option<(u64, u64)> {
        self.as_view().branch_counts(body, br_inst)
    }

    /// Returns observed branch-taken probability in permille (`0..=1000`) for `br_inst` in `body`.
    #[inline]
    pub fn branch_taken_permille(&self, body: impl Into<Bpg2BodyKey>, br_inst: u32) -> Option<u32> {
        self.as_view().branch_taken_permille(body, br_inst)
    }

    /// Looks up the [`BranchEntropyEntry`] for basic block `block`'s `Op::Br` terminator in `view`.
    #[inline]
    pub fn block_branch_policy(
        &self,
        view: &View<'_>,
        body: impl Into<Bpg2BodyKey>,
        block: usize,
    ) -> Option<BranchEntropyEntry> {
        self.as_view().block_branch_policy(view, body, block)
    }

    /// Returns observed `(taken, not_taken)` counts for `block`'s `Op::Br` terminator in `view`.
    #[inline]
    pub fn block_branch_counts(
        &self,
        view: &View<'_>,
        body: impl Into<Bpg2BodyKey>,
        block: usize,
    ) -> Option<(u64, u64)> {
        self.as_view().block_branch_counts(view, body, block)
    }

    /// Returns observed branch-taken probability in permille (`0..=1000`) for `block`'s `Op::Br`.
    #[inline]
    pub fn block_taken_permille(
        &self,
        view: &View<'_>,
        body: impl Into<Bpg2BodyKey>,
        block: usize,
    ) -> Option<u32> {
        self.as_view().block_taken_permille(view, body, block)
    }

    /// Returns `true` when `br_inst` in `body` should be if-converted at `threshold_permille`.
    #[inline]
    pub fn should_if_convert(
        &self,
        body: impl Into<Bpg2BodyKey>,
        br_inst: u32,
        threshold_permille: u32,
    ) -> bool {
        self.as_view().should_if_convert(body, br_inst, threshold_permille)
    }

    /// Returns `true` when `block`'s `Op::Br` terminator in `body` should be if-converted at
    /// `threshold_permille`.
    #[inline]
    pub fn should_if_convert_block(
        &self,
        view: &View<'_>,
        body: impl Into<Bpg2BodyKey>,
        block: usize,
        threshold_permille: u32,
    ) -> bool {
        self.as_view()
            .should_if_convert_block(view, body, block, threshold_permille)
    }

    /// Returns the sorted slice of value-specialization hints recorded for `body`.
    #[inline]
    pub fn hot_value_hints(&self, body: [u8; 32]) -> &[ValueProfileEntry] {
        self.as_view().hot_value_hints(body)
    }

    /// Returns the dominant [`ValueProfileEntry`] for `(body, param_idx)` iff its hit rate meets
    /// `min_permille` (e.g. [`DEFAULT_VALUE_SPEC_PERMILLE`] = 800‰).
    #[inline]
    pub fn should_specialize(
        &self,
        body: impl Into<Bpg2BodyKey>,
        param_idx: u16,
        min_permille: u32,
    ) -> Option<ValueProfileEntry> {
        self.as_view().should_specialize(body, param_idx, min_permille)
    }
}

fn read_bytes32(bytes: &[u8], off: usize) -> Option<[u8; 32]> {
    bytes.get(off..off.checked_add(32)?)?.try_into().ok()
}

fn read_u16_le(bytes: &[u8], off: usize) -> Option<u16> {
    let buf: [u8; 2] = bytes.get(off..off.checked_add(2)?)?.try_into().ok()?;
    Some(u16::from_le_bytes(buf))
}

fn read_u32_le(bytes: &[u8], off: usize) -> Option<u32> {
    let buf: [u8; 4] = bytes.get(off..off.checked_add(4)?)?.try_into().ok()?;
    Some(u32::from_le_bytes(buf))
}

fn read_u64_le(bytes: &[u8], off: usize) -> Option<u64> {
    let buf: [u8; 8] = bytes.get(off..off.checked_add(8)?)?.try_into().ok()?;
    Some(u64::from_le_bytes(buf))
}

impl Bpg2Profile {
    fn empty() -> Self {
        Self { branches: Vec::new(), values: Vec::new() }
    }

    fn guarded<'a>(
        branches: usize,
        values: usize,
        alloc: Alloc<'a>,
    ) -> Result<LinearGuard<Self, impl FnOnce(Self) + 'a>, Bpg2Error> {
        let mut profile = LinearGuard::new(Self::empty(), move |p| p.drop_with(alloc));
        with alloc = alloc {
            // Packed rows can fit the input slice while their aligned tables
            // exceed isize::MAX or the allocation budget.
            profile.branches.try_reserve_exact(branches).map_err(Bpg2Error::Allocation)?;
            profile.values.try_reserve_exact(values).map_err(Bpg2Error::Allocation)?;
        }
        Ok(profile)
    }

    /// Builds a deterministically sorted and deduplicated `BPG2` profile table.
    ///
    /// Duplicate `(body, br_inst)` branch entries and `(body, param_idx, hot_value)` value
    /// entries are coalesced by saturating addition. If either table cannot be
    /// allocated, return an empty profile so no partial hints are applied.
    pub fn new_in(
        raw_branches: &[BranchEntropyEntry],
        raw_values: &[ValueProfileEntry],
        alloc: Alloc<'_>,
    ) -> Self {
        let Ok(mut profile) = Self::guarded(raw_branches.len(), raw_values.len(), alloc) else {
            return Self::empty();
        };
        with alloc = alloc {
            profile.branches.extend_from_slice(raw_branches);
            profile.values.extend_from_slice(raw_values);
        }
        profile.coalesce();
        LinearGuard::dismiss(profile)
    }

    fn coalesce(&mut self) {
        let Self { branches, values }: &mut Self = self;
        branches.sort_unstable_by(|a, b| {
            a.body.cmp(&b.body).then_with(|| a.br_inst.cmp(&b.br_inst))
        });
        let mut bw: usize = 0;
        for br in 0..branches.len() {
            let Some(&entry) = branches.get(br) else {
                break;
            };
            if bw > 0 {
                if let Some(prev) = branches.get_mut(bw - 1) {
                    if prev.body == entry.body && prev.br_inst == entry.br_inst {
                        prev.taken = prev.taken.saturating_add(entry.taken);
                        prev.not_taken = prev.not_taken.saturating_add(entry.not_taken);
                        prev.mispredicts = prev.mispredicts.saturating_add(entry.mispredicts);
                        continue;
                    }
                }
            }
            // Each input row produces at most one output, so bw stays below len here.
            set_at(branches, bw, entry);
            bw = bw.strict_add(1);
        }
        branches.truncate(bw);

        values.sort_unstable_by(|a, b| {
            a.body
                .cmp(&b.body)
                .then_with(|| a.param_idx.cmp(&b.param_idx))
                .then_with(|| a.hot_value.cmp(&b.hot_value))
        });
        let mut vw: usize = 0;
        for vr in 0..values.len() {
            let Some(&entry) = values.get(vr) else {
                break;
            };
            if vw > 0 {
                if let Some(prev) = values.get_mut(vw - 1) {
                    if prev.body == entry.body
                        && prev.param_idx == entry.param_idx
                        && prev.hot_value == entry.hot_value
                    {
                        prev.hits = prev.hits.saturating_add(entry.hits);
                        prev.total = prev.total.saturating_add(entry.total);
                        continue;
                    }
                }
            }
            // The same one-row bound holds for value compaction.
            set_at(values, vw, entry);
            vw = vw.strict_add(1);
        }
        values.truncate(vw);
    }

    /// Cross-run exponential moving decay merge (`old * decay_num / decay_den + fresh`),
    /// dropping entries whose decayed observation counts reach zero (Rule 86).
    /// A zero denominator means one. Returns an empty profile on allocation failure.
    pub fn merge_decayed(&self, fresh: &Self, decay_num: u64, decay_den: u64, alloc: Alloc<'_>) -> Self {
        let den = core::num::NonZeroU128::new(u128::from(decay_den)).unwrap_or(core::num::NonZeroU128::MIN);
        let decay = |val: u64| -> u64 {
            u64::try_from(u128::from(val).strict_mul(u128::from(decay_num)) / den)
                .unwrap_or(u64::MAX)
        };
        let Some(branches) = self.branches.len().checked_add(fresh.branches.len()) else {
            return Self::empty();
        };
        let Some(values) = self.values.len().checked_add(fresh.values.len()) else {
            return Self::empty();
        };
        let Ok(mut merged) = Self::guarded(branches, values, alloc) else {
            return Self::empty();
        };
        with alloc = alloc {
            for e in self.branches.iter() {
                let taken: u64 = decay(e.taken);
                let not_taken: u64 = decay(e.not_taken);
                let mispredicts: u64 = decay(e.mispredicts);
                if taken > 0 || not_taken > 0 {
                    merged.branches.push(BranchEntropyEntry {
                        body: e.body,
                        br_inst: e.br_inst,
                        taken,
                        not_taken,
                        mispredicts,
                    });
                }
            }
            merged.branches.extend_from_slice(fresh.branches.as_slice());

            for e in self.values.iter() {
                let hits: u64 = decay(e.hits);
                let total: u64 = decay(e.total);
                if total > 0 {
                    merged.values.push(ValueProfileEntry {
                        body: e.body,
                        param_idx: e.param_idx,
                        hot_value: e.hot_value,
                        hits,
                        total,
                    });
                }
            }
            merged.values.extend_from_slice(fresh.values.as_slice());
        }
        merged.coalesce();
        LinearGuard::dismiss(merged)
    }

    /// Encodes this profile into a deterministic `BPG2` byte record sealed with a 32-byte
    /// domain-separated BLAKE3 integrity digest (Rule 25 & Rule 26).
    /// Returns zero bytes (an invalid record) if the counts or byte length do
    /// not fit or the output cannot be allocated.
    pub fn encode_bytes<'a>(&self, alloc: Alloc<'a>) -> blaze_own::Vec<u8, Alloc<'a>> {
        let (Ok(n_br), Ok(n_val), Some(total)) = (
            u32::try_from(self.branches.len()),
            u32::try_from(self.values.len()),
            record_len(self.branches.len(), self.values.len()),
        ) else {
            return blaze_own::Vec::new_in(alloc);
        };
        let Ok(mut out) = blaze_own::Vec::<u8, _>::try_with_capacity_in(total, alloc) else {
            return blaze_own::Vec::new_in(alloc);
        };
        out.extend_from_slice(&BPG2_MAGIC);
        out.extend_from_slice(&BPG2_VERSION.to_le_bytes());
        out.extend_from_slice(&n_br.to_le_bytes());
        out.extend_from_slice(&n_val.to_le_bytes());

        for e in self.branches.iter() {
            out.extend_from_slice(&e.body);
            out.extend_from_slice(&e.br_inst.to_le_bytes());
            out.extend_from_slice(&e.taken.to_le_bytes());
            out.extend_from_slice(&e.not_taken.to_le_bytes());
            out.extend_from_slice(&e.mispredicts.to_le_bytes());
        }
        for e in self.values.iter() {
            out.extend_from_slice(&e.body);
            out.extend_from_slice(&e.param_idx.to_le_bytes());
            out.extend_from_slice(&e.hot_value.to_le_bytes());
            out.extend_from_slice(&e.hits.to_le_bytes());
            out.extend_from_slice(&e.total.to_le_bytes());
        }

        let mut hasher: Hasher = Hasher::new_derive_key(BPG2_RECORD_DOMAIN);
        hasher.update(out.as_slice());
        let digest: [u8; 32] = hasher.finalize();
        out.extend_from_slice(&digest);
        out
    }

    /// Decodes and verifies a persisted `BPG2` profile record, checking magic, version,
    /// exact byte length (overflow-checked), BLAKE3 integrity digest and strictly increasing
    /// branch and value keys.
    pub fn decode_bytes(bytes: &[u8], alloc: Alloc<'_>) -> Result<Self, Bpg2Error> {
        if bytes.len() < BPG2_HEADER_BYTES + BPG2_TRAILER_BYTES {
            return Err(Bpg2Error::TooShort);
        }
        let magic: &[u8] = bytes.get(0..4).ok_or(Bpg2Error::TooShort)?;
        if magic != BPG2_MAGIC {
            return Err(Bpg2Error::BadMagic);
        }
        let version: u32 = read_u32_le(bytes, 4).ok_or(Bpg2Error::TooShort)?;
        if version != BPG2_VERSION {
            return Err(Bpg2Error::BadVersion(version));
        }
        let Ok(n_br) = usize::try_from(read_u32_le(bytes, 8).ok_or(Bpg2Error::TooShort)?) else {
            return Err(Bpg2Error::LengthMismatch);
        };
        let Ok(n_val) = usize::try_from(read_u32_le(bytes, 12).ok_or(Bpg2Error::TooShort)?) else {
            return Err(Bpg2Error::LengthMismatch);
        };

        let expected = record_len(n_br, n_val).ok_or(Bpg2Error::LengthMismatch)?;
        if bytes.len() != expected {
            return Err(Bpg2Error::LengthMismatch);
        }

        let payload_len = bytes.len().checked_sub(BPG2_TRAILER_BYTES).ok_or(Bpg2Error::LengthMismatch)?;
        let payload: &[u8] = bytes.get(..payload_len).ok_or(Bpg2Error::LengthMismatch)?;
        let trailer: &[u8] = bytes.get(payload_len..).ok_or(Bpg2Error::LengthMismatch)?;
        let mut hasher: Hasher = Hasher::new_derive_key(BPG2_RECORD_DOMAIN);
        hasher.update(payload);
        let expected_digest: [u8; 32] = hasher.finalize();
        if expected_digest.as_slice() != trailer {
            return Err(Bpg2Error::BadDigest);
        }

        let mut profile = Self::guarded(n_br, n_val, alloc)?;
        with alloc = alloc {
            // record_len establishes the exact number of whole chunks in each column.
            let data = payload.get(BPG2_HEADER_BYTES..).ok_or(Bpg2Error::LengthMismatch)?;
            let split = n_br.checked_mul(BPG2_BRANCH_BYTES).ok_or(Bpg2Error::LengthMismatch)?;
            let (branches, values) = data.split_at_checked(split).ok_or(Bpg2Error::LengthMismatch)?;
            for (row, chunk) in branches.chunks_exact(BPG2_BRANCH_BYTES).enumerate() {
                let body: [u8; 32] = read_bytes32(chunk, 0).ok_or(Bpg2Error::LengthMismatch)?;
                let br_inst: u32 = read_u32_le(chunk, 32).ok_or(Bpg2Error::LengthMismatch)?;
                if let Some(prev) = profile.branches.last() {
                    if (prev.body, prev.br_inst) >= (body, br_inst) {
                        return Err(Bpg2Error::NonCanonicalBranch(row));
                    }
                }
                let taken: u64 = read_u64_le(chunk, 36).ok_or(Bpg2Error::LengthMismatch)?;
                let not_taken: u64 = read_u64_le(chunk, 44).ok_or(Bpg2Error::LengthMismatch)?;
                let mispredicts: u64 = read_u64_le(chunk, 52).ok_or(Bpg2Error::LengthMismatch)?;
                profile.branches.push(BranchEntropyEntry {
                    body,
                    br_inst,
                    taken,
                    not_taken,
                    mispredicts,
                });
            }

            for (row, chunk) in values.chunks_exact(BPG2_VALUE_BYTES).enumerate() {
                let body: [u8; 32] = read_bytes32(chunk, 0).ok_or(Bpg2Error::LengthMismatch)?;
                let param_idx: u16 = read_u16_le(chunk, 32).ok_or(Bpg2Error::LengthMismatch)?;
                let hot_value: u64 = read_u64_le(chunk, 34).ok_or(Bpg2Error::LengthMismatch)?;
                if let Some(prev) = profile.values.last() {
                    if (prev.body, prev.param_idx, prev.hot_value) >= (body, param_idx, hot_value) {
                        return Err(Bpg2Error::NonCanonicalValue(row));
                    }
                }
                let hits: u64 = read_u64_le(chunk, 42).ok_or(Bpg2Error::LengthMismatch)?;
                let total: u64 = read_u64_le(chunk, 50).ok_or(Bpg2Error::LengthMismatch)?;
                profile.values.push(ValueProfileEntry {
                    body,
                    param_idx,
                    hot_value,
                    hits,
                    total,
                });
            }
        }
        Ok(LinearGuard::dismiss(profile))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn body_id(tag: u8) -> [u8; 32] {
        [tag; 32]
    }

    #[test]
    fn bpg2_roundtrip_corruption_and_policy_thresholds() -> Result<(), &'static str> {
        let alloc: Alloc<'_> = blaze_own::testing::heap().alloc();
        let b1: [u8; 32] = body_id(1);
        let b2: [u8; 32] = body_id(2);

        // 50% mispredict (500‰) -> if-convert; 0.5% mispredict (5‰) -> keep speculative.
        let unpredictable: BranchEntropyEntry = BranchEntropyEntry {
            body: b1,
            br_inst: 12,
            taken: 500,
            not_taken: 500,
            mispredicts: 500,
        };
        let predictable: BranchEntropyEntry = BranchEntropyEntry {
            body: b1,
            br_inst: 24,
            taken: 995,
            not_taken: 5,
            mispredicts: 5,
        };
        assert_eq!(unpredictable.mispredict_permille(), 500);
        assert!(unpredictable.should_if_convert(DEFAULT_IF_CONVERT_PERMILLE));
        assert_eq!(predictable.mispredict_permille(), 5);
        assert!(!predictable.should_if_convert(DEFAULT_IF_CONVERT_PERMILLE));

        // 95% invariant `stride == 1` -> specialize; 40% -> do not specialize.
        let hot_stride: ValueProfileEntry = ValueProfileEntry {
            body: b2,
            param_idx: 1,
            hot_value: 1,
            hits: 950,
            total: 1_000,
        };
        let cold_stride: ValueProfileEntry = ValueProfileEntry {
            body: b2,
            param_idx: 2,
            hot_value: 8,
            hits: 400,
            total: 1_000,
        };
        assert_eq!(hot_stride.hit_rate_permille(), 950);
        assert!(hot_stride.should_specialize(DEFAULT_VALUE_SPEC_PERMILLE));
        assert_eq!(cold_stride.hit_rate_permille(), 400);
        assert!(!cold_stride.should_specialize(DEFAULT_VALUE_SPEC_PERMILLE));

        // Build profile in unsorted order and verify deterministic round-trip encoding.
        let profile: Bpg2Profile = Bpg2Profile::new_in(
            &[predictable, unpredictable],
            &[cold_stride, hot_stride],
            alloc,
        );
        let prof: LinearGuard<Bpg2Profile, _> = LinearGuard::new(profile, |p| p.drop_with(alloc));
        let mut bytes = prof.encode_bytes(alloc);
        let decoded: LinearGuard<Bpg2Profile, _> = LinearGuard::new(
            Bpg2Profile::decode_bytes(&bytes, alloc).map_err(|_| "valid BPG2 rejected")?,
            |p| p.drop_with(alloc),
        );
        assert_eq!(decoded.branches(), prof.branches());
        assert_eq!(decoded.values(), prof.values());
        assert_eq!(decoded.encode_bytes(alloc).as_slice(), bytes.as_slice());

        // Lookup methods.
        let p_unpred: BranchEntropyEntry = decoded.branch_policy(b1, 12).ok_or("missing branch 12")?;
        assert!(p_unpred.should_if_convert(DEFAULT_IF_CONVERT_PERMILLE));
        let p_pred: BranchEntropyEntry = decoded.branch_policy(b1, 24).ok_or("missing branch 24")?;
        assert!(!p_pred.should_if_convert(DEFAULT_IF_CONVERT_PERMILLE));
        assert!(decoded.branch_policy(b1, 999).is_none());

        let hints: &[ValueProfileEntry] = decoded.hot_value_hints(b2);
        assert_eq!(hints.len(), 2);
        assert!(hints.first().is_some_and(|e| e.should_specialize(DEFAULT_VALUE_SPEC_PERMILLE)));
        assert!(hints.get(1).is_some_and(|e| !e.should_specialize(DEFAULT_VALUE_SPEC_PERMILLE)));

        // Corruption rejection: flipping any payload or digest byte fails BLAKE3 verification.
        *bytes.get_mut(20).ok_or("missing payload byte")? ^= 0x01;
        assert_eq!(decode_error(&bytes, alloc)?, Bpg2Error::BadDigest);

        // Bad magic & truncation checks.
        *bytes.get_mut(20).ok_or("missing payload byte")? ^= 0x01;
        *bytes.get_mut(3).ok_or("missing magic byte")? = b'1';
        assert_eq!(decode_error(&bytes, alloc)?, Bpg2Error::BadMagic);
        *bytes.get_mut(3).ok_or("missing magic byte")? = b'2';
        assert_eq!(decode_error(bytes.get(..10).ok_or("missing prefix")?, alloc)?, Bpg2Error::TooShort);
        Ok(())
    }

    fn decode_error(bytes: &[u8], alloc: Alloc<'_>) -> Result<Bpg2Error, &'static str> {
        match Bpg2Profile::decode_bytes(bytes, alloc) {
            Err(error) => Ok(error),
            Ok(profile) => {
                profile.drop_with(alloc);
                Err("malformed profile accepted")
            }
        }
    }

    #[test]
    fn empty_profile_and_invalid_header_lengths() -> Result<(), &'static str> {
        let alloc = blaze_own::testing::heap().alloc();
        let empty = Bpg2Profile::empty();
        let mut bytes = empty.encode_bytes(alloc);
        empty.drop_with(alloc);
        assert_eq!(bytes.len(), BPG2_HEADER_BYTES + BPG2_TRAILER_BYTES);
        let decoded = Bpg2Profile::decode_bytes(&bytes, alloc).map_err(|_| "empty record rejected")?;
        assert!(decoded.branches().is_empty() && decoded.values().is_empty());
        decoded.drop_with(alloc);

        *bytes.get_mut(4).ok_or("missing version")? = 2;
        assert_eq!(decode_error(&bytes, alloc)?, Bpg2Error::BadVersion(2));
        *bytes.get_mut(4).ok_or("missing version")? = 1;
        for start in [8usize, 12] {
            let end = start + 4;
            bytes.get_mut(start..end).ok_or("missing count")?.fill(0xff);
            assert_eq!(decode_error(&bytes, alloc)?, Bpg2Error::LengthMismatch);
            bytes.get_mut(start..end).ok_or("missing count")?.fill(0);
        }
        bytes.push(0);
        assert_eq!(decode_error(&bytes, alloc)?, Bpg2Error::LengthMismatch);
        assert_eq!(record_len(usize::MAX, 0), None);
        assert_eq!(record_len(0, usize::MAX), None);
        Ok(())
    }

    #[test]
    fn sealed_duplicate_branch_and_descending_values() -> Result<(), &'static str> {
        let alloc = blaze_own::testing::heap().alloc();
        let body = body_id(4);
        let branch = BranchEntropyEntry { body, br_inst: 1, taken: 1, not_taken: 0, mispredicts: 0 };
        let value = ValueProfileEntry { body, param_idx: 0, hot_value: 2, hits: 1, total: 1 };
        // Bypass new_in's sort and coalescing to exercise key checks after digest validation.
        let mut raw = Bpg2Profile::guarded(2, 2, alloc).map_err(|_| "profile allocation failed")?;
        with alloc = alloc {
            raw.branches.extend_from_slice(&[branch, branch]);
            raw.values.extend_from_slice(&[value, ValueProfileEntry { hot_value: 1, ..value }]);
        }
        let bytes = raw.encode_bytes(alloc);
        assert_eq!(decode_error(&bytes, alloc)?, Bpg2Error::NonCanonicalBranch(1));
        let short = bytes.get(..bytes.len().saturating_sub(1)).ok_or("missing record")?;
        assert_eq!(decode_error(short, alloc)?, Bpg2Error::LengthMismatch);
        raw.branches.truncate(1);
        let bytes = raw.encode_bytes(alloc);
        assert_eq!(decode_error(&bytes, alloc)?, Bpg2Error::NonCanonicalValue(1));
        Ok(())
    }

    #[test]
    fn coalescing_and_decay_saturate_or_drop_zero_rows() {
        let alloc = blaze_own::testing::heap().alloc();
        let body = body_id(5);
        let branch = BranchEntropyEntry {
            body, br_inst: 1, taken: u64::MAX, not_taken: 2, mispredicts: u64::MAX,
        };
        let value = ValueProfileEntry {
            body, param_idx: 0, hot_value: 1, hits: u64::MAX, total: u64::MAX,
        };
        let old = LinearGuard::new(
            Bpg2Profile::new_in(&[branch, branch], &[value, value], alloc),
            |p| p.drop_with(alloc),
        );
        assert_eq!(old.branches(), &[BranchEntropyEntry { not_taken: 4, ..branch }]);
        assert_eq!(old.values(), &[value]);
        assert_eq!(branch.total(), u64::MAX);
        let empty = LinearGuard::new(Bpg2Profile::empty(), |p| p.drop_with(alloc));
        let scaled = LinearGuard::new(old.merge_decayed(&empty, u64::MAX, 0, alloc), |p| p.drop_with(alloc));
        assert_eq!(scaled.branch_counts(body, 1), Some((u64::MAX, u64::MAX)));
        assert_eq!(scaled.values(), &[value]);
        let dropped = LinearGuard::new(old.merge_decayed(&empty, 0, 1, alloc), |p| p.drop_with(alloc));
        assert!(dropped.branches().is_empty() && dropped.values().is_empty());
    }

    #[test]
    fn maximum_counts_and_equal_hit_specialization() {
        let alloc: Alloc<'_> = blaze_own::testing::heap().alloc();
        let body: [u8; 32] = body_id(3);
        let branch: BranchEntropyEntry = BranchEntropyEntry {
            body,
            br_inst: 1,
            taken: u64::MAX,
            not_taken: u64::MAX,
            mispredicts: u64::MAX,
        };
        assert_eq!(branch.taken_permille(), 500);
        assert_eq!(branch.mispredict_permille(), 500);

        let small: ValueProfileEntry = ValueProfileEntry {
            body,
            param_idx: 0,
            hot_value: 1,
            hits: u64::MAX / 2,
            total: u64::MAX,
        };
        let large: ValueProfileEntry = ValueProfileEntry { hot_value: 2, total: small.hits, ..small };
        let old: LinearGuard<Bpg2Profile, _> = LinearGuard::new(
            Bpg2Profile::new_in(&[branch], &[large, small], alloc),
            |p| p.drop_with(alloc),
        );
        assert_eq!(old.should_specialize(body, 0, 400), Some(small));
        let empty: LinearGuard<Bpg2Profile, _> = LinearGuard::new(
            Bpg2Profile::new_in(&[], &[], alloc),
            |p| p.drop_with(alloc),
        );
        let merged: LinearGuard<Bpg2Profile, _> = LinearGuard::new(
            old.merge_decayed(&empty, 2, 3, alloc),
            |p| p.drop_with(alloc),
        );
        let expected: u64 = (u64::MAX / 3) * 2;
        assert_eq!(merged.branch_counts(body, 1), Some((expected, expected)));
        assert_eq!(merged.branch_policy(body, 1).map(|e| e.mispredicts), Some(expected));
        assert_eq!(merged.values().first().map(|e| e.total), Some(expected));
    }

    #[test]
    fn bpg2_lookup_helpers_by_body_id_symbol_and_block() -> Result<(), &'static str> {
        use blaze_lir::{
            Flags, IntCond, Ty,
            builder::{Builder, Full, Param, Variadic},
            func::{BlockKind, Conv},
        };

        let alloc: Alloc<'_> = blaze_own::testing::heap().alloc();
        let mut b: Builder<Alloc<'_>, Full> = Builder::new_in(64, alloc);
        let sig: blaze_lir::func::SigId = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
        b.set_signature(sig);
        let entry: Block = b.create_block(BlockKind::Normal);
        let arm_a: Block = b.create_block(BlockKind::Normal);
        let arm_b: Block = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let x: blaze_lir::Value = b.param(Ty::I64);
        let zero: blaze_lir::Value = b.iconst(Ty::I64, 0);
        let cmp: blaze_lir::Value = b.icmp(IntCond::Eq, x, zero);
        b.br(Flags::NONE, cmp, (arm_a, &[]), (arm_b, &[]));
        b.begin(arm_a);
        let c1: blaze_lir::Value = b.iconst(Ty::I64, 1);
        b.ret(&[c1]);
        b.begin(arm_b);
        let c2: blaze_lir::Value = b.iconst(Ty::I64, 2);
        b.ret(&[c2]);
        let func: blaze_lir::Func<Alloc<'_>> = b.finish_checked().map_err(|_| "invalid diamond LIR")?;
        let view: View<'_> = func.view();
        let entry_br: u32 = u32::try_from(view.terminator(Block(0))).map_err(|_| "br_inst overflow")?;

        let sym: Symbol = Symbol::of_name("demo::branch_fn");
        let bid: BodyId = BodyId(sym.0);
        let profile: Bpg2Profile = Bpg2Profile::new_in(
            &[
                BranchEntropyEntry {
                    body: sym.0,
                    br_inst: entry_br,
                    taken: 250,
                    not_taken: 750,
                    mispredicts: 120,
                },
                BranchEntropyEntry {
                    body: sym.0,
                    br_inst: entry_br + 100,
                    taken: 0,
                    not_taken: 0,
                    mispredicts: 0,
                },
            ],
            &[
                ValueProfileEntry {
                    body: sym.0,
                    param_idx: 0,
                    hot_value: 1,
                    hits: 850,
                    total: 1_000,
                },
                ValueProfileEntry {
                    body: sym.0,
                    param_idx: 0,
                    hot_value: 2,
                    hits: 900,
                    total: 1_000,
                },
                ValueProfileEntry {
                    body: sym.0,
                    param_idx: 1,
                    hot_value: 7,
                    hits: 500,
                    total: 1_000,
                },
            ],
            alloc,
        );
        let prof: LinearGuard<Bpg2Profile, _> = LinearGuard::new(profile, |p| p.drop_with(alloc));

        // Queries work uniformly across `[u8; 32]`, `BodyId`, and `Symbol`.
        assert_eq!(prof.branch_counts(sym, entry_br), Some((250, 750)));
        assert_eq!(prof.branch_counts(bid, entry_br), Some((250, 750)));
        assert_eq!(prof.branch_taken_permille(sym, entry_br), Some(250));
        assert_eq!(prof.branch_counts(sym, entry_br + 100), None);
        assert_eq!(prof.branch_taken_permille(sym, entry_br + 100), None);

        // Block-indexed lookup resolves block 0's `Op::Br`, and returns `None` for non-`Op::Br` blocks.
        assert_eq!(prof.block_branch_counts(&view, bid, 0), Some((250, 750)));
        assert_eq!(prof.block_taken_permille(&view, sym, 0), Some(250));
        assert_eq!(prof.block_branch_counts(&view, bid, 1), None);
        assert_eq!(prof.block_branch_counts(&view, bid, 99), None);

        // Entropy-guided if-conversion check (120 / 1000 = 120‰ >= 30‰).
        assert!(prof.should_if_convert(sym, entry_br, DEFAULT_IF_CONVERT_PERMILLE));
        assert!(prof.should_if_convert_block(&view, bid, 0, DEFAULT_IF_CONVERT_PERMILLE));
        assert!(!prof.should_if_convert_block(&view, bid, 0, 200));
        assert!(!prof.should_if_convert_block(&view, bid, 1, DEFAULT_IF_CONVERT_PERMILLE));

        // Value specialization selects the highest-hit dominant candidate for `param_idx = 0`.
        let spec0: ValueProfileEntry = prof
            .should_specialize(sym, 0, DEFAULT_VALUE_SPEC_PERMILLE)
            .ok_or("param 0 did not qualify for specialization")?;
        assert_eq!(spec0.hot_value, 2);
        assert_eq!(spec0.hits, 900);
        assert!(prof.should_specialize(bid, 1, DEFAULT_VALUE_SPEC_PERMILLE).is_none());
        assert!(prof.should_specialize(bid, 2, DEFAULT_VALUE_SPEC_PERMILLE).is_none());
        Ok(())
    }
}
