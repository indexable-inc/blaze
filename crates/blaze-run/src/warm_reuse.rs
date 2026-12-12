//! Sans-IO zero-re-JIT warm-launch and incremental slot-reuse planner.
//!
//! Decides how a `blaze run` / `blaze test` launch reuses a previously persisted warm JIT image
//! (`BZEX01`) without touching the filesystem, clock, or global allocator:
//!
//! - **Case 1 (`CertMatch::Today` — unchanged rerun):** Even when `sota_slot_count == 0`, if
//!   `target_abi_digest`, `pgo_digest`, and `sota_tier_epoch` match, emits
//!   [`WarmLaunchAction::DirectMmap`] with `skip_body_ids: true`, `skip_sota_cas_rescan: true`,
//!   and `skip_image_rewrite: true` — **zero re-JIT, zero SOTA CAS rescan, zero image rewrite,
//!   zero heap allocations**.
//! - **Case 2 (`CertMatch::Other` or changed `pgo_digest` / `sota_tier_epoch`):** Diffs
//!   `prev_image.slots` against `current_slots` by `(symbol_digest, code_key)` in deterministic
//!   ascending `symbol_digest` order (Rule 25). Every unchanged slot is carried forward
//!   ([`SlotDisposition::CarryForwardFromPrevImage`]), preserving its compiled Fast/SOTA machine
//!   code; only changed/new slots are classified [`SlotDisposition::CompileAndPlace`] and only
//!   newly hot (or stale-epoch SOTA) slots are classified [`SlotDisposition::PromoteToSota`].
//! - **Case 3 (cold / incompatible ABI):** Emits [`WarmLaunchAction::ColdBuild`].
//!
//! Pure `#![no_std]`, `#![forbid(unsafe_code)]`, `#![blaze::sans_io]`, zero `core::fmt`, zero
//! `as` casts, zero stored allocators (`UnmanagedVec` + `BrandedAlloc` + `DropWith`).

#![blaze::sans_io]
#![forbid(unsafe_code)]

use core::alloc::Allocator;
use core::cmp::Ordering;

use blaze_own::planted::{NoPlant, Planted};
use blaze_own::{BrandedAlloc, DropWith, LinearGuard, UnmanagedVec};

/// Target ABI, `.blzpgo` profile digest, and optimizer-tier epoch identifying a persisted warm image.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct WarmImageIdentity {
    pub target_abi_digest: [u8; 32],
    pub pgo_digest: [u8; 32],
    pub sota_tier_epoch: u32,
}

/// A full image key commits to the certificate and ordered symbol/code-key manifest.
/// Its CAS target can still change independently when optimized bodies are published.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct WarmCheckpoint {
    pub identity: WarmImageIdentity,
    pub manifest: [u8; 32],
    pub image: [u8; 32],
}

/// Changes known without consulting any individual symbol.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum CheckpointDelta {
    Unchanged,
    TierPolicy,
    Slots,
    Cold,
}

/// Only an exact match proves that the slot delta is empty.
pub fn plan_checkpoint(previous: Option<WarmCheckpoint>, current: WarmCheckpoint) -> CheckpointDelta {
    let Some(previous) = previous else { return CheckpointDelta::Cold };
    if previous.identity.target_abi_digest != current.identity.target_abi_digest {
        CheckpointDelta::Cold
    } else if previous.manifest != current.manifest || previous.image != current.image {
        CheckpointDelta::Slots
    } else if previous.identity != current.identity {
        CheckpointDelta::TierPolicy
    } else {
        CheckpointDelta::Unchanged
    }
}

/// Sorted fixed-width rows in a persisted index. A hit is a scheduling hint only.
/// A caller must still verify the current body and its assumptions before reuse.
#[derive(Clone, Copy)]
pub struct WarmSlotIndex<'a>(&'a [[u8; 68]]);

impl<'a> WarmSlotIndex<'a> {
    pub fn read(bytes: &'a [u8]) -> Option<Self> {
        let (rows, tail) = bytes.as_chunks::<68>();
        tail.is_empty().then_some(Self(rows))
    }

    pub fn row(symbol: [u8; 32], slot: u32, key: [u8; 32]) -> [u8; 68] {
        let mut row = [0; 68];
        row[..32].copy_from_slice(&symbol);
        row[32..36].copy_from_slice(&slot.to_le_bytes());
        row[36..].copy_from_slice(&key);
        row
    }

    pub fn lookup(self, symbol: &[u8; 32]) -> Option<(u32, [u8; 32])> {
        let pos = self.0.binary_search_by(|row| row[..32].cmp(symbol)).ok()?;
        let row = self.0.get(pos)?;
        Some((u32::from_le_bytes(row[32..36].try_into().ok()?), row[36..].try_into().ok()?))
    }

    /// The index records base keys only. Never infer optimized code from an index hit.
    pub fn baseline(self, symbol_digest: [u8; 32]) -> Option<PlacedSlotRecord> {
        let (_, code_key) = self.lookup(&symbol_digest)?;
        Some(PlacedSlotRecord {
            symbol_digest,
            code_key,
            tier: PlacedTier::Fast,
            sota_scanned: false,
        })
    }
}

/// Compilation tier of one placed slot inside a warm JIT image.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
pub enum PlacedTier {
    /// Baseline fast-tier body.
    Fast = 0,
    /// Cross-function optimized (Tier-1/Tier-2 SOTA/Optimizer) body.
    Sota = 1,
}

/// One placed slot recorded in a persisted warm JIT image.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct PlacedSlotRecord {
    pub symbol_digest: [u8; 32],
    pub code_key: [u8; 32],
    pub tier: PlacedTier,
    pub sota_scanned: bool,
}

/// Borrowed view of a previously persisted warm JIT image.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct PrevWarmImage<'a> {
    pub identity: WarmImageIdentity,
    pub slots: &'a [PlacedSlotRecord],
}

impl PrevWarmImage<'_> {
    /// Number of slots currently placed at [`PlacedTier::Sota`].
    #[inline]
    pub fn sota_slot_count(&self) -> usize {
        self.slots
            .iter()
            .filter(|slot| slot.tier == PlacedTier::Sota)
            .count()
    }
}

/// Whether the current build certificate matches the persisted warm image (`Held::Today` vs
/// `Held::Other`).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum CertMatch {
    /// Unchanged sources (`Held::Today`).
    Today,
    /// Incremental edit or another checkout (`Held::Other`).
    Other,
}

/// Desired slot specification for the current launch.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct CurrentSlotSpec {
    pub symbol_digest: [u8; 32],
    pub code_key: [u8; 32],
    pub desired_tier: PlacedTier,
}

/// Disposition assigned to a single slot during an incremental warm-launch patch.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum SlotDisposition {
    /// Reuse the already-compiled slot bytes directly from the previous warm image.
    CarryForwardFromPrevImage,
    /// Compile the body from scratch (new symbol, changed `code_key`, or invalidated tier) and place it.
    CompileAndPlace,
    /// Carry forward or re-optimize the unchanged body from Fast (or stale-epoch SOTA) into SOTA.
    PromoteToSota,
}

/// One planned slot entry in [`WarmLaunchAction::PatchImage`].
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct PlannedSlot {
    pub symbol_digest: [u8; 32],
    pub code_key: [u8; 32],
    pub tier: PlacedTier,
    pub disposition: SlotDisposition,
}

/// Error returned by [`plan_warm_launch`] when input slot manifests are malformed or allocation fails.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub enum WarmReuseError {
    DuplicatePrevSymbol { symbol_digest: [u8; 32] },
    DuplicateCurrentSymbol { symbol_digest: [u8; 32] },
    AllocFailure,
}

/// Action selected by [`plan_warm_launch`].
#[blaze::linear]
pub enum WarmLaunchAction<'id> {
    /// Unchanged rerun: map the previous warm image directly without re-JIT, SOTA CAS rescan,
    /// or image rewrite.
    DirectMmap {
        skip_body_ids: bool,
        skip_sota_cas_rescan: bool,
        skip_image_rewrite: bool,
    },
    /// Incremental edit or PGO/epoch update: carry forward unchanged slots and compile/promote only deltas.
    PatchImage {
        carry_forward: UnmanagedVec<'id, PlannedSlot>,
        recompile: UnmanagedVec<'id, PlannedSlot>,
        promote: UnmanagedVec<'id, PlannedSlot>,
    },
    /// Cold start or incompatible target ABI: build the image from scratch.
    ColdBuild,
}

impl<'id> WarmLaunchAction<'id> {
    /// Frees any branded vectors held by this action.
    #[inline]
    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        match self {
            WarmLaunchAction::DirectMmap { .. } | WarmLaunchAction::ColdBuild => {}
            WarmLaunchAction::PatchImage { carry_forward, recompile, promote } => {
                carry_forward.free(alloc);
                recompile.free(alloc);
                promote.free(alloc);
            }
        }
    }
}

impl<'b, 'id, A: Allocator> DropWith<&'b BrandedAlloc<'id, A>> for WarmLaunchAction<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'b BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

/// Complete warm-launch plan returned by [`plan_warm_launch`].
#[blaze::linear]
pub struct WarmLaunchPlan<'id> {
    pub identity: WarmImageIdentity,
    pub action: WarmLaunchAction<'id>,
}

impl<'id> WarmLaunchPlan<'id> {
    #[inline]
    pub const fn is_direct_mmap(&self) -> bool {
        matches!(self.action, WarmLaunchAction::DirectMmap { .. })
    }

    #[inline]
    pub const fn is_cold_build(&self) -> bool {
        matches!(self.action, WarmLaunchAction::ColdBuild)
    }

    #[inline]
    pub fn carry_forward_count(&self) -> usize {
        match &self.action {
            WarmLaunchAction::PatchImage { carry_forward, .. } => carry_forward.len(),
            WarmLaunchAction::DirectMmap { .. } | WarmLaunchAction::ColdBuild => 0,
        }
    }

    #[inline]
    pub fn recompile_count(&self) -> usize {
        match &self.action {
            WarmLaunchAction::PatchImage { recompile, .. } => recompile.len(),
            WarmLaunchAction::DirectMmap { .. } | WarmLaunchAction::ColdBuild => 0,
        }
    }

    #[inline]
    pub fn promote_count(&self) -> usize {
        match &self.action {
            WarmLaunchAction::PatchImage { promote, .. } => promote.len(),
            WarmLaunchAction::DirectMmap { .. } | WarmLaunchAction::ColdBuild => 0,
        }
    }

    /// Consumes this plan, freeing all branded storage in `alloc`.
    #[inline]
    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        self.action.free(alloc);
    }
}

impl<'b, 'id, A: Allocator> DropWith<&'b BrandedAlloc<'id, A>> for WarmLaunchPlan<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'b BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

/// Typed planted-bug controls for deterministic simulation verification (Rule 43).
#[cfg(test)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum WarmReusePlant {
    None,
    /// Omits the `sota_tier_epoch` equality check on `DirectMmap` and SOTA carry-forward.
    IgnoreSotaTierEpoch,
    /// Omits the `pgo_digest` equality check on `DirectMmap`.
    IgnorePgoDigest,
    /// Legacy bug: refuses `DirectMmap` when `prev_image.sota_slot_count() == 0`.
    RequireNonZeroSotaForDirectMmap,
    /// Legacy bug: discards all previous slots on `CertMatch::Other` instead of carrying them forward.
    DiscardSlotsOnHeldOther,
    /// Omits the `target_abi_digest` compatibility check.
    IgnoreTargetAbi,
}

#[cfg(test)]
impl blaze_own::planted::Plants for WarmReusePlant {}

#[cfg(not(test))]
#[derive(Clone, Copy, PartialEq, Eq)]
enum WarmReusePlant {
    None,
    IgnoreSotaTierEpoch,
    IgnorePgoDigest,
    RequireNonZeroSotaForDirectMmap,
    DiscardSlotsOnHeldOther,
    IgnoreTargetAbi,
}

#[cfg(not(test))]
impl blaze_own::planted::Plants for WarmReusePlant {}

/// Plans how a launch reuses `prev_image` given `current_cert_hit`, `current_slots`, and
/// `current_identity`.
///
/// Pure, deterministic, input-order independent, zero ambient IO/clock/allocator state.
pub fn plan_warm_launch<'id, A: Allocator>(
    prev_image: Option<PrevWarmImage<'_>>,
    current_cert_hit: CertMatch,
    current_slots: &[CurrentSlotSpec],
    current_identity: WarmImageIdentity,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<WarmLaunchPlan<'id>, WarmReuseError> {
    plan_warm_launch_planted(
        prev_image,
        current_cert_hit,
        current_slots,
        current_identity,
        alloc,
        NoPlant,
    )
}

pub(crate) fn plan_warm_launch_planted<'id, A: Allocator>(
    prev_image: Option<PrevWarmImage<'_>>,
    current_cert_hit: CertMatch,
    current_slots: &[CurrentSlotSpec],
    current_identity: WarmImageIdentity,
    alloc: &BrandedAlloc<'id, A>,
    plant: impl Planted<WarmReusePlant>,
) -> Result<WarmLaunchPlan<'id>, WarmReuseError> {
    // Case 3: No previous image or incompatible target ABI -> ColdBuild.
    let Some(prev) = prev_image else {
        return Ok(WarmLaunchPlan {
            identity: current_identity,
            action: WarmLaunchAction::ColdBuild,
        });
    };

    let abi_matches = plant.has(WarmReusePlant::IgnoreTargetAbi)
        || prev.identity.target_abi_digest == current_identity.target_abi_digest;
    if !abi_matches {
        return Ok(WarmLaunchPlan {
            identity: current_identity,
            action: WarmLaunchAction::ColdBuild,
        });
    }

    let epoch_matches = plant.has(WarmReusePlant::IgnoreSotaTierEpoch)
        || prev.identity.sota_tier_epoch == current_identity.sota_tier_epoch;
    let pgo_matches = plant.has(WarmReusePlant::IgnorePgoDigest)
        || prev.identity.pgo_digest == current_identity.pgo_digest;

    // Case 1: Unchanged rerun (`Held::Today`) with matching ABI, PGO digest, and SOTA tier epoch.
    // Even when `prev.sota_slot_count() == 0`, skip body IDs, SOTA CAS rescan, and image rewrite.
    if current_cert_hit == CertMatch::Today && epoch_matches && pgo_matches {
        let blocked_by_legacy_zero_sota_bug =
            plant.has(WarmReusePlant::RequireNonZeroSotaForDirectMmap)
                && prev.sota_slot_count() == 0;
        if !blocked_by_legacy_zero_sota_bug {
            return Ok(WarmLaunchPlan {
                identity: current_identity,
                action: WarmLaunchAction::DirectMmap {
                    skip_body_ids: true,
                    skip_sota_cas_rescan: true,
                    skip_image_rewrite: true,
                },
            });
        }
    }

    // Case 2: Incremental slot diff by `(symbol_digest, code_key)`.
    let mut prev_sorted = LinearGuard::new(
        UnmanagedVec::new(),
        move |v: UnmanagedVec<'id, PlacedSlotRecord>| v.free(alloc),
    );
    let prev_slice = if prev.slots.is_sorted_by_key(|row| row.symbol_digest) {
        prev.slots
    } else {
        prev_sorted
            .try_extend_from_slice(alloc, prev.slots)
            .map_err(|_| WarmReuseError::AllocFailure)?;
        prev_sorted.sort_unstable_by_key(|row| row.symbol_digest);
        prev_sorted.as_slice()
    };
    ensure_unique_prev(prev_slice)?;

    let mut cur_sorted = LinearGuard::new(
        alloc_vec(alloc, current_slots.len())?,
        move |v: UnmanagedVec<'id, CurrentSlotSpec>| v.free(alloc),
    );
    cur_sorted
        .try_extend_from_slice(alloc, current_slots)
        .map_err(|_| WarmReuseError::AllocFailure)?;
    cur_sorted.sort_unstable_by(|a, b| a.symbol_digest.cmp(&b.symbol_digest));
    ensure_unique_current(cur_sorted.as_slice())?;

    let mut carry_forward = LinearGuard::new(
        UnmanagedVec::new(),
        move |v: UnmanagedVec<'id, PlannedSlot>| v.free(alloc),
    );
    let mut recompile = LinearGuard::new(
        UnmanagedVec::new(),
        move |v: UnmanagedVec<'id, PlannedSlot>| v.free(alloc),
    );
    let mut promote = LinearGuard::new(
        UnmanagedVec::new(),
        move |v: UnmanagedVec<'id, PlannedSlot>| v.free(alloc),
    );

    let discard_on_other =
        plant.has(WarmReusePlant::DiscardSlotsOnHeldOther) && current_cert_hit == CertMatch::Other;

    let cur_slice = cur_sorted.as_slice();
    let mut prev_idx: usize = 0;

    for &cur in cur_slice {
        while let Some(p) = prev_slice.get(prev_idx) {
            if p.symbol_digest < cur.symbol_digest {
                prev_idx += 1;
            } else {
                break;
            }
        }

        let matched_prev = if discard_on_other {
            None
        } else {
            prev_slice
                .get(prev_idx)
                .copied()
                .filter(|p| p.symbol_digest == cur.symbol_digest)
        };

        match matched_prev {
            Some(p) if p.code_key == cur.code_key => match (p.tier, cur.desired_tier) {
                (PlacedTier::Sota, _) if epoch_matches => {
                    carry_forward
                        .try_push(
                            alloc,
                            PlannedSlot {
                                symbol_digest: cur.symbol_digest,
                                code_key: cur.code_key,
                                tier: PlacedTier::Sota,
                                disposition: SlotDisposition::CarryForwardFromPrevImage,
                            },
                        )
                        .map_err(|_| WarmReuseError::AllocFailure)?;
                }
                (PlacedTier::Sota, PlacedTier::Sota) => {
                    // SOTA tier epoch changed: re-optimize under the new epoch.
                    promote
                        .try_push(
                            alloc,
                            PlannedSlot {
                                symbol_digest: cur.symbol_digest,
                                code_key: cur.code_key,
                                tier: PlacedTier::Sota,
                                disposition: SlotDisposition::PromoteToSota,
                            },
                        )
                        .map_err(|_| WarmReuseError::AllocFailure)?;
                }
                (PlacedTier::Sota, PlacedTier::Fast) => {
                    // Stale-epoch SOTA slot downgraded to Fast: recompile cleanly at Fast.
                    recompile
                        .try_push(
                            alloc,
                            PlannedSlot {
                                symbol_digest: cur.symbol_digest,
                                code_key: cur.code_key,
                                tier: PlacedTier::Fast,
                                disposition: SlotDisposition::CompileAndPlace,
                            },
                        )
                        .map_err(|_| WarmReuseError::AllocFailure)?;
                }
                (PlacedTier::Fast, PlacedTier::Fast) => {
                    carry_forward
                        .try_push(
                            alloc,
                            PlannedSlot {
                                symbol_digest: cur.symbol_digest,
                                code_key: cur.code_key,
                                tier: PlacedTier::Fast,
                                disposition: SlotDisposition::CarryForwardFromPrevImage,
                            },
                        )
                        .map_err(|_| WarmReuseError::AllocFailure)?;
                }
                (PlacedTier::Fast, PlacedTier::Sota) => {
                    promote
                        .try_push(
                            alloc,
                            PlannedSlot {
                                symbol_digest: cur.symbol_digest,
                                code_key: cur.code_key,
                                tier: PlacedTier::Sota,
                                disposition: SlotDisposition::PromoteToSota,
                            },
                        )
                        .map_err(|_| WarmReuseError::AllocFailure)?;
                }
            },
            _ => {
                recompile
                    .try_push(
                        alloc,
                        PlannedSlot {
                            symbol_digest: cur.symbol_digest,
                            code_key: cur.code_key,
                            tier: cur.desired_tier,
                            disposition: SlotDisposition::CompileAndPlace,
                        },
                    )
                    .map_err(|_| WarmReuseError::AllocFailure)?;
            }
        }
    }

    Ok(WarmLaunchPlan {
        identity: current_identity,
        action: WarmLaunchAction::PatchImage {
            carry_forward: LinearGuard::dismiss(carry_forward),
            recompile: LinearGuard::dismiss(recompile),
            promote: LinearGuard::dismiss(promote),
        },
    })
}

#[inline]
fn alloc_vec<'id, T, A: Allocator>(
    alloc: &BrandedAlloc<'id, A>,
    cap: usize,
) -> Result<UnmanagedVec<'id, T>, WarmReuseError> {
    UnmanagedVec::try_with_capacity_in(alloc, cap).map_err(|_| WarmReuseError::AllocFailure)
}

fn ensure_unique_prev(sorted: &[PlacedSlotRecord]) -> Result<(), WarmReuseError> {
    let mut prev_sym: Option<[u8; 32]> = None;
    for row in sorted {
        if let Some(prev) = prev_sym
            && prev.cmp(&row.symbol_digest) == Ordering::Equal
        {
            return Err(WarmReuseError::DuplicatePrevSymbol { symbol_digest: row.symbol_digest });
        }
        prev_sym = Some(row.symbol_digest);
    }
    Ok(())
}

fn ensure_unique_current(sorted: &[CurrentSlotSpec]) -> Result<(), WarmReuseError> {
    let mut prev_sym: Option<[u8; 32]> = None;
    for row in sorted {
        if let Some(prev) = prev_sym
            && prev.cmp(&row.symbol_digest) == Ordering::Equal
        {
            return Err(WarmReuseError::DuplicateCurrentSymbol { symbol_digest: row.symbol_digest });
        }
        prev_sym = Some(row.symbol_digest);
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// Tests & 256-seed DST with planted-bug controls (Rule 43)
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use core::fmt;
    use std::collections::BTreeMap;

    use blaze_own::testing::{Counting, heap};
    use blaze_own::{BrandedAlloc, LinearGuard, with_brand};
    use blaze_sim::{Broken, Config, Tape, controls, plants};

    fn must_ok<#[blaze::linear] T, E>(res: Result<T, E>, msg: &str) -> T {
        match res {
            Ok(v) => v,
            Err(_) => panic!("{msg}"),
        }
    }

    use super::{
        CertMatch, CurrentSlotSpec, PlacedSlotRecord, PlacedTier, PlannedSlot, PrevWarmImage,
        SlotDisposition, WarmImageIdentity, WarmLaunchAction, WarmReuseError, WarmReusePlant,
        plan_warm_launch, plan_warm_launch_planted,
    };

    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    enum WarmReuseBroken {
        ExpectedColdBuildOnAbiMismatch,
        ExpectedDirectMmapOnMatchingToday,
        UnexpectedDirectMmapOnStaleEpoch,
        UnexpectedDirectMmapOnStalePgo,
        PatchSlotsDivergedFromOracle,
        InputOrderChangedPlan,
    }

    impl fmt::Display for WarmReuseBroken {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            match *self {
                WarmReuseBroken::ExpectedColdBuildOnAbiMismatch => {
                    write!(f, "target_abi_digest mismatch did not produce ColdBuild")
                }
                WarmReuseBroken::ExpectedDirectMmapOnMatchingToday => {
                    write!(f, "matching CertMatch::Today did not produce DirectMmap")
                }
                WarmReuseBroken::UnexpectedDirectMmapOnStaleEpoch => {
                    write!(f, "DirectMmap was emitted despite changed sota_tier_epoch")
                }
                WarmReuseBroken::UnexpectedDirectMmapOnStalePgo => {
                    write!(f, "DirectMmap was emitted despite changed pgo_digest")
                }
                WarmReuseBroken::PatchSlotsDivergedFromOracle => {
                    write!(f, "PatchImage slot dispositions diverged from reference oracle")
                }
                WarmReuseBroken::InputOrderChangedPlan => {
                    write!(f, "reversing input slices changed the planned slots")
                }
            }
        }
    }

    plants! {
        impl WarmReusePlant breaks WarmReuseBroken {
            None,
            IgnoreSotaTierEpoch => WarmReuseBroken::UnexpectedDirectMmapOnStaleEpoch,
            IgnorePgoDigest => WarmReuseBroken::UnexpectedDirectMmapOnStalePgo,
            RequireNonZeroSotaForDirectMmap => WarmReuseBroken::ExpectedDirectMmapOnMatchingToday,
            DiscardSlotsOnHeldOther => WarmReuseBroken::PatchSlotsDivergedFromOracle,
            IgnoreTargetAbi => WarmReuseBroken::ExpectedColdBuildOnAbiMismatch,
        }
    }

    fn digest_u32(tag: u8, n: u32) -> [u8; 32] {
        let mut out = [0u8; 32];
        out[0] = tag;
        out[1..5].copy_from_slice(&n.to_le_bytes());
        out[31] = tag.wrapping_mul(29);
        out
    }

    fn reference_patch_buckets(
        prev: PrevWarmImage<'_>,
        current_slots: &[CurrentSlotSpec],
        current_identity: WarmImageIdentity,
    ) -> (
        std::vec::Vec<PlannedSlot>,
        std::vec::Vec<PlannedSlot>,
        std::vec::Vec<PlannedSlot>,
    ) {
        let epoch_matches = prev.identity.sota_tier_epoch == current_identity.sota_tier_epoch;
        let prev_map: BTreeMap<[u8; 32], PlacedSlotRecord> =
            prev.slots.iter().copied().map(|r| (r.symbol_digest, r)).collect();
        let mut sorted_cur = current_slots.to_vec();
        sorted_cur.sort_by_key(|c| c.symbol_digest);

        let mut carry = std::vec::Vec::new();
        let mut recomp = std::vec::Vec::new();
        let mut promo = std::vec::Vec::new();
        for cur in sorted_cur {
            match prev_map.get(&cur.symbol_digest).copied() {
                Some(p) if p.code_key == cur.code_key => match (p.tier, cur.desired_tier) {
                    (PlacedTier::Sota, _) if epoch_matches => carry.push(PlannedSlot {
                        symbol_digest: cur.symbol_digest,
                        code_key: cur.code_key,
                        tier: PlacedTier::Sota,
                        disposition: SlotDisposition::CarryForwardFromPrevImage,
                    }),
                    (PlacedTier::Sota, PlacedTier::Sota) => promo.push(PlannedSlot {
                        symbol_digest: cur.symbol_digest,
                        code_key: cur.code_key,
                        tier: PlacedTier::Sota,
                        disposition: SlotDisposition::PromoteToSota,
                    }),
                    (PlacedTier::Sota, PlacedTier::Fast) => recomp.push(PlannedSlot {
                        symbol_digest: cur.symbol_digest,
                        code_key: cur.code_key,
                        tier: PlacedTier::Fast,
                        disposition: SlotDisposition::CompileAndPlace,
                    }),
                    (PlacedTier::Fast, PlacedTier::Fast) => carry.push(PlannedSlot {
                        symbol_digest: cur.symbol_digest,
                        code_key: cur.code_key,
                        tier: PlacedTier::Fast,
                        disposition: SlotDisposition::CarryForwardFromPrevImage,
                    }),
                    (PlacedTier::Fast, PlacedTier::Sota) => promo.push(PlannedSlot {
                        symbol_digest: cur.symbol_digest,
                        code_key: cur.code_key,
                        tier: PlacedTier::Sota,
                        disposition: SlotDisposition::PromoteToSota,
                    }),
                },
                _ => recomp.push(PlannedSlot {
                    symbol_digest: cur.symbol_digest,
                    code_key: cur.code_key,
                    tier: cur.desired_tier,
                    disposition: SlotDisposition::CompileAndPlace,
                }),
            }
        }
        (carry, recomp, promo)
    }

    fn warm_reuse_dst_case(
        tape: &Tape,
        plant: WarmReusePlant,
    ) -> Result<(), Broken<WarmReuseBroken>> {
        let n_slots = usize::try_from(tape.range(1..20, "n_slots")).expect("small");
        let abi_same = tape.below(4, "abi_same") != 0;
        let pgo_same = tape.below(3, "pgo_same") != 0;
        let epoch_same = tape.below(3, "epoch_same") != 0;
        let cert = if tape.coin("cert_other") {
            CertMatch::Other
        } else {
            CertMatch::Today
        };
        let all_fast_prev = tape.coin("all_fast_prev");

        let prev_identity = WarmImageIdentity {
            target_abi_digest: digest_u32(1, 100),
            pgo_digest: digest_u32(2, 200),
            sota_tier_epoch: 5,
        };
        let cur_identity = WarmImageIdentity {
            target_abi_digest: if abi_same {
                prev_identity.target_abi_digest
            } else {
                digest_u32(1, 101)
            },
            pgo_digest: if pgo_same {
                prev_identity.pgo_digest
            } else {
                digest_u32(2, 201)
            },
            sota_tier_epoch: if epoch_same {
                prev_identity.sota_tier_epoch
            } else {
                6
            },
        };

        let mut prev_slots = std::vec::Vec::with_capacity(n_slots);
        let mut cur_slots = std::vec::Vec::with_capacity(n_slots);
        for i in 0..n_slots {
            let idx = u32::try_from(i).expect("small");
            let sym = digest_u32(0xAA, idx);
            let old_key = digest_u32(0xBB, idx);
            let prev_tier = if all_fast_prev || tape.coin("prev_fast") {
                PlacedTier::Fast
            } else {
                PlacedTier::Sota
            };
            let sota_scanned = prev_tier == PlacedTier::Sota || tape.coin("scanned");
            if !tape.one_in(8, "only_in_cur") {
                prev_slots.push(PlacedSlotRecord {
                    symbol_digest: sym,
                    code_key: old_key,
                    tier: prev_tier,
                    sota_scanned,
                });
            }
            if !tape.one_in(10, "removed_in_cur") {
                let code_key = if cert == CertMatch::Other && tape.one_in(5, "edited") {
                    digest_u32(0xCC, idx)
                } else {
                    old_key
                };
                let desired_tier = if tape.one_in(3, "want_sota") {
                    PlacedTier::Sota
                } else {
                    PlacedTier::Fast
                };
                cur_slots.push(CurrentSlotSpec { symbol_digest: sym, code_key, desired_tier });
            }
        }

        let prev = PrevWarmImage { identity: prev_identity, slots: &prev_slots };
        let counting = Counting::new(heap().alloc());
        let outcome = with_brand(|brand| {
            let alloc = BrandedAlloc::new(&counting, brand);
            let plan = LinearGuard::new(
                must_ok(
                    plan_warm_launch_planted(Some(prev), cert, &cur_slots, cur_identity, &alloc, plant),
                    "plan_warm_launch",
                ),
                |p| p.free(&alloc),
            );

            // 1. Incompatible ABI MUST yield ColdBuild.
            if !abi_same {
                if !plan.is_cold_build() {
                    return Err(Broken::Oracle(WarmReuseBroken::ExpectedColdBuildOnAbiMismatch));
                }
                return Ok(());
            }

            // 2. CertMatch::Today + matching PGO + matching epoch MUST yield DirectMmap (even if sota_slot_count == 0).
            if cert == CertMatch::Today && pgo_same && epoch_same {
                match &plan.action {
                    WarmLaunchAction::DirectMmap {
                        skip_body_ids: true,
                        skip_sota_cas_rescan: true,
                        skip_image_rewrite: true,
                    } => return Ok(()),
                    _ => return Err(Broken::Oracle(WarmReuseBroken::ExpectedDirectMmapOnMatchingToday)),
                }
            }

            // 3. Stale epoch or stale PGO MUST NOT yield DirectMmap.
            if plan.is_direct_mmap() {
                if !epoch_same {
                    return Err(Broken::Oracle(WarmReuseBroken::UnexpectedDirectMmapOnStaleEpoch));
                }
                if !pgo_same {
                    return Err(Broken::Oracle(WarmReuseBroken::UnexpectedDirectMmapOnStalePgo));
                }
            }

            // 4. PatchImage MUST match reference oracle exactly.
            let WarmLaunchAction::PatchImage { carry_forward, recompile, promote } = &plan.action
            else {
                return Err(Broken::Oracle(WarmReuseBroken::PatchSlotsDivergedFromOracle));
            };
            let (exp_carry, exp_recomp, exp_promo) =
                reference_patch_buckets(prev, &cur_slots, cur_identity);
            if carry_forward.as_slice() != exp_carry.as_slice()
                || recompile.as_slice() != exp_recomp.as_slice()
                || promote.as_slice() != exp_promo.as_slice()
            {
                return Err(Broken::Oracle(WarmReuseBroken::PatchSlotsDivergedFromOracle));
            }

            // 5. Input-order independence: reversing both input slices produces identical buckets.
            let mut prev_rev = prev_slots.clone();
            prev_rev.reverse();
            let mut cur_rev = cur_slots.clone();
            cur_rev.reverse();
            let rev_plan = LinearGuard::new(
                must_ok(
                    plan_warm_launch_planted(
                        Some(PrevWarmImage { identity: prev_identity, slots: &prev_rev }),
                        cert,
                        &cur_rev,
                        cur_identity,
                        &alloc,
                        plant,
                    ),
                    "rev plan",
                ),
                |p| p.free(&alloc),
            );
            let WarmLaunchAction::PatchImage {
                carry_forward: cf2,
                recompile: rc2,
                promote: pr2,
            } = &rev_plan.action
            else {
                return Err(Broken::Oracle(WarmReuseBroken::InputOrderChangedPlan));
            };
            if cf2.as_slice() != carry_forward.as_slice()
                || rc2.as_slice() != recompile.as_slice()
                || pr2.as_slice() != promote.as_slice()
            {
                return Err(Broken::Oracle(WarmReuseBroken::InputOrderChangedPlan));
            }

            Ok(())
        });
        counting.assert_empty();
        outcome
    }

    #[test]
    fn warm_reuse_256_seed_dst_and_planted_bug_controls() {
        controls(Config::cases(256), warm_reuse_dst_case);
    }

    #[test]
    fn warm_reuse_unchanged_rerun_direct_mmap_zero_and_nonzero_sota() {
        let id = WarmImageIdentity {
            target_abi_digest: digest_u32(1, 1),
            pgo_digest: digest_u32(2, 1),
            sota_tier_epoch: 3,
        };

        // Case A: sota_slot_count == 0 (all Fast slots, already scanned).
        let fast_only_slots = [
            PlacedSlotRecord {
                symbol_digest: digest_u32(10, 0),
                code_key: digest_u32(20, 0),
                tier: PlacedTier::Fast,
                sota_scanned: true,
            },
            PlacedSlotRecord {
                symbol_digest: digest_u32(10, 1),
                code_key: digest_u32(20, 1),
                tier: PlacedTier::Fast,
                sota_scanned: false,
            },
        ];
        let prev_zero_sota = PrevWarmImage { identity: id, slots: &fast_only_slots };
        assert!(prev_zero_sota.sota_slot_count() == 0);

        let counting = Counting::new(heap().alloc());
        with_brand(|brand| {
            let alloc = BrandedAlloc::new(&counting, brand);
            let plan = LinearGuard::new(
                must_ok(
                    plan_warm_launch(Some(prev_zero_sota), CertMatch::Today, &[], id, &alloc),
                    "zero sota direct mmap",
                ),
                |p| p.free(&alloc),
            );
            assert!(matches!(
                plan.action,
                WarmLaunchAction::DirectMmap {
                    skip_body_ids: true,
                    skip_sota_cas_rescan: true,
                    skip_image_rewrite: true,
                }
            ));
            assert!(plan.recompile_count() == 0);
            assert!(plan.promote_count() == 0);
        });
        // DirectMmap allocates zero blocks.
        assert!(counting.allocations() == 0);
        counting.assert_empty();

        // Case B: sota_slot_count > 0.
        let with_sota_slots = [PlacedSlotRecord {
            symbol_digest: digest_u32(10, 0),
            code_key: digest_u32(20, 0),
            tier: PlacedTier::Sota,
            sota_scanned: true,
        }];
        let prev_with_sota = PrevWarmImage { identity: id, slots: &with_sota_slots };
        assert!(prev_with_sota.sota_slot_count() == 1);

        let counting_b = Counting::new(heap().alloc());
        with_brand(|brand| {
            let alloc = BrandedAlloc::new(&counting_b, brand);
            let plan = LinearGuard::new(
                must_ok(
                    plan_warm_launch(Some(prev_with_sota), CertMatch::Today, &[], id, &alloc),
                    "nonzero sota direct mmap",
                ),
                |p| p.free(&alloc),
            );
            assert!(matches!(
                plan.action,
                WarmLaunchAction::DirectMmap {
                    skip_body_ids: true,
                    skip_sota_cas_rescan: true,
                    skip_image_rewrite: true,
                }
            ));
        });
        assert!(counting_b.allocations() == 0);
        counting_b.assert_empty();
    }

    #[test]
    fn sparse_index_only_proves_baseline_keys() {
        use super::WarmSlotIndex;
        let mut rows: std::vec::Vec<_> = (0..4096u32)
            .map(|i| WarmSlotIndex::row(digest_u32(1, i), i, digest_u32(2, i)))
            .collect();
        rows.sort_unstable();
        let bytes = rows.as_slice().as_flattened();
        assert!(WarmSlotIndex::read(&bytes[1..]).is_none());
        let index = WarmSlotIndex::read(bytes).expect("complete rows");
        let edited = digest_u32(1, 2049);
        assert_eq!(index.lookup(&edited), Some((2049, digest_u32(2, 2049))));
        let row = index.baseline(edited).expect("indexed");
        assert_eq!(row.code_key, digest_u32(2, 2049));
        assert!(row.tier == PlacedTier::Fast && !row.sota_scanned);
        assert!(index.baseline(digest_u32(1, 4096)).is_none());
    }

    #[test]
    fn warm_reuse_1_function_edit_in_500_carries_forward_499_and_recompiles_1() {
        let id = WarmImageIdentity {
            target_abi_digest: digest_u32(1, 7),
            pgo_digest: digest_u32(2, 7),
            sota_tier_epoch: 9,
        };
        let mut prev_slots = std::vec::Vec::with_capacity(500);
        let mut cur_slots = std::vec::Vec::with_capacity(500);
        for i in 0..500u32 {
            let sym = digest_u32(0x10, i);
            let key = digest_u32(0x20, i);
            let tier = if i % 5 == 0 { PlacedTier::Sota } else { PlacedTier::Fast };
            prev_slots.push(PlacedSlotRecord {
                symbol_digest: sym,
                code_key: key,
                tier,
                sota_scanned: true,
            });
            let new_key = if i == 257 { digest_u32(0x99, i) } else { key };
            cur_slots.push(CurrentSlotSpec {
                symbol_digest: sym,
                code_key: new_key,
                desired_tier: tier,
            });
        }

        let prev = PrevWarmImage { identity: id, slots: &prev_slots };
        let counting = Counting::new(heap().alloc());
        with_brand(|brand| {
            let alloc = BrandedAlloc::new(&counting, brand);
            let plan = LinearGuard::new(
                must_ok(
                    plan_warm_launch(Some(prev), CertMatch::Other, &cur_slots, id, &alloc),
                    "1/500 edit patch",
                ),
                |p| p.free(&alloc),
            );
            assert!(plan.carry_forward_count() == 499);
            assert!(plan.recompile_count() == 1);
            assert!(plan.promote_count() == 0);

            let WarmLaunchAction::PatchImage { carry_forward, recompile, .. } = &plan.action else {
                panic!("expected PatchImage");
            };
            assert!(recompile.as_slice()[0].symbol_digest == digest_u32(0x10, 257));
            assert!(recompile.as_slice()[0].disposition == SlotDisposition::CompileAndPlace);
            // All 100 SOTA functions (indices 0, 5, 10, ..., 495; note 257 % 5 != 0) were preserved at SOTA.
            let preserved_sota = carry_forward
                .as_slice()
                .iter()
                .filter(|s| s.tier == PlacedTier::Sota)
                .count();
            assert!(preserved_sota == 100);
        });
        counting.assert_empty();
    }

    #[test]
    fn warm_reuse_fresh_ci_blzpgo_promotes_only_newly_hot_functions() {
        let old_id = WarmImageIdentity {
            target_abi_digest: digest_u32(1, 1),
            pgo_digest: digest_u32(2, 10),
            sota_tier_epoch: 4,
        };
        let new_id = WarmImageIdentity {
            target_abi_digest: digest_u32(1, 1),
            pgo_digest: digest_u32(2, 11), // Fresh CI `.blzpgo` pulled!
            sota_tier_epoch: 4,
        };

        let sym_already_sota = digest_u32(0x30, 0);
        let sym_cold = digest_u32(0x30, 1);
        let sym_newly_hot = digest_u32(0x30, 2);

        let prev_slots = [
            PlacedSlotRecord {
                symbol_digest: sym_already_sota,
                code_key: digest_u32(0x40, 0),
                tier: PlacedTier::Sota,
                sota_scanned: true,
            },
            PlacedSlotRecord {
                symbol_digest: sym_cold,
                code_key: digest_u32(0x40, 1),
                tier: PlacedTier::Fast,
                sota_scanned: true,
            },
            PlacedSlotRecord {
                symbol_digest: sym_newly_hot,
                code_key: digest_u32(0x40, 2),
                tier: PlacedTier::Fast,
                sota_scanned: true,
            },
        ];

        let cur_slots = [
            CurrentSlotSpec {
                symbol_digest: sym_already_sota,
                code_key: digest_u32(0x40, 0),
                desired_tier: PlacedTier::Sota,
            },
            CurrentSlotSpec {
                symbol_digest: sym_cold,
                code_key: digest_u32(0x40, 1),
                desired_tier: PlacedTier::Fast,
            },
            CurrentSlotSpec {
                symbol_digest: sym_newly_hot,
                code_key: digest_u32(0x40, 2),
                desired_tier: PlacedTier::Sota, // Promoted by fresh CI `.blzpgo`!
            },
        ];

        let prev = PrevWarmImage { identity: old_id, slots: &prev_slots };
        let counting = Counting::new(heap().alloc());
        with_brand(|brand| {
            let alloc = BrandedAlloc::new(&counting, brand);
            let plan = LinearGuard::new(
                must_ok(
                    plan_warm_launch(Some(prev), CertMatch::Today, &cur_slots, new_id, &alloc),
                    "fresh blzpgo patch",
                ),
                |p| p.free(&alloc),
            );
            assert!(plan.carry_forward_count() == 2);
            assert!(plan.recompile_count() == 0);
            assert!(plan.promote_count() == 1);

            let WarmLaunchAction::PatchImage { carry_forward, promote, .. } = &plan.action else {
                panic!("expected PatchImage on fresh pgo_digest");
            };
            assert!(promote.as_slice()[0].symbol_digest == sym_newly_hot);
            assert!(promote.as_slice()[0].disposition == SlotDisposition::PromoteToSota);
            assert!(carry_forward.as_slice().iter().any(|s| {
                s.symbol_digest == sym_already_sota && s.tier == PlacedTier::Sota
            }));
            assert!(carry_forward.as_slice().iter().any(|s| {
                s.symbol_digest == sym_cold && s.tier == PlacedTier::Fast
            }));
        });
        counting.assert_empty();
    }

    #[test]
    fn warm_reuse_cold_and_duplicate_symbol_errors() {
        let id = WarmImageIdentity {
            target_abi_digest: digest_u32(1, 1),
            pgo_digest: digest_u32(2, 1),
            sota_tier_epoch: 1,
        };
        let counting = Counting::new(heap().alloc());
        with_brand(|brand| {
            let alloc = BrandedAlloc::new(&counting, brand);
            // None -> ColdBuild.
            let cold = LinearGuard::new(
                must_ok(plan_warm_launch(None, CertMatch::Today, &[], id, &alloc), "cold"),
                |p| p.free(&alloc),
            );
            assert!(cold.is_cold_build());

            // Duplicate current symbol refused cleanly without leaking.
            let dup = digest_u32(0x50, 1);
            let prev = PrevWarmImage { identity: id, slots: &[] };
            let cur_dups = [
                CurrentSlotSpec {
                    symbol_digest: dup,
                    code_key: digest_u32(0x60, 1),
                    desired_tier: PlacedTier::Fast,
                },
                CurrentSlotSpec {
                    symbol_digest: dup,
                    code_key: digest_u32(0x60, 2),
                    desired_tier: PlacedTier::Fast,
                },
            ];
            match plan_warm_launch(Some(prev), CertMatch::Other, &cur_dups, id, &alloc) {
                Ok(plan) => {
                    plan.free(&alloc);
                    panic!("expected DuplicateCurrentSymbol error");
                }
                Err(err) => {
                    assert!(err == WarmReuseError::DuplicateCurrentSymbol { symbol_digest: dup });
                }
            }
        });
        counting.assert_empty();
    }
}
