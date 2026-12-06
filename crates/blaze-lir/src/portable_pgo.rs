//! Portable, content-addressed, join-semilattice `.blzpgo` (`BLZPGO01`) profile format.
//!
//! Unlike checkout-local `BPG1` records keyed by `BodyId`, a `.blzpgo` profile is keyed strictly
//! by machine-independent content identities (Rule 21 — zero host paths, zero timestamps, zero
//! raw addresses, zero checkout-local `CrateItemKey`/`SlotId`):
//!
//! - [`PgoSourceBucket`]: distinguishes independent observation streams (`CiShard`,
//!   `ReleaseAttested`, `LocalRun`).
//! - [`PortableBodyKey`]: `(item_body_digest, cfg_shape_digest)`.
//! - [`PortableCallSiteKey`]: `(caller, site_ordinal, callee)`.
//! - [`PortableIndirectKey`]: `(caller, site_ordinal, target)`.
//! - [`PortableBranchKey`]: `(body, block_ordinal)` with `(taken, not_taken)` counters.
//!
//! # Join-Semilattice Semantics
//!
//! Merging two [`PortablePgo`] profiles via [`PortablePgo::join`] combines observations with the
//! same `(key, source)` using pointwise `max` (monotonic high-water mark per source bucket) and
//! omits zero observations (`⊥`). Consequently:
//!
//! - **Commutativity:** `a ⊔ b == b ⊔ a`
//! - **Associativity:** `(a ⊔ b) ⊔ c == a ⊔ (b ⊔ c)`
//! - **Idempotence:** `a ⊔ a == a`
//! - **Identity:** `∅ ⊔ a == a`
//!
//! Re-importing the same CI `.blzpgo` shard arbitrarily many times or merging shards in any order
//! produces **bit-identical** canonical `BLZPGO01` bytes without double-counting. At optimization
//! time, [`project_weights`] deterministically sums across distinct [`PgoSourceBucket`]s (with
//! configurable per-bucket weights) into normalized body, call-site, indirect-target, and branch
//! weights consumable directly by `blaze-lir` / `blaze-emit` (`PgoSiteTable`, inliner, and page
//! packing).
//!
//! # Verify-Once Wire Format (`BLZPGO01`, Rule 74)
//!
//! [`decode_blzpgo`] checks magic, version, reserved flags, entry/byte caps (Rule 18), exact
//! section lengths, constant-time 32-byte BLAKE3 trailer, valid bucket tags, non-zero counts, and
//! strict ascending canonical sort order **once**, returning a zero-copy [`VerifiedPortablePgo`]
//! proof wrapper.
//!
//! Pure `#![no_std]`, `#![forbid(unsafe_code)]`, `#![blaze::sans_io]`, zero `core::fmt`, zero
//! `as` casts, zero stored allocators (`cap::Vec` + `BrandedAlloc` + `DropWith`).

#![blaze::sans_io]
#![forbid(unsafe_code)]

use core::alloc::Allocator;
use core::cmp::Ordering;
use core::iter::FusedIterator;

use blaze_ids::ContentId;
use blaze_own::cap::Vec;
use core::marker::PhantomData;
use blaze_own::planted::{NoPlant, Planted};
use blaze_own::{BrandedAlloc, DropWith, LinearGuard, UnmanagedVec, Erased};

use crate::body::BodyId;
use crate::pgo::{
    BodyIdentity, BodyWeight, IndirectSiteEntry, IndirectTargetCount, MAX_INDIRECT_TARGETS,
    PgoSiteTable, PgoTier, SiteEntry,
};

/// Magic bytes for the portable join-semilattice `.blzpgo` format (`BLZPGO01`).
pub const PORTABLE_PGO_MAGIC: [u8; 8] = *b"BLZPGO01";
/// Binary schema version of `BLZPGO01`.
pub const PORTABLE_PGO_VERSION: u32 = 1;
/// Domain separation tag for the 32-byte BLAKE3 integrity trailer.
const PORTABLE_PGO_TRAILER_DOMAIN: &str = "blaze v2 portable pgo blzpgo01 trailer 1";

/// Fixed header size in bytes (`magic(8) + version(4) + flags(4) + 4*count(16)`).
pub const PORTABLE_PGO_HEADER_SIZE: usize = 32;
/// Fixed BLAKE3 trailer size in bytes.
pub const PORTABLE_PGO_TRAILER_SIZE: usize = 32;
/// Fixed wire size of one [`BodyObservation`] row (`64 + 8 + 8`).
pub const BODY_OBS_WIRE_SIZE: usize = 80;
/// Fixed wire size of one [`CallSiteObservation`] row (`64 + 4 + 4 + 64 + 8 + 8`).
pub const CALL_OBS_WIRE_SIZE: usize = 152;
/// Fixed wire size of one [`IndirectObservation`] row (`64 + 4 + 4 + 64 + 8 + 8`).
pub const INDIRECT_OBS_WIRE_SIZE: usize = 152;
/// Fixed wire size of one [`BranchObservation`] row (`64 + 4 + 4 + 8 + 8 + 8`).
pub const BRANCH_OBS_WIRE_SIZE: usize = 96;

/// Explicit upper bound on body observations per `BLZPGO01` record (Rule 18).
pub const MAX_PORTABLE_BODY_OBS: usize = 1 << 20;
/// Explicit upper bound on direct call-site observations per `BLZPGO01` record (Rule 18).
pub const MAX_PORTABLE_CALL_OBS: usize = 1 << 20;
/// Explicit upper bound on indirect-target observations per `BLZPGO01` record (Rule 18).
pub const MAX_PORTABLE_INDIRECT_OBS: usize = 1 << 19;
/// Explicit upper bound on branch observations per `BLZPGO01` record (Rule 18).
pub const MAX_PORTABLE_BRANCH_OBS: usize = 1 << 20;
/// Explicit upper bound on total byte length of one `BLZPGO01` record (Rule 18: 256 MiB).
pub const MAX_PORTABLE_PGO_BYTES: usize = 256 * 1024 * 1024;

/// Independent provenance bucket for join-semilattice PGO observations.
///
/// Same `(key, source)` merges with pointwise `max` (idempotent high-water mark); distinct
/// buckets sum during [`project_weights`].
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum PgoSourceBucket {
    CiShard(u32),
    ReleaseAttested(u32),
    LocalRun(u32),
}

impl PgoSourceBucket {
    #[inline]
    pub const fn tag(self) -> u8 {
        match self {
            PgoSourceBucket::CiShard(_) => 0,
            PgoSourceBucket::ReleaseAttested(_) => 1,
            PgoSourceBucket::LocalRun(_) => 2,
        }
    }

    #[inline]
    pub const fn id(self) -> u32 {
        match self {
            PgoSourceBucket::CiShard(id)
            | PgoSourceBucket::ReleaseAttested(id)
            | PgoSourceBucket::LocalRun(id) => id,
        }
    }

    #[inline]
    pub const fn from_parts(tag: u8, id: u32) -> Result<PgoSourceBucket, PortablePgoError> {
        match tag {
            0 => Ok(PgoSourceBucket::CiShard(id)),
            1 => Ok(PgoSourceBucket::ReleaseAttested(id)),
            2 => Ok(PgoSourceBucket::LocalRun(id)),
            _ => Err(PortablePgoError::InvalidSourceBucket { tag }),
        }
    }
}

/// Portable, machine-independent identity of one function body and its CFG shape.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct PortableBodyKey {
    pub item_body_digest: [u8; 32],
    pub cfg_shape_digest: [u8; 32],
}

/// Portable identity of one direct call edge at `site_ordinal` inside `caller`.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct PortableCallSiteKey {
    pub caller: PortableBodyKey,
    pub site_ordinal: u32,
    pub callee: PortableBodyKey,
}

/// Portable identity of one indirect/vtable call target at `site_ordinal` inside `caller`.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct PortableIndirectKey {
    pub caller: PortableBodyKey,
    pub site_ordinal: u32,
    pub target: PortableBodyKey,
}

/// Portable identity of one conditional branch at `block_ordinal` inside `body`.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct PortableBranchKey {
    pub body: PortableBodyKey,
    pub block_ordinal: u32,
}

/// One body-execution observation for `(key, source)`.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct BodyObservation {
    pub key: PortableBodyKey,
    pub source: PgoSourceBucket,
    pub count: u64,
}

/// One direct call-site observation for `(key, source)`.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct CallSiteObservation {
    pub key: PortableCallSiteKey,
    pub source: PgoSourceBucket,
    pub count: u64,
}

/// One indirect/vtable call-target observation for `(key, source)`.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct IndirectObservation {
    pub key: PortableIndirectKey,
    pub source: PgoSourceBucket,
    pub count: u64,
}

/// One conditional branch observation for `(key, source)`.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct BranchObservation {
    pub key: PortableBranchKey,
    pub source: PgoSourceBucket,
    pub taken: u64,
    pub not_taken: u64,
}

/// Error returned while constructing, encoding, joining, or verifying a `BLZPGO01` profile.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub enum PortablePgoError {
    TooShort,
    TooLarge,
    BadMagic,
    BadVersion { version: u32 },
    NonZeroReserved,
    LimitExceeded,
    LengthMismatch,
    BadDigest,
    InvalidSourceBucket { tag: u8 },
    ZeroObservation,
    UnsortedOrDuplicateEntry,
    AllocFailure,
}

/// Typed planted-bug controls for deterministic simulation verification (Rule 43).
#[cfg(test)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PortablePgoPlant {
    None,
    /// Non-idempotent merge mutant: adds counts instead of taking pointwise `max`.
    SumInsteadOfMax,
    /// Skips canonical sorting before encoding.
    SkipCanonicalSort,
    /// Skips constant-time BLAKE3 trailer verification on decode.
    SkipDigestCheck,
    /// Skips strict ascending sort / duplicate-key check on decode.
    SkipOrderCheck,
    /// Skips entry-count safety limit check on decode.
    SkipLimitCheck,
}

#[cfg(test)]
impl blaze_own::planted::Plants for PortablePgoPlant {}

#[cfg(not(test))]
#[derive(Clone, Copy, PartialEq, Eq)]
enum PortablePgoPlant {
    None,
    SumInsteadOfMax,
    SkipCanonicalSort,
    SkipDigestCheck,
    SkipOrderCheck,
    SkipLimitCheck,
}

#[cfg(not(test))]
impl blaze_own::planted::Plants for PortablePgoPlant {}

/// Canonical, sorted, deduplicated join-semilattice `.blzpgo` profile in caller-branded storage.
///
/// Every section is strictly sorted ascending by `(key, source)` with zero observations omitted.
#[blaze::linear]
pub struct PortablePgo<'id> {
    brand: PhantomData<&'id mut &'id ()>,
    bodies: Vec<BodyObservation>,
    calls: Vec<CallSiteObservation>,
    indirects: Vec<IndirectObservation>,
    branches: Vec<BranchObservation>,
}

impl<'id> PortablePgo<'id> {
    /// Constructs the bottom element (`⊥`) of the join-semilattice (zero allocations).
    #[inline]
    pub const fn empty() -> PortablePgo<'id> {
        PortablePgo {
            brand: PhantomData,
            bodies: Vec::new(),
            calls: Vec::new(),
            indirects: Vec::new(),
            branches: Vec::new(),
        }
    }

    /// Canonicalizes raw, arbitrarily ordered observations into a [`PortablePgo`] profile.
    ///
    /// Zero observations (`count == 0`, or `taken == 0 && not_taken == 0`) are dropped (`⊥`);
    /// duplicate `(key, source)` observations merge with pointwise `max` so construction itself
    /// is idempotent and order-independent.
    pub fn from_observations<A: Allocator>(
        raw_bodies: &[BodyObservation],
        raw_calls: &[CallSiteObservation],
        raw_indirects: &[IndirectObservation],
        raw_branches: &[BranchObservation],
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<PortablePgo<'id>, PortablePgoError> {
        Self::from_observations_planted(
            raw_bodies,
            raw_calls,
            raw_indirects,
            raw_branches,
            alloc,
            NoPlant,
        )
    }

    pub(crate) fn from_observations_planted<A: Allocator>(
        raw_bodies: &[BodyObservation],
        raw_calls: &[CallSiteObservation],
        raw_indirects: &[IndirectObservation],
        raw_branches: &[BranchObservation],
        alloc: &BrandedAlloc<'id, A>,
        plant: impl Planted<PortablePgoPlant>,
    ) -> Result<PortablePgo<'id>, PortablePgoError> {
        let scratch_allocator = Erased::new(alloc.alloc());
        let scratch_alloc = scratch_allocator.handle();
        let sum_instead_of_max = plant.has(PortablePgoPlant::SumInsteadOfMax);
        let skip_sort = plant.has(PortablePgoPlant::SkipCanonicalSort);

        let bodies = LinearGuard::new(
            canonicalize_bodies(raw_bodies, alloc, sum_instead_of_max, skip_sort)?,
            move |v: Vec<BodyObservation>| with alloc = scratch_alloc { v.free() },
        );
        let calls = LinearGuard::new(
            canonicalize_calls(raw_calls, alloc, sum_instead_of_max, skip_sort)?,
            move |v: Vec<CallSiteObservation>| with alloc = scratch_alloc { v.free() },
        );
        let indirects = LinearGuard::new(
            canonicalize_indirects(raw_indirects, alloc, sum_instead_of_max, skip_sort)?,
            move |v: Vec<IndirectObservation>| with alloc = scratch_alloc { v.free() },
        );
        let branches = LinearGuard::new(
            canonicalize_branches(raw_branches, alloc, sum_instead_of_max, skip_sort)?,
            move |v: Vec<BranchObservation>| with alloc = scratch_alloc { v.free() },
        );

        Ok(PortablePgo {
            brand: PhantomData,
            bodies: LinearGuard::dismiss(bodies),
            calls: LinearGuard::dismiss(calls),
            indirects: LinearGuard::dismiss(indirects),
            branches: LinearGuard::dismiss(branches),
        })
    }

    /// True join-semilattice merge (`self ⊔ other`): pointwise `max` per `(key, source)`.
    ///
    /// Commutative, associative, and idempotent across all inputs.
    pub fn join<'out, A: Allocator>(
        &self,
        other: &PortablePgo<'_>,
        alloc: &BrandedAlloc<'out, A>,
    ) -> Result<PortablePgo<'out>, PortablePgoError> {
        self.join_planted(other, alloc, NoPlant)
    }

    pub(crate) fn join_planted<'out, A: Allocator>(
        &self,
        other: &PortablePgo<'_>,
        alloc: &BrandedAlloc<'out, A>,
        plant: impl Planted<PortablePgoPlant>,
    ) -> Result<PortablePgo<'out>, PortablePgoError> {
        let scratch_allocator = Erased::new(alloc.alloc());
        let scratch_alloc = scratch_allocator.handle();
        let sum_instead_of_max = plant.has(PortablePgoPlant::SumInsteadOfMax);

        let bodies = LinearGuard::new(
            join_bodies(self.bodies.as_slice(), other.bodies.as_slice(), alloc, sum_instead_of_max)?,
            move |v: Vec<BodyObservation>| with alloc = scratch_alloc { v.free() },
        );
        let calls = LinearGuard::new(
            join_calls(self.calls.as_slice(), other.calls.as_slice(), alloc, sum_instead_of_max)?,
            move |v: Vec<CallSiteObservation>| with alloc = scratch_alloc { v.free() },
        );
        let indirects = LinearGuard::new(
            join_indirects(
                self.indirects.as_slice(),
                other.indirects.as_slice(),
                alloc,
                sum_instead_of_max,
            )?,
            move |v: Vec<IndirectObservation>| with alloc = scratch_alloc { v.free() },
        );
        let branches = LinearGuard::new(
            join_branches(
                self.branches.as_slice(),
                other.branches.as_slice(),
                alloc,
                sum_instead_of_max,
            )?,
            move |v: Vec<BranchObservation>| with alloc = scratch_alloc { v.free() },
        );

        Ok(PortablePgo {
            brand: PhantomData,
            bodies: LinearGuard::dismiss(bodies),
            calls: LinearGuard::dismiss(calls),
            indirects: LinearGuard::dismiss(indirects),
            branches: LinearGuard::dismiss(branches),
        })
    }

    #[inline]
    pub fn bodies(&self) -> &[BodyObservation] {
        self.bodies.as_slice()
    }

    #[inline]
    pub fn calls(&self) -> &[CallSiteObservation] {
        self.calls.as_slice()
    }

    #[inline]
    pub fn indirects(&self) -> &[IndirectObservation] {
        self.indirects.as_slice()
    }

    #[inline]
    pub fn branches(&self) -> &[BranchObservation] {
        self.branches.as_slice()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.bodies.is_empty()
            && self.calls.is_empty()
            && self.indirects.is_empty()
            && self.branches.is_empty()
    }

    /// Consumes this profile, freeing all four observation vectors in `alloc`.
    #[inline]
    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        let scratch_allocator = Erased::new(alloc.alloc());
        let scratch_alloc = scratch_allocator.handle();
        with alloc = scratch_alloc { self.bodies.free() };
        with alloc = scratch_alloc { self.calls.free() };
        with alloc = scratch_alloc { self.indirects.free() };
        with alloc = scratch_alloc { self.branches.free() };
    }
}

impl<'b, 'id, A: Allocator> DropWith<&'b BrandedAlloc<'id, A>> for PortablePgo<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'b BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

/// Rule-74 verify-once proof wrapper over canonical `BLZPGO01` bytes.
///
/// Only [`decode_blzpgo`] can construct this type, after verifying magic, version, flags,
/// entry/byte limits, exact section bounds, constant-time 32-byte BLAKE3 trailer, valid bucket
/// tags, non-zero observations, and strict ascending canonical order.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct VerifiedPortablePgo<'a> {
    bytes: &'a [u8],
    digest: [u8; 32],
    body_count: usize,
    call_count: usize,
    indirect_count: usize,
    branch_count: usize,
    calls_offset: usize,
    indirects_offset: usize,
    branches_offset: usize,
}

impl<'a> VerifiedPortablePgo<'a> {
    /// Underlying canonical `BLZPGO01` byte slice.
    #[inline]
    pub const fn as_bytes(&self) -> &'a [u8] {
        self.bytes
    }

    /// Verified 32-byte BLAKE3 content digest of this canonical profile.
    #[inline]
    pub const fn digest(&self) -> [u8; 32] {
        self.digest
    }

    #[inline]
    pub const fn body_count(&self) -> usize {
        self.body_count
    }

    #[inline]
    pub const fn call_count(&self) -> usize {
        self.call_count
    }

    #[inline]
    pub const fn indirect_count(&self) -> usize {
        self.indirect_count
    }

    #[inline]
    pub const fn branch_count(&self) -> usize {
        self.branch_count
    }

    #[inline]
    pub const fn is_empty(&self) -> bool {
        self.body_count == 0
            && self.call_count == 0
            && self.indirect_count == 0
            && self.branch_count == 0
    }

    /// Zero-copy iterator over verified body observations in canonical ascending order.
    #[inline]
    pub fn bodies(&self) -> VerifiedBodyIter<'a> {
        let slice = self
            .bytes
            .get(PORTABLE_PGO_HEADER_SIZE..self.calls_offset)
            .unwrap_or(&[]);
        VerifiedBodyIter { remaining: slice }
    }

    /// Zero-copy iterator over verified direct call-site observations in canonical ascending order.
    #[inline]
    pub fn calls(&self) -> VerifiedCallIter<'a> {
        let slice = self
            .bytes
            .get(self.calls_offset..self.indirects_offset)
            .unwrap_or(&[]);
        VerifiedCallIter { remaining: slice }
    }

    /// Zero-copy iterator over verified indirect-target observations in canonical ascending order.
    #[inline]
    pub fn indirects(&self) -> VerifiedIndirectIter<'a> {
        let slice = self
            .bytes
            .get(self.indirects_offset..self.branches_offset)
            .unwrap_or(&[]);
        VerifiedIndirectIter { remaining: slice }
    }

    /// Zero-copy iterator over verified branch observations in canonical ascending order.
    #[inline]
    pub fn branches(&self) -> VerifiedBranchIter<'a> {
        let end = self.bytes.len().saturating_sub(PORTABLE_PGO_TRAILER_SIZE);
        let slice = self.bytes.get(self.branches_offset..end).unwrap_or(&[]);
        VerifiedBranchIter { remaining: slice }
    }

    /// Materializes this verified wire profile into an owned [`PortablePgo`] in `alloc`.
    pub fn to_portable<'id, A: Allocator>(
        &self,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<PortablePgo<'id>, PortablePgoError> {
        let scratch_allocator = Erased::new(alloc.alloc());
        let scratch_alloc = scratch_allocator.handle();
        let mut bodies = LinearGuard::new(
            alloc_vec(alloc, self.body_count)?,
            move |v: Vec<BodyObservation>| with alloc = scratch_alloc { v.free() },
        );
        for obs in self.bodies() {
            with alloc = scratch_alloc { bodies.try_push(obs) }.map_err(|_| PortablePgoError::AllocFailure)?;
        }

        let mut calls = LinearGuard::new(
            alloc_vec(alloc, self.call_count)?,
            move |v: Vec<CallSiteObservation>| with alloc = scratch_alloc { v.free() },
        );
        for obs in self.calls() {
            with alloc = scratch_alloc { calls.try_push(obs) }.map_err(|_| PortablePgoError::AllocFailure)?;
        }

        let mut indirects = LinearGuard::new(
            alloc_vec(alloc, self.indirect_count)?,
            move |v: Vec<IndirectObservation>| with alloc = scratch_alloc { v.free() },
        );
        for obs in self.indirects() {
            with alloc = scratch_alloc { indirects.try_push(obs) }.map_err(|_| PortablePgoError::AllocFailure)?;
        }

        let mut branches = LinearGuard::new(
            alloc_vec(alloc, self.branch_count)?,
            move |v: Vec<BranchObservation>| with alloc = scratch_alloc { v.free() },
        );
        for obs in self.branches() {
            with alloc = scratch_alloc { branches.try_push(obs) }.map_err(|_| PortablePgoError::AllocFailure)?;
        }

        Ok(PortablePgo {
            brand: PhantomData,
            bodies: LinearGuard::dismiss(bodies),
            calls: LinearGuard::dismiss(calls),
            indirects: LinearGuard::dismiss(indirects),
            branches: LinearGuard::dismiss(branches),
        })
    }

    /// Joins two verified profiles directly into a new owned [`PortablePgo`] in `alloc`.
    pub fn join_verified<'id, A: Allocator>(
        &self,
        other: &VerifiedPortablePgo<'_>,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<PortablePgo<'id>, PortablePgoError> {
        let lhs = LinearGuard::new(self.to_portable(alloc)?, move |p: PortablePgo<'id>| {
            p.free(alloc);
        });
        let rhs = LinearGuard::new(other.to_portable(alloc)?, move |p: PortablePgo<'id>| {
            p.free(alloc);
        });
        lhs.join(&rhs, alloc)
    }
}

/// Zero-copy iterator over verified [`BodyObservation`] rows.
#[derive(Clone, Copy)]
pub struct VerifiedBodyIter<'a> {
    remaining: &'a [u8],
}

impl Iterator for VerifiedBodyIter<'_> {
    type Item = BodyObservation;

    fn next(&mut self) -> Option<BodyObservation> {
        let (chunk, rest) = self.remaining.split_at_checked(BODY_OBS_WIRE_SIZE)?;
        self.remaining = rest;
        decode_body_row(chunk).ok()
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        let n = self.remaining.len() / BODY_OBS_WIRE_SIZE;
        (n, Some(n))
    }
}

impl ExactSizeIterator for VerifiedBodyIter<'_> {}
impl FusedIterator for VerifiedBodyIter<'_> {}

/// Zero-copy iterator over verified [`CallSiteObservation`] rows.
#[derive(Clone, Copy)]
pub struct VerifiedCallIter<'a> {
    remaining: &'a [u8],
}

impl Iterator for VerifiedCallIter<'_> {
    type Item = CallSiteObservation;

    fn next(&mut self) -> Option<CallSiteObservation> {
        let (chunk, rest) = self.remaining.split_at_checked(CALL_OBS_WIRE_SIZE)?;
        self.remaining = rest;
        decode_call_row(chunk).ok()
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        let n = self.remaining.len() / CALL_OBS_WIRE_SIZE;
        (n, Some(n))
    }
}

impl ExactSizeIterator for VerifiedCallIter<'_> {}
impl FusedIterator for VerifiedCallIter<'_> {}

/// Zero-copy iterator over verified [`IndirectObservation`] rows.
#[derive(Clone, Copy)]
pub struct VerifiedIndirectIter<'a> {
    remaining: &'a [u8],
}

impl Iterator for VerifiedIndirectIter<'_> {
    type Item = IndirectObservation;

    fn next(&mut self) -> Option<IndirectObservation> {
        let (chunk, rest) = self.remaining.split_at_checked(INDIRECT_OBS_WIRE_SIZE)?;
        self.remaining = rest;
        decode_indirect_row(chunk).ok()
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        let n = self.remaining.len() / INDIRECT_OBS_WIRE_SIZE;
        (n, Some(n))
    }
}

impl ExactSizeIterator for VerifiedIndirectIter<'_> {}
impl FusedIterator for VerifiedIndirectIter<'_> {}

/// Zero-copy iterator over verified [`BranchObservation`] rows.
#[derive(Clone, Copy)]
pub struct VerifiedBranchIter<'a> {
    remaining: &'a [u8],
}

impl Iterator for VerifiedBranchIter<'_> {
    type Item = BranchObservation;

    fn next(&mut self) -> Option<BranchObservation> {
        let (chunk, rest) = self.remaining.split_at_checked(BRANCH_OBS_WIRE_SIZE)?;
        self.remaining = rest;
        decode_branch_row(chunk).ok()
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        let n = self.remaining.len() / BRANCH_OBS_WIRE_SIZE;
        (n, Some(n))
    }
}

impl ExactSizeIterator for VerifiedBranchIter<'_> {}
impl FusedIterator for VerifiedBranchIter<'_> {}

/// Encodes `pgo` into canonical, sorted, deterministic `BLZPGO01` bytes sealed with a 32-byte
/// BLAKE3 integrity trailer.
pub fn encode_blzpgo<'id, A: Allocator>(
    pgo: &PortablePgo<'_>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<UnmanagedVec<'id, u8>, PortablePgoError> {
    let body_count = pgo.bodies.len();
    let call_count = pgo.calls.len();
    let indirect_count = pgo.indirects.len();
    let branch_count = pgo.branches.len();

    if body_count > MAX_PORTABLE_BODY_OBS
        || call_count > MAX_PORTABLE_CALL_OBS
        || indirect_count > MAX_PORTABLE_INDIRECT_OBS
        || branch_count > MAX_PORTABLE_BRANCH_OBS
    {
        return Err(PortablePgoError::LimitExceeded);
    }

    let body_count_u32 = u32::try_from(body_count).map_err(|_| PortablePgoError::LimitExceeded)?;
    let call_count_u32 = u32::try_from(call_count).map_err(|_| PortablePgoError::LimitExceeded)?;
    let indirect_count_u32 =
        u32::try_from(indirect_count).map_err(|_| PortablePgoError::LimitExceeded)?;
    let branch_count_u32 =
        u32::try_from(branch_count).map_err(|_| PortablePgoError::LimitExceeded)?;

    let total_len = compute_wire_len(body_count, call_count, indirect_count, branch_count)?;
    if total_len > MAX_PORTABLE_PGO_BYTES {
        return Err(PortablePgoError::TooLarge);
    }

    let mut out = LinearGuard::new(
        UnmanagedVec::try_with_capacity_in(alloc, total_len)
            .map_err(|_| PortablePgoError::AllocFailure)?,
        move |v: UnmanagedVec<'id, u8>| v.free(alloc),
    );

    push_bytes(&mut out, &PORTABLE_PGO_MAGIC, alloc)?;
    push_bytes(&mut out, &PORTABLE_PGO_VERSION.to_le_bytes(), alloc)?;
    push_bytes(&mut out, &0u32.to_le_bytes(), alloc)?;
    push_bytes(&mut out, &body_count_u32.to_le_bytes(), alloc)?;
    push_bytes(&mut out, &call_count_u32.to_le_bytes(), alloc)?;
    push_bytes(&mut out, &indirect_count_u32.to_le_bytes(), alloc)?;
    push_bytes(&mut out, &branch_count_u32.to_le_bytes(), alloc)?;

    for obs in pgo.bodies.as_slice() {
        push_body_key(&mut out, obs.key, alloc)?;
        push_source_bucket(&mut out, obs.source, alloc)?;
        push_bytes(&mut out, &obs.count.to_le_bytes(), alloc)?;
    }

    for obs in pgo.calls.as_slice() {
        push_body_key(&mut out, obs.key.caller, alloc)?;
        push_bytes(&mut out, &obs.key.site_ordinal.to_le_bytes(), alloc)?;
        push_bytes(&mut out, &[0u8; 4], alloc)?;
        push_body_key(&mut out, obs.key.callee, alloc)?;
        push_source_bucket(&mut out, obs.source, alloc)?;
        push_bytes(&mut out, &obs.count.to_le_bytes(), alloc)?;
    }

    for obs in pgo.indirects.as_slice() {
        push_body_key(&mut out, obs.key.caller, alloc)?;
        push_bytes(&mut out, &obs.key.site_ordinal.to_le_bytes(), alloc)?;
        push_bytes(&mut out, &[0u8; 4], alloc)?;
        push_body_key(&mut out, obs.key.target, alloc)?;
        push_source_bucket(&mut out, obs.source, alloc)?;
        push_bytes(&mut out, &obs.count.to_le_bytes(), alloc)?;
    }

    for obs in pgo.branches.as_slice() {
        push_body_key(&mut out, obs.key.body, alloc)?;
        push_bytes(&mut out, &obs.key.block_ordinal.to_le_bytes(), alloc)?;
        push_bytes(&mut out, &[0u8; 4], alloc)?;
        push_source_bucket(&mut out, obs.source, alloc)?;
        push_bytes(&mut out, &obs.taken.to_le_bytes(), alloc)?;
        push_bytes(&mut out, &obs.not_taken.to_le_bytes(), alloc)?;
    }

    let digest = ContentId::of(PORTABLE_PGO_TRAILER_DOMAIN, out.as_slice()).0;
    push_bytes(&mut out, &digest, alloc)?;

    Ok(LinearGuard::dismiss(out))
}

/// Verifies `bytes` once (Rule 74) and returns a zero-copy [`VerifiedPortablePgo`] proof token.
///
/// Checks magic, version, reserved flags, entry/byte caps, exact length, constant-time BLAKE3
/// trailer digest, bucket tags, non-zero counts, and strict ascending canonical order.
pub fn decode_blzpgo<'a>(bytes: &'a [u8]) -> Result<VerifiedPortablePgo<'a>, PortablePgoError> {
    decode_blzpgo_planted(bytes, NoPlant)
}

pub(crate) fn decode_blzpgo_planted<'a>(
    bytes: &'a [u8],
    plant: impl Planted<PortablePgoPlant>,
) -> Result<VerifiedPortablePgo<'a>, PortablePgoError> {
    let min_len = PORTABLE_PGO_HEADER_SIZE + PORTABLE_PGO_TRAILER_SIZE;
    if bytes.len() < min_len {
        return Err(PortablePgoError::TooShort);
    }
    if bytes.len() > MAX_PORTABLE_PGO_BYTES {
        return Err(PortablePgoError::TooLarge);
    }

    let magic = bytes.get(0..8).ok_or(PortablePgoError::TooShort)?;
    if magic != PORTABLE_PGO_MAGIC {
        return Err(PortablePgoError::BadMagic);
    }

    let version = read_u32_le(bytes, 8)?;
    if version != PORTABLE_PGO_VERSION {
        return Err(PortablePgoError::BadVersion { version });
    }

    let flags = read_u32_le(bytes, 12)?;
    if flags != 0 {
        return Err(PortablePgoError::NonZeroReserved);
    }

    let body_count = usize::try_from(read_u32_le(bytes, 16)?).map_err(|_| PortablePgoError::LimitExceeded)?;
    let call_count = usize::try_from(read_u32_le(bytes, 20)?).map_err(|_| PortablePgoError::LimitExceeded)?;
    let indirect_count =
        usize::try_from(read_u32_le(bytes, 24)?).map_err(|_| PortablePgoError::LimitExceeded)?;
    let branch_count =
        usize::try_from(read_u32_le(bytes, 28)?).map_err(|_| PortablePgoError::LimitExceeded)?;

    if !plant.has(PortablePgoPlant::SkipLimitCheck)
        && (body_count > MAX_PORTABLE_BODY_OBS
            || call_count > MAX_PORTABLE_CALL_OBS
            || indirect_count > MAX_PORTABLE_INDIRECT_OBS
            || branch_count > MAX_PORTABLE_BRANCH_OBS)
    {
        return Err(PortablePgoError::LimitExceeded);
    }

    let expected_len = compute_wire_len(body_count, call_count, indirect_count, branch_count)?;
    if bytes.len() != expected_len {
        return Err(PortablePgoError::LengthMismatch);
    }

    let payload_end = bytes
        .len()
        .checked_sub(PORTABLE_PGO_TRAILER_SIZE)
        .ok_or(PortablePgoError::TooShort)?;
    let payload = bytes.get(..payload_end).ok_or(PortablePgoError::TooShort)?;
    let trailer = read_array_32(bytes, payload_end)?;
    let computed = ContentId::of(PORTABLE_PGO_TRAILER_DOMAIN, payload).0;

    if !plant.has(PortablePgoPlant::SkipDigestCheck) && !ct_eq_32(&computed, &trailer) {
        return Err(PortablePgoError::BadDigest);
    }

    let bodies_bytes = body_count
        .checked_mul(BODY_OBS_WIRE_SIZE)
        .ok_or(PortablePgoError::LengthMismatch)?;
    let calls_bytes = call_count
        .checked_mul(CALL_OBS_WIRE_SIZE)
        .ok_or(PortablePgoError::LengthMismatch)?;
    let indirects_bytes = indirect_count
        .checked_mul(INDIRECT_OBS_WIRE_SIZE)
        .ok_or(PortablePgoError::LengthMismatch)?;

    let calls_offset = PORTABLE_PGO_HEADER_SIZE
        .checked_add(bodies_bytes)
        .ok_or(PortablePgoError::LengthMismatch)?;
    let indirects_offset = calls_offset
        .checked_add(calls_bytes)
        .ok_or(PortablePgoError::LengthMismatch)?;
    let branches_offset = indirects_offset
        .checked_add(indirects_bytes)
        .ok_or(PortablePgoError::LengthMismatch)?;

    let check_order = !plant.has(PortablePgoPlant::SkipOrderCheck);

    // Verify section 1: bodies.
    let bodies_slice = bytes
        .get(PORTABLE_PGO_HEADER_SIZE..calls_offset)
        .ok_or(PortablePgoError::LengthMismatch)?;
    let mut prev_body: Option<(PortableBodyKey, PgoSourceBucket)> = None;
    for chunk in bodies_slice.chunks_exact(BODY_OBS_WIRE_SIZE) {
        let row = decode_body_row(chunk)?;
        if row.count == 0 {
            return Err(PortablePgoError::ZeroObservation);
        }
        let cur_key = (row.key, row.source);
        if check_order
            && let Some(prev) = prev_body
            && cur_key <= prev
        {
            return Err(PortablePgoError::UnsortedOrDuplicateEntry);
        }
        prev_body = Some(cur_key);
    }

    // Verify section 2: direct calls.
    let calls_slice = bytes
        .get(calls_offset..indirects_offset)
        .ok_or(PortablePgoError::LengthMismatch)?;
    let mut prev_call: Option<(PortableCallSiteKey, PgoSourceBucket)> = None;
    for chunk in calls_slice.chunks_exact(CALL_OBS_WIRE_SIZE) {
        let row = decode_call_row(chunk)?;
        if row.count == 0 {
            return Err(PortablePgoError::ZeroObservation);
        }
        let cur_key = (row.key, row.source);
        if check_order
            && let Some(prev) = prev_call
            && cur_key <= prev
        {
            return Err(PortablePgoError::UnsortedOrDuplicateEntry);
        }
        prev_call = Some(cur_key);
    }

    // Verify section 3: indirect targets.
    let indirects_slice = bytes
        .get(indirects_offset..branches_offset)
        .ok_or(PortablePgoError::LengthMismatch)?;
    let mut prev_indirect: Option<(PortableIndirectKey, PgoSourceBucket)> = None;
    for chunk in indirects_slice.chunks_exact(INDIRECT_OBS_WIRE_SIZE) {
        let row = decode_indirect_row(chunk)?;
        if row.count == 0 {
            return Err(PortablePgoError::ZeroObservation);
        }
        let cur_key = (row.key, row.source);
        if check_order
            && let Some(prev) = prev_indirect
            && cur_key <= prev
        {
            return Err(PortablePgoError::UnsortedOrDuplicateEntry);
        }
        prev_indirect = Some(cur_key);
    }

    // Verify section 4: branches.
    let branches_slice = bytes
        .get(branches_offset..payload_end)
        .ok_or(PortablePgoError::LengthMismatch)?;
    let mut prev_branch: Option<(PortableBranchKey, PgoSourceBucket)> = None;
    for chunk in branches_slice.chunks_exact(BRANCH_OBS_WIRE_SIZE) {
        let row = decode_branch_row(chunk)?;
        if row.taken == 0 && row.not_taken == 0 {
            return Err(PortablePgoError::ZeroObservation);
        }
        let cur_key = (row.key, row.source);
        if check_order
            && let Some(prev) = prev_branch
            && cur_key <= prev
        {
            return Err(PortablePgoError::UnsortedOrDuplicateEntry);
        }
        prev_branch = Some(cur_key);
    }

    Ok(VerifiedPortablePgo {
        bytes,
        digest: trailer,
        body_count,
        call_count,
        indirect_count,
        branch_count,
        calls_offset,
        indirects_offset,
        branches_offset,
    })
}

/// Per-source-bucket integer multipliers applied by [`project_weights`].
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct SourceBucketWeights {
    pub ci_shard: u32,
    pub release_attested: u32,
    pub local_run: u32,
}

impl SourceBucketWeights {
    /// Equal weighting (`1x` for every bucket kind).
    pub const EQUAL: SourceBucketWeights =
        SourceBucketWeights { ci_shard: 1, release_attested: 1, local_run: 1 };

    /// Default weighting preferring local runs over attested release over CI shards.
    pub const DEFAULT: SourceBucketWeights =
        SourceBucketWeights { ci_shard: 1, release_attested: 2, local_run: 4 };

    #[inline]
    pub fn weight_for(self, bucket: PgoSourceBucket) -> u64 {
        match bucket {
            PgoSourceBucket::CiShard(_) => u64::from(self.ci_shard),
            PgoSourceBucket::ReleaseAttested(_) => u64::from(self.release_attested),
            PgoSourceBucket::LocalRun(_) => u64::from(self.local_run),
        }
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
        let scaled = u128::from(weight).saturating_mul(u128::from(pm)) / 1_000u128;
        u64::try_from(scaled).unwrap_or(u64::MAX).max(1)
    }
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

/// Query describing one current-build function for 2-tier stale-profile matching.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct StaleBodyQuery {
    /// Current function's exact `(item_body_digest, cfg_shape_digest)`.
    pub key: PortableBodyKey,
    /// Stable item identity hash (`item_path_hash` / symbol digest) surviving body edits.
    pub item_path_hash: Option<[u8; 32]>,
}

impl StaleBodyQuery {
    #[inline]
    pub const fn new(key: PortableBodyKey, item_path_hash: Option<[u8; 32]>) -> Self {
        Self { key, item_path_hash }
    }
}

/// Matched body weight and confidence tier returned by 2-tier stale-profile lookup.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct StaleBodyMatch {
    /// Historical profile key that matched (`query.key` on Tier 1 exact hits).
    pub matched_key: PortableBodyKey,
    /// Un-decayed projected weight stored in the profile.
    pub raw_weight: u64,
    /// Effective weight after applying [`StaleMatchPolicy`] confidence decay.
    pub decayed_weight: u64,
    /// Confidence tier that produced this match.
    pub confidence: MatchConfidence,
}

/// Matched conditional branch weights and confidence tier returned by 2-tier stale-profile lookup.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct StaleBranchMatch {
    pub matched_key: PortableBodyKey,
    pub taken: u64,
    pub not_taken: u64,
    pub confidence: MatchConfidence,
}

/// Aggregated per-body weight summed across all distinct [`PgoSourceBucket`]s.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ProjectedBodyWeight {
    pub key: PortableBodyKey,
    pub weight: u64,
}

/// Aggregated per-call-site weight summed across all distinct [`PgoSourceBucket`]s.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ProjectedCallWeight {
    pub key: PortableCallSiteKey,
    pub weight: u64,
}

/// Aggregated per-indirect-target weight summed across all distinct [`PgoSourceBucket`]s.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ProjectedIndirectWeight {
    pub key: PortableIndirectKey,
    pub weight: u64,
}

/// Aggregated per-branch `(taken, not_taken)` counts summed across distinct [`PgoSourceBucket`]s.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ProjectedBranchWeight {
    pub key: PortableBranchKey,
    pub taken: u64,
    pub not_taken: u64,
}

/// Deterministic projected PGO weights ready for `blaze-lir` / `blaze-emit` inlining, tier-up,
/// and hot/cold page packing (`pack_module_pages`), stored with zero embedded allocators.
#[blaze::linear]
pub struct ProjectedPortableWeights<'id> {
    brand: PhantomData<&'id mut &'id ()>,
    bodies: Vec<ProjectedBodyWeight>,
    calls: Vec<ProjectedCallWeight>,
    indirects: Vec<ProjectedIndirectWeight>,
    branches: Vec<ProjectedBranchWeight>,
    total_body_weight: u64,
    total_call_weight: u64,
}

impl<'id> ProjectedPortableWeights<'id> {
    #[inline]
    pub fn bodies(&self) -> &[ProjectedBodyWeight] {
        self.bodies.as_slice()
    }

    #[inline]
    pub fn calls(&self) -> &[ProjectedCallWeight] {
        self.calls.as_slice()
    }

    #[inline]
    pub fn indirects(&self) -> &[ProjectedIndirectWeight] {
        self.indirects.as_slice()
    }

    #[inline]
    pub fn branches(&self) -> &[ProjectedBranchWeight] {
        self.branches.as_slice()
    }

    #[inline]
    pub const fn total_body_weight(&self) -> u64 {
        self.total_body_weight
    }

    #[inline]
    pub const fn total_call_weight(&self) -> u64 {
        self.total_call_weight
    }

    /// Looks up the projected body weight of `key` (`0` if absent).
    #[inline]
    pub fn body_weight(&self, key: PortableBodyKey) -> u64 {
        match self.bodies.as_slice().binary_search_by_key(&key, |b| b.key) {
            Ok(idx) => self.bodies.as_slice().get(idx).map_or(0, |b| b.weight),
            Err(_) => 0,
        }
    }

    /// Looks up the projected call weight of `key` (`0` if absent).
    #[inline]
    pub fn call_weight(&self, key: PortableCallSiteKey) -> u64 {
        match self.calls.as_slice().binary_search_by_key(&key, |c| c.key) {
            Ok(idx) => self.calls.as_slice().get(idx).map_or(0, |c| c.weight),
            Err(_) => 0,
        }
    }

    /// Looks up the projected `(taken, not_taken)` weights of branch `key`.
    #[inline]
    pub fn branch_weight(&self, key: PortableBranchKey) -> Option<(u64, u64)> {
        let idx = self.branches.as_slice().binary_search_by_key(&key, |b| b.key).ok()?;
        let row = self.branches.as_slice().get(idx)?;
        Some((row.taken, row.not_taken))
    }

    /// Deterministic, zero-allocation 2-tier Wax/BOLT-style stale-profile body lookup:
    /// - **Tier 1 (`Exact`):** exact `(item_body_digest, cfg_shape_digest)` -> 100% weight.
    /// - **Tier 2a (`StaleShapeExact`):** matching `cfg_shape_digest` with stable `item_path_hash`
    ///   (or unambiguous unique `cfg_shape_digest` when `allow_unique_shape_fallback`) -> decayed weight.
    /// - **Tier 2b (`StaleSymbol`):** matching stable `item_path_hash` / symbol alone -> bounded decay.
    #[inline]
    pub fn match_body(
        &self,
        query: StaleBodyQuery,
        policy: StaleMatchPolicy,
        stats: &mut StaleMatchStats,
    ) -> Option<StaleBodyMatch> {
        self.match_body_with_symbol_map(query, |_| None, policy, stats)
    }

    /// Deterministic, zero-allocation 2-tier stale-profile body lookup with an optional caller-supplied
    /// historical `PortableBodyKey -> item_path_hash` mapping for disambiguating functions that
    /// share an identical `cfg_shape_digest`.
    pub fn match_body_with_symbol_map(
        &self,
        query: StaleBodyQuery,
        symbol_of_key: impl Fn(PortableBodyKey) -> Option<[u8; 32]>,
        policy: StaleMatchPolicy,
        stats: &mut StaleMatchStats,
    ) -> Option<StaleBodyMatch> {
        let bodies = self.bodies.as_slice();

        // Tier 1: exact `(item_body_digest, cfg_shape_digest)` ALWAYS wins (O(log N), 100%).
        if let Ok(idx) = bodies.binary_search_by_key(&query.key, |b| b.key)
            && let Some(row) = bodies.get(idx)
            && row.weight > 0
        {
            stats.record_hit(MatchConfidence::Exact);
            return Some(StaleBodyMatch {
                matched_key: row.key,
                raw_weight: row.weight,
                decayed_weight: policy.decay_weight(row.weight, MatchConfidence::Exact),
                confidence: MatchConfidence::Exact,
            });
        }

        let target_sym = query.item_path_hash.filter(|&s| s != [0u8; 32]);
        let has_cfg = query.key.cfg_shape_digest != [0u8; 32];

        // Tier 2a: exact CFG shape fallback (default 75% confidence decay).
        if policy.stale_shape_permille > 0 && has_cfg {
            // 2a-1: Prefer `(stable item_path_hash, exact cfg_shape_digest)`.
            if let Some(sym) = target_sym {
                let mut best: Option<ProjectedBodyWeight> = None;
                for &row in bodies {
                    if row.weight == 0 || row.key.cfg_shape_digest != query.key.cfg_shape_digest {
                        continue;
                    }
                    let same_sym =
                        row.key.item_body_digest == sym || symbol_of_key(row.key) == Some(sym);
                    if !same_sym {
                        continue;
                    }
                    let replace = match best {
                        None => true,
                        Some(prev) => {
                            row.weight > prev.weight
                                || (row.weight == prev.weight && row.key < prev.key)
                        }
                    };
                    if replace {
                        best = Some(row);
                    }
                }
                if let Some(row) = best {
                    stats.record_hit(MatchConfidence::StaleShapeExact);
                    return Some(StaleBodyMatch {
                        matched_key: row.key,
                        raw_weight: row.weight,
                        decayed_weight: policy
                            .decay_weight(row.weight, MatchConfidence::StaleShapeExact),
                        confidence: MatchConfidence::StaleShapeExact,
                    });
                }
            }

            // 2a-2: Unambiguous unique `cfg_shape_digest` fallback (never guesses on 2+ matches
            // and never crosses a conflicting known `symbol_of_key`).
            if policy.allow_unique_shape_fallback {
                let mut unique: Option<ProjectedBodyWeight> = None;
                let mut count: usize = 0;
                for &row in bodies {
                    if row.weight == 0 || row.key.cfg_shape_digest != query.key.cfg_shape_digest {
                        continue;
                    }
                    if let (Some(want), Some(have)) = (target_sym, symbol_of_key(row.key))
                        && have != want
                    {
                        continue;
                    }
                    count = count.saturating_add(1);
                    if count == 1 {
                        unique = Some(row);
                    } else {
                        unique = None;
                        break;
                    }
                }
                if count == 1
                    && let Some(row) = unique
                {
                    stats.record_hit(MatchConfidence::StaleShapeExact);
                    return Some(StaleBodyMatch {
                        matched_key: row.key,
                        raw_weight: row.weight,
                        decayed_weight: policy
                            .decay_weight(row.weight, MatchConfidence::StaleShapeExact),
                        confidence: MatchConfidence::StaleShapeExact,
                    });
                }
            }
        }

        // Tier 2b: symbol-only fallback with stronger bounded decay (default 50%).
        if policy.stale_symbol_permille > 0 {
            let sym_fallback = target_sym.unwrap_or(query.key.item_body_digest);
            if sym_fallback != [0u8; 32] {
                let mut best: Option<ProjectedBodyWeight> = None;
                for &row in bodies {
                    if row.weight == 0 {
                        continue;
                    }
                    let same_sym = row.key.item_body_digest == sym_fallback
                        || symbol_of_key(row.key) == Some(sym_fallback);
                    if !same_sym {
                        continue;
                    }
                    let replace = match best {
                        None => true,
                        Some(prev) => {
                            row.weight > prev.weight
                                || (row.weight == prev.weight && row.key < prev.key)
                        }
                    };
                    if replace {
                        best = Some(row);
                    }
                }
                if let Some(row) = best {
                    stats.record_hit(MatchConfidence::StaleSymbol);
                    return Some(StaleBodyMatch {
                        matched_key: row.key,
                        raw_weight: row.weight,
                        decayed_weight: policy
                            .decay_weight(row.weight, MatchConfidence::StaleSymbol),
                        confidence: MatchConfidence::StaleSymbol,
                    });
                }
            }
        }

        stats.record_miss();
        None
    }

    /// 2-tier stale-profile branch lookup for `(query, block_ordinal)`: matches on Tier 1 `Exact`
    /// (100%) or Tier 2a `StaleShapeExact` (decayed, safe because identical CFG shape preserves
    /// `block_ordinal` 1:1), and refuses to guess block ordinals on `StaleSymbol`.
    pub fn match_branch_with_symbol_map(
        &self,
        query: StaleBodyQuery,
        block_ordinal: u32,
        symbol_of_key: impl Fn(PortableBodyKey) -> Option<[u8; 32]>,
        policy: StaleMatchPolicy,
        stats: &mut StaleMatchStats,
    ) -> Option<StaleBranchMatch> {
        let exact_key = PortableBranchKey { body: query.key, block_ordinal };
        if let Some((taken, not_taken)) = self.branch_weight(exact_key) {
            stats.record_hit(MatchConfidence::Exact);
            return Some(StaleBranchMatch {
                matched_key: query.key,
                taken,
                not_taken,
                confidence: MatchConfidence::Exact,
            });
        }
        if policy.stale_shape_permille > 0 {
            let mut body_stats = StaleMatchStats::ZERO;
            let shape_only_policy = StaleMatchPolicy { stale_symbol_permille: 0, ..policy };
            if let Some(m) =
                self.match_body_with_symbol_map(query, symbol_of_key, shape_only_policy, &mut body_stats)
                && m.confidence == MatchConfidence::StaleShapeExact
                && let Some((taken, not_taken)) =
                    self.branch_weight(PortableBranchKey { body: m.matched_key, block_ordinal })
            {
                stats.record_hit(MatchConfidence::StaleShapeExact);
                return Some(StaleBranchMatch {
                    matched_key: m.matched_key,
                    taken: policy.decay_weight(taken, MatchConfidence::StaleShapeExact),
                    not_taken: policy.decay_weight(not_taken, MatchConfidence::StaleShapeExact),
                    confidence: MatchConfidence::StaleShapeExact,
                });
            }
        }
        stats.record_miss();
        None
    }

    /// Coarse [`PgoTier`] of `key`, matching [`PgoSiteTable::tier_of`] thresholds (Rule 30).
    #[inline]
    pub fn tier_of(&self, key: PortableBodyKey) -> PgoTier {
        let w = self.body_weight(key);
        if w == 0 {
            return PgoTier::Cold;
        }
        let denom = self.total_body_weight.max(self.total_call_weight).max(1);
        let ppm = w.saturating_mul(1_000_000) / denom;
        if ppm >= 10_000 || w >= 100 {
            PgoTier::Hot
        } else if ppm >= 1_000 || w >= 10 {
            PgoTier::Warm
        } else {
            PgoTier::Cold
        }
    }

    /// Bridges these portable projected weights into a local [`PgoSiteTable`] directly consumable
    /// by `blaze-lir` / `blaze-emit` guided inlining, LTO, PIC devirtualization, and page packing.
    pub fn to_pgo_site_table<A: Allocator + Copy>(
        &self,
        resolve_body: impl Fn(PortableBodyKey) -> Option<BodyId>,
        default_weight: u64,
        alloc: A,
    ) -> PgoSiteTable<A> {
        let scratch_allocator = Erased::new(alloc);
        let scratch_alloc = scratch_allocator.handle();
        let mut raw_bodies = LinearGuard::new(
            with alloc = scratch_alloc { Vec::with_capacity(self.bodies.len()) },
            move |v: Vec<_>| with alloc = scratch_alloc { v.free() },
        );
        for b in self.bodies.as_slice() {
            if let Some(body) = resolve_body(b.key) {
                with alloc = scratch_alloc { raw_bodies.push(BodyWeight { body, weight: b.weight }) };
            }
        }

        let mut raw_sites = LinearGuard::new(
            with alloc = scratch_alloc { Vec::with_capacity(self.calls.len()) },
            move |v: Vec<_>| with alloc = scratch_alloc { v.free() },
        );
        for c in self.calls.as_slice() {
            if let Some(caller) = resolve_body(c.key.caller) {
                with alloc = scratch_alloc { raw_sites.push(SiteEntry {
                    caller,
                    site_inst: c.key.site_ordinal,
                    weight: c.weight,
                }) };
            }
        }

        let mut raw_indirect = LinearGuard::new(
            with alloc = scratch_alloc { Vec::with_capacity(self.indirects.len()) },
            move |v: Vec<_>| with alloc = scratch_alloc { v.free() },
        );
        for ind in self.indirects.as_slice() {
            if let (Some(caller), Some(target)) =
                (resolve_body(ind.key.caller), resolve_body(ind.key.target))
            {
                let mut entry = IndirectSiteEntry {
                    caller,
                    site_inst: ind.key.site_ordinal,
                    top_targets: [
                        IndirectTargetCount { target, count: ind.weight },
                        IndirectTargetCount::EMPTY,
                    ],
                    total_count: ind.weight,
                };
                if MAX_INDIRECT_TARGETS >= 2 {
                    entry.normalize();
                }
                with alloc = scratch_alloc { raw_indirect.push(entry) };
            }
        }

        PgoSiteTable::new_with_indirect_in(
            raw_sites.as_slice(),
            raw_bodies.as_slice(),
            raw_indirect.as_slice(),
            default_weight,
            alloc,
        )
    }

    /// Bridges these portable projected weights into a local [`PgoSiteTable`] using 2-tier
    /// Wax/BOLT-style stale-profile matching against current-build `(BodyId, StaleBodyQuery)`
    /// targets, returning both the resolved table (with persisted [`BodyIdentity`] metadata) and
    /// causal [`StaleMatchStats`] (Rule 23).
    pub fn to_pgo_site_table_with_stale<A: Allocator + Copy>(
        &self,
        targets: &[(BodyId, StaleBodyQuery)],
        symbol_of_key: impl Fn(PortableBodyKey) -> Option<[u8; 32]>,
        policy: StaleMatchPolicy,
        default_weight: u64,
        alloc: A,
    ) -> (PgoSiteTable<A>, StaleMatchStats) {
        let scratch_allocator = Erased::new(alloc);
        let scratch_alloc = scratch_allocator.handle();
        let mut stats = StaleMatchStats::ZERO;
        let mut raw_bodies = LinearGuard::new(
            with alloc = scratch_alloc { Vec::with_capacity(targets.len()) },
            move |v: Vec<_>| with alloc = scratch_alloc { v.free() },
        );
        let mut raw_identities = LinearGuard::new(
            with alloc = scratch_alloc { Vec::with_capacity(targets.len()) },
            move |v: Vec<_>| with alloc = scratch_alloc { v.free() },
        );
        let mut matched_targets = LinearGuard::new(
            with alloc = scratch_alloc { Vec::with_capacity(targets.len()) },
            move |v: Vec<(BodyId, StaleBodyMatch)>| with alloc = scratch_alloc { v.free() },
        );
        let mut old_to_new = LinearGuard::new(
            with alloc = scratch_alloc { Vec::with_capacity(targets.len()) },
            move |v: Vec<(PortableBodyKey, BodyId)>| with alloc = scratch_alloc { v.free() },
        );

        for &(body, query) in targets {
            let sym = query.item_path_hash.unwrap_or(query.key.item_body_digest);
            let identity = BodyIdentity {
                body,
                item_path_hash: sym,
                cfg_shape_digest: query.key.cfg_shape_digest,
            };
            if identity.is_valid() {
                with alloc = scratch_alloc { raw_identities.push(identity) };
            }
            if let Some(m) = self.match_body_with_symbol_map(query, &symbol_of_key, policy, &mut stats)
                && m.decayed_weight > 0
            {
                with alloc = scratch_alloc { raw_bodies.push(BodyWeight { body, weight: m.decayed_weight }) };
                with alloc = scratch_alloc { matched_targets.push((body, m)) };
                with alloc = scratch_alloc { old_to_new.push((m.matched_key, body)) };
            }
        }

        old_to_new.sort_unstable_by(|a, b| a.0.cmp(&b.0).then_with(|| a.1.cmp(&b.1)));

        let calls_slice = self.calls.as_slice();
        let indirects_slice = self.indirects.as_slice();
        let mut raw_sites = LinearGuard::new(
            with alloc = scratch_alloc { Vec::new() },
            move |v: Vec<_>| with alloc = scratch_alloc { v.free() },
        );
        let mut raw_indirect = LinearGuard::new(
            with alloc = scratch_alloc { Vec::new() },
            move |v: Vec<_>| with alloc = scratch_alloc { v.free() },
        );

        for &(body, m) in matched_targets.as_slice() {
            // Only remap site/indirect ordinals when CFG shape is unchanged (`Exact` or
            // `StaleShapeExact`); a `StaleSymbol` match may have shifted instruction/site ordinals.
            if !matches!(m.confidence, MatchConfidence::Exact | MatchConfidence::StaleShapeExact) {
                continue;
            }
            let c_start = calls_slice.partition_point(|c| c.key.caller < m.matched_key);
            if let Some(tail) = calls_slice.get(c_start..) {
                for c in tail {
                    if c.key.caller != m.matched_key {
                        break;
                    }
                    let w = policy.decay_weight(c.weight, m.confidence);
                    if w > 0 {
                        with alloc = scratch_alloc { raw_sites.push(SiteEntry {
                            caller: body,
                            site_inst: c.key.site_ordinal,
                            weight: w,
                        }) };
                    }
                }
            }

            let i_start = indirects_slice.partition_point(|ind| ind.key.caller < m.matched_key);
            if let Some(tail) = indirects_slice.get(i_start..) {
                for ind in tail {
                    if ind.key.caller != m.matched_key {
                        break;
                    }
                    let target = match old_to_new
                        .as_slice()
                        .binary_search_by_key(&ind.key.target, |row| row.0)
                    {
                        Ok(idx) => old_to_new.as_slice().get(idx).map_or(
                            BodyId(ind.key.target.item_body_digest),
                            |row| row.1,
                        ),
                        Err(_) => BodyId(ind.key.target.item_body_digest),
                    };
                    let w = policy.decay_weight(ind.weight, m.confidence);
                    if w > 0 {
                        let mut entry = IndirectSiteEntry {
                            caller: body,
                            site_inst: ind.key.site_ordinal,
                            top_targets: [
                                IndirectTargetCount { target, count: w },
                                IndirectTargetCount::EMPTY,
                            ],
                            total_count: w,
                        };
                        if MAX_INDIRECT_TARGETS >= 2 {
                            entry.normalize();
                        }
                        with alloc = scratch_alloc { raw_indirect.push(entry) };
                    }
                }
            }
        }

        let table = PgoSiteTable::new_with_identities_in(
            raw_sites.as_slice(),
            raw_bodies.as_slice(),
            raw_indirect.as_slice(),
            raw_identities.as_slice(),
            default_weight,
            alloc,
        );
        (table, stats)
    }

    /// Consumes these projected weights, freeing all four vectors in `alloc`.
    #[inline]
    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        { let scratch_alloc = Erased::new(alloc.alloc()); with alloc = scratch_alloc.handle() { self.bodies.free() } };
        { let scratch_alloc = Erased::new(alloc.alloc()); with alloc = scratch_alloc.handle() { self.calls.free() } };
        { let scratch_alloc = Erased::new(alloc.alloc()); with alloc = scratch_alloc.handle() { self.indirects.free() } };
        { let scratch_alloc = Erased::new(alloc.alloc()); with alloc = scratch_alloc.handle() { self.branches.free() } };
    }
}

impl<'b, 'id, A: Allocator> DropWith<&'b BrandedAlloc<'id, A>> for ProjectedPortableWeights<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'b BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

/// Deterministically projects a [`PortablePgo`] lattice by summing weighted counts across
/// distinct [`PgoSourceBucket`]s for each portable key.
pub fn project_weights<'id, A: Allocator>(
    pgo: &PortablePgo<'_>,
    weights: SourceBucketWeights,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<ProjectedPortableWeights<'id>, PortablePgoError> {
    project_iters(
        pgo.bodies().iter().copied(),
        pgo.calls().iter().copied(),
        pgo.indirects().iter().copied(),
        pgo.branches().iter().copied(),
        weights,
        alloc,
    )
}

/// Deterministically projects a verified zero-copy [`VerifiedPortablePgo`] directly from wire bytes.
pub fn project_verified_weights<'id, A: Allocator>(
    pgo: &VerifiedPortablePgo<'_>,
    weights: SourceBucketWeights,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<ProjectedPortableWeights<'id>, PortablePgoError> {
    project_iters(
        pgo.bodies(),
        pgo.calls(),
        pgo.indirects(),
        pgo.branches(),
        weights,
        alloc,
    )
}

fn project_iters<'id, A: Allocator>(
    body_iter: impl Iterator<Item = BodyObservation>,
    call_iter: impl Iterator<Item = CallSiteObservation>,
    indirect_iter: impl Iterator<Item = IndirectObservation>,
    branch_iter: impl Iterator<Item = BranchObservation>,
    weights: SourceBucketWeights,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<ProjectedPortableWeights<'id>, PortablePgoError> {
        let scratch_allocator = Erased::new(alloc.alloc());
        let scratch_alloc = scratch_allocator.handle();
    let mut bodies = LinearGuard::new(
        Vec::new(),
        move |v: Vec<ProjectedBodyWeight>| with alloc = scratch_alloc { v.free() },
    );
    let mut total_body_weight: u64 = 0;
    for obs in body_iter {
        let w = obs.count.saturating_mul(weights.weight_for(obs.source));
        if w == 0 {
            continue;
        }
        total_body_weight = total_body_weight.saturating_add(w);
        if let Some(last) = bodies.as_mut_slice().last_mut()
            && last.key == obs.key
        {
            last.weight = last.weight.saturating_add(w);
        } else {
            with alloc = scratch_alloc { bodies
                .try_push(ProjectedBodyWeight { key: obs.key, weight: w }) }
                .map_err(|_| PortablePgoError::AllocFailure)?;
        }
    }

    let mut calls = LinearGuard::new(
        Vec::new(),
        move |v: Vec<ProjectedCallWeight>| with alloc = scratch_alloc { v.free() },
    );
    let mut total_call_weight: u64 = 0;
    for obs in call_iter {
        let w = obs.count.saturating_mul(weights.weight_for(obs.source));
        if w == 0 {
            continue;
        }
        total_call_weight = total_call_weight.saturating_add(w);
        if let Some(last) = calls.as_mut_slice().last_mut()
            && last.key == obs.key
        {
            last.weight = last.weight.saturating_add(w);
        } else {
            with alloc = scratch_alloc { calls
                .try_push(ProjectedCallWeight { key: obs.key, weight: w }) }
                .map_err(|_| PortablePgoError::AllocFailure)?;
        }
    }

    let mut indirects = LinearGuard::new(
        Vec::new(),
        move |v: Vec<ProjectedIndirectWeight>| with alloc = scratch_alloc { v.free() },
    );
    for obs in indirect_iter {
        let w = obs.count.saturating_mul(weights.weight_for(obs.source));
        if w == 0 {
            continue;
        }
        if let Some(last) = indirects.as_mut_slice().last_mut()
            && last.key == obs.key
        {
            last.weight = last.weight.saturating_add(w);
        } else {
            with alloc = scratch_alloc { indirects
                .try_push(ProjectedIndirectWeight { key: obs.key, weight: w }) }
                .map_err(|_| PortablePgoError::AllocFailure)?;
        }
    }

    let mut branches = LinearGuard::new(
        Vec::new(),
        move |v: Vec<ProjectedBranchWeight>| with alloc = scratch_alloc { v.free() },
    );
    for obs in branch_iter {
        let mult = weights.weight_for(obs.source);
        let taken = obs.taken.saturating_mul(mult);
        let not_taken = obs.not_taken.saturating_mul(mult);
        if taken == 0 && not_taken == 0 {
            continue;
        }
        if let Some(last) = branches.as_mut_slice().last_mut()
            && last.key == obs.key
        {
            last.taken = last.taken.saturating_add(taken);
            last.not_taken = last.not_taken.saturating_add(not_taken);
        } else {
            with alloc = scratch_alloc { branches
                .try_push(ProjectedBranchWeight { key: obs.key, taken, not_taken }) }
                .map_err(|_| PortablePgoError::AllocFailure)?;
        }
    }

    Ok(ProjectedPortableWeights {
            brand: PhantomData,
        bodies: LinearGuard::dismiss(bodies),
        calls: LinearGuard::dismiss(calls),
        indirects: LinearGuard::dismiss(indirects),
        branches: LinearGuard::dismiss(branches),
        total_body_weight,
        total_call_weight,
    })
}

// ---------------------------------------------------------------------------
// Internal canonicalization, merge, and wire helpers
// ---------------------------------------------------------------------------

#[inline]
fn alloc_vec<'id, T, A: Allocator>(
    alloc: &BrandedAlloc<'id, A>,
    cap: usize,
) -> Result<Vec<T>, PortablePgoError> {
        let scratch_allocator = Erased::new(alloc.alloc());
        let scratch_alloc = scratch_allocator.handle();
    with alloc = scratch_alloc { Vec::try_with_capacity(cap) }.map_err(|_| PortablePgoError::AllocFailure)
}

#[inline]
fn combine_count(lhs: u64, rhs: u64, sum_instead_of_max: bool) -> u64 {
    if sum_instead_of_max {
        lhs.saturating_add(rhs)
    } else {
        lhs.max(rhs)
    }
}

fn canonicalize_bodies<'id, A: Allocator>(
    raw: &[BodyObservation],
    alloc: &BrandedAlloc<'id, A>,
    sum_instead_of_max: bool,
    skip_sort: bool,
) -> Result<Vec<BodyObservation>, PortablePgoError> {
        let scratch_allocator = Erased::new(alloc.alloc());
        let scratch_alloc = scratch_allocator.handle();
    let mut out = LinearGuard::new(
        alloc_vec(alloc, raw.len())?,
        move |v: Vec<BodyObservation>| with alloc = scratch_alloc { v.free() },
    );
    for &obs in raw {
        if obs.count > 0 {
            with alloc = scratch_alloc { out.try_push(obs) }.map_err(|_| PortablePgoError::AllocFailure)?;
        }
    }
    if !skip_sort {
        out.sort_unstable_by(|a, b| a.key.cmp(&b.key).then_with(|| a.source.cmp(&b.source)));
        coalesce_sorted(&mut out, |a, b| a.key == b.key && a.source == b.source, |dst, src| {
            dst.count = combine_count(dst.count, src.count, sum_instead_of_max);
        });
    }
    if out.len() > MAX_PORTABLE_BODY_OBS {
        return Err(PortablePgoError::LimitExceeded);
    }
    Ok(LinearGuard::dismiss(out))
}

fn canonicalize_calls<'id, A: Allocator>(
    raw: &[CallSiteObservation],
    alloc: &BrandedAlloc<'id, A>,
    sum_instead_of_max: bool,
    skip_sort: bool,
) -> Result<Vec<CallSiteObservation>, PortablePgoError> {
        let scratch_allocator = Erased::new(alloc.alloc());
        let scratch_alloc = scratch_allocator.handle();
    let mut out = LinearGuard::new(
        alloc_vec(alloc, raw.len())?,
        move |v: Vec<CallSiteObservation>| with alloc = scratch_alloc { v.free() },
    );
    for &obs in raw {
        if obs.count > 0 {
            with alloc = scratch_alloc { out.try_push(obs) }.map_err(|_| PortablePgoError::AllocFailure)?;
        }
    }
    if !skip_sort {
        out.sort_unstable_by(|a, b| a.key.cmp(&b.key).then_with(|| a.source.cmp(&b.source)));
        coalesce_sorted(&mut out, |a, b| a.key == b.key && a.source == b.source, |dst, src| {
            dst.count = combine_count(dst.count, src.count, sum_instead_of_max);
        });
    }
    if out.len() > MAX_PORTABLE_CALL_OBS {
        return Err(PortablePgoError::LimitExceeded);
    }
    Ok(LinearGuard::dismiss(out))
}

fn canonicalize_indirects<'id, A: Allocator>(
    raw: &[IndirectObservation],
    alloc: &BrandedAlloc<'id, A>,
    sum_instead_of_max: bool,
    skip_sort: bool,
) -> Result<Vec<IndirectObservation>, PortablePgoError> {
        let scratch_allocator = Erased::new(alloc.alloc());
        let scratch_alloc = scratch_allocator.handle();
    let mut out = LinearGuard::new(
        alloc_vec(alloc, raw.len())?,
        move |v: Vec<IndirectObservation>| with alloc = scratch_alloc { v.free() },
    );
    for &obs in raw {
        if obs.count > 0 {
            with alloc = scratch_alloc { out.try_push(obs) }.map_err(|_| PortablePgoError::AllocFailure)?;
        }
    }
    if !skip_sort {
        out.sort_unstable_by(|a, b| a.key.cmp(&b.key).then_with(|| a.source.cmp(&b.source)));
        coalesce_sorted(&mut out, |a, b| a.key == b.key && a.source == b.source, |dst, src| {
            dst.count = combine_count(dst.count, src.count, sum_instead_of_max);
        });
    }
    if out.len() > MAX_PORTABLE_INDIRECT_OBS {
        return Err(PortablePgoError::LimitExceeded);
    }
    Ok(LinearGuard::dismiss(out))
}

fn canonicalize_branches<'id, A: Allocator>(
    raw: &[BranchObservation],
    alloc: &BrandedAlloc<'id, A>,
    sum_instead_of_max: bool,
    skip_sort: bool,
) -> Result<Vec<BranchObservation>, PortablePgoError> {
        let scratch_allocator = Erased::new(alloc.alloc());
        let scratch_alloc = scratch_allocator.handle();
    let mut out = LinearGuard::new(
        alloc_vec(alloc, raw.len())?,
        move |v: Vec<BranchObservation>| with alloc = scratch_alloc { v.free() },
    );
    for &obs in raw {
        if obs.taken > 0 || obs.not_taken > 0 {
            with alloc = scratch_alloc { out.try_push(obs) }.map_err(|_| PortablePgoError::AllocFailure)?;
        }
    }
    if !skip_sort {
        out.sort_unstable_by(|a, b| a.key.cmp(&b.key).then_with(|| a.source.cmp(&b.source)));
        coalesce_sorted(&mut out, |a, b| a.key == b.key && a.source == b.source, |dst, src| {
            dst.taken = combine_count(dst.taken, src.taken, sum_instead_of_max);
            dst.not_taken = combine_count(dst.not_taken, src.not_taken, sum_instead_of_max);
        });
    }
    if out.len() > MAX_PORTABLE_BRANCH_OBS {
        return Err(PortablePgoError::LimitExceeded);
    }
    Ok(LinearGuard::dismiss(out))
}

fn coalesce_sorted<T: Copy>(
    vec: &mut Vec<T>,
    same_key: impl Fn(&T, &T) -> bool,
    merge: impl Fn(&mut T, &T),
) {
    let slice = vec.as_mut_slice();
    let len = slice.len();
    if len <= 1 {
        return;
    }
    let mut write: usize = 1;
    let mut read: usize = 1;
    while read < len {
        let Some(cur) = slice.get(read).copied() else {
            break;
        };
        let prev_idx = write - 1;
        let is_same = slice.get(prev_idx).is_some_and(|prev| same_key(prev, &cur));
        if is_same {
            if let Some(prev) = slice.get_mut(prev_idx) {
                merge(prev, &cur);
            }
        } else {
            if write != read
                && let Some(dst) = slice.get_mut(write)
            {
                *dst = cur;
            }
            write += 1;
        }
        read += 1;
    }
    vec.truncate(write);
}

fn join_sorted<'id, T: Copy, A: Allocator>(
    lhs: &[T],
    rhs: &[T],
    cap_limit: usize,
    alloc: &BrandedAlloc<'id, A>,
    cmp_key: impl Fn(&T, &T) -> Ordering,
    merge: impl Fn(T, T) -> T,
) -> Result<Vec<T>, PortablePgoError> {
        let scratch_allocator = Erased::new(alloc.alloc());
        let scratch_alloc = scratch_allocator.handle();
    let max_out = lhs.len().saturating_add(rhs.len()).min(cap_limit);
    let mut out = LinearGuard::new(
        alloc_vec(alloc, max_out)?,
        move |v: Vec<T>| with alloc = scratch_alloc { v.free() },
    );
    let mut i: usize = 0;
    let mut j: usize = 0;
    while let (Some(&a), Some(&b)) = (lhs.get(i), rhs.get(j)) {
        if out.len() >= cap_limit {
            return Err(PortablePgoError::LimitExceeded);
        }
        match cmp_key(&a, &b) {
            Ordering::Less => {
                with alloc = scratch_alloc { out.try_push(a) }.map_err(|_| PortablePgoError::AllocFailure)?;
                i += 1;
            }
            Ordering::Greater => {
                with alloc = scratch_alloc { out.try_push(b) }.map_err(|_| PortablePgoError::AllocFailure)?;
                j += 1;
            }
            Ordering::Equal => {
                with alloc = scratch_alloc { out.try_push(merge(a, b)) }
                    .map_err(|_| PortablePgoError::AllocFailure)?;
                i += 1;
                j += 1;
            }
        }
    }
    while let Some(&a) = lhs.get(i) {
        if out.len() >= cap_limit {
            return Err(PortablePgoError::LimitExceeded);
        }
        with alloc = scratch_alloc { out.try_push(a) }.map_err(|_| PortablePgoError::AllocFailure)?;
        i += 1;
    }
    while let Some(&b) = rhs.get(j) {
        if out.len() >= cap_limit {
            return Err(PortablePgoError::LimitExceeded);
        }
        with alloc = scratch_alloc { out.try_push(b) }.map_err(|_| PortablePgoError::AllocFailure)?;
        j += 1;
    }
    Ok(LinearGuard::dismiss(out))
}

fn join_bodies<'id, A: Allocator>(
    lhs: &[BodyObservation],
    rhs: &[BodyObservation],
    alloc: &BrandedAlloc<'id, A>,
    sum_instead_of_max: bool,
) -> Result<Vec<BodyObservation>, PortablePgoError> {
    join_sorted(
        lhs,
        rhs,
        MAX_PORTABLE_BODY_OBS,
        alloc,
        |a, b| a.key.cmp(&b.key).then_with(|| a.source.cmp(&b.source)),
        |a, b| BodyObservation {
            key: a.key,
            source: a.source,
            count: combine_count(a.count, b.count, sum_instead_of_max),
        },
    )
}

fn join_calls<'id, A: Allocator>(
    lhs: &[CallSiteObservation],
    rhs: &[CallSiteObservation],
    alloc: &BrandedAlloc<'id, A>,
    sum_instead_of_max: bool,
) -> Result<Vec<CallSiteObservation>, PortablePgoError> {
    join_sorted(
        lhs,
        rhs,
        MAX_PORTABLE_CALL_OBS,
        alloc,
        |a, b| a.key.cmp(&b.key).then_with(|| a.source.cmp(&b.source)),
        |a, b| CallSiteObservation {
            key: a.key,
            source: a.source,
            count: combine_count(a.count, b.count, sum_instead_of_max),
        },
    )
}

fn join_indirects<'id, A: Allocator>(
    lhs: &[IndirectObservation],
    rhs: &[IndirectObservation],
    alloc: &BrandedAlloc<'id, A>,
    sum_instead_of_max: bool,
) -> Result<Vec<IndirectObservation>, PortablePgoError> {
    join_sorted(
        lhs,
        rhs,
        MAX_PORTABLE_INDIRECT_OBS,
        alloc,
        |a, b| a.key.cmp(&b.key).then_with(|| a.source.cmp(&b.source)),
        |a, b| IndirectObservation {
            key: a.key,
            source: a.source,
            count: combine_count(a.count, b.count, sum_instead_of_max),
        },
    )
}

fn join_branches<'id, A: Allocator>(
    lhs: &[BranchObservation],
    rhs: &[BranchObservation],
    alloc: &BrandedAlloc<'id, A>,
    sum_instead_of_max: bool,
) -> Result<Vec<BranchObservation>, PortablePgoError> {
    join_sorted(
        lhs,
        rhs,
        MAX_PORTABLE_BRANCH_OBS,
        alloc,
        |a, b| a.key.cmp(&b.key).then_with(|| a.source.cmp(&b.source)),
        |a, b| BranchObservation {
            key: a.key,
            source: a.source,
            taken: combine_count(a.taken, b.taken, sum_instead_of_max),
            not_taken: combine_count(a.not_taken, b.not_taken, sum_instead_of_max),
        },
    )
}

fn compute_wire_len(
    body_count: usize,
    call_count: usize,
    indirect_count: usize,
    branch_count: usize,
) -> Result<usize, PortablePgoError> {
    let b = body_count
        .checked_mul(BODY_OBS_WIRE_SIZE)
        .ok_or(PortablePgoError::LengthMismatch)?;
    let c = call_count
        .checked_mul(CALL_OBS_WIRE_SIZE)
        .ok_or(PortablePgoError::LengthMismatch)?;
    let i = indirect_count
        .checked_mul(INDIRECT_OBS_WIRE_SIZE)
        .ok_or(PortablePgoError::LengthMismatch)?;
    let br = branch_count
        .checked_mul(BRANCH_OBS_WIRE_SIZE)
        .ok_or(PortablePgoError::LengthMismatch)?;
    PORTABLE_PGO_HEADER_SIZE
        .checked_add(b)
        .and_then(|n| n.checked_add(c))
        .and_then(|n| n.checked_add(i))
        .and_then(|n| n.checked_add(br))
        .and_then(|n| n.checked_add(PORTABLE_PGO_TRAILER_SIZE))
        .ok_or(PortablePgoError::LengthMismatch)
}

#[inline]
fn push_bytes<'id, A: Allocator>(
    out: &mut UnmanagedVec<'id, u8>,
    bytes: &[u8],
    alloc: &BrandedAlloc<'id, A>,
) -> Result<(), PortablePgoError> {
    out.try_extend_from_slice(alloc, bytes)
        .map_err(|_| PortablePgoError::AllocFailure)
}

#[inline]
fn push_body_key<'id, A: Allocator>(
    out: &mut UnmanagedVec<'id, u8>,
    key: PortableBodyKey,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<(), PortablePgoError> {
    push_bytes(out, &key.item_body_digest, alloc)?;
    push_bytes(out, &key.cfg_shape_digest, alloc)
}

#[inline]
fn push_source_bucket<'id, A: Allocator>(
    out: &mut UnmanagedVec<'id, u8>,
    source: PgoSourceBucket,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<(), PortablePgoError> {
    push_bytes(out, &[source.tag(), 0, 0, 0], alloc)?;
    push_bytes(out, &source.id().to_le_bytes(), alloc)
}

#[inline]
fn read_u32_le(bytes: &[u8], offset: usize) -> Result<u32, PortablePgoError> {
    let end = offset.checked_add(4).ok_or(PortablePgoError::TooShort)?;
    let slice = bytes.get(offset..end).ok_or(PortablePgoError::TooShort)?;
    let arr = <[u8; 4]>::try_from(slice).map_err(|_| PortablePgoError::TooShort)?;
    Ok(u32::from_le_bytes(arr))
}

#[inline]
fn read_u64_le(bytes: &[u8], offset: usize) -> Result<u64, PortablePgoError> {
    let end = offset.checked_add(8).ok_or(PortablePgoError::TooShort)?;
    let slice = bytes.get(offset..end).ok_or(PortablePgoError::TooShort)?;
    let arr = <[u8; 8]>::try_from(slice).map_err(|_| PortablePgoError::TooShort)?;
    Ok(u64::from_le_bytes(arr))
}

#[inline]
fn read_array_32(bytes: &[u8], offset: usize) -> Result<[u8; 32], PortablePgoError> {
    let end = offset.checked_add(32).ok_or(PortablePgoError::TooShort)?;
    let slice = bytes.get(offset..end).ok_or(PortablePgoError::TooShort)?;
    <[u8; 32]>::try_from(slice).map_err(|_| PortablePgoError::TooShort)
}

#[inline]
fn check_zero_bytes(bytes: &[u8], offset: usize, len: usize) -> Result<(), PortablePgoError> {
    let end = offset.checked_add(len).ok_or(PortablePgoError::TooShort)?;
    let slice = bytes.get(offset..end).ok_or(PortablePgoError::TooShort)?;
    if slice.iter().all(|&b| b == 0) {
        Ok(())
    } else {
        Err(PortablePgoError::NonZeroReserved)
    }
}

#[inline]
fn read_body_key(bytes: &[u8], offset: usize) -> Result<PortableBodyKey, PortablePgoError> {
    let item_body_digest = read_array_32(bytes, offset)?;
    let cfg_offset = offset.checked_add(32).ok_or(PortablePgoError::TooShort)?;
    let cfg_shape_digest = read_array_32(bytes, cfg_offset)?;
    Ok(PortableBodyKey { item_body_digest, cfg_shape_digest })
}

#[inline]
fn read_source_bucket(bytes: &[u8], offset: usize) -> Result<PgoSourceBucket, PortablePgoError> {
    let tag = *bytes.get(offset).ok_or(PortablePgoError::TooShort)?;
    let pad_offset = offset.checked_add(1).ok_or(PortablePgoError::TooShort)?;
    check_zero_bytes(bytes, pad_offset, 3)?;
    let id_offset = offset.checked_add(4).ok_or(PortablePgoError::TooShort)?;
    let id = read_u32_le(bytes, id_offset)?;
    PgoSourceBucket::from_parts(tag, id)
}

#[inline]
fn decode_body_row(chunk: &[u8]) -> Result<BodyObservation, PortablePgoError> {
    let key = read_body_key(chunk, 0)?;
    let source = read_source_bucket(chunk, 64)?;
    let count = read_u64_le(chunk, 72)?;
    Ok(BodyObservation { key, source, count })
}

#[inline]
fn decode_call_row(chunk: &[u8]) -> Result<CallSiteObservation, PortablePgoError> {
    let caller = read_body_key(chunk, 0)?;
    let site_ordinal = read_u32_le(chunk, 64)?;
    check_zero_bytes(chunk, 68, 4)?;
    let callee = read_body_key(chunk, 72)?;
    let source = read_source_bucket(chunk, 136)?;
    let count = read_u64_le(chunk, 144)?;
    Ok(CallSiteObservation {
        key: PortableCallSiteKey { caller, site_ordinal, callee },
        source,
        count,
    })
}

#[inline]
fn decode_indirect_row(chunk: &[u8]) -> Result<IndirectObservation, PortablePgoError> {
    let caller = read_body_key(chunk, 0)?;
    let site_ordinal = read_u32_le(chunk, 64)?;
    check_zero_bytes(chunk, 68, 4)?;
    let target = read_body_key(chunk, 72)?;
    let source = read_source_bucket(chunk, 136)?;
    let count = read_u64_le(chunk, 144)?;
    Ok(IndirectObservation {
        key: PortableIndirectKey { caller, site_ordinal, target },
        source,
        count,
    })
}

#[inline]
fn decode_branch_row(chunk: &[u8]) -> Result<BranchObservation, PortablePgoError> {
    let body = read_body_key(chunk, 0)?;
    let block_ordinal = read_u32_le(chunk, 64)?;
    check_zero_bytes(chunk, 68, 4)?;
    let source = read_source_bucket(chunk, 72)?;
    let taken = read_u64_le(chunk, 80)?;
    let not_taken = read_u64_le(chunk, 88)?;
    Ok(BranchObservation {
        key: PortableBranchKey { body, block_ordinal },
        source,
        taken,
        not_taken,
    })
}

/// Constant-time 32-byte digest equality (zero early-exit branch on secret/digest bytes).
#[inline]
fn ct_eq_32(a: &[u8; 32], b: &[u8; 32]) -> bool {
    let mut diff: u8 = 0;
    for (&x, &y) in a.iter().zip(b.iter()) {
        diff |= x ^ y;
    }
    core::hint::black_box(diff) == 0
}

// ---------------------------------------------------------------------------
// Tests & 256-seed DST with planted-bug controls (Rule 43)
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use core::fmt;

    use blaze_own::testing::{Counting, TestHeap};
    use blaze_own::{BrandedAlloc, LinearGuard, with_brand};
    use blaze_sim::{Broken, Config, Tape, controls, plants};

    fn must_ok<#[blaze::linear] T, E>(res: Result<T, E>, msg: &str) -> T {
        match res {
            Ok(v) => v,
            Err(_) => panic!("{msg}"),
        }
    }

    use super::{
        BODY_OBS_WIRE_SIZE, BodyObservation, BranchObservation, CallSiteObservation,
        IndirectObservation, MAX_PORTABLE_BODY_OBS, MatchConfidence, PORTABLE_PGO_HEADER_SIZE,
        PORTABLE_PGO_MAGIC, PORTABLE_PGO_TRAILER_DOMAIN, PORTABLE_PGO_TRAILER_SIZE,
        PORTABLE_PGO_VERSION, PgoSourceBucket, PortableBodyKey, PortableBranchKey,
        PortableCallSiteKey, PortableIndirectKey, PortablePgo, PortablePgoError, PortablePgoPlant,
        SourceBucketWeights, StaleBodyQuery, StaleMatchPolicy, StaleMatchStats, decode_blzpgo,
        decode_blzpgo_planted, encode_blzpgo, project_verified_weights, project_weights,
    };
    use crate::body::BodyId;
    use crate::pgo::PgoTier;

    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    enum LatticeBroken {
        NotCommutative,
        NotAssociative,
        NotIdempotent,
        PermutationDiverged,
        RoundTripMismatch,
        AcceptedCorruptTrailer,
        AcceptedUnsortedOrDup,
        AcceptedOverLimit,
        ProjectionMismatch,
    }

    impl fmt::Display for LatticeBroken {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            match *self {
                LatticeBroken::NotCommutative => write!(f, "join violated commutativity a ⊔ b == b ⊔ a"),
                LatticeBroken::NotAssociative => {
                    write!(f, "join violated associativity (a ⊔ b) ⊔ c == a ⊔ (b ⊔ c)")
                }
                LatticeBroken::NotIdempotent => write!(f, "join violated idempotence a ⊔ a == a"),
                LatticeBroken::PermutationDiverged => {
                    write!(f, "encoded bytes diverged across input permutations")
                }
                LatticeBroken::RoundTripMismatch => {
                    write!(f, "encode -> decode -> encode did not round-trip byte-identically")
                }
                LatticeBroken::AcceptedCorruptTrailer => {
                    write!(f, "decoder accepted a record with a corrupted BLAKE3 trailer")
                }
                LatticeBroken::AcceptedUnsortedOrDup => {
                    write!(f, "decoder accepted a record with unsorted or duplicate keys")
                }
                LatticeBroken::AcceptedOverLimit => {
                    write!(f, "decoder accepted a record exceeding MAX_PORTABLE_BODY_OBS")
                }
                LatticeBroken::ProjectionMismatch => {
                    write!(f, "projected weights disagreed between owned and verified views")
                }
            }
        }
    }

    plants! {
        impl PortablePgoPlant breaks LatticeBroken {
            None,
            SumInsteadOfMax => LatticeBroken::NotIdempotent,
            SkipCanonicalSort => LatticeBroken::PermutationDiverged,
            SkipDigestCheck => LatticeBroken::AcceptedCorruptTrailer,
            SkipOrderCheck => LatticeBroken::AcceptedUnsortedOrDup,
            SkipLimitCheck => LatticeBroken::AcceptedOverLimit,
        }
    }

    fn body_key(tag: u8, cfg_tag: u8) -> PortableBodyKey {
        let mut item = [0u8; 32];
        item[0] = tag;
        item[31] = tag.wrapping_mul(37);
        let mut cfg = [0u8; 32];
        cfg[0] = cfg_tag;
        cfg[31] = cfg_tag.wrapping_mul(17);
        PortableBodyKey { item_body_digest: item, cfg_shape_digest: cfg }
    }

    fn draw_bucket(tape: &Tape) -> PgoSourceBucket {
        let kind = tape.below(3, "bucket_kind");
        let id = u32::try_from(tape.below(4, "bucket_id")).expect("small");
        match kind {
            0 => PgoSourceBucket::CiShard(id),
            1 => PgoSourceBucket::ReleaseAttested(id),
            _ => PgoSourceBucket::LocalRun(id),
        }
    }

    fn draw_body_key(tape: &Tape) -> PortableBodyKey {
        let tag = u8::try_from(tape.below(6, "body_tag")).expect("small");
        let cfg = u8::try_from(tape.below(3, "cfg_tag")).expect("small");
        body_key(tag, cfg)
    }

    fn draw_profile<'id>(
        tape: &Tape,
        alloc: &BrandedAlloc<'id, &Counting<TestHeap>>,
        plant: PortablePgoPlant,
    ) -> PortablePgo<'id> {
        let nb = usize::try_from(tape.range(1..7, "nb")).expect("small");
        let nc = usize::try_from(tape.range(0..5, "nc")).expect("small");
        let ni = usize::try_from(tape.range(0..4, "ni")).expect("small");
        let nbr = usize::try_from(tape.range(0..5, "nbr")).expect("small");

        let mut bodies = std::vec::Vec::with_capacity(nb);
        for _ in 0..nb {
            let key = draw_body_key(tape);
            let source = draw_bucket(tape);
            let count = tape.range(1..200, "body_count");
            bodies.push(BodyObservation { key, source, count });
        }
        let mut calls = std::vec::Vec::with_capacity(nc);
        for _ in 0..nc {
            let caller = draw_body_key(tape);
            let callee = draw_body_key(tape);
            let site_ordinal = u32::try_from(tape.below(4, "site_ord")).expect("small");
            let source = draw_bucket(tape);
            let count = tape.range(1..200, "call_count");
            calls.push(CallSiteObservation {
                key: PortableCallSiteKey { caller, site_ordinal, callee },
                source,
                count,
            });
        }
        let mut indirects = std::vec::Vec::with_capacity(ni);
        for _ in 0..ni {
            let caller = draw_body_key(tape);
            let target = draw_body_key(tape);
            let site_ordinal = u32::try_from(tape.below(4, "ind_ord")).expect("small");
            let source = draw_bucket(tape);
            let count = tape.range(1..200, "ind_count");
            indirects.push(IndirectObservation {
                key: PortableIndirectKey { caller, site_ordinal, target },
                source,
                count,
            });
        }
        let mut branches = std::vec::Vec::with_capacity(nbr);
        for _ in 0..nbr {
            let body = draw_body_key(tape);
            let block_ordinal = u32::try_from(tape.below(4, "blk_ord")).expect("small");
            let source = draw_bucket(tape);
            let taken = tape.range(0..150, "taken");
            let not_taken = tape.range(1..150, "not_taken");
            branches.push(BranchObservation {
                key: PortableBranchKey { body, block_ordinal },
                source,
                taken,
                not_taken,
            });
        }

        must_ok(
            PortablePgo::from_observations_planted(&bodies, &calls, &indirects, &branches, alloc, plant),
            "canonicalize drawn profile",
        )
    }

    fn seal_bytes_with_valid_trailer(buf: &mut [u8]) {
        let payload_len = buf.len() - PORTABLE_PGO_TRAILER_SIZE;
        let digest = blaze_ids::ContentId::of(PORTABLE_PGO_TRAILER_DOMAIN, &buf[..payload_len]).0;
        buf[payload_len..].copy_from_slice(&digest);
    }

    fn lattice_dst_case(tape: &Tape, plant: PortablePgoPlant) -> Result<(), Broken<LatticeBroken>> {
        let counting = Counting::new(TestHeap);
        let outcome = with_brand(|brand| {
            let alloc = BrandedAlloc::new(&counting, brand);

            let a = LinearGuard::new(draw_profile(tape, &alloc, plant), |p| p.free(&alloc));
            let b = LinearGuard::new(draw_profile(tape, &alloc, plant), |p| p.free(&alloc));
            let c = LinearGuard::new(draw_profile(tape, &alloc, plant), |p| p.free(&alloc));

            // 1. Permutation determinism of construction/encoding (catches SkipCanonicalSort).
            let mut rev_bodies: std::vec::Vec<BodyObservation> = a.bodies().to_vec();
            rev_bodies.reverse();
            let a_rev = LinearGuard::new(
                must_ok(
                    PortablePgo::from_observations_planted(
                        &rev_bodies,
                        a.calls(),
                        a.indirects(),
                        a.branches(),
                        &alloc,
                        plant,
                    ),
                    "a_rev",
                ),
                |p| p.free(&alloc),
            );
            let a_bytes = LinearGuard::new(must_ok(encode_blzpgo(&a, &alloc), "enc a"), |v| v.free(&alloc));
            let a_rev_bytes =
                LinearGuard::new(must_ok(encode_blzpgo(&a_rev, &alloc), "enc a_rev"), |v| v.free(&alloc));
            if a_bytes.as_slice() != a_rev_bytes.as_slice() {
                return Err(Broken::Oracle(LatticeBroken::PermutationDiverged));
            }

            // 2. Idempotence: a ⊔ a == a (catches SumInsteadOfMax).
            let aa = LinearGuard::new(must_ok(a.join_planted(&a, &alloc, plant), "a ⊔ a"), |p| p.free(&alloc));
            let aa_bytes =
                LinearGuard::new(must_ok(encode_blzpgo(&aa, &alloc), "enc aa"), |v| v.free(&alloc));
            if aa_bytes.as_slice() != a_bytes.as_slice() {
                return Err(Broken::Oracle(LatticeBroken::NotIdempotent));
            }

            // 3. Commutativity: a ⊔ b == b ⊔ a.
            let ab = LinearGuard::new(must_ok(a.join_planted(&b, &alloc, plant), "a ⊔ b"), |p| p.free(&alloc));
            let ba = LinearGuard::new(must_ok(b.join_planted(&a, &alloc, plant), "b ⊔ a"), |p| p.free(&alloc));
            let ab_bytes =
                LinearGuard::new(must_ok(encode_blzpgo(&ab, &alloc), "enc ab"), |v| v.free(&alloc));
            let ba_bytes =
                LinearGuard::new(must_ok(encode_blzpgo(&ba, &alloc), "enc ba"), |v| v.free(&alloc));
            if ab_bytes.as_slice() != ba_bytes.as_slice() {
                return Err(Broken::Oracle(LatticeBroken::NotCommutative));
            }

            // 4. Associativity: (a ⊔ b) ⊔ c == a ⊔ (b ⊔ c).
            let ab_c =
                LinearGuard::new(must_ok(ab.join_planted(&c, &alloc, plant), "(a⊔b)⊔c"), |p| p.free(&alloc));
            let bc = LinearGuard::new(must_ok(b.join_planted(&c, &alloc, plant), "b⊔c"), |p| p.free(&alloc));
            let a_bc =
                LinearGuard::new(must_ok(a.join_planted(&bc, &alloc, plant), "a⊔(b⊔c)"), |p| p.free(&alloc));
            let ab_c_bytes =
                LinearGuard::new(must_ok(encode_blzpgo(&ab_c, &alloc), "enc ab_c"), |v| v.free(&alloc));
            let a_bc_bytes =
                LinearGuard::new(must_ok(encode_blzpgo(&a_bc, &alloc), "enc a_bc"), |v| v.free(&alloc));
            if ab_c_bytes.as_slice() != a_bc_bytes.as_slice() {
                return Err(Broken::Oracle(LatticeBroken::NotAssociative));
            }

            // 5. Round-trip: encode -> decode_blzpgo -> to_portable -> encode matches byte-for-byte.
            let verified = match decode_blzpgo_planted(ab_c_bytes.as_slice(), plant) {
                Ok(v) => v,
                Err(_) => return Err(Broken::Oracle(LatticeBroken::RoundTripMismatch)),
            };
            let rt = LinearGuard::new(must_ok(verified.to_portable(&alloc), "to_portable"), |p| p.free(&alloc));
            let rt_bytes =
                LinearGuard::new(must_ok(encode_blzpgo(&rt, &alloc), "enc rt"), |v| v.free(&alloc));
            if rt_bytes.as_slice() != ab_c_bytes.as_slice() {
                return Err(Broken::Oracle(LatticeBroken::RoundTripMismatch));
            }

            // 6. Projection agreement between owned PortablePgo and zero-copy VerifiedPortablePgo.
            let proj_owned = LinearGuard::new(
                must_ok(project_weights(&ab_c, SourceBucketWeights::DEFAULT, &alloc), "proj owned"),
                |w| w.free(&alloc),
            );
            let proj_ver = LinearGuard::new(
                must_ok(
                    project_verified_weights(&verified, SourceBucketWeights::DEFAULT, &alloc),
                    "proj ver",
                ),
                |w| w.free(&alloc),
            );
            if proj_owned.bodies() != proj_ver.bodies()
                || proj_owned.calls() != proj_ver.calls()
                || proj_owned.indirects() != proj_ver.indirects()
                || proj_owned.branches() != proj_ver.branches()
                || proj_owned.total_body_weight() != proj_ver.total_body_weight()
                || proj_owned.total_call_weight() != proj_ver.total_call_weight()
            {
                return Err(Broken::Oracle(LatticeBroken::ProjectionMismatch));
            }

            // 7. Negative control: corrupted BLAKE3 trailer MUST be rejected (catches SkipDigestCheck).
            let mut corrupt = ab_c_bytes.as_slice().to_vec();
            let last = corrupt.len() - 1;
            corrupt[last] ^= 0x5A;
            if decode_blzpgo_planted(&corrupt, plant).is_ok() {
                return Err(Broken::Oracle(LatticeBroken::AcceptedCorruptTrailer));
            }

            // 8. Negative control: duplicate body key with re-sealed valid trailer MUST be rejected (catches SkipOrderCheck).
            let mut dup_buf = std::vec::Vec::with_capacity(
                PORTABLE_PGO_HEADER_SIZE + 2 * BODY_OBS_WIRE_SIZE + PORTABLE_PGO_TRAILER_SIZE,
            );
            dup_buf.extend_from_slice(&PORTABLE_PGO_MAGIC);
            dup_buf.extend_from_slice(&PORTABLE_PGO_VERSION.to_le_bytes());
            dup_buf.extend_from_slice(&0u32.to_le_bytes());
            dup_buf.extend_from_slice(&2u32.to_le_bytes());
            dup_buf.extend_from_slice(&0u32.to_le_bytes());
            dup_buf.extend_from_slice(&0u32.to_le_bytes());
            dup_buf.extend_from_slice(&0u32.to_le_bytes());
            let k = body_key(7, 1);
            for _ in 0..2 {
                dup_buf.extend_from_slice(&k.item_body_digest);
                dup_buf.extend_from_slice(&k.cfg_shape_digest);
                dup_buf.extend_from_slice(&[0u8, 0, 0, 0]);
                dup_buf.extend_from_slice(&1u32.to_le_bytes());
                dup_buf.extend_from_slice(&42u64.to_le_bytes());
            }
            dup_buf.extend_from_slice(&[0u8; PORTABLE_PGO_TRAILER_SIZE]);
            seal_bytes_with_valid_trailer(&mut dup_buf);
            if decode_blzpgo_planted(&dup_buf, plant).is_ok() {
                return Err(Broken::Oracle(LatticeBroken::AcceptedUnsortedOrDup));
            }

            // 9. Negative control: header count > MAX_PORTABLE_BODY_OBS MUST return LimitExceeded (catches SkipLimitCheck).
            let mut over_buf = [0u8; PORTABLE_PGO_HEADER_SIZE + PORTABLE_PGO_TRAILER_SIZE];
            over_buf[0..8].copy_from_slice(&PORTABLE_PGO_MAGIC);
            over_buf[8..12].copy_from_slice(&PORTABLE_PGO_VERSION.to_le_bytes());
            over_buf[12..16].copy_from_slice(&0u32.to_le_bytes());
            let over_count = u32::try_from(MAX_PORTABLE_BODY_OBS + 1).expect("fits u32");
            over_buf[16..20].copy_from_slice(&over_count.to_le_bytes());
            let err = decode_blzpgo_planted(&over_buf, plant).err();
            if err != Some(PortablePgoError::LimitExceeded) {
                return Err(Broken::Oracle(LatticeBroken::AcceptedOverLimit));
            }

            Ok(())
        });
        counting.assert_empty();
        outcome
    }

    #[test]
    fn portable_pgo_256_seed_lattice_dst_and_planted_controls() {
        controls(Config::cases(256), lattice_dst_case);
    }

    #[test]
    fn portable_pgo_reimport_10x_and_cross_bucket_projection_to_site_table() {
        let counting = Counting::new(TestHeap);
        with_brand(|brand| {
            let alloc = BrandedAlloc::new(&counting, brand);
            let k_hot = body_key(1, 1);
            let k_warm = body_key(2, 1);
            let k_callee = body_key(3, 1);

            let ci_shard_0 = LinearGuard::new(
                must_ok(
                    PortablePgo::from_observations(
                        &[BodyObservation { key: k_hot, source: PgoSourceBucket::CiShard(0), count: 100 }],
                        &[CallSiteObservation {
                            key: PortableCallSiteKey { caller: k_hot, site_ordinal: 4, callee: k_callee },
                            source: PgoSourceBucket::CiShard(0),
                            count: 80,
                        }],
                        &[IndirectObservation {
                            key: PortableIndirectKey { caller: k_hot, site_ordinal: 9, target: k_callee },
                            source: PgoSourceBucket::CiShard(0),
                            count: 50,
                        }],
                        &[BranchObservation {
                            key: PortableBranchKey { body: k_hot, block_ordinal: 2 },
                            source: PgoSourceBucket::CiShard(0),
                            taken: 90,
                            not_taken: 10,
                        }],
                        &alloc,
                    ),
                    "ci_shard_0",
                ),
                |p| p.free(&alloc),
            );

            let local_run = LinearGuard::new(
                must_ok(
                    PortablePgo::from_observations(
                        &[
                            BodyObservation { key: k_hot, source: PgoSourceBucket::LocalRun(1), count: 50 },
                            BodyObservation { key: k_warm, source: PgoSourceBucket::LocalRun(1), count: 12 },
                        ],
                        &[],
                        &[],
                        &[BranchObservation {
                            key: PortableBranchKey { body: k_hot, block_ordinal: 2 },
                            source: PgoSourceBucket::LocalRun(1),
                            taken: 20,
                            not_taken: 5,
                        }],
                        &alloc,
                    ),
                    "local_run",
                ),
                |p| p.free(&alloc),
            );

            let release = LinearGuard::new(
                must_ok(
                    PortablePgo::from_observations(
                        &[BodyObservation {
                            key: k_hot,
                            source: PgoSourceBucket::ReleaseAttested(7),
                            count: 200,
                        }],
                        &[],
                        &[],
                        &[],
                        &alloc,
                    ),
                    "release",
                ),
                |p| p.free(&alloc),
            );

            // Merge once in order (ci ⊔ local ⊔ release).
            let m1 = LinearGuard::new(must_ok(ci_shard_0.join(&local_run, &alloc), "m1"), |p| p.free(&alloc));
            let baseline =
                LinearGuard::new(must_ok(m1.join(&release, &alloc), "baseline"), |p| p.free(&alloc));
            let base_bytes = LinearGuard::new(
                must_ok(encode_blzpgo(&baseline, &alloc), "encode baseline"),
                |v| v.free(&alloc),
            );

            // Re-import ci_shard_0 10 times in a row: MUST stay bit-identical (zero double-counting).
            let empty = PortablePgo::empty();
            let mut acc = must_ok(baseline.join(&empty, &alloc), "clone via empty join");
            empty.free(&alloc);
            for _ in 0..10 {
                let next = must_ok(acc.join(&ci_shard_0, &alloc), "reimport");
                acc.free(&alloc);
                acc = next;
            }
            let acc = LinearGuard::new(acc, |p| p.free(&alloc));
            let reimport_bytes =
                LinearGuard::new(must_ok(encode_blzpgo(&acc, &alloc), "encode reimport"), |v| v.free(&alloc));
            assert!(base_bytes.as_slice() == reimport_bytes.as_slice());

            // Verify projection sums across distinct buckets with SourceBucketWeights::DEFAULT (1, 2, 4):
            // k_hot = 100*1 (CiShard) + 200*2 (ReleaseAttested) + 50*4 (LocalRun) = 700.
            // k_warm = 12*4 (LocalRun) = 48.
            let verified = must_ok(decode_blzpgo(base_bytes.as_slice()), "decode valid BLZPGO01");
            let proj = LinearGuard::new(
                must_ok(
                    project_verified_weights(&verified, SourceBucketWeights::DEFAULT, &alloc),
                    "project",
                ),
                |w| w.free(&alloc),
            );
            assert!(proj.body_weight(k_hot) == 700);
            assert!(proj.body_weight(k_warm) == 48);
            assert!(proj.branch_weight(PortableBranchKey { body: k_hot, block_ordinal: 2 }) == Some((170, 30)));
            assert!(proj.tier_of(k_hot) == PgoTier::Hot);

            // Bridge directly into PgoSiteTable for blaze-lir / blaze-emit consumers.
            let site_table = proj.to_pgo_site_table(
                |k| Some(BodyId(k.item_body_digest)),
                1,
                TestHeap,
            );
            assert!(site_table.body_weight(BodyId(k_hot.item_body_digest)) == 700);
            assert!(site_table.body_weight(BodyId(k_warm.item_body_digest)) == 48);
            assert!(
                site_table
                    .indirect_site(BodyId(k_hot.item_body_digest), 9)
                    .is_some_and(|e| e.total_count == 50)
            );
        });
        counting.assert_empty();
    }

    #[test]
    fn portable_pgo_rejects_malformed_wire_inputs() {
        // 1. TooShort
        assert!(decode_blzpgo(&[0u8; 10]) == Err(PortablePgoError::TooShort));

        // 2. BadMagic
        let mut buf = [0u8; PORTABLE_PGO_HEADER_SIZE + PORTABLE_PGO_TRAILER_SIZE];
        buf[0..8].copy_from_slice(b"BADMAGIC");
        assert!(decode_blzpgo(&buf) == Err(PortablePgoError::BadMagic));

        // 3. BadVersion
        buf[0..8].copy_from_slice(&PORTABLE_PGO_MAGIC);
        buf[8..12].copy_from_slice(&99u32.to_le_bytes());
        assert!(decode_blzpgo(&buf) == Err(PortablePgoError::BadVersion { version: 99 }));

        // 4. NonZeroReserved flags
        buf[8..12].copy_from_slice(&PORTABLE_PGO_VERSION.to_le_bytes());
        buf[12..16].copy_from_slice(&1u32.to_le_bytes());
        assert!(decode_blzpgo(&buf) == Err(PortablePgoError::NonZeroReserved));

        // 5. LengthMismatch
        buf[12..16].copy_from_slice(&0u32.to_le_bytes());
        buf[16..20].copy_from_slice(&1u32.to_le_bytes());
        assert!(decode_blzpgo(&buf) == Err(PortablePgoError::LengthMismatch));

        // 6. Unsorted body rows (with valid trailer)
        let mut unsorted = std::vec::Vec::with_capacity(
            PORTABLE_PGO_HEADER_SIZE + 2 * BODY_OBS_WIRE_SIZE + PORTABLE_PGO_TRAILER_SIZE,
        );
        unsorted.extend_from_slice(&PORTABLE_PGO_MAGIC);
        unsorted.extend_from_slice(&PORTABLE_PGO_VERSION.to_le_bytes());
        unsorted.extend_from_slice(&0u32.to_le_bytes());
        unsorted.extend_from_slice(&2u32.to_le_bytes());
        unsorted.extend_from_slice(&0u32.to_le_bytes());
        unsorted.extend_from_slice(&0u32.to_le_bytes());
        unsorted.extend_from_slice(&0u32.to_le_bytes());
        let hi = body_key(9, 1);
        let lo = body_key(1, 1);
        for k in [hi, lo] {
            unsorted.extend_from_slice(&k.item_body_digest);
            unsorted.extend_from_slice(&k.cfg_shape_digest);
            unsorted.extend_from_slice(&[0u8, 0, 0, 0]);
            unsorted.extend_from_slice(&0u32.to_le_bytes());
            unsorted.extend_from_slice(&10u64.to_le_bytes());
        }
        unsorted.extend_from_slice(&[0u8; PORTABLE_PGO_TRAILER_SIZE]);
        seal_bytes_with_valid_trailer(&mut unsorted);
        assert!(decode_blzpgo(&unsorted) == Err(PortablePgoError::UnsortedOrDuplicateEntry));

        // 7. Zero observation (with valid trailer)
        let mut zero_obs = std::vec::Vec::with_capacity(
            PORTABLE_PGO_HEADER_SIZE + BODY_OBS_WIRE_SIZE + PORTABLE_PGO_TRAILER_SIZE,
        );
        zero_obs.extend_from_slice(&PORTABLE_PGO_MAGIC);
        zero_obs.extend_from_slice(&PORTABLE_PGO_VERSION.to_le_bytes());
        zero_obs.extend_from_slice(&0u32.to_le_bytes());
        zero_obs.extend_from_slice(&1u32.to_le_bytes());
        zero_obs.extend_from_slice(&0u32.to_le_bytes());
        zero_obs.extend_from_slice(&0u32.to_le_bytes());
        zero_obs.extend_from_slice(&0u32.to_le_bytes());
        zero_obs.extend_from_slice(&lo.item_body_digest);
        zero_obs.extend_from_slice(&lo.cfg_shape_digest);
        zero_obs.extend_from_slice(&[0u8, 0, 0, 0]);
        zero_obs.extend_from_slice(&0u32.to_le_bytes());
        zero_obs.extend_from_slice(&0u64.to_le_bytes());
        zero_obs.extend_from_slice(&[0u8; PORTABLE_PGO_TRAILER_SIZE]);
        seal_bytes_with_valid_trailer(&mut zero_obs);
        assert!(decode_blzpgo(&zero_obs) == Err(PortablePgoError::ZeroObservation));

        // 8. Invalid source bucket tag (with valid trailer)
        let mut bad_tag = zero_obs.clone();
        bad_tag[PORTABLE_PGO_HEADER_SIZE + 64] = 9;
        bad_tag[PORTABLE_PGO_HEADER_SIZE + 72..PORTABLE_PGO_HEADER_SIZE + 80]
            .copy_from_slice(&5u64.to_le_bytes());
        seal_bytes_with_valid_trailer(&mut bad_tag);
        assert!(decode_blzpgo(&bad_tag) == Err(PortablePgoError::InvalidSourceBucket { tag: 9 }));

        // 9. Empty profile round-trips cleanly with zero leaks
        let counting = Counting::new(TestHeap);
        with_brand(|brand| {
            let alloc = BrandedAlloc::new(&counting, brand);
            let empty = PortablePgo::empty();
            let bytes = LinearGuard::new(must_ok(encode_blzpgo(&empty, &alloc), "enc empty"), |v| {
                v.free(&alloc)
            });
            empty.free(&alloc);
            let verified = must_ok(decode_blzpgo(bytes.as_slice()), "decode empty");
            assert!(verified.is_empty());
        });
        counting.assert_empty();
    }

    #[test]
    fn portable_pgo_two_tier_stale_matching_and_exact_precedence() {
        let counting = Counting::new(TestHeap);
        with_brand(|brand| {
            let alloc = BrandedAlloc::new(&counting, brand);
            let sym_foo = [0x11; 32];
            let sym_bar = [0x22; 32];
            let sym_baz = [0x33; 32];

            // Historical profile recorded before a 1-line edit:
            // - foo_old: body digest 1, unique CFG shape 10, weight 1000
            // - bar_v1:  body digest 2, shared CFG shape 20, weight 4000 (very hot stale)
            // - bar_v2:  body digest 3, shared CFG shape 20, weight 200  (exact current)
            // - baz_old: body digest 4, CFG shape 30, weight 800
            let foo_old = body_key(1, 10);
            let foo_edited = body_key(101, 10); // 1-line edit: body changed, CFG shape preserved!
            let bar_stale_hot = body_key(2, 20);
            let bar_exact = body_key(3, 20);
            let baz_old = body_key(4, 30);
            let baz_cfg_changed = body_key(104, 99); // CFG edited: only symbol matches!
            let unknown_fn = body_key(200, 20); // shares CFG shape 20 with two entries (ambiguous)

            let pgo = LinearGuard::new(
                must_ok(
                    PortablePgo::from_observations(
                        &[
                            BodyObservation {
                                key: foo_old,
                                source: PgoSourceBucket::CiShard(0),
                                count: 1000,
                            },
                            BodyObservation {
                                key: bar_stale_hot,
                                source: PgoSourceBucket::CiShard(0),
                                count: 4000,
                            },
                            BodyObservation {
                                key: bar_exact,
                                source: PgoSourceBucket::CiShard(0),
                                count: 200,
                            },
                            BodyObservation {
                                key: baz_old,
                                source: PgoSourceBucket::CiShard(0),
                                count: 800,
                            },
                        ],
                        &[CallSiteObservation {
                            key: PortableCallSiteKey {
                                caller: foo_old,
                                site_ordinal: 7,
                                callee: bar_exact,
                            },
                            source: PgoSourceBucket::CiShard(0),
                            count: 600,
                        }],
                        &[IndirectObservation {
                            key: PortableIndirectKey {
                                caller: foo_old,
                                site_ordinal: 12,
                                target: bar_exact,
                            },
                            source: PgoSourceBucket::CiShard(0),
                            count: 400,
                        }],
                        &[BranchObservation {
                            key: PortableBranchKey { body: foo_old, block_ordinal: 3 },
                            source: PgoSourceBucket::CiShard(0),
                            taken: 800,
                            not_taken: 200,
                        }],
                        &alloc,
                    ),
                    "build stale test profile",
                ),
                |p| p.free(&alloc),
            );
            let proj = LinearGuard::new(
                must_ok(project_weights(&pgo, SourceBucketWeights::EQUAL, &alloc), "project"),
                |w| w.free(&alloc),
            );

            let symbol_of_key = |k: PortableBodyKey| -> Option<[u8; 32]> {
                if k == foo_old {
                    Some(sym_foo)
                } else if k == bar_stale_hot || k == bar_exact {
                    Some(sym_bar)
                } else if k == baz_old {
                    Some(sym_baz)
                } else {
                    None
                }
            };

            let mut stats = StaleMatchStats::ZERO;

            // (a) Edited body with identical CFG shape -> Tier 2a StaleShapeExact (75% of 1000 = 750).
            let foo_m = proj
                .match_body_with_symbol_map(
                    StaleBodyQuery::new(foo_edited, Some(sym_foo)),
                    symbol_of_key,
                    StaleMatchPolicy::DEFAULT,
                    &mut stats,
                )
                .expect("edited foo must hit stale shape");
            assert_eq!(foo_m.confidence, MatchConfidence::StaleShapeExact);
            assert!(foo_m.matched_key == foo_old);
            assert_eq!(foo_m.raw_weight, 1000);
            assert_eq!(foo_m.decayed_weight, 750);

            // (b) Exact match ALWAYS wins over a 20x hotter stale match of the same symbol + shape.
            let bar_m = proj
                .match_body_with_symbol_map(
                    StaleBodyQuery::new(bar_exact, Some(sym_bar)),
                    symbol_of_key,
                    StaleMatchPolicy::DEFAULT,
                    &mut stats,
                )
                .expect("exact bar must hit");
            assert_eq!(bar_m.confidence, MatchConfidence::Exact);
            assert!(bar_m.matched_key == bar_exact);
            assert_eq!(bar_m.decayed_weight, 200);

            // (c) Changed CFG shape + matching symbol -> Tier 2b StaleSymbol (50% of 800 = 400).
            let baz_m = proj
                .match_body_with_symbol_map(
                    StaleBodyQuery::new(baz_cfg_changed, Some(sym_baz)),
                    symbol_of_key,
                    StaleMatchPolicy::DEFAULT,
                    &mut stats,
                )
                .expect("cfg-changed baz must hit stale symbol");
            assert_eq!(baz_m.confidence, MatchConfidence::StaleSymbol);
            assert!(baz_m.matched_key == baz_old);
            assert_eq!(baz_m.decayed_weight, 400);

            // (d) Unknown function sharing ambiguous shape with 2 entries MUST miss (never guess).
            let miss = proj.match_body_with_symbol_map(
                StaleBodyQuery::new(unknown_fn, None),
                symbol_of_key,
                StaleMatchPolicy::DEFAULT,
                &mut stats,
            );
            assert!(miss.is_none());

            // Causal Rule 23 counters.
            assert_eq!(stats.exact_hits, 1);
            assert_eq!(stats.stale_shape_hits, 1);
            assert_eq!(stats.stale_symbol_hits, 1);
            assert_eq!(stats.misses, 1);
            assert_eq!(stats.total_hits(), 3);
            assert_eq!(stats.total_queries(), 4);

            // Branch lookup: StaleShapeExact preserves block_ordinal with 75% decay;
            // StaleSymbol refuses to guess block_ordinal.
            let mut br_stats = StaleMatchStats::ZERO;
            let br_hit = proj
                .match_branch_with_symbol_map(
                    StaleBodyQuery::new(foo_edited, Some(sym_foo)),
                    3,
                    symbol_of_key,
                    StaleMatchPolicy::DEFAULT,
                    &mut br_stats,
                )
                .expect("stale shape branch hit");
            assert_eq!(br_hit.confidence, MatchConfidence::StaleShapeExact);
            assert_eq!((br_hit.taken, br_hit.not_taken), (600, 150));
            assert_eq!(br_stats.stale_shape_hits, 1);

            // Bridge into PgoSiteTable with stale remapping.
            let new_foo_id = BodyId(foo_edited.item_body_digest);
            let bar_id = BodyId(bar_exact.item_body_digest);
            let new_baz_id = BodyId(baz_cfg_changed.item_body_digest);
            let (site_table, tbl_stats) = proj.to_pgo_site_table_with_stale(
                &[
                    (new_foo_id, StaleBodyQuery::new(foo_edited, Some(sym_foo))),
                    (bar_id, StaleBodyQuery::new(bar_exact, Some(sym_bar))),
                    (new_baz_id, StaleBodyQuery::new(baz_cfg_changed, Some(sym_baz))),
                ],
                symbol_of_key,
                StaleMatchPolicy::DEFAULT,
                1,
                TestHeap,
            );
            assert_eq!(tbl_stats.exact_hits, 1);
            assert_eq!(tbl_stats.stale_shape_hits, 1);
            assert_eq!(tbl_stats.stale_symbol_hits, 1);
            assert_eq!(site_table.body_weight(new_foo_id), 750);
            assert_eq!(site_table.body_weight(bar_id), 200);
            assert_eq!(site_table.body_weight(new_baz_id), 400);
            assert_eq!(
                crate::inline::SiteWeights::weight(&site_table, new_foo_id, 7),
                450,
                "stale-shape direct call site must decay 600 * 75% = 450"
            );
            assert_eq!(
                site_table.indirect_site(new_foo_id, 12).map(|e| e.total_count),
                Some(300),
                "stale-shape indirect site must decay 400 * 75% = 300"
            );
        });
        counting.assert_empty();
    }

    #[test]
    fn portable_pgo_stale_matching_property_invariants() {
        use blaze_sim::check;

        check(Config::cases(128), |tape: &Tape| -> Result<(), Broken<&'static str>> {
            let counting = Counting::new(TestHeap);
            let res = with_brand(|brand| {
                let alloc = BrandedAlloc::new(&counting, brand);
                let exact_w = tape.range(10..5_000, "exact_w");
                let stale_w = tape.range(10..50_000, "stale_w");
                let shape_tag = u8::try_from(tape.range(1..200, "shape_tag")).expect("u8");
                let sym_byte = u8::try_from(tape.range(1..200, "sym_byte")).expect("u8");
                let sym = [sym_byte; 32];

                let old_key = body_key(10, shape_tag);
                let new_key = body_key(20, shape_tag);
                let changed_cfg_key = body_key(30, shape_tag.wrapping_add(1).max(1));

                let pgo = LinearGuard::new(
                    must_ok(
                        PortablePgo::from_observations(
                            &[
                                BodyObservation {
                                    key: old_key,
                                    source: PgoSourceBucket::LocalRun(0),
                                    count: stale_w,
                                },
                                BodyObservation {
                                    key: new_key,
                                    source: PgoSourceBucket::LocalRun(0),
                                    count: exact_w,
                                },
                            ],
                            &[],
                            &[],
                            &[],
                            &alloc,
                        ),
                        "prop pgo",
                    ),
                    |p| p.free(&alloc),
                );
                let proj = LinearGuard::new(
                    must_ok(project_weights(&pgo, SourceBucketWeights::EQUAL, &alloc), "proj"),
                    |w| w.free(&alloc),
                );
                let sym_map = |k: PortableBodyKey| {
                    if k == old_key || k == new_key { Some(sym) } else { None }
                };

                // Invariant 1: Exact ALWAYS beats stale regardless of raw weight ratio.
                let mut s1 = StaleMatchStats::ZERO;
                let Some(m_exact) = proj.match_body_with_symbol_map(
                    StaleBodyQuery::new(new_key, Some(sym)),
                    sym_map,
                    StaleMatchPolicy::DEFAULT,
                    &mut s1,
                ) else {
                    return Err(Broken::Oracle("exact query unexpectedly missed"));
                };
                if m_exact.confidence != MatchConfidence::Exact
                    || m_exact.decayed_weight != exact_w
                    || s1.exact_hits != 1
                {
                    return Err(Broken::Oracle("exact match did not win with 100% weight"));
                }

                // Invariant 2: Edited body with same shape hits StaleShapeExact with bounded decay.
                let edited_key = body_key(25, shape_tag);
                let mut s2 = StaleMatchStats::ZERO;
                let Some(m_shape) = proj.match_body_with_symbol_map(
                    StaleBodyQuery::new(edited_key, Some(sym)),
                    sym_map,
                    StaleMatchPolicy::DEFAULT,
                    &mut s2,
                ) else {
                    return Err(Broken::Oracle("stale shape query unexpectedly missed"));
                };
                let max_raw = stale_w.max(exact_w);
                if m_shape.confidence != MatchConfidence::StaleShapeExact
                    || s2.stale_shape_hits != 1
                    || m_shape.decayed_weight == 0
                    || m_shape.decayed_weight > max_raw
                {
                    return Err(Broken::Oracle("stale shape decay violated bounds"));
                }

                // Invariant 3: Changed CFG with same symbol hits StaleSymbol with stronger decay <= StaleShapeExact.
                let mut s3 = StaleMatchStats::ZERO;
                let Some(m_sym) = proj.match_body_with_symbol_map(
                    StaleBodyQuery::new(changed_cfg_key, Some(sym)),
                    sym_map,
                    StaleMatchPolicy::DEFAULT,
                    &mut s3,
                ) else {
                    return Err(Broken::Oracle("stale symbol query unexpectedly missed"));
                };
                if m_sym.confidence != MatchConfidence::StaleSymbol
                    || s3.stale_symbol_hits != 1
                    || m_sym.decayed_weight == 0
                    || m_sym.decayed_weight > m_shape.decayed_weight
                {
                    return Err(Broken::Oracle("stale symbol decay exceeded stale shape decay"));
                }

                Ok(())
            });
            counting.assert_empty();
            res
        });
    }
}
