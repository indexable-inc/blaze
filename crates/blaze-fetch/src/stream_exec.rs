//! 2040 Streaming Execution Engine (`BZST01`): startup-priority BLAKE3 Merkle-chunked
//! streaming executables with monorepo per-binary isolation and lazy-slot `Range` preemption.
//!
//! Enforces five core invariants under `#![no_std]`, `#![forbid(unsafe_code)]`,
//! `#![blaze::sans_io]`, zero stored allocators (`cap::Vec` + `BrandedAlloc` + `DropWith`),
//! zero `core::fmt` (`blaze_text`), and zero `as` casts:
//!
//! 1. **Startup-priority `BZST01` layout & canonical BLAKE3 Merkle tree:**
//!    [`pack_stream_bundle`] packs `blaze-launch-rt` lazy function slots into 64 KiB chunks in
//!    strict priority order `StartupSpine` (`StartList`) -> `HotCore` (`.blzpgo` weights
//!    descending) -> `ColdTail`, separating `shared_dep` chunks so shared `std`/`bstd`/workspace
//!    code deduplicates by content hash across monorepo binaries in `~/.blaze/store`.
//! 2. **Monorepo per-binary isolation ([`MonorepoIndex`]):**
//!    Resolving `(package, bin, target)` fetches ONLY that binary's `BZST01` header and reachable
//!    chunks (0 bytes from sibling packages), while reusing 100% of locally cached `shared_dep`
//!    chunks when running a second binary from the same monorepo.
//! 3. **Rule-74 verify-once header proof ([`VerifiedStreamHeader`]):**
//!    Only [`verify_stream_header`] constructs [`VerifiedStreamHeader`], validating `BZST01`
//!    magic, version, reserved bytes, GitHub Actions OIDC SLSA attestation flag + digest,
//!    `.blzcap` capability manifest digest, monotonic non-overlapping byte ranges, monotonic
//!    priority order, sorted unique slot table, and the recomputed canonical BLAKE3 Merkle root
//!    before any chunk can be mapped or executed.
//! 4. **Early startup launch & zero-byte 2nd-run `DirectMmap` ([`StreamExecMachine`]):**
//!    Locally cached chunks in `~/.blaze/store` are immediately marked verified & mapped (`0`
//!    network bytes on 2nd run -> instant `LaunchMainNow { launch_mode: DirectMmap }`). On cold
//!    or partial runs, each arriving payload is checked against its authenticated descriptor
//!    before mapping. Wire proofs are checked when supplied. `LaunchMainNow` fires
//!    the exact step all `StartupSpine` chunks are verified & mapped while `HotCore`/`ColdTail`
//!    continue streaming in the background. Any tampered chunk triggers an immediate hard
//!    [`StreamExecError::SecurityRefusal`] and halts the machine (rule 3).
//! 5. **Deduplicated lazy-slot cold preemption (`on_lazy_slot_fault`):**
//!    Faulting a lazy slot whose chunk has not yet arrived from the sequential stream immediately
//!    emits a deduplicated [`StreamAction::PriorityRangeFetch`] and parks callers until that
//!    single chunk arrives, verifies, maps, and wakes parked slots.

#![blaze::sans_io]
#![forbid(unsafe_code)]

use core::alloc::Allocator;
use core::cmp::Ordering;
use core::marker::PhantomData;

use blaze_own::cap::{CompactVec, Vec as CapVec};
use blaze_own::{Alloc, Brand, BrandedAlloc, DropWith, Erased, FixedString, LinearGuard};
use blaze_text::{Put, Show, Writes};

use crate::digest::ct_eq_32;
pub use crate::p2p_swarm::{
    BanReason, ChunkSource, PeerId, PeerState, PeerStats, SwarmPeerScheduler, SwarmPlant,
    SwarmStartOutcome,
};

/// Wire magic identifying a `BZST01` streaming executable header.
pub const STREAM_MAGIC: [u8; 6] = *b"BZST01";

/// Current `BZST01` wire format version.
pub const STREAM_VERSION: u16 = 1;

/// Nominal 64 KiB chunk size for streaming execution payloads.
pub const STREAM_CHUNK_SIZE: u32 = 64 * 1024;

/// Maximum binary Merkle tree height (supports up to 2^24 chunks).
pub const MAX_MERKLE_DEPTH: usize = 24;

/// Upper bound on chunks in one `BZST01` binary header (rule 18).
pub const MAX_CHUNKS: u32 = 65_536;

/// Upper bound on lazy function slots in one `BZST01` binary header (rule 18).
pub const MAX_SLOTS: u32 = 262_144;

// Full in-memory packing has a tighter budget than incremental execution.
const MAX_PACKED_PAYLOAD_BYTES: usize = 512 * 1024 * 1024;

/// Maximum UTF-8 byte length for package, binary, or target identifiers (rule 18).
pub const MAX_IDENT_BYTES: usize = 96;

/// Maximum UTF-8 byte length for a `StreamBinaryRef` header URL (rule 18).
pub const MAX_URL_BYTES: usize = 256;

/// Maximum binaries indexed in one [`MonorepoIndex`] (rule 18).
pub const MAX_MONOREPO_BINARIES: usize = 1024;

/// Fixed prefix size of an encoded `BZST01` header in bytes.
const HEADER_FIXED_SIZE: usize = 140;

/// Fixed wire size of one [`ChunkDesc`] entry in bytes.
const CHUNK_DESC_WIRE_SIZE: usize = 50;

/// Fixed wire size of one [`SlotChunkMap`] entry in bytes.
const SLOT_MAP_WIRE_SIZE: usize = 8;

/// Header flag bit asserting GitHub Actions OIDC SLSA attestation passed.
const FLAG_ATTESTATION_VERIFIED: u8 = 0x01;

/// Domain separation prefix for BLAKE3 Merkle leaf nodes.
const MERKLE_LEAF_DOMAIN: &[u8] = b"blaze-bzst01-leaf-v1\0";

/// Domain separation prefix for BLAKE3 Merkle internal nodes.
const MERKLE_NODE_DOMAIN: &[u8] = b"blaze-bzst01-node-v1\0";

/// Streaming priority class for a chunk inside a `BZST01` binary.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum ChunkPriority {
    /// Required to enter and run `main()` startup (`StartList`).
    StartupSpine,
    /// Frequently executed functions ranked by `.blzpgo` weights descending.
    HotCore,
    /// Rarely executed or cold tail functions streamed last or fetched on demand.
    ColdTail,
}

impl ChunkPriority {
    #[inline]
    pub const fn to_u8(self) -> u8 {
        match self {
            ChunkPriority::StartupSpine => 0,
            ChunkPriority::HotCore => 1,
            ChunkPriority::ColdTail => 2,
        }
    }

    #[inline]
    pub const fn from_u8(raw: u8) -> Result<ChunkPriority, StreamExecError> {
        match raw {
            0 => Ok(ChunkPriority::StartupSpine),
            1 => Ok(ChunkPriority::HotCore),
            2 => Ok(ChunkPriority::ColdTail),
            _ => Err(StreamExecError::InvalidPriorityTag { raw }),
        }
    }

    #[inline]
    pub const fn as_str(self) -> &'static str {
        match self {
            ChunkPriority::StartupSpine => "StartupSpine",
            ChunkPriority::HotCore => "HotCore",
            ChunkPriority::ColdTail => "ColdTail",
        }
    }
}

impl Show for ChunkPriority {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        out.str(self.as_str());
    }
}

impl blaze_text::DebugForm for ChunkPriority {
    fn debug_form(&self, out: &mut dyn Put) {
        Show::show(self, out);
    }
}

/// Evidence carried from the scheduler to the mapping step. Only this module
/// can construct it, and the mapping step checks the destination descriptor.
pub(crate) struct VerifiedChunk(ChunkDesc);

impl VerifiedChunk {
    pub(crate) fn check(
        header: &VerifiedStreamHeader<'_>,
        desc: ChunkDesc,
        bytes: &[u8],
        proof: Option<&MerkleProof>,
    ) -> Result<Self, BanReason> {
        if usize::try_from(desc.byte_len).ok() != Some(bytes.len()) {
            return Err(BanReason::ChunkLengthMismatch);
        }
        if !ct_eq_32(&blaze_ids::b3::hash(bytes), &desc.digest) {
            return Err(BanReason::ChunkDigestMismatch);
        }
        if proof.is_some_and(|proof| {
            !verify_merkle_proof(
                desc.chunk_id, &desc.digest, proof, &header.merkle_root(), header.chunk_count(),
            )
        }) {
            return Err(BanReason::InvalidMerkleProof);
        }
        Ok(Self(desc))
    }
}

/// Metadata for one 64 KiB (or smaller) content-addressed chunk in a `BZST01` binary.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct ChunkDesc {
    pub chunk_id: u32,
    pub digest: [u8; 32],
    pub byte_offset: u64,
    pub byte_len: u32,
    pub priority: ChunkPriority,
    pub shared_dep: bool,
}

impl Show for ChunkDesc {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        out.str("chunk#")
            .int(self.chunk_id)
            .str("(")
            .show(&self.priority)
            .str(", off=")
            .int(self.byte_offset)
            .str(", len=")
            .int(self.byte_len)
            .str(if self.shared_dep { ", shared)" } else { ", local)" });
    }
}

impl blaze_text::DebugForm for ChunkDesc {
    fn debug_form(&self, out: &mut dyn Put) {
        Show::show(self, out);
    }
}

/// Mapping from a lazy `blaze-launch-rt` function slot to its owning chunk.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct SlotChunkMap {
    pub slot_id: u32,
    pub chunk_id: u32,
}

impl Show for SlotChunkMap {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        out.str("slot#").int(self.slot_id).str("->chunk#").int(self.chunk_id);
    }
}

impl blaze_text::DebugForm for SlotChunkMap {
    fn debug_form(&self, out: &mut dyn Put) {
        Show::show(self, out);
    }
}

/// Input code payload for one lazy function slot fed into [`pack_stream_bundle`].
#[derive(Clone, Copy)]
pub struct SlotPayload<'a> {
    pub slot_id: u32,
    pub bytes: &'a [u8],
    pub shared_dep: bool,
}

/// Profile-guided weight from `.blzpgo` for a single lazy function slot.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct PgoSlotWeight {
    pub slot_id: u32,
    pub weight: u64,
}

/// Profile-guided call-graph startup entry for one lazy `CodeRecord` slot.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct PgoStartupProfile {
    pub slot_id: u32,
    /// Deterministic PGO call-graph execution rank during startup (`Some(0)` = earliest
    /// entry/`main()`, ascending in execution order; `None` = not on the startup spine).
    pub startup_rank: Option<u32>,
    /// Observed PGO hot entry count (breaks ties within identical `startup_rank` descending,
    /// and ranks `HotCore` slots descending when `startup_rank` is `None`).
    pub hot_entry_count: u64,
}

/// Named inputs for [`pack_pgo_ordered_spine`] and [`PgoSpinePlanner::pack`].
#[derive(Clone, Copy)]
pub struct PgoSpinePackSpec<'a> {
    pub package: &'a str,
    pub bin: &'a str,
    pub target: &'a str,
    pub slots: &'a [SlotPayload<'a>],
    pub profiles: &'a [PgoStartupProfile],
    pub cap_manifest_digest: [u8; 32],
    pub attestation_digest: [u8; 32],
    pub max_chunk_bytes: u32,
}

/// Deterministic PGO-ordered `StartupSpine` layout plan (zero stored allocators).
#[blaze::linear]
pub struct PgoSpinePlan<'id> {
    _brand: PhantomData<Brand<'id>>,
    startup_order: CapVec<u32>,
    hot_weights: CapVec<PgoSlotWeight>,
    startup_total_bytes: u64,
    total_bytes: u64,
}

impl<'id> PgoSpinePlan<'id> {
    /// `StartupSpine` slot IDs sorted strictly in PGO call-graph execution order
    /// (`startup_rank` ascending, `hot_entry_count` descending, `slot_id` ascending).
    #[inline]
    pub fn startup_order(&self) -> &[u32] {
        self.startup_order.as_slice()
    }

    /// `HotCore` slot weights sorted by `hot_entry_count` descending.
    #[inline]
    pub fn hot_weights(&self) -> &[PgoSlotWeight] {
        self.hot_weights.as_slice()
    }

    /// Exact contiguous byte length of the offset-0 `StartupSpine` prefix.
    #[inline]
    pub const fn startup_total_bytes(&self) -> u64 {
        self.startup_total_bytes
    }

    /// Total payload bytes across all slots.
    #[inline]
    pub const fn total_bytes(&self) -> u64 {
        self.total_bytes
    }

    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        let PgoSpinePlan { startup_order, hot_weights, .. } = self;
        let grant = Erased::new(alloc.alloc());
        let _g = LinearGuard::new(hot_weights, |v| v.drop_with(grant.handle()));
        startup_order.drop_with(grant.handle());
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for PgoSpinePlan<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

/// Planner and verifier for PGO call-graph ordered contiguous offset-0 `StartupSpine` layouts.
pub struct PgoSpinePlanner;

impl PgoSpinePlanner {
    /// Computes the deterministic PGO startup execution order and hot-core weights for `slots`.
    pub fn plan<'id, A: Allocator>(
        slots: &[SlotPayload<'_>],
        profiles: &[PgoStartupProfile],
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<PgoSpinePlan<'id>, StreamExecError> {
        let brand = alloc.brand();
        let erased = Erased::new(alloc.alloc());
        with alloc = erased.handle() {
            Self::plan_inner(slots, profiles, brand)
        }
    }

    fn plan_inner<'id>(
        slots: &[SlotPayload<'_>],
        profiles: &[PgoStartupProfile],
        _brand: Brand<'id>,
    ) -> Result<PgoSpinePlan<'id>, StreamExecError> using alloc: Alloc<'_> {
        if slots.is_empty() {
            return Err(StreamExecError::EmptyBundle);
        }
        let count = slots.len().max(profiles.len());
        if !matches!(u32::try_from(count), Ok(n) if n <= MAX_SLOTS) {
            return Err(StreamExecError::TooManySlots { count, max: MAX_SLOTS });
        }

        let mut seen_ids = LinearGuard::new(
            CapVec::try_with_capacity(slots.len())
                .map_err(StreamExecError::allocation)?,
            move |v: CapVec<u32>| v.drop_with(alloc),
        );
        for sp in slots {
            seen_ids
                .try_push(sp.slot_id)
                .map_err(StreamExecError::push_refused)?;
        }
        seen_ids.as_mut_slice().sort_unstable();
        let seen_slice = seen_ids.as_slice();
        for (&prev, &slot_id) in seen_slice.iter().zip(seen_slice.iter().skip(1)) {
            if prev == slot_id {
                return Err(StreamExecError::DuplicateSlotId { slot_id });
            }
        }
        drop(seen_ids);

        #[derive(Clone, Copy)]
        struct StartupEntry {
            slot_id: u32,
            rank: u32,
            hot_entry_count: u64,
        }

        let mut startup_entries = LinearGuard::new(
            CapVec::new(),
            move |v: CapVec<StartupEntry>| v.drop_with(alloc),
        );
        let mut hot_weights = LinearGuard::new(
            CapVec::new(),
            move |v: CapVec<PgoSlotWeight>| v.drop_with(alloc),
        );
        let mut startup_total_bytes = 0u64;
        let mut total_bytes = 0u64;

        // Sort profiles by slot_id once (O(M log M)) so per-slot lookup is O(log M),
        // keeping planning strictly O((N + M) log M) even at MAX_SLOTS = 262_144.
        let mut sorted_profiles = LinearGuard::new(
            CapVec::try_from_slice(profiles)
                .map_err(StreamExecError::allocation)?,
            move |v: CapVec<PgoStartupProfile>| v.drop_with(alloc),
        );
        sorted_profiles
            .as_mut_slice()
            .sort_unstable_by(|a, b| a.slot_id.cmp(&b.slot_id));
        let prof_slice = sorted_profiles.as_slice();

        for sp in slots {
            let slot_bytes =
                u64::try_from(sp.bytes.len()).map_err(StreamExecError::header_overflow)?;
            total_bytes = total_bytes
                .checked_add(slot_bytes)
                .ok_or(StreamExecError::AllocFailure)?;

            let mut best_rank: Option<u32> = None;
            let mut best_hot = 0u64;
            let idx = prof_slice.partition_point(|prof| prof.slot_id < sp.slot_id);
            for prof in prof_slice.iter().skip(idx).take_while(|prof| prof.slot_id == sp.slot_id) {
                if let Some(rank) = prof.startup_rank {
                    best_rank = Some(match best_rank {
                        Some(prev) => prev.min(rank),
                        None => rank,
                    });
                }
                if prof.hot_entry_count > best_hot {
                    best_hot = prof.hot_entry_count;
                }
            }
            if let Some(rank) = best_rank {
                startup_total_bytes = startup_total_bytes
                    .checked_add(slot_bytes)
                    .ok_or(StreamExecError::AllocFailure)?;
                startup_entries
                    .try_push(
                        StartupEntry { slot_id: sp.slot_id, rank, hot_entry_count: best_hot },
                    )
                    .map_err(StreamExecError::push_refused)?;
            } else if best_hot > 0 {
                hot_weights
                    .try_push(PgoSlotWeight { slot_id: sp.slot_id, weight: best_hot })
                    .map_err(StreamExecError::push_refused)?;
            }
        }

        startup_entries.as_mut_slice().sort_unstable_by(|a, b| {
            a.rank
                .cmp(&b.rank)
                .then_with(|| b.hot_entry_count.cmp(&a.hot_entry_count))
                .then_with(|| a.slot_id.cmp(&b.slot_id))
        });
        hot_weights.as_mut_slice().sort_unstable_by(|a, b| {
            b.weight
                .cmp(&a.weight)
                .then_with(|| a.slot_id.cmp(&b.slot_id))
        });

        let mut startup_order = LinearGuard::new(
            CapVec::try_with_capacity(startup_entries.len())
                .map_err(StreamExecError::allocation)?,
            move |v: CapVec<u32>| v.drop_with(alloc),
        );
        for entry in startup_entries.as_slice() {
            startup_order
                .try_push(entry.slot_id)
                .map_err(StreamExecError::push_refused)?;
        }

        Ok(PgoSpinePlan {
            _brand: PhantomData,
            startup_order: LinearGuard::dismiss(startup_order),
            hot_weights: LinearGuard::dismiss(hot_weights),
            startup_total_bytes,
            total_bytes,
        })
    }

    /// Packs a `BZST01` [`StreamBundle`] whose `StartupSpine` `CodeRecord` chunks sit strictly in
    /// PGO call-graph execution order contiguously starting at byte offset `0`.
    pub fn pack<'id, A: Allocator>(
        spec: &PgoSpinePackSpec<'_>,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<StreamBundle<'id>, StreamExecError> {
        let brand = alloc.brand();
        let erased = Erased::new(alloc.alloc());
        let plan = LinearGuard::new(
            Self::plan(spec.slots, spec.profiles, alloc)?,
            move |p: PgoSpinePlan<'id>| p.free(alloc),
        );
        with alloc = erased.handle() {
            pack_stream_bundle_ordered(
                &PackOrderedArgs {
                    package: spec.package,
                    bin: spec.bin,
                    target: spec.target,
                    slots: spec.slots,
                    startup_list: plan.startup_order(),
                    pgo_weights: plan.hot_weights(),
                    cap_manifest_digest: spec.cap_manifest_digest,
                    attestation_digest: spec.attestation_digest,
                    max_chunk_bytes: spec.max_chunk_bytes,
                    order_mode: SpineOrderMode::PgoCallGraphOrder,
                },
                brand,
            )
        }
    }

    /// Verifies that all `StartupSpine` chunks in `header` form one contiguous byte range
    /// starting strictly at byte offset `0` (`[0, startup_bytes)`), enabling 1-RTT sequential launch.
    pub fn verify_contiguous_offset_zero(
        header: &VerifiedStreamHeader<'_>,
    ) -> Result<ByteRange, StreamExecError> {
        let startup_chunks = usize::try_from(header.startup_chunk_count()).unwrap_or(usize::MAX);
        if startup_chunks == 0 {
            return Ok(ByteRange { offset: 0, len: 0 });
        }
        let chunks = header.chunks();
        if startup_chunks > chunks.len() {
            return Err(StreamExecError::StartupBytesMismatch {
                header_startup: header.startup_bytes(),
                computed_startup: 0,
            });
        }
        let mut cursor = 0u64;
        for (idx, desc) in chunks.iter().take(startup_chunks).enumerate() {
            if desc.priority != ChunkPriority::StartupSpine {
                return Err(StreamExecError::NonMonotonicPriority { chunk_id: desc.chunk_id });
            }
            if idx == 0 && desc.byte_offset != 0 {
                return Err(StreamExecError::NonMonotonicChunkRange { chunk_id: desc.chunk_id });
            }
            if desc.byte_offset != cursor {
                return Err(StreamExecError::NonMonotonicChunkRange { chunk_id: desc.chunk_id });
            }
            cursor = cursor
                .checked_add(u64::from(desc.byte_len))
                .ok_or(StreamExecError::NonMonotonicChunkRange { chunk_id: desc.chunk_id })?;
        }
        if cursor != header.startup_bytes() {
            return Err(StreamExecError::StartupBytesMismatch {
                header_startup: header.startup_bytes(),
                computed_startup: cursor,
            });
        }
        Ok(ByteRange { offset: 0, len: cursor })
    }
}

/// Convenience entrypoint packing a `BZST01` [`StreamBundle`] with PGO call-graph ordered
/// `StartupSpine` chunks placed contiguously starting at byte offset `0`.
pub fn pack_pgo_ordered_spine<'id, A: Allocator>(
    spec: &PgoSpinePackSpec<'_>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<StreamBundle<'id>, StreamExecError> {
    PgoSpinePlanner::pack(spec, alloc)
}

/// Canonical BLAKE3 binary Merkle inclusion proof for a single chunk.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct MerkleProof {
    pub leaf_index: u32,
    pub leaf_count: u32,
    pub depth: u8,
    pub siblings: [[u8; 32]; MAX_MERKLE_DEPTH],
}

impl MerkleProof {
    #[inline]
    pub fn depth(&self) -> usize {
        usize::from(self.depth)
    }

    #[inline]
    pub fn siblings(&self) -> &[[u8; 32]] {
        let len = self.depth().min(MAX_MERKLE_DEPTH);
        self.siblings.get(..len).unwrap_or_default()
    }

    #[inline]
    pub fn siblings_mut(&mut self) -> &mut [[u8; 32]] {
        let len = self.depth().min(MAX_MERKLE_DEPTH);
        self.siblings.get_mut(..len).unwrap_or_default()
    }
}

/// Half-open byte range `[offset, offset + len)` requested over HTTP/2 streaming or `Range`.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct ByteRange {
    pub offset: u64,
    pub len: u64,
}

impl Show for ByteRange {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        out.str("bytes=").int(self.offset).str("+").int(self.len);
    }
}

impl blaze_text::DebugForm for ByteRange {
    fn debug_form(&self, out: &mut dyn Put) {
        Show::show(self, out);
    }
}

/// Unique `(package, bin, target)` coordinates of one binary inside a monorepo.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct StreamBinaryKey {
    pub package: FixedString<MAX_IDENT_BYTES>,
    pub bin: FixedString<MAX_IDENT_BYTES>,
    pub target: FixedString<MAX_IDENT_BYTES>,
}

impl StreamBinaryKey {
    pub fn try_new(package: &str, bin: &str, target: &str) -> Result<StreamBinaryKey, StreamExecError> {
        let package = store_ident(package)?;
        let bin = store_ident(bin)?;
        let target = store_ident(target)?;
        Ok(StreamBinaryKey { package, bin, target })
    }

    fn cmp_key(&self, other: &StreamBinaryKey) -> Ordering {
        self.package
            .as_str()
            .cmp(other.package.as_str())
            .then_with(|| self.bin.as_str().cmp(other.bin.as_str()))
            .then_with(|| self.target.as_str().cmp(other.target.as_str()))
    }
}

/// Monorepo index entry describing a single binary's `BZST01` header without sibling binaries.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct StreamBinaryRef {
    pub header_url: FixedString<MAX_URL_BYTES>,
    pub header_digest: [u8; 32],
    pub total_bytes: u64,
    pub startup_bytes: u64,
}

impl StreamBinaryRef {
    pub fn try_new(
        header_url: &str,
        header_digest: [u8; 32],
        total_bytes: u64,
        startup_bytes: u64,
    ) -> Result<StreamBinaryRef, StreamExecError> {
        let header_url = store_url(header_url, &["https://", "cas://"])?;
        if startup_bytes > total_bytes {
            return Err(StreamExecError::StartupBytesMismatch {
                header_startup: startup_bytes,
                computed_startup: total_bytes,
            });
        }
        Ok(StreamBinaryRef { header_url, header_digest, total_bytes, startup_bytes })
    }
}

/// One indexed binary inside [`MonorepoIndex`].
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct PlannedBinaryFetch {
    pub key: StreamBinaryKey,
    pub binary: StreamBinaryRef,
}

/// How [`StreamExecMachine`] launched `main()`.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum LaunchMode {
    /// 100% of chunks already verified in `~/.blaze/store`: 0 network bytes downloaded.
    DirectMmap,
    /// All `StartupSpine` chunks were already cached locally; remaining chunks stream in background.
    InstantStartupBackgroundStream,
    /// `StartupSpine` chunks streamed and verified; `HotCore`/`ColdTail` stream in background.
    StreamingStartup,
}

impl LaunchMode {
    #[inline]
    pub const fn as_str(self) -> &'static str {
        match self {
            LaunchMode::DirectMmap => "DirectMmap",
            LaunchMode::InstantStartupBackgroundStream => "InstantStartupBackgroundStream",
            LaunchMode::StreamingStartup => "StreamingStartup",
        }
    }
}

impl Show for LaunchMode {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        out.str(self.as_str());
    }
}

impl blaze_text::DebugForm for LaunchMode {
    fn debug_form(&self, out: &mut dyn Put) {
        Show::show(self, out);
    }
}

/// Lifecycle state of one chunk inside [`StreamExecMachine`].
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum ChunkState {
    Missing,
    RangeInFlight,
    VerifiedAndMapped,
}

/// Sans-IO actions emitted by [`StreamExecMachine`] for the thin runtime/network driver.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum StreamAction {
    /// Start an ordered sequential stream over missing chunks starting at `from_chunk`.
    StartSequentialStream { from_chunk: u32, byte_range: ByteRange },
    /// Map a verified chunk into executable memory and patch its `slot_count` lazy slots.
    /// Callers retrieve exact slot IDs via [`StreamExecMachine::slots_for_chunk`].
    MapChunkAndPatchSlots { chunk_id: u32, slot_count: u32, from_local_store: bool },
    /// All `StartupSpine` chunks are verified and mapped: launch `main()` immediately.
    LaunchMainNow { launch_mode: LaunchMode },
    /// Preemptively fetch one cold chunk via HTTP `Range` for a faulted lazy slot.
    PriorityRangeFetch { chunk_id: u32, byte_offset: u64, byte_len: u32 },
    /// Wake previously parked lazy slots whose owning chunk is now verified and mapped.
    WakeParkedSlots { chunk_id: u32, parked_count: u32 },
    /// Fetch one chunk from a speed-ranked P2P peer or origin CDN (`hedged: true` when racing a stall).
    FetchChunkFrom {
        source: ChunkSource,
        chunk_id: u32,
        byte_offset: u64,
        byte_len: u32,
        hedged: bool,
    },
    /// Permanently ban an untrusted peer for this run after cryptographic verification failure.
    BanPeer { peer: PeerId, reason: BanReason },
    /// Advertise a newly BLAKE3+Merkle-verified chunk for immediate LAN/swarm P2P seeding (Rule 100).
    AdvertiseLocalChunk { digest: [u8; 32], chunk_id: u32 },
    /// Proactively cancel an in-flight losing or stalled chunk transfer on `source`.
    CancelTransfer { source: ChunkSource, chunk_id: u32 },
}

impl Show for StreamAction {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match *self {
            StreamAction::StartSequentialStream { from_chunk, byte_range } => {
                out.str("StartSequentialStream(from=").int(from_chunk).str(", ").show(&byte_range).str(")");
            }
            StreamAction::MapChunkAndPatchSlots { chunk_id, slot_count, from_local_store } => {
                out.str("MapChunkAndPatchSlots(chunk=")
                    .int(chunk_id)
                    .str(", slots=")
                    .int(slot_count)
                    .str(if from_local_store { ", local)" } else { ", net)" });
            }
            StreamAction::LaunchMainNow { launch_mode } => {
                out.str("LaunchMainNow(").show(&launch_mode).str(")");
            }
            StreamAction::PriorityRangeFetch { chunk_id, byte_offset, byte_len } => {
                out.str("PriorityRangeFetch(chunk=")
                    .int(chunk_id)
                    .str(", off=")
                    .int(byte_offset)
                    .str(", len=")
                    .int(byte_len)
                    .str(")");
            }
            StreamAction::WakeParkedSlots { chunk_id, parked_count } => {
                out.str("WakeParkedSlots(chunk=").int(chunk_id).str(", count=").int(parked_count).str(")");
            }
            StreamAction::FetchChunkFrom { source, chunk_id, byte_offset, byte_len, hedged } => {
                out.str("FetchChunkFrom(src=")
                    .show(&source)
                    .str(", chunk=")
                    .int(chunk_id)
                    .str(", off=")
                    .int(byte_offset)
                    .str(", len=")
                    .int(byte_len)
                    .str(if hedged { ", hedged)" } else { ")" });
            }
            StreamAction::BanPeer { peer, reason } => {
                out.str("BanPeer(peer=").show(&peer).str(", reason=").show(&reason).str(")");
            }
            StreamAction::AdvertiseLocalChunk { chunk_id, .. } => {
                out.str("AdvertiseLocalChunk(chunk=").int(chunk_id).str(")");
            }
            StreamAction::CancelTransfer { source, chunk_id } => {
                out.str("CancelTransfer(src=").show(&source).str(", chunk=").int(chunk_id).str(")");
            }
        }
    }
}

impl blaze_text::DebugForm for StreamAction {
    fn debug_form(&self, out: &mut dyn Put) {
        Show::show(self, out);
    }
}

/// Immediate outcome of a lazy-slot fault in [`StreamExecMachine::on_lazy_slot_fault`].
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum FaultResolution {
    /// Owning chunk is already verified and mapped.
    AlreadyMapped { chunk_id: u32 },
    /// A `PriorityRangeFetch` for this chunk is already in flight; slot is parked deduplicated.
    ParkedWaitingInFlight { chunk_id: u32 },
    /// Chunk was not yet in flight; emit `action` (`PriorityRangeFetch`) and park caller.
    PreemptAndPark { action: StreamAction },
}

/// Hard cryptographic or attestation security failure (rule 3: never fall back).
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum SecurityFailure {
    AttestationNotVerified,
    ZeroAttestationDigest,
    ZeroCapabilityManifestDigest,
    HeaderMerkleRootMismatch,
    ChunkLengthMismatch { chunk_id: u32, expected: u32, actual: usize },
    ChunkDigestMismatch { chunk_id: u32 },
    InvalidMerkleProof { chunk_id: u32 },
}

impl Show for SecurityFailure {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match *self {
            SecurityFailure::AttestationNotVerified => {
                out.str("BZST01 header lacks verified GitHub Actions OIDC SLSA attestation");
            }
            SecurityFailure::ZeroAttestationDigest => {
                out.str("BZST01 header carries an all-zero attestation digest");
            }
            SecurityFailure::ZeroCapabilityManifestDigest => {
                out.str("BZST01 header carries an all-zero .blzcap manifest digest");
            }
            SecurityFailure::HeaderMerkleRootMismatch => {
                out.str("BZST01 header Merkle root does not match chunk descriptors");
            }
            SecurityFailure::ChunkLengthMismatch { chunk_id, expected, actual } => {
                out.str("chunk#")
                    .int(chunk_id)
                    .str(" byte length mismatch: expected ")
                    .int(expected)
                    .str(", got ")
                    .int(actual);
            }
            SecurityFailure::ChunkDigestMismatch { chunk_id } => {
                out.str("chunk#").int(chunk_id).str(" BLAKE3 digest mismatch (tampered payload)");
            }
            SecurityFailure::InvalidMerkleProof { chunk_id } => {
                out.str("chunk#").int(chunk_id).str(" failed BLAKE3 Merkle inclusion proof");
            }
        }
    }
}

impl blaze_text::DebugForm for SecurityFailure {
    fn debug_form(&self, out: &mut dyn Put) {
        Show::show(self, out);
    }
}

/// Typed error for `BZST01` packing, verification, monorepo lookup, and streaming execution.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum StreamExecError {
    SecurityRefusal(SecurityFailure),
    InvalidMagic,
    InvalidHeader,
    UnsupportedVersion { found: u16, expected: u16 },
    NonZeroReservedHeaderBytes,
    InvalidHeaderLength { actual: usize, expected_min: usize },
    TrailingHeaderBytes { extra: usize },
    InvalidIdentifier,
    EmptyBundle,
    TooManyChunks { count: usize, max: u32 },
    TooManySlots { count: usize, max: u32 },
    DuplicateSlotId { slot_id: u32 },
    SlotOutOfOrder { slot_id: u32 },
    InvalidChunkSize { byte_len: u32, max: u32 },
    ChunkIdMismatch { expected: u32, actual: u32 },
    NonMonotonicChunkRange { chunk_id: u32 },
    NonMonotonicPriority { chunk_id: u32 },
    InvalidPriorityTag { raw: u8 },
    InvalidSharedDepFlag { raw: u8 },
    ChunkIndexOutOfBounds { chunk_id: u32, chunk_count: u32 },
    TotalBytesMismatch { header_total: u64, computed_total: u64 },
    StartupBytesMismatch { header_startup: u64, computed_startup: u64 },
    UnknownChunkId { chunk_id: u32, chunk_count: u32 },
    UnknownSlotId { slot_id: u32 },
    MachineHalted,
    DuplicateMonorepoBinary,
    MonorepoBinaryNotFound,
    TooManyMonorepoBinaries { max: usize },
    InvalidUrl,
    AllocFailure,
}

impl StreamExecError {
    // The public enum has one allocation category and no layout payload.
    // Require a real allocator failure here so wire overflows stay distinct.
    pub(crate) fn allocation(failure: blaze_own::AllocFailure) -> Self {
        match failure {
            blaze_own::AllocFailure::CapacityOverflow { .. } | blaze_own::AllocFailure::Refused { .. } => {
                Self::AllocFailure
            }
        }
    }

    pub(crate) fn push_refused<T>(refusal: blaze_own::Refused<T>) -> Self {
        Self::allocation(refusal.why)
    }

    // Integer conversion failures carry no value. Report the failed wire
    // invariant when there is no more specific count or index variant.
    fn header_overflow(_overflow: core::num::TryFromIntError) -> Self {
        Self::InvalidHeader
    }
}

impl Show for StreamExecError {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match *self {
            StreamExecError::SecurityRefusal(ref sec) => {
                out.str("security refusal: ").show(sec);
            }
            StreamExecError::InvalidMagic => {
                out.str("invalid BZST01 stream header magic");
            }
            StreamExecError::InvalidHeader => {
                out.str("invalid BZST01/BZBT01 stream header or frame");
            }
            StreamExecError::UnsupportedVersion { found, expected } => {
                out.str("unsupported BZST01 version ").int(found).str(" (expected ").int(expected).str(")");
            }
            StreamExecError::NonZeroReservedHeaderBytes => {
                out.str("BZST01 header has non-zero reserved bytes or unknown flags");
            }
            StreamExecError::InvalidHeaderLength { actual, expected_min } => {
                out.str("BZST01 header truncated: ").int(actual).str(" bytes (need at least ").int(expected_min).str(")");
            }
            StreamExecError::TrailingHeaderBytes { extra } => {
                out.str("BZST01 header has ").int(extra).str(" unexpected trailing bytes");
            }
            StreamExecError::InvalidIdentifier => {
                out.str("invalid or oversized package/bin/target identifier");
            }
            StreamExecError::EmptyBundle => {
                out.str("BZST01 stream bundle must contain at least one slot and chunk");
            }
            StreamExecError::TooManyChunks { count, max } => {
                out.str("chunk count ").int(count).str(" exceeds limit ").int(max);
            }
            StreamExecError::TooManySlots { count, max } => {
                out.str("slot count ").int(count).str(" exceeds limit ").int(max);
            }
            StreamExecError::DuplicateSlotId { slot_id } => {
                out.str("duplicate lazy slot_id ").int(slot_id);
            }
            StreamExecError::SlotOutOfOrder { slot_id } => {
                out.str("slot table not strictly ascending at slot_id ").int(slot_id);
            }
            StreamExecError::InvalidChunkSize { byte_len, max } => {
                out.str("invalid chunk byte length ").int(byte_len).str(" (must be 1..=").int(max).str(")");
            }
            StreamExecError::ChunkIdMismatch { expected, actual } => {
                out.str("chunk table index mismatch: expected ").int(expected).str(", found ").int(actual);
            }
            StreamExecError::NonMonotonicChunkRange { chunk_id } => {
                out.str("non-monotonic or overlapping byte range at chunk#").int(chunk_id);
            }
            StreamExecError::NonMonotonicPriority { chunk_id } => {
                out.str("non-monotonic chunk priority at chunk#").int(chunk_id);
            }
            StreamExecError::InvalidPriorityTag { raw } => {
                out.str("invalid chunk priority tag ").int(raw);
            }
            StreamExecError::InvalidSharedDepFlag { raw } => {
                out.str("invalid shared_dep flag ").int(raw);
            }
            StreamExecError::ChunkIndexOutOfBounds { chunk_id, chunk_count } => {
                out.str("slot references chunk#").int(chunk_id).str(" out of ").int(chunk_count);
            }
            StreamExecError::TotalBytesMismatch { header_total, computed_total } => {
                out.str("header total_bytes ")
                    .int(header_total)
                    .str(" != computed ")
                    .int(computed_total);
            }
            StreamExecError::StartupBytesMismatch { header_startup, computed_startup } => {
                out.str("header startup_bytes ")
                    .int(header_startup)
                    .str(" != computed ")
                    .int(computed_startup);
            }
            StreamExecError::UnknownChunkId { chunk_id, chunk_count } => {
                out.str("unknown chunk#").int(chunk_id).str(" (chunk_count=").int(chunk_count).str(")");
            }
            StreamExecError::UnknownSlotId { slot_id } => {
                out.str("unknown lazy slot#").int(slot_id);
            }
            StreamExecError::MachineHalted => {
                out.str("streaming execution machine halted after security refusal");
            }
            StreamExecError::DuplicateMonorepoBinary => {
                out.str("duplicate (package, bin, target) registered in MonorepoIndex");
            }
            StreamExecError::MonorepoBinaryNotFound => {
                out.str("requested (package, bin, target) not found in MonorepoIndex");
            }
            StreamExecError::TooManyMonorepoBinaries { max } => {
                out.str("MonorepoIndex exceeded capacity limit of ").int(max);
            }
            StreamExecError::InvalidUrl => {
                out.str("invalid or oversized header URL");
            }
            StreamExecError::AllocFailure => {
                out.str("explicit allocator refused allocation");
            }
        }
    }
}

impl blaze_text::DebugForm for StreamExecError {
    fn debug_form(&self, out: &mut dyn Put) {
        Show::show(self, out);
    }
}

/// Planted-bug controls proven caught by the 256-seed DST oracle (rule 43 & rule 53).
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum StreamExecPlant {
    None,
    /// Skips BLAKE3 digest + Merkle inclusion proof check in `on_chunk_received`.
    SkipMerkleProofCheck,
    /// Emits `LaunchMainNow` before all `StartupSpine` chunks are verified and mapped.
    LaunchBeforeStartupSpineComplete,
    /// Monorepo fetch plan erroneously pulls sibling packages alongside the target binary.
    DownloadSiblingMonorepoPackages,
    /// `verify_stream_header` ignores missing/failed GitHub Actions OIDC SLSA attestation.
    SkipHeaderAttestationCheck,
}

#[inline]
fn is_zero_32(d: &[u8; 32]) -> bool {
    ct_eq_32(d, &[0u8; 32])
}

/// Validates and stores an identifier (`package`, `bin`, or `target`) without path traversal.
fn store_ident(raw: &str) -> Result<FixedString<MAX_IDENT_BYTES>, StreamExecError> {
    if raw.is_empty() || raw.len() > MAX_IDENT_BYTES {
        return Err(StreamExecError::InvalidIdentifier);
    }
    if raw.contains("..") {
        return Err(StreamExecError::InvalidIdentifier);
    }
    for &b in raw.as_bytes() {
        let ok = matches!(b, b'a'..=b'z' | b'A'..=b'Z' | b'0'..=b'9' | b'-' | b'_' | b'.');
        if !ok {
            return Err(StreamExecError::InvalidIdentifier);
        }
    }
    let mut out = FixedString::<MAX_IDENT_BYTES>::new();
    if out.try_push_str(raw).is_err() {
        return Err(StreamExecError::InvalidIdentifier);
    }
    Ok(out)
}

/// Store a printable ASCII URL with a scheme accepted by this transport.
pub(super) fn store_url(
    raw: &str,
    schemes: &[&str],
) -> Result<FixedString<MAX_URL_BYTES>, StreamExecError> {
    if raw.is_empty() || raw.len() > MAX_URL_BYTES {
        return Err(StreamExecError::InvalidUrl);
    }
    if !schemes.iter().any(|&scheme| raw.starts_with(scheme)) {
        return Err(StreamExecError::InvalidUrl);
    }
    for &b in raw.as_bytes() {
        if b <= 0x20 || b >= 0x7f {
            return Err(StreamExecError::InvalidUrl);
        }
    }
    let mut out = FixedString::<MAX_URL_BYTES>::new();
    if out.try_push_str(raw).is_err() {
        return Err(StreamExecError::InvalidUrl);
    }
    Ok(out)
}

/// Domain-separated BLAKE3 hash of one Merkle leaf binding `(chunk_id, chunk_digest)`.
#[inline]
pub fn chunk_leaf_hash(chunk_id: u32, chunk_digest: &[u8; 32]) -> [u8; 32] {
    let mut hasher = blaze_ids::b3::Hasher::new();
    hasher.update(MERKLE_LEAF_DOMAIN);
    hasher.update(&chunk_id.to_le_bytes());
    hasher.update(chunk_digest);
    hasher.finalize()
}

/// Domain-separated BLAKE3 hash of one internal binary Merkle tree node.
#[inline]
pub fn merkle_parent_hash(left: &[u8; 32], right: &[u8; 32]) -> [u8; 32] {
    let mut hasher = blaze_ids::b3::Hasher::new();
    hasher.update(MERKLE_NODE_DOMAIN);
    hasher.update(left);
    hasher.update(right);
    hasher.finalize()
}

/// Borrowed levels in leaf-to-root order. Odd nodes are promoted unchanged.
struct MerkleTree<'a> {
    nodes: &'a [[u8; 32]],
    leaf_count: u32,
    #[cfg(test)]
    hashes: usize,
}

impl MerkleTree<'_> {
    fn root(&self) -> Result<[u8; 32], StreamExecError> {
        self.nodes.last().copied().ok_or(StreamExecError::EmptyBundle)
    }

    /// Walk the stored levels without hashing or allocating.
    fn proof_for(&self, chunk_id: u32) -> Result<MerkleProof, StreamExecError> {
        let leaf_count = self.leaf_count;
        let unknown = StreamExecError::UnknownChunkId { chunk_id, chunk_count: leaf_count };
        if chunk_id >= leaf_count {
            return Err(unknown);
        }
        let mut index = usize::try_from(chunk_id).map_err(|_overflow| unknown)?;
        let mut width = usize::try_from(leaf_count).map_err(StreamExecError::header_overflow)?;
        let mut levels = self.nodes;
        let mut proof = MerkleProof {
            leaf_index: chunk_id,
            leaf_count,
            depth: 0,
            siblings: [[0; 32]; MAX_MERKLE_DEPTH],
        };
        while width > 1 {
            let level = levels.get(..width).ok_or(StreamExecError::InvalidHeader)?;
            let rest = levels.get(width..).ok_or(StreamExecError::InvalidHeader)?;
            if let Some(sibling) = level.get(index ^ 1) {
                // MAX_CHUNKS bounds the depth to 16, below MAX_MERKLE_DEPTH.
                *proof.siblings.get_mut(usize::from(proof.depth))
                    .ok_or(StreamExecError::InvalidHeader)? = *sibling;
                proof.depth += 1;
            }
            levels = rest;
            index /= 2;
            width = width / 2 + width % 2;
        }
        Ok(proof)
    }
}

/// Build all levels in one allocation and release them as soon as the caller is done.
fn with_merkle_tree<T>(
    chunks: &[ChunkDesc],
    use_tree: impl FnOnce(MerkleTree<'_>) -> Result<T, StreamExecError>,
) -> Result<T, StreamExecError> using alloc: Alloc<'_> {
    if chunks.is_empty() {
        return Err(StreamExecError::EmptyBundle);
    }
    let leaf_count = u32::try_from(chunks.len())
        .ok()
        .filter(|&count| count <= MAX_CHUNKS)
        .ok_or(StreamExecError::TooManyChunks { count: chunks.len(), max: MAX_CHUNKS })?;
    let mut width = chunks.len();
    let mut capacity = width;
    while width > 1 {
        width = width / 2 + width % 2;
        capacity = capacity.checked_add(width).ok_or(StreamExecError::AllocFailure)?;
    }
    let mut nodes = LinearGuard::new(
        CapVec::try_with_capacity(capacity)
            .map_err(StreamExecError::allocation)?,
        move |v: CapVec<[u8; 32]>| v.drop_with(alloc),
    );
    #[cfg(test)]
    let mut hashes = 0;
    for chunk in chunks {
        nodes.try_push(chunk_leaf_hash(chunk.chunk_id, &chunk.digest))
            .map_err(StreamExecError::push_refused)?;
        #[cfg(test)]
        {
            hashes += 1;
        }
    }
    let mut start = 0;
    while nodes.len() - start > 1 {
        let end = nodes.len();
        for i in (start..end).step_by(2) {
            let level = nodes.as_slice();
            let left = level.get(i).ok_or(StreamExecError::InvalidHeader)?;
            let parent = if i + 1 < end {
                #[cfg(test)]
                {
                    hashes += 1;
                }
                merkle_parent_hash(left, level.get(i + 1).ok_or(StreamExecError::InvalidHeader)?)
            } else {
                *left
            };
            nodes.try_push(parent).map_err(StreamExecError::push_refused)?;
        }
        start = end;
    }
    use_tree(MerkleTree {
        nodes: nodes.as_slice(),
        leaf_count,
        #[cfg(test)]
        hashes,
    })
}

/// Computes the canonical BLAKE3 binary Merkle root over `chunks` using odd-node promotion.
pub fn compute_merkle_root(
    chunks: &[ChunkDesc],
) -> Result<[u8; 32], StreamExecError> using alloc: Alloc<'_> {
    with_merkle_tree(chunks, |tree| tree.root())
}

/// Verifies a chunk's [`MerkleProof`] against `expected_root` with exact leaf-index & count binding.
pub fn verify_merkle_proof(
    chunk_id: u32,
    chunk_digest: &[u8; 32],
    proof: &MerkleProof,
    expected_root: &[u8; 32],
    chunk_count: u32,
) -> bool {
    if chunk_count == 0 || chunk_id >= chunk_count {
        return false;
    }
    if proof.leaf_index != chunk_id || proof.leaf_count != chunk_count {
        return false;
    }
    if usize::from(proof.depth) > MAX_MERKLE_DEPTH {
        return false;
    }
    let mut cur = chunk_leaf_hash(chunk_id, chunk_digest);
    let mut idx = chunk_id;
    let mut count = chunk_count;
    let mut sib_cursor = 0usize;
    let sibs = proof.siblings();
    while count > 1 {
        if idx % 2 == 0 {
            if idx + 1 < count {
                let Some(right) = sibs.get(sib_cursor) else {
                    return false;
                };
                sib_cursor += 1;
                cur = merkle_parent_hash(&cur, right);
            }
        } else {
            let Some(left) = sibs.get(sib_cursor) else {
                return false;
            };
            sib_cursor += 1;
            cur = merkle_parent_hash(left, &cur);
        }
        idx /= 2;
        count = count / 2 + count % 2;
    }
    if sib_cursor != sibs.len() {
        return false;
    }
    ct_eq_32(&cur, expected_root)
}

/// Named arguments for [`encode_stream_header`].
pub struct StreamHeaderSpec<'a> {
    pub package: &'a str,
    pub bin: &'a str,
    pub target: &'a str,
    pub cap_manifest_digest: [u8; 32],
    pub attestation_digest: [u8; 32],
    pub attestation_verified: bool,
    pub merkle_root: [u8; 32],
    pub total_bytes: u64,
    pub startup_bytes: u64,
    pub chunks: &'a [ChunkDesc],
    pub slots: &'a [SlotChunkMap],
}

/// Encodes a canonical `BZST01` binary streaming header into `alloc`.
pub fn encode_stream_header(
    spec: &StreamHeaderSpec<'_>,
) -> Result<CapVec<u8>, StreamExecError> using alloc: Alloc<'_> {
    let pkg = store_ident(spec.package)?;
    let bin = store_ident(spec.bin)?;
    let target = store_ident(spec.target)?;
    if spec.chunks.is_empty() || spec.slots.is_empty() {
        return Err(StreamExecError::EmptyBundle);
    }
    let chunk_count = u32::try_from(spec.chunks.len()).map_err(|_overflow| StreamExecError::TooManyChunks {
        count: spec.chunks.len(),
        max: MAX_CHUNKS,
    })?;
    if chunk_count > MAX_CHUNKS {
        return Err(StreamExecError::TooManyChunks {
            count: spec.chunks.len(),
            max: MAX_CHUNKS,
        });
    }
    let slot_count = u32::try_from(spec.slots.len()).map_err(|_overflow| StreamExecError::TooManySlots {
        count: spec.slots.len(),
        max: MAX_SLOTS,
    })?;
    if slot_count > MAX_SLOTS {
        return Err(StreamExecError::TooManySlots {
            count: spec.slots.len(),
            max: MAX_SLOTS,
        });
    }
    let pkg_len = u16::try_from(pkg.len()).map_err(|_overflow| StreamExecError::InvalidIdentifier)?;
    let bin_len = u16::try_from(bin.len()).map_err(|_overflow| StreamExecError::InvalidIdentifier)?;
    let target_len = u16::try_from(target.len()).map_err(|_overflow| StreamExecError::InvalidIdentifier)?;

    let wire_len = HEADER_FIXED_SIZE
        .checked_add(pkg.len())
        .and_then(|v| v.checked_add(bin.len()))
        .and_then(|v| v.checked_add(target.len()))
        .and_then(|v| {
            spec.chunks
                .len()
                .checked_mul(CHUNK_DESC_WIRE_SIZE)
                .and_then(|c| v.checked_add(c))
        })
        .and_then(|v| {
            spec.slots
                .len()
                .checked_mul(SLOT_MAP_WIRE_SIZE)
                .and_then(|s| v.checked_add(s))
        })
        .ok_or(StreamExecError::AllocFailure)?;

    let mut out = LinearGuard::new(
        CapVec::try_with_capacity(wire_len)
            .map_err(StreamExecError::allocation)?,
        move |v: CapVec<u8>| v.drop_with(alloc),
    );
    let flags = if spec.attestation_verified { FLAG_ATTESTATION_VERIFIED } else { 0u8 };

    push_bytes(&mut out, &STREAM_MAGIC)?;
    push_bytes(&mut out, &STREAM_VERSION.to_le_bytes())?;
    push_bytes(&mut out, &[flags, 0, 0, 0])?;
    push_bytes(&mut out, &spec.cap_manifest_digest)?;
    push_bytes(&mut out, &spec.attestation_digest)?;
    push_bytes(&mut out, &spec.merkle_root)?;
    push_bytes(&mut out, &spec.total_bytes.to_le_bytes())?;
    push_bytes(&mut out, &spec.startup_bytes.to_le_bytes())?;
    push_bytes(&mut out, &chunk_count.to_le_bytes())?;
    push_bytes(&mut out, &slot_count.to_le_bytes())?;
    push_bytes(&mut out, &pkg_len.to_le_bytes())?;
    push_bytes(&mut out, &bin_len.to_le_bytes())?;
    push_bytes(&mut out, &target_len.to_le_bytes())?;
    push_bytes(&mut out, &[0, 0])?;

    push_bytes(&mut out, pkg.as_str().as_bytes())?;
    push_bytes(&mut out, bin.as_str().as_bytes())?;
    push_bytes(&mut out, target.as_str().as_bytes())?;

    for c in spec.chunks {
        push_bytes(&mut out, &c.chunk_id.to_le_bytes())?;
        push_bytes(&mut out, &c.digest)?;
        push_bytes(&mut out, &c.byte_offset.to_le_bytes())?;
        push_bytes(&mut out, &c.byte_len.to_le_bytes())?;
        let shared_byte = if c.shared_dep { 1u8 } else { 0u8 };
        push_bytes(&mut out, &[c.priority.to_u8(), shared_byte])?;
    }

    for s in spec.slots {
        push_bytes(&mut out, &s.slot_id.to_le_bytes())?;
        push_bytes(&mut out, &s.chunk_id.to_le_bytes())?;
    }

    Ok(LinearGuard::dismiss(out))
}

#[inline]
fn push_bytes(out: &mut CapVec<u8>, bytes: &[u8]) -> Result<(), StreamExecError>
    using alloc: Alloc<'_>
{
    out.try_extend_from_slice(bytes)
        .map_err(StreamExecError::allocation)
}

/// Complete packed `BZST01` streaming executable bundle (zero stored allocators).
#[blaze::linear]
pub struct StreamBundle<'id> {
    _brand: PhantomData<Brand<'id>>,
    package: FixedString<MAX_IDENT_BYTES>,
    bin: FixedString<MAX_IDENT_BYTES>,
    target: FixedString<MAX_IDENT_BYTES>,
    cap_manifest_digest: [u8; 32],
    attestation_digest: [u8; 32],
    merkle_root: [u8; 32],
    header_digest: [u8; 32],
    total_bytes: u64,
    startup_bytes: u64,
    chunks: CapVec<ChunkDesc>,
    slots: CapVec<SlotChunkMap>,
    proofs: CapVec<MerkleProof>,
    payload_bytes: CompactVec<u8>,
    header_bytes: CapVec<u8>,
}

impl<'id> StreamBundle<'id> {
    #[inline]
    pub fn package(&self) -> &str {
        self.package.as_str()
    }

    #[inline]
    pub fn bin(&self) -> &str {
        self.bin.as_str()
    }

    #[inline]
    pub fn target(&self) -> &str {
        self.target.as_str()
    }

    #[inline]
    pub const fn cap_manifest_digest(&self) -> [u8; 32] {
        self.cap_manifest_digest
    }

    #[inline]
    pub const fn attestation_digest(&self) -> [u8; 32] {
        self.attestation_digest
    }

    #[inline]
    pub const fn merkle_root(&self) -> [u8; 32] {
        self.merkle_root
    }

    #[inline]
    pub const fn total_bytes(&self) -> u64 {
        self.total_bytes
    }

    #[inline]
    pub const fn startup_bytes(&self) -> u64 {
        self.startup_bytes
    }

    #[inline]
    pub fn chunks(&self) -> &[ChunkDesc] {
        self.chunks.as_slice()
    }

    #[inline]
    pub const fn header_digest(&self) -> [u8; 32] {
        self.header_digest
    }

    #[inline]
    pub fn slots(&self) -> &[SlotChunkMap] {
        self.slots.as_slice()
    }

    #[inline]
    pub fn proofs(&self) -> &[MerkleProof] {
        self.proofs.as_slice()
    }

    #[inline]
    pub fn header_bytes(&self) -> &[u8] {
        self.header_bytes.as_slice()
    }

    #[inline]
    pub fn payload_bytes(&self) -> &[u8] {
        self.payload_bytes.as_slice()
    }

    /// Returns the raw payload slice for `chunk_id`.
    pub fn chunk_bytes(&self, chunk_id: u32) -> Option<&[u8]> {
        let idx = usize::try_from(chunk_id).ok()?;
        let desc = self.chunks.as_slice().get(idx)?;
        let start = usize::try_from(desc.byte_offset).ok()?;
        let len = usize::try_from(desc.byte_len).ok()?;
        let end = start.checked_add(len)?;
        self.payload_bytes.as_slice().get(start..end)
    }

    /// Returns the precomputed canonical [`MerkleProof`] for `chunk_id`.
    pub fn proof(&self, chunk_id: u32) -> Option<&MerkleProof> {
        let idx = usize::try_from(chunk_id).ok()?;
        self.proofs.as_slice().get(idx)
    }

    /// Constructs a [`StreamBinaryRef`] suitable for registering in [`MonorepoIndex`].
    pub fn binary_ref(&self, header_url: &str) -> Result<StreamBinaryRef, StreamExecError> {
        StreamBinaryRef::try_new(
            header_url,
            self.header_digest,
            self.total_bytes,
            self.startup_bytes,
        )
    }

    /// Frees every backing buffer in `alloc`.
    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        let StreamBundle {
            chunks,
            slots,
            proofs,
            payload_bytes,
            header_bytes,
            ..
        } = self;
        let grant = Erased::new(alloc.alloc());
        let _g1 = LinearGuard::new(header_bytes, |v| v.drop_with(grant.handle()));
        let _g2 = LinearGuard::new(payload_bytes, |v| v.drop_with(grant.handle()));
        let _g3 = LinearGuard::new(proofs, |v| v.drop_with(grant.handle()));
        let _g4 = LinearGuard::new(slots, |v| v.drop_with(grant.handle()));
        chunks.drop_with(grant.handle());
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for StreamBundle<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum SpineOrderMode {
    SharedDepGrouped,
    PgoCallGraphOrder,
}

struct PackOrderedArgs<'a, 'b> {
    package: &'a str,
    bin: &'a str,
    target: &'a str,
    slots: &'a [SlotPayload<'b>],
    startup_list: &'a [u32],
    pgo_weights: &'a [PgoSlotWeight],
    cap_manifest_digest: [u8; 32],
    attestation_digest: [u8; 32],
    max_chunk_bytes: u32,
    order_mode: SpineOrderMode,
}

/// Internal ranked slot descriptor used during `pack_stream_bundle` ordering.
#[derive(Clone, Copy)]
struct RankedSlot {
    input_index: usize,
    slot_id: u32,
    priority: ChunkPriority,
    shared_dep: bool,
    startup_order: u32,
    pgo_weight: u64,
}

impl RankedSlot {
    fn cmp_pack_order(&self, other: &RankedSlot, mode: SpineOrderMode) -> Ordering {
        self.priority
            .cmp(&other.priority)
            .then_with(|| match (mode, self.priority) {
                // PGO call-graph execution order: keep StartupSpine strictly in PGO startup rank
                // order contiguously from byte offset 0 so cold launch finishes in 1 RTT; chunk
                // boundaries still split on `shared_dep` so no chunk mixes local and shared code.
                (SpineOrderMode::PgoCallGraphOrder, ChunkPriority::StartupSpine) => self
                    .startup_order
                    .cmp(&other.startup_order)
                    .then_with(|| other.pgo_weight.cmp(&self.pgo_weight)),
                // Keep shared_dep chunks isolated from binary-local chunks inside each tier so
                // monorepo binaries produce byte-identical shared chunk digests.
                (SpineOrderMode::SharedDepGrouped, ChunkPriority::StartupSpine)
                | (SpineOrderMode::SharedDepGrouped, ChunkPriority::HotCore)
                | (SpineOrderMode::SharedDepGrouped, ChunkPriority::ColdTail)
                | (SpineOrderMode::PgoCallGraphOrder, ChunkPriority::HotCore)
                | (SpineOrderMode::PgoCallGraphOrder, ChunkPriority::ColdTail) => {
                    other.shared_dep.cmp(&self.shared_dep).then_with(|| match self.priority {
                        ChunkPriority::StartupSpine => self.startup_order.cmp(&other.startup_order),
                        ChunkPriority::HotCore => other.pgo_weight.cmp(&self.pgo_weight),
                        ChunkPriority::ColdTail => Ordering::Equal,
                    })
                }
            })
            .then_with(|| self.slot_id.cmp(&other.slot_id))
    }
}

/// Packs lazy function slots into a startup-priority `BZST01` streaming executable bundle using
/// the standard 64 KiB ([`STREAM_CHUNK_SIZE`]) chunk cap.
#[expect(clippy::too_many_arguments, reason = "explicit package identity, slot plan, trust digests and allocator")]
pub fn pack_stream_bundle<'id, A: Allocator>(
    package: &str,
    bin: &str,
    target: &str,
    slots: &[SlotPayload<'_>],
    startup_list: &[u32],
    pgo_weights: &[PgoSlotWeight],
    cap_manifest_digest: [u8; 32],
    attestation_digest: [u8; 32],
    alloc: &BrandedAlloc<'id, A>,
) -> Result<StreamBundle<'id>, StreamExecError> {
    pack_stream_bundle_with_chunk_size(
        package,
        bin,
        target,
        slots,
        startup_list,
        pgo_weights,
        cap_manifest_digest,
        attestation_digest,
        STREAM_CHUNK_SIZE,
        alloc,
    )
}

/// Packs lazy function slots into a startup-priority `BZST01` streaming executable bundle with an
/// explicit chunk byte cap (`1..=STREAM_CHUNK_SIZE`).
#[expect(clippy::too_many_arguments, reason = "same pack inputs plus an explicit chunk size limit")]
pub fn pack_stream_bundle_with_chunk_size<'id, A: Allocator>(
    package: &str,
    bin: &str,
    target: &str,
    slots: &[SlotPayload<'_>],
    startup_list: &[u32],
    pgo_weights: &[PgoSlotWeight],
    cap_manifest_digest: [u8; 32],
    attestation_digest: [u8; 32],
    max_chunk_bytes: u32,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<StreamBundle<'id>, StreamExecError> {
    let brand = alloc.brand();
    let erased = Erased::new(alloc.alloc());
    with alloc = erased.handle() {
        pack_stream_bundle_ordered(
            &PackOrderedArgs {
                package,
                bin,
                target,
                slots,
                startup_list,
                pgo_weights,
                cap_manifest_digest,
                attestation_digest,
                max_chunk_bytes,
                order_mode: SpineOrderMode::SharedDepGrouped,
            },
            brand,
        )
    }
}

fn pack_stream_bundle_ordered<'id>(
    args: &PackOrderedArgs<'_, '_>,
    _brand: Brand<'id>,
) -> Result<StreamBundle<'id>, StreamExecError> using alloc: Alloc<'_> {
    let package = args.package;
    let bin = args.bin;
    let target = args.target;
    let slots = args.slots;
    let startup_list = args.startup_list;
    let pgo_weights = args.pgo_weights;
    let cap_manifest_digest = args.cap_manifest_digest;
    let attestation_digest = args.attestation_digest;
    let max_chunk_bytes = args.max_chunk_bytes;
    let order_mode = args.order_mode;
    let pkg_id = store_ident(package)?;
    let bin_id = store_ident(bin)?;
    let target_id = store_ident(target)?;
    if max_chunk_bytes == 0 || max_chunk_bytes > STREAM_CHUNK_SIZE {
        return Err(StreamExecError::InvalidChunkSize {
            byte_len: max_chunk_bytes,
            max: STREAM_CHUNK_SIZE,
        });
    }
    if is_zero_32(&cap_manifest_digest) {
        return Err(StreamExecError::SecurityRefusal(
            SecurityFailure::ZeroCapabilityManifestDigest,
        ));
    }
    if is_zero_32(&attestation_digest) {
        return Err(StreamExecError::SecurityRefusal(
            SecurityFailure::ZeroAttestationDigest,
        ));
    }
    if slots.is_empty() {
        return Err(StreamExecError::EmptyBundle);
    }
    let count = slots.len().max(startup_list.len()).max(pgo_weights.len());
    if !matches!(u32::try_from(count), Ok(n) if n <= MAX_SLOTS) {
        return Err(StreamExecError::TooManySlots { count, max: MAX_SLOTS });
    }
    let max_chunk_usize = usize::try_from(max_chunk_bytes).map_err(|_overflow| {
        StreamExecError::InvalidChunkSize { byte_len: max_chunk_bytes, max: STREAM_CHUNK_SIZE }
    })?;

    // Sort startup_list and pgo_weights once by slot_id so per-slot lookup is O(log N).
    let mut startup_lookup = LinearGuard::new(
        CapVec::try_with_capacity(startup_list.len())
            .map_err(StreamExecError::allocation)?,
        move |v: CapVec<(u32, u32)>| v.drop_with(alloc),
    );
    for (pos, &sid) in startup_list.iter().enumerate() {
        startup_lookup
            .try_push((sid, u32::try_from(pos).unwrap_or(u32::MAX)))
            .map_err(StreamExecError::push_refused)?;
    }
    startup_lookup
        .as_mut_slice()
        .sort_unstable_by(|a, b| a.0.cmp(&b.0).then_with(|| a.1.cmp(&b.1)));
    let startup_slice = startup_lookup.as_slice();

    let mut weight_lookup = LinearGuard::new(
        CapVec::try_from_slice(pgo_weights)
            .map_err(StreamExecError::allocation)?,
        move |v: CapVec<PgoSlotWeight>| v.drop_with(alloc),
    );
    weight_lookup
        .as_mut_slice()
        .sort_unstable_by(|a, b| a.slot_id.cmp(&b.slot_id).then_with(|| b.weight.cmp(&a.weight)));
    let weight_slice = weight_lookup.as_slice();

    // Build ranked slot list and validate slot sizes + uniqueness.
    let mut ranked = LinearGuard::new(
        CapVec::try_with_capacity(slots.len())
            .map_err(StreamExecError::allocation)?,
        move |v: CapVec<RankedSlot>| v.drop_with(alloc),
    );
    let mut total_payload_len = 0usize;
    for (input_index, sp) in slots.iter().enumerate() {
        if sp.bytes.is_empty() || sp.bytes.len() > max_chunk_usize {
            let len_u32 = u32::try_from(sp.bytes.len()).unwrap_or(u32::MAX);
            return Err(StreamExecError::InvalidChunkSize {
                byte_len: len_u32,
                max: max_chunk_bytes,
            });
        }
        total_payload_len = total_payload_len
            .checked_add(sp.bytes.len())
            .filter(|&len| len <= MAX_PACKED_PAYLOAD_BYTES)
            .ok_or(StreamExecError::AllocFailure)?;

        let lo = startup_slice.partition_point(|entry| entry.0 < sp.slot_id);
        let startup_order = startup_slice.get(lo).filter(|entry| entry.0 == sp.slot_id)
            .map_or(u32::MAX, |entry| entry.1);

        let wlo = weight_slice.partition_point(|entry| entry.slot_id < sp.slot_id);
        let pgo_weight = weight_slice.get(wlo).filter(|entry| entry.slot_id == sp.slot_id)
            .map_or(0, |entry| entry.weight);
        let priority = if startup_order != u32::MAX {
            ChunkPriority::StartupSpine
        } else if pgo_weight > 0 {
            ChunkPriority::HotCore
        } else {
            ChunkPriority::ColdTail
        };
        ranked
            .try_push(
                RankedSlot {
                    input_index,
                    slot_id: sp.slot_id,
                    priority,
                    shared_dep: sp.shared_dep,
                    startup_order,
                    pgo_weight,
                },
            )
            .map_err(StreamExecError::push_refused)?;
    }

    // Check duplicate slot IDs by sorting a lightweight slot_id copy first.
    let mut seen_ids = LinearGuard::new(
        CapVec::try_with_capacity(slots.len())
            .map_err(StreamExecError::allocation)?,
        move |v: CapVec<u32>| v.drop_with(alloc),
    );
    for sp in slots {
        seen_ids
            .try_push(sp.slot_id)
            .map_err(StreamExecError::push_refused)?;
    }
    seen_ids.as_mut_slice().sort_unstable();
    let seen_slice = seen_ids.as_slice();
    for (&prev, &slot_id) in seen_slice.iter().zip(seen_slice.iter().skip(1)) {
        if prev == slot_id {
            return Err(StreamExecError::DuplicateSlotId { slot_id });
        }
    }
    drop(seen_ids);

    // Deterministic priority-first ordering: StartupSpine -> HotCore (PGO desc) -> ColdTail.
    ranked
        .as_mut_slice()
        .sort_unstable_by(|a, b| a.cmp_pack_order(b, order_mode));

    let mut chunks = LinearGuard::new(
        CapVec::new(),
        move |v: CapVec<ChunkDesc>| v.drop_with(alloc),
    );
    let mut slot_map = LinearGuard::new(
        CapVec::try_with_capacity(slots.len())
            .map_err(StreamExecError::allocation)?,
        move |v: CapVec<SlotChunkMap>| v.drop_with(alloc),
    );
    let mut payload_bytes = LinearGuard::new(
        CompactVec::try_with_capacity(total_payload_len)
            .map_err(StreamExecError::allocation)?,
        move |v: CompactVec<u8>| v.drop_with(alloc),
    );

    let mut cur_chunk_start = 0usize;
    let mut cur_chunk_len = 0usize;
    let mut cur_priority: Option<ChunkPriority> = None;
    let mut cur_shared_dep = false;
    let mut startup_bytes = 0u64;

    let ranked_slice = ranked.as_slice();
    for item in ranked_slice {
        let sp = slots.get(item.input_index)
            .ok_or(StreamExecError::UnknownSlotId { slot_id: item.slot_id })?;
        let must_flush = match cur_priority {
            None => false,
            Some(prev_prio) => {
                prev_prio != item.priority
                    || cur_shared_dep != item.shared_dep
                    || cur_chunk_len.saturating_add(sp.bytes.len()) > max_chunk_usize
            }
        };
        if must_flush {
            let chunk_id = u32::try_from(chunks.len()).map_err(|_overflow| {
                StreamExecError::TooManyChunks { count: chunks.len(), max: MAX_CHUNKS }
            })?;
            if chunk_id >= MAX_CHUNKS {
                return Err(StreamExecError::TooManyChunks {
                    count: chunks.len() + 1,
                    max: MAX_CHUNKS,
                });
            }
            let chunk_end = cur_chunk_start + cur_chunk_len;
            let chunk_slice = payload_bytes.as_slice().get(cur_chunk_start..chunk_end)
                .ok_or(StreamExecError::NonMonotonicChunkRange { chunk_id })?;
            let digest = blaze_ids::b3::hash(chunk_slice);
            let byte_offset = u64::try_from(cur_chunk_start).map_err(StreamExecError::header_overflow)?;
            let byte_len = u32::try_from(cur_chunk_len).map_err(|_overflow| StreamExecError::InvalidChunkSize {
                byte_len: u32::MAX,
                max: max_chunk_bytes,
            })?;
            let prio = cur_priority.unwrap_or(ChunkPriority::ColdTail);
            if prio == ChunkPriority::StartupSpine {
                startup_bytes = startup_bytes
                    .checked_add(u64::from(byte_len))
                    .ok_or(StreamExecError::AllocFailure)?;
            }
            chunks
                .try_push(
                    ChunkDesc {
                        chunk_id,
                        digest,
                        byte_offset,
                        byte_len,
                        priority: prio,
                        shared_dep: cur_shared_dep,
                    },
                )
                .map_err(StreamExecError::push_refused)?;
            cur_chunk_start = chunk_end;
            cur_chunk_len = 0;
        }
        let target_chunk_id = u32::try_from(chunks.len()).map_err(|_overflow| {
            StreamExecError::TooManyChunks { count: chunks.len(), max: MAX_CHUNKS }
        })?;
        if target_chunk_id >= MAX_CHUNKS {
            return Err(StreamExecError::TooManyChunks {
                count: chunks.len() + 1,
                max: MAX_CHUNKS,
            });
        }
        payload_bytes
            .try_extend_from_slice(sp.bytes)
            .map_err(StreamExecError::allocation)?;
        cur_chunk_len += sp.bytes.len();
        cur_priority = Some(item.priority);
        cur_shared_dep = item.shared_dep;
        slot_map
            .try_push(SlotChunkMap { slot_id: item.slot_id, chunk_id: target_chunk_id })
            .map_err(StreamExecError::push_refused)?;
    }

    if cur_chunk_len > 0 {
        let chunk_id = u32::try_from(chunks.len()).map_err(|_overflow| StreamExecError::TooManyChunks {
            count: chunks.len(),
            max: MAX_CHUNKS,
        })?;
        if chunk_id >= MAX_CHUNKS {
            return Err(StreamExecError::TooManyChunks {
                count: chunks.len() + 1,
                max: MAX_CHUNKS,
            });
        }
        let chunk_end = cur_chunk_start + cur_chunk_len;
        let chunk_slice = payload_bytes.as_slice().get(cur_chunk_start..chunk_end)
            .ok_or(StreamExecError::NonMonotonicChunkRange { chunk_id })?;
        let digest = blaze_ids::b3::hash(chunk_slice);
        let byte_offset = u64::try_from(cur_chunk_start).map_err(StreamExecError::header_overflow)?;
        let byte_len = u32::try_from(cur_chunk_len).map_err(|_overflow| StreamExecError::InvalidChunkSize {
            byte_len: u32::MAX,
            max: max_chunk_bytes,
        })?;
        let prio = cur_priority.unwrap_or(ChunkPriority::ColdTail);
        if prio == ChunkPriority::StartupSpine {
            startup_bytes = startup_bytes
                .checked_add(u64::from(byte_len))
                .ok_or(StreamExecError::AllocFailure)?;
        }
        chunks
            .try_push(
                ChunkDesc {
                    chunk_id,
                    digest,
                    byte_offset,
                    byte_len,
                    priority: prio,
                    shared_dep: cur_shared_dep,
                },
            )
            .map_err(StreamExecError::push_refused)?;
    }

    // Sort slot_map ascending by slot_id for canonical encoding and O(log N) lookup.
    slot_map
        .as_mut_slice()
        .sort_unstable_by(|a, b| a.slot_id.cmp(&b.slot_id));

    let mut proofs = LinearGuard::new(
        CapVec::try_with_capacity(chunks.len())
            .map_err(StreamExecError::allocation)?,
        move |v: CapVec<MerkleProof>| v.drop_with(alloc),
    );
    let merkle_root = with_merkle_tree(chunks.as_slice(), |tree| {
        for c in chunks.as_slice() {
            let proof = tree.proof_for(c.chunk_id)?;
            proofs.try_push(proof).map_err(StreamExecError::push_refused)?;
        }
        tree.root()
    })?;

    let total_bytes =
        u64::try_from(payload_bytes.len()).map_err(StreamExecError::header_overflow)?;
    let header_bytes = encode_stream_header(
        &StreamHeaderSpec {
            package: pkg_id.as_str(),
            bin: bin_id.as_str(),
            target: target_id.as_str(),
            cap_manifest_digest,
            attestation_digest,
            attestation_verified: true,
            merkle_root,
            total_bytes,
            startup_bytes,
            chunks: chunks.as_slice(),
            slots: slot_map.as_slice(),
        },
    )?;
    let header_bytes = LinearGuard::new(header_bytes, |v| v.drop_with(alloc));
    let header_digest = blaze_ids::b3::hash(header_bytes.as_slice());

    Ok(StreamBundle {
        _brand: PhantomData,
        package: pkg_id,
        bin: bin_id,
        target: target_id,
        cap_manifest_digest,
        attestation_digest,
        merkle_root,
        header_digest,
        total_bytes,
        startup_bytes,
        chunks: LinearGuard::dismiss(chunks),
        slots: LinearGuard::dismiss(slot_map),
        proofs: LinearGuard::dismiss(proofs),
        payload_bytes: LinearGuard::dismiss(payload_bytes),
        header_bytes: LinearGuard::dismiss(header_bytes),
    })
}

/// Monorepo-isolated fetch plan listing the exact binaries to download for a target run.
#[blaze::linear]
pub struct MonorepoFetchPlan<'id> {
    _brand: PhantomData<Brand<'id>>,
    targets: CapVec<PlannedBinaryFetch>,
}

impl<'id> MonorepoFetchPlan<'id> {
    #[inline]
    pub fn targets(&self) -> &[PlannedBinaryFetch] {
        self.targets.as_slice()
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.targets.len()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.targets.is_empty()
    }

    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        let grant = Erased::new(alloc.alloc());
        self.targets.drop_with(grant.handle());
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for MonorepoFetchPlan<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

/// Per-binary isolated index of all streaming executables published from a monorepo.
///
/// Resolving `(package, bin, target)` returns ONLY that single binary's [`StreamBinaryRef`]
/// (0 bytes fetched from sibling packages). Shared dependency chunks (`shared_dep = true`)
/// deduplicate automatically across binaries in `~/.blaze/store` by BLAKE3 chunk digest.
#[blaze::linear]
pub struct MonorepoIndex<'id> {
    _brand: PhantomData<Brand<'id>>,
    entries: CapVec<PlannedBinaryFetch>,
}

impl<'id> MonorepoIndex<'id> {
    #[inline]
    pub const fn new() -> MonorepoIndex<'id> {
        MonorepoIndex { _brand: PhantomData, entries: CapVec::new() }
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    #[inline]
    pub fn entries(&self) -> &[PlannedBinaryFetch] {
        self.entries.as_slice()
    }

    fn search(&self, key: &StreamBinaryKey) -> Result<usize, usize> {
        self.entries().binary_search_by(|entry| entry.key.cmp_key(key))
    }

    /// Registers one `(package, bin, target) -> StreamBinaryRef` entry, refusing duplicates.
    pub fn register<A: Allocator>(
        &mut self,
        package: &str,
        bin: &str,
        target: &str,
        binary: StreamBinaryRef,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<(), StreamExecError> {
        if self.entries.len() >= MAX_MONOREPO_BINARIES {
            return Err(StreamExecError::TooManyMonorepoBinaries { max: MAX_MONOREPO_BINARIES });
        }
        let key = StreamBinaryKey::try_new(package, bin, target)?;
        let Err(at) = self.search(&key) else {
            return Err(StreamExecError::DuplicateMonorepoBinary);
        };
        let erased = Erased::new(alloc.alloc());
        with alloc = erased.handle() {
            self.entries
                .try_push(PlannedBinaryFetch { key, binary })
                .map_err(StreamExecError::push_refused)?;
        }
        self.entries.as_mut_slice().get_mut(at..)
            .filter(|tail| !tail.is_empty())
            .ok_or(StreamExecError::MonorepoBinaryNotFound)?
            .rotate_right(1);
        Ok(())
    }

    /// Resolves ONLY `(package, bin, target)` to its [`StreamBinaryRef`] in `O(log N)`.
    pub fn resolve(
        &self,
        package: &str,
        bin: &str,
        target: &str,
    ) -> Result<StreamBinaryRef, StreamExecError> {
        let key = StreamBinaryKey::try_new(package, bin, target)?;
        let at = self.search(&key).map_err(|_insertion_point| StreamExecError::MonorepoBinaryNotFound)?;
        Ok(self.entries().get(at).ok_or(StreamExecError::MonorepoBinaryNotFound)?.binary)
    }

    /// Plans the network fetch for running `(package, bin, target)`: strictly isolated to that
    /// single binary (0 sibling packages).
    pub fn plan_fetch<'out, A: Allocator>(
        &self,
        package: &str,
        bin: &str,
        target: &str,
        alloc: &BrandedAlloc<'out, A>,
    ) -> Result<MonorepoFetchPlan<'out>, StreamExecError> {
        let brand = alloc.brand();
        let erased = Erased::new(alloc.alloc());
        with alloc = erased.handle() {
            self.plan_fetch_inner(package, bin, target, StreamExecPlant::None, brand)
        }
    }

    #[cfg(test)]
    pub(crate) fn plan_fetch_planted<'out, A: Allocator>(
        &self,
        package: &str,
        bin: &str,
        target: &str,
        plant: StreamExecPlant,
        alloc: &BrandedAlloc<'out, A>,
    ) -> Result<MonorepoFetchPlan<'out>, StreamExecError> {
        let brand = alloc.brand();
        let erased = Erased::new(alloc.alloc());
        with alloc = erased.handle() {
            self.plan_fetch_inner(package, bin, target, plant, brand)
        }
    }

    fn plan_fetch_inner<'out>(
        &self,
        package: &str,
        bin: &str,
        target: &str,
        plant: StreamExecPlant,
        _brand: Brand<'out>,
    ) -> Result<MonorepoFetchPlan<'out>, StreamExecError> using alloc: Alloc<'_> {
        let key = StreamBinaryKey::try_new(package, bin, target)?;
        let at = self.search(&key).map_err(|_insertion_point| StreamExecError::MonorepoBinaryNotFound)?;
        let mut targets = LinearGuard::new(
            CapVec::try_with_capacity(1)
                .map_err(StreamExecError::allocation)?,
            move |v: CapVec<PlannedBinaryFetch>| v.drop_with(alloc),
        );
        targets
            .try_push(*self.entries().get(at).ok_or(StreamExecError::MonorepoBinaryNotFound)?)
            .map_err(StreamExecError::push_refused)?;
        if plant == StreamExecPlant::DownloadSiblingMonorepoPackages {
            for (index, entry) in self.entries().iter().enumerate() {
                if index != at {
                    targets
                        .try_push(*entry)
                        .map_err(StreamExecError::push_refused)?;
                }
            }
        }
        Ok(MonorepoFetchPlan { _brand: PhantomData, targets: LinearGuard::dismiss(targets) })
    }

    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        let grant = Erased::new(alloc.alloc());
        self.entries.drop_with(grant.handle());
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for MonorepoIndex<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

/// Rule-74 verify-once proof that a `BZST01` header was authenticated, structurally validated,
/// and cryptographically bound to its canonical BLAKE3 Merkle root.
///
/// Constructible ONLY through [`verify_stream_header`].
#[blaze::linear]
pub struct VerifiedStreamHeader<'id> {
    _brand: PhantomData<Brand<'id>>,
    package: FixedString<MAX_IDENT_BYTES>,
    bin: FixedString<MAX_IDENT_BYTES>,
    target: FixedString<MAX_IDENT_BYTES>,
    cap_manifest_digest: [u8; 32],
    attestation_digest: [u8; 32],
    merkle_root: [u8; 32],
    total_bytes: u64,
    startup_bytes: u64,
    startup_chunk_count: u32,
    chunks: CapVec<ChunkDesc>,
    slots: CapVec<SlotChunkMap>,
    /// CSR offsets (`chunk_count + 1`) into `chunk_slots` for O(1) zero-alloc slot lookup per chunk.
    chunk_slot_offsets: CapVec<u32>,
    /// Flat array of `slot_id`s grouped by `chunk_id`.
    chunk_slots: CapVec<u32>,
}

impl<'id> VerifiedStreamHeader<'id> {
    #[inline]
    pub fn package(&self) -> &str {
        self.package.as_str()
    }

    #[inline]
    pub fn bin(&self) -> &str {
        self.bin.as_str()
    }

    #[inline]
    pub fn target(&self) -> &str {
        self.target.as_str()
    }

    #[inline]
    pub const fn cap_manifest_digest(&self) -> [u8; 32] {
        self.cap_manifest_digest
    }

    #[inline]
    pub const fn attestation_digest(&self) -> [u8; 32] {
        self.attestation_digest
    }

    #[inline]
    pub const fn merkle_root(&self) -> [u8; 32] {
        self.merkle_root
    }

    #[inline]
    pub const fn total_bytes(&self) -> u64 {
        self.total_bytes
    }

    #[inline]
    pub const fn startup_bytes(&self) -> u64 {
        self.startup_bytes
    }

    #[inline]
    pub fn chunks(&self) -> &[ChunkDesc] {
        self.chunks.as_slice()
    }

    #[inline]
    pub const fn startup_chunk_count(&self) -> u32 {
        self.startup_chunk_count
    }

    #[inline]
    pub fn chunk_count(&self) -> u32 {
        u32::try_from(self.chunks.len()).unwrap_or(0)
    }

    #[inline]
    pub fn chunk(&self, chunk_id: u32) -> Option<&ChunkDesc> {
        let idx = usize::try_from(chunk_id).ok()?;
        self.chunks.as_slice().get(idx)
    }

    #[inline]
    pub fn slot_map(&self) -> &[SlotChunkMap] {
        self.slots.as_slice()
    }

    /// Binary-searches `slot_id` in `O(log N)` returning its owning `chunk_id`.
    pub fn chunk_for_slot(&self, slot_id: u32) -> Option<u32> {
        let slice = self.slots.as_slice();
        let at = slice.binary_search_by(|entry| entry.slot_id.cmp(&slot_id)).ok()?;
        Some(slice.get(at)?.chunk_id)
    }

    /// Returns the slice of all lazy `slot_id`s belonging to `chunk_id` in `O(1)` without allocating.
    pub fn slots_for_chunk(&self, chunk_id: u32) -> &[u32] {
        let Ok(idx) = usize::try_from(chunk_id) else {
            return &[];
        };
        self.slot_range(idx)
            .and_then(|range| self.chunk_slots.as_slice().get(range))
            .unwrap_or_default()
    }

    fn slot_range(&self, idx: usize) -> Option<core::ops::Range<usize>> {
        let offsets = self.chunk_slot_offsets.as_slice();
        let Ok(start) = usize::try_from(*offsets.get(idx)?) else {
            return None;
        };
        let Ok(end) = usize::try_from(*offsets.get(idx.checked_add(1)?)?) else {
            return None;
        };
        (start <= end && end <= self.chunk_slots.len()).then_some(start..end)
    }

    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        let VerifiedStreamHeader {
            chunks,
            slots,
            chunk_slot_offsets,
            chunk_slots,
            ..
        } = self;
        let grant = Erased::new(alloc.alloc());
        let _g1 = LinearGuard::new(chunk_slots, |v| v.drop_with(grant.handle()));
        let _g2 = LinearGuard::new(chunk_slot_offsets, |v| v.drop_with(grant.handle()));
        let _g3 = LinearGuard::new(slots, |v| v.drop_with(grant.handle()));
        chunks.drop_with(grant.handle());
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for VerifiedStreamHeader<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

/// Cursor helper for bounds-checked little-endian wire decoding (zero `unsafe`, zero `as`).
struct WireCursor<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> WireCursor<'a> {
    #[inline]
    const fn new(bytes: &'a [u8]) -> WireCursor<'a> {
        WireCursor { bytes, pos: 0 }
    }

    #[inline]
    fn take_slice(&mut self, len: usize) -> Result<&'a [u8], StreamExecError> {
        let end = self.pos.checked_add(len).ok_or(StreamExecError::InvalidHeaderLength {
            actual: self.bytes.len(),
            expected_min: usize::MAX,
        })?;
        let slice = self.bytes.get(self.pos..end).ok_or(StreamExecError::InvalidHeaderLength {
            actual: self.bytes.len(),
            expected_min: end,
        })?;
        self.pos = end;
        Ok(slice)
    }

    #[inline]
    fn read_array<const N: usize>(&mut self) -> Result<[u8; N], StreamExecError> {
        let mut out = [0; N];
        out.copy_from_slice(self.take_slice(N)?);
        Ok(out)
    }
}

/// Rule-74 verify-once validator for raw `BZST01` header bytes.
///
/// Validates magic, version, GitHub Actions OIDC SLSA attestation flag + digest, `.blzcap`
/// capability manifest digest, monotonic non-overlapping byte ranges, monotonic priority tiers,
/// sorted unique slot table, and canonical BLAKE3 Merkle root BEFORE returning
/// [`VerifiedStreamHeader`].
pub fn verify_stream_header<'id, A: Allocator>(
    header_bytes: &[u8],
    expected_attestation_ok: bool,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<VerifiedStreamHeader<'id>, StreamExecError> {
    let brand = alloc.brand();
    let erased = Erased::new(alloc.alloc());
    with alloc = erased.handle() {
        verify_stream_header_inner(header_bytes, expected_attestation_ok, StreamExecPlant::None, brand)
    }
}

#[cfg(test)]
pub(crate) fn verify_stream_header_planted<'id, A: Allocator>(
    header_bytes: &[u8],
    expected_attestation_ok: bool,
    plant: StreamExecPlant,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<VerifiedStreamHeader<'id>, StreamExecError> {
    let brand = alloc.brand();
    let erased = Erased::new(alloc.alloc());
    with alloc = erased.handle() {
        verify_stream_header_inner(header_bytes, expected_attestation_ok, plant, brand)
    }
}

fn verify_stream_header_inner<'id>(
    header_bytes: &[u8],
    expected_attestation_ok: bool,
    plant: StreamExecPlant,
    _brand: Brand<'id>,
) -> Result<VerifiedStreamHeader<'id>, StreamExecError> using alloc: Alloc<'_> {
    if header_bytes.len() < HEADER_FIXED_SIZE {
        return Err(StreamExecError::InvalidHeaderLength {
            actual: header_bytes.len(),
            expected_min: HEADER_FIXED_SIZE,
        });
    }
    let mut cur = WireCursor::new(header_bytes);
    let magic = cur.take_slice(6)?;
    if magic != STREAM_MAGIC {
        return Err(StreamExecError::InvalidMagic);
    }
    let version = u16::from_le_bytes(cur.read_array()?);
    if version != STREAM_VERSION {
        return Err(StreamExecError::UnsupportedVersion {
            found: version,
            expected: STREAM_VERSION,
        });
    }
    let flags = u8::from_le_bytes(cur.read_array()?);
    let rsv0 = u8::from_le_bytes(cur.read_array()?);
    let rsv1 = u8::from_le_bytes(cur.read_array()?);
    let rsv2 = u8::from_le_bytes(cur.read_array()?);
    if (flags & !FLAG_ATTESTATION_VERIFIED) != 0 || rsv0 != 0 || rsv1 != 0 || rsv2 != 0 {
        return Err(StreamExecError::NonZeroReservedHeaderBytes);
    }
    let header_attestation_flag = (flags & FLAG_ATTESTATION_VERIFIED) != 0;

    let cap_manifest_digest = cur.read_array::<32>()?;
    let attestation_digest = cur.read_array::<32>()?;
    let merkle_root = cur.read_array::<32>()?;
    let total_bytes = u64::from_le_bytes(cur.read_array()?);
    let startup_bytes = u64::from_le_bytes(cur.read_array()?);
    let chunk_count = u32::from_le_bytes(cur.read_array()?);
    let slot_count = u32::from_le_bytes(cur.read_array()?);
    let pkg_len = usize::from(u16::from_le_bytes(cur.read_array()?));
    let bin_len = usize::from(u16::from_le_bytes(cur.read_array()?));
    let target_len = usize::from(u16::from_le_bytes(cur.read_array()?));
    let rsv3 = u16::from_le_bytes(cur.read_array()?);
    if rsv3 != 0 {
        return Err(StreamExecError::NonZeroReservedHeaderBytes);
    }

    if plant != StreamExecPlant::SkipHeaderAttestationCheck {
        if !expected_attestation_ok || !header_attestation_flag {
            return Err(StreamExecError::SecurityRefusal(
                SecurityFailure::AttestationNotVerified,
            ));
        }
        if is_zero_32(&attestation_digest) {
            return Err(StreamExecError::SecurityRefusal(
                SecurityFailure::ZeroAttestationDigest,
            ));
        }
    }
    if is_zero_32(&cap_manifest_digest) {
        return Err(StreamExecError::SecurityRefusal(
            SecurityFailure::ZeroCapabilityManifestDigest,
        ));
    }

    if chunk_count == 0 || slot_count == 0 {
        return Err(StreamExecError::EmptyBundle);
    }
    if chunk_count > MAX_CHUNKS {
        let count_usize = usize::try_from(chunk_count).unwrap_or(usize::MAX);
        return Err(StreamExecError::TooManyChunks { count: count_usize, max: MAX_CHUNKS });
    }
    if slot_count > MAX_SLOTS {
        let count_usize = usize::try_from(slot_count).unwrap_or(usize::MAX);
        return Err(StreamExecError::TooManySlots { count: count_usize, max: MAX_SLOTS });
    }

    // InvalidIdentifier covers malformed UTF-8 and invalid spelling alike.
    // The public protocol error carries neither bytes nor a UTF-8 offset.
    let identifier = |bytes: &[u8]| {
        let raw = core::str::from_utf8(bytes).map_err(|_utf8| StreamExecError::InvalidIdentifier)?;
        store_ident(raw)
    };
    let package = identifier(cur.take_slice(pkg_len)?)?;
    let bin = identifier(cur.take_slice(bin_len)?)?;
    let target = identifier(cur.take_slice(target_len)?)?;

    let chunk_count_usize =
        usize::try_from(chunk_count).map_err(StreamExecError::header_overflow)?;
    let slot_count_usize =
        usize::try_from(slot_count).map_err(StreamExecError::header_overflow)?;
    let expected = chunk_count_usize.checked_mul(CHUNK_DESC_WIRE_SIZE)
        .and_then(|n| n.checked_add(cur.pos))
        .and_then(|n| slot_count_usize.checked_mul(SLOT_MAP_WIRE_SIZE)?.checked_add(n))
        .ok_or(StreamExecError::InvalidHeader)?;
    if header_bytes.len() < expected {
        return Err(StreamExecError::InvalidHeaderLength {
            actual: header_bytes.len(),
            expected_min: expected,
        });
    }
    if header_bytes.len() > expected {
        return Err(StreamExecError::TrailingHeaderBytes { extra: header_bytes.len() - expected });
    }

    let mut chunks = LinearGuard::new(
        CapVec::try_with_capacity(chunk_count_usize)
            .map_err(StreamExecError::allocation)?,
        move |v: CapVec<ChunkDesc>| v.drop_with(alloc),
    );
    let mut prev_end = 0u64;
    let mut prev_priority = ChunkPriority::StartupSpine;
    let mut computed_startup = 0u64;
    let mut startup_chunk_count = 0u32;

    for expected_id in 0..chunk_count {
        let chunk_id = u32::from_le_bytes(cur.read_array()?);
        if chunk_id != expected_id {
            return Err(StreamExecError::ChunkIdMismatch {
                expected: expected_id,
                actual: chunk_id,
            });
        }
        let digest = cur.read_array::<32>()?;
        let byte_offset = u64::from_le_bytes(cur.read_array()?);
        let byte_len = u32::from_le_bytes(cur.read_array()?);
        let priority = ChunkPriority::from_u8(u8::from_le_bytes(cur.read_array()?))?;
        let shared_raw = u8::from_le_bytes(cur.read_array()?);
        let shared_dep = match shared_raw {
            0 => false,
            1 => true,
            raw => return Err(StreamExecError::InvalidSharedDepFlag { raw }),
        };
        if byte_len == 0 || byte_len > STREAM_CHUNK_SIZE {
            return Err(StreamExecError::InvalidChunkSize { byte_len, max: STREAM_CHUNK_SIZE });
        }
        if byte_offset != prev_end {
            return Err(StreamExecError::NonMonotonicChunkRange { chunk_id });
        }
        let next_end = byte_offset
            .checked_add(u64::from(byte_len))
            .ok_or(StreamExecError::NonMonotonicChunkRange { chunk_id })?;
        if next_end > total_bytes {
            return Err(StreamExecError::NonMonotonicChunkRange { chunk_id });
        }
        if expected_id > 0 && priority < prev_priority {
            return Err(StreamExecError::NonMonotonicPriority { chunk_id });
        }
        if priority == ChunkPriority::StartupSpine {
            computed_startup = computed_startup
                .checked_add(u64::from(byte_len))
                .ok_or(StreamExecError::StartupBytesMismatch {
                    header_startup: startup_bytes,
                    computed_startup: u64::MAX,
                })?;
            startup_chunk_count += 1;
        }
        prev_end = next_end;
        prev_priority = priority;
        chunks
            .try_push(
                ChunkDesc { chunk_id, digest, byte_offset, byte_len, priority, shared_dep },
            )
            .map_err(StreamExecError::push_refused)?;
    }

    if prev_end != total_bytes {
        return Err(StreamExecError::TotalBytesMismatch {
            header_total: total_bytes,
            computed_total: prev_end,
        });
    }
    if computed_startup != startup_bytes {
        return Err(StreamExecError::StartupBytesMismatch {
            header_startup: startup_bytes,
            computed_startup,
        });
    }

    let mut slots = LinearGuard::new(
        CapVec::try_with_capacity(slot_count_usize)
            .map_err(StreamExecError::allocation)?,
        move |v: CapVec<SlotChunkMap>| v.drop_with(alloc),
    );
    let mut per_chunk_counts = LinearGuard::new(
        CapVec::try_from_elem(0u32, chunk_count_usize)
            .map_err(StreamExecError::allocation)?,
        move |v: CapVec<u32>| v.drop_with(alloc),
    );

    let mut prev_slot_id: Option<u32> = None;
    for _ in 0..slot_count {
        let slot_id = u32::from_le_bytes(cur.read_array()?);
        let chunk_id = u32::from_le_bytes(cur.read_array()?);
        if let Some(prev) = prev_slot_id {
            if slot_id == prev {
                return Err(StreamExecError::DuplicateSlotId { slot_id });
            }
            if slot_id < prev {
                return Err(StreamExecError::SlotOutOfOrder { slot_id });
            }
        }
        if chunk_id >= chunk_count {
            return Err(StreamExecError::ChunkIndexOutOfBounds { chunk_id, chunk_count });
        }
        let cidx = usize::try_from(chunk_id)
            .map_err(|_overflow| StreamExecError::ChunkIndexOutOfBounds { chunk_id, chunk_count })?;
        let count = per_chunk_counts.as_mut_slice().get_mut(cidx)
            .ok_or(StreamExecError::ChunkIndexOutOfBounds { chunk_id, chunk_count })?;
        *count = count
            .checked_add(1)
            .ok_or(StreamExecError::TooManySlots { count: slot_count_usize, max: MAX_SLOTS })?;
        prev_slot_id = Some(slot_id);
        slots
            .try_push(SlotChunkMap { slot_id, chunk_id })
            .map_err(StreamExecError::push_refused)?;
    }

    // Recompute canonical BLAKE3 Merkle root and verify in constant time.
    let computed_root = compute_merkle_root(chunks.as_slice())?;
    if !ct_eq_32(&computed_root, &merkle_root) {
        return Err(StreamExecError::SecurityRefusal(
            SecurityFailure::HeaderMerkleRootMismatch,
        ));
    }

    // Build zero-alloc CSR chunk -> slots table once during header verification.
    let mut chunk_slot_offsets = LinearGuard::new(
        CapVec::try_with_capacity(chunk_count_usize + 1)
            .map_err(StreamExecError::allocation)?,
        move |v: CapVec<u32>| v.drop_with(alloc),
    );
    let mut cursor_sum = 0u32;
    chunk_slot_offsets
        .try_push(0)
        .map_err(StreamExecError::push_refused)?;
    for &cnt in per_chunk_counts.as_slice() {
        cursor_sum = cursor_sum
            .checked_add(cnt)
            .ok_or(StreamExecError::TooManySlots { count: slot_count_usize, max: MAX_SLOTS })?;
        chunk_slot_offsets
            .try_push(cursor_sum)
            .map_err(StreamExecError::push_refused)?;
    }

    let mut write_cursors = LinearGuard::new(
        CapVec::try_from_slice(chunk_slot_offsets.as_slice().get(..chunk_count_usize)
            .ok_or(StreamExecError::InvalidHeader)?)
            .map_err(StreamExecError::allocation)?,
        move |v: CapVec<u32>| v.drop_with(alloc),
    );
    let mut chunk_slots = LinearGuard::new(
        CapVec::try_from_elem(0u32, slot_count_usize)
            .map_err(StreamExecError::allocation)?,
        move |v: CapVec<u32>| v.drop_with(alloc),
    );
    for sm in slots.as_slice() {
        let cidx = usize::try_from(sm.chunk_id)
            .map_err(|_overflow| StreamExecError::ChunkIndexOutOfBounds {
                chunk_id: sm.chunk_id,
                chunk_count,
            })?;
        let cursor = write_cursors.as_mut_slice().get_mut(cidx)
            .ok_or(StreamExecError::InvalidHeader)?;
        let dst = usize::try_from(*cursor).map_err(StreamExecError::header_overflow)?;
        *chunk_slots.as_mut_slice().get_mut(dst).ok_or(StreamExecError::InvalidHeader)? = sm.slot_id;
        *cursor = cursor.checked_add(1).ok_or(StreamExecError::InvalidHeader)?;
    }

    Ok(VerifiedStreamHeader {
        _brand: PhantomData,
        package,
        bin,
        target,
        cap_manifest_digest,
        attestation_digest,
        merkle_root,
        total_bytes,
        startup_bytes,
        startup_chunk_count,
        chunks: LinearGuard::dismiss(chunks),
        slots: LinearGuard::dismiss(slots),
        chunk_slot_offsets: LinearGuard::dismiss(chunk_slot_offsets),
        chunk_slots: LinearGuard::dismiss(chunk_slots),
    })
}

/// Emit swarm and machine actions directly into the caller's output queue.
pub trait ActionSink<'id, A: Allocator> {
    fn emit(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        action: StreamAction,
    ) -> Result<(), StreamExecError>;
}

impl<'id, A: Allocator> ActionSink<'id, A> for CapVec<StreamAction> {
    fn emit(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        action: StreamAction,
    ) -> Result<(), StreamExecError> {
        let erased = Erased::new(alloc.alloc());
        with alloc = erased.handle() {
            self.try_push(action).map_err(StreamExecError::push_refused)
        }
    }
}

impl<'id, A: Allocator, T: ActionSink<'id, A>, F: FnOnce(T)> ActionSink<'id, A>
    for LinearGuard<T, F>
{
    fn emit(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        action: StreamAction,
    ) -> Result<(), StreamExecError> {
        (**self).emit(alloc, action)
    }
}

/// Named return value of [`StreamExecMachine::start`] (rule 73: no anonymous tuples).
#[blaze::linear]
pub struct StartOutcome<'id> {
    pub machine: StreamExecMachine<'id>,
    pub actions: CapVec<StreamAction>,
    pub launch_mode: LaunchMode,
}

impl<'id> StartOutcome<'id> {
    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        let StartOutcome { machine, actions, .. } = self;
        let grant = Erased::new(alloc.alloc());
        let _g = LinearGuard::new(actions, |v| v.drop_with(grant.handle()));
        machine.free(alloc);
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for StartOutcome<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

/// Sans-IO Rule-74 verify-once streaming execution state machine.
///
/// Consumes a [`VerifiedStreamHeader`], marks content-addressed local `~/.blaze/store` hits
/// immediately (0 network bytes on 2nd run -> `DirectMmap`), streams missing chunks in
/// `StartupSpine -> HotCore -> ColdTail` order, verifies each arriving chunk's BLAKE3 digest and
/// any supplied [`MerkleProof`] once before mapping, emits [`StreamAction::LaunchMainNow`] the instant all
/// `StartupSpine` chunks are verified & mapped, and handles deduplicated lazy-slot cold
/// preemption via [`StreamAction::PriorityRangeFetch`].
#[blaze::linear]
pub struct StreamExecMachine<'id> {
    header: VerifiedStreamHeader<'id>,
    chunk_states: CapVec<ChunkState>,
    // One bit per slot in chunk order, allocated on the first lazy fault.
    parked_slots: CapVec<u32>,
    parked_count: usize,
    startup_remaining: u32,
    total_remaining: u32,
    launched: bool,
    halted: bool,
    bytes_downloaded: u64,
    bytes_from_local_store: u64,
    verified_checks: u64,
    plant: StreamExecPlant,
}

impl<'id> StreamExecMachine<'id> {
    /// Starts streaming execution from a Rule-74 [`VerifiedStreamHeader`] and local store probe.
    pub fn start<A: Allocator>(
        verified_header: VerifiedStreamHeader<'id>,
        local_store_has_chunk: impl FnMut(&[u8; 32]) -> bool,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<StartOutcome<'id>, StreamExecError> {
        Self::start_inner(verified_header, local_store_has_chunk, StreamExecPlant::None, alloc)
    }

    #[cfg(test)]
    pub(crate) fn start_planted<A: Allocator>(
        verified_header: VerifiedStreamHeader<'id>,
        local_store_has_chunk: impl FnMut(&[u8; 32]) -> bool,
        plant: StreamExecPlant,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<StartOutcome<'id>, StreamExecError> {
        Self::start_inner(verified_header, local_store_has_chunk, plant, alloc)
    }

    fn start_inner<A: Allocator>(
        verified_header: VerifiedStreamHeader<'id>,
        local_store_has_chunk: impl FnMut(&[u8; 32]) -> bool,
        plant: StreamExecPlant,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<StartOutcome<'id>, StreamExecError> {
        let erased = Erased::new(alloc.alloc());
        let mut actions = LinearGuard::new(CapVec::new(), |v| v.drop_with(erased.handle()));
        let (machine, launch_mode) = Self::start_into(
            verified_header, local_store_has_chunk, plant, &mut actions, alloc,
        )?;
        Ok(StartOutcome { machine, actions: LinearGuard::dismiss(actions), launch_mode })
    }

    pub(crate) fn start_into<A: Allocator>(
        verified_header: VerifiedStreamHeader<'id>,
        mut local_store_has_chunk: impl FnMut(&[u8; 32]) -> bool,
        plant: StreamExecPlant,
        actions: &mut impl ActionSink<'id, A>,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<(Self, LaunchMode), StreamExecError> {
        let header_guard = LinearGuard::new(verified_header, move |h| h.free(alloc));
        let chunk_count = header_guard.chunks().len();
        let erased = Erased::new(alloc.alloc());
        let mut chunk_states = LinearGuard::new(
            with alloc = erased.handle() { CapVec::try_from_elem(ChunkState::Missing, chunk_count) }
                .map_err(StreamExecError::allocation)?,
            |v| v.drop_with(erased.handle()),
        );

        let mut startup_remaining = header_guard.startup_chunk_count();
        let mut total_remaining = header_guard.chunk_count();
        let mut bytes_from_local_store = 0u64;

        // 1. Mark every locally cached content-addressed chunk ready immediately (0 bytes fetched).
        for (desc, state) in header_guard.chunks().iter().zip(chunk_states.as_mut_slice()) {
            if local_store_has_chunk(&desc.digest) {
                *state = ChunkState::VerifiedAndMapped;
                bytes_from_local_store = bytes_from_local_store
                    .checked_add(u64::from(desc.byte_len))
                    .ok_or(StreamExecError::AllocFailure)?;
                total_remaining -= 1;
                if desc.priority == ChunkPriority::StartupSpine {
                    startup_remaining -= 1;
                }
                let slot_count = u32::try_from(header_guard.slots_for_chunk(desc.chunk_id).len())
                    .unwrap_or(u32::MAX);
                actions
                    .emit(
                        alloc,
                        StreamAction::MapChunkAndPatchSlots {
                            chunk_id: desc.chunk_id,
                            slot_count,
                            from_local_store: true,
                        },
                    )?;
            }
        }

        // 2. Emit sequential stream requests for contiguous runs of missing chunks in priority order.
        let mut run_start_chunk: Option<u32> = None;
        let mut run_offset = 0u64;
        let mut run_end = 0u64;
        for (desc, &state) in header_guard.chunks().iter().zip(chunk_states.as_slice()) {
            if state == ChunkState::Missing {
                match run_start_chunk {
                    None => {
                        run_start_chunk = Some(desc.chunk_id);
                        run_offset = desc.byte_offset;
                        run_end = desc.byte_offset + u64::from(desc.byte_len);
                    }
                    Some(start_id) => {
                        if desc.byte_offset == run_end {
                            run_end += u64::from(desc.byte_len);
                        } else {
                            actions
                                .emit(
                                    alloc,
                                    StreamAction::StartSequentialStream {
                                        from_chunk: start_id,
                                        byte_range: ByteRange {
                                            offset: run_offset,
                                            len: run_end - run_offset,
                                        },
                                    },
                                )?;
                            run_start_chunk = Some(desc.chunk_id);
                            run_offset = desc.byte_offset;
                            run_end = desc.byte_offset + u64::from(desc.byte_len);
                        }
                    }
                }
            } else if let Some(start_id) = run_start_chunk.take() {
                actions
                    .emit(
                        alloc,
                        StreamAction::StartSequentialStream {
                            from_chunk: start_id,
                            byte_range: ByteRange {
                                offset: run_offset,
                                len: run_end - run_offset,
                            },
                        },
                    )?;
            }
        }
        if let Some(start_id) = run_start_chunk {
            actions
                .emit(
                    alloc,
                    StreamAction::StartSequentialStream {
                        from_chunk: start_id,
                        byte_range: ByteRange { offset: run_offset, len: run_end - run_offset },
                    },
                )?;
        }

        // 3. Determine immediate launch mode.
        let launch_mode = if total_remaining == 0 {
            LaunchMode::DirectMmap
        } else if startup_remaining == 0 {
            LaunchMode::InstantStartupBackgroundStream
        } else {
            LaunchMode::StreamingStartup
        };

        let mut launched = false;
        if startup_remaining == 0 || plant == StreamExecPlant::LaunchBeforeStartupSpineComplete {
            launched = true;
            actions
                .emit(alloc, StreamAction::LaunchMainNow { launch_mode })?;
        }

        let machine = StreamExecMachine {
            header: LinearGuard::dismiss(header_guard),
            chunk_states: LinearGuard::dismiss(chunk_states),
            parked_slots: CapVec::new(),
            parked_count: 0,
            startup_remaining,
            total_remaining,
            launched,
            halted: false,
            bytes_downloaded: 0,
            bytes_from_local_store,
            verified_checks: 0,
            plant,
        };
        Ok((machine, launch_mode))
    }

    /// The verified header binds every digest to the root. Pass `None` for payload-only
    /// transfers, or the external proof when the wire protocol includes one.
    /// Sink failure halts the machine. Discard any partial batch and abort the stream.
    pub fn on_chunk_received<'proof, A: Allocator>(
        &mut self,
        chunk_id: u32,
        bytes: &[u8],
        merkle_proof: impl Into<Option<&'proof MerkleProof>>,
        out_actions: &mut impl ActionSink<'id, A>,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<(), StreamExecError> {
        if self.halted {
            return Err(StreamExecError::MachineHalted);
        }
        let chunk_count = self.header.chunk_count();
        let Some(desc) = self.header.chunk(chunk_id).copied() else {
            self.halted = true;
            return Err(StreamExecError::UnknownChunkId { chunk_id, chunk_count });
        };
        // Rule 74 (verify-once): already mapped chunks (local cache or completed Range preemption)
        // are immutable; ignore late duplicate deliveries without re-verifying or remapping.
        if self.chunk_state(chunk_id).ok_or(StreamExecError::InvalidHeader)? == ChunkState::VerifiedAndMapped {
            return Ok(());
        }

        let receipt = if self.plant == StreamExecPlant::SkipMerkleProofCheck {
            VerifiedChunk(desc)
        } else {
            VerifiedChunk::check(&self.header, desc, bytes, merkle_proof.into()).map_err(|reason| {
                self.halted = true;
                StreamExecError::SecurityRefusal(crate::p2p_swarm::security_failure_for(
                    chunk_id, desc.byte_len, bytes.len(), reason,
                ))
            })?
        };
        self.on_verified_chunk(receipt, out_actions, alloc)
    }

    pub(crate) fn on_verified_chunk<A: Allocator>(
        &mut self,
        VerifiedChunk(desc): VerifiedChunk,
        out_actions: &mut impl ActionSink<'id, A>,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<(), StreamExecError> {
        if self.halted {
            return Err(StreamExecError::MachineHalted);
        }
        let chunk_id = desc.chunk_id;
        if self.header.chunk(chunk_id) != Some(&desc) {
            self.halted = true;
            return Err(StreamExecError::SecurityRefusal(SecurityFailure::ChunkDigestMismatch { chunk_id }));
        }
        let idx = usize::try_from(chunk_id).map_err(|_overflow| StreamExecError::UnknownChunkId {
            chunk_id, chunk_count: self.header.chunk_count(),
        })?;
        let state = self.chunk_states.as_mut_slice().get_mut(idx).ok_or(StreamExecError::InvalidHeader)?;
        if *state == ChunkState::VerifiedAndMapped {
            return Ok(());
        }
        let bytes_downloaded = self
            .bytes_downloaded
            .checked_add(u64::from(desc.byte_len))
            .ok_or(StreamExecError::AllocFailure)?;
        let startup_remaining = self.startup_remaining
            - u32::from(desc.priority == ChunkPriority::StartupSpine);
        let launch = !self.launched
            && (startup_remaining == 0
                || self.plant == StreamExecPlant::LaunchBeforeStartupSpineComplete);

        let range = self.header.slot_range(idx).ok_or(StreamExecError::InvalidHeader)?;
        let slot_count = u32::try_from(range.len()).map_err(StreamExecError::header_overflow)?;
        let mut woken = 0usize;
        if *state == ChunkState::RangeInFlight {
            // Each chunk is mapped once, so the total work is bounded by MAX_SLOTS.
            for pos in range {
                let word = self.parked_slots.as_slice().get(pos / 32).ok_or(StreamExecError::InvalidHeader)?;
                if *word & (1u32 << (pos % 32)) != 0 {
                    woken += 1;
                }
            }
        }
        let parked_count = u32::try_from(woken).map_err(StreamExecError::header_overflow)?;

        // An arbitrary sink can accept a prefix and then fail. Never replay that
        // prefix or publish completion until the whole batch has been accepted.
        self.halted = true;
        out_actions
            .emit(
                alloc,
                StreamAction::MapChunkAndPatchSlots {
                    chunk_id,
                    slot_count,
                    from_local_store: false,
                },
            )?;

        if parked_count > 0 {
            out_actions
                .emit(
                    alloc,
                    StreamAction::WakeParkedSlots { chunk_id, parked_count },
                )?;
        }

        // Launch main() the exact millisecond every StartupSpine chunk is verified & mapped.
        if launch {
            out_actions
                .emit(
                    alloc,
                    StreamAction::LaunchMainNow { launch_mode: LaunchMode::StreamingStartup },
                )?;
        }

        self.verified_checks += 1;
        *state = ChunkState::VerifiedAndMapped;
        self.bytes_downloaded = bytes_downloaded;
        self.total_remaining -= 1;
        self.startup_remaining = startup_remaining;
        self.parked_count -= woken;
        self.launched |= launch;
        self.halted = false;
        Ok(())
    }

    /// Handles a lazy-slot fault from `blaze-launch-rt`, emitting a deduplicated
    /// [`StreamAction::PriorityRangeFetch`] if the owning chunk is not yet mapped or in flight.
    pub fn on_lazy_slot_fault<A: Allocator>(
        &mut self,
        slot_id: u32,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<FaultResolution, StreamExecError> {
        if self.halted {
            return Err(StreamExecError::MachineHalted);
        }
        let Some(chunk_id) = self.header.chunk_for_slot(slot_id) else {
            return Err(StreamExecError::UnknownSlotId { slot_id });
        };
        let chunk_count = self.header.chunk_count();
        let idx = usize::try_from(chunk_id)
            .map_err(|_overflow| StreamExecError::UnknownChunkId { chunk_id, chunk_count })?;
        match self.chunk_states.as_slice().get(idx).copied().ok_or(StreamExecError::InvalidHeader)? {
            ChunkState::VerifiedAndMapped => Ok(FaultResolution::AlreadyMapped { chunk_id }),
            ChunkState::RangeInFlight => {
                let erased = Erased::new(alloc.alloc());
                with alloc = erased.handle() {
                    self.park_slot_unique(idx, slot_id)?;
                }
                Ok(FaultResolution::ParkedWaitingInFlight { chunk_id })
            }
            ChunkState::Missing => {
                let Some(desc) = self.header.chunk(chunk_id).copied() else {
                    return Err(StreamExecError::UnknownChunkId { chunk_id, chunk_count });
                };
                let erased = Erased::new(alloc.alloc());
                with alloc = erased.handle() {
                    self.park_slot_unique(idx, slot_id)?;
                }
                *self.chunk_states.as_mut_slice().get_mut(idx).ok_or(StreamExecError::InvalidHeader)? =
                    ChunkState::RangeInFlight;
                Ok(FaultResolution::PreemptAndPark {
                    action: StreamAction::PriorityRangeFetch {
                        chunk_id,
                        byte_offset: desc.byte_offset,
                        byte_len: desc.byte_len,
                    },
                })
            }
        }
    }

    fn park_slot_unique(&mut self, idx: usize, slot_id: u32) -> Result<(), StreamExecError>
        using alloc: Alloc<'_>
    {
        // Header construction groups the sorted slot IDs without reordering
        // within a chunk. Mapped chunks never park again, so bits need no reset.
        let range = self.header.slot_range(idx).ok_or(StreamExecError::InvalidHeader)?;
        let start = range.start;
        let slots = self.header.chunk_slots.as_slice();
        let relative = slots.get(range).ok_or(StreamExecError::InvalidHeader)?.binary_search(&slot_id)
            .map_err(|_insertion_point| StreamExecError::UnknownSlotId { slot_id })?;
        let pos = start + relative;
        if self.parked_slots.is_empty() {
            let words = slots.len() / 32 + usize::from(slots.len() % 32 != 0);
            self.parked_slots.try_resize(words, 0)
                .map_err(StreamExecError::allocation)?;
        }
        let word = self.parked_slots.as_mut_slice().get_mut(pos / 32).ok_or(StreamExecError::InvalidHeader)?;
        let bit = 1u32 << (pos % 32);
        if *word & bit == 0 {
            *word |= bit;
            self.parked_count += 1;
        }
        Ok(())
    }

    #[inline]
    pub fn header(&self) -> &VerifiedStreamHeader<'id> {
        &self.header
    }

    /// Returns the verified contiguous offset-0 byte range `[0, startup_bytes)` covering all
    /// `StartupSpine` chunks so a single sequential stream launches `main()` in 1 RTT.
    #[inline]
    pub fn startup_spine_byte_range(&self) -> Result<ByteRange, StreamExecError> {
        PgoSpinePlanner::verify_contiguous_offset_zero(&self.header)
    }

    #[inline]
    pub fn slots_for_chunk(&self, chunk_id: u32) -> &[u32] {
        self.header.slots_for_chunk(chunk_id)
    }

    #[inline]
    pub fn chunk_state(&self, chunk_id: u32) -> Option<ChunkState> {
        let idx = usize::try_from(chunk_id).ok()?;
        self.chunk_states.as_slice().get(idx).copied()
    }

    #[inline]
    pub const fn is_launched(&self) -> bool {
        self.launched
    }

    #[inline]
    pub const fn is_halted(&self) -> bool {
        self.halted
    }

    #[inline]
    pub const fn is_complete(&self) -> bool {
        self.total_remaining == 0
    }

    #[inline]
    pub const fn startup_remaining(&self) -> u32 {
        self.startup_remaining
    }

    #[inline]
    pub const fn total_remaining(&self) -> u32 {
        self.total_remaining
    }

    #[inline]
    pub const fn bytes_downloaded(&self) -> u64 {
        self.bytes_downloaded
    }

    #[inline]
    pub const fn bytes_from_local_store(&self) -> u64 {
        self.bytes_from_local_store
    }

    #[inline]
    pub const fn verified_checks(&self) -> u64 {
        self.verified_checks
    }

    #[inline]
    pub fn parked_slot_count(&self) -> usize {
        self.parked_count
    }

    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        let StreamExecMachine { header, chunk_states, parked_slots, .. } = self;
        let grant = Erased::new(alloc.alloc());
        let _g1 = LinearGuard::new(parked_slots, |v| v.drop_with(grant.handle()));
        let _g2 = LinearGuard::new(chunk_states, |v| v.drop_with(grant.handle()));
        header.free(alloc);
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for StreamExecMachine<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

/// Wire magic identifying a `BZBT01` single-flight framed boot stream (`.bzst01.boot`).
pub const BOOT_STREAM_MAGIC: [u8; 6] = *b"BZBT01";

/// Sentinel `chunk_id` terminating a `BZBT01` framed boot stream.
pub const BOOT_STREAM_EOF_CHUNK_ID: u32 = u32::MAX;

/// Maximum `bzst01.hdr` byte length allowed inside a `BZBT01` boot stream (16 MiB, Rule 18).
pub const MAX_BOOT_HEADER_BYTES: usize = 16 * 1024 * 1024;

/// Maximum GitHub OIDC SLSA attestation JSON byte length inside a `BZBT01` boot stream (512 KiB).
pub const MAX_BOOT_ATTESTATION_BYTES: usize = 512 * 1024;

/// Maximum serialized [`MerkleProof`] byte length (`9 + 32 * MAX_MERKLE_DEPTH`).
pub const MAX_BOOT_PROOF_BYTES: usize = 9 + 32 * MAX_MERKLE_DEPTH;

/// Maximum single chunk payload length inside a `BZBT01` boot stream (16 MiB, Rule 18).
pub const MAX_BOOT_CHUNK_PAYLOAD_BYTES: usize = 16 * 1024 * 1024;

/// Compaction threshold for [`BootStreamDecoder`]'s sliding buffer so streaming stays O(1 chunk).
const BOOT_DECODER_COMPACT_THRESHOLD: usize = 64 * 1024;

// Allow one incomplete preamble plus a read containing an entire chunk frame.
const MAX_BOOT_BUFFER_BYTES: usize = BOOT_DECODER_COMPACT_THRESHOLD
    + 14 + MAX_BOOT_HEADER_BYTES + MAX_BOOT_ATTESTATION_BYTES
    + 12 + MAX_BOOT_PROOF_BYTES + MAX_BOOT_CHUNK_PAYLOAD_BYTES;

/// Encodes a [`MerkleProof`] into canonical little-endian bytes:
/// `leaf_index(u32_le) | leaf_count(u32_le) | depth(u8) | siblings[0..depth]`.
pub fn encode_merkle_proof(
    proof: &MerkleProof,
    out: &mut CapVec<u8>,
) -> Result<u32, StreamExecError> using alloc: Alloc<'_> {
    let depth = proof.depth();
    if depth > MAX_MERKLE_DEPTH {
        return Err(StreamExecError::InvalidHeader);
    }
    let byte_len = 9usize.saturating_add(depth.saturating_mul(32));
    let len_u32 = u32::try_from(byte_len).map_err(StreamExecError::header_overflow)?;
    out.try_extend_from_slice(&proof.leaf_index.to_le_bytes())
        .map_err(StreamExecError::allocation)?;
    out.try_extend_from_slice(&proof.leaf_count.to_le_bytes())
        .map_err(StreamExecError::allocation)?;
    out.try_push(proof.depth)
        .map_err(StreamExecError::push_refused)?;
    for sib in proof.siblings() {
        out.try_extend_from_slice(sib)
            .map_err(StreamExecError::allocation)?;
    }
    Ok(len_u32)
}

/// Decodes canonical [`MerkleProof`] bytes produced by [`encode_merkle_proof`].
pub fn decode_merkle_proof(bytes: &[u8]) -> Result<MerkleProof, StreamExecError> {
    if bytes.len() < 9 || bytes.len() > MAX_BOOT_PROOF_BYTES {
        return Err(StreamExecError::InvalidHeader);
    }
    let mut cur = WireCursor::new(bytes);
    let leaf_index = u32::from_le_bytes(cur.read_array()?);
    let leaf_count = u32::from_le_bytes(cur.read_array()?);
    let [depth_u8] = cur.read_array()?;
    let depth = usize::from(depth_u8);
    if depth > MAX_MERKLE_DEPTH {
        return Err(StreamExecError::InvalidHeader);
    }
    let expected_len = 9usize.saturating_add(depth.saturating_mul(32));
    if bytes.len() != expected_len {
        return Err(StreamExecError::InvalidHeader);
    }
    let mut siblings = [[0u8; 32]; MAX_MERKLE_DEPTH];
    for sibling in siblings.iter_mut().take(depth) {
        *sibling = cur.read_array()?;
    }
    Ok(MerkleProof { leaf_index, leaf_count, depth: depth_u8, siblings })
}

/// Encodes a packed [`StreamBundle`] + optional GitHub OIDC SLSA attestation JSON into a single
/// canonical `BZBT01` framed boot stream (`StartupSpine -> HotCore -> ColdTail -> u32::MAX`)
/// suitable for 0-RTT HTTP/3 streaming (`GET /v1/stream/{owner}/{repo}/{bin}-{target}.bzst01.boot`).
pub fn encode_boot_stream(
    bundle: &StreamBundle<'_>,
    attestation_json: &[u8],
) -> Result<CapVec<u8>, StreamExecError> using alloc: Alloc<'_> {
    let hdr = bundle.header_bytes();
    if hdr.len() > MAX_BOOT_HEADER_BYTES || attestation_json.len() > MAX_BOOT_ATTESTATION_BYTES {
        return Err(StreamExecError::InvalidHeader);
    }
    let hdr_len = u32::try_from(hdr.len()).map_err(StreamExecError::header_overflow)?;
    let att_len =
        u32::try_from(attestation_json.len()).map_err(StreamExecError::header_overflow)?;

    let mut out = LinearGuard::new(
        CapVec::try_with_capacity(
            14usize
                .saturating_add(hdr.len())
                .saturating_add(attestation_json.len())
                .saturating_add(bundle.payload_bytes().len()),
        )
        .map_err(StreamExecError::allocation)?,
        move |v: CapVec<u8>| v.drop_with(alloc),
    );

    push_bytes(&mut out, &BOOT_STREAM_MAGIC)?;
    push_bytes(&mut out, &hdr_len.to_le_bytes())?;
    push_bytes(&mut out, hdr)?;
    push_bytes(&mut out, &att_len.to_le_bytes())?;
    push_bytes(&mut out, attestation_json)?;

    let mut proof_scratch = LinearGuard::new(
        CapVec::try_with_capacity(MAX_BOOT_PROOF_BYTES)
            .map_err(StreamExecError::allocation)?,
        |v| v.drop_with(alloc),
    );

    // `bundle.chunks()` is already canonically ordered StartupSpine -> HotCore -> ColdTail.
    for desc in bundle.chunks() {
        if desc.chunk_id == BOOT_STREAM_EOF_CHUNK_ID {
            return Err(StreamExecError::InvalidHeader);
        }
        let Some(proof) = bundle.proof(desc.chunk_id) else {
            return Err(StreamExecError::InvalidHeader);
        };
        let Some(payload) = bundle.chunk_bytes(desc.chunk_id) else {
            return Err(StreamExecError::InvalidHeader);
        };
        if payload.len() > MAX_BOOT_CHUNK_PAYLOAD_BYTES {
            return Err(StreamExecError::InvalidHeader);
        }
        let payload_len =
            u32::try_from(payload.len()).map_err(StreamExecError::header_overflow)?;

        proof_scratch.clear();
        let proof_len = encode_merkle_proof(proof, &mut proof_scratch)?;

        push_bytes(&mut out, &desc.chunk_id.to_le_bytes())?;
        push_bytes(&mut out, &proof_len.to_le_bytes())?;
        push_bytes(&mut out, proof_scratch.as_slice())?;
        push_bytes(&mut out, &payload_len.to_le_bytes())?;
        push_bytes(&mut out, payload)?;
    }

    push_bytes(&mut out, &BOOT_STREAM_EOF_CHUNK_ID.to_le_bytes())?;

    Ok(LinearGuard::dismiss(out))
}

/// Zero-copy incremental event yielded by [`BootStreamDecoder::next_event`].
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum BootStreamEvent<'a> {
    /// Preamble completed: raw `BZST01` header + GitHub OIDC SLSA attestation JSON ready for
    /// Rule-74 verification BEFORE any chunk is accepted.
    HeaderAndAttestation {
        header_bytes: &'a [u8],
        attestation_json: &'a [u8],
    },
    /// One framed chunk + its [`MerkleProof`] arrived from the stream (ready for immediate
    /// BLAKE3 + Merkle verification and `LaunchMainNow` pipelining!).
    Chunk {
        chunk_id: u32,
        proof: MerkleProof,
        payload: &'a [u8],
    },
    /// Stream reached the canonical `u32::MAX` terminator cleanly.
    EndOfStream,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum BootDecodeStage {
    NeedPreamble,
    NeedHeaderAndAttLen { hdr_len: usize },
    NeedAttestation { hdr_len: usize, att_len: usize },
    NeedFrameChunkId,
    NeedProofLen { chunk_id: u32 },
    NeedProofAndPayloadLen { chunk_id: u32, proof_len: usize },
    NeedPayload { chunk_id: u32, proof: MerkleProof, payload_len: usize },
    Finished,
    Failed,
}

/// Incremental sans-IO `BZBT01` framed boot stream decoder (Rule 100: zero full-buffer barrier!).
///
/// Feed arbitrary network read slices (from 1 byte up to full TCP/QUIC segments) via
/// [`BootStreamDecoder::push_bytes`] and drain ready [`BootStreamEvent`] frames immediately via
/// [`BootStreamDecoder::next_event`].
#[blaze::linear]
pub struct BootStreamDecoder<'id> {
    _brand: PhantomData<Brand<'id>>,
    buf: CompactVec<u8>,
    cursor: usize,
    stage: BootDecodeStage,
}

impl<'id> Default for BootStreamDecoder<'id> {
    #[inline]
    fn default() -> BootStreamDecoder<'id> {
        BootStreamDecoder::new()
    }
}

impl<'id> BootStreamDecoder<'id> {
    /// Creates a fresh incremental `BZBT01` decoder.
    pub fn new() -> BootStreamDecoder<'id> {
        BootStreamDecoder {
            _brand: PhantomData,
            buf: CompactVec::new(),
            cursor: 0,
            stage: BootDecodeStage::NeedPreamble,
        }
    }

    #[inline]
    pub const fn is_finished(&self) -> bool {
        matches!(self.stage, BootDecodeStage::Finished)
    }

    #[inline]
    pub const fn has_failed(&self) -> bool {
        matches!(self.stage, BootDecodeStage::Failed)
    }

    /// Appends arbitrary network bytes into the decoder without waiting for stream EOF.
    pub fn push_bytes<A: Allocator>(
        &mut self,
        incoming: &[u8],
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<(), StreamExecError> {
        if matches!(self.stage, BootDecodeStage::Failed) {
            return Err(StreamExecError::InvalidHeader);
        }
        if incoming.is_empty() {
            return Ok(());
        }
        self.compact_if_needed();
        if matches!(self.stage, BootDecodeStage::Finished)
            || incoming.len() > MAX_BOOT_BUFFER_BYTES.saturating_sub(self.buf.len())
        {
            self.stage = BootDecodeStage::Failed;
            return Err(StreamExecError::InvalidHeader);
        }
        let erased = Erased::new(alloc.alloc());
        with alloc = erased.handle() {
            self.buf
                .try_extend_from_slice(incoming)
                .map_err(StreamExecError::allocation)
        }
    }

    /// Advances the decoder by at most one complete frame, returning `Ok(None)` when more network
    /// bytes are needed (zero-copy slice directly over the decoder's sliding buffer).
    pub fn next_event(&mut self) -> Result<Option<BootStreamEvent<'_>>, StreamExecError> {
        self.compact_if_needed();
        loop {
            let avail = self.buf.len().saturating_sub(self.cursor);
            let mut cur = WireCursor { bytes: self.buf.as_slice(), pos: self.cursor };
            match self.stage {
                BootDecodeStage::Finished => return Ok(None),
                BootDecodeStage::Failed => return Err(StreamExecError::InvalidHeader),
                BootDecodeStage::NeedPreamble => {
                    if avail < 10 {
                        return Ok(None);
                    }
                    if cur.read_array::<6>()? != BOOT_STREAM_MAGIC {
                        self.stage = BootDecodeStage::Failed;
                        return Err(StreamExecError::InvalidHeader);
                    }
                    let hdr_len_u32 = u32::from_le_bytes(cur.read_array()?);
                    let hdr_len = usize::try_from(hdr_len_u32).unwrap_or(usize::MAX);
                    if hdr_len == 0 || hdr_len > MAX_BOOT_HEADER_BYTES {
                        self.stage = BootDecodeStage::Failed;
                        return Err(StreamExecError::InvalidHeader);
                    }
                    self.cursor = cur.pos;
                    self.stage = BootDecodeStage::NeedHeaderAndAttLen { hdr_len };
                }
                BootDecodeStage::NeedHeaderAndAttLen { hdr_len } => {
                    let needed = hdr_len.saturating_add(4);
                    if avail < needed {
                        return Ok(None);
                    }
                    cur.take_slice(hdr_len)?;
                    let att_len_u32 = u32::from_le_bytes(cur.read_array()?);
                    let att_len = usize::try_from(att_len_u32).unwrap_or(usize::MAX);
                    if att_len > MAX_BOOT_ATTESTATION_BYTES {
                        self.stage = BootDecodeStage::Failed;
                        return Err(StreamExecError::InvalidHeader);
                    }
                    self.stage = BootDecodeStage::NeedAttestation { hdr_len, att_len };
                }
                BootDecodeStage::NeedAttestation { hdr_len, att_len } => {
                    let needed = hdr_len.saturating_add(4).saturating_add(att_len);
                    if avail < needed {
                        return Ok(None);
                    }
                    let header_bytes = cur.take_slice(hdr_len)?;
                    cur.take_slice(4)?;
                    let attestation_json = cur.take_slice(att_len)?;
                    self.cursor = cur.pos;
                    self.stage = BootDecodeStage::NeedFrameChunkId;
                    return Ok(Some(BootStreamEvent::HeaderAndAttestation {
                        header_bytes,
                        attestation_json,
                    }));
                }
                BootDecodeStage::NeedFrameChunkId => {
                    if avail < 4 {
                        return Ok(None);
                    }
                    let chunk_id = u32::from_le_bytes(cur.read_array()?);
                    self.cursor = cur.pos;
                    if chunk_id == BOOT_STREAM_EOF_CHUNK_ID {
                        if avail != 4 {
                            self.stage = BootDecodeStage::Failed;
                            return Err(StreamExecError::InvalidHeader);
                        }
                        self.stage = BootDecodeStage::Finished;
                        return Ok(Some(BootStreamEvent::EndOfStream));
                    }
                    self.stage = BootDecodeStage::NeedProofLen { chunk_id };
                }
                BootDecodeStage::NeedProofLen { chunk_id } => {
                    if avail < 4 {
                        return Ok(None);
                    }
                    let proof_len_u32 = u32::from_le_bytes(cur.read_array()?);
                    let proof_len = usize::try_from(proof_len_u32).unwrap_or(usize::MAX);
                    if proof_len < 9 || proof_len > MAX_BOOT_PROOF_BYTES {
                        self.stage = BootDecodeStage::Failed;
                        return Err(StreamExecError::InvalidHeader);
                    }
                    self.cursor = cur.pos;
                    self.stage = BootDecodeStage::NeedProofAndPayloadLen { chunk_id, proof_len };
                }
                BootDecodeStage::NeedProofAndPayloadLen { chunk_id, proof_len } => {
                    let needed = proof_len.saturating_add(4);
                    if avail < needed {
                        return Ok(None);
                    }
                    let proof = match decode_merkle_proof(cur.take_slice(proof_len)?) {
                        Ok(p) => p,
                        Err(e) => {
                            self.stage = BootDecodeStage::Failed;
                            return Err(e);
                        }
                    };
                    let payload_len_u32 = u32::from_le_bytes(cur.read_array()?);
                    let payload_len = usize::try_from(payload_len_u32).unwrap_or(usize::MAX);
                    if payload_len_u32 == 0 || payload_len_u32 > STREAM_CHUNK_SIZE {
                        self.stage = BootDecodeStage::Failed;
                        return Err(StreamExecError::InvalidHeader);
                    }
                    self.cursor = cur.pos;
                    self.stage = BootDecodeStage::NeedPayload { chunk_id, proof, payload_len };
                }
                BootDecodeStage::NeedPayload { chunk_id, proof, payload_len } => {
                    if avail < payload_len {
                        return Ok(None);
                    }
                    let payload = cur.take_slice(payload_len)?;
                    self.cursor = cur.pos;
                    self.stage = BootDecodeStage::NeedFrameChunkId;
                    return Ok(Some(BootStreamEvent::Chunk {
                        chunk_id,
                        proof,
                        payload,
                    }));
                }
            }
        }
    }

    fn compact_if_needed(&mut self) {
        if self.cursor == 0 {
            return;
        }
        let len = self.buf.len();
        if self.cursor >= len {
            self.buf.clear();
            self.cursor = 0;
            return;
        }
        if self.cursor >= BOOT_DECODER_COMPACT_THRESHOLD {
            let rem = len - self.cursor;
            self.buf.as_mut_slice().copy_within(self.cursor..len, 0);
            self.buf.truncate(rem);
            self.cursor = 0;
        }
    }

    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        let grant = Erased::new(alloc.alloc());
        self.buf.drop_with(grant.handle());
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for BootStreamDecoder<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

#[cfg(test)]
mod tests {
    use blaze_own::testing::{Counting, TestHeap};
    use blaze_own::{BrandedAlloc, FixedVec, LinearGuard};
    use blaze_sim::{Broke, Config, Tape};

    use super::*;

    const TEST_TARGET: &str = "aarch64-apple-darwin";

    fn oracle(msg: &str) -> Broke {
        Broke::Oracle(msg.into())
    }

    fn must_ok<#[blaze::linear] T, E>(res: Result<T, E>, msg: &str) -> T {
        match res {
            Ok(v) => v,
            Err(_) => panic!("{msg}"),
        }
    }

    fn must_err<#[blaze::linear] T, E>(res: Result<T, E>, msg: &str) -> E {
        match res {
            Ok(_) => panic!("{msg}"),
            Err(e) => e,
        }
    }

    fn cap_digest(tag: u8) -> [u8; 32] {
        blaze_ids::b3::hash(&[b'C', b'A', b'P', tag])
    }

    fn att_digest(tag: u8) -> [u8; 32] {
        blaze_ids::b3::hash(&[b'A', b'T', b'T', tag])
    }

    #[derive(Clone, Copy)]
    struct SlotBytes {
        buf: [u8; 128],
        len: usize,
    }

    impl SlotBytes {
        const EMPTY: SlotBytes = SlotBytes { buf: [0u8; 128], len: 0 };

        fn as_slice(&self) -> &[u8] {
            &self.buf[..self.len]
        }
    }

    fn make_slot_bytes(seed_tag: u8, slot_id: u32, len: usize) -> SlotBytes {
        let mut buf = [0u8; 128];
        let h = blaze_ids::b3::hash(&[
            seed_tag,
            slot_id.to_le_bytes()[0],
            slot_id.to_le_bytes()[1],
            slot_id.to_le_bytes()[2],
            slot_id.to_le_bytes()[3],
        ]);
        let mut i = 0usize;
        while i < len {
            buf[i] = h[i % 32] ^ u8::try_from(i & 0xff).unwrap_or(0);
            i += 1;
        }
        SlotBytes { buf, len }
    }

    #[test]
    fn stream_exec_bzst01_startup_spine_priority_ordering() {
        let counting = Counting::new(TestHeap);
        BrandedAlloc::scope(&counting, |alloc| {
            // 9 slots: 2 StartupSpine, 3 HotCore (out-of-order PGO weights), 4 ColdTail.
            let b0 = make_slot_bytes(1, 10, 64);
            let b1 = make_slot_bytes(1, 20, 64);
            let b2 = make_slot_bytes(1, 30, 64);
            let b3 = make_slot_bytes(1, 40, 64);
            let b4 = make_slot_bytes(1, 50, 64);
            let b5 = make_slot_bytes(1, 60, 64);
            let b6 = make_slot_bytes(1, 70, 64);
            let b7 = make_slot_bytes(1, 80, 64);
            let b8 = make_slot_bytes(1, 90, 64);

            let slots = [
                SlotPayload { slot_id: 90, bytes: b8.as_slice(), shared_dep: false },
                SlotPayload { slot_id: 30, bytes: b2.as_slice(), shared_dep: false },
                SlotPayload { slot_id: 50, bytes: b4.as_slice(), shared_dep: false },
                SlotPayload { slot_id: 10, bytes: b0.as_slice(), shared_dep: false },
                SlotPayload { slot_id: 70, bytes: b6.as_slice(), shared_dep: false },
                SlotPayload { slot_id: 40, bytes: b3.as_slice(), shared_dep: false },
                SlotPayload { slot_id: 20, bytes: b1.as_slice(), shared_dep: false },
                SlotPayload { slot_id: 60, bytes: b5.as_slice(), shared_dep: false },
                SlotPayload { slot_id: 80, bytes: b7.as_slice(), shared_dep: false },
            ];
            let startup_list = [20u32, 10u32];
            let pgo_weights = [
                PgoSlotWeight { slot_id: 30, weight: 50 },
                PgoSlotWeight { slot_id: 40, weight: 900 },
                PgoSlotWeight { slot_id: 50, weight: 250 },
            ];

            let bundle1 = LinearGuard::new(
                must_ok(
                    pack_stream_bundle_with_chunk_size(
                        "pkg-alpha",
                        "alpha-cli",
                        TEST_TARGET,
                        &slots,
                        &startup_list,
                        &pgo_weights,
                        cap_digest(1),
                        att_digest(1),
                        64,
                        alloc,
                    ),
                    "pack bundle1",
                ),
                |b| b.free(alloc),
            );
            let bundle2 = LinearGuard::new(
                must_ok(
                    pack_stream_bundle_with_chunk_size(
                        "pkg-alpha",
                        "alpha-cli",
                        TEST_TARGET,
                        &slots,
                        &startup_list,
                        &pgo_weights,
                        cap_digest(1),
                        att_digest(1),
                        64,
                        alloc,
                    ),
                    "pack bundle2",
                ),
                |b| b.free(alloc),
            );

            // Deterministic output (rule 25): packing twice produces byte-identical BZST01 headers.
            assert!(bundle1.header_bytes() == bundle2.header_bytes());
            assert!(bundle1.chunks().len() == 9);

            // Strict priority order: StartupSpine (0..2) < HotCore (2..5) < ColdTail (5..9).
            assert!(bundle1.chunks()[0].priority == ChunkPriority::StartupSpine);
            assert!(bundle1.chunks()[1].priority == ChunkPriority::StartupSpine);
            assert!(bundle1.chunks()[2].priority == ChunkPriority::HotCore);
            assert!(bundle1.chunks()[3].priority == ChunkPriority::HotCore);
            assert!(bundle1.chunks()[4].priority == ChunkPriority::HotCore);
            assert!(bundle1.chunks()[5].priority == ChunkPriority::ColdTail);
            assert!(bundle1.chunks()[8].priority == ChunkPriority::ColdTail);

            let verified = LinearGuard::new(
                must_ok(
                    verify_stream_header(bundle1.header_bytes(), true, alloc),
                    "verify header",
                ),
                |h| h.free(alloc),
            );
            // Startup list order preserved: slot 20 -> chunk 0, slot 10 -> chunk 1.
            assert!(verified.chunk_for_slot(20) == Some(0));
            assert!(verified.chunk_for_slot(10) == Some(1));
            // PGO weights descending: 40 (900) -> chunk 2, 50 (250) -> chunk 3, 30 (50) -> chunk 4.
            assert!(verified.chunk_for_slot(40) == Some(2));
            assert!(verified.chunk_for_slot(50) == Some(3));
            assert!(verified.chunk_for_slot(30) == Some(4));
            // ColdTail ascending by slot_id: 60 -> 5, 70 -> 6, 80 -> 7, 90 -> 8.
            assert!(verified.chunk_for_slot(60) == Some(5));
            assert!(verified.chunk_for_slot(70) == Some(6));
            assert!(verified.chunk_for_slot(80) == Some(7));
            assert!(verified.chunk_for_slot(90) == Some(8));
            assert!(verified.startup_bytes() == 128);
            assert!(verified.total_bytes() == 9 * 64);
        });
        counting.assert_empty();
    }

    #[test]
    fn all_merkle_proofs_share_n_leaf_and_n_minus_one_parent_hashes() {
        let counting = Counting::new(TestHeap);
        let erased = Erased::new(&counting);
        with alloc = erased.handle() {
            let mut chunks = [ChunkDesc {
                chunk_id: 0,
                digest: [7; 32],
                byte_offset: 0,
                byte_len: 1,
                priority: ChunkPriority::StartupSpine,
                shared_dep: false,
            }; 257];
            for (index, chunk) in chunks.iter_mut().enumerate() {
                chunk.chunk_id = u32::try_from(index).expect("small test index");
                chunk.byte_offset = u64::from(chunk.chunk_id);
            }
            for n in [1, 2, 3, 127, 128, 129, 256, 257] {
                must_ok(
                    with_merkle_tree(&chunks[..n], |tree| {
                        for chunk in &chunks[..n] {
                            let proof = tree.proof_for(chunk.chunk_id)?;
                            assert!(proof.leaf_index == chunk.chunk_id);
                        }
                        assert!(tree.hashes == 2 * n - 1);
                        Ok(())
                    }),
                    "build shared Merkle tree",
                );
            }
        }
        counting.assert_empty();
    }

    #[test]
    fn stream_exec_merkle_proof_verification_and_tampered_byte_refusal() {
        let counting = Counting::new(TestHeap);
        BrandedAlloc::scope(&counting, |alloc| {
            let erased = Erased::new(&counting);
            // Verify non-power-of-two chunk counts (1, 2, 3, 7, 13) all build and verify cleanly.
            for chunk_n in [1u32, 2, 3, 7, 13] {
                let mut bufs = [SlotBytes::EMPTY; 13];
                let mut payloads = FixedVec::<SlotPayload<'_>, 13>::new();
                let mut idx = 0usize;
                while idx < usize::try_from(chunk_n).unwrap_or(0) {
                    bufs[idx] = make_slot_bytes(2, u32::try_from(idx).unwrap_or(0), 32);
                    idx += 1;
                }
                let mut i = 0usize;
                while i < usize::try_from(chunk_n).unwrap_or(0) {
                    assert!(payloads.try_push(SlotPayload {
                        slot_id: u32::try_from(i).unwrap_or(0),
                        bytes: bufs[i].as_slice(),
                        shared_dep: false,
                    }).is_ok());
                    i += 1;
                }
                let bundle = LinearGuard::new(
                    must_ok(
                        pack_stream_bundle_with_chunk_size(
                            "merkle-pkg",
                            "merkle-bin",
                            TEST_TARGET,
                            payloads.as_slice(),
                            &[0],
                            &[],
                            cap_digest(2),
                            att_digest(2),
                            32,
                            alloc,
                        ),
                        "pack merkle bundle",
                    ),
                    |b| b.free(alloc),
                );
                assert!(bundle.chunks().len() == usize::try_from(chunk_n).unwrap_or(0));
                for c in bundle.chunks() {
                    let proof = bundle.proof(c.chunk_id).expect("proof");
                    assert!(verify_merkle_proof(
                        c.chunk_id,
                        &c.digest,
                        proof,
                        &bundle.merkle_root(),
                        chunk_n,
                    ));
                    // Forging one bit of digest must fail proof verification.
                    let mut bad_digest = c.digest;
                    bad_digest[0] ^= 0x01;
                    assert!(!verify_merkle_proof(
                        c.chunk_id,
                        &bad_digest,
                        proof,
                        &bundle.merkle_root(),
                        chunk_n,
                    ));
                }

                // Tampered payload byte fed to StreamExecMachine must trigger SecurityRefusal and halt.
                let hdr = must_ok(
                    verify_stream_header(bundle.header_bytes(), true, alloc),
                    "verify header",
                );
                let mut start = LinearGuard::new(
                    must_ok(StreamExecMachine::start(hdr, |_| false, alloc), "start"),
                    |s| s.free(alloc),
                );
                let mut actions = LinearGuard::new(
                    CapVec::new(),
                    |v: CapVec<StreamAction>| v.drop_with(erased.handle()),
                );
                let mut tampered = FixedVec::<u8, 128>::new();
                for &b in bundle.chunk_bytes(0).expect("chunk 0") {
                    assert!(tampered.try_push(b).is_ok());
                }
                tampered.as_mut_slice()[0] ^= 0x80;
                let err = must_err(
                    start.machine.on_chunk_received(
                        0,
                        tampered.as_slice(),
                        None,
                        &mut actions,
                        alloc,
                    ),
                    "tampered chunk must fail",
                );
                assert!(matches!(
                    err,
                    StreamExecError::SecurityRefusal(SecurityFailure::ChunkDigestMismatch {
                        chunk_id: 0
                    })
                ));
                assert!(start.machine.is_halted());
                assert!(actions.is_empty());

                // Once halted, even honest bytes must be refused loudly.
                let halted_err = must_err(
                    start.machine.on_chunk_received(
                        0,
                        bundle.chunk_bytes(0).expect("chunk 0"),
                        bundle.proof(0).expect("proof 0"),
                        &mut actions,
                        alloc,
                    ),
                    "halted machine must refuse",
                );
                assert!(halted_err == StreamExecError::MachineHalted);
            }

            // Header tampering checks: bad magic, unattested, flipped merkle root.
            let b0 = make_slot_bytes(3, 0, 32);
            let slots = [SlotPayload { slot_id: 0, bytes: b0.as_slice(), shared_dep: false }];
            let bundle = LinearGuard::new(
                must_ok(
                    pack_stream_bundle_with_chunk_size(
                        "hdr-pkg",
                        "hdr-bin",
                        TEST_TARGET,
                        &slots,
                        &[0],
                        &[],
                        cap_digest(3),
                        att_digest(3),
                        32,
                        alloc,
                    ),
                    "pack hdr bundle",
                ),
                |b| b.free(alloc),
            );
            let err_unattested = must_err(
                verify_stream_header(bundle.header_bytes(), false, alloc).map(|header| header.free(alloc)),
                "unattested must be refused",
            );
            assert!(
                err_unattested
                    == StreamExecError::SecurityRefusal(SecurityFailure::AttestationNotVerified)
            );
            let mut bad_hdr = LinearGuard::new(
                must_ok(
                    with alloc = erased.handle() { CapVec::try_from_slice(bundle.header_bytes()) },
                    "copy hdr",
                ),
                |v| v.drop_with(erased.handle()),
            );
            bad_hdr.as_mut_slice()[76] ^= 0x01; // flip 1 bit in merkle_root
            let err_root = must_err(
                verify_stream_header(bad_hdr.as_slice(), true, alloc).map(|header| header.free(alloc)),
                "tampered root must be refused",
            );
            assert!(
                err_root
                    == StreamExecError::SecurityRefusal(SecurityFailure::HeaderMerkleRootMismatch)
            );
        });
        counting.assert_empty();
    }

    #[test]
    fn stream_exec_launch_main_now_after_2_of_64_startup_chunks() {
        let counting = Counting::new(TestHeap);
        BrandedAlloc::scope(&counting, |alloc| {
            let erased = Erased::new(&counting);
            let mut bufs = [SlotBytes::EMPTY; 64];
            let mut i = 0usize;
            while i < 64 {
                bufs[i] = make_slot_bytes(4, u32::try_from(i).unwrap_or(0), 64);
                i += 1;
            }
            let mut payloads = FixedVec::<SlotPayload<'_>, 64>::new();
            let mut j = 0usize;
            while j < 64 {
                assert!(payloads.try_push(SlotPayload {
                    slot_id: u32::try_from(j).unwrap_or(0),
                    bytes: bufs[j].as_slice(),
                    shared_dep: false,
                }).is_ok());
                j += 1;
            }
            // Only 2 startup chunks out of 64 (~3.125% of binary)!
            let startup_list = [0u32, 1u32];
            let mut pgo = FixedVec::<PgoSlotWeight, 14>::new();
            for sid in 2u32..16u32 {
                assert!(pgo.try_push(PgoSlotWeight {
                    slot_id: sid,
                    weight: u64::from(100 - sid),
                }).is_ok());
            }

            let bundle = LinearGuard::new(
                must_ok(
                    pack_stream_bundle_with_chunk_size(
                        "fast-start",
                        "fast-bin",
                        TEST_TARGET,
                        payloads.as_slice(),
                        &startup_list,
                        pgo.as_slice(),
                        cap_digest(4),
                        att_digest(4),
                        64,
                        alloc,
                    ),
                    "pack 64-chunk bundle",
                ),
                |b| b.free(alloc),
            );
            assert!(bundle.chunks().len() == 64);
            assert!(bundle.startup_bytes() == 128);
            assert!(bundle.total_bytes() == 64 * 64);

            let hdr = must_ok(
                verify_stream_header(bundle.header_bytes(), true, alloc),
                "verify 64-chunk header",
            );
            let mut start = LinearGuard::new(
                must_ok(StreamExecMachine::start(hdr, |_| false, alloc), "start 64-chunk"),
                |s| s.free(alloc),
            );
            assert!(start.launch_mode == LaunchMode::StreamingStartup);
            assert!(!start.machine.is_launched());
            assert!(start.actions.as_slice().len() == 1);
            assert!(matches!(
                start.actions.as_slice()[0],
                StreamAction::StartSequentialStream {
                    from_chunk: 0,
                    byte_range: ByteRange { offset: 0, len: 4096 }
                }
            ));

            let mut actions = LinearGuard::new(
                CapVec::new(),
                |v: CapVec<StreamAction>| v.drop_with(erased.handle()),
            );

            // Chunk 0 arrives: still waiting for chunk 1.
            must_ok(
                start.machine.on_chunk_received(
                    0,
                    bundle.chunk_bytes(0).expect("chunk 0"),
                    None,
                    &mut actions,
                    alloc,
                ),
                "chunk 0",
            );
            assert!(!start.machine.is_launched());
            assert!(start.machine.startup_remaining() == 1);

            // Chunk 1 arrives (~3.1% downloaded): LaunchMainNow fires IMMEDIATELY!
            actions.clear();
            must_ok(
                start.machine.on_chunk_received(
                    1,
                    bundle.chunk_bytes(1).expect("chunk 1"),
                    bundle.proof(1).expect("proof 1"),
                    &mut actions,
                    alloc,
                ),
                "chunk 1",
            );
            assert!(start.machine.is_launched());
            assert!(start.machine.startup_remaining() == 0);
            assert!(start.machine.total_remaining() == 62);
            assert!(start.machine.bytes_downloaded() == 128);
            assert!(actions.as_slice().len() == 2);
            assert!(matches!(
                actions.as_slice()[1],
                StreamAction::LaunchMainNow { launch_mode: LaunchMode::StreamingStartup }
            ));

            // Remaining 62 chunks stream in background without re-firing LaunchMainNow.
            for cid in 2u32..64u32 {
                actions.clear();
                must_ok(
                    start.machine.on_chunk_received(
                        cid,
                        bundle.chunk_bytes(cid).expect("chunk"),
                        bundle.proof(cid).expect("proof"),
                        &mut actions,
                        alloc,
                    ),
                    "bg chunk",
                );
                for act in actions.as_slice() {
                    assert!(!matches!(act, StreamAction::LaunchMainNow { .. }));
                }
            }
            assert!(start.machine.is_complete());
            assert!(start.machine.verified_checks() == 64);
        });
        counting.assert_empty();
    }

    struct FailAfter(usize);

    impl<'id, A: Allocator> ActionSink<'id, A> for FailAfter {
        fn emit(
            &mut self,
            _alloc: &BrandedAlloc<'id, A>,
            _action: StreamAction,
        ) -> Result<(), StreamExecError> {
            if self.0 == 0 {
                return Err(StreamExecError::AllocFailure);
            }
            self.0 -= 1;
            Ok(())
        }
    }

    #[test]
    fn stream_exec_sink_failure_never_commits_a_partial_launch() {
        let counting = Counting::new(TestHeap);
        BrandedAlloc::scope(&counting, |alloc| {
            let payload = [SlotPayload { slot_id: 42, bytes: b"main", shared_dep: false }];
            let bundle = LinearGuard::new(
                must_ok(
                    pack_stream_bundle(
                        "sink-pkg", "sink-bin", TEST_TARGET, &payload, &[42], &[],
                        cap_digest(1), att_digest(1), alloc,
                    ),
                    "pack startup slot",
                ),
                |b| b.free(alloc),
            );
            // Fail on map, wake, then launch.
            for accepted in 0usize..3 {
                let header = must_ok(
                    verify_stream_header(bundle.header_bytes(), true, alloc),
                    "verify startup header",
                );
                let mut start = LinearGuard::new(
                    must_ok(StreamExecMachine::start(header, |_| false, alloc), "start"),
                    |s| s.free(alloc),
                );
                let machine = &mut start.machine;
                assert!(matches!(
                    machine.on_lazy_slot_fault(42, alloc),
                    Ok(FaultResolution::PreemptAndPark { .. })
                ));
                let mut sink = FailAfter(accepted);
                assert!(matches!(
                    machine.on_chunk_received(
                        0, bundle.chunk_bytes(0).expect("startup"), bundle.proof(0),
                        &mut sink, alloc,
                    ),
                    Err(StreamExecError::AllocFailure)
                ));
                assert!(sink.0 == 0);
                assert!(machine.is_halted() && !machine.is_complete() && !machine.is_launched());
                assert!(machine.startup_remaining() == 1 && machine.bytes_downloaded() == 0);
                assert!(machine.parked_slot_count() == 1);
                assert!(machine.chunk_state(0) == Some(ChunkState::RangeInFlight));
                assert!(matches!(
                    machine.on_lazy_slot_fault(42, alloc),
                    Err(StreamExecError::MachineHalted)
                ));
            }
        });
        counting.assert_empty();
    }

    #[test]
    fn stream_exec_lazy_slot_cold_preemption_and_dedup() {
        let counting = Counting::new(TestHeap);
        let failing = blaze_own::testing::FailAt::never(&counting);
        BrandedAlloc::scope(&failing, |alloc| {
            let erased = Erased::new(&failing);
            // 64 chunks, 2 slots packed into each 64-byte chunk (128 slots total).
            let mut bufs = [SlotBytes::EMPTY; 128];
            let mut i = 0usize;
            while i < 128 {
                bufs[i] = make_slot_bytes(5, u32::try_from(i).unwrap_or(0), 32);
                i += 1;
            }
            let mut payloads = FixedVec::<SlotPayload<'_>, 128>::new();
            let mut j = 0usize;
            while j < 128 {
                assert!(payloads.try_push(SlotPayload {
                    slot_id: u32::try_from(j).unwrap_or(0),
                    bytes: bufs[j].as_slice(),
                    shared_dep: false,
                }).is_ok());
                j += 1;
            }
            let startup_list = [0u32, 1u32, 2u32, 3u32];
            let bundle = LinearGuard::new(
                must_ok(
                    pack_stream_bundle_with_chunk_size(
                        "preempt-pkg",
                        "preempt-bin",
                        TEST_TARGET,
                        payloads.as_slice(),
                        &startup_list,
                        &[],
                        cap_digest(5),
                        att_digest(5),
                        64,
                        alloc,
                    ),
                    "pack preempt bundle",
                ),
                |b| b.free(alloc),
            );
            assert!(bundle.chunks().len() == 64);

            let hdr = must_ok(
                verify_stream_header(bundle.header_bytes(), true, alloc),
                "verify preempt header",
            );
            let mut start = LinearGuard::new(
                must_ok(StreamExecMachine::start(hdr, |_| false, alloc), "start preempt"),
                |s| s.free(alloc),
            );
            let mut actions = LinearGuard::new(
                CapVec::new(),
                |v: CapVec<StreamAction>| v.drop_with(erased.handle()),
            );

            // Sequential stream has only delivered chunks 0..5 (at chunk 4).
            for cid in 0u32..5u32 {
                must_ok(
                    start.machine.on_chunk_received(
                        cid,
                        bundle.chunk_bytes(cid).expect("seq chunk"),
                        bundle.proof(cid).expect("seq proof"),
                        &mut actions,
                        alloc,
                    ),
                    "seq chunk",
                );
            }
            assert!(start.machine.is_launched());

            // Cold lazy slot residing in Chunk 55 (slots 110 and 111) faults!
            let chunk55_slots = start.machine.slots_for_chunk(55);
            assert!(chunk55_slots.len() == 2);
            let slot_a = chunk55_slots[0];
            let slot_b = chunk55_slots[1];
            let desc55 = *start.machine.header().chunk(55).expect("chunk 55 desc");

            failing.fail_at(failing.seen());
            assert!(matches!(
                start.machine.on_lazy_slot_fault(slot_a, alloc),
                Err(StreamExecError::AllocFailure)
            ));
            assert!(start.machine.chunk_state(55) == Some(ChunkState::Missing));
            assert!(start.machine.parked_slot_count() == 0);

            let res_a = must_ok(
                start.machine.on_lazy_slot_fault(slot_a, alloc),
                "fault slot_a",
            );
            assert!(
                res_a
                    == FaultResolution::PreemptAndPark {
                        action: StreamAction::PriorityRangeFetch {
                            chunk_id: 55,
                            byte_offset: desc55.byte_offset,
                            byte_len: desc55.byte_len,
                        },
                    }
            );

            // Second concurrent fault on slot_b in same Chunk 55 deduplicates (no 2nd Range fetch!).
            let res_b = must_ok(
                start.machine.on_lazy_slot_fault(slot_b, alloc),
                "fault slot_b",
            );
            assert!(res_b == FaultResolution::ParkedWaitingInFlight { chunk_id: 55 });
            assert!(matches!(
                start.machine.on_lazy_slot_fault(slot_b, alloc),
                Ok(FaultResolution::ParkedWaitingInFlight { chunk_id: 55 })
            ));
            assert!(start.machine.parked_slot_count() == 2);

            // Out-of-order PriorityRangeFetch response for Chunk 55 arrives!
            actions.clear();
            must_ok(
                start.machine.on_chunk_received(
                    55,
                    bundle.chunk_bytes(55).expect("chunk 55"),
                    bundle.proof(55).expect("proof 55"),
                    &mut actions,
                    alloc,
                ),
                "deliver chunk 55",
            );
            assert!(start.machine.parked_slot_count() == 0);
            assert!(actions.as_slice().len() == 2);
            assert!(matches!(
                actions.as_slice()[0],
                StreamAction::MapChunkAndPatchSlots {
                    chunk_id: 55,
                    slot_count: 2,
                    from_local_store: false
                }
            ));
            assert!(
                actions.as_slice()[1]
                    == StreamAction::WakeParkedSlots { chunk_id: 55, parked_count: 2 }
            );

            // Subsequent fault on slot_a is immediately AlreadyMapped.
            assert!(
                must_ok(start.machine.on_lazy_slot_fault(slot_a, alloc), "after map")
                    == FaultResolution::AlreadyMapped { chunk_id: 55 }
            );

            // When sequential stream later re-delivers Chunk 55, verify-once ignores duplicate.
            let checks_before = start.machine.verified_checks();
            actions.clear();
            must_ok(
                start.machine.on_chunk_received(
                    55,
                    bundle.chunk_bytes(55).expect("dup chunk 55"),
                    bundle.proof(55).expect("dup proof 55"),
                    &mut actions,
                    alloc,
                ),
                "duplicate chunk 55",
            );
            assert!(actions.is_empty());
            assert!(start.machine.verified_checks() == checks_before);
        });
        counting.assert_empty();
    }

    #[test]
    fn stream_exec_second_run_zero_byte_direct_mmap_launch() {
        let counting = Counting::new(TestHeap);
        BrandedAlloc::scope(&counting, |alloc| {
            let erased = Erased::new(&counting);
            let mut bufs = [SlotBytes::EMPTY; 16];
            let mut i = 0usize;
            while i < 16 {
                bufs[i] = make_slot_bytes(6, u32::try_from(i).unwrap_or(0), 64);
                i += 1;
            }
            let mut payloads = FixedVec::<SlotPayload<'_>, 16>::new();
            let mut j = 0usize;
            while j < 16 {
                assert!(payloads.try_push(SlotPayload {
                    slot_id: u32::try_from(j).unwrap_or(0),
                    bytes: bufs[j].as_slice(),
                    shared_dep: j < 4,
                }).is_ok());
                j += 1;
            }
            let bundle = LinearGuard::new(
                must_ok(
                    pack_stream_bundle_with_chunk_size(
                        "cached-pkg",
                        "cached-bin",
                        TEST_TARGET,
                        payloads.as_slice(),
                        &[0, 1],
                        &[PgoSlotWeight { slot_id: 2, weight: 100 }],
                        cap_digest(6),
                        att_digest(6),
                        64,
                        alloc,
                    ),
                    "pack cached bundle",
                ),
                |b| b.free(alloc),
            );

            // Simulated ~/.blaze/store keyed by BLAKE3 chunk digest.
            let mut local_store = LinearGuard::new(
                CapVec::new(),
                |v: CapVec<[u8; 32]>| v.drop_with(erased.handle()),
            );

            // 1st run: cold store -> downloads all chunks and populates local_store.
            let hdr1 = must_ok(
                verify_stream_header(bundle.header_bytes(), true, alloc),
                "verify run 1",
            );
            let mut run1 = LinearGuard::new(
                must_ok(StreamExecMachine::start(hdr1, |_| false, alloc), "start run 1"),
                |s| s.free(alloc),
            );
            let mut actions = LinearGuard::new(
                CapVec::new(),
                |v: CapVec<StreamAction>| v.drop_with(erased.handle()),
            );
            for c in bundle.chunks() {
                must_ok(
                    run1.machine.on_chunk_received(
                        c.chunk_id,
                        bundle.chunk_bytes(c.chunk_id).expect("chunk"),
                        bundle.proof(c.chunk_id).expect("proof"),
                        &mut actions,
                        alloc,
                    ),
                    "run 1 chunk",
                );
                must_ok(with alloc = erased.handle() { local_store.try_push(c.digest) }, "store digest");
            }
            assert!(run1.machine.bytes_downloaded() == bundle.total_bytes());

            // 2nd run: 100% local CAS hit -> 0 bytes downloaded, instant DirectMmap launch!
            let hdr2 = must_ok(
                verify_stream_header(bundle.header_bytes(), true, alloc),
                "verify run 2",
            );
            let mut run2 = LinearGuard::new(
                must_ok(
                    StreamExecMachine::start(
                        hdr2,
                        |digest| local_store.as_slice().iter().any(|d| ct_eq_32(d, digest)),
                        alloc,
                    ),
                    "start run 2",
                ),
                |s| s.free(alloc),
            );
            assert!(run2.launch_mode == LaunchMode::DirectMmap);
            assert!(run2.machine.is_launched());
            assert!(run2.machine.is_complete());
            assert!(run2.machine.bytes_downloaded() == 0);
            assert!(run2.machine.bytes_from_local_store() == bundle.total_bytes());
            for act in run2.actions.as_slice() {
                assert!(!matches!(act, StreamAction::StartSequentialStream { .. }));
            }
            assert!(matches!(
                run2.actions.as_slice().last(),
                Some(StreamAction::LaunchMainNow { launch_mode: LaunchMode::DirectMmap })
            ));
            for sid in 0u32..16u32 {
                assert!(matches!(
                    must_ok(run2.machine.on_lazy_slot_fault(sid, alloc), "fault cached slot"),
                    FaultResolution::AlreadyMapped { .. }
                ));
            }
        });
        counting.assert_empty();
    }

    #[test]
    fn stream_exec_monorepo_10_binary_isolation_and_shared_dep_dedup() {
        let counting = Counting::new(TestHeap);
        BrandedAlloc::scope(&counting, |alloc| {
            let erased = Erased::new(&counting);

            // 4 shared std/bstd/workspace slots common to all 10 monorepo binaries.
            let shared_bufs = [
                make_slot_bytes(99, 1000, 64),
                make_slot_bytes(99, 1001, 64),
                make_slot_bytes(99, 1002, 64),
                make_slot_bytes(99, 1003, 64),
            ];
            let shared_total_bytes = 4u64 * 64u64;

            let mut index = LinearGuard::new(MonorepoIndex::new(), |idx| idx.free(alloc));
            let mut bundle3_guard = LinearGuard::new(None::<StreamBundle<'_>>, |opt| {
                if let Some(b) = opt {
                    b.free(alloc);
                }
            });
            let mut bundle7_guard = LinearGuard::new(None::<StreamBundle<'_>>, |opt| {
                if let Some(b) = opt {
                    b.free(alloc);
                }
            });

            // Build 10 distinct binaries (pkg_0/bin_0 .. pkg_9/bin_9) in one monorepo.
            for bidx in 0u8..10u8 {
                let mut pkg_name = FixedString::<32>::new();
                let mut bin_name = FixedString::<32>::new();
                let mut url = FixedString::<128>::new();
                pkg_name.str("pkg_").int(bidx);
                bin_name.str("bin_").int(bidx);
                url.str("https://pkg.ix.dev/mono/").str(pkg_name.as_str()).str("/").str(bin_name.as_str()).str(".bzst01");

                // 3 unique slots specific to this binary.
                let u0 = make_slot_bytes(bidx + 10, 10, 64);
                let u1 = make_slot_bytes(bidx + 10, 20, 64);
                let u2 = make_slot_bytes(bidx + 10, 30, 64);
                let slots = [
                    SlotPayload { slot_id: 1000, bytes: shared_bufs[0].as_slice(), shared_dep: true },
                    SlotPayload { slot_id: 1001, bytes: shared_bufs[1].as_slice(), shared_dep: true },
                    SlotPayload { slot_id: 1002, bytes: shared_bufs[2].as_slice(), shared_dep: true },
                    SlotPayload { slot_id: 1003, bytes: shared_bufs[3].as_slice(), shared_dep: true },
                    SlotPayload { slot_id: 10, bytes: u0.as_slice(), shared_dep: false },
                    SlotPayload { slot_id: 20, bytes: u1.as_slice(), shared_dep: false },
                    SlotPayload { slot_id: 30, bytes: u2.as_slice(), shared_dep: false },
                ];
                let bundle = must_ok(
                    pack_stream_bundle_with_chunk_size(
                        pkg_name.as_str(),
                        bin_name.as_str(),
                        TEST_TARGET,
                        &slots,
                        &[1000, 10],
                        &[
                            PgoSlotWeight { slot_id: 1001, weight: 500 },
                            PgoSlotWeight { slot_id: 20, weight: 400 },
                        ],
                        cap_digest(bidx + 10),
                        att_digest(bidx + 10),
                        64,
                        alloc,
                    ),
                    "pack monorepo binary",
                );
                let bundle = LinearGuard::new(bundle, |b| b.free(alloc));
                let bref = must_ok(bundle.binary_ref(url.as_str()), "binary ref");
                must_ok(
                    index.register(pkg_name.as_str(), bin_name.as_str(), TEST_TARGET, bref, alloc),
                    "register binary",
                );
                if bidx == 3 || bidx == 7 {
                    let slot = if bidx == 3 { &mut *bundle3_guard } else { &mut *bundle7_guard };
                    if let Some(old) = blaze_own::replace_linear(slot, Some(LinearGuard::dismiss(bundle))) {
                        old.free(alloc);
                    }
                }
            }
            assert!(index.len() == 10);

            // Simulated ~/.blaze/store shared across binaries in this monorepo.
            let mut local_store = LinearGuard::new(
                CapVec::new(),
                |v: CapVec<[u8; 32]>| v.drop_with(erased.handle()),
            );

            // 1. Run bin_3: plan fetches ONLY pkg_3/bin_3 (0 bytes from the other 9 binaries!).
            let plan3 = LinearGuard::new(
                must_ok(index.plan_fetch("pkg_3", "bin_3", TEST_TARGET, alloc), "plan bin_3"),
                |p| p.free(alloc),
            );
            assert!(plan3.len() == 1);
            assert!(plan3.targets()[0].key.package.as_str() == "pkg_3");
            assert!(plan3.targets()[0].key.bin.as_str() == "bin_3");
            let mut sibling_bytes = 0u64;
            for t in plan3.targets() {
                if t.key.bin.as_str() != "bin_3" {
                    sibling_bytes += t.binary.total_bytes;
                }
            }
            assert!(sibling_bytes == 0);

            let bundle3 = bundle3_guard.as_ref().expect("bundle3");
            let hdr3 = must_ok(
                verify_stream_header(bundle3.header_bytes(), true, alloc),
                "verify bin_3",
            );
            let mut run3 = LinearGuard::new(
                must_ok(StreamExecMachine::start(hdr3, |_| false, alloc), "start bin_3"),
                |s| s.free(alloc),
            );
            let mut actions = LinearGuard::new(
                CapVec::new(),
                |v: CapVec<StreamAction>| v.drop_with(erased.handle()),
            );
            for c in bundle3.chunks() {
                must_ok(
                    run3.machine.on_chunk_received(
                        c.chunk_id,
                        bundle3.chunk_bytes(c.chunk_id).expect("bin_3 chunk"),
                        bundle3.proof(c.chunk_id).expect("bin_3 proof"),
                        &mut actions,
                        alloc,
                    ),
                    "bin_3 recv",
                );
                must_ok(with alloc = erased.handle() { local_store.try_push(c.digest) }, "store bin_3 chunk");
            }
            assert!(run3.machine.bytes_downloaded() == bundle3.total_bytes());

            // 2. Run bin_7 afterward: 0 bytes from sibling binaries AND 100% of shared std/bstd
            // chunks reused from ~/.blaze/store!
            let plan7 = LinearGuard::new(
                must_ok(index.plan_fetch("pkg_7", "bin_7", TEST_TARGET, alloc), "plan bin_7"),
                |p| p.free(alloc),
            );
            assert!(plan7.len() == 1);
            assert!(plan7.targets()[0].key.bin.as_str() == "bin_7");

            let bundle7 = bundle7_guard.as_ref().expect("bundle7");
            let hdr7 = must_ok(
                verify_stream_header(bundle7.header_bytes(), true, alloc),
                "verify bin_7",
            );
            let mut run7 = LinearGuard::new(
                must_ok(
                    StreamExecMachine::start(
                        hdr7,
                        |digest| local_store.as_slice().iter().any(|d| ct_eq_32(d, digest)),
                        alloc,
                    ),
                    "start bin_7",
                ),
                |s| s.free(alloc),
            );
            // All 4 shared chunks (256 B) hit local store; ONLY bin_7's 3 unique chunks (192 B) download!
            assert!(run7.machine.bytes_from_local_store() == shared_total_bytes);
            assert!(run7.machine.total_remaining() == 3);
            for c in bundle7.chunks() {
                if run7.machine.chunk_state(c.chunk_id) == Some(ChunkState::Missing) {
                    assert!(!c.shared_dep);
                    must_ok(
                        run7.machine.on_chunk_received(
                            c.chunk_id,
                            bundle7.chunk_bytes(c.chunk_id).expect("bin_7 unique chunk"),
                            bundle7.proof(c.chunk_id).expect("bin_7 unique proof"),
                            &mut actions,
                            alloc,
                        ),
                        "bin_7 recv",
                    );
                }
            }
            assert!(run7.machine.is_complete());
            assert!(run7.machine.bytes_downloaded() == bundle7.total_bytes() - shared_total_bytes);
        });
        counting.assert_empty();
    }

    #[test]
    fn stream_exec_full_64kib_chunks_and_blaze_text_formatting() {
        let counting = Counting::new(TestHeap);
        BrandedAlloc::scope(&counting, |alloc| {
            let erased = Erased::new(&counting);
            let mut big_a = LinearGuard::new(
                must_ok(with alloc = erased.handle() { CapVec::try_from_elem(0xABu8, 64 * 1024) }, "big_a"),
                |v| v.drop_with(erased.handle()),
            );
            let big_b = LinearGuard::new(
                must_ok(with alloc = erased.handle() { CapVec::try_from_elem(0xCDu8, 32 * 1024) }, "big_b"),
                |v| v.drop_with(erased.handle()),
            );
            big_a.as_mut_slice()[0] = 0x42;
            let slots = [
                SlotPayload { slot_id: 1, bytes: big_a.as_slice(), shared_dep: true },
                SlotPayload { slot_id: 2, bytes: big_b.as_slice(), shared_dep: false },
            ];
            let bundle = LinearGuard::new(
                must_ok(
                    pack_stream_bundle(
                        "full-chunk",
                        "full-bin",
                        TEST_TARGET,
                        &slots,
                        &[1],
                        &[PgoSlotWeight { slot_id: 2, weight: 10 }],
                        cap_digest(7),
                        att_digest(7),
                        alloc,
                    ),
                    "pack 64KiB bundle",
                ),
                |b| b.free(alloc),
            );
            assert!(bundle.chunks().len() == 2);
            assert!(bundle.chunks()[0].byte_len == STREAM_CHUNK_SIZE);
            assert!(bundle.chunks()[1].byte_len == 32 * 1024);

            // Verify blaze_text formatting produces descriptive non-empty messages (0 core::fmt).
            let mut text = FixedString::<256>::new();
            text.show(&StreamExecError::SecurityRefusal(
                SecurityFailure::InvalidMerkleProof { chunk_id: 55 },
            ));
            assert!(!text.is_refused());
            assert!(text.as_str().contains("chunk#55"));
            assert!(text.as_str().contains("Merkle"));

            let mut act_text = FixedString::<256>::new();
            act_text.show(&StreamAction::PriorityRangeFetch {
                chunk_id: 55,
                byte_offset: 3_604_480,
                byte_len: 65_536,
            });
            assert!(!act_text.is_refused());
            assert!(act_text.as_str().contains("PriorityRangeFetch"));
        });
        counting.assert_empty();
    }

    fn run_stream_exec_dst_case(tape: &Tape, plant: StreamExecPlant) -> Result<(), Broke> {
        let counting = Counting::new(TestHeap);
        let outcome = BrandedAlloc::scope(&counting, |alloc| -> Result<(), Broke> {
            let erased = Erased::new(&counting);

            // Draw monorepo geometry: 2..=5 binaries, target index, 1..=3 shared slots, 2..=6 unique slots.
            let num_bins = usize::try_from(tape.int_in(2..=5, "num_bins")).unwrap_or(2);
            let target_idx = usize::try_from(tape.below(
                u64::try_from(num_bins).unwrap_or(2),
                "target_bin",
            ))
            .unwrap_or(0);
            let num_shared = usize::try_from(tape.int_in(1..=3, "num_shared")).unwrap_or(1);
            let num_unique = usize::try_from(tape.int_in(2..=6, "num_unique")).unwrap_or(2);
            let seed_salt = u8::try_from(tape.below(200, "salt")).unwrap_or(0);

            // Shared std/bstd payloads common across all monorepo binaries.
            let mut shared_bufs = [SlotBytes::EMPTY; 3];
            let mut s = 0usize;
            while s < num_shared {
                let len = usize::try_from(tape.int_in(16..=48, "shared_len")).unwrap_or(24);
                shared_bufs[s] = make_slot_bytes(seed_salt, u32::try_from(1000 + s).unwrap_or(1000), len);
                s += 1;
            }

            let mut index = LinearGuard::new(MonorepoIndex::new(), |idx| idx.free(alloc));
            let mut target_bundle_guard = LinearGuard::new(None::<StreamBundle<'_>>, |opt| {
                if let Some(b) = opt {
                    b.free(alloc);
                }
            });

            for bidx in 0..num_bins {
                let btag = u8::try_from(bidx).unwrap_or(0);
                let mut pkg = FixedString::<32>::new();
                let mut bin = FixedString::<32>::new();
                let mut url = FixedString::<128>::new();
                pkg.str("pkg_").int(btag);
                bin.str("bin_").int(btag);
                url.str("https://pkg.ix.dev/m/").str(pkg.as_str()).str("/").str(bin.as_str()).str(".bzst01");

                let mut uniq_bufs = [SlotBytes::EMPTY; 6];
                let mut u = 0usize;
                while u < num_unique {
                    let len = usize::try_from(tape.int_in(16..=48, "uniq_len")).unwrap_or(24);
                    uniq_bufs[u] = make_slot_bytes(
                        seed_salt.wrapping_add(btag).wrapping_add(1),
                        u32::try_from(u).unwrap_or(0),
                        len,
                    );
                    u += 1;
                }

                let mut payloads = FixedVec::<SlotPayload<'_>, 9>::new();
                let mut si = 0usize;
                while si < num_shared {
                    payloads.try_push(SlotPayload {
                        slot_id: u32::try_from(1000 + si).unwrap_or(1000),
                        bytes: shared_bufs[si].as_slice(),
                        shared_dep: true,
                    }).map_err(|cause| Broke::Oracle(format!("payloads capacity exceeded for slot {}", cause.slot_id)))?;
                    si += 1;
                }
                let mut ui = 0usize;
                while ui < num_unique {
                    payloads.try_push(SlotPayload {
                        slot_id: u32::try_from(ui).unwrap_or(0),
                        bytes: uniq_bufs[ui].as_slice(),
                        shared_dep: false,
                    }).map_err(|cause| Broke::Oracle(format!("payloads capacity exceeded for slot {}", cause.slot_id)))?;
                    ui += 1;
                }

                // Always at least 1 shared + 1 unique slot in StartupSpine so startup_chunks >= 2!
                let startup = [1000u32, 0u32];
                let mut pgo = FixedVec::<PgoSlotWeight, 4>::new();
                if num_unique >= 2 {
                    pgo.try_push(PgoSlotWeight { slot_id: 1, weight: 500 }).map_err(|cause| Broke::Oracle(format!("pgo capacity exceeded for slot {}", cause.slot_id)))?;
                }
                if num_shared >= 2 {
                    pgo.try_push(PgoSlotWeight { slot_id: 1001, weight: 400 }).map_err(|cause| Broke::Oracle(format!("pgo capacity exceeded for slot {}", cause.slot_id)))?;
                }

                let bundle = LinearGuard::new(
                    pack_stream_bundle_with_chunk_size(
                        pkg.as_str(),
                        bin.as_str(),
                        TEST_TARGET,
                        payloads.as_slice(),
                        &startup,
                        pgo.as_slice(),
                        cap_digest(btag.wrapping_add(1)),
                        att_digest(btag.wrapping_add(1)),
                        48,
                        alloc,
                    )
                    .map_err(|cause| Broke::Oracle(format!("pack_stream_bundle failed on valid DST input because {}", blaze_text::Shown(cause))))?,
                    |b| b.free(alloc),
                );
                let bref = bundle
                    .binary_ref(url.as_str())
                    .map_err(|cause| Broke::Oracle(format!("binary_ref failed because {}", blaze_text::Shown(cause))))?;
                index
                    .register(pkg.as_str(), bin.as_str(), TEST_TARGET, bref, alloc)
                    .map_err(|cause| Broke::Oracle(format!("MonorepoIndex::register failed because {}", blaze_text::Shown(cause))))?;
                if bidx == target_idx {
                    if let Some(old) = blaze_own::replace_linear(
                        &mut *target_bundle_guard,
                        Some(LinearGuard::dismiss(bundle)),
                    ) {
                        old.free(alloc);
                    }
                } else {
                    drop(bundle);
                }
            }

            // (d) Monorepo isolation check: plan_fetch for target_idx MUST download 0 sibling bytes!
            let target_bundle = target_bundle_guard
                .as_ref()
                .ok_or_else(|| oracle("missing target_bundle"))?;
            let plan = LinearGuard::new(
                index
                    .plan_fetch_planted(
                        target_bundle.package(),
                        target_bundle.bin(),
                        TEST_TARGET,
                        plant,
                        alloc,
                    )
                    .map_err(|cause| Broke::Oracle(format!("plan_fetch failed because {}", blaze_text::Shown(cause))))?,
                |p| p.free(alloc),
            );
            let mut sibling_bytes_downloaded = 0u64;
            for entry in plan.targets() {
                if entry.key.package.as_str() != target_bundle.package()
                    || entry.key.bin.as_str() != target_bundle.bin()
                {
                    sibling_bytes_downloaded += entry.binary.total_bytes;
                }
            }
            if sibling_bytes_downloaded != 0 {
                return Err(oracle("monorepo sibling bytes downloaded > 0"));
            }

            // Draw whether header attestation is valid or missing/failed.
            let attestation_ok = !tape.coin("unattested_header");
            let hdr_res = verify_stream_header_planted(
                target_bundle.header_bytes(),
                attestation_ok,
                plant,
                alloc,
            );
            let verified_hdr = LinearGuard::new(
                match (attestation_ok, hdr_res) {
                    (false, Ok(bad_hdr)) => {
                        bad_hdr.free(alloc);
                        return Err(oracle("unattested BZST01 header was accepted"));
                    }
                    (false, Err(StreamExecError::SecurityRefusal(_))) => {
                        tape.reached("unattested_header_refused");
                        return Ok(());
                    }
                    (false, Err(_)) => {
                        return Err(oracle("unattested header did not return SecurityRefusal"));
                    }
                    (true, Err(_)) => {
                        return Err(oracle("valid attested BZST01 header was rejected"));
                    }
                    (true, Ok(h)) => h,
                },
                |h| h.free(alloc),
            );

            let chunk_count = usize::try_from(verified_hdr.chunk_count()).unwrap_or(0);
            // Draw local store pre-population mode:
            // 0 = cold, 1 = shared deps pre-cached (monorepo 2nd binary), 2 = random subset, 3 = 100% cached (DirectMmap).
            let cache_mode = tape.below(4, "local_cache_mode");
            let mut pre_cached = LinearGuard::new(
                with alloc = erased.handle() { CapVec::try_from_elem(false, chunk_count) }
                    .map_err(|cause| Broke::Oracle(format!("alloc pre_cached because {}", cause)))?,
                |v: CapVec<bool>| v.drop_with(erased.handle()),
            );
            let mut any_shared_cached = false;
            for (ci, desc) in verified_hdr.chunks().iter().enumerate() {
                let hit = match cache_mode {
                    0 => false,
                    1 => desc.shared_dep,
                    2 => tape.coin("chunk_cached"),
                    _ => true,
                };
                if hit {
                    pre_cached.as_mut_slice()[ci] = true;
                    if desc.shared_dep {
                        any_shared_cached = true;
                    }
                }
            }
            if cache_mode == 1 && any_shared_cached {
                tape.reached("monorepo_shared_dedup");
            }

            // Track ground-truth verified chunks (locally pre-cached OR cryptographically verified).
            let mut oracle_verified = LinearGuard::new(
                with alloc = erased.handle() { CapVec::try_from_slice(pre_cached.as_slice()) }
                    .map_err(|cause| Broke::Oracle(format!("alloc oracle_verified because {}", cause)))?,
                |v: CapVec<bool>| v.drop_with(erased.handle()),
            );
            let mut oracle_mapped = LinearGuard::new(
                with alloc = erased.handle() { CapVec::try_from_elem(false, chunk_count) }
                    .map_err(|cause| Broke::Oracle(format!("alloc oracle_mapped because {}", cause)))?,
                |v: CapVec<bool>| v.drop_with(erased.handle()),
            );

            let mut pre_digests = LinearGuard::new(
                CapVec::new(),
                |v: CapVec<[u8; 32]>| v.drop_with(erased.handle()),
            );
            for (ci, desc) in verified_hdr.chunks().iter().enumerate() {
                if pre_cached.as_slice()[ci] {
                    with alloc = erased.handle() { pre_digests.try_push(desc.digest) }
                        .map_err(|cause| Broke::Oracle(format!("push pre_digest because {}", cause.why)))?;
                }
            }

            let mut start = LinearGuard::new(
                StreamExecMachine::start_planted(
                    LinearGuard::dismiss(verified_hdr),
                    |digest| pre_digests.as_slice().iter().any(|d| ct_eq_32(d, digest)),
                    plant,
                    alloc,
                )
                .map_err(|cause| Broke::Oracle(format!("StreamExecMachine::start failed because {}", blaze_text::Shown(cause))))?,
                |s| s.free(alloc),
            );

            // Validate initial start actions against oracle invariants (a) and (b).
            let mut launch_count = 0u32;
            for act in start.actions.as_slice() {
                match *act {
                    StreamAction::MapChunkAndPatchSlots { chunk_id, from_local_store, .. } => {
                        let ci = usize::try_from(chunk_id).unwrap_or(usize::MAX);
                        if ci >= chunk_count || !oracle_verified.as_slice()[ci] || !from_local_store {
                            return Err(oracle("unverified chunk mapped at start"));
                        }
                        oracle_mapped.as_mut_slice()[ci] = true;
                    }
                    StreamAction::LaunchMainNow { launch_mode } => {
                        launch_count += 1;
                        // Invariant (a): EVERY StartupSpine chunk MUST be verified & mapped!
                        for (ci, desc) in start.machine.header().chunks().iter().enumerate() {
                            if desc.priority == ChunkPriority::StartupSpine
                                && (!oracle_verified.as_slice()[ci] || !oracle_mapped.as_slice()[ci])
                            {
                                return Err(oracle(
                                    "LaunchMainNow fired before 100% of StartupSpine was verified and mapped",
                                ));
                            }
                        }
                        if launch_mode == LaunchMode::DirectMmap {
                            if start.machine.bytes_downloaded() != 0 {
                                return Err(oracle("DirectMmap downloaded non-zero bytes"));
                            }
                            tape.reached("direct_mmap_zero_bytes");
                        }
                    }
                    StreamAction::StartSequentialStream { .. } => {
                        if cache_mode == 3 {
                            return Err(oracle("fully cached 2nd run emitted network stream"));
                        }
                    }
                    StreamAction::PriorityRangeFetch { .. }
                    | StreamAction::WakeParkedSlots { .. }
                    | StreamAction::FetchChunkFrom { .. }
                    | StreamAction::BanPeer { .. }
                    | StreamAction::AdvertiseLocalChunk { .. }
                    | StreamAction::CancelTransfer { .. } => {
                        return Err(oracle("unexpected action at stream start"));
                    }
                }
            }

            // Decide whether this run injects a tampered chunk (1-bit payload flip or forged Merkle proof).
            let inject_tamper = tape.coin("inject_tampered_chunk") && !start.machine.is_complete();
            let mut tamper_triggered = false;

            // Build a random permutation of chunk IDs for out-of-order delivery.
            let mut order = LinearGuard::new(
                with alloc = erased.handle() { CapVec::try_with_capacity(chunk_count) }
                    .map_err(|cause| Broke::Oracle(format!("alloc order because {}", cause)))?,
                |v: CapVec<u32>| v.drop_with(erased.handle()),
            );
            for cid in 0..start.machine.header().chunk_count() {
                with alloc = erased.handle() { order.try_push(cid) }.map_err(|cause| Broke::Oracle(format!("push cid because {}", cause.why)))?;
            }
            let mut fi = order.len();
            while fi > 1 {
                fi -= 1;
                let swap_with = usize::try_from(tape.below(
                    u64::try_from(fi + 1).unwrap_or(1),
                    "shuffle_chunk",
                ))
                .unwrap_or(0);
                order.as_mut_slice().swap(fi, swap_with);
            }

            let mut actions = LinearGuard::new(
                CapVec::new(),
                |v: CapVec<StreamAction>| v.drop_with(erased.handle()),
            );
            let mut faulted_slots = LinearGuard::new(
                CapVec::new(),
                |v: CapVec<u32>| v.drop_with(erased.handle()),
            );
            let mut preempted_chunks = LinearGuard::new(
                CapVec::new(),
                |v: CapVec<u32>| v.drop_with(erased.handle()),
            );

            // Interleave random lazy-slot faults and chunk arrivals.
            let total_slots = start.machine.header().slot_map().len();
            for &cid in order.as_slice() {
                if start.machine.is_halted() {
                    break;
                }
                // Maybe trigger 1..=2 lazy-slot faults before delivering this chunk.
                if total_slots > 0 && tape.coin("fault_lazy_slot") {
                    let sidx = usize::try_from(tape.below(
                        u64::try_from(total_slots).unwrap_or(1),
                        "fault_slot_idx",
                    ))
                    .unwrap_or(0);
                    let sid = start.machine.header().slot_map()[sidx].slot_id;
                    let res = start
                        .machine
                        .on_lazy_slot_fault(sid, alloc)
                        .map_err(|cause| Broke::Oracle(format!("on_lazy_slot_fault failed on valid slot because {}", blaze_text::Shown(cause))))?;
                    with alloc = erased.handle() { faulted_slots.try_push(sid) }
                        .map_err(|cause| Broke::Oracle(format!("push faulted_slot because {}", cause.why)))?;
                    match res {
                        FaultResolution::PreemptAndPark {
                            action: StreamAction::PriorityRangeFetch { chunk_id, .. },
                        } => {
                            if preempted_chunks.as_slice().contains(&chunk_id) {
                                return Err(oracle("duplicate PriorityRangeFetch emitted for same chunk"));
                            }
                            with alloc = erased.handle() { preempted_chunks.try_push(chunk_id) }
                                .map_err(|cause| Broke::Oracle(format!("push preempted because {}", cause.why)))?;
                            tape.reached("cold_preemption");
                        }
                        FaultResolution::AlreadyMapped { chunk_id } => {
                            let ci = usize::try_from(chunk_id).unwrap_or(usize::MAX);
                            if ci >= chunk_count || !oracle_mapped.as_slice()[ci] {
                                return Err(oracle("AlreadyMapped reported for unmapped chunk"));
                            }
                        }
                        FaultResolution::ParkedWaitingInFlight { .. } => {}
                        FaultResolution::PreemptAndPark { .. } => {
                            return Err(oracle("PreemptAndPark did not emit PriorityRangeFetch"));
                        }
                    }
                }

                let ci = usize::try_from(cid).unwrap_or(0);
                let orig_bytes = target_bundle
                    .chunk_bytes(cid)
                    .ok_or_else(|| oracle("missing bundle chunk bytes"))?;
                let orig_proof = *target_bundle
                    .proof(cid)
                    .ok_or_else(|| oracle("missing bundle merkle proof"))?;

                let should_tamper_here =
                    inject_tamper && !tamper_triggered && !oracle_verified.as_slice()[ci];

                actions.clear();
                if should_tamper_here {
                    tamper_triggered = true;
                    let tamper_proof = tape.coin("tamper_merkle_proof_instead_of_bytes")
                        && orig_proof.depth() > 0;
                    let res = if tamper_proof {
                        let mut bad_proof = orig_proof;
                        bad_proof.siblings_mut()[0][0] ^= 0x01;
                        start.machine.on_chunk_received(
                            cid,
                            orig_bytes,
                            &bad_proof,
                            &mut actions,
                            alloc,
                        )
                    } else {
                        let mut bad_bytes = FixedVec::<u8, 128>::new();
                        for &b in orig_bytes {
                            bad_bytes.try_push(b).map_err(|cause| Broke::Oracle(format!("bad_bytes capacity exceeded because {}", cause)))?;
                        }
                        bad_bytes.as_mut_slice()[0] ^= 0x01;
                        start.machine.on_chunk_received(
                            cid,
                            bad_bytes.as_slice(),
                            &orig_proof,
                            &mut actions,
                            alloc,
                        )
                    };
                    match res {
                        Ok(()) => {
                            return Err(oracle("unverified tampered chunk was accepted and mapped"));
                        }
                        Err(StreamExecError::SecurityRefusal(_)) => {
                            if !actions.is_empty() || !start.machine.is_halted() {
                                return Err(oracle(
                                    "security refusal emitted actions or failed to halt machine",
                                ));
                            }
                            tape.reached("tampered_chunk_refused");
                            break;
                        }
                        Err(_) => {
                            return Err(oracle("tampered chunk did not return SecurityRefusal"));
                        }
                    }
                } else {
                    let was_mapped = oracle_mapped.as_slice()[ci];
                    start
                        .machine
                        .on_chunk_received(cid, orig_bytes, &orig_proof, &mut actions, alloc)
                        .map_err(|cause| Broke::Oracle(format!("honest chunk with valid Merkle proof was rejected because {}", blaze_text::Shown(cause))))?;
                    if !was_mapped {
                        oracle_verified.as_mut_slice()[ci] = true;
                    }
                    for act in actions.as_slice() {
                        match *act {
                            StreamAction::MapChunkAndPatchSlots { chunk_id, .. } => {
                                let mci = usize::try_from(chunk_id).unwrap_or(usize::MAX);
                                if mci >= chunk_count || !oracle_verified.as_slice()[mci] {
                                    return Err(oracle("unverified chunk mapped"));
                                }
                                oracle_mapped.as_mut_slice()[mci] = true;
                            }
                            StreamAction::LaunchMainNow { .. } => {
                                launch_count += 1;
                                for (k, desc) in start.machine.header().chunks().iter().enumerate() {
                                    if desc.priority == ChunkPriority::StartupSpine
                                        && (!oracle_verified.as_slice()[k]
                                            || !oracle_mapped.as_slice()[k])
                                    {
                                        return Err(oracle(
                                            "LaunchMainNow fired before 100% of StartupSpine was verified and mapped",
                                        ));
                                    }
                                }
                            }
                            StreamAction::WakeParkedSlots { .. } => {}
                            StreamAction::StartSequentialStream { .. }
                            | StreamAction::PriorityRangeFetch { .. }
                            | StreamAction::FetchChunkFrom { .. }
                            | StreamAction::BanPeer { .. }
                            | StreamAction::AdvertiseLocalChunk { .. }
                            | StreamAction::CancelTransfer { .. } => {
                                return Err(oracle("unexpected action on chunk receipt"));
                            }
                        }
                    }
                }
            }

            // If no tamper occurred, verify completion invariants (a), (b), (c).
            if !tamper_triggered {
                if !start.machine.is_complete() || !start.machine.is_launched() {
                    return Err(oracle("untampered run did not launch and complete"));
                }
                if launch_count != 1 {
                    return Err(oracle("LaunchMainNow did not fire exactly once"));
                }
                if start.machine.parked_slot_count() != 0 {
                    return Err(oracle("parked lazy slots were not all woken by end of stream"));
                }
                for &sid in faulted_slots.as_slice() {
                    let after = start
                        .machine
                        .on_lazy_slot_fault(sid, alloc)
                        .map_err(|cause| Broke::Oracle(format!("post-completion slot lookup failed because {}", blaze_text::Shown(cause))))?;
                    if !matches!(after, FaultResolution::AlreadyMapped { .. }) {
                        return Err(oracle("faulted slot did not resolve to AlreadyMapped"));
                    }
                }
                tape.reached("clean_launch");
            }

            Ok(())
        });

        // Invariant (e): ZERO leaked allocations on every single seed!
        if counting.check().is_err() {
            return Err(oracle("Counting allocator detected leaked memory"));
        }
        outcome
    }

    fn plant_from_tag(tag: &str) -> StreamExecPlant {
        match tag {
            "none" => StreamExecPlant::None,
            "skip-merkle-proof" => StreamExecPlant::SkipMerkleProofCheck,
            "launch-before-startup-spine" => StreamExecPlant::LaunchBeforeStartupSpineComplete,
            "download-sibling-monorepo" => StreamExecPlant::DownloadSiblingMonorepoPackages,
            "skip-header-attestation" => StreamExecPlant::SkipHeaderAttestationCheck,
            _ => panic!("unknown stream_exec plant tag"),
        }
    }

    fn run_stream_exec_dst_tagged(tape: &Tape, tag: &'static str) -> Result<(), Broke> {
        run_stream_exec_dst_case(tape, plant_from_tag(tag))
    }

    /// The invariant: Across 256 randomized monorepo streaming schedules with chunk reorderings,
    /// cold lazy-slot faults, local-store pre-population, and tampering:
    /// (a) `LaunchMainNow` NEVER fires before verified header + 100% of `StartupSpine` chunks are
    ///     Merkle-verified and mapped;
    /// (b) ZERO unverified chunks are ever mapped;
    /// (c) Every faulted lazy slot resolves via sequential stream or deduplicated
    ///     `PriorityRangeFetch`;
    /// (d) Monorepo sibling bytes downloaded == 0;
    /// (e) `Counting::assert_empty()` holds on every seed.
    #[test]
    fn stream_exec_256_seed_dst() {
        let cfg = Config::cases(256).must_reach(&[
            "clean_launch",
            "cold_preemption",
            "direct_mmap_zero_bytes",
            "tampered_chunk_refused",
            "unattested_header_refused",
            "monorepo_shared_dedup",
        ]);
        blaze_sim::check(cfg, |tape| run_stream_exec_dst_case(tape, StreamExecPlant::None));
    }

    #[test]
    fn the_oracle_catches_stream_exec_skip_merkle_proof_check() {
        blaze_sim::control(
            Config::cases(256),
            "none",
            "skip-merkle-proof",
            "unverified tampered chunk was accepted",
            run_stream_exec_dst_tagged,
        );
    }

    #[test]
    fn the_oracle_catches_stream_exec_launch_before_startup_spine_complete() {
        blaze_sim::control(
            Config::cases(256),
            "none",
            "launch-before-startup-spine",
            "LaunchMainNow fired before 100% of StartupSpine",
            run_stream_exec_dst_tagged,
        );
    }

    #[test]
    fn the_oracle_catches_stream_exec_download_sibling_monorepo_packages() {
        blaze_sim::control(
            Config::cases(256),
            "none",
            "download-sibling-monorepo",
            "monorepo sibling bytes downloaded > 0",
            run_stream_exec_dst_tagged,
        );
    }

    #[test]
    fn the_oracle_catches_stream_exec_skip_header_attestation_check() {
        blaze_sim::control(
            Config::cases(256),
            "none",
            "skip-header-attestation",
            "unattested BZST01 header was accepted",
            run_stream_exec_dst_tagged,
        );
    }

    #[test]
    fn bzbt01_single_flight_incremental_decode_launches_before_eof_and_refuses_bad_magic() {
        let counting = Counting::new(TestHeap);
        BrandedAlloc::scope(&counting, |alloc| {
            let erased = Erased::new(&counting);
            let s0 = make_slot_bytes(71, 0, 64);
            let s1 = make_slot_bytes(71, 1, 64);
            let s2 = make_slot_bytes(71, 2, 64);
            let s3 = make_slot_bytes(71, 3, 64);
            let payloads = [
                SlotPayload { slot_id: 0, bytes: s0.as_slice(), shared_dep: false },
                SlotPayload { slot_id: 1, bytes: s1.as_slice(), shared_dep: false },
                SlotPayload { slot_id: 2, bytes: s2.as_slice(), shared_dep: false },
                SlotPayload { slot_id: 3, bytes: s3.as_slice(), shared_dep: false },
            ];
            let bundle = LinearGuard::new(
                must_ok(
                    pack_stream_bundle_with_chunk_size(
                        "boot-pkg",
                        "boot-bin",
                        TEST_TARGET,
                        &payloads,
                        &[0],
                        &[PgoSlotWeight { slot_id: 1, weight: 800 }],
                        cap_digest(71),
                        att_digest(71),
                        64,
                        alloc,
                    ),
                    "pack",
                ),
                |b| b.free(alloc),
            );
            let att_json = br#"{"predicateType":"https://slsa.dev/provenance/v1"}"#;
            let wire = LinearGuard::new(
                must_ok(with alloc = erased.handle() { encode_boot_stream(&bundle, att_json) }, "encode bzbt01"),
                |v| v.drop_with(erased.handle()),
            );
            assert!(wire.as_slice().starts_with(&BOOT_STREAM_MAGIC));

            // Feed 17 bytes at a time (arbitrary TCP/QUIC packet boundaries) with zero full-buffer barrier!
            let mut dec = LinearGuard::new(BootStreamDecoder::new(), |d| d.free(alloc));
            let mut machine_guard = LinearGuard::new(None::<StreamExecMachine<'_>>, |opt| {
                if let Some(m) = opt {
                    m.free(alloc);
                }
            });
            let mut actions = LinearGuard::new(
                CapVec::new(),
                |v: CapVec<StreamAction>| v.drop_with(erased.handle()),
            );
            let mut launched_at_byte: Option<usize> = None;
            let mut chunks_seen = 0usize;
            let mut saw_eof = false;

            let mut off = 0usize;
            while off < wire.len() {
                let end = (off + 17).min(wire.len());
                must_ok(dec.push_bytes(&wire.as_slice()[off..end], alloc), "push slice");
                off = end;
                while let Some(ev) = must_ok(dec.next_event(), "next_event") {
                    match ev {
                        BootStreamEvent::HeaderAndAttestation { header_bytes, attestation_json } => {
                            assert!(attestation_json == att_json);
                            let verified = must_ok(
                                verify_stream_header(header_bytes, true, alloc),
                                "verify bzst01 header",
                            );
                            let started = must_ok(
                                StreamExecMachine::start(verified, |_| false, alloc),
                                "start machine",
                            );
                            let StartOutcome { machine, actions: start_acts, .. } = started;
                            start_acts.drop_with(erased.handle());
                            if let Some(old) =
                                blaze_own::replace_linear(&mut *machine_guard, Some(machine))
                            {
                                old.free(alloc);
                            }
                        }
                        BootStreamEvent::Chunk { chunk_id, proof, payload } => {
                            chunks_seen += 1;
                            let Some(m) = machine_guard.as_mut() else {
                                panic!("chunk arrived before header");
                            };
                            actions.clear();
                            must_ok(
                                m.on_chunk_received(chunk_id, payload, &proof, &mut actions, alloc),
                                "verify chunk",
                            );
                            if launched_at_byte.is_none() && m.is_launched() {
                                launched_at_byte = Some(off);
                            }
                        }
                        BootStreamEvent::EndOfStream => {
                            saw_eof = true;
                        }
                    }
                }
            }
            assert!(saw_eof);
            assert!(dec.is_finished());
            assert!(chunks_seen == 4);
            // Launched IMMEDIATELY after StartupSpine chunk 0, well before full stream arrived!
            let Some(launch_byte) = launched_at_byte else {
                panic!("expected LaunchMainNow");
            };
            assert!(launch_byte < wire.len());
            assert!(machine_guard.as_ref().is_some_and(StreamExecMachine::is_complete));

            // Bad magic MUST fail immediately.
            let mut bad_dec = LinearGuard::new(BootStreamDecoder::new(), |d| d.free(alloc));
            must_ok(bad_dec.push_bytes(b"BADMAG\x01\x00\x00\x00", alloc), "push bad");
            assert!(matches!(bad_dec.next_event(), Err(StreamExecError::InvalidHeader)));
            assert!(bad_dec.has_failed());
        });
        counting.assert_empty();
    }

    #[test]
    fn pgo_ordered_spine_launches_main_in_one_rtt_vs_scattered_range_stalls() {
        let counting = Counting::new(TestHeap);
        BrandedAlloc::scope(&counting, |alloc| {
            let erased = Erased::new(&counting);
            // 24 lazy CodeRecord slots (64 B each). 6 slots form the startup call graph
            // mixing shared_dep and local functions, fed in scrambled input order.
            const N: usize = 24;
            let mut bufs = [SlotBytes::EMPTY; N];
            let mut i = 0usize;
            while i < N {
                bufs[i] = make_slot_bytes(88, u32::try_from(i).unwrap_or(0), 64);
                i += 1;
            }
            // Deliberately scrambled input order so slot IDs are scattered across the table.
            let input_order: [usize; N] = [
                17, 3, 21, 9, 0, 14, 6, 19, 11, 2, 23, 8, 15, 4, 20, 12, 1, 18, 7, 22, 10, 5, 16,
                13,
            ];
            let mut payloads = FixedVec::<SlotPayload<'_>, N>::new();
            for &sid_idx in &input_order {
                let sid = u32::try_from(sid_idx).unwrap_or(0);
                assert!(payloads.try_push(SlotPayload {
                    slot_id: sid,
                    bytes: bufs[sid_idx].as_slice(),
                    // Mix shared_dep=true and shared_dep=false inside the startup call graph.
                    shared_dep: sid_idx % 2 == 1,
                }).is_ok());
            }

            // PGO call-graph execution order during startup:
            // rank 0: slot 19 (main)
            // rank 1: slot 3 (shared runtime init, hot_entry_count=900)
            // rank 1: slot 14 (local arg parser, hot_entry_count=500 -> after slot 3 via hot tie-break)
            // rank 2: slot 7 (shared store open)
            // rank 3: slot 22 (JIT slot warm)
            // rank 4: slot 11 (shared enter_app)
            let expected_startup_call_graph: [u32; 6] = [19, 3, 14, 7, 22, 11];
            let profiles = [
                PgoStartupProfile { slot_id: 11, startup_rank: Some(4), hot_entry_count: 100 },
                PgoStartupProfile { slot_id: 14, startup_rank: Some(1), hot_entry_count: 500 },
                PgoStartupProfile { slot_id: 19, startup_rank: Some(0), hot_entry_count: 1000 },
                PgoStartupProfile { slot_id: 22, startup_rank: Some(3), hot_entry_count: 300 },
                PgoStartupProfile { slot_id: 3, startup_rank: Some(1), hot_entry_count: 900 },
                PgoStartupProfile { slot_id: 7, startup_rank: Some(2), hot_entry_count: 700 },
                PgoStartupProfile { slot_id: 5, startup_rank: None, hot_entry_count: 4000 },
                PgoStartupProfile { slot_id: 12, startup_rank: None, hot_entry_count: 2000 },
            ];

            // 1. Treatment: pack_pgo_ordered_spine places all 6 startup CodeRecords strictly in
            //    PGO call-graph execution order contiguously starting at byte offset 0!
            let pgo_bundle = LinearGuard::new(
                must_ok(
                    pack_pgo_ordered_spine(
                        &PgoSpinePackSpec {
                            package: "sol-pkg",
                            bin: "sol-bin",
                            target: TEST_TARGET,
                            slots: payloads.as_slice(),
                            profiles: &profiles,
                            cap_manifest_digest: cap_digest(88),
                            attestation_digest: att_digest(88),
                            max_chunk_bytes: 64,
                        },
                        alloc,
                    ),
                    "pack pgo spine",
                ),
                |b| b.free(alloc),
            );

            let pgo_hdr = must_ok(
                verify_stream_header(pgo_bundle.header_bytes(), true, alloc),
                "verify pgo hdr",
            );
            let pgo_hdr = LinearGuard::new(pgo_hdr, |header| header.free(alloc));
            let spine_range = must_ok(
                PgoSpinePlanner::verify_contiguous_offset_zero(&pgo_hdr),
                "contiguous offset-0 spine",
            );
            assert!(spine_range.offset == 0);
            assert!(spine_range.len == 6 * 64);
            assert!(pgo_hdr.startup_chunk_count() == 6);
            for (pos, &sid) in expected_startup_call_graph.iter().enumerate() {
                let cid = u32::try_from(pos).unwrap_or(0);
                assert!(pgo_hdr.chunk_for_slot(sid) == Some(cid));
                let desc = pgo_hdr.chunk(cid).expect("spine chunk");
                assert!(desc.priority == ChunkPriority::StartupSpine);
                assert!(desc.byte_offset == u64::try_from(pos * 64).unwrap_or(0));
            }

            // Cold run: 1 single sequential stream starting at byte offset 0 delivers the entire
            // contiguous StartupSpine prefix [0, startup_bytes) in 1 RTT!
            let mut pgo_run = LinearGuard::new(
                must_ok(
                    StreamExecMachine::start(LinearGuard::dismiss(pgo_hdr), |_| false, alloc),
                    "start pgo run",
                ),
                |s| s.free(alloc),
            );
            assert!(pgo_run.machine.startup_spine_byte_range() == Ok(spine_range));
            assert!(pgo_run.actions.len() == 1);
            assert!(matches!(
                pgo_run.actions.as_slice()[0],
                StreamAction::StartSequentialStream {
                    from_chunk: 0,
                    byte_range: ByteRange { offset: 0, .. }
                }
            ));

            let mut pgo_actions = LinearGuard::new(
                CapVec::new(),
                |v: CapVec<StreamAction>| v.drop_with(erased.handle()),
            );
            // RTT 1: deliver the single sequential offset-0 StartupSpine prefix (chunks 0..6).
            let mut pgo_rtts_to_launch_main = 1u32;
            for cid in 0u32..6u32 {
                pgo_actions.clear();
                must_ok(
                    pgo_run.machine.on_chunk_received(
                        cid,
                        pgo_bundle.chunk_bytes(cid).expect("pgo chunk"),
                        pgo_bundle.proof(cid).expect("pgo proof"),
                        &mut pgo_actions,
                        alloc,
                    ),
                    "pgo seq chunk",
                );
            }
            assert!(pgo_run.machine.is_launched());

            // Walk the entire startup call graph: ZERO PriorityRangeFetch stalls!
            let mut pgo_range_stalls = 0u32;
            for &sid in &expected_startup_call_graph {
                match must_ok(pgo_run.machine.on_lazy_slot_fault(sid, alloc), "pgo fault") {
                    FaultResolution::AlreadyMapped { .. } => {}
                    FaultResolution::PreemptAndPark { .. }
                    | FaultResolution::ParkedWaitingInFlight { .. } => {
                        pgo_range_stalls += 1;
                        pgo_rtts_to_launch_main += 1;
                    }
                }
            }
            assert!(pgo_range_stalls == 0);
            assert!(pgo_rtts_to_launch_main == 1);

            // 2. Causal control: scattered layout (only main/slot 19 is in StartupSpine; the other
            //    5 startup call-graph slots are scattered across ColdTail chunks at non-contiguous
            //    offsets throughout the binary).
            let scattered_bundle = LinearGuard::new(
                must_ok(
                    pack_stream_bundle_with_chunk_size(
                        "sol-pkg",
                        "sol-bin",
                        TEST_TARGET,
                        payloads.as_slice(),
                        &[19],
                        &[],
                        cap_digest(88),
                        att_digest(88),
                        64,
                        alloc,
                    ),
                    "pack scattered",
                ),
                |b| b.free(alloc),
            );
            let scat_hdr = must_ok(
                verify_stream_header(scattered_bundle.header_bytes(), true, alloc),
                "verify scat hdr",
            );
            let mut scat_run = LinearGuard::new(
                must_ok(StreamExecMachine::start(scat_hdr, |_| false, alloc), "start scat run"),
                |s| s.free(alloc),
            );
            // RTT 1 delivers only chunk 0 (offset-0 stub = slot 19).
            let mut scat_rtts_to_launch_main = 1u32;
            let mut scat_range_stalls = 0u32;
            pgo_actions.clear();
            must_ok(
                scat_run.machine.on_chunk_received(
                    0,
                    scattered_bundle.chunk_bytes(0).expect("scat chunk 0"),
                    scattered_bundle.proof(0).expect("scat proof 0"),
                    &mut pgo_actions,
                    alloc,
                ),
                "scat chunk 0",
            );
            // Executing the exact same startup call graph stalls on every scattered ColdTail slot!
            for &sid in &expected_startup_call_graph {
                match must_ok(scat_run.machine.on_lazy_slot_fault(sid, alloc), "scat fault") {
                    FaultResolution::AlreadyMapped { .. } => {}
                    FaultResolution::PreemptAndPark {
                        action: StreamAction::PriorityRangeFetch { chunk_id, .. },
                    } => {
                        scat_range_stalls += 1;
                        scat_rtts_to_launch_main += 1;
                        pgo_actions.clear();
                        must_ok(
                            scat_run.machine.on_chunk_received(
                                chunk_id,
                                scattered_bundle.chunk_bytes(chunk_id).expect("scat range chunk"),
                                scattered_bundle.proof(chunk_id).expect("scat range proof"),
                                &mut pgo_actions,
                                alloc,
                            ),
                            "scat range reply",
                        );
                    }
                    FaultResolution::PreemptAndPark { .. }
                    | FaultResolution::ParkedWaitingInFlight { .. } => {
                        panic!("unexpected fault resolution");
                    }
                }
            }
            // Causal proof: PGO-ordered spine launches in 1 RTT (0 stalls) vs scattered requiring
            // 6 RTTs (5 PriorityRangeFetch stalls)!
            assert!(scat_range_stalls == 5);
            assert!(scat_rtts_to_launch_main == 6);
            assert!(pgo_rtts_to_launch_main == 1 && pgo_rtts_to_launch_main < scat_rtts_to_launch_main);
        });
        counting.assert_empty();
    }
}
