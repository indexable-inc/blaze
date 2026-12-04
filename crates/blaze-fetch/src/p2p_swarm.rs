//! Cryptographic P2P Speed-Ranked Chunk Swarming Engine for `BZST01` Streaming Executables.
//!
//! Enforces `#![no_std]`, `#![forbid(unsafe_code)]`, `#![blaze::sans_io]`, zero `core::fmt`,
//! zero `as` casts, and zero stored allocators (flat CSR `UnmanagedVec` + `BrandedAlloc` +
//! `DropWith`):
//!
//! 1. **Speed-ranked predicted completion time ([`PeerStats::predicted_finish_us`]):**
//!    Ranks `OriginCdn` alongside discovered `LanPeer(PeerId)` and `WanPeer(PeerId)` using
//!    deterministic integer EWMA throughput (`ewma_kbps`) and latency (`ewma_rtt_us`):
//!    `predicted_finish_us(chunk_bytes) = ewma_rtt_us + ((in_flight_chunks + 1) * chunk_bytes * 1000) / max(ewma_kbps, 1)`.
//!    A fast 10 Gbps LAN teammate automatically beats a 100 Mbps WAN CDN, and a slow/congested
//!    peer dynamically loses traffic as EWMA adapts.
//! 2. **Compact availability advertising:**
//!    Peers advertise chunks via compact per-bundle bitsets OR `BLZBLM01` [`BloomHaveIndex`]
//!    blocks (reusing [`crate::remote_cas::bloom_blocks_might_have`], Rule 30).
//! 3. **Zero-trust cryptographic verification & peer banning (Rule 74 + Rule 3):**
//!    Every chunk from ANY peer is checked against `BLAKE3(chunk) == desc.digest` and
//!    [`verify_merkle_proof`] against `VerifiedStreamHeader::merkle_root` BEFORE mapping or
//!    seeding. An untrusted peer serving tampered bytes is permanently marked
//!    [`PeerState::BannedTamper`] (emitting [`StreamAction::BanPeer`]) with zero bytes mapped,
//!    and the chunk is immediately re-dispatched to the next fastest clean source. If `OriginCdn`
//!    itself serves tampered bytes (or no clean source remains), the scheduler aborts loudly with
//!    [`StreamExecError::SecurityRefusal`].
//! 4. **Priority-aware swarming, stall hedging, and immediate seeding (Rule 100):**
//!    - `StartupSpine` + lazy-slot `PriorityRangeFetch` chunks pick the lowest
//!      `predicted_finish_us` and hedge across the top-2 fastest distinct sources if a primary
//!      source stalls past `2 * ewma_rtt_us`.
//!    - `HotCore` + `ColdTail` fan out parallel in-flight chunk fetches across ALL active peers +
//!      `OriginCdn` proportional to measured `ewma_kbps`.
//!    - Every verified chunk immediately emits [`StreamAction::AdvertiseLocalChunk`] for instant
//!      zero-barrier LAN/swarm seeding.

#![blaze::sans_io]
#![forbid(unsafe_code)]

use core::alloc::Allocator;
use core::cmp::Ordering;

use blaze_own::{BrandedAlloc, DropWith, FixedString, LinearGuard, UnmanagedVec};
use blaze_text::{DebugForm, Put, Show, Writes};

use crate::remote_cas::{BloomBlock, BloomHaveIndex, bloom_blocks_might_have};
use crate::stream_exec::{
    ChunkDesc, ChunkPriority, ChunkState, FaultResolution, LaunchMode, MAX_URL_BYTES, MerkleProof,
    SecurityFailure, StartOutcome, StreamAction, StreamExecError, StreamExecMachine,
    VerifiedStreamHeader, verify_merkle_proof,
};

/// Upper bound on registered peers per streaming run (Rule 18).
pub const MAX_SWARM_PEERS: usize = 256;

/// Default `OriginCdn` initial throughput estimate (12,500 kB/s = 100 Mbps).
pub const DEFAULT_ORIGIN_KBPS: u64 = 12_500;
/// Default `OriginCdn` initial RTT estimate (25 ms = 25,000 us).
pub const DEFAULT_ORIGIN_RTT_US: u64 = 25_000;
/// Default `LanPeer` initial throughput estimate (250,000 kB/s = 2 Gbps).
pub const DEFAULT_LAN_PEER_KBPS: u64 = 250_000;
/// Default `LanPeer` initial RTT estimate (300 us).
pub const DEFAULT_LAN_PEER_RTT_US: u64 = 300;
/// Default `WanPeer` initial throughput estimate (25,000 kB/s = 200 Mbps).
pub const DEFAULT_WAN_PEER_KBPS: u64 = 25_000;
/// Default `WanPeer` initial RTT estimate (15 ms = 15,000 us).
pub const DEFAULT_WAN_PEER_RTT_US: u64 = 15_000;

/// Unique identifier of a P2P swarm peer within one streaming execution session (Rule 73).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct PeerId(pub u32);

impl Show for PeerId {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        out.str("peer#").int(self.0);
    }
}

impl DebugForm for PeerId {
    fn debug<P: Put + ?Sized>(&self, out: &mut P) {
        self.show(out);
    }
}

/// Source from which a `BZST01` chunk may be fetched.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub enum ChunkSource {
    OriginCdn,
    LanPeer(PeerId),
    WanPeer(PeerId),
}

impl ChunkSource {
    #[inline]
    const fn rank_tiebreak(self) -> (u8, u32) {
        match self {
            ChunkSource::LanPeer(id) => (0, id.0),
            ChunkSource::WanPeer(id) => (1, id.0),
            ChunkSource::OriginCdn => (2, 0),
        }
    }
}

impl Show for ChunkSource {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match *self {
            ChunkSource::OriginCdn => {
                out.str("OriginCdn");
            }
            ChunkSource::LanPeer(id) => {
                out.str("LanPeer(").show(&id).str(")");
            }
            ChunkSource::WanPeer(id) => {
                out.str("WanPeer(").show(&id).str(")");
            }
        }
    }
}

impl DebugForm for ChunkSource {
    fn debug<P: Put + ?Sized>(&self, out: &mut P) {
        self.show(out);
    }
}

/// Health and trust state of a swarm peer.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum PeerState {
    Active,
    Slowed,
    BannedTamper,
}

impl Show for PeerState {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match *self {
            PeerState::Active => out.str("Active"),
            PeerState::Slowed => out.str("Slowed"),
            PeerState::BannedTamper => out.str("BannedTamper"),
        };
    }
}

impl DebugForm for PeerState {
    fn debug<P: Put + ?Sized>(&self, out: &mut P) {
        self.show(out);
    }
}

/// Cryptographic reason an untrusted peer was permanently banned (`PeerState::BannedTamper`).
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum BanReason {
    ChunkLengthMismatch,
    ChunkDigestMismatch,
    InvalidMerkleProof,
}

impl Show for BanReason {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match *self {
            BanReason::ChunkLengthMismatch => out.str("ChunkLengthMismatch"),
            BanReason::ChunkDigestMismatch => out.str("ChunkDigestMismatch"),
            BanReason::InvalidMerkleProof => out.str("InvalidMerkleProof"),
        };
    }
}

impl DebugForm for BanReason {
    fn debug<P: Put + ?Sized>(&self, out: &mut P) {
        self.show(out);
    }
}

/// Deterministic integer EWMA speed, latency, concurrency, and trust state for one chunk source.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct PeerStats {
    /// Measured EWMA throughput in kB/s (`bytes / ms`, clamped `>= 1`).
    pub ewma_kbps: u64,
    /// Measured EWMA round-trip / TTFB latency in microseconds (clamped `>= 1`).
    pub ewma_rtt_us: u64,
    /// Currently in-flight chunk fetches assigned to this source.
    pub in_flight_chunks: u32,
    /// Maximum concurrent in-flight chunk fetches permitted for this source.
    pub max_in_flight: u32,
    /// Total chunks cryptographically verified from this source during this run.
    pub verified_chunks: u64,
    /// Current health/trust state.
    pub state: PeerState,
}

impl PeerStats {
    /// Default conservative stats for `OriginCdn` (100 Mbps, 25 ms RTT, max 8 in-flight).
    pub const fn default_origin_cdn() -> PeerStats {
        PeerStats {
            ewma_kbps: DEFAULT_ORIGIN_KBPS,
            ewma_rtt_us: DEFAULT_ORIGIN_RTT_US,
            in_flight_chunks: 0,
            max_in_flight: 8,
            verified_chunks: 0,
            state: PeerState::Active,
        }
    }

    /// Default stats for a discovered LAN teammate (2 Gbps, 0.3 ms RTT, max 16 in-flight).
    pub const fn default_lan_peer() -> PeerStats {
        PeerStats {
            ewma_kbps: DEFAULT_LAN_PEER_KBPS,
            ewma_rtt_us: DEFAULT_LAN_PEER_RTT_US,
            in_flight_chunks: 0,
            max_in_flight: 16,
            verified_chunks: 0,
            state: PeerState::Active,
        }
    }

    /// Default stats for a WAN peer (200 Mbps, 15 ms RTT, max 8 in-flight).
    pub const fn default_wan_peer() -> PeerStats {
        PeerStats {
            ewma_kbps: DEFAULT_WAN_PEER_KBPS,
            ewma_rtt_us: DEFAULT_WAN_PEER_RTT_US,
            in_flight_chunks: 0,
            max_in_flight: 8,
            verified_chunks: 0,
            state: PeerState::Active,
        }
    }

    /// Speed-based predicted completion time in microseconds for fetching `chunk_bytes`:
    ///
    /// `ewma_rtt_us + ((in_flight_chunks + 1) * chunk_bytes * 1000) / max(ewma_kbps, 1)`.
    ///
    /// `Slowed` peers receive a `2x` latency penalty until they deliver a fast verified chunk;
    /// `BannedTamper` peers return `u64::MAX`.
    #[inline]
    pub fn predicted_finish_us(&self, chunk_bytes: u64) -> u64 {
        if matches!(self.state, PeerState::BannedTamper) {
            return u64::MAX;
        }
        let denom = if self.ewma_kbps == 0 { 1 } else { self.ewma_kbps };
        let queued = u64::from(self.in_flight_chunks).saturating_add(1);
        let transfer_us = queued
            .saturating_mul(chunk_bytes)
            .saturating_mul(1000)
            / denom;
        let base = self.ewma_rtt_us.saturating_add(transfer_us);
        if matches!(self.state, PeerState::Slowed) {
            base.saturating_mul(2)
        } else {
            base
        }
    }

    /// Effective concurrency ceiling scaled by health state (still `>= 1` unless banned).
    #[inline]
    pub const fn effective_max_in_flight(&self) -> u32 {
        match self.state {
            PeerState::BannedTamper => 0,
            PeerState::Slowed => 1,
            PeerState::Active => {
                if self.max_in_flight == 0 {
                    1
                } else {
                    self.max_in_flight
                }
            }
        }
    }

    /// Updates integer EWMA throughput (`ewma_kbps`) and latency (`ewma_rtt_us`) after a
    /// cryptographically verified chunk delivery (alpha = 1/4 for rapid stall adaptation).
    #[inline]
    pub fn record_verified_delivery(&mut self, chunk_bytes: u64, elapsed_us: u64) {
        let elapsed = if elapsed_us == 0 { 1 } else { elapsed_us };
        let sample_kbps = chunk_bytes.saturating_mul(1000) / elapsed;
        let sample_kbps = if sample_kbps == 0 { 1 } else { sample_kbps };
        let prev_rtt = if self.ewma_rtt_us == 0 { 1 } else { self.ewma_rtt_us };

        // Mark slowed if delivery took more than 2x the previous EWMA RTT; recover if fast.
        if !matches!(self.state, PeerState::BannedTamper) {
            if elapsed > prev_rtt.saturating_mul(2) && sample_kbps < self.ewma_kbps / 2 {
                self.state = PeerState::Slowed;
            } else if matches!(self.state, PeerState::Slowed) && elapsed <= prev_rtt.saturating_mul(2) {
                self.state = PeerState::Active;
            }
        }

        let next_kbps = self.ewma_kbps.saturating_mul(3).saturating_add(sample_kbps) / 4;
        self.ewma_kbps = if next_kbps == 0 { 1 } else { next_kbps };

        let next_rtt = prev_rtt.saturating_mul(3).saturating_add(elapsed) / 4;
        self.ewma_rtt_us = if next_rtt == 0 { 1 } else { next_rtt };

        self.verified_chunks = self.verified_chunks.saturating_add(1);
    }
}

/// Planted-bug controls for the `blaze-sim` DST oracle (Rules 43 & 53).
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum SwarmPlant {
    None,
    /// Planted bug: skip BLAKE3 + Merkle proof verification on peer-delivered chunks.
    SkipPeerMerkleCheck,
    /// Planted bug: ignore `predicted_finish_us` and always dispatch to `OriginCdn` first.
    IgnorePeerSpeed,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum AvailabilitySpan {
    All,
    Bitset { word_offset: u32, word_len: u32, chunk_count: u32 },
    Bloom { block_offset: u32, block_count: u32 },
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct PeerEntry {
    id: PeerId,
    is_lan: bool,
    endpoint: FixedString<MAX_URL_BYTES>,
    stats: PeerStats,
    availability: AvailabilitySpan,
}

impl PeerEntry {
    #[inline]
    const fn source(&self) -> ChunkSource {
        if self.is_lan {
            ChunkSource::LanPeer(self.id)
        } else {
            ChunkSource::WanPeer(self.id)
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct InFlightChunk {
    primary: Option<ChunkSource>,
    primary_dispatched_us: u64,
    hedge: Option<ChunkSource>,
    preempted: bool,
}

impl InFlightChunk {
    const EMPTY: InFlightChunk = InFlightChunk {
        primary: None,
        primary_dispatched_us: 0,
        hedge: None,
        preempted: false,
    };
}

/// Named return value of [`SwarmPeerScheduler::start`] (Rule 73: no anonymous tuples).
#[blaze::linear]
pub struct SwarmStartOutcome<'id> {
    pub scheduler: SwarmPeerScheduler<'id>,
    pub actions: UnmanagedVec<'id, StreamAction>,
    pub launch_mode: LaunchMode,
}

impl<'id> SwarmStartOutcome<'id> {
    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        let SwarmStartOutcome { scheduler, actions, .. } = self;
        let _g = LinearGuard::new(actions, move |v| v.free(alloc));
        scheduler.free(alloc);
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for SwarmStartOutcome<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

/// Cryptographic P2P speed-ranked chunk scheduler over [`StreamExecMachine`].
#[blaze::linear]
pub struct SwarmPeerScheduler<'id> {
    machine: StreamExecMachine<'id>,
    origin_stats: PeerStats,
    peers: UnmanagedVec<'id, PeerEntry>,
    bitset_words: UnmanagedVec<'id, u64>,
    bloom_blocks: UnmanagedVec<'id, BloomBlock>,
    in_flight: UnmanagedVec<'id, InFlightChunk>,
    hedges_emitted: u64,
    peers_banned: u64,
    advertised_chunks: u64,
    plant: SwarmPlant,
}

impl<'id> SwarmPeerScheduler<'id> {
    /// Starts a new P2P speed-ranked chunk scheduler from a Rule-74 [`VerifiedStreamHeader`].
    pub fn start<A: Allocator>(
        verified_header: VerifiedStreamHeader<'id>,
        local_store_has_chunk: impl FnMut(&[u8; 32]) -> bool,
        origin_stats: PeerStats,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<SwarmStartOutcome<'id>, StreamExecError> {
        Self::start_inner(
            verified_header,
            local_store_has_chunk,
            origin_stats,
            SwarmPlant::None,
            alloc,
        )
    }

    #[cfg(test)]
    pub(crate) fn start_planted<A: Allocator>(
        verified_header: VerifiedStreamHeader<'id>,
        local_store_has_chunk: impl FnMut(&[u8; 32]) -> bool,
        origin_stats: PeerStats,
        plant: SwarmPlant,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<SwarmStartOutcome<'id>, StreamExecError> {
        Self::start_inner(verified_header, local_store_has_chunk, origin_stats, plant, alloc)
    }

    fn start_inner<A: Allocator>(
        verified_header: VerifiedStreamHeader<'id>,
        local_store_has_chunk: impl FnMut(&[u8; 32]) -> bool,
        origin_stats: PeerStats,
        plant: SwarmPlant,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<SwarmStartOutcome<'id>, StreamExecError> {
        #[cfg(test)]
        let start_outcome = if plant == SwarmPlant::SkipPeerMerkleCheck {
            StreamExecMachine::start_planted(
                verified_header,
                local_store_has_chunk,
                crate::stream_exec::StreamExecPlant::SkipMerkleProofCheck,
                alloc,
            )?
        } else {
            StreamExecMachine::start(verified_header, local_store_has_chunk, alloc)?
        };
        #[cfg(not(test))]
        let start_outcome = StreamExecMachine::start(verified_header, local_store_has_chunk, alloc)?;

        let StartOutcome { machine, actions, launch_mode } = start_outcome;
        let machine_guard = LinearGuard::new(machine, move |m| m.free(alloc));
        let mut actions_guard = LinearGuard::new(actions, move |v| v.free(alloc));

        let chunk_count = machine_guard.header().chunks().len();
        let in_flight = LinearGuard::new(
            UnmanagedVec::try_from_elem_in(alloc, InFlightChunk::EMPTY, chunk_count)
                .map_err(|_| StreamExecError::AllocFailure)?,
            move |v: UnmanagedVec<'id, InFlightChunk>| v.free(alloc),
        );

        // Immediately advertise locally verified chunks so LAN peers can pull them with 0 barrier.
        let mut advertised_chunks = 0u64;
        for desc in machine_guard.header().chunks() {
            if machine_guard.chunk_state(desc.chunk_id) == Some(ChunkState::VerifiedAndMapped) {
                actions_guard
                    .try_push(
                        alloc,
                        StreamAction::AdvertiseLocalChunk {
                            digest: desc.digest,
                            chunk_id: desc.chunk_id,
                        },
                    )
                    .map_err(|_| StreamExecError::AllocFailure)?;
                advertised_chunks = advertised_chunks.saturating_add(1);
            }
        }

        let scheduler = SwarmPeerScheduler {
            machine: LinearGuard::dismiss(machine_guard),
            origin_stats,
            peers: UnmanagedVec::new(),
            bitset_words: UnmanagedVec::new(),
            bloom_blocks: UnmanagedVec::new(),
            in_flight: LinearGuard::dismiss(in_flight),
            hedges_emitted: 0,
            peers_banned: 0,
            advertised_chunks,
            plant,
        };
        Ok(SwarmStartOutcome {
            scheduler,
            actions: LinearGuard::dismiss(actions_guard),
            launch_mode,
        })
    }

    /// Registers a peer that holds all chunks of the target bundle (e.g. full LAN mirror).
    pub fn register_peer_full<A: Allocator>(
        &mut self,
        id: PeerId,
        is_lan: bool,
        endpoint: &str,
        stats: PeerStats,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<(), StreamExecError> {
        self.register_peer_span(id, is_lan, endpoint, stats, AvailabilitySpan::All, alloc)
    }

    /// Registers a peer with a compact per-bundle chunk bitset (`bit (chunk_id % 64)` in
    /// `words[chunk_id / 64]` indicates possession).
    pub fn register_peer_bitset<A: Allocator>(
        &mut self,
        id: PeerId,
        is_lan: bool,
        endpoint: &str,
        stats: PeerStats,
        words: &[u64],
        chunk_count: u32,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<(), StreamExecError> {
        let word_offset = u32::try_from(self.bitset_words.len())
            .map_err(|_| StreamExecError::AllocFailure)?;
        let word_len = u32::try_from(words.len()).map_err(|_| StreamExecError::AllocFailure)?;
        self.bitset_words
            .try_extend_from_slice(alloc, words)
            .map_err(|_| StreamExecError::AllocFailure)?;
        self.register_peer_span(
            id,
            is_lan,
            endpoint,
            stats,
            AvailabilitySpan::Bitset { word_offset, word_len, chunk_count },
            alloc,
        )
    }

    /// Registers a peer advertising chunk availability via a `BLZBLM01` [`BloomHaveIndex`].
    pub fn register_peer_bloom<A: Allocator>(
        &mut self,
        id: PeerId,
        is_lan: bool,
        endpoint: &str,
        stats: PeerStats,
        bloom: &BloomHaveIndex<'_>,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<(), StreamExecError> {
        let blocks = bloom.blocks();
        let block_offset = u32::try_from(self.bloom_blocks.len())
            .map_err(|_| StreamExecError::AllocFailure)?;
        let block_count =
            u32::try_from(blocks.len()).map_err(|_| StreamExecError::AllocFailure)?;
        self.bloom_blocks
            .try_extend_from_slice(alloc, blocks)
            .map_err(|_| StreamExecError::AllocFailure)?;
        self.register_peer_span(
            id,
            is_lan,
            endpoint,
            stats,
            AvailabilitySpan::Bloom { block_offset, block_count },
            alloc,
        )
    }

    fn register_peer_span<A: Allocator>(
        &mut self,
        id: PeerId,
        is_lan: bool,
        endpoint: &str,
        stats: PeerStats,
        availability: AvailabilitySpan,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<(), StreamExecError> {
        if self.peers.len() >= MAX_SWARM_PEERS {
            return Err(StreamExecError::AllocFailure);
        }
        let ep = store_peer_endpoint(endpoint)?;
        // Replace existing peer with same ID if re-registered, else append.
        for existing in self.peers.as_mut_slice() {
            if existing.id == id {
                existing.is_lan = is_lan;
                existing.endpoint = ep;
                existing.stats = stats;
                existing.availability = availability;
                return Ok(());
            }
        }
        self.peers
            .try_push(alloc, PeerEntry { id, is_lan, endpoint: ep, stats, availability })
            .map_err(|_| StreamExecError::AllocFailure)
    }

    /// Plans the next speed-ranked batch of `StreamAction::FetchChunkFrom` actions at `now_us`:
    ///
    /// 1. Hedges any in-flight `StartupSpine` or preempted lazy-slot chunk stalled past
    ///    `2 * primary.ewma_rtt_us` onto the fastest distinct clean source.
    /// 2. Dispatches unmapped `StartupSpine` and preempted lazy-slot chunks to the source with the
    ///    lowest [`PeerStats::predicted_finish_us`].
    /// 3. Fans out parallel `HotCore` -> `ColdTail` fetches across ALL active peers + `OriginCdn`
    ///    up to each source's `effective_max_in_flight()` (proportional to speed via
    ///    `predicted_finish_us`).
    pub fn plan_next_fetches<A: Allocator>(
        &mut self,
        now_us: u64,
        out_actions: &mut UnmanagedVec<'id, StreamAction>,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<usize, StreamExecError> {
        if self.machine.is_halted() || self.machine.is_complete() {
            return Ok(0);
        }
        let mut emitted = 0usize;
        let chunk_count = self.machine.header().chunks().len();

        // Phase A: Hedge stalled StartupSpine or preempted lazy-slot chunks onto top-2 distinct source.
        let mut ci = 0usize;
        while ci < chunk_count {
            let desc = self.machine.header().chunks()[ci];
            let state = self.machine.chunk_state(desc.chunk_id);
            let slot = self.in_flight.as_slice()[ci];
            let is_urgent = desc.priority == ChunkPriority::StartupSpine || slot.preempted;
            if is_urgent
                && state != Some(ChunkState::VerifiedAndMapped)
                && let Some(primary_src) = slot.primary
                && slot.hedge.is_none()
            {
                let primary_rtt = self.source_stats(primary_src).map_or(1, |s| s.ewma_rtt_us.max(1));
                let elapsed = now_us.saturating_sub(slot.primary_dispatched_us);
                if elapsed >= primary_rtt.saturating_mul(2) {
                    // Mark stalled peer Slowed so subsequent traffic shifts away immediately.
                    if let Some(p) = self.peer_mut(primary_src)
                        && p.stats.state == PeerState::Active
                    {
                        p.stats.state = PeerState::Slowed;
                    }
                    if let Some(hedge_src) = self.pick_fastest_source(&desc, Some(primary_src)) {
                        self.increment_in_flight(hedge_src);
                        self.in_flight.as_mut_slice()[ci].hedge = Some(hedge_src);
                        self.hedges_emitted = self.hedges_emitted.saturating_add(1);
                        out_actions
                            .try_push(
                                alloc,
                                StreamAction::FetchChunkFrom {
                                    source: hedge_src,
                                    chunk_id: desc.chunk_id,
                                    byte_offset: desc.byte_offset,
                                    byte_len: desc.byte_len,
                                    hedged: true,
                                },
                            )
                            .map_err(|_| StreamExecError::AllocFailure)?;
                        emitted += 1;
                    }
                }
            }
            ci += 1;
        }

        // Phase B: Dispatch urgent (preempted lazy-slot + StartupSpine) chunks first, then
        // HotCore (.blzpgo-ordered) and ColdTail in strict priority order across all active peers.
        for pass in 0u8..2u8 {
            let mut idx = 0usize;
            while idx < chunk_count {
                let desc = self.machine.header().chunks()[idx];
                let state = self.machine.chunk_state(desc.chunk_id);
                if state == Some(ChunkState::VerifiedAndMapped) {
                    idx += 1;
                    continue;
                }
                let flight = self.in_flight.as_slice()[idx];
                if flight.primary.is_some() {
                    idx += 1;
                    continue;
                }
                let is_urgent = desc.priority == ChunkPriority::StartupSpine || flight.preempted;
                let want_now = match pass {
                    0 => is_urgent,
                    _ => !is_urgent,
                };
                if !want_now {
                    idx += 1;
                    continue;
                }
                let Some(best_src) = self.pick_fastest_source(&desc, None) else {
                    // All eligible sources are currently saturated at `effective_max_in_flight`.
                    idx += 1;
                    continue;
                };
                self.increment_in_flight(best_src);
                self.in_flight.as_mut_slice()[idx].primary = Some(best_src);
                self.in_flight.as_mut_slice()[idx].primary_dispatched_us = now_us;
                out_actions
                    .try_push(
                        alloc,
                        StreamAction::FetchChunkFrom {
                            source: best_src,
                            chunk_id: desc.chunk_id,
                            byte_offset: desc.byte_offset,
                            byte_len: desc.byte_len,
                            hedged: false,
                        },
                    )
                    .map_err(|_| StreamExecError::AllocFailure)?;
                emitted += 1;
                idx += 1;
            }
        }

        Ok(emitted)
    }

    /// Handles a lazy-slot fault from `blaze-launch-rt`: parks the slot in [`StreamExecMachine`]
    /// and immediately dispatches a speed-ranked `FetchChunkFrom` (plus `PriorityRangeFetch`) if
    /// the chunk is not yet in flight.
    pub fn on_lazy_slot_fault<A: Allocator>(
        &mut self,
        slot_id: u32,
        now_us: u64,
        out_actions: &mut UnmanagedVec<'id, StreamAction>,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<FaultResolution, StreamExecError> {
        let resolution = self.machine.on_lazy_slot_fault(slot_id, alloc)?;
        if let FaultResolution::PreemptAndPark { action } = resolution {
            if let StreamAction::PriorityRangeFetch { chunk_id, byte_offset, byte_len } = action {
                let ci = usize::try_from(chunk_id).unwrap_or(usize::MAX);
                let mut needs_dispatch = false;
                if let Some(slot) = self.in_flight.as_mut_slice().get_mut(ci) {
                    slot.preempted = true;
                    needs_dispatch = slot.primary.is_none();
                }
                if needs_dispatch
                    && let Some(desc) = self.machine.header().chunk(chunk_id).copied()
                    && let Some(best) = self.pick_fastest_source(&desc, None)
                {
                    self.increment_in_flight(best);
                    self.in_flight.as_mut_slice()[ci].primary = Some(best);
                    self.in_flight.as_mut_slice()[ci].primary_dispatched_us = now_us;
                    out_actions
                        .try_push(
                            alloc,
                            StreamAction::FetchChunkFrom {
                                source: best,
                                chunk_id,
                                byte_offset,
                                byte_len,
                                hedged: false,
                            },
                        )
                        .map_err(|_| StreamExecError::AllocFailure)?;
                }
            }
        }
        Ok(resolution)
    }

    /// Processes a chunk received from `source` after `elapsed_us` microseconds.
    ///
    /// - Verifies byte length, constant-time BLAKE3 digest, and [`MerkleProof`] against
    ///   `VerifiedStreamHeader::merkle_root` BEFORE mapping any byte (Rule 74).
    /// - Tampered untrusted peer -> permanently marks `PeerState::BannedTamper`, emits
    ///   [`StreamAction::BanPeer`], maps ZERO bytes, and immediately re-dispatches the chunk to
    ///   the next fastest clean source!
    /// - Tampered `OriginCdn` (or zero clean sources remaining) -> immediate hard
    ///   [`StreamExecError::SecurityRefusal`] (Rule 3).
    /// - Verified chunk -> updates integer EWMA speed/RTT stats, advances [`StreamExecMachine`],
    ///   and immediately emits [`StreamAction::AdvertiseLocalChunk`] for zero-barrier seeding!
    #[expect(clippy::too_many_arguments, reason = "explicit sans-IO event inputs and branded allocator")]
    pub fn on_chunk_received_from<A: Allocator>(
        &mut self,
        source: ChunkSource,
        chunk_id: u32,
        bytes: &[u8],
        merkle_proof: &MerkleProof,
        elapsed_us: u64,
        now_us: u64,
        out_actions: &mut UnmanagedVec<'id, StreamAction>,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<(), StreamExecError> {
        if self.machine.is_halted() {
            return Err(StreamExecError::MachineHalted);
        }
        let chunk_count = self.machine.header().chunk_count();
        let Some(desc) = self.machine.header().chunk(chunk_id).copied() else {
            return Err(StreamExecError::UnknownChunkId { chunk_id, chunk_count });
        };
        let ci = usize::try_from(chunk_id)
            .map_err(|_| StreamExecError::UnknownChunkId { chunk_id, chunk_count })?;

        // Release this source's in-flight slot for `chunk_id`.
        let mut released_slot = false;
        if let Some(flight) = self.in_flight.as_mut_slice().get_mut(ci) {
            if flight.primary == Some(source) {
                flight.primary = None;
                released_slot = true;
            } else if flight.hedge == Some(source) {
                flight.hedge = None;
                released_slot = true;
            }
        }
        if released_slot {
            self.decrement_in_flight(source);
        }

        // Verify cryptographically BEFORE accepting, rewarding EWMA, or calling StreamExecMachine.
        if self.plant != SwarmPlant::SkipPeerMerkleCheck {
            let expected_len = usize::try_from(desc.byte_len).unwrap_or(usize::MAX);
            let failure_reason = if bytes.len() != expected_len {
                Some(BanReason::ChunkLengthMismatch)
            } else {
                let actual = blaze_ids::b3::hash(bytes);
                if !ct_eq_32(&actual, &desc.digest) {
                    Some(BanReason::ChunkDigestMismatch)
                } else if !verify_merkle_proof(
                    chunk_id,
                    &desc.digest,
                    merkle_proof,
                    &self.machine.header().merkle_root(),
                    chunk_count,
                ) {
                    Some(BanReason::InvalidMerkleProof)
                } else {
                    None
                }
            };

            if let Some(reason) = failure_reason {
                match source {
                    ChunkSource::LanPeer(peer_id) | ChunkSource::WanPeer(peer_id) => {
                        self.ban_peer(peer_id);
                        out_actions
                            .try_push(alloc, StreamAction::BanPeer { peer: peer_id, reason })
                            .map_err(|_| StreamExecError::AllocFailure)?;
                        // Immediately re-dispatch if chunk is still unmapped and no clean fetch is in flight.
                        if self.machine.chunk_state(chunk_id) != Some(ChunkState::VerifiedAndMapped) {
                            let flight = self.in_flight.as_slice()[ci];
                            if flight.primary.is_none() && flight.hedge.is_none() {
                                if let Some(next_src) = self.pick_fastest_source(&desc, None) {
                                    self.increment_in_flight(next_src);
                                    self.in_flight.as_mut_slice()[ci].primary = Some(next_src);
                                    self.in_flight.as_mut_slice()[ci].primary_dispatched_us = now_us;
                                    out_actions
                                        .try_push(
                                            alloc,
                                            StreamAction::FetchChunkFrom {
                                                source: next_src,
                                                chunk_id: desc.chunk_id,
                                                byte_offset: desc.byte_offset,
                                                byte_len: desc.byte_len,
                                                hedged: false,
                                            },
                                        )
                                        .map_err(|_| StreamExecError::AllocFailure)?;
                                } else if self.origin_stats.state == PeerState::BannedTamper {
                                    return Err(StreamExecError::SecurityRefusal(
                                        security_failure_for(chunk_id, desc.byte_len, bytes.len(), reason),
                                    ));
                                }
                            }
                        }
                        return Ok(());
                    }
                    ChunkSource::OriginCdn => {
                        self.origin_stats.state = PeerState::BannedTamper;
                        // Delegate into `StreamExecMachine::on_chunk_received` so the machine also
                        // halts and emits the exact canonical `SecurityRefusal` error.
                        return self
                            .machine
                            .on_chunk_received(chunk_id, bytes, merkle_proof, out_actions, alloc);
                    }
                }
            }
        }

        // Cryptographically verified: update integer EWMA speed/RTT stats for this source.
        self.record_verified_stats(source, u64::from(desc.byte_len), elapsed_us);

        // If a losing hedge leg arrived after the chunk was already mapped, ignore silently.
        if self.machine.chunk_state(chunk_id) == Some(ChunkState::VerifiedAndMapped) {
            return Ok(());
        }

        // Clear any remaining secondary hedge accounting for this now-completed chunk.
        let mut leftover_primary = None;
        let mut leftover_hedge = None;
        if let Some(flight) = self.in_flight.as_mut_slice().get_mut(ci) {
            leftover_primary = flight.primary.take();
            leftover_hedge = flight.hedge.take();
        }
        if let Some(src) = leftover_primary {
            self.decrement_in_flight(src);
        }
        if let Some(src) = leftover_hedge {
            self.decrement_in_flight(src);
        }

        self.machine
            .on_chunk_received(chunk_id, bytes, merkle_proof, out_actions, alloc)?;

        // Rule 100: immediately advertise the newly verified chunk for LAN/swarm P2P seeding!
        out_actions
            .try_push(
                alloc,
                StreamAction::AdvertiseLocalChunk { digest: desc.digest, chunk_id },
            )
            .map_err(|_| StreamExecError::AllocFailure)?;
        self.advertised_chunks = self.advertised_chunks.saturating_add(1);
        Ok(())
    }

    /// Selects the active non-banned source (excluding `exclude`) that holds `desc`, has spare
    /// concurrency (`in_flight_chunks < effective_max_in_flight()`), and minimizes
    /// [`PeerStats::predicted_finish_us`].
    fn pick_fastest_source(
        &self,
        desc: &ChunkDesc,
        exclude: Option<ChunkSource>,
    ) -> Option<ChunkSource> {
        let chunk_bytes = u64::from(desc.byte_len);

        // Planted-bug control: ignore peer speed and always pick OriginCdn first when available.
        if self.plant == SwarmPlant::IgnorePeerSpeed {
            if exclude != Some(ChunkSource::OriginCdn)
                && self.origin_stats.state != PeerState::BannedTamper
                && self.origin_stats.in_flight_chunks < self.origin_stats.effective_max_in_flight()
            {
                return Some(ChunkSource::OriginCdn);
            }
        }

        let mut best: Option<(ChunkSource, u64, u64, u64)> = None;

        // Evaluate `OriginCdn` (holds 100% of bundle chunks).
        if exclude != Some(ChunkSource::OriginCdn)
            && self.origin_stats.state != PeerState::BannedTamper
            && self.origin_stats.in_flight_chunks < self.origin_stats.effective_max_in_flight()
        {
            let eta = self.origin_stats.predicted_finish_us(chunk_bytes);
            best = Some((
                ChunkSource::OriginCdn,
                eta,
                self.origin_stats.ewma_kbps,
                self.origin_stats.ewma_rtt_us,
            ));
        }

        // Evaluate every registered non-banned peer that advertises `desc`.
        for peer in self.peers.as_slice() {
            let src = peer.source();
            if exclude == Some(src) {
                continue;
            }
            if peer.stats.state == PeerState::BannedTamper {
                continue;
            }
            if peer.stats.in_flight_chunks >= peer.stats.effective_max_in_flight() {
                continue;
            }
            if !self.peer_has_chunk(peer, desc) {
                continue;
            }
            let eta = peer.stats.predicted_finish_us(chunk_bytes);
            let better = match best {
                None => true,
                Some((best_src, best_eta, best_kbps, best_rtt)) => {
                    match eta.cmp(&best_eta) {
                        Ordering::Less => true,
                        Ordering::Greater => false,
                        Ordering::Equal => match peer.stats.ewma_kbps.cmp(&best_kbps) {
                            Ordering::Greater => true,
                            Ordering::Less => false,
                            Ordering::Equal => match peer.stats.ewma_rtt_us.cmp(&best_rtt) {
                                Ordering::Less => true,
                                Ordering::Greater => false,
                                Ordering::Equal => {
                                    src.rank_tiebreak() < best_src.rank_tiebreak()
                                }
                            },
                        },
                    }
                }
            };
            if better {
                best = Some((src, eta, peer.stats.ewma_kbps, peer.stats.ewma_rtt_us));
            }
        }

        best.map(|(src, _, _, _)| src)
    }

    fn peer_has_chunk(&self, peer: &PeerEntry, desc: &ChunkDesc) -> bool {
        match peer.availability {
            AvailabilitySpan::All => true,
            AvailabilitySpan::Bitset { word_offset, word_len, chunk_count } => {
                if desc.chunk_id >= chunk_count {
                    return false;
                }
                let word_idx = usize::try_from(desc.chunk_id / 64).unwrap_or(usize::MAX);
                let bit_idx = desc.chunk_id % 64;
                let base = usize::try_from(word_offset).unwrap_or(usize::MAX);
                let len = usize::try_from(word_len).unwrap_or(0);
                if word_idx >= len {
                    return false;
                }
                let Some(word) = self.bitset_words.as_slice().get(base + word_idx) else {
                    return false;
                };
                (word & (1u64 << bit_idx)) != 0
            }
            AvailabilitySpan::Bloom { block_offset, block_count } => {
                let start = usize::try_from(block_offset).unwrap_or(usize::MAX);
                let len = usize::try_from(block_count).unwrap_or(0);
                let Some(end) = start.checked_add(len) else {
                    return false;
                };
                let Some(slice) = self.bloom_blocks.as_slice().get(start..end) else {
                    return false;
                };
                bloom_blocks_might_have(slice, &desc.digest)
            }
        }
    }

    fn source_stats(&self, source: ChunkSource) -> Option<PeerStats> {
        match source {
            ChunkSource::OriginCdn => Some(self.origin_stats),
            ChunkSource::LanPeer(id) | ChunkSource::WanPeer(id) => self.peer_stats(id),
        }
    }

    fn peer_mut(&mut self, source: ChunkSource) -> Option<&mut PeerEntry> {
        let target_id = match source {
            ChunkSource::OriginCdn => return None,
            ChunkSource::LanPeer(id) | ChunkSource::WanPeer(id) => id,
        };
        for p in self.peers.as_mut_slice() {
            if p.id == target_id {
                return Some(p);
            }
        }
        None
    }

    fn increment_in_flight(&mut self, source: ChunkSource) {
        match source {
            ChunkSource::OriginCdn => {
                self.origin_stats.in_flight_chunks =
                    self.origin_stats.in_flight_chunks.saturating_add(1);
            }
            ChunkSource::LanPeer(id) | ChunkSource::WanPeer(id) => {
                for p in self.peers.as_mut_slice() {
                    if p.id == id {
                        p.stats.in_flight_chunks = p.stats.in_flight_chunks.saturating_add(1);
                        break;
                    }
                }
            }
        }
    }

    fn decrement_in_flight(&mut self, source: ChunkSource) {
        match source {
            ChunkSource::OriginCdn => {
                self.origin_stats.in_flight_chunks =
                    self.origin_stats.in_flight_chunks.saturating_sub(1);
            }
            ChunkSource::LanPeer(id) | ChunkSource::WanPeer(id) => {
                for p in self.peers.as_mut_slice() {
                    if p.id == id {
                        p.stats.in_flight_chunks = p.stats.in_flight_chunks.saturating_sub(1);
                        break;
                    }
                }
            }
        }
    }

    fn record_verified_stats(&mut self, source: ChunkSource, chunk_bytes: u64, elapsed_us: u64) {
        match source {
            ChunkSource::OriginCdn => {
                self.origin_stats.record_verified_delivery(chunk_bytes, elapsed_us);
            }
            ChunkSource::LanPeer(id) | ChunkSource::WanPeer(id) => {
                for p in self.peers.as_mut_slice() {
                    if p.id == id {
                        p.stats.record_verified_delivery(chunk_bytes, elapsed_us);
                        break;
                    }
                }
            }
        }
    }

    fn ban_peer(&mut self, id: PeerId) {
        for p in self.peers.as_mut_slice() {
            if p.id == id {
                if p.stats.state != PeerState::BannedTamper {
                    p.stats.state = PeerState::BannedTamper;
                    self.peers_banned = self.peers_banned.saturating_add(1);
                }
                break;
            }
        }
    }

    #[inline]
    pub fn machine(&self) -> &StreamExecMachine<'id> {
        &self.machine
    }

    #[inline]
    pub const fn origin_stats(&self) -> PeerStats {
        self.origin_stats
    }

    pub fn peer_stats(&self, id: PeerId) -> Option<PeerStats> {
        for p in self.peers.as_slice() {
            if p.id == id {
                return Some(p.stats);
            }
        }
        None
    }

    pub fn peer_endpoint(&self, id: PeerId) -> Option<&str> {
        for p in self.peers.as_slice() {
            if p.id == id {
                return Some(p.endpoint.as_str());
            }
        }
        None
    }

    #[inline]
    pub fn peer_count(&self) -> usize {
        self.peers.len()
    }

    #[inline]
    pub const fn hedges_emitted(&self) -> u64 {
        self.hedges_emitted
    }

    #[inline]
    pub const fn peers_banned(&self) -> u64 {
        self.peers_banned
    }

    #[inline]
    pub const fn advertised_chunks(&self) -> u64 {
        self.advertised_chunks
    }

    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        let SwarmPeerScheduler {
            machine,
            peers,
            bitset_words,
            bloom_blocks,
            in_flight,
            ..
        } = self;
        let _g1 = LinearGuard::new(in_flight, move |v| v.free(alloc));
        let _g2 = LinearGuard::new(bloom_blocks, move |v| v.free(alloc));
        let _g3 = LinearGuard::new(bitset_words, move |v| v.free(alloc));
        let _g4 = LinearGuard::new(peers, move |v| v.free(alloc));
        machine.free(alloc);
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for SwarmPeerScheduler<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

#[inline]
fn ct_eq_32(a: &[u8; 32], b: &[u8; 32]) -> bool {
    let mut diff = 0u8;
    let mut i = 0usize;
    while i < 32 {
        diff |= a[i] ^ b[i];
        i += 1;
    }
    diff == 0
}

fn security_failure_for(
    chunk_id: u32,
    expected: u32,
    actual: usize,
    reason: BanReason,
) -> SecurityFailure {
    match reason {
        BanReason::ChunkLengthMismatch => {
            SecurityFailure::ChunkLengthMismatch { chunk_id, expected, actual }
        }
        BanReason::ChunkDigestMismatch => SecurityFailure::ChunkDigestMismatch { chunk_id },
        BanReason::InvalidMerkleProof => SecurityFailure::InvalidMerkleProof { chunk_id },
    }
}

fn store_peer_endpoint(raw: &str) -> Result<FixedString<MAX_URL_BYTES>, StreamExecError> {
    if raw.is_empty() || raw.len() > MAX_URL_BYTES {
        return Err(StreamExecError::InvalidUrl);
    }
    if !(raw.starts_with("http://") || raw.starts_with("https://") || raw.starts_with("lan://")) {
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

#[cfg(test)]
mod tests {
    use blaze_own::testing::{Counting, TestHeap};
    use blaze_own::{BrandedAlloc, FixedVec, LinearGuard, UnmanagedVec, with_brand};
    use blaze_sim::{Broke, Config, Tape};

    use super::*;
    use crate::stream_exec::{
        PgoSlotWeight, SlotPayload, pack_stream_bundle_with_chunk_size, verify_stream_header,
    };

    const TEST_TARGET: &str = "aarch64-apple-darwin";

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

    fn must_some<T>(opt: Option<T>, msg: &str) -> T {
        match opt {
            Some(v) => v,
            None => panic!("{msg}"),
        }
    }

    fn oracle(msg: &str) -> Broke {
        Broke::Oracle(msg.into())
    }

    fn cap_digest(tag: u8) -> [u8; 32] {
        blaze_ids::b3::hash(&[b'C', b'A', b'P', tag])
    }

    fn att_digest(tag: u8) -> [u8; 32] {
        blaze_ids::b3::hash(&[b'A', b'T', b'T', tag])
    }

    #[derive(Clone, Copy)]
    struct SlotBuf {
        buf: [u8; 64],
    }

    impl SlotBuf {
        const EMPTY: SlotBuf = SlotBuf { buf: [0u8; 64] };

        fn make(tag: u8, slot_id: u32) -> SlotBuf {
            let mut buf = [0u8; 64];
            let h = blaze_ids::b3::hash(&[tag, slot_id.to_le_bytes()[0], slot_id.to_le_bytes()[1]]);
            let mut i = 0usize;
            while i < 64 {
                buf[i] = h[i % 32] ^ u8::try_from(i & 0xff).unwrap_or(0);
                i += 1;
            }
            SlotBuf { buf }
        }
    }

    #[test]
    fn p2p_fast_lan_peer_beats_slow_cdn_and_launches_faster() {
        let counting = Counting::new(TestHeap);
        with_brand(|brand| {
            let alloc = BrandedAlloc::new(&counting, brand);
            let mut bufs = [SlotBuf::EMPTY; 16];
            for i in 0usize..16usize {
                bufs[i] = SlotBuf::make(1, u32::try_from(i).unwrap_or(0));
            }
            let mut payloads = FixedVec::<SlotPayload<'_>, 16>::new();
            for i in 0usize..16usize {
                let _ = payloads.try_push(SlotPayload {
                    slot_id: u32::try_from(i).unwrap_or(0),
                    bytes: &bufs[i].buf,
                    shared_dep: false,
                });
            }
            let bundle = LinearGuard::new(
                must_ok(
                    pack_stream_bundle_with_chunk_size(
                        "swarm-pkg",
                        "swarm-bin",
                        TEST_TARGET,
                        payloads.as_slice(),
                        &[0, 1],
                        &[PgoSlotWeight { slot_id: 2, weight: 500 }],
                        cap_digest(1),
                        att_digest(1),
                        64,
                        &alloc,
                    ),
                    "pack",
                ),
                |b| b.free(&alloc),
            );
            let hdr = must_ok(verify_stream_header(bundle.header_bytes(), true, &alloc), "hdr");
            let slow_origin = PeerStats {
                ewma_kbps: 12_500, // 100 Mbps WAN CDN
                ewma_rtt_us: 30_000,
                in_flight_chunks: 0,
                max_in_flight: 4,
                verified_chunks: 0,
                state: PeerState::Active,
            };
            let mut started = LinearGuard::new(
                must_ok(SwarmPeerScheduler::start(hdr, |_| false, slow_origin, &alloc), "start"),
                |s| s.free(&alloc),
            );
            let fast_lan = PeerStats {
                ewma_kbps: 1_250_000, // 10 Gbps LAN teammate
                ewma_rtt_us: 200,
                in_flight_chunks: 0,
                max_in_flight: 12,
                verified_chunks: 0,
                state: PeerState::Active,
            };
            must_ok(
                started.scheduler.register_peer_full(
                    PeerId(1),
                    true,
                    "http://10.0.0.5:41729",
                    fast_lan,
                    &alloc,
                ),
                "register fast lan",
            );

            let mut actions = LinearGuard::new(
                UnmanagedVec::new(),
                |v: UnmanagedVec<'_, StreamAction>| v.free(&alloc),
            );
            let planned =
                must_ok(started.scheduler.plan_next_fetches(0, &mut actions, &alloc), "plan");
            assert!(planned > 0);

            // StartupSpine chunks (0 and 1) MUST be dispatched to the 10 Gbps LAN peer!
            let mut lan_dispatched = 0usize;
            let mut origin_dispatched = 0usize;
            let mut fetched = FixedVec::<(ChunkSource, u32), 32>::new();
            for act in actions.as_slice() {
                if let StreamAction::FetchChunkFrom { source, chunk_id, .. } = *act {
                    let _ = fetched.try_push((source, chunk_id));
                    match source {
                        ChunkSource::LanPeer(PeerId(1)) => lan_dispatched += 1,
                        ChunkSource::OriginCdn => origin_dispatched += 1,
                        _ => {}
                    }
                    if chunk_id < 2 {
                        assert!(source == ChunkSource::LanPeer(PeerId(1)));
                    }
                }
            }
            assert!(lan_dispatched > origin_dispatched);

            // Deliver all fetched chunks and verify immediate AdvertiseLocalChunk + LaunchMainNow.
            let mut delivered_actions = LinearGuard::new(
                UnmanagedVec::new(),
                |v: UnmanagedVec<'_, StreamAction>| v.free(&alloc),
            );
            for &(src, cid) in fetched.as_slice() {
                let elapsed_us = match src {
                    ChunkSource::LanPeer(_) => 220,
                    _ => 32_000,
                };
                must_ok(
                    started.scheduler.on_chunk_received_from(
                        src,
                        cid,
                        must_some(bundle.chunk_bytes(cid), "chunk"),
                        must_some(bundle.proof(cid), "proof"),
                        elapsed_us,
                        elapsed_us,
                        &mut delivered_actions,
                        &alloc,
                    ),
                    "deliver",
                );
            }
            assert!(started.scheduler.machine().is_launched());
            assert!(started.scheduler.advertised_chunks() >= u64::try_from(fetched.len()).unwrap_or(0));
            assert!(
                must_some(started.scheduler.peer_stats(PeerId(1)), "lan").verified_chunks
                    > started.scheduler.origin_stats().verified_chunks
            );
        });
        counting.assert_empty();
    }

    #[test]
    fn p2p_slow_stalling_peer_loses_traffic_and_triggers_startup_hedge() {
        let counting = Counting::new(TestHeap);
        with_brand(|brand| {
            let alloc = BrandedAlloc::new(&counting, brand);
            let mut bufs = [SlotBuf::EMPTY; 4];
            for i in 0usize..4usize {
                bufs[i] = SlotBuf::make(2, u32::try_from(i).unwrap_or(0));
            }
            let payloads = [
                SlotPayload { slot_id: 0, bytes: &bufs[0].buf, shared_dep: false },
                SlotPayload { slot_id: 1, bytes: &bufs[1].buf, shared_dep: false },
                SlotPayload { slot_id: 2, bytes: &bufs[2].buf, shared_dep: false },
                SlotPayload { slot_id: 3, bytes: &bufs[3].buf, shared_dep: false },
            ];
            let bundle = LinearGuard::new(
                must_ok(
                    pack_stream_bundle_with_chunk_size(
                        "hedge-pkg",
                        "hedge-bin",
                        TEST_TARGET,
                        &payloads,
                        &[0],
                        &[],
                        cap_digest(2),
                        att_digest(2),
                        64,
                        &alloc,
                    ),
                    "pack",
                ),
                |b| b.free(&alloc),
            );
            let hdr = must_ok(verify_stream_header(bundle.header_bytes(), true, &alloc), "hdr");
            let mut started = LinearGuard::new(
                must_ok(
                    SwarmPeerScheduler::start(hdr, |_| false, PeerStats::default_origin_cdn(), &alloc),
                    "start",
                ),
                |s| s.free(&alloc),
            );

            // Peer 1 starts fast (300 us RTT) so it wins StartupSpine chunk 0 initially, then stalls!
            let mut peer1_stats = PeerStats::default_lan_peer();
            peer1_stats.max_in_flight = 1;
            must_ok(
                started.scheduler.register_peer_full(
                    PeerId(1),
                    true,
                    "http://10.0.0.10:41729",
                    peer1_stats,
                    &alloc,
                ),
                "peer 1",
            );
            // Peer 2 is also fast (600 us RTT), ready to win the hedge!
            let mut peer2_stats = PeerStats::default_lan_peer();
            peer2_stats.ewma_rtt_us = 600;
            peer2_stats.max_in_flight = 4;
            must_ok(
                started.scheduler.register_peer_full(
                    PeerId(2),
                    true,
                    "http://10.0.0.11:41729",
                    peer2_stats,
                    &alloc,
                ),
                "peer 2",
            );

            let mut actions = LinearGuard::new(
                UnmanagedVec::new(),
                |v: UnmanagedVec<'_, StreamAction>| v.free(&alloc),
            );
            let _ = must_ok(started.scheduler.plan_next_fetches(0, &mut actions, &alloc), "plan t=0");
            // Chunk 0 dispatched to Peer 1.
            assert!(actions.as_slice().iter().any(|a| matches!(
                a,
                StreamAction::FetchChunkFrom {
                    source: ChunkSource::LanPeer(PeerId(1)),
                    chunk_id: 0,
                    hedged: false,
                    ..
                }
            )));

            // At t = 1_000 us (> 2 * 300 us), Peer 1 has stalled -> hedge fires to Peer 2!
            actions.clear();
            let _ = must_ok(
                started.scheduler.plan_next_fetches(1_000, &mut actions, &alloc),
                "plan t=1000",
            );
            assert!(actions.as_slice().iter().any(|a| matches!(
                a,
                StreamAction::FetchChunkFrom {
                    source: ChunkSource::LanPeer(PeerId(2)),
                    chunk_id: 0,
                    hedged: true,
                    ..
                }
            )));
            assert_eq!(started.scheduler.hedges_emitted(), 1);
            assert!(must_some(started.scheduler.peer_stats(PeerId(1)), "p1").state == PeerState::Slowed);

            // Peer 2 delivers chunk 0 cleanly -> LaunchMainNow fires immediately!
            actions.clear();
            must_ok(
                started.scheduler.on_chunk_received_from(
                    ChunkSource::LanPeer(PeerId(2)),
                    0,
                    must_some(bundle.chunk_bytes(0), "c0"),
                    must_some(bundle.proof(0), "p0"),
                    550,
                    1_550,
                    &mut actions,
                    &alloc,
                ),
                "deliver hedge",
            );
            assert!(started.scheduler.machine().is_launched());
        });
        counting.assert_empty();
    }

    #[test]
    fn p2p_malicious_peer_is_banned_tamper_and_chunk_refetched_cleanly() {
        let counting = Counting::new(TestHeap);
        with_brand(|brand| {
            let alloc = BrandedAlloc::new(&counting, brand);
            let mut bufs = [SlotBuf::EMPTY; 4];
            for i in 0usize..4usize {
                bufs[i] = SlotBuf::make(3, u32::try_from(i).unwrap_or(0));
            }
            let payloads = [
                SlotPayload { slot_id: 0, bytes: &bufs[0].buf, shared_dep: false },
                SlotPayload { slot_id: 1, bytes: &bufs[1].buf, shared_dep: false },
                SlotPayload { slot_id: 2, bytes: &bufs[2].buf, shared_dep: false },
                SlotPayload { slot_id: 3, bytes: &bufs[3].buf, shared_dep: false },
            ];
            let bundle = LinearGuard::new(
                must_ok(
                    pack_stream_bundle_with_chunk_size(
                        "tamper-pkg",
                        "tamper-bin",
                        TEST_TARGET,
                        &payloads,
                        &[0],
                        &[],
                        cap_digest(3),
                        att_digest(3),
                        64,
                        &alloc,
                    ),
                    "pack",
                ),
                |b| b.free(&alloc),
            );
            let hdr = must_ok(verify_stream_header(bundle.header_bytes(), true, &alloc), "hdr");
            let mut started = LinearGuard::new(
                must_ok(
                    SwarmPeerScheduler::start(hdr, |_| false, PeerStats::default_origin_cdn(), &alloc),
                    "start",
                ),
                |s| s.free(&alloc),
            );

            // Register a malicious super-fast LAN peer (Peer 99) and an honest LAN peer (Peer 2).
            let mut evil_stats = PeerStats::default_lan_peer();
            evil_stats.ewma_rtt_us = 100;
            must_ok(
                started.scheduler.register_peer_full(
                    PeerId(99),
                    true,
                    "http://10.0.0.99:41729",
                    evil_stats,
                    &alloc,
                ),
                "evil",
            );
            must_ok(
                started.scheduler.register_peer_full(
                    PeerId(2),
                    true,
                    "http://10.0.0.2:41729",
                    PeerStats::default_lan_peer(),
                    &alloc,
                ),
                "honest",
            );

            let mut actions = LinearGuard::new(
                UnmanagedVec::new(),
                |v: UnmanagedVec<'_, StreamAction>| v.free(&alloc),
            );
            let _ = must_ok(started.scheduler.plan_next_fetches(0, &mut actions, &alloc), "plan");

            // Malicious Peer 99 returns chunk 0 with 1 flipped bit!
            let mut bad = [0u8; 64];
            bad.copy_from_slice(must_some(bundle.chunk_bytes(0), "c0"));
            bad[7] ^= 0x01;

            actions.clear();
            must_ok(
                started.scheduler.on_chunk_received_from(
                    ChunkSource::LanPeer(PeerId(99)),
                    0,
                    &bad,
                    must_some(bundle.proof(0), "p0"),
                    120,
                    120,
                    &mut actions,
                    &alloc,
                ),
                "peer tamper bans peer and re-dispatches without crashing",
            );

            // 1. Peer 99 permanently BannedTamper, ZERO bytes mapped, machine NOT launched yet!
            assert!(
                must_some(started.scheduler.peer_stats(PeerId(99)), "evil").state
                    == PeerState::BannedTamper
            );
            assert_eq!(started.scheduler.peers_banned(), 1);
            assert!(!started.scheduler.machine().is_launched());
            assert!(started.scheduler.machine().chunk_state(0) == Some(ChunkState::Missing));
            assert!(actions.as_slice().iter().any(|a| matches!(
                a,
                StreamAction::BanPeer { peer: PeerId(99), reason: BanReason::ChunkDigestMismatch }
            )));
            assert!(!actions.as_slice().iter().any(|a| matches!(
                a,
                StreamAction::MapChunkAndPatchSlots { .. } | StreamAction::AdvertiseLocalChunk { .. }
            )));
            // 2. Chunk 0 was immediately re-dispatched to honest Peer 2!
            assert!(actions.as_slice().iter().any(|a| matches!(
                a,
                StreamAction::FetchChunkFrom {
                    source: ChunkSource::LanPeer(PeerId(2)),
                    chunk_id: 0,
                    ..
                }
            )));

            // 3. Honest Peer 2 delivers clean chunk 0 -> verified, mapped, launched, advertised!
            actions.clear();
            must_ok(
                started.scheduler.on_chunk_received_from(
                    ChunkSource::LanPeer(PeerId(2)),
                    0,
                    must_some(bundle.chunk_bytes(0), "c0"),
                    must_some(bundle.proof(0), "p0"),
                    300,
                    420,
                    &mut actions,
                    &alloc,
                ),
                "honest deliver",
            );
            assert!(started.scheduler.machine().is_launched());

            // 4. If OriginCdn itself serves tampered chunk 1 -> hard SecurityRefusal!
            let mut bad1 = [0u8; 64];
            bad1.copy_from_slice(must_some(bundle.chunk_bytes(1), "c1"));
            bad1[0] ^= 0x80;
            let err = must_err(
                started.scheduler.on_chunk_received_from(
                    ChunkSource::OriginCdn,
                    1,
                    &bad1,
                    must_some(bundle.proof(1), "p1"),
                    25_000,
                    25_500,
                    &mut actions,
                    &alloc,
                ),
                "origin tamper MUST hard-abort with SecurityRefusal",
            );
            assert!(matches!(
                err,
                StreamExecError::SecurityRefusal(SecurityFailure::ChunkDigestMismatch { chunk_id: 1 })
            ));
            assert!(started.scheduler.machine().is_halted());
        });
        counting.assert_empty();
    }

    #[test]
    fn p2p_bloom_availability_routes_only_advertised_chunks_to_peer() {
        let counting = Counting::new(TestHeap);
        with_brand(|brand| {
            let alloc = BrandedAlloc::new(&counting, brand);
            let mut bufs = [SlotBuf::EMPTY; 4];
            for i in 0usize..4usize {
                bufs[i] = SlotBuf::make(4, u32::try_from(i).unwrap_or(0));
            }
            let payloads = [
                SlotPayload { slot_id: 0, bytes: &bufs[0].buf, shared_dep: false },
                SlotPayload { slot_id: 1, bytes: &bufs[1].buf, shared_dep: false },
                SlotPayload { slot_id: 2, bytes: &bufs[2].buf, shared_dep: false },
                SlotPayload { slot_id: 3, bytes: &bufs[3].buf, shared_dep: false },
            ];
            let bundle = LinearGuard::new(
                must_ok(
                    pack_stream_bundle_with_chunk_size(
                        "bloom-pkg",
                        "bloom-bin",
                        TEST_TARGET,
                        &payloads,
                        &[0, 1],
                        &[],
                        cap_digest(4),
                        att_digest(4),
                        64,
                        &alloc,
                    ),
                    "pack",
                ),
                |b| b.free(&alloc),
            );
            let hdr = must_ok(verify_stream_header(bundle.header_bytes(), true, &alloc), "hdr");
            let mut started = LinearGuard::new(
                must_ok(
                    SwarmPeerScheduler::start(hdr, |_| false, PeerStats::default_origin_cdn(), &alloc),
                    "start",
                ),
                |s| s.free(&alloc),
            );

            // Peer 5 holds ONLY chunk 0 in its BLZBLM01 BloomHaveIndex.
            let mut peer_bloom = LinearGuard::new(
                must_ok(BloomHaveIndex::try_default_64k(&alloc), "bloom"),
                |b| b.free(&alloc),
            );
            peer_bloom.insert(&bundle.chunks()[0].digest);
            must_ok(
                started.scheduler.register_peer_bloom(
                    PeerId(5),
                    true,
                    "http://10.0.0.5:41729",
                    PeerStats::default_lan_peer(),
                    &peer_bloom,
                    &alloc,
                ),
                "reg bloom peer",
            );

            let mut actions = LinearGuard::new(
                UnmanagedVec::new(),
                |v: UnmanagedVec<'_, StreamAction>| v.free(&alloc),
            );
            let _ = must_ok(started.scheduler.plan_next_fetches(0, &mut actions, &alloc), "plan");
            for act in actions.as_slice() {
                if let StreamAction::FetchChunkFrom { source, chunk_id, .. } = *act {
                    if chunk_id == 0 {
                        assert!(source == ChunkSource::LanPeer(PeerId(5)));
                    } else {
                        assert!(source == ChunkSource::OriginCdn);
                    }
                }
            }
        });
        counting.assert_empty();
    }

    fn run_p2p_dst_case(tape: &Tape, plant: SwarmPlant) -> Result<(), Broke> {
        let counting = Counting::new(TestHeap);
        let res = with_brand(|brand| -> Result<(), Broke> {
            let alloc = BrandedAlloc::new(&counting, brand);
            let chunk_n = usize::try_from(tape.int_in(4..=12, "chunk_n")).unwrap_or(4);
            let mut bufs = [SlotBuf::EMPTY; 12];
            for i in 0..chunk_n {
                bufs[i] = SlotBuf::make(9, u32::try_from(i).unwrap_or(0));
            }
            let mut payloads = FixedVec::<SlotPayload<'_>, 12>::new();
            for i in 0..chunk_n {
                let _ = payloads.try_push(SlotPayload {
                    slot_id: u32::try_from(i).unwrap_or(0),
                    bytes: &bufs[i].buf,
                    shared_dep: false,
                });
            }
            let bundle = LinearGuard::new(
                pack_stream_bundle_with_chunk_size(
                    "dst-swarm",
                    "dst-bin",
                    TEST_TARGET,
                    payloads.as_slice(),
                    &[0, 1],
                    &[],
                    cap_digest(9),
                    att_digest(9),
                    64,
                    &alloc,
                )
                .map_err(|_| oracle("pack failed"))?,
                |b| b.free(&alloc),
            );
            let hdr = verify_stream_header(bundle.header_bytes(), true, &alloc)
                .map_err(|_| oracle("verify hdr failed"))?;
            let slow_origin = PeerStats {
                ewma_kbps: 10_000,
                ewma_rtt_us: 35_000,
                in_flight_chunks: 0,
                max_in_flight: 4,
                verified_chunks: 0,
                state: PeerState::Active,
            };
            let mut started = LinearGuard::new(
                SwarmPeerScheduler::start_planted(hdr, |_| false, slow_origin, plant, &alloc)
                    .map_err(|_| oracle("start failed"))?,
                |s| s.free(&alloc),
            );

            // Peer 1: fast honest LAN peer holding all chunks.
            let fast_lan = PeerStats {
                ewma_kbps: 1_000_000,
                ewma_rtt_us: 200,
                in_flight_chunks: 0,
                max_in_flight: 8,
                verified_chunks: 0,
                state: PeerState::Active,
            };
            started
                .scheduler
                .register_peer_full(PeerId(1), true, "http://10.0.0.1:41729", fast_lan, &alloc)
                .map_err(|_| oracle("reg lan"))?;

            // Peer 2: optional malicious peer (faster initial RTT so it gets chosen first!).
            let has_evil = tape.coin("include_malicious_peer");
            if has_evil {
                let evil_stats = PeerStats {
                    ewma_kbps: 2_000_000,
                    ewma_rtt_us: 100,
                    in_flight_chunks: 0,
                    max_in_flight: 4,
                    verified_chunks: 0,
                    state: PeerState::Active,
                };
                started
                    .scheduler
                    .register_peer_full(
                        PeerId(2),
                        true,
                        "http://10.0.0.2:41729",
                        evil_stats,
                        &alloc,
                    )
                    .map_err(|_| oracle("reg evil"))?;
            }

            let mut actions = LinearGuard::new(
                UnmanagedVec::new(),
                |v: UnmanagedVec<'_, StreamAction>| v.free(&alloc),
            );
            let mut pending = LinearGuard::new(
                UnmanagedVec::new(),
                |v: UnmanagedVec<'_, (ChunkSource, u32)>| v.free(&alloc),
            );
            let mut now_us = 0u64;
            let mut first_startup_src: Option<ChunkSource> = None;

            for _step in 0..64 {
                if started.scheduler.machine().is_complete() {
                    break;
                }
                actions.clear();
                let _ = started
                    .scheduler
                    .plan_next_fetches(now_us, &mut actions, &alloc)
                    .map_err(|_| oracle("plan failed"))?;
                for act in actions.as_slice() {
                    if let StreamAction::FetchChunkFrom { source, chunk_id, .. } = *act {
                        if chunk_id == 0 && first_startup_src.is_none() {
                            first_startup_src = Some(source);
                        }
                        pending
                            .try_push(&alloc, (source, chunk_id))
                            .map_err(|_| oracle("push pending failed"))?;
                    }
                }
                if pending.is_empty() {
                    now_us += 1_000;
                    continue;
                }
                let pending_len_u64 = u64::try_from(pending.len()).unwrap_or(1);
                let pick = usize::try_from(tape.below(pending_len_u64, "deliver_idx")).unwrap_or(0);
                let (src, cid) = pending.as_slice()[pick];
                let _ = pending.remove_swap(pick);

                let mut buf = [0u8; 64];
                let orig = bundle.chunk_bytes(cid).ok_or_else(|| oracle("missing chunk"))?;
                buf.copy_from_slice(orig);
                let is_tampered = src == ChunkSource::LanPeer(PeerId(2));
                if is_tampered {
                    buf[0] ^= 0x01;
                }
                let elapsed = match src {
                    ChunkSource::LanPeer(_) => 250,
                    _ => 35_000,
                };
                now_us += elapsed;
                actions.clear();
                started
                    .scheduler
                    .on_chunk_received_from(
                        src,
                        cid,
                        &buf,
                        bundle.proof(cid).ok_or_else(|| oracle("missing proof"))?,
                        elapsed,
                        now_us,
                        &mut actions,
                        &alloc,
                    )
                    .map_err(|_| oracle("deliver failed"))?;

                if is_tampered {
                    // Oracle invariant 1: tampered peer bytes MUST NEVER be mapped!
                    for act in actions.as_slice() {
                        if matches!(act, StreamAction::MapChunkAndPatchSlots { .. }) {
                            return Err(oracle("tampered peer chunk was mapped!"));
                        }
                    }
                    if started.scheduler.peer_stats(PeerId(2)).map(|s| s.state)
                        != Some(PeerState::BannedTamper)
                    {
                        return Err(oracle("tampered peer was not banned"));
                    }
                    tape.reached("tampered_peer_banned");
                }
                for act in actions.as_slice() {
                    if let StreamAction::FetchChunkFrom { source, chunk_id, .. } = *act {
                        pending
                            .try_push(&alloc, (source, chunk_id))
                            .map_err(|_| oracle("push redispatch failed"))?;
                    }
                }
            }

            if !started.scheduler.machine().is_complete() {
                return Err(oracle("swarm did not complete"));
            }
            // Oracle invariant 2: fast LAN peer MUST be chosen over slow OriginCdn for StartupSpine chunk 0!
            if first_startup_src == Some(ChunkSource::OriginCdn) {
                return Err(oracle("slow OriginCdn chosen over 100x faster LAN peer"));
            }
            tape.reached("fast_peer_completed");
            Ok(())
        });
        if counting.check().is_err() {
            return Err(oracle("Counting allocator detected leaked memory"));
        }
        res
    }

    fn p2p_plant_from_tag(tag: &str) -> SwarmPlant {
        match tag {
            "none" => SwarmPlant::None,
            "skip-peer-merkle" => SwarmPlant::SkipPeerMerkleCheck,
            "ignore-peer-speed" => SwarmPlant::IgnorePeerSpeed,
            _ => panic!("unknown p2p_swarm plant tag"),
        }
    }

    fn run_p2p_dst_tagged(tape: &Tape, tag: &'static str) -> Result<(), Broke> {
        run_p2p_dst_case(tape, p2p_plant_from_tag(tag))
    }

    #[test]
    fn p2p_dst_256_seeds_clean() {
        let cfg = Config::cases(256).must_reach(&["tampered_peer_banned", "fast_peer_completed"]);
        blaze_sim::check(cfg, |tape| run_p2p_dst_case(tape, SwarmPlant::None));
    }

    #[test]
    fn p2p_dst_oracle_catches_skip_peer_merkle_check() {
        blaze_sim::control(
            Config::cases(256),
            "none",
            "skip-peer-merkle",
            "tampered peer chunk was mapped!",
            run_p2p_dst_tagged,
        );
    }

    #[test]
    fn p2p_dst_oracle_catches_ignore_peer_speed() {
        blaze_sim::control(
            Config::cases(256),
            "none",
            "ignore-peer-speed",
            "slow OriginCdn chosen over 100x faster LAN peer",
            run_p2p_dst_tagged,
        );
    }
}
