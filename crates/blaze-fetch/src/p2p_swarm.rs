//! SOTA Hybrid Cryptographic P2P Speed-Ranked Chunk Swarming Engine for `BZST01` Streaming Executables.
//!
//! Enforces `#![no_std]`, `#![forbid(unsafe_code)]`, `#![blaze::sans_io]`, zero `core::fmt`,
//! zero `as` casts, and zero stored allocators (flat CSR `UnmanagedVec` + `BrandedAlloc` +
//! `DropWith`):
//!
//! 1. **Per-source latency, goodput, and BDP congestion window ([`PeerStats`]):**
//!    Tracks `min_rtt_us`, Jacobson/Karels `ewma_rtt_us` + `rtt_var_us`, `ewma_bps` (goodput in
//!    bytes/sec), and dynamic BDP window:
//!    `bdp_chunks = clamp(ceil(ewma_bps * ewma_rtt_us / (64_KiB * 1_000_000)) + 1, 1, 32)`.
//!    High-RTT/high-BW CDNs pipeline deeply while low-RTT LAN peers keep queues razor-small.
//! 2. **4-state peer health ([`PeerState`]):**
//!    - `Active`
//!    - `Suspect` (1 stall/timeout -> clamp `max_in_flight = 1`, `2x` EFT penalty)
//!    - `DeadTransient { retry_at_us, backoff_us }` (2 consecutive timeouts or connection reset ->
//!      exponential backoff `5s -> 15s -> 60s`, never stalls hot path)
//!    - `BannedTamper` (1 cryptographic BLAKE3/Merkle failure -> permanent ban, never re-probed)
//! 3. **Regime 1 — Latency-critical (`StartupSpine` + lazy-slot `PriorityRangeFetch`):**
//!    Happy-Eyeballs speculative race at `t = 0` dispatches simultaneously to both the lowest-EFT
//!    `LanPeer` AND `OriginCdn` (zero sequential LAN-probe barrier). The microsecond either wins
//!    BLAKE3 + `MerkleProof`, the scheduler immediately emits
//!    [`StreamAction::CancelTransfer`] for every losing leg!
//! 4. **Regime 2 — Throughput-critical (`HotCore` `.blzpgo`-ordered -> `ColdTail`):**
//!    Earliest-Finish-Time (EFT) cooperative work-stealing assigns disjoint chunks across all
//!    active sources up to each source's BDP window (`~0%` duplicate bytes). Whenever an idle/fast
//!    source is `>1.5x` faster than an in-flight straggler (`EFT(fast) * 3 < rem_EFT(slow) * 2`)
//!    OR a peer exceeds `ewma_rtt + 4 * rtt_var` without progress, the scheduler steals the chunk
//!    onto `fast`, emits [`StreamAction::CancelTransfer`] on the stalled/dying peer, and
//!    transitions `Active -> Suspect -> DeadTransient`.
//! 5. **Zero-trust cryptographic verification & immediate seeding (Rule 74 + Rule 100):**
//!    Every chunk from ANY peer is verified against `BLAKE3(chunk) == desc.digest` and
//!    [`verify_merkle_proof`] against `VerifiedStreamHeader::merkle_root` BEFORE mapping or
//!    seeding, then immediately advertised via [`StreamAction::AdvertiseLocalChunk`].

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

/// Nominal 64 KiB chunk size used for Bandwidth-Delay-Product (BDP) window sizing.
const BDP_CHUNK_BYTES: u128 = 65_536;
/// Maximum dynamic BDP concurrency window per source (Rule 18).
const BDP_MAX_WINDOW: u32 = 32;

/// Default `OriginCdn` initial throughput estimate (100 Mbps = 12,500,000 B/s).
pub const DEFAULT_ORIGIN_BPS: u64 = 12_500_000;
/// Default `OriginCdn` initial throughput estimate in kB/s (100 Mbps = 12,500 kB/s).
pub const DEFAULT_ORIGIN_KBPS: u64 = 12_500;
/// Default `OriginCdn` initial RTT estimate (25 ms = 25,000 us).
pub const DEFAULT_ORIGIN_RTT_US: u64 = 25_000;

/// Default `LanPeer` initial throughput estimate (2 Gbps = 250,000,000 B/s).
pub const DEFAULT_LAN_PEER_BPS: u64 = 250_000_000;
/// Default `LanPeer` initial throughput estimate in kB/s (2 Gbps = 250,000 kB/s).
pub const DEFAULT_LAN_PEER_KBPS: u64 = 250_000;
/// Default `LanPeer` initial RTT estimate (300 us).
pub const DEFAULT_LAN_PEER_RTT_US: u64 = 300;

/// Default `WanPeer` initial throughput estimate (200 Mbps = 25,000,000 B/s).
pub const DEFAULT_WAN_PEER_BPS: u64 = 25_000_000;
/// Default `WanPeer` initial throughput estimate in kB/s (200 Mbps = 25,000 kB/s).
pub const DEFAULT_WAN_PEER_KBPS: u64 = 25_000;
/// Default `WanPeer` initial RTT estimate (15 ms = 15,000 us).
pub const DEFAULT_WAN_PEER_RTT_US: u64 = 15_000;

/// Initial transient-death exponential backoff (5 seconds).
pub const DEAD_BACKOFF_INITIAL_US: u64 = 5_000_000;
/// Second transient-death exponential backoff (15 seconds).
pub const DEAD_BACKOFF_SECOND_US: u64 = 15_000_000;
/// Maximum transient-death exponential backoff (60 seconds).
pub const DEAD_BACKOFF_MAX_US: u64 = 60_000_000;

/// Upper bound on latency-critical startup silent-death detection (50 ms).
pub const STARTUP_SILENT_DEATH_CUTOFF_US: u64 = 50_000;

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

/// 4-state health and trust model for a P2P swarm peer.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum PeerState {
    /// Healthy peer eligible for full dynamic BDP concurrency.
    Active,
    /// 1 stall/timeout -> clamped to `max_in_flight = 1` with `2x` EFT penalty.
    Suspect,
    /// 2+ consecutive timeouts or TCP reset -> exponential backoff (`5s -> 15s -> 60s`), never
    /// stalls the hot path.
    DeadTransient { retry_at_us: u64, backoff_us: u64 },
    /// 1 cryptographic BLAKE3 or Merkle failure -> permanently banned for this run, never re-probed.
    BannedTamper,
}

impl Show for PeerState {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match *self {
            PeerState::Active => {
                out.str("Active");
            }
            PeerState::Suspect => {
                out.str("Suspect");
            }
            PeerState::DeadTransient { retry_at_us, backoff_us } => {
                out.str("DeadTransient(retry_at=")
                    .int(retry_at_us)
                    .str("us, backoff=")
                    .int(backoff_us)
                    .str("us)");
            }
            PeerState::BannedTamper => {
                out.str("BannedTamper");
            }
        }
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

/// Deterministic Jacobson/Karels RTT + goodput + dynamic BDP window + 4-state health tracker.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct PeerStats {
    /// Minimum observed RTT in microseconds (clamped `>= 1`).
    pub min_rtt_us: u64,
    /// Jacobson/Karels smoothed round-trip / TTFB latency in microseconds (clamped `>= 1`).
    pub ewma_rtt_us: u64,
    /// Jacobson/Karels RTT variance in microseconds (clamped `>= 1`).
    pub rtt_var_us: u64,
    /// Measured EWMA goodput in bytes/second (clamped `>= 1`).
    pub ewma_bps: u64,
    /// Measured EWMA goodput in kB/s (`ewma_bps / 1000`, clamped `>= 1`).
    pub ewma_kbps: u64,
    /// Currently in-flight chunk fetches assigned to this source.
    pub in_flight_chunks: u32,
    /// Currently queued in-flight bytes assigned to this source.
    pub in_flight_bytes: u64,
    /// Explicit concurrency ceiling (bounded further by dynamic [`PeerStats::bdp_chunks`]).
    pub max_in_flight: u32,
    /// Consecutive stall/timeout count since last verified delivery.
    pub consecutive_timeouts: u8,
    /// Total chunks cryptographically verified from this source during this run.
    pub verified_chunks: u64,
    /// Current 4-state health/trust state.
    pub state: PeerState,
}

impl PeerStats {
    /// Constructs a fresh `Active` [`PeerStats`] from initial goodput (`ewma_bps`), RTT
    /// (`ewma_rtt_us`), and explicit ceiling (`max_in_flight`).
    pub const fn new(ewma_bps: u64, ewma_rtt_us: u64, max_in_flight: u32) -> PeerStats {
        let bps = if ewma_bps == 0 { 1 } else { ewma_bps };
        let rtt = if ewma_rtt_us == 0 { 1 } else { ewma_rtt_us };
        let var = if rtt / 2 == 0 { 1 } else { rtt / 2 };
        let kbps = if bps / 1000 == 0 { 1 } else { bps / 1000 };
        PeerStats {
            min_rtt_us: rtt,
            ewma_rtt_us: rtt,
            rtt_var_us: var,
            ewma_bps: bps,
            ewma_kbps: kbps,
            in_flight_chunks: 0,
            in_flight_bytes: 0,
            max_in_flight: if max_in_flight == 0 { 1 } else { max_in_flight },
            consecutive_timeouts: 0,
            verified_chunks: 0,
            state: PeerState::Active,
        }
    }

    /// Default conservative stats for `OriginCdn` (100 Mbps, 25 ms RTT, max 32 BDP-bounded).
    pub const fn default_origin_cdn() -> PeerStats {
        PeerStats::new(DEFAULT_ORIGIN_BPS, DEFAULT_ORIGIN_RTT_US, BDP_MAX_WINDOW)
    }

    /// Default stats for a discovered LAN teammate (2 Gbps, 0.3 ms RTT, max 16 BDP-bounded).
    pub const fn default_lan_peer() -> PeerStats {
        PeerStats::new(DEFAULT_LAN_PEER_BPS, DEFAULT_LAN_PEER_RTT_US, 16)
    }

    /// Default stats for a WAN peer (200 Mbps, 15 ms RTT, max 16 BDP-bounded).
    pub const fn default_wan_peer() -> PeerStats {
        PeerStats::new(DEFAULT_WAN_PEER_BPS, DEFAULT_WAN_PEER_RTT_US, 16)
    }

    /// Dynamic Bandwidth-Delay-Product (BDP) congestion window in 64 KiB chunks:
    /// `clamp(ceil(ewma_bps * ewma_rtt_us / (64_KiB * 1_000_000)) + 1, 1, 32)`.
    #[inline]
    pub fn bdp_chunks(&self) -> u32 {
        let bps = u128::from(if self.ewma_bps == 0 { 1 } else { self.ewma_bps });
        let rtt = u128::from(if self.ewma_rtt_us == 0 { 1 } else { self.ewma_rtt_us });
        let denom = BDP_CHUNK_BYTES * 1_000_000u128;
        let prod = bps.saturating_mul(rtt);
        let ceil_div = prod.saturating_add(denom - 1) / denom;
        let window = ceil_div.saturating_add(1).clamp(1, u128::from(BDP_MAX_WINDOW));
        u32::try_from(window).unwrap_or(BDP_MAX_WINDOW)
    }

    /// Effective concurrency ceiling combining dynamic BDP window, explicit cap, and 4-state health.
    #[inline]
    pub fn effective_max_in_flight(&self) -> u32 {
        match self.state {
            PeerState::BannedTamper | PeerState::DeadTransient { .. } => 0,
            PeerState::Suspect => 1,
            PeerState::Active => {
                let cap = if self.max_in_flight == 0 { 1 } else { self.max_in_flight };
                self.bdp_chunks().min(cap).max(1)
            }
        }
    }

    /// Jacobson/Karels stall timeout `max(ewma_rtt_us + 4 * rtt_var_us, 5_000)` (5 ms minimum RTO
    /// floor per RFC 6298 so sub-millisecond LAN jitter or pipelined chunks never trigger false timeouts).
    #[inline]
    pub const fn stall_timeout_us(&self) -> u64 {
        const MIN_STALL_TIMEOUT_US: u64 = 5_000;
        let raw = self.ewma_rtt_us.saturating_add(self.rtt_var_us.saturating_mul(4));
        if raw < MIN_STALL_TIMEOUT_US { MIN_STALL_TIMEOUT_US } else { raw }
    }

    /// Latency-critical startup silent-death timeout: `min(ewma_rtt + 4 * rtt_var, 50_000)`.
    #[inline]
    pub const fn startup_stall_timeout_us(&self) -> u64 {
        let s = self.stall_timeout_us();
        if s < STARTUP_SILENT_DEATH_CUTOFF_US { s } else { STARTUP_SILENT_DEATH_CUTOFF_US }
    }

    /// Earliest-Finish-Time (EFT) duration in microseconds for dispatching an additional
    /// `chunk_bytes` onto this source:
    /// `ewma_rtt_us + ((in_flight_bytes + chunk_bytes) * 1_000_000) / max(ewma_bps, 1)`.
    ///
    /// `Suspect` peers incur a `2x` EFT penalty; `DeadTransient` and `BannedTamper` return `u64::MAX`.
    #[inline]
    pub fn relative_eft_us(&self, chunk_bytes: u64) -> u64 {
        match self.state {
            PeerState::BannedTamper | PeerState::DeadTransient { .. } => return u64::MAX,
            PeerState::Active | PeerState::Suspect => {}
        }
        let bps = u128::from(if self.ewma_bps == 0 { 1 } else { self.ewma_bps });
        let queued_bytes = u128::from(self.in_flight_bytes).saturating_add(u128::from(chunk_bytes));
        let transfer_us_128 = queued_bytes.saturating_mul(1_000_000u128) / bps;
        let transfer_us = u64::try_from(transfer_us_128).unwrap_or(u64::MAX);
        let base = self.ewma_rtt_us.saturating_add(transfer_us);
        if matches!(self.state, PeerState::Suspect) {
            base.saturating_mul(2)
        } else {
            base
        }
    }

    /// Absolute Earliest-Finish-Time `EFT(s, c) = now_us + relative_eft_us(chunk_bytes)`.
    #[inline]
    pub fn eft_us(&self, now_us: u64, chunk_bytes: u64) -> u64 {
        let rel = self.relative_eft_us(chunk_bytes);
        if rel == u64::MAX { u64::MAX } else { now_us.saturating_add(rel) }
    }

    /// Relative predicted completion time from `now = 0` (backwards-compatible alias for
    /// [`PeerStats::relative_eft_us`]).
    #[inline]
    pub fn predicted_finish_us(&self, chunk_bytes: u64) -> u64 {
        self.relative_eft_us(chunk_bytes)
    }

    /// Estimated remaining duration from `now_us` for an already in-flight chunk dispatched at
    /// `dispatched_us`.
    #[inline]
    pub fn remaining_duration_us(&self, chunk_bytes: u64, dispatched_us: u64, now_us: u64) -> u64 {
        match self.state {
            PeerState::BannedTamper | PeerState::DeadTransient { .. } => return u64::MAX,
            PeerState::Active | PeerState::Suspect => {}
        }
        let elapsed = now_us.saturating_sub(dispatched_us);
        let bps = u128::from(if self.ewma_bps == 0 { 1 } else { self.ewma_bps });
        let tx_us_128 = u128::from(chunk_bytes).saturating_mul(1_000_000u128) / bps;
        let expected_total = self
            .ewma_rtt_us
            .saturating_add(u64::try_from(tx_us_128).unwrap_or(u64::MAX));
        let base_rem = if elapsed >= self.stall_timeout_us() {
            self.stall_timeout_us().saturating_mul(4)
        } else {
            expected_total.saturating_sub(elapsed).max(1)
        };
        if matches!(self.state, PeerState::Suspect) {
            base_rem.saturating_mul(2)
        } else {
            base_rem
        }
    }

    /// Updates `min_rtt_us`, Jacobson/Karels `ewma_rtt_us` + `rtt_var_us`, and goodput `ewma_bps`
    /// after a cryptographically verified chunk delivery.
    #[inline]
    pub fn record_verified_delivery(&mut self, chunk_bytes: u64, elapsed_us: u64) {
        let elapsed = if elapsed_us == 0 { 1 } else { elapsed_us };
        let prev_rtt = if self.ewma_rtt_us == 0 { elapsed } else { self.ewma_rtt_us };
        let prev_var = if self.rtt_var_us == 0 { 1 } else { self.rtt_var_us };
        let prev_timeout = self.stall_timeout_us();

        if self.min_rtt_us == 0 || elapsed < self.min_rtt_us {
            self.min_rtt_us = elapsed;
        }

        // Jacobson/Karels SRTT (alpha = 1/8) and RTTVAR (beta = 1/4).
        let abs_err = elapsed.abs_diff(prev_rtt);
        let next_var = prev_var.saturating_mul(3).saturating_add(abs_err) / 4;
        self.rtt_var_us = if next_var == 0 { 1 } else { next_var };
        let next_rtt = prev_rtt.saturating_mul(7).saturating_add(elapsed) / 8;
        self.ewma_rtt_us = if next_rtt == 0 { 1 } else { next_rtt };

        // Integer EWMA goodput (alpha = 1/4) in bytes/sec without overflow.
        let sample_bps_128 = u128::from(chunk_bytes)
            .saturating_mul(1_000_000u128)
            / u128::from(elapsed);
        let sample_bps = u64::try_from(sample_bps_128.max(1)).unwrap_or(u64::MAX);
        let next_bps = self.ewma_bps.saturating_mul(3).saturating_add(sample_bps) / 4;
        self.ewma_bps = if next_bps == 0 { 1 } else { next_bps };
        self.ewma_kbps = (self.ewma_bps / 1000).max(1);

        self.consecutive_timeouts = 0;
        if !matches!(self.state, PeerState::BannedTamper) {
            if elapsed > prev_timeout && sample_bps < self.ewma_bps / 2 {
                self.state = PeerState::Suspect;
            } else {
                self.state = PeerState::Active;
            }
        }
        self.verified_chunks = self.verified_chunks.saturating_add(1);
    }

    /// Transitions health on one stall/timeout (`Active -> Suspect`, `Suspect -> DeadTransient`
    /// with exponential backoff `5s -> 15s -> 60s`). Never alters `BannedTamper`.
    #[inline]
    pub fn record_timeout(&mut self, now_us: u64) {
        if matches!(self.state, PeerState::BannedTamper) {
            return;
        }
        self.consecutive_timeouts = self.consecutive_timeouts.saturating_add(1);
        match self.state {
            PeerState::Active => {
                self.state = PeerState::Suspect;
            }
            PeerState::Suspect => {
                let backoff_us = DEAD_BACKOFF_INITIAL_US;
                self.state = PeerState::DeadTransient {
                    retry_at_us: now_us.saturating_add(backoff_us),
                    backoff_us,
                };
            }
            PeerState::DeadTransient { backoff_us, .. } => {
                let next = next_dead_backoff(backoff_us);
                self.state = PeerState::DeadTransient {
                    retry_at_us: now_us.saturating_add(next),
                    backoff_us: next,
                };
            }
            PeerState::BannedTamper => {}
        }
    }

    /// Immediately marks a peer `DeadTransient` on hard connection reset / EOF (`5s -> 15s -> 60s`).
    #[inline]
    pub fn record_connection_reset(&mut self, now_us: u64) {
        if matches!(self.state, PeerState::BannedTamper) {
            return;
        }
        self.consecutive_timeouts = self.consecutive_timeouts.saturating_add(2);
        let next = match self.state {
            PeerState::DeadTransient { backoff_us, .. } => next_dead_backoff(backoff_us),
            _ => DEAD_BACKOFF_INITIAL_US,
        };
        self.state = PeerState::DeadTransient {
            retry_at_us: now_us.saturating_add(next),
            backoff_us: next,
        };
    }

    /// Revives an expired `DeadTransient` peer back to `Suspect` (1 probe slot) once `now_us >= retry_at_us`.
    #[inline]
    pub fn maybe_revive(&mut self, now_us: u64) -> bool {
        if let PeerState::DeadTransient { retry_at_us, .. } = self.state
            && now_us >= retry_at_us
        {
            self.state = PeerState::Suspect;
            return true;
        }
        false
    }
}

#[inline]
const fn next_dead_backoff(prev_us: u64) -> u64 {
    if prev_us < DEAD_BACKOFF_INITIAL_US {
        DEAD_BACKOFF_INITIAL_US
    } else if prev_us < DEAD_BACKOFF_SECOND_US {
        DEAD_BACKOFF_SECOND_US
    } else {
        DEAD_BACKOFF_MAX_US
    }
}

/// Planted-bug controls for the `blaze-sim` DST oracle (Rules 43 & 53).
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum SwarmPlant {
    None,
    /// Planted bug: skip BLAKE3 + Merkle proof verification on peer-delivered chunks.
    SkipPeerMerkleCheck,
    /// Planted bug: ignore peer EFT speed and always dispatch to `OriginCdn` first.
    IgnorePeerSpeed,
    /// Planted bug: omit proactive `StreamAction::CancelTransfer` for losing legs on race win.
    SkipCancelOnWin,
    /// Planted bug: never steal/re-dispatch chunks from a dead or stalled peer.
    NoWorkStealOnDeadPeer,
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
    hedge_dispatched_us: u64,
    preempted: bool,
}

impl InFlightChunk {
    const EMPTY: InFlightChunk = InFlightChunk {
        primary: None,
        primary_dispatched_us: 0,
        hedge: None,
        hedge_dispatched_us: 0,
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

/// SOTA Hybrid Latency/Throughput/Dead-Peer Cryptographic Chunk Scheduler over [`StreamExecMachine`].
#[blaze::linear]
pub struct SwarmPeerScheduler<'id> {
    machine: StreamExecMachine<'id>,
    origin_stats: PeerStats,
    peers: UnmanagedVec<'id, PeerEntry>,
    bitset_words: UnmanagedVec<'id, u64>,
    bloom_blocks: UnmanagedVec<'id, BloomBlock>,
    in_flight: UnmanagedVec<'id, InFlightChunk>,
    hedges_emitted: u64,
    cancellations_emitted: u64,
    steals_emitted: u64,
    peers_banned: u64,
    advertised_chunks: u64,
    plant: SwarmPlant,
}

impl<'id> SwarmPeerScheduler<'id> {
    /// Starts a new hybrid P2P speed-ranked chunk scheduler from a Rule-74 [`VerifiedStreamHeader`].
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
            cancellations_emitted: 0,
            steals_emitted: 0,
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

    /// Periodic sans-IO timer tick: revives expired `DeadTransient` peers, detects stalled/dead
    /// peers (`ewma_rtt + 4 * rtt_var`, capped at 50 ms for startup), cancels & steals their
    /// chunks onto healthy sources, and steals slow stragglers when a `>1.5x` faster source is idle.
    pub fn on_tick<A: Allocator>(
        &mut self,
        now_us: u64,
        out_actions: &mut UnmanagedVec<'id, StreamAction>,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<usize, StreamExecError> {
        if self.machine.is_halted() || self.machine.is_complete() {
            return Ok(0);
        }
        self.run_health_and_stealing(now_us, out_actions, alloc)
    }

    /// Handles an explicit transport-layer transfer failure (TCP RST / EOF / socket timeout) on
    /// `(source, chunk_id)`: transitions the peer `Active -> Suspect -> DeadTransient` and
    /// immediately steals/re-dispatches the chunk to the fastest clean source.
    pub fn on_transfer_failed<A: Allocator>(
        &mut self,
        source: ChunkSource,
        chunk_id: u32,
        now_us: u64,
        is_connection_reset: bool,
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
        let byte_len = u64::from(desc.byte_len);

        let mut released = false;
        if let Some(flight) = self.in_flight.as_mut_slice().get_mut(ci) {
            if flight.primary == Some(source) {
                flight.primary = None;
                released = true;
            } else if flight.hedge == Some(source) {
                flight.hedge = None;
                released = true;
            }
        }
        if released {
            self.decrement_in_flight(source, byte_len);
        }

        if let Some(p) = self.peer_mut(source) {
            if is_connection_reset {
                p.stats.record_connection_reset(now_us);
            } else {
                p.stats.record_timeout(now_us);
            }
        }

        if self.plant == SwarmPlant::NoWorkStealOnDeadPeer {
            return Ok(());
        }

        if self.machine.chunk_state(chunk_id) != Some(ChunkState::VerifiedAndMapped) {
            let flight = self.in_flight.as_slice()[ci];
            if flight.primary.is_none() && flight.hedge.is_none() {
                if let Some(next_src) = self.pick_fastest_source(&desc, now_us, Some(source))
                    .or_else(|| self.pick_fastest_source(&desc, now_us, None))
                {
                    self.increment_in_flight(next_src, byte_len);
                    self.in_flight.as_mut_slice()[ci].primary = Some(next_src);
                    self.in_flight.as_mut_slice()[ci].primary_dispatched_us = now_us;
                    self.steals_emitted = self.steals_emitted.saturating_add(1);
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
                }
            }
        }
        Ok(())
    }

    /// Plans the next hybrid batch of `StreamAction::FetchChunkFrom` (and any stall/steal
    /// `StreamAction::CancelTransfer`) actions at `now_us`:
    ///
    /// 1. Runs dead-peer timeout detection + `>1.5x` straggler work-stealing.
    /// 2. **Regime 1 (`StartupSpine` + preempted lazy-slot):** Happy-Eyeballs speculative race at
    ///    `t = 0` dispatches simultaneously to BOTH the fastest eligible peer AND `OriginCdn`.
    /// 3. **Regime 2 (`HotCore` -> `ColdTail`):** EFT cooperative scheduling assigns disjoint
    ///    chunks across all active peers + `OriginCdn` up to each source's dynamic BDP window.
    pub fn plan_next_fetches<A: Allocator>(
        &mut self,
        now_us: u64,
        out_actions: &mut UnmanagedVec<'id, StreamAction>,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<usize, StreamExecError> {
        if self.machine.is_halted() || self.machine.is_complete() {
            return Ok(0);
        }
        let mut emitted = self.run_health_and_stealing(now_us, out_actions, alloc)?;
        let chunk_count = self.machine.header().chunks().len();

        // Regime 1: Latency-critical StartupSpine + preempted lazy-slot chunks.
        // Happy-Eyeballs speculative race at t = 0: dispatch fastest peer AND OriginCdn in parallel!
        let mut ci = 0usize;
        while ci < chunk_count {
            let desc = self.machine.header().chunks()[ci];
            if self.machine.chunk_state(desc.chunk_id) == Some(ChunkState::VerifiedAndMapped) {
                ci += 1;
                continue;
            }
            let flight = self.in_flight.as_slice()[ci];
            let is_urgent = desc.priority == ChunkPriority::StartupSpine || flight.preempted;
            if !is_urgent {
                ci += 1;
                continue;
            }
            let byte_len = u64::from(desc.byte_len);

            if flight.primary.is_none() && flight.hedge.is_none() {
                if self.plant == SwarmPlant::IgnorePeerSpeed {
                    if let Some(src) = self.pick_fastest_source(&desc, now_us, None) {
                        self.increment_in_flight(src, byte_len);
                        self.in_flight.as_mut_slice()[ci].primary = Some(src);
                        self.in_flight.as_mut_slice()[ci].primary_dispatched_us = now_us;
                        out_actions
                            .try_push(
                                alloc,
                                StreamAction::FetchChunkFrom {
                                    source: src,
                                    chunk_id: desc.chunk_id,
                                    byte_offset: desc.byte_offset,
                                    byte_len: desc.byte_len,
                                    hedged: false,
                                },
                            )
                            .map_err(|_| StreamExecError::AllocFailure)?;
                        emitted += 1;
                    }
                } else {
                    let best_peer = self.pick_fastest_peer_only(&desc, now_us, None);
                    let origin_ok = self.origin_has_capacity();
                    if let Some(peer_src) = best_peer {
                        // Primary leg -> lowest-EFT peer.
                        self.increment_in_flight(peer_src, byte_len);
                        self.in_flight.as_mut_slice()[ci].primary = Some(peer_src);
                        self.in_flight.as_mut_slice()[ci].primary_dispatched_us = now_us;
                        out_actions
                            .try_push(
                                alloc,
                                StreamAction::FetchChunkFrom {
                                    source: peer_src,
                                    chunk_id: desc.chunk_id,
                                    byte_offset: desc.byte_offset,
                                    byte_len: desc.byte_len,
                                    hedged: false,
                                },
                            )
                            .map_err(|_| StreamExecError::AllocFailure)?;
                        emitted += 1;

                        // Speculative Happy-Eyeballs hedge leg -> OriginCdn at t = 0!
                        if origin_ok {
                            self.increment_in_flight(ChunkSource::OriginCdn, byte_len);
                            self.in_flight.as_mut_slice()[ci].hedge = Some(ChunkSource::OriginCdn);
                            self.in_flight.as_mut_slice()[ci].hedge_dispatched_us = now_us;
                            self.hedges_emitted = self.hedges_emitted.saturating_add(1);
                            out_actions
                                .try_push(
                                    alloc,
                                    StreamAction::FetchChunkFrom {
                                        source: ChunkSource::OriginCdn,
                                        chunk_id: desc.chunk_id,
                                        byte_offset: desc.byte_offset,
                                        byte_len: desc.byte_len,
                                        hedged: true,
                                    },
                                )
                                .map_err(|_| StreamExecError::AllocFailure)?;
                            emitted += 1;
                        }
                    } else if let Some(src) = self.pick_fastest_source(&desc, now_us, None) {
                        self.increment_in_flight(src, byte_len);
                        self.in_flight.as_mut_slice()[ci].primary = Some(src);
                        self.in_flight.as_mut_slice()[ci].primary_dispatched_us = now_us;
                        out_actions
                            .try_push(
                                alloc,
                                StreamAction::FetchChunkFrom {
                                    source: src,
                                    chunk_id: desc.chunk_id,
                                    byte_offset: desc.byte_offset,
                                    byte_len: desc.byte_len,
                                    hedged: false,
                                },
                            )
                            .map_err(|_| StreamExecError::AllocFailure)?;
                        emitted += 1;
                    }
                }
            } else if let Some(primary_src) = flight.primary
                && flight.hedge.is_none()
            {
                // If an urgent primary stalled past its startup cutoff, hedge onto next fastest distinct source!
                let cutoff = self
                    .source_stats(primary_src)
                    .map_or(STARTUP_SILENT_DEATH_CUTOFF_US, |s| s.startup_stall_timeout_us());
                if now_us.saturating_sub(flight.primary_dispatched_us) >= cutoff {
                    if let Some(hedge_src) =
                        self.pick_fastest_source(&desc, now_us, Some(primary_src))
                    {
                        self.increment_in_flight(hedge_src, byte_len);
                        self.in_flight.as_mut_slice()[ci].hedge = Some(hedge_src);
                        self.in_flight.as_mut_slice()[ci].hedge_dispatched_us = now_us;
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

        // Regime 2: Throughput-critical HotCore (.blzpgo-ordered) -> ColdTail.
        // Assign disjoint chunks by minimum EFT up to each source's dynamic BDP window (~0% dup bytes!).
        let mut idx = 0usize;
        while idx < chunk_count {
            let desc = self.machine.header().chunks()[idx];
            if self.machine.chunk_state(desc.chunk_id) == Some(ChunkState::VerifiedAndMapped) {
                idx += 1;
                continue;
            }
            let flight = self.in_flight.as_slice()[idx];
            let is_urgent = desc.priority == ChunkPriority::StartupSpine || flight.preempted;
            if is_urgent || flight.primary.is_some() || flight.hedge.is_some() {
                idx += 1;
                continue;
            }
            let Some(best_src) = self.pick_fastest_source(&desc, now_us, None) else {
                idx += 1;
                continue;
            };
            let byte_len = u64::from(desc.byte_len);
            self.increment_in_flight(best_src, byte_len);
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

        Ok(emitted)
    }

    /// Detects stalled/dead peers (`ewma_rtt + 4 * rtt_var`, capped at 50 ms on startup), emits
    /// `CancelTransfer` + steals their chunks onto healthy sources, and steals slow stragglers
    /// whenever an idle/fast source has `EFT(fast) * 3 < remaining_EFT(slow) * 2` (`>1.5x` faster).
    fn run_health_and_stealing<A: Allocator>(
        &mut self,
        now_us: u64,
        out_actions: &mut UnmanagedVec<'id, StreamAction>,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<usize, StreamExecError> {
        // Revive any DeadTransient peer whose exponential backoff has elapsed into Suspect.
        for p in self.peers.as_mut_slice() {
            let _ = p.stats.maybe_revive(now_us);
        }

        if self.plant == SwarmPlant::NoWorkStealOnDeadPeer {
            return Ok(0);
        }

        let mut actions_emitted = 0usize;
        let chunk_count = self.machine.header().chunks().len();

        let mut ci = 0usize;
        while ci < chunk_count {
            let desc = self.machine.header().chunks()[ci];
            if self.machine.chunk_state(desc.chunk_id) == Some(ChunkState::VerifiedAndMapped) {
                ci += 1;
                continue;
            }
            let flight = self.in_flight.as_slice()[ci];
            let byte_len = u64::from(desc.byte_len);
            let is_urgent = desc.priority == ChunkPriority::StartupSpine || flight.preempted;

            // 1. Check primary peer timeout (dead/stalled peer detection!).
            if let Some(primary_src) = flight.primary {
                let is_peer = !matches!(primary_src, ChunkSource::OriginCdn);
                if is_peer {
                    let (already_dead, timeout_us) = self.source_stats(primary_src).map_or(
                        (false, 1),
                        |s| {
                            let dead = matches!(
                                s.state,
                                PeerState::DeadTransient { .. } | PeerState::BannedTamper
                            );
                            let to = if is_urgent {
                                s.startup_stall_timeout_us()
                            } else {
                                s.stall_timeout_us()
                            };
                            (dead, to)
                        },
                    );
                    let elapsed = now_us.saturating_sub(flight.primary_dispatched_us);
                    if already_dead || elapsed >= timeout_us {
                        if !already_dead
                            && let Some(p) = self.peer_mut(primary_src)
                        {
                            p.stats.record_timeout(now_us);
                        }
                        // Cancel stalled primary leg & release its in-flight slot.
                        self.in_flight.as_mut_slice()[ci].primary = None;
                        self.decrement_in_flight(primary_src, byte_len);
                        out_actions
                            .try_push(
                                alloc,
                                StreamAction::CancelTransfer {
                                    source: primary_src,
                                    chunk_id: desc.chunk_id,
                                },
                            )
                            .map_err(|_| StreamExecError::AllocFailure)?;
                        self.cancellations_emitted = self.cancellations_emitted.saturating_add(1);
                        actions_emitted += 1;

                        // If no hedge leg is already mid-flight, immediately steal onto fastest clean source!
                        if self.in_flight.as_slice()[ci].hedge.is_none() {
                            if let Some(stealer) = self
                                .pick_fastest_source(&desc, now_us, Some(primary_src))
                                .or_else(|| self.pick_fastest_source(&desc, now_us, None))
                            {
                                self.increment_in_flight(stealer, byte_len);
                                self.in_flight.as_mut_slice()[ci].primary = Some(stealer);
                                self.in_flight.as_mut_slice()[ci].primary_dispatched_us = now_us;
                                self.steals_emitted = self.steals_emitted.saturating_add(1);
                                out_actions
                                    .try_push(
                                        alloc,
                                        StreamAction::FetchChunkFrom {
                                            source: stealer,
                                            chunk_id: desc.chunk_id,
                                            byte_offset: desc.byte_offset,
                                            byte_len: desc.byte_len,
                                            hedged: false,
                                        },
                                    )
                                    .map_err(|_| StreamExecError::AllocFailure)?;
                                actions_emitted += 1;
                            }
                        }
                        ci += 1;
                        continue;
                    }
                }
            }

            // 2. Regime-2 cooperative straggler work-stealing (>1.5x faster idle source steals!).
            let flight_now = self.in_flight.as_slice()[ci];
            if !is_urgent
                && let Some(slow_src) = flight_now.primary
                && flight_now.hedge.is_none()
            {
                let slow_rem = self.source_stats(slow_src).map_or(u64::MAX, |s| {
                    s.remaining_duration_us(byte_len, flight_now.primary_dispatched_us, now_us)
                });
                if let Some(fast_src) = self.pick_fastest_source(&desc, now_us, Some(slow_src)) {
                    let fast_dur = self
                        .source_stats(fast_src)
                        .map_or(u64::MAX, |s| s.relative_eft_us(byte_len));
                    // Steal when `fast` is strictly >1.5x faster: `fast_dur * 3 < slow_rem * 2`.
                    let fast_lhs = u128::from(fast_dur).saturating_mul(3);
                    let slow_rhs = u128::from(slow_rem).saturating_mul(2);
                    if fast_dur != u64::MAX && fast_lhs < slow_rhs {
                        self.in_flight.as_mut_slice()[ci].primary = Some(fast_src);
                        self.in_flight.as_mut_slice()[ci].primary_dispatched_us = now_us;
                        self.decrement_in_flight(slow_src, byte_len);
                        self.increment_in_flight(fast_src, byte_len);
                        self.steals_emitted = self.steals_emitted.saturating_add(1);
                        self.cancellations_emitted = self.cancellations_emitted.saturating_add(1);
                        out_actions
                            .try_push(
                                alloc,
                                StreamAction::CancelTransfer {
                                    source: slow_src,
                                    chunk_id: desc.chunk_id,
                                },
                            )
                            .map_err(|_| StreamExecError::AllocFailure)?;
                        out_actions
                            .try_push(
                                alloc,
                                StreamAction::FetchChunkFrom {
                                    source: fast_src,
                                    chunk_id: desc.chunk_id,
                                    byte_offset: desc.byte_offset,
                                    byte_len: desc.byte_len,
                                    hedged: false,
                                },
                            )
                            .map_err(|_| StreamExecError::AllocFailure)?;
                        actions_emitted += 2;
                    }
                }
            }

            ci += 1;
        }

        Ok(actions_emitted)
    }

    /// Handles a lazy-slot fault from `blaze-launch-rt`: parks the slot in [`StreamExecMachine`]
    /// and immediately launches a Happy-Eyeballs race (fastest peer + `OriginCdn`) if the chunk is
    /// not yet in flight.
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
                    needs_dispatch = slot.primary.is_none() && slot.hedge.is_none();
                }
                if needs_dispatch
                    && let Some(desc) = self.machine.header().chunk(chunk_id).copied()
                {
                    let blen = u64::from(byte_len);
                    let best_peer = if self.plant == SwarmPlant::IgnorePeerSpeed {
                        None
                    } else {
                        self.pick_fastest_peer_only(&desc, now_us, None)
                    };
                    if let Some(peer_src) = best_peer {
                        self.increment_in_flight(peer_src, blen);
                        self.in_flight.as_mut_slice()[ci].primary = Some(peer_src);
                        self.in_flight.as_mut_slice()[ci].primary_dispatched_us = now_us;
                        out_actions
                            .try_push(
                                alloc,
                                StreamAction::FetchChunkFrom {
                                    source: peer_src,
                                    chunk_id,
                                    byte_offset,
                                    byte_len,
                                    hedged: false,
                                },
                            )
                            .map_err(|_| StreamExecError::AllocFailure)?;
                        if self.origin_has_capacity() {
                            self.increment_in_flight(ChunkSource::OriginCdn, blen);
                            self.in_flight.as_mut_slice()[ci].hedge = Some(ChunkSource::OriginCdn);
                            self.in_flight.as_mut_slice()[ci].hedge_dispatched_us = now_us;
                            self.hedges_emitted = self.hedges_emitted.saturating_add(1);
                            out_actions
                                .try_push(
                                    alloc,
                                    StreamAction::FetchChunkFrom {
                                        source: ChunkSource::OriginCdn,
                                        chunk_id,
                                        byte_offset,
                                        byte_len,
                                        hedged: true,
                                    },
                                )
                                .map_err(|_| StreamExecError::AllocFailure)?;
                        }
                    } else if let Some(best) = self.pick_fastest_source(&desc, now_us, None) {
                        self.increment_in_flight(best, blen);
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
        }
        Ok(resolution)
    }

    /// Processes a chunk received from `source` after `elapsed_us` microseconds.
    ///
    /// - Verifies byte length, constant-time BLAKE3 digest, and [`MerkleProof`] against
    ///   `VerifiedStreamHeader::merkle_root` BEFORE mapping any byte (Rule 74).
    /// - Tampered untrusted peer -> permanently marks `PeerState::BannedTamper`, emits
    ///   [`StreamAction::BanPeer`], maps ZERO bytes, and immediately re-dispatches the chunk to
    ///   the next fastest clean source (if no clean hedge leg is already running).
    /// - Tampered `OriginCdn` -> immediate hard [`StreamExecError::SecurityRefusal`] (Rule 3).
    /// - Verified chunk -> updates Jacobson/Karels SRTT + RTTVAR + `ewma_bps` + BDP window,
    ///   proactively emits [`StreamAction::CancelTransfer`] for every losing in-flight leg,
    ///   advances [`StreamExecMachine`], emits [`StreamAction::AdvertiseLocalChunk`], and triggers
    ///   straggler work-stealing!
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
        let byte_len = u64::from(desc.byte_len);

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
            self.decrement_in_flight(source, byte_len);
        }

        // Verify cryptographically BEFORE accepting, rewarding stats, or calling StreamExecMachine.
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
                        if self.machine.chunk_state(chunk_id) != Some(ChunkState::VerifiedAndMapped)
                        {
                            let flight = self.in_flight.as_slice()[ci];
                            let next_src = if flight.primary.is_none() && flight.hedge.is_none() {
                                self.pick_fastest_source(&desc, now_us, None)
                            } else if flight.primary.is_none() {
                                self.pick_fastest_peer_only(&desc, now_us, flight.hedge)
                            } else {
                                None
                            };
                            if let Some(next_src) = next_src {
                                self.increment_in_flight(next_src, byte_len);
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
                            } else if flight.primary.is_none()
                                && flight.hedge.is_none()
                                && self.origin_stats.state == PeerState::BannedTamper
                            {
                                return Err(StreamExecError::SecurityRefusal(
                                    security_failure_for(
                                        chunk_id,
                                        desc.byte_len,
                                        bytes.len(),
                                        reason,
                                    ),
                                ));
                            }
                        }
                        return Ok(());
                    }
                    ChunkSource::OriginCdn => {
                        self.origin_stats.state = PeerState::BannedTamper;
                        return self
                            .machine
                            .on_chunk_received(chunk_id, bytes, merkle_proof, out_actions, alloc);
                    }
                }
            }
        }

        // Cryptographically verified: update Jacobson/Karels SRTT + RTTVAR + goodput + BDP stats.
        self.record_verified_stats(source, byte_len, elapsed_us);

        // If a losing race leg arrived after the chunk was already mapped, ignore silently.
        if self.machine.chunk_state(chunk_id) == Some(ChunkState::VerifiedAndMapped) {
            return Ok(());
        }

        // Proactively cancel EVERY other in-flight duplicate leg for this now-verified chunk!
        let mut leftover_primary = None;
        let mut leftover_hedge = None;
        if let Some(flight) = self.in_flight.as_mut_slice().get_mut(ci) {
            leftover_primary = flight.primary.take();
            leftover_hedge = flight.hedge.take();
        }
        if let Some(loser) = leftover_primary {
            self.decrement_in_flight(loser, byte_len);
            if self.plant != SwarmPlant::SkipCancelOnWin {
                out_actions
                    .try_push(alloc, StreamAction::CancelTransfer { source: loser, chunk_id })
                    .map_err(|_| StreamExecError::AllocFailure)?;
                self.cancellations_emitted = self.cancellations_emitted.saturating_add(1);
            }
        }
        if let Some(loser) = leftover_hedge {
            self.decrement_in_flight(loser, byte_len);
            if self.plant != SwarmPlant::SkipCancelOnWin {
                out_actions
                    .try_push(alloc, StreamAction::CancelTransfer { source: loser, chunk_id })
                    .map_err(|_| StreamExecError::AllocFailure)?;
                self.cancellations_emitted = self.cancellations_emitted.saturating_add(1);
            }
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

        // Newly freed fast source can immediately steal any slow straggler >1.5x behind!
        let _ = self.run_health_and_stealing(now_us, out_actions, alloc)?;
        Ok(())
    }

    #[inline]
    fn origin_has_capacity(&self) -> bool {
        self.origin_stats.state != PeerState::BannedTamper
            && !matches!(self.origin_stats.state, PeerState::DeadTransient { .. })
            && self.origin_stats.in_flight_chunks < self.origin_stats.effective_max_in_flight()
    }

    /// Selects the lowest-EFT eligible peer (`LanPeer` / `WanPeer`) holding `desc` with spare BDP
    /// capacity (excluding `OriginCdn` and `exclude`).
    fn pick_fastest_peer_only(
        &self,
        desc: &ChunkDesc,
        now_us: u64,
        exclude: Option<ChunkSource>,
    ) -> Option<ChunkSource> {
        let chunk_bytes = u64::from(desc.byte_len);
        let mut best: Option<(ChunkSource, u64, u64, u64)> = None;

        for peer in self.peers.as_slice() {
            let src = peer.source();
            if exclude == Some(src) {
                continue;
            }
            if matches!(
                peer.stats.state,
                PeerState::BannedTamper | PeerState::DeadTransient { .. }
            ) {
                continue;
            }
            if peer.stats.in_flight_chunks >= peer.stats.effective_max_in_flight() {
                continue;
            }
            if !self.peer_has_chunk(peer, desc) {
                continue;
            }
            let eft = peer.stats.eft_us(now_us, chunk_bytes);
            if Self::is_better_candidate(
                best,
                src,
                eft,
                peer.stats.ewma_bps,
                peer.stats.ewma_rtt_us,
            ) {
                best = Some((src, eft, peer.stats.ewma_bps, peer.stats.ewma_rtt_us));
            }
        }
        best.map(|(src, _, _, _)| src)
    }

    /// Selects the active/suspect non-banned source (including `OriginCdn`, excluding `exclude`)
    /// that holds `desc`, has spare dynamic BDP capacity, and minimizes `EFT(s, c)`.
    fn pick_fastest_source(
        &self,
        desc: &ChunkDesc,
        now_us: u64,
        exclude: Option<ChunkSource>,
    ) -> Option<ChunkSource> {
        let chunk_bytes = u64::from(desc.byte_len);

        if self.plant == SwarmPlant::IgnorePeerSpeed {
            if exclude != Some(ChunkSource::OriginCdn) && self.origin_has_capacity() {
                return Some(ChunkSource::OriginCdn);
            }
        }

        let mut best: Option<(ChunkSource, u64, u64, u64)> = None;

        if exclude != Some(ChunkSource::OriginCdn) && self.origin_has_capacity() {
            let eft = self.origin_stats.eft_us(now_us, chunk_bytes);
            best = Some((
                ChunkSource::OriginCdn,
                eft,
                self.origin_stats.ewma_bps,
                self.origin_stats.ewma_rtt_us,
            ));
        }

        for peer in self.peers.as_slice() {
            let src = peer.source();
            if exclude == Some(src) {
                continue;
            }
            if matches!(
                peer.stats.state,
                PeerState::BannedTamper | PeerState::DeadTransient { .. }
            ) {
                continue;
            }
            if peer.stats.in_flight_chunks >= peer.stats.effective_max_in_flight() {
                continue;
            }
            if !self.peer_has_chunk(peer, desc) {
                continue;
            }
            let eft = peer.stats.eft_us(now_us, chunk_bytes);
            if Self::is_better_candidate(
                best,
                src,
                eft,
                peer.stats.ewma_bps,
                peer.stats.ewma_rtt_us,
            ) {
                best = Some((src, eft, peer.stats.ewma_bps, peer.stats.ewma_rtt_us));
            }
        }

        best.map(|(src, _, _, _)| src)
    }

    #[inline]
    fn is_better_candidate(
        current: Option<(ChunkSource, u64, u64, u64)>,
        src: ChunkSource,
        eft: u64,
        bps: u64,
        rtt: u64,
    ) -> bool {
        match current {
            None => true,
            Some((best_src, best_eft, best_bps, best_rtt)) => match eft.cmp(&best_eft) {
                Ordering::Less => true,
                Ordering::Greater => false,
                Ordering::Equal => match bps.cmp(&best_bps) {
                    Ordering::Greater => true,
                    Ordering::Less => false,
                    Ordering::Equal => match rtt.cmp(&best_rtt) {
                        Ordering::Less => true,
                        Ordering::Greater => false,
                        Ordering::Equal => src.rank_tiebreak() < best_src.rank_tiebreak(),
                    },
                },
            },
        }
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

    fn increment_in_flight(&mut self, source: ChunkSource, byte_len: u64) {
        match source {
            ChunkSource::OriginCdn => {
                self.origin_stats.in_flight_chunks =
                    self.origin_stats.in_flight_chunks.saturating_add(1);
                self.origin_stats.in_flight_bytes =
                    self.origin_stats.in_flight_bytes.saturating_add(byte_len);
            }
            ChunkSource::LanPeer(id) | ChunkSource::WanPeer(id) => {
                for p in self.peers.as_mut_slice() {
                    if p.id == id {
                        p.stats.in_flight_chunks = p.stats.in_flight_chunks.saturating_add(1);
                        p.stats.in_flight_bytes = p.stats.in_flight_bytes.saturating_add(byte_len);
                        break;
                    }
                }
            }
        }
    }

    fn decrement_in_flight(&mut self, source: ChunkSource, byte_len: u64) {
        match source {
            ChunkSource::OriginCdn => {
                self.origin_stats.in_flight_chunks =
                    self.origin_stats.in_flight_chunks.saturating_sub(1);
                self.origin_stats.in_flight_bytes =
                    self.origin_stats.in_flight_bytes.saturating_sub(byte_len);
            }
            ChunkSource::LanPeer(id) | ChunkSource::WanPeer(id) => {
                for p in self.peers.as_mut_slice() {
                    if p.id == id {
                        p.stats.in_flight_chunks = p.stats.in_flight_chunks.saturating_sub(1);
                        p.stats.in_flight_bytes = p.stats.in_flight_bytes.saturating_sub(byte_len);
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
    pub const fn cancellations_emitted(&self) -> u64 {
        self.cancellations_emitted
    }

    #[inline]
    pub const fn steals_emitted(&self) -> u64 {
        self.steals_emitted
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
    fn p2p_bdp_window_scales_deeply_for_high_rtt_cdn_and_tightly_for_lan() {
        // 1 Gbps / 50 ms WAN CDN -> BDP = ceil(125MB/s * 0.05s / 64KiB) + 1 -> clamped to 32!
        let fast_wan = PeerStats::new(125_000_000, 50_000, 32);
        assert_eq!(fast_wan.bdp_chunks(), 32);

        // 2 Gbps / 300 us LAN -> BDP = ceil(250MB/s * 0.0003s / 64KiB) + 1 = 2 + 1 = 3!
        let lan = PeerStats::default_lan_peer();
        assert_eq!(lan.bdp_chunks(), 3);
        assert!(lan.bdp_chunks() < fast_wan.bdp_chunks());
    }

    #[test]
    fn p2p_happy_eyeballs_startup_race_cancels_loser_and_fast_lan_wins() {
        let counting = Counting::new(TestHeap);
        with_brand(|brand| {
            let alloc = BrandedAlloc::new(&counting, brand);
            let mut bufs = [SlotBuf::EMPTY; 8];
            for i in 0usize..8usize {
                bufs[i] = SlotBuf::make(1, u32::try_from(i).unwrap_or(0));
            }
            let mut payloads = FixedVec::<SlotPayload<'_>, 8>::new();
            for i in 0usize..8usize {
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
            let slow_origin = PeerStats::new(12_500_000, 30_000, 8);
            let mut started = LinearGuard::new(
                must_ok(SwarmPeerScheduler::start(hdr, |_| false, slow_origin, &alloc), "start"),
                |s| s.free(&alloc),
            );
            let fast_lan = PeerStats::new(1_250_000_000, 200, 12);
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

            // Regime 1 Happy-Eyeballs at t=0: StartupSpine chunk 0 dispatched to BOTH LanPeer(1) AND OriginCdn!
            assert!(actions.as_slice().iter().any(|a| matches!(
                a,
                StreamAction::FetchChunkFrom {
                    source: ChunkSource::LanPeer(PeerId(1)),
                    chunk_id: 0,
                    hedged: false,
                    ..
                }
            )));
            assert!(actions.as_slice().iter().any(|a| matches!(
                a,
                StreamAction::FetchChunkFrom {
                    source: ChunkSource::OriginCdn,
                    chunk_id: 0,
                    hedged: true,
                    ..
                }
            )));

            // LanPeer(1) delivers StartupSpine chunks 0 and 1 in 220 us -> immediately emits CancelTransfer for OriginCdn!
            let mut deliver_actions = LinearGuard::new(
                UnmanagedVec::new(),
                |v: UnmanagedVec<'_, StreamAction>| v.free(&alloc),
            );
            for cid in [0u32, 1u32] {
                must_ok(
                    started.scheduler.on_chunk_received_from(
                        ChunkSource::LanPeer(PeerId(1)),
                        cid,
                        must_some(bundle.chunk_bytes(cid), "chunk"),
                        must_some(bundle.proof(cid), "proof"),
                        220,
                        220,
                        &mut deliver_actions,
                        &alloc,
                    ),
                    "deliver startup",
                );
            }
            assert!(started.scheduler.machine().is_launched());
            assert!(deliver_actions.as_slice().iter().any(|a| matches!(
                a,
                StreamAction::CancelTransfer { source: ChunkSource::OriginCdn, chunk_id: 0 }
            )));
            assert!(deliver_actions.as_slice().iter().any(|a| matches!(
                a,
                StreamAction::CancelTransfer { source: ChunkSource::OriginCdn, chunk_id: 1 }
            )));
            assert!(started.scheduler.cancellations_emitted() >= 2);
        });
        counting.assert_empty();
    }

    #[test]
    fn p2p_silent_dead_lan_peer_transitions_suspect_to_dead_transient_and_origin_steals() {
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
                        "dead-pkg",
                        "dead-bin",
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

            // Peer 1 (fast LAN) accepts chunks 1, 2, 3, then silently dies (laptop closed)!
            let mut peer1_stats = PeerStats::default_lan_peer();
            peer1_stats.max_in_flight = 4;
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

            let mut actions = LinearGuard::new(
                UnmanagedVec::new(),
                |v: UnmanagedVec<'_, StreamAction>| v.free(&alloc),
            );
            let _ = must_ok(started.scheduler.plan_next_fetches(0, &mut actions, &alloc), "plan t=0");

            // OriginCdn completes StartupSpine chunk 0 cleanly (0 ms stall because Happy-Eyeballs already launched it!).
            actions.clear();
            must_ok(
                started.scheduler.on_chunk_received_from(
                    ChunkSource::OriginCdn,
                    0,
                    must_some(bundle.chunk_bytes(0), "c0"),
                    must_some(bundle.proof(0), "p0"),
                    25_000,
                    25_000,
                    &mut actions,
                    &alloc,
                ),
                "origin delivers startup chunk 0",
            );
            assert!(started.scheduler.machine().is_launched());

            // Advance virtual clock past Peer 1's Jacobson/Karels timeout -> Peer 1 goes Active -> Suspect -> DeadTransient,
            // CancelTransfer fires (either immediately when OriginCdn completes at t=25ms or on the t=30ms tick),
            // and OriginCdn steals chunks 1..=3!
            let _ = must_ok(started.scheduler.on_tick(30_000, &mut actions, &alloc), "tick 30ms");
            assert!(matches!(
                must_some(started.scheduler.peer_stats(PeerId(1)), "p1").state,
                PeerState::DeadTransient { .. }
            ));
            assert!(actions.as_slice().iter().any(|a| matches!(
                a,
                StreamAction::CancelTransfer { source: ChunkSource::LanPeer(PeerId(1)), .. }
            )));
            assert!(started.scheduler.steals_emitted() >= 1);

            // OriginCdn delivers stolen chunks 1, 2, 3 -> 100% complete with zero deadlocks!
            for cid in [1u32, 2u32, 3u32] {
                actions.clear();
                must_ok(
                    started.scheduler.on_chunk_received_from(
                        ChunkSource::OriginCdn,
                        cid,
                        must_some(bundle.chunk_bytes(cid), "c"),
                        must_some(bundle.proof(cid), "p"),
                        25_000,
                        55_000,
                        &mut actions,
                        &alloc,
                    ),
                    "origin delivers stolen chunk",
                );
            }
            assert!(started.scheduler.machine().is_complete());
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

            let evil_stats = PeerStats::new(1_000_000_000, 100, 8);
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
                "peer tamper bans peer without crashing",
            );

            // Peer 99 permanently BannedTamper (never revived even after 100 seconds!), 0 bytes mapped!
            assert!(
                must_some(started.scheduler.peer_stats(PeerId(99)), "evil").state
                    == PeerState::BannedTamper
            );
            let _ = must_ok(
                started.scheduler.on_tick(100_000_000, &mut actions, &alloc),
                "tick far future",
            );
            assert!(
                must_some(started.scheduler.peer_stats(PeerId(99)), "evil still banned").state
                    == PeerState::BannedTamper
            );
            assert_eq!(started.scheduler.peers_banned(), 1);
            assert!(!started.scheduler.machine().is_launched());
            assert!(started.scheduler.machine().chunk_state(0) == Some(ChunkState::Missing));
            assert!(actions.as_slice().iter().any(|a| matches!(
                a,
                StreamAction::BanPeer { peer: PeerId(99), reason: BanReason::ChunkDigestMismatch }
            )));

            // Honest Peer 2 delivers clean chunk 0 -> verified, mapped, launched, advertised!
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

            // OriginCdn tamper MUST hard-abort with SecurityRefusal!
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
                        &[0],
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
                    if chunk_id != 0 {
                        assert!(source == ChunkSource::OriginCdn);
                    }
                }
            }
            assert!(actions.as_slice().iter().any(|a| matches!(
                a,
                StreamAction::FetchChunkFrom {
                    source: ChunkSource::LanPeer(PeerId(5)),
                    chunk_id: 0,
                    ..
                }
            )));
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
            let origin_rtt = tape.int_in(20_000..=40_000, "origin_rtt_us");
            let slow_origin = PeerStats::new(10_000_000, origin_rtt, 8);
            let mut started = LinearGuard::new(
                SwarmPeerScheduler::start_planted(hdr, |_| false, slow_origin, plant, &alloc)
                    .map_err(|_| oracle("start failed"))?,
                |s| s.free(&alloc),
            );

            // Peer 1: fast LAN peer (200..=500 us RTT) holding all chunks.
            let lan_rtt = tape.int_in(200..=500, "lan_rtt_us");
            let fast_lan = PeerStats::new(1_000_000_000, lan_rtt, 8);
            started
                .scheduler
                .register_peer_full(PeerId(1), true, "http://10.0.0.1:41729", fast_lan, &alloc)
                .map_err(|_| oracle("reg lan"))?;

            // Scenario selector: sudden silent LAN peer death mid-stream vs malicious peer vs normal race.
            let lan_dies_silently = tape.coin("lan_dies_silently");
            let has_evil = !lan_dies_silently && tape.coin("include_malicious_peer");
            if has_evil {
                let evil_stats = PeerStats::new(2_000_000_000, 100, 4);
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
                |v: UnmanagedVec<'_, (ChunkSource, u32, u64)>| v.free(&alloc),
            );
            let mut now_us = 0u64;
            let mut first_startup_src: Option<ChunkSource> = None;
            let mut saw_startup_race = false;
            let mut saw_cancel_on_win = false;
            let mut lan_delivered_before_death = 0usize;

            for _step in 0..96 {
                if started.scheduler.machine().is_complete() {
                    break;
                }
                actions.clear();
                let _ = started
                    .scheduler
                    .plan_next_fetches(now_us, &mut actions, &alloc)
                    .map_err(|_| oracle("plan failed"))?;
                for act in actions.as_slice() {
                    match *act {
                        StreamAction::FetchChunkFrom { source, chunk_id, hedged, .. } => {
                            if chunk_id == 0 && !hedged && first_startup_src.is_none() {
                                first_startup_src = Some(source);
                            }
                            if chunk_id < 2 && hedged {
                                saw_startup_race = true;
                            }
                            let arrival = now_us.saturating_add(match source {
                                ChunkSource::LanPeer(_) => lan_rtt,
                                ChunkSource::WanPeer(_) => 15_000,
                                ChunkSource::OriginCdn => origin_rtt,
                            });
                            pending
                                .try_push(&alloc, (source, chunk_id, arrival))
                                .map_err(|_| oracle("push pending failed"))?;
                        }
                        StreamAction::CancelTransfer { source, chunk_id } => {
                            // Remove cancelled transfer from in-flight network queue!
                            let mut k = 0usize;
                            while k < pending.len() {
                                let (ps, pc, _) = pending.as_slice()[k];
                                if ps == source && pc == chunk_id {
                                    let _ = pending.remove_swap(k);
                                } else {
                                    k += 1;
                                }
                            }
                        }
                        _ => {}
                    }
                }

                // Pick earliest-arriving non-dead packet (or advance clock if only dead LAN packets sit in queue).
                let mut best_idx: Option<usize> = None;
                let mut best_arr = u64::MAX;
                for (pi, &(psrc, _, parr)) in pending.as_slice().iter().enumerate() {
                    // Simulate 100% silent packet blackhole once Peer 1 dies!
                    if lan_dies_silently
                        && psrc == ChunkSource::LanPeer(PeerId(1))
                        && lan_delivered_before_death >= 1
                    {
                        continue;
                    }
                    if parr < best_arr {
                        best_arr = parr;
                        best_idx = Some(pi);
                    }
                }

                let Some(pick) = best_idx else {
                    // Only dead LAN packets remain -> advance virtual clock so `on_tick` detects death & steals!
                    now_us = now_us.saturating_add(5_000);
                    actions.clear();
                    let _ = started
                        .scheduler
                        .on_tick(now_us, &mut actions, &alloc)
                        .map_err(|_| oracle("on_tick failed"))?;
                    for act in actions.as_slice() {
                        match *act {
                            StreamAction::CancelTransfer { source, chunk_id } => {
                                let mut k = 0usize;
                                while k < pending.len() {
                                    let (ps, pc, _) = pending.as_slice()[k];
                                    if ps == source && pc == chunk_id {
                                        let _ = pending.remove_swap(k);
                                    } else {
                                        k += 1;
                                    }
                                }
                            }
                            StreamAction::FetchChunkFrom { source, chunk_id, .. } => {
                                let arrival = now_us.saturating_add(match source {
                                    ChunkSource::LanPeer(_) => lan_rtt,
                                    ChunkSource::WanPeer(_) => 15_000,
                                    ChunkSource::OriginCdn => origin_rtt,
                                });
                                pending
                                    .try_push(&alloc, (source, chunk_id, arrival))
                                    .map_err(|_| oracle("push stolen failed"))?;
                            }
                            _ => {}
                        }
                    }
                    continue;
                };

                let (src, cid, arr_us) = pending.as_slice()[pick];
                let _ = pending.remove_swap(pick);
                if arr_us > now_us {
                    now_us = arr_us;
                }
                if src == ChunkSource::LanPeer(PeerId(1)) {
                    lan_delivered_before_death += 1;
                }

                let mut buf = [0u8; 64];
                let orig = bundle.chunk_bytes(cid).ok_or_else(|| oracle("missing chunk"))?;
                buf.copy_from_slice(orig);
                let is_tampered = src == ChunkSource::LanPeer(PeerId(2));
                if is_tampered {
                    buf[0] ^= 0x01;
                }
                let had_in_flight_loser = !is_tampered
                    && pending.as_slice().iter().any(|&(ps, pc, _)| pc == cid && ps != src);
                let elapsed = match src {
                    ChunkSource::LanPeer(_) => lan_rtt,
                    _ => origin_rtt,
                };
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

                if had_in_flight_loser {
                    let cancelled_this = actions.as_slice().iter().any(|a| {
                        matches!(a, StreamAction::CancelTransfer { chunk_id, .. } if *chunk_id == cid)
                    });
                    if !cancelled_this {
                        return Err(oracle(
                            "startup race winner failed to emit CancelTransfer for loser",
                        ));
                    }
                    saw_cancel_on_win = true;
                }

                if is_tampered {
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
                    match *act {
                        StreamAction::CancelTransfer { source, chunk_id } => {
                            saw_cancel_on_win = true;
                            let mut k = 0usize;
                            while k < pending.len() {
                                let (ps, pc, _) = pending.as_slice()[k];
                                if ps == source && pc == chunk_id {
                                    let _ = pending.remove_swap(k);
                                } else {
                                    k += 1;
                                }
                            }
                        }
                        StreamAction::FetchChunkFrom { source, chunk_id, .. } => {
                            let arrival = now_us.saturating_add(match source {
                                ChunkSource::LanPeer(_) => lan_rtt,
                                ChunkSource::WanPeer(_) => 15_000,
                                ChunkSource::OriginCdn => origin_rtt,
                            });
                            pending
                                .try_push(&alloc, (source, chunk_id, arrival))
                                .map_err(|_| oracle("push redispatch failed"))?;
                        }
                        _ => {}
                    }
                }
            }

            // Oracle invariant 1: MUST complete even under 100% sudden silent LAN peer death!
            if !started.scheduler.machine().is_complete() {
                return Err(oracle("swarm deadlocked without stealing from dead peer"));
            }
            if lan_dies_silently {
                tape.reached("dead_lan_peer_stolen");
            }
            // Oracle invariant 2: fast LAN peer MUST be chosen over slow OriginCdn for StartupSpine chunk 0!
            if first_startup_src == Some(ChunkSource::OriginCdn) {
                return Err(oracle("slow OriginCdn chosen over 100x faster LAN peer"));
            }
            // Oracle invariant 3: observe CancelTransfer emission on clean race wins.
            if saw_startup_race && saw_cancel_on_win {
                tape.reached("cancel_transfer_emitted");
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
            "skip-cancel-on-win" => SwarmPlant::SkipCancelOnWin,
            "no-work-steal-dead-peer" => SwarmPlant::NoWorkStealOnDeadPeer,
            _ => panic!("unknown p2p_swarm plant tag"),
        }
    }

    fn run_p2p_dst_tagged(tape: &Tape, tag: &'static str) -> Result<(), Broke> {
        run_p2p_dst_case(tape, p2p_plant_from_tag(tag))
    }

    #[test]
    fn p2p_dst_256_seeds_clean() {
        let cfg = Config::cases(256).must_reach(&[
            "tampered_peer_banned",
            "dead_lan_peer_stolen",
            "cancel_transfer_emitted",
            "fast_peer_completed",
        ]);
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

    #[test]
    fn p2p_dst_oracle_catches_skip_cancel_on_win() {
        blaze_sim::control(
            Config::cases(256),
            "none",
            "skip-cancel-on-win",
            "startup race winner failed to emit CancelTransfer for loser",
            run_p2p_dst_tagged,
        );
    }

    #[test]
    fn p2p_dst_oracle_catches_no_work_steal_on_dead_peer() {
        blaze_sim::control(
            Config::cases(256),
            "none",
            "no-work-steal-dead-peer",
            "swarm deadlocked without stealing from dead peer",
            run_p2p_dst_tagged,
        );
    }
}
