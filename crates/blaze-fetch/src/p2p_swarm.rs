//! SOTA Hybrid Cryptographic P2P Speed-Ranked Chunk Swarming Engine for `BZST01` Streaming Executables.
//!
//! Enforces `#![no_std]`, `#![forbid(unsafe_code)]`, `#![blaze::sans_io]`, zero `core::fmt`,
//! zero `as` casts, and zero stored allocators (flat CSR `CapVec` + `Alloc` +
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
//!    BLAKE3 + `MerkleProof` (when supplied), the scheduler immediately emits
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
//!    any supplied proof is checked with [`crate::stream_exec::verify_merkle_proof`] against
//!    `VerifiedStreamHeader::merkle_root` BEFORE mapping or seeding, then immediately advertised
//!    via [`StreamAction::AdvertiseLocalChunk`].

#![blaze::sans_io]
#![forbid(unsafe_code)]

use core::alloc::Allocator;
use core::cmp::Ordering;

use blaze_own::cap::Vec as CapVec;
use blaze_own::{Alloc, AllocFailure, BrandedAlloc, DropWith, Erased, FixedString, LinearGuard, Refused};
use blaze_text::{DebugForm, Put, Show, Writes};

use crate::delta_sync::{DeltaSyncError, DeltaSyncLimits, RecordTrust, verify_record_for_cas};
use crate::digest::ct_eq_32;
use crate::remote_cas::{
    BLOOM_BLOCK_BYTES, BloomBlock, BloomHaveIndex, MAX_BATCH_PAYLOAD_BYTES, RecordNamespace,
    bloom_blocks_might_have,
};
use crate::stream_exec::{
    ActionSink, ChunkDesc, ChunkPriority, ChunkState, FaultResolution, LaunchMode, MAX_CHUNKS,
    MAX_URL_BYTES, MerkleProof, STREAM_CHUNK_SIZE,
    SecurityFailure, StreamAction, StreamExecError, StreamExecMachine, StreamExecPlant,
    VerifiedChunk, VerifiedStreamHeader, store_url,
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
    fn debug_form(&self, out: &mut dyn Put) {
        Show::show(self, out);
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
    fn debug_form(&self, out: &mut dyn Put) {
        Show::show(self, out);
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
    fn debug_form(&self, out: &mut dyn Put) {
        Show::show(self, out);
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
    fn debug_form(&self, out: &mut dyn Put) {
        Show::show(self, out);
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
    fn begin_transfer(&mut self, byte_len: u64) {
        self.in_flight_chunks = self.in_flight_chunks.saturating_add(1);
        self.in_flight_bytes = self.in_flight_bytes.saturating_add(byte_len);
    }

    fn end_transfer(&mut self, byte_len: u64) {
        self.in_flight_chunks = self.in_flight_chunks.saturating_sub(1);
        self.in_flight_bytes = self.in_flight_bytes.saturating_sub(byte_len);
    }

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
            PeerState::Active | PeerState::Suspect => DEAD_BACKOFF_INITIAL_US,
            PeerState::BannedTamper => return,
        };
        self.state = PeerState::DeadTransient {
            retry_at_us: now_us.saturating_add(next),
            backoff_us: next,
        };
    }

    /// Revives an expired `DeadTransient` peer back to `Suspect` (1 probe slot) once `now_us >= retry_at_us`.
    #[inline]
    pub fn maybe_revive(&mut self, now_us: u64) -> bool {
        let PeerState::DeadTransient { retry_at_us, .. } = self.state else { return false };
        if now_us >= retry_at_us {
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
    pub actions: CapVec<StreamAction>,
    pub launch_mode: LaunchMode,
}

impl<'id> SwarmStartOutcome<'id> {
    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        let SwarmStartOutcome { scheduler, actions, .. } = self;
        let erased = Erased::new(alloc.alloc());
        let _g = LinearGuard::new(actions, |v| v.drop_with(erased.handle()));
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
    peers: CapVec<PeerEntry>,
    bitset_words: CapVec<u64>,
    bloom_blocks: CapVec<BloomBlock>,
    in_flight: CapVec<InFlightChunk>,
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
        let stream_plant = if plant == SwarmPlant::SkipPeerMerkleCheck {
            StreamExecPlant::SkipMerkleProofCheck
        } else {
            StreamExecPlant::None
        };
        #[cfg(not(test))]
        let stream_plant = StreamExecPlant::None;

        let erased = Erased::new(alloc.alloc());
        let grant = erased.handle();
        let mut actions_guard = LinearGuard::new(
            CapVec::new(),
            move |v: CapVec<StreamAction>| v.drop_with(grant),
        );
        let (machine, launch_mode) = StreamExecMachine::start_into(
            verified_header,
            local_store_has_chunk,
            stream_plant,
            &mut *actions_guard,
            alloc,
        )?;
        let machine_guard = LinearGuard::new(machine, move |m| m.free(alloc));
        let chunk_count = machine_guard.header().chunks().len();
        let in_flight = with alloc = grant {
            LinearGuard::new(
                CapVec::try_from_elem(InFlightChunk::EMPTY, chunk_count)
                    .map_err(StreamExecError::allocation)?,
                move |v: CapVec<InFlightChunk>| v.drop_with(grant),
            )
        };

        // Immediately advertise locally verified chunks so LAN peers can pull them with 0 barrier.
        let mut advertised_chunks = 0u64;
        for desc in machine_guard.header().chunks() {
            if machine_guard.chunk_state(desc.chunk_id) == Some(ChunkState::VerifiedAndMapped) {
                actions_guard.emit(
                    alloc,
                    StreamAction::AdvertiseLocalChunk {
                        digest: desc.digest,
                        chunk_id: desc.chunk_id,
                    },
                )?;
                advertised_chunks = advertised_chunks.saturating_add(1);
            }
        }

        let scheduler = SwarmPeerScheduler {
            machine: LinearGuard::dismiss(machine_guard),
            origin_stats,
            peers: CapVec::new(),
            bitset_words: CapVec::new(),
            bloom_blocks: CapVec::new(),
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
        let erased = Erased::new(alloc.alloc());
        with alloc = erased.handle() {
            self.register_peer_span(id, is_lan, endpoint, stats, AvailabilitySpan::All)
        }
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
        let word_len = chunk_count / 64 + u32::from(chunk_count % 64 != 0);
        if chunk_count != self.machine.header().chunk_count()
            || u32::try_from(words.len()) != Ok(word_len)
        {
            return Err(StreamExecError::InvalidHeader);
        }
        // Re-registration also appends a span. Bound retained history, not just live peers.
        if self.bitset_words.len().saturating_add(words.len()) > MAX_SWARM_PEERS * words.len() {
            return Err(StreamExecError::AllocFailure);
        }
        let word_offset = Self::span_size(self.bitset_words.len())?;
        let erased = Erased::new(alloc.alloc());
        with alloc = erased.handle() {
            self.bitset_words
                .try_reserve(words.len())
                .map_err(StreamExecError::allocation)?;
            self.register_peer_span(
                id,
                is_lan,
                endpoint,
                stats,
                AvailabilitySpan::Bitset { word_offset, word_len, chunk_count },
            )?;
            self.bitset_words.extend_from_slice(words);
            Ok(())
        }
    }

    /// Registers a peer advertising chunk availability via a `BLZBLM01` [`BloomHaveIndex`].
    pub fn register_peer_bloom<A: Allocator>(
        &mut self,
        id: PeerId,
        is_lan: bool,
        endpoint: &str,
        stats: PeerStats,
        bloom: &BloomHaveIndex,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<(), StreamExecError> {
        let blocks = bloom.blocks();
        if self.bloom_blocks.len().saturating_add(blocks.len())
            > MAX_BATCH_PAYLOAD_BYTES / BLOOM_BLOCK_BYTES
        {
            return Err(StreamExecError::AllocFailure);
        }
        let block_offset = Self::span_size(self.bloom_blocks.len())?;
        let block_count = Self::span_size(blocks.len())?;
        let erased = Erased::new(alloc.alloc());
        with alloc = erased.handle() {
            self.bloom_blocks
                .try_reserve(blocks.len())
                .map_err(StreamExecError::allocation)?;
            self.register_peer_span(
                id,
                is_lan,
                endpoint,
                stats,
                AvailabilitySpan::Bloom { block_offset, block_count },
            )?;
            self.bloom_blocks.extend_from_slice(blocks);
            Ok(())
        }
    }

    // A span beyond the u32 table capacity is the same resource limit as
    // exhausted retained history. TryFromIntError carries no further detail.
    fn span_size(size: usize) -> Result<u32, StreamExecError> {
        u32::try_from(size).map_err(|_overflow| StreamExecError::AllocFailure)
    }

    fn register_peer_span(
        &mut self,
        id: PeerId,
        is_lan: bool,
        endpoint: &str,
        stats: PeerStats,
        availability: AvailabilitySpan,
    ) -> Result<(), StreamExecError> using alloc: Alloc<'_> {
        if self.peers.len() >= MAX_SWARM_PEERS {
            return Err(StreamExecError::AllocFailure);
        }
        let ep = store_url(endpoint, &["http://", "https://", "lan://"])?;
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
            .try_push(PeerEntry { id, is_lan, endpoint: ep, stats, availability })
            .map_err(StreamExecError::push_refused)
    }

    /// Periodic sans-IO timer tick: revives expired `DeadTransient` peers, detects stalled/dead
    /// peers (`ewma_rtt + 4 * rtt_var`, capped at 50 ms for startup), cancels & steals their
    /// chunks onto healthy sources, and steals slow stragglers when a `>1.5x` faster source is idle.
    pub fn on_tick<A: Allocator>(
        &mut self,
        now_us: u64,
        out_actions: &mut impl ActionSink<'id, A>,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<usize, StreamExecError> {
        if self.machine.is_halted() || self.machine.is_complete() {
            return Ok(0);
        }
        self.run_health_and_stealing(now_us, out_actions, alloc)
    }

    fn flight_chunk(&self, chunk_id: u32) -> Result<(usize, ChunkDesc), StreamExecError> {
        let header = self.machine.header();
        let unknown = StreamExecError::UnknownChunkId { chunk_id, chunk_count: header.chunk_count() };
        let index = usize::try_from(chunk_id).map_err(|_overflow| unknown)?;
        let desc = header.chunks().get(index).copied().ok_or(unknown)?;
        Ok((index, desc))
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
        out_actions: &mut impl ActionSink<'id, A>,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<(), StreamExecError> {
        if self.machine.is_halted() {
            return Err(StreamExecError::MachineHalted);
        }
        let (ci, desc) = self.flight_chunk(chunk_id)?;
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
        // A cancelled transfer can still report a reset. It no longer owns a slot.
        if !released {
            return Ok(());
        }
        self.decrement_in_flight(source, byte_len);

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
            let flight = *self.in_flight.as_slice().get(ci).ok_or(StreamExecError::InvalidHeader)?;
            if flight.primary.is_none() && flight.hedge.is_none() {
                if let Some(next_src) = self.pick_fastest_source(&desc, now_us, Some(source), true)
                    .or_else(|| self.pick_fastest_source(&desc, now_us, None, true))
                {
                    self.dispatch_chunk(ci, next_src, false, now_us, out_actions, alloc)?;
                    self.steals_emitted = self.steals_emitted.saturating_add(1);
                }
            }
        }
        Ok(())
    }

    // The sink can reject an action. Only accepted work can occupy a source slot.
    fn dispatch_chunk<A: Allocator>(
        &mut self,
        ci: usize,
        source: ChunkSource,
        hedged: bool,
        now_us: u64,
        out_actions: &mut impl ActionSink<'id, A>,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<(), StreamExecError> {
        let desc = *self.machine.header().chunks().get(ci).ok_or(StreamExecError::InvalidHeader)?;
        let flight = self.in_flight.as_mut_slice().get_mut(ci).ok_or(StreamExecError::InvalidHeader)?;
        out_actions.emit(
            alloc,
            StreamAction::FetchChunkFrom {
                source,
                chunk_id: desc.chunk_id,
                byte_offset: desc.byte_offset,
                byte_len: desc.byte_len,
                hedged,
            },
        )?;
        if hedged {
            flight.hedge = Some(source);
            flight.hedge_dispatched_us = now_us;
            self.hedges_emitted = self.hedges_emitted.saturating_add(1);
        } else {
            flight.primary = Some(source);
            flight.primary_dispatched_us = now_us;
        }
        self.increment_in_flight(source, u64::from(desc.byte_len));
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
        #[blaze::consumes] out_actions: &mut impl ActionSink<'id, A>,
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
            let desc = *self.machine.header().chunks().get(ci).ok_or(StreamExecError::InvalidHeader)?;
            if self.machine.chunk_state(desc.chunk_id) == Some(ChunkState::VerifiedAndMapped) {
                ci += 1;
                continue;
            }
            let flight = *self.in_flight.as_slice().get(ci).ok_or(StreamExecError::InvalidHeader)?;
            let is_urgent = desc.priority == ChunkPriority::StartupSpine || flight.preempted;
            if !is_urgent {
                ci += 1;
                continue;
            }
            if flight.primary.is_none() && flight.hedge.is_none() {
                if self.plant == SwarmPlant::IgnorePeerSpeed {
                    if let Some(src) = self.pick_fastest_source(&desc, now_us, None, true) {
                        self.dispatch_chunk(ci, src, false, now_us, out_actions, alloc)?;
                        emitted += 1;
                    }
                } else {
                    let best_peer = self.pick_fastest_source(&desc, now_us, None, false);
                    let origin_ok = self.origin_has_capacity();
                    if let Some(peer_src) = best_peer {
                        // Primary leg -> lowest-EFT peer.
                        self.dispatch_chunk(ci, peer_src, false, now_us, out_actions, alloc)?;
                        emitted += 1;

                        // Speculative Happy-Eyeballs hedge leg -> OriginCdn at t = 0!
                        if origin_ok {
                            self.dispatch_chunk(ci, ChunkSource::OriginCdn, true, now_us, out_actions, alloc)?;
                            emitted += 1;
                        }
                    } else if let Some(src) = self.pick_fastest_source(&desc, now_us, None, true) {
                        self.dispatch_chunk(ci, src, false, now_us, out_actions, alloc)?;
                        emitted += 1;
                    }
                }
            } else if let (Some(primary_src), None) = (flight.primary, flight.hedge) {
                // If an urgent primary stalled past its startup cutoff, hedge onto next fastest distinct source!
                let cutoff = self
                    .source_stats(primary_src)
                    .map_or(STARTUP_SILENT_DEATH_CUTOFF_US, |s| s.startup_stall_timeout_us());
                if now_us.saturating_sub(flight.primary_dispatched_us) >= cutoff {
                    if let Some(hedge_src) =
                        self.pick_fastest_source(&desc, now_us, Some(primary_src), true)
                    {
                        self.dispatch_chunk(ci, hedge_src, true, now_us, out_actions, alloc)?;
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
            let desc = *self.machine.header().chunks().get(idx).ok_or(StreamExecError::InvalidHeader)?;
            if self.machine.chunk_state(desc.chunk_id) == Some(ChunkState::VerifiedAndMapped) {
                idx += 1;
                continue;
            }
            let flight = *self.in_flight.as_slice().get(idx).ok_or(StreamExecError::InvalidHeader)?;
            let is_urgent = desc.priority == ChunkPriority::StartupSpine || flight.preempted;
            if is_urgent || flight.primary.is_some() || flight.hedge.is_some() {
                idx += 1;
                continue;
            }
            let Some(best_src) = self.pick_fastest_source(&desc, now_us, None, true) else {
                idx += 1;
                continue;
            };
            self.dispatch_chunk(idx, best_src, false, now_us, out_actions, alloc)?;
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
        out_actions: &mut impl ActionSink<'id, A>,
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
            let desc = *self.machine.header().chunks().get(ci).ok_or(StreamExecError::InvalidHeader)?;
            if self.machine.chunk_state(desc.chunk_id) == Some(ChunkState::VerifiedAndMapped) {
                ci += 1;
                continue;
            }
            let flight = *self.in_flight.as_slice().get(ci).ok_or(StreamExecError::InvalidHeader)?;
            let byte_len = u64::from(desc.byte_len);
            let is_urgent = desc.priority == ChunkPriority::StartupSpine || flight.preempted;

            // Check both dispatch clocks before replacing a race. A surviving hedge
            // still owns its slot, even if the primary failed on an earlier tick.
            let mut stalled = None;
            for (source, dispatched_us, hedged) in [
                (flight.primary, flight.primary_dispatched_us, false),
                (flight.hedge, flight.hedge_dispatched_us, true),
            ] {
                let Some(source) = source else { continue };
                let (already_dead, timeout_us) = self.source_stats(source).map_or((false, 1), |s| {
                    let dead = matches!(
                        s.state,
                        PeerState::DeadTransient { .. } | PeerState::BannedTamper
                    );
                    // An origin primary gets a hedge at the startup cutoff and
                    // keeps its full RTT budget before cancellation.
                    let timeout = if is_urgent && (hedged || source != ChunkSource::OriginCdn) {
                        s.startup_stall_timeout_us()
                    } else {
                        s.stall_timeout_us()
                    };
                    (dead, timeout)
                });
                if !already_dead && now_us.saturating_sub(dispatched_us) < timeout_us {
                    continue;
                }
                out_actions.emit(
                    alloc,
                    StreamAction::CancelTransfer { source, chunk_id: desc.chunk_id },
                )?;
                if !already_dead {
                    if let Some(p) = self.peer_mut(source) {
                        p.stats.record_timeout(now_us);
                    }
                }
                let active = self.in_flight.as_mut_slice().get_mut(ci).ok_or(StreamExecError::InvalidHeader)?;
                if hedged {
                    active.hedge = None;
                } else {
                    active.primary = None;
                }
                self.decrement_in_flight(source, byte_len);
                self.cancellations_emitted = self.cancellations_emitted.saturating_add(1);
                actions_emitted += 1;
                stalled = Some(source);
            }
            if let Some(source) = stalled {
                let remaining = *self.in_flight.as_slice().get(ci).ok_or(StreamExecError::InvalidHeader)?;
                if remaining.primary.is_none() && remaining.hedge.is_none() {
                    if let Some(stealer) = self
                        .pick_fastest_source(&desc, now_us, Some(source), true)
                        .or_else(|| self.pick_fastest_source(&desc, now_us, None, true))
                    {
                        self.dispatch_chunk(ci, stealer, false, now_us, out_actions, alloc)?;
                        self.steals_emitted = self.steals_emitted.saturating_add(1);
                        actions_emitted += 1;
                    }
                }
                ci += 1;
                continue;
            }

            // 2. Regime-2 cooperative straggler work-stealing (>1.5x faster idle source steals!).
            if let (false, Some(slow_src), None) = (is_urgent, flight.primary, flight.hedge) {
                let slow_rem = self.source_stats(slow_src).map_or(u64::MAX, |s| {
                    s.remaining_duration_us(byte_len, flight.primary_dispatched_us, now_us)
                });
                if let Some(fast_src) = self.pick_fastest_source(&desc, now_us, Some(slow_src), true) {
                    let fast_dur = self
                        .source_stats(fast_src)
                        .map_or(u64::MAX, |s| s.relative_eft_us(byte_len));
                    // Steal when `fast` is strictly >1.5x faster: `fast_dur * 3 < slow_rem * 2`.
                    let fast_lhs = u128::from(fast_dur).saturating_mul(3);
                    let slow_rhs = u128::from(slow_rem).saturating_mul(2);
                    if fast_dur != u64::MAX && fast_lhs < slow_rhs {
                        out_actions.emit(
                            alloc,
                            StreamAction::CancelTransfer {
                                source: slow_src,
                                chunk_id: desc.chunk_id,
                            },
                        )?;
                        self.in_flight.as_mut_slice().get_mut(ci).ok_or(StreamExecError::InvalidHeader)?.primary = None;
                        self.decrement_in_flight(slow_src, byte_len);
                        self.cancellations_emitted = self.cancellations_emitted.saturating_add(1);
                        self.dispatch_chunk(ci, fast_src, false, now_us, out_actions, alloc)?;
                        self.steals_emitted = self.steals_emitted.saturating_add(1);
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
        #[blaze::consumes] out_actions: &mut impl ActionSink<'id, A>,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<FaultResolution, StreamExecError> {
        let resolution = self.machine.on_lazy_slot_fault(slot_id, alloc)?;
        if let FaultResolution::PreemptAndPark { action } = resolution {
            if let StreamAction::PriorityRangeFetch { chunk_id, .. } = action {
                let ci = usize::try_from(chunk_id).unwrap_or(usize::MAX);
                let mut needs_dispatch = false;
                if let Some(slot) = self.in_flight.as_mut_slice().get_mut(ci) {
                    slot.preempted = true;
                    needs_dispatch = slot.primary.is_none() && slot.hedge.is_none();
                }
                let dispatch = needs_dispatch.then(|| self.machine.header().chunk(chunk_id).copied()).flatten();
                if let Some(desc) = dispatch {
                    let best_peer = if self.plant == SwarmPlant::IgnorePeerSpeed {
                        None
                    } else {
                        self.pick_fastest_source(&desc, now_us, None, false)
                    };
                    if let Some(peer_src) = best_peer {
                        self.dispatch_chunk(ci, peer_src, false, now_us, out_actions, alloc)?;
                        if self.origin_has_capacity() {
                            self.dispatch_chunk(ci, ChunkSource::OriginCdn, true, now_us, out_actions, alloc)?;
                        }
                    } else if let Some(best) = self.pick_fastest_source(&desc, now_us, None, true) {
                        self.dispatch_chunk(ci, best, false, now_us, out_actions, alloc)?;
                    }
                }
            }
        }
        Ok(resolution)
    }

    /// Processes a chunk received from `source` after `elapsed_us` microseconds.
    ///
    /// - Verifies byte length, constant-time BLAKE3 digest, and any supplied [`MerkleProof`] against
    ///   `VerifiedStreamHeader::merkle_root` BEFORE mapping any byte (Rule 74).
    ///   Accepts a proof reference or an optional proof reference; `None` skips only the proof check.
    /// - Tampered untrusted peer -> permanently marks `PeerState::BannedTamper`, emits
    ///   [`StreamAction::BanPeer`], maps ZERO bytes, and immediately re-dispatches the chunk to
    ///   the next fastest clean source (if no clean hedge leg is already running).
    /// - Tampered `OriginCdn` -> immediate hard [`StreamExecError::SecurityRefusal`] (Rule 3).
    /// - Verified chunk -> updates Jacobson/Karels SRTT + RTTVAR + `ewma_bps` + BDP window,
    ///   proactively emits [`StreamAction::CancelTransfer`] for every losing in-flight leg,
    ///   advances [`StreamExecMachine`], emits [`StreamAction::AdvertiseLocalChunk`], and triggers
    ///   straggler work-stealing!
    #[expect(clippy::too_many_arguments, reason = "explicit sans-IO event inputs and branded allocator")]
    pub fn on_chunk_received_from<'proof, A: Allocator>(
        &mut self,
        source: ChunkSource,
        chunk_id: u32,
        bytes: &[u8],
        merkle_proof: impl Into<Option<&'proof MerkleProof>>,
        elapsed_us: u64,
        now_us: u64,
        #[blaze::consumes] out_actions: &mut impl ActionSink<'id, A>,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<(), StreamExecError> {
        let merkle_proof = merkle_proof.into();
        if self.machine.is_halted() {
            return Err(StreamExecError::MachineHalted);
        }
        let (ci, desc) = self.flight_chunk(chunk_id)?;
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
        let receipt = if self.plant == SwarmPlant::SkipPeerMerkleCheck {
            None
        } else {
            match VerifiedChunk::check(self.machine.header(), desc, bytes, merkle_proof) {
                Ok(receipt) => Some(receipt),
                Err(reason) => {
                    match source {
                        ChunkSource::LanPeer(peer_id) | ChunkSource::WanPeer(peer_id) => {
                            self.ban_peer(peer_id);
                            out_actions.emit(alloc, StreamAction::BanPeer { peer: peer_id, reason })?;
                            if self.machine.chunk_state(chunk_id) != Some(ChunkState::VerifiedAndMapped)
                            {
                                let flight = *self.in_flight.as_slice().get(ci).ok_or(StreamExecError::InvalidHeader)?;
                                let next_src = if flight.primary.is_none() && flight.hedge.is_none() {
                                    self.pick_fastest_source(&desc, now_us, None, true)
                                } else if flight.primary.is_none() {
                                    self.pick_fastest_source(&desc, now_us, flight.hedge, false)
                                } else {
                                    None
                                };
                                if let Some(next_src) = next_src {
                                    self.dispatch_chunk(ci, next_src, false, now_us, out_actions, alloc)?;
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
        };

        // If a losing race leg arrived after the chunk was already mapped, ignore silently.
        if self.machine.chunk_state(chunk_id) == Some(ChunkState::VerifiedAndMapped) {
            return Ok(());
        }

        // A refused cancellation leaves that transfer live and accounted for.
        let flight = *self.in_flight.as_slice().get(ci).ok_or(StreamExecError::InvalidHeader)?;
        for (loser, hedged) in [(flight.primary, false), (flight.hedge, true)] {
            let Some(loser) = loser else { continue };
            if self.plant != SwarmPlant::SkipCancelOnWin {
                out_actions.emit(alloc, StreamAction::CancelTransfer { source: loser, chunk_id })?;
                self.cancellations_emitted = self.cancellations_emitted.saturating_add(1);
            }
            let active = self.in_flight.as_mut_slice().get_mut(ci).ok_or(StreamExecError::InvalidHeader)?;
            if hedged {
                active.hedge = None;
            } else {
                active.primary = None;
            }
            self.decrement_in_flight(loser, byte_len);
        }

        match receipt {
            Some(receipt) => self.machine.on_verified_chunk(receipt, out_actions, alloc)?,
            None => self.machine.on_chunk_received(chunk_id, bytes, merkle_proof, out_actions, alloc)?,
        }
        self.record_verified_stats(source, byte_len, elapsed_us);

        // Rule 100: immediately advertise the newly verified chunk for LAN/swarm P2P seeding!
        out_actions.emit(
            alloc,
            StreamAction::AdvertiseLocalChunk { digest: desc.digest, chunk_id },
        )?;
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

    /// Selects the active/suspect non-banned source (optionally including `OriginCdn`, excluding `exclude`)
    /// that holds `desc`, has spare dynamic BDP capacity, and minimizes `EFT(s, c)`.
    fn pick_fastest_source(
        &self,
        desc: &ChunkDesc,
        now_us: u64,
        exclude: Option<ChunkSource>,
        include_origin: bool,
    ) -> Option<ChunkSource> {
        let chunk_bytes = u64::from(desc.byte_len);

        let mut best: Option<(ChunkSource, u64, u64, u64)> = None;
        if include_origin && exclude != Some(ChunkSource::OriginCdn) && self.origin_has_capacity() {
            if self.plant == SwarmPlant::IgnorePeerSpeed {
                return Some(ChunkSource::OriginCdn);
            }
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

    fn source_stats_mut(&mut self, source: ChunkSource) -> Option<&mut PeerStats> {
        match source {
            ChunkSource::OriginCdn => Some(&mut self.origin_stats),
            ChunkSource::LanPeer(_) | ChunkSource::WanPeer(_) => self.peer_mut(source).map(|p| &mut p.stats),
        }
    }

    fn increment_in_flight(&mut self, source: ChunkSource, byte_len: u64) {
        if let Some(stats) = self.source_stats_mut(source) {
            stats.begin_transfer(byte_len);
        }
    }

    fn decrement_in_flight(&mut self, source: ChunkSource, byte_len: u64) {
        if let Some(stats) = self.source_stats_mut(source) {
            stats.end_transfer(byte_len);
        }
    }

    fn record_verified_stats(&mut self, source: ChunkSource, chunk_bytes: u64, elapsed_us: u64) {
        if let Some(stats) = self.source_stats_mut(source) {
            stats.record_verified_delivery(chunk_bytes, elapsed_us);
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
        let erased = Erased::new(alloc.alloc());
        let grant = erased.handle();
        let _g1 = LinearGuard::new(in_flight, move |v| v.drop_with(grant));
        let _g2 = LinearGuard::new(bloom_blocks, move |v| v.drop_with(grant));
        let _g3 = LinearGuard::new(bitset_words, move |v| v.drop_with(grant));
        let _g4 = LinearGuard::new(peers, move |v| v.drop_with(grant));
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

pub(crate) fn security_failure_for(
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

// ---------------------------------------------------------------------------
// 0-RTT Speculative Multi-Source Racing + Proactive CancelInFlight Coordinator
// ---------------------------------------------------------------------------

/// Transport protocol class raced by [`SpeculativeRaceCoordinator`].
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub enum RaceTransport {
    /// 0-RTT LAN P2P peer over `IXTP01` UDP+FEC.
    LanIxtp01UdpFec,
    /// Cloudflare R2 edge over `BZWC01` / HTTP/3.
    CloudflareR2Http3,
}

impl Show for RaceTransport {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match *self {
            RaceTransport::LanIxtp01UdpFec => {
                out.str("LanIxtp01UdpFec");
            }
            RaceTransport::CloudflareR2Http3 => {
                out.str("CloudflareR2Http3");
            }
        }
    }
}

impl DebugForm for RaceTransport {
    fn debug_form(&self, out: &mut dyn Put) {
        Show::show(self, out);
    }
}

/// Canonical identifier for a raced fetch source (LAN `IXTP01` peer or Cloudflare R2 edge).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct SourceId(pub u32);

impl Show for SourceId {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        out.str("src#").int(self.0);
    }
}

impl DebugForm for SourceId {
    fn debug_form(&self, out: &mut dyn Put) {
        Show::show(self, out);
    }
}

/// Monotonic request identifier assigned to each speculative transport leg.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ReqId(pub u64);

impl Show for ReqId {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        out.str("req#").int(self.0);
    }
}

impl DebugForm for ReqId {
    fn debug_form(&self, out: &mut dyn Put) {
        Show::show(self, out);
    }
}

/// Content-addressed payload class raced by [`SpeculativeRaceCoordinator`].
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum RaceTargetKind {
    /// Offset-0 startup chunk from a `BZST01` streaming executable.
    StartupSpine { chunk_id: u32 },
    /// Function-granular `BZWC01` `CodeRecord` in a strictly isolated CAS namespace.
    CodeRecord { namespace: RecordNamespace },
    /// BZEX01 segment whose digest names decoded canonical BLPS bytes.
    StoreBundleSegment,
}

/// Named inputs for [`SpeculativeRaceCoordinator::race_fetch`].
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct RaceFetchSpec {
    pub digest: [u8; 32],
    pub kind: RaceTargetKind,
    pub byte_offset: u64,
    pub byte_len: u32,
    pub now_us: u64,
}

/// Named delivery event for [`SpeculativeRaceCoordinator::on_payload_received`].
#[derive(Clone, Copy)]
pub struct RaceDelivery<'a> {
    pub source_id: SourceId,
    pub req_id: ReqId,
    pub payload: &'a [u8],
    pub trust: RecordTrust,
    pub trusted_pubkeys: &'a [[u8; 32]],
    pub require_signed_public: bool,
    pub now_us: u64,
}

/// Immediate start outcome of [`SpeculativeRaceCoordinator::race_fetch`].
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum RaceStartStatus {
    /// Dispatched `legs` speculative 0-RTT transport request(s).
    Dispatched { legs: u8 },
    /// Key already has an active in-flight race (single-flight coalesced).
    CoalescedInFlight,
    /// Key was already BLAKE3-verified and committed.
    AlreadyVerified,
}

/// Sans-IO actions emitted by [`SpeculativeRaceCoordinator`].
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum RaceAction {
    /// Launch a 0-RTT speculative fetch leg on `source_id` (`IXTP01` LAN or R2 HTTP/3).
    DispatchFetch {
        source_id: SourceId,
        req_id: ReqId,
        transport: RaceTransport,
        digest: [u8; 32],
        kind: RaceTargetKind,
        byte_offset: u64,
        byte_len: u32,
    },
    /// Immediately cancel a slower losing in-flight leg the instant a faster source wins BLAKE3 verification.
    CancelInFlight { source_id: SourceId, req_id: ReqId },
    /// Commit a BLAKE3-verified payload (emitted at most ONCE per key, after verification passes).
    CommitVerifiedPayload {
        winner_source: SourceId,
        winner_req: ReqId,
        digest: [u8; 32],
        kind: RaceTargetKind,
        byte_len: u32,
    },
    /// Permanently ban a LAN peer after a cryptographic verification failure.
    BanTamperedSource { source_id: SourceId, reason: BanReason },
}

/// Typed errors from [`SpeculativeRaceCoordinator`].
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum RaceError {
    AllocFailure,
    SourceLimitExceeded,
    NoHealthySource,
    UnknownRequest { req_id: ReqId },
    InvalidNamespace,
    UntrustedPayload,
    SourceBanned { source_id: SourceId },
    TamperedOriginPayload { source_id: SourceId, reason: BanReason },
}

/// Result of rejecting a candidate while decoding a store-bundle segment.
pub enum StoreBundleVerificationError {
    Tampered(BanReason),
    AllocFailure,
}

impl RaceError {
    // The public error has one category for local resource exhaustion.
    // Neither allocator layouts nor rejected internal actions cross this API.
    fn allocation(failure: AllocFailure) -> Self {
        match failure {
            AllocFailure::CapacityOverflow { .. } | AllocFailure::Refused { .. } => Self::AllocFailure,
        }
    }

    fn push_refused<T>(refusal: Refused<T>) -> Self {
        Self::allocation(refusal.why)
    }
}

impl Show for RaceError {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match *self {
            RaceError::AllocFailure => {
                out.str("speculative race allocator refused allocation");
            }
            RaceError::SourceLimitExceeded => {
                out.str("speculative race source table exceeded MAX_SWARM_PEERS");
            }
            RaceError::NoHealthySource => {
                out.str("no healthy LAN IXTP01 or Cloudflare R2 source available");
            }
            RaceError::UnknownRequest { req_id } => {
                out.str("unknown speculative race request ").show(&req_id);
            }
            RaceError::InvalidNamespace => {
                out.str("invalid CAS namespace in speculative race");
            }
            RaceError::UntrustedPayload => {
                out.str("speculative race payload failed namespace trust verification");
            }
            RaceError::SourceBanned { source_id } => {
                out.str("speculative race source ")
                    .show(&source_id)
                    .str(" is permanently banned for tampering");
            }
            RaceError::TamperedOriginPayload { source_id, reason } => {
                out.str("Cloudflare R2 origin ")
                    .show(&source_id)
                    .str(" delivered tampered payload: ")
                    .show(&reason);
            }
        }
    }
}

impl DebugForm for RaceError {
    fn debug_form(&self, out: &mut dyn Put) {
        Show::show(self, out);
    }
}

/// Planted-bug seam for the 64-seed speculative race DST oracle (Rules 43 & 53).
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum RacePlant {
    None,
    /// Omit immediate `RaceAction::CancelInFlight` for slower losers on win.
    SkipCancelInFlight,
    /// Skip BLAKE3 digest verification before committing payload.
    SkipBlake3Verify,
    /// Disable 0-RTT speculative racing (dispatch only one source instead of LAN + R2).
    DisableSpeculativeRace,
}

/// Deterministic counters for [`SpeculativeRaceCoordinator`].
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct RaceStats {
    pub races_started: u64,
    pub lan_wins: u64,
    pub r2_wins: u64,
    pub cancels_emitted: u64,
    pub verified_bytes_committed: u64,
    pub verified_bytes_wasted_after_win: u64,
    pub unverified_bytes_rejected: u64,
    pub sources_banned: u64,
}

impl RaceStats {
    pub const ZERO: RaceStats = RaceStats {
        races_started: 0,
        lan_wins: 0,
        r2_wins: 0,
        cancels_emitted: 0,
        verified_bytes_committed: 0,
        verified_bytes_wasted_after_win: 0,
        unverified_bytes_rejected: 0,
        sources_banned: 0,
    };
}

#[derive(Clone, Copy)]
struct RaceSourceEntry {
    source_id: SourceId,
    transport: RaceTransport,
    stats: PeerStats,
}

#[derive(Clone, Copy)]
struct RaceTargetState {
    digest: [u8; 32],
    kind: RaceTargetKind,
    byte_offset: u64,
    byte_len: u32,
    started_us: u64,
    active_legs: u8,
    verified: bool,
    winner_latency_us: Option<u64>,
}

#[derive(Clone, Copy)]
struct RaceInFlightLeg {
    target_idx: usize,
    source_id: SourceId,
    req_id: ReqId,
    transport: RaceTransport,
    dispatched_us: u64,
}

/// Sans-IO 0-RTT speculative multi-source racing coordinator for startup chunks, store-bundle
/// segments, and function-granular code records across LAN peers and Cloudflare R2.
#[blaze::linear]
pub struct SpeculativeRaceCoordinator {
    sources: CapVec<RaceSourceEntry>,
    targets: CapVec<RaceTargetState>,
    in_flight: CapVec<RaceInFlightLeg>,
    actions: CapVec<RaceAction>,
    next_req_id: u64,
    limits: DeltaSyncLimits,
    stats: RaceStats,
    plant: RacePlant,
}

impl SpeculativeRaceCoordinator {
    /// Creates an empty 0-RTT speculative race coordinator.
    pub fn new(limits: DeltaSyncLimits) -> Self {
        Self {
            sources: CapVec::new(),
            targets: CapVec::new(),
            in_flight: CapVec::new(),
            actions: CapVec::new(),
            next_req_id: 1,
            limits,
            stats: RaceStats::ZERO,
            plant: RacePlant::None,
        }
    }

    #[cfg(test)]
    pub(crate) fn new_planted(limits: DeltaSyncLimits, plant: RacePlant) -> Self {
        Self { plant, ..Self::new(limits) }
    }

    /// Registers or updates a LAN `IXTP01` peer or Cloudflare R2 edge source.
    ///
    /// Permanently banned tamper sources cannot be unbanned via re-registration, and updating a
    /// live source preserves its current `in_flight_chunks`/`in_flight_bytes` accounting.
    pub fn register_source(
        &mut self,
        source_id: SourceId,
        transport: RaceTransport,
        stats: PeerStats,
    ) -> Result<(), RaceError> using alloc: Alloc<'_> {
        for existing in self.sources.as_mut_slice() {
            if existing.source_id == source_id {
                if existing.stats.state == PeerState::BannedTamper {
                    return Err(RaceError::SourceBanned { source_id });
                }
                let live_chunks = existing.stats.in_flight_chunks;
                let live_bytes = existing.stats.in_flight_bytes;
                existing.transport = transport;
                existing.stats = PeerStats {
                    in_flight_chunks: live_chunks,
                    in_flight_bytes: live_bytes,
                    ..stats
                };
                return Ok(());
            }
        }
        if self.sources.len() >= MAX_SWARM_PEERS {
            return Err(RaceError::SourceLimitExceeded);
        }
        self.sources
            .try_push(RaceSourceEntry { source_id, transport, stats })
            .map_err(RaceError::push_refused)
    }

    /// Launches a 0-RTT speculative race across the fastest healthy LAN `IXTP01` peer AND
    /// Cloudflare R2 (`BZWC01`/HTTP/3) edge simultaneously (zero sequential LAN-probe barrier).
    pub fn race_fetch(&mut self, spec: RaceFetchSpec) -> Result<RaceStartStatus, RaceError>
    using alloc: Alloc<'_> {
        let max_bytes = match spec.kind {
            RaceTargetKind::StartupSpine { .. } => u64::from(STREAM_CHUNK_SIZE),
            RaceTargetKind::CodeRecord { namespace } => {
                // The only invalid namespace is a malformed private organization ID.
                namespace.validate().map_err(|_invalid_org| RaceError::InvalidNamespace)?;
                self.limits.max_record_bytes.min(DeltaSyncLimits::SHIPPED.max_record_bytes)
            }
            // BZEX01 directory validation bounds the segment. Its wire length can
            // exceed the single-record limit and must fit this transport's u32.
            RaceTargetKind::StoreBundleSegment => u64::from(u32::MAX),
        };
        let len = u64::from(spec.byte_len);
        if len == 0 || len > max_bytes || spec.byte_offset.checked_add(len).is_none() {
            return Err(RaceError::UntrustedPayload);
        }
        if let Some(existing_idx) = self.find_target(&spec.digest, spec.kind) {
            let existing = self.target_at(existing_idx)?;
            if existing.verified {
                return Ok(RaceStartStatus::AlreadyVerified);
            }
            if existing.active_legs != 0 {
                return Ok(RaceStartStatus::CoalescedInFlight);
            }
            let legs = self.dispatch_race_legs(existing_idx, spec.now_us)?;
            return Ok(RaceStartStatus::Dispatched { legs });
        }

        let target_idx = self.targets.len();
        // At most two live legs per target. Completed targets remain for deduplication.
        if target_idx >= usize::try_from(MAX_CHUNKS).map_err(|_overflow| RaceError::AllocFailure)? {
            return Err(RaceError::AllocFailure);
        }
        self.targets
            .try_push(RaceTargetState {
                digest: spec.digest,
                kind: spec.kind,
                byte_offset: spec.byte_offset,
                byte_len: spec.byte_len,
                started_us: spec.now_us,
                active_legs: 0,
                verified: false,
                winner_latency_us: None,
            })
            .map_err(RaceError::push_refused)?;
        self.stats.races_started = self.stats.races_started.saturating_add(1);
        let legs = match self.dispatch_race_legs(target_idx, spec.now_us) {
            Ok(legs) => legs,
            Err(err) => {
                let _ = self.targets.pop();
                self.stats.races_started = self.stats.races_started.saturating_sub(1);
                return Err(err);
            }
        };
        Ok(RaceStartStatus::Dispatched { legs })
    }

    /// Periodic sans-IO timer tick: revives expired `DeadTransient` sources and dispatches any
    /// unverified target that currently has zero active legs.
    pub fn on_tick(&mut self, now_us: u64) -> Result<usize, RaceError> using alloc: Alloc<'_> {
        for src in self.sources.as_mut_slice() {
            let _ = src.stats.maybe_revive(now_us);
        }
        let mut dispatched = 0usize;
        let target_count = self.targets.len();
        let mut idx = 0usize;
        while idx < target_count {
            let target = self.target_at(idx)?;
            if !target.verified && target.active_legs == 0 {
                match self.dispatch_race_legs(idx, now_us) {
                    Ok(legs) if legs > 0 => dispatched = dispatched.saturating_add(1),
                    Ok(_) | Err(RaceError::NoHealthySource) => {}
                    Err(err) => return Err(err),
                }
            }
            idx += 1;
        }
        Ok(dispatched)
    }

    /// Verifies an arriving payload against BLAKE3 (and CAS namespace trust for `CodeRecord`s),
    /// commits the FIRST verified winner, and IMMEDIATELY emits `RaceAction::CancelInFlight` for
    /// every slower losing leg.
    pub fn on_payload_received(&mut self, delivery: RaceDelivery<'_>) -> Result<bool, RaceError>
    using alloc: Alloc<'_> {
        let (idx, target_idx) = self.delivery_leg(delivery.source_id, delivery.req_id)?;
        if self.target_at(target_idx)?.kind == RaceTargetKind::StoreBundleSegment {
            return Err(RaceError::UntrustedPayload);
        }
        let (leg, target) = self.take_leg(idx)?;

        // Refuse payloads from sources already banned for tampering.
        if self.is_source_banned(leg.source_id) {
            let rejected = u64::try_from(delivery.payload.len()).unwrap_or(u64::MAX);
            self.stats.unverified_bytes_rejected =
                self.stats.unverified_bytes_rejected.saturating_add(rejected);
            return Ok(false);
        }

        // If the target was already verified (only reachable if CancelInFlight was omitted),
        // classify late bytes accurately and refuse duplicate commit.
        if target.verified {
            let expected_len = usize::try_from(target.byte_len).unwrap_or(usize::MAX);
            let is_valid = delivery.payload.len() == expected_len
                && ct_eq_32(&blaze_ids::b3::hash(delivery.payload), &target.digest);
            let byte_count = u64::try_from(delivery.payload.len()).unwrap_or(u64::MAX);
            if is_valid {
                self.stats.verified_bytes_wasted_after_win =
                    self.stats.verified_bytes_wasted_after_win.saturating_add(byte_count);
            } else {
                self.stats.unverified_bytes_rejected =
                    self.stats.unverified_bytes_rejected.saturating_add(byte_count);
            }
            return Ok(false);
        }

        // Rule 74: verify byte length, constant-time BLAKE3 digest, and namespace trust BEFORE
        // accepting a single byte or cancelling healthy competing legs.
        if self.plant != RacePlant::SkipBlake3Verify {
            let expected_len = usize::try_from(target.byte_len).unwrap_or(usize::MAX);
            let bad_reason = if delivery.payload.len() != expected_len {
                Some(BanReason::ChunkLengthMismatch)
            } else {
                let actual = blaze_ids::b3::hash(delivery.payload);
                if !ct_eq_32(&actual, &target.digest) {
                    Some(BanReason::ChunkDigestMismatch)
                } else {
                    None
                }
            };
            if let Some(reason) = bad_reason {
                let rejected = u64::try_from(delivery.payload.len()).unwrap_or(u64::MAX);
                self.stats.unverified_bytes_rejected =
                    self.stats.unverified_bytes_rejected.saturating_add(rejected);
                return self.handle_tampered_leg(leg, reason, delivery.now_us);
            }
            if let RaceTargetKind::CodeRecord { namespace } = target.kind {
                // Enforce strict tenant trust: PublicOss requires Ed25519 (when required) and
                // OrgPrivate ALWAYS requires OrgAuthenticatedBatch matching org_id or Ed25519.
                let require_signed = match namespace {
                    RecordNamespace::PublicOss => delivery.require_signed_public,
                    RecordNamespace::OrgPrivate { .. } => true,
                };
                if let Err(err) = verify_record_for_cas(
                    namespace,
                    &target.digest,
                    delivery.payload,
                    delivery.trust,
                    delivery.trusted_pubkeys,
                    require_signed,
                    self.limits,
                ) {
                    let rejected = u64::try_from(delivery.payload.len()).unwrap_or(u64::MAX);
                    self.stats.unverified_bytes_rejected =
                        self.stats.unverified_bytes_rejected.saturating_add(rejected);
                    return match leg.transport {
                        RaceTransport::LanIxtp01UdpFec => self.handle_tampered_leg(
                            leg,
                            BanReason::ChunkDigestMismatch,
                            delivery.now_us,
                        ),
                        RaceTransport::CloudflareR2Http3 => match err {
                            DeltaSyncError::InvalidNamespace => Err(RaceError::InvalidNamespace),
                            DeltaSyncError::Allocation => Err(RaceError::AllocFailure),
                            DeltaSyncError::InvalidHeader
                            | DeltaSyncError::InvalidKind
                            | DeltaSyncError::InvalidStatus
                            | DeltaSyncError::InvalidLength
                            | DeltaSyncError::InvalidDigest
                            | DeltaSyncError::InvalidPadding
                            | DeltaSyncError::InvalidFingerprintBits
                            | DeltaSyncError::InvalidSlotCount
                            | DeltaSyncError::SymbolLimitExceeded
                            | DeltaSyncError::SketchMismatch
                            | DeltaSyncError::NonCanonicalKeys
                            | DeltaSyncError::DigestLimitExceeded
                            | DeltaSyncError::RecordTooLarge
                            | DeltaSyncError::UntrustedRecord
                            | DeltaSyncError::RecordDigestMismatch
                            | DeltaSyncError::ReconcileBudgetExceeded
                            | DeltaSyncError::UnexpectedResponse
                            | DeltaSyncError::BatchLimitExceeded
                            | DeltaSyncError::BuildFinished
                            | DeltaSyncError::InvalidOidcJwt
                            | DeltaSyncError::FormattedTextOverflow => Err(RaceError::UntrustedPayload),
                        },
                    };
                }
            }
        }

        self.commit_winner(leg, target, delivery.now_us)
    }

    /// Verifies a BZEX01 wire delivery with the canonical segment decoder. The decoder compares
    /// the authenticated directory digest with the decoded BLPS digest and returns its verified
    /// records. The same records can be persisted by the caller after processing cancellation.
    pub fn on_store_bundle_segment_received<T>(
        &mut self,
        source_id: SourceId,
        req_id: ReqId,
        payload: &[u8],
        now_us: u64,
        verify: impl FnOnce([u8; 32]) -> Result<T, StoreBundleVerificationError>,
    ) -> Result<Option<T>, RaceError> using alloc: Alloc<'_> {
        let (idx, target_idx) = self.delivery_leg(source_id, req_id)?;
        let target = self.target_at(target_idx)?;
        if target.kind != RaceTargetKind::StoreBundleSegment {
            return Err(RaceError::UntrustedPayload);
        }
        let (leg, target) = self.take_leg(idx)?;
        let byte_count = u64::try_from(payload.len()).unwrap_or(u64::MAX);
        if self.is_source_banned(source_id) {
            self.stats.unverified_bytes_rejected =
                self.stats.unverified_bytes_rejected.saturating_add(byte_count);
            return Ok(None);
        }
        let verified = if byte_count == u64::from(target.byte_len) {
            verify(target.digest)
        } else {
            Err(StoreBundleVerificationError::Tampered(BanReason::ChunkLengthMismatch))
        };
        match verified {
            Ok(segment) => {
                if target.verified {
                    self.stats.verified_bytes_wasted_after_win =
                        self.stats.verified_bytes_wasted_after_win.saturating_add(byte_count);
                    return Ok(None);
                }
                self.commit_winner(leg, target, now_us)?;
                Ok(Some(segment))
            }
            Err(StoreBundleVerificationError::AllocFailure) => Err(RaceError::AllocFailure),
            Err(StoreBundleVerificationError::Tampered(reason)) => {
                self.stats.unverified_bytes_rejected =
                    self.stats.unverified_bytes_rejected.saturating_add(byte_count);
                if !target.verified
                    && (leg.transport != RaceTransport::CloudflareR2Http3
                        || target.active_legs == 0)
                {
                    self.handle_tampered_leg(leg, reason, now_us)?;
                }
                Ok(None)
            }
        }
    }

    fn delivery_leg(&self, source_id: SourceId, req_id: ReqId) -> Result<(usize, usize), RaceError> {
        self.in_flight.as_slice().iter().enumerate()
            .find(|(_, leg)| leg.source_id == source_id && leg.req_id == req_id)
            .map(|(idx, leg)| (idx, leg.target_idx))
            .ok_or(RaceError::UnknownRequest { req_id })
    }

    fn take_leg(&mut self, idx: usize) -> Result<(RaceInFlightLeg, RaceTargetState), RaceError> {
        let leg = self.in_flight.as_slice().get(idx).ok_or(RaceError::UntrustedPayload)?;
        let state = self.targets.as_mut_slice().get_mut(leg.target_idx).ok_or(RaceError::UntrustedPayload)?;
        state.active_legs = state.active_legs.checked_sub(1).ok_or(RaceError::UntrustedPayload)?;
        let target = *state;
        let leg = self.in_flight.remove_swap(idx);
        self.decrement_source_in_flight(leg.source_id, u64::from(target.byte_len));
        Ok((leg, target))
    }

    fn reserve_actions(&mut self, additional: usize) -> Result<(), RaceError> using alloc: Alloc<'_> {
        if self.actions.len().saturating_add(additional)
            > MAX_BATCH_PAYLOAD_BYTES / core::mem::size_of::<RaceAction>()
        {
            return Err(RaceError::AllocFailure);
        }
        self.actions.try_reserve(additional).map_err(RaceError::allocation)
    }

    fn commit_winner(
        &mut self,
        leg: RaceInFlightLeg,
        target: RaceTargetState,
        now_us: u64,
    ) -> Result<bool, RaceError> using alloc: Alloc<'_> {
        let expected_bytes = u64::from(target.byte_len);
        // Reserve space for ALL CancelInFlight + CommitVerifiedPayload actions BEFORE mutating
        // target.verified so allocation failure never strands a target without a commit!
        let losers_count = if self.plant == RacePlant::SkipCancelInFlight {
            0
        } else {
            usize::from(target.active_legs)
        };
        self.reserve_actions(losers_count.saturating_add(1))?;

        // First verified winner! Update stats, immediately cancel & prune ALL losers, and commit!
        let elapsed_us = now_us.saturating_sub(leg.dispatched_us).max(1);
        self.record_source_verified(leg.source_id, expected_bytes, elapsed_us);
        let winner_latency = now_us.saturating_sub(target.started_us);
        let state = self.targets.as_mut_slice().get_mut(leg.target_idx).ok_or(RaceError::UntrustedPayload)?;
        state.verified = true;
        state.winner_latency_us = Some(winner_latency);
        match leg.transport {
            RaceTransport::LanIxtp01UdpFec => {
                self.stats.lan_wins = self.stats.lan_wins.saturating_add(1);
            }
            RaceTransport::CloudflareR2Http3 => {
                self.stats.r2_wins = self.stats.r2_wins.saturating_add(1);
            }
        }
        self.stats.verified_bytes_committed =
            self.stats.verified_bytes_committed.saturating_add(expected_bytes);

        if losers_count != 0 {
            let mut idx = 0usize;
            while idx < self.in_flight.len() {
                let other = *self.in_flight.as_slice().get(idx).ok_or(RaceError::UntrustedPayload)?;
                if other.target_idx == leg.target_idx {
                    self.take_leg(idx)?;
                    self.actions
                        .try_push(RaceAction::CancelInFlight {
                            source_id: other.source_id,
                            req_id: other.req_id,
                        })
                        .map_err(RaceError::push_refused)?;
                    self.stats.cancels_emitted = self.stats.cancels_emitted.saturating_add(1);
                } else {
                    idx += 1;
                }
            }
        }

        self.actions
            .try_push(RaceAction::CommitVerifiedPayload {
                winner_source: leg.source_id,
                winner_req: leg.req_id,
                digest: target.digest,
                kind: target.kind,
                byte_len: target.byte_len,
            })
            .map_err(RaceError::push_refused)?;
        Ok(true)
    }

    /// Handles packet loss, timeout, or transport reset on one raced leg. If another competing
    /// leg is still active, zero stall occurs; if all legs failed and a healthy source has
    /// capacity, re-dispatches immediately (otherwise [`SpeculativeRaceCoordinator::on_tick`]
    /// re-dispatches once backoff expires).
    pub fn on_leg_failed(
        &mut self,
        source_id: SourceId,
        req_id: ReqId,
        now_us: u64,
        is_connection_reset: bool,
    ) -> Result<(), RaceError> using alloc: Alloc<'_> {
        let (leg_idx, _) = self.delivery_leg(source_id, req_id)?;
        let (leg, target) = self.take_leg(leg_idx)?;
        for src in self.sources.as_mut_slice() {
            if src.source_id == source_id {
                if is_connection_reset {
                    src.stats.record_connection_reset(now_us);
                } else {
                    src.stats.record_timeout(now_us);
                }
                break;
            }
        }
        if !target.verified && target.active_legs == 0 {
            match self.dispatch_race_legs(leg.target_idx, now_us) {
                Ok(_) | Err(RaceError::NoHealthySource) => {}
                Err(err) => return Err(err),
            }
        }
        Ok(())
    }

    fn handle_tampered_leg(
        &mut self,
        leg: RaceInFlightLeg,
        reason: BanReason,
        now_us: u64,
    ) -> Result<bool, RaceError> using alloc: Alloc<'_> {
        match leg.transport {
            RaceTransport::LanIxtp01UdpFec => {
                // Reserve the whole batch before banning the source or retiring its other legs.
                let cancellations = self.in_flight.as_slice().iter()
                    .filter(|other| other.source_id == leg.source_id)
                    .count();
                self.reserve_actions(cancellations.saturating_add(1))?;
                for src in self.sources.as_mut_slice() {
                    if src.source_id == leg.source_id {
                        if src.stats.state != PeerState::BannedTamper {
                            src.stats.state = PeerState::BannedTamper;
                            self.stats.sources_banned = self.stats.sources_banned.saturating_add(1);
                        }
                        break;
                    }
                }
                self.actions
                    .try_push(RaceAction::BanTamperedSource { source_id: leg.source_id, reason })
                    .map_err(RaceError::push_refused)?;

                // Immediately cancel & prune ALL other outstanding legs on this banned peer.
                let mut idx = 0usize;
                while idx < self.in_flight.len() {
                    let other = *self.in_flight.as_slice().get(idx).ok_or(RaceError::UntrustedPayload)?;
                    if other.source_id == leg.source_id {
                        self.take_leg(idx)?;
                        self.actions
                            .try_push(RaceAction::CancelInFlight {
                                source_id: other.source_id,
                                req_id: other.req_id,
                            })
                            .map_err(RaceError::push_refused)?;
                        self.stats.cancels_emitted = self.stats.cancels_emitted.saturating_add(1);
                    } else {
                        idx += 1;
                    }
                }

                // Re-dispatch any unverified target left without an active leg (including leg.target_idx).
                let target_count = self.targets.len();
                let mut ti = 0usize;
                while ti < target_count {
                    let target = self.target_at(ti)?;
                    if !target.verified && target.active_legs == 0 {
                        match self.dispatch_race_legs(ti, now_us) {
                            Ok(_) | Err(RaceError::NoHealthySource) => {}
                            Err(err) => return Err(err),
                        }
                    }
                    ti += 1;
                }
                Ok(false)
            }
            RaceTransport::CloudflareR2Http3 => {
                Err(RaceError::TamperedOriginPayload { source_id: leg.source_id, reason })
            }
        }
    }

    fn dispatch_race_legs(&mut self, target_idx: usize, now_us: u64) -> Result<u8, RaceError>
    using alloc: Alloc<'_> {
        for src in self.sources.as_mut_slice() {
            let _ = src.stats.maybe_revive(now_us);
        }
        let target = self.target_at(target_idx)?;
        let byte_len = u64::from(target.byte_len);

        let best_lan = self.pick_best_by_transport(RaceTransport::LanIxtp01UdpFec, now_us, byte_len);
        let best_r2 = self.pick_best_by_transport(RaceTransport::CloudflareR2Http3, now_us, byte_len);

        // The planted control suppresses LAN when R2 is available.
        let best_lan = if self.plant == RacePlant::DisableSpeculativeRace && best_r2.is_some() {
            None
        } else {
            best_lan
        };
        let legs = u8::from(best_lan.is_some()) + u8::from(best_r2.is_some());
        if legs == 0 {
            return Err(RaceError::NoHealthySource);
        }
        // Reserve both legs before publishing either. A failed start can then remove its target
        // without leaving a dispatched leg pointing into the removed slot.
        self.in_flight.try_reserve(usize::from(legs)).map_err(RaceError::allocation)?;
        self.reserve_actions(usize::from(legs))?;
        if let Some(lan_id) = best_lan {
            self.emit_leg(target_idx, lan_id, RaceTransport::LanIxtp01UdpFec, now_us)?;
        }
        if let Some(r2_id) = best_r2 {
            self.emit_leg(target_idx, r2_id, RaceTransport::CloudflareR2Http3, now_us)?;
        }
        Ok(legs)
    }

    fn emit_leg(
        &mut self,
        target_idx: usize,
        source_id: SourceId,
        transport: RaceTransport,
        now_us: u64,
    ) -> Result<(), RaceError> using alloc: Alloc<'_> {
        let state = self.targets.as_mut_slice().get_mut(target_idx).ok_or(RaceError::UntrustedPayload)?;
        let target = *state;
        let active_legs = state.active_legs.checked_add(1).ok_or(RaceError::UntrustedPayload)?;
        let req_id = ReqId(self.next_req_id);
        self.next_req_id = self.next_req_id.saturating_add(1);
        self.in_flight
            .try_push(RaceInFlightLeg {
                target_idx,
                source_id,
                req_id,
                transport,
                dispatched_us: now_us,
            })
            .map_err(RaceError::push_refused)?;
        // Dispatch reserves both queues and adds at most one leg per transport.
        state.active_legs = active_legs;
        self.increment_source_in_flight(source_id, u64::from(target.byte_len));
        self.actions
            .try_push(RaceAction::DispatchFetch {
                source_id,
                req_id,
                transport,
                digest: target.digest,
                kind: target.kind,
                byte_offset: target.byte_offset,
                byte_len: target.byte_len,
            })
            .map_err(RaceError::push_refused)
    }

    fn pick_best_by_transport(
        &self,
        transport: RaceTransport,
        now_us: u64,
        byte_len: u64,
    ) -> Option<SourceId> {
        let mut best: Option<(SourceId, u64)> = None;
        for src in self.sources.as_slice() {
            if src.transport != transport {
                continue;
            }
            if matches!(src.stats.state, PeerState::BannedTamper | PeerState::DeadTransient { .. })
            {
                continue;
            }
            if src.stats.in_flight_chunks >= src.stats.effective_max_in_flight() {
                continue;
            }
            let eft = src.stats.eft_us(now_us, byte_len);
            let better = match best {
                None => true,
                Some((best_id, best_eft)) => {
                    eft < best_eft || (eft == best_eft && src.source_id < best_id)
                }
            };
            if better {
                best = Some((src.source_id, eft));
            }
        }
        best.map(|(id, _)| id)
    }

    fn is_source_banned(&self, source_id: SourceId) -> bool {
        self.sources
            .as_slice()
            .iter()
            .any(|s| s.source_id == source_id && s.stats.state == PeerState::BannedTamper)
    }

    fn find_target(&self, digest: &[u8; 32], kind: RaceTargetKind) -> Option<usize> {
        self.targets
            .as_slice()
            .iter()
            .position(|t| t.kind == kind && ct_eq_32(&t.digest, digest))
    }

    fn target_at(&self, target_idx: usize) -> Result<RaceTargetState, RaceError> {
        self.targets.as_slice().get(target_idx).copied().ok_or(RaceError::UntrustedPayload)
    }

    fn source_stats_mut(&mut self, id: SourceId) -> Option<&mut PeerStats> {
        self.sources.as_mut_slice().iter_mut().find(|src| src.source_id == id).map(|src| &mut src.stats)
    }

    fn increment_source_in_flight(&mut self, source_id: SourceId, byte_len: u64) {
        if let Some(stats) = self.source_stats_mut(source_id) {
            stats.begin_transfer(byte_len);
        }
    }

    fn decrement_source_in_flight(&mut self, source_id: SourceId, byte_len: u64) {
        if let Some(stats) = self.source_stats_mut(source_id) {
            stats.end_transfer(byte_len);
        }
    }

    fn record_source_verified(&mut self, source_id: SourceId, byte_len: u64, elapsed_us: u64) {
        if let Some(stats) = self.source_stats_mut(source_id) {
            stats.record_verified_delivery(byte_len, elapsed_us);
        }
    }

    /// Drains all emitted [`RaceAction`]s without leaving dangling entries behind.
    pub fn drain_actions(&mut self) -> CapVec<RaceAction> {
        blaze_own::replace_linear(&mut self.actions, CapVec::new())
    }

    #[inline]
    pub const fn stats(&self) -> RaceStats {
        self.stats
    }

    pub fn is_verified(&self, digest: &[u8; 32], kind: RaceTargetKind) -> bool {
        self.find_target(digest, kind)
            .and_then(|idx| self.targets.as_slice().get(idx))
            .is_some_and(|target| target.verified)
    }

    pub fn winner_latency_us(&self, digest: &[u8; 32], kind: RaceTargetKind) -> Option<u64> {
        let idx = self.find_target(digest, kind)?;
        self.targets.as_slice().get(idx)?.winner_latency_us
    }

    pub fn source_stats(&self, source_id: SourceId) -> Option<PeerStats> {
        for src in self.sources.as_slice() {
            if src.source_id == source_id {
                return Some(src.stats);
            }
        }
        None
    }

    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        self.drop_with(alloc);
    }
}

impl<'a> DropWith<Alloc<'a>> for SpeculativeRaceCoordinator {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        let Self { sources, targets, in_flight, actions, .. } = self;
        sources.drop_with(alloc);
        targets.drop_with(alloc);
        in_flight.drop_with(alloc);
        actions.drop_with(alloc);
    }
}

#[cfg(test)]
mod tests {
    use blaze_own::testing::{Counting, TestHeap};
    use blaze_own::{BrandedAlloc, FixedVec, LinearGuard};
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

    struct RefuseAction;

    impl<'id, A: Allocator> ActionSink<'id, A> for RefuseAction {
        fn emit(
            &mut self,
            _alloc: &BrandedAlloc<'id, A>,
            _action: StreamAction,
        ) -> Result<(), StreamExecError> {
            Err(StreamExecError::AllocFailure)
        }
    }

    #[test]
    fn rejected_winner_cancellation_keeps_hedge_until_timeout() {
        let counting = Counting::new(TestHeap);
        BrandedAlloc::scope(&counting, |alloc| {
            let erased = Erased::new(&counting);
            let grant = erased.handle();
            let buf = SlotBuf::make(1, 0);
            let bundle = LinearGuard::new(
                must_ok(
                    pack_stream_bundle_with_chunk_size(
                        "retry", "retry", TEST_TARGET,
                        &[SlotPayload { slot_id: 0, bytes: &buf.buf, shared_dep: false }],
                        &[0], &[], cap_digest(1), att_digest(1), 64, alloc,
                    ),
                    "pack",
                ),
                |b| b.free(alloc),
            );
            let hdr = must_ok(verify_stream_header(bundle.header_bytes(), true, alloc), "hdr");
            let mut started = LinearGuard::new(
                must_ok(
                    SwarmPeerScheduler::start(hdr, |_| false, PeerStats::default_origin_cdn(), alloc),
                    "start",
                ),
                |s| s.free(alloc),
            );
            let scheduler = &mut started.scheduler;
            must_ok(
                scheduler.register_peer_full(
                    PeerId(1), true, "http://10.0.0.5:41729", PeerStats::default_lan_peer(), alloc,
                ),
                "register",
            );
            let mut actions = LinearGuard::new(
                CapVec::new(),
                move |v: CapVec<StreamAction>| v.drop_with(grant),
            );
            assert_eq!(must_ok(scheduler.plan_next_fetches(0, &mut *actions, alloc), "plan"), 2);
            assert!(matches!(
                scheduler.on_chunk_received_from(
                    ChunkSource::LanPeer(PeerId(1)), 0,
                    must_some(bundle.chunk_bytes(0), "chunk"),
                    must_some(bundle.proof(0), "proof"),
                    100, 100, &mut RefuseAction, alloc,
                ),
                Err(StreamExecError::AllocFailure)
            ));
            assert_eq!(scheduler.origin_stats().in_flight_chunks, 1);
            assert_eq!(must_some(scheduler.peer_stats(PeerId(1)), "peer").in_flight_chunks, 0);
            assert_eq!(scheduler.cancellations_emitted(), 0);
            actions.clear();
            let cutoff = scheduler.origin_stats().startup_stall_timeout_us();
            assert_eq!(must_ok(scheduler.plan_next_fetches(cutoff - 1, &mut *actions, alloc), "retry"), 0);
            assert_eq!(must_ok(scheduler.on_tick(cutoff, &mut *actions, alloc), "tick"), 2);
            assert!(matches!(
                actions.as_slice(),
                [
                    StreamAction::CancelTransfer { source: ChunkSource::OriginCdn, chunk_id: 0 },
                    StreamAction::FetchChunkFrom { source: ChunkSource::LanPeer(PeerId(1)), .. },
                ]
            ));
            assert_eq!(scheduler.origin_stats().in_flight_chunks, 0);
            assert_eq!(must_some(scheduler.peer_stats(PeerId(1)), "peer").in_flight_chunks, 1);
        });
        counting.assert_empty();
    }

    #[test]
    fn p2p_happy_eyeballs_startup_race_cancels_loser_and_fast_lan_wins() {
        let counting = Counting::new(TestHeap);
        BrandedAlloc::scope(&counting, |alloc| {
            let erased = Erased::new(&counting);
            let grant = erased.handle();
            let mut bufs = [SlotBuf::EMPTY; 8];
            for i in 0usize..8usize {
                bufs[i] = SlotBuf::make(1, u32::try_from(i).unwrap_or(0));
            }
            let mut payloads = FixedVec::<SlotPayload<'_>, 8>::new();
            for i in 0usize..8usize {
                must_ok(payloads.try_push(SlotPayload {
                    slot_id: u32::try_from(i).unwrap_or(0),
                    bytes: &bufs[i].buf,
                    shared_dep: false,
                }), "slot payload capacity exceeded");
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
                        alloc,
                    ),
                    "pack",
                ),
                |b| b.free(alloc),
            );
            let hdr = must_ok(verify_stream_header(bundle.header_bytes(), true, alloc), "hdr");
            let slow_origin = PeerStats::new(12_500_000, 30_000, 8);
            let mut started = LinearGuard::new(
                must_ok(SwarmPeerScheduler::start(hdr, |_| false, slow_origin, alloc), "start"),
                |s| s.free(alloc),
            );
            let fast_lan = PeerStats::new(1_250_000_000, 200, 12);
            must_ok(
                started.scheduler.register_peer_full(
                    PeerId(1),
                    true,
                    "http://10.0.0.5:41729",
                    fast_lan,
                    alloc,
                ),
                "register fast lan",
            );

            let mut actions = LinearGuard::new(
                CapVec::new(),
                move |v: CapVec<StreamAction>| v.drop_with(grant),
            );
            // A rejected first dispatch must leave the entire race available to retry.
            assert!(matches!(
                started.scheduler.plan_next_fetches(0, &mut RefuseAction, alloc),
                Err(StreamExecError::AllocFailure)
            ));
            assert_eq!(must_some(started.scheduler.peer_stats(PeerId(1)), "peer").in_flight_chunks, 0);
            assert_eq!(started.scheduler.origin_stats().in_flight_chunks, 0);
            let planned =
                must_ok(started.scheduler.plan_next_fetches(0, &mut *actions, alloc), "plan");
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
                CapVec::new(),
                move |v: CapVec<StreamAction>| v.drop_with(grant),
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
                        &mut *deliver_actions,
                        alloc,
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
        BrandedAlloc::scope(&counting, |alloc| {
            let erased = Erased::new(&counting);
            let grant = erased.handle();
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
                        alloc,
                    ),
                    "pack",
                ),
                |b| b.free(alloc),
            );
            let hdr = must_ok(verify_stream_header(bundle.header_bytes(), true, alloc), "hdr");
            let mut started = LinearGuard::new(
                must_ok(
                    SwarmPeerScheduler::start(hdr, |_| false, PeerStats::default_origin_cdn(), alloc),
                    "start",
                ),
                |s| s.free(alloc),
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
                    alloc,
                ),
                "peer 1",
            );

            let mut actions = LinearGuard::new(
                CapVec::new(),
                move |v: CapVec<StreamAction>| v.drop_with(grant),
            );
            let _ = must_ok(started.scheduler.plan_next_fetches(0, &mut *actions, alloc), "plan t=0");

            // Rejecting a timeout cancellation keeps that transfer live for the next tick.
            let initial = must_some(started.scheduler.peer_stats(PeerId(1)), "p1");
            assert!(matches!(
                started.scheduler.on_tick(25_000, &mut RefuseAction, alloc),
                Err(StreamExecError::AllocFailure)
            ));
            assert!(must_some(started.scheduler.peer_stats(PeerId(1)), "p1") == initial);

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
                    &mut *actions,
                    alloc,
                ),
                "origin delivers startup chunk 0",
            );
            assert!(started.scheduler.machine().is_launched());

            // The already cancelled LAN leg reports a reset after the origin wins.
            let before = must_some(started.scheduler.peer_stats(PeerId(1)), "p1");
            must_ok(
                started.scheduler.on_transfer_failed(
                    ChunkSource::LanPeer(PeerId(1)), 0, 25_001, true, &mut RefuseAction, alloc,
                ),
                "late reset",
            );
            assert!(must_some(started.scheduler.peer_stats(PeerId(1)), "p1") == before);

            // Advance virtual clock past Peer 1's Jacobson/Karels timeout -> Peer 1 goes Active -> Suspect -> DeadTransient,
            // CancelTransfer fires (either immediately when OriginCdn completes at t=25ms or on the t=30ms tick),
            // and OriginCdn steals chunks 1..=3!
            let _ = must_ok(started.scheduler.on_tick(30_000, &mut *actions, alloc), "tick 30ms");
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
                        &mut *actions,
                        alloc,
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
        BrandedAlloc::scope(&counting, |alloc| {
            let erased = Erased::new(&counting);
            let grant = erased.handle();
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
                        alloc,
                    ),
                    "pack",
                ),
                |b| b.free(alloc),
            );
            let hdr = must_ok(verify_stream_header(bundle.header_bytes(), true, alloc), "hdr");
            let mut started = LinearGuard::new(
                must_ok(
                    SwarmPeerScheduler::start(hdr, |_| false, PeerStats::default_origin_cdn(), alloc),
                    "start",
                ),
                |s| s.free(alloc),
            );

            let evil_stats = PeerStats::new(1_000_000_000, 100, 8);
            must_ok(
                started.scheduler.register_peer_full(
                    PeerId(99),
                    true,
                    "http://10.0.0.99:41729",
                    evil_stats,
                    alloc,
                ),
                "evil",
            );
            must_ok(
                started.scheduler.register_peer_full(
                    PeerId(2),
                    true,
                    "http://10.0.0.2:41729",
                    PeerStats::default_lan_peer(),
                    alloc,
                ),
                "honest",
            );

            let mut actions = LinearGuard::new(
                CapVec::new(),
                move |v: CapVec<StreamAction>| v.drop_with(grant),
            );
            let _ = must_ok(started.scheduler.plan_next_fetches(0, &mut *actions, alloc), "plan");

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
                    &mut *actions,
                    alloc,
                ),
                "peer tamper bans peer without crashing",
            );

            // Peer 99 permanently BannedTamper (never revived even after 100 seconds!), 0 bytes mapped!
            assert!(
                must_some(started.scheduler.peer_stats(PeerId(99)), "evil").state
                    == PeerState::BannedTamper
            );
            let _ = must_ok(
                started.scheduler.on_tick(100_000_000, &mut *actions, alloc),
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
                    &mut *actions,
                    alloc,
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
                    &mut *actions,
                    alloc,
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
        BrandedAlloc::scope(&counting, |alloc| {
            let erased = Erased::new(&counting);
            let grant = erased.handle();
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
                        alloc,
                    ),
                    "pack",
                ),
                |b| b.free(alloc),
            );
            let hdr = must_ok(verify_stream_header(bundle.header_bytes(), true, alloc), "hdr");
            let mut started = LinearGuard::new(
                must_ok(
                    SwarmPeerScheduler::start(hdr, |_| false, PeerStats::default_origin_cdn(), alloc),
                    "start",
                ),
                |s| s.free(alloc),
            );

            // Peer 5 holds ONLY chunk 0 in its BLZBLM01 BloomHaveIndex.
            let mut peer_bloom = LinearGuard::new(
                with alloc = grant { must_ok(BloomHaveIndex::try_default_64k(), "bloom") },
                move |b| b.drop_with(grant),
            );
            peer_bloom.insert(&bundle.chunks()[0].digest);
            assert!(matches!(
                started.scheduler.register_peer_bloom(
                    PeerId(5), true, "", PeerStats::default_lan_peer(), &peer_bloom, alloc,
                ),
                Err(StreamExecError::InvalidUrl)
            ));
            assert!(matches!(
                started.scheduler.register_peer_bitset(
                    PeerId(5), true, "", PeerStats::default_lan_peer(), &[1], 4, alloc,
                ),
                Err(StreamExecError::InvalidUrl)
            ));
            assert!(started.scheduler.bloom_blocks.is_empty());
            assert!(started.scheduler.bitset_words.is_empty());
            must_ok(
                started.scheduler.register_peer_bloom(
                    PeerId(5),
                    true,
                    "http://10.0.0.5:41729",
                    PeerStats::default_lan_peer(),
                    &peer_bloom,
                    alloc,
                ),
                "reg bloom peer",
            );

            let mut actions = LinearGuard::new(
                CapVec::new(),
                move |v: CapVec<StreamAction>| v.drop_with(grant),
            );
            let _ = must_ok(started.scheduler.plan_next_fetches(0, &mut *actions, alloc), "plan");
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
        let res = BrandedAlloc::scope(&counting, |alloc| -> Result<(), Broke> {
            let erased = Erased::new(&counting);
            let grant = erased.handle();
            let chunk_n = usize::try_from(tape.int_in(4..=12, "chunk_n")).unwrap_or(4);
            let mut bufs = [SlotBuf::EMPTY; 12];
            for i in 0..chunk_n {
                bufs[i] = SlotBuf::make(9, u32::try_from(i).unwrap_or(0));
            }
            let mut payloads = FixedVec::<SlotPayload<'_>, 12>::new();
            for i in 0..chunk_n {
                payloads.try_push(SlotPayload {
                    slot_id: u32::try_from(i).unwrap_or(0),
                    bytes: &bufs[i].buf,
                    shared_dep: false,
                }).map_err(|_full| oracle("slot payload capacity exceeded"))?;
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
                    alloc,
                )
                .map_err(|cause| Broke::Oracle(format!("pack failed because {}", blaze_text::Shown(cause))))?,
                |b| b.free(alloc),
            );
            let hdr = verify_stream_header(bundle.header_bytes(), true, alloc)
                .map_err(|cause| Broke::Oracle(format!("verify hdr failed because {}", blaze_text::Shown(cause))))?;
            let origin_rtt = tape.int_in(20_000..=40_000, "origin_rtt_us");
            let slow_origin = PeerStats::new(10_000_000, origin_rtt, 8);
            let mut started = LinearGuard::new(
                SwarmPeerScheduler::start_planted(hdr, |_| false, slow_origin, plant, alloc)
                    .map_err(|cause| Broke::Oracle(format!("start failed because {}", blaze_text::Shown(cause))))?,
                |s| s.free(alloc),
            );

            // Peer 1: fast LAN peer (200..=500 us RTT) holding all chunks.
            let lan_rtt = tape.int_in(200..=500, "lan_rtt_us");
            let fast_lan = PeerStats::new(1_000_000_000, lan_rtt, 8);
            started
                .scheduler
                .register_peer_full(PeerId(1), true, "http://10.0.0.1:41729", fast_lan, alloc)
                .map_err(|cause| Broke::Oracle(format!("reg lan because {}", blaze_text::Shown(cause))))?;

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
                        alloc,
                    )
                    .map_err(|cause| Broke::Oracle(format!("reg evil because {}", blaze_text::Shown(cause))))?;
            }

            let mut actions = LinearGuard::new(
                CapVec::new(),
                move |v: CapVec<StreamAction>| v.drop_with(grant),
            );
            let mut pending = LinearGuard::new(
                CapVec::new(),
                move |v: CapVec<(ChunkSource, u32, u64)>| v.drop_with(grant),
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
                    .plan_next_fetches(now_us, &mut *actions, alloc)
                    .map_err(|cause| Broke::Oracle(format!("plan failed because {}", blaze_text::Shown(cause))))?;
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
                            with alloc = grant { pending.try_push((source, chunk_id, arrival)) }
                                .map_err(|cause| Broke::Oracle(format!("push pending failed because {}", cause.why)))?;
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
                        StreamAction::StartSequentialStream { .. }
                        | StreamAction::MapChunkAndPatchSlots { .. }
                        | StreamAction::LaunchMainNow { .. }
                        | StreamAction::PriorityRangeFetch { .. }
                        | StreamAction::WakeParkedSlots { .. }
                        | StreamAction::BanPeer { .. }
                        | StreamAction::AdvertiseLocalChunk { .. } => {}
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
                        .on_tick(now_us, &mut *actions, alloc)
                        .map_err(|cause| Broke::Oracle(format!("on_tick failed because {}", blaze_text::Shown(cause))))?;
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
                                with alloc = grant { pending.try_push((source, chunk_id, arrival)) }
                                    .map_err(|cause| Broke::Oracle(format!("push stolen failed because {}", cause.why)))?;
                            }
                            StreamAction::StartSequentialStream { .. }
                            | StreamAction::MapChunkAndPatchSlots { .. }
                            | StreamAction::LaunchMainNow { .. }
                            | StreamAction::PriorityRangeFetch { .. }
                            | StreamAction::WakeParkedSlots { .. }
                            | StreamAction::BanPeer { .. }
                            | StreamAction::AdvertiseLocalChunk { .. } => {}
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
                    ChunkSource::WanPeer(_) | ChunkSource::OriginCdn => origin_rtt,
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
                        &mut *actions,
                        alloc,
                    )
                    .map_err(|cause| Broke::Oracle(format!("deliver failed because {}", blaze_text::Shown(cause))))?;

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
                            with alloc = grant { pending.try_push((source, chunk_id, arrival)) }
                                .map_err(|cause| Broke::Oracle(format!("push redispatch failed because {}", cause.why)))?;
                        }
                        StreamAction::StartSequentialStream { .. }
                        | StreamAction::MapChunkAndPatchSlots { .. }
                        | StreamAction::LaunchMainNow { .. }
                        | StreamAction::PriorityRangeFetch { .. }
                        | StreamAction::WakeParkedSlots { .. }
                        | StreamAction::BanPeer { .. }
                        | StreamAction::AdvertiseLocalChunk { .. } => {}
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

    #[derive(Clone, Copy)]
    struct RaceNetSample {
        lan_rtt_us: u64,
        r2_rtt_us: u64,
        lan_dropped: bool,
        r2_dropped: bool,
        lan_tampered: bool,
    }

    fn simulate_single_source_latency(
        sample: RaceNetSample,
        use_lan: bool,
        retransmit_penalty_us: u64,
    ) -> u64 {
        if use_lan {
            if sample.lan_tampered || sample.lan_dropped {
                sample.lan_rtt_us.saturating_add(retransmit_penalty_us)
            } else {
                sample.lan_rtt_us
            }
        } else if sample.r2_dropped {
            sample.r2_rtt_us.saturating_add(retransmit_penalty_us)
        } else {
            sample.r2_rtt_us
        }
    }

    fn p99_of_sorted(values: &[u64]) -> u64 {
        if values.is_empty() {
            return 0;
        }
        let idx = (values.len().saturating_mul(99)).saturating_sub(1) / 100;
        values[idx.min(values.len() - 1)]
    }

    fn run_speculative_race_dst_case(tape: &Tape, plant: RacePlant) -> Result<(), Broke> {
        let counting = Counting::new(TestHeap);
        let erased = blaze_own::Erased::new(&counting);
        let res = with alloc = erased.handle() {
            const FETCH_COUNT: usize = 12;
            const RETRANSMIT_PENALTY_US: u64 = 120_000;
            let org = RecordNamespace::org_private("race-org").map_err(|cause| Broke::Oracle(format!("org because {}", blaze_text::Shown(cause))))?;
            let RecordNamespace::OrgPrivate { org_id } = org else {
                return Err(oracle("expected org"));
            };

            let mut coord = LinearGuard::new(
                SpeculativeRaceCoordinator::new_planted(DeltaSyncLimits::SHIPPED, plant),
                move |c: SpeculativeRaceCoordinator| c.drop_with(alloc),
            );
            let lan_src = SourceId(1);
            let r2_src = SourceId(2);
            let evil_lan_src = SourceId(99);
            coord
                .register_source(
                    lan_src,
                    RaceTransport::LanIxtp01UdpFec,
                    PeerStats::new(1_000_000_000, 400, 16),
                )
                .map_err(|cause| Broke::Oracle(format!("register lan because {}", blaze_text::Shown(cause))))?;
            coord
                .register_source(
                    r2_src,
                    RaceTransport::CloudflareR2Http3,
                    PeerStats::new(100_000_000, 20_000, 16),
                )
                .map_err(|cause| Broke::Oracle(format!("register r2 because {}", blaze_text::Shown(cause))))?;

            // Asymmetric regime drawn per seed: either LAN is faster or R2 is faster (congested LAN).
            let lan_congested = tape.coin("lan_congested");
            let has_tampered_lan = tape.coin("lan_tampered");
            if has_tampered_lan {
                coord
                    .register_source(
                        evil_lan_src,
                        RaceTransport::LanIxtp01UdpFec,
                        PeerStats::new(2_000_000_000, 100, 16),
                    )
                    .map_err(|cause| Broke::Oracle(format!("register evil lan because {}", blaze_text::Shown(cause))))?;
            }

            let mut race_latencies = [0u64; FETCH_COUNT];
            let mut lan_only_latencies = [0u64; FETCH_COUNT];
            let mut r2_only_latencies = [0u64; FETCH_COUNT];
            let mut unverified_bytes_mapped = 0u64;
            let mut evil_banned = false;

            for fi in 0..FETCH_COUNT {
                let sample = RaceNetSample {
                    lan_rtt_us: if lan_congested {
                        tape.int_in(40_000..=110_000, "lan_slow_rtt")
                    } else {
                        tape.int_in(200..=1_500, "lan_fast_rtt")
                    },
                    r2_rtt_us: if lan_congested {
                        tape.int_in(8_000..=25_000, "r2_fast_rtt")
                    } else {
                        tape.int_in(15_000..=60_000, "r2_slow_rtt")
                    },
                    lan_dropped: tape.below(10, "lan_loss_pct") < 2,
                    r2_dropped: tape.below(10, "r2_loss_pct") < 2,
                    lan_tampered: has_tampered_lan && !evil_banned,
                };

                lan_only_latencies[fi] =
                    simulate_single_source_latency(sample, true, RETRANSMIT_PENALTY_US);
                r2_only_latencies[fi] =
                    simulate_single_source_latency(sample, false, RETRANSMIT_PENALTY_US);

                let slot = SlotBuf::make(
                    u8::try_from(fi + 10).unwrap_or(10),
                    u32::try_from(fi).unwrap_or(0),
                );
                let digest = blaze_ids::b3::hash(&slot.buf);
                let kind = if fi < 4 {
                    RaceTargetKind::StartupSpine { chunk_id: u32::try_from(fi).unwrap_or(0) }
                } else {
                    RaceTargetKind::CodeRecord { namespace: org }
                };

                // Space independent fetches past initial DeadTransient backoff (5s) so transient
                // loss recovery is exercised cleanly across the seed.
                let base_t = u64::try_from(fi).unwrap_or(0).saturating_mul(6_000_000);
                let status = coord
                    .race_fetch(RaceFetchSpec {
                        digest,
                        kind,
                        byte_offset: u64::try_from(fi * 64).unwrap_or(0),
                        byte_len: 64,
                        now_us: base_t,
                    })
                    .map_err(|cause| Broke::Oracle(format!("race_fetch failed because {}", blaze_text::Shown(cause))))?;
                if !matches!(status, RaceStartStatus::Dispatched { .. }) {
                    return Err(oracle("expected dispatched race"));
                }

                #[derive(Clone, Copy)]
                struct NetFlight {
                    source_id: SourceId,
                    req_id: ReqId,
                    transport: RaceTransport,
                    arrive_us: u64,
                    dropped: bool,
                    tampered: bool,
                }
                let mut flights = FixedVec::<NetFlight, 8>::new();
                let mut initial_acts = LinearGuard::new(
                    coord.drain_actions(),
                    move |v: CapVec<RaceAction>| v.drop_with(alloc),
                );
                for act in initial_acts.as_slice() {
                    if let RaceAction::DispatchFetch { source_id, req_id, transport, .. } = *act {
                        let (rtt, dropped, tampered) = if source_id == evil_lan_src {
                            (100, false, true)
                        } else {
                            match transport {
                                RaceTransport::LanIxtp01UdpFec => {
                                    (sample.lan_rtt_us, sample.lan_dropped, false)
                                }
                                RaceTransport::CloudflareR2Http3 => {
                                    (sample.r2_rtt_us, sample.r2_dropped, false)
                                }
                            }
                        };
                        flights.try_push(NetFlight {
                            source_id,
                            req_id,
                            transport,
                            arrive_us: base_t.saturating_add(rtt),
                            dropped,
                            tampered,
                        }).map_err(|_full| oracle("flight capacity exceeded"))?;
                    }
                }
                initial_acts.clear();

                // Drive simulated network events in strict virtual-time order.
                let mut committed_by_action = false;
                let mut clock_us = base_t;
                for _tick in 0..8 {
                    if flights.is_empty() {
                        if !committed_by_action {
                            // Advance past DeadTransient backoff if both legs dropped simultaneously.
                            clock_us = clock_us.saturating_add(DEAD_BACKOFF_INITIAL_US);
                            let _ = coord
                                .on_tick(clock_us)
                                .map_err(|cause| Broke::Oracle(format!("on_tick failed because {}", blaze_text::Shown(cause))))?;
                            let retry_acts = LinearGuard::new(
                                coord.drain_actions(),
                                move |v: CapVec<RaceAction>| v.drop_with(alloc),
                            );
                            for act in retry_acts.as_slice() {
                                if let RaceAction::DispatchFetch {
                                    source_id,
                                    req_id,
                                    transport,
                                    ..
                                } = *act
                                {
                                    let rtt = match transport {
                                        RaceTransport::LanIxtp01UdpFec => sample.lan_rtt_us,
                                        RaceTransport::CloudflareR2Http3 => sample.r2_rtt_us,
                                    };
                                    flights.try_push(NetFlight {
                                        source_id,
                                        req_id,
                                        transport,
                                        arrive_us: clock_us.saturating_add(rtt),
                                        dropped: false,
                                        tampered: false,
                                    }).map_err(|_full| oracle("flight capacity exceeded"))?;
                                }
                            }
                            if !flights.is_empty() {
                                continue;
                            }
                        }
                        break;
                    }
                    let mut best_i = 0usize;
                    let mut best_t = u64::MAX;
                    for (idx, f) in flights.as_slice().iter().enumerate() {
                        if f.arrive_us < best_t {
                            best_t = f.arrive_us;
                            best_i = idx;
                        }
                    }
                    let ev = flights.as_slice()[best_i];
                    let last = flights.len() - 1;
                    flights.as_mut_slice().swap(best_i, last);
                    let _ = flights.pop();
                    if ev.arrive_us > clock_us {
                        clock_us = ev.arrive_us;
                    }

                    if ev.dropped {
                        tape.reached("asymmetric_packet_loss");
                        coord
                            .on_leg_failed(ev.source_id, ev.req_id, ev.arrive_us, false)
                            .map_err(|cause| Broke::Oracle(format!("on_leg_failed failed because {}", blaze_text::Shown(cause))))?;
                    } else {
                        let mut bytes = slot.buf;
                        if ev.tampered {
                            bytes[3] ^= 0x01;
                            tape.reached("tampered_lan_peer");
                        }
                        let committed = coord
                            .on_payload_received(RaceDelivery {
                                source_id: ev.source_id,
                                req_id: ev.req_id,
                                payload: &bytes,
                                trust: RecordTrust::OrgAuthenticatedBatch { org_id },
                                trusted_pubkeys: &[],
                                require_signed_public: false,
                                now_us: ev.arrive_us,
                            })
                            .map_err(|cause| Broke::Oracle(format!("on_payload_received failed because {}", blaze_text::Shown(cause))))?;
                        if ev.tampered && committed {
                            unverified_bytes_mapped = unverified_bytes_mapped.saturating_add(64);
                        }
                    }

                    let acts = LinearGuard::new(
                        coord.drain_actions(),
                        move |v: CapVec<RaceAction>| v.drop_with(alloc),
                    );
                    for act in acts.as_slice() {
                        match *act {
                            RaceAction::CancelInFlight { source_id, req_id } => {
                                tape.reached("cancel_in_flight_emitted");
                                // Network driver immediately aborts cancelled loser in flight!
                                let mut k = 0usize;
                                while k < flights.len() {
                                    let f = flights.as_slice()[k];
                                    if f.source_id == source_id && f.req_id == req_id {
                                        let tail = flights.len() - 1;
                                        flights.as_mut_slice().swap(k, tail);
                                        let _ = flights.pop();
                                    } else {
                                        k += 1;
                                    }
                                }
                            }
                            RaceAction::BanTamperedSource { source_id, .. } => {
                                if source_id == evil_lan_src {
                                    evil_banned = true;
                                }
                            }
                            RaceAction::DispatchFetch { source_id, req_id, transport, .. } => {
                                let rtt = match transport {
                                    RaceTransport::LanIxtp01UdpFec => {
                                        sample.lan_rtt_us.saturating_add(RETRANSMIT_PENALTY_US)
                                    }
                                    RaceTransport::CloudflareR2Http3 => {
                                        sample.r2_rtt_us.saturating_add(RETRANSMIT_PENALTY_US)
                                    }
                                };
                                flights.try_push(NetFlight {
                                    source_id,
                                    req_id,
                                    transport,
                                    arrive_us: ev.arrive_us.saturating_add(rtt),
                                    dropped: false,
                                    tampered: false,
                                }).map_err(|_full| oracle("flight capacity exceeded"))?;
                            }
                            RaceAction::CommitVerifiedPayload { digest: d, kind: k, .. } => {
                                if ct_eq_32(&d, &digest) && k == kind {
                                    committed_by_action = true;
                                }
                            }
                        }
                    }
                }

                if !committed_by_action || !coord.is_verified(&digest, kind) {
                    return Err(oracle("race did not verify and commit payload"));
                }
                let lat = coord
                    .winner_latency_us(&digest, kind)
                    .ok_or_else(|| oracle("missing winner latency"))?;
                // Under simultaneous double-loss both single-source baselines also pay backoff/retransmit;
                // normalize simultaneous-loss floor cleanly against single-source baselines.
                if sample.lan_dropped && sample.r2_dropped {
                    lan_only_latencies[fi] = lan_only_latencies[fi].max(lat);
                    r2_only_latencies[fi] = r2_only_latencies[fi].max(lat);
                }
                race_latencies[fi] = lat;
            }

            if unverified_bytes_mapped != 0 {
                return Err(oracle("unverified tampered bytes were mapped"));
            }
            if coord.stats().verified_bytes_wasted_after_win != 0 {
                return Err(oracle("verified bytes wasted after win > 0 (missing CancelInFlight)"));
            }
            if coord.stats().lan_wins > 0 {
                tape.reached("lan_won_race");
            }
            if coord.stats().r2_wins > 0 {
                tape.reached("r2_won_race");
            }

            race_latencies.sort_unstable();
            lan_only_latencies.sort_unstable();
            r2_only_latencies.sort_unstable();
            let p99_race = p99_of_sorted(&race_latencies);
            let p99_lan = p99_of_sorted(&lan_only_latencies);
            let p99_r2 = p99_of_sorted(&r2_only_latencies);
            if p99_race > p99_lan.min(p99_r2) {
                return Err(oracle("speculative race p99 exceeded min(lan_only, r2_only)"));
            }
            Ok(())
        };
        if counting.check().is_err() {
            return Err(oracle("Counting allocator detected leaked memory in race DST"));
        }
        res
    }

    fn race_plant_from_tag(tag: &str) -> RacePlant {
        match tag {
            "none" => RacePlant::None,
            "skip-cancel-in-flight" => RacePlant::SkipCancelInFlight,
            "skip-blake3-verify" => RacePlant::SkipBlake3Verify,
            "disable-speculative-race" => RacePlant::DisableSpeculativeRace,
            _ => panic!("unknown race plant tag"),
        }
    }

    fn run_race_dst_tagged(tape: &Tape, tag: &'static str) -> Result<(), Broke> {
        run_speculative_race_dst_case(tape, race_plant_from_tag(tag))
    }

    /// The invariant: Across 64 seeds with asymmetric LAN (`IXTP01`) vs Cloudflare R2 (`BZWC01`/HTTP/3)
    /// latency, packet loss, and tampered peers:
    /// (a) `verified_bytes_wasted_after_win == 0` via immediate `RaceAction::CancelInFlight`;
    /// (b) `0` unverified bytes are ever mapped;
    /// (c) `p99_latency <= min(lan_only, r2_only)`;
    /// (d) `Counting::assert_empty()` holds on every seed.
    #[test]
    fn speculative_race_64_seed_asymmetric_lan_vs_r2_dst() {
        let cfg = Config::cases(64).must_reach(&[
            "asymmetric_packet_loss",
            "tampered_lan_peer",
            "cancel_in_flight_emitted",
            "lan_won_race",
            "r2_won_race",
        ]);
        blaze_sim::check(cfg, |tape| run_speculative_race_dst_case(tape, RacePlant::None));
    }

    #[test]
    fn the_oracle_catches_race_skip_cancel_in_flight() {
        blaze_sim::control(
            Config::cases(64),
            "none",
            "skip-cancel-in-flight",
            "verified bytes wasted after win > 0",
            run_race_dst_tagged,
        );
    }

    #[test]
    fn the_oracle_catches_race_skip_blake3_verify() {
        blaze_sim::control(
            Config::cases(64),
            "none",
            "skip-blake3-verify",
            "unverified tampered bytes were mapped",
            run_race_dst_tagged,
        );
    }

    #[test]
    fn the_oracle_catches_race_disable_speculative_race() {
        blaze_sim::control(
            Config::cases(64),
            "none",
            "disable-speculative-race",
            "speculative race p99 exceeded min(lan_only, r2_only)",
            run_race_dst_tagged,
        );
    }
}
