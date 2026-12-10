//! Speculative multi-peer racing, proactive cancel, and BDP-paced sans-IO mesh core.
//!
//! [`P2pMeshCore`] coordinates concurrent LAN/team `IXTP01` / `BZP2P1` artifact transfers:
//! - Tracks per-peer [`PeerScore`] (RFC 6298 integer EWMA RTT, packet loss, BDP pacing window,
//!   and automatic quarantine on any cryptographic trust violation).
//! - Reassembles 1–4 packet peer [`RecordBloom`] filters out-of-order and computes missing-record
//!   deltas locally in 0 extra RTTs.
//! - Batches missing `CodeRecord` digests into single-flight [`RecordWantBatchFrame`] UDP frames.
//! - Speculatively races the top-2 fastest non-quarantined peers (both eagerly and via straggler
//!   hedging in [`P2pMeshCore::on_tick`]) in isolated per-leg reassembly slots so a Byzantine peer
//!   can never poison an honest peer's buffer.
//! - Recovers up to 2 dropped UDP packets per stripe in 0 extra RTTs via GF(256) Reed-Solomon FEC.
//! - Enforces the [`TrustedNamespacePolicy`] Ed25519 + BLAKE3 boundary before copying a single
//!   byte into the caller's output buffer, and immediately emits [`CancelTransferFrame`] to losing
//!   racing peers the instant the fastest peer completes verification.

#![blaze::sans_io]

use core::fmt;

use crate::bloom::{BLOOM_FRAGMENT_MAX_BYTES, BloomAssembler, BloomError, RecordBloom};
use crate::fec::{FecError, MAX_STRIPE_DATA_SLICES, PARITY_SLICE_COUNT, fec_recover_contiguous};
use crate::trust::{
    SignedRecordStatement, TrustError, TrustedNamespacePolicy, VerifiedArtifactBytes,
    VerifiedStatement, verify_bytes_against_statement, verify_statement_only,
};
use crate::wire::{
    AckNackFrame, AckStatus, BZP2P_MAGIC, CancelReason, CancelTransferFrame, DataSliceFrame, Frame,
    MAX_SLICE_DATA_BYTES, ParitySliceFrame, PeerAnnounceFrame, RecordHaveBloomFrame,
    RecordStatementFrame, RecordWantBatchFrame, WireError, decode_frame, encode_frame,
};

/// Stable 64-bit peer identifier on the LAN/team mesh.
pub type PeerId = u64;

/// Maximum peers tracked concurrently in one [`P2pMeshCore`].
pub const MAX_PEERS: usize = 6;

/// Maximum concurrent per-leg artifact reassembly slots.
pub const MAX_ACTIVE_SLOTS: usize = 6;

/// Maximum verified artifact payload bytes reassembled inside a single mesh slot.
pub const MAX_SLOT_RECORD_BYTES: usize = 8_192;

/// Internal slot data buffer capacity (adds one slice of zero-padding headroom for non-aligned
/// final slices).
const SLOT_DATA_BUF_BYTES: usize = MAX_SLOT_RECORD_BYTES + MAX_SLICE_DATA_BYTES;

/// Maximum FEC stripes supported per mesh transfer slot.
pub const MAX_STRIPES_PER_SLOT: usize = 4;

/// Maximum queued outbound wire actions awaiting transmission by the caller's UDP driver.
pub const MAX_OUTBOUND_ACTIONS: usize = 32;

/// Maximum 32-byte digests carried per queued [`OutboundAction::SendWantBatch`] action.
pub const MAX_ACTION_WANT_KEYS: usize = 4;

/// Default stripe width `K` assumed for peers prior to receiving [`PeerAnnounceFrame`].
pub const DEFAULT_STRIPE_DATA_SLICES: u16 = 4;

/// Initial LAN peer RTT estimate (2 ms) before the first measured sample.
const DEFAULT_INITIAL_RTT_US: u64 = 2_000;

/// Minimum BDP pacing window per peer (4 KiB).
const MIN_BDP_WINDOW_BYTES: u32 = 4_096;

/// Initial BDP pacing window per peer (32 KiB).
const INITIAL_BDP_WINDOW_BYTES: u32 = 32_768;

/// Maximum BDP pacing window per peer (256 KiB).
const MAX_BDP_WINDOW_BYTES: u32 = 262_144;

/// Ring capacity remembering recently verified record digests to drop late duplicate packets.
const COMPLETED_RING_LEN: usize = 32;

/// Maximum concurrent active sends tracked by [`P2pPeerResponder`].
const MAX_RESPONDER_SENDS: usize = 16;

#[inline]
const fn full_slice_mask(k: u16) -> u64 {
    if k >= 64 { u64::MAX } else { (1u64 << k) - 1 }
}

/// Aggregate operational counters tracked by [`P2pMeshCore`].
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct Stats {
    /// Total `(record, peer)` Bloom filter hits during delta computation.
    pub bloom_hits: u64,
    /// Total FEC stripe recoveries executed (each recovering 1 or 2 dropped UDP packets in 0 RTTs).
    pub fec_recoveries: u64,
    /// Total proactive [`CancelTransferFrame`] messages queued (losing racers or rejected peers).
    pub cancels_sent: u64,
    /// Total cryptographically verified artifact payload bytes delivered to callers.
    pub verified_bytes: u64,
    /// Total untrusted/tampered/forged/over-limit/cross-namespace transfers refused.
    pub rejected_untrusted: u64,
    /// Total single-flight [`RecordWantBatchFrame`] packets queued.
    pub want_batches_sent: u64,
    /// Total records raced across 2 concurrent peers (eagerly or via straggler hedging).
    pub races_started: u64,
}

/// Per-peer EWMA RTT, packet-loss, BDP pacing window, and trust health score.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct PeerScore {
    pub ewma_rtt_us: u64,
    pub rtt_var_us: u64,
    pub packets_received: u64,
    pub packets_lost: u64,
    pub fec_recoveries: u64,
    pub completed_transfers: u64,
    pub trust_violations: u32,
    pub inflight_bytes: u32,
    pub bdp_window_bytes: u32,
    pub last_seen_us: u64,
    pub quarantined: bool,
    has_rtt_sample: bool,
}

impl PeerScore {
    const fn new(initial_rtt_us: u64, now_us: u64) -> Self {
        let rtt = if initial_rtt_us == 0 { DEFAULT_INITIAL_RTT_US } else { initial_rtt_us };
        Self {
            ewma_rtt_us: rtt,
            rtt_var_us: rtt / 4,
            packets_received: 0,
            packets_lost: 0,
            fec_recoveries: 0,
            completed_transfers: 0,
            trust_violations: 0,
            inflight_bytes: 0,
            bdp_window_bytes: INITIAL_BDP_WINDOW_BYTES,
            last_seen_us: now_us,
            quarantined: false,
            has_rtt_sample: initial_rtt_us != 0,
        }
    }

    /// Updates integer RFC 6298 EWMA RTT and RTT variance with a fresh microsecond sample.
    pub fn record_rtt_sample(&mut self, sample_us: u64) {
        let clamped = sample_us.max(50);
        if !self.has_rtt_sample {
            self.ewma_rtt_us = clamped;
            self.rtt_var_us = (clamped / 4).max(25);
            self.has_rtt_sample = true;
            return;
        }
        let diff = self.ewma_rtt_us.abs_diff(clamped);
        self.rtt_var_us = self.rtt_var_us.saturating_mul(3).saturating_add(diff) / 4;
        self.ewma_rtt_us = self.ewma_rtt_us.saturating_mul(7).saturating_add(clamped) / 8;
    }

    /// Records a verified transfer completion and additively expands the BDP pacing window.
    pub fn on_clean_completion(&mut self, bytes: u32) {
        self.completed_transfers = self.completed_transfers.saturating_add(1);
        self.inflight_bytes = self.inflight_bytes.saturating_sub(bytes);
        self.bdp_window_bytes =
            self.bdp_window_bytes.saturating_add(4_096).min(MAX_BDP_WINDOW_BYTES);
    }

    /// Records observed packet loss and multiplicatively reduces the BDP pacing window.
    pub fn on_loss(&mut self, lost_packets: u64) {
        self.packets_lost = self.packets_lost.saturating_add(lost_packets);
        let reduced = (self.bdp_window_bytes / 4).saturating_mul(3);
        self.bdp_window_bytes = reduced.max(MIN_BDP_WINDOW_BYTES);
    }

    /// Permanently quarantines a peer after any cryptographic trust violation.
    pub fn record_trust_violation(&mut self) {
        self.trust_violations = self.trust_violations.saturating_add(1);
        self.quarantined = true;
    }

    /// Composite selection cost (lower is faster/healthier; `u64::MAX` when quarantined).
    #[must_use]
    pub fn rank_cost(&self) -> u64 {
        if self.quarantined {
            return u64::MAX;
        }
        let total = self.packets_received.saturating_add(self.packets_lost);
        let loss_permille = if total == 0 { 0 } else { self.packets_lost.saturating_mul(1000) / total };
        let loss_penalty_us = loss_permille.saturating_mul(200);
        let congestion_penalty_us = u64::from(self.inflight_bytes / 1024).saturating_mul(50);
        self.ewma_rtt_us.saturating_add(loss_penalty_us).saturating_add(congestion_penalty_us)
    }

    /// Returns `true` if this peer is healthy and has BDP pacing headroom for another transfer.
    #[must_use]
    pub fn can_accept_inflight(&self, estimated_bytes: u32) -> bool {
        !self.quarantined
            && (self.inflight_bytes == 0
                || self.inflight_bytes.saturating_add(estimated_bytes) <= self.bdp_window_bytes)
    }
}

/// Configuration for [`P2pMeshCore`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct MeshConfig {
    pub session_id: u32,
    pub local_peer_id: PeerId,
    /// Enable speculative racing across the top-2 fastest peers.
    pub enable_speculative_race: bool,
    /// When `true`, launch both top-2 peers immediately in 0-RTT; when `false`, start with the
    /// single fastest peer and hedge a second peer in [`P2pMeshCore::on_tick`] on straggler delay.
    pub eager_race_top2: bool,
    /// Number of GF(256) parity slices requested per stripe (`0`, `1`, or `2`).
    pub want_parity_slices: u8,
    /// Elapsed microseconds before hedging a slow single-peer transfer with a second peer.
    pub straggler_hedge_after_us: u64,
    /// Elapsed microseconds before timing out and cancelling a stalled transfer leg.
    pub transfer_timeout_us: u64,
    /// Default inflight byte estimate per requested record for BDP pacing prior to statement arrival.
    pub estimated_record_bytes: u32,
}

impl MeshConfig {
    /// Sensible low-latency LAN defaults (top-2 eager speculative race + 2-parity GF(256) FEC).
    #[must_use]
    pub const fn lan_default(local_peer_id: PeerId, session_id: u32) -> Self {
        Self {
            session_id,
            local_peer_id,
            enable_speculative_race: true,
            eager_race_top2: true,
            want_parity_slices: 2,
            straggler_hedge_after_us: 10_000,
            transfer_timeout_us: 500_000,
            estimated_record_bytes: 4_096,
        }
    }
}

/// Typed outbound action emitted by [`P2pMeshCore`] for the caller's UDP socket driver to send.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum OutboundAction {
    SendPeerAnnounce {
        to_peer: PeerId,
        frame: PeerAnnounceFrame,
    },
    SendWantBatch {
        to_peer: PeerId,
        transfer_id: u64,
        sent_at_us: u64,
        want_parity: u8,
        count: u8,
        digests: [[u8; 32]; MAX_ACTION_WANT_KEYS],
    },
    SendCancel {
        to_peer: PeerId,
        frame: CancelTransferFrame,
    },
    SendAckNack {
        to_peer: PeerId,
        frame: AckNackFrame,
    },
}

impl OutboundAction {
    /// Target peer for this outbound UDP packet.
    #[inline]
    #[must_use]
    pub const fn to_peer(&self) -> PeerId {
        match self {
            OutboundAction::SendPeerAnnounce { to_peer, .. }
            | OutboundAction::SendWantBatch { to_peer, .. }
            | OutboundAction::SendCancel { to_peer, .. }
            | OutboundAction::SendAckNack { to_peer, .. } => *to_peer,
        }
    }

    /// Encodes this outbound action into `out` as an `<1200`-byte `IXTP01` / `BZP2P1` UDP datagram.
    pub fn encode(&self, session_id: u32, out: &mut [u8]) -> Result<usize, WireError> {
        match self {
            OutboundAction::SendPeerAnnounce { frame, .. } => {
                encode_frame(session_id, &Frame::PeerAnnounce(*frame), out)
            }
            OutboundAction::SendWantBatch {
                transfer_id,
                sent_at_us,
                want_parity,
                count,
                digests,
                ..
            } => {
                let n = usize::from(*count);
                if n == 0 || n > MAX_ACTION_WANT_KEYS {
                    return Err(WireError::InvalidFieldValue {
                        field: "want_count",
                        value: u64::from(*count),
                    });
                }
                let mut packed = [0u8; MAX_ACTION_WANT_KEYS * 32];
                for (i, d) in digests.iter().take(n).enumerate() {
                    packed[i * 32..(i + 1) * 32].copy_from_slice(d);
                }
                let frame = Frame::RecordWantBatch(RecordWantBatchFrame {
                    transfer_id: *transfer_id,
                    sent_at_us: *sent_at_us,
                    want_parity: *want_parity,
                    count: *count,
                    digests_bytes: &packed[..n * 32],
                });
                encode_frame(session_id, &frame, out)
            }
            OutboundAction::SendCancel { frame, .. } => {
                encode_frame(session_id, &Frame::CancelTransfer(*frame), out)
            }
            OutboundAction::SendAckNack { frame, .. } => {
                encode_frame(session_id, &Frame::AckNack(*frame), out)
            }
        }
    }
}

/// Verified artifact delivered by [`P2pMeshCore::on_packet`] once FEC reassembly, Ed25519
/// signature verification, namespace policy check, and BLAKE3 digest check all succeed.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[must_use]
pub struct VerifiedDelivery<'a> {
    pub artifact: VerifiedArtifactBytes<'a>,
    pub peer_id: PeerId,
    pub transfer_id: u64,
    pub fec_recovered_stripes: u32,
}

/// Typed errors returned by [`P2pMeshCore`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum MeshError {
    Wire(WireError),
    Bloom(BloomError),
    Fec(FecError),
    /// Peer violated cryptographic trust boundary; peer has been quarantined and cancelled.
    TrustRejected {
        peer_id: PeerId,
        record_digest: [u8; 32],
        error: TrustError,
    },
    PeerTableFull,
    SlotTableFull,
    OutboundQueueFull,
    RecordExceedsSlotCapacity {
        declared: u64,
        max: usize,
    },
    OutputBufferTooSmall {
        needed: usize,
        provided: usize,
    },
    InconsistentTransferMetadata {
        peer_id: PeerId,
        transfer_id: u64,
    },
}

impl fmt::Display for MeshError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            MeshError::Wire(e) => write!(f, "blaze-p2p::mesh wire error: {e}"),
            MeshError::Bloom(e) => write!(f, "blaze-p2p::mesh bloom error: {e}"),
            MeshError::Fec(e) => write!(f, "blaze-p2p::mesh fec error: {e}"),
            MeshError::TrustRejected { peer_id, error, .. } => {
                write!(f, "blaze-p2p::mesh rejected untrusted peer {peer_id}: {error}")
            }
            MeshError::PeerTableFull => f.write_str("blaze-p2p::mesh: peer table full"),
            MeshError::SlotTableFull => f.write_str("blaze-p2p::mesh: active transfer slots full"),
            MeshError::OutboundQueueFull => f.write_str("blaze-p2p::mesh: outbound action queue full"),
            MeshError::RecordExceedsSlotCapacity { declared, max } => write!(
                f,
                "blaze-p2p::mesh: record size {declared} exceeds slot capacity {max}"
            ),
            MeshError::OutputBufferTooSmall { needed, provided } => write!(
                f,
                "blaze-p2p::mesh: verified output buffer too small (need {needed}, got {provided})"
            ),
            MeshError::InconsistentTransferMetadata { peer_id, transfer_id } => write!(
                f,
                "blaze-p2p::mesh: peer {peer_id} sent inconsistent metadata for transfer {transfer_id}"
            ),
        }
    }
}

impl core::error::Error for MeshError {}

struct PeerEntry {
    active: bool,
    peer_id: PeerId,
    fec_max_k: u16,
    score: PeerScore,
    bloom: BloomAssembler,
}

impl PeerEntry {
    const fn empty(ns_hash: [u8; 32]) -> Self {
        Self {
            active: false,
            peer_id: 0,
            fec_max_k: DEFAULT_STRIPE_DATA_SLICES,
            score: PeerScore::new(DEFAULT_INITIAL_RTT_US, 0),
            bloom: BloomAssembler::new(ns_hash),
        }
    }
}

#[derive(Clone, Copy)]
struct StripeState {
    stripe_data_slices: u16,
    slice_len: u16,
    data_present_mask: u64,
    has_parity_p: bool,
    has_parity_q: bool,
    recovered: bool,
}

impl StripeState {
    const fn empty() -> Self {
        Self {
            stripe_data_slices: 0,
            slice_len: 0,
            data_present_mask: 0,
            has_parity_p: false,
            has_parity_q: false,
            recovered: false,
        }
    }
}

struct TransferSlot {
    active: bool,
    peer_id: PeerId,
    transfer_id: u64,
    record_digest: [u8; 32],
    started_at_us: u64,
    reserved_inflight_bytes: u32,
    nominal_stripe_k: u16,
    declared_total_bytes: Option<u32>,
    slice_len: Option<u16>,
    verified_statement: Option<VerifiedStatement>,
    fec_recovered_stripes: u32,
    stripes: [StripeState; MAX_STRIPES_PER_SLOT],
    data: [u8; SLOT_DATA_BUF_BYTES],
    parity: [[[u8; MAX_SLICE_DATA_BYTES]; PARITY_SLICE_COUNT]; MAX_STRIPES_PER_SLOT],
}

impl TransferSlot {
    const fn empty() -> Self {
        Self {
            active: false,
            peer_id: 0,
            transfer_id: 0,
            record_digest: [0u8; 32],
            started_at_us: 0,
            reserved_inflight_bytes: 0,
            nominal_stripe_k: DEFAULT_STRIPE_DATA_SLICES,
            declared_total_bytes: None,
            slice_len: None,
            verified_statement: None,
            fec_recovered_stripes: 0,
            stripes: [StripeState::empty(); MAX_STRIPES_PER_SLOT],
            data: [0u8; SLOT_DATA_BUF_BYTES],
            parity: [[[0u8; MAX_SLICE_DATA_BYTES]; PARITY_SLICE_COUNT]; MAX_STRIPES_PER_SLOT],
        }
    }

    fn activate(
        &mut self,
        peer_id: PeerId,
        transfer_id: u64,
        record_digest: [u8; 32],
        started_at_us: u64,
        reserved_inflight_bytes: u32,
        nominal_stripe_k: u16,
    ) {
        self.active = true;
        self.peer_id = peer_id;
        self.transfer_id = transfer_id;
        self.record_digest = record_digest;
        self.started_at_us = started_at_us;
        self.reserved_inflight_bytes = reserved_inflight_bytes;
        self.nominal_stripe_k = nominal_stripe_k.max(1);
        self.declared_total_bytes = None;
        self.slice_len = None;
        self.verified_statement = None;
        self.fec_recovered_stripes = 0;
        self.stripes = [StripeState::empty(); MAX_STRIPES_PER_SLOT];
        self.data.fill(0);
    }

    fn clear(&mut self) {
        self.active = false;
        self.verified_statement = None;
        self.declared_total_bytes = None;
        self.slice_len = None;
        self.fec_recovered_stripes = 0;
    }

    fn effective_total_bytes(&self) -> Option<usize> {
        if let Some(stmt) = &self.verified_statement {
            return usize::try_from(stmt.byte_len()).ok();
        }
        self.declared_total_bytes.and_then(|b| usize::try_from(b).ok())
    }
}

/// Pure sans-IO P2P LAN/team artifact cache coordinator.
pub struct P2pMeshCore {
    policy: TrustedNamespacePolicy,
    config: MeshConfig,
    next_transfer_id: u64,
    stats: Stats,
    peers: [PeerEntry; MAX_PEERS],
    slots: [TransferSlot; MAX_ACTIVE_SLOTS],
    outbox: [Option<OutboundAction>; MAX_OUTBOUND_ACTIONS],
    outbox_head: usize,
    outbox_len: usize,
    completed: [[u8; 32]; COMPLETED_RING_LEN],
    completed_count: usize,
    completed_write_pos: usize,
}

impl P2pMeshCore {
    /// Creates a new sans-IO [`P2pMeshCore`] bound strictly to `policy` and `config`.
    #[must_use]
    pub fn new(policy: &TrustedNamespacePolicy, config: MeshConfig) -> Self {
        let ns_hash = *policy.namespace_hash();
        let peers = core::array::from_fn(|_| PeerEntry::empty(ns_hash));
        let slots = core::array::from_fn(|_| TransferSlot::empty());
        Self {
            policy: policy.clone(),
            config,
            next_transfer_id: 1,
            stats: Stats::default(),
            peers,
            slots,
            outbox: [None; MAX_OUTBOUND_ACTIONS],
            outbox_head: 0,
            outbox_len: 0,
            completed: [[0u8; 32]; COMPLETED_RING_LEN],
            completed_count: 0,
            completed_write_pos: 0,
        }
    }

    /// Active namespace trust policy.
    #[inline]
    #[must_use]
    pub fn policy(&self) -> &TrustedNamespacePolicy {
        &self.policy
    }

    /// Operational counters (Bloom hits, FEC recoveries, cancels sent, verified bytes, rejections).
    #[inline]
    #[must_use]
    pub fn stats(&self) -> &Stats {
        &self.stats
    }

    /// Current score and health for `peer_id`, if registered.
    #[must_use]
    pub fn peer_score(&self, peer_id: PeerId) -> Option<&PeerScore> {
        let idx = self.find_peer_index(peer_id)?;
        Some(&self.peers[idx].score)
    }

    /// Returns `true` if `peer_id` has delivered a complete Bloom filter for this namespace.
    #[must_use]
    pub fn peer_has_bloom(&self, peer_id: PeerId) -> bool {
        let Some(idx) = self.find_peer_index(peer_id) else {
            return false;
        };
        self.peers[idx].bloom.is_complete()
    }

    /// Registers or refreshes a LAN peer with an initial RTT estimate and stripe width `fec_max_k`.
    pub fn register_peer(
        &mut self,
        peer_id: PeerId,
        initial_rtt_us: u64,
        fec_max_k: u16,
        now_us: u64,
    ) -> Result<(), MeshError> {
        let clamped_k = if fec_max_k == 0 || usize::from(fec_max_k) > MAX_STRIPE_DATA_SLICES {
            DEFAULT_STRIPE_DATA_SLICES
        } else {
            fec_max_k
        };
        if let Some(idx) = self.find_peer_index(peer_id) {
            self.peers[idx].fec_max_k = clamped_k;
            self.peers[idx].score.last_seen_us = now_us;
            if initial_rtt_us > 0 {
                self.peers[idx].score.record_rtt_sample(initial_rtt_us);
            }
            return Ok(());
        }
        let ns_hash = *self.policy.namespace_hash();
        for peer in &mut self.peers {
            if !peer.active {
                peer.active = true;
                peer.peer_id = peer_id;
                peer.fec_max_k = clamped_k;
                peer.score = PeerScore::new(initial_rtt_us, now_us);
                peer.bloom = BloomAssembler::new(ns_hash);
                return Ok(());
            }
        }
        Err(MeshError::PeerTableFull)
    }

    /// Pops the next queued outbound action for the caller's UDP socket driver to transmit.
    pub fn pop_outbound(&mut self) -> Option<OutboundAction> {
        if self.outbox_len == 0 {
            return None;
        }
        let action = self.outbox[self.outbox_head].take();
        self.outbox_head = (self.outbox_head + 1) % MAX_OUTBOUND_ACTIONS;
        self.outbox_len -= 1;
        action
    }

    /// Number of queued outbound actions awaiting transmission.
    #[inline]
    #[must_use]
    pub const fn outbound_len(&self) -> usize {
        self.outbox_len
    }

    /// Number of currently active transfer legs.
    #[must_use]
    pub fn active_slot_count(&self) -> usize {
        self.slots.iter().filter(|s| s.active).count()
    }

    /// Returns `true` if `record_digest` was already verified and delivered in this session.
    #[must_use]
    pub fn is_completed(&self, record_digest: &[u8; 32]) -> bool {
        self.completed.iter().take(self.completed_count).any(|d| d == record_digest)
    }

    fn mark_completed(&mut self, record_digest: [u8; 32]) {
        if self.is_completed(&record_digest) {
            return;
        }
        self.completed[self.completed_write_pos] = record_digest;
        self.completed_write_pos = (self.completed_write_pos + 1) % COMPLETED_RING_LEN;
        if self.completed_count < COMPLETED_RING_LEN {
            self.completed_count += 1;
        }
    }

    fn push_outbound(&mut self, action: OutboundAction) -> Result<(), MeshError> {
        if self.outbox_len >= MAX_OUTBOUND_ACTIONS {
            return Err(MeshError::OutboundQueueFull);
        }
        let tail = (self.outbox_head + self.outbox_len) % MAX_OUTBOUND_ACTIONS;
        self.outbox[tail] = Some(action);
        self.outbox_len += 1;
        Ok(())
    }

    fn find_peer_index(&self, peer_id: PeerId) -> Option<usize> {
        self.peers.iter().position(|p| p.active && p.peer_id == peer_id)
    }

    fn ensure_peer(&mut self, peer_id: PeerId, now_us: u64) -> Result<usize, MeshError> {
        if let Some(idx) = self.find_peer_index(peer_id) {
            self.peers[idx].score.last_seen_us = now_us;
            return Ok(idx);
        }
        self.register_peer(peer_id, 0, DEFAULT_STRIPE_DATA_SLICES, now_us)?;
        self.find_peer_index(peer_id).ok_or(MeshError::PeerTableFull)
    }

    fn alloc_transfer_id(&mut self) -> u64 {
        let id = self.next_transfer_id;
        self.next_transfer_id = self.next_transfer_id.wrapping_add(1).max(1);
        id
    }

    fn find_free_slot(&self) -> Option<usize> {
        self.slots.iter().position(|s| !s.active)
    }

    fn has_active_leg_for_digest(&self, digest: &[u8; 32]) -> bool {
        self.slots.iter().any(|s| s.active && s.record_digest == *digest)
    }

    fn has_active_leg_for_peer_and_digest(&self, peer_id: PeerId, digest: &[u8; 32]) -> bool {
        self.slots.iter().any(|s| s.active && s.peer_id == peer_id && s.record_digest == *digest)
    }

    /// Computes Bloom-filter deltas for `wanted` digests across all healthy peers, allocates
    /// isolated per-leg transfer slots, batches missing keys into single-flight
    /// `RecordWantBatch` frames per peer, and launches top-2 speculative races when configured.
    ///
    /// Returns the number of distinct records scheduled.
    pub fn request_records(
        &mut self,
        wanted: &[[u8; 32]],
        now_us: u64,
    ) -> Result<usize, MeshError> {
        // Per-peer pending want-batch buffers so multiple records targeting the same peer coalesce
        // into one single-flight `RecordWantBatch` packet.
        let mut peer_batches = [[[0u8; 32]; MAX_ACTION_WANT_KEYS]; MAX_PEERS];
        let mut peer_batch_lens = [0usize; MAX_PEERS];
        let mut peer_transfer_ids = [0u64; MAX_PEERS];
        let mut scheduled_records = 0usize;

        let desired_legs = if self.config.enable_speculative_race && self.config.eager_race_top2 {
            2usize
        } else {
            1usize
        };
        let est_bytes = self.config.estimated_record_bytes;

        for digest in wanted {
            if self.is_completed(digest) || self.has_active_leg_for_digest(digest) {
                continue;
            }

            // Collect eligible peer indices whose completed Bloom filter matches `digest`.
            let mut candidates = [0usize; MAX_PEERS];
            let mut cand_count = 0usize;
            for (p_idx, peer) in self.peers.iter().enumerate() {
                if !peer.active || peer.score.quarantined {
                    continue;
                }
                let Some(bloom) = peer.bloom.bloom() else {
                    continue;
                };
                if bloom.contains(digest) {
                    self.stats.bloom_hits = self.stats.bloom_hits.saturating_add(1);
                    if peer.score.can_accept_inflight(est_bytes) {
                        candidates[cand_count] = p_idx;
                        cand_count += 1;
                    }
                }
            }
            if cand_count == 0 {
                continue;
            }

            // Insertion-sort candidates by lowest composite rank_cost (tie-break by peer_id).
            for i in 1..cand_count {
                let key_idx = candidates[i];
                let key_cost = self.peers[key_idx].score.rank_cost();
                let key_id = self.peers[key_idx].peer_id;
                let mut j = i;
                while j > 0 {
                    let prev_idx = candidates[j - 1];
                    let prev_cost = self.peers[prev_idx].score.rank_cost();
                    let prev_id = self.peers[prev_idx].peer_id;
                    if (prev_cost, prev_id) <= (key_cost, key_id) {
                        break;
                    }
                    candidates[j] = prev_idx;
                    j -= 1;
                }
                candidates[j] = key_idx;
            }

            let legs_to_launch = cand_count.min(desired_legs);
            let mut launched_for_record = 0usize;

            for &p_idx in candidates.iter().take(legs_to_launch) {
                // Ensure outbox has headroom for every pending batch flush plus this leg's batch
                // before activating a slot so a full outbox never strands an un-sent leg.
                let pending_flushes = peer_batch_lens.iter().filter(|&&n| n > 0).count();
                let need_new_batch = peer_batch_lens[p_idx] == 0
                    || peer_batch_lens[p_idx] == MAX_ACTION_WANT_KEYS;
                let required_outbox = pending_flushes + usize::from(need_new_batch);
                if self.outbox_len + required_outbox > MAX_OUTBOUND_ACTIONS {
                    break;
                }
                let Some(slot_idx) = self.find_free_slot() else {
                    break;
                };

                // Flush peer batch if already full so every key fits cleanly under MTU/action cap.
                if peer_batch_lens[p_idx] == MAX_ACTION_WANT_KEYS {
                    self.flush_peer_want_batch(
                        p_idx,
                        peer_transfer_ids[p_idx],
                        &peer_batches[p_idx],
                        peer_batch_lens[p_idx],
                        now_us,
                    )?;
                    peer_batch_lens[p_idx] = 0;
                    peer_transfer_ids[p_idx] = 0;
                }

                if peer_transfer_ids[p_idx] == 0 {
                    peer_transfer_ids[p_idx] = self.alloc_transfer_id();
                }

                let peer_id = self.peers[p_idx].peer_id;
                let nominal_k = self.peers[p_idx].fec_max_k;
                let tid = peer_transfer_ids[p_idx];

                self.slots[slot_idx].activate(peer_id, tid, *digest, now_us, est_bytes, nominal_k);
                self.peers[p_idx].score.inflight_bytes =
                    self.peers[p_idx].score.inflight_bytes.saturating_add(est_bytes);

                let pos = peer_batch_lens[p_idx];
                peer_batches[p_idx][pos] = *digest;
                peer_batch_lens[p_idx] = pos + 1;
                launched_for_record += 1;
            }

            if launched_for_record > 0 {
                scheduled_records += 1;
                if launched_for_record >= 2 {
                    self.stats.races_started = self.stats.races_started.saturating_add(1);
                }
            }
        }

        for p_idx in 0..MAX_PEERS {
            if peer_batch_lens[p_idx] > 0 {
                self.flush_peer_want_batch(
                    p_idx,
                    peer_transfer_ids[p_idx],
                    &peer_batches[p_idx],
                    peer_batch_lens[p_idx],
                    now_us,
                )?;
            }
        }

        Ok(scheduled_records)
    }

    fn flush_peer_want_batch(
        &mut self,
        p_idx: usize,
        transfer_id: u64,
        digests: &[[u8; 32]; MAX_ACTION_WANT_KEYS],
        count: usize,
        now_us: u64,
    ) -> Result<(), MeshError> {
        let count_u8 = u8::try_from(count).unwrap_or(1);
        let to_peer = self.peers[p_idx].peer_id;
        let want_parity = self.config.want_parity_slices.min(2);
        self.push_outbound(OutboundAction::SendWantBatch {
            to_peer,
            transfer_id,
            sent_at_us: now_us,
            want_parity,
            count: count_u8,
            digests: *digests,
        })?;
        self.stats.want_batches_sent = self.stats.want_batches_sent.saturating_add(1);
        Ok(())
    }

    /// Drives straggler hedging and transfer timeouts using an explicit caller-supplied monotonic
    /// timestamp `now_us`. Returns the number of hedge or timeout actions queued.
    pub fn on_tick(&mut self, now_us: u64) -> Result<usize, MeshError> {
        let mut actions_emitted = 0usize;

        // 1. Cancel timed-out slots first to free capacity and penalize stalled peers.
        for s_idx in 0..MAX_ACTIVE_SLOTS {
            if !self.slots[s_idx].active {
                continue;
            }
            let elapsed = now_us.saturating_sub(self.slots[s_idx].started_at_us);
            if elapsed >= self.config.transfer_timeout_us {
                if self.outbox_len >= MAX_OUTBOUND_ACTIONS {
                    break;
                }
                let peer_id = self.slots[s_idx].peer_id;
                let transfer_id = self.slots[s_idx].transfer_id;
                let record_digest = self.slots[s_idx].record_digest;
                let reserved = self.slots[s_idx].reserved_inflight_bytes;
                self.slots[s_idx].clear();
                if let Some(p_idx) = self.find_peer_index(peer_id) {
                    self.peers[p_idx].score.inflight_bytes =
                        self.peers[p_idx].score.inflight_bytes.saturating_sub(reserved);
                    self.peers[p_idx].score.on_loss(1);
                }
                self.push_outbound(OutboundAction::SendCancel {
                    to_peer: peer_id,
                    frame: CancelTransferFrame {
                        transfer_id,
                        record_digest,
                        reason: CancelReason::TimedOut,
                    },
                })?;
                self.stats.cancels_sent = self.stats.cancels_sent.saturating_add(1);
                actions_emitted += 1;
            }
        }

        // 2. Hedge straggler single-peer transfers with a second eligible peer.
        if !self.config.enable_speculative_race {
            return Ok(actions_emitted);
        }

        let est_bytes = self.config.estimated_record_bytes;
        for s_idx in 0..MAX_ACTIVE_SLOTS {
            if !self.slots[s_idx].active {
                continue;
            }
            let digest = self.slots[s_idx].record_digest;
            let primary_peer = self.slots[s_idx].peer_id;
            let started_at_us = self.slots[s_idx].started_at_us;

            // Skip if already being raced by >= 2 legs.
            let active_legs =
                self.slots.iter().filter(|s| s.active && s.record_digest == digest).count();
            if active_legs >= 2 {
                continue;
            }

            let primary_rtt = self
                .find_peer_index(primary_peer)
                .map_or(DEFAULT_INITIAL_RTT_US, |i| self.peers[i].score.ewma_rtt_us);
            let hedge_threshold =
                primary_rtt.saturating_mul(2).max(self.config.straggler_hedge_after_us);
            if now_us.saturating_sub(started_at_us) < hedge_threshold {
                continue;
            }

            // Pick the fastest non-quarantined alternate peer holding `digest` in its Bloom filter.
            let mut best_alt: Option<(usize, u64)> = None;
            for (p_idx, peer) in self.peers.iter().enumerate() {
                if !peer.active
                    || peer.peer_id == primary_peer
                    || peer.score.quarantined
                    || !peer.score.can_accept_inflight(est_bytes)
                    || self.has_active_leg_for_peer_and_digest(peer.peer_id, &digest)
                {
                    continue;
                }
                let Some(bloom) = peer.bloom.bloom() else {
                    continue;
                };
                if !bloom.contains(&digest) {
                    continue;
                }
                let cost = peer.score.rank_cost();
                let better = match best_alt {
                    None => true,
                    Some((_, best_cost)) => cost < best_cost,
                };
                if better {
                    best_alt = Some((p_idx, cost));
                }
            }

            let Some((alt_p_idx, _)) = best_alt else {
                continue;
            };
            if self.outbox_len >= MAX_OUTBOUND_ACTIONS {
                break;
            }
            let Some(free_slot) = self.find_free_slot() else {
                break;
            };

            let alt_peer_id = self.peers[alt_p_idx].peer_id;
            let alt_k = self.peers[alt_p_idx].fec_max_k;
            let tid = self.alloc_transfer_id();
            self.slots[free_slot].activate(alt_peer_id, tid, digest, now_us, est_bytes, alt_k);
            self.peers[alt_p_idx].score.inflight_bytes =
                self.peers[alt_p_idx].score.inflight_bytes.saturating_add(est_bytes);

            let mut digests = [[0u8; 32]; MAX_ACTION_WANT_KEYS];
            digests[0] = digest;
            self.flush_peer_want_batch(alt_p_idx, tid, &digests, 1, now_us)?;
            self.stats.races_started = self.stats.races_started.saturating_add(1);
            actions_emitted += 1;
        }

        Ok(actions_emitted)
    }

    /// Processes one inbound UDP datagram from `from_peer` at explicit monotonic time `now_us`.
    ///
    /// - Untrusted, unsigned, over-limit, cross-namespace, forged, or digest-mismatched transfers
    ///   are refused with [`MeshError::TrustRejected`], quarantine `from_peer`, emit
    ///   `CancelTransfer(UntrustedRejected)`, and NEVER write into `verified_out`.
    /// - When a transfer leg finishes reassembly (including 0-RTT GF(256) FEC recovery) and passes
    ///   strict Ed25519 + BLAKE3 verification, verified bytes are copied into `verified_out`,
    ///   all slower racing legs for the same digest immediately receive `CancelTransfer`, and
    ///   `Ok(Some(VerifiedDelivery))` is returned.
    pub fn on_packet<'a>(
        &mut self,
        from_peer: PeerId,
        packet: &[u8],
        now_us: u64,
        verified_out: &'a mut [u8],
    ) -> Result<Option<VerifiedDelivery<'a>>, MeshError> {
        let (header, frame) = decode_frame(packet).map_err(MeshError::Wire)?;
        if header.session_id != self.config.session_id {
            return Ok(None);
        }
        let p_idx = self.ensure_peer(from_peer, now_us)?;
        self.peers[p_idx].score.packets_received =
            self.peers[p_idx].score.packets_received.saturating_add(1);

        if self.peers[p_idx].score.quarantined {
            return Ok(None);
        }

        match frame {
            Frame::PeerAnnounce(ann) => {
                if ann.namespace_hash != *self.policy.namespace_hash() {
                    return Ok(None);
                }
                self.peers[p_idx].fec_max_k = ann.fec_max_k;
                if now_us > ann.sent_at_us {
                    let one_way = now_us - ann.sent_at_us;
                    self.peers[p_idx].score.record_rtt_sample(one_way.saturating_mul(2));
                }
                Ok(None)
            }
            Frame::RecordHaveBloom(bf) => {
                self.peers[p_idx]
                    .bloom
                    .ingest_fragment(
                        bf.epoch,
                        bf.fragment_index,
                        bf.fragment_count,
                        bf.hash_k,
                        bf.total_bloom_bytes,
                        bf.item_count,
                        bf.seed,
                        &bf.namespace_hash,
                        bf.fragment_bytes,
                    )
                    .map_err(MeshError::Bloom)?;
                Ok(None)
            }
            Frame::RecordWantBatch(_) | Frame::CancelTransfer(_) => Ok(None),
            Frame::AckNack(ack) => {
                if ack.echo_sent_at_us > 0 && now_us >= ack.echo_sent_at_us {
                    self.peers[p_idx].score.record_rtt_sample(now_us - ack.echo_sent_at_us);
                }
                Ok(None)
            }
            Frame::RecordStatement(stmt_frame) => {
                self.handle_record_statement(from_peer, p_idx, &stmt_frame, now_us, verified_out)
            }
            Frame::DataSlice(slice_frame) => {
                self.handle_data_slice(from_peer, p_idx, &slice_frame, now_us, verified_out)
            }
            Frame::ParitySlice(parity_frame) => {
                self.handle_parity_slice(from_peer, p_idx, &parity_frame, now_us, verified_out)
            }
        }
    }

    fn find_slot_for_leg(
        &self,
        peer_id: PeerId,
        transfer_id: u64,
        record_digest: &[u8; 32],
    ) -> Option<usize> {
        self.slots.iter().position(|s| {
            s.active
                && s.peer_id == peer_id
                && s.transfer_id == transfer_id
                && s.record_digest == *record_digest
        })
    }

    fn reject_untrusted_leg(
        &mut self,
        p_idx: usize,
        slot_idx: usize,
        error: TrustError,
    ) -> MeshError {
        let peer_id = self.slots[slot_idx].peer_id;
        let transfer_id = self.slots[slot_idx].transfer_id;
        let record_digest = self.slots[slot_idx].record_digest;
        let reserved = self.slots[slot_idx].reserved_inflight_bytes;

        self.slots[slot_idx].clear();
        self.peers[p_idx].score.inflight_bytes =
            self.peers[p_idx].score.inflight_bytes.saturating_sub(reserved);
        self.peers[p_idx].score.record_trust_violation();
        self.stats.rejected_untrusted = self.stats.rejected_untrusted.saturating_add(1);

        if self
            .push_outbound(OutboundAction::SendCancel {
                to_peer: peer_id,
                frame: CancelTransferFrame {
                    transfer_id,
                    record_digest,
                    reason: CancelReason::UntrustedRejected,
                },
            })
            .is_ok()
        {
            self.stats.cancels_sent = self.stats.cancels_sent.saturating_add(1);
        }

        // Release and cancel ALL other active legs for the newly quarantined peer so none remain
        // stranded or block fresh requests for their digests.
        for other_idx in 0..MAX_ACTIVE_SLOTS {
            if !self.slots[other_idx].active || self.slots[other_idx].peer_id != peer_id {
                continue;
            }
            let other_tid = self.slots[other_idx].transfer_id;
            let other_digest = self.slots[other_idx].record_digest;
            let other_reserved = self.slots[other_idx].reserved_inflight_bytes;
            self.slots[other_idx].clear();
            self.peers[p_idx].score.inflight_bytes =
                self.peers[p_idx].score.inflight_bytes.saturating_sub(other_reserved);
            if self
                .push_outbound(OutboundAction::SendCancel {
                    to_peer: peer_id,
                    frame: CancelTransferFrame {
                        transfer_id: other_tid,
                        record_digest: other_digest,
                        reason: CancelReason::UntrustedRejected,
                    },
                })
                .is_ok()
            {
                self.stats.cancels_sent = self.stats.cancels_sent.saturating_add(1);
            }
        }

        MeshError::TrustRejected { peer_id, record_digest, error }
    }

    fn handle_record_statement<'a>(
        &mut self,
        from_peer: PeerId,
        p_idx: usize,
        frame: &RecordStatementFrame<'_>,
        now_us: u64,
        verified_out: &'a mut [u8],
    ) -> Result<Option<VerifiedDelivery<'a>>, MeshError> {
        if self.is_completed(&frame.record_digest) {
            return Ok(None);
        }
        let Some(slot_idx) =
            self.find_slot_for_leg(from_peer, frame.transfer_id, &frame.record_digest)
        else {
            return Ok(None);
        };

        let statement = match SignedRecordStatement::new(
            frame.namespace,
            frame.record_digest,
            frame.byte_len,
            frame.publisher_key,
            frame.ed25519_sig,
        ) {
            Ok(s) => s,
            Err(err) => return Err(self.reject_untrusted_leg(p_idx, slot_idx, err)),
        };

        let expected_digest = self.slots[slot_idx].record_digest;
        let verified_stmt = match verify_statement_only(&self.policy, &expected_digest, &statement)
        {
            Ok(v) => v,
            Err(err) => return Err(self.reject_untrusted_leg(p_idx, slot_idx, err)),
        };

        let declared_usize = usize::try_from(verified_stmt.byte_len()).unwrap_or(usize::MAX);
        if declared_usize == 0 {
            let reserved = self.slots[slot_idx].reserved_inflight_bytes;
            self.slots[slot_idx].clear();
            self.peers[p_idx].score.inflight_bytes =
                self.peers[p_idx].score.inflight_bytes.saturating_sub(reserved);
            return Err(MeshError::InconsistentTransferMetadata {
                peer_id: from_peer,
                transfer_id: frame.transfer_id,
            });
        }
        if declared_usize > MAX_SLOT_RECORD_BYTES {
            let reserved = self.slots[slot_idx].reserved_inflight_bytes;
            self.slots[slot_idx].clear();
            self.peers[p_idx].score.inflight_bytes =
                self.peers[p_idx].score.inflight_bytes.saturating_sub(reserved);
            return Err(MeshError::RecordExceedsSlotCapacity {
                declared: verified_stmt.byte_len(),
                max: MAX_SLOT_RECORD_BYTES,
            });
        }
        if let Some(prev_total) = self.slots[slot_idx].declared_total_bytes
            && u64::from(prev_total) != verified_stmt.byte_len()
        {
            return Err(self.reject_untrusted_leg(
                p_idx,
                slot_idx,
                TrustError::ByteLenMismatch {
                    declared: verified_stmt.byte_len(),
                    actual: usize::try_from(prev_total).unwrap_or(usize::MAX),
                },
            ));
        }

        self.slots[slot_idx].verified_statement = Some(verified_stmt);
        self.try_finalize_slot(p_idx, slot_idx, now_us, verified_out)
    }

    fn handle_data_slice<'a>(
        &mut self,
        from_peer: PeerId,
        p_idx: usize,
        frame: &DataSliceFrame<'_>,
        now_us: u64,
        verified_out: &'a mut [u8],
    ) -> Result<Option<VerifiedDelivery<'a>>, MeshError> {
        if self.is_completed(&frame.record_digest) {
            return Ok(None);
        }
        let Some(slot_idx) =
            self.find_slot_for_leg(from_peer, frame.transfer_id, &frame.record_digest)
        else {
            return Ok(None);
        };

        if u64::from(frame.total_bytes) > self.policy.max_record_bytes() {
            return Err(self.reject_untrusted_leg(
                p_idx,
                slot_idx,
                TrustError::ExceedsMaxRecordBytes {
                    declared: u64::from(frame.total_bytes),
                    max: self.policy.max_record_bytes(),
                },
            ));
        }
        let total_usize = usize::try_from(frame.total_bytes).unwrap_or(usize::MAX);
        if total_usize == 0 || total_usize > MAX_SLOT_RECORD_BYTES {
            return Err(MeshError::RecordExceedsSlotCapacity {
                declared: u64::from(frame.total_bytes),
                max: MAX_SLOT_RECORD_BYTES,
            });
        }

        let stripe_idx = usize::try_from(frame.stripe_id).unwrap_or(usize::MAX);
        if stripe_idx >= MAX_STRIPES_PER_SLOT {
            return Err(MeshError::InconsistentTransferMetadata {
                peer_id: from_peer,
                transfer_id: frame.transfer_id,
            });
        }

        // Check statement byte_len mismatch BEFORE taking a mutable borrow of `self.slots[slot_idx]`.
        if let Some(stmt_len) =
            self.slots[slot_idx].verified_statement.as_ref().map(VerifiedStatement::byte_len)
            && stmt_len != u64::from(frame.total_bytes)
        {
            return Err(self.reject_untrusted_leg(
                p_idx,
                slot_idx,
                TrustError::ByteLenMismatch { declared: stmt_len, actual: total_usize },
            ));
        }

        // Validate ALL metadata and geometry before mutating slot state so a single malformed
        // packet can never latch inconsistent metadata.
        {
            let slot = &mut self.slots[slot_idx];
            if let Some(prev_total) = slot.declared_total_bytes
                && prev_total != frame.total_bytes
            {
                return Err(MeshError::InconsistentTransferMetadata {
                    peer_id: from_peer,
                    transfer_id: frame.transfer_id,
                });
            }
            if let Some(prev_sl) = slot.slice_len
                && prev_sl != frame.slice_len
            {
                return Err(MeshError::InconsistentTransferMetadata {
                    peer_id: from_peer,
                    transfer_id: frame.transfer_id,
                });
            }

            let sl = usize::from(frame.slice_len);
            let nominal_k = usize::from(slot.nominal_stripe_k);
            let total_slices = total_usize.div_ceil(sl);
            let num_stripes = total_slices.div_ceil(nominal_k);
            if stripe_idx >= num_stripes || num_stripes > MAX_STRIPES_PER_SLOT {
                return Err(MeshError::InconsistentTransferMetadata {
                    peer_id: from_peer,
                    transfer_id: frame.transfer_id,
                });
            }
            let expected_k = (total_slices - stripe_idx * nominal_k).min(nominal_k);
            if usize::from(frame.stripe_data_slices) != expected_k {
                return Err(MeshError::InconsistentTransferMetadata {
                    peer_id: from_peer,
                    transfer_id: frame.transfer_id,
                });
            }
            let global_slice = stripe_idx
                .checked_mul(nominal_k)
                .and_then(|base| base.checked_add(usize::from(frame.slice_index)))
                .ok_or(MeshError::InconsistentTransferMetadata {
                    peer_id: from_peer,
                    transfer_id: frame.transfer_id,
                })?;
            let byte_start = global_slice.checked_mul(sl).ok_or(
                MeshError::InconsistentTransferMetadata {
                    peer_id: from_peer,
                    transfer_id: frame.transfer_id,
                },
            )?;
            let byte_end = byte_start.checked_add(sl).ok_or(
                MeshError::InconsistentTransferMetadata {
                    peer_id: from_peer,
                    transfer_id: frame.transfer_id,
                },
            )?;
            if byte_end > SLOT_DATA_BUF_BYTES {
                return Err(MeshError::InconsistentTransferMetadata {
                    peer_id: from_peer,
                    transfer_id: frame.transfer_id,
                });
            }

            let stripe = &mut slot.stripes[stripe_idx];
            if stripe.stripe_data_slices != 0
                && (stripe.stripe_data_slices != frame.stripe_data_slices
                    || stripe.slice_len != frame.slice_len)
            {
                return Err(MeshError::InconsistentTransferMetadata {
                    peer_id: from_peer,
                    transfer_id: frame.transfer_id,
                });
            }

            // All checks passed: now latch metadata and store slice bytes.
            slot.declared_total_bytes = Some(frame.total_bytes);
            slot.slice_len = Some(frame.slice_len);
            stripe.stripe_data_slices = frame.stripe_data_slices;
            stripe.slice_len = frame.slice_len;

            let bit = 1u64 << frame.slice_index;
            if (stripe.data_present_mask & bit) == 0 {
                slot.data[byte_start..byte_end].copy_from_slice(frame.data);
                stripe.data_present_mask |= bit;
            }
        }

        self.try_recover_stripe(p_idx, slot_idx, stripe_idx)?;
        self.try_finalize_slot(p_idx, slot_idx, now_us, verified_out)
    }

    fn handle_parity_slice<'a>(
        &mut self,
        from_peer: PeerId,
        p_idx: usize,
        frame: &ParitySliceFrame<'_>,
        now_us: u64,
        verified_out: &'a mut [u8],
    ) -> Result<Option<VerifiedDelivery<'a>>, MeshError> {
        if self.is_completed(&frame.record_digest) {
            return Ok(None);
        }
        let Some(slot_idx) =
            self.find_slot_for_leg(from_peer, frame.transfer_id, &frame.record_digest)
        else {
            return Ok(None);
        };

        let stripe_idx = usize::try_from(frame.stripe_id).unwrap_or(usize::MAX);
        if stripe_idx >= MAX_STRIPES_PER_SLOT {
            return Err(MeshError::InconsistentTransferMetadata {
                peer_id: from_peer,
                transfer_id: frame.transfer_id,
            });
        }

        {
            let slot = &mut self.slots[slot_idx];
            if let Some(prev_sl) = slot.slice_len
                && prev_sl != frame.slice_len
            {
                return Err(MeshError::InconsistentTransferMetadata {
                    peer_id: from_peer,
                    transfer_id: frame.transfer_id,
                });
            }
            if frame.stripe_data_slices > slot.nominal_stripe_k {
                return Err(MeshError::InconsistentTransferMetadata {
                    peer_id: from_peer,
                    transfer_id: frame.transfer_id,
                });
            }

            let sl = usize::from(frame.slice_len);
            let nominal_k = usize::from(slot.nominal_stripe_k);
            let k = usize::from(frame.stripe_data_slices);
            if let Some(total_usize) = slot.effective_total_bytes() {
                let total_slices = total_usize.div_ceil(sl);
                let num_stripes = total_slices.div_ceil(nominal_k);
                if stripe_idx >= num_stripes || num_stripes > MAX_STRIPES_PER_SLOT {
                    return Err(MeshError::InconsistentTransferMetadata {
                        peer_id: from_peer,
                        transfer_id: frame.transfer_id,
                    });
                }
                let expected_k = (total_slices - stripe_idx * nominal_k).min(nominal_k);
                if k != expected_k {
                    return Err(MeshError::InconsistentTransferMetadata {
                        peer_id: from_peer,
                        transfer_id: frame.transfer_id,
                    });
                }
            }

            let stripe_byte_end = stripe_idx
                .checked_mul(nominal_k)
                .and_then(|s| s.checked_mul(sl))
                .and_then(|start| k.checked_mul(sl).and_then(|len| start.checked_add(len)))
                .ok_or(MeshError::InconsistentTransferMetadata {
                    peer_id: from_peer,
                    transfer_id: frame.transfer_id,
                })?;
            if stripe_byte_end > SLOT_DATA_BUF_BYTES {
                return Err(MeshError::InconsistentTransferMetadata {
                    peer_id: from_peer,
                    transfer_id: frame.transfer_id,
                });
            }

            let stripe = &mut slot.stripes[stripe_idx];
            if stripe.stripe_data_slices != 0
                && (stripe.stripe_data_slices != frame.stripe_data_slices
                    || stripe.slice_len != frame.slice_len)
            {
                return Err(MeshError::InconsistentTransferMetadata {
                    peer_id: from_peer,
                    transfer_id: frame.transfer_id,
                });
            }

            // All checks passed: now latch metadata and store parity bytes.
            slot.slice_len = Some(frame.slice_len);
            stripe.stripe_data_slices = frame.stripe_data_slices;
            stripe.slice_len = frame.slice_len;

            let parity_idx = usize::from(frame.parity_index);
            slot.parity[stripe_idx][parity_idx][..sl].copy_from_slice(frame.data);
            if parity_idx == 0 {
                stripe.has_parity_p = true;
            } else {
                stripe.has_parity_q = true;
            }
        }

        self.try_recover_stripe(p_idx, slot_idx, stripe_idx)?;
        self.try_finalize_slot(p_idx, slot_idx, now_us, verified_out)
    }

    fn try_recover_stripe(
        &mut self,
        p_idx: usize,
        slot_idx: usize,
        stripe_idx: usize,
    ) -> Result<(), MeshError> {
        let slot = &mut self.slots[slot_idx];
        let stripe = slot.stripes[stripe_idx];
        if stripe.recovered || stripe.stripe_data_slices == 0 || stripe.slice_len == 0 {
            return Ok(());
        }

        let k = usize::from(stripe.stripe_data_slices);
        let mask_all = full_slice_mask(stripe.stripe_data_slices);
        let present = stripe.data_present_mask & mask_all;
        let present_count = usize::try_from(present.count_ones()).unwrap_or(0);
        let missing = k.saturating_sub(present_count);
        if missing == 0 {
            return Ok(());
        }

        let parities_avail = usize::from(stripe.has_parity_p) + usize::from(stripe.has_parity_q);
        if missing > parities_avail {
            return Ok(());
        }

        let sl = usize::from(stripe.slice_len);
        let nominal_k = usize::from(slot.nominal_stripe_k);
        let stripe_byte_start = stripe_idx
            .checked_mul(nominal_k)
            .and_then(|s| s.checked_mul(sl))
            .ok_or(MeshError::InconsistentTransferMetadata {
                peer_id: slot.peer_id,
                transfer_id: slot.transfer_id,
            })?;
        let stripe_byte_len = k.checked_mul(sl).ok_or(MeshError::InconsistentTransferMetadata {
            peer_id: slot.peer_id,
            transfer_id: slot.transfer_id,
        })?;
        let stripe_byte_end = stripe_byte_start.checked_add(stripe_byte_len).ok_or(
            MeshError::InconsistentTransferMetadata {
                peer_id: slot.peer_id,
                transfer_id: slot.transfer_id,
            },
        )?;
        if stripe_byte_end > SLOT_DATA_BUF_BYTES {
            return Err(MeshError::InconsistentTransferMetadata {
                peer_id: slot.peer_id,
                transfer_id: slot.transfer_id,
            });
        }

        let p_opt =
            if stripe.has_parity_p { Some(&slot.parity[stripe_idx][0][..sl]) } else { None };
        let q_opt =
            if stripe.has_parity_q { Some(&slot.parity[stripe_idx][1][..sl]) } else { None };

        let recovered_slices = fec_recover_contiguous(
            &mut slot.data[stripe_byte_start..stripe_byte_end],
            sl,
            k,
            present,
            p_opt,
            q_opt,
        )
        .map_err(MeshError::Fec)?;

        if recovered_slices > 0 {
            slot.stripes[stripe_idx].data_present_mask = mask_all;
            slot.stripes[stripe_idx].recovered = true;
            slot.fec_recovered_stripes = slot.fec_recovered_stripes.saturating_add(1);

            self.stats.fec_recoveries = self.stats.fec_recoveries.saturating_add(1);
            self.peers[p_idx].score.fec_recoveries =
                self.peers[p_idx].score.fec_recoveries.saturating_add(1);
            self.peers[p_idx]
                .score
                .on_loss(u64::try_from(recovered_slices).unwrap_or(1));
        }

        Ok(())
    }

    fn try_finalize_slot<'a>(
        &mut self,
        p_idx: usize,
        slot_idx: usize,
        now_us: u64,
        verified_out: &'a mut [u8],
    ) -> Result<Option<VerifiedDelivery<'a>>, MeshError> {
        let Some(total_bytes) = self.slots[slot_idx].effective_total_bytes() else {
            return Ok(None);
        };
        let Some(slice_len_u16) = self.slots[slot_idx].slice_len else {
            return Ok(None);
        };
        let Some(verified_stmt) = self.slots[slot_idx].verified_statement.clone() else {
            // Never return bytes without a verified Ed25519 SignedRecordStatement!
            return Ok(None);
        };

        let slice_len = usize::from(slice_len_u16);
        let nominal_k = usize::from(self.slots[slot_idx].nominal_stripe_k);
        let total_slices = total_bytes.div_ceil(slice_len);
        let num_stripes = total_slices.div_ceil(nominal_k);
        if num_stripes == 0 || num_stripes > MAX_STRIPES_PER_SLOT {
            return Ok(None);
        }

        for stripe_idx in 0..num_stripes {
            let expected_k_usize = (total_slices - stripe_idx * nominal_k).min(nominal_k);
            let Ok(expected_k) = u16::try_from(expected_k_usize) else {
                return Ok(None);
            };
            let stripe = self.slots[slot_idx].stripes[stripe_idx];
            if stripe.stripe_data_slices != expected_k {
                return Ok(None);
            }
            let mask_all = full_slice_mask(expected_k);
            if (stripe.data_present_mask & mask_all) != mask_all {
                return Ok(None);
            }
        }

        // Verify BLAKE3 content digest BEFORE touching `verified_out`!
        let verified_in_slot =
            match verify_bytes_against_statement(&verified_stmt, &self.slots[slot_idx].data[..total_bytes]) {
                Ok(v) => v,
                Err(err) => return Err(self.reject_untrusted_leg(p_idx, slot_idx, err)),
            };

        // Copy verified bytes via the sealed trust-boundary helper (writes nothing if too small).
        let provided = verified_out.len();
        let Some(artifact) = verified_in_slot.copy_into_verified(verified_out) else {
            return Err(MeshError::OutputBufferTooSmall { needed: total_bytes, provided });
        };

        let winner_peer = self.slots[slot_idx].peer_id;
        let winner_tid = self.slots[slot_idx].transfer_id;
        let record_digest = self.slots[slot_idx].record_digest;
        let started_at_us = self.slots[slot_idx].started_at_us;
        let reserved = self.slots[slot_idx].reserved_inflight_bytes;
        let fec_recovered_stripes = self.slots[slot_idx].fec_recovered_stripes;

        self.slots[slot_idx].clear();
        self.mark_completed(record_digest);

        let rtt_sample = now_us.saturating_sub(started_at_us);
        self.peers[p_idx].score.record_rtt_sample(rtt_sample);
        self.peers[p_idx].score.on_clean_completion(reserved);
        self.stats.verified_bytes =
            self.stats.verified_bytes.saturating_add(u64::try_from(total_bytes).unwrap_or(0));

        // Proactively cancel ALL losing racing legs FIRST so outbox headroom is prioritized for
        // halting wasted bandwidth before sending the winner's completion ACK.
        for other_idx in 0..MAX_ACTIVE_SLOTS {
            if !self.slots[other_idx].active || self.slots[other_idx].record_digest != record_digest
            {
                continue;
            }
            let loser_peer = self.slots[other_idx].peer_id;
            let loser_tid = self.slots[other_idx].transfer_id;
            let loser_reserved = self.slots[other_idx].reserved_inflight_bytes;
            self.slots[other_idx].clear();

            if let Some(loser_p_idx) = self.find_peer_index(loser_peer) {
                self.peers[loser_p_idx].score.inflight_bytes =
                    self.peers[loser_p_idx].score.inflight_bytes.saturating_sub(loser_reserved);
            }

            if self
                .push_outbound(OutboundAction::SendCancel {
                    to_peer: loser_peer,
                    frame: CancelTransferFrame {
                        transfer_id: loser_tid,
                        record_digest,
                        reason: CancelReason::CompletedByFasterPeer,
                    },
                })
                .is_ok()
            {
                self.stats.cancels_sent = self.stats.cancels_sent.saturating_add(1);
            }
        }

        // Acknowledge winning peer (best-effort if outbox still has headroom).
        let _ack_queued = self
            .push_outbound(OutboundAction::SendAckNack {
                to_peer: winner_peer,
                frame: AckNackFrame {
                    transfer_id: winner_tid,
                    record_digest,
                    stripe_id: u32::try_from(num_stripes.saturating_sub(1)).unwrap_or(0),
                    echo_sent_at_us: started_at_us,
                    received_mask: u64::MAX,
                    status: AckStatus::Complete,
                },
            })
            .is_ok();

        Ok(Some(VerifiedDelivery {
            artifact,
            peer_id: winner_peer,
            transfer_id: winner_tid,
            fec_recovered_stripes,
        }))
    }
}

#[derive(Clone, Copy, Debug)]
struct ActiveResponderSend {
    active: bool,
    transfer_id: u64,
    record_digest: [u8; 32],
    cancelled: bool,
}

impl ActiveResponderSend {
    const fn empty() -> Self {
        Self { active: false, transfer_id: 0, record_digest: [0u8; 32], cancelled: false }
    }
}

/// Sans-IO peer responder helper for serving LAN cache artifacts over `IXTP01` / `BZP2P1`.
///
/// Encodes `PeerAnnounce`, `RecordHaveBloom` fragments, `RecordStatement`, `DataSlice`, and
/// GF(256) `ParitySlice` packets, and immediately halts active sends upon receiving
/// [`CancelTransferFrame`].
#[derive(Clone, Debug)]
pub struct P2pPeerResponder {
    peer_id: PeerId,
    session_id: u32,
    stripe_data_slices: u16,
    slice_len: u16,
    sends: [ActiveResponderSend; MAX_RESPONDER_SENDS],
}

impl P2pPeerResponder {
    /// Creates a new peer responder configured with stripe width `stripe_data_slices` and slice
    /// payload length `slice_len` (<= [`MAX_SLICE_DATA_BYTES`]).
    #[must_use]
    pub fn new(
        peer_id: PeerId,
        session_id: u32,
        stripe_data_slices: u16,
        slice_len: u16,
    ) -> Self {
        let clamped_k = if stripe_data_slices == 0
            || usize::from(stripe_data_slices) > MAX_STRIPE_DATA_SLICES
        {
            DEFAULT_STRIPE_DATA_SLICES
        } else {
            stripe_data_slices
        };
        let clamped_sl = if slice_len == 0 || usize::from(slice_len) > MAX_SLICE_DATA_BYTES {
            u16::try_from(MAX_SLICE_DATA_BYTES).unwrap_or(1024)
        } else {
            slice_len
        };
        Self {
            peer_id,
            session_id,
            stripe_data_slices: clamped_k,
            slice_len: clamped_sl,
            sends: [ActiveResponderSend::empty(); MAX_RESPONDER_SENDS],
        }
    }

    /// Configured peer ID.
    #[inline]
    #[must_use]
    pub const fn peer_id(&self) -> PeerId {
        self.peer_id
    }

    /// Configured `IXTP01` session ID.
    #[inline]
    #[must_use]
    pub const fn session_id(&self) -> u32 {
        self.session_id
    }

    /// Configured FEC stripe width `K`.
    #[inline]
    #[must_use]
    pub const fn stripe_data_slices(&self) -> u16 {
        self.stripe_data_slices
    }

    /// Configured slice payload length in bytes.
    #[inline]
    #[must_use]
    pub const fn slice_len(&self) -> u16 {
        self.slice_len
    }

    /// Encodes a [`PeerAnnounceFrame`] advertising this peer's capabilities and namespace.
    pub fn encode_announce(
        &self,
        namespace_hash: [u8; 32],
        advertised_records: u32,
        sent_at_us: u64,
        out: &mut [u8],
    ) -> Result<usize, WireError> {
        let frame = Frame::PeerAnnounce(PeerAnnounceFrame {
            peer_id: self.peer_id,
            subproto: BZP2P_MAGIC,
            fec_max_k: self.stripe_data_slices,
            max_slice_bytes: self.slice_len,
            advertised_records,
            namespace_hash,
            sent_at_us,
        });
        encode_frame(self.session_id, &frame, out)
    }

    /// Encodes fragment `fragment_index` (`0..bloom.fragment_count()`) of `bloom` into `out`.
    pub fn encode_bloom_fragment(
        &self,
        bloom: &RecordBloom,
        fragment_index: u8,
        out: &mut [u8],
    ) -> Result<usize, WireError> {
        let fragment_bytes = bloom.fragment(fragment_index).ok_or(WireError::InvalidFieldValue {
            field: "fragment_index",
            value: u64::from(fragment_index),
        })?;
        let frame = Frame::RecordHaveBloom(RecordHaveBloomFrame {
            peer_id: self.peer_id,
            epoch: bloom.epoch(),
            fragment_index,
            fragment_count: bloom.fragment_count(),
            hash_k: bloom.hash_k(),
            total_bloom_bytes: bloom.byte_len(),
            item_count: bloom.item_count(),
            seed: bloom.seed(),
            namespace_hash: *bloom.namespace_hash(),
            fragment_bytes,
        });
        encode_frame(self.session_id, &frame, out)
    }

    /// Registers all `(transfer_id, digest)` pairs from an inbound [`RecordWantBatchFrame`].
    pub fn register_want_batch(&mut self, batch: &RecordWantBatchFrame<'_>) -> usize {
        let mut registered = 0usize;
        for idx in 0..batch.len() {
            let Some(digest) = batch.digest(idx) else {
                break;
            };
            if self.sends.iter().any(|s| {
                s.active && s.transfer_id == batch.transfer_id && s.record_digest == digest
            }) {
                continue;
            }
            if let Some(slot_idx) = self.sends.iter().position(|s| !s.active) {
                let slot = &mut self.sends[slot_idx];
                slot.active = true;
                slot.transfer_id = batch.transfer_id;
                slot.record_digest = digest;
                slot.cancelled = false;
                registered += 1;
            }
        }
        registered
    }

    /// Releases a completed or cancelled send entry so its slot can be reused immediately.
    pub fn finish_send(&mut self, transfer_id: u64, record_digest: &[u8; 32]) {
        for slot in &mut self.sends {
            if slot.active
                && slot.transfer_id == transfer_id
                && slot.record_digest == *record_digest
            {
                slot.active = false;
                slot.cancelled = false;
                return;
            }
        }
    }

    /// Handles an inbound [`CancelTransferFrame`], immediately marking the matching send as
    /// cancelled so no further slices are transmitted. Returns `true` if an active send matched.
    pub fn on_cancel(&mut self, cancel: &CancelTransferFrame) -> bool {
        for slot in &mut self.sends {
            if slot.active
                && slot.transfer_id == cancel.transfer_id
                && slot.record_digest == cancel.record_digest
            {
                slot.cancelled = true;
                return true;
            }
        }
        false
    }

    /// Returns `true` if `(transfer_id, record_digest)` has been cancelled.
    #[must_use]
    pub fn is_cancelled(&self, transfer_id: u64, record_digest: &[u8; 32]) -> bool {
        self.sends.iter().any(|s| {
            s.active
                && s.transfer_id == transfer_id
                && s.record_digest == *record_digest
                && s.cancelled
        })
    }

    /// Encodes a [`RecordStatementFrame`] for `statement`.
    pub fn encode_record_statement(
        &self,
        transfer_id: u64,
        statement: &SignedRecordStatement,
        out: &mut [u8],
    ) -> Result<usize, WireError> {
        let frame = Frame::RecordStatement(RecordStatementFrame {
            transfer_id,
            record_digest: statement.record_digest,
            byte_len: statement.byte_len,
            publisher_key: statement.publisher_key,
            ed25519_sig: statement.ed25519_sig,
            namespace: statement.namespace_bytes(),
        });
        encode_frame(self.session_id, &frame, out)
    }

    /// Computes `(num_stripes, this_stripe_k)` for `payload_len` at `stripe_id`.
    #[must_use]
    pub fn stripe_geometry(&self, payload_len: usize, stripe_id: u32) -> Option<(usize, u16)> {
        if payload_len == 0 {
            return None;
        }
        let sl = usize::from(self.slice_len);
        let nominal_k = usize::from(self.stripe_data_slices);
        let total_slices = payload_len.div_ceil(sl);
        let num_stripes = total_slices.div_ceil(nominal_k);
        let s_idx = usize::try_from(stripe_id).ok()?;
        if s_idx >= num_stripes {
            return None;
        }
        let first_slice = s_idx * nominal_k;
        let this_k = (total_slices - first_slice).min(nominal_k);
        let this_k_u16 = u16::try_from(this_k).ok()?;
        Some((num_stripes, this_k_u16))
    }

    /// Encodes one zero-padded [`DataSliceFrame`] for `(stripe_id, slice_index)` of `payload`.
    pub fn encode_data_slice(
        &self,
        transfer_id: u64,
        record_digest: &[u8; 32],
        payload: &[u8],
        stripe_id: u32,
        slice_index: u16,
        out: &mut [u8],
    ) -> Result<usize, WireError> {
        let Some((_, this_k)) = self.stripe_geometry(payload.len(), stripe_id) else {
            return Err(WireError::InvalidFieldValue {
                field: "stripe_id",
                value: u64::from(stripe_id),
            });
        };
        if slice_index >= this_k {
            return Err(WireError::InvalidFieldValue {
                field: "slice_index",
                value: u64::from(slice_index),
            });
        }

        let sl = usize::from(self.slice_len);
        let nominal_k = usize::from(self.stripe_data_slices);
        let global_slice =
            usize::try_from(stripe_id).unwrap_or(0) * nominal_k + usize::from(slice_index);
        let start = global_slice * sl;
        let end = start.saturating_add(sl).min(payload.len());

        let mut padded = [0u8; MAX_SLICE_DATA_BYTES];
        if start < payload.len() {
            let copy_len = end - start;
            padded[..copy_len].copy_from_slice(&payload[start..end]);
        }

        let total_bytes = u32::try_from(payload.len()).map_err(|_| WireError::InvalidFieldValue {
            field: "total_bytes",
            value: u64::try_from(payload.len()).unwrap_or(u64::MAX),
        })?;

        let frame = Frame::DataSlice(DataSliceFrame {
            transfer_id,
            record_digest: *record_digest,
            stripe_id,
            slice_index,
            stripe_data_slices: this_k,
            total_bytes,
            slice_len: self.slice_len,
            data: &padded[..sl],
        });
        encode_frame(self.session_id, &frame, out)
    }

    /// Computes and encodes GF(256) parity slice `parity_index` (`0` = `P`, `1` = `Q`) for
    /// `stripe_id` of `payload` directly into `out`.
    pub fn encode_parity_slice(
        &self,
        transfer_id: u64,
        record_digest: &[u8; 32],
        payload: &[u8],
        stripe_id: u32,
        parity_index: u8,
        out: &mut [u8],
    ) -> Result<usize, WireError> {
        if usize::from(parity_index) >= PARITY_SLICE_COUNT {
            return Err(WireError::InvalidFieldValue {
                field: "parity_index",
                value: u64::from(parity_index),
            });
        }
        let Some((_, this_k)) = self.stripe_geometry(payload.len(), stripe_id) else {
            return Err(WireError::InvalidFieldValue {
                field: "stripe_id",
                value: u64::from(stripe_id),
            });
        };

        let sl = usize::from(self.slice_len);
        let nominal_k = usize::from(self.stripe_data_slices);
        let first_slice = usize::try_from(stripe_id).unwrap_or(0) * nominal_k;

        let mut p_buf = [0u8; MAX_SLICE_DATA_BYTES];
        let mut q_buf = [0u8; MAX_SLICE_DATA_BYTES];
        for local_idx in (0..usize::from(this_k)).rev() {
            let start = (first_slice + local_idx) * sl;
            let end = start.saturating_add(sl).min(payload.len());
            let present = if start < payload.len() { &payload[start..end] } else { &[] };
            let present_len = present.len();
            for ((p_b, q_b), &d_byte) in
                p_buf[..present_len].iter_mut().zip(q_buf[..present_len].iter_mut()).zip(present.iter())
            {
                *p_b ^= d_byte;
                *q_b = crate::fec::gf_mul2(*q_b) ^ d_byte;
            }
            for q_b in &mut q_buf[present_len..sl] {
                *q_b = crate::fec::gf_mul2(*q_b);
            }
        }

        let parity_slice = if parity_index == 0 { &p_buf[..sl] } else { &q_buf[..sl] };
        let frame = Frame::ParitySlice(ParitySliceFrame {
            transfer_id,
            record_digest: *record_digest,
            stripe_id,
            parity_index,
            stripe_data_slices: this_k,
            slice_len: self.slice_len,
            data: parity_slice,
        });
        encode_frame(self.session_id, &frame, out)
    }

    /// Unused helper guard: asserts responder stays strictly under MTU for Bloom fragments.
    #[inline]
    #[must_use]
    pub const fn max_bloom_fragment_bytes() -> usize {
        BLOOM_FRAGMENT_MAX_BYTES
    }
}
