//! Pure `#![blaze::sans_io]` [`ComputeCluster`] (aliased [`ClusterScheduler`]) state machine for
//! stateless QUIC Merkle-task compute shipping.
//!
//! - Zero OS sockets, zero threads, zero ambient clock (takes explicit `now_ms: u64`).
//! - Dynamic buffers use [`Vec`] with no stored allocator and panic-safe [`DropWith`]
//!   teardown over the original [`Alloc`] grant.
//! - Heterogeneous peer pool (`Local`, `LanMac { cores }`, `RemoteFleet { cores }`).
//! - Deterministic LPT (Largest-Processing-Time-First) dispatch ordered by descending
//!   `estimated_cost` with ascending `task_id` tie-breaking.
//! - Per-peer sorted Merkle known-blob filter eliminating redundant blob transfers across waves.
//! - Explicit bounded timeouts (`deadline_ms`) and speculative straggler hedging
//!   (`hedge_after_ms`) onto idle healthy peers.
//! - Zero-trust verification barrier: every [`SignedSliceResponse`] must pass
//!   [`ResponseVerifier::verify`] and per-record BLAKE3 `output_digest` verification before
//!   acceptance; offending peers are immediately quarantined and their tasks re-queued cleanly.
//! - Zero silent fallback: if all peers fail or quarantine, transitions cleanly to
//!   [`ClusterOutcome::Failed`] with a typed [`ClusterError`] naming the affected task and peer.

#![blaze::sans_io]

use core::cmp::{Ordering, Reverse};
use core::fmt;

use blaze_id::ContentId;
use blaze_own::planted::{NoPlant, Planted, Plants};
use blaze_own::cap::{BTreeMap, Heap4, Vec};
use blaze_own::{Alloc, AllocFailure, DropWith, LinearGuard, replace_linear};

use crate::protocol::{
    Digest, HaveBlobsOffer, MAX_SLICE_TASKS, MAX_SUBTREE_BLOBS, ProtocolError, ResponseVerifier,
    SignedSliceResponse, TaskResultRecord, TaskSliceRequest, TaskSpec, VerifyError, WantBlobsReply,
    WireFrame, ct_eq_32, verify_slice_response_planted,
};
use crate::unmanaged::{
    remove_shift, retain_copy, sorted_map_get, sorted_map_try_insert,
    sorted_set_contains, sorted_set_try_insert, try_push_linear,
};

// The scheduler retains results and quarantined identities across waves.
const MAX_RETAINED_TASKS: usize = 65_536;
const MAX_PEERS: usize = 4_096;

/// Planted-bug seam for deterministic simulation controls (D165).
///
/// Shipped code calls [`ComputeCluster::step`] which instantiates the seam with [`NoPlant`],
/// compiling every plant check away to `false`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ClusterPlant {
    /// Production behavior: all verification barriers enforced.
    None,
    /// Planted bug: bypasses [`ResponseVerifier::verify`] signature authentication.
    SkipSignatureVerify,
    /// Planted bug: bypasses per-record BLAKE3 `output_digest` verification.
    SkipOutputDigestVerify,
}

impl Plants for ClusterPlant {}

/// Stable identifier of a compute peer in the cluster.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct PeerId(pub u32);

impl fmt::Display for PeerId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "peer-{}", self.0)
    }
}

/// Hardware class of a compute peer.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum PeerKind {
    Local,
    LanMac { cores: u16 },
    RemoteFleet { cores: u16 },
}

impl PeerKind {
    /// Effective scheduling core count used to rank healthy peers.
    #[inline]
    pub const fn effective_cores(self) -> u16 {
        match self {
            PeerKind::Local => 1,
            PeerKind::LanMac { cores } | PeerKind::RemoteFleet { cores } => {
                if cores == 0 {
                    1
                } else {
                    cores
                }
            }
        }
    }
}

/// Registration metadata for one peer in the cluster pool.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct PeerDescriptor {
    pub peer_id: PeerId,
    pub kind: PeerKind,
    pub max_in_flight: u16,
}

/// Lifecycle state of a registered peer.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum PeerState {
    Healthy,
    Disconnected,
    Quarantined,
}

/// Bounded scheduler configuration (explicit options struct, zero ambient defaults).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ClusterConfig {
    /// Elapsed milliseconds since dispatch after which a stalled task may be speculatively hedged
    /// onto another available healthy peer.
    pub hedge_after_ms: u64,
    /// Hard per-task deadline in milliseconds from submission; exceeding it fails the cluster
    /// with [`ClusterError::DeadlineExceeded`].
    pub deadline_ms: u64,
    /// Maximum speculative hedge copies allowed concurrently for one task.
    pub max_hedges_per_task: u8,
    /// Maximum tasks packed into one slice request (clamped to [`MAX_SLICE_TASKS`]).
    pub max_slice_tasks: usize,
    /// Upper bound on digests retained in each peer's known-blob filter (at most 65,536).
    pub max_known_blobs_per_peer: usize,
}

impl ClusterConfig {
    /// Sensible default cluster limits for LAN/fleet builds.
    pub const DEFAULT: ClusterConfig = ClusterConfig {
        hedge_after_ms: 250,
        deadline_ms: 10_000,
        max_hedges_per_task: 1,
        max_slice_tasks: 64,
        max_known_blobs_per_peer: 65_536,
    };
}

/// One deterministic task together with the Merkle blob digests required to run it.
#[blaze::linear]
#[derive(Debug, PartialEq, Eq)]
pub struct TaskSubmission {
    pub spec: TaskSpec,
    pub required_blobs: Vec<Digest>,
}

impl<'a> DropWith<Alloc<'a>> for TaskSubmission {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        self.required_blobs.drop_with(cx);
    }
}

/// Input event fed into [`ComputeCluster::step`].
#[blaze::linear]
#[derive(Debug, PartialEq, Eq)]
pub enum ClusterEvent {
    /// Periodic clock advance to evaluate deadlines and straggler hedging.
    Tick,
    /// The transport reports a ready session. For remote peers, emit only after
    /// the authenticated QUIC handshake completes.
    PeerJoined(PeerDescriptor),
    /// Marks a peer disconnected and re-queues any orphaned tasks.
    PeerDisconnected { peer_id: PeerId },
    /// Submits a wave of deterministic tasks into the LPT queue.
    SubmitTasks(Vec<TaskSubmission>),
    /// Delivers a decoded wire frame received over QUIC from `peer_id`.
    FrameReceived { peer_id: PeerId, frame: WireFrame },
}

impl ClusterEvent {
    #[inline]
    #[blaze::consumes]
    fn step_into<V: ResponseVerifier, P: Planted<ClusterPlant>>(
        self,
        cluster: &mut ComputeCluster,
        now_ms: u64,
        verifier: &V,
        plant: P,
        actions: &mut Vec<ClusterAction>,
    ) -> Result<(), AllocFailure> using alloc: Alloc<'_> {
        match self {
            ClusterEvent::Tick => cluster.handle_tick(now_ms, actions),
            ClusterEvent::PeerJoined(desc) => {
                cluster.handle_peer_joined(now_ms, desc, actions)
            }
            ClusterEvent::PeerDisconnected { peer_id } => {
                cluster.handle_peer_disconnected(now_ms, peer_id, actions)
            }
            ClusterEvent::SubmitTasks(submissions) => {
                cluster.handle_submit_tasks(now_ms, submissions, actions)
            }
            ClusterEvent::FrameReceived { peer_id, frame } => {
                cluster.handle_frame_received(now_ms, peer_id, frame, verifier, plant, actions)
            }
        }
    }
}

impl<'a> DropWith<Alloc<'a>> for ClusterEvent {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        match self {
            ClusterEvent::Tick
            | ClusterEvent::PeerJoined(_)
            | ClusterEvent::PeerDisconnected { .. } => {}
            ClusterEvent::SubmitTasks(subs) => subs.drop_with_alloc_elems(cx),
            ClusterEvent::FrameReceived { peer_id: _, frame } => frame.drop_with(cx),
        }
    }
}

/// Why a peer was immediately moved to [`PeerState::Quarantined`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum QuarantineReason {
    VerifyFailed(VerifyError),
    UnexpectedTaskId { slice_id: u64, task_id: Digest },
    MissingTaskResult { slice_id: u64, task_id: Digest },
    UnexpectedBlobRequest { slice_id: u64, digest: Digest },
    UnexpectedFrame,
    NonDeterministicOutput { task_id: Digest, expected: Digest, actual: Digest },
}

impl fmt::Display for QuarantineReason {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            QuarantineReason::VerifyFailed(err) => write!(f, "verification failed: {err}"),
            QuarantineReason::UnexpectedTaskId { slice_id, task_id } => {
                write!(
                    f,
                    "slice {slice_id} returned unrequested task {}",
                    ContentId(*task_id)
                )
            }
            QuarantineReason::MissingTaskResult { slice_id, task_id } => {
                write!(
                    f,
                    "slice {slice_id} omitted required task {}",
                    ContentId(*task_id)
                )
            }
            QuarantineReason::UnexpectedBlobRequest { slice_id, digest } => {
                write!(
                    f,
                    "slice {slice_id} requested unoffered blob {}",
                    ContentId(*digest)
                )
            }
            QuarantineReason::UnexpectedFrame => {
                f.write_str("peer sent a coordinator-only or out-of-phase wire frame")
            }
            QuarantineReason::NonDeterministicOutput { task_id, expected, actual } => {
                write!(
                    f,
                    "task {} produced non-deterministic output: expected {}, got {}",
                    ContentId(*task_id),
                    ContentId(*expected),
                    ContentId(*actual)
                )
            }
        }
    }
}

/// Outbound command emitted by [`ComputeCluster::step`] for the thin QUIC/CAS I/O driver.
#[blaze::linear]
#[derive(Debug, PartialEq, Eq)]
pub enum ClusterAction {
    /// Transmit a canonical [`WireFrame`] to `peer_id`.
    SendFrame { peer_id: PeerId, frame: WireFrame },
    /// Read blob `digest` from the local CAS and stream a [`crate::BlobChunk`] to `peer_id`.
    ShipBlob { peer_id: PeerId, slice_id: u64, digest: Digest },
    /// Cancel a redundant hedged slice on `peer_id` after another peer completed the task.
    CancelSlice { peer_id: PeerId, slice_id: u64 },
    /// Quarantine `peer_id` and drop its QUIC session due to protocol/verification failure.
    QuarantinePeer { peer_id: PeerId, reason: QuarantineReason },
    /// Record a verified task completion.
    TaskCompleted { task_id: Digest, peer_id: PeerId, output_digest: Digest },
    /// All submitted tasks have completed and passed zero-trust verification.
    ClusterCompleted,
    /// Cluster reached an unrecoverable failure state without silent fallback.
    ClusterFailed(ClusterError),
}

impl<'a> DropWith<Alloc<'a>> for ClusterAction {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        match self {
            ClusterAction::SendFrame { peer_id: _, frame } => frame.drop_with(cx),
            ClusterAction::ShipBlob { .. }
            | ClusterAction::CancelSlice { .. }
            | ClusterAction::QuarantinePeer { .. }
            | ClusterAction::TaskCompleted { .. }
            | ClusterAction::ClusterCompleted
            | ClusterAction::ClusterFailed(_) => {}
        }
    }
}

/// Typed terminal cluster error naming the offending task and peer.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ClusterError {
    DeadlineExceeded {
        task_id: Digest,
        peer_id: Option<PeerId>,
        elapsed_ms: u64,
        deadline_ms: u64,
    },
    AllPeersFailed {
        task_id: Digest,
        last_peer: Option<PeerId>,
        quarantined_peers: usize,
        disconnected_peers: usize,
    },
    TooManyTasks {
        count: usize,
        limit: usize,
    },
    TooManyBlobs {
        task_id: Digest,
        count: usize,
        limit: usize,
    },
    DuplicateTaskId {
        task_id: Digest,
    },
}

impl fmt::Display for ClusterError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ClusterError::DeadlineExceeded { task_id, peer_id, elapsed_ms, deadline_ms } => {
                match peer_id {
                    Some(peer) => write!(
                        f,
                        "task {} on {peer} exceeded deadline ({elapsed_ms} ms >= {deadline_ms} ms)",
                        ContentId(*task_id)
                    ),
                    None => write!(
                        f,
                        "unassigned task {} exceeded deadline ({elapsed_ms} ms >= {deadline_ms} ms)",
                        ContentId(*task_id)
                    ),
                }
            }
            ClusterError::AllPeersFailed {
                task_id,
                last_peer,
                quarantined_peers,
                disconnected_peers,
            } => match last_peer {
                Some(peer) => write!(
                    f,
                    "all peers failed for task {} (last peer: {peer}, quarantined: {quarantined_peers}, disconnected: {disconnected_peers})",
                    ContentId(*task_id)
                ),
                None => write!(
                    f,
                    "all peers failed for task {} (quarantined: {quarantined_peers}, disconnected: {disconnected_peers})",
                    ContentId(*task_id)
                ),
            },
            ClusterError::TooManyTasks { count, limit } => {
                write!(f, "submitted task batch of {count} exceeds limit {limit}")
            }
            ClusterError::TooManyBlobs { task_id, count, limit } => {
                write!(
                    f,
                    "task {} declares {count} required blobs, exceeding limit {limit}",
                    ContentId(*task_id)
                )
            }
            ClusterError::DuplicateTaskId { task_id } => {
                write!(f, "duplicate task submission {}", ContentId(*task_id))
            }
        }
    }
}

impl core::error::Error for ClusterError {}

/// High-level cluster execution outcome.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ClusterOutcome {
    Running,
    Completed,
    Failed(ClusterError),
}

/// Deterministic observability counters maintained by [`ComputeCluster`].
#[derive(Clone, Copy, PartialEq, Eq, Default, Debug)]
pub struct ClusterStats {
    pub slices_dispatched: u64,
    pub tasks_completed: u64,
    pub hedges_triggered: u64,
    pub peers_quarantined: u64,
    pub blobs_offered: u64,
    pub blobs_shipped: u64,
    pub blobs_dedup_saved: u64,
}

#[blaze::linear]
struct PeerSlot {
    desc: PeerDescriptor,
    state: PeerState,
    in_flight: usize,
    /// Strictly sorted deduplicated digest filter (zero stored allocator).
    known_blobs: Vec<Digest>,
    quarantine_reason: Option<QuarantineReason>,
}

impl<'a> DropWith<Alloc<'a>> for PeerSlot {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        self.known_blobs.drop_with(cx);
    }
}

#[blaze::linear]
struct TaskSlot {
    spec: TaskSpec,
    required_blobs: Vec<Digest>,
    submitted_at_ms: u64,
    completed: Option<TaskResultRecord>,
    last_peer: Option<PeerId>,
    active_slices: Vec<u64>,
}

impl<'a> DropWith<Alloc<'a>> for TaskSlot {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        let TaskSlot { required_blobs, completed, active_slices, .. } = self;
        let _g_slices = LinearGuard::new(active_slices, |v| v.drop_with(cx));
        let _g_blobs = LinearGuard::new(required_blobs, |v| v.drop_with(cx));
        completed.drop_with(cx);
    }
}

#[blaze::linear]
enum SlicePhase {
    AwaitingWantBlobs { offered_digests: Vec<Digest> },
    Running,
}

impl SlicePhase {
    #[inline]
    #[blaze::consumes]
    fn into_offered(self) -> Option<Vec<Digest>> {
        match self {
            SlicePhase::AwaitingWantBlobs { offered_digests } => Some(offered_digests),
            SlicePhase::Running => None,
        }
    }
}

impl<'a> DropWith<Alloc<'a>> for SlicePhase {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        match self {
            SlicePhase::AwaitingWantBlobs { offered_digests } => offered_digests.drop_with(cx),
            SlicePhase::Running => {}
        }
    }
}

#[blaze::linear]
struct ActiveSlice {
    slice_id: u64,
    peer_id: PeerId,
    task_indices: Vec<usize>,
    dispatched_at_ms: u64,
    phase: SlicePhase,
}

impl<'a> DropWith<Alloc<'a>> for ActiveSlice {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        let ActiveSlice { task_indices, phase, .. } = self;
        let _g_tasks = LinearGuard::new(task_indices, |v| v.drop_with(cx));
        phase.drop_with(cx);
    }
}

/// Pure sans-IO, allocator-free Merkle-task compute cluster scheduler.
#[blaze::linear]
pub struct ComputeCluster {
    config: ClusterConfig,
    outcome: ClusterOutcome,
    next_slice_id: u64,
    peers: Vec<PeerSlot>,
    /// Strictly sorted `(PeerId, peer_slot_index)` lookup table.
    peer_index: Vec<(PeerId, usize)>,
    tasks: Vec<TaskSlot>,
    first_unfinished: usize,
    pending: Heap4<(Reverse<u64>, Digest, usize)>,
    task_index: BTreeMap<Digest, usize>,
    slices: Vec<ActiveSlice>,
    slice_positions: BTreeMap<u64, usize>,
    undelivered: Vec<ClusterAction>,
    completed_count: usize,
    stats: ClusterStats,
}

/// Alias for [`ComputeCluster`].
pub type ClusterScheduler = ComputeCluster;

impl<'a> DropWith<Alloc<'a>> for ComputeCluster {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        let ComputeCluster {
            peers, peer_index, tasks, task_index, slices, slice_positions, pending, undelivered, ..
        } = self;
        let _g_actions = LinearGuard::new(undelivered, |v| v.drop_with_alloc_elems(cx));
        let _g_positions = LinearGuard::new(slice_positions, |v| v.drop_with(cx));
        let _g_pending = LinearGuard::new(pending, |v| v.drop_with(cx));
        let _g_slices = LinearGuard::new(slices, |v| v.drop_with_alloc_elems(cx));
        let _g_task_index = LinearGuard::new(task_index, |v| v.drop_with(cx));
        let _g_tasks = LinearGuard::new(tasks, |v| v.drop_with_alloc_elems(cx));
        let _g_peer_index = LinearGuard::new(peer_index, |v| v.drop_with(cx));
        peers.drop_with_alloc_elems(cx);
    }
}

impl ComputeCluster {
    /// Creates a new sans-IO [`ComputeCluster`] with explicit `config` and zero allocations.
    pub const fn new(config: ClusterConfig) -> ComputeCluster {
        let clamped_slice = if config.max_slice_tasks == 0 {
            1
        } else if config.max_slice_tasks > MAX_SLICE_TASKS {
            MAX_SLICE_TASKS
        } else {
            config.max_slice_tasks
        };
        let filter_limit = ClusterConfig::DEFAULT.max_known_blobs_per_peer;
        let normalized = ClusterConfig {
            max_slice_tasks: clamped_slice,
            max_known_blobs_per_peer: if config.max_known_blobs_per_peer > filter_limit {
                filter_limit
            } else {
                config.max_known_blobs_per_peer
            },
            ..config
        };
        ComputeCluster {
            config: normalized,
            outcome: ClusterOutcome::Running,
            next_slice_id: 1,
            peers: Vec::<PeerSlot>::new(),
            peer_index: Vec::<(PeerId, usize)>::new(),
            tasks: Vec::<TaskSlot>::new(),
            first_unfinished: 0,
            pending: Heap4::new(),
            task_index: BTreeMap::new(),
            slices: Vec::<ActiveSlice>::new(),
            slice_positions: BTreeMap::new(),
            undelivered: Vec::new(),
            completed_count: 0,
            stats: ClusterStats {
                slices_dispatched: 0,
                tasks_completed: 0,
                hedges_triggered: 0,
                peers_quarantined: 0,
                blobs_offered: 0,
                blobs_shipped: 0,
                blobs_dedup_saved: 0,
            },
        }
    }

    /// Returns the normalized cluster configuration.
    #[inline]
    pub const fn config(&self) -> ClusterConfig {
        self.config
    }

    /// Returns the cluster's current outcome (`Running`, `Completed`, or `Failed`).
    #[inline]
    pub const fn outcome(&self) -> ClusterOutcome {
        self.outcome
    }

    /// Returns deterministic scheduling and deduplication statistics.
    #[inline]
    pub const fn stats(&self) -> ClusterStats {
        self.stats
    }

    /// Returns the current state of `peer_id`, if registered.
    pub fn peer_state(&self, peer_id: PeerId) -> Option<PeerState> {
        let &idx = sorted_map_get(self.peer_index.as_slice(), &peer_id)?;
        self.peers.get(idx).map(|peer| peer.state)
    }

    /// Returns the quarantine reason for `peer_id`, if it was quarantined.
    pub fn peer_quarantine_reason(&self, peer_id: PeerId) -> Option<QuarantineReason> {
        let &idx = sorted_map_get(self.peer_index.as_slice(), &peer_id)?;
        self.peers.get(idx).and_then(|peer| peer.quarantine_reason)
    }

    /// Returns `true` if `peer_id`'s known-blob filter currently records `digest`.
    pub fn peer_knows_blob(&self, peer_id: PeerId, digest: &Digest) -> bool {
        let Some(&idx) = sorted_map_get(self.peer_index.as_slice(), &peer_id) else {
            return false;
        };
        self.peers
            .get(idx)
            .is_some_and(|peer| sorted_set_contains(peer.known_blobs.as_slice(), digest))
    }

    /// Returns the verified [`TaskResultRecord`] for `task_id` once completed.
    pub fn completed_result(&self, task_id: &Digest) -> Option<&TaskResultRecord> {
        let &idx = self.task_index.get(task_id)?;
        self.tasks.get(idx).and_then(|task| task.completed.as_ref())
    }

    /// Returns `(completed_tasks, total_submitted_tasks)`.
    #[inline]
    pub fn progress(&self) -> (usize, usize) {
        (self.completed_count, self.tasks.len())
    }

    /// Advances the state machine by one event at explicit monotonic time `now_ms`.
    /// The cluster retains up to 4,096 peer identities and 65,536 tasks across waves.
    /// An allocation error consumes the event. Send a Tick before further input to
    /// collect already committed actions and resume dispatch of queued tasks.
    pub fn step<V: ResponseVerifier>(
        &mut self,
        now_ms: u64,
        event: ClusterEvent,
        verifier: &V,
    ) -> Result<Vec<ClusterAction>, AllocFailure> using alloc: Alloc<'_> {
        self.step_planted(now_ms, event, verifier, NoPlant)
    }

    /// Advances the state machine through the D165 planted-bug seam (for DST controls).
    pub fn step_planted<V: ResponseVerifier, P: Planted<ClusterPlant>>(
        &mut self,
        now_ms: u64,
        event: ClusterEvent,
        verifier: &V,
        plant: P,
    ) -> Result<Vec<ClusterAction>, AllocFailure> using alloc: Alloc<'_> {
        if matches!(self.outcome, ClusterOutcome::Failed(_)) {
            event.drop_with(alloc);
            return Ok(Vec::<ClusterAction>::new());
        }

        let queued = replace_linear(&mut self.undelivered, Vec::new());
        let queued_len = queued.len();
        let mut actions = LinearGuard::new(queued, |v| v.drop_with_alloc_elems(alloc));
        if let Err(err) = self.advance(now_ms, event, verifier, plant, &mut actions) {
            // A later allocation can fail after an earlier slice was published.
            // Its actions still belong to the cluster until returned to the driver.
            replace_linear(&mut self.undelivered, LinearGuard::dismiss(actions))
                .drop_with_alloc_elems(alloc);
            return Err(err);
        }
        // The next event may disconnect a peer, retire a slice or fail the
        // cluster before previously committed sends have reached the driver.
        if queued_len != 0 {
            let mut kept = 0usize;
            for read in 0..actions.len() {
                if read >= queued_len || actions.get(read).is_some_and(|a| self.action_still_live(a)) {
                    if kept != read {
                        actions.swap(kept, read);
                    }
                    kept = kept.saturating_add(1);
                }
            }
            for _ in kept..actions.len() {
                if let Some(stale) = actions.pop() {
                    stale.drop_with(alloc);
                }
            }
        }
        Ok(LinearGuard::dismiss(actions))
    }

    fn action_still_live(&self, action: &ClusterAction) -> bool {
        let (peer, id) = match action {
            ClusterAction::SendFrame { peer_id, frame } => match frame {
                WireFrame::HaveBlobsOffer(offer) => (*peer_id, offer.slice_id),
                WireFrame::TaskSliceRequest(req) => (*peer_id, req.slice_id),
                WireFrame::BlobChunk(_) | WireFrame::WantBlobsReply(_)
                | WireFrame::SignedSliceResponse(_) => return false,
            },
            ClusterAction::ShipBlob { peer_id, slice_id, .. } => (*peer_id, *slice_id),
            ClusterAction::CancelSlice { .. } | ClusterAction::QuarantinePeer { .. }
            | ClusterAction::TaskCompleted { .. } | ClusterAction::ClusterCompleted
            | ClusterAction::ClusterFailed(_) => return true,
        };
        self.outcome == ClusterOutcome::Running
            && self.peer_state(peer) == Some(PeerState::Healthy)
            && self.slice_position(id).and_then(|pos| self.slices.get(pos)).is_some_and(|slice| {
                slice.peer_id == peer && match &slice.phase {
                    SlicePhase::AwaitingWantBlobs { .. } => matches!(action,
                        ClusterAction::SendFrame { frame: WireFrame::HaveBlobsOffer(_), .. }),
                    SlicePhase::Running => matches!(action,
                        ClusterAction::SendFrame { frame: WireFrame::TaskSliceRequest(_), .. }
                        | ClusterAction::ShipBlob { .. }),
                }
            })
    }

    fn advance<V: ResponseVerifier, P: Planted<ClusterPlant>>(
        &mut self,
        now_ms: u64,
        event: ClusterEvent,
        verifier: &V,
        plant: P,
        actions: &mut Vec<ClusterAction>,
    ) -> Result<(), AllocFailure> using alloc: Alloc<'_> {
        // Submission order is monotone, so only the oldest unfinished task can
        // expire first. Check before every event, including a late valid response.
        while let Some(task) = self.tasks.get(self.first_unfinished) {
            if task.completed.is_none() {
                let elapsed_ms = now_ms.saturating_sub(task.submitted_at_ms);
                if elapsed_ms >= self.config.deadline_ms {
                    let err = ClusterError::DeadlineExceeded {
                        task_id: task.spec.task_id,
                        peer_id: task.last_peer,
                        elapsed_ms,
                        deadline_ms: self.config.deadline_ms,
                    };
                    event.drop_with(alloc);
                    return self.fail_cluster(err, actions);
                }
                break;
            }
            self.first_unfinished = self.first_unfinished.saturating_add(1);
        }
        event.step_into(self, now_ms, verifier, plant, actions)
    }

    fn handle_peer_joined(
        &mut self,
        now_ms: u64,
        desc: PeerDescriptor,
        actions: &mut Vec<ClusterAction>,
    ) -> Result<(), AllocFailure> using alloc: Alloc<'_> {
        let effective_max = if desc.max_in_flight == 0 { 1 } else { desc.max_in_flight };
        let normalized_desc = PeerDescriptor { max_in_flight: effective_max, ..desc };

        if let Some(&existing_idx) =
            sorted_map_get(self.peer_index.as_slice(), &normalized_desc.peer_id)
        {
            if let Some(slot) = self.peers.get_mut_at(existing_idx) {
                if slot.state == PeerState::Disconnected {
                    slot.desc = normalized_desc;
                    slot.state = PeerState::Healthy;
                    slot.in_flight = 0;
                    slot.known_blobs.clear();
                }
            }
        } else {
            let slot_idx = self.peers.len();
            if slot_idx >= MAX_PEERS {
                return Err(AllocFailure::CapacityOverflow {
                    what: "compute peer registry", len: slot_idx, additional: 1,
                });
            }
            let slot = PeerSlot {
                desc: normalized_desc,
                state: PeerState::Healthy,
                in_flight: 0,
                known_blobs: Vec::<Digest>::new(),
                quarantine_reason: None,
            };
            try_push_linear(&mut self.peers, slot)?;
            if let Err(refused) =
                sorted_map_try_insert(&mut self.peer_index, normalized_desc.peer_id, slot_idx)
            {
                if let Some(popped) = self.peers.pop() {
                    popped.drop_with(alloc);
                }
                return Err(refused.why);
            }
        }

        if self.outcome == ClusterOutcome::Running {
            self.dispatch_pending(now_ms, actions)?;
        }
        Ok(())
    }

    fn handle_peer_disconnected(
        &mut self,
        now_ms: u64,
        peer_id: PeerId,
        actions: &mut Vec<ClusterAction>,
    ) -> Result<(), AllocFailure> using alloc: Alloc<'_> {
        let Some(&peer_idx) = sorted_map_get(self.peer_index.as_slice(), &peer_id) else {
            return Ok(());
        };
        let Some(peer) = self.peers.get_mut_at(peer_idx) else {
            return Ok(());
        };
        if peer.state != PeerState::Healthy {
            return Ok(());
        }
        peer.state = PeerState::Disconnected;
        peer.known_blobs.clear();
        peer.in_flight = 0;

        self.evict_peer_slices(peer_id);

        if self.check_all_peers_failed(Some(peer_id), actions)? {
            return Ok(());
        }
        self.dispatch_pending(now_ms, actions)?;
        Ok(())
    }

    fn handle_submit_tasks(
        &mut self,
        now_ms: u64,
        mut submissions: Vec<TaskSubmission>,
        actions: &mut Vec<ClusterAction>,
    ) -> Result<(), AllocFailure> using alloc: Alloc<'_> {
        if submissions.is_empty() {
            submissions.drop_with_alloc_elems(alloc);
            return Ok(());
        }
        if submissions.len() > MAX_SLICE_TASKS {
            let count = submissions.len();
            submissions.drop_with_alloc_elems(alloc);
            return self.fail_cluster(
                ClusterError::TooManyTasks { count, limit: MAX_SLICE_TASKS },
                actions,
            );
        }

        let total = self.tasks.len().saturating_add(submissions.len());
        if total > MAX_RETAINED_TASKS {
            submissions.drop_with_alloc_elems(alloc);
            return self.fail_cluster(
                ClusterError::TooManyTasks { count: total, limit: MAX_RETAINED_TASKS },
                actions,
            );
        }

        // Reverse so `pop()` visits submissions in canonical FIFO order while LinearGuard guarantees
        // remaining submissions are torn down on any early error.
        submissions.reverse();
        let mut sub_guard = LinearGuard::new(submissions, |v| v.drop_with_alloc_elems(alloc));

        let mut ids = LinearGuard::new(Vec::<(Digest, usize)>::new(), |v| v.drop_with(alloc));
        ids.try_reserve(sub_guard.len())?;
        for (pos, sub) in sub_guard.iter().rev().enumerate() {
            let task_id = sub.spec.task_id;
            let count = sub.required_blobs.len();
            if count > MAX_SUBTREE_BLOBS {
                return self.fail_cluster(
                    ClusterError::TooManyBlobs { task_id, count, limit: MAX_SUBTREE_BLOBS },
                    actions,
                );
            }
            if self.task_index.get(&task_id).is_some() {
                return self.fail_cluster(ClusterError::DuplicateTaskId { task_id }, actions);
            }
            let index = self.tasks.len().checked_add(pos).ok_or(AllocFailure::CapacityOverflow {
                what: "compute task index", len: self.tasks.len(), additional: pos,
            })?;
            ids.try_push((task_id, index)).map_err(|refused| refused.why)?;
        }
        ids.sort_unstable();
        let mut previous = None;
        for &(task_id, _) in ids.as_slice() {
            if previous.replace(task_id) == Some(task_id) {
                return self.fail_cluster(ClusterError::DuplicateTaskId { task_id }, actions);
            }
        }

        // Stage the whole batch before publishing any task. Reserve enough heap
        // space to requeue every outstanding slice on disconnect without growing.
        self.tasks.try_reserve(sub_guard.len())?;
        self.pending.try_reserve(total.saturating_sub(self.pending.len()))?;
        let mut staged = LinearGuard::new(Vec::<TaskSlot>::new(), |v| v.drop_with_alloc_elems(alloc));
        staged.try_reserve(sub_guard.len())?;
        while let Some(sub) = sub_guard.pop() {
            let TaskSubmission { spec, required_blobs } = sub;
            let mut blobs = LinearGuard::new(required_blobs, |v| v.drop_with(alloc));
            // Mark first occurrences by sorting (digest, position), then restore wire order.
            // Reuse the submission buffer and avoid shifting a sorted set on every insert.
            if blobs.len() > 1 {
                let indexed = Vec::try_with_capacity(blobs.len())?;
                let mut indexed = LinearGuard::new(indexed, |v| v.drop_with(alloc));
                for (pos, &digest) in blobs.iter().enumerate() {
                    indexed.try_push((digest, pos)).map_err(|refused| refused.why)?;
                }
                indexed.sort_unstable();
                let mut last = None;
                retain_copy(&mut indexed, |&(digest, _)| last.replace(digest) != Some(digest));
                indexed.sort_unstable_by_key(|&(_, pos)| pos);
                blobs.truncate(indexed.len());
                for (dest, &(digest, _)) in blobs.iter_mut().zip(indexed.iter()) {
                    *dest = digest;
                }
            }

            staged.push(TaskSlot {
                spec,
                required_blobs: LinearGuard::dismiss(blobs),
                submitted_at_ms: now_ms,
                completed: None,
                last_peer: None,
                active_slices: Vec::<u64>::new(),
            });
        }
        // All IDs are distinct and absent from the old index. Roll back only
        // this batch if a tree node allocation fails before publication.
        for &(task_id, index) in ids.as_slice() {
            if let Err(refused) = self.task_index.try_insert(task_id, index) {
                for &(prior_id, _) in ids.as_slice() {
                    if prior_id == task_id {
                        break;
                    }
                    let _removed = self.task_index.remove(&prior_id);
                }
                return Err(refused.why);
            }
        }
        self.outcome = ClusterOutcome::Running;
        staged.reverse();
        while let Some(task) = staged.pop() {
            self.pending.push((Reverse(task.spec.estimated_cost), task.spec.task_id, self.tasks.len()));
            self.tasks.push(task);
        }

        if self.config.deadline_ms == 0 {
            if let Some(task) = self.tasks.get(self.first_unfinished) {
                return self.fail_cluster(
                    ClusterError::DeadlineExceeded {
                        task_id: task.spec.task_id, peer_id: None, elapsed_ms: 0, deadline_ms: 0,
                    },
                    actions,
                );
            }
        }

        if !self.peers.is_empty() && self.check_all_peers_failed(None, actions)? {
            return Ok(());
        }
        self.dispatch_pending(now_ms, actions)?;
        Ok(())
    }

    fn handle_tick(
        &mut self,
        now_ms: u64,
        actions: &mut Vec<ClusterAction>,
    ) -> Result<(), AllocFailure> using alloc: Alloc<'_> {
        if self.outcome != ClusterOutcome::Running {
            return Ok(());
        }

        // Dispatch queued tasks before considering speculative copies.
        self.dispatch_pending(now_ms, actions)?;

        // Speculatively hedge stragglers past `hedge_after_ms` onto other available peers.
        let max_attempts = 1usize.saturating_add(usize::from(self.config.max_hedges_per_task));
        let mut stragglers =
            LinearGuard::new(Vec::<usize>::new(), |v: Vec<usize>| {
                v.drop_with(alloc);
            });

        for (task_idx, task) in self.tasks.as_slice().iter().enumerate().skip(self.first_unfinished) {
            if task.completed.is_none()
                && !task.active_slices.is_empty()
                && task.active_slices.len() < max_attempts
                && self.all_task_slices_stalled(task, now_ms)
            {
                stragglers.try_push(task_idx).map_err(|refused| refused.why)?;
            }
        }

        self.sort_task_indices_lpt(&mut stragglers);

        for &candidate_idx in stragglers.as_slice() {
            if let Some(peer_idx) = self.select_best_peer_for_task(candidate_idx) {
                self.dispatch_task_to_peer(now_ms, candidate_idx, peer_idx, true, actions)?;
            }
        }

        Ok(())
    }

    fn slice_position(&self, slice_id: u64) -> Option<usize> {
        self.slice_positions.get(&slice_id).copied()
    }

    // Slice order is private. Fill the hole with the tail and update only that
    // entry, so retiring a wave never repeatedly shifts its surviving suffix.
    fn retire_slice(&mut self, pos: usize) -> Option<ActiveSlice> using alloc: Alloc<'_> {
        let slice_id = self.slices.get(pos)?.slice_id;
        let tail = self.slices.len().checked_sub(1)?;
        if pos != tail {
            let moved_id = self.slices.get(tail)?.slice_id;
            let moved_pos = self.slice_positions.get_mut(&moved_id)?;
            self.slices.swap(pos, tail);
            *moved_pos = pos;
        }
        let _retired = self.slice_positions.remove(&slice_id);
        remove_shift(&mut self.slices, tail)
    }

    fn all_task_slices_stalled(&self, task: &TaskSlot, now_ms: u64) -> bool {
        for &slice_id in task.active_slices.as_slice() {
            let Some(slice) = self.slice_position(slice_id).and_then(|pos| self.slices.get(pos)) else {
                return false;
            };
            if now_ms.saturating_sub(slice.dispatched_at_ms) < self.config.hedge_after_ms {
                return false;
            }
        }
        true
    }

    fn handle_frame_received<V: ResponseVerifier, P: Planted<ClusterPlant>>(
        &mut self,
        now_ms: u64,
        peer_id: PeerId,
        frame: WireFrame,
        verifier: &V,
        plant: P,
        actions: &mut Vec<ClusterAction>,
    ) -> Result<(), AllocFailure> using alloc: Alloc<'_> {
        if self.outcome != ClusterOutcome::Running {
            frame.drop_with(alloc);
            return Ok(());
        }

        let Some(&peer_idx) = sorted_map_get(self.peer_index.as_slice(), &peer_id) else {
            frame.drop_with(alloc);
            return Ok(());
        };
        let is_healthy = self
            .peers
            .get(peer_idx)
            .is_some_and(|peer| peer.state == PeerState::Healthy);
        if !is_healthy {
            frame.drop_with(alloc);
            return Ok(());
        }

        match frame {
            WireFrame::WantBlobsReply(reply) => {
                self.handle_want_blobs_reply(now_ms, peer_idx, peer_id, reply, actions)
            }
            WireFrame::SignedSliceResponse(resp) => self.handle_signed_slice_response(
                now_ms, peer_idx, peer_id, resp, verifier, plant, actions,
            ),
            WireFrame::HaveBlobsOffer(_)
            | WireFrame::BlobChunk(_)
            | WireFrame::TaskSliceRequest(_) => {
                frame.drop_with(alloc);
                self.quarantine_peer(now_ms, peer_idx, QuarantineReason::UnexpectedFrame, actions)
            }
        }
    }

    fn handle_want_blobs_reply(
        &mut self,
        now_ms: u64,
        peer_idx: usize,
        peer_id: PeerId,
        reply: WantBlobsReply,
        actions: &mut Vec<ClusterAction>,
    ) -> Result<(), AllocFailure> using alloc: Alloc<'_> {
        let mut reply_guard = LinearGuard::new(reply, |r| r.drop_with(alloc));

        let reply_slice_id = reply_guard.slice_id;
        let Some(slice_pos) = self.slice_position(reply_slice_id) else {
            // A cancelled slice can still have a reply in transit.
            if reply_slice_id != 0 && reply_slice_id < self.next_slice_id {
                return Ok(());
            }
            return self.quarantine_peer(now_ms, peer_idx, QuarantineReason::UnexpectedFrame, actions);
        };
        let Some(slice) = self.slices.get(slice_pos) else {
            return Ok(());
        };
        let SlicePhase::AwaitingWantBlobs { offered_digests } = &slice.phase else {
            return self.quarantine_peer(now_ms, peer_idx, QuarantineReason::UnexpectedFrame, actions);
        };
        if slice.peer_id != peer_id || reply_guard.missing_digests.len() > MAX_SUBTREE_BLOBS {
            return self.quarantine_peer(now_ms, peer_idx, QuarantineReason::UnexpectedFrame, actions);
        }

        // Preserve offer order for shipping and reply order for reporting the first bad digest.
        let mut offered_set = LinearGuard::new(offered_digests.try_clone_in()?, |v| v.drop_with(alloc));
        offered_set.sort_unstable();
        for &digest in reply_guard.missing_digests.as_slice() {
            if !sorted_set_contains(offered_set.as_slice(), &digest) {
                return self.quarantine_peer(
                    now_ms,
                    peer_idx,
                    QuarantineReason::UnexpectedBlobRequest {
                        slice_id: reply_guard.slice_id,
                        digest,
                    },
                    actions,
                );
            }
        }
        drop(offered_set);
        reply_guard.missing_digests.sort_unstable();

        let mut previous = None;
        for &digest in reply_guard.missing_digests.as_slice() {
            if previous.replace(digest) == Some(digest) {
                return self.quarantine_peer(
                    now_ms, peer_idx, QuarantineReason::UnexpectedBlobRequest {
                        slice_id: reply_slice_id, digest,
                    }, actions,
                );
            }
        }

        // Finish all fallible allocations before starting the task or recording
        // any shipped blob. At most one command per offered digest plus the request.
        let mut req_tasks = LinearGuard::new(Vec::<TaskSpec>::new(), |v| v.drop_with(alloc));
        for &task_idx in slice.task_indices.as_slice() {
            if let Some(task) = self.tasks.get(task_idx) {
                req_tasks.try_push(task.spec).map_err(|refused| refused.why)?;
            }
        }
        let action_count = offered_digests.len().checked_add(1).ok_or(
            AllocFailure::CapacityOverflow {
                what: "compute blob actions", len: offered_digests.len(), additional: 1,
            },
        )?;
        actions.try_reserve(action_count)?;
        let max_known = self.config.max_known_blobs_per_peer;
        let Some(peer) = self.peers.get_mut_at(peer_idx) else {
            return Ok(());
        };
        let known = peer.known_blobs.len();
        peer.known_blobs.try_reserve(max_known.saturating_sub(known).min(offered_digests.len()))?;
        let Some(slice) = self.slices.get_mut_at(slice_pos) else {
            return Ok(());
        };
        let Some(offered) = replace_linear(&mut slice.phase, SlicePhase::Running).into_offered() else {
            return Ok(());
        };
        let offered_guard = LinearGuard::new(offered, |v| v.drop_with(alloc));
        // The offer was deduplicated at submission. Search just the sorted prefix
        // and sort once after appending instead of shifting on every insertion.
        for &digest in offered_guard.as_slice() {
            let needs_ship = sorted_set_contains(reply_guard.missing_digests.as_slice(), &digest);
            let already_known = peer.known_blobs.as_slice().get(..known)
                .is_some_and(|prefix| sorted_set_contains(prefix, &digest));

            if needs_ship && !already_known {
                actions.push(ClusterAction::ShipBlob { peer_id, slice_id: reply_slice_id, digest });
                self.stats.blobs_shipped = self.stats.blobs_shipped.saturating_add(1);
            } else {
                self.stats.blobs_dedup_saved = self.stats.blobs_dedup_saved.saturating_add(1);
            }

            if !already_known && peer.known_blobs.len() < max_known {
                peer.known_blobs.push(digest);
            }
        }
        if peer.known_blobs.len() > known {
            peer.known_blobs.sort_unstable();
        }
        actions.push(ClusterAction::SendFrame {
            peer_id,
            frame: WireFrame::TaskSliceRequest(TaskSliceRequest {
                slice_id: reply_slice_id,
                tasks: LinearGuard::dismiss(req_tasks),
            }),
        });

        Ok(())
    }

    fn handle_signed_slice_response<
        V: ResponseVerifier,
        P: Planted<ClusterPlant>,
    >(
        &mut self,
        now_ms: u64,
        peer_idx: usize,
        peer_id: PeerId,
        resp: SignedSliceResponse,
        verifier: &V,
        plant: P,
        actions: &mut Vec<ClusterAction>,
    ) -> Result<(), AllocFailure> using alloc: Alloc<'_> {
        let slice_id = resp.slice_id;
        let Some(slice_pos) = self.slice_position(slice_id) else {
            resp.drop_with(alloc);
            if slice_id != 0 && slice_id < self.next_slice_id {
                return Ok(());
            }
            return self.quarantine_peer(now_ms, peer_idx, QuarantineReason::UnexpectedFrame, actions);
        };
        if !self.slices.get(slice_pos).is_some_and(|slice| {
            slice.peer_id == peer_id && matches!(&slice.phase, SlicePhase::Running)
        }) {
            resp.drop_with(alloc);
            return self.quarantine_peer(now_ms, peer_idx, QuarantineReason::UnexpectedFrame, actions);
        }

        // Zero-trust verification barrier (signature + BLAKE3 output_digest on every record).
        let verified = match verify_slice_response_planted(resp, verifier, plant) {
            Ok(verified) => LinearGuard::new(verified, |v| v.drop_with(alloc)),
            Err(VerifyError::MalformedResponse(ProtocolError::AllocFailed(err))) => return Err(err),
            Err(verify_err @ (VerifyError::UnknownWorkerKey { .. }
            | VerifyError::InvalidSignature { .. }
            | VerifyError::OutputDigestMismatch { .. }
            | VerifyError::MalformedResponse(
                ProtocolError::BadMagic { .. }
                | ProtocolError::UnknownFrameTag { .. }
                | ProtocolError::UnknownTaskKind { .. }
                | ProtocolError::Truncated { .. }
                | ProtocolError::TrailingBytes { .. }
                | ProtocolError::FrameTooLarge { .. }
                | ProtocolError::TooManyTasks { .. }
                | ProtocolError::TooManyBlobs { .. }
                | ProtocolError::BlobTooLarge { .. }
                | ProtocolError::BlobDigestMismatch { .. }
                | ProtocolError::OutputDigestMismatch { .. }
                | ProtocolError::LengthOverflow,
            ))) => {
                return self.quarantine_peer(
                    now_ms,
                    peer_idx,
                    QuarantineReason::VerifyFailed(verify_err),
                    actions,
                );
            }
        };

        // Validate every returned task_id was requested in this slice, no requested task was
        // omitted, and no output conflicts with an already-verified completion.
        let mut expected_set =
            LinearGuard::new(Vec::<Digest>::new(), |v: Vec<Digest>| {
                v.drop_with(alloc);
            });
        if let Some(slice) = self.slices.get(slice_pos) {
            for &task_idx in slice.task_indices.as_slice() {
                if let Some(task) = self.tasks.get(task_idx) {
                    sorted_set_try_insert(&mut expected_set, task.spec.task_id)?;
                }
            }
        }

        let mut returned_set =
            LinearGuard::new(Vec::<Digest>::new(), |v: Vec<Digest>| {
                v.drop_with(alloc);
            });
        let mut quarantine_reason: Option<QuarantineReason> = None;
        for record in verified.records() {
            if !sorted_set_contains(expected_set.as_slice(), &record.task_id) {
                quarantine_reason =
                    Some(QuarantineReason::UnexpectedTaskId { slice_id, task_id: record.task_id });
                break;
            }
            if let Some(&task_idx) = self.task_index.get(&record.task_id) {
                if let Some(existing) = self.tasks.get(task_idx).and_then(|t| t.completed.as_ref())
                {
                    if !ct_eq_32(&existing.output_digest, &record.output_digest) {
                        quarantine_reason = Some(QuarantineReason::NonDeterministicOutput {
                            task_id: record.task_id,
                            expected: existing.output_digest,
                            actual: record.output_digest,
                        });
                        break;
                    }
                }
            }
            sorted_set_try_insert(&mut returned_set, record.task_id)?;
        }
        if let Some(reason) = quarantine_reason {
            drop(verified);
            return self.quarantine_peer(now_ms, peer_idx, reason, actions);
        }

        let mut missing_task: Option<Digest> = None;
        if let Some(slice) = self.slices.get(slice_pos) {
            for &task_idx in slice.task_indices.as_slice() {
                if let Some(task) = self.tasks.get(task_idx) {
                    if !sorted_set_contains(returned_set.as_slice(), &task.spec.task_id) {
                        missing_task = Some(task.spec.task_id);
                        break;
                    }
                }
            }
        }
        if let Some(task_id) = missing_task {
            drop(verified);
            return self.quarantine_peer(
                now_ms,
                peer_idx,
                QuarantineReason::MissingTaskResult { slice_id, task_id },
                actions,
            );
        }

        // Reserve one completion per result, one cancellation per other attempt
        // and the terminal notification before retiring the winner.
        let mut action_count = 1usize;
        if let Some(slice) = self.slices.get(slice_pos) {
            for &task_idx in slice.task_indices.as_slice() {
                if let Some(task) = self.tasks.get(task_idx) {
                    action_count = action_count.saturating_add(task.active_slices.len());
                }
            }
        }
        actions.try_reserve(action_count)?;
        if let Some(finished_slice) = self.retire_slice(slice_pos) {
            if let Some(peer) = self.peers.get_mut_at(peer_idx) {
                peer.in_flight = peer.in_flight.saturating_sub(1);
            }
            for &task_idx in finished_slice.task_indices.as_slice() {
                if let Some(task) = self.tasks.get_mut_at(task_idx) {
                    retain_copy(&mut task.active_slices, |&id| id != slice_id);
                }
            }
            finished_slice.drop_with(alloc);
        }

        // Accept verified records in FIFO order and cancel redundant hedged attempts.
        let mut inner = LinearGuard::dismiss(verified).into_inner();
        inner.records.reverse();
        let mut rec_guard = LinearGuard::new(inner.records, |v| v.drop_with_alloc_elems(alloc));

        while let Some(record) = rec_guard.pop() {
            let Some(&task_idx) = self.task_index.get(&record.task_id) else {
                record.drop_with(alloc);
                continue;
            };
            let Some(task) = self.tasks.get_mut_at(task_idx) else {
                record.drop_with(alloc);
                continue;
            };
            if task.completed.is_some() {
                record.drop_with(alloc);
                continue;
            }
            let task_id = record.task_id;
            let output_digest = record.output_digest;
            replace_linear(&mut task.completed, Some(record)).drop_with(alloc);
            let redundant_slices = replace_linear(&mut task.active_slices, Vec::<u64>::new());

            let redundant_guard = LinearGuard::new(redundant_slices, |v| v.drop_with(alloc));

            self.completed_count = self.completed_count.saturating_add(1);
            self.stats.tasks_completed = self.stats.tasks_completed.saturating_add(1);

            try_push_linear(
                actions,
                ClusterAction::TaskCompleted { task_id, peer_id, output_digest },
            )?;

            for &other_slice_id in redundant_guard.as_slice() {
                self.cancel_slice(other_slice_id, actions)?;
            }
        }
        drop(rec_guard);

        if !self.tasks.is_empty() && self.completed_count == self.tasks.len() {
            self.outcome = ClusterOutcome::Completed;
            try_push_linear(actions, ClusterAction::ClusterCompleted)?;
        } else {
            self.dispatch_pending(now_ms, actions)?;
        }

        Ok(())
    }

    fn cancel_slice(
        &mut self,
        slice_id: u64,
        actions: &mut Vec<ClusterAction>,
    ) -> Result<(), AllocFailure> using alloc: Alloc<'_> {
        let Some(pos) = self.slice_position(slice_id) else {
            return Ok(());
        };
        let Some(slice) = self.retire_slice(pos) else {
            return Ok(());
        };
        let peer_id = slice.peer_id;
        if let Some(&peer_idx) = sorted_map_get(self.peer_index.as_slice(), &peer_id) {
            if let Some(peer) = self.peers.get_mut_at(peer_idx) {
                peer.in_flight = peer.in_flight.saturating_sub(1);
            }
        }
        for &task_idx in slice.task_indices.as_slice() {
            if let Some(task) = self.tasks.get_mut_at(task_idx) {
                retain_copy(&mut task.active_slices, |&id| id != slice_id);
            }
        }
        slice.drop_with(alloc);
        try_push_linear(actions, ClusterAction::CancelSlice { peer_id, slice_id })?;
        Ok(())
    }

    fn quarantine_peer(
        &mut self,
        now_ms: u64,
        peer_idx: usize,
        reason: QuarantineReason,
        actions: &mut Vec<ClusterAction>,
    ) -> Result<(), AllocFailure> using alloc: Alloc<'_> {
        let Some(peer) = self.peers.get_mut_at(peer_idx) else {
            return Ok(());
        };
        if peer.state == PeerState::Quarantined {
            return Ok(());
        }
        let peer_id = peer.desc.peer_id;
        peer.state = PeerState::Quarantined;
        peer.known_blobs.clear();
        peer.quarantine_reason = Some(reason);
        peer.in_flight = 0;

        self.stats.peers_quarantined = self.stats.peers_quarantined.saturating_add(1);
        self.evict_peer_slices(peer_id);
        actions.try_reserve(2)?;
        actions.push(ClusterAction::QuarantinePeer { peer_id, reason });

        if self.check_all_peers_failed(Some(peer_id), actions)? {
            return Ok(());
        }
        self.dispatch_pending(now_ms, actions)?;
        Ok(())
    }

    fn evict_peer_slices(&mut self, peer_id: PeerId) using alloc: Alloc<'_> {
        // Walk backward so any tail moved into the hole was already examined.
        for pos in (0..self.slices.len()).rev() {
            if self.slices.get(pos).is_some_and(|slice| slice.peer_id == peer_id) {
                let Some(removed) = self.retire_slice(pos) else { break };
                for &task_idx in removed.task_indices.as_slice() {
                    if let Some(task) = self.tasks.get_mut_at(task_idx) {
                        retain_copy(&mut task.active_slices, |&id| id != removed.slice_id);
                        if task.completed.is_none() && task.active_slices.is_empty() {
                            self.pending.push((Reverse(task.spec.estimated_cost), task.spec.task_id, task_idx));
                        }
                    }
                }
                removed.drop_with(alloc);
            }
        }
    }

    fn check_all_peers_failed(
        &mut self,
        last_peer: Option<PeerId>,
        actions: &mut Vec<ClusterAction>,
    ) -> Result<bool, AllocFailure> using alloc: Alloc<'_> {
        let Some(task) = self.tasks.get(self.first_unfinished) else {
            return Ok(false);
        };
        let task_id = task.spec.task_id;

        let mut quarantined_peers = 0usize;
        let mut disconnected_peers = 0usize;
        for peer in self.peers.as_slice() {
            match peer.state {
                PeerState::Quarantined => quarantined_peers = quarantined_peers.saturating_add(1),
                PeerState::Disconnected => disconnected_peers = disconnected_peers.saturating_add(1),
                PeerState::Healthy => return Ok(false),
            }
        }

        self.fail_cluster(
            ClusterError::AllPeersFailed {
                task_id,
                last_peer,
                quarantined_peers,
                disconnected_peers,
            },
            actions,
        )?;
        Ok(true)
    }

    fn fail_cluster(
        &mut self,
        err: ClusterError,
        actions: &mut Vec<ClusterAction>,
    ) -> Result<(), AllocFailure> using alloc: Alloc<'_> {
        actions.try_reserve(1)?;
        self.outcome = ClusterOutcome::Failed(err);
        actions.push(ClusterAction::ClusterFailed(err));
        Ok(())
    }

    fn dispatch_pending(
        &mut self,
        now_ms: u64,
        actions: &mut Vec<ClusterAction>,
    ) -> Result<(), AllocFailure> using alloc: Alloc<'_> {
        if self.outcome != ClusterOutcome::Running {
            return Ok(());
        }

        while let Some(&(_, _, task_idx)) = self.pending.peek() {
            let Some(peer_idx) = self.select_best_peer_for_task(task_idx) else {
                break;
            };
            self.dispatch_task_to_peer(now_ms, task_idx, peer_idx, false, actions)?;
            let _dispatched = self.pending.pop();
        }

        Ok(())
    }

    /// Deterministic LPT order: descending `estimated_cost`, tie-break ascending `task_id`.
    fn sort_task_indices_lpt(&self, indices: &mut Vec<usize>) {
        indices.as_mut_slice().sort_unstable_by(|&a_idx, &b_idx| {
            match (self.tasks.get(a_idx), self.tasks.get(b_idx)) {
                (Some(a), Some(b)) => b
                    .spec
                    .estimated_cost
                    .cmp(&a.spec.estimated_cost)
                    .then_with(|| a.spec.task_id.cmp(&b.spec.task_id)),
                (None, None | Some(_)) | (Some(_), None) => Ordering::Equal,
            }
        });
    }

    /// Selects the highest-capacity available healthy peer not already executing `task_idx`.
    fn select_best_peer_for_task(&self, task_idx: usize) -> Option<usize> {
        let mut best_idx: Option<usize> = None;
        let mut best_idle = false;
        let mut best_score = 0u64;
        let mut best_peer_id = PeerId(u32::MAX);

        for (idx, peer) in self.peers.as_slice().iter().enumerate() {
            let cap = usize::from(peer.desc.max_in_flight);
            if peer.state == PeerState::Healthy
                && peer.in_flight < cap
                && !self.peer_running_task(peer.desc.peer_id, task_idx)
            {
                let is_idle = peer.in_flight == 0;
                let Ok(free_slots) = u64::try_from(cap.saturating_sub(peer.in_flight)) else {
                    return None;
                };
                let score = u64::from(peer.desc.kind.effective_cores()).saturating_mul(free_slots);
                let better = match best_idx {
                    None => true,
                    Some(_) => {
                        (is_idle && !best_idle)
                            || (is_idle == best_idle
                                && (score > best_score
                                    || (score == best_score && peer.desc.peer_id < best_peer_id)))
                    }
                };
                if better {
                    best_idx = Some(idx);
                    best_idle = is_idle;
                    best_score = score;
                    best_peer_id = peer.desc.peer_id;
                }
            }
        }

        best_idx
    }

    fn peer_running_task(&self, peer_id: PeerId, task_idx: usize) -> bool {
        let Some(task) = self.tasks.get(task_idx) else {
            return false;
        };
        for &slice_id in task.active_slices.as_slice() {
            if self.slice_position(slice_id)
                .and_then(|pos| self.slices.get(pos))
                .is_some_and(|slice| slice.peer_id == peer_id)
            {
                return true;
            }
        }
        false
    }

    fn dispatch_task_to_peer(
        &mut self,
        now_ms: u64,
        task_idx: usize,
        peer_idx: usize,
        is_hedge: bool,
        actions: &mut Vec<ClusterAction>,
    ) -> Result<(), AllocFailure> using alloc: Alloc<'_> {
        let Some(peer) = self.peers.get_mut_at(peer_idx) else {
            return Ok(());
        };
        let Some(task) = self.tasks.get_mut_at(task_idx) else {
            return Ok(());
        };

        // Reserve all three destinations before publishing the dispatch. Once ownership
        // starts moving, none of the pushes can allocate or require a partial rollback.
        self.slices.try_reserve(1)?;
        actions.try_reserve(1)?;
        task.active_slices.try_reserve(1)?;

        let mut missing = LinearGuard::new(Vec::<Digest>::new(), |v| v.drop_with(alloc));
        let mut saved_count = 0u64;
        let mut offered_count = 0u64;
        for &digest in task.required_blobs.as_slice() {
            if sorted_set_contains(peer.known_blobs.as_slice(), &digest) {
                saved_count = saved_count.saturating_add(1);
            } else {
                missing.try_push(digest).map_err(|refused| refused.why)?;
                offered_count = offered_count.saturating_add(1);
            }
        }

        let slice_id = self.next_slice_id;
        let next_slice_id = slice_id.checked_add(1).ok_or(AllocFailure::CapacityOverflow {
            what: "compute slice IDs", len: usize::MAX, additional: 1,
        })?;
        let peer_id = peer.desc.peer_id;
        let task_indices = LinearGuard::new(Vec::try_from_slice(&[task_idx])?, |v| v.drop_with(alloc));
        let (phase, frame) = if missing.is_empty() {
            let tasks = Vec::try_from_slice(&[task.spec])?;
            (SlicePhase::Running, WireFrame::TaskSliceRequest(TaskSliceRequest { slice_id, tasks }))
        } else {
            let digests = missing.try_clone_in()?;
            (
                SlicePhase::AwaitingWantBlobs { offered_digests: LinearGuard::dismiss(missing) },
                WireFrame::HaveBlobsOffer(HaveBlobsOffer { slice_id, digests }),
            )
        };

        let phase = LinearGuard::new(phase, |v| v.drop_with(alloc));
        let frame = LinearGuard::new(frame, |v| v.drop_with(alloc));
        let _previous = self.slice_positions.try_insert(slice_id, self.slices.len())
            .map_err(|refused| refused.why)?;
        self.slices.push(ActiveSlice {
            slice_id,
            peer_id,
            task_indices: LinearGuard::dismiss(task_indices),
            dispatched_at_ms: now_ms,
            phase: LinearGuard::dismiss(phase),
        });
        actions.push(ClusterAction::SendFrame { peer_id, frame: LinearGuard::dismiss(frame) });
        task.active_slices.push(slice_id);
        task.last_peer = Some(peer_id);
        peer.in_flight = peer.in_flight.saturating_add(1);
        self.next_slice_id = next_slice_id;
        self.stats.blobs_offered = self.stats.blobs_offered.saturating_add(offered_count);
        self.stats.blobs_dedup_saved = self.stats.blobs_dedup_saved.saturating_add(saved_count);
        self.stats.slices_dispatched = self.stats.slices_dispatched.saturating_add(1);
        if is_hedge {
            self.stats.hedges_triggered = self.stats.hedges_triggered.saturating_add(1);
        }

        Ok(())
    }
}
