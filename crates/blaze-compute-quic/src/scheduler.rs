//! Pure `#![blaze::sans_io]` [`ComputeCluster`] (aliased [`ClusterScheduler`]) state machine for
//! stateless QUIC Merkle-task compute shipping.
//!
//! - Zero OS sockets, zero threads, zero ambient clock (takes explicit `now_ms: u64`).
//! - Zero stored allocators: every dynamic buffer is an allocator-free 16-byte
//!   [`UnmanagedVec<'id, T>`] torn down via panic-safe [`DropWith`] over `&BrandedAlloc<'id, A>`.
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

use core::alloc::Allocator;
use core::cmp::Ordering;
use core::fmt;

use blaze_id::ContentId;
use blaze_own::planted::{NoPlant, Planted, Plants};
use blaze_own::{
    AllocFailure, BrandedAlloc, DropWith, LinearGuard, UnmanagedVec, replace_linear, swap_linear,
};

use crate::protocol::{
    Digest, HaveBlobsOffer, MAX_SLICE_TASKS, MAX_SUBTREE_BLOBS, ResponseVerifier,
    SignedSliceResponse, TaskResultRecord, TaskSliceRequest, TaskSpec, VerifyError, WantBlobsReply,
    WireFrame, verify_slice_response_planted,
};
use crate::unmanaged::{
    drop_vec_with, remove_shift, retain_copy, sorted_map_get, sorted_map_try_insert,
    sorted_set_contains, sorted_set_try_insert, try_clone_slice, try_push_linear,
};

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
    /// Upper bound on digests retained in each peer's known-blob filter.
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
pub struct TaskSubmission<'id> {
    pub spec: TaskSpec,
    pub required_blobs: UnmanagedVec<'id, Digest>,
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for TaskSubmission<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.required_blobs.free(cx);
    }
}

/// Input event fed into [`ComputeCluster::step`].
#[blaze::linear]
#[derive(Debug, PartialEq, Eq)]
pub enum ClusterEvent<'id> {
    /// Periodic clock advance to evaluate deadlines and straggler hedging.
    Tick,
    /// Registers a new healthy peer into the heterogeneous pool.
    PeerJoined(PeerDescriptor),
    /// Marks a peer disconnected and re-queues any orphaned tasks.
    PeerDisconnected { peer_id: PeerId },
    /// Submits a wave of deterministic tasks into the LPT queue.
    SubmitTasks(UnmanagedVec<'id, TaskSubmission<'id>>),
    /// Delivers a decoded wire frame received over QUIC from `peer_id`.
    FrameReceived { peer_id: PeerId, frame: WireFrame<'id> },
}

impl<'id> ClusterEvent<'id> {
    #[inline]
    #[blaze::consumes]
    fn step_into<V: ResponseVerifier, P: Planted<ClusterPlant>, A: Allocator>(
        self,
        cluster: &mut ComputeCluster<'id>,
        now_ms: u64,
        verifier: &V,
        plant: P,
        actions: &mut UnmanagedVec<'id, ClusterAction<'id>>,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<(), AllocFailure> {
        match self {
            ClusterEvent::Tick => cluster.handle_tick(now_ms, actions, alloc),
            ClusterEvent::PeerJoined(desc) => {
                cluster.handle_peer_joined(now_ms, desc, actions, alloc)
            }
            ClusterEvent::PeerDisconnected { peer_id } => {
                cluster.handle_peer_disconnected(now_ms, peer_id, actions, alloc)
            }
            ClusterEvent::SubmitTasks(submissions) => {
                cluster.handle_submit_tasks(now_ms, submissions, actions, alloc)
            }
            ClusterEvent::FrameReceived { peer_id, frame } => {
                cluster.handle_frame_received(now_ms, peer_id, frame, verifier, plant, actions, alloc)
            }
        }
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for ClusterEvent<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        match self {
            ClusterEvent::Tick
            | ClusterEvent::PeerJoined(_)
            | ClusterEvent::PeerDisconnected { .. } => {}
            ClusterEvent::SubmitTasks(subs) => drop_vec_with(subs, cx),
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
pub enum ClusterAction<'id> {
    /// Transmit a canonical [`WireFrame`] to `peer_id`.
    SendFrame { peer_id: PeerId, frame: WireFrame<'id> },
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

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for ClusterAction<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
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
struct PeerSlot<'id> {
    desc: PeerDescriptor,
    state: PeerState,
    in_flight: usize,
    /// Strictly sorted deduplicated digest filter (zero stored allocator).
    known_blobs: UnmanagedVec<'id, Digest>,
    quarantine_reason: Option<QuarantineReason>,
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for PeerSlot<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.known_blobs.free(cx);
    }
}

#[blaze::linear]
struct TaskSlot<'id> {
    spec: TaskSpec,
    required_blobs: UnmanagedVec<'id, Digest>,
    submitted_at_ms: u64,
    completed: Option<TaskResultRecord<'id>>,
    last_peer: Option<PeerId>,
    active_slices: UnmanagedVec<'id, u64>,
    pending: bool,
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for TaskSlot<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        let TaskSlot { required_blobs, completed, active_slices, .. } = self;
        let _g_slices = LinearGuard::new(active_slices, |v| v.free(cx));
        let _g_blobs = LinearGuard::new(required_blobs, |v| v.free(cx));
        completed.drop_with(cx);
    }
}

#[blaze::linear]
enum SlicePhase<'id> {
    AwaitingWantBlobs { offered_digests: UnmanagedVec<'id, Digest> },
    Running,
}

impl<'id> SlicePhase<'id> {
    #[inline]
    #[blaze::consumes]
    fn into_offered(self) -> Option<UnmanagedVec<'id, Digest>> {
        match self {
            SlicePhase::AwaitingWantBlobs { offered_digests } => Some(offered_digests),
            SlicePhase::Running => None,
        }
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for SlicePhase<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        match self {
            SlicePhase::AwaitingWantBlobs { offered_digests } => offered_digests.free(cx),
            SlicePhase::Running => {}
        }
    }
}

#[blaze::linear]
struct ActiveSlice<'id> {
    slice_id: u64,
    peer_id: PeerId,
    task_indices: UnmanagedVec<'id, usize>,
    dispatched_at_ms: u64,
    phase: SlicePhase<'id>,
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for ActiveSlice<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        let ActiveSlice { task_indices, phase, .. } = self;
        let _g_tasks = LinearGuard::new(task_indices, |v| v.free(cx));
        phase.drop_with(cx);
    }
}

/// Pure sans-IO, allocator-free Merkle-task compute cluster scheduler.
#[blaze::linear]
pub struct ComputeCluster<'id> {
    config: ClusterConfig,
    outcome: ClusterOutcome,
    next_slice_id: u64,
    peers: UnmanagedVec<'id, PeerSlot<'id>>,
    /// Strictly sorted `(PeerId, peer_slot_index)` lookup table.
    peer_index: UnmanagedVec<'id, (PeerId, usize)>,
    tasks: UnmanagedVec<'id, TaskSlot<'id>>,
    /// Strictly sorted `(task_id, task_slot_index)` lookup table.
    task_index: UnmanagedVec<'id, (Digest, usize)>,
    slices: UnmanagedVec<'id, ActiveSlice<'id>>,
    completed_count: usize,
    stats: ClusterStats,
}

/// Alias for [`ComputeCluster`].
pub type ClusterScheduler<'id> = ComputeCluster<'id>;

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for ComputeCluster<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        let ComputeCluster { peers, peer_index, tasks, task_index, slices, .. } = self;
        let _g_slices = LinearGuard::new(slices, |v| drop_vec_with(v, cx));
        let _g_task_index = LinearGuard::new(task_index, |v| v.free(cx));
        let _g_tasks = LinearGuard::new(tasks, |v| drop_vec_with(v, cx));
        let _g_peer_index = LinearGuard::new(peer_index, |v| v.free(cx));
        drop_vec_with(peers, cx);
    }
}

impl<'id> ComputeCluster<'id> {
    /// Creates a new sans-IO [`ComputeCluster`] with explicit `config` and zero allocations.
    pub const fn new(config: ClusterConfig) -> ComputeCluster<'id> {
        let clamped_slice = if config.max_slice_tasks == 0 {
            1
        } else if config.max_slice_tasks > MAX_SLICE_TASKS {
            MAX_SLICE_TASKS
        } else {
            config.max_slice_tasks
        };
        let normalized = ClusterConfig { max_slice_tasks: clamped_slice, ..config };
        ComputeCluster {
            config: normalized,
            outcome: ClusterOutcome::Running,
            next_slice_id: 1,
            peers: UnmanagedVec::new(),
            peer_index: UnmanagedVec::new(),
            tasks: UnmanagedVec::new(),
            task_index: UnmanagedVec::new(),
            slices: UnmanagedVec::new(),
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
    pub fn completed_result(&self, task_id: &Digest) -> Option<&TaskResultRecord<'id>> {
        let &idx = sorted_map_get(self.task_index.as_slice(), task_id)?;
        self.tasks.get(idx).and_then(|task| task.completed.as_ref())
    }

    /// Returns `(completed_tasks, total_submitted_tasks)`.
    #[inline]
    pub fn progress(&self) -> (usize, usize) {
        (self.completed_count, self.tasks.len())
    }

    /// Advances the state machine by one event at explicit monotonic time `now_ms`.
    pub fn step<V: ResponseVerifier, A: Allocator>(
        &mut self,
        now_ms: u64,
        event: ClusterEvent<'id>,
        verifier: &V,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<UnmanagedVec<'id, ClusterAction<'id>>, AllocFailure> {
        self.step_planted(now_ms, event, verifier, NoPlant, alloc)
    }

    /// Advances the state machine through the D165 planted-bug seam (for DST controls).
    pub fn step_planted<V: ResponseVerifier, P: Planted<ClusterPlant>, A: Allocator>(
        &mut self,
        now_ms: u64,
        event: ClusterEvent<'id>,
        verifier: &V,
        plant: P,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<UnmanagedVec<'id, ClusterAction<'id>>, AllocFailure> {
        let mut actions = UnmanagedVec::new();
        if matches!(self.outcome, ClusterOutcome::Failed(_)) {
            event.drop_with(alloc);
            return Ok(actions);
        }

        let res = event.step_into(self, now_ms, verifier, plant, &mut actions, alloc);

        if let Err(err) = res {
            drop_vec_with(actions, alloc);
            return Err(err);
        }

        Ok(actions)
    }

    fn handle_peer_joined<A: Allocator>(
        &mut self,
        now_ms: u64,
        desc: PeerDescriptor,
        actions: &mut UnmanagedVec<'id, ClusterAction<'id>>,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<(), AllocFailure> {
        let effective_max = if desc.max_in_flight == 0 { 1 } else { desc.max_in_flight };
        let normalized_desc = PeerDescriptor { max_in_flight: effective_max, ..desc };

        if let Some(&existing_idx) =
            sorted_map_get(self.peer_index.as_slice(), &normalized_desc.peer_id)
        {
            if let Some(slot) = self.peers.get_mut(existing_idx) {
                if slot.state == PeerState::Disconnected {
                    slot.desc = normalized_desc;
                    slot.state = PeerState::Healthy;
                    slot.in_flight = 0;
                    slot.known_blobs.clear();
                }
            }
        } else {
            let slot_idx = self.peers.len();
            let slot = PeerSlot {
                desc: normalized_desc,
                state: PeerState::Healthy,
                in_flight: 0,
                known_blobs: UnmanagedVec::new(),
                quarantine_reason: None,
            };
            try_push_linear(&mut self.peers, slot, alloc)?;
            if let Err(refused) =
                sorted_map_try_insert(&mut self.peer_index, normalized_desc.peer_id, slot_idx, alloc)
            {
                if let Some(popped) = self.peers.pop() {
                    popped.drop_with(alloc);
                }
                return Err(refused.why);
            }
        }

        if self.outcome == ClusterOutcome::Running {
            self.dispatch_pending(now_ms, actions, alloc)?;
        }
        Ok(())
    }

    fn handle_peer_disconnected<A: Allocator>(
        &mut self,
        now_ms: u64,
        peer_id: PeerId,
        actions: &mut UnmanagedVec<'id, ClusterAction<'id>>,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<(), AllocFailure> {
        let Some(&peer_idx) = sorted_map_get(self.peer_index.as_slice(), &peer_id) else {
            return Ok(());
        };
        let Some(peer) = self.peers.get_mut(peer_idx) else {
            return Ok(());
        };
        if peer.state != PeerState::Healthy {
            return Ok(());
        }
        peer.state = PeerState::Disconnected;
        peer.in_flight = 0;

        self.evict_peer_slices(peer_id, alloc);

        if self.check_all_peers_failed(Some(peer_id), actions, alloc)? {
            return Ok(());
        }
        self.dispatch_pending(now_ms, actions, alloc)?;
        Ok(())
    }

    fn handle_submit_tasks<A: Allocator>(
        &mut self,
        now_ms: u64,
        mut submissions: UnmanagedVec<'id, TaskSubmission<'id>>,
        actions: &mut UnmanagedVec<'id, ClusterAction<'id>>,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<(), AllocFailure> {
        if submissions.is_empty() {
            drop_vec_with(submissions, alloc);
            return Ok(());
        }
        if submissions.len() > MAX_SLICE_TASKS {
            let count = submissions.len();
            drop_vec_with(submissions, alloc);
            return self.fail_cluster(
                ClusterError::TooManyTasks { count, limit: MAX_SLICE_TASKS },
                actions,
                alloc,
            );
        }

        // Allow submitting subsequent waves after an earlier wave completed.
        if self.outcome == ClusterOutcome::Completed {
            self.outcome = ClusterOutcome::Running;
        }

        // Reverse so `pop()` visits submissions in canonical FIFO order while DropGuard guarantees
        // remaining submissions are torn down on any early error.
        submissions.reverse();
        let mut sub_guard = LinearGuard::new(submissions, |v| drop_vec_with(v, alloc));

        while let Some(sub) = sub_guard.pop() {
            if sub.required_blobs.len() > MAX_SUBTREE_BLOBS {
                let task_id = sub.spec.task_id;
                let count = sub.required_blobs.len();
                sub.drop_with(alloc);
                return self.fail_cluster(
                    ClusterError::TooManyBlobs { task_id, count, limit: MAX_SUBTREE_BLOBS },
                    actions,
                    alloc,
                );
            }
            if sorted_map_get(self.task_index.as_slice(), &sub.spec.task_id).is_some() {
                let task_id = sub.spec.task_id;
                sub.drop_with(alloc);
                return self.fail_cluster(ClusterError::DuplicateTaskId { task_id }, actions, alloc);
            }

            let TaskSubmission { spec, required_blobs } = sub;
            let req_guard = LinearGuard::new(required_blobs, |v| v.free(alloc));

            let mut dedup_blobs =
                match UnmanagedVec::try_with_capacity_in(alloc, req_guard.len()) {
                    Ok(v) => v,
                    Err(err) => return Err(err),
                };
            let mut seen = UnmanagedVec::new();
            let mut dedup_err: Option<AllocFailure> = None;

            for &digest in req_guard.as_slice() {
                match sorted_set_try_insert(&mut seen, digest, alloc) {
                    Ok(true) => {
                        if let Err(refused) = dedup_blobs.try_push(alloc, digest) {
                            dedup_err = Some(refused.why);
                            break;
                        }
                    }
                    Ok(false) => {}
                    Err(err) => {
                        dedup_err = Some(err);
                        break;
                    }
                }
            }
            seen.free(alloc);
            drop(req_guard);

            if let Some(err) = dedup_err {
                dedup_blobs.free(alloc);
                return Err(err);
            }

            let task_idx = self.tasks.len();
            let task_id = spec.task_id;
            let slot = TaskSlot {
                spec,
                required_blobs: dedup_blobs,
                submitted_at_ms: now_ms,
                completed: None,
                last_peer: None,
                active_slices: UnmanagedVec::new(),
                pending: true,
            };
            try_push_linear(&mut self.tasks, slot, alloc)?;
            if let Err(refused) =
                sorted_map_try_insert(&mut self.task_index, task_id, task_idx, alloc)
            {
                if let Some(popped) = self.tasks.pop() {
                    popped.drop_with(alloc);
                }
                return Err(refused.why);
            }
        }
        drop(sub_guard);

        if !self.peers.is_empty() && self.check_all_peers_failed(None, actions, alloc)? {
            return Ok(());
        }
        self.dispatch_pending(now_ms, actions, alloc)?;
        Ok(())
    }

    fn handle_tick<A: Allocator>(
        &mut self,
        now_ms: u64,
        actions: &mut UnmanagedVec<'id, ClusterAction<'id>>,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<(), AllocFailure> {
        if self.outcome != ClusterOutcome::Running {
            return Ok(());
        }

        // 1. Enforce explicit hard per-task deadlines (Rule #18).
        let mut expired: Option<ClusterError> = None;
        for task in self.tasks.as_slice() {
            if task.completed.is_some() {
                continue;
            }
            let elapsed_ms = now_ms.saturating_sub(task.submitted_at_ms);
            if elapsed_ms >= self.config.deadline_ms {
                expired = Some(ClusterError::DeadlineExceeded {
                    task_id: task.spec.task_id,
                    peer_id: task.last_peer,
                    elapsed_ms,
                    deadline_ms: self.config.deadline_ms,
                });
                break;
            }
        }
        if let Some(err) = expired {
            return self.fail_cluster(err, actions, alloc);
        }

        // 2. Dispatch any queued LPT tasks first.
        self.dispatch_pending(now_ms, actions, alloc)?;

        // 3. Speculatively hedge stragglers past `hedge_after_ms` onto other available peers.
        let max_attempts = 1usize.saturating_add(usize::from(self.config.max_hedges_per_task));
        let mut stragglers =
            LinearGuard::new(UnmanagedVec::<usize>::new(), |v: UnmanagedVec<'id, usize>| {
                v.free(alloc);
            });

        let mut task_idx = 0usize;
        while task_idx < self.tasks.len() {
            if let Some(task) = self.tasks.get(task_idx) {
                if task.completed.is_none()
                    && !task.pending
                    && !task.active_slices.is_empty()
                    && task.active_slices.len() < max_attempts
                    && self.all_task_slices_stalled(task, now_ms)
                {
                    stragglers
                        .try_push(alloc, task_idx)
                        .map_err(|refused| refused.why)?;
                }
            }
            task_idx += 1;
        }

        self.sort_task_indices_lpt(&mut stragglers);

        for &candidate_idx in stragglers.as_slice() {
            if let Some(peer_idx) = self.select_best_peer_for_task(candidate_idx) {
                self.dispatch_task_to_peer(now_ms, candidate_idx, peer_idx, true, actions, alloc)?;
            }
        }

        Ok(())
    }

    fn all_task_slices_stalled(&self, task: &TaskSlot<'id>, now_ms: u64) -> bool {
        for &slice_id in task.active_slices.as_slice() {
            let Some(slice) = self.slices.iter().find(|s| s.slice_id == slice_id) else {
                continue;
            };
            if now_ms.saturating_sub(slice.dispatched_at_ms) < self.config.hedge_after_ms {
                return false;
            }
        }
        true
    }

    fn handle_frame_received<V: ResponseVerifier, P: Planted<ClusterPlant>, A: Allocator>(
        &mut self,
        now_ms: u64,
        peer_id: PeerId,
        frame: WireFrame<'id>,
        verifier: &V,
        plant: P,
        actions: &mut UnmanagedVec<'id, ClusterAction<'id>>,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<(), AllocFailure> {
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
                self.handle_want_blobs_reply(now_ms, peer_idx, peer_id, reply, actions, alloc)
            }
            WireFrame::SignedSliceResponse(resp) => self.handle_signed_slice_response(
                now_ms, peer_idx, peer_id, resp, verifier, plant, actions, alloc,
            ),
            WireFrame::HaveBlobsOffer(_)
            | WireFrame::BlobChunk(_)
            | WireFrame::TaskSliceRequest(_) => {
                frame.drop_with(alloc);
                self.quarantine_peer(now_ms, peer_idx, QuarantineReason::UnexpectedFrame, actions, alloc)
            }
        }
    }

    fn handle_want_blobs_reply<A: Allocator>(
        &mut self,
        now_ms: u64,
        peer_idx: usize,
        peer_id: PeerId,
        reply: WantBlobsReply<'id>,
        actions: &mut UnmanagedVec<'id, ClusterAction<'id>>,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<(), AllocFailure> {
        let reply_guard = LinearGuard::new(reply, |r| r.drop_with(alloc));

        let Some(slice_pos) = self
            .slices
            .iter()
            .position(|s| s.slice_id == reply_guard.slice_id && s.peer_id == peer_id)
        else {
            // Stale or already-cancelled slice.
            return Ok(());
        };

        let offered_opt = {
            let Some(slice) = self.slices.get_mut(slice_pos) else {
                return Ok(());
            };
            replace_linear(&mut slice.phase, SlicePhase::Running).into_offered()
        };
        let Some(offered_digests) = offered_opt else {
            return self.quarantine_peer(
                now_ms,
                peer_idx,
                QuarantineReason::UnexpectedFrame,
                actions,
                alloc,
            );
        };
        let offered_guard = LinearGuard::new(offered_digests, |v| v.free(alloc));

        // Build sorted lookup sets for validation (zero stored allocators).
        let mut offered_set =
            LinearGuard::new(UnmanagedVec::<Digest>::new(), |v: UnmanagedVec<'id, Digest>| {
                v.free(alloc);
            });
        for &digest in offered_guard.as_slice() {
            sorted_set_try_insert(&mut offered_set, digest, alloc)?;
        }

        let mut wanted_set =
            LinearGuard::new(UnmanagedVec::<Digest>::new(), |v: UnmanagedVec<'id, Digest>| {
                v.free(alloc);
            });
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
                    alloc,
                );
            }
            sorted_set_try_insert(&mut wanted_set, digest, alloc)?;
        }

        // Ship ONLY missing blobs not already shipped to this peer by a concurrent slice,
        // and record every offered digest into the peer's sorted known-blob filter.
        let max_known = self.config.max_known_blobs_per_peer;
        let reply_slice_id = reply_guard.slice_id;
        for &digest in offered_guard.as_slice() {
            let needs_ship = sorted_set_contains(wanted_set.as_slice(), &digest);
            let already_known = self
                .peers
                .get(peer_idx)
                .is_some_and(|peer| sorted_set_contains(peer.known_blobs.as_slice(), &digest));

            if needs_ship && !already_known {
                try_push_linear(
                    actions,
                    ClusterAction::ShipBlob { peer_id, slice_id: reply_slice_id, digest },
                    alloc,
                )?;
                self.stats.blobs_shipped = self.stats.blobs_shipped.saturating_add(1);
            } else {
                self.stats.blobs_dedup_saved = self.stats.blobs_dedup_saved.saturating_add(1);
            }

            if let Some(peer) = self.peers.get_mut(peer_idx) {
                if !sorted_set_contains(peer.known_blobs.as_slice(), &digest)
                    && peer.known_blobs.len() < max_known
                {
                    sorted_set_try_insert(&mut peer.known_blobs, digest, alloc)?;
                }
            }
        }

        // Emit the TaskSliceRequest now that all required blobs are in place or streaming ahead.
        let mut req_tasks = UnmanagedVec::new();
        if let Some(slice) = self.slices.get(slice_pos) {
            for &task_idx in slice.task_indices.as_slice() {
                if let Some(task) = self.tasks.get(task_idx) {
                    if let Err(refused) = req_tasks.try_push(alloc, task.spec) {
                        req_tasks.free(alloc);
                        return Err(refused.why);
                    }
                }
            }
        }
        try_push_linear(
            actions,
            ClusterAction::SendFrame {
                peer_id,
                frame: WireFrame::TaskSliceRequest(TaskSliceRequest {
                    slice_id: reply_slice_id,
                    tasks: req_tasks,
                }),
            },
            alloc,
        )?;

        Ok(())
    }

    fn handle_signed_slice_response<
        V: ResponseVerifier,
        P: Planted<ClusterPlant>,
        A: Allocator,
    >(
        &mut self,
        now_ms: u64,
        peer_idx: usize,
        peer_id: PeerId,
        resp: SignedSliceResponse<'id>,
        verifier: &V,
        plant: P,
        actions: &mut UnmanagedVec<'id, ClusterAction<'id>>,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<(), AllocFailure> {
        let slice_id = resp.slice_id;
        let Some(slice_pos) = self
            .slices
            .iter()
            .position(|s| s.slice_id == slice_id && s.peer_id == peer_id)
        else {
            // Stale response for a slice already retired or cancelled.
            resp.drop_with(alloc);
            return Ok(());
        };

        // Zero-trust verification barrier (signature + BLAKE3 output_digest on every record).
        let verified = match verify_slice_response_planted(resp, verifier, plant, alloc) {
            Ok(verified) => verified,
            Err(verify_err) => {
                return self.quarantine_peer(
                    now_ms,
                    peer_idx,
                    QuarantineReason::VerifyFailed(verify_err),
                    actions,
                    alloc,
                );
            }
        };

        // Validate every returned task_id was requested in this slice, no requested task was
        // omitted, and no output conflicts with an already-verified completion.
        let mut expected_set =
            LinearGuard::new(UnmanagedVec::<Digest>::new(), |v: UnmanagedVec<'id, Digest>| {
                v.free(alloc);
            });
        if let Some(slice) = self.slices.get(slice_pos) {
            for &task_idx in slice.task_indices.as_slice() {
                if let Some(task) = self.tasks.get(task_idx) {
                    if let Err(err) = sorted_set_try_insert(&mut expected_set, task.spec.task_id, alloc)
                    {
                        verified.drop_with(alloc);
                        return Err(err);
                    }
                }
            }
        }

        let mut returned_set =
            LinearGuard::new(UnmanagedVec::<Digest>::new(), |v: UnmanagedVec<'id, Digest>| {
                v.free(alloc);
            });
        let mut quarantine_reason: Option<QuarantineReason> = None;
        for record in verified.records() {
            if !sorted_set_contains(expected_set.as_slice(), &record.task_id) {
                quarantine_reason =
                    Some(QuarantineReason::UnexpectedTaskId { slice_id, task_id: record.task_id });
                break;
            }
            if let Some(&task_idx) = sorted_map_get(self.task_index.as_slice(), &record.task_id) {
                if let Some(existing) = self.tasks.get(task_idx).and_then(|t| t.completed.as_ref())
                {
                    if existing.output_digest != record.output_digest {
                        quarantine_reason = Some(QuarantineReason::NonDeterministicOutput {
                            task_id: record.task_id,
                            expected: existing.output_digest,
                            actual: record.output_digest,
                        });
                        break;
                    }
                }
            }
            if let Err(err) = sorted_set_try_insert(&mut returned_set, record.task_id, alloc) {
                verified.drop_with(alloc);
                return Err(err);
            }
        }
        if let Some(reason) = quarantine_reason {
            verified.drop_with(alloc);
            return self.quarantine_peer(now_ms, peer_idx, reason, actions, alloc);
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
            verified.drop_with(alloc);
            return self.quarantine_peer(
                now_ms,
                peer_idx,
                QuarantineReason::MissingTaskResult { slice_id, task_id },
                actions,
                alloc,
            );
        }

        // Verification succeeded! Retire this slice cleanly.
        if let Some(finished_slice) = remove_shift(&mut self.slices, slice_pos) {
            if let Some(peer) = self.peers.get_mut(peer_idx) {
                peer.in_flight = peer.in_flight.saturating_sub(1);
            }
            for &task_idx in finished_slice.task_indices.as_slice() {
                if let Some(task) = self.tasks.get_mut(task_idx) {
                    retain_copy(&mut task.active_slices, |&id| id != slice_id);
                }
            }
            finished_slice.drop_with(alloc);
        }

        // Accept verified records in FIFO order and cancel redundant hedged attempts.
        let mut inner = verified.into_inner();
        inner.records.reverse();
        let mut rec_guard = LinearGuard::new(inner.records, |v| drop_vec_with(v, alloc));

        while let Some(record) = rec_guard.pop() {
            let Some(&task_idx) = sorted_map_get(self.task_index.as_slice(), &record.task_id) else {
                record.drop_with(alloc);
                continue;
            };
            let Some(task) = self.tasks.get_mut(task_idx) else {
                record.drop_with(alloc);
                continue;
            };
            if task.completed.is_some() {
                record.drop_with(alloc);
                continue;
            }
            let task_id = record.task_id;
            let output_digest = record.output_digest;
            task.completed = Some(record);
            task.pending = false;
            let mut redundant_slices = UnmanagedVec::new();
            swap_linear(&mut redundant_slices, &mut task.active_slices);

            let redundant_guard = LinearGuard::new(redundant_slices, |v| v.free(alloc));

            self.completed_count = self.completed_count.saturating_add(1);
            self.stats.tasks_completed = self.stats.tasks_completed.saturating_add(1);

            try_push_linear(
                actions,
                ClusterAction::TaskCompleted { task_id, peer_id, output_digest },
                alloc,
            )?;

            for &other_slice_id in redundant_guard.as_slice() {
                self.cancel_slice(other_slice_id, actions, alloc)?;
            }
        }
        drop(rec_guard);

        if !self.tasks.is_empty() && self.completed_count == self.tasks.len() {
            self.outcome = ClusterOutcome::Completed;
            try_push_linear(actions, ClusterAction::ClusterCompleted, alloc)?;
        } else {
            self.dispatch_pending(now_ms, actions, alloc)?;
        }

        Ok(())
    }

    fn cancel_slice<A: Allocator>(
        &mut self,
        slice_id: u64,
        actions: &mut UnmanagedVec<'id, ClusterAction<'id>>,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<(), AllocFailure> {
        let Some(pos) = self.slices.iter().position(|s| s.slice_id == slice_id) else {
            return Ok(());
        };
        let Some(slice) = remove_shift(&mut self.slices, pos) else {
            return Ok(());
        };
        let peer_id = slice.peer_id;
        if let Some(&peer_idx) = sorted_map_get(self.peer_index.as_slice(), &peer_id) {
            if let Some(peer) = self.peers.get_mut(peer_idx) {
                peer.in_flight = peer.in_flight.saturating_sub(1);
            }
        }
        for &task_idx in slice.task_indices.as_slice() {
            if let Some(task) = self.tasks.get_mut(task_idx) {
                retain_copy(&mut task.active_slices, |&id| id != slice_id);
            }
        }
        slice.drop_with(alloc);
        try_push_linear(actions, ClusterAction::CancelSlice { peer_id, slice_id }, alloc)?;
        Ok(())
    }

    fn quarantine_peer<A: Allocator>(
        &mut self,
        now_ms: u64,
        peer_idx: usize,
        reason: QuarantineReason,
        actions: &mut UnmanagedVec<'id, ClusterAction<'id>>,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<(), AllocFailure> {
        let Some(peer) = self.peers.get_mut(peer_idx) else {
            return Ok(());
        };
        if peer.state == PeerState::Quarantined {
            return Ok(());
        }
        let peer_id = peer.desc.peer_id;
        peer.state = PeerState::Quarantined;
        peer.quarantine_reason = Some(reason);
        peer.in_flight = 0;

        self.stats.peers_quarantined = self.stats.peers_quarantined.saturating_add(1);
        try_push_linear(actions, ClusterAction::QuarantinePeer { peer_id, reason }, alloc)?;

        self.evict_peer_slices(peer_id, alloc);

        if self.check_all_peers_failed(Some(peer_id), actions, alloc)? {
            return Ok(());
        }
        self.dispatch_pending(now_ms, actions, alloc)?;
        Ok(())
    }

    fn evict_peer_slices<A: Allocator>(
        &mut self,
        peer_id: PeerId,
        alloc: &BrandedAlloc<'id, A>,
    ) {
        let mut idx = 0usize;
        while idx < self.slices.len() {
            let belongs = self
                .slices
                .get(idx)
                .is_some_and(|slice| slice.peer_id == peer_id);
            if belongs {
                if let Some(removed) = remove_shift(&mut self.slices, idx) {
                    for &task_idx in removed.task_indices.as_slice() {
                        if let Some(task) = self.tasks.get_mut(task_idx) {
                            retain_copy(&mut task.active_slices, |&id| id != removed.slice_id);
                            if task.completed.is_none() && task.active_slices.is_empty() {
                                task.pending = true;
                            }
                        }
                    }
                    removed.drop_with(alloc);
                }
            } else {
                idx += 1;
            }
        }
    }

    fn healthy_peer_count(&self) -> usize {
        let mut count = 0usize;
        for peer in self.peers.as_slice() {
            if peer.state == PeerState::Healthy {
                count += 1;
            }
        }
        count
    }

    fn check_all_peers_failed<A: Allocator>(
        &mut self,
        last_peer: Option<PeerId>,
        actions: &mut UnmanagedVec<'id, ClusterAction<'id>>,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<bool, AllocFailure> {
        if self.healthy_peer_count() > 0 {
            return Ok(false);
        }
        let mut first_unfinished = None;
        for task in self.tasks.as_slice() {
            if task.completed.is_none() {
                first_unfinished = Some(task.spec.task_id);
                break;
            }
        }
        let Some(task_id) = first_unfinished else {
            return Ok(false);
        };

        let mut quarantined_peers = 0usize;
        let mut disconnected_peers = 0usize;
        for peer in self.peers.as_slice() {
            match peer.state {
                PeerState::Quarantined => quarantined_peers += 1,
                PeerState::Disconnected => disconnected_peers += 1,
                PeerState::Healthy => {}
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
            alloc,
        )?;
        Ok(true)
    }

    fn fail_cluster<A: Allocator>(
        &mut self,
        err: ClusterError,
        actions: &mut UnmanagedVec<'id, ClusterAction<'id>>,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<(), AllocFailure> {
        self.outcome = ClusterOutcome::Failed(err);
        try_push_linear(actions, ClusterAction::ClusterFailed(err), alloc)?;
        Ok(())
    }

    fn dispatch_pending<A: Allocator>(
        &mut self,
        now_ms: u64,
        actions: &mut UnmanagedVec<'id, ClusterAction<'id>>,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<(), AllocFailure> {
        if self.outcome != ClusterOutcome::Running {
            return Ok(());
        }

        let mut pending_indices =
            LinearGuard::new(UnmanagedVec::<usize>::new(), |v: UnmanagedVec<'id, usize>| {
                v.free(alloc);
            });
        let mut idx = 0usize;
        while idx < self.tasks.len() {
            if let Some(task) = self.tasks.get(idx) {
                if task.completed.is_none() && task.pending {
                    pending_indices
                        .try_push(alloc, idx)
                        .map_err(|refused| refused.why)?;
                }
            }
            idx += 1;
        }

        if pending_indices.is_empty() {
            return Ok(());
        }

        self.sort_task_indices_lpt(&mut pending_indices);

        for &task_idx in pending_indices.as_slice() {
            let Some(peer_idx) = self.select_best_peer_for_task(task_idx) else {
                break;
            };
            self.dispatch_task_to_peer(now_ms, task_idx, peer_idx, false, actions, alloc)?;
        }

        Ok(())
    }

    /// Deterministic LPT order: descending `estimated_cost`, tie-break ascending `task_id`.
    fn sort_task_indices_lpt(&self, indices: &mut UnmanagedVec<'id, usize>) {
        indices.as_mut_slice().sort_unstable_by(|&a_idx, &b_idx| {
            match (self.tasks.get(a_idx), self.tasks.get(b_idx)) {
                (Some(a), Some(b)) => b
                    .spec
                    .estimated_cost
                    .cmp(&a.spec.estimated_cost)
                    .then_with(|| a.spec.task_id.cmp(&b.spec.task_id)),
                _ => Ordering::Equal,
            }
        });
    }

    /// Selects the highest-capacity available healthy peer not already executing `task_idx`.
    fn select_best_peer_for_task(&self, task_idx: usize) -> Option<usize> {
        let mut best_idx: Option<usize> = None;
        let mut best_idle = false;
        let mut best_score = 0u64;
        let mut best_peer_id = PeerId(u32::MAX);

        let mut idx = 0usize;
        while idx < self.peers.len() {
            if let Some(peer) = self.peers.get(idx) {
                let cap = usize::from(peer.desc.max_in_flight);
                if peer.state == PeerState::Healthy
                    && peer.in_flight < cap
                    && !self.peer_running_task(peer.desc.peer_id, task_idx)
                {
                    let is_idle = peer.in_flight == 0;
                    let free_slots_usize = cap.saturating_sub(peer.in_flight);
                    let free_slots = match u64::try_from(free_slots_usize) {
                        Ok(v) => v,
                        Err(_) => u64::MAX,
                    };
                    let score = u64::from(peer.desc.kind.effective_cores())
                        .saturating_mul(free_slots);
                    let better = match best_idx {
                        None => true,
                        Some(_) => {
                            (is_idle && !best_idle)
                                || (is_idle == best_idle
                                    && (score > best_score
                                        || (score == best_score
                                            && peer.desc.peer_id < best_peer_id)))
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
            idx += 1;
        }

        best_idx
    }

    fn peer_running_task(&self, peer_id: PeerId, task_idx: usize) -> bool {
        let Some(task) = self.tasks.get(task_idx) else {
            return false;
        };
        for &slice_id in task.active_slices.as_slice() {
            if self
                .slices
                .iter()
                .any(|s| s.slice_id == slice_id && s.peer_id == peer_id)
            {
                return true;
            }
        }
        false
    }

    fn dispatch_task_to_peer<A: Allocator>(
        &mut self,
        now_ms: u64,
        task_idx: usize,
        peer_idx: usize,
        is_hedge: bool,
        actions: &mut UnmanagedVec<'id, ClusterAction<'id>>,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<(), AllocFailure> {
        let slice_id = self.next_slice_id;
        self.next_slice_id = self.next_slice_id.saturating_add(1);

        let (peer_id, spec, unconfirmed, saved_count) = {
            let Some(peer) = self.peers.get(peer_idx) else {
                return Ok(());
            };
            let Some(task) = self.tasks.get(task_idx) else {
                return Ok(());
            };
            let mut missing = UnmanagedVec::new();
            let mut saved = 0u64;
            for &digest in task.required_blobs.as_slice() {
                if sorted_set_contains(peer.known_blobs.as_slice(), &digest) {
                    saved = saved.saturating_add(1);
                } else if let Err(refused) = missing.try_push(alloc, digest) {
                    missing.free(alloc);
                    return Err(refused.why);
                }
            }
            (peer.desc.peer_id, task.spec, missing, saved)
        };

        let mut task_indices = match UnmanagedVec::try_with_capacity_in(alloc, 1) {
            Ok(v) => v,
            Err(err) => {
                unconfirmed.free(alloc);
                return Err(err);
            }
        };
        if let Err(refused) = task_indices.try_push(alloc, task_idx) {
            task_indices.free(alloc);
            unconfirmed.free(alloc);
            return Err(refused.why);
        }

        if unconfirmed.is_empty() {
            unconfirmed.free(alloc);
            let mut req_tasks = match UnmanagedVec::try_with_capacity_in(alloc, 1) {
                Ok(v) => v,
                Err(err) => {
                    task_indices.free(alloc);
                    return Err(err);
                }
            };
            if let Err(refused) = req_tasks.try_push(alloc, spec) {
                req_tasks.free(alloc);
                task_indices.free(alloc);
                return Err(refused.why);
            }

            let active = ActiveSlice {
                slice_id,
                peer_id,
                task_indices,
                dispatched_at_ms: now_ms,
                phase: SlicePhase::Running,
            };
            if let Err(err) = try_push_linear(&mut self.slices, active, alloc) {
                req_tasks.free(alloc);
                return Err(err);
            }
            if let Err(err) = try_push_linear(
                actions,
                ClusterAction::SendFrame {
                    peer_id,
                    frame: WireFrame::TaskSliceRequest(TaskSliceRequest {
                        slice_id,
                        tasks: req_tasks,
                    }),
                },
                alloc,
            ) {
                if let Some(popped) = self.slices.pop() {
                    popped.drop_with(alloc);
                }
                return Err(err);
            }
        } else {
            let offered_for_wire = match try_clone_slice(unconfirmed.as_slice(), alloc) {
                Ok(v) => v,
                Err(err) => {
                    task_indices.free(alloc);
                    unconfirmed.free(alloc);
                    return Err(err);
                }
            };
            let offered_count = offered_for_wire.len();

            let active = ActiveSlice {
                slice_id,
                peer_id,
                task_indices,
                dispatched_at_ms: now_ms,
                phase: SlicePhase::AwaitingWantBlobs { offered_digests: unconfirmed },
            };
            if let Err(err) = try_push_linear(&mut self.slices, active, alloc) {
                offered_for_wire.free(alloc);
                return Err(err);
            }
            if let Err(err) = try_push_linear(
                actions,
                ClusterAction::SendFrame {
                    peer_id,
                    frame: WireFrame::HaveBlobsOffer(HaveBlobsOffer {
                        slice_id,
                        digests: offered_for_wire,
                    }),
                },
                alloc,
            ) {
                if let Some(popped) = self.slices.pop() {
                    popped.drop_with(alloc);
                }
                return Err(err);
            }

            let mut inc = 0usize;
            while inc < offered_count {
                self.stats.blobs_offered = self.stats.blobs_offered.saturating_add(1);
                inc += 1;
            }
        }

        if let Some(task) = self.tasks.get_mut(task_idx) {
            if let Err(refused) = task.active_slices.try_push(alloc, slice_id) {
                if let Some(popped) = self.slices.pop() {
                    popped.drop_with(alloc);
                }
                if let Some(act) = actions.pop() {
                    act.drop_with(alloc);
                }
                return Err(refused.why);
            }
            task.pending = false;
            task.last_peer = Some(peer_id);
        }
        if let Some(peer) = self.peers.get_mut(peer_idx) {
            peer.in_flight = peer.in_flight.saturating_add(1);
        }

        self.stats.blobs_dedup_saved = self.stats.blobs_dedup_saved.saturating_add(saved_count);
        self.stats.slices_dispatched = self.stats.slices_dispatched.saturating_add(1);
        if is_hedge {
            self.stats.hedges_triggered = self.stats.hedges_triggered.saturating_add(1);
        }

        Ok(())
    }
}
