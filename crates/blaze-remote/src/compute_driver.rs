//! Transport-agnostic live driver seam for [`blaze_compute_quic::ComputeCluster`] (`BZQC01`).
//!
//! Bridges the pure sans-IO [`ComputeCluster`] scheduler onto any stream/datagram transport
//! implementing [`ComputeTransport`] (live QUIC/HTTP3/LAN streams or the deterministic in-memory
//! [`SimComputeTransport`] harness):
//!
//! - [`BlobSource`] & [`MemBlobStore`]: zero-stored-allocator CAS read seam satisfying
//!   [`ClusterAction::ShipBlob`] without coupling to any concrete storage backend.
//! - [`ComputeTransport`]: minimal two-method wire seam (`send_frame` / `poll_event`) plus
//!   cancellation and peer-isolation hooks (`cancel_slice` / `close_peer`).
//! - [`ComputeSessionDriver`]: bounded tick loop (`run_wave_in` / `step_once_in`) driving the full
//!   `HaveBlobsOffer` -> `WantBlobsReply` -> `BlobChunk` -> `TaskSliceRequest` ->
//!   `SignedSliceResponse` -> `VerifiedSliceResponse` lifecycle through real `BZQC01` wire bytes
//!   with leak-free [`DropWith`] teardown on every frame and error path.
//! - [`SimComputeTransport`]: deterministic, allocator-free in-memory transport with simulated
//!   worker peers, configurable latency, packet drops, scheduled disconnects, and Byzantine fault
//!   modes.
//!
//! Provision the same allocation capability for the full session, including calls that grow
//! previously allocated buffers and the final `drop_with` of the cluster, store, and transport.

#![blaze::sans_io]
#![forbid(unsafe_code)]
#![deny(blaze::sans_io_core, blaze::std_use, blaze::implicit_allocator, blaze::process_static)]

use core::fmt;

use blaze_compute_quic::protocol::TaskSpec;
use blaze_compute_quic::{
    AUTH_TAG_LEN, BlobChunk, ClusterAction, ClusterError, ClusterEvent, ClusterOutcome,
    ClusterStats, ComputeCluster, Digest, MAX_BLOB_BYTES, MAX_FRAME_BYTES, PeerDescriptor, PeerId, ProtocolError,
    ResponseVerifier, SignedSliceResponse, TaskResultRecord, TaskSubmission, WantBlobsReply,
    WireFrame, WorkerKeyId, decode_frame, encode_frame, sign_slice_response_keyed_blake3,
};
use blaze_ids::{ContentId, b3};
use blaze_own::cap::Vec;
use blaze_own::{Alloc, AllocFailure, DropWith, LinearGuard, replace_linear};

/// Keep the element guarded until growth succeeds, including if the allocator unwinds.
fn try_push_linear<T>(
    #[blaze::consumes] vec: &mut Vec<T>,
    #[blaze::consumes] value: T,
) -> Result<(), AllocFailure>
using alloc: Alloc<'_>
where
    T: for<'a> DropWith<Alloc<'a>>,
{
    let value = LinearGuard::new(value, |v| v.drop_with(alloc));
    vec.try_reserve(1)?;
    vec.push(LinearGuard::dismiss(value));
    Ok(())
}

#[inline]
fn sorted_map_get<'a, K: Ord, V>(map: &'a [(K, V)], key: &K) -> Option<&'a V> {
    let at = map.binary_search_by(|(k, _)| k.cmp(key)).ok()?;
    map.get(at).map(|(_, v)| v)
}

// -----------------------------------------------------------------------------------------------
// Local CAS read seam & flat allocator-free MemBlobStore.
// -----------------------------------------------------------------------------------------------

/// Read-only content-addressed blob lookup used by [`ComputeSessionDriver`] to satisfy
/// [`ClusterAction::ShipBlob`] without coupling to a concrete store implementation.
pub trait BlobSource {
    /// Returns the raw bytes for `digest`, or `None` if absent.
    fn get_blob(&self, digest: &Digest) -> Option<&[u8]>;

    /// Returns `true` when `digest` is present in this store.
    #[inline]
    fn contains_blob(&self, digest: &Digest) -> bool {
        self.get_blob(digest).is_some()
    }
}

/// Flat, allocator-free content-addressed byte store backed by two [`Vec`] slabs:
/// one contiguous byte arena and one strictly sorted `(Digest, offset, len)` index.
#[blaze::linear]
#[derive(Debug, PartialEq, Eq)]
pub struct MemBlobStore {
    data: Vec<u8>,
    index: Vec<(Digest, u32, u32)>,
}

impl MemBlobStore {
    /// Creates an empty [`MemBlobStore`] with zero allocations.
    #[inline]
    pub const fn new() -> MemBlobStore {
        MemBlobStore { data: Vec::new(), index: Vec::new() }
    }

    /// Returns the number of distinct blobs stored.
    #[inline]
    pub fn len(&self) -> usize {
        self.index.len()
    }

    /// Returns `true` when no blobs are stored.
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.index.is_empty()
    }

    /// Hashes `bytes` with BLAKE3 and inserts them idempotently, returning their canonical [`Digest`].
    pub fn try_insert_bytes(
        &mut self,
        bytes: &[u8],
    ) -> Result<Digest, TransportError> using alloc: Alloc<'_> {
        let digest = b3::hash(bytes);
        self.insert_hashed(digest, bytes)?;
        Ok(digest)
    }

    /// Verifies the supplied digest even for duplicates before admitting bytes to the CAS.
    pub fn try_insert_verified(
        &mut self,
        digest: Digest,
        bytes: &[u8],
    ) -> Result<(), TransportError> using alloc: Alloc<'_> {
        let actual = b3::hash(bytes);
        if actual != digest {
            return Err(TransportError::Protocol(ProtocolError::BlobDigestMismatch {
                expected: digest,
                actual,
            }));
        }
        self.insert_hashed(digest, bytes)
    }

    fn insert_hashed(
        &mut self,
        digest: Digest,
        bytes: &[u8],
    ) -> Result<(), TransportError> using alloc: Alloc<'_> {
        // Every blob in this store must fit one BZQC01 BlobChunk.
        if bytes.len() > MAX_BLOB_BYTES {
            return Err(TransportError::Protocol(ProtocolError::BlobTooLarge {
                len: bytes.len(),
                limit: MAX_BLOB_BYTES,
            }));
        }
        let insert_at = match self.index.as_slice().binary_search_by(|(d, _, _)| d.cmp(&digest)) {
            Ok(_) => return Ok(()),
            Err(at) => at,
        };
        let old_len = self.data.len();
        let Ok(offset_u32) = u32::try_from(old_len) else {
            return Err(TransportError::LengthOverflow);
        };
        let Ok(len_u32) = u32::try_from(bytes.len()) else {
            return Err(TransportError::LengthOverflow);
        };
        if offset_u32.checked_add(len_u32).is_none() {
            return Err(TransportError::LengthOverflow);
        }
        if let Err(err) = self.data.try_extend_from_slice(bytes) {
            return Err(TransportError::Alloc(err));
        }
        if let Err(refused) =
            self.index.try_insert_shift(insert_at, (digest, offset_u32, len_u32))
        {
            self.data.truncate(old_len);
            return Err(TransportError::Alloc(refused.why));
        }
        Ok(())
    }
}

impl BlobSource for MemBlobStore {
    fn get_blob(&self, digest: &Digest) -> Option<&[u8]> {
        let at = self.index.as_slice().binary_search_by(|(d, _, _)| d.cmp(digest)).ok()?;
        let &(_, offset_u32, len_u32) = self.index.get(at)?;
        let start = usize::try_from(offset_u32).ok()?;
        let len = usize::try_from(len_u32).ok()?;
        let end = start.checked_add(len)?;
        self.data.as_slice().get(start..end)
    }
}

impl<'a> DropWith<Alloc<'a>> for MemBlobStore {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        let MemBlobStore { data, index } = self;
        let _g_index = LinearGuard::new(index, |v| v.drop_with(cx));
        data.drop_with(cx);
    }
}

// -----------------------------------------------------------------------------------------------
// Transport-agnostic ComputeTransport seam.
// -----------------------------------------------------------------------------------------------

/// Inbound event produced by [`ComputeTransport::poll_event`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum TransportEvent {
    /// A complete `BZQC01` wire frame from `peer_id` has been written into `out_buf`.
    FrameReceived { peer_id: PeerId },
    /// `peer_id` disconnected or its QUIC session terminated.
    PeerDisconnected { peer_id: PeerId },
}

/// Typed failure returned by [`ComputeTransport`] operations.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum TransportError {
    /// Target `peer_id` is not registered on this transport.
    UnknownPeer { peer_id: PeerId },
    /// Session for `peer_id` is closed or disconnected.
    PeerClosed { peer_id: PeerId },
    /// Outbound frame length exceeds [`MAX_FRAME_BYTES`].
    FrameTooLarge { len: usize, limit: usize },
    /// Bounded outbound queue cannot accept `needed` bytes right now.
    SendBufferFull { peer_id: PeerId, needed: usize, available: usize },
    /// Worker output buffer exceeded its bounded scratch capacity.
    OutputBufferFull { needed: usize, capacity: usize },
    /// Wire framing error inside a transport peer.
    Protocol(ProtocolError),
    /// Integer length arithmetic overflowed a bounded offset or count.
    LengthOverflow,
    /// Backing allocation refused by the caller's allocator.
    Alloc(AllocFailure),
}

impl fmt::Display for TransportError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            TransportError::UnknownPeer { peer_id } => {
                write!(f, "compute transport: unknown peer {peer_id}")
            }
            TransportError::PeerClosed { peer_id } => {
                write!(f, "compute transport: session closed for {peer_id}")
            }
            TransportError::FrameTooLarge { len, limit } => {
                write!(f, "compute transport: frame length {len} exceeds limit {limit}")
            }
            TransportError::SendBufferFull { peer_id, needed, available } => {
                write!(
                    f,
                    "compute transport: send buffer full for {peer_id} (needed {needed} bytes, available {available})"
                )
            }
            TransportError::OutputBufferFull { needed, capacity } => {
                write!(
                    f,
                    "compute transport: worker output buffer full (needed {needed} bytes, capacity {capacity})"
                )
            }
            TransportError::Protocol(err) => {
                write!(f, "compute transport: wire protocol error: {err}")
            }
            TransportError::LengthOverflow => {
                f.write_str("compute transport: wire or buffer length overflow")
            }
            TransportError::Alloc(err) => {
                write!(f, "compute transport: allocation failure: {err}")
            }
        }
    }
}

impl core::error::Error for TransportError {}

/// Transport-agnostic wire seam bridging [`ComputeCluster`] onto live QUIC/HTTP3/LAN streams or
/// deterministic in-memory simulation ([`SimComputeTransport`]).
pub trait ComputeTransport {
    /// Queues one canonical `BZQC01` wire frame for delivery to `peer`.
    fn send_frame(&mut self, peer: PeerId, bytes: &[u8]) -> Result<(), TransportError>;

    /// Polls for the next inbound transport event at monotonic time `now_ms`.
    ///
    /// When returning `Ok(Some(TransportEvent::FrameReceived { .. }))`, `out_buf` contains the
    /// exact raw `BZQC01` wire bytes of that frame (replacing any prior contents).
    fn poll_event(
        &mut self,
        now_ms: u64,
        out_buf: &mut Vec<u8>,
    ) -> Result<Option<TransportEvent>, TransportError> using alloc: Alloc<'_>;

    /// Notifies the transport that `slice_id` on `peer` was cancelled after a hedge win.
    fn cancel_slice(&mut self, _peer: PeerId, _slice_id: u64) {}

    /// Immediately closes `peer`'s transport session (e.g. after zero-trust quarantine).
    fn close_peer(&mut self, _peer: PeerId) {}
}

// -----------------------------------------------------------------------------------------------
// ComputeSessionDriver: bounded sans-IO driver loop over ComputeCluster + ComputeTransport.
// -----------------------------------------------------------------------------------------------

/// Explicit bounded execution limits for [`ComputeSessionDriver`] (Rule #18).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct DriverConfig {
    /// Maximum clock ticks permitted during one [`ComputeSessionDriver::run_wave_in`] call.
    pub max_ticks: u32,
    /// Monotonic millisecond increment per tick inside [`ComputeSessionDriver::run_wave_in`].
    pub tick_step_ms: u64,
    /// Maximum inbound transport events drained per [`ComputeSessionDriver::step_once_in`] call.
    pub max_events_per_step: u32,
}

impl DriverConfig {
    /// Sensible bounded defaults for LAN/fleet waves and deterministic simulation.
    pub const DEFAULT: DriverConfig =
        DriverConfig { max_ticks: 4_096, tick_step_ms: 5, max_events_per_step: 256 };
}

/// Deterministic counters accumulated by [`ComputeSessionDriver`].
#[derive(Clone, Copy, PartialEq, Eq, Default, Debug)]
pub struct DriverStats {
    pub ticks: u64,
    pub frames_sent: u64,
    pub frames_received: u64,
    pub bytes_sent: u64,
    pub bytes_received: u64,
    pub blobs_shipped: u64,
    pub slices_cancelled: u64,
    pub peers_quarantined: u64,
    pub tasks_completed: u64,
}

/// Typed failure returned by [`ComputeSessionDriver`] without silent fallback (Rule #3).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum DriverError {
    /// Underlying [`ComputeCluster`] transitioned to a terminal failure (`DeadlineExceeded`,
    /// `AllPeersFailed`, `TooManyTasks`, etc.).
    Cluster(ClusterError),
    /// Transport send or poll failed.
    Transport(TransportError),
    /// Encoding an outbound `BZQC01` wire frame failed.
    WireEncode { peer_id: PeerId, error: ProtocolError },
    /// Decoding an inbound `BZQC01` wire frame failed (peer session closed before returning).
    WireDecode { peer_id: PeerId, error: ProtocolError },
    /// Local [`BlobSource`] did not hold a blob requested by [`ClusterAction::ShipBlob`].
    MissingBlob { peer_id: PeerId, slice_id: u64, digest: Digest },
    /// Wave neither completed nor failed within [`DriverConfig::max_ticks`] (Rule #18).
    TickBudgetExhausted { ticks: u32, now_ms: u64 },
    /// Backing allocation refused by the caller's allocator.
    Alloc(AllocFailure),
}

impl fmt::Display for DriverError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            DriverError::Cluster(err) => write!(f, "compute driver: cluster failed: {err}"),
            DriverError::Transport(err) => write!(f, "compute driver: {err}"),
            DriverError::WireEncode { peer_id, error } => {
                write!(f, "compute driver: failed to encode BZQC01 frame for {peer_id}: {error}")
            }
            DriverError::WireDecode { peer_id, error } => {
                write!(f, "compute driver: failed to decode BZQC01 frame from {peer_id}: {error}")
            }
            DriverError::MissingBlob { peer_id, slice_id, digest } => {
                write!(
                    f,
                    "compute driver: local CAS missing blob {} requested for {peer_id} slice {slice_id}",
                    ContentId(*digest)
                )
            }
            DriverError::TickBudgetExhausted { ticks, now_ms } => {
                write!(
                    f,
                    "compute driver: wave did not finish within bounded {ticks} ticks (now_ms={now_ms})"
                )
            }
            DriverError::Alloc(err) => write!(f, "compute driver: allocation failure: {err}"),
        }
    }
}

impl core::error::Error for DriverError {}

/// Pure sans-IO session driver connecting [`ComputeCluster`] to any [`ComputeTransport`] and
/// [`BlobSource`] with zero stored allocators and bounded tick loops.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ComputeSessionDriver {
    config: DriverConfig,
    stats: DriverStats,
}

impl ComputeSessionDriver {
    /// Creates a new [`ComputeSessionDriver`] with explicit bounded `config`.
    #[inline]
    pub const fn new(config: DriverConfig) -> ComputeSessionDriver {
        let max_ticks = if config.max_ticks == 0 { 1 } else { config.max_ticks };
        let max_events_per_step =
            if config.max_events_per_step == 0 { 1 } else { config.max_events_per_step };
        ComputeSessionDriver {
            config: DriverConfig {
                max_ticks,
                tick_step_ms: config.tick_step_ms,
                max_events_per_step,
            },
            stats: DriverStats {
                ticks: 0,
                frames_sent: 0,
                frames_received: 0,
                bytes_sent: 0,
                bytes_received: 0,
                blobs_shipped: 0,
                slices_cancelled: 0,
                peers_quarantined: 0,
                tasks_completed: 0,
            },
        }
    }

    /// Returns the normalized bounded driver configuration.
    #[inline]
    pub const fn config(&self) -> DriverConfig {
        self.config
    }

    /// Returns deterministic driver counters accumulated across calls.
    #[inline]
    pub const fn stats(&self) -> DriverStats {
        self.stats
    }

    /// Registers `desc` into `cluster` at `now_ms` and dispatches any immediately emitted actions
    /// over `transport`.
    pub fn join_peer_in<T, B, V>(
        &mut self,
        #[blaze::consumes] cluster: &mut ComputeCluster,
        now_ms: u64,
        desc: PeerDescriptor,
        #[blaze::consumes] transport: &mut T,
        blobs: &B,
        verifier: &V,
    ) -> Result<ClusterOutcome, DriverError> using alloc: Alloc<'_>
    where
        T: ComputeTransport,
        B: BlobSource,
        V: ResponseVerifier,
    {
        let actions = match cluster.step(now_ms, ClusterEvent::PeerJoined(desc), verifier) {
            Ok(actions) => actions,
            Err(err) => return Err(DriverError::Alloc(err)),
        };
        self.dispatch_actions_in(actions, transport, blobs)
    }

    /// Executes every outbound [`ClusterAction`] in `actions` over `transport` and `blobs`,
    /// tearing down all remaining linear frames cleanly via `alloc` on any error path.
    pub fn dispatch_actions_in<T, B>(
        &mut self,
        #[blaze::consumes] actions: Vec<ClusterAction>,
        transport: &mut T,
        blobs: &B,
    ) -> Result<ClusterOutcome, DriverError> using alloc: Alloc<'_>
    where
        T: ComputeTransport,
        B: BlobSource,
    {
        let mut wire_out = LinearGuard::new(Vec::<u8>::new(), |v| v.drop_with(alloc));
        let mut blob_scratch = LinearGuard::new(Vec::<u8>::new(), |v| v.drop_with(alloc));
        self.dispatch_actions_with_scratch_in(
            actions,
            transport,
            blobs,
            &mut wire_out,
            &mut blob_scratch,
        )
    }

    /// Advances `cluster` by one bounded step at explicit monotonic clock `now_ms`:
    /// drains up to [`DriverConfig::max_events_per_step`] inbound transport events, decodes and
    /// delivers each `BZQC01` frame through `verifier`, dispatches outbound actions, and runs one
    /// [`ClusterEvent::Tick`] to evaluate straggler hedging and hard deadlines.
    pub fn step_once_in<T, B, V>(
        &mut self,
        cluster: &mut ComputeCluster,
        now_ms: u64,
        transport: &mut T,
        blobs: &B,
        verifier: &V,
    ) -> Result<ClusterOutcome, DriverError> using alloc: Alloc<'_>
    where
        T: ComputeTransport,
        B: BlobSource,
        V: ResponseVerifier,
    {
        let mut wire_in = LinearGuard::new(Vec::<u8>::new(), |v| v.drop_with(alloc));
        let mut wire_out = LinearGuard::new(Vec::<u8>::new(), |v| v.drop_with(alloc));
        let mut blob_scratch = LinearGuard::new(Vec::<u8>::new(), |v| v.drop_with(alloc));
        self.step_once_with_scratch_in(
            cluster,
            now_ms,
            transport,
            blobs,
            verifier,
            &mut wire_in,
            &mut wire_out,
            &mut blob_scratch,
        )
    }

    /// Submits `tasks` at `start_ms` and drives `cluster` over `transport` through its full
    /// Merkle-dedup, execution, hedging, quarantine, and verification lifecycle until completion
    /// or typed terminal failure within [`DriverConfig::max_ticks`] bounded ticks.
    pub fn run_wave_in<T, B, V>(
        &mut self,
        #[blaze::consumes] cluster: &mut ComputeCluster,
        start_ms: u64,
        #[blaze::consumes] tasks: Vec<TaskSubmission>,
        #[blaze::consumes] transport: &mut T,
        blobs: &B,
        verifier: &V,
    ) -> Result<ClusterStats, DriverError> using alloc: Alloc<'_>
    where
        T: ComputeTransport,
        B: BlobSource,
        V: ResponseVerifier,
    {
        let mut wire_in = LinearGuard::new(Vec::<u8>::new(), |v| v.drop_with(alloc));
        let mut wire_out = LinearGuard::new(Vec::<u8>::new(), |v| v.drop_with(alloc));
        let mut blob_scratch = LinearGuard::new(Vec::<u8>::new(), |v| v.drop_with(alloc));

        let initial_actions =
            match cluster.step(start_ms, ClusterEvent::SubmitTasks(tasks), verifier) {
                Ok(actions) => actions,
                Err(err) => return Err(DriverError::Alloc(err)),
            };
        let initial_outcome = self.dispatch_actions_with_scratch_in(
            initial_actions,
            transport,
            blobs,
            &mut wire_out,
            &mut blob_scratch,
        )?;
        match initial_outcome {
            ClusterOutcome::Completed => return Ok(cluster.stats()),
            ClusterOutcome::Failed(err) => return Err(DriverError::Cluster(err)),
            ClusterOutcome::Running => {}
        }

        let mut now_ms = start_ms;
        let mut tick_count = 0u32;
        while tick_count < self.config.max_ticks {
            let outcome = self.step_once_with_scratch_in(
                cluster,
                now_ms,
                transport,
                blobs,
                verifier,
                &mut wire_in,
                &mut wire_out,
                &mut blob_scratch,
            )?;
            match outcome {
                ClusterOutcome::Completed => return Ok(cluster.stats()),
                ClusterOutcome::Failed(err) => return Err(DriverError::Cluster(err)),
                ClusterOutcome::Running => {}
            }
            now_ms = now_ms.saturating_add(self.config.tick_step_ms);
            tick_count = tick_count.saturating_add(1);
        }

        Err(DriverError::TickBudgetExhausted { ticks: tick_count, now_ms })
    }

    fn step_once_with_scratch_in<T, B, V>(
        &mut self,
        cluster: &mut ComputeCluster,
        now_ms: u64,
        transport: &mut T,
        blobs: &B,
        verifier: &V,
        wire_in: &mut Vec<u8>,
        wire_out: &mut Vec<u8>,
        blob_scratch: &mut Vec<u8>,
    ) -> Result<ClusterOutcome, DriverError> using alloc: Alloc<'_>
    where
        T: ComputeTransport,
        B: BlobSource,
        V: ResponseVerifier,
    {
        match cluster.outcome() {
            ClusterOutcome::Completed => return Ok(ClusterOutcome::Completed),
            ClusterOutcome::Failed(err) => return Err(DriverError::Cluster(err)),
            ClusterOutcome::Running => {}
        }

        let mut polled = 0u32;
        while polled < self.config.max_events_per_step {
            let event_opt = match transport.poll_event(now_ms, wire_in) {
                Ok(ev) => ev,
                Err(err) => return Err(DriverError::Transport(err)),
            };
            let Some(transport_event) = event_opt else {
                break;
            };
            polled = polled.saturating_add(1);

            let cluster_event = match transport_event {
                TransportEvent::PeerDisconnected { peer_id } => {
                    ClusterEvent::PeerDisconnected { peer_id }
                }
                TransportEvent::FrameReceived { peer_id } => {
                    let recv_len = match u64::try_from(wire_in.len()) {
                        Ok(n) => n,
                        Err(_) => u64::MAX,
                    };
                    self.stats.frames_received = self.stats.frames_received.saturating_add(1);
                    self.stats.bytes_received = self.stats.bytes_received.saturating_add(recv_len);
                    let frame = match decode_frame(wire_in.as_slice()) {
                        Ok(frame) => frame,
                        Err(error) => {
                            transport.close_peer(peer_id);
                            return Err(DriverError::WireDecode { peer_id, error });
                        }
                    };
                    ClusterEvent::FrameReceived { peer_id, frame }
                }
            };

            let actions = match cluster.step(now_ms, cluster_event, verifier) {
                Ok(actions) => actions,
                Err(err) => return Err(DriverError::Alloc(err)),
            };
            let step_outcome = self.dispatch_actions_with_scratch_in(
                actions,
                transport,
                blobs,
                wire_out,
                blob_scratch,
            )?;
            match step_outcome {
                ClusterOutcome::Completed => return Ok(ClusterOutcome::Completed),
                ClusterOutcome::Failed(err) => return Err(DriverError::Cluster(err)),
                ClusterOutcome::Running => {}
            }
        }

        let tick_actions = match cluster.step(now_ms, ClusterEvent::Tick, verifier) {
            Ok(actions) => actions,
            Err(err) => return Err(DriverError::Alloc(err)),
        };
        self.stats.ticks = self.stats.ticks.saturating_add(1);
        let tick_outcome = self.dispatch_actions_with_scratch_in(
            tick_actions,
            transport,
            blobs,
            wire_out,
            blob_scratch,
        )?;
        match tick_outcome {
            ClusterOutcome::Completed => Ok(ClusterOutcome::Completed),
            ClusterOutcome::Failed(err) => Err(DriverError::Cluster(err)),
            ClusterOutcome::Running => match cluster.outcome() {
                ClusterOutcome::Running => Ok(ClusterOutcome::Running),
                ClusterOutcome::Completed => Ok(ClusterOutcome::Completed),
                ClusterOutcome::Failed(err) => Err(DriverError::Cluster(err)),
            },
        }
    }

    fn dispatch_actions_with_scratch_in<T, B>(
        &mut self,
        #[blaze::consumes] actions: Vec<ClusterAction>,
        transport: &mut T,
        blobs: &B,
        wire_out: &mut Vec<u8>,
        blob_scratch: &mut Vec<u8>,
    ) -> Result<ClusterOutcome, DriverError> using alloc: Alloc<'_>
    where
        T: ComputeTransport,
        B: BlobSource,
    {
        // Reverse so `pop()` visits actions in canonical FIFO order while LinearGuard guarantees
        // every remaining linear frame is torn down cleanly on any error or panic.
        let mut actions_guard = LinearGuard::new(actions, |v| v.drop_with_alloc_elems(alloc));
        actions_guard.reverse();

        let mut outcome = ClusterOutcome::Running;

        while let Some(action) = actions_guard.pop() {
            match action {
                ClusterAction::SendFrame { peer_id, frame } => {
                    let frame = LinearGuard::new(frame, |v| v.drop_with(alloc));
                    wire_out.clear();
                    let encode_res = frame.encode_into(wire_out);
                    drop(frame);
                    if let Err(error) = encode_res {
                        return Err(DriverError::WireEncode { peer_id, error });
                    }
                    if let Err(err) = transport.send_frame(peer_id, wire_out.as_slice()) {
                        return Err(DriverError::Transport(err));
                    }
                    let sent_len = match u64::try_from(wire_out.len()) {
                        Ok(n) => n,
                        Err(_) => u64::MAX,
                    };
                    self.stats.frames_sent = self.stats.frames_sent.saturating_add(1);
                    self.stats.bytes_sent = self.stats.bytes_sent.saturating_add(sent_len);
                }
                ClusterAction::ShipBlob { peer_id, slice_id, digest } => {
                    action.drop_with(alloc);
                    let Some(raw_blob) = blobs.get_blob(&digest) else {
                        return Err(DriverError::MissingBlob { peer_id, slice_id, digest });
                    };
                    if raw_blob.len() > MAX_BLOB_BYTES {
                        return Err(DriverError::WireEncode {
                            peer_id,
                            error: ProtocolError::BlobTooLarge { len: raw_blob.len(), limit: MAX_BLOB_BYTES },
                        });
                    }
                    blob_scratch.clear();
                    if let Err(err) = blob_scratch.try_extend_from_slice(raw_blob) {
                        return Err(DriverError::Alloc(err));
                    }
                    let chunk_bytes = replace_linear(blob_scratch, Vec::new());
                    let chunk = LinearGuard::new(
                        BlobChunk { digest, bytes: chunk_bytes },
                        |v| v.drop_with(alloc),
                    );
                    chunk.verify_digest()
                        .map_err(|error| DriverError::WireEncode { peer_id, error })?;
                    let frame = LinearGuard::new(
                        WireFrame::BlobChunk(LinearGuard::dismiss(chunk)),
                        |v| v.drop_with(alloc),
                    );
                    wire_out.clear();
                    let encode_res = frame.encode_into(wire_out);
                    match LinearGuard::dismiss(frame) {
                        WireFrame::BlobChunk(BlobChunk { bytes, .. }) => {
                            let placeholder = replace_linear(blob_scratch, bytes);
                            placeholder.drop_with(alloc);
                        }
                        WireFrame::HaveBlobsOffer(msg) => msg.drop_with(alloc),
                        WireFrame::WantBlobsReply(msg) => msg.drop_with(alloc),
                        WireFrame::TaskSliceRequest(req) => req.drop_with(alloc),
                        WireFrame::SignedSliceResponse(resp) => resp.drop_with(alloc),
                    }
                    if let Err(error) = encode_res {
                        return Err(DriverError::WireEncode { peer_id, error });
                    }
                    if let Err(err) = transport.send_frame(peer_id, wire_out.as_slice()) {
                        return Err(DriverError::Transport(err));
                    }
                    let sent_len = match u64::try_from(wire_out.len()) {
                        Ok(n) => n,
                        Err(_) => u64::MAX,
                    };
                    self.stats.blobs_shipped = self.stats.blobs_shipped.saturating_add(1);
                    self.stats.frames_sent = self.stats.frames_sent.saturating_add(1);
                    self.stats.bytes_sent = self.stats.bytes_sent.saturating_add(sent_len);
                }
                ClusterAction::CancelSlice { peer_id, slice_id } => {
                    action.drop_with(alloc);
                    transport.cancel_slice(peer_id, slice_id);
                    self.stats.slices_cancelled = self.stats.slices_cancelled.saturating_add(1);
                }
                ClusterAction::QuarantinePeer { peer_id, reason: _ } => {
                    action.drop_with(alloc);
                    transport.close_peer(peer_id);
                    self.stats.peers_quarantined = self.stats.peers_quarantined.saturating_add(1);
                }
                ClusterAction::TaskCompleted { task_id: _, peer_id: _, output_digest: _ } => {
                    action.drop_with(alloc);
                    self.stats.tasks_completed = self.stats.tasks_completed.saturating_add(1);
                }
                ClusterAction::ClusterCompleted => {
                    action.drop_with(alloc);
                    outcome = ClusterOutcome::Completed;
                }
                ClusterAction::ClusterFailed(err) => {
                    action.drop_with(alloc);
                    return Err(DriverError::Cluster(err));
                }
            }
        }

        drop(actions_guard);
        Ok(outcome)
    }
}

// -----------------------------------------------------------------------------------------------
// Deterministic in-memory SimComputeTransport (zero stored allocators, DropWith).
// -----------------------------------------------------------------------------------------------

/// Deterministic honest or Byzantine fault behavior for one simulated worker peer.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SimByzantineMode {
    /// Honest execution: hashes output bytes and signs with the peer's registered key.
    Honest,
    /// Corrupts the authentication tag (caught by [`blaze_compute_quic::KeyedBlake3Verifier`]).
    ForgeSignature,
    /// Mutates output payload bytes without updating `output_digest` (caught by BLAKE3 check).
    CorruptOutputBytes,
    /// Reports an unrequested `task_id` in the signed response.
    UnexpectedTaskId,
    /// Drops the final requested task record from the signed response.
    OmitTaskResult,
    /// Corrupts the `BZQC01` wire header magic before sending bytes back to the coordinator.
    CorruptWireMagic,
}

/// Configuration for one simulated compute worker inside [`SimComputeTransport`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct SimPeerConfig {
    pub peer_id: PeerId,
    pub worker_key_id: WorkerKeyId,
    pub signing_key: Digest,
    pub worker_cores: u16,
    /// Deterministic response latency in milliseconds.
    pub latency_ms: u64,
    /// Number of inbound `TaskSliceRequest` frames silently dropped to simulate packet loss.
    pub drop_slice_requests: u32,
    /// Number of inbound `HaveBlobsOffer` frames silently dropped.
    pub drop_blob_offers: u32,
    /// Optional monotonic timestamp at which this peer disconnects mid-flight.
    pub disconnect_at_ms: Option<u64>,
    /// Honest or Byzantine behavior mode.
    pub behavior: SimByzantineMode,
}

impl SimPeerConfig {
    /// Constructs a healthy, honest simulated peer with zero packet drops and no scheduled
    /// disconnect.
    #[inline]
    pub const fn honest(
        peer_id: PeerId,
        worker_key_id: WorkerKeyId,
        signing_key: Digest,
        worker_cores: u16,
        latency_ms: u64,
    ) -> SimPeerConfig {
        SimPeerConfig {
            peer_id,
            worker_key_id,
            signing_key,
            worker_cores,
            latency_ms,
            drop_slice_requests: 0,
            drop_blob_offers: 0,
            disconnect_at_ms: None,
            behavior: SimByzantineMode::Honest,
        }
    }
}

/// Explicit bounded buffer capacities for [`SimComputeTransport`] (Rule #18).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct SimTransportConfig {
    /// Byte capacity of the pre-allocated zero-alloc outbound send staging arena.
    pub send_arena_bytes: usize,
    /// Maximum frames staged between `send_frame` calls and the next `poll_event`.
    pub send_queue_slots: usize,
    /// Scratch byte capacity handed to the worker task closure per task.
    pub worker_output_scratch_bytes: usize,
}

impl SimTransportConfig {
    /// Default bounded capacities for deterministic simulation tests.
    pub const DEFAULT: SimTransportConfig = SimTransportConfig {
        send_arena_bytes: 128 * 1024,
        send_queue_slots: 128,
        worker_output_scratch_bytes: 16 * 1024,
    };
}

/// Statically dispatched byte sink handed to a simulated worker task closure.
///
/// Writes into the transport's pre-allocated scratch buffer (zero `dyn`, zero stored allocator,
/// zero per-task heap allocation).
pub struct SimOutputBuf<'a> {
    buf: &'a mut [u8],
    len: usize,
}

impl<'a> SimOutputBuf<'a> {
    /// Appends `bytes` into the output buffer, returning [`TransportError::OutputBufferFull`] if
    /// capacity would be exceeded.
    pub fn write(&mut self, bytes: &[u8]) -> Result<(), TransportError> {
        let Some(end) = self.len.checked_add(bytes.len()) else {
            return Err(TransportError::LengthOverflow);
        };
        let Some(dst) = self.buf.get_mut(self.len..end) else {
            return Err(TransportError::OutputBufferFull {
                needed: end,
                capacity: self.buf.len(),
            });
        };
        dst.copy_from_slice(bytes);
        self.len = end;
        Ok(())
    }

    /// Returns the bytes written so far.
    #[inline]
    pub fn as_slice(&self) -> &[u8] {
        match self.buf.get(..self.len) {
            Some(s) => s,
            None => &[],
        }
    }

    /// Returns the number of bytes written so far.
    #[inline]
    pub const fn len(&self) -> usize {
        self.len
    }

    /// Returns `true` when zero bytes have been written.
    #[inline]
    pub const fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Returns the total byte capacity of this scratch buffer.
    #[inline]
    pub const fn capacity(&self) -> usize {
        self.buf.len()
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct SendSlot {
    peer_id: PeerId,
    offset: u32,
    len: u32,
    slice_hint: Option<u64>,
    cancelled: bool,
}

impl SendSlot {
    const EMPTY: SendSlot = SendSlot {
        peer_id: PeerId(0), offset: 0, len: 0, slice_hint: None, cancelled: false,
    };
}

#[blaze::linear]
struct SimPeer {
    config: SimPeerConfig,
    closed: bool,
    disconnect_emitted: bool,
    remaining_drop_slices: u32,
    remaining_drop_offers: u32,
    cas: MemBlobStore,
    frames_received: u64,
    blobs_received: u64,
    duplicate_blobs_received: u64,
    slices_executed: u64,
    slices_cancelled: u64,
}

impl SimPeer {
    const fn new(config: SimPeerConfig) -> SimPeer {
        SimPeer {
            config,
            closed: false,
            disconnect_emitted: false,
            remaining_drop_slices: config.drop_slice_requests,
            remaining_drop_offers: config.drop_blob_offers,
            cas: MemBlobStore::new(),
            frames_received: 0,
            blobs_received: 0,
            duplicate_blobs_received: 0,
            slices_executed: 0,
            slices_cancelled: 0,
        }
    }
}

impl<'a> DropWith<Alloc<'a>> for SimPeer {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        self.cas.drop_with(cx);
    }
}

#[blaze::linear]
struct InFlightReply {
    cancelled: bool,
    seq: u64,
    deliver_at_ms: u64,
    peer_id: PeerId,
    slice_id: Option<u64>,
    bytes: Vec<u8>,
}

impl<'a> DropWith<Alloc<'a>> for InFlightReply {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        self.bytes.drop_with(cx);
    }
}

/// Deterministic in-memory [`ComputeTransport`] with simulated worker peers, real `BZQC01`
/// wire encode/decode, per-peer Merkle CAS, latency, packet drops, scheduled disconnects, and
/// Byzantine response corruption.
///
/// Stores **zero allocators**; every backing buffer is torn down cleanly via [`DropWith`].
#[blaze::linear]
pub struct SimComputeTransport<F> {
    send_arena: Vec<u8>,
    send_write_pos: usize,
    send_slots: Vec<SendSlot>,
    send_slot_count: usize,
    worker_scratch: Vec<u8>,
    peers: Vec<SimPeer>,
    peer_index: Vec<(PeerId, usize)>,
    in_flight: Vec<InFlightReply>,
    next_seq: u64,
    executor: F,
}

impl<'a, F> DropWith<Alloc<'a>> for SimComputeTransport<F> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        let SimComputeTransport {
            send_arena,
            send_slots,
            worker_scratch,
            peers,
            peer_index,
            in_flight,
            ..
        } = self;
        let _g_in_flight = LinearGuard::new(in_flight, |v| v.drop_with_alloc_elems(cx));
        let _g_peer_index = LinearGuard::new(peer_index, |v| v.drop_with(cx));
        let _g_peers = LinearGuard::new(peers, |v| v.drop_with_alloc_elems(cx));
        let _g_scratch = LinearGuard::new(worker_scratch, |v| v.drop_with(cx));
        let _g_slots = LinearGuard::new(send_slots, |v| v.drop_with(cx));
        send_arena.drop_with(cx);
    }
}

impl<F> SimComputeTransport<F>
where
    F: FnMut(&TaskSpec, &MemBlobStore, &mut SimOutputBuf<'_>) -> Result<(), TransportError>,
{
    /// Constructs a bounded [`SimComputeTransport`] backed by `alloc`, pre-sizing the zero-alloc
    /// send staging arena and worker output scratch buffer.
    pub fn try_new_in(
        config: SimTransportConfig,
        executor: F,
    ) -> Result<SimComputeTransport<F>, TransportError> using alloc: Alloc<'_> {
        let arena_cap = if config.send_arena_bytes == 0 { 1 } else { config.send_arena_bytes };
        let slots_cap = if config.send_queue_slots == 0 { 1 } else { config.send_queue_slots };
        let scratch_cap = if config.worker_output_scratch_bytes == 0 {
            1
        } else {
            config.worker_output_scratch_bytes
        };

        let mut send_arena = LinearGuard::new(Vec::new(), |v: Vec<u8>| {
            v.drop_with(alloc);
        });
        if let Err(err) = send_arena.try_resize(arena_cap, 0u8) {
            return Err(TransportError::Alloc(err));
        }

        let mut send_slots =
            LinearGuard::new(Vec::new(), |v: Vec<SendSlot>| {
                v.drop_with(alloc);
            });
        if let Err(err) = send_slots.try_resize(slots_cap, SendSlot::EMPTY) {
            return Err(TransportError::Alloc(err));
        }

        let mut worker_scratch = LinearGuard::new(Vec::new(), |v: Vec<u8>| {
            v.drop_with(alloc);
        });
        if let Err(err) = worker_scratch.try_resize(scratch_cap, 0u8) {
            return Err(TransportError::Alloc(err));
        }

        Ok(SimComputeTransport {
            send_arena: LinearGuard::dismiss(send_arena),
            send_write_pos: 0,
            send_slots: LinearGuard::dismiss(send_slots),
            send_slot_count: 0,
            worker_scratch: LinearGuard::dismiss(worker_scratch),
            peers: Vec::new(),
            peer_index: Vec::new(),
            in_flight: Vec::new(),
            next_seq: 1,
            executor,
        })
    }

    /// Registers a simulated worker peer described by `config`.
    pub fn try_add_peer(
        &mut self,
        config: SimPeerConfig,
    ) -> Result<(), TransportError> using alloc: Alloc<'_> {
        let peer_id = config.peer_id;
        let insert_at = match self.peer_index.binary_search_by_key(&peer_id, |(id, _)| *id) {
            Ok(at) => {
                let Some(peer) = self.peer_index.get(at)
                    .and_then(|&(_, idx)| self.peers.get_mut_at(idx))
                else {
                    return Err(TransportError::UnknownPeer { peer_id });
                };
                peer.config = config;
                peer.closed = false;
                peer.disconnect_emitted = false;
                peer.remaining_drop_slices = config.drop_slice_requests;
                peer.remaining_drop_offers = config.drop_blob_offers;
                return Ok(());
            }
            Err(at) => at,
        };

        let slot_idx = self.peers.len();
        if let Err(err) = try_push_linear(&mut self.peers, SimPeer::new(config)) {
            return Err(TransportError::Alloc(err));
        }
        if let Err(refused) =
            self.peer_index.try_insert_shift(insert_at, (peer_id, slot_idx))
        {
            if let Some(popped) = self.peers.pop() {
                popped.drop_with(alloc);
            }
            return Err(TransportError::Alloc(refused.why));
        }
        Ok(())
    }

    /// Returns total `BZQC01` wire frames received by `peer_id`.
    pub fn peer_frames_received(&self, peer_id: PeerId) -> u64 {
        let Some(&idx) = sorted_map_get(self.peer_index.as_slice(), &peer_id) else {
            return 0;
        };
        match self.peers.get(idx) {
            Some(peer) => peer.frames_received,
            None => 0,
        }
    }

    /// Returns total duplicate [`BlobChunk`] frames received across all simulated peers.
    pub fn duplicate_blobs_received(&self) -> u64 {
        let mut total = 0u64;
        for peer in self.peers.as_slice() {
            total = total.saturating_add(peer.duplicate_blobs_received);
        }
        total
    }

    /// Returns total [`BlobChunk`] frames received across all simulated peers.
    pub fn total_blobs_received(&self) -> u64 {
        let mut total = 0u64;
        for peer in self.peers.as_slice() {
            total = total.saturating_add(peer.blobs_received);
        }
        total
    }

    /// Returns the number of task slices executed by `peer_id`.
    pub fn peer_slices_executed(&self, peer_id: PeerId) -> u64 {
        let Some(&idx) = sorted_map_get(self.peer_index.as_slice(), &peer_id) else {
            return 0;
        };
        match self.peers.get(idx) {
            Some(peer) => peer.slices_executed,
            None => 0,
        }
    }

    /// Returns the number of slice cancellations received by `peer_id`.
    pub fn peer_slices_cancelled(&self, peer_id: PeerId) -> u64 {
        let Some(&idx) = sorted_map_get(self.peer_index.as_slice(), &peer_id) else {
            return 0;
        };
        match self.peers.get(idx) {
            Some(peer) => peer.slices_cancelled,
            None => 0,
        }
    }

    /// Returns `true` if `peer_id`'s simulated session is closed.
    pub fn peer_is_closed(&self, peer_id: PeerId) -> bool {
        let Some(&idx) = sorted_map_get(self.peer_index.as_slice(), &peer_id) else {
            return false;
        };
        match self.peers.get(idx) {
            Some(peer) => peer.closed,
            None => false,
        }
    }

    fn should_drop_in_flight(&self, peer_id: PeerId) -> bool {
        let Some(&peer_idx) = sorted_map_get(self.peer_index.as_slice(), &peer_id) else {
            return true;
        };
        let Some(peer) = self.peers.get(peer_idx) else {
            return true;
        };
        peer.closed
    }

    fn drain_send_queue(
        &mut self,
        now_ms: u64,
    ) -> Result<(), TransportError> using alloc: Alloc<'_> {
        let slot_count = self.send_slot_count;
        let mut idx = 0usize;
        let mut drain_err: Option<TransportError> = None;

        while idx < slot_count {
            let Some(&slot) = self.send_slots.get(idx) else {
                break;
            };
            let Ok(start) = usize::try_from(slot.offset) else {
                drain_err = Some(TransportError::LengthOverflow);
                break;
            };
            let Ok(len) = usize::try_from(slot.len) else {
                drain_err = Some(TransportError::LengthOverflow);
                break;
            };
            let Some(end) = start.checked_add(len) else {
                drain_err = Some(TransportError::LengthOverflow);
                break;
            };
            let Some(raw) = self.send_arena.as_slice().get(start..end) else {
                drain_err = Some(TransportError::LengthOverflow);
                break;
            };
            let frame = match decode_frame(raw) {
                Ok(frame) => frame,
                Err(err) => {
                    drain_err = Some(TransportError::Protocol(err));
                    break;
                }
            };
            let cancelled = if slot.cancelled { slot.slice_hint } else { None };
            if let Err(err) = self.handle_worker_frame(now_ms, slot.peer_id, cancelled, frame) {
                drain_err = Some(err);
                break;
            }
            idx += 1;
        }

        self.send_slot_count = 0;
        self.send_write_pos = 0;

        match drain_err {
            Some(err) => Err(err),
            None => Ok(()),
        }
    }

    fn handle_worker_frame(
        &mut self,
        now_ms: u64,
        peer_id: PeerId,
        cancelled: Option<u64>,
        #[blaze::consumes] frame: WireFrame,
    ) -> Result<(), TransportError> using alloc: Alloc<'_> {
        let Some(&peer_idx) = sorted_map_get(self.peer_index.as_slice(), &peer_id) else {
            frame.drop_with(alloc);
            return Err(TransportError::UnknownPeer { peer_id });
        };
        let is_closed = match self.peers.get(peer_idx) {
            Some(peer) => peer.closed,
            None => true,
        };
        if is_closed {
            frame.drop_with(alloc);
            return Ok(());
        }

        match frame {
            WireFrame::HaveBlobsOffer(offer) => {
                let offer_guard = LinearGuard::new(offer, |o| o.drop_with(alloc));
                let slice_id = offer_guard.slice_id;
                if cancelled == Some(slice_id) {
                    return Ok(());
                }

                let (drop_offer, latency_ms) = match self.peers.get_mut_at(peer_idx) {
                    Some(peer) => {
                        peer.frames_received = peer.frames_received.saturating_add(1);
                        if peer.remaining_drop_offers > 0 {
                            peer.remaining_drop_offers =
                                peer.remaining_drop_offers.saturating_sub(1);
                            (true, peer.config.latency_ms)
                        } else {
                            (false, peer.config.latency_ms)
                        }
                    }
                    None => (true, 0),
                };
                if drop_offer {
                    return Ok(());
                }

                let mut missing =
                    LinearGuard::new(Vec::new(), |v: Vec<Digest>| {
                        v.drop_with(alloc);
                    });
                if let Some(peer) = self.peers.get(peer_idx) {
                    for &digest in offer_guard.digests.as_slice() {
                        if peer.cas.contains_blob(&digest) {
                            continue;
                        }
                        if let Err(refused) = missing.try_push(digest) {
                            return Err(TransportError::Alloc(refused.why));
                        }
                    }
                }

                let reply_frame = WireFrame::WantBlobsReply(WantBlobsReply {
                    slice_id,
                    missing_digests: LinearGuard::dismiss(missing),
                });
                let reply_frame = LinearGuard::new(reply_frame, |v| v.drop_with(alloc));
                let bytes = LinearGuard::new(
                    encode_frame(&reply_frame).map_err(TransportError::Protocol)?,
                    |v| v.drop_with(alloc),
                );
                drop(reply_frame);
                self.enqueue_reply(
                    now_ms.saturating_add(latency_ms),
                    peer_id,
                    Some(slice_id),
                    LinearGuard::dismiss(bytes),
                )
            }
            WireFrame::BlobChunk(chunk) => {
                let chunk_guard = LinearGuard::new(chunk, |c| c.drop_with(alloc));
                if let Some(peer) = self.peers.get_mut_at(peer_idx) {
                    peer.frames_received = peer.frames_received.saturating_add(1);
                    peer.blobs_received = peer.blobs_received.saturating_add(1);
                    if peer.cas.contains_blob(&chunk_guard.digest) {
                        peer.duplicate_blobs_received =
                            peer.duplicate_blobs_received.saturating_add(1);
                    } else {
                        // decode_frame validated the BlobChunk before dispatch.
                        peer.cas.insert_hashed(
                            chunk_guard.digest,
                            chunk_guard.bytes.as_slice(),
                        )?;
                    }
                }
                Ok(())
            }
            WireFrame::TaskSliceRequest(req) => {
                let req_guard = LinearGuard::new(req, |r| r.drop_with(alloc));
                let slice_id = req_guard.slice_id;
                if cancelled == Some(slice_id) {
                    return Ok(());
                }

                let (drop_slice, peer_cfg) = match self.peers.get_mut_at(peer_idx) {
                    Some(peer) => {
                        peer.frames_received = peer.frames_received.saturating_add(1);
                        if peer.remaining_drop_slices > 0 {
                            peer.remaining_drop_slices =
                                peer.remaining_drop_slices.saturating_sub(1);
                            (true, peer.config)
                        } else {
                            peer.slices_executed = peer.slices_executed.saturating_add(1);
                            (false, peer.config)
                        }
                    }
                    None => return Ok(()),
                };
                if drop_slice {
                    return Ok(());
                }

                let task_count = match peer_cfg.behavior {
                    SimByzantineMode::OmitTaskResult => req_guard.tasks.len().saturating_sub(1),
                    SimByzantineMode::Honest
                    | SimByzantineMode::ForgeSignature
                    | SimByzantineMode::CorruptOutputBytes
                    | SimByzantineMode::UnexpectedTaskId
                    | SimByzantineMode::CorruptWireMagic => req_guard.tasks.len(),
                };

                let mut records_guard = LinearGuard::new(
                    Vec::new(),
                    |v: Vec<TaskResultRecord>| v.drop_with_alloc_elems(alloc),
                );
                if let Err(err) = records_guard.try_reserve(task_count) {
                    return Err(TransportError::Alloc(err));
                }

                let task_slice = match req_guard.tasks.as_slice().get(..task_count) {
                    Some(slice) => slice,
                    None => &[],
                };

                // Reject impossible replies before retaining a scratch-sized copy per task.
                // The encoder accounts for the remaining framing and record overhead.
                let mut payload_bytes = 0usize;
                for spec in task_slice {
                    let mut out_buf =
                        SimOutputBuf { buf: self.worker_scratch.as_mut_slice(), len: 0 };
                    let Some(peer_ref) = self.peers.get(peer_idx) else {
                        return Ok(());
                    };
                    (self.executor)(spec, &peer_ref.cas, &mut out_buf)?;

                    if out_buf.len() > MAX_BLOB_BYTES {
                        return Err(TransportError::Protocol(ProtocolError::BlobTooLarge {
                            len: out_buf.len(),
                            limit: MAX_BLOB_BYTES,
                        }));
                    }
                    payload_bytes = payload_bytes.checked_add(out_buf.len())
                        .ok_or(TransportError::LengthOverflow)?;
                    if payload_bytes > MAX_FRAME_BYTES {
                        return Err(TransportError::FrameTooLarge { len: payload_bytes, limit: MAX_FRAME_BYTES });
                    }
                    let output_digest = b3::hash(out_buf.as_slice());
                    let mut output_bytes = match Vec::try_from_slice(out_buf.as_slice()) {
                        Ok(bytes) => LinearGuard::new(bytes, |v| v.drop_with(alloc)),
                        Err(err) => return Err(TransportError::Alloc(err)),
                    };

                    let mut reported_task_id = spec.task_id;
                    match peer_cfg.behavior {
                        SimByzantineMode::CorruptOutputBytes => {
                            if let Some(first) = output_bytes.get_mut(0) {
                                *first ^= 0xFF;
                            } else if let Err(refused) = output_bytes.try_push(0xFF) {
                                return Err(TransportError::Alloc(refused.why));
                            }
                        }
                        SimByzantineMode::UnexpectedTaskId => {
                            if let Some(first) = reported_task_id.get_mut(0) {
                                *first ^= 0x5A;
                            }
                        }
                        SimByzantineMode::Honest
                        | SimByzantineMode::ForgeSignature
                        | SimByzantineMode::OmitTaskResult
                        | SimByzantineMode::CorruptWireMagic => {}
                    }

                    let record = TaskResultRecord {
                        task_id: reported_task_id,
                        output_digest,
                        output_bytes: LinearGuard::dismiss(output_bytes),
                        worker_cpu_ns: spec.estimated_cost.saturating_mul(1_000),
                        worker_cores: peer_cfg.worker_cores,
                    };
                    if let Err(err) = try_push_linear(&mut records_guard, record) {
                        return Err(TransportError::Alloc(err));
                    }
                }

                let resp = SignedSliceResponse {
                    slice_id,
                    records: LinearGuard::dismiss(records_guard),
                    worker_key_id: peer_cfg.worker_key_id,
                    auth_tag: [0u8; AUTH_TAG_LEN],
                };
                let mut resp = LinearGuard::new(resp, |v| v.drop_with(alloc));
                let mut auth_tag = sign_slice_response_keyed_blake3(&peer_cfg.signing_key, &resp)
                    .map_err(TransportError::Protocol)?;
                match peer_cfg.behavior {
                    SimByzantineMode::ForgeSignature => {
                        if let Some(first) = auth_tag.get_mut(0) {
                            *first ^= 0xFF;
                        }
                    }
                    SimByzantineMode::Honest
                    | SimByzantineMode::CorruptOutputBytes
                    | SimByzantineMode::UnexpectedTaskId
                    | SimByzantineMode::OmitTaskResult
                    | SimByzantineMode::CorruptWireMagic => {}
                }
                resp.auth_tag = auth_tag;

                let resp_frame = LinearGuard::new(
                    WireFrame::SignedSliceResponse(LinearGuard::dismiss(resp)),
                    |v| v.drop_with(alloc),
                );
                let mut bytes = LinearGuard::new(
                    encode_frame(&resp_frame).map_err(TransportError::Protocol)?,
                    |v| v.drop_with(alloc),
                );
                drop(resp_frame);
                match peer_cfg.behavior {
                    SimByzantineMode::CorruptWireMagic => {
                        if let Some(first) = bytes.get_mut(0) {
                            *first ^= 0xFF;
                        }
                    }
                    SimByzantineMode::Honest
                    | SimByzantineMode::ForgeSignature
                    | SimByzantineMode::CorruptOutputBytes
                    | SimByzantineMode::UnexpectedTaskId
                    | SimByzantineMode::OmitTaskResult => {}
                }

                self.enqueue_reply(
                    now_ms.saturating_add(peer_cfg.latency_ms),
                    peer_id,
                    Some(slice_id),
                    LinearGuard::dismiss(bytes),
                )
            }
            WireFrame::WantBlobsReply(_) | WireFrame::SignedSliceResponse(_) => {
                frame.drop_with(alloc);
                Ok(())
            }
        }
    }

    fn enqueue_reply(
        &mut self,
        deliver_at_ms: u64,
        peer_id: PeerId,
        slice_id: Option<u64>,
        #[blaze::consumes] bytes: Vec<u8>,
    ) -> Result<(), TransportError> using alloc: Alloc<'_> {
        let seq = self.next_seq;
        self.next_seq = self.next_seq.saturating_add(1);
        let reply = InFlightReply { cancelled: false, seq, deliver_at_ms, peer_id, slice_id, bytes };
        if let Err(err) = try_push_linear(&mut self.in_flight, reply) {
            return Err(TransportError::Alloc(err));
        }
        Ok(())
    }
}

impl<F> ComputeTransport for SimComputeTransport<F>
where
    F: FnMut(&TaskSpec, &MemBlobStore, &mut SimOutputBuf<'_>) -> Result<(), TransportError>,
{
    fn send_frame(&mut self, peer: PeerId, bytes: &[u8]) -> Result<(), TransportError> {
        if bytes.len() > MAX_FRAME_BYTES {
            return Err(TransportError::FrameTooLarge { len: bytes.len(), limit: MAX_FRAME_BYTES });
        }
        let Some(&peer_idx) = sorted_map_get(self.peer_index.as_slice(), &peer) else {
            return Err(TransportError::UnknownPeer { peer_id: peer });
        };
        let is_closed = match self.peers.get(peer_idx) {
            Some(slot) => slot.closed,
            None => true,
        };
        if is_closed {
            return Err(TransportError::PeerClosed { peer_id: peer });
        }
        if self.send_slot_count >= self.send_slots.len() {
            return Err(TransportError::SendBufferFull {
                peer_id: peer,
                needed: bytes.len(),
                available: 0,
            });
        }

        let start = self.send_write_pos;
        let Some(end) = start.checked_add(bytes.len()) else {
            return Err(TransportError::LengthOverflow);
        };
        let available = self.send_arena.len().saturating_sub(start);
        if end > self.send_arena.len() {
            return Err(TransportError::SendBufferFull {
                peer_id: peer,
                needed: bytes.len(),
                available,
            });
        }
        let Ok(offset_u32) = u32::try_from(start) else {
            return Err(TransportError::LengthOverflow);
        };
        let Ok(len_u32) = u32::try_from(bytes.len()) else {
            return Err(TransportError::LengthOverflow);
        };

        let Some(dst) = self.send_arena.as_mut_slice().get_mut(start..end) else {
            return Err(TransportError::SendBufferFull {
                peer_id: peer,
                needed: bytes.len(),
                available,
            });
        };
        dst.copy_from_slice(bytes);

        if let Some(slot) = self.send_slots.get_mut(self.send_slot_count) {
            // BZQC01 offers and requests start their payload with the slice ID. Treat this
            // as a hint only. Decode the frame before applying cancellation so malformed
            // frames still fail and blob digests sharing this prefix are never dropped.
            let at = blaze_compute_quic::FRAME_HEADER_LEN;
            let slice_hint = bytes.get(at..at + 8).map(|raw| crate::wire::u64_at(raw, 0));
            *slot = SendSlot {
                peer_id: peer, offset: offset_u32, len: len_u32, slice_hint, cancelled: false,
            };
        } else {
            return Err(TransportError::SendBufferFull {
                peer_id: peer,
                needed: bytes.len(),
                available: 0,
            });
        }
        self.send_write_pos = end;
        self.send_slot_count += 1;
        Ok(())
    }

    fn poll_event(
        &mut self,
        now_ms: u64,
        out_buf: &mut Vec<u8>,
    ) -> Result<Option<TransportEvent>, TransportError> using alloc: Alloc<'_> {
        // 1. Drain any staged outbound frames into simulated workers first.
        if self.send_slot_count > 0 {
            self.drain_send_queue(now_ms)?;
        }

        // 2. Emit any scheduled peer disconnects due at or before `now_ms`.
        let mut disconnect_peer: Option<PeerId> = None;
        for peer in self.peers.as_mut_slice() {
            let Some(at_ms) = peer.config.disconnect_at_ms else {
                continue;
            };
            if peer.disconnect_emitted || now_ms < at_ms {
                continue;
            }
            peer.closed = true;
            peer.disconnect_emitted = true;
            disconnect_peer = Some(peer.config.peer_id);
            break;
        }

        // 3. Prune any in-flight replies belonging to closed peers or cancelled slices.
        let mut prune_idx = 0usize;
        while prune_idx < self.in_flight.len() {
            let drop_it = match self.in_flight.get(prune_idx) {
                Some(item) => item.cancelled || self.should_drop_in_flight(item.peer_id),
                None => false,
            };
            if drop_it {
                // Delivery order is selected by timestamp and sequence, independent of slot.
                self.in_flight.remove_swap(prune_idx).drop_with(alloc);
            } else {
                prune_idx += 1;
            }
        }

        if let Some(peer_id) = disconnect_peer {
            return Ok(Some(TransportEvent::PeerDisconnected { peer_id }));
        }

        // 4. Deliver the earliest ready reply deterministically by `(deliver_at_ms, seq)`.
        let mut best_pos: Option<usize> = None;
        let mut best_deliver = u64::MAX;
        let mut best_seq = u64::MAX;
        let mut scan = 0usize;
        while scan < self.in_flight.len() {
            let Some(item) = self.in_flight.get(scan) else {
                break;
            };
            if item.deliver_at_ms <= now_ms
                && (item.deliver_at_ms < best_deliver
                    || (item.deliver_at_ms == best_deliver && item.seq < best_seq))
            {
                best_pos = Some(scan);
                best_deliver = item.deliver_at_ms;
                best_seq = item.seq;
            }
            scan += 1;
        }

        let Some(pos) = best_pos else {
            return Ok(None);
        };

        out_buf.clear();
        let Some(item) = self.in_flight.get(pos) else {
            return Ok(None);
        };
        if let Err(err) = out_buf.try_extend_from_slice(item.bytes.as_slice()) {
            return Err(TransportError::Alloc(err));
        }
        let delivered = self.in_flight.remove_swap(pos);
        let peer_id = delivered.peer_id;
        delivered.drop_with(alloc);
        Ok(Some(TransportEvent::FrameReceived { peer_id }))
    }

    fn cancel_slice(&mut self, peer: PeerId, slice_id: u64) {
        let Some(&peer_idx) = sorted_map_get(self.peer_index.as_slice(), &peer) else {
            return;
        };
        if let Some(slot) = self.peers.get_mut_at(peer_idx) {
            slot.slices_cancelled = slot.slices_cancelled.saturating_add(1);
            for pending in self.send_slots.as_mut_slice().iter_mut().take(self.send_slot_count) {
                if pending.peer_id == peer && pending.slice_hint == Some(slice_id) {
                    pending.cancelled = true;
                }
            }
            for reply in self.in_flight.as_mut_slice() {
                if reply.peer_id == peer && reply.slice_id == Some(slice_id) {
                    reply.cancelled = true;
                }
            }
        }
    }

    fn close_peer(&mut self, peer: PeerId) {
        let Some(&peer_idx) = sorted_map_get(self.peer_index.as_slice(), &peer) else {
            return;
        };
        if let Some(slot) = self.peers.get_mut_at(peer_idx) {
            slot.closed = true;
            slot.disconnect_emitted = true;
        }
    }
}

// -----------------------------------------------------------------------------------------------
// End-to-end tests under blaze_own::testing::Counting (zero leaked bytes, zero silent fallback).
// -----------------------------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use blaze_compute_quic::protocol::TaskSpec;
    use blaze_compute_quic::{
        ClusterConfig, ClusterError, ClusterOutcome, ComputeCluster, Digest, KeyedBlake3Verifier,
        PeerDescriptor, PeerId, PeerKind, PeerState, ProtocolError, QuarantineReason, TaskKind,
        TaskSubmission, VerifyError, WORKER_KEY_ID_LEN, WorkerKeyId,
    };
    use blaze_ids::b3;
    use blaze_own::cap::Vec;
    use blaze_own::testing::{Counting, TestHeap};
    use blaze_own::{Alloc, DropWith, Erased, LinearGuard};

    use super::{
        BlobSource, ComputeSessionDriver, DriverConfig, DriverError, MemBlobStore,
        SimByzantineMode, SimComputeTransport, SimOutputBuf, SimPeerConfig, SimTransportConfig,
        TransportError, try_push_linear,
    };

    const KEY_PREFIX_LEN: usize = 4;
    const KEY_TAG_END: usize = 12;
    const KEY_SEED_PREFIX_LEN: usize = 8;
    const KEY_SEED_TOTAL_LEN: usize = 12;

    fn make_key_id(peer: PeerId) -> WorkerKeyId {
        let mut id = [0u8; WORKER_KEY_ID_LEN];
        let peer_bytes = peer.0.to_le_bytes();
        if let Some(prefix) = id.get_mut(..KEY_PREFIX_LEN) {
            prefix.copy_from_slice(&peer_bytes);
        }
        if let Some(tag) = id.get_mut(KEY_PREFIX_LEN..KEY_TAG_END) {
            tag.copy_from_slice(b"BZDRVR01");
        }
        id
    }

    fn make_worker_key(peer: PeerId) -> Digest {
        let mut material = [0u8; KEY_SEED_TOTAL_LEN];
        if let Some(head) = material.get_mut(..KEY_SEED_PREFIX_LEN) {
            head.copy_from_slice(b"DRVR_KEY");
        }
        if let Some(tail) = material.get_mut(KEY_SEED_PREFIX_LEN..KEY_SEED_TOTAL_LEN) {
            tail.copy_from_slice(&peer.0.to_le_bytes());
        }
        b3::hash(&material)
    }

    fn make_task_spec(kind: TaskKind, cost: u64, input_root: Digest, policy: Digest) -> TaskSpec {
        let task_id = TaskSpec::compute_canonical_task_id(kind, input_root, policy);
        TaskSpec { task_id, kind, estimated_cost: cost, input_root, policy_digest: policy }
    }

    const ORACLE_DOMAIN: &[u8] = b"blaze-remote/compute-driver-oracle/v1\0";

    /// Deterministic worker/oracle computation producing a 48-byte artifact from `spec` and
    /// its `input_root` blob in `blobs`.
    fn deterministic_task_exec<B: BlobSource>(
        domain: &[u8],
        spec: &TaskSpec,
        blobs: &B,
        out: &mut SimOutputBuf<'_>,
    ) -> Result<(), TransportError> {
        let mut hasher = b3::Hasher::new();
        hasher.update(domain);
        hasher.update(&spec.task_id);
        hasher.update(&[spec.kind.to_u8()]);
        hasher.update(&spec.input_root);
        hasher.update(&spec.policy_digest);
        if let Some(root_bytes) = blobs.get_blob(&spec.input_root) {
            hasher.update(root_bytes);
        }
        let summary = hasher.finalize();
        out.write(b"BZDRV01\0")?;
        out.write(&summary)?;
        out.write(&spec.estimated_cost.to_le_bytes())?;
        Ok(())
    }

    fn oracle_output<B: BlobSource>(spec: &TaskSpec, blobs: &B) -> ([u8; 48], Digest) {
        let mut raw = [0u8; 48];
        let mut sink = SimOutputBuf { buf: &mut raw, len: 0 };
        let res = deterministic_task_exec(ORACLE_DOMAIN, spec, blobs, &mut sink);
        assert_eq!(res, Ok(()));
        assert_eq!(sink.len(), 48);
        let digest = b3::hash(&raw);
        (raw, digest)
    }

    fn build_submission(
        spec: TaskSpec,
        required: &[Digest],
    ) -> TaskSubmission using alloc: Alloc<'_> {
        TaskSubmission { spec, required_blobs: Vec::from_slice(required) }
    }

    fn push_submission(
        tasks: &mut Vec<TaskSubmission>,
        #[blaze::consumes] sub: TaskSubmission,
    ) using alloc: Alloc<'_> {
        if let Err(err) = try_push_linear(tasks, sub) {
            panic!("push_submission failed: {err:?}");
        }
    }

    #[test]
    fn queued_cancellation_survives_more_than_32_later_cancellations() {
        use super::ComputeTransport;
        use blaze_compute_quic::{HaveBlobsOffer, WireFrame, encode_frame};

        let counting = Counting::new(TestHeap);
        let erased = Erased::new(&counting);
        let alloc = erased.handle();
        with alloc = alloc {
            let mut transport = match SimComputeTransport::try_new_in(
                SimTransportConfig::DEFAULT,
                |spec, cas, out| deterministic_task_exec(ORACLE_DOMAIN, spec, cas, out),
            ) {
                Ok(t) => LinearGuard::new(t, |v| v.drop_with(alloc)),
                Err(err) => panic!("compute fixture setup failed: {err:?}"),
            };
            let peer = PeerId(1);
            let config = SimPeerConfig::honest(peer, make_key_id(peer), make_worker_key(peer), 1, 0);
            assert_eq!(transport.try_add_peer(config), Ok(()));
            let offer = LinearGuard::new(
                WireFrame::HaveBlobsOffer(HaveBlobsOffer { slice_id: 1, digests: Vec::new() }),
                |v| v.drop_with(alloc),
            );
            let bytes = match encode_frame(&offer) {
                Ok(bytes) => LinearGuard::new(bytes, |v| v.drop_with(alloc)),
                Err(err) => panic!("offer encoding failed: {err:?}"),
            };
            assert_eq!(transport.send_frame(peer, bytes.as_slice()), Ok(()));
            for id in 1..=40 {
                transport.cancel_slice(peer, id);
            }
            let mut reply = LinearGuard::new(Vec::<u8>::new(), |v| v.drop_with(alloc));
            assert_eq!(transport.poll_event(0, &mut reply), Ok(None));
            assert_eq!(transport.peer_frames_received(peer), 0);
        }
    }

    #[test]
    fn blob_store_refuses_incorrect_digest_even_for_duplicates() {
        let counting = Counting::new(TestHeap);
        let erased = Erased::new(&counting);
        let alloc = erased.handle();
        with alloc = alloc {
            let mut store = LinearGuard::new(MemBlobStore::new(), |v| v.drop_with(alloc));
            let digest = b3::hash(b"expected");
            assert!(matches!(store.try_insert_verified(digest, b"wrong"),
                Err(TransportError::Protocol(ProtocolError::BlobDigestMismatch { .. }))));
            assert!(store.is_empty());
            assert_eq!(store.try_insert_bytes(b"expected"), Ok(digest));
            assert!(matches!(store.try_insert_verified(digest, b"wrong"),
                Err(TransportError::Protocol(ProtocolError::BlobDigestMismatch { .. }))));
            assert_eq!(store.len(), 1);
        }
    }

    #[test]
    fn full_wave_heterogeneous_peers_deterministic_zero_dup_blobs_zero_leaks() {
        let counting = Counting::new(TestHeap);
        let erased = Erased::new(&counting);
        let alloc = erased.handle();
        with alloc = alloc {
            let mut blobs = LinearGuard::new(MemBlobStore::new(), |v| v.drop_with(alloc));
            let b0 = match blobs.try_insert_bytes(b"merkle-heads-crate-root-v1") {
                Ok(d) => d,
                Err(err) => panic!("compute fixture setup failed: {err:?}"),
            };
            let b1 = match blobs.try_insert_bytes(b"merkle-bodies-hir-mir-v1") {
                Ok(d) => d,
                Err(err) => panic!("compute fixture setup failed: {err:?}"),
            };
            let b2 = match blobs.try_insert_bytes(b"merkle-bzir01-ssa-module-v1") {
                Ok(d) => d,
                Err(err) => panic!("compute fixture setup failed: {err:?}"),
            };
            let b3 = match blobs.try_insert_bytes(b"merkle-opt-scc-codegen-v1") {
                Ok(d) => d,
                Err(err) => panic!("compute fixture setup failed: {err:?}"),
            };

            let mut verifier = LinearGuard::new(KeyedBlake3Verifier::new(), |v| v.drop_with(alloc));
            let mut transport = match SimComputeTransport::try_new_in(
                SimTransportConfig::DEFAULT,
                |spec, worker_cas, out| deterministic_task_exec(ORACLE_DOMAIN, spec, worker_cas, out),
            ) {
                Ok(t) => LinearGuard::new(t, |v| v.drop_with(alloc)),
                Err(err) => panic!("compute fixture setup failed: {err:?}"),
            };
            let mut cluster =
                LinearGuard::new(ComputeCluster::new(ClusterConfig::DEFAULT), |v| v.drop_with(alloc));
            let mut driver = ComputeSessionDriver::new(DriverConfig::DEFAULT);

            let peers = [
                (PeerId(1), PeerKind::Local, 2u16, 1u16, 0u64),
                (PeerId(2), PeerKind::LanMac { cores: 16 }, 2u16, 16u16, 10u64),
                (PeerId(3), PeerKind::RemoteFleet { cores: 128 }, 4u16, 128u16, 25u64),
            ];
            for (peer_id, kind, max_in_flight, cores, latency_ms) in peers {
                let key_id = make_key_id(peer_id);
                let key = make_worker_key(peer_id);
                assert_eq!(verifier.try_insert_key(key_id, key), Ok(None));
                assert_eq!(
                    transport.try_add_peer(
                        SimPeerConfig::honest(peer_id, key_id, key, cores, latency_ms),
                    ),
                    Ok(())
                );
                assert_eq!(
                    driver.join_peer_in(
                        &mut cluster,
                        0,
                        PeerDescriptor { peer_id, kind, max_in_flight },
                        &mut *transport,
                        &*blobs,
                        &*verifier,
                    ),
                    Ok(ClusterOutcome::Running)
                );
            }

            let policy = b3::hash(b"policy/arm64-release-v1");
            let wave1_specs = [
                make_task_spec(TaskKind::OptScc, 900, b3, policy),
                make_task_spec(TaskKind::Bzir01, 700, b2, policy),
                make_task_spec(TaskKind::Bodies, 500, b1, policy),
                make_task_spec(TaskKind::Heads, 300, b0, policy),
                make_task_spec(TaskKind::OptScc, 650, b2, policy),
                make_task_spec(TaskKind::Bzir01, 450, b1, policy),
            ];
            let mut wave1 =
                LinearGuard::new(Vec::<TaskSubmission>::new(), |v| v.drop_with_alloc_elems(alloc));
            assert_eq!(wave1.try_reserve(wave1_specs.len()), Ok(()));
            let wave1_req: [&[Digest]; 6] = [
                &[b0, b3],
                &[b0, b2],
                &[b0, b1],
                &[b0],
                &[b1, b2, b3],
                &[b0, b1, b2],
            ];
            for (spec, req) in wave1_specs.iter().zip(wave1_req.iter()) {
                push_submission(&mut wave1, build_submission(*spec, req));
            }

            let wave1_stats = driver.run_wave_in(
                &mut cluster,
                10,
                LinearGuard::dismiss(wave1),
                &mut *transport,
                &*blobs,
                &*verifier,
            );
            assert!(wave1_stats.is_ok());
            assert_eq!(cluster.outcome(), ClusterOutcome::Completed);
            assert_eq!(cluster.progress(), (6, 6));
            assert_eq!(transport.duplicate_blobs_received(), 0);
            assert!(transport.peer_slices_executed(PeerId(1)) >= 1);
            assert!(transport.peer_slices_executed(PeerId(2)) >= 1);
            assert!(transport.peer_slices_executed(PeerId(3)) >= 1);
            assert!(transport.peer_frames_received(PeerId(1)) >= 1);
            assert!(transport.peer_frames_received(PeerId(2)) >= 1);
            assert!(transport.peer_frames_received(PeerId(3)) >= 1);

            for spec in &wave1_specs {
                let (expected_bytes, expected_digest) = oracle_output(spec, &*blobs);
                let result = cluster.completed_result(&spec.task_id);
                assert!(result.is_some());
                if let Some(rec) = result {
                    assert_eq!(rec.output_digest, expected_digest);
                    assert_eq!(rec.output_bytes.as_slice(), &expected_bytes);
                }
            }

            // Wave 2 reuses the exact same Merkle blobs on the warm cluster -> dedup saves shipments
            // and zero duplicate blobs are ever sent to any peer.
            let policy2 = b3::hash(b"policy/arm64-release-v2");
            let wave2_specs = [
                make_task_spec(TaskKind::Heads, 400, b0, policy2),
                make_task_spec(TaskKind::Bodies, 600, b1, policy2),
                make_task_spec(TaskKind::OptScc, 800, b3, policy2),
            ];
            let mut wave2 =
                LinearGuard::new(Vec::<TaskSubmission>::new(), |v| v.drop_with_alloc_elems(alloc));
            assert_eq!(wave2.try_reserve(wave2_specs.len()), Ok(()));
            let wave2_req: [&[Digest]; 3] = [&[b0, b1], &[b1, b2], &[b0, b3]];
            for (spec, req) in wave2_specs.iter().zip(wave2_req.iter()) {
                push_submission(&mut wave2, build_submission(*spec, req));
            }

            let wave2_stats = driver.run_wave_in(
                &mut cluster,
                200,
                LinearGuard::dismiss(wave2),
                &mut *transport,
                &*blobs,
                &*verifier,
            );
            assert!(wave2_stats.is_ok());
            assert_eq!(cluster.outcome(), ClusterOutcome::Completed);
            assert_eq!(cluster.progress(), (9, 9));
            assert_eq!(transport.duplicate_blobs_received(), 0);
            assert!(cluster.stats().blobs_dedup_saved > 0);
            assert!(driver.stats().frames_sent > 0);
            assert!(driver.stats().frames_received > 0);
            assert_eq!(driver.stats().tasks_completed, 9);

            for spec in &wave2_specs {
                let (expected_bytes, expected_digest) = oracle_output(spec, &*blobs);
                let result = cluster.completed_result(&spec.task_id);
                assert!(result.is_some());
                if let Some(rec) = result {
                    assert_eq!(rec.output_digest, expected_digest);
                    assert_eq!(rec.output_bytes.as_slice(), &expected_bytes);
                }
            }
        }
        assert_eq!(counting.check(), Ok(()));
        assert_eq!(counting.live(), 0);
        assert_eq!(counting.live_bytes(), 0);
    }

    #[test]
    fn straggler_hedging_and_byzantine_quarantine_over_bzqc01_wire_bytes() {
        let counting = Counting::new(TestHeap);
        let erased = Erased::new(&counting);
        let alloc = erased.handle();
        with alloc = alloc {
            let mut blobs = LinearGuard::new(MemBlobStore::new(), |v| v.drop_with(alloc));
            let b0 = match blobs.try_insert_bytes(b"hedged-merkle-subtree-payload") {
                Ok(d) => d,
                Err(err) => panic!("compute fixture setup failed: {err:?}"),
            };
            let b1 = match blobs.try_insert_bytes(b"byzantine-merkle-subtree-payload") {
                Ok(d) => d,
                Err(err) => panic!("compute fixture setup failed: {err:?}"),
            };
            let policy = b3::hash(b"policy/hedge-and-byzantine");

            // --- Part A: Straggler hedging onto fast healthy peer + CancelSlice on straggler ---
            {
                let mut verifier =
                    LinearGuard::new(KeyedBlake3Verifier::new(), |v| v.drop_with(alloc));
                let mut transport = match SimComputeTransport::try_new_in(
                    SimTransportConfig::DEFAULT,
                    |spec, worker_cas, out| deterministic_task_exec(ORACLE_DOMAIN, spec, worker_cas, out),
                ) {
                    Ok(t) => LinearGuard::new(t, |v| v.drop_with(alloc)),
                    Err(err) => panic!("compute fixture setup failed: {err:?}"),
                };
                let cfg = ClusterConfig {
                    hedge_after_ms: 30,
                    deadline_ms: 500,
                    max_hedges_per_task: 1,
                    max_slice_tasks: 8,
                    max_known_blobs_per_peer: 64,
                };
                let mut cluster =
                    LinearGuard::new(ComputeCluster::new(cfg), |v| v.drop_with(alloc));
                let mut driver = ComputeSessionDriver::new(DriverConfig::DEFAULT);

                // Peer 1 (RemoteFleet 128 cores) is picked FIRST by LPT, but stalls for 400 ms.
                let k1_id = make_key_id(PeerId(1));
                let k1 = make_worker_key(PeerId(1));
                assert_eq!(verifier.try_insert_key(k1_id, k1), Ok(None));
                assert_eq!(
                    transport.try_add_peer(
                        SimPeerConfig::honest(PeerId(1), k1_id, k1, 128, 400),
                    ),
                    Ok(())
                );
                assert_eq!(
                    driver.join_peer_in(
                        &mut cluster,
                        0,
                        PeerDescriptor {
                            peer_id: PeerId(1),
                            kind: PeerKind::RemoteFleet { cores: 128 },
                            max_in_flight: 2,
                        },
                        &mut *transport,
                        &*blobs,
                        &*verifier,
                    ),
                    Ok(ClusterOutcome::Running)
                );

                // Peer 2 (LanMac 16 cores) is fast (5 ms) and wins the speculative hedge.
                let k2_id = make_key_id(PeerId(2));
                let k2 = make_worker_key(PeerId(2));
                assert_eq!(verifier.try_insert_key(k2_id, k2), Ok(None));
                assert_eq!(
                    transport.try_add_peer(
                        SimPeerConfig::honest(PeerId(2), k2_id, k2, 16, 5),
                    ),
                    Ok(())
                );
                assert_eq!(
                    driver.join_peer_in(
                        &mut cluster,
                        0,
                        PeerDescriptor {
                            peer_id: PeerId(2),
                            kind: PeerKind::LanMac { cores: 16 },
                            max_in_flight: 2,
                        },
                        &mut *transport,
                        &*blobs,
                        &*verifier,
                    ),
                    Ok(ClusterOutcome::Running)
                );

                let spec = make_task_spec(TaskKind::OptScc, 1_000, b0, policy);
                let mut tasks =
                    LinearGuard::new(Vec::<TaskSubmission>::new(), |v| v.drop_with_alloc_elems(alloc));
                push_submission(&mut tasks, build_submission(spec, &[b0]));

                let res = driver.run_wave_in(
                    &mut cluster,
                    0,
                    LinearGuard::dismiss(tasks),
                    &mut *transport,
                    &*blobs,
                    &*verifier,
                );
                assert!(res.is_ok());
                assert_eq!(cluster.outcome(), ClusterOutcome::Completed);
                assert!(cluster.stats().hedges_triggered >= 1);
                assert!(driver.stats().slices_cancelled >= 1);
                assert!(transport.peer_slices_cancelled(PeerId(1)) >= 1);

                let (expected_bytes, expected_digest) = oracle_output(&spec, &*blobs);
                let got = cluster.completed_result(&spec.task_id);
                assert!(got.is_some());
                if let Some(rec) = got {
                    assert_eq!(rec.output_digest, expected_digest);
                    assert_eq!(rec.output_bytes.as_slice(), &expected_bytes);
                }
            }

            // --- Part B: Two Byzantine peers quarantined over real BZQC01 wire bytes ---
            {
                let mut verifier =
                    LinearGuard::new(KeyedBlake3Verifier::new(), |v| v.drop_with(alloc));
                let mut transport = match SimComputeTransport::try_new_in(
                    SimTransportConfig::DEFAULT,
                    |spec, worker_cas, out| deterministic_task_exec(ORACLE_DOMAIN, spec, worker_cas, out),
                ) {
                    Ok(t) => LinearGuard::new(t, |v| v.drop_with(alloc)),
                    Err(err) => panic!("compute fixture setup failed: {err:?}"),
                };
                let mut cluster =
                    LinearGuard::new(ComputeCluster::new(ClusterConfig::DEFAULT), |v| v.drop_with(alloc));
                let mut driver = ComputeSessionDriver::new(DriverConfig::DEFAULT);

                // Peer 1 (RemoteFleet): forges MAC signature.
                let k1_id = make_key_id(PeerId(1));
                let k1 = make_worker_key(PeerId(1));
                assert_eq!(verifier.try_insert_key(k1_id, k1), Ok(None));
                assert_eq!(
                    transport.try_add_peer(
                        SimPeerConfig {
                            peer_id: PeerId(1),
                            worker_key_id: k1_id,
                            signing_key: k1,
                            worker_cores: 128,
                            latency_ms: 5,
                            drop_slice_requests: 0,
                            drop_blob_offers: 0,
                            disconnect_at_ms: None,
                            behavior: SimByzantineMode::ForgeSignature,
                        },
                    ),
                    Ok(())
                );
                assert_eq!(
                    driver.join_peer_in(
                        &mut cluster,
                        0,
                        PeerDescriptor {
                            peer_id: PeerId(1),
                            kind: PeerKind::RemoteFleet { cores: 128 },
                            max_in_flight: 1,
                        },
                        &mut *transport,
                        &*blobs,
                        &*verifier,
                    ),
                    Ok(ClusterOutcome::Running)
                );

                // Peer 2 (LanMac): valid MAC, corrupted output payload (BLAKE3 digest mismatch).
                let k2_id = make_key_id(PeerId(2));
                let k2 = make_worker_key(PeerId(2));
                assert_eq!(verifier.try_insert_key(k2_id, k2), Ok(None));
                assert_eq!(
                    transport.try_add_peer(
                        SimPeerConfig {
                            peer_id: PeerId(2),
                            worker_key_id: k2_id,
                            signing_key: k2,
                            worker_cores: 16,
                            latency_ms: 5,
                            drop_slice_requests: 0,
                            drop_blob_offers: 0,
                            disconnect_at_ms: None,
                            behavior: SimByzantineMode::CorruptOutputBytes,
                        },
                    ),
                    Ok(())
                );
                assert_eq!(
                    driver.join_peer_in(
                        &mut cluster,
                        0,
                        PeerDescriptor {
                            peer_id: PeerId(2),
                            kind: PeerKind::LanMac { cores: 16 },
                            max_in_flight: 1,
                        },
                        &mut *transport,
                        &*blobs,
                        &*verifier,
                    ),
                    Ok(ClusterOutcome::Running)
                );

                // Peer 3 (Local): honest peer that rescues both tasks cleanly.
                let k3_id = make_key_id(PeerId(3));
                let k3 = make_worker_key(PeerId(3));
                assert_eq!(verifier.try_insert_key(k3_id, k3), Ok(None));
                assert_eq!(
                    transport.try_add_peer(
                        SimPeerConfig::honest(PeerId(3), k3_id, k3, 1, 5),
                    ),
                    Ok(())
                );
                assert_eq!(
                    driver.join_peer_in(
                        &mut cluster,
                        0,
                        PeerDescriptor {
                            peer_id: PeerId(3),
                            kind: PeerKind::Local,
                            max_in_flight: 2,
                        },
                        &mut *transport,
                        &*blobs,
                        &*verifier,
                    ),
                    Ok(ClusterOutcome::Running)
                );

                let t1 = make_task_spec(TaskKind::Bzir01, 900, b0, policy);
                let t2 = make_task_spec(TaskKind::Bodies, 700, b1, policy);
                let mut tasks =
                    LinearGuard::new(Vec::<TaskSubmission>::new(), |v| v.drop_with_alloc_elems(alloc));
                push_submission(&mut tasks, build_submission(t1, &[b0]));
                push_submission(&mut tasks, build_submission(t2, &[b1]));

                let res = driver.run_wave_in(
                    &mut cluster,
                    0,
                    LinearGuard::dismiss(tasks),
                    &mut *transport,
                    &*blobs,
                    &*verifier,
                );
                assert!(res.is_ok());
                assert_eq!(cluster.outcome(), ClusterOutcome::Completed);
                assert_eq!(cluster.peer_state(PeerId(1)), Some(PeerState::Quarantined));
                assert!(matches!(
                    cluster.peer_quarantine_reason(PeerId(1)),
                    Some(QuarantineReason::VerifyFailed(VerifyError::InvalidSignature { .. }))
                ));
                assert_eq!(cluster.peer_state(PeerId(2)), Some(PeerState::Quarantined));
                assert!(matches!(
                    cluster.peer_quarantine_reason(PeerId(2)),
                    Some(QuarantineReason::VerifyFailed(VerifyError::OutputDigestMismatch { .. }))
                ));
                assert_eq!(cluster.peer_state(PeerId(3)), Some(PeerState::Healthy));
                assert!(transport.peer_is_closed(PeerId(1)));
                assert!(transport.peer_is_closed(PeerId(2)));
                assert_eq!(driver.stats().peers_quarantined, 2);

                for spec in [t1, t2] {
                    let (expected_bytes, expected_digest) = oracle_output(&spec, &*blobs);
                    let got = cluster.completed_result(&spec.task_id);
                    assert!(got.is_some());
                    if let Some(rec) = got {
                        assert_eq!(rec.output_digest, expected_digest);
                        assert_eq!(rec.output_bytes.as_slice(), &expected_bytes);
                    }
                }
            }
        }
        assert_eq!(counting.check(), Ok(()));
        assert_eq!(counting.live(), 0);
        assert_eq!(counting.live_bytes(), 0);
    }

    #[test]
    fn hard_deadline_all_peers_quarantined_disconnect_and_bad_wire_typed_errors() {
        let counting = Counting::new(TestHeap);
        let erased = Erased::new(&counting);
        let alloc = erased.handle();
        with alloc = alloc {
            let mut blobs = LinearGuard::new(MemBlobStore::new(), |v| v.drop_with(alloc));
            let b0 = match blobs.try_insert_bytes(b"typed-failure-blob-v1") {
                Ok(d) => d,
                Err(err) => panic!("compute fixture setup failed: {err:?}"),
            };
            let policy = b3::hash(b"policy/no-silent-fallback");
            let spec = make_task_spec(TaskKind::Bzir01, 500, b0, policy);

            // --- Case 1: Hard deadline exceeded on dropped TaskSliceRequest ---
            {
                let mut verifier =
                    LinearGuard::new(KeyedBlake3Verifier::new(), |v| v.drop_with(alloc));
                let mut transport = match SimComputeTransport::try_new_in(
                    SimTransportConfig::DEFAULT,
                    |s, worker_cas, out| deterministic_task_exec(ORACLE_DOMAIN, s, worker_cas, out),
                ) {
                    Ok(t) => LinearGuard::new(t, |v| v.drop_with(alloc)),
                    Err(err) => panic!("compute fixture setup failed: {err:?}"),
                };
                let cfg = ClusterConfig {
                    hedge_after_ms: 20,
                    deadline_ms: 60,
                    max_hedges_per_task: 1,
                    max_slice_tasks: 8,
                    max_known_blobs_per_peer: 64,
                };
                let mut cluster =
                    LinearGuard::new(ComputeCluster::new(cfg), |v| v.drop_with(alloc));
                let mut driver = ComputeSessionDriver::new(DriverConfig::DEFAULT);

                let k1_id = make_key_id(PeerId(1));
                let k1 = make_worker_key(PeerId(1));
                assert_eq!(verifier.try_insert_key(k1_id, k1), Ok(None));
                assert_eq!(
                    transport.try_add_peer(
                        SimPeerConfig {
                            peer_id: PeerId(1),
                            worker_key_id: k1_id,
                            signing_key: k1,
                            worker_cores: 16,
                            latency_ms: 5,
                            drop_slice_requests: 10,
                            drop_blob_offers: 0,
                            disconnect_at_ms: None,
                            behavior: SimByzantineMode::Honest,
                        },
                    ),
                    Ok(())
                );
                assert_eq!(
                    driver.join_peer_in(
                        &mut cluster,
                        0,
                        PeerDescriptor {
                            peer_id: PeerId(1),
                            kind: PeerKind::LanMac { cores: 16 },
                            max_in_flight: 1,
                        },
                        &mut *transport,
                        &*blobs,
                        &*verifier,
                    ),
                    Ok(ClusterOutcome::Running)
                );

                let mut tasks =
                    LinearGuard::new(Vec::<TaskSubmission>::new(), |v| v.drop_with_alloc_elems(alloc));
                push_submission(&mut tasks, build_submission(spec, &[b0]));

                let res = driver.run_wave_in(
                    &mut cluster,
                    0,
                    LinearGuard::dismiss(tasks),
                    &mut *transport,
                    &*blobs,
                    &*verifier,
                );
                assert!(matches!(
                    res,
                    Err(DriverError::Cluster(ClusterError::DeadlineExceeded {
                        task_id,
                        peer_id: Some(PeerId(1)),
                        elapsed_ms,
                        deadline_ms: 60,
                    })) if task_id == spec.task_id && elapsed_ms >= 60
                ));
                assert!(matches!(
                    cluster.outcome(),
                    ClusterOutcome::Failed(ClusterError::DeadlineExceeded { .. })
                ));
            }

            // --- Case 2: All peers quarantined -> typed ClusterError::AllPeersFailed ---
            {
                let mut verifier =
                    LinearGuard::new(KeyedBlake3Verifier::new(), |v| v.drop_with(alloc));
                let mut transport = match SimComputeTransport::try_new_in(
                    SimTransportConfig::DEFAULT,
                    |s, worker_cas, out| deterministic_task_exec(ORACLE_DOMAIN, s, worker_cas, out),
                ) {
                    Ok(t) => LinearGuard::new(t, |v| v.drop_with(alloc)),
                    Err(err) => panic!("compute fixture setup failed: {err:?}"),
                };
                let mut cluster =
                    LinearGuard::new(ComputeCluster::new(ClusterConfig::DEFAULT), |v| v.drop_with(alloc));
                let mut driver = ComputeSessionDriver::new(DriverConfig::DEFAULT);

                let bad_peers = [
                    (PeerId(1), PeerKind::RemoteFleet { cores: 64 }, 64u16, SimByzantineMode::ForgeSignature),
                    (PeerId(2), PeerKind::LanMac { cores: 16 }, 16u16, SimByzantineMode::CorruptOutputBytes),
                ];
                for (peer_id, kind, cores, behavior) in bad_peers {
                    let key_id = make_key_id(peer_id);
                    let key = make_worker_key(peer_id);
                    assert_eq!(verifier.try_insert_key(key_id, key), Ok(None));
                    assert_eq!(
                        transport.try_add_peer(
                            SimPeerConfig {
                                peer_id,
                                worker_key_id: key_id,
                                signing_key: key,
                                worker_cores: cores,
                                latency_ms: 5,
                                drop_slice_requests: 0,
                                drop_blob_offers: 0,
                                disconnect_at_ms: None,
                                behavior,
                            },
                        ),
                        Ok(())
                    );
                    assert_eq!(
                        driver.join_peer_in(
                            &mut cluster,
                            0,
                            PeerDescriptor { peer_id, kind, max_in_flight: 1 },
                            &mut *transport,
                            &*blobs,
                            &*verifier,
                        ),
                        Ok(ClusterOutcome::Running)
                    );
                }

                let mut tasks =
                    LinearGuard::new(Vec::<TaskSubmission>::new(), |v| v.drop_with_alloc_elems(alloc));
                push_submission(&mut tasks, build_submission(spec, &[b0]));

                let res = driver.run_wave_in(
                    &mut cluster,
                    0,
                    LinearGuard::dismiss(tasks),
                    &mut *transport,
                    &*blobs,
                    &*verifier,
                );
                assert!(matches!(
                    res,
                    Err(DriverError::Cluster(ClusterError::AllPeersFailed {
                        task_id,
                        last_peer: Some(PeerId(2)),
                        quarantined_peers: 2,
                        disconnected_peers: 0,
                    })) if task_id == spec.task_id
                ));
                assert_eq!(cluster.peer_state(PeerId(1)), Some(PeerState::Quarantined));
                assert_eq!(cluster.peer_state(PeerId(2)), Some(PeerState::Quarantined));
                assert!(transport.peer_is_closed(PeerId(1)));
                assert!(transport.peer_is_closed(PeerId(2)));
            }

            // --- Case 3: Mid-flight PeerDisconnected recovers cleanly on healthy sibling ---
            {
                let mut verifier =
                    LinearGuard::new(KeyedBlake3Verifier::new(), |v| v.drop_with(alloc));
                let mut transport = match SimComputeTransport::try_new_in(
                    SimTransportConfig::DEFAULT,
                    |s, worker_cas, out| deterministic_task_exec(ORACLE_DOMAIN, s, worker_cas, out),
                ) {
                    Ok(t) => LinearGuard::new(t, |v| v.drop_with(alloc)),
                    Err(err) => panic!("compute fixture setup failed: {err:?}"),
                };
                let mut cluster =
                    LinearGuard::new(ComputeCluster::new(ClusterConfig::DEFAULT), |v| v.drop_with(alloc));
                let mut driver = ComputeSessionDriver::new(DriverConfig::DEFAULT);

                let k1_id = make_key_id(PeerId(1));
                let k1 = make_worker_key(PeerId(1));
                assert_eq!(verifier.try_insert_key(k1_id, k1), Ok(None));
                assert_eq!(
                    transport.try_add_peer(
                        SimPeerConfig {
                            peer_id: PeerId(1),
                            worker_key_id: k1_id,
                            signing_key: k1,
                            worker_cores: 128,
                            latency_ms: 50,
                            drop_slice_requests: 0,
                            drop_blob_offers: 0,
                            disconnect_at_ms: Some(15),
                            behavior: SimByzantineMode::Honest,
                        },
                    ),
                    Ok(())
                );
                assert_eq!(
                    driver.join_peer_in(
                        &mut cluster,
                        0,
                        PeerDescriptor {
                            peer_id: PeerId(1),
                            kind: PeerKind::RemoteFleet { cores: 128 },
                            max_in_flight: 1,
                        },
                        &mut *transport,
                        &*blobs,
                        &*verifier,
                    ),
                    Ok(ClusterOutcome::Running)
                );

                let k2_id = make_key_id(PeerId(2));
                let k2 = make_worker_key(PeerId(2));
                assert_eq!(verifier.try_insert_key(k2_id, k2), Ok(None));
                assert_eq!(
                    transport.try_add_peer(
                        SimPeerConfig::honest(PeerId(2), k2_id, k2, 16, 5),
                    ),
                    Ok(())
                );
                assert_eq!(
                    driver.join_peer_in(
                        &mut cluster,
                        0,
                        PeerDescriptor {
                            peer_id: PeerId(2),
                            kind: PeerKind::LanMac { cores: 16 },
                            max_in_flight: 1,
                        },
                        &mut *transport,
                        &*blobs,
                        &*verifier,
                    ),
                    Ok(ClusterOutcome::Running)
                );

                let mut tasks =
                    LinearGuard::new(Vec::<TaskSubmission>::new(), |v| v.drop_with_alloc_elems(alloc));
                push_submission(&mut tasks, build_submission(spec, &[b0]));

                let res = driver.run_wave_in(
                    &mut cluster,
                    0,
                    LinearGuard::dismiss(tasks),
                    &mut *transport,
                    &*blobs,
                    &*verifier,
                );
                assert!(res.is_ok());
                assert_eq!(cluster.outcome(), ClusterOutcome::Completed);
                assert_eq!(cluster.peer_state(PeerId(1)), Some(PeerState::Disconnected));
                assert_eq!(cluster.peer_state(PeerId(2)), Some(PeerState::Healthy));
            }

            // --- Case 4: Corrupted BZQC01 wire magic surfaces typed DriverError::WireDecode ---
            {
                let mut verifier =
                    LinearGuard::new(KeyedBlake3Verifier::new(), |v| v.drop_with(alloc));
                let mut transport = match SimComputeTransport::try_new_in(
                    SimTransportConfig::DEFAULT,
                    |s, worker_cas, out| deterministic_task_exec(ORACLE_DOMAIN, s, worker_cas, out),
                ) {
                    Ok(t) => LinearGuard::new(t, |v| v.drop_with(alloc)),
                    Err(err) => panic!("compute fixture setup failed: {err:?}"),
                };
                let mut cluster =
                    LinearGuard::new(ComputeCluster::new(ClusterConfig::DEFAULT), |v| v.drop_with(alloc));
                let mut driver = ComputeSessionDriver::new(DriverConfig::DEFAULT);

                let k1_id = make_key_id(PeerId(1));
                let k1 = make_worker_key(PeerId(1));
                assert_eq!(verifier.try_insert_key(k1_id, k1), Ok(None));
                assert_eq!(
                    transport.try_add_peer(
                        SimPeerConfig {
                            peer_id: PeerId(1),
                            worker_key_id: k1_id,
                            signing_key: k1,
                            worker_cores: 16,
                            latency_ms: 5,
                            drop_slice_requests: 0,
                            drop_blob_offers: 0,
                            disconnect_at_ms: None,
                            behavior: SimByzantineMode::CorruptWireMagic,
                        },
                    ),
                    Ok(())
                );
                assert_eq!(
                    driver.join_peer_in(
                        &mut cluster,
                        0,
                        PeerDescriptor {
                            peer_id: PeerId(1),
                            kind: PeerKind::LanMac { cores: 16 },
                            max_in_flight: 1,
                        },
                        &mut *transport,
                        &*blobs,
                        &*verifier,
                    ),
                    Ok(ClusterOutcome::Running)
                );

                let mut tasks =
                    LinearGuard::new(Vec::<TaskSubmission>::new(), |v| v.drop_with_alloc_elems(alloc));
                push_submission(&mut tasks, build_submission(spec, &[b0]));

                let res = driver.run_wave_in(
                    &mut cluster,
                    0,
                    LinearGuard::dismiss(tasks),
                    &mut *transport,
                    &*blobs,
                    &*verifier,
                );
                assert!(matches!(
                    res,
                    Err(DriverError::WireDecode {
                        peer_id: PeerId(1),
                        error: ProtocolError::BadMagic { .. },
                    })
                ));
                assert!(transport.peer_is_closed(PeerId(1)));
            }
        }
        assert_eq!(counting.check(), Ok(()));
        assert_eq!(counting.live(), 0);
        assert_eq!(counting.live_bytes(), 0);
    }
}
