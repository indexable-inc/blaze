//! Bounded canonical wire protocol (`b"BZQC01\0\0"`) for stateless QUIC Merkle-task compute
//! shipping.
//!
//! Every frame carries an explicit 13-byte header (`WIRE_MAGIC`, 1-byte frame tag, 4-byte
//! little-endian payload length) followed by a canonical deterministic body. Decoding enforces
//! strict size and count limits before allocation, rejects any truncation, trailing byte, or
//! unknown tag, verifies every [`BlobChunk`] against `blaze_blake3::hash` before accepting it,
//! and verifies every [`SignedSliceResponse`] into the [`VerifiedSliceResponse`] proof type
//! before any caller consumes its outputs.
//!
//! Owning types use [`Vec`] without storing an allocator and
//! implement panic-safe [`DropWith`] over [`Alloc`].

#![blaze::sans_io]

use core::fmt;

use blaze_id::{ContentId, ItemKey};
use blaze_own::planted::{NoPlant, Planted};
use blaze_own::cap::Vec;
use blaze_own::{Alloc, AllocFailure, DropWith, LinearGuard};

use crate::scheduler::ClusterPlant;
use crate::unmanaged::{
    retain_copy, sorted_map_get, sorted_map_remove, sorted_map_try_insert, try_push_linear,
};

/// Canonical 8-byte wire protocol magic identifying Blaze QUIC Compute v1 frames.
pub const WIRE_MAGIC: [u8; 8] = *b"BZQC01\0\0";

/// Maximum tasks permitted in a single [`TaskSliceRequest`] or [`SignedSliceResponse`].
pub const MAX_SLICE_TASKS: usize = 4_096;

/// Maximum byte length of a single [`BlobChunk`] or [`TaskResultRecord`] output payload (16 MiB).
pub const MAX_BLOB_BYTES: usize = 16 * 1024 * 1024;

/// Maximum Merkle subtree blob digests permitted in one offer or reply.
pub const MAX_SUBTREE_BLOBS: usize = 4_096;

/// Maximum total byte length of any encoded [`WireFrame`] (32 MiB).
pub const MAX_FRAME_BYTES: usize = 32 * 1024 * 1024;

/// Byte length of a BLAKE3 content digest.
pub const DIGEST_LEN: usize = 32;

/// Byte length of a worker signing key identifier.
pub const WORKER_KEY_ID_LEN: usize = 16;

/// Byte length of a slice response authentication tag or signature digest.
pub const AUTH_TAG_LEN: usize = 32;

/// Fixed byte length of the frame envelope: 8-byte magic + 1-byte tag + 4-byte LE payload length.
pub const FRAME_HEADER_LEN: usize = 8 + 1 + 4;

/// Fixed wire byte length of a single encoded [`TaskSpec`]:
/// `32 (task_id) + 1 (kind) + 8 (estimated_cost) + 32 (input_root) + 32 (policy_digest)`.
pub const TASK_SPEC_WIRE_LEN: usize = DIGEST_LEN + 1 + 8 + DIGEST_LEN + DIGEST_LEN;

/// Minimum wire byte length of a single [`TaskResultRecord`] with an empty payload:
/// `32 (task_id) + 32 (output_digest) + 4 (len) + 8 (worker_cpu_ns) + 2 (worker_cores)`.
const RESULT_RECORD_MIN_WIRE_LEN: usize = DIGEST_LEN + DIGEST_LEN + 4 + 8 + 2;

const FRAME_TAG_HAVE_BLOBS_OFFER: u8 = 1;
const FRAME_TAG_WANT_BLOBS_REPLY: u8 = 2;
const FRAME_TAG_BLOB_CHUNK: u8 = 3;
const FRAME_TAG_TASK_SLICE_REQUEST: u8 = 4;
const FRAME_TAG_SIGNED_SLICE_RESPONSE: u8 = 5;

const DOMAIN_TASK_ID: &[u8] = b"blaze-compute-quic/task-id/v1\0";
const DOMAIN_SLICE_RESPONSE: &[u8] = b"blaze-compute-quic/slice-response/v1\0";

/// 32-byte BLAKE3 content digest.
pub type Digest = [u8; DIGEST_LEN];

/// 16-byte identifier selecting a worker's verification key.
pub type WorkerKeyId = [u8; WORKER_KEY_ID_LEN];

/// 32-byte authentication tag (keyed BLAKE3 MAC or signature digest).
pub type AuthTag = [u8; AUTH_TAG_LEN];

/// Constant-time 32-byte equality comparison.
#[inline]
pub fn ct_eq_32(a: &Digest, b: &Digest) -> bool {
    let mut diff = 0u8;
    for (&x, &y) in a.iter().zip(b.iter()) {
        diff |= x ^ y;
    }
    // Keep the full reduction observable before testing equality.
    core::hint::black_box(diff) == 0
}

/// Deterministic compilation phase represented by a shipped compute task.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[repr(u8)]
pub enum TaskKind {
    Heads = 1,
    Bodies = 2,
    Bzir01 = 3,
    OptScc = 4,
}

impl TaskKind {
    /// Canonical single-byte wire tag.
    #[inline]
    pub const fn to_u8(self) -> u8 {
        match self {
            TaskKind::Heads => 1,
            TaskKind::Bodies => 2,
            TaskKind::Bzir01 => 3,
            TaskKind::OptScc => 4,
        }
    }

    /// Decodes a single-byte wire tag, rejecting unknown tags with [`ProtocolError::UnknownTaskKind`].
    #[inline]
    pub const fn from_u8(tag: u8) -> Result<TaskKind, ProtocolError> {
        match tag {
            1 => Ok(TaskKind::Heads),
            2 => Ok(TaskKind::Bodies),
            3 => Ok(TaskKind::Bzir01),
            4 => Ok(TaskKind::OptScc),
            _ => Err(ProtocolError::UnknownTaskKind { tag }),
        }
    }
}

/// Content-addressed descriptor of one deterministic compute task.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct TaskSpec {
    pub task_id: Digest,
    pub kind: TaskKind,
    pub estimated_cost: u64,
    pub input_root: Digest,
    pub policy_digest: Digest,
}

impl TaskSpec {
    /// Computes the canonical BLAKE3 task identifier from its kind, input Merkle root, and policy digest.
    pub fn compute_canonical_task_id(
        kind: TaskKind,
        input_root: Digest,
        policy_digest: Digest,
    ) -> Digest {
        let mut hasher = blaze_blake3::Hasher::new();
        hasher.update(DOMAIN_TASK_ID);
        hasher.update(&[kind.to_u8()]);
        hasher.update(&input_root);
        hasher.update(&policy_digest);
        hasher.finalize()
    }

    /// Interprets [`Self::task_id`] as a portable [`ContentId`].
    #[inline]
    pub const fn task_content_id(&self) -> ContentId {
        ContentId(self.task_id)
    }

    /// Interprets [`Self::input_root`] as a portable [`ContentId`].
    #[inline]
    pub const fn input_content_id(&self) -> ContentId {
        ContentId(self.input_root)
    }

    /// Interprets [`Self::policy_digest`] as a portable [`ContentId`].
    #[inline]
    pub const fn policy_content_id(&self) -> ContentId {
        ContentId(self.policy_digest)
    }

    /// Interprets [`Self::task_id`] as a portable [`ItemKey`].
    #[inline]
    pub const fn item_key(&self) -> ItemKey {
        ItemKey(ContentId(self.task_id))
    }
}

/// Coordinator-to-worker Merkle blob offer for zero-redundant-copy subtree synchronization.
#[blaze::linear]
#[derive(Debug, PartialEq, Eq)]
pub struct HaveBlobsOffer {
    pub slice_id: u64,
    pub digests: Vec<Digest>,
}

impl<'a> DropWith<Alloc<'a>> for HaveBlobsOffer {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        self.digests.drop_with(cx);
    }
}

/// Worker-to-coordinator reply listing ONLY the digests absent from the worker's local CAS.
#[blaze::linear]
#[derive(Debug, PartialEq, Eq)]
pub struct WantBlobsReply {
    pub slice_id: u64,
    pub missing_digests: Vec<Digest>,
}

impl<'a> DropWith<Alloc<'a>> for WantBlobsReply {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        self.missing_digests.drop_with(cx);
    }
}

/// Self-verifying content-addressed blob payload.
///
/// [`WireFrame::decode`] verifies `blaze_blake3::hash(&bytes) == digest` before returning a
/// decoded `BlobChunk`.
#[blaze::linear]
#[derive(Debug, PartialEq, Eq)]
pub struct BlobChunk {
    pub digest: Digest,
    pub bytes: Vec<u8>,
}

impl BlobChunk {
    /// Builds a self-consistent [`BlobChunk`] by hashing `bytes` with BLAKE3.
    pub fn from_bytes(bytes: Vec<u8>) -> BlobChunk {
        let digest = blaze_blake3::hash(bytes.as_slice());
        BlobChunk { digest, bytes }
    }

    /// Verifies that `blaze_blake3::hash(self.bytes) == self.digest`.
    pub fn verify_digest(&self) -> Result<(), ProtocolError> {
        let actual = blaze_blake3::hash(self.bytes.as_slice());
        if ct_eq_32(&actual, &self.digest) {
            Ok(())
        } else {
            Err(ProtocolError::BlobDigestMismatch { expected: self.digest, actual })
        }
    }

    /// Interprets [`Self::digest`] as a portable [`ContentId`].
    #[inline]
    pub const fn content_id(&self) -> ContentId {
        ContentId(self.digest)
    }
}

impl<'a> DropWith<Alloc<'a>> for BlobChunk {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        self.bytes.drop_with(cx);
    }
}

/// Coordinator-to-worker request to execute a bounded slice of deterministic tasks.
#[blaze::linear]
#[derive(Debug, PartialEq, Eq)]
pub struct TaskSliceRequest {
    pub slice_id: u64,
    pub tasks: Vec<TaskSpec>,
}

impl<'a> DropWith<Alloc<'a>> for TaskSliceRequest {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        self.tasks.drop_with(cx);
    }
}

/// Deterministic output record produced by a worker for one [`TaskSpec`].
#[blaze::linear]
#[derive(Debug, PartialEq, Eq)]
pub struct TaskResultRecord {
    pub task_id: Digest,
    pub output_digest: Digest,
    pub output_bytes: Vec<u8>,
    pub worker_cpu_ns: u64,
    pub worker_cores: u16,
}

impl TaskResultRecord {
    /// Verifies that `blaze_blake3::hash(self.output_bytes) == self.output_digest`.
    pub fn verify_output_digest(&self) -> Result<(), ProtocolError> {
        let actual = blaze_blake3::hash(self.output_bytes.as_slice());
        if ct_eq_32(&actual, &self.output_digest) {
            Ok(())
        } else {
            Err(ProtocolError::OutputDigestMismatch {
                task_id: self.task_id,
                expected: self.output_digest,
                actual,
            })
        }
    }

    /// Deep-copies this record's output bytes into `alloc`.
    pub fn try_clone_in(&self) -> Result<TaskResultRecord, AllocFailure> using alloc: Alloc<'_> {
        let output_bytes = self.output_bytes.try_clone_in()?;
        Ok(TaskResultRecord {
            task_id: self.task_id,
            output_digest: self.output_digest,
            output_bytes,
            worker_cpu_ns: self.worker_cpu_ns,
            worker_cores: self.worker_cores,
        })
    }

    /// Interprets [`Self::task_id`] as a portable [`ContentId`].
    #[inline]
    pub const fn task_content_id(&self) -> ContentId {
        ContentId(self.task_id)
    }

    /// Interprets [`Self::output_digest`] as a portable [`ContentId`].
    #[inline]
    pub const fn output_content_id(&self) -> ContentId {
        ContentId(self.output_digest)
    }
}

impl<'a> DropWith<Alloc<'a>> for TaskResultRecord {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        self.output_bytes.drop_with(cx);
    }
}

/// Authenticated worker response wrapping one or more [`TaskResultRecord`]s.
///
/// Untrusted until passed through [`verify_slice_response`] to obtain a
/// [`VerifiedSliceResponse`].
#[blaze::linear]
#[derive(Debug, Eq)]
pub struct SignedSliceResponse {
    pub slice_id: u64,
    pub records: Vec<TaskResultRecord>,
    pub worker_key_id: WorkerKeyId,
    pub auth_tag: AuthTag,
}

impl PartialEq for SignedSliceResponse {
    fn eq(&self, other: &Self) -> bool {
        ct_eq_32(&self.auth_tag, &other.auth_tag)
            & (self.slice_id == other.slice_id
                && self.worker_key_id == other.worker_key_id
                && self.records == other.records)
    }
}

impl SignedSliceResponse {
    fn encoded_payload_len(&self) -> Result<usize, ProtocolError> {
        if self.records.len() > MAX_SLICE_TASKS {
            return Err(ProtocolError::TooManyTasks {
                count: self.records.len(),
                limit: MAX_SLICE_TASKS,
            });
        }
        let mut total = 8usize
            .checked_add(WORKER_KEY_ID_LEN)
            .and_then(|n| n.checked_add(AUTH_TAG_LEN))
            .and_then(|n| n.checked_add(4))
            .ok_or(ProtocolError::LengthOverflow)?;
        for rec in self.records.as_slice() {
            if rec.output_bytes.len() > MAX_BLOB_BYTES {
                return Err(ProtocolError::BlobTooLarge {
                    len: rec.output_bytes.len(),
                    limit: MAX_BLOB_BYTES,
                });
            }
            total = total
                .checked_add(RESULT_RECORD_MIN_WIRE_LEN)
                .and_then(|n| n.checked_add(rec.output_bytes.len()))
                .ok_or(ProtocolError::LengthOverflow)?;
        }
        Ok(total)
    }

    /// Computes the canonical BLAKE3 signing digest over all fields except `auth_tag`.
    pub fn signing_digest(&self) -> Result<Digest, ProtocolError> {
        let len = FRAME_HEADER_LEN
            .checked_add(self.encoded_payload_len()?)
            .ok_or(ProtocolError::LengthOverflow)?;
        if len > MAX_FRAME_BYTES {
            return Err(ProtocolError::FrameTooLarge { len, limit: MAX_FRAME_BYTES });
        }
        let count_u32 =
            u32::try_from(self.records.len()).map_err(|_| ProtocolError::LengthOverflow)?;
        let mut hasher = blaze_blake3::Hasher::new();
        hasher.update(DOMAIN_SLICE_RESPONSE);
        hasher.update(&self.slice_id.to_le_bytes());
        hasher.update(&self.worker_key_id);
        hasher.update(&count_u32.to_le_bytes());
        for record in self.records.as_slice() {
            let out_len_u32 = u32::try_from(record.output_bytes.len())
                .map_err(|_| ProtocolError::LengthOverflow)?;
            hasher.update(&record.task_id);
            hasher.update(&record.output_digest);
            hasher.update(&out_len_u32.to_le_bytes());
            hasher.update(record.output_bytes.as_slice());
            hasher.update(&record.worker_cpu_ns.to_le_bytes());
            hasher.update(&record.worker_cores.to_le_bytes());
        }
        Ok(hasher.finalize())
    }
}

impl<'a> DropWith<Alloc<'a>> for SignedSliceResponse {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        self.records.drop_with_alloc_elems(cx);
    }
}

/// Cryptographic verifier hook for [`SignedSliceResponse`] frames (keyed BLAKE3 MAC or Ed25519).
pub trait ResponseVerifier {
    /// Verifies `response.auth_tag` against `signing_digest` under `response.worker_key_id`.
    fn verify(
        &self,
        response: &SignedSliceResponse,
        signing_digest: &Digest,
    ) -> Result<(), VerifyError>;
}

/// Computes a keyed BLAKE3 MAC tag for `response` under `key`.
pub fn sign_slice_response_keyed_blake3(
    key: &Digest,
    response: &SignedSliceResponse,
) -> Result<AuthTag, ProtocolError> {
    let digest = response.signing_digest()?;
    Ok(blaze_blake3::keyed_hash(key, &digest))
}

/// Built-in `#![no_std]`, allocator-free keyed BLAKE3 MAC [`ResponseVerifier`] backed by a
/// compact sorted [`Vec`] key table.
#[blaze::linear]
#[derive(Debug, Eq)]
pub struct KeyedBlake3Verifier {
    keys: Vec<(WorkerKeyId, Digest)>,
}

impl PartialEq for KeyedBlake3Verifier {
    fn eq(&self, other: &Self) -> bool {
        // Key identifiers and table sizes are public. Visit every paired secret.
        let mut equal = self.keys.len() == other.keys.len();
        for ((id, key), (other_id, other_key)) in self.keys.iter().zip(other.keys.iter()) {
            equal &= (id == other_id) & ct_eq_32(key, other_key);
        }
        equal
    }
}

impl KeyedBlake3Verifier {
    /// Creates an empty verifier table with zero allocations.
    #[inline]
    pub const fn new() -> KeyedBlake3Verifier {
        KeyedBlake3Verifier { keys: Vec::<(WorkerKeyId, Digest)>::new() }
    }

    /// Registers or replaces the 32-byte MAC key for `worker_key_id`.
    pub fn try_insert_key(
        &mut self,
        worker_key_id: WorkerKeyId,
        key: Digest,
    ) -> Result<Option<Digest>, AllocFailure> using alloc: Alloc<'_> {
        sorted_map_try_insert(&mut self.keys, worker_key_id, key)
            .map_err(|refused| refused.why)
    }

    /// Removes the key registered for `worker_key_id`.
    pub fn remove_key(&mut self, worker_key_id: &WorkerKeyId) -> Option<Digest> {
        sorted_map_remove(&mut self.keys, worker_key_id)
    }

    /// Returns the number of registered worker keys.
    #[inline]
    pub fn len(&self) -> usize {
        self.keys.len()
    }

    /// Returns `true` when no worker keys are registered.
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.keys.is_empty()
    }
}

impl<'a> DropWith<Alloc<'a>> for KeyedBlake3Verifier {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        self.keys.drop_with(cx);
    }
}

impl ResponseVerifier for KeyedBlake3Verifier {
    fn verify(
        &self,
        response: &SignedSliceResponse,
        signing_digest: &Digest,
    ) -> Result<(), VerifyError> {
        let Some(key) = sorted_map_get(self.keys.as_slice(), &response.worker_key_id) else {
            return Err(VerifyError::UnknownWorkerKey { worker_key_id: response.worker_key_id });
        };
        let expected = blaze_blake3::keyed_hash(key, signing_digest);
        if ct_eq_32(&expected, &response.auth_tag) {
            Ok(())
        } else {
            Err(VerifyError::InvalidSignature { worker_key_id: response.worker_key_id })
        }
    }
}

/// Proof type witnessing that a [`SignedSliceResponse`] passed both cryptographic authentication
/// ([`ResponseVerifier::verify`]) and per-record BLAKE3 output-digest verification.
///
/// Constructible only via [`verify_slice_response`].
#[blaze::linear]
#[derive(Debug, PartialEq, Eq)]
pub struct VerifiedSliceResponse {
    inner: SignedSliceResponse,
}

impl VerifiedSliceResponse {
    /// Returns the verified slice identifier.
    #[inline]
    pub const fn slice_id(&self) -> u64 {
        self.inner.slice_id
    }

    /// Returns the verified worker key identifier.
    #[inline]
    pub const fn worker_key_id(&self) -> WorkerKeyId {
        self.inner.worker_key_id
    }

    /// Returns the verified authentication tag.
    #[inline]
    pub const fn auth_tag(&self) -> AuthTag {
        self.inner.auth_tag
    }

    /// Returns the verified task output records.
    #[inline]
    pub fn records(&self) -> &[TaskResultRecord] {
        self.inner.records.as_slice()
    }

    /// Unwraps the verified response for ownership transfer into the caller's store.
    #[inline]
    #[blaze::consumes]
    pub fn into_inner(self) -> SignedSliceResponse {
        self.inner
    }
}

impl<'a> DropWith<Alloc<'a>> for VerifiedSliceResponse {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        self.inner.drop_with(cx);
    }
}

/// Verifies `response` once (cryptographic signature + every record's BLAKE3 `output_digest`)
/// and returns a [`VerifiedSliceResponse`] proof token.
///
/// On verification failure, `response` is torn down cleanly via `alloc`.
pub fn verify_slice_response<V: ResponseVerifier>(
    response: SignedSliceResponse,
    verifier: &V,
) -> Result<VerifiedSliceResponse, VerifyError> using alloc: Alloc<'_> {
    verify_slice_response_planted(response, verifier, NoPlant)
}

/// Internal seam for deterministic simulation planted-bug controls (D165).
/// Shipped code passes [`NoPlant`], compiling both plant branches to `false`.
pub(crate) fn verify_slice_response_planted<
    V: ResponseVerifier,
    P: Planted<ClusterPlant>,
>(
    response: SignedSliceResponse,
    verifier: &V,
    plant: P,
) -> Result<VerifiedSliceResponse, VerifyError> using alloc: Alloc<'_> {
    let response = LinearGuard::new(response, |r| r.drop_with(alloc));
    let signing_digest = response.signing_digest().map_err(VerifyError::MalformedResponse)?;

    if !plant.has(ClusterPlant::SkipSignatureVerify) {
        verifier.verify(&response, &signing_digest)?;
    }

    // A signature authenticates the sequence, but each task must bind to exactly
    // one record. The scheduler checks membership against the outstanding slice.
    let count = response.records.len();
    if count == 0 {
        return Err(VerifyError::MalformedResponse(ProtocolError::Truncated {
            needed: RESULT_RECORD_MIN_WIRE_LEN,
            remaining: 0,
        }));
    }
    if count > 1 {
        let ids = Vec::<Digest>::try_with_capacity(count)
            .map_err(|err| VerifyError::MalformedResponse(ProtocolError::AllocFailed(err)))?;
        let mut ids = LinearGuard::new(ids, |v| v.drop_with(alloc));
        for record in response.records.as_slice() {
            ids.try_push(record.task_id).map_err(|refused| {
                VerifyError::MalformedResponse(ProtocolError::AllocFailed(refused.why))
            })?;
        }
        ids.sort_unstable();
        let mut last = None;
        retain_copy(&mut ids, |&id| last.replace(id) != Some(id));
        if ids.len() != count {
            return Err(VerifyError::MalformedResponse(ProtocolError::TooManyTasks {
                count,
                limit: ids.len(),
            }));
        }
    }

    if !plant.has(ClusterPlant::SkipOutputDigestVerify) {
        for record in response.records.as_slice() {
            if let Err(err) = record.verify_output_digest() {
                if let ProtocolError::OutputDigestMismatch { task_id, expected, actual } = err {
                    return Err(VerifyError::OutputDigestMismatch { task_id, expected, actual });
                }
                return Err(VerifyError::MalformedResponse(err));
            }
        }
    }

    Ok(VerifiedSliceResponse { inner: LinearGuard::dismiss(response) })
}

/// All canonical wire frames exchanged between coordinator and compute workers.
#[blaze::linear]
#[derive(Debug, PartialEq, Eq)]
pub enum WireFrame {
    HaveBlobsOffer(HaveBlobsOffer),
    WantBlobsReply(WantBlobsReply),
    BlobChunk(BlobChunk),
    TaskSliceRequest(TaskSliceRequest),
    SignedSliceResponse(SignedSliceResponse),
}

impl<'a> DropWith<Alloc<'a>> for WireFrame {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        match self {
            WireFrame::HaveBlobsOffer(msg) => msg.drop_with(cx),
            WireFrame::WantBlobsReply(msg) => msg.drop_with(cx),
            WireFrame::BlobChunk(chunk) => chunk.drop_with(cx),
            WireFrame::TaskSliceRequest(req) => req.drop_with(cx),
            WireFrame::SignedSliceResponse(resp) => resp.drop_with(cx),
        }
    }
}

/// Encodes `frame` into a freshly allocated canonical [`Vec`] byte buffer in `alloc`.
#[inline]
pub fn encode_frame(frame: &WireFrame) -> Result<Vec<u8>, ProtocolError> using alloc: Alloc<'_> {
    frame.encode()
}

/// Decodes a canonical [`WireFrame`] from `bytes` into `alloc`.
#[inline]
pub fn decode_frame(bytes: &[u8]) -> Result<WireFrame, ProtocolError> using alloc: Alloc<'_> {
    WireFrame::decode(bytes)
}

impl WireFrame {
    /// Encodes this frame into a newly allocated canonical byte vector in `alloc`.
    pub fn encode(&self) -> Result<Vec<u8>, ProtocolError> using alloc: Alloc<'_> {
        let mut out = LinearGuard::new(Vec::<u8>::new(), |v| v.drop_with(alloc));
        self.encode_into(&mut out)?;
        Ok(LinearGuard::dismiss(out))
    }

    /// Appends the canonical encoding of this frame onto `out`.
    /// On error, `out` is truncated back to its original length.
    pub fn encode_into(
        &self,
        out: &mut Vec<u8>,
    ) -> Result<(), ProtocolError> using alloc: Alloc<'_> {
        let payload_len = self.encoded_payload_len()?;
        let total_len = FRAME_HEADER_LEN
            .checked_add(payload_len)
            .ok_or(ProtocolError::LengthOverflow)?;
        if total_len > MAX_FRAME_BYTES {
            return Err(ProtocolError::FrameTooLarge { len: total_len, limit: MAX_FRAME_BYTES });
        }
        let payload_len_u32 =
            u32::try_from(payload_len).map_err(|_| ProtocolError::LengthOverflow)?;

        let start = out.len();
        start.checked_add(total_len).ok_or(ProtocolError::LengthOverflow)?;
        if let Err(err) = out.try_reserve_exact(total_len) {
            return Err(ProtocolError::AllocFailed(err));
        }

        let res = self.write_envelope_and_body(out, payload_len_u32);
        if res.is_err() {
            out.truncate(start);
        }
        res
    }

    /// Decodes a canonical [`WireFrame`] from `bytes` into `alloc`.
    ///
    /// Enforces all protocol bounds before allocation, rejects any truncation, trailing byte,
    /// invalid magic, or unknown tag, and verifies `blaze_blake3::hash(bytes) == digest` for
    /// [`WireFrame::BlobChunk`].
    pub fn decode(bytes: &[u8]) -> Result<WireFrame, ProtocolError> using alloc: Alloc<'_> {
        if bytes.len() > MAX_FRAME_BYTES {
            return Err(ProtocolError::FrameTooLarge { len: bytes.len(), limit: MAX_FRAME_BYTES });
        }

        let mut reader = ByteReader::new(bytes);
        let magic = reader.read_array::<8>()?;
        if magic != WIRE_MAGIC {
            return Err(ProtocolError::BadMagic { found: magic });
        }

        let tag = reader.read_u8()?;
        let declared_payload_u32 = reader.read_u32_le()?;
        let declared_payload =
            usize::try_from(declared_payload_u32).map_err(|_| ProtocolError::LengthOverflow)?;
        let declared_total = FRAME_HEADER_LEN
            .checked_add(declared_payload)
            .ok_or(ProtocolError::LengthOverflow)?;
        if declared_total > MAX_FRAME_BYTES {
            return Err(ProtocolError::FrameTooLarge {
                len: declared_total,
                limit: MAX_FRAME_BYTES,
            });
        }

        reader.require_remaining(declared_payload)?;

        let frame = match tag {
            FRAME_TAG_HAVE_BLOBS_OFFER => {
                let (slice_id, digests) = read_digest_list(&mut reader)?;
                WireFrame::HaveBlobsOffer(HaveBlobsOffer { slice_id, digests })
            }
            FRAME_TAG_WANT_BLOBS_REPLY => {
                let (slice_id, missing_digests) = read_digest_list(&mut reader)?;
                WireFrame::WantBlobsReply(WantBlobsReply { slice_id, missing_digests })
            }
            FRAME_TAG_BLOB_CHUNK => {
                let digest = reader.read_array::<DIGEST_LEN>()?;
                let len_u32 = reader.read_u32_le()?;
                let len = usize::try_from(len_u32).map_err(|_| ProtocolError::LengthOverflow)?;
                if len > MAX_BLOB_BYTES {
                    return Err(ProtocolError::BlobTooLarge { len, limit: MAX_BLOB_BYTES });
                }
                reader.require_remaining(len)?;
                let payload_slice = reader.read_slice(len)?;
                let payload = Vec::try_from_slice(payload_slice)?;
                let chunk = BlobChunk { digest, bytes: payload };
                if let Err(err) = chunk.verify_digest() {
                    chunk.drop_with(alloc);
                    return Err(err);
                }
                WireFrame::BlobChunk(chunk)
            }
            FRAME_TAG_TASK_SLICE_REQUEST => {
                let slice_id = reader.read_u64_le()?;
                let count_u32 = reader.read_u32_le()?;
                let count =
                    usize::try_from(count_u32).map_err(|_| ProtocolError::LengthOverflow)?;
                if count > MAX_SLICE_TASKS {
                    return Err(ProtocolError::TooManyTasks { count, limit: MAX_SLICE_TASKS });
                }
                let needed_bytes = count
                    .checked_mul(TASK_SPEC_WIRE_LEN)
                    .ok_or(ProtocolError::LengthOverflow)?;
                reader.require_remaining(needed_bytes)?;
                let tasks = Vec::<TaskSpec>::try_with_capacity(count)?;
                let mut tasks = LinearGuard::new(tasks, |v| v.drop_with(alloc));
                for _ in 0..count {
                    tasks.try_push(read_task_spec(&mut reader)?)
                        .map_err(|refused| ProtocolError::AllocFailed(refused.why))?;
                }
                WireFrame::TaskSliceRequest(TaskSliceRequest {
                    slice_id,
                    tasks: LinearGuard::dismiss(tasks),
                })
            }
            FRAME_TAG_SIGNED_SLICE_RESPONSE => {
                let slice_id = reader.read_u64_le()?;
                let worker_key_id = reader.read_array::<WORKER_KEY_ID_LEN>()?;
                let auth_tag = reader.read_array::<AUTH_TAG_LEN>()?;
                let count_u32 = reader.read_u32_le()?;
                let count =
                    usize::try_from(count_u32).map_err(|_| ProtocolError::LengthOverflow)?;
                if count > MAX_SLICE_TASKS {
                    return Err(ProtocolError::TooManyTasks { count, limit: MAX_SLICE_TASKS });
                }
                let min_bytes = count
                    .checked_mul(RESULT_RECORD_MIN_WIRE_LEN)
                    .ok_or(ProtocolError::LengthOverflow)?;
                if min_bytes > reader.remaining() {
                    return Err(ProtocolError::Truncated {
                        needed: min_bytes,
                        remaining: reader.remaining(),
                    });
                }
                let records = Vec::<TaskResultRecord>::try_with_capacity(count)?;
                let mut records = LinearGuard::new(records, |v| v.drop_with_alloc_elems(alloc));
                for _ in 0..count {
                    let record = read_result_record(&mut reader)?;
                    try_push_linear(&mut records, record).map_err(ProtocolError::AllocFailed)?;
                }
                WireFrame::SignedSliceResponse(SignedSliceResponse {
                    slice_id,
                    records: LinearGuard::dismiss(records),
                    worker_key_id,
                    auth_tag,
                })
            }
            _ => return Err(ProtocolError::UnknownFrameTag { tag }),
        };

        if let Err(err) = reader.require_remaining(0) {
            frame.drop_with(alloc);
            return Err(err);
        }
        Ok(frame)
    }

    fn frame_tag(&self) -> u8 {
        match self {
            WireFrame::HaveBlobsOffer(_) => FRAME_TAG_HAVE_BLOBS_OFFER,
            WireFrame::WantBlobsReply(_) => FRAME_TAG_WANT_BLOBS_REPLY,
            WireFrame::BlobChunk(_) => FRAME_TAG_BLOB_CHUNK,
            WireFrame::TaskSliceRequest(_) => FRAME_TAG_TASK_SLICE_REQUEST,
            WireFrame::SignedSliceResponse(_) => FRAME_TAG_SIGNED_SLICE_RESPONSE,
        }
    }

    fn encoded_payload_len(&self) -> Result<usize, ProtocolError> {
        match self {
            WireFrame::HaveBlobsOffer(msg) => encoded_digest_list_len(msg.digests.len()),
            WireFrame::WantBlobsReply(msg) => encoded_digest_list_len(msg.missing_digests.len()),
            WireFrame::BlobChunk(chunk) => {
                if chunk.bytes.len() > MAX_BLOB_BYTES {
                    return Err(ProtocolError::BlobTooLarge {
                        len: chunk.bytes.len(),
                        limit: MAX_BLOB_BYTES,
                    });
                }
                DIGEST_LEN
                    .checked_add(4)
                    .and_then(|n| n.checked_add(chunk.bytes.len()))
                    .ok_or(ProtocolError::LengthOverflow)
            }
            WireFrame::TaskSliceRequest(req) => {
                if req.tasks.len() > MAX_SLICE_TASKS {
                    return Err(ProtocolError::TooManyTasks {
                        count: req.tasks.len(),
                        limit: MAX_SLICE_TASKS,
                    });
                }
                let tasks_bytes = req
                    .tasks
                    .len()
                    .checked_mul(TASK_SPEC_WIRE_LEN)
                    .ok_or(ProtocolError::LengthOverflow)?;
                8usize
                    .checked_add(4)
                    .and_then(|n| n.checked_add(tasks_bytes))
                    .ok_or(ProtocolError::LengthOverflow)
            }
            WireFrame::SignedSliceResponse(resp) => resp.encoded_payload_len(),
        }
    }

    fn write_envelope_and_body(
        &self,
        out: &mut Vec<u8>,
        payload_len_u32: u32,
    ) -> Result<(), ProtocolError> using alloc: Alloc<'_> {
        push_bytes(out, &WIRE_MAGIC)?;
        push_bytes(out, &[self.frame_tag()])?;
        push_bytes(out, &payload_len_u32.to_le_bytes())?;

        match self {
            WireFrame::HaveBlobsOffer(msg) => {
                write_digest_list(out, msg.slice_id, msg.digests.as_slice())
            }
            WireFrame::WantBlobsReply(msg) => {
                write_digest_list(out, msg.slice_id, msg.missing_digests.as_slice())
            }
            WireFrame::BlobChunk(chunk) => {
                let len_u32 = u32::try_from(chunk.bytes.len())
                    .map_err(|_| ProtocolError::LengthOverflow)?;
                push_bytes(out, &chunk.digest)?;
                push_bytes(out, &len_u32.to_le_bytes())?;
                push_bytes(out, chunk.bytes.as_slice())
            }
            WireFrame::TaskSliceRequest(req) => {
                let count_u32 = u32::try_from(req.tasks.len())
                    .map_err(|_| ProtocolError::LengthOverflow)?;
                push_bytes(out, &req.slice_id.to_le_bytes())?;
                push_bytes(out, &count_u32.to_le_bytes())?;
                for spec in req.tasks.as_slice() {
                    push_bytes(out, &spec.task_id)?;
                    push_bytes(out, &[spec.kind.to_u8()])?;
                    push_bytes(out, &spec.estimated_cost.to_le_bytes())?;
                    push_bytes(out, &spec.input_root)?;
                    push_bytes(out, &spec.policy_digest)?;
                }
                Ok(())
            }
            WireFrame::SignedSliceResponse(resp) => {
                let count_u32 = u32::try_from(resp.records.len())
                    .map_err(|_| ProtocolError::LengthOverflow)?;
                push_bytes(out, &resp.slice_id.to_le_bytes())?;
                push_bytes(out, &resp.worker_key_id)?;
                push_bytes(out, &resp.auth_tag)?;
                push_bytes(out, &count_u32.to_le_bytes())?;
                for rec in resp.records.as_slice() {
                    let out_len_u32 = u32::try_from(rec.output_bytes.len())
                        .map_err(|_| ProtocolError::LengthOverflow)?;
                    push_bytes(out, &rec.task_id)?;
                    push_bytes(out, &rec.output_digest)?;
                    push_bytes(out, &out_len_u32.to_le_bytes())?;
                    push_bytes(out, rec.output_bytes.as_slice())?;
                    push_bytes(out, &rec.worker_cpu_ns.to_le_bytes())?;
                    push_bytes(out, &rec.worker_cores.to_le_bytes())?;
                }
                Ok(())
            }
        }
    }
}

fn read_task_spec(reader: &mut ByteReader<'_>) -> Result<TaskSpec, ProtocolError> {
    let task_id = reader.read_array::<DIGEST_LEN>()?;
    let kind = TaskKind::from_u8(reader.read_u8()?)?;
    let estimated_cost = reader.read_u64_le()?;
    let input_root = reader.read_array::<DIGEST_LEN>()?;
    let policy_digest = reader.read_array::<DIGEST_LEN>()?;
    Ok(TaskSpec { task_id, kind, estimated_cost, input_root, policy_digest })
}

fn read_result_record(
    reader: &mut ByteReader<'_>,
) -> Result<TaskResultRecord, ProtocolError> using alloc: Alloc<'_> {
    let task_id = reader.read_array::<DIGEST_LEN>()?;
    let output_digest = reader.read_array::<DIGEST_LEN>()?;
    let out_len_u32 = reader.read_u32_le()?;
    let out_len = usize::try_from(out_len_u32).map_err(|_| ProtocolError::LengthOverflow)?;
    if out_len > MAX_BLOB_BYTES {
        return Err(ProtocolError::BlobTooLarge { len: out_len, limit: MAX_BLOB_BYTES });
    }
    let out_slice = reader.read_slice(out_len)?;
    let worker_cpu_ns = reader.read_u64_le()?;
    let worker_cores = reader.read_u16_le()?;
    let output_bytes = Vec::try_from_slice(out_slice)?;
    Ok(TaskResultRecord { task_id, output_digest, output_bytes, worker_cpu_ns, worker_cores })
}

fn encoded_digest_list_len(count: usize) -> Result<usize, ProtocolError> {
    if count > MAX_SUBTREE_BLOBS {
        return Err(ProtocolError::TooManyBlobs { count, limit: MAX_SUBTREE_BLOBS });
    }
    let digests_bytes = count
        .checked_mul(DIGEST_LEN)
        .ok_or(ProtocolError::LengthOverflow)?;
    8usize
        .checked_add(4)
        .and_then(|n| n.checked_add(digests_bytes))
        .ok_or(ProtocolError::LengthOverflow)
}

fn write_digest_list(
    out: &mut Vec<u8>,
    slice_id: u64,
    digests: &[Digest],
) -> Result<(), ProtocolError> using alloc: Alloc<'_> {
    let count_u32 = u32::try_from(digests.len()).map_err(|_| ProtocolError::LengthOverflow)?;
    push_bytes(out, &slice_id.to_le_bytes())?;
    push_bytes(out, &count_u32.to_le_bytes())?;
    for digest in digests {
        push_bytes(out, digest)?;
    }
    Ok(())
}

fn read_digest_list(
    reader: &mut ByteReader<'_>,
) -> Result<(u64, Vec<Digest>), ProtocolError> using alloc: Alloc<'_> {
    let slice_id = reader.read_u64_le()?;
    let count_u32 = reader.read_u32_le()?;
    let count = usize::try_from(count_u32).map_err(|_| ProtocolError::LengthOverflow)?;
    if count > MAX_SUBTREE_BLOBS {
        return Err(ProtocolError::TooManyBlobs { count, limit: MAX_SUBTREE_BLOBS });
    }
    let needed = count
        .checked_mul(DIGEST_LEN)
        .ok_or(ProtocolError::LengthOverflow)?;
    reader.require_remaining(needed)?;
    let digests = Vec::<Digest>::try_with_capacity(count)?;
    let mut digests = LinearGuard::new(digests, |v| v.drop_with(alloc));
    for _ in 0..count {
        digests.try_push(reader.read_array::<DIGEST_LEN>()?)
            .map_err(|refused| ProtocolError::AllocFailed(refused.why))?;
    }
    Ok((slice_id, LinearGuard::dismiss(digests)))
}

#[inline]
fn push_bytes(
    out: &mut Vec<u8>,
    bytes: &[u8],
) -> Result<(), ProtocolError> using alloc: Alloc<'_> {
    out.try_extend_from_slice(bytes)
        .map_err(ProtocolError::AllocFailed)
}

/// Bounds-checked cursor over a borrowed byte slice; never panics or indexes unchecked.
struct ByteReader<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> ByteReader<'a> {
    #[inline]
    const fn new(bytes: &'a [u8]) -> ByteReader<'a> {
        ByteReader { bytes, pos: 0 }
    }

    #[inline]
    const fn remaining(&self) -> usize {
        self.bytes.len().saturating_sub(self.pos)
    }

    #[inline]
    fn read_slice(&mut self, len: usize) -> Result<&'a [u8], ProtocolError> {
        let end = self.pos.checked_add(len).ok_or(ProtocolError::Truncated {
            needed: len,
            remaining: self.remaining(),
        })?;
        let Some(slice) = self.bytes.get(self.pos..end) else {
            return Err(ProtocolError::Truncated { needed: len, remaining: self.remaining() });
        };
        self.pos = end;
        Ok(slice)
    }

    #[inline]
    fn read_u8(&mut self) -> Result<u8, ProtocolError> {
        let [byte] = self.read_array::<1>()?;
        Ok(byte)
    }

    #[inline]
    fn read_array<const N: usize>(&mut self) -> Result<[u8; N], ProtocolError> {
        let slice = self.read_slice(N)?;
        <[u8; N]>::try_from(slice)
            .map_err(|_| ProtocolError::Truncated { needed: N, remaining: slice.len() })
    }

    #[inline]
    fn read_u16_le(&mut self) -> Result<u16, ProtocolError> {
        Ok(u16::from_le_bytes(self.read_array::<2>()?))
    }

    #[inline]
    fn read_u32_le(&mut self) -> Result<u32, ProtocolError> {
        Ok(u32::from_le_bytes(self.read_array::<4>()?))
    }

    #[inline]
    fn read_u64_le(&mut self) -> Result<u64, ProtocolError> {
        Ok(u64::from_le_bytes(self.read_array::<8>()?))
    }

    #[inline]
    fn require_remaining(&self, needed: usize) -> Result<(), ProtocolError> {
        let remaining = self.remaining();
        match remaining.checked_sub(needed) {
            None => Err(ProtocolError::Truncated { needed, remaining }),
            Some(0) => Ok(()),
            Some(count) => Err(ProtocolError::TrailingBytes { count }),
        }
    }
}

/// Typed wire encoding, decoding, and integrity error.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ProtocolError {
    BadMagic { found: [u8; 8] },
    UnknownFrameTag { tag: u8 },
    UnknownTaskKind { tag: u8 },
    Truncated { needed: usize, remaining: usize },
    TrailingBytes { count: usize },
    FrameTooLarge { len: usize, limit: usize },
    TooManyTasks { count: usize, limit: usize },
    TooManyBlobs { count: usize, limit: usize },
    BlobTooLarge { len: usize, limit: usize },
    BlobDigestMismatch { expected: Digest, actual: Digest },
    OutputDigestMismatch { task_id: Digest, expected: Digest, actual: Digest },
    LengthOverflow,
    AllocFailed(AllocFailure),
}

impl From<AllocFailure> for ProtocolError {
    fn from(error: AllocFailure) -> Self {
        Self::AllocFailed(error)
    }
}

impl fmt::Display for ProtocolError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ProtocolError::BadMagic { found } => {
                write!(f, "invalid BZQC01 wire magic: {found:02x?}")
            }
            ProtocolError::UnknownFrameTag { tag } => {
                write!(f, "unknown BZQC01 frame tag {tag}")
            }
            ProtocolError::UnknownTaskKind { tag } => {
                write!(f, "unknown BZQC01 task kind tag {tag}")
            }
            ProtocolError::Truncated { needed, remaining } => {
                write!(f, "truncated BZQC01 frame: needed {needed} bytes, only {remaining} left")
            }
            ProtocolError::TrailingBytes { count } => {
                write!(f, "BZQC01 frame has {count} unexpected trailing bytes")
            }
            ProtocolError::FrameTooLarge { len, limit } => {
                write!(f, "BZQC01 frame length {len} exceeds limit {limit}")
            }
            ProtocolError::TooManyTasks { count, limit } => {
                write!(f, "BZQC01 slice task count {count} exceeds limit {limit}")
            }
            ProtocolError::TooManyBlobs { count, limit } => {
                write!(f, "BZQC01 subtree blob count {count} exceeds limit {limit}")
            }
            ProtocolError::BlobTooLarge { len, limit } => {
                write!(f, "BZQC01 blob byte length {len} exceeds limit {limit}")
            }
            ProtocolError::BlobDigestMismatch { expected, actual } => {
                write!(
                    f,
                    "BZQC01 blob digest mismatch: expected {}, got {}",
                    ContentId(*expected),
                    ContentId(*actual)
                )
            }
            ProtocolError::OutputDigestMismatch { task_id, expected, actual } => {
                write!(
                    f,
                    "BZQC01 task {} output digest mismatch: expected {}, got {}",
                    ContentId(*task_id),
                    ContentId(*expected),
                    ContentId(*actual)
                )
            }
            ProtocolError::LengthOverflow => {
                f.write_str("BZQC01 wire length arithmetic overflow")
            }
            ProtocolError::AllocFailed(failure) => {
                write!(f, "BZQC01 allocation failure: {failure}")
            }
        }
    }
}

impl core::error::Error for ProtocolError {}

/// Typed verification error returned by [`ResponseVerifier`] and [`verify_slice_response`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum VerifyError {
    UnknownWorkerKey { worker_key_id: WorkerKeyId },
    InvalidSignature { worker_key_id: WorkerKeyId },
    OutputDigestMismatch { task_id: Digest, expected: Digest, actual: Digest },
    MalformedResponse(ProtocolError),
}

impl fmt::Display for VerifyError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            VerifyError::UnknownWorkerKey { worker_key_id } => {
                write!(f, "unknown worker verification key {worker_key_id:02x?}")
            }
            VerifyError::InvalidSignature { worker_key_id } => {
                write!(f, "invalid slice response signature for key {worker_key_id:02x?}")
            }
            VerifyError::OutputDigestMismatch { task_id, expected, actual } => {
                write!(
                    f,
                    "verified slice task {} output digest mismatch: expected {}, got {}",
                    ContentId(*task_id),
                    ContentId(*expected),
                    ContentId(*actual)
                )
            }
            VerifyError::MalformedResponse(err) => {
                write!(f, "malformed slice response during verification: {err}")
            }
        }
    }
}

impl core::error::Error for VerifyError {}
