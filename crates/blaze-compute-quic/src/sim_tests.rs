//! Unit tests and `blaze-sim` distributed fault-injection DST (Rule #43 `dst-not-review`) with
//! planted-bug controls (D165) for [`crate::protocol`] and [`crate::scheduler`].
//!
//! Every test provisions an explicit [`Alloc`] and tears down linear values with [`DropWith`].
//! Unit tests use [`Counting`] to verify zero live blocks and zero leaked bytes on exit.

use core::fmt;

use blaze_id::ContentId;
use blaze_own::cap::Vec;
use blaze_own::testing::{Counting, FailAt, TestHeap, heap};
use blaze_own::{Alloc, AllocFailure, DropWith, Erased, LinearGuard};
use blaze_sim::{Broken, Config, Tape, check, controls};

use crate::protocol::{
    AUTH_TAG_LEN, BlobChunk, DIGEST_LEN, Digest, FRAME_HEADER_LEN, HaveBlobsOffer,
    KeyedBlake3Verifier, MAX_BLOB_BYTES, MAX_FRAME_BYTES, MAX_SLICE_TASKS, MAX_SUBTREE_BLOBS,
    ProtocolError, SignedSliceResponse, TaskKind, TaskResultRecord, TaskSliceRequest, TaskSpec,
    VerifyError, WIRE_MAGIC, WORKER_KEY_ID_LEN, WantBlobsReply, WireFrame, WorkerKeyId,
    decode_frame, encode_frame, sign_slice_response_keyed_blake3, verify_slice_response,
};
use crate::scheduler::{
    ClusterAction, ClusterConfig, ClusterError, ClusterEvent, ClusterOutcome, ClusterPlant,
    ComputeCluster, PeerDescriptor, PeerId, PeerKind, PeerState,
    QuarantineReason, TaskSubmission,
};
use crate::unmanaged::{
    sorted_map_get, sorted_map_try_insert, sorted_set_contains, sorted_set_try_insert, try_push_linear,
};

fn make_digest(seed: u8) -> Digest {
    blaze_blake3::hash(&[seed, seed.wrapping_mul(17), seed.wrapping_add(3)])
}

fn make_key_id(peer: PeerId) -> WorkerKeyId {
    let mut id = [0u8; WORKER_KEY_ID_LEN];
    let bytes = peer.0.to_le_bytes();
    if let Some(prefix) = id.get_mut(..4) {
        prefix.copy_from_slice(&bytes);
    }
    if let Some(tag) = id.get_mut(4..12) {
        tag.copy_from_slice(b"BZWORKER");
    }
    id
}

fn make_worker_key(peer: PeerId) -> Digest {
    let mut material = [0u8; 12];
    if let Some(head) = material.get_mut(..8) {
        head.copy_from_slice(b"KEY_SEED");
    }
    if let Some(tail) = material.get_mut(8..12) {
        tail.copy_from_slice(&peer.0.to_le_bytes());
    }
    blaze_blake3::hash(&material)
}

fn make_task_spec(kind: TaskKind, cost: u64, input_root: Digest, policy: Digest) -> TaskSpec {
    let task_id = TaskSpec::compute_canonical_task_id(kind, input_root, policy);
    TaskSpec { task_id, kind, estimated_cost: cost, input_root, policy_digest: policy }
}

/// Owned sorted CAS map `(Digest, Vec<u8>)` with zero stored allocators.
#[blaze::linear]
struct ByteCas {
    entries: Vec<(Digest, Vec<u8>)>,
}

impl ByteCas {
    const fn new() -> ByteCas {
        ByteCas { entries: Vec::<(Digest, Vec<u8>)>::new() }
    }

    fn contains_key(&self, digest: &Digest) -> bool {
        sorted_map_get(self.entries.as_slice(), digest).is_some()
    }

    fn get(&self, digest: &Digest) -> Option<&Vec<u8>> {
        sorted_map_get(self.entries.as_slice(), digest)
    }

    fn insert(
        &mut self,
        digest: Digest,
        #[blaze::consumes] bytes: Vec<u8>,
    ) -> Result<(), AllocFailure> using alloc: Alloc<'_> {
        match sorted_map_try_insert(&mut self.entries, digest, bytes) {
            Ok(Some(old)) => {
                old.drop_with(alloc);
                Ok(())
            }
            Ok(None) => Ok(()),
            Err(refused) => {
                refused.value.1.drop_with(alloc);
                Err(refused.why)
            }
        }
    }
}

impl<'a> DropWith<Alloc<'a>> for ByteCas {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        self.entries.drop_with_fn(cx, |(_, bytes)| bytes.drop_with(cx));
    }
}

/// Deterministic local reference oracle computing the exact expected output bytes and digest
/// for `spec` given its required blobs in `cas`.
fn reference_compute(
    spec: &TaskSpec,
    required_blobs: &[Digest],
    cas: &ByteCas,
) -> (Vec<u8>, Digest) using alloc: Alloc<'_> {
    let mut hasher = blaze_blake3::Hasher::new();
    hasher.update(b"blaze-compute-quic/oracle/v1\0");
    hasher.update(&spec.task_id);
    hasher.update(&[spec.kind.to_u8()]);
    hasher.update(&spec.input_root);
    hasher.update(&spec.policy_digest);
    for digest in required_blobs {
        hasher.update(digest);
        if let Some(blob) = cas.get(digest) {
            hasher.update(blob.as_slice());
        }
    }
    let summary = hasher.finalize();

    // Deterministic 48-byte artifact payload combining task kind tag, summary, and cost.
    let mut out = Vec::<u8>::with_capacity(48);
    out.extend_from_slice(b"BZOUT01\0");
    out.extend_from_slice(&summary);
    out.extend_from_slice(&spec.estimated_cost.to_le_bytes());
    let output_digest = blaze_blake3::hash(out.as_slice());
    (out, output_digest)
}

#[test]
fn wire_protocol_canonical_round_trip() {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    let alloc = erased.handle();
    with alloc = alloc {
        let d1 = make_digest(1);
        let d2 = make_digest(2);
        let policy = make_digest(99);

        // 1. HaveBlobsOffer
        let offer = WireFrame::HaveBlobsOffer(HaveBlobsOffer {
            slice_id: 42,
            digests: Vec::from_slice(&[d1, d2]),
        });
        let encoded_offer = match encode_frame(&offer) {
            Ok(bytes) => bytes,
            Err(err) => {
                offer.drop_with(alloc);
                assert_eq!(Ok(()), Err(err));
                return;
            }
        };
        let decoded_offer = match decode_frame(encoded_offer.as_slice()) {
            Ok(frame) => frame,
            Err(err) => {
                encoded_offer.drop_with(alloc);
                offer.drop_with(alloc);
                assert_eq!(Ok(()), Err(err));
                return;
            }
        };
        let offer = LinearGuard::new(offer, |v| v.drop_with(alloc));
        let encoded_offer = LinearGuard::new(encoded_offer, |v| v.drop_with(alloc));
        let decoded_offer = LinearGuard::new(decoded_offer, |v| v.drop_with(alloc));
        assert_eq!(*decoded_offer, *offer);
        let reencoded_offer = match decoded_offer.encode() {
            Ok(bytes) => LinearGuard::new(bytes, |v| v.drop_with(alloc)),
            Err(err) => {
                assert_eq!(Ok(()), Err(err));
                return;
            }
        };
        assert_eq!(reencoded_offer.as_slice(), encoded_offer.as_slice());

        // 2. WantBlobsReply
        let reply = WireFrame::WantBlobsReply(WantBlobsReply {
            slice_id: 42,
            missing_digests: Vec::from_slice(&[d2]),
        });
        let encoded_reply = match encode_frame(&reply) {
            Ok(bytes) => bytes,
            Err(err) => {
                reply.drop_with(alloc);
                assert_eq!(Ok(()), Err(err));
                return;
            }
        };
        let decoded_reply = match decode_frame(encoded_reply.as_slice()) {
            Ok(frame) => frame,
            Err(err) => {
                encoded_reply.drop_with(alloc);
                reply.drop_with(alloc);
                assert_eq!(Ok(()), Err(err));
                return;
            }
        };
        let reply = LinearGuard::new(reply, |v| v.drop_with(alloc));
        encoded_reply.drop_with(alloc);
        let decoded_reply = LinearGuard::new(decoded_reply, |v| v.drop_with(alloc));
        assert_eq!(*decoded_reply, *reply);

        // 3. Self-verifying BlobChunk
        let chunk = BlobChunk::from_bytes(Vec::from_slice(b"merkle-node-payload-bzir01"));
        let chunk = LinearGuard::new(chunk, |v| v.drop_with(alloc));
        assert_eq!(chunk.verify_digest(), Ok(()));
        assert_eq!(chunk.content_id(), ContentId(chunk.digest));
        let chunk_frame = WireFrame::BlobChunk(LinearGuard::dismiss(chunk));
        let encoded_chunk = match chunk_frame.encode() {
            Ok(bytes) => bytes,
            Err(err) => {
                chunk_frame.drop_with(alloc);
                assert_eq!(Ok(()), Err(err));
                return;
            }
        };
        let decoded_chunk = match WireFrame::decode(encoded_chunk.as_slice()) {
            Ok(frame) => frame,
            Err(err) => {
                encoded_chunk.drop_with(alloc);
                chunk_frame.drop_with(alloc);
                assert_eq!(Ok(()), Err(err));
                return;
            }
        };
        let chunk_frame = LinearGuard::new(chunk_frame, |v| v.drop_with(alloc));
        encoded_chunk.drop_with(alloc);
        let decoded_chunk = LinearGuard::new(decoded_chunk, |v| v.drop_with(alloc));
        assert_eq!(*decoded_chunk, *chunk_frame);

        // 4. TaskSliceRequest covering all four TaskKinds
        let t_heads = make_task_spec(TaskKind::Heads, 100, d1, policy);
        let t_bodies = make_task_spec(TaskKind::Bodies, 200, d2, policy);
        let t_bzir = make_task_spec(TaskKind::Bzir01, 400, d1, policy);
        let t_opt = make_task_spec(TaskKind::OptScc, 800, d2, policy);
        assert_eq!(t_heads.task_content_id(), ContentId(t_heads.task_id));
        assert_eq!(t_heads.input_content_id(), ContentId(t_heads.input_root));
        assert_eq!(t_heads.policy_content_id(), ContentId(t_heads.policy_digest));
        assert_eq!(t_heads.item_key().0, ContentId(t_heads.task_id));

        let req = WireFrame::TaskSliceRequest(TaskSliceRequest {
            slice_id: 7,
            tasks: Vec::from_slice(&[t_heads, t_bodies, t_bzir, t_opt]),
        });
        let encoded_req = match req.encode() {
            Ok(bytes) => bytes,
            Err(err) => {
                req.drop_with(alloc);
                assert_eq!(Ok(()), Err(err));
                return;
            }
        };
        let decoded_req = match WireFrame::decode(encoded_req.as_slice()) {
            Ok(frame) => frame,
            Err(err) => {
                encoded_req.drop_with(alloc);
                req.drop_with(alloc);
                assert_eq!(Ok(()), Err(err));
                return;
            }
        };
        let req = LinearGuard::new(req, |v| v.drop_with(alloc));
        encoded_req.drop_with(alloc);
        let decoded_req = LinearGuard::new(decoded_req, |v| v.drop_with(alloc));
        assert_eq!(*decoded_req, *req);

        // 5. SignedSliceResponse + ResponseVerifier + VerifiedSliceResponse proof type
        let out_bytes = Vec::from_slice(b"compiled-opt-scc-artifact");
        let out_digest = blaze_blake3::hash(out_bytes.as_slice());
        let mut records = Vec::with_capacity(1);
        records.push(TaskResultRecord {
            task_id: t_opt.task_id,
            output_digest: out_digest,
            output_bytes: out_bytes,
            worker_cpu_ns: 1_234_567,
            worker_cores: 128,
        });
        let key_id = make_key_id(PeerId(1));
        let key = make_worker_key(PeerId(1));
        let mut resp = SignedSliceResponse {
            slice_id: 7,
            records,
            worker_key_id: key_id,
            auth_tag: [0u8; AUTH_TAG_LEN],
        };
        let tag = match sign_slice_response_keyed_blake3(&key, &resp) {
            Ok(tag) => tag,
            Err(err) => {
                resp.drop_with(alloc);
                assert_eq!(Ok(()), Err(err));
                return;
            }
        };
        resp.auth_tag = tag;

        let resp_frame = WireFrame::SignedSliceResponse(resp);
        let encoded_resp = match resp_frame.encode() {
            Ok(bytes) => bytes,
            Err(err) => {
                resp_frame.drop_with(alloc);
                assert_eq!(Ok(()), Err(err));
                return;
            }
        };
        resp_frame.drop_with(alloc);

        let decoded_resp = match WireFrame::decode(encoded_resp.as_slice()) {
            Ok(WireFrame::SignedSliceResponse(r)) => r,
            Ok(other @ (WireFrame::HaveBlobsOffer(_)
            | WireFrame::WantBlobsReply(_)
            | WireFrame::BlobChunk(_)
            | WireFrame::TaskSliceRequest(_))) => {
                other.drop_with(alloc);
                encoded_resp.drop_with(alloc);
                panic!("expected SignedSliceResponse");
            }
            Err(err) => {
                encoded_resp.drop_with(alloc);
                assert_eq!(Ok(()), Err(err));
                return;
            }
        };
        encoded_resp.drop_with(alloc);

        let mut verifier = LinearGuard::new(KeyedBlake3Verifier::new(), |v| v.drop_with(alloc));
        let decoded_resp = LinearGuard::new(decoded_resp, |v| v.drop_with(alloc));
        assert_eq!(verifier.try_insert_key(key_id, key), Ok(None));
        let verified = match verify_slice_response(LinearGuard::dismiss(decoded_resp), &*verifier) {
            Ok(v) => LinearGuard::new(v, |v| v.drop_with(alloc)),
            Err(err) => {
                assert_eq!(Ok(()), Err(err));
                return;
            }
        };
        assert_eq!(verified.slice_id(), 7);
        assert_eq!(verified.worker_key_id(), key_id);
        assert_eq!(verified.auth_tag(), tag);
        assert_eq!(verified.records().len(), 1);
    }
    assert_eq!(counting.live(), 0);
    assert_eq!(counting.live_bytes(), 0);
}

#[test]
fn wire_protocol_rejects_truncation_trailing_oversized_and_corrupt_frames() -> Result<(), ProtocolError> {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    let alloc = erased.handle();
    with alloc = alloc {
        let chunk = BlobChunk::from_bytes(Vec::from_slice(b"integrity-checked-blob"));
        let frame = WireFrame::BlobChunk(chunk);
        let encoded = match frame.encode() {
            Ok(bytes) => LinearGuard::new(bytes, |v| v.drop_with(alloc)),
            Err(err) => {
                frame.drop_with(alloc);
                return Err(err);
            }
        };
        frame.drop_with(alloc);

        // Every strict prefix must fail with Truncated (and leak zero bytes).
        let mut cut = 0usize;
        while cut < encoded.len() {
            if let Some(prefix) = encoded.as_slice().get(..cut) {
                let res = WireFrame::decode(prefix);
                let ok = matches!(res, Err(ProtocolError::Truncated { .. }));
                if let Ok(unexpected) = res {
                    unexpected.drop_with(alloc);
                }
                assert!(ok, "prefix len {cut} must fail as Truncated");
            }
            cut += 1;
        }

        // Trailing byte must fail with TrailingBytes.
        let mut with_trailing = Vec::from_slice(encoded.as_slice());
        with_trailing.push(0xAA);
        let trailing_res = WireFrame::decode(with_trailing.as_slice());
        let trailing_ok = matches!(trailing_res, Err(ProtocolError::TrailingBytes { count: 1 }));
        if let Ok(unexpected) = trailing_res {
            unexpected.drop_with(alloc);
        }
        with_trailing.drop_with(alloc);
        assert!(trailing_ok, "expected TrailingBytes(1)");

        // Bad magic.
        let mut bad_magic = Vec::from_slice(encoded.as_slice());
        if let Some(first) = bad_magic.get_mut(0) {
            *first ^= 0xFF;
        }
        let magic_res = WireFrame::decode(bad_magic.as_slice());
        let magic_ok = matches!(magic_res, Err(ProtocolError::BadMagic { .. }));
        if let Ok(unexpected) = magic_res {
            unexpected.drop_with(alloc);
        }
        bad_magic.drop_with(alloc);
        assert!(magic_ok, "expected BadMagic");

        // Unknown frame tag.
        let mut bad_tag = Vec::from_slice(encoded.as_slice());
        if let Some(tag_slot) = bad_tag.get_mut(8) {
            *tag_slot = 99;
        }
        let tag_res = WireFrame::decode(bad_tag.as_slice());
        let tag_ok = matches!(tag_res, Err(ProtocolError::UnknownFrameTag { tag: 99 }));
        if let Ok(unexpected) = tag_res {
            unexpected.drop_with(alloc);
        }
        bad_tag.drop_with(alloc);
        assert!(tag_ok, "expected UnknownFrameTag(99)");

        // Corrupted BlobChunk byte must fail BLAKE3 digest verification on decode.
        let mut corrupt_blob = Vec::from_slice(encoded.as_slice());
        if let Some(last) = corrupt_blob.last_mut() {
            *last ^= 0x01;
        }
        let corrupt_res = WireFrame::decode(corrupt_blob.as_slice());
        let corrupt_ok = matches!(corrupt_res, Err(ProtocolError::BlobDigestMismatch { .. }));
        if let Ok(unexpected) = corrupt_res {
            unexpected.drop_with(alloc);
        }
        corrupt_blob.drop_with(alloc);
        assert!(corrupt_ok, "expected BlobDigestMismatch");

        // Hostile header claiming payload past MAX_FRAME_BYTES must reject without allocating.
        let over_u32 = u32::try_from(MAX_FRAME_BYTES)?;
        let mut oversized_hdr = Vec::with_capacity(FRAME_HEADER_LEN);
        oversized_hdr.extend_from_slice(&WIRE_MAGIC);
        oversized_hdr.push(1);
        oversized_hdr.extend_from_slice(&over_u32.to_le_bytes());
        let over_res = WireFrame::decode(oversized_hdr.as_slice());
        let over_ok = matches!(over_res, Err(ProtocolError::FrameTooLarge { .. }));
        if let Ok(unexpected) = over_res {
            unexpected.drop_with(alloc);
        }
        oversized_hdr.drop_with(alloc);
        assert!(over_ok, "expected FrameTooLarge");

        // Hostile HaveBlobsOffer claiming MAX_SUBTREE_BLOBS + 1 digests.
        let over_blobs = u32::try_from(MAX_SUBTREE_BLOBS + 1)?;
        let mut too_many_blobs = Vec::with_capacity(FRAME_HEADER_LEN + 12);
        too_many_blobs.extend_from_slice(&WIRE_MAGIC);
        too_many_blobs.push(1);
        too_many_blobs.extend_from_slice(&12u32.to_le_bytes());
        too_many_blobs.extend_from_slice(&1u64.to_le_bytes());
        too_many_blobs.extend_from_slice(&over_blobs.to_le_bytes());
        let blobs_res = WireFrame::decode(too_many_blobs.as_slice());
        let blobs_ok = matches!(
            blobs_res,
            Err(ProtocolError::TooManyBlobs { count, limit })
                if count == MAX_SUBTREE_BLOBS + 1 && limit == MAX_SUBTREE_BLOBS
        );
        if let Ok(unexpected) = blobs_res {
            unexpected.drop_with(alloc);
        }
        too_many_blobs.drop_with(alloc);
        assert!(blobs_ok, "expected TooManyBlobs");

        // Hostile TaskSliceRequest claiming MAX_SLICE_TASKS + 1 tasks.
        let over_tasks = u32::try_from(MAX_SLICE_TASKS + 1)?;
        let mut too_many_tasks = Vec::with_capacity(FRAME_HEADER_LEN + 12);
        too_many_tasks.extend_from_slice(&WIRE_MAGIC);
        too_many_tasks.push(4);
        too_many_tasks.extend_from_slice(&12u32.to_le_bytes());
        too_many_tasks.extend_from_slice(&1u64.to_le_bytes());
        too_many_tasks.extend_from_slice(&over_tasks.to_le_bytes());
        let tasks_res = WireFrame::decode(too_many_tasks.as_slice());
        let tasks_ok = matches!(
            tasks_res,
            Err(ProtocolError::TooManyTasks { count, limit })
                if count == MAX_SLICE_TASKS + 1 && limit == MAX_SLICE_TASKS
        );
        if let Ok(unexpected) = tasks_res {
            unexpected.drop_with(alloc);
        }
        too_many_tasks.drop_with(alloc);
        assert!(tasks_ok, "expected TooManyTasks");

        // Hostile BlobChunk claiming MAX_BLOB_BYTES + 1 bytes.
        let payload_len = u32::try_from(DIGEST_LEN + 4)?;
        let over_blob = u32::try_from(MAX_BLOB_BYTES + 1)?;
        let mut blob_too_big =
            Vec::with_capacity(FRAME_HEADER_LEN + DIGEST_LEN + 4);
        blob_too_big.extend_from_slice(&WIRE_MAGIC);
        blob_too_big.push(3);
        blob_too_big.extend_from_slice(&payload_len.to_le_bytes());
        blob_too_big.extend_from_slice(&[0u8; DIGEST_LEN]);
        blob_too_big.extend_from_slice(&over_blob.to_le_bytes());
        let big_res = WireFrame::decode(blob_too_big.as_slice());
        let big_ok = matches!(
            big_res,
            Err(ProtocolError::BlobTooLarge { len, limit })
                if len == MAX_BLOB_BYTES + 1 && limit == MAX_BLOB_BYTES
        );
        if let Ok(unexpected) = big_res {
            unexpected.drop_with(alloc);
        }
        blob_too_big.drop_with(alloc);
        assert!(big_ok, "expected BlobTooLarge");

        // Unknown TaskKind tag inside TaskSliceRequest.
        let valid_req = WireFrame::TaskSliceRequest(TaskSliceRequest {
            slice_id: 1,
            tasks: Vec::from_slice(
                &[make_task_spec(TaskKind::Heads, 10, make_digest(3), make_digest(4))],
            ),
        });
        let mut bad_kind_bytes = match valid_req.encode() {
            Ok(bytes) => bytes,
            Err(err) => {
                valid_req.drop_with(alloc);
                return Err(err);
            }
        };
        valid_req.drop_with(alloc);
        if let Some(kind_slot) = bad_kind_bytes.get_mut(FRAME_HEADER_LEN + 8 + 4 + DIGEST_LEN) {
            *kind_slot = 7;
        }
        let kind_res = WireFrame::decode(bad_kind_bytes.as_slice());
        let kind_ok = matches!(kind_res, Err(ProtocolError::UnknownTaskKind { tag: 7 }));
        if let Ok(unexpected) = kind_res {
            unexpected.drop_with(alloc);
        }
        bad_kind_bytes.drop_with(alloc);
        assert!(kind_ok, "expected UnknownTaskKind(7)");

        // Verifier rejects unknown key (and tears down the rejected response with zero leak!).
        let verifier = LinearGuard::new(KeyedBlake3Verifier::new(), |v| v.drop_with(alloc));
        let task_id = make_digest(10);
        let good_bytes = Vec::from_slice(b"good-output");
        let good_digest = blaze_blake3::hash(good_bytes.as_slice());
        let mut recs = Vec::with_capacity(1);
        recs.push(TaskResultRecord {
            task_id,
            output_digest: good_digest,
            output_bytes: good_bytes,
            worker_cpu_ns: 100,
            worker_cores: 8,
        });
        let key_id = make_key_id(PeerId(9));
        let unknown_resp = SignedSliceResponse {
            slice_id: 1,
            records: recs,
            worker_key_id: key_id,
            auth_tag: [0u8; AUTH_TAG_LEN],
        };
        let verify_res = verify_slice_response(unknown_resp, &*verifier);
        let verify_ok = matches!(
            verify_res,
            Err(VerifyError::UnknownWorkerKey { worker_key_id }) if worker_key_id == key_id
        );
        if let Ok(unexpected) = verify_res {
            unexpected.drop_with(alloc);
        }
        assert!(verify_ok, "expected UnknownWorkerKey");
    }
    assert_eq!(counting.live(), 0);
    assert_eq!(counting.live_bytes(), 0);
    Ok(())
}

#[test]
fn scheduler_lpt_ordering_and_tie_break_determinism() -> Result<(), ProtocolError> {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    let alloc = erased.handle();
    with alloc = alloc {
        let mut verifier = LinearGuard::new(KeyedBlake3Verifier::new(), |v| v.drop_with(alloc));
        let key_id = make_key_id(PeerId(1));
        let key = make_worker_key(PeerId(1));
        assert_eq!(verifier.try_insert_key(key_id, key), Ok(None));

        let mut cluster =
            LinearGuard::new(ComputeCluster::new(ClusterConfig::DEFAULT), |v| v.drop_with(alloc));

        cluster.step(
            0,
            ClusterEvent::PeerJoined(PeerDescriptor {
                peer_id: PeerId(1),
                kind: PeerKind::Local,
                max_in_flight: 1,
            }),
            &*verifier,
        )?.drop_with_alloc_elems(alloc);

        let policy = make_digest(1);
        let low = TaskSpec {
            task_id: [0x01; DIGEST_LEN],
            kind: TaskKind::Heads,
            estimated_cost: 50,
            input_root: make_digest(2),
            policy_digest: policy,
        };
        let tie_hi = TaskSpec {
            task_id: [0x09; DIGEST_LEN],
            kind: TaskKind::Bodies,
            estimated_cost: 500,
            input_root: make_digest(3),
            policy_digest: policy,
        };
        let tie_lo = TaskSpec {
            task_id: [0x02; DIGEST_LEN],
            kind: TaskKind::Bzir01,
            estimated_cost: 500,
            input_root: make_digest(4),
            policy_digest: policy,
        };
        let max_cost = TaskSpec {
            task_id: [0xFF; DIGEST_LEN],
            kind: TaskKind::OptScc,
            estimated_cost: 9_000,
            input_root: make_digest(5),
            policy_digest: policy,
        };

        let mut batch = Vec::with_capacity(4);
        for spec in [low, tie_hi, tie_lo, max_cost] {
            batch.push(TaskSubmission { spec, required_blobs: Vec::new() });
        }

        let mut current_actions =
            cluster.step(10, ClusterEvent::SubmitTasks(batch), &*verifier)?;

        let mut dispatched_ids = LinearGuard::new(Vec::with_capacity(4), |v| v.drop_with(alloc));
        let mut now = 10u64;
        let mut iterations = 0usize;
        loop {
            iterations += 1;
            let mut next_slice: Option<(u64, TaskSpec)> = None;
            for action in current_actions.as_slice() {
                if let ClusterAction::SendFrame {
                    frame: WireFrame::TaskSliceRequest(req),
                    ..
                } = action
                {
                    if let Some(&spec) = req.tasks.first() {
                        dispatched_ids.push(spec.task_id);
                        next_slice = Some((req.slice_id, spec));
                    }
                }
            }
            current_actions.drop_with_alloc_elems(alloc);
            let Some((slice_id, spec)) = next_slice else {
                break;
            };
            if iterations >= 16 {
                break;
            }
            now += 5;
            let out_bytes = Vec::from_slice(&spec.task_id);
            let out_digest = blaze_blake3::hash(out_bytes.as_slice());
            let mut recs = Vec::with_capacity(1);
            recs.push(TaskResultRecord {
                task_id: spec.task_id,
                output_digest: out_digest,
                output_bytes: out_bytes,
                worker_cpu_ns: 10,
                worker_cores: 1,
            });
            let resp = SignedSliceResponse {
                slice_id,
                records: recs,
                worker_key_id: key_id,
                auth_tag: [0u8; AUTH_TAG_LEN],
            };
            let mut resp = LinearGuard::new(resp, |v| v.drop_with(alloc));
            resp.auth_tag = sign_slice_response_keyed_blake3(&key, &resp)?;
            let resp = LinearGuard::dismiss(resp);
            current_actions = cluster.step(
                now,
                ClusterEvent::FrameReceived {
                    peer_id: PeerId(1),
                    frame: WireFrame::SignedSliceResponse(resp),
                },
                &*verifier,
            )?;
        }

        assert_eq!(cluster.outcome(), ClusterOutcome::Completed);
        assert_eq!(
            dispatched_ids.as_slice(),
            &[max_cost.task_id, tie_lo.task_id, tie_hi.task_id, low.task_id]
        );
    }
    assert_eq!(counting.live(), 0);
    assert_eq!(counting.live_bytes(), 0);
    Ok(())
}

#[test]
fn scheduler_deadline_and_all_peers_failed_no_silent_fallback() -> Result<(), ProtocolError> {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    let alloc = erased.handle();
    with alloc = alloc {
        let verifier = LinearGuard::new(KeyedBlake3Verifier::new(), |v| v.drop_with(alloc));

        // Case A: Stalled peer past deadline_ms triggers typed DeadlineExceeded.
        let cfg = ClusterConfig {
            hedge_after_ms: 50,
            deadline_ms: 200,
            max_hedges_per_task: 1,
            max_slice_tasks: 8,
            max_known_blobs_per_peer: 64,
        };
        let mut c1 = LinearGuard::new(ComputeCluster::new(cfg), |v| v.drop_with(alloc));
        c1.step(
            0,
            ClusterEvent::PeerJoined(PeerDescriptor {
                peer_id: PeerId(1),
                kind: PeerKind::LanMac { cores: 16 },
                max_in_flight: 2,
            }),
            &*verifier,
        )?.drop_with_alloc_elems(alloc);
        let spec = make_task_spec(TaskKind::Bzir01, 100, make_digest(11), make_digest(12));
        let mut batch = Vec::with_capacity(1);
        batch.push(TaskSubmission { spec, required_blobs: Vec::new() });
        c1.step(10, ClusterEvent::SubmitTasks(batch), &*verifier)?.drop_with_alloc_elems(alloc);

        // Just before deadline: still Running.
        c1.step(209, ClusterEvent::Tick, &*verifier)?.drop_with_alloc_elems(alloc);
        assert_eq!(c1.outcome(), ClusterOutcome::Running);

        // At deadline (elapsed 200 >= 200): hard fail with typed DeadlineExceeded.
        let actions = LinearGuard::new(
            c1.step(210, ClusterEvent::Tick, &*verifier)?,
            |v| v.drop_with_alloc_elems(alloc),
        );
        assert_eq!(
            c1.outcome(),
            ClusterOutcome::Failed(ClusterError::DeadlineExceeded {
                task_id: spec.task_id,
                peer_id: Some(PeerId(1)),
                elapsed_ms: 200,
                deadline_ms: 200,
            })
        );
        assert!(matches!(
            actions.first(),
            Some(ClusterAction::ClusterFailed(ClusterError::DeadlineExceeded { .. }))
        ));

        // Case B: Sole peer returns forged response -> quarantined -> AllPeersFailed (zero fallback!).
        let mut c2 = LinearGuard::new(ComputeCluster::new(cfg), |v| v.drop_with(alloc));
        c2.step(
            0,
            ClusterEvent::PeerJoined(PeerDescriptor {
                peer_id: PeerId(7),
                kind: PeerKind::RemoteFleet { cores: 128 },
                max_in_flight: 2,
            }),
            &*verifier,
        )?.drop_with_alloc_elems(alloc);
        let mut batch2 = Vec::with_capacity(1);
        batch2.push(TaskSubmission { spec, required_blobs: Vec::new() });
        let disp = c2.step(5, ClusterEvent::SubmitTasks(batch2), &*verifier)?;
        let mut dispatched_slice = 0u64;
        for action in disp.as_slice() {
            if let ClusterAction::SendFrame { frame: WireFrame::TaskSliceRequest(req), .. } = action
            {
                dispatched_slice = req.slice_id;
            }
        }
        disp.drop_with_alloc_elems(alloc);
        assert!(dispatched_slice != 0);

        let mut bad_recs = Vec::with_capacity(1);
        let forged_bytes = Vec::from_slice(b"forged");
        let forged_digest = blaze_blake3::hash(forged_bytes.as_slice());
        bad_recs.push(TaskResultRecord {
            task_id: spec.task_id,
            output_digest: forged_digest,
            output_bytes: forged_bytes,
            worker_cpu_ns: 1,
            worker_cores: 128,
        });
        let forged_resp = SignedSliceResponse {
            slice_id: dispatched_slice,
            records: bad_recs,
            worker_key_id: make_key_id(PeerId(7)),
            auth_tag: [0xDE; AUTH_TAG_LEN],
        };
        c2.step(
            15,
            ClusterEvent::FrameReceived {
                peer_id: PeerId(7),
                frame: WireFrame::SignedSliceResponse(forged_resp),
            },
            &*verifier,
        )?.drop_with_alloc_elems(alloc);
        assert_eq!(c2.peer_state(PeerId(7)), Some(PeerState::Quarantined));
        assert_eq!(
            c2.outcome(),
            ClusterOutcome::Failed(ClusterError::AllPeersFailed {
                task_id: spec.task_id,
                last_peer: Some(PeerId(7)),
                quarantined_peers: 1,
                disconnected_peers: 0,
            })
        );
    }
    assert_eq!(counting.live(), 0);
    assert_eq!(counting.live_bytes(), 0);
    Ok(())
}

#[test]
fn scheduler_blob_deduplication_across_waves() -> Result<(), ProtocolError> {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    let alloc = erased.handle();
    with alloc = alloc {
        let mut verifier = LinearGuard::new(KeyedBlake3Verifier::new(), |v| v.drop_with(alloc));
        let peer = PeerId(1);
        let key_id = make_key_id(peer);
        let key = make_worker_key(peer);
        assert_eq!(verifier.try_insert_key(key_id, key), Ok(None));

        let mut cluster =
            LinearGuard::new(ComputeCluster::new(ClusterConfig::DEFAULT), |v| v.drop_with(alloc));
        cluster.step(
            0,
            ClusterEvent::PeerJoined(PeerDescriptor {
                peer_id: peer,
                kind: PeerKind::LanMac { cores: 16 },
                max_in_flight: 1,
            }),
            &*verifier,
        )?.drop_with_alloc_elems(alloc);

        let b1 = make_digest(21);
        let b2 = make_digest(22);
        let b3 = make_digest(23);
        let policy = make_digest(24);

        // Wave 1: needs [b1, b2] on cold peer -> offers [b1, b2], ships [b1, b2].
        let t1 = make_task_spec(TaskKind::Heads, 100, b1, policy);
        let mut w1 = Vec::with_capacity(1);
        w1.push(TaskSubmission { spec: t1, required_blobs: Vec::from_slice(&[b1, b2]) });
        let a1 = LinearGuard::new(
            cluster.step(10, ClusterEvent::SubmitTasks(w1), &*verifier)?,
            |v| v.drop_with_alloc_elems(alloc),
        );
        let mut s1 = 0u64;
        for act in a1.as_slice() {
            if let ClusterAction::SendFrame { frame: WireFrame::HaveBlobsOffer(offer), .. } = act {
                assert_eq!(offer.digests.as_slice(), &[b1, b2]);
                s1 = offer.slice_id;
            }
        }
        assert!(s1 != 0);

        let a1_ship = cluster.step(
            15,
            ClusterEvent::FrameReceived {
                peer_id: peer,
                frame: WireFrame::WantBlobsReply(WantBlobsReply {
                    slice_id: s1,
                    missing_digests: Vec::from_slice(&[b1, b2]),
                }),
            },
            &*verifier,
        )?;
        let mut shipped_w1 = 0usize;
        for act in a1_ship.as_slice() {
            if matches!(act, ClusterAction::ShipBlob { .. }) {
                shipped_w1 += 1;
            }
        }
        a1_ship.drop_with_alloc_elems(alloc);
        assert_eq!(shipped_w1, 2);
        assert_eq!(cluster.stats().blobs_shipped, 2);
        assert!(cluster.peer_knows_blob(peer, &b1));
        assert!(cluster.peer_knows_blob(peer, &b2));

        // Finish Wave 1.
        let out1 = Vec::from_slice(b"out1");
        let mut r1 = Vec::with_capacity(1);
        r1.push(TaskResultRecord {
            task_id: t1.task_id,
            output_digest: blaze_blake3::hash(out1.as_slice()),
            output_bytes: out1,
            worker_cpu_ns: 10,
            worker_cores: 16,
        });
        let resp1 = SignedSliceResponse {
            slice_id: s1,
            records: r1,
            worker_key_id: key_id,
            auth_tag: [0u8; AUTH_TAG_LEN],
        };
        let mut resp1 = LinearGuard::new(resp1, |v| v.drop_with(alloc));
        resp1.auth_tag = sign_slice_response_keyed_blake3(&key, &resp1)?;
        let resp1 = LinearGuard::dismiss(resp1);
        cluster.step(
            20,
            ClusterEvent::FrameReceived {
                peer_id: peer,
                frame: WireFrame::SignedSliceResponse(resp1),
            },
            &*verifier,
        )?.drop_with_alloc_elems(alloc);
        assert_eq!(cluster.outcome(), ClusterOutcome::Completed);

        // Wave 2: needs [b1, b2] again -> ZERO HaveBlobsOffer, ZERO ShipBlob, immediate TaskSliceRequest!
        let t2 = make_task_spec(TaskKind::Bodies, 100, b2, policy);
        let mut w2 = Vec::with_capacity(1);
        w2.push(TaskSubmission { spec: t2, required_blobs: Vec::from_slice(&[b1, b2]) });
        let a2 = cluster.step(30, ClusterEvent::SubmitTasks(w2), &*verifier)?;
        let mut saw_offer = false;
        let mut saw_ship = false;
        let mut s2 = 0u64;
        for act in a2.as_slice() {
            match act {
                ClusterAction::SendFrame { frame: WireFrame::HaveBlobsOffer(_), .. } => {
                    saw_offer = true;
                }
                ClusterAction::ShipBlob { .. } => saw_ship = true,
                ClusterAction::SendFrame { frame: WireFrame::TaskSliceRequest(req), .. } => {
                    s2 = req.slice_id;
                }
                ClusterAction::SendFrame {
                    frame: WireFrame::WantBlobsReply(_)
                        | WireFrame::BlobChunk(_)
                        | WireFrame::SignedSliceResponse(_),
                    ..
                }
                | ClusterAction::CancelSlice { .. }
                | ClusterAction::QuarantinePeer { .. }
                | ClusterAction::TaskCompleted { .. }
                | ClusterAction::ClusterCompleted
                | ClusterAction::ClusterFailed(_) => {}
            }
        }
        a2.drop_with_alloc_elems(alloc);
        assert!(!saw_offer);
        assert!(!saw_ship);
        assert!(s2 != 0);
        assert_eq!(cluster.stats().blobs_shipped, 2);
        assert_eq!(cluster.stats().blobs_dedup_saved, 2);

        // Finish Wave 2 and submit Wave 3 needing [b2, b3] -> ONLY b3 offered and shipped!
        let out2 = Vec::from_slice(b"out2");
        let mut r2 = Vec::with_capacity(1);
        r2.push(TaskResultRecord {
            task_id: t2.task_id,
            output_digest: blaze_blake3::hash(out2.as_slice()),
            output_bytes: out2,
            worker_cpu_ns: 10,
            worker_cores: 16,
        });
        let resp2 = SignedSliceResponse {
            slice_id: s2,
            records: r2,
            worker_key_id: key_id,
            auth_tag: [0u8; AUTH_TAG_LEN],
        };
        let mut resp2 = LinearGuard::new(resp2, |v| v.drop_with(alloc));
        resp2.auth_tag = sign_slice_response_keyed_blake3(&key, &resp2)?;
        let resp2 = LinearGuard::dismiss(resp2);
        cluster.step(
            40,
            ClusterEvent::FrameReceived {
                peer_id: peer,
                frame: WireFrame::SignedSliceResponse(resp2),
            },
            &*verifier,
        )?.drop_with_alloc_elems(alloc);

        let t3 = make_task_spec(TaskKind::OptScc, 100, b3, policy);
        let mut w3 = Vec::with_capacity(1);
        w3.push(TaskSubmission { spec: t3, required_blobs: Vec::from_slice(&[b2, b3]) });
        let a3 = cluster.step(50, ClusterEvent::SubmitTasks(w3), &*verifier)?;
        let mut offered_w3 = LinearGuard::new(Vec::new(), |v| v.drop_with(alloc));
        for act in a3.as_slice() {
            if let ClusterAction::SendFrame { frame: WireFrame::HaveBlobsOffer(offer), .. } = act {
                offered_w3.extend_from_slice(offer.digests.as_slice());
            }
        }
        a3.drop_with_alloc_elems(alloc);
        assert_eq!(offered_w3.as_slice(), &[b3]);
        assert_eq!(cluster.stats().blobs_dedup_saved, 3);
    }
    assert_eq!(counting.live(), 0);
    assert_eq!(counting.live_bytes(), 0);
    Ok(())
}

// -----------------------------------------------------------------------------------------------
// Distributed Fault-Injection DST & Planted-Bug Controls (Rule #43 `dst-not-review`, D165).
// -----------------------------------------------------------------------------------------------

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum OracleBroken {
    Alloc(AllocFailure),
    WireEncode(ProtocolError),
    WireDecode(ProtocolError),
    DidNotComplete { outcome: ClusterOutcome },
    MissingResult { task_id: Digest },
    OutputMismatch { task_id: Digest },
    ByzantineNotQuarantined { peer_id: PeerId },
    DuplicateBlobShipped { peer_id: PeerId, digest: Digest },
    UnexpectedQuarantine { peer_id: PeerId, reason: QuarantineReason },
}

impl From<AllocFailure> for OracleBroken {
    fn from(error: AllocFailure) -> Self {
        Self::Alloc(error)
    }
}

impl fmt::Display for OracleBroken {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            OracleBroken::Alloc(err) => write!(f, "DST allocation failure: {err}"),
            OracleBroken::WireEncode(err) => write!(f, "wire encode failed in DST: {err}"),
            OracleBroken::WireDecode(err) => write!(f, "wire decode failed in DST: {err}"),
            OracleBroken::DidNotComplete { outcome } => {
                write!(f, "cluster did not complete honestly: {outcome:?}")
            }
            OracleBroken::MissingResult { task_id } => {
                write!(f, "completed cluster missing result for task {}", ContentId(*task_id))
            }
            OracleBroken::OutputMismatch { task_id } => {
                write!(
                    f,
                    "task {} output diverged from local reference oracle",
                    ContentId(*task_id)
                )
            }
            OracleBroken::ByzantineNotQuarantined { peer_id } => {
                write!(f, "Byzantine {peer_id} was not quarantined after sending bad response")
            }
            OracleBroken::DuplicateBlobShipped { peer_id, digest } => {
                write!(
                    f,
                    "blob {} was shipped more than once to {peer_id}",
                    ContentId(*digest)
                )
            }
            OracleBroken::UnexpectedQuarantine { peer_id, reason } => {
                write!(f, "honest {peer_id} was unexpectedly quarantined: {reason}")
            }
        }
    }
}

blaze_sim::plants! {
    impl ClusterPlant breaks OracleBroken {
        None,
        SkipSignatureVerify => OracleBroken::OutputMismatch { .. },
        SkipOutputDigestVerify => OracleBroken::OutputMismatch { .. },
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum PeerBehavior {
    Honest,
    ByzantineForgedSignature,
    ByzantineCorruptPayloadValidSig,
}

#[blaze::linear]
struct SimWorker {
    desc: PeerDescriptor,
    behavior: PeerBehavior,
    key_id: WorkerKeyId,
    key: Digest,
    cas: ByteCas,
    cancelled_slices: Vec<u64>,
    disconnected: bool,
    attack_sent: bool,
}

impl<'a> DropWith<Alloc<'a>> for SimWorker {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        let SimWorker { cas, cancelled_slices, .. } = self;
        let _g = LinearGuard::new(cancelled_slices, |v| v.drop_with(cx));
        cas.drop_with(cx);
    }
}

#[blaze::linear]
enum NetMessage {
    ToWorker { peer_id: PeerId, wire_bytes: Vec<u8> },
    ToCoordinator { peer_id: PeerId, wire_bytes: Vec<u8> },
    DisconnectPeer { peer_id: PeerId },
}

impl<'a> DropWith<Alloc<'a>> for NetMessage {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        match self {
            NetMessage::ToWorker { wire_bytes, .. }
            | NetMessage::ToCoordinator { wire_bytes, .. } => wire_bytes.drop_with(cx),
            NetMessage::DisconnectPeer { .. } => {}
        }
    }
}

#[blaze::linear]
struct ScheduledEvent {
    deliver_at_ms: u64,
    seq: u64,
    msg: NetMessage,
}

impl<'a> DropWith<Alloc<'a>> for ScheduledEvent {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        self.msg.drop_with(cx);
    }
}

#[blaze::linear]
struct TaskRecordRef {
    spec: TaskSpec,
    required_blobs: Vec<Digest>,
    expected_bytes: Vec<u8>,
    expected_digest: Digest,
}

impl<'a> DropWith<Alloc<'a>> for TaskRecordRef {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        let TaskRecordRef { required_blobs, expected_bytes, .. } = self;
        let _g = LinearGuard::new(expected_bytes, |v| v.drop_with(cx));
        required_blobs.drop_with(cx);
    }
}

fn enqueue_net(
    queue: &mut Vec<ScheduledEvent>,
    deliver_at_ms: u64,
    seq_counter: &mut u64,
    #[blaze::consumes] msg: NetMessage,
) -> Result<(), OracleBroken> using alloc: Alloc<'_> {
    let seq = *seq_counter;
    let Some(next) = seq.checked_add(1) else {
        msg.drop_with(alloc);
        return Err(OracleBroken::Alloc(AllocFailure::CapacityOverflow {
            what: "compute simulation sequence", len: usize::MAX, additional: 1,
        }));
    };
    try_push_linear(queue, ScheduledEvent { deliver_at_ms, seq, msg })?;
    *seq_counter = next;
    Ok(())
}

fn pop_next_due(
    queue: &mut Vec<ScheduledEvent>,
    up_to_ms: u64,
) -> Option<ScheduledEvent> {
    let mut best_pos: Option<usize> = None;
    let mut best_time = u64::MAX;
    let mut best_seq = u64::MAX;

    let mut idx = 0usize;
    while idx < queue.len() {
        if let Some(ev) = queue.get(idx) {
            if ev.deliver_at_ms <= up_to_ms
                && (ev.deliver_at_ms < best_time
                    || (ev.deliver_at_ms == best_time && ev.seq < best_seq))
            {
                best_pos = Some(idx);
                best_time = ev.deliver_at_ms;
                best_seq = ev.seq;
            }
        }
        idx += 1;
    }

    best_pos.map(|pos| queue.remove_shift(pos))
}

fn build_worker_response(
    worker: &mut SimWorker,
    req: &TaskSliceRequest,
    task_refs: &[TaskRecordRef],
) -> Result<SignedSliceResponse, OracleBroken> using alloc: Alloc<'_> {
    let mut records = LinearGuard::new(
        Vec::<TaskResultRecord>::try_with_capacity(req.tasks.len())?,
        |v| v.drop_with_alloc_elems(alloc),
    );

    for spec in req.tasks.as_slice() {
        let mut req_blobs: &[Digest] = &[];
        for tref in task_refs {
            if tref.spec.task_id == spec.task_id {
                req_blobs = tref.required_blobs.as_slice();
                break;
            }
        }

        let (mut out_bytes, mut out_digest) =
            reference_compute(spec, req_blobs, &worker.cas);

        match worker.behavior {
            PeerBehavior::Honest => {}
            PeerBehavior::ByzantineForgedSignature => {
                // Corrupt payload AND recompute matching output_digest so ONLY signature check
                // catches this Byzantine peer!
                if let Some(byte) = out_bytes.get_mut(0) {
                    *byte ^= 0x5A;
                }
                out_digest = blaze_blake3::hash(out_bytes.as_slice());
                worker.attack_sent = true;
            }
            PeerBehavior::ByzantineCorruptPayloadValidSig => {
                // Corrupt payload WITHOUT updating output_digest, then sign with the worker's
                // valid registered key so ONLY BLAKE3 output_digest verification catches it!
                if let Some(byte) = out_bytes.get_mut(0) {
                    *byte ^= 0xA5;
                }
                worker.attack_sent = true;
            }
        }

        try_push_linear(
            &mut records,
            TaskResultRecord {
                task_id: spec.task_id,
                output_digest: out_digest,
                output_bytes: out_bytes,
                worker_cpu_ns: spec.estimated_cost.saturating_mul(1_000),
                worker_cores: worker.desc.kind.effective_cores(),
            },
        )?;
    }

    let mut resp = SignedSliceResponse {
        slice_id: req.slice_id,
        records: LinearGuard::dismiss(records),
        worker_key_id: worker.key_id,
        auth_tag: [0u8; AUTH_TAG_LEN],
    };

    let signing_key = match worker.behavior {
        PeerBehavior::ByzantineForgedSignature => {
            let mut forged_key = worker.key;
            if let Some(first) = forged_key.get_mut(0) {
                *first ^= 0xFF;
            }
            forged_key
        }
        PeerBehavior::Honest | PeerBehavior::ByzantineCorruptPayloadValidSig => worker.key,
    };

    match sign_slice_response_keyed_blake3(&signing_key, &resp) {
        Ok(tag) => {
            resp.auth_tag = tag;
            Ok(resp)
        }
        Err(err) => {
            resp.drop_with(alloc);
            Err(OracleBroken::WireEncode(err))
        }
    }
}

fn process_cluster_actions(
    tape: &Tape,
    now_ms: u64,
    #[blaze::consumes] mut actions: Vec<ClusterAction>,
    coordinator_cas: &ByteCas,
    shipped_log: &mut Vec<(PeerId, Digest)>,
    workers: &mut [SimWorker],
    queue: &mut Vec<ScheduledEvent>,
    seq_counter: &mut u64,
    allow_faults: bool,
) -> Result<(), OracleBroken> using alloc: Alloc<'_> {
    actions.as_mut_slice().reverse();
    let mut act_guard = LinearGuard::new(actions, |v| v.drop_with_alloc_elems(alloc));

    enum CopyAction {
        ShipBlob { peer_id: PeerId, digest: Digest },
        CancelSlice { peer_id: PeerId, slice_id: u64 },
        QuarantinePeer { peer_id: PeerId, reason: QuarantineReason },
        Ignore,
    }

    while let Some(action) = act_guard.pop() {
        let copy_action = match action {
            ClusterAction::SendFrame { peer_id, frame } => {
                let wire = match encode_frame(&frame) {
                    Ok(w) => {
                        frame.drop_with(alloc);
                        w
                    }
                    Err(err) => {
                        frame.drop_with(alloc);
                        return Err(OracleBroken::WireEncode(err));
                    }
                };
                let drop_packet = allow_faults
                    && workers.len() > 1
                    && peer_id != PeerId(3)
                    && tape.one_in(10, "drop_to_worker");
                if drop_packet {
                    wire.drop_with(alloc);
                } else {
                    let base_lat = tape.range(2..26, "net_lat_to_worker");
                    // Inject occasional straggler stalls past hedge_after_ms on non-anchor peers.
                    let stall = if allow_faults
                        && peer_id != PeerId(3)
                        && tape.one_in(5, "worker_stall")
                    {
                        200
                    } else {
                        0
                    };
                    enqueue_net(
                        queue,
                        now_ms.saturating_add(base_lat).saturating_add(stall),
                        seq_counter,
                        NetMessage::ToWorker { peer_id, wire_bytes: wire },
                    )?;
                }
                continue;
            }
            other @ (ClusterAction::ShipBlob { .. }
            | ClusterAction::CancelSlice { .. }
            | ClusterAction::QuarantinePeer { .. }
            | ClusterAction::TaskCompleted { .. }
            | ClusterAction::ClusterCompleted
            | ClusterAction::ClusterFailed(_)) => {
                let copy = match &other {
                    ClusterAction::ShipBlob { peer_id, digest, .. } => {
                        CopyAction::ShipBlob { peer_id: *peer_id, digest: *digest }
                    }
                    ClusterAction::CancelSlice { peer_id, slice_id } => {
                        CopyAction::CancelSlice { peer_id: *peer_id, slice_id: *slice_id }
                    }
                    ClusterAction::QuarantinePeer { peer_id, reason } => {
                        CopyAction::QuarantinePeer { peer_id: *peer_id, reason: *reason }
                    }
                    ClusterAction::SendFrame { .. }
                    | ClusterAction::TaskCompleted { .. }
                    | ClusterAction::ClusterCompleted
                    | ClusterAction::ClusterFailed(_) => CopyAction::Ignore,
                };
                other.drop_with(alloc);
                copy
            }
        };
        match copy_action {
            CopyAction::ShipBlob { peer_id, digest } => {
                let inserted = sorted_set_try_insert(shipped_log, (peer_id, digest))?;
                if !inserted {
                    return Err(OracleBroken::DuplicateBlobShipped { peer_id, digest });
                }
                if let Some(blob_bytes) = coordinator_cas.get(&digest) {
                    let chunk = BlobChunk {
                        digest,
                        bytes: Vec::from_slice(blob_bytes.as_slice()),
                    };
                    let frame = WireFrame::BlobChunk(chunk);
                    let wire = match frame.encode() {
                        Ok(w) => {
                            frame.drop_with(alloc);
                            w
                        }
                        Err(err) => {
                            frame.drop_with(alloc);
                            return Err(OracleBroken::WireEncode(err));
                        }
                    };
                    // Deliver blob chunk ahead of the TaskSliceRequest on the same QUIC stream.
                    enqueue_net(
                        queue,
                        now_ms.saturating_add(1),
                        seq_counter,
                        NetMessage::ToWorker { peer_id, wire_bytes: wire },
                    )?;
                }
            }
            CopyAction::CancelSlice { peer_id, slice_id } => {
                for wi in 0..workers.len() {
                    if workers[wi].desc.peer_id == peer_id {
                        sorted_set_try_insert(&mut workers[wi].cancelled_slices, slice_id)?;
                        break;
                    }
                }
            }
            CopyAction::QuarantinePeer { peer_id, reason } => {
                if let Some(worker) = workers.iter().find(|w| w.desc.peer_id == peer_id) {
                    if worker.behavior == PeerBehavior::Honest {
                        return Err(OracleBroken::UnexpectedQuarantine { peer_id, reason });
                    }
                }
            }
            CopyAction::Ignore => {}
        }
    }
    Ok(())
}

fn run_cluster_dst(
    tape: &Tape,
    plant: ClusterPlant,
    allow_faults: bool,
) -> Result<(), OracleBroken> {
    let alloc = heap().alloc();
    with alloc = alloc {
        // Guard every top-level allocation across early returns from the simulation.
        let mut coordinator_cas = LinearGuard::new(ByteCas::new(), |c: ByteCas| c.drop_with(alloc));
        let mut blob_digests =
            LinearGuard::new(Vec::<Digest>::new(), |v: Vec<Digest>| {
                v.drop_with(alloc);
            });
        let mut verifier =
            LinearGuard::new(KeyedBlake3Verifier::new(), |v: KeyedBlake3Verifier| {
                v.drop_with(alloc);
            });
        let mut workers = LinearGuard::new(
            Vec::<SimWorker>::new(),
            |v: Vec<SimWorker>| v.drop_with_alloc_elems(alloc),
        );
        let mut cluster = LinearGuard::new(
            ComputeCluster::new(ClusterConfig {
                hedge_after_ms: 120,
                deadline_ms: 4_000,
                max_hedges_per_task: 1,
                max_slice_tasks: 16,
                max_known_blobs_per_peer: 1_024,
            }),
            |c: ComputeCluster| c.drop_with(alloc),
        );
        let mut queue = LinearGuard::new(
            Vec::<ScheduledEvent>::new(),
            |v: Vec<ScheduledEvent>| v.drop_with_alloc_elems(alloc),
        );
        let mut shipped_log = LinearGuard::new(
            Vec::<(PeerId, Digest)>::new(),
            |v: Vec<(PeerId, Digest)>| v.drop_with(alloc),
        );
        let mut all_refs = LinearGuard::new(
            Vec::<TaskRecordRef>::new(),
            |v: Vec<TaskRecordRef>| v.drop_with_alloc_elems(alloc),
        );
        let mut wave2_subs = Some(LinearGuard::new(
            Vec::<TaskSubmission>::new(),
            |v: Vec<TaskSubmission>| v.drop_with_alloc_elems(alloc),
        ));

        // 1. Build shared deterministic CAS of Merkle blobs.
        let blob_count = tape.int_in(3usize..=6usize, "blob_count");
        let mut b_idx = 0usize;
        while b_idx < blob_count {
            let len = tape.int_in(16usize..=96usize, "blob_len");
            let mut raw = LinearGuard::new(Vec::from_elem(0u8, len), |v| v.drop_with(alloc));
            tape.fill(raw.as_mut_slice(), "blob_bytes");
            let digest = blaze_blake3::hash(raw.as_slice());
            if !coordinator_cas.contains_key(&digest) {
                coordinator_cas.insert(digest, LinearGuard::dismiss(raw))?;
                blob_digests.push(digest);
            }
            b_idx += 1;
        }

        // 2. Build heterogeneous peer pool:
        //    Peer 1: RemoteFleet (128 cores) - Byzantine Forged Signature
        //    Peer 2: RemoteFleet (64 cores)  - Byzantine Corrupt Payload w/ Valid Sig
        //    Peer 3: LanMac (16 cores)       - Honest anchor peer (always stays up!)
        //    Peer 4 (optional): Local        - Honest helper peer (may disconnect if allow_faults)
        let peer_specs = [
            (
                PeerDescriptor {
                    peer_id: PeerId(1),
                    kind: PeerKind::RemoteFleet { cores: 128 },
                    max_in_flight: 2,
                },
                PeerBehavior::ByzantineForgedSignature,
            ),
            (
                PeerDescriptor {
                    peer_id: PeerId(2),
                    kind: PeerKind::RemoteFleet { cores: 64 },
                    max_in_flight: 2,
                },
                PeerBehavior::ByzantineCorruptPayloadValidSig,
            ),
            (
                PeerDescriptor {
                    peer_id: PeerId(3),
                    kind: PeerKind::LanMac { cores: 16 },
                    max_in_flight: 2,
                },
                PeerBehavior::Honest,
            ),
        ];

        for (desc, behavior) in peer_specs {
            let key_id = make_key_id(desc.peer_id);
            let key = make_worker_key(desc.peer_id);
            assert_eq!(verifier.try_insert_key(key_id, key)?, None);
            try_push_linear(
                &mut workers,
                SimWorker {
                    desc,
                    behavior,
                    key_id,
                    key,
                    cas: ByteCas::new(),
                    cancelled_slices: Vec::<u64>::new(),
                    disconnected: false,
                    attack_sent: false,
                },
            )?;
        }

        if allow_faults && tape.coin("add_local_helper") {
            let desc =
                PeerDescriptor { peer_id: PeerId(4), kind: PeerKind::Local, max_in_flight: 1 };
            let key_id = make_key_id(desc.peer_id);
            let key = make_worker_key(desc.peer_id);
            assert_eq!(verifier.try_insert_key(key_id, key)?, None);
            try_push_linear(
                &mut workers,
                SimWorker {
                    desc,
                    behavior: PeerBehavior::Honest,
                    key_id,
                    key,
                    cas: ByteCas::new(),
                    cancelled_slices: Vec::<u64>::new(),
                    disconnected: false,
                    attack_sent: false,
                },
            )?;
        }

        let mut seq_counter = 1u64;
        let mut join_idx = 0usize;
        while join_idx < workers.len() {
            let Some(desc) = workers.get(join_idx).map(|w| w.desc) else {
                break;
            };
            let actions = cluster
                .step_planted(0, ClusterEvent::PeerJoined(desc), &*verifier, plant)?;
            process_cluster_actions(
                tape,
                0,
                actions,
                &coordinator_cas,
                &mut shipped_log,
                workers.as_mut_slice(),
                &mut queue,
                &mut seq_counter,
                allow_faults,
            )?;
            join_idx += 1;
        }

        // Schedule an optional mid-flight disconnect of the local helper peer (Peer 4).
        if allow_faults && workers.len() == 4 && tape.coin("disconnect_local_helper") {
            let at_ms = tape.range(10..121, "disconnect_at_ms");
            enqueue_net(
                &mut queue,
                at_ms,
                &mut seq_counter,
                NetMessage::DisconnectPeer { peer_id: PeerId(4) },
            )?;
        }

        // 3. Generate 2 waves of deterministic tasks sharing Merkle blobs from `blob_digests`.
        let kinds = [TaskKind::Heads, TaskKind::Bodies, TaskKind::Bzir01, TaskKind::OptScc];
        let policy = make_digest(77);
        let wave1_count = tape.int_in(2usize..=4usize, "wave1_tasks");
        let wave2_count = tape.int_in(1usize..=3usize, "wave2_tasks");
        let total_tasks = wave1_count + wave2_count;

        let mut wave1_subs = LinearGuard::new(
            Vec::<TaskSubmission>::new(),
            |v: Vec<TaskSubmission>| v.drop_with_alloc_elems(alloc),
        );
        for (t_idx, idx_u64) in (0..total_tasks).zip(0u64..) {
            let kind_idx = tape.index(kinds.len(), "task_kind");
            let kind = match kinds.get(kind_idx) {
                Some(&k) => k,
                None => TaskKind::Heads,
            };
            let cost = tape.range(100..10_001, "task_cost");
            let req_len = tape.int_in(1usize..=blob_digests.len().min(3), "req_blob_count");
            let mut req_blobs =
                LinearGuard::new(Vec::<Digest>::with_capacity(req_len), |v| v.drop_with(alloc));
            let mut r_i = 0usize;
            while r_i < req_len {
                let pick = tape.index(blob_digests.len(), "req_blob_pick");
                if let Some(&d) = blob_digests.get(pick) {
                    if !req_blobs.as_slice().contains(&d) {
                        req_blobs.push(d);
                    }
                }
                r_i += 1;
            }
            let mut root_hasher = blaze_blake3::Hasher::new();
            root_hasher.update(&idx_u64.to_le_bytes());
            for d in req_blobs.as_slice() {
                root_hasher.update(d);
            }
            let input_root = root_hasher.finalize();
            let spec = make_task_spec(kind, cost, input_root, policy);
            let (expected_bytes, expected_digest) =
                reference_compute(&spec, req_blobs.as_slice(), &coordinator_cas);
            let expected_bytes = LinearGuard::new(expected_bytes, |v| v.drop_with(alloc));

            let sub = TaskSubmission {
                spec,
                required_blobs: Vec::from_slice(req_blobs.as_slice()),
            };
            if t_idx < wave1_count {
                try_push_linear(&mut wave1_subs, sub)?;
            } else if let Some(w2) = wave2_subs.as_mut() {
                try_push_linear(w2, sub)?;
            } else {
                sub.drop_with(alloc);
            }
            try_push_linear(
                &mut all_refs,
                TaskRecordRef {
                    spec,
                    required_blobs: LinearGuard::dismiss(req_blobs),
                    expected_bytes: LinearGuard::dismiss(expected_bytes),
                    expected_digest,
                },
            )?;
        }

        // Submit Wave 1 at t = 0.
        let wave1_take = LinearGuard::dismiss(wave1_subs);
        let w1_actions = cluster
            .step_planted(0, ClusterEvent::SubmitTasks(wave1_take), &*verifier, plant)?;
        process_cluster_actions(
            tape,
            0,
            w1_actions,
            &coordinator_cas,
            &mut shipped_log,
            workers.as_mut_slice(),
            &mut queue,
            &mut seq_counter,
            allow_faults,
        )?;

        // 4. Event loop over explicit virtual clock (bounded to 3_750 ms < deadline_ms).
        let mut wave2_submitted = false;
        let mut now_ms = 0u64;
        let mut ticks = 0usize;
        while ticks < 250 {
            ticks += 1;
            now_ms = now_ms.saturating_add(15);

            while let Some(ev) = pop_next_due(&mut queue, now_ms) {
                let ScheduledEvent { deliver_at_ms, seq: _, msg } = ev;
                match msg {
                    NetMessage::DisconnectPeer { peer_id } => {
                        msg.drop_with(alloc);
                        for wi in 0..workers.len() {
                            if workers[wi].desc.peer_id == peer_id {
                                workers[wi].disconnected = true;
                                break;
                            }
                        }
                        let actions = cluster
                            .step_planted(
                                deliver_at_ms,
                                ClusterEvent::PeerDisconnected { peer_id },
                                &*verifier,
                                plant,
                            )?;
                        process_cluster_actions(
                            tape,
                            deliver_at_ms,
                            actions,
                            &coordinator_cas,
                            &mut shipped_log,
                            workers.as_mut_slice(),
                            &mut queue,
                            &mut seq_counter,
                            allow_faults,
                        )?;
                    }
                    NetMessage::ToWorker { peer_id, wire_bytes } => {
                        let frame_res = decode_frame(wire_bytes.as_slice());
                        wire_bytes.drop_with(alloc);
                        let frame = match frame_res {
                            Ok(frame) => frame,
                            Err(error) => return Err(OracleBroken::WireDecode(error)),
                        };
                        let mut worker_opt = None;
                        for w in workers.as_mut_slice() {
                            if w.desc.peer_id == peer_id {
                                worker_opt = Some(w);
                                break;
                            }
                        }
                        let Some(worker) = worker_opt else {
                            frame.drop_with(alloc);
                            continue;
                        };
                        if worker.disconnected {
                            frame.drop_with(alloc);
                            continue;
                        }
                        match frame {
                            WireFrame::HaveBlobsOffer(offer) => {
                                if sorted_set_contains(
                                    worker.cancelled_slices.as_slice(),
                                    &offer.slice_id,
                                ) {
                                    offer.drop_with(alloc);
                                    continue;
                                }
                                let offer = LinearGuard::new(offer, |v| v.drop_with(alloc));
                                let mut missing = LinearGuard::new(Vec::<Digest>::new(), |v| v.drop_with(alloc));
                                for &d in offer.digests.as_slice() {
                                    if !worker.cas.contains_key(&d) {
                                        missing.try_push(d).map_err(|refused| refused.why)?;
                                    }
                                }
                                let slice_id = offer.slice_id;
                                let reply_frame = WireFrame::WantBlobsReply(WantBlobsReply {
                                    slice_id,
                                    missing_digests: LinearGuard::dismiss(missing),
                                });
                                let reply_wire = match encode_frame(&reply_frame) {
                                    Ok(w) => {
                                        reply_frame.drop_with(alloc);
                                        w
                                    }
                                    Err(err) => {
                                        reply_frame.drop_with(alloc);
                                        return Err(OracleBroken::WireEncode(err));
                                    }
                                };
                                let lat = tape.range(2..21, "reply_lat");
                                enqueue_net(
                                    &mut queue,
                                    deliver_at_ms.saturating_add(lat),
                                    &mut seq_counter,
                                    NetMessage::ToCoordinator { peer_id, wire_bytes: reply_wire },
                                )?;
                            }
                            WireFrame::BlobChunk(chunk) => {
                                // WireFrame::decode already verified BLAKE3(bytes) == digest!
                                worker.cas.insert(chunk.digest, chunk.bytes)?;
                            }
                            WireFrame::TaskSliceRequest(req) => {
                                if sorted_set_contains(
                                    worker.cancelled_slices.as_slice(),
                                    &req.slice_id,
                                ) {
                                    req.drop_with(alloc);
                                    continue;
                                }
                                let resp_res =
                                    build_worker_response(worker, &req, all_refs.as_slice());
                                req.drop_with(alloc);
                                let resp = resp_res?;
                                let resp_frame = WireFrame::SignedSliceResponse(resp);
                                let resp_wire = match encode_frame(&resp_frame) {
                                    Ok(w) => {
                                        resp_frame.drop_with(alloc);
                                        w
                                    }
                                    Err(err) => {
                                        resp_frame.drop_with(alloc);
                                        return Err(OracleBroken::WireEncode(err));
                                    }
                                };
                                let exec_lat = tape.range(5..31, "exec_lat");
                                enqueue_net(
                                    &mut queue,
                                    deliver_at_ms.saturating_add(exec_lat),
                                    &mut seq_counter,
                                    NetMessage::ToCoordinator { peer_id, wire_bytes: resp_wire },
                                )?;
                            }
                            WireFrame::WantBlobsReply(_) | WireFrame::SignedSliceResponse(_) => {
                                frame.drop_with(alloc);
                            }
                        }
                    }
                    NetMessage::ToCoordinator { peer_id, wire_bytes } => {
                        let frame_res = decode_frame(wire_bytes.as_slice());
                        wire_bytes.drop_with(alloc);
                        let frame = match frame_res {
                            Ok(frame) => frame,
                            Err(error) => return Err(OracleBroken::WireDecode(error)),
                        };
                        let actions = cluster
                            .step_planted(
                                deliver_at_ms,
                                ClusterEvent::FrameReceived { peer_id, frame },
                                &*verifier,
                                plant,
                            )?;
                        process_cluster_actions(
                            tape,
                            deliver_at_ms,
                            actions,
                            &coordinator_cas,
                            &mut shipped_log,
                            workers.as_mut_slice(),
                            &mut queue,
                            &mut seq_counter,
                            allow_faults,
                        )?;
                    }
                }
            }

            // Advance clock tick (drives straggler hedging and deadline enforcement).
            let tick_actions = cluster
                .step_planted(now_ms, ClusterEvent::Tick, &*verifier, plant)?;
            process_cluster_actions(
                tape,
                now_ms,
                tick_actions,
                &coordinator_cas,
                &mut shipped_log,
                workers.as_mut_slice(),
                &mut queue,
                &mut seq_counter,
                allow_faults,
            )?;

            if cluster.outcome() == ClusterOutcome::Completed {
                if !wave2_submitted {
                    wave2_submitted = true;
                    let submit_now = match wave2_subs.take() {
                        Some(guard) => LinearGuard::dismiss(guard),
                        None => Vec::<TaskSubmission>::new(),
                    };
                    let w2_actions = cluster
                        .step_planted(
                            now_ms,
                            ClusterEvent::SubmitTasks(submit_now),
                            &*verifier,
                            plant,
                        )?;
                    process_cluster_actions(
                        tape,
                        now_ms,
                        w2_actions,
                        &coordinator_cas,
                        &mut shipped_log,
                        workers.as_mut_slice(),
                        &mut queue,
                        &mut seq_counter,
                        allow_faults,
                    )?;
                } else {
                    break;
                }
            } else if matches!(cluster.outcome(), ClusterOutcome::Failed(_)) {
                break;
            }
        }

        // 5. Verify all oracle invariants!
        if cluster.outcome() != ClusterOutcome::Completed {
            return Err(OracleBroken::DidNotComplete {
                outcome: cluster.outcome(),
            });
        }

        for tref in all_refs.as_slice() {
            let Some(actual) = cluster.completed_result(&tref.spec.task_id) else {
                return Err(OracleBroken::MissingResult {
                    task_id: tref.spec.task_id,
                });
            };
            let recomputed = blaze_blake3::hash(actual.output_bytes.as_slice());
            if actual.output_bytes.as_slice() != tref.expected_bytes.as_slice()
                || actual.output_digest != tref.expected_digest
                || recomputed != tref.expected_digest
            {
                return Err(OracleBroken::OutputMismatch {
                    task_id: tref.spec.task_id,
                });
            }
        }

        if plant == ClusterPlant::None {
            for worker in workers.as_slice() {
                if worker.behavior != PeerBehavior::Honest && worker.attack_sent {
                    if cluster.peer_state(worker.desc.peer_id) != Some(PeerState::Quarantined) {
                        return Err(OracleBroken::ByzantineNotQuarantined {
                            peer_id: worker.desc.peer_id,
                        });
                    }
                }
            }
        }

        Ok(())
    }
}

#[test]
fn dst_fault_injection_hedging_dedup_and_byzantine_quarantine() {
    check(Config::cases(128), |tape| {
        run_cluster_dst(tape, ClusterPlant::None, true).map_err(Broken::Oracle)
    });
}

#[test]
fn dst_planted_bug_controls_catch_disabled_verification() {
    controls(Config::cases(64), |tape, plant: ClusterPlant| {
        run_cluster_dst(tape, plant, false).map_err(Broken::Oracle)
    });
}

#[test]
fn network_sequence_exhaustion_preserves_queue() {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    let alloc = erased.handle();
    with alloc = alloc {
        let mut queue = LinearGuard::new(Vec::<ScheduledEvent>::new(), |v| v.drop_with_alloc_elems(alloc));
        let mut seq = u64::MAX;
        let msg = NetMessage::ToWorker { peer_id: PeerId(1), wire_bytes: Vec::from_slice(&[1]) };
        assert!(matches!(enqueue_net(&mut queue, 0, &mut seq, msg),
            Err(OracleBroken::Alloc(AllocFailure::CapacityOverflow { .. }))));
        assert_eq!(seq, u64::MAX);
        assert!(queue.is_empty());
    }
    assert_eq!(counting.live(), 0);
}

#[test]
fn signed_response_debug_only_reports_metadata() {
    struct Expected(&'static str);
    impl fmt::Write for Expected {
        fn write_str(&mut self, text: &str) -> fmt::Result {
            self.0 = self.0.strip_prefix(text).ok_or(fmt::Error)?;
            Ok(())
        }
    }

    let alloc = heap().alloc();
    let response = LinearGuard::new(SignedSliceResponse {
        slice_id: 7,
        records: Vec::new(),
        worker_key_id: [17; WORKER_KEY_ID_LEN],
        auth_tag: [42; AUTH_TAG_LEN],
    }, |v| v.drop_with(alloc));
    let mut expected = Expected("SignedSliceResponse { slice_id: 7, record_count: 0, .. }");
    assert_eq!(fmt::write(&mut expected, format_args!("{:?}", &*response)), Ok(()));
    assert!(expected.0.is_empty());
}

#[test]
fn wire_rejects_duplicate_blob_lists_and_transports_empty_replies() -> Result<(), ProtocolError> {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    let alloc = erased.handle();
    with alloc = alloc {
        for tag in [1u8, 2] {
            let mut bytes = LinearGuard::new(Vec::from_slice(&WIRE_MAGIC), |v| v.drop_with(alloc));
            bytes.push(tag);
            bytes.extend_from_slice(&u32::try_from(12 + 3 * DIGEST_LEN)?.to_le_bytes());
            bytes.extend_from_slice(&1u64.to_le_bytes());
            bytes.extend_from_slice(&3u32.to_le_bytes());
            for seed in [1u8, 2, 1] {
                bytes.extend_from_slice(&make_digest(seed));
            }
            let rejection = match decode_frame(bytes.as_slice()) {
                Ok(frame) => {
                    frame.drop_with(alloc);
                    None
                }
                Err(err) => Some(err),
            };
            assert_eq!(rejection, Some(ProtocolError::TooManyBlobs { count: 3, limit: 2 }));
        }
        let reply = LinearGuard::new(WireFrame::WantBlobsReply(WantBlobsReply {
            slice_id: 1, missing_digests: Vec::new(),
        }), |v| v.drop_with(alloc));
        let encoded = LinearGuard::new(reply.encode()?, |v| v.drop_with(alloc));
        let decoded = LinearGuard::new(decode_frame(encoded.as_slice())?, |v| v.drop_with(alloc));
        assert_eq!(*decoded, *reply);

        // blaze-remote's OmitTaskResult signs an empty response for a single task.
        let key_id = make_key_id(PeerId(1));
        let key = make_worker_key(PeerId(1));
        let mut verifier = LinearGuard::new(KeyedBlake3Verifier::new(), |v| v.drop_with(alloc));
        assert_eq!(verifier.try_insert_key(key_id, key), Ok(None));
        let mut response = LinearGuard::new(SignedSliceResponse {
            slice_id: 1, records: Vec::new(), worker_key_id: key_id, auth_tag: [0; AUTH_TAG_LEN],
        }, |v| v.drop_with(alloc));
        let tag = sign_slice_response_keyed_blake3(&key, &response)?;
        response.auth_tag = tag;
        let frame = LinearGuard::new(
            WireFrame::SignedSliceResponse(LinearGuard::dismiss(response)),
            |v| v.drop_with(alloc),
        );
        let wire = LinearGuard::new(frame.encode()?, |v| v.drop_with(alloc));
        let rejection = match decode_frame(wire.as_slice())? {
            WireFrame::SignedSliceResponse(signed) => match verify_slice_response(signed, &*verifier) {
                Ok(verified) => {
                    verified.drop_with(alloc);
                    None
                }
                Err(err) => Some(err),
            },
            other @ (WireFrame::HaveBlobsOffer(_) | WireFrame::WantBlobsReply(_)
            | WireFrame::BlobChunk(_) | WireFrame::TaskSliceRequest(_)) => {
                other.drop_with(alloc);
                None
            }
        };
        assert!(matches!(rejection, Some(VerifyError::MalformedResponse(
            ProtocolError::Truncated { remaining: 0, .. }
        ))));
    }
    assert_eq!(counting.live(), 0);
    Ok(())
}

#[test]
fn wire_rejects_empty_and_duplicate_task_requests_atomically() {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    let alloc = erased.handle();
    with alloc = alloc {
        let spec = make_task_spec(TaskKind::Heads, 1, make_digest(1), make_digest(2));
        let mut out = LinearGuard::new(Vec::from_slice(&[42u8]), |v| v.drop_with(alloc));
        for duplicate in [false, true] {
            let tasks = if duplicate { Vec::from_slice(&[spec, spec]) } else { Vec::new() };
            let req = LinearGuard::new(WireFrame::TaskSliceRequest(TaskSliceRequest {
                slice_id: 1, tasks,
            }), |v| v.drop_with(alloc));
            let expected = if duplicate {
                ProtocolError::TooManyTasks { count: 2, limit: 1 }
            } else {
                ProtocolError::Truncated { needed: crate::TASK_SPEC_WIRE_LEN, remaining: 0 }
            };
            assert_eq!(req.encode_into(&mut out), Err(expected));
            assert_eq!(out.as_slice(), &[42u8]);
        }
    }
    assert_eq!(counting.live(), 0);
}

#[test]
fn signed_duplicate_task_results_are_rejected() {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    let alloc = erased.handle();
    with alloc = alloc {
        let peer = PeerId(9);
        let key_id = make_key_id(peer);
        let key = make_worker_key(peer);
        let mut verifier = LinearGuard::new(KeyedBlake3Verifier::new(), |v| v.drop_with(alloc));
        assert_eq!(verifier.try_insert_key(key_id, key), Ok(None));
        let mut records = Vec::with_capacity(2);
        for byte in [1u8, 2] {
            records.push(TaskResultRecord {
                task_id: make_digest(7),
                output_digest: blaze_blake3::hash(&[byte]),
                output_bytes: Vec::from_slice(&[byte]),
                worker_cpu_ns: 1,
                worker_cores: 1,
            });
        }
        let mut response = LinearGuard::new(SignedSliceResponse {
            slice_id: 1,
            records,
            worker_key_id: key_id,
            auth_tag: [0; AUTH_TAG_LEN],
        }, |v| v.drop_with(alloc));
        let tag = match sign_slice_response_keyed_blake3(&key, &response) {
            Ok(tag) => tag,
            Err(err) => {
                assert_eq!(Ok(()), Err(err));
                return;
            }
        };
        response.auth_tag = tag;
        let rejection = match verify_slice_response(LinearGuard::dismiss(response), &*verifier) {
            Ok(verified) => {
                verified.drop_with(alloc);
                None
            }
            Err(err) => Some(err),
        };
        assert_eq!(rejection, Some(VerifyError::MalformedResponse(
            ProtocolError::TooManyTasks { count: 2, limit: 1 }
        )));
    }
    assert_eq!(counting.live(), 0);
    assert_eq!(counting.live_bytes(), 0);
}

#[test]
fn tick_delivers_committed_dispatches_once_after_allocation_failure() {
    // Sweep the join's allocations so this does not rely on a particular
    // growth policy or number of allocations per dispatch.
    let mut recovered = false;
    let mut offset = 0;
    loop {
        let failing = FailAt::never(Counting::new(TestHeap));
        let erased = Erased::new(&failing);
        let alloc = erased.handle();
        let mut clean = false;
        with alloc = alloc {
            let mut cluster = LinearGuard::new(ComputeCluster::new(ClusterConfig::DEFAULT), |v| {
                v.drop_with(alloc);
            });
            let verifier = LinearGuard::new(KeyedBlake3Verifier::new(), |v| v.drop_with(alloc));
            let mut batch = Vec::with_capacity(2);
            for seed in [1u8, 2] {
                let spec = make_task_spec(TaskKind::Bzir01, 1, make_digest(seed), make_digest(3));
                batch.push(TaskSubmission { spec, required_blobs: Vec::new() });
            }
            match cluster.step(0, ClusterEvent::SubmitTasks(batch), &*verifier) {
                Ok(actions) => actions.drop_with_alloc_elems(alloc),
                Err(err) => assert_eq!(Ok(()), Err(err)),
            }
            let join = ClusterEvent::PeerJoined(PeerDescriptor {
                peer_id: PeerId(1), kind: PeerKind::Local, max_in_flight: 2,
            });
            let refusal = failing.seen() + offset;
            failing.fail_at(refusal);
            match cluster.step(1, join, &*verifier) {
                Ok(actions) => {
                    actions.drop_with_alloc_elems(alloc);
                    clean = true;
                }
                Err(err) => {
                    assert!(failing.seen() > refusal, "unexpected error before refusal: {err:?}");
                    if cluster.stats().slices_dispatched == 1 {
                        for expected in [2usize, 0] {
                            match cluster.step(1, ClusterEvent::Tick, &*verifier) {
                                Ok(actions) => {
                                    let actions = LinearGuard::new(actions, |v| v.drop_with_alloc_elems(alloc));
                                    assert_eq!(actions.len(), expected);
                                    for (pos, action) in actions.iter().enumerate() {
                                        assert!(matches!(action, ClusterAction::SendFrame {
                                            frame: WireFrame::TaskSliceRequest(req), ..
                                        } if usize::try_from(req.slice_id) == Ok(pos + 1)));
                                    }
                                }
                                Err(err) => assert_eq!(Ok(()), Err(err)),
                            }
                        }
                        recovered = true;
                    }
                }
            }
        }
        assert_eq!(failing.inner().live(), 0);
        assert_eq!(failing.inner().live_bytes(), 0);
        if clean {
            break;
        }
        offset += 1;
    }
    assert!(recovered);
}

#[test]
fn deadline_precedes_disconnect_without_tick() {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    let alloc = erased.handle();
    with alloc = alloc {
        let cfg = ClusterConfig { deadline_ms: 10, ..ClusterConfig::DEFAULT };
        let mut cluster = LinearGuard::new(ComputeCluster::new(cfg), |v| v.drop_with(alloc));
        let verifier = LinearGuard::new(KeyedBlake3Verifier::new(), |v| v.drop_with(alloc));
        let peer_id = PeerId(3);
        let joined = ClusterEvent::PeerJoined(PeerDescriptor {
            peer_id, kind: PeerKind::Local, max_in_flight: 1,
        });
        match cluster.step(0, joined, &*verifier) {
            Ok(actions) => actions.drop_with_alloc_elems(alloc),
            Err(err) => assert_eq!(Ok(()), Err(err)),
        }
        let spec = make_task_spec(TaskKind::Bzir01, 1, make_digest(2), make_digest(3));
        let mut batch = Vec::with_capacity(1);
        batch.push(TaskSubmission { spec, required_blobs: Vec::new() });
        match cluster.step(u64::MAX - 10, ClusterEvent::SubmitTasks(batch), &*verifier) {
            Ok(actions) => actions.drop_with_alloc_elems(alloc),
            Err(err) => assert_eq!(Ok(()), Err(err)),
        }
        match cluster.step(u64::MAX, ClusterEvent::PeerDisconnected { peer_id }, &*verifier) {
            Ok(actions) => actions.drop_with_alloc_elems(alloc),
            Err(err) => assert_eq!(Ok(()), Err(err)),
        }
        assert_eq!(cluster.outcome(), ClusterOutcome::Failed(ClusterError::DeadlineExceeded {
            task_id: spec.task_id, peer_id: Some(peer_id), elapsed_ms: 10, deadline_ms: 10,
        }));
    }
    assert_eq!(counting.live(), 0);
    assert_eq!(counting.live_bytes(), 0);
}

#[test]
fn duplicate_blob_request_quarantines_peer_across_rejoin() {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    let alloc = erased.handle();
    with alloc = alloc {
        let mut cluster = LinearGuard::new(ComputeCluster::new(ClusterConfig::DEFAULT), |v| {
            v.drop_with(alloc);
        });
        let verifier = LinearGuard::new(KeyedBlake3Verifier::new(), |v| v.drop_with(alloc));
        let peer_id = PeerId(1);
        let peer = PeerDescriptor { peer_id, kind: PeerKind::Local, max_in_flight: 1 };
        let other = PeerDescriptor { peer_id: PeerId(2), ..peer };
        for desc in [peer, other] {
            match cluster.step(0, ClusterEvent::PeerJoined(desc), &*verifier) {
                Ok(actions) => actions.drop_with_alloc_elems(alloc),
                Err(err) => assert_eq!(Ok(()), Err(err)),
            }
        }
        let digest = make_digest(4);
        let spec = make_task_spec(TaskKind::Bzir01, 1, digest, make_digest(5));
        let mut batch = Vec::with_capacity(1);
        batch.push(TaskSubmission { spec, required_blobs: Vec::from_slice(&[digest]) });
        match cluster.step(1, ClusterEvent::SubmitTasks(batch), &*verifier) {
            Ok(actions) => actions.drop_with_alloc_elems(alloc),
            Err(err) => assert_eq!(Ok(()), Err(err)),
        }
        let frame = WireFrame::WantBlobsReply(WantBlobsReply {
            slice_id: 1,
            missing_digests: Vec::from_slice(&[digest, digest]),
        });
        match cluster.step(2, ClusterEvent::FrameReceived { peer_id, frame }, &*verifier) {
            Ok(actions) => actions.drop_with_alloc_elems(alloc),
            Err(err) => assert_eq!(Ok(()), Err(err)),
        }
        match cluster.step(3, ClusterEvent::PeerJoined(peer), &*verifier) {
            Ok(actions) => actions.drop_with_alloc_elems(alloc),
            Err(err) => assert_eq!(Ok(()), Err(err)),
        }
        assert_eq!(cluster.peer_state(peer_id), Some(PeerState::Quarantined));
        assert!(!cluster.peer_knows_blob(peer_id, &digest));
        assert_eq!(cluster.stats().peers_quarantined, 1);
        assert_eq!(cluster.stats().slices_dispatched, 2);
    }
    assert_eq!(counting.live(), 0);
    assert_eq!(counting.live_bytes(), 0);
}
