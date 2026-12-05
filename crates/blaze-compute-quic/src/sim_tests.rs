//! Unit tests and `blaze-sim` distributed fault-injection DST (Rule #43 `dst-not-review`) with
//! planted-bug controls (D165) for [`crate::protocol`] and [`crate::scheduler`].
//!
//! Every test runs inside [`blaze_own::with_brand`] with an explicit [`BrandedAlloc`] and tears
//! down every linear/unmanaged value via [`DropWith::drop_with`]; unit tests additionally run
//! over [`Counting`] to verify zero live blocks and zero leaked bytes on exit.

use core::alloc::Allocator;
use core::fmt;

use blaze_id::ContentId;
use blaze_own::testing::{Counting, TestHeap, heap};
use blaze_own::{AllocFailure, BrandedAlloc, DropWith, LinearGuard, UnmanagedVec, with_brand};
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
    ClusterScheduler, ComputeCluster, PeerDescriptor, PeerId, PeerKind, PeerState,
    QuarantineReason, TaskSubmission,
};
use crate::unmanaged::{
    drop_vec_with, remove_shift, sorted_map_get, sorted_map_try_insert, sorted_set_contains,
    sorted_set_try_insert, try_push_linear,
};

fn vec_from_slice<'id, T: Copy, A: Allocator>(
    slice: &[T],
    alloc: &BrandedAlloc<'id, A>,
) -> UnmanagedVec<'id, T> {
    let mut out = UnmanagedVec::with_capacity_in(alloc, slice.len());
    out.extend_from_slice(alloc, slice);
    out
}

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

/// Owned sorted CAS map `(Digest, UnmanagedVec<'id, u8>)` with zero stored allocators.
#[blaze::linear]
struct ByteCas<'id> {
    entries: UnmanagedVec<'id, (Digest, UnmanagedVec<'id, u8>)>,
}

impl<'id> ByteCas<'id> {
    const fn new() -> ByteCas<'id> {
        ByteCas { entries: UnmanagedVec::new() }
    }

    fn contains_key(&self, digest: &Digest) -> bool {
        sorted_map_get(self.entries.as_slice(), digest).is_some()
    }

    fn get(&self, digest: &Digest) -> Option<&UnmanagedVec<'id, u8>> {
        sorted_map_get(self.entries.as_slice(), digest)
    }

    fn insert<A: Allocator>(
        &mut self,
        digest: Digest,
        bytes: UnmanagedVec<'id, u8>,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<(), AllocFailure> {
        match sorted_map_try_insert(&mut self.entries, digest, bytes, alloc) {
            Ok(Some(old)) => {
                old.free(alloc);
                Ok(())
            }
            Ok(None) => Ok(()),
            Err(refused) => {
                refused.value.1.free(alloc);
                Err(refused.why)
            }
        }
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for ByteCas<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        let mut guard = LinearGuard::new(self.entries, |mut entries| {
            while let Some((_, bytes)) = entries.pop() {
                bytes.free(cx);
            }
            entries.free(cx);
        });
        while let Some((_, bytes)) = guard.pop() {
            bytes.free(cx);
        }
    }
}

/// Deterministic local reference oracle computing the exact expected output bytes and digest
/// for `spec` given its required blobs in `cas`.
fn reference_compute<'id, A: Allocator>(
    spec: &TaskSpec,
    required_blobs: &[Digest],
    cas: &ByteCas<'id>,
    alloc: &BrandedAlloc<'id, A>,
) -> (UnmanagedVec<'id, u8>, Digest) {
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
    let mut out = UnmanagedVec::with_capacity_in(alloc, 48);
    out.extend_from_slice(alloc, b"BZOUT01\0");
    out.extend_from_slice(alloc, &summary);
    out.extend_from_slice(alloc, &spec.estimated_cost.to_le_bytes());
    let output_digest = blaze_blake3::hash(out.as_slice());
    (out, output_digest)
}

#[test]
fn wire_protocol_canonical_round_trip() {
    let counting = Counting::new(TestHeap);
    with_brand(|brand| {
        let alloc = BrandedAlloc::new(&counting, brand);
        let d1 = make_digest(1);
        let d2 = make_digest(2);
        let policy = make_digest(99);

        // 1. HaveBlobsOffer
        let offer = WireFrame::HaveBlobsOffer(HaveBlobsOffer {
            slice_id: 42,
            digests: vec_from_slice(&[d1, d2], &alloc),
        });
        let encoded_offer = match encode_frame(&offer, &alloc) {
            Ok(bytes) => bytes,
            Err(err) => {
                offer.drop_with(&alloc);
                assert_eq!(Ok(()), Err(err));
                return;
            }
        };
        let decoded_offer = match decode_frame(encoded_offer.as_slice(), &alloc) {
            Ok(frame) => frame,
            Err(err) => {
                encoded_offer.drop_with(&alloc);
                offer.drop_with(&alloc);
                assert_eq!(Ok(()), Err(err));
                return;
            }
        };
        assert_eq!(decoded_offer, offer);
        let reencoded_offer = match decoded_offer.encode(&alloc) {
            Ok(bytes) => bytes,
            Err(err) => {
                decoded_offer.drop_with(&alloc);
                encoded_offer.drop_with(&alloc);
                offer.drop_with(&alloc);
                assert_eq!(Ok(()), Err(err));
                return;
            }
        };
        assert_eq!(reencoded_offer.as_slice(), encoded_offer.as_slice());
        reencoded_offer.drop_with(&alloc);
        decoded_offer.drop_with(&alloc);
        encoded_offer.drop_with(&alloc);
        offer.drop_with(&alloc);

        // 2. WantBlobsReply
        let reply = WireFrame::WantBlobsReply(WantBlobsReply {
            slice_id: 42,
            missing_digests: vec_from_slice(&[d2], &alloc),
        });
        let encoded_reply = match encode_frame(&reply, &alloc) {
            Ok(bytes) => bytes,
            Err(err) => {
                reply.drop_with(&alloc);
                assert_eq!(Ok(()), Err(err));
                return;
            }
        };
        let decoded_reply = match decode_frame(encoded_reply.as_slice(), &alloc) {
            Ok(frame) => frame,
            Err(err) => {
                encoded_reply.drop_with(&alloc);
                reply.drop_with(&alloc);
                assert_eq!(Ok(()), Err(err));
                return;
            }
        };
        assert_eq!(decoded_reply, reply);
        decoded_reply.drop_with(&alloc);
        encoded_reply.drop_with(&alloc);
        reply.drop_with(&alloc);

        // 3. Self-verifying BlobChunk
        let chunk = BlobChunk::from_bytes(vec_from_slice(b"merkle-node-payload-bzir01", &alloc));
        assert_eq!(chunk.verify_digest(), Ok(()));
        assert_eq!(chunk.content_id(), ContentId(chunk.digest));
        let chunk_frame = WireFrame::BlobChunk(chunk);
        let encoded_chunk = match chunk_frame.encode(&alloc) {
            Ok(bytes) => bytes,
            Err(err) => {
                chunk_frame.drop_with(&alloc);
                assert_eq!(Ok(()), Err(err));
                return;
            }
        };
        let decoded_chunk = match WireFrame::decode(encoded_chunk.as_slice(), &alloc) {
            Ok(frame) => frame,
            Err(err) => {
                encoded_chunk.drop_with(&alloc);
                chunk_frame.drop_with(&alloc);
                assert_eq!(Ok(()), Err(err));
                return;
            }
        };
        assert_eq!(decoded_chunk, chunk_frame);
        decoded_chunk.drop_with(&alloc);
        encoded_chunk.drop_with(&alloc);
        chunk_frame.drop_with(&alloc);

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
            tasks: vec_from_slice(&[t_heads, t_bodies, t_bzir, t_opt], &alloc),
        });
        let encoded_req = match req.encode(&alloc) {
            Ok(bytes) => bytes,
            Err(err) => {
                req.drop_with(&alloc);
                assert_eq!(Ok(()), Err(err));
                return;
            }
        };
        let decoded_req = match WireFrame::decode(encoded_req.as_slice(), &alloc) {
            Ok(frame) => frame,
            Err(err) => {
                encoded_req.drop_with(&alloc);
                req.drop_with(&alloc);
                assert_eq!(Ok(()), Err(err));
                return;
            }
        };
        assert_eq!(decoded_req, req);
        decoded_req.drop_with(&alloc);
        encoded_req.drop_with(&alloc);
        req.drop_with(&alloc);

        // 5. SignedSliceResponse + ResponseVerifier + VerifiedSliceResponse proof type
        let out_bytes = vec_from_slice(b"compiled-opt-scc-artifact", &alloc);
        let out_digest = blaze_blake3::hash(out_bytes.as_slice());
        let mut records = UnmanagedVec::with_capacity_in(&alloc, 1);
        records.push(
            &alloc,
            TaskResultRecord {
                task_id: t_opt.task_id,
                output_digest: out_digest,
                output_bytes: out_bytes,
                worker_cpu_ns: 1_234_567,
                worker_cores: 128,
            },
        );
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
                resp.drop_with(&alloc);
                assert_eq!(Ok(()), Err(err));
                return;
            }
        };
        resp.auth_tag = tag;

        let resp_frame = WireFrame::SignedSliceResponse(resp);
        let encoded_resp = match resp_frame.encode(&alloc) {
            Ok(bytes) => bytes,
            Err(err) => {
                resp_frame.drop_with(&alloc);
                assert_eq!(Ok(()), Err(err));
                return;
            }
        };
        resp_frame.drop_with(&alloc);

        let decoded_resp = match WireFrame::decode(encoded_resp.as_slice(), &alloc) {
            Ok(WireFrame::SignedSliceResponse(r)) => r,
            Ok(other) => {
                let tag_ok = matches!(other, WireFrame::SignedSliceResponse(_));
                other.drop_with(&alloc);
                encoded_resp.drop_with(&alloc);
                assert!(tag_ok, "expected SignedSliceResponse");
                return;
            }
            Err(err) => {
                encoded_resp.drop_with(&alloc);
                assert_eq!(Ok(()), Err(err));
                return;
            }
        };
        encoded_resp.drop_with(&alloc);

        let mut verifier = KeyedBlake3Verifier::new();
        assert_eq!(verifier.try_insert_key(key_id, key, &alloc), Ok(None));
        let verified = match verify_slice_response(decoded_resp, &verifier, &alloc) {
            Ok(v) => v,
            Err(err) => {
                verifier.drop_with(&alloc);
                assert_eq!(Ok(()), Err(err));
                return;
            }
        };
        assert_eq!(verified.slice_id(), 7);
        assert_eq!(verified.worker_key_id(), key_id);
        assert_eq!(verified.auth_tag(), tag);
        assert_eq!(verified.records().len(), 1);
        verified.drop_with(&alloc);
        verifier.drop_with(&alloc);
    });
    assert_eq!(counting.live(), 0);
    assert_eq!(counting.live_bytes(), 0);
}

#[test]
fn wire_protocol_rejects_truncation_trailing_oversized_and_corrupt_frames() {
    let counting = Counting::new(TestHeap);
    with_brand(|brand| {
        let alloc = BrandedAlloc::new(&counting, brand);
        let chunk = BlobChunk::from_bytes(vec_from_slice(b"integrity-checked-blob", &alloc));
        let frame = WireFrame::BlobChunk(chunk);
        let encoded = match frame.encode(&alloc) {
            Ok(bytes) => bytes,
            Err(err) => {
                frame.drop_with(&alloc);
                assert_eq!(Ok(()), Err(err));
                return;
            }
        };
        frame.drop_with(&alloc);

        // Every strict prefix must fail with Truncated (and leak zero bytes).
        let mut cut = 0usize;
        while cut < encoded.len() {
            if let Some(prefix) = encoded.as_slice().get(..cut) {
                let res = WireFrame::decode(prefix, &alloc);
                let ok = matches!(res, Err(ProtocolError::Truncated { .. }));
                if let Ok(unexpected) = res {
                    unexpected.drop_with(&alloc);
                }
                assert!(ok, "prefix len {cut} must fail as Truncated");
            }
            cut += 1;
        }

        // Trailing byte must fail with TrailingBytes.
        let mut with_trailing = vec_from_slice(encoded.as_slice(), &alloc);
        with_trailing.push(&alloc, 0xAA);
        let trailing_res = WireFrame::decode(with_trailing.as_slice(), &alloc);
        let trailing_ok = matches!(trailing_res, Err(ProtocolError::TrailingBytes { count: 1 }));
        if let Ok(unexpected) = trailing_res {
            unexpected.drop_with(&alloc);
        }
        assert!(trailing_ok, "expected TrailingBytes(1)");
        with_trailing.drop_with(&alloc);

        // Bad magic.
        let mut bad_magic = vec_from_slice(encoded.as_slice(), &alloc);
        if let Some(first) = bad_magic.get_mut(0) {
            *first ^= 0xFF;
        }
        let magic_res = WireFrame::decode(bad_magic.as_slice(), &alloc);
        let magic_ok = matches!(magic_res, Err(ProtocolError::BadMagic { .. }));
        if let Ok(unexpected) = magic_res {
            unexpected.drop_with(&alloc);
        }
        assert!(magic_ok, "expected BadMagic");
        bad_magic.drop_with(&alloc);

        // Unknown frame tag.
        let mut bad_tag = vec_from_slice(encoded.as_slice(), &alloc);
        if let Some(tag_slot) = bad_tag.get_mut(8) {
            *tag_slot = 99;
        }
        let tag_res = WireFrame::decode(bad_tag.as_slice(), &alloc);
        let tag_ok = matches!(tag_res, Err(ProtocolError::UnknownFrameTag { tag: 99 }));
        if let Ok(unexpected) = tag_res {
            unexpected.drop_with(&alloc);
        }
        assert!(tag_ok, "expected UnknownFrameTag(99)");
        bad_tag.drop_with(&alloc);

        // Corrupted BlobChunk byte must fail BLAKE3 digest verification on decode.
        let mut corrupt_blob = vec_from_slice(encoded.as_slice(), &alloc);
        if let Some(last) = corrupt_blob.last_mut() {
            *last ^= 0x01;
        }
        let corrupt_res = WireFrame::decode(corrupt_blob.as_slice(), &alloc);
        let corrupt_ok = matches!(corrupt_res, Err(ProtocolError::BlobDigestMismatch { .. }));
        if let Ok(unexpected) = corrupt_res {
            unexpected.drop_with(&alloc);
        }
        assert!(corrupt_ok, "expected BlobDigestMismatch");
        corrupt_blob.drop_with(&alloc);
        encoded.drop_with(&alloc);

        // Hostile header claiming payload past MAX_FRAME_BYTES must reject without allocating.
        let mut oversized_hdr = UnmanagedVec::with_capacity_in(&alloc, FRAME_HEADER_LEN);
        oversized_hdr.extend_from_slice(&alloc, &WIRE_MAGIC);
        oversized_hdr.push(&alloc, 1);
        let over_u32 = match u32::try_from(MAX_FRAME_BYTES) {
            Ok(v) => v,
            Err(_) => u32::MAX,
        };
        oversized_hdr.extend_from_slice(&alloc, &over_u32.to_le_bytes());
        let over_res = WireFrame::decode(oversized_hdr.as_slice(), &alloc);
        let over_ok = matches!(over_res, Err(ProtocolError::FrameTooLarge { .. }));
        if let Ok(unexpected) = over_res {
            unexpected.drop_with(&alloc);
        }
        assert!(over_ok, "expected FrameTooLarge");
        oversized_hdr.drop_with(&alloc);

        // Hostile HaveBlobsOffer claiming MAX_SUBTREE_BLOBS + 1 digests.
        let mut too_many_blobs = UnmanagedVec::with_capacity_in(&alloc, FRAME_HEADER_LEN + 12);
        too_many_blobs.extend_from_slice(&alloc, &WIRE_MAGIC);
        too_many_blobs.push(&alloc, 1);
        too_many_blobs.extend_from_slice(&alloc, &12u32.to_le_bytes());
        too_many_blobs.extend_from_slice(&alloc, &1u64.to_le_bytes());
        let over_blobs = match u32::try_from(MAX_SUBTREE_BLOBS + 1) {
            Ok(v) => v,
            Err(_) => u32::MAX,
        };
        too_many_blobs.extend_from_slice(&alloc, &over_blobs.to_le_bytes());
        let blobs_res = WireFrame::decode(too_many_blobs.as_slice(), &alloc);
        let blobs_ok = matches!(
            blobs_res,
            Err(ProtocolError::TooManyBlobs { count, limit })
                if count == MAX_SUBTREE_BLOBS + 1 && limit == MAX_SUBTREE_BLOBS
        );
        if let Ok(unexpected) = blobs_res {
            unexpected.drop_with(&alloc);
        }
        assert!(blobs_ok, "expected TooManyBlobs");
        too_many_blobs.drop_with(&alloc);

        // Hostile TaskSliceRequest claiming MAX_SLICE_TASKS + 1 tasks.
        let mut too_many_tasks = UnmanagedVec::with_capacity_in(&alloc, FRAME_HEADER_LEN + 12);
        too_many_tasks.extend_from_slice(&alloc, &WIRE_MAGIC);
        too_many_tasks.push(&alloc, 4);
        too_many_tasks.extend_from_slice(&alloc, &12u32.to_le_bytes());
        too_many_tasks.extend_from_slice(&alloc, &1u64.to_le_bytes());
        let over_tasks = match u32::try_from(MAX_SLICE_TASKS + 1) {
            Ok(v) => v,
            Err(_) => u32::MAX,
        };
        too_many_tasks.extend_from_slice(&alloc, &over_tasks.to_le_bytes());
        let tasks_res = WireFrame::decode(too_many_tasks.as_slice(), &alloc);
        let tasks_ok = matches!(
            tasks_res,
            Err(ProtocolError::TooManyTasks { count, limit })
                if count == MAX_SLICE_TASKS + 1 && limit == MAX_SLICE_TASKS
        );
        if let Ok(unexpected) = tasks_res {
            unexpected.drop_with(&alloc);
        }
        assert!(tasks_ok, "expected TooManyTasks");
        too_many_tasks.drop_with(&alloc);

        // Hostile BlobChunk claiming MAX_BLOB_BYTES + 1 bytes.
        let mut blob_too_big =
            UnmanagedVec::with_capacity_in(&alloc, FRAME_HEADER_LEN + DIGEST_LEN + 4);
        blob_too_big.extend_from_slice(&alloc, &WIRE_MAGIC);
        blob_too_big.push(&alloc, 3);
        let payload_len = match u32::try_from(DIGEST_LEN + 4) {
            Ok(v) => v,
            Err(_) => u32::MAX,
        };
        blob_too_big.extend_from_slice(&alloc, &payload_len.to_le_bytes());
        blob_too_big.extend_from_slice(&alloc, &[0u8; DIGEST_LEN]);
        let over_blob = match u32::try_from(MAX_BLOB_BYTES + 1) {
            Ok(v) => v,
            Err(_) => u32::MAX,
        };
        blob_too_big.extend_from_slice(&alloc, &over_blob.to_le_bytes());
        let big_res = WireFrame::decode(blob_too_big.as_slice(), &alloc);
        let big_ok = matches!(
            big_res,
            Err(ProtocolError::BlobTooLarge { len, limit })
                if len == MAX_BLOB_BYTES + 1 && limit == MAX_BLOB_BYTES
        );
        if let Ok(unexpected) = big_res {
            unexpected.drop_with(&alloc);
        }
        assert!(big_ok, "expected BlobTooLarge");
        blob_too_big.drop_with(&alloc);

        // Unknown TaskKind tag inside TaskSliceRequest.
        let valid_req = WireFrame::TaskSliceRequest(TaskSliceRequest {
            slice_id: 1,
            tasks: vec_from_slice(
                &[make_task_spec(TaskKind::Heads, 10, make_digest(3), make_digest(4))],
                &alloc,
            ),
        });
        let mut bad_kind_bytes = match valid_req.encode(&alloc) {
            Ok(bytes) => bytes,
            Err(err) => {
                valid_req.drop_with(&alloc);
                assert_eq!(Ok(()), Err(err));
                return;
            }
        };
        valid_req.drop_with(&alloc);
        if let Some(kind_slot) = bad_kind_bytes.get_mut(FRAME_HEADER_LEN + 8 + 4 + DIGEST_LEN) {
            *kind_slot = 7;
        }
        let kind_res = WireFrame::decode(bad_kind_bytes.as_slice(), &alloc);
        let kind_ok = matches!(kind_res, Err(ProtocolError::UnknownTaskKind { tag: 7 }));
        if let Ok(unexpected) = kind_res {
            unexpected.drop_with(&alloc);
        }
        assert!(kind_ok, "expected UnknownTaskKind(7)");
        bad_kind_bytes.drop_with(&alloc);

        // Verifier rejects unknown key (and tears down the rejected response with zero leak!).
        let verifier = KeyedBlake3Verifier::new();
        let task_id = make_digest(10);
        let good_bytes = vec_from_slice(b"good-output", &alloc);
        let good_digest = blaze_blake3::hash(good_bytes.as_slice());
        let mut recs = UnmanagedVec::with_capacity_in(&alloc, 1);
        recs.push(
            &alloc,
            TaskResultRecord {
                task_id,
                output_digest: good_digest,
                output_bytes: good_bytes,
                worker_cpu_ns: 100,
                worker_cores: 8,
            },
        );
        let key_id = make_key_id(PeerId(9));
        let unknown_resp = SignedSliceResponse {
            slice_id: 1,
            records: recs,
            worker_key_id: key_id,
            auth_tag: [0u8; AUTH_TAG_LEN],
        };
        let verify_res = verify_slice_response(unknown_resp, &verifier, &alloc);
        let verify_ok = matches!(
            verify_res,
            Err(VerifyError::UnknownWorkerKey { worker_key_id }) if worker_key_id == key_id
        );
        if let Ok(unexpected) = verify_res {
            unexpected.drop_with(&alloc);
        }
        assert!(verify_ok, "expected UnknownWorkerKey");
        verifier.drop_with(&alloc);
    });
    assert_eq!(counting.live(), 0);
    assert_eq!(counting.live_bytes(), 0);
}

#[test]
fn scheduler_lpt_ordering_and_tie_break_determinism() {
    let counting = Counting::new(TestHeap);
    with_brand(|brand| {
        let alloc = BrandedAlloc::new(&counting, brand);
        let mut verifier = KeyedBlake3Verifier::new();
        let key_id = make_key_id(PeerId(1));
        let key = make_worker_key(PeerId(1));
        assert_eq!(verifier.try_insert_key(key_id, key, &alloc), Ok(None));

        let mut cluster = ClusterScheduler::new(ClusterConfig::DEFAULT);

        if let Ok(a) = cluster.step(
            0,
            ClusterEvent::PeerJoined(PeerDescriptor {
                peer_id: PeerId(1),
                kind: PeerKind::Local,
                max_in_flight: 1,
            }),
            &verifier,
            &alloc,
        ) {
            drop_vec_with(a, &alloc);
        }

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

        let mut batch = UnmanagedVec::with_capacity_in(&alloc, 4);
        for spec in [low, tie_hi, tie_lo, max_cost] {
            batch.push(&alloc, TaskSubmission { spec, required_blobs: UnmanagedVec::new() });
        }

        let mut current_actions =
            match cluster.step(10, ClusterEvent::SubmitTasks(batch), &verifier, &alloc) {
                Ok(a) => a,
                Err(err) => {
                    cluster.drop_with(&alloc);
                    verifier.drop_with(&alloc);
                    assert_eq!(Ok(()), Err(err));
                    return;
                }
            };

        let mut dispatched_ids = UnmanagedVec::with_capacity_in(&alloc, 4);
        let mut now = 10u64;
        let mut guard = 0usize;
        loop {
            guard += 1;
            let mut next_slice: Option<(u64, TaskSpec)> = None;
            for action in current_actions.as_slice() {
                if let ClusterAction::SendFrame {
                    frame: WireFrame::TaskSliceRequest(req),
                    ..
                } = action
                {
                    if let Some(&spec) = req.tasks.first() {
                        dispatched_ids.push(&alloc, spec.task_id);
                        next_slice = Some((req.slice_id, spec));
                    }
                }
            }
            drop_vec_with(current_actions, &alloc);
            let Some((slice_id, spec)) = next_slice else {
                break;
            };
            if guard >= 16 {
                break;
            }
            now += 5;
            let out_bytes = vec_from_slice(&spec.task_id, &alloc);
            let out_digest = blaze_blake3::hash(out_bytes.as_slice());
            let mut recs = UnmanagedVec::with_capacity_in(&alloc, 1);
            recs.push(
                &alloc,
                TaskResultRecord {
                    task_id: spec.task_id,
                    output_digest: out_digest,
                    output_bytes: out_bytes,
                    worker_cpu_ns: 10,
                    worker_cores: 1,
                },
            );
            let mut resp = SignedSliceResponse {
                slice_id,
                records: recs,
                worker_key_id: key_id,
                auth_tag: [0u8; AUTH_TAG_LEN],
            };
            if let Ok(tag) = sign_slice_response_keyed_blake3(&key, &resp) {
                resp.auth_tag = tag;
            }
            current_actions = match cluster.step(
                now,
                ClusterEvent::FrameReceived {
                    peer_id: PeerId(1),
                    frame: WireFrame::SignedSliceResponse(resp),
                },
                &verifier,
                &alloc,
            ) {
                Ok(a) => a,
                Err(err) => {
                    dispatched_ids.drop_with(&alloc);
                    cluster.drop_with(&alloc);
                    verifier.drop_with(&alloc);
                    assert_eq!(Ok(()), Err(err));
                    return;
                }
            };
        }

        assert_eq!(cluster.outcome(), ClusterOutcome::Completed);
        assert_eq!(
            dispatched_ids.as_slice(),
            &[max_cost.task_id, tie_lo.task_id, tie_hi.task_id, low.task_id]
        );
        dispatched_ids.drop_with(&alloc);
        cluster.drop_with(&alloc);
        verifier.drop_with(&alloc);
    });
    assert_eq!(counting.live(), 0);
    assert_eq!(counting.live_bytes(), 0);
}

#[test]
fn scheduler_deadline_and_all_peers_failed_no_silent_fallback() {
    let counting = Counting::new(TestHeap);
    with_brand(|brand| {
        let alloc = BrandedAlloc::new(&counting, brand);
        let verifier = KeyedBlake3Verifier::new();

        // Case A: Stalled peer past deadline_ms triggers typed DeadlineExceeded.
        let cfg = ClusterConfig {
            hedge_after_ms: 50,
            deadline_ms: 200,
            max_hedges_per_task: 1,
            max_slice_tasks: 8,
            max_known_blobs_per_peer: 64,
        };
        let mut c1 = ComputeCluster::new(cfg);
        if let Ok(a) = c1.step(
            0,
            ClusterEvent::PeerJoined(PeerDescriptor {
                peer_id: PeerId(1),
                kind: PeerKind::LanMac { cores: 16 },
                max_in_flight: 2,
            }),
            &verifier,
            &alloc,
        ) {
            drop_vec_with(a, &alloc);
        }
        let spec = make_task_spec(TaskKind::Bzir01, 100, make_digest(11), make_digest(12));
        let mut batch = UnmanagedVec::with_capacity_in(&alloc, 1);
        batch.push(&alloc, TaskSubmission { spec, required_blobs: UnmanagedVec::new() });
        if let Ok(a) = c1.step(10, ClusterEvent::SubmitTasks(batch), &verifier, &alloc) {
            drop_vec_with(a, &alloc);
        }

        // Just before deadline: still Running.
        if let Ok(a) = c1.step(209, ClusterEvent::Tick, &verifier, &alloc) {
            drop_vec_with(a, &alloc);
        }
        assert_eq!(c1.outcome(), ClusterOutcome::Running);

        // At deadline (elapsed 200 >= 200): hard fail with typed DeadlineExceeded.
        let actions = match c1.step(210, ClusterEvent::Tick, &verifier, &alloc) {
            Ok(a) => a,
            Err(err) => {
                c1.drop_with(&alloc);
                verifier.drop_with(&alloc);
                assert_eq!(Ok(()), Err(err));
                return;
            }
        };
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
        drop_vec_with(actions, &alloc);
        c1.drop_with(&alloc);

        // Case B: Sole peer returns forged response -> quarantined -> AllPeersFailed (zero fallback!).
        let mut c2 = ComputeCluster::new(cfg);
        if let Ok(a) = c2.step(
            0,
            ClusterEvent::PeerJoined(PeerDescriptor {
                peer_id: PeerId(7),
                kind: PeerKind::RemoteFleet { cores: 128 },
                max_in_flight: 2,
            }),
            &verifier,
            &alloc,
        ) {
            drop_vec_with(a, &alloc);
        }
        let mut batch2 = UnmanagedVec::with_capacity_in(&alloc, 1);
        batch2.push(&alloc, TaskSubmission { spec, required_blobs: UnmanagedVec::new() });
        let disp = match c2.step(5, ClusterEvent::SubmitTasks(batch2), &verifier, &alloc) {
            Ok(a) => a,
            Err(err) => {
                c2.drop_with(&alloc);
                verifier.drop_with(&alloc);
                assert_eq!(Ok(()), Err(err));
                return;
            }
        };
        let mut dispatched_slice = 0u64;
        for action in disp.as_slice() {
            if let ClusterAction::SendFrame { frame: WireFrame::TaskSliceRequest(req), .. } = action
            {
                dispatched_slice = req.slice_id;
            }
        }
        drop_vec_with(disp, &alloc);
        assert!(dispatched_slice != 0);

        let mut bad_recs = UnmanagedVec::with_capacity_in(&alloc, 1);
        let forged_bytes = vec_from_slice(b"forged", &alloc);
        let forged_digest = blaze_blake3::hash(forged_bytes.as_slice());
        bad_recs.push(
            &alloc,
            TaskResultRecord {
                task_id: spec.task_id,
                output_digest: forged_digest,
                output_bytes: forged_bytes,
                worker_cpu_ns: 1,
                worker_cores: 128,
            },
        );
        let forged_resp = SignedSliceResponse {
            slice_id: dispatched_slice,
            records: bad_recs,
            worker_key_id: make_key_id(PeerId(7)),
            auth_tag: [0xDE; AUTH_TAG_LEN],
        };
        if let Ok(a) = c2.step(
            15,
            ClusterEvent::FrameReceived {
                peer_id: PeerId(7),
                frame: WireFrame::SignedSliceResponse(forged_resp),
            },
            &verifier,
            &alloc,
        ) {
            drop_vec_with(a, &alloc);
        }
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
        c2.drop_with(&alloc);
        verifier.drop_with(&alloc);
    });
    assert_eq!(counting.live(), 0);
    assert_eq!(counting.live_bytes(), 0);
}

#[test]
fn scheduler_blob_deduplication_across_waves() {
    let counting = Counting::new(TestHeap);
    with_brand(|brand| {
        let alloc = BrandedAlloc::new(&counting, brand);
        let mut verifier = KeyedBlake3Verifier::new();
        let peer = PeerId(1);
        let key_id = make_key_id(peer);
        let key = make_worker_key(peer);
        assert_eq!(verifier.try_insert_key(key_id, key, &alloc), Ok(None));

        let mut cluster = ComputeCluster::new(ClusterConfig::DEFAULT);
        if let Ok(a) = cluster.step(
            0,
            ClusterEvent::PeerJoined(PeerDescriptor {
                peer_id: peer,
                kind: PeerKind::LanMac { cores: 16 },
                max_in_flight: 1,
            }),
            &verifier,
            &alloc,
        ) {
            drop_vec_with(a, &alloc);
        }

        let b1 = make_digest(21);
        let b2 = make_digest(22);
        let b3 = make_digest(23);
        let policy = make_digest(24);

        // Wave 1: needs [b1, b2] on cold peer -> offers [b1, b2], ships [b1, b2].
        let t1 = make_task_spec(TaskKind::Heads, 100, b1, policy);
        let mut w1 = UnmanagedVec::with_capacity_in(&alloc, 1);
        w1.push(
            &alloc,
            TaskSubmission { spec: t1, required_blobs: vec_from_slice(&[b1, b2], &alloc) },
        );
        let a1 = match cluster.step(10, ClusterEvent::SubmitTasks(w1), &verifier, &alloc) {
            Ok(a) => a,
            Err(err) => {
                cluster.drop_with(&alloc);
                verifier.drop_with(&alloc);
                assert_eq!(Ok(()), Err(err));
                return;
            }
        };
        let mut s1 = 0u64;
        for act in a1.as_slice() {
            if let ClusterAction::SendFrame { frame: WireFrame::HaveBlobsOffer(offer), .. } = act {
                assert_eq!(offer.digests.as_slice(), &[b1, b2]);
                s1 = offer.slice_id;
            }
        }
        drop_vec_with(a1, &alloc);
        assert!(s1 != 0);

        let a1_ship = match cluster.step(
            15,
            ClusterEvent::FrameReceived {
                peer_id: peer,
                frame: WireFrame::WantBlobsReply(WantBlobsReply {
                    slice_id: s1,
                    missing_digests: vec_from_slice(&[b1, b2], &alloc),
                }),
            },
            &verifier,
            &alloc,
        ) {
            Ok(a) => a,
            Err(err) => {
                cluster.drop_with(&alloc);
                verifier.drop_with(&alloc);
                assert_eq!(Ok(()), Err(err));
                return;
            }
        };
        let mut shipped_w1 = 0usize;
        for act in a1_ship.as_slice() {
            if matches!(act, ClusterAction::ShipBlob { .. }) {
                shipped_w1 += 1;
            }
        }
        drop_vec_with(a1_ship, &alloc);
        assert_eq!(shipped_w1, 2);
        assert_eq!(cluster.stats().blobs_shipped, 2);
        assert!(cluster.peer_knows_blob(peer, &b1));
        assert!(cluster.peer_knows_blob(peer, &b2));

        // Finish Wave 1.
        let out1 = vec_from_slice(b"out1", &alloc);
        let mut r1 = UnmanagedVec::with_capacity_in(&alloc, 1);
        r1.push(
            &alloc,
            TaskResultRecord {
                task_id: t1.task_id,
                output_digest: blaze_blake3::hash(out1.as_slice()),
                output_bytes: out1,
                worker_cpu_ns: 10,
                worker_cores: 16,
            },
        );
        let mut resp1 = SignedSliceResponse {
            slice_id: s1,
            records: r1,
            worker_key_id: key_id,
            auth_tag: [0u8; AUTH_TAG_LEN],
        };
        if let Ok(tag) = sign_slice_response_keyed_blake3(&key, &resp1) {
            resp1.auth_tag = tag;
        }
        if let Ok(a) = cluster.step(
            20,
            ClusterEvent::FrameReceived {
                peer_id: peer,
                frame: WireFrame::SignedSliceResponse(resp1),
            },
            &verifier,
            &alloc,
        ) {
            drop_vec_with(a, &alloc);
        }
        assert_eq!(cluster.outcome(), ClusterOutcome::Completed);

        // Wave 2: needs [b1, b2] again -> ZERO HaveBlobsOffer, ZERO ShipBlob, immediate TaskSliceRequest!
        let t2 = make_task_spec(TaskKind::Bodies, 100, b2, policy);
        let mut w2 = UnmanagedVec::with_capacity_in(&alloc, 1);
        w2.push(
            &alloc,
            TaskSubmission { spec: t2, required_blobs: vec_from_slice(&[b1, b2], &alloc) },
        );
        let a2 = match cluster.step(30, ClusterEvent::SubmitTasks(w2), &verifier, &alloc) {
            Ok(a) => a,
            Err(err) => {
                cluster.drop_with(&alloc);
                verifier.drop_with(&alloc);
                assert_eq!(Ok(()), Err(err));
                return;
            }
        };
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
                _ => {}
            }
        }
        drop_vec_with(a2, &alloc);
        assert!(!saw_offer);
        assert!(!saw_ship);
        assert!(s2 != 0);
        assert_eq!(cluster.stats().blobs_shipped, 2);
        assert_eq!(cluster.stats().blobs_dedup_saved, 2);

        // Finish Wave 2 and submit Wave 3 needing [b2, b3] -> ONLY b3 offered and shipped!
        let out2 = vec_from_slice(b"out2", &alloc);
        let mut r2 = UnmanagedVec::with_capacity_in(&alloc, 1);
        r2.push(
            &alloc,
            TaskResultRecord {
                task_id: t2.task_id,
                output_digest: blaze_blake3::hash(out2.as_slice()),
                output_bytes: out2,
                worker_cpu_ns: 10,
                worker_cores: 16,
            },
        );
        let mut resp2 = SignedSliceResponse {
            slice_id: s2,
            records: r2,
            worker_key_id: key_id,
            auth_tag: [0u8; AUTH_TAG_LEN],
        };
        if let Ok(tag) = sign_slice_response_keyed_blake3(&key, &resp2) {
            resp2.auth_tag = tag;
        }
        if let Ok(a) = cluster.step(
            40,
            ClusterEvent::FrameReceived {
                peer_id: peer,
                frame: WireFrame::SignedSliceResponse(resp2),
            },
            &verifier,
            &alloc,
        ) {
            drop_vec_with(a, &alloc);
        }

        let t3 = make_task_spec(TaskKind::OptScc, 100, b3, policy);
        let mut w3 = UnmanagedVec::with_capacity_in(&alloc, 1);
        w3.push(
            &alloc,
            TaskSubmission { spec: t3, required_blobs: vec_from_slice(&[b2, b3], &alloc) },
        );
        let a3 = match cluster.step(50, ClusterEvent::SubmitTasks(w3), &verifier, &alloc) {
            Ok(a) => a,
            Err(err) => {
                cluster.drop_with(&alloc);
                verifier.drop_with(&alloc);
                assert_eq!(Ok(()), Err(err));
                return;
            }
        };
        let mut offered_w3 = UnmanagedVec::new();
        for act in a3.as_slice() {
            if let ClusterAction::SendFrame { frame: WireFrame::HaveBlobsOffer(offer), .. } = act {
                offered_w3.extend_from_slice(&alloc, offer.digests.as_slice());
            }
        }
        drop_vec_with(a3, &alloc);
        assert_eq!(offered_w3.as_slice(), &[b3]);
        assert_eq!(cluster.stats().blobs_dedup_saved, 3);
        offered_w3.drop_with(&alloc);
        cluster.drop_with(&alloc);
        verifier.drop_with(&alloc);
    });
    assert_eq!(counting.live(), 0);
    assert_eq!(counting.live_bytes(), 0);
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
struct SimWorker<'id> {
    desc: PeerDescriptor,
    behavior: PeerBehavior,
    key_id: WorkerKeyId,
    key: Digest,
    cas: ByteCas<'id>,
    cancelled_slices: UnmanagedVec<'id, u64>,
    disconnected: bool,
    attack_sent: bool,
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for SimWorker<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        let SimWorker { cas, cancelled_slices, .. } = self;
        let _g = LinearGuard::new(cancelled_slices, |v| v.free(cx));
        cas.drop_with(cx);
    }
}

#[blaze::linear]
enum NetMessage<'id> {
    ToWorker { peer_id: PeerId, wire_bytes: UnmanagedVec<'id, u8> },
    ToCoordinator { peer_id: PeerId, wire_bytes: UnmanagedVec<'id, u8> },
    DisconnectPeer { peer_id: PeerId },
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for NetMessage<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        match self {
            NetMessage::ToWorker { wire_bytes, .. }
            | NetMessage::ToCoordinator { wire_bytes, .. } => wire_bytes.free(cx),
            NetMessage::DisconnectPeer { .. } => {}
        }
    }
}

#[blaze::linear]
struct ScheduledEvent<'id> {
    deliver_at_ms: u64,
    seq: u64,
    msg: NetMessage<'id>,
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for ScheduledEvent<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.msg.drop_with(cx);
    }
}

#[blaze::linear]
struct TaskRecordRef<'id> {
    spec: TaskSpec,
    required_blobs: UnmanagedVec<'id, Digest>,
    expected_bytes: UnmanagedVec<'id, u8>,
    expected_digest: Digest,
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for TaskRecordRef<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        let TaskRecordRef { required_blobs, expected_bytes, .. } = self;
        let _g = LinearGuard::new(expected_bytes, |v| v.free(cx));
        required_blobs.free(cx);
    }
}

fn enqueue_net<'id, A: Allocator>(
    queue: &mut UnmanagedVec<'id, ScheduledEvent<'id>>,
    deliver_at_ms: u64,
    seq_counter: &mut u64,
    msg: NetMessage<'id>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<(), OracleBroken> {
    let seq = *seq_counter;
    *seq_counter = seq.saturating_add(1);
    try_push_linear(queue, ScheduledEvent { deliver_at_ms, seq, msg }, alloc)
        .map_err(OracleBroken::Alloc)
}

fn pop_next_due<'id>(
    queue: &mut UnmanagedVec<'id, ScheduledEvent<'id>>,
    up_to_ms: u64,
) -> Option<ScheduledEvent<'id>> {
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

    best_pos.and_then(|pos| remove_shift(queue, pos))
}

fn build_worker_response<'id, A: Allocator>(
    worker: &mut SimWorker<'id>,
    req: &TaskSliceRequest<'id>,
    task_refs: &[TaskRecordRef<'id>],
    alloc: &BrandedAlloc<'id, A>,
) -> Result<SignedSliceResponse<'id>, OracleBroken> {
    let mut records = UnmanagedVec::try_with_capacity_in(alloc, req.tasks.len())
        .map_err(OracleBroken::Alloc)?;

    for spec in req.tasks.as_slice() {
        let mut req_blobs: &[Digest] = &[];
        for tref in task_refs {
            if tref.spec.task_id == spec.task_id {
                req_blobs = tref.required_blobs.as_slice();
                break;
            }
        }

        let (mut out_bytes, mut out_digest) =
            reference_compute(spec, req_blobs, &worker.cas, alloc);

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

        if let Err(err) = try_push_linear(
            &mut records,
            TaskResultRecord {
                task_id: spec.task_id,
                output_digest: out_digest,
                output_bytes: out_bytes,
                worker_cpu_ns: spec.estimated_cost.saturating_mul(1_000),
                worker_cores: worker.desc.kind.effective_cores(),
            },
            alloc,
        ) {
            drop_vec_with(records, alloc);
            return Err(OracleBroken::Alloc(err));
        }
    }

    let mut resp = SignedSliceResponse {
        slice_id: req.slice_id,
        records,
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

fn process_cluster_actions<'id, A: Allocator>(
    tape: &Tape,
    now_ms: u64,
    mut actions: UnmanagedVec<'id, ClusterAction<'id>>,
    coordinator_cas: &ByteCas<'id>,
    shipped_log: &mut UnmanagedVec<'id, (PeerId, Digest)>,
    workers: &mut [SimWorker<'id>],
    queue: &mut UnmanagedVec<'id, ScheduledEvent<'id>>,
    seq_counter: &mut u64,
    allow_faults: bool,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<(), OracleBroken> {
    let mut actions = actions;
    let mut rev_actions = UnmanagedVec::with_capacity_in(alloc, actions.len());
    while let Some(action) = actions.pop() {
        rev_actions.push(alloc, action);
    }
    actions.free(alloc);
    let mut act_guard = LinearGuard::new(rev_actions, |v| drop_vec_with(v, alloc));

    enum CopyAction {
        ShipBlob { peer_id: PeerId, digest: Digest },
        CancelSlice { peer_id: PeerId, slice_id: u64 },
        QuarantinePeer { peer_id: PeerId, reason: QuarantineReason },
        Ignore,
    }

    while let Some(action) = act_guard.pop() {
        let copy_action = match action {
            ClusterAction::SendFrame { peer_id, frame } => {
                let wire = match encode_frame(&frame, alloc) {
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
                    wire.free(alloc);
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
                        alloc,
                    )?;
                }
                continue;
            }
            other => {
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
                let inserted = sorted_set_try_insert(shipped_log, (peer_id, digest), alloc)
                    .map_err(OracleBroken::Alloc)?;
                if !inserted {
                    return Err(OracleBroken::DuplicateBlobShipped { peer_id, digest });
                }
                if let Some(blob_bytes) = coordinator_cas.get(&digest) {
                    let chunk = BlobChunk {
                        digest,
                        bytes: vec_from_slice(blob_bytes.as_slice(), alloc),
                    };
                    let frame = WireFrame::BlobChunk(chunk);
                    let wire = match frame.encode(alloc) {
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
                        alloc,
                    )?;
                }
            }
            CopyAction::CancelSlice { peer_id, slice_id } => {
                for wi in 0..workers.len() {
                    if workers[wi].desc.peer_id == peer_id {
                        sorted_set_try_insert(&mut workers[wi].cancelled_slices, slice_id, alloc)
                            .map_err(OracleBroken::Alloc)?;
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
) -> Result<(), Broken<OracleBroken>> {
    let base_alloc = heap().alloc();
    with_brand(|brand| {
        let alloc = BrandedAlloc::new(base_alloc, brand);

        // Wrap every top-level linear container in a DropGuard so every early `?` return tears
        // down all allocations deterministically via `DropWith::drop_with(&alloc)`.
        let mut coordinator_cas = LinearGuard::new(ByteCas::new(), |c: ByteCas<'_>| c.drop_with(&alloc));
        let mut blob_digests =
            LinearGuard::new(UnmanagedVec::<Digest>::new(), |v: UnmanagedVec<'_, Digest>| {
                v.free(&alloc);
            });
        let mut verifier =
            LinearGuard::new(KeyedBlake3Verifier::new(), |v: KeyedBlake3Verifier<'_>| {
                v.drop_with(&alloc);
            });
        let mut workers = LinearGuard::new(
            UnmanagedVec::<SimWorker<'_>>::new(),
            |v: UnmanagedVec<'_, SimWorker<'_>>| drop_vec_with(v, &alloc),
        );
        let mut cluster = LinearGuard::new(
            ComputeCluster::new(ClusterConfig {
                hedge_after_ms: 120,
                deadline_ms: 4_000,
                max_hedges_per_task: 1,
                max_slice_tasks: 16,
                max_known_blobs_per_peer: 1_024,
            }),
            |c: ComputeCluster<'_>| c.drop_with(&alloc),
        );
        let mut queue = LinearGuard::new(
            UnmanagedVec::<ScheduledEvent<'_>>::new(),
            |v: UnmanagedVec<'_, ScheduledEvent<'_>>| drop_vec_with(v, &alloc),
        );
        let mut shipped_log = LinearGuard::new(
            UnmanagedVec::<(PeerId, Digest)>::new(),
            |v: UnmanagedVec<'_, (PeerId, Digest)>| v.free(&alloc),
        );
        let mut all_refs = LinearGuard::new(
            UnmanagedVec::<TaskRecordRef<'_>>::new(),
            |v: UnmanagedVec<'_, TaskRecordRef<'_>>| drop_vec_with(v, &alloc),
        );
        let mut wave2_subs = Some(LinearGuard::new(
            UnmanagedVec::<TaskSubmission<'_>>::new(),
            |v: UnmanagedVec<'_, TaskSubmission<'_>>| drop_vec_with(v, &alloc),
        ));

        // 1. Build shared deterministic CAS of Merkle blobs.
        let blob_count = tape.int_in(3usize..=6usize, "blob_count");
        let mut b_idx = 0usize;
        while b_idx < blob_count {
            let len = tape.int_in(16usize..=96usize, "blob_len");
            let mut raw = UnmanagedVec::with_capacity_in(&alloc, len);
            let mut z = 0usize;
            while z < len {
                raw.push(&alloc, 0u8);
                z += 1;
            }
            tape.fill(raw.as_mut_slice(), "blob_bytes");
            let digest = blaze_blake3::hash(raw.as_slice());
            if !coordinator_cas.contains_key(&digest) {
                coordinator_cas
                    .insert(digest, raw, &alloc)
                    .map_err(|err| Broken::Oracle(OracleBroken::Alloc(err)))?;
                blob_digests.push(&alloc, digest);
            } else {
                raw.free(&alloc);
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
            verifier
                .try_insert_key(key_id, key, &alloc)
                .map_err(|err| Broken::Oracle(OracleBroken::Alloc(err)))?;
            try_push_linear(
                &mut workers,
                SimWorker {
                    desc,
                    behavior,
                    key_id,
                    key,
                    cas: ByteCas::new(),
                    cancelled_slices: UnmanagedVec::new(),
                    disconnected: false,
                    attack_sent: false,
                },
                &alloc,
            )
            .map_err(|err| Broken::Oracle(OracleBroken::Alloc(err)))?;
        }

        if allow_faults && tape.coin("add_local_helper") {
            let desc =
                PeerDescriptor { peer_id: PeerId(4), kind: PeerKind::Local, max_in_flight: 1 };
            let key_id = make_key_id(desc.peer_id);
            let key = make_worker_key(desc.peer_id);
            verifier
                .try_insert_key(key_id, key, &alloc)
                .map_err(|err| Broken::Oracle(OracleBroken::Alloc(err)))?;
            try_push_linear(
                &mut workers,
                SimWorker {
                    desc,
                    behavior: PeerBehavior::Honest,
                    key_id,
                    key,
                    cas: ByteCas::new(),
                    cancelled_slices: UnmanagedVec::new(),
                    disconnected: false,
                    attack_sent: false,
                },
                &alloc,
            )
            .map_err(|err| Broken::Oracle(OracleBroken::Alloc(err)))?;
        }

        let mut seq_counter = 1u64;
        let mut join_idx = 0usize;
        while join_idx < workers.len() {
            let Some(desc) = workers.get(join_idx).map(|w| w.desc) else {
                break;
            };
            let actions = cluster
                .step_planted(0, ClusterEvent::PeerJoined(desc), &*verifier, plant, &alloc)
                .map_err(|err| Broken::Oracle(OracleBroken::Alloc(err)))?;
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
                &alloc,
            )
            .map_err(Broken::Oracle)?;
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
                &alloc,
            )
            .map_err(Broken::Oracle)?;
        }

        // 3. Generate 2 waves of deterministic tasks sharing Merkle blobs from `blob_digests`.
        let kinds = [TaskKind::Heads, TaskKind::Bodies, TaskKind::Bzir01, TaskKind::OptScc];
        let policy = make_digest(77);
        let wave1_count = tape.int_in(2usize..=4usize, "wave1_tasks");
        let wave2_count = tape.int_in(1usize..=3usize, "wave2_tasks");
        let total_tasks = wave1_count + wave2_count;

        let mut wave1_subs = LinearGuard::new(
            UnmanagedVec::<TaskSubmission<'_>>::new(),
            |v: UnmanagedVec<'_, TaskSubmission<'_>>| drop_vec_with(v, &alloc),
        );
        let mut t_idx = 0usize;
        while t_idx < total_tasks {
            let kind_idx = tape.index(kinds.len(), "task_kind");
            let kind = match kinds.get(kind_idx) {
                Some(&k) => k,
                None => TaskKind::Heads,
            };
            let cost = tape.range(100..10_001, "task_cost");
            let req_len = tape.int_in(1usize..=blob_digests.len().min(3), "req_blob_count");
            let mut req_blobs = UnmanagedVec::with_capacity_in(&alloc, req_len);
            let mut r_i = 0usize;
            while r_i < req_len {
                let pick = tape.index(blob_digests.len(), "req_blob_pick");
                if let Some(&d) = blob_digests.get(pick) {
                    if !req_blobs.as_slice().contains(&d) {
                        req_blobs.push(&alloc, d);
                    }
                }
                r_i += 1;
            }
            let mut root_hasher = blaze_blake3::Hasher::new();
            let idx_u64 = match u64::try_from(t_idx) {
                Ok(v) => v,
                Err(_) => 0,
            };
            root_hasher.update(&idx_u64.to_le_bytes());
            for d in req_blobs.as_slice() {
                root_hasher.update(d);
            }
            let input_root = root_hasher.finalize();
            let spec = make_task_spec(kind, cost, input_root, policy);
            let (expected_bytes, expected_digest) =
                reference_compute(&spec, req_blobs.as_slice(), &coordinator_cas, &alloc);
            let req_blobs = LinearGuard::new(req_blobs, |v| v.free(&alloc));
            let expected_bytes = LinearGuard::new(expected_bytes, |v| v.free(&alloc));

            let sub = TaskSubmission {
                spec,
                required_blobs: vec_from_slice(req_blobs.as_slice(), &alloc),
            };
            if t_idx < wave1_count {
                try_push_linear(&mut wave1_subs, sub, &alloc)
                    .map_err(|err| Broken::Oracle(OracleBroken::Alloc(err)))?;
            } else if let Some(w2) = wave2_subs.as_mut() {
                try_push_linear(w2, sub, &alloc)
                    .map_err(|err| Broken::Oracle(OracleBroken::Alloc(err)))?;
            } else {
                sub.drop_with(&alloc);
            }
            try_push_linear(
                &mut all_refs,
                TaskRecordRef {
                    spec,
                    required_blobs: LinearGuard::dismiss(req_blobs),
                    expected_bytes: LinearGuard::dismiss(expected_bytes),
                    expected_digest,
                },
                &alloc,
            )
            .map_err(|err| Broken::Oracle(OracleBroken::Alloc(err)))?;
            t_idx += 1;
        }

        // Submit Wave 1 at t = 0.
        let wave1_take = LinearGuard::dismiss(wave1_subs);
        let w1_actions = cluster
            .step_planted(0, ClusterEvent::SubmitTasks(wave1_take), &*verifier, plant, &alloc)
            .map_err(|err| Broken::Oracle(OracleBroken::Alloc(err)))?;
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
            &alloc,
        )
        .map_err(Broken::Oracle)?;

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
                    other @ NetMessage::DisconnectPeer { .. } => {
                        let peer_id = match &other {
                            NetMessage::DisconnectPeer { peer_id } => *peer_id,
                            _ => unreachable!(),
                        };
                        other.drop_with(&alloc);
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
                                &alloc,
                            )
                            .map_err(|err| Broken::Oracle(OracleBroken::Alloc(err)))?;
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
                            &alloc,
                        )
                        .map_err(Broken::Oracle)?;
                    }
                    NetMessage::ToWorker { peer_id, wire_bytes } => {
                        let frame_res = decode_frame(wire_bytes.as_slice(), &alloc);
                        wire_bytes.free(&alloc);
                        let frame = frame_res
                            .map_err(|err| Broken::Oracle(OracleBroken::WireDecode(err)))?;
                        let mut worker_opt = None;
                        for w in workers.as_mut_slice() {
                            if w.desc.peer_id == peer_id {
                                worker_opt = Some(w);
                                break;
                            }
                        }
                        let Some(worker) = worker_opt else {
                            frame.drop_with(&alloc);
                            continue;
                        };
                        if worker.disconnected {
                            frame.drop_with(&alloc);
                            continue;
                        }
                        match frame {
                            WireFrame::HaveBlobsOffer(offer) => {
                                if sorted_set_contains(
                                    worker.cancelled_slices.as_slice(),
                                    &offer.slice_id,
                                ) {
                                    offer.drop_with(&alloc);
                                    continue;
                                }
                                let mut missing = UnmanagedVec::new();
                                for &d in offer.digests.as_slice() {
                                    if !worker.cas.contains_key(&d) {
                                        missing.push(&alloc, d);
                                    }
                                }
                                let slice_id = offer.slice_id;
                                offer.drop_with(&alloc);
                                let reply_frame = WireFrame::WantBlobsReply(WantBlobsReply {
                                    slice_id,
                                    missing_digests: missing,
                                });
                                let reply_wire = match encode_frame(&reply_frame, &alloc) {
                                    Ok(w) => {
                                        reply_frame.drop_with(&alloc);
                                        w
                                    }
                                    Err(err) => {
                                        reply_frame.drop_with(&alloc);
                                        return Err(Broken::Oracle(OracleBroken::WireEncode(err)));
                                    }
                                };
                                let lat = tape.range(2..21, "reply_lat");
                                enqueue_net(
                                    &mut queue,
                                    deliver_at_ms.saturating_add(lat),
                                    &mut seq_counter,
                                    NetMessage::ToCoordinator { peer_id, wire_bytes: reply_wire },
                                    &alloc,
                                )
                                .map_err(Broken::Oracle)?;
                            }
                            WireFrame::BlobChunk(chunk) => {
                                // WireFrame::decode already verified BLAKE3(bytes) == digest!
                                worker
                                    .cas
                                    .insert(chunk.digest, chunk.bytes, &alloc)
                                    .map_err(|err| Broken::Oracle(OracleBroken::Alloc(err)))?;
                            }
                            WireFrame::TaskSliceRequest(req) => {
                                if sorted_set_contains(
                                    worker.cancelled_slices.as_slice(),
                                    &req.slice_id,
                                ) {
                                    req.drop_with(&alloc);
                                    continue;
                                }
                                let resp_res =
                                    build_worker_response(worker, &req, all_refs.as_slice(), &alloc);
                                req.drop_with(&alloc);
                                let resp = resp_res.map_err(Broken::Oracle)?;
                                let resp_frame = WireFrame::SignedSliceResponse(resp);
                                let resp_wire = match encode_frame(&resp_frame, &alloc) {
                                    Ok(w) => {
                                        resp_frame.drop_with(&alloc);
                                        w
                                    }
                                    Err(err) => {
                                        resp_frame.drop_with(&alloc);
                                        return Err(Broken::Oracle(OracleBroken::WireEncode(err)));
                                    }
                                };
                                let exec_lat = tape.range(5..31, "exec_lat");
                                enqueue_net(
                                    &mut queue,
                                    deliver_at_ms.saturating_add(exec_lat),
                                    &mut seq_counter,
                                    NetMessage::ToCoordinator { peer_id, wire_bytes: resp_wire },
                                    &alloc,
                                )
                                .map_err(Broken::Oracle)?;
                            }
                            WireFrame::WantBlobsReply(_) | WireFrame::SignedSliceResponse(_) => {
                                frame.drop_with(&alloc);
                            }
                        }
                    }
                    NetMessage::ToCoordinator { peer_id, wire_bytes } => {
                        let frame_res = decode_frame(wire_bytes.as_slice(), &alloc);
                        wire_bytes.free(&alloc);
                        let frame = frame_res
                            .map_err(|err| Broken::Oracle(OracleBroken::WireDecode(err)))?;
                        let actions = cluster
                            .step_planted(
                                deliver_at_ms,
                                ClusterEvent::FrameReceived { peer_id, frame },
                                &*verifier,
                                plant,
                                &alloc,
                            )
                            .map_err(|err| Broken::Oracle(OracleBroken::Alloc(err)))?;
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
                            &alloc,
                        )
                        .map_err(Broken::Oracle)?;
                    }
                }
            }

            // Advance clock tick (drives straggler hedging and deadline enforcement).
            let tick_actions = cluster
                .step_planted(now_ms, ClusterEvent::Tick, &*verifier, plant, &alloc)
                .map_err(|err| Broken::Oracle(OracleBroken::Alloc(err)))?;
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
                &alloc,
            )
            .map_err(Broken::Oracle)?;

            if cluster.outcome() == ClusterOutcome::Completed {
                if !wave2_submitted {
                    wave2_submitted = true;
                    let submit_now = match wave2_subs.take() {
                        Some(guard) => LinearGuard::dismiss(guard),
                        None => UnmanagedVec::new(),
                    };
                    let w2_actions = cluster
                        .step_planted(
                            now_ms,
                            ClusterEvent::SubmitTasks(submit_now),
                            &*verifier,
                            plant,
                            &alloc,
                        )
                        .map_err(|err| Broken::Oracle(OracleBroken::Alloc(err)))?;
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
                        &alloc,
                    )
                    .map_err(Broken::Oracle)?;
                } else {
                    break;
                }
            } else if matches!(cluster.outcome(), ClusterOutcome::Failed(_)) {
                break;
            }
        }

        // 5. Verify all oracle invariants!
        if cluster.outcome() != ClusterOutcome::Completed {
            return Err(Broken::Oracle(OracleBroken::DidNotComplete {
                outcome: cluster.outcome(),
            }));
        }

        for tref in all_refs.as_slice() {
            let Some(actual) = cluster.completed_result(&tref.spec.task_id) else {
                return Err(Broken::Oracle(OracleBroken::MissingResult {
                    task_id: tref.spec.task_id,
                }));
            };
            let recomputed = blaze_blake3::hash(actual.output_bytes.as_slice());
            if actual.output_bytes.as_slice() != tref.expected_bytes.as_slice()
                || actual.output_digest != tref.expected_digest
                || recomputed != tref.expected_digest
            {
                return Err(Broken::Oracle(OracleBroken::OutputMismatch {
                    task_id: tref.spec.task_id,
                }));
            }
        }

        if plant == ClusterPlant::None {
            for worker in workers.as_slice() {
                if worker.behavior != PeerBehavior::Honest && worker.attack_sent {
                    if cluster.peer_state(worker.desc.peer_id) != Some(PeerState::Quarantined) {
                        return Err(Broken::Oracle(OracleBroken::ByzantineNotQuarantined {
                            peer_id: worker.desc.peer_id,
                        }));
                    }
                }
            }
        }

        Ok(())
    })
}

#[test]
fn dst_fault_injection_hedging_dedup_and_byzantine_quarantine() {
    check(Config::cases(128), |tape| run_cluster_dst(tape, ClusterPlant::None, true));
}

#[test]
fn dst_planted_bug_controls_catch_disabled_verification() {
    controls(Config::cases(64), |tape, plant: ClusterPlant| {
        run_cluster_dst(tape, plant, false)
    });
}
