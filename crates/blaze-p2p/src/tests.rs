//! Comprehensive pure `#![no_std]` unit, adversarial, and Deterministic Simulation Tests (DST)
//! for `blaze-p2p`.
//!
//! Zero `std`, zero heap allocation, zero ambient RNG, zero ambient clocks:
//! - GF(256) field axioms and exhaustive 1-erasure / 2-erasure Reed-Solomon recovery
//! - Multi-stripe non-aligned artifact FEC encoding/recovery
//! - Split-block BLAKE3 Bloom filter (0 false negatives, low FPR, out-of-order 4-packet reassembly,
//!   duplicate-fragment immutability, epoch shrink hygiene)
//! - Zero-copy `IXTP01`/`BZP2P1` wire framing (<1200 B MTU proofs + adversarial bounds rejection)
//! - Strict `blaze-ed25519` + `blaze-blake3` trust boundary (all attack classes refused loudly)
//! - Full deterministic lossy multi-peer LAN simulation: 1-RTT Bloom delta sync, 2-packet-per-
//!   stripe loss + packet reordering recovered in 0 retransmissions via GF(256) FEC, speculative
//!   top-2 racing with cancel-before-ACK prioritization halting slow stragglers, Byzantine peer
//!   attacks (tampered bytes, forged Ed25519 signature, cross-namespace smuggling, over-limit
//!   size) 100% rejected without touching `verified_out` while concurrent honest peers complete
//!   cleanly.

#![blaze::sans_io]

use blaze_ed25519::Refused;
use blaze_pqc::ed25519_sign::Ed25519SigningKey;

use crate::bloom::{
    BLOOM_DEFAULT_HASH_K, BLOOM_FRAGMENT_MAX_BYTES, BLOOM_MAX_BYTES, BloomAssembler, BloomError,
    RecordBloom,
};
use crate::fec::{
    FecError, fec_encode_stripe, fec_encode_stripes, fec_recover_contiguous, fec_recover_missing,
    gf_add, gf_div, gf_exp, gf_inv, gf_mul, gf_mul2,
};
use crate::mesh::{
    MAX_SLOT_RECORD_BYTES, MeshConfig, MeshError, OutboundAction, P2pMeshCore, P2pPeerResponder,
    PeerId,
};
use crate::trust::{
    MAX_NAMESPACE_LEN, MAX_STATEMENT_SIGNING_BYTES, SignedRecordStatement, TrustError,
    TrustedNamespacePolicy, encode_signing_message_parts, namespace_hash, verify_record_bytes,
};
use crate::wire::{
    AckNackFrame, AckStatus, BZP2P_MAGIC, CancelReason, CancelTransferFrame, DataSliceFrame,
    FRAME_HEADER_LEN, Frame, IXTP_MAGIC, MAX_SLICE_DATA_BYTES, MAX_UDP_PACKET_BYTES,
    MAX_WANT_BATCH_KEYS, ParitySliceFrame, PeerAnnounceFrame, RecordHaveBloomFrame,
    RecordStatementFrame, RecordWantBatchFrame, WIRE_VERSION, WireError, decode_frame,
    encode_frame,
};

const SIM_SESSION_ID: u32 = 0xB1A2_E001;
const MAX_SIM_WIRE_PACKETS: usize = 48;
const MAX_SIM_BURST_OPS: usize = 24;
const MAX_SIM_PENDING_SENDS: usize = 6;
const MAX_SIM_DELIVERED: usize = 4;
const MAX_SIM_ERRORS: usize = 8;
const MAX_SIM_PEER_ARTIFACTS: usize = 2;

/// Deterministic SplitMix64 PRNG (zero ambient randomness).
#[derive(Clone, Copy)]
struct SplitMix64(u64);

impl SplitMix64 {
    const fn new(seed: u64) -> Self {
        Self(seed)
    }

    fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    fn next_usize(&mut self, bound: usize) -> usize {
        if bound == 0 {
            return 0;
        }
        let b_u64 = u64::try_from(bound).unwrap_or(u64::MAX);
        usize::try_from(self.next_u64() % b_u64).unwrap_or(0)
    }

    fn fill_bytes(&mut self, dst: &mut [u8]) {
        let mut i = 0usize;
        while i < dst.len() {
            let word = self.next_u64().to_le_bytes();
            let take = (dst.len() - i).min(8);
            dst[i..i + take].copy_from_slice(&word[..take]);
            i += take;
        }
    }

    fn shuffle<T>(&mut self, items: &mut [T]) {
        if items.len() <= 1 {
            return;
        }
        for i in (1..items.len()).rev() {
            let j = self.next_usize(i + 1);
            items.swap(i, j);
        }
    }
}

fn make_signed_statement(
    sk: &Ed25519SigningKey,
    namespace: &str,
    payload: &[u8],
) -> SignedRecordStatement {
    let digest = blaze_blake3::hash(payload);
    let byte_len = u64::try_from(payload.len()).expect("payload len fits u64");
    let mut msg = [0u8; MAX_STATEMENT_SIGNING_BYTES];
    let msg_len = encode_signing_message_parts(
        namespace.as_bytes(),
        &digest,
        byte_len,
        sk.public_key(),
        &mut msg,
    )
    .expect("canonical signing message");
    let sig = sk.sign(&msg[..msg_len]);
    SignedRecordStatement::new(namespace.as_bytes(), digest, byte_len, *sk.public_key(), sig)
        .expect("valid signed statement")
}

fn fill_artifact(seed: u64, dst: &mut [u8]) {
    let mut rng = SplitMix64::new(seed);
    rng.fill_bytes(dst);
}

// ---------------------------------------------------------------------------
// 1. GF(256) Field Axioms & 2-Parity Reed-Solomon FEC Tests
// ---------------------------------------------------------------------------

#[test]
fn gf256_field_axioms_and_full_inverse_table() {
    assert_eq!(gf_inv(0), Err(FecError::DivisionByZero));
    assert_eq!(gf_div(42, 0), Err(FecError::DivisionByZero));
    assert_eq!(gf_div(0, 7), Ok(0));

    let mut seen = [false; 256];
    let mut cur = 1u8;
    for power in 0u8..255u8 {
        assert_eq!(gf_exp(power), cur);
        assert!(!seen[usize::from(cur)], "duplicate power at {power}");
        seen[usize::from(cur)] = true;
        cur = gf_mul2(cur);
    }
    assert_eq!(cur, 1);
    assert!(!seen[0]);

    for x in 1u8..=255u8 {
        let inv = gf_inv(x).expect("nonzero element has inverse");
        assert_eq!(gf_mul(x, inv), 1);
        assert_eq!(gf_mul(inv, x), 1);
        assert_eq!(gf_mul(x, 0), 0);
        assert_eq!(gf_mul(0, x), 0);
        assert_eq!(gf_mul(x, 1), x);
        assert_eq!(gf_add(x, x), 0);
        assert_eq!(gf_mul(x, 2), gf_mul2(x));
    }

    let mut rng = SplitMix64::new(0xfeed_face_cafe_babe);
    for _ in 0..256 {
        let [a, b, c, ..] = rng.next_u64().to_le_bytes();
        assert_eq!(gf_mul(a, b), gf_mul(b, a));
        assert_eq!(gf_mul(a, gf_add(b, c)), gf_add(gf_mul(a, b), gf_mul(a, c)));
        if b != 0 {
            let prod = gf_mul(a, b);
            assert_eq!(gf_div(prod, b), Ok(a));
        }
    }
}

#[test]
fn fec_two_parity_recovers_all_single_and_double_erasure_pairs() {
    const SLICE_LEN: usize = 193; // non-power-of-two exercises tail chunks past 64-byte blocks
    let mut rng = SplitMix64::new(0x1234_5678_9abc_def0);

    // Exhaustive recovery over k = 8 via both `fec_recover_missing` and `fec_recover_contiguous`.
    let mut orig = [[0u8; SLICE_LEN]; 8];
    for s in &mut orig {
        rng.fill_bytes(s);
    }
    let orig_refs: [&[u8]; 8] = [
        &orig[0], &orig[1], &orig[2], &orig[3], &orig[4], &orig[5], &orig[6], &orig[7],
    ];
    let mut p = [0u8; SLICE_LEN];
    let mut q = [0u8; SLICE_LEN];
    fec_encode_stripe(&orig_refs, &mut p, &mut q).expect("encode k=8 stripe");

    let full_mask = (1u64 << 8) - 1;

    // 0 missing via `fec_recover_missing`
    {
        let mut work = orig;
        let [s0, s1, s2, s3, s4, s5, s6, s7] = &mut work;
        let mut refs: [&mut [u8]; 8] = [s0, s1, s2, s3, s4, s5, s6, s7];
        assert_eq!(fec_recover_missing(&mut refs, full_mask, Some(&p), Some(&q)), Ok(0));
        assert_eq!(work, orig);
    }

    // Every single erasure via P-only and via Q-only.
    for x in 0..8usize {
        let mask = full_mask & !(1u64 << x);

        let mut via_p = orig;
        via_p[x].fill(0xAA);
        let [s0, s1, s2, s3, s4, s5, s6, s7] = &mut via_p;
        let mut refs_p: [&mut [u8]; 8] = [s0, s1, s2, s3, s4, s5, s6, s7];
        assert_eq!(fec_recover_missing(&mut refs_p, mask, Some(&p), None), Ok(1));
        assert_eq!(via_p, orig);

        let mut via_q = orig;
        via_q[x].fill(0x55);
        let [s0, s1, s2, s3, s4, s5, s6, s7] = &mut via_q;
        let mut refs_q: [&mut [u8]; 8] = [s0, s1, s2, s3, s4, s5, s6, s7];
        assert_eq!(fec_recover_missing(&mut refs_q, mask, None, Some(&q)), Ok(1));
        assert_eq!(via_q, orig);
    }

    // Every pair (x, y) of 2 simultaneous erasures via BOTH APIs.
    let mut flat_orig = [0u8; 8 * SLICE_LEN];
    for (idx, s) in orig.iter().enumerate() {
        flat_orig[idx * SLICE_LEN..(idx + 1) * SLICE_LEN].copy_from_slice(s);
    }
    for x in 0..8usize {
        for y in (x + 1)..8usize {
            let mask = full_mask & !(1u64 << x) & !(1u64 << y);

            let mut via_pq = orig;
            via_pq[x].fill(0xFF);
            via_pq[y].fill(0x00);
            let [s0, s1, s2, s3, s4, s5, s6, s7] = &mut via_pq;
            let mut refs: [&mut [u8]; 8] = [s0, s1, s2, s3, s4, s5, s6, s7];
            assert_eq!(fec_recover_missing(&mut refs, mask, Some(&p), Some(&q)), Ok(2));
            assert_eq!(via_pq, orig);

            let mut flat = flat_orig;
            flat[x * SLICE_LEN..(x + 1) * SLICE_LEN].fill(0xCC);
            flat[y * SLICE_LEN..(y + 1) * SLICE_LEN].fill(0x33);
            assert_eq!(
                fec_recover_contiguous(&mut flat, SLICE_LEN, 8, mask, Some(&p), Some(&q)),
                Ok(2)
            );
            assert_eq!(flat, flat_orig);
        }
    }

    // 3 simultaneous erasures must fail cleanly.
    let mut fail_flat = flat_orig;
    let mask3 = full_mask & !0b111u64;
    assert_eq!(
        fec_recover_contiguous(&mut fail_flat, SLICE_LEN, 8, mask3, Some(&p), Some(&q)),
        Err(FecError::InsufficientSlices { missing: 3, parities_available: 2 })
    );
}

#[test]
fn fec_multi_stripe_non_aligned_payload_roundtrip() {
    const PAYLOAD_LEN: usize = 5_777;
    const SLICE_LEN: usize = 512;
    const STRIPE_K: usize = 4;

    let mut payload = [0u8; PAYLOAD_LEN];
    fill_artifact(0x7777, &mut payload);

    // 5777 / 512 = 12 slices -> 3 stripes of width 4 (last slice virtually zero-padded).
    let mut p0 = [0u8; SLICE_LEN];
    let mut p1 = [0u8; SLICE_LEN];
    let mut p2 = [0u8; SLICE_LEN];
    let mut q0 = [0u8; SLICE_LEN];
    let mut q1 = [0u8; SLICE_LEN];
    let mut q2 = [0u8; SLICE_LEN];
    let mut p_refs: [&mut [u8]; 3] = [&mut p0, &mut p1, &mut p2];
    let mut q_refs: [&mut [u8]; 3] = [&mut q0, &mut q1, &mut q2];

    let num_stripes = fec_encode_stripes(&payload, SLICE_LEN, STRIPE_K, &mut p_refs, &mut q_refs)
        .expect("encode multi-stripe");
    assert_eq!(num_stripes, 3);

    let mut recovered = [0u8; 12 * SLICE_LEN];
    recovered[..PAYLOAD_LEN].copy_from_slice(&payload);

    let p_slices: [&[u8]; 3] = [&p0, &p1, &p2];
    let q_slices: [&[u8]; 3] = [&q0, &q1, &q2];
    let drops = [(0usize, 3usize), (1usize, 2usize), (0usize, 2usize)];
    for (s, &(dx, dy)) in drops.iter().enumerate() {
        let base = s * STRIPE_K * SLICE_LEN;
        let end = base + STRIPE_K * SLICE_LEN;
        recovered[base + dx * SLICE_LEN..base + (dx + 1) * SLICE_LEN].fill(0xEE);
        recovered[base + dy * SLICE_LEN..base + (dy + 1) * SLICE_LEN].fill(0xDD);
        let mask = ((1u64 << STRIPE_K) - 1) & !(1u64 << dx) & !(1u64 << dy);
        assert_eq!(
            fec_recover_contiguous(
                &mut recovered[base..end],
                SLICE_LEN,
                STRIPE_K,
                mask,
                Some(p_slices[s]),
                Some(q_slices[s]),
            ),
            Ok(2)
        );
    }

    assert_eq!(&recovered[..PAYLOAD_LEN], &payload[..]);
}

// ---------------------------------------------------------------------------
// 2. Bloom Filter 1-RTT Delta & Out-of-Order Fragmentation Tests
// ---------------------------------------------------------------------------

#[test]
fn bloom_zero_false_negatives_low_fpr_and_out_of_order_fragment_reassembly() {
    let ns_hash = namespace_hash(b"acme/prod");
    let mut bloom = RecordBloom::new(BLOOM_MAX_BYTES, BLOOM_DEFAULT_HASH_K, 0xA11CE, 7, ns_hash)
        .expect("create 4 KiB Bloom");
    assert_eq!(bloom.fragment_count(), 4);

    let mut sample0 = [0u8; 32];
    let mut sample42 = [0u8; 32];
    for idx in 0u32..1_000u32 {
        let d = blaze_blake3::hash(&idx.to_le_bytes());
        bloom.insert(&d);
        if idx == 0 {
            sample0 = d;
        } else if idx == 42 {
            sample42 = d;
        }
    }
    assert_eq!(bloom.item_count(), 1_000);

    // Zero false negatives.
    for idx in 0u32..1_000u32 {
        let d = blaze_blake3::hash(&idx.to_le_bytes());
        assert!(bloom.contains(&d), "Bloom filter must never have false negatives");
    }

    // Low empirical false positive rate (< 2% across 2,000 disjoint digests).
    let mut false_positives = 0usize;
    for idx in 10_000u32..12_000u32 {
        let d = blaze_blake3::hash(&idx.to_le_bytes());
        if bloom.contains(&d) {
            false_positives += 1;
        }
    }
    assert!(false_positives < 40, "unexpectedly high Bloom FPR: {false_positives}/2000");

    // Out-of-order + idempotent duplicate 4-packet UDP fragment reassembly.
    let mut asm = BloomAssembler::new(ns_hash);
    assert!(!asm.is_complete());
    for &frag_idx in &[3u8, 1u8, 0u8, 1u8] {
        let frag = bloom.fragment(frag_idx).expect("fragment exists");
        assert_eq!(frag.len(), BLOOM_FRAGMENT_MAX_BYTES);
        let ready = asm
            .ingest_fragment(
                bloom.epoch(),
                frag_idx,
                bloom.fragment_count(),
                bloom.hash_k(),
                bloom.byte_len(),
                bloom.item_count(),
                bloom.seed(),
                bloom.namespace_hash(),
                frag,
            )
            .expect("ingest fragment");
        assert!(!ready);
    }

    // Mutating duplicate fragment for the same epoch must be refused!
    let mut tampered_frag = [0u8; BLOOM_FRAGMENT_MAX_BYTES];
    tampered_frag.copy_from_slice(bloom.fragment(1).expect("frag 1"));
    tampered_frag[0] ^= 0xFF;
    assert_eq!(
        asm.ingest_fragment(
            bloom.epoch(),
            1,
            bloom.fragment_count(),
            bloom.hash_k(),
            bloom.byte_len(),
            bloom.item_count(),
            bloom.seed(),
            bloom.namespace_hash(),
            &tampered_frag,
        ),
        Err(BloomError::InconsistentEpochMetadata)
    );

    let ready = asm
        .ingest_fragment(
            bloom.epoch(),
            2,
            bloom.fragment_count(),
            bloom.hash_k(),
            bloom.byte_len(),
            bloom.item_count(),
            bloom.seed(),
            bloom.namespace_hash(),
            bloom.fragment(2).expect("frag 2"),
        )
        .expect("final fragment");
    assert!(ready);
    let rebuilt = asm.bloom().expect("assembled Bloom");
    assert_eq!(rebuilt, &bloom);

    // 1-RTT missing-record delta filtering.
    let wanted = [sample0, sample42, blaze_blake3::hash(b"absent-key-999999")];
    let mut delta_out = [[0u8; 32]; 3];
    let matched = rebuilt.filter_present(&wanted, &mut delta_out);
    assert!(matched >= 2);
    assert_eq!(delta_out[0], sample0);
    assert_eq!(delta_out[1], sample42);

    // Strictly older epoch returns Ok(false).
    assert_eq!(
        asm.ingest_fragment(
            6,
            0,
            4,
            BLOOM_DEFAULT_HASH_K,
            4096,
            1,
            1,
            &ns_hash,
            bloom.fragment(0).expect("frag 0"),
        ),
        Ok(false)
    );

    // Shrinking filter on a newer epoch must zero stale trailing bytes for canonical PartialEq.
    let mut small = RecordBloom::new(1024, BLOOM_DEFAULT_HASH_K, 0x55, 8, ns_hash).expect("1 KiB");
    small.insert(&sample0);
    assert_eq!(
        asm.ingest_fragment(
            8,
            0,
            1,
            small.hash_k(),
            small.byte_len(),
            small.item_count(),
            small.seed(),
            &ns_hash,
            small.fragment(0).expect("small frag 0"),
        ),
        Ok(true)
    );
    assert_eq!(asm.bloom().expect("shrunk bloom"), &small);

    // Wrong namespace fragment refused.
    let bad_ns = namespace_hash(b"evil/other");
    assert_eq!(
        asm.ingest_fragment(
            9,
            0,
            1,
            BLOOM_DEFAULT_HASH_K,
            1024,
            1,
            1,
            &bad_ns,
            small.fragment(0).expect("frag 0"),
        ),
        Err(BloomError::NamespaceMismatch)
    );
}

// ---------------------------------------------------------------------------
// 3. Zero-Copy IXTP01/BZP2P1 Wire Framing & MTU Bounds Tests
// ---------------------------------------------------------------------------

#[test]
fn wire_all_frames_roundtrip_under_1200_mtu_and_adversarial_rejection() {
    let mut pkt = [0u8; MAX_UDP_PACKET_BYTES];
    let ns_hash = namespace_hash(b"team/cache");
    let digest = blaze_blake3::hash(b"artifact-record");
    let max_ns = [b'a'; MAX_NAMESPACE_LEN];
    let max_slice = [0x5Au8; MAX_SLICE_DATA_BYTES];
    let max_bloom_frag = [0xA5u8; BLOOM_FRAGMENT_MAX_BYTES];
    let max_want_digests = [0x3Cu8; MAX_WANT_BATCH_KEYS * 32];

    let frames = [
        Frame::PeerAnnounce(PeerAnnounceFrame {
            peer_id: 99,
            subproto: BZP2P_MAGIC,
            fec_max_k: 8,
            max_slice_bytes: 1024,
            advertised_records: 12_345,
            namespace_hash: ns_hash,
            sent_at_us: 1_000_000,
        }),
        Frame::RecordHaveBloom(RecordHaveBloomFrame {
            peer_id: 99,
            epoch: 3,
            fragment_index: 3,
            fragment_count: 4,
            hash_k: 7,
            total_bloom_bytes: 4096,
            item_count: 2048,
            seed: 0xDEAD_BEEF,
            namespace_hash: ns_hash,
            fragment_bytes: &max_bloom_frag,
        }),
        Frame::RecordWantBatch(RecordWantBatchFrame {
            transfer_id: 77,
            sent_at_us: 2_000_000,
            want_parity: 2,
            count: u8::try_from(MAX_WANT_BATCH_KEYS).expect("32 fits u8"),
            digests_bytes: &max_want_digests,
        }),
        Frame::RecordStatement(RecordStatementFrame {
            transfer_id: 77,
            record_digest: digest,
            byte_len: 8_192,
            publisher_key: [0x11u8; 32],
            ed25519_sig: [0x22u8; 64],
            namespace: &max_ns,
        }),
        Frame::DataSlice(DataSliceFrame {
            transfer_id: 77,
            record_digest: digest,
            stripe_id: 1,
            slice_index: 3,
            stripe_data_slices: 4,
            total_bytes: 8_192,
            slice_len: 1024,
            data: &max_slice,
        }),
        Frame::ParitySlice(ParitySliceFrame {
            transfer_id: 77,
            record_digest: digest,
            stripe_id: 1,
            parity_index: 1,
            stripe_data_slices: 4,
            slice_len: 1024,
            data: &max_slice,
        }),
        Frame::CancelTransfer(CancelTransferFrame {
            transfer_id: 77,
            record_digest: digest,
            reason: CancelReason::CompletedByFasterPeer,
        }),
        Frame::AckNack(AckNackFrame {
            transfer_id: 77,
            record_digest: digest,
            stripe_id: 1,
            echo_sent_at_us: 2_000_000,
            received_mask: 0b1111,
            status: AckStatus::Complete,
        }),
    ];

    for frame in &frames {
        let len = encode_frame(0xCAFE_0001, frame, &mut pkt).expect("encode max frame");
        assert!(len <= MAX_UDP_PACKET_BYTES, "frame exceeded MTU ceiling");
        assert!(len < 1200, "frame must stay strictly under 1200 B MTU");
        let (hdr, decoded) = decode_frame(&pkt[..len]).expect("decode roundtrip");
        assert_eq!(hdr.version, WIRE_VERSION);
        assert_eq!(hdr.session_id, 0xCAFE_0001);
        assert_eq!(hdr.kind, frame.kind());
        assert_eq!(&decoded, frame);
    }

    // Two slices cannot fit into a record only one slice long.
    let responder = P2pPeerResponder::new(9, SIM_SESSION_ID, 4, 16).expect("valid geometry");
    let n = responder.encode_data_slice(1, &digest, &[0; 17], 0, 0, &mut pkt).expect("data");
    let total_offset = FRAME_HEADER_LEN + 8 + 32 + 4 + 2 + 2;
    pkt[total_offset..total_offset + 4].copy_from_slice(&16u32.to_le_bytes());
    assert_eq!(
        decode_frame(&pkt[..n]),
        Err(WireError::InvalidFieldValue { field: "stripe_data_slices", value: 2 })
    );

    // DataSlice with total_bytes == 0 must be refused.
    let zero_total = Frame::DataSlice(DataSliceFrame {
        transfer_id: 1,
        record_digest: digest,
        stripe_id: 0,
        slice_index: 0,
        stripe_data_slices: 1,
        total_bytes: 0,
        slice_len: 16,
        data: &[0u8; 16],
    });
    assert_eq!(
        encode_frame(1, &zero_total, &mut pkt),
        Err(WireError::InvalidFieldValue { field: "total_bytes", value: 0 })
    );

    // Adversarial wire rejections.
    let over_mtu = [0u8; MAX_UDP_PACKET_BYTES + 1];
    assert_eq!(
        decode_frame(&over_mtu),
        Err(WireError::PacketExceedsMtu {
            actual: MAX_UDP_PACKET_BYTES + 1,
            max: MAX_UDP_PACKET_BYTES,
        })
    );
    assert_eq!(decode_frame(&[0u8; FRAME_HEADER_LEN - 1]), Err(WireError::Truncated));

    let cancel_len = encode_frame(
        1,
        &Frame::CancelTransfer(CancelTransferFrame {
            transfer_id: 1,
            record_digest: digest,
            reason: CancelReason::CallerCancelled,
        }),
        &mut pkt,
    )
    .expect("encode cancel");
    assert_eq!(&pkt[0..6], &IXTP_MAGIC);

    let mut scratch = [0u8; 128];
    scratch[..cancel_len].copy_from_slice(&pkt[..cancel_len]);
    scratch[0] ^= 0xFF;
    assert_eq!(decode_frame(&scratch[..cancel_len]), Err(WireError::BadMagic));

    scratch[..cancel_len].copy_from_slice(&pkt[..cancel_len]);
    scratch[6] = 99;
    assert_eq!(decode_frame(&scratch[..cancel_len]), Err(WireError::UnsupportedVersion(99)));

    scratch[..cancel_len].copy_from_slice(&pkt[..cancel_len]);
    scratch[8] = 1;
    assert_eq!(decode_frame(&scratch[..cancel_len]), Err(WireError::NonZeroReserved));

    scratch[..cancel_len].copy_from_slice(&pkt[..cancel_len]);
    scratch[cancel_len] = 0x00;
    assert_eq!(decode_frame(&scratch[..cancel_len + 1]), Err(WireError::TrailingBytes(1)));

    scratch[..cancel_len].copy_from_slice(&pkt[..cancel_len]);
    scratch[cancel_len - 1] = 1;
    assert_eq!(decode_frame(&scratch[..cancel_len]), Err(WireError::NonZeroReserved));
}

// ---------------------------------------------------------------------------
// 4. Cryptographic Trust Boundary Tests
// ---------------------------------------------------------------------------

#[test]
fn namespace_rules_match_across_policy_signing_and_wire() {
    let key = Ed25519SigningKey::from_seed(&[0x11; 32]);
    let mut msg = [0; MAX_STATEMENT_SIGNING_BYTES];
    let mut packet = [0; MAX_UDP_PACKET_BYTES];
    let mut statement = RecordStatementFrame {
        transfer_id: 1,
        record_digest: [0; 32],
        byte_len: 1,
        publisher_key: *key.public_key(),
        ed25519_sig: [0; 64],
        namespace: b"a/bc",
    };
    let len = encode_frame(1, &Frame::RecordStatement(statement), &mut packet)
        .expect("canonical namespace");
    for name in ["/abc", "abc/", "a//b", "a/..", "./ab", "a\\bc", "c:/b", "a/\0b", "a/ b"] {
        assert!(matches!(
            TrustedNamespacePolicy::new(name, &[*key.public_key()], 1),
            Err(TrustError::InvalidNamespace)
        ));
        statement.namespace = name.as_bytes();
        assert_eq!(
            encode_signing_message_parts(name.as_bytes(), &[0; 32], 1, key.public_key(), &mut msg),
            Err(TrustError::InvalidNamespace)
        );
        let mut scratch = [0; MAX_UDP_PACKET_BYTES];
        assert!(encode_frame(1, &Frame::RecordStatement(statement), &mut scratch).is_err());
        packet[len - 4..len].copy_from_slice(name.as_bytes());
        assert!(matches!(decode_frame(&packet[..len]), Err(WireError::InvalidFieldValue { .. })));
    }
}

#[test]
fn trust_boundary_accepts_valid_and_refuses_all_attack_classes() {
    let pub_sk = Ed25519SigningKey::from_seed(&[0x11u8; 32]);
    let rogue_sk = Ed25519SigningKey::from_seed(&[0x22u8; 32]);

    let policy = TrustedNamespacePolicy::new("acme/ci-prod", &[*pub_sk.public_key()], 4_096)
        .expect("valid policy");

    let mut payload = [0u8; 1_500];
    fill_artifact(0x5555, &mut payload);
    let digest = blaze_blake3::hash(&payload);
    let stmt = make_signed_statement(&pub_sk, "acme/ci-prod", &payload);

    // 1. Valid record verifies cleanly.
    let verified =
        verify_record_bytes(&policy, &digest, &stmt, &payload).expect("valid record must pass");
    assert_eq!(verified.bytes(), &payload[..]);
    assert_eq!(verified.digest(), &digest);
    assert_eq!(verified.publisher_key(), pub_sk.public_key());
    assert_eq!(verified.namespace_bytes(), b"acme/ci-prod");

    // 2. Tampered 1-bit payload refused.
    let mut tampered = payload;
    tampered[777] ^= 0x01;
    assert!(matches!(
        verify_record_bytes(&policy, &digest, &stmt, &tampered),
        Err(TrustError::ContentDigestMismatch { .. })
    ));

    // 3. Forged / 1-bit-flipped Ed25519 signature refused with exact blaze-ed25519 reason.
    let mut forged_stmt = stmt.clone();
    forged_stmt.ed25519_sig[63] ^= 0x01;
    assert_eq!(
        verify_record_bytes(&policy, &digest, &forged_stmt, &payload),
        Err(TrustError::InvalidSignature(Refused::Mismatch))
    );

    // 4. Untrusted publisher key refused.
    let rogue_stmt = make_signed_statement(&rogue_sk, "acme/ci-prod", &payload);
    let a = *pub_sk.public_key();
    let b = *rogue_sk.public_key();
    let both = TrustedNamespacePolicy::new("acme/ci-prod", &[a.max(b), a.min(b)], 4096)
        .expect("unsorted keys");
    assert!(verify_record_bytes(&both, &digest, &stmt, &payload).is_ok());
    assert!(verify_record_bytes(&both, &digest, &rogue_stmt, &payload).is_ok());
    assert!(matches!(
        TrustedNamespacePolicy::new("acme/ci-prod", &[a, b, a], 4096),
        Err(TrustError::DuplicatePublisherKey)
    ));
    assert_eq!(
        verify_record_bytes(&policy, &digest, &rogue_stmt, &payload),
        Err(TrustError::UntrustedPublisher)
    );

    // 5. Cross-namespace smuggling refused.
    let cross_ns_stmt = make_signed_statement(&pub_sk, "acme/dev-untrusted", &payload);
    assert_eq!(
        verify_record_bytes(&policy, &digest, &cross_ns_stmt, &payload),
        Err(TrustError::NamespaceMismatch)
    );

    // 6. Over-limit record refused.
    let mut big_payload = [0u8; 5_000];
    fill_artifact(0x6666, &mut big_payload);
    let big_digest = blaze_blake3::hash(&big_payload);
    let big_stmt = make_signed_statement(&pub_sk, "acme/ci-prod", &big_payload);
    assert_eq!(
        verify_record_bytes(&policy, &big_digest, &big_stmt, &big_payload),
        Err(TrustError::ExceedsMaxRecordBytes { declared: 5_000, max: 4_096 })
    );

    // 7. Statement digest substitution refused.
    let other_digest = blaze_blake3::hash(b"different-code-record");
    assert_eq!(
        verify_record_bytes(&policy, &other_digest, &stmt, &payload),
        Err(TrustError::StatementDigestMismatch)
    );

    // 8. Byte length mismatch refused.
    assert_eq!(
        verify_record_bytes(&policy, &digest, &stmt, &payload[..1_400]),
        Err(TrustError::ByteLenMismatch { declared: 1_500, actual: 1_400 })
    );

    // 9. Small-order Ed25519 identity point rejected at policy creation.
    let mut identity_point = [0u8; 32];
    identity_point[0] = 1;
    assert!(matches!(
        TrustedNamespacePolicy::new("acme/ci-prod", &[identity_point], 4_096),
        Err(TrustError::InvalidPublisherKey(Refused::KeySmallOrder))
    ));
}

// ---------------------------------------------------------------------------
// 5. Pure `#![no_std]` Deterministic Multi-Peer Lossy LAN Simulator
// ---------------------------------------------------------------------------

#[derive(Clone, Copy)]
enum PeerBehavior {
    Honest { drop_two_per_stripe: bool, shuffle_packets: bool },
    MaliciousTamperedBytes,
    MaliciousForgedSig,
    MaliciousCrossNamespace,
    MaliciousOversized,
}

#[derive(Clone, Copy)]
enum PacketOp {
    None,
    Statement,
    Data { stripe_id: u32, slice_index: u16 },
    Parity { stripe_id: u32, parity_index: u8 },
}

#[derive(Clone)]
struct SimArtifact {
    digest: [u8; 32],
    len: usize,
    payload: [u8; MAX_SLOT_RECORD_BYTES],
    statement: SignedRecordStatement,
}

impl SimArtifact {
    fn from_seed(seed: u64, len: usize, sk: &Ed25519SigningKey, namespace: &str) -> Self {
        assert!(len > 0 && len <= MAX_SLOT_RECORD_BYTES);
        let mut payload = [0u8; MAX_SLOT_RECORD_BYTES];
        fill_artifact(seed, &mut payload[..len]);
        let digest = blaze_blake3::hash(&payload[..len]);
        let statement = make_signed_statement(sk, namespace, &payload[..len]);
        Self { digest, len, payload, statement }
    }

    fn bytes(&self) -> &[u8] {
        &self.payload[..self.len]
    }
}

struct SimPacket {
    active: bool,
    deliver_at_us: u64,
    from_peer: PeerId,
    to_client: bool,
    to_peer: PeerId,
    len: usize,
    bytes: [u8; MAX_UDP_PACKET_BYTES],
}

impl SimPacket {
    const fn empty() -> Self {
        Self {
            active: false,
            deliver_at_us: 0,
            from_peer: 0,
            to_client: false,
            to_peer: 0,
            len: 0,
            bytes: [0u8; MAX_UDP_PACKET_BYTES],
        }
    }
}

struct SimWire {
    packets: [SimPacket; MAX_SIM_WIRE_PACKETS],
}

impl SimWire {
    fn new() -> Self {
        Self { packets: core::array::from_fn(|_| SimPacket::empty()) }
    }

    fn push(
        &mut self,
        deliver_at_us: u64,
        from_peer: PeerId,
        to_client: bool,
        to_peer: PeerId,
        src: &[u8],
    ) {
        let slot = self
            .packets
            .iter_mut()
            .find(|p| !p.active)
            .expect("sim wire queue capacity exceeded");
        slot.active = true;
        slot.deliver_at_us = deliver_at_us;
        slot.from_peer = from_peer;
        slot.to_client = to_client;
        slot.to_peer = to_peer;
        slot.len = src.len();
        slot.bytes[..src.len()].copy_from_slice(src);
    }

    fn next_time(&self) -> Option<u64> {
        self.packets.iter().filter(|p| p.active).map(|p| p.deliver_at_us).min()
    }
}

struct PendingPeerSend {
    active: bool,
    peer_id: PeerId,
    transfer_id: u64,
    record_digest: [u8; 32],
    art_index: usize,
    next_send_at_us: u64,
    pacing_interval_us: u64,
    ops: [PacketOp; MAX_SIM_BURST_OPS],
    op_count: usize,
    cursor: usize,
}

impl PendingPeerSend {
    const fn empty() -> Self {
        Self {
            active: false,
            peer_id: 0,
            transfer_id: 0,
            record_digest: [0u8; 32],
            art_index: 0,
            next_send_at_us: 0,
            pacing_interval_us: 0,
            ops: [PacketOp::None; MAX_SIM_BURST_OPS],
            op_count: 0,
            cursor: 0,
        }
    }
}

struct SimPeer<'a> {
    responder: P2pPeerResponder,
    one_way_latency_us: u64,
    behavior: PeerBehavior,
    slices_transmitted: usize,
    cancels_received: usize,
    artifacts: &'a [SimArtifact],
    bloom: RecordBloom,
}

impl<'a> SimPeer<'a> {
    fn new(
        peer_id: PeerId,
        one_way_latency_us: u64,
        stripe_k: u16,
        slice_len: u16,
        ns_hash: [u8; 32],
        bloom_seed: u64,
        behavior: PeerBehavior,
        artifacts: &'a [SimArtifact],
    ) -> Self {
        assert!(artifacts.len() <= MAX_SIM_PEER_ARTIFACTS);
        let mut bloom =
            RecordBloom::new(BLOOM_MAX_BYTES, BLOOM_DEFAULT_HASH_K, bloom_seed, 1, ns_hash)
                .expect("peer bloom");
        for art in artifacts {
            bloom.insert(&art.digest);
        }
        Self {
            responder: P2pPeerResponder::new(peer_id, SIM_SESSION_ID, stripe_k, slice_len)
                .expect("valid geometry"),
            one_way_latency_us,
            behavior,
            slices_transmitted: 0,
            cancels_received: 0,
            artifacts,
            bloom,
        }
    }

    fn emit_discovery(
        &self,
        now_us: u64,
        ns_hash: [u8; 32],
        rng: &mut SplitMix64,
        wire: &mut SimWire,
    ) {
        let mut buf = [0u8; MAX_UDP_PACKET_BYTES];
        let ann_len = self
            .responder
            .encode_announce(
                ns_hash,
                u32::try_from(self.artifacts.len()).unwrap_or(0),
                now_us,
                &mut buf,
            )
            .expect("encode announce");
        wire.push(now_us + self.one_way_latency_us, self.responder.peer_id(), true, 0, &buf[..ann_len]);

        let mut order = [0u8, 1u8, 2u8, 3u8];
        let frag_count = usize::from(self.bloom.fragment_count());
        rng.shuffle(&mut order[..frag_count]);
        for (idx, &frag_i) in order[..frag_count].iter().enumerate() {
            let flen = self
                .responder
                .encode_bloom_fragment(&self.bloom, frag_i, &mut buf)
                .expect("encode bloom fragment");
            let jitter = u64::try_from(idx).unwrap_or(0) * 15;
            wire.push(
                now_us + self.one_way_latency_us + 50 + jitter,
                self.responder.peer_id(),
                true,
                0,
                &buf[..flen],
            );
        }
    }

    fn handle_client_packet(
        &mut self,
        packet: &[u8],
        now_us: u64,
        rng: &mut SplitMix64,
        pending: &mut [PendingPeerSend; MAX_SIM_PENDING_SENDS],
    ) {
        let (hdr, frame) = decode_frame(packet).expect("valid client frame");
        if hdr.session_id != self.responder.session_id() {
            return;
        }
        match frame {
            Frame::RecordWantBatch(batch) => {
                let registered = self.responder.register_want_batch(&batch).expect("decoded batch");
                assert!(registered > 0, "responder must have capacity to register want batch");
                for idx in 0..batch.len() {
                    let Some(digest) = batch.digest(idx) else {
                        break;
                    };
                    let Some(art_index) = self.artifacts.iter().position(|a| a.digest == digest)
                    else {
                        continue;
                    };
                    let (ops, op_count) =
                        self.plan_burst_ops(self.artifacts[art_index].len, batch.want_parity, rng);
                    let slot = pending
                        .iter_mut()
                        .find(|s| !s.active)
                        .expect("sim pending send table capacity");
                    slot.active = true;
                    slot.peer_id = self.responder.peer_id();
                    slot.transfer_id = batch.transfer_id;
                    slot.record_digest = digest;
                    slot.art_index = art_index;
                    slot.next_send_at_us = now_us + 20;
                    slot.pacing_interval_us = self.one_way_latency_us.max(100) / 4;
                    slot.ops = ops;
                    slot.op_count = op_count;
                    slot.cursor = 0;
                }
            }
            Frame::CancelTransfer(cancel) => {
                if self.responder.on_cancel(&cancel) {
                    self.cancels_received += 1;
                }
            }
            Frame::PeerAnnounce(_)
            | Frame::RecordHaveBloom(_)
            | Frame::RecordStatement(_)
            | Frame::DataSlice(_)
            | Frame::ParitySlice(_)
            | Frame::AckNack(_) => {}
        }
    }

    fn plan_burst_ops(
        &self,
        payload_len: usize,
        want_parity: u8,
        rng: &mut SplitMix64,
    ) -> ([PacketOp; MAX_SIM_BURST_OPS], usize) {
        let mut ops = [PacketOp::None; MAX_SIM_BURST_OPS];
        let mut count = 0usize;
        ops[count] = PacketOp::Statement;
        count += 1;

        let Some((num_stripes, _)) = self.responder.stripe_geometry(payload_len, 0) else {
            return (ops, count);
        };
        for s in 0..num_stripes {
            let s_u32 = u32::try_from(s).expect("stripe id fits u32");
            let (_, this_k) = self.responder.stripe_geometry(payload_len, s_u32).expect("geom");
            let (drop_a, drop_b) = match self.behavior {
                PeerBehavior::Honest { drop_two_per_stripe: true, .. } if this_k >= 3 => {
                    let k_usize = usize::from(this_k);
                    let a = rng.next_usize(k_usize);
                    let mut b = rng.next_usize(k_usize - 1);
                    if b >= a {
                        b += 1;
                    }
                    (Some(u16::try_from(a).unwrap_or(0)), Some(u16::try_from(b).unwrap_or(1)))
                }
                PeerBehavior::Honest { .. }
                | PeerBehavior::MaliciousTamperedBytes
                | PeerBehavior::MaliciousForgedSig
                | PeerBehavior::MaliciousCrossNamespace
                | PeerBehavior::MaliciousOversized => (None, None),
            };

            for i in 0..this_k {
                if Some(i) == drop_a || Some(i) == drop_b {
                    continue;
                }
                ops[count] = PacketOp::Data { stripe_id: s_u32, slice_index: i };
                count += 1;
            }
            for p_idx in 0..want_parity.min(2) {
                ops[count] = PacketOp::Parity { stripe_id: s_u32, parity_index: p_idx };
                count += 1;
            }
        }

        if matches!(self.behavior, PeerBehavior::Honest { shuffle_packets: true, .. }) {
            rng.shuffle(&mut ops[..count]);
        }
        (ops, count)
    }

    fn encode_op(
        &self,
        transfer_id: u64,
        art_index: usize,
        op: PacketOp,
        pub_sk: &Ed25519SigningKey,
        out: &mut [u8; MAX_UDP_PACKET_BYTES],
    ) -> usize {
        let art = &self.artifacts[art_index];
        match op {
            PacketOp::None => 0,
            PacketOp::Statement => {
                let stmt = match self.behavior {
                    PeerBehavior::Honest { .. } | PeerBehavior::MaliciousTamperedBytes => {
                        art.statement.clone()
                    }
                    PeerBehavior::MaliciousForgedSig => {
                        let mut forged = art.statement.clone();
                        forged.ed25519_sig[0] ^= 0x80;
                        forged
                    }
                    PeerBehavior::MaliciousCrossNamespace => {
                        let mut msg = [0u8; MAX_STATEMENT_SIGNING_BYTES];
                        let byte_len = u64::try_from(art.len).expect("len");
                        let msg_len = encode_signing_message_parts(
                            b"evil-other-namespace",
                            &art.digest,
                            byte_len,
                            pub_sk.public_key(),
                            &mut msg,
                        )
                        .expect("encode cross ns");
                        let sig = pub_sk.sign(&msg[..msg_len]);
                        SignedRecordStatement::new(
                            b"evil-other-namespace",
                            art.digest,
                            byte_len,
                            *pub_sk.public_key(),
                            sig,
                        )
                        .expect("cross ns stmt")
                    }
                    PeerBehavior::MaliciousOversized => {
                        let fake_len = u64::try_from(MAX_SLOT_RECORD_BYTES).expect("u64") + 4096;
                        let mut msg = [0u8; MAX_STATEMENT_SIGNING_BYTES];
                        let msg_len = encode_signing_message_parts(
                            art.statement.namespace_bytes(),
                            &art.digest,
                            fake_len,
                            pub_sk.public_key(),
                            &mut msg,
                        )
                        .expect("encode oversized");
                        let sig = pub_sk.sign(&msg[..msg_len]);
                        SignedRecordStatement::new(
                            art.statement.namespace_bytes(),
                            art.digest,
                            fake_len,
                            *pub_sk.public_key(),
                            sig,
                        )
                        .expect("oversized stmt")
                    }
                };
                self.responder
                    .encode_record_statement(transfer_id, &stmt, out)
                    .expect("encode stmt")
            }
            PacketOp::Data { stripe_id, slice_index } => {
                let mut payload_copy = [0u8; MAX_SLOT_RECORD_BYTES];
                payload_copy[..art.len].copy_from_slice(art.bytes());
                if matches!(self.behavior, PeerBehavior::MaliciousTamperedBytes) {
                    let mid = art.len / 2;
                    payload_copy[mid] ^= 0x40;
                }
                self.responder
                    .encode_data_slice(
                        transfer_id,
                        &art.digest,
                        &payload_copy[..art.len],
                        stripe_id,
                        slice_index,
                        out,
                    )
                    .expect("encode data slice")
            }
            PacketOp::Parity { stripe_id, parity_index } => {
                let mut payload_copy = [0u8; MAX_SLOT_RECORD_BYTES];
                payload_copy[..art.len].copy_from_slice(art.bytes());
                if matches!(self.behavior, PeerBehavior::MaliciousTamperedBytes) {
                    let mid = art.len / 2;
                    payload_copy[mid] ^= 0x40;
                }
                self.responder
                    .encode_parity_slice(
                        transfer_id,
                        &art.digest,
                        &payload_copy[..art.len],
                        stripe_id,
                        parity_index,
                        out,
                    )
                    .expect("encode parity slice")
            }
        }
    }
}

struct DeliveredRecord {
    digest: [u8; 32],
    len: usize,
    peer_id: PeerId,
    fec_recovered_stripes: u32,
    bytes: [u8; MAX_SLOT_RECORD_BYTES],
}

impl DeliveredRecord {
    const fn empty() -> Self {
        Self {
            digest: [0u8; 32],
            len: 0,
            peer_id: 0,
            fec_recovered_stripes: 0,
            bytes: [0u8; MAX_SLOT_RECORD_BYTES],
        }
    }
}

struct SimRunResult {
    delivered: [DeliveredRecord; MAX_SIM_DELIVERED],
    delivered_count: usize,
    errors: [Option<MeshError>; MAX_SIM_ERRORS],
    error_count: usize,
}

impl SimRunResult {
    fn empty() -> Self {
        Self {
            delivered: core::array::from_fn(|_| DeliveredRecord::empty()),
            delivered_count: 0,
            errors: [None; MAX_SIM_ERRORS],
            error_count: 0,
        }
    }
}

fn run_sim_network(
    mesh: &mut P2pMeshCore,
    peers: &mut [SimPeer<'_>],
    pub_sk: &Ed25519SigningKey,
    rng: &mut SplitMix64,
    wire: &mut SimWire,
    pending: &mut [PendingPeerSend; MAX_SIM_PENDING_SENDS],
    start_time_us: u64,
    max_time_us: u64,
    result: &mut SimRunResult,
) {
    result.delivered_count = 0;
    result.error_count = 0;

    let mut now_us = start_time_us;
    let mut out_buf = [0u8; MAX_SLOT_RECORD_BYTES];
    let mut wire_buf = [0u8; MAX_UDP_PACKET_BYTES];

    loop {
        while let Some(action) = mesh.pop_outbound() {
            let to_peer = action.to_peer();
            let len = action.encode(SIM_SESSION_ID, &mut wire_buf).expect("encode outbound action");
            let lat = peers
                .iter()
                .find(|p| p.responder.peer_id() == to_peer)
                .map_or(1_000, |p| p.one_way_latency_us);
            wire.push(now_us + lat, 0, false, to_peer, &wire_buf[..len]);
        }

        let next_wire = wire.next_time();
        let next_send = pending
            .iter()
            .filter(|s| s.active && s.cursor < s.op_count)
            .map(|s| s.next_send_at_us)
            .min();

        let next_time = match (next_wire, next_send) {
            (Some(a), Some(b)) => a.min(b),
            (Some(a), None) => a,
            (None, Some(b)) => b,
            (None, None) => break,
        };
        if next_time > max_time_us {
            break;
        }
        now_us = next_time;

        for send in pending.iter_mut() {
            if !send.active || send.cursor >= send.op_count || send.next_send_at_us > now_us {
                continue;
            }
            if let Some(peer) = peers.iter_mut().find(|p| p.responder.peer_id() == send.peer_id) {
                if peer.responder.is_cancelled(send.transfer_id, &send.record_digest) {
                    send.active = false;
                    peer.responder.finish_send(send.transfer_id, &send.record_digest);
                    continue;
                }
                let op = send.ops[send.cursor];
                send.cursor += 1;
                if send.cursor >= send.op_count {
                    send.active = false;
                    peer.responder.finish_send(send.transfer_id, &send.record_digest);
                }
                send.next_send_at_us = now_us + send.pacing_interval_us;
                let plen =
                    peer.encode_op(send.transfer_id, send.art_index, op, pub_sk, &mut wire_buf);
                peer.slices_transmitted += 1;
                wire.push(
                    now_us + peer.one_way_latency_us,
                    send.peer_id,
                    true,
                    0,
                    &wire_buf[..plen],
                );
            }
        }

        for pkt in &mut wire.packets {
            if !pkt.active || pkt.deliver_at_us > now_us {
                continue;
            }
            pkt.active = false;
            let from_peer = pkt.from_peer;
            let to_client = pkt.to_client;
            let to_peer = pkt.to_peer;
            let plen = pkt.len;
            wire_buf[..plen].copy_from_slice(&pkt.bytes[..plen]);

            if to_client {
                out_buf.fill(0xA7);
                match mesh.on_packet(from_peer, &wire_buf[..plen], now_us, &mut out_buf) {
                    Ok(Some(v)) => {
                        let slot = &mut result.delivered[result.delivered_count];
                        slot.digest = *v.artifact.digest();
                        slot.len = v.artifact.bytes().len();
                        slot.peer_id = v.peer_id;
                        slot.fec_recovered_stripes = v.fec_recovered_stripes;
                        slot.bytes[..slot.len].copy_from_slice(v.artifact.bytes());
                        result.delivered_count += 1;
                    }
                    Ok(None) => {
                        assert!(
                            out_buf.iter().all(|&b| b == 0xA7),
                            "non-completing packet must never modify verified_out"
                        );
                    }
                    Err(err) => {
                        assert!(
                            out_buf.iter().all(|&b| b == 0xA7),
                            "rejected packet must never modify verified_out"
                        );
                        if result.error_count < MAX_SIM_ERRORS {
                            result.errors[result.error_count] = Some(err);
                            result.error_count += 1;
                        }
                    }
                }
            } else if let Some(peer) = peers.iter_mut().find(|p| p.responder.peer_id() == to_peer) {
                peer.handle_client_packet(&wire_buf[..plen], now_us, rng, pending);
            }
        }

        let _tick_actions = mesh.on_tick(now_us).expect("sim tick");
    }
}

#[test]
fn dst_lossy_multi_peer_lan_bloom_fec_race_and_proactive_cancel() {
    let pub_sk = Ed25519SigningKey::from_seed(&[0x42u8; 32]);
    let namespace = "indexable/blaze-lan";
    let ns_hash = namespace_hash(namespace.as_bytes());
    let policy = TrustedNamespacePolicy::new(
        namespace,
        &[*pub_sk.public_key()],
        u64::try_from(MAX_SLOT_RECORD_BYTES).expect("u64"),
    )
    .expect("policy");

    let artifacts = [
        SimArtifact::from_seed(0xAAA1, 7_500, &pub_sk, namespace),
        SimArtifact::from_seed(0xBBB2, 5_900, &pub_sk, namespace),
    ];

    let mut mesh = P2pMeshCore::new(&policy, MeshConfig::lan_default(100, SIM_SESSION_ID));
    let mut rng = SplitMix64::new(0x2026_1210_0001);
    let mut peers = [
        SimPeer::new(
            1,
            1_000,
            4,
            1024,
            ns_hash,
            101,
            PeerBehavior::Honest { drop_two_per_stripe: true, shuffle_packets: true },
            &artifacts,
        ),
        SimPeer::new(
            2,
            30_000,
            4,
            1024,
            ns_hash,
            202,
            PeerBehavior::Honest { drop_two_per_stripe: false, shuffle_packets: false },
            &artifacts,
        ),
    ];

    let mut wire = SimWire::new();
    let mut pending = core::array::from_fn(|_| PendingPeerSend::empty());
    let mut result = SimRunResult::empty();

    for peer in &peers {
        peer.emit_discovery(0, ns_hash, &mut rng, &mut wire);
    }
    run_sim_network(
        &mut mesh,
        &mut peers,
        &pub_sk,
        &mut rng,
        &mut wire,
        &mut pending,
        0,
        200_000,
        &mut result,
    );
    assert_eq!(result.error_count, 0, "discovery phase should have zero errors");
    assert!(mesh.peer_has_bloom(1));
    assert!(mesh.peer_has_bloom(2));

    let absent = blaze_blake3::hash(b"nobody-has-this-code-record");
    let scheduled = mesh
        .request_records(&[artifacts[0].digest, artifacts[1].digest, absent], 100_000)
        .expect("schedule missing records");
    assert_eq!(scheduled, 2);
    assert_eq!(mesh.stats().bloom_hits, 4);
    assert_eq!(mesh.stats().races_started, 2);
    assert_eq!(mesh.stats().want_batches_sent, 2);

    run_sim_network(
        &mut mesh,
        &mut peers,
        &pub_sk,
        &mut rng,
        &mut wire,
        &mut pending,
        100_000,
        500_000,
        &mut result,
    );
    assert_eq!(result.error_count, 0, "honest lossy race must have zero errors");
    assert_eq!(result.delivered_count, 2);

    for rec in &result.delivered[..result.delivered_count] {
        assert_eq!(rec.peer_id, 1, "fast Peer 1 should win the race");
        assert!(rec.fec_recovered_stripes >= 1, "GF(256) FEC must recover dropped packets");
        if rec.digest == artifacts[0].digest {
            assert_eq!(&rec.bytes[..rec.len], artifacts[0].bytes());
        } else if rec.digest == artifacts[1].digest {
            assert_eq!(&rec.bytes[..rec.len], artifacts[1].bytes());
        } else {
            panic!("unexpected digest delivered");
        }
    }

    assert!(mesh.stats().fec_recoveries >= 2);
    assert_eq!(mesh.stats().cancels_sent, 2);
    assert_eq!(
        mesh.stats().verified_bytes,
        u64::try_from(artifacts[0].len + artifacts[1].len).expect("u64")
    );
    assert_eq!(mesh.stats().rejected_untrusted, 0);
    assert_eq!(peers[1].cancels_received, 2, "slow peer must receive CancelTransfer");
    assert!(
        peers[1].slices_transmitted <= 6,
        "proactive cancel must halt slow straggler well before completing either burst (sent {})",
        peers[1].slices_transmitted
    );
}

#[test]
fn dst_byzantine_malicious_peers_rejected_while_honest_racer_completes() {
    let pub_sk = Ed25519SigningKey::from_seed(&[0x42u8; 32]);
    let namespace = "indexable/blaze-lan";
    let ns_hash = namespace_hash(namespace.as_bytes());
    let policy = TrustedNamespacePolicy::new(
        namespace,
        &[*pub_sk.public_key()],
        u64::try_from(MAX_SLOT_RECORD_BYTES).expect("u64"),
    )
    .expect("policy");
    let artifacts = [SimArtifact::from_seed(0xAAA1, 7_500, &pub_sk, namespace)];

    let attacks = [
        (PeerBehavior::MaliciousTamperedBytes, "tampered bytes"),
        (PeerBehavior::MaliciousForgedSig, "forged Ed25519 signature"),
        (PeerBehavior::MaliciousCrossNamespace, "cross-namespace smuggling"),
        (PeerBehavior::MaliciousOversized, "oversized byte_len"),
    ];

    let mut wire = SimWire::new();
    let mut pending = core::array::from_fn(|_| PendingPeerSend::empty());
    let mut result = SimRunResult::empty();

    for (attack_idx, (attack, label)) in attacks.into_iter().enumerate() {
        for p in &mut wire.packets {
            p.active = false;
        }
        for s in &mut pending {
            s.active = false;
        }

        let mut mesh = P2pMeshCore::new(&policy, MeshConfig::lan_default(200, SIM_SESSION_ID));
        let mut rng = SplitMix64::new(0xBAD0_0000 + u64::try_from(attack_idx).unwrap_or(0));
        let mut peers = [
            SimPeer::new(
                10,
                4_000,
                4,
                1024,
                ns_hash,
                301,
                PeerBehavior::Honest { drop_two_per_stripe: true, shuffle_packets: true },
                &artifacts,
            ),
            SimPeer::new(66, 500, 4, 1024, ns_hash, 666, attack, &artifacts),
        ];

        for peer in &peers {
            peer.emit_discovery(0, ns_hash, &mut rng, &mut wire);
        }
        run_sim_network(
            &mut mesh,
            &mut peers,
            &pub_sk,
            &mut rng,
            &mut wire,
            &mut pending,
            0,
            50_000,
            &mut result,
        );
        assert_eq!(result.error_count, 0, "discovery errors for {label}");

        let scheduled = mesh.request_records(&[artifacts[0].digest], 60_000).expect("request");
        assert_eq!(scheduled, 1, "attack scenario {label} should schedule");

        run_sim_network(
            &mut mesh,
            &mut peers,
            &pub_sk,
            &mut rng,
            &mut wire,
            &mut pending,
            60_000,
            300_000,
            &mut result,
        );

        assert_eq!(mesh.stats().rejected_untrusted, 1, "must reject {label}");
        assert!(
            mesh.peer_score(66).expect("malicious peer score").quarantined,
            "malicious peer must be quarantined on {label}"
        );
        assert!(
            result.errors[..result.error_count]
                .iter()
                .any(|e| matches!(e, Some(MeshError::TrustRejected { peer_id: 66, .. }))),
            "must emit TrustRejected for {label}"
        );
        assert_eq!(result.delivered_count, 1, "honest peer must deliver after rejecting {label}");
        let rec = &result.delivered[0];
        assert_eq!(rec.digest, artifacts[0].digest);
        assert_eq!(&rec.bytes[..rec.len], artifacts[0].bytes());
        assert_eq!(rec.peer_id, 10);
        assert!(rec.fec_recovered_stripes >= 1);
    }
}

#[test]
fn dst_straggler_hedging_cancel_before_ack_and_multi_seed_lossy_sweep() {
    let pub_sk = Ed25519SigningKey::from_seed(&[0x99u8; 32]);
    let namespace = "indexable/hedge-sweep";
    let ns_hash = namespace_hash(namespace.as_bytes());
    let policy = TrustedNamespacePolicy::new(
        namespace,
        &[*pub_sk.public_key()],
        u64::try_from(MAX_SLOT_RECORD_BYTES).expect("u64"),
    )
    .expect("policy");

    // 1. Non-eager straggler hedging via `on_tick` + exact cancel-before-ACK verification.
    {
        let art = SimArtifact::from_seed(0xC0DE, 4_096, &pub_sk, namespace);
        let mut cfg = MeshConfig::lan_default(300, SIM_SESSION_ID);
        cfg.eager_race_top2 = false;
        cfg.straggler_hedge_after_us = 5_000;
        let mut mesh = P2pMeshCore::new(&policy, cfg);
        mesh.register_peer(1, 1_000, 4, 0).expect("reg peer 1");
        mesh.register_peer(2, 3_000, 4, 0).expect("reg peer 2");

        let mut bloom = RecordBloom::new(1024, BLOOM_DEFAULT_HASH_K, 77, 1, ns_hash).expect("bloom");
        bloom.insert(&art.digest);
        let r1 = P2pPeerResponder::new(1, SIM_SESSION_ID, 4, 1024).expect("valid geometry");
        let r2 = P2pPeerResponder::new(2, SIM_SESSION_ID, 4, 1024).expect("valid geometry");
        let mut pkt = [0u8; MAX_UDP_PACKET_BYTES];
        let mut scratch = [0u8; MAX_SLOT_RECORD_BYTES];
        let l1 = r1.encode_bloom_fragment(&bloom, 0, &mut pkt).expect("b1");
        assert!(mesh.on_packet(1, &pkt[..l1], 100, &mut scratch).expect("on b1").is_none());
        let l2 = r2.encode_bloom_fragment(&bloom, 0, &mut pkt).expect("b2");
        assert!(mesh.on_packet(2, &pkt[..l2], 100, &mut scratch).expect("on b2").is_none());

        assert_eq!(mesh.request_records(&[art.digest], 1_000).expect("req"), 1);
        assert_eq!(mesh.active_slot_count(), 1);
        let first_action = mesh.pop_outbound().expect("first want");
        assert_eq!(first_action.to_peer(), 1);
        let first_tid = match first_action {
            OutboundAction::SendWantBatch { transfer_id, .. } => transfer_id,
            OutboundAction::SendPeerAnnounce { .. }
            | OutboundAction::SendCancel { .. }
            | OutboundAction::SendAckNack { .. } => panic!("expected SendWantBatch"),
        };
        assert!(mesh.pop_outbound().is_none());

        // Primary Peer 1 stalls; `on_tick` hedges to Peer 2.
        let hedged = mesh.on_tick(10_000).expect("tick hedge");
        assert_eq!(hedged, 1);
        assert_eq!(mesh.active_slot_count(), 2);
        assert_eq!(mesh.stats().races_started, 1);
        let hedge_action = mesh.pop_outbound().expect("hedge want");
        assert_eq!(hedge_action.to_peer(), 2);
        let hedge_tid = match hedge_action {
            OutboundAction::SendWantBatch { transfer_id, .. } => transfer_id,
            OutboundAction::SendPeerAnnounce { .. }
            | OutboundAction::SendCancel { .. }
            | OutboundAction::SendAckNack { .. } => panic!("expected SendWantBatch"),
        };

        // Peer 2 delivers statement + slices 1 & 2 + parities P & Q (dropping slices 0 & 3).
        let slen = r2.encode_record_statement(hedge_tid, &art.statement, &mut pkt).expect("stmt");
        assert!(mesh.on_packet(2, &pkt[..slen], 12_000, &mut scratch).expect("stmt").is_none());
        let d1 = r2.encode_data_slice(hedge_tid, &art.digest, art.bytes(), 0, 1, &mut pkt).expect("d1");
        assert!(mesh.on_packet(2, &pkt[..d1], 12_100, &mut scratch).expect("d1").is_none());
        let d2 = r2.encode_data_slice(hedge_tid, &art.digest, art.bytes(), 0, 2, &mut pkt).expect("d2");
        assert!(mesh.on_packet(2, &pkt[..d2], 12_200, &mut scratch).expect("d2").is_none());
        let p0 = r2.encode_parity_slice(hedge_tid, &art.digest, art.bytes(), 0, 0, &mut pkt).expect("p0");
        assert!(mesh.on_packet(2, &pkt[..p0], 12_300, &mut scratch).expect("p0").is_none());
        let p1 = r2.encode_parity_slice(hedge_tid, &art.digest, art.bytes(), 0, 1, &mut pkt).expect("p1");
        let delivery = mesh
            .on_packet(2, &pkt[..p1], 12_400, &mut scratch)
            .expect("p1 completes via FEC")
            .expect("verified delivery");
        assert_eq!(delivery.peer_id, 2);
        assert_eq!(delivery.fec_recovered_stripes, 1);
        assert_eq!(delivery.artifact.bytes(), art.bytes());

        // First outbound action MUST be CancelTransfer to Peer 1 with exact transfer_id + digest,
        // prioritized ahead of the winning peer's AckNack!
        let first_out = mesh.pop_outbound().expect("cancel must be queued first");
        match first_out {
            OutboundAction::SendCancel { to_peer, frame } => {
                assert_eq!(to_peer, 1);
                assert_eq!(frame.transfer_id, first_tid);
                assert_eq!(frame.record_digest, art.digest);
                assert_eq!(frame.reason, CancelReason::CompletedByFasterPeer);
            }
            OutboundAction::SendPeerAnnounce { .. }
            | OutboundAction::SendWantBatch { .. }
            | OutboundAction::SendAckNack { .. } => {
                panic!("expected CancelTransfer before AckNack")
            }
        }
        let second_out = mesh.pop_outbound().expect("ack queued after cancel");
        match second_out {
            OutboundAction::SendAckNack { to_peer, frame } => {
                assert_eq!(to_peer, 2);
                assert_eq!(frame.transfer_id, hedge_tid);
                assert_eq!(frame.status, AckStatus::Complete);
            }
            OutboundAction::SendPeerAnnounce { .. }
            | OutboundAction::SendWantBatch { .. }
            | OutboundAction::SendCancel { .. } => panic!("expected AckNack after CancelTransfer"),
        }
    }

    // 2. Multi-seed DST sweep: 16 seeds with random 2-packet-per-stripe drops and shuffled UDP
    //    packet arrival order across 2-stripe records.
    let mut wire = SimWire::new();
    let mut pending = core::array::from_fn(|_| PendingPeerSend::empty());
    let mut result = SimRunResult::empty();

    for seed in 1u64..=16u64 {
        for p in &mut wire.packets {
            p.active = false;
        }
        for s in &mut pending {
            s.active = false;
        }
        let mut rng = SplitMix64::new(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15));
        let len = 5_200 + rng.next_usize(2_900);
        let artifacts = [SimArtifact::from_seed(seed * 31, len, &pub_sk, namespace)];

        let mut mesh = P2pMeshCore::new(&policy, MeshConfig::lan_default(400, SIM_SESSION_ID));
        let mut peers = [SimPeer::new(
            7,
            800,
            4,
            1024,
            ns_hash,
            seed + 1000,
            PeerBehavior::Honest { drop_two_per_stripe: true, shuffle_packets: true },
            &artifacts,
        )];

        peers[0].emit_discovery(0, ns_hash, &mut rng, &mut wire);
        run_sim_network(
            &mut mesh,
            &mut peers,
            &pub_sk,
            &mut rng,
            &mut wire,
            &mut pending,
            0,
            50_000,
            &mut result,
        );
        assert_eq!(result.error_count, 0, "seed {seed} discovery errors");
        assert_eq!(mesh.request_records(&[artifacts[0].digest], 60_000).expect("req"), 1);

        run_sim_network(
            &mut mesh,
            &mut peers,
            &pub_sk,
            &mut rng,
            &mut wire,
            &mut pending,
            60_000,
            300_000,
            &mut result,
        );
        assert_eq!(result.error_count, 0, "seed {seed} had unexpected errors");
        assert_eq!(result.delivered_count, 1, "seed {seed} must deliver verified artifact");
        let rec = &result.delivered[0];
        assert_eq!(rec.digest, artifacts[0].digest);
        assert_eq!(&rec.bytes[..rec.len], artifacts[0].bytes());
        assert!(mesh.stats().fec_recoveries >= 1, "seed {seed} must recover dropped slices");
    }
}

#[test]
fn responder_rejects_bad_geometry_and_distinguishes_invalid_batches_from_duplicates() {
    assert!(matches!(
        P2pPeerResponder::new(9, SIM_SESSION_ID, 0, 16),
        Err(WireError::InvalidFieldValue { field: "fec_max_k", value: 0 })
    ));
    assert!(matches!(
        P2pPeerResponder::new(9, SIM_SESSION_ID, 4, 1025),
        Err(WireError::InvalidFieldValue { field: "max_slice_bytes", value: 1025 })
    ));
    let mut peer = P2pPeerResponder::new(9, SIM_SESSION_ID, 4, 16).expect("valid geometry");
    let mut batch = RecordWantBatchFrame {
        transfer_id: 1,
        sent_at_us: 0,
        want_parity: 0,
        count: 2,
        digests_bytes: &[1; 32],
    };
    assert_eq!(
        peer.register_want_batch(&batch),
        Err(WireError::InvalidFieldValue { field: "digests_bytes_len", value: 32 })
    );
    batch.count = 1;
    assert_eq!(peer.register_want_batch(&batch), Ok(1));
    assert_eq!(peer.register_want_batch(&batch), Ok(0));
}

#[test]
fn fec_bad_last_destination_leaves_all_parity_untouched() {
    let mut p0 = [9; 2];
    let mut p1 = [9; 2];
    let mut q0 = [9; 2];
    let mut q1 = [9; 1];
    assert_eq!(
        fec_encode_stripes(&[1, 2, 3], 2, 1, &mut [&mut p0, &mut p1], &mut [&mut q0, &mut q1]),
        Err(FecError::SliceLenMismatch { expected: 2, actual: 1 })
    );
    assert_eq!((p0, p1, q0, q1), ([9; 2], [9; 2], [9; 2], [9; 1]));
}

#[test]
fn mesh_rejects_conflicting_duplicates_early_parity_and_bad_recovered_padding() {
    let key = Ed25519SigningKey::from_seed(&[7; 32]);
    let policy = TrustedNamespacePolicy::new("test", &[*key.public_key()], 4096).expect("policy");
    let payload = [1, 2, 3];
    let stmt = make_signed_statement(&key, "test", &payload);
    let digest = stmt.record_digest;
    let peer = P2pPeerResponder::new(1, SIM_SESSION_ID, 4, 2).expect("valid geometry");
    let wide = P2pPeerResponder::new(1, SIM_SESSION_ID, 4, 1024).expect("valid geometry");
    assert_eq!(peer.stripe_geometry(32, 3), Some((4, 4)));
    assert_eq!(peer.stripe_geometry(33, 0), None);
    assert_eq!(wide.stripe_geometry(MAX_SLOT_RECORD_BYTES, 1), Some((2, 4)));
    assert_eq!(wide.stripe_geometry(MAX_SLOT_RECORD_BYTES + 1, 0), None);
    let mut mesh = P2pMeshCore::new(&policy, MeshConfig::lan_default(9, SIM_SESSION_ID));
    let mut bloom = RecordBloom::new(
        BLOOM_FRAGMENT_MAX_BYTES, BLOOM_DEFAULT_HASH_K, 1, 1, *policy.namespace_hash(),
    ).expect("bloom");
    bloom.insert(&digest);
    let mut pkt = [0; MAX_UDP_PACKET_BYTES];
    let mut out = [0xaa; 3];
    let n = peer.encode_bloom_fragment(&bloom, 0, &mut pkt).expect("bloom frame");
    assert!(matches!(mesh.on_packet(1, &pkt[..n], 0, &mut out), Ok(None)));

    let start = |mesh: &mut P2pMeshCore, now| {
        while mesh.pop_outbound().is_some() {}
        assert_eq!(mesh.request_records(&[digest], now).expect("schedule"), 1);
        let Some(OutboundAction::SendWantBatch { transfer_id, .. }) = mesh.pop_outbound() else {
            panic!("missing want batch");
        };
        transfer_id
    };
    // The second stripe starts at the policy ceiling even before a length arrives.
    let tid = start(&mut mesh, 0);
    let n = wide.encode_parity_slice(tid, &digest, &[0; 4097], 1, 0, &mut pkt).expect("P");
    assert!(matches!(
        mesh.on_packet(1, &pkt[..n], 1, &mut out),
        Err(MeshError::InconsistentTransferMetadata { .. })
    ));
    assert_eq!(mesh.active_slot_count(), 0);
    for (now, parity) in [(1, false), (4, true)] {
        let tid = start(&mut mesh, now);
        let n = if parity {
            peer.encode_parity_slice(tid, &digest, &payload, 0, 0, &mut pkt)
        } else {
            peer.encode_data_slice(tid, &digest, &payload, 0, 0, &mut pkt)
        }
        .expect("slice");
        assert!(matches!(mesh.on_packet(1, &pkt[..n], now + 1, &mut out), Ok(None)));
        pkt[n - 1] ^= 1;
        assert!(matches!(
            mesh.on_packet(1, &pkt[..n], now + 2, &mut out),
            Err(MeshError::InconsistentTransferMetadata { .. })
        ));
        assert_eq!(mesh.active_slot_count(), 0);
    }

    // K=1 is plausible until the signed length requires two slices.
    let tid = start(&mut mesh, 7);
    let n = peer.encode_parity_slice(tid, &digest, &payload[..2], 0, 0, &mut pkt).expect("P");
    assert!(matches!(mesh.on_packet(1, &pkt[..n], 8, &mut out), Ok(None)));
    let n = peer.encode_record_statement(tid, &stmt, &mut pkt).expect("statement");
    assert!(matches!(
        mesh.on_packet(1, &pkt[..n], 9, &mut out),
        Err(MeshError::InconsistentTransferMetadata { .. })
    ));
    assert_eq!(mesh.active_slot_count(), 0);

    // Alter only the reconstructed padding byte, leaving the signed digest intact.
    let tid = start(&mut mesh, 10);
    let n = peer.encode_record_statement(tid, &stmt, &mut pkt).expect("statement");
    assert!(matches!(mesh.on_packet(1, &pkt[..n], 11, &mut out), Ok(None)));
    let n = peer.encode_data_slice(tid, &digest, &payload, 0, 0, &mut pkt).expect("data");
    assert!(matches!(mesh.on_packet(1, &pkt[..n], 12, &mut out), Ok(None)));
    let n = peer.encode_parity_slice(tid, &digest, &payload, 0, 0, &mut pkt).expect("P");
    pkt[n - 1] ^= 1;
    assert!(matches!(
        mesh.on_packet(1, &pkt[..n], 13, &mut out),
        Err(MeshError::InconsistentTransferMetadata { .. })
    ));
    assert_eq!(mesh.active_slot_count(), 0);
    assert!(!mesh.is_completed(&digest));
    assert_eq!(out, [0xaa; 3]);

    // A short destination must not retain a completed leg or block a fresh request.
    let tid = start(&mut mesh, 14);
    let n = peer.encode_record_statement(tid, &stmt, &mut pkt).expect("statement");
    assert!(matches!(mesh.on_packet(1, &pkt[..n], 15, &mut out), Ok(None)));
    let n = peer.encode_data_slice(tid, &digest, &payload, 0, 0, &mut pkt).expect("first");
    assert!(matches!(mesh.on_packet(1, &pkt[..n], 16, &mut out), Ok(None)));
    let n = peer.encode_data_slice(tid, &digest, &payload, 0, 1, &mut pkt).expect("last");
    assert!(matches!(
        mesh.on_packet(1, &pkt[..n], 17, &mut out[..2]),
        Err(MeshError::OutputBufferTooSmall { needed: 3, provided: 2 })
    ));
    assert_eq!(out, [0xaa; 3]);
    assert_eq!(mesh.active_slot_count(), 0);
    assert_eq!(mesh.peer_score(1).expect("peer").inflight_bytes, 0);
    assert_eq!(mesh.request_records(&[digest], 18).expect("retry"), 1);
    assert!(matches!(mesh.on_packet(1, &pkt[..n], 19, &mut out), Ok(None)));
    assert_eq!(out, [0xaa; 3]);
}

#[test]
fn mesh_replaces_quarantined_racer_without_recycling_timed_out_peers() {
    let key = Ed25519SigningKey::from_seed(&[9; 32]);
    let policy = TrustedNamespacePolicy::new("test", &[*key.public_key()], 4096).expect("policy");
    let mut config = MeshConfig::lan_default(99, SIM_SESSION_ID);
    config.transfer_timeout_us = 20_000;
    let mut mesh = P2pMeshCore::new(&policy, config);
    let mut stmt = make_signed_statement(&key, "test", &[1]);
    let digest = stmt.record_digest;
    let mut bloom = RecordBloom::new(
        BLOOM_FRAGMENT_MAX_BYTES, BLOOM_DEFAULT_HASH_K, 1, 1, *policy.namespace_hash(),
    ).expect("bloom");
    bloom.insert(&digest);
    let mut pkt = [0; MAX_UDP_PACKET_BYTES];
    for id in 1..=3 {
        let peer = P2pPeerResponder::new(id, SIM_SESSION_ID, 4, 2).expect("valid geometry");
        let n = peer.encode_bloom_fragment(&bloom, 0, &mut pkt).expect("bloom frame");
        assert!(matches!(mesh.on_packet(id, &pkt[..n], 0, &mut []), Ok(None)));
    }
    assert_eq!(mesh.request_records(&[digest], 1).expect("schedule"), 1);
    let Some(OutboundAction::SendWantBatch { to_peer: 1, transfer_id, .. }) = mesh.pop_outbound() else {
        panic!("missing first want");
    };
    assert!(matches!(mesh.pop_outbound(), Some(OutboundAction::SendWantBatch { to_peer: 2, .. })));
    stmt.ed25519_sig[0] ^= 1;
    let peer = P2pPeerResponder::new(1, SIM_SESSION_ID, 4, 2).expect("valid geometry");
    let n = peer.encode_record_statement(transfer_id, &stmt, &mut pkt).expect("statement");
    assert!(matches!(
        mesh.on_packet(1, &pkt[..n], 2, &mut []),
        Err(MeshError::TrustRejected { peer_id: 1, .. })
    ));
    assert!(matches!(mesh.pop_outbound(), Some(OutboundAction::SendCancel { to_peer: 1, .. })));
    assert_eq!(mesh.on_tick(10_000).expect("before hedge"), 0);
    assert_eq!(mesh.on_tick(10_001).expect("replacement"), 1);
    assert!(matches!(mesh.pop_outbound(), Some(OutboundAction::SendWantBatch { to_peer: 3, .. })));
    assert_eq!(mesh.active_slot_count(), 2);
    // Peer 3 reaches its hedge threshold just as peer 2 expires.
    assert_eq!(mesh.on_tick(20_001).expect("second timeout"), 1);
    assert_eq!(mesh.active_slot_count(), 1);
    assert_eq!(mesh.on_tick(30_001).expect("last timeout"), 1);
    assert_eq!(mesh.active_slot_count(), 0);
}

#[test]
fn mesh_pins_active_peer_and_reserves_timeout_capacity() {
    use crate::mesh::{MAX_OUTBOUND_ACTIONS, MAX_PEERS};

    let key = Ed25519SigningKey::from_seed(&[8; 32]);
    let policy = TrustedNamespacePolicy::new("test", &[*key.public_key()], 4096).expect("policy");
    let mut config = MeshConfig::lan_default(99, SIM_SESSION_ID);
    config.estimated_record_bytes = 0;
    config.transfer_timeout_us = 1;
    let mut mesh = P2pMeshCore::new(&policy, config);
    let peer = P2pPeerResponder::new(1, SIM_SESSION_ID, 4, 2).expect("valid geometry");
    let mut bloom = RecordBloom::new(
        BLOOM_FRAGMENT_MAX_BYTES, BLOOM_DEFAULT_HASH_K, 1, 1, *policy.namespace_hash(),
    ).expect("bloom");
    let digest = [7; 32];
    bloom.insert(&digest);
    let mut pkt = [0; MAX_UDP_PACKET_BYTES];
    let n = peer.encode_bloom_fragment(&bloom, 0, &mut pkt).expect("bloom frame");
    assert!(matches!(mesh.on_packet(1, &pkt[..n], 0, &mut []), Ok(None)));
    assert_eq!(mesh.request_records(&[digest], 1).expect("schedule"), 1);
    for id in 2..=u64::try_from(MAX_PEERS).expect("small table") + 1 {
        mesh.register_peer(id, 100, 4, id).expect("register");
    }
    assert!(mesh.peer_has_bloom(1));
    assert!(mesh.peer_score(2).is_none());
    assert_eq!(mesh.on_tick(100).expect("timeout"), 1);
    // Leave one free action. A new want would strand its own timeout cancel.
    assert!(mesh.pop_outbound().is_some());
    for i in 1..MAX_OUTBOUND_ACTIONS / 2 {
        let now = 100 + u64::try_from(i).expect("small queue");
        assert_eq!(mesh.request_records(&[digest], now).expect("schedule"), 1);
        assert_eq!(mesh.on_tick(now + 1).expect("timeout"), 1);
    }
    assert_eq!(mesh.outbound_len(), MAX_OUTBOUND_ACTIONS - 1);
    assert_eq!(mesh.request_records(&[digest], 200).expect("backpressure"), 0);
    assert_eq!(mesh.active_slot_count(), 0);
}
