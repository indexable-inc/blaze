//! Pure `#![no_std]` unit tests for `blaze-frost` (`FROST(Ed25519, SHA-512)`, RFC 9591).
//!
//! Verifies scalar/group arithmetic, strict canonical/prime-order point validation, RFC 9591
//! domain separation, 2-of-3 and 3-of-5 Pedersen DKG + trusted-dealer signing verified directly
//! by [`blaze_ed25519::verify`], and adversarial cheater/fault rejection.

use blaze_ed25519::sha512::Sha512;
use blaze_int::Cast;

use crate::dealer::{trusted_dealer_keygen, trusted_dealer_split};
use crate::dkg::{
    self, Round1Package, Round1SecretPackage, Round2Package, Round2Packages, Round2SecretPackage,
};
use crate::group::{BASEPOINT_BYTES, GROUP_ORDER_L, GroupElement, Point, Scalar, lagrange_coefficient};
use crate::hash::{CONTEXT_STRING, h1, h2, h2_challenge, h3, h4_message, h5};
use crate::keys::{KeyPackage, PublicKeyPackage, SigningShare};
use crate::signing::{
    SignatureShare, SigningCommitments, SigningPackage, aggregate, commit, sign,
};
use crate::{FrostError, ParticipantId};

fn pid(raw: u16) -> ParticipantId {
    ParticipantId::new(raw).expect("test participant ID must be non-zero")
}

fn make_seed(tag: u8) -> [u8; 32] {
    let mut seed = [0u8; 32];
    for (idx, byte) in seed.iter_mut().enumerate() {
        *byte = tag.wrapping_mul(31).wrapping_add(Cast::<usize, u8>::truncate(idx));
    }
    seed
}

fn make_entropy(tag: u8, round: u8) -> [u8; 64] {
    let mut entropy = [0u8; 64];
    for (idx, byte) in entropy.iter_mut().enumerate() {
        *byte = tag
            .wrapping_mul(53)
            .wrapping_add(round.wrapping_mul(17))
            .wrapping_add(Cast::<usize, u8>::truncate(idx));
    }
    entropy
}

fn run_dkg<const N: usize>(
    ids: [ParticipantId; N],
    min_signers: u16,
    seed_offset: u8,
) -> ([KeyPackage; N], PublicKeyPackage) {
    let max_signers = Cast::<usize, u16>::narrow_or_stop(N);
    let mut r1_secrets: [Option<Round1SecretPackage>; N] = [const { None }; N];
    let mut r1_pkgs: [Option<Round1Package>; N] = [const { None }; N];

    for (idx, &id) in ids.iter().enumerate() {
        let seed = make_seed(seed_offset.wrapping_add(Cast::<usize, u8>::narrow_or_stop(idx.strict_add(1))));
        let (secret, pkg) = dkg::part1(id, min_signers, max_signers, &seed)
            .expect("honest DKG part1 must succeed");
        r1_secrets[idx] = Some(secret);
        r1_pkgs[idx] = Some(pkg);
    }

    let mut r2_secrets: [Option<Round2SecretPackage>; N] = [const { None }; N];
    let mut r2_outbound: [Option<Round2Packages>; N] = [const { None }; N];

    for i in 0..N {
        let mut peers = [
            r1_pkgs[0].clone().expect("r1 pkg present"),
            r1_pkgs[0].clone().expect("r1 pkg present"),
            r1_pkgs[0].clone().expect("r1 pkg present"),
            r1_pkgs[0].clone().expect("r1 pkg present"),
            r1_pkgs[0].clone().expect("r1 pkg present"),
        ];
        let mut count = 0usize;
        for (j, slot) in r1_pkgs.iter().enumerate() {
            if i != j {
                peers[count] = slot.clone().expect("peer r1 present");
                count = count.strict_add(1);
            }
        }
        let secret = r1_secrets[i].take().expect("r1 secret present");
        let (r2_sec, r2_out) =
            dkg::part2(secret, &peers[..count]).expect("honest DKG part2 must succeed");
        r2_secrets[i] = Some(r2_sec);
        r2_outbound[i] = Some(r2_out);
    }

    let mut key_packages: [Option<KeyPackage>; N] = [const { None }; N];
    let mut group_pubkeys: Option<PublicKeyPackage> = None;

    for i in 0..N {
        let mut peers_r1 = [
            r1_pkgs[0].clone().expect("r1 pkg present"),
            r1_pkgs[0].clone().expect("r1 pkg present"),
            r1_pkgs[0].clone().expect("r1 pkg present"),
            r1_pkgs[0].clone().expect("r1 pkg present"),
            r1_pkgs[0].clone().expect("r1 pkg present"),
        ];
        let mut peer_count = 0usize;
        for (j, slot) in r1_pkgs.iter().enumerate() {
            if i != j {
                peers_r1[peer_count] = slot.clone().expect("peer r1 present");
                peer_count = peer_count.strict_add(1);
            }
        }

        let mut incoming_r2: [Option<Round2Package>; 5] = [const { None }; 5];
        let mut in_count = 0usize;
        for (j, out_slot) in r2_outbound.iter_mut().enumerate() {
            if i != j {
                let pkg = out_slot
                    .as_mut()
                    .expect("outbound present")
                    .take_for_recipient(ids[i])
                    .expect("share for recipient present");
                incoming_r2[in_count] = Some(pkg);
                in_count = in_count.strict_add(1);
            }
        }
        assert_eq!(in_count, N.strict_sub(1));

        // Extract contiguous slice of Round2Packages without cloning secret shares.
        let r2_sec = r2_secrets[i].take().expect("r2 secret present");
        let (kp, pkp) = match in_count {
            2 => {
                let arr = [
                    incoming_r2[0].take().expect("r2[0]"),
                    incoming_r2[1].take().expect("r2[1]"),
                ];
                dkg::part3(r2_sec, &peers_r1[..peer_count], &arr)
                    .expect("honest 3-party DKG part3 must succeed")
            }
            4 => {
                let arr = [
                    incoming_r2[0].take().expect("r2[0]"),
                    incoming_r2[1].take().expect("r2[1]"),
                    incoming_r2[2].take().expect("r2[2]"),
                    incoming_r2[3].take().expect("r2[3]"),
                ];
                dkg::part3(r2_sec, &peers_r1[..peer_count], &arr)
                    .expect("honest 5-party DKG part3 must succeed")
            }
            other => panic!("test helper supports N=3 or N=5, got {other} peers"),
        };

        if let Some(prev) = &group_pubkeys {
            assert_eq!(prev, &pkp, "every DKG participant must derive identical PublicKeyPackage");
        } else {
            group_pubkeys = Some(pkp);
        }
        key_packages[i] = Some(kp);
    }

    let final_kps = key_packages.map(|slot| slot.expect("key package generated"));
    (final_kps, group_pubkeys.expect("group public key package derived"))
}

#[test]
fn scalar_arithmetic_and_inversion_mod_l() {
    // L itself must be rejected as non-canonical; L - 1 must be accepted.
    let mut l_bytes = [0u8; 32];
    for (idx, byte) in l_bytes.iter_mut().enumerate() {
        *byte = Cast::<u64, u8>::truncate(GROUP_ORDER_L[idx / 8] >> (8 * (idx % 8)));
    }
    assert_eq!(Scalar::from_canonical_bytes(&l_bytes), Err(FrostError::InvalidScalarEncoding));

    let mut l_minus_1_bytes = l_bytes;
    l_minus_1_bytes[0] = l_minus_1_bytes[0].strict_sub(1);
    let l_minus_1 =
        Scalar::from_canonical_bytes(&l_minus_1_bytes).expect("L - 1 must be canonical");
    assert_eq!(l_minus_1.add(&Scalar::ONE), Scalar::ZERO);
    assert_eq!(Scalar::ZERO.sub(&Scalar::ONE), l_minus_1);
    assert_eq!(Scalar::ONE.neg(), l_minus_1);
    assert_eq!(Scalar::ZERO.invert(), None);
    assert_eq!(Scalar::ONE.invert(), Some(Scalar::ONE));

    // Wide reduction of L equals 0; wide reduction of L + 7 equals 7.
    let mut wide_l = [0u8; 64];
    wide_l[..32].copy_from_slice(&l_bytes);
    assert_eq!(Scalar::reduce_wide(&wide_l), Scalar::ZERO);

    let mut wide_l_plus_7 = wide_l;
    let (low_byte, carry) = wide_l_plus_7[0].overflowing_add(7);
    wide_l_plus_7[0] = low_byte;
    if carry {
        wide_l_plus_7[1] = wide_l_plus_7[1].wrapping_add(1);
    }
    assert_eq!(Scalar::reduce_wide(&wide_l_plus_7), Scalar::from_u64(7));

    // Constant-time select normalizes arbitrary non-zero choice values to keep canonical invariant.
    assert_eq!(Scalar::ct_select(&Scalar::ONE, &l_minus_1, 0), Scalar::ONE);
    assert_eq!(Scalar::ct_select(&Scalar::ONE, &l_minus_1, 1), l_minus_1);
    assert_eq!(Scalar::ct_select(&Scalar::ONE, &l_minus_1, 2), l_minus_1);
    assert_eq!(Scalar::ct_select(&Scalar::ONE, &l_minus_1, u64::MAX), l_minus_1);

    let a = Scalar::reduce_wide(&make_entropy(3, 1));
    let b = Scalar::reduce_wide(&make_entropy(9, 2));
    assert_eq!(a.add(&b).sub(&b), a);
    let b_inv = b.invert().expect("non-zero scalar must be invertible");
    assert_eq!(b.mul(&b_inv), Scalar::ONE);
    assert_eq!(a.mul(&b).mul(&b_inv), a);
    assert_eq!(Scalar::from_canonical_bytes(&a.to_bytes()), Ok(a));
}

#[test]
fn edwards25519_strict_canonical_and_prime_order_validation() {
    // Basepoint is valid prime-order.
    let base = GroupElement::from_bytes(&BASEPOINT_BYTES).expect("basepoint must decode");
    assert_eq!(base, GroupElement::BASEPOINT);

    // [L]B == IDENTITY.
    let l_minus_1 = Scalar::ZERO.sub(&Scalar::ONE);
    assert!(Point::mul_base(&l_minus_1).add(&Point::BASEPOINT).is_identity());

    // [a]B + [b]B == [a + b]B and [a]([b]B) == [a*b]B.
    let a = Scalar::from_u64(123_456_789);
    let b = Scalar::from_u64(987_654_321);
    let pa = Point::mul_base(&a);
    let pb = Point::mul_base(&b);
    assert!(pa.add(&pb).equals(&Point::mul_base(&a.add(&b))));
    assert!(pb.scalar_mul(&a).equals(&Point::mul_base(&a.mul(&b))));
    assert!(Point::multi_scalar_mul(&[(a, Point::BASEPOINT), (b, Point::BASEPOINT)])
        .equals(&Point::mul_base(&a.add(&b))));

    // Identity (0, 1) rejected.
    let mut identity_bytes = [0u8; 32];
    identity_bytes[0] = 1;
    assert_eq!(GroupElement::from_bytes(&identity_bytes), Err(FrostError::IdentityElement));

    // Negative zero (x = 0, sign bit = 1) rejected as non-canonical.
    let mut neg_zero = identity_bytes;
    neg_zero[31] = 0x80;
    assert_eq!(GroupElement::from_bytes(&neg_zero), Err(FrostError::InvalidPointEncoding));

    // y = p (2^255 - 19) rejected as non-canonical.
    let mut y_eq_p = [0xffu8; 32];
    y_eq_p[0] = 0xed;
    y_eq_p[31] = 0x7f;
    assert_eq!(GroupElement::from_bytes(&y_eq_p), Err(FrostError::InvalidPointEncoding));

    // Order-2 small-order point (0, -1), y = p - 1 rejected.
    let mut order2 = [0xffu8; 32];
    order2[0] = 0xec;
    order2[31] = 0x7f;
    assert_eq!(GroupElement::from_bytes(&order2), Err(FrostError::SmallOrderElement));

    // Order-4 small-order point (sqrt(-1), 0), y = 0 rejected.
    let order4 = [0u8; 32];
    assert_eq!(GroupElement::from_bytes(&order4), Err(FrostError::SmallOrderElement));

    // Mixed-order point B + (0, -1) of order 2L rejected as NonPrimeOrderElement.
    let order2_pt = Point::decode_canonical(&order2).expect("order-2 point is canonical on curve");
    let mixed = Point::BASEPOINT.add(&order2_pt);
    assert_eq!(GroupElement::from_bytes(&mixed.encode()), Err(FrostError::NonPrimeOrderElement));
}

#[test]
fn lagrange_interpolation_and_validation() {
    assert_eq!(ParticipantId::new(0), Err(FrostError::ZeroParticipantId));

    // f(x) = a0 + a1*x + a2*x^2
    let a0 = Scalar::from_u64(0xdead_beef_cafe_babe);
    let a1 = Scalar::from_u64(0x1122_3344_5566_7788);
    let a2 = Scalar::from_u64(0x99aa_bbcc_ddee_ff01);
    let eval = |id: ParticipantId| {
        let x = id.to_scalar();
        a0.add(&a1.mul(&x)).add(&a2.mul(&x).mul(&x))
    };

    let subset = [pid(7), pid(42), pid(65_535)];
    let mut reconstructed = Scalar::ZERO;
    for &id in &subset {
        let lambda = lagrange_coefficient(id, &subset).expect("valid Lagrange coefficient");
        reconstructed = reconstructed.add(&lambda.mul(&eval(id)));
    }
    assert_eq!(reconstructed, a0);

    // Duplicate participant rejected.
    assert_eq!(
        lagrange_coefficient(pid(1), &[pid(1), pid(2), pid(1)]),
        Err(FrostError::DuplicateParticipant(pid(1)))
    );
    // Missing participant rejected.
    assert_eq!(
        lagrange_coefficient(pid(3), &[pid(1), pid(2)]),
        Err(FrostError::UnknownParticipant(pid(3)))
    );
}

#[test]
fn rfc9591_appendix_e1_ed25519() {
    let pk = GroupElement::from_bytes(
        b"\x15\xd2\x1c\xcd\x7e\xe4\x29\x59\x56\x2f\xc8\xaa\x63\x22\x4c\x88\
          \x51\xfb\x3e\xc8\x5a\x3f\xaf\x66\x04\x0d\x38\x0f\xb9\x73\x86\x73",
    ).expect("group key");
    let shares = [
        b"\x92\x9d\xcc\x59\x04\x07\xaa\xe7\xd3\x88\x76\x1c\xdd\xb0\xc0\xdb\
          \x6f\x56\x27\xae\xa8\xe2\x17\xf4\xa0\x33\xf2\xec\x83\xd9\x35\x09",
        b"\xa9\x1e\x66\xe0\x12\xe4\x36\x4a\xc9\xaa\xa4\x05\xfc\xaf\xd3\x70\
          \x40\x2d\x98\x59\xf7\xb6\x68\x5c\x07\xee\xd7\x6b\xf4\x09\xe8\x0d",
        b"\xd3\xcb\x09\x0a\x07\x5e\xb1\x54\xe8\x2f\xdb\x4b\x3c\xb5\x07\xf1\
          \x10\x04\x09\x05\x46\x8b\xb9\xc4\x6d\xa8\xbd\xea\x64\x3a\x9a\x02",
    ];
    let [p1, p2, p3] = [1u16, 2, 3].map(|id| {
        let share = SigningShare::from_bytes(shares[usize::from(id.strict_sub(1))]).expect("share");
        KeyPackage::new(pid(id), share, pk, 2, 3).expect("key package")
    });
    let roster = [&p1, &p2, &p3].map(|key| crate::VerifyingShareEntry {
        identifier: key.identifier(),
        verifying_share: key.verifying_share(),
    });
    let public = PublicKeyPackage::new(pk, &roster, 2).expect("public package");
    let (n1, c1) = commit(
        &p1,
        b"\x0f\xd2\xe3\x9e\x11\x1c\xdc\x26\x6f\x6c\x0f\x4d\x0f\xd4\x5c\x94\
          \x77\x61\xf1\xf5\xd3\xcb\x58\x3d\xfc\xb9\xbb\xaf\x8d\x4c\x9f\xec\
          \x69\xcd\x85\xf6\x31\xd5\xf7\xf2\x72\x1e\xd5\xe4\x05\x19\xb1\x36\
          \x6f\x34\x0a\x87\xc2\xf6\x85\x63\x63\xdb\xdc\xda\x34\x8a\x75\x01",
    ).expect("P1 commitments");
    let (n3, c3) = commit(
        &p3,
        b"\x86\xd6\x4a\x26\x00\x59\xe4\x95\xd0\xfb\x4f\xcc\x17\xea\x3d\xa7\
          \x45\x23\x91\xba\xa4\x94\xd4\xb0\x03\x21\x09\x8e\xd2\xa0\x06\x2f\
          \x13\xe6\xb2\x5a\xfb\x2e\xba\x51\x71\x6a\x9a\x7d\x44\x13\x0c\x0d\
          \xba\xe0\x00\x4a\x9e\xf8\xd7\xb5\x55\x0c\x8a\x0e\x07\xc6\x17\x75",
    ).expect("P3 commitments");
    let package = SigningPackage::new(&[c3, c1], b"test").expect("sorted commitments");
    let s1 = sign(n1, &p1, &package).expect("P1");
    let s3 = sign(n3, &p3, &package).expect("P3");
    assert_eq!(
        aggregate(&package, &[s3, s1], &public).expect("aggregate"),
        *b"\x36\x28\x26\x29\xc3\x83\xbb\x82\x0a\x88\xb7\x1c\xae\x93\x7d\x41\
          \xf2\xf2\xad\xfc\xc3\xd0\x2e\x55\x50\x7e\x2f\xb9\xe2\xdd\x3c\xbe\
          \xbd\x9d\x2b\x08\x44\xe4\x9a\xe0\xf3\xfa\x93\x51\x61\xe1\x41\x9a\
          \xab\x7b\x47\xd2\x1a\x37\xeb\xea\xe1\xf1\x7d\x49\x87\xb3\x16\x0b"
    );
}

#[test]
fn rfc9591_hash_domain_separation_and_rfc8032_h2_match() {
    assert_eq!(CONTEXT_STRING, b"FROST-ED25519-SHA512-v1");

    let msg = b"blaze-frost-domain-separation";
    assert_ne!(h1(msg), h2(msg));
    assert_ne!(h1(msg), h3(msg));
    assert_ne!(h2(msg), h3(msg));
    assert_ne!(h4_message(msg), h5(msg));

    // Verify exact RFC 9591 Section 6.1 domain prefixes independently via raw SHA-512.
    let mut raw_h1 = Sha512::new();
    raw_h1.update(b"FROST-ED25519-SHA512-v1rho");
    raw_h1.update(msg);
    assert_eq!(h1(msg), Scalar::reduce_wide(&raw_h1.finalize()));

    let mut raw_h3 = Sha512::new();
    raw_h3.update(b"FROST-ED25519-SHA512-v1nonce");
    raw_h3.update(msg);
    assert_eq!(h3(msg), Scalar::reduce_wide(&raw_h3.finalize()));

    let mut raw_h4 = Sha512::new();
    raw_h4.update(b"FROST-ED25519-SHA512-v1msg");
    raw_h4.update(msg);
    assert_eq!(h4_message(msg), raw_h4.finalize());

    let mut raw_h5 = Sha512::new();
    raw_h5.update(b"FROST-ED25519-SHA512-v1com");
    raw_h5.update(msg);
    assert_eq!(h5(msg), raw_h5.finalize());

    // Verify H2(R || PK || msg) matches raw RFC 8032 SHA-512(R || PK || msg) mod L.
    let r = GroupElement::mul_base(&Scalar::from_u64(11)).expect("non-zero scalar");
    let pk = GroupElement::mul_base(&Scalar::from_u64(29)).expect("non-zero scalar");
    let mut raw = Sha512::new();
    raw.update(r.as_bytes());
    raw.update(pk.as_bytes());
    raw.update(msg);
    let expected = Scalar::reduce_wide(&raw.finalize());
    assert_eq!(h2_challenge(&r, &pk, msg), expected);
}

#[test]
fn pedersen_dkg_2_of_3_signs_and_verifies_with_blaze_ed25519() {
    let ids = [pid(1), pid(2), pid(3)];
    let (kps, pubkeys) = run_dkg(ids, 2, 10);
    let msg = b"RFC 9591 FROST(Ed25519, SHA-512) 2-of-3 Pedersen DKG threshold signature";

    // Test every 2-of-3 quorum (including reversed commitment order) plus 3-of-3 quorum.
    let quorums: [&[usize]; 4] = [&[0, 1], &[0, 2], &[2, 1], &[0, 1, 2]];
    for (round, quorum) in (1u8..).zip(quorums) {
        let mut nonces = [const { None }; 3];
        let mut commits = [SigningCommitments {
            identifier: pid(1),
            hiding: GroupElement::BASEPOINT,
            binding: GroupElement::BASEPOINT,
        }; 3];

        for (slot_idx, &member) in quorum.iter().enumerate() {
            let (n, c) = commit(&kps[member], &make_entropy(Cast::<usize, u8>::narrow_or_stop(member.strict_add(1)), round))
                .expect("commit must succeed");
            nonces[slot_idx] = Some(n);
            commits[slot_idx] = c;
        }

        let signing_pkg =
            SigningPackage::new(&commits[..quorum.len()], msg).expect("valid signing package");

        let mut shares = [SignatureShare { identifier: pid(1), share: Scalar::ZERO }; 3];
        for (slot_idx, &member) in quorum.iter().enumerate() {
            let n = nonces[slot_idx].take().expect("nonce present");
            shares[slot_idx] = sign(n, &kps[member], &signing_pkg).expect("sign must succeed");
        }

        let sig =
            aggregate(&signing_pkg, &shares[..quorum.len()], &pubkeys).expect("aggregate succeeds");

        // Direct standard RFC 8032 Ed25519 verification!
        assert_eq!(blaze_ed25519::verify(pubkeys.group_public_key().as_bytes(), msg, &sig), Ok(()));

        // Tampered message must fail standard Ed25519 verification.
        assert_eq!(
            blaze_ed25519::verify(pubkeys.group_public_key().as_bytes(), b"tampered message", &sig),
            Err(blaze_ed25519::Refused::Mismatch)
        );
    }
}

#[test]
fn pedersen_dkg_3_of_5_signs_and_verifies_with_blaze_ed25519() {
    // Non-contiguous participant identifiers verify arbitrary non-zero ParticipantId support.
    let ids = [pid(7), pid(13), pid(42), pid(100), pid(999)];
    let (kps, pubkeys) = run_dkg(ids, 3, 50);
    let msg = b"RFC 9591 FROST 3-of-5 Pedersen DKG with non-contiguous participant IDs";

    let quorums: [&[usize]; 3] = [&[0, 2, 4], &[1, 3, 4], &[4, 2, 0, 1]];
    for (round, quorum) in (10u8..).zip(quorums) {
        let mut nonces = [const { None }; 5];
        let mut commits = [SigningCommitments {
            identifier: pid(1),
            hiding: GroupElement::BASEPOINT,
            binding: GroupElement::BASEPOINT,
        }; 5];

        for (slot_idx, &member) in quorum.iter().enumerate() {
            let (n, c) = commit(&kps[member], &make_entropy(Cast::<usize, u8>::narrow_or_stop(member.strict_add(1)), round))
                .expect("commit must succeed");
            nonces[slot_idx] = Some(n);
            commits[slot_idx] = c;
        }

        let signing_pkg =
            SigningPackage::new(&commits[..quorum.len()], msg).expect("valid signing package");

        let mut shares = [SignatureShare { identifier: pid(1), share: Scalar::ZERO }; 5];
        for (slot_idx, &member) in quorum.iter().enumerate() {
            let n = nonces[slot_idx].take().expect("nonce present");
            shares[slot_idx] = sign(n, &kps[member], &signing_pkg).expect("sign must succeed");
        }

        let sig =
            aggregate(&signing_pkg, &shares[..quorum.len()], &pubkeys).expect("aggregate succeeds");
        assert_eq!(blaze_ed25519::verify(pubkeys.group_public_key().as_bytes(), msg, &sig), Ok(()));
    }
}

#[test]
fn trusted_dealer_keygen_and_split_verify_under_blaze_ed25519() {
    let secret = Scalar::reduce_wide(&make_entropy(77, 3));
    let expected_pk = GroupElement::mul_base(&secret).expect("non-zero secret");
    let split = trusted_dealer_split(&secret, 3, 5, &make_seed(88)).expect("dealer split succeeds");
    assert_eq!(split.public_key_package().group_public_key(), expected_pk);

    let msg = b"trusted dealer split RFC 8032 verification";
    let signers = [pid(1), pid(3), pid(5)];
    let (n1, c1) = commit(split.for_participant(signers[0]).expect("kp1"), &make_entropy(1, 20))
        .expect("commit 1");
    let (n3, c3) = commit(split.for_participant(signers[1]).expect("kp3"), &make_entropy(3, 20))
        .expect("commit 3");
    let (n5, c5) = commit(split.for_participant(signers[2]).expect("kp5"), &make_entropy(5, 20))
        .expect("commit 5");

    let signing_pkg = SigningPackage::new(&[c5, c1, c3], msg).expect("signing package");
    let s1 = sign(n1, split.for_participant(signers[0]).expect("kp1"), &signing_pkg).expect("s1");
    let s3 = sign(n3, split.for_participant(signers[1]).expect("kp3"), &signing_pkg).expect("s3");
    let s5 = sign(n5, split.for_participant(signers[2]).expect("kp5"), &signing_pkg).expect("s5");

    let sig = aggregate(&signing_pkg, &[s3, s5, s1], split.public_key_package())
        .expect("aggregate must succeed");
    assert_eq!(blaze_ed25519::verify(expected_pk.as_bytes(), msg, &sig), Ok(()));

    // Also verify trusted_dealer_keygen end-to-end.
    let dealer = trusted_dealer_keygen(2, 3, &make_seed(99)).expect("dealer keygen succeeds");
    let kp1 = dealer.get(0).expect("kp1");
    let kp2 = dealer.get(1).expect("kp2");
    let (dn1, dc1) = commit(kp1, &make_entropy(11, 1)).expect("dc1");
    let (dn2, dc2) = commit(kp2, &make_entropy(22, 1)).expect("dc2");
    let dpkg = SigningPackage::new(&[dc1, dc2], msg).expect("dpkg");
    let ds1 = sign(dn1, kp1, &dpkg).expect("ds1");
    let ds2 = sign(dn2, kp2, &dpkg).expect("ds2");
    let dsig = aggregate(&dpkg, &[ds1, ds2], dealer.public_key_package()).expect("dsig");
    assert_eq!(
        blaze_ed25519::verify(dealer.public_key_package().group_public_key().as_bytes(), msg, &dsig),
        Ok(())
    );
}

#[test]
fn cheater_detection_and_adversarial_fault_rejection() {
    let dealer = trusted_dealer_keygen(3, 5, &make_seed(123)).expect("3-of-5 dealer");
    let kp1 = dealer.for_participant(pid(1)).expect("kp1");
    let kp2 = dealer.for_participant(pid(2)).expect("kp2");
    let kp3 = dealer.for_participant(pid(3)).expect("kp3");
    let msg = b"cheater blame test";

    // 1. Tampered signature share identifies the exact culprit ParticipantId.
    let (n1, c1) = commit(kp1, &make_entropy(1, 30)).expect("c1");
    assert_eq!(
        SigningPackage::new(&[c1], msg),
        Err(FrostError::InsufficientSigners { required: 2, actual: 1 })
    );
    let (n2, c2) = commit(kp2, &make_entropy(2, 30)).expect("c2");
    let (n3, c3) = commit(kp3, &make_entropy(3, 30)).expect("c3");
    let pkg = SigningPackage::new(&[c1, c2, c3], msg).expect("pkg");
    let s1 = sign(n1, kp1, &pkg).expect("s1");
    let mut s2_tampered = sign(n2, kp2, &pkg).expect("s2");
    let s3 = sign(n3, kp3, &pkg).expect("s3");
    s2_tampered.share = s2_tampered.share.add(&Scalar::ONE);

    assert_eq!(
        aggregate(&pkg, &[s1, s2_tampered, s3], dealer.public_key_package()),
        Err(FrostError::InvalidSignatureShare { culprit: pid(2) })
    );

    // 2. Duplicate participant IDs in SigningPackage rejected.
    assert_eq!(
        SigningPackage::new(&[c1, c2, c1], msg),
        Err(FrostError::DuplicateParticipant(pid(1)))
    );

    // 3. Below-threshold (< t = 3) quorum rejected in both sign and aggregate.
    let (n1_small, c1_small) = commit(kp1, &make_entropy(1, 31)).expect("c1_small");
    let (_, c2_small) = commit(kp2, &make_entropy(2, 31)).expect("c2_small");
    let under_quorum_pkg =
        SigningPackage::new(&[c1_small, c2_small], msg).expect("package of 2 commitments");
    assert_eq!(
        sign(n1_small, kp1, &under_quorum_pkg),
        Err(FrostError::InsufficientSigners { required: 3, actual: 2 })
    );
    assert_eq!(
        aggregate(&under_quorum_pkg, &[s1, s3], dealer.public_key_package()),
        Err(FrostError::InsufficientSigners { required: 3, actual: 2 })
    );

    // 4. Mismatched commitment for signer rejected in sign.
    let (n1_real, _) = commit(kp1, &make_entropy(1, 32)).expect("n1_real");
    let (_, c1_other) = commit(kp1, &make_entropy(1, 33)).expect("c1_other");
    let swapped_pkg = SigningPackage::new(&[c1_other, c2, c3], msg).expect("swapped pkg");
    assert_eq!(sign(n1_real, kp1, &swapped_pkg), Err(FrostError::CommitmentMismatch(pid(1))));

    // 5. Degenerate entropy (identical 32-byte halves) rejected in commit.
    let mut half = [0u8; 32];
    for (idx, byte) in half.iter_mut().enumerate() {
        *byte = Cast::<usize, u8>::truncate(idx.wrapping_mul(7));
    }
    let mut dup_entropy = [0u8; 64];
    dup_entropy[..32].copy_from_slice(&half);
    dup_entropy[32..].copy_from_slice(&half);
    assert_eq!(commit(kp1, &dup_entropy).err(), Some(FrostError::InvalidEntropy));

    // 6. Oversized signing set (> max_signers) rejected in sign; SigningPackage equality is order-independent.
    let small_dealer = trusted_dealer_keygen(2, 2, &make_seed(124)).expect("2-of-2 dealer");
    let skp1 = small_dealer.for_participant(pid(1)).expect("skp1");
    let skp2 = small_dealer.for_participant(pid(2)).expect("skp2");
    let (sn1, sc1) = commit(skp1, &make_entropy(1, 40)).expect("sc1");
    let (_, sc2) = commit(skp2, &make_entropy(2, 40)).expect("sc2");
    assert_eq!(
        SigningPackage::new(&[sc1, sc2], msg).expect("ordered"),
        SigningPackage::new(&[sc2, sc1], msg).expect("reversed")
    );
    let extra_commit = SigningCommitments {
        identifier: pid(3),
        hiding: c3.hiding,
        binding: c3.binding,
    };
    let oversized_pkg = SigningPackage::new(&[sc1, sc2, extra_commit], msg).expect("3 commits");
    assert_eq!(
        sign(sn1, skp1, &oversized_pkg),
        Err(FrostError::TooManyParticipants { max: 2, actual: 3 })
    );
}

#[test]
fn dkg_rejects_cancelled_polynomial_before_releasing_shares() {
    let (secret, own) = dkg::part1(pid(1), 2, 2, &make_seed(1)).expect("own round 1");
    let (_, mut peer) = dkg::part1(pid(2), 2, 2, &make_seed(2)).expect("peer round 1");
    let opposite = own.commitment.as_slice()[1].to_point().neg();
    peer.commitment = crate::VerifiableSecretSharingCommitment::new(&[
        peer.commitment.group_public_key(),
        GroupElement::from_point(&opposite).expect("nonzero opposite"),
    ]).expect("two commitments");
    assert_eq!(dkg::part2(secret, &[peer]).err(), Some(FrostError::IdentityElement));
}

#[test]
fn dkg_rejects_bad_pok_bad_vss_and_transcript_mismatch() {
    let (s1_bad_test, _) = dkg::part1(pid(1), 2, 3, &make_seed(1)).expect("p1 r1 for pok test");
    let (s1, r1) = dkg::part1(pid(1), 2, 3, &make_seed(1)).expect("p1 r1");
    let (s2, mut r2_bad_pok) = dkg::part1(pid(2), 2, 3, &make_seed(2)).expect("p2 r1");
    let (s3, r3) = dkg::part1(pid(3), 2, 3, &make_seed(3)).expect("p3 r1");

    // Tamper participant 2's Schnorr proof-of-knowledge response z.
    let r2_good = r2_bad_pok.clone();
    r2_bad_pok.proof_of_knowledge.z = r2_bad_pok.proof_of_knowledge.z.add(&Scalar::ONE);
    assert_eq!(
        dkg::part2(s1_bad_test, &[r2_bad_pok, r3.clone()]).err(),
        Some(FrostError::InvalidProofOfKnowledge { culprit: pid(2) })
    );

    // Honest Round 2 for participants 1, 2, 3, then tamper participant 2's VSS share sent to 1.
    let (r2s1, _) = dkg::part2(s1, &[r2_good.clone(), r3.clone()]).expect("p1 r2");
    let (_, mut out2) = dkg::part2(s2, &[r1.clone(), r3.clone()]).expect("p2 r2");
    let (_, mut out3) = dkg::part2(s3, &[r1, r2_good.clone()]).expect("p3 r2");

    let honest_2_to_1 = out2.take_for_recipient(pid(1)).expect("2->1");
    let honest_3_to_1 = out3.take_for_recipient(pid(1)).expect("3->1");
    let bad_scalar = honest_2_to_1.signing_share().as_scalar().add(&Scalar::ONE);
    let bad_share = SigningShare::from_scalar(bad_scalar).expect("non-zero tampered share");
    let tampered_2_to_1 = Round2Package::new(pid(2), pid(1), bad_share);

    assert_eq!(
        dkg::part3(r2s1, &[r2_good.clone(), r3.clone()], &[tampered_2_to_1, honest_3_to_1]).err(),
        Some(FrostError::InvalidVssShare { sender: pid(2), recipient: pid(1) })
    );

    // Replacing a peer's Round 1 package between part2 and part3 fails with TranscriptMismatch.
    let (s1_t, _) = dkg::part1(pid(1), 2, 3, &make_seed(1)).expect("p1 r1 transcript");
    let (r2s1_t, _) = dkg::part2(s1_t, &[r2_good, r3]).expect("p1 r2 transcript");
    let (_, r2_alt) = dkg::part1(pid(2), 2, 3, &make_seed(99)).expect("p2 alt r1");
    let (_, r3_alt) = dkg::part1(pid(3), 2, 3, &make_seed(3)).expect("p3 r1 repeat");
    let dummy_share_2 = Round2Package::new(
        pid(2),
        pid(1),
        SigningShare::from_scalar(Scalar::ONE).expect("non-zero"),
    );
    let dummy_share_3 = Round2Package::new(
        pid(3),
        pid(1),
        SigningShare::from_scalar(Scalar::ONE).expect("non-zero"),
    );
    assert_eq!(
        dkg::part3(r2s1_t, &[r2_alt, r3_alt], &[dummy_share_2, dummy_share_3]).err(),
        Some(FrostError::TranscriptMismatch)
    );
}
