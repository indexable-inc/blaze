//! Pure `#![no_std]`, `#![forbid(unsafe_code)]`, zero-allocation deterministic adversarial
//! parser fuzz suite for `crates/blaze-tls/`.
//!
//! Uses a deterministic SplitMix64 PRNG with bit-flip, truncation, length-extension, splice,
//! interesting-boundary, and nesting mutators to hammer every untrusted byte parser in
//! `blaze-tls` across thousands of seeded inputs plus targeted regression seeds:
//! - ASN.1 DER cursor (`DerCursor`) & X.509 v3 parser (`parse_certificate`, `parse_trust_anchor`,
//!   `check_san_matches`, `dns_pattern_matches`, `ServerName::try_from_str`, `verify_server_chain`)
//! - TLS 1.3 record framing (`inspect_record`) & AEAD decryption (`RecordCipher::open_record`)
//! - TLS 1.3 handshake parsers across all phases (`ServerHello`, `HelloRetryRequest`,
//!   `EncryptedExtensions`, `CertificateRequest`, `Certificate`, `CertificateVerify`,
//!   `Finished`, `NewSessionTicket`, `KeyUpdate`) and downgrade sentinels.
//!
//! Asserts zero panics, zero out-of-bounds accesses, and zero infinite loops.

#![blaze::sans_io]

use blaze_pqc::ed25519_sign::Ed25519SigningKey;
use blaze_pqc::x25519::{x25519_checked, x25519_public_key};

use crate::error::{HandshakeError, RecordError, TlsError, X509Error};
use crate::handshake::{
    AlpnList, ClientEntropy, HELLO_RETRY_REQUEST_RANDOM, HandshakeMachine, NamedGroup, Phase,
    SignatureScheme, TLS_VERSION_13, TlsPolicy, u24_bytes, verify_certificate_verify_sig,
};
use crate::key_schedule::{
    Digest, HashAlgorithm, KeySchedule, SecretBytes, TranscriptHash, compute_finished_verify_data,
};
use crate::record::{
    AEAD_TAG_LEN, CipherSuite, ContentType, LEGACY_VERSION_TLS12, MAX_CIPHERTEXT_LEN,
    MAX_PLAINTEXT_LEN, RECORD_HEADER_LEN, RecordCipher, inspect_record, write_plaintext_record,
};
use crate::x509::{
    DerCursor, OwnedPublicKey, RootCertStore, ServerName, check_san_matches, dns_pattern_matches,
    parse_certificate, parse_trust_anchor, verify_server_chain,
};
use crate::{TlsClientConfig, TlsClientConnection, must_ok, must_some};

/// Fixed reference timestamp (`2026-06-01T00:00:00Z`) inside test certificate validity windows.
const TEST_NOW_UNIX_SECS: u64 = 1_780_272_000;

/// RFC 8446 §4.1.3 TLS 1.2 downgrade sentinel placed in the final 8 bytes of `ServerHello.random`.
const DOWNGRADE_TLS12_SENTINEL: [u8; 8] = *b"DOWNGRD\x01";

/// RFC 8446 §4.1.3 TLS 1.1-or-below downgrade sentinel placed in the final 8 bytes of `ServerHello.random`.
const DOWNGRADE_TLS11_SENTINEL: [u8; 8] = *b"DOWNGRD\x00";

// ---------------------------------------------------------------------------
// Deterministic SplitMix64 PRNG & Zero-Alloc Fixed-Buffer Mutator
// ---------------------------------------------------------------------------

struct SplitMix64 {
    state: u64,
}

impl SplitMix64 {
    const fn new(seed: u64) -> Self {
        Self { state: seed }
    }

    fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    fn next_u8(&mut self) -> u8 {
        let [low, ..] = self.next_u64().to_le_bytes();
        low
    }

    fn range(&mut self, bound: usize) -> usize {
        if bound == 0 {
            return 0;
        }
        let bound = must_ok(u64::try_from(bound), "usize bound fits in u64");
        must_ok(usize::try_from(self.next_u64() % bound), "remainder is below the usize bound")
    }

    fn fill_bytes(&mut self, dst: &mut [u8]) {
        for slot in dst.iter_mut() {
            *slot = self.next_u8();
        }
    }
}

/// Fixed-capacity inline byte builder (`#![no_std]`, zero heap allocation).
struct StackBuf<const N: usize> {
    data: [u8; N],
    len: usize,
}

impl<const N: usize> StackBuf<N> {
    const fn new() -> Self {
        Self { data: [0u8; N], len: 0 }
    }

    fn push(&mut self, byte: u8) {
        assert!(self.len < N, "StackBuf overflow");
        self.data[self.len] = byte;
        self.len += 1;
    }

    fn extend(&mut self, src: &[u8]) {
        assert!(self.len + src.len() <= N, "StackBuf overflow");
        self.data[self.len..self.len + src.len()].copy_from_slice(src);
        self.len += src.len();
    }

    fn as_slice(&self) -> &[u8] {
        &self.data[..self.len]
    }
}

/// Interesting protocol/DER boundary bytes that frequently trigger parser edge cases.
const INTERESTING_BYTES: [u8; 20] = [
    0x00, 0x01, 0x02, 0x03, 0x04, 0x16, 0x17, 0x18, 0x30, 0x7F, 0x80, 0x81, 0x82, 0x83, 0x84,
    0x85, 0xA0, 0xA3, 0xFE, 0xFF,
];

/// Applies deterministic adversarial mutations (bit-flips, truncation, length-extension,
/// boundary-byte injection, length-field corruption, and slice splicing) to `buf[..*len]`.
fn mutate_buffer<const N: usize>(rng: &mut SplitMix64, buf: &mut [u8; N], len: &mut usize) {
    let steps = 1 + rng.range(4);
    for _ in 0..steps {
        let op = rng.range(7);
        match op {
            // Single-bit flip
            0 if *len > 0 => {
                let idx = rng.range(*len);
                let bit = 1u8 << rng.range(8);
                buf[idx] ^= bit;
            }
            // Interesting boundary byte overwrite
            1 if *len > 0 => {
                let idx = rng.range(*len);
                buf[idx] = INTERESTING_BYTES[rng.range(INTERESTING_BYTES.len())];
            }
            // Truncation
            2 if *len > 0 => {
                *len = rng.range(*len);
            }
            // Length-extension (append random, zero, or 0xFF tail bytes)
            3 if *len < N => {
                let add = (1 + rng.range(64)).min(N - *len);
                let mode = rng.range(3);
                for slot in &mut buf[*len..*len + add] {
                    *slot = match mode {
                        0 => 0x00,
                        1 => 0xFF,
                        _ => rng.next_u8(),
                    };
                }
                *len += add;
            }
            // Length-header corruption (offsets 0..=6: ASN.1 tag/len, TLS record/handshake hdr)
            4 if *len >= 2 => {
                let idx = rng.range((*len).min(7));
                buf[idx] = INTERESTING_BYTES[rng.range(INTERESTING_BYTES.len())];
                if idx + 1 < *len && (rng.next_u8() & 1) == 0 {
                    buf[idx + 1] = rng.next_u8();
                }
            }
            // Chunk deletion
            5 if *len >= 2 => {
                let start = rng.range(*len);
                let del = (1 + rng.range(24)).min(*len - start);
                buf.copy_within(start + del..*len, start);
                *len -= del;
            }
            // Slice duplication / splice (can produce duplicate extensions or deeper TLVs)
            6 if *len > 0 && *len < N => {
                let start = rng.range(*len);
                let chunk = (1 + rng.range(32)).min(*len - start).min(N - *len);
                let mut tmp = [0u8; 32];
                tmp[..chunk].copy_from_slice(&buf[start..start + chunk]);
                let dst = rng.range(*len + 1);
                buf.copy_within(dst..*len, dst + chunk);
                buf[dst..dst + chunk].copy_from_slice(&tmp[..chunk]);
                *len += chunk;
            }
            // Fallback: seed small random buffer when currently empty
            _ => {
                let new_len = rng.range(N.min(96) + 1);
                rng.fill_bytes(&mut buf[..new_len]);
                *len = new_len;
            }
        }
    }
}

// ---------------------------------------------------------------------------
// Pure `#![no_std]` DER X.509 v3 Ed25519 Certificate Fixture Builder
// ---------------------------------------------------------------------------

fn push_der_tlv<const N: usize>(out: &mut StackBuf<N>, tag: u8, body: &[u8]) {
    out.push(tag);
    if let Ok(len) = u8::try_from(body.len()) {
        if len >= 0x80 {
            out.push(0x81);
        }
        out.push(len);
    } else {
        out.push(0x82);
        let len = must_ok(u16::try_from(body.len()), "DER fixture fits two length bytes");
        out.extend(&len.to_be_bytes());
    }
    out.extend(body);
}

fn build_der_cn<const N: usize>(cn: &[u8]) -> StackBuf<N> {
    let mut attr = StackBuf::<128>::new();
    attr.extend(&[0x06, 0x03, 0x55, 0x04, 0x03]); // commonName OID
    push_der_tlv(&mut attr, 0x0C, cn);
    let mut seq_attr = StackBuf::<160>::new();
    push_der_tlv(&mut seq_attr, 0x30, attr.as_slice());
    let mut set_attr = StackBuf::<192>::new();
    push_der_tlv(&mut set_attr, 0x31, seq_attr.as_slice());
    let mut dn = StackBuf::<N>::new();
    push_der_tlv(&mut dn, 0x30, set_attr.as_slice());
    dn
}

/// Builds a valid DER-encoded X.509 v3 Ed25519 certificate (CA or leaf) into `StackBuf<1024>`.
fn build_ed25519_cert_der(
    subject_key: &Ed25519SigningKey,
    issuer_key: &Ed25519SigningKey,
    serial: u8,
    subject_cn: &[u8],
    issuer_cn: &[u8],
    is_ca: bool,
    dns_san: Option<&[u8]>,
) -> StackBuf<1024> {
    const ED25519_ALG_ID: &[u8] = &[0x30, 0x05, 0x06, 0x03, 0x2b, 0x65, 0x70];

    // Validity: 2025-01-01T00:00:00Z .. 2030-01-01T00:00:00Z
    let mut validity_inner = StackBuf::<64>::new();
    push_der_tlv(&mut validity_inner, 0x17, b"250101000000Z");
    push_der_tlv(&mut validity_inner, 0x17, b"300101000000Z");
    let mut validity = StackBuf::<80>::new();
    push_der_tlv(&mut validity, 0x30, validity_inner.as_slice());

    // SPKI
    let mut pk_bits = StackBuf::<40>::new();
    pk_bits.push(0x00); // 0 unused bits
    pk_bits.extend(subject_key.public_key());
    let mut spki_inner = StackBuf::<80>::new();
    spki_inner.extend(ED25519_ALG_ID);
    push_der_tlv(&mut spki_inner, 0x03, pk_bits.as_slice());
    let mut spki = StackBuf::<96>::new();
    push_der_tlv(&mut spki, 0x30, spki_inner.as_slice());

    // Extensions
    let mut exts = StackBuf::<256>::new();
    if is_ca {
        let mut bc_val = StackBuf::<16>::new();
        push_der_tlv(&mut bc_val, 0x30, &[0x01, 0x01, 0xFF]); // cA = TRUE
        let mut ext_inner = StackBuf::<32>::new();
        ext_inner.extend(&[0x06, 0x03, 0x55, 0x1d, 0x13]); // BasicConstraints
        ext_inner.extend(&[0x01, 0x01, 0xFF]); // critical = TRUE
        push_der_tlv(&mut ext_inner, 0x04, bc_val.as_slice());
        push_der_tlv(&mut exts, 0x30, ext_inner.as_slice());
    }
    if let Some(dns) = dns_san {
        let mut san_items = StackBuf::<128>::new();
        push_der_tlv(&mut san_items, 0x82, dns);
        let mut san_val = StackBuf::<144>::new();
        push_der_tlv(&mut san_val, 0x30, san_items.as_slice());
        let mut ext_inner = StackBuf::<176>::new();
        ext_inner.extend(&[0x06, 0x03, 0x55, 0x1d, 0x11]); // SubjectAltName
        push_der_tlv(&mut ext_inner, 0x04, san_val.as_slice());
        push_der_tlv(&mut exts, 0x30, ext_inner.as_slice());

        // serverAuth EKU
        let mut eku_val = StackBuf::<32>::new();
        push_der_tlv(&mut eku_val, 0x30, &[0x06, 0x08, 0x2b, 0x06, 0x01, 0x05, 0x05, 0x07, 0x03, 0x01]);
        let mut eku_ext = StackBuf::<64>::new();
        eku_ext.extend(&[0x06, 0x03, 0x55, 0x1d, 0x25]); // EKU
        push_der_tlv(&mut eku_ext, 0x04, eku_val.as_slice());
        push_der_tlv(&mut exts, 0x30, eku_ext.as_slice());
    }

    let issuer_dn = build_der_cn::<224>(issuer_cn);
    let subject_dn = build_der_cn::<224>(subject_cn);

    let mut tbs_inner = StackBuf::<768>::new();
    tbs_inner.extend(&[0xA0, 0x03, 0x02, 0x01, 0x02]); // v3
    tbs_inner.extend(&[0x02, 0x01, serial & 0x7F]); // positive serial
    tbs_inner.extend(ED25519_ALG_ID);
    tbs_inner.extend(issuer_dn.as_slice());
    tbs_inner.extend(validity.as_slice());
    tbs_inner.extend(subject_dn.as_slice());
    tbs_inner.extend(spki.as_slice());
    if exts.len != 0 {
        let mut exts_seq = StackBuf::<272>::new();
        push_der_tlv(&mut exts_seq, 0x30, exts.as_slice());
        push_der_tlv(&mut tbs_inner, 0xA3, exts_seq.as_slice());
    }

    let mut tbs = StackBuf::<800>::new();
    push_der_tlv(&mut tbs, 0x30, tbs_inner.as_slice());

    let sig = issuer_key.sign(tbs.as_slice());
    let mut sig_bits = StackBuf::<72>::new();
    sig_bits.push(0x00);
    sig_bits.extend(&sig);

    let mut cert_inner = StackBuf::<960>::new();
    cert_inner.extend(tbs.as_slice());
    cert_inner.extend(ED25519_ALG_ID);
    push_der_tlv(&mut cert_inner, 0x03, sig_bits.as_slice());

    let mut cert = StackBuf::<1024>::new();
    push_der_tlv(&mut cert, 0x30, cert_inner.as_slice());
    cert
}

/// Builds a deeply nested ASN.1 `SEQUENCE` of `depth` layers (`[0x30, len, [0x30, len, ...]]`).
fn build_nested_sequences<const N: usize>(depth: usize, inner: &[u8]) -> StackBuf<N> {
    let mut cur = StackBuf::<N>::new();
    cur.extend(inner);
    for _ in 0..depth {
        let mut next = StackBuf::<N>::new();
        push_der_tlv(&mut next, 0x30, cur.as_slice());
        cur = next;
    }
    cur
}

/// Exercises every `DerCursor` parser method on untrusted bytes, asserting zero panics or loops.
fn exercise_der_cursor_all(bytes: &[u8]) {
    // 1. Drain all top-level TLVs (bounded loop — every valid `read_tlv` consumes >= 2 bytes).
    let mut c = DerCursor::new(bytes);
    let mut steps = 0usize;
    while !c.is_empty() {
        let before = c.remaining().len();
        match c.read_tlv() {
            Ok((_tag, val, _whole)) => {
                assert!(c.remaining().len() < before, "DerCursor::read_tlv made no progress");
                // Also probe one level inside every TLV value.
                let mut inner = DerCursor::new(val);
                let _peek = inner.peek_tag();
                if inner.read_sequence().is_err() {
                    // Expected on non-SEQUENCE values.
                }
            }
            Err(_) => break,
        }
        steps += 1;
        assert!(steps <= bytes.len() + 1, "DerCursor loop exceeded input bound");
    }

    // 2. Direct single-element typed readers.
    let mut c_seq = DerCursor::new(bytes);
    let _seq_ok = c_seq.read_sequence().is_ok();
    let mut c_oid = DerCursor::new(bytes);
    let _oid_ok = c_oid.read_oid().is_ok();
    let mut c_oct = DerCursor::new(bytes);
    let _oct_ok = c_oct.read_octet_string().is_ok();
    let mut c_bs0 = DerCursor::new(bytes);
    let _bs0_ok = c_bs0.read_bit_string_zero_unused().is_ok();
    let mut c_bsr = DerCursor::new(bytes);
    let _bsr_ok = c_bsr.read_bit_string_raw().is_ok();
    let mut c_bool = DerCursor::new(bytes);
    let _bool_ok = c_bool.read_bool().is_ok();
    let mut c_u8 = DerCursor::new(bytes);
    let _u8_ok = c_u8.read_small_uint_u8().is_ok();
    let mut c_int = DerCursor::new(bytes);
    let _int_ok = c_int.read_integer().is_ok();
    let mut c_null = DerCursor::new(bytes);
    let _null_ok = c_null.read_optional_null_and_end().is_ok();
}

// ---------------------------------------------------------------------------
// 1. X.509 DER & ASN.1 Adversarial Regression Seeds + Mutational Fuzzer
// ---------------------------------------------------------------------------

#[test]
fn fuzz_der_cursor_and_x509_regression_seeds() {
    // Indefinite length, non-canonical long lengths, >4 length octets, 4 GiB claimed length.
    let bad_der_lengths: &[&[u8]] = &[
        &[],
        &[0x30],
        &[0x30, 0x80, 0x00, 0x00],
        &[0x30, 0x81, 0x00],
        &[0x30, 0x81, 0x7F],
        &[0x30, 0x82, 0x00, 0x80],
        &[0x30, 0x85, 0x01, 0x00, 0x00, 0x00, 0x01],
        &[0x30, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF],
        &[0x30, 0x84, 0xFF, 0xFF, 0xFF, 0xFF],
        &[0x30, 0x02, 0x05],
    ];
    for &seed in bad_der_lengths {
        exercise_der_cursor_all(seed);
        assert!(parse_certificate(seed).is_err(), "malformed DER length must fail");
        assert!(parse_trust_anchor(seed).is_err(), "malformed trust anchor must fail");
    }

    // Overlong & negative INTEGER encodings.
    let bad_integers: &[&[u8]] = &[
        &[0x02, 0x00],
        &[0x02, 0x02, 0x00, 0x00],
        &[0x02, 0x02, 0x00, 0x7F],
        &[0x02, 0x02, 0xFF, 0x80],
        &[0x02, 0x02, 0xFF, 0xFF],
    ];
    for &seed in bad_integers {
        let mut c = DerCursor::new(seed);
        assert!(matches!(c.read_integer(), Err(X509Error::InvalidDerLength)));
    }
    for &neg in &[&[0x02, 0x01, 0x80][..], &[0x02, 0x01, 0xFF][..], &[0x02, 0x02, 0x01, 0x00][..]]
    {
        let mut c = DerCursor::new(neg);
        assert!(c.read_small_uint_u8().is_err(), "negative or >u8 integer must fail");
    }

    // Invalid OIDs, BOOLEANs, BIT STRINGs, NULLs.
    let mut empty_oid = DerCursor::new(&[0x06, 0x00]);
    assert!(matches!(empty_oid.read_oid(), Err(X509Error::InvalidOid)));
    for &bad_bool in &[&[0x01, 0x00][..], &[0x01, 0x01, 0x01][..], &[0x01, 0x02, 0xFF, 0xFF][..]] {
        let mut c = DerCursor::new(bad_bool);
        assert!(c.read_bool().is_err());
    }
    for &bad_bs in &[
        &[0x03, 0x00][..],
        &[0x03, 0x01, 0x01][..],
        &[0x03, 0x02, 0x08, 0x00][..],
        &[0x03, 0x02, 0x01, 0xAA][..],
    ] {
        let mut c = DerCursor::new(bad_bs);
        assert!(c.read_bit_string_zero_unused().is_err());
    }

    // Deeply nested SEQUENCEs (64 and 180 layers) — must never stack-overflow or hang.
    let nested_64 = build_nested_sequences::<512>(64, &[0x05, 0x00]);
    let nested_180 = build_nested_sequences::<1024>(180, &[0x02, 0x01, 0x01]);
    for nested in [nested_64.as_slice(), nested_180.as_slice()] {
        exercise_der_cursor_all(nested);
        assert!(parse_certificate(nested).is_err());
        // Both seeds exceed the cursor's per-branch nesting limit.
        let mut cur = DerCursor::new(nested);
        for _ in 0..usize::from(crate::x509::MAX_SEQUENCE_DEPTH) {
            cur = must_ok(cur.read_sequence(), "nested DER sequence").0;
        }
        assert!(matches!(cur.read_sequence(), Err(X509Error::InvalidDerLength)));
    }

    // Malformed validity times inside an otherwise structured certificate template.
    let bad_times: &[(u8, &[u8])] = &[
        (0x17, b""),
        (0x17, b"260001000000Z"), // month 00
        (0x17, b"261301000000Z"), // month 13
        (0x17, b"250229000000Z"), // non-leap Feb 29
        (0x17, b"240230000000Z"), // Feb 30
        (0x17, b"260601240000Z"), // hour 24
        (0x17, b"260601006000Z"), // min 60
        (0x17, b"260601000060Z"), // sec 60
        (0x17, b"26ab01000000Z"), // non-digit
        (0x17, b"260601000000X"), // missing trailing Z
        (0x18, b"2026060100000Z"), // wrong GeneralizedTime length
        (0x18, b"20260001000000Z"),
        (0x18, b"20250229000000Z"),
        (0x13, b"260601000000Z"), // wrong tag (PrintableString)
    ];
    let key = Ed25519SigningKey::from_seed(&[0x11; 32]);
    let base_cert =
        build_ed25519_cert_der(&key, &key, 1, b"leaf.test", b"leaf.test", false, Some(b"leaf.test"));
    assert!(parse_certificate(base_cert.as_slice()).is_ok(), "base fixture must parse");

    // Splice each malformed time tag/value into the base cert's UTCTime marker `"250101000000Z"`.
    let marker = b"250101000000Z";
    let marker_pos = must_some(
        base_cert
            .as_slice()
            .windows(marker.len())
            .position(|w| w == marker),
        "UTCTime marker in fixture",
    );
    for &(tag, val) in bad_times {
        if val.len() == marker.len() {
            let mut mutated = [0u8; 1024];
            mutated[..base_cert.len].copy_from_slice(base_cert.as_slice());
            mutated[marker_pos - 2] = tag;
            mutated[marker_pos..marker_pos + val.len()].copy_from_slice(val);
            assert!(
                parse_certificate(&mutated[..base_cert.len]).is_err(),
                "malformed validity time must be rejected"
            );
        }
    }

    // Malformed SAN patterns & server names.
    let target = must_ok(ServerName::try_from_str("api.example.com"), "valid host");
    let ip_target = must_ok(ServerName::try_from_str("192.0.2.10"), "valid ipv4");
    let bad_patterns: &[&[u8]] = &[
        b"",
        b"*",
        b"*.com",
        b"*.*.example.com",
        b"a*.example.com",
        b"api.*.com",
        b"*.example..com",
        b"*..example.com",
        b"\x00api.example.com",
        b"\xFF\xFE.example.com",
    ];
    for &pat in bad_patterns {
        assert!(!dns_pattern_matches(pat, "api.example.com"));
        let mut san_entry = StackBuf::<128>::new();
        push_der_tlv(&mut san_entry, 0x82, pat);
        assert!(check_san_matches(Some(san_entry.as_slice()), &target).is_err());
    }
    // Truncated/oversized IP SANs (3, 5, 15, 17 bytes) and malformed TLV inside SAN.
    for &bad_san in &[
        &[0x87, 0x03, 192, 0, 2][..],
        &[0x87, 0x05, 192, 0, 2, 10, 0][..],
        &[0x87, 0x0F, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1][..],
        &[0x82, 0x80, 0x00, 0x00][..],
        &[0x82, 0xFF][..],
    ] {
        assert!(check_san_matches(Some(bad_san), &ip_target).is_err());
        assert!(check_san_matches(Some(bad_san), &target).is_err());
    }

    // Invalid server names.
    for &bad_host in &["", ".", "..", "a..b.com", "bad host", "bad\x00host", "bad/host"] {
        assert!(ServerName::try_from_str(bad_host).is_err());
    }
}

#[test]
fn inline_roots_keep_distinct_ranges_at_capacity() {
    use crate::x509::{INLINE_MAX_ROOTS, RootStore};

    let key = Ed25519SigningKey::from_seed(&[0x31; 32]);
    let mut roots = RootCertStore::empty();
    assert!(roots.is_empty());
    assert!(roots.anchor(0).is_none());
    for serial in 1u8..=16 {
        let der = build_ed25519_cert_der(&key, &key, serial, b"Root", b"Root", true, None);
        let index = roots.len();
        must_ok(roots.add_der(der.as_slice()), "valid root");
        let anchor = must_some(roots.anchor(index), "new root");
        assert_eq!(anchor.cert_sha256, blaze_sha256::digest(der.as_slice()));
    }
    let extra = build_ed25519_cert_der(&key, &key, 17, b"Root", b"Root", true, None);
    assert_eq!(roots.add_der(extra.as_slice()), Err(X509Error::RootStoreFull));
    assert_eq!(roots.anchor_count(), INLINE_MAX_ROOTS);
    assert!(roots.anchor(INLINE_MAX_ROOTS).is_none());
}

#[test]
fn handshake_tables_reject_overflow_without_losing_entries() {
    use crate::handshake::SeenExtensions;

    let mut protocols = AlpnList::empty();
    assert!(protocols.is_empty());
    assert!(!protocols.push(b""));
    for token in [b"h1", b"h2", b"h3", b"h4"] {
        assert!(protocols.push(token));
    }
    assert!(!protocols.push(b"h5"));
    assert_eq!(protocols.len(), 4);
    assert!(protocols.contains(b"h4"));
    assert!(protocols.get(4).is_none());

    let mut seen = SeenExtensions::new();
    for ty in 0..64 {
        must_ok(seen.insert(ty, "full"), "unique extension");
    }
    assert_eq!(seen.insert(64, "full"), Err(HandshakeError::MalformedMessage("full")));
    assert_eq!(seen.insert(0, "full"), Err(HandshakeError::UnexpectedExtension(0)));
}

#[test]
fn fuzz_x509_certificate_parser_corpus_mutations() {
    let root_key = Ed25519SigningKey::from_seed(&[0x31; 32]);
    let leaf_key = Ed25519SigningKey::from_seed(&[0x32; 32]);
    let root_der = build_ed25519_cert_der(&root_key, &root_key, 1, b"Fuzz Root CA", b"Fuzz Root CA", true, None);
    let leaf_der = build_ed25519_cert_der(
        &leaf_key,
        &root_key,
        2,
        b"fuzz.blaze.test",
        b"Fuzz Root CA",
        false,
        Some(b"fuzz.blaze.test"),
    );

    let mut roots = RootCertStore::empty();
    must_ok(roots.add_der(root_der.as_slice()), "valid root anchor");
    let host = must_ok(ServerName::try_from_str("fuzz.blaze.test"), "valid host");
    assert!(
        verify_server_chain(leaf_der.as_slice(), &[], &roots, &host, TEST_NOW_UNIX_SECS).is_ok(),
        "valid seed chain must verify"
    );

    // Exhaustive truncation of the valid leaf certificate at every prefix length.
    for cut in 0..leaf_der.len {
        let prefix = &leaf_der.as_slice()[..cut];
        assert!(parse_certificate(prefix).is_err(), "truncated cert at {cut} must fail");
    }

    // Exhaustive single-byte bit-flip across the valid leaf certificate: verification must fail
    // (either DER parse error or Ed25519 signature/SAN failure) and never panic.
    let mut flip_buf = [0u8; 1024];
    for pos in 0..leaf_der.len {
        flip_buf[..leaf_der.len].copy_from_slice(leaf_der.as_slice());
        flip_buf[pos] ^= 0x01;
        let slice = &flip_buf[..leaf_der.len];
        let _parsed = parse_certificate(slice).is_ok();
        assert!(
            verify_server_chain(slice, &[], &roots, &host, TEST_NOW_UNIX_SECS).is_err(),
            "bit-flipped cert at byte {pos} must not verify"
        );
    }

    // 2,500 deterministic SplitMix64 fuzz iterations (mutations of valid certs + random inputs).
    let mut rng = SplitMix64::new(0xB1A2_E509_F022_0001);
    let mut buf = [0u8; 1024];
    let mut parse_err_count = 0usize;

    for iter in 0..2_500usize {
        let len = match iter % 5 {
            0 => {
                // Pure random bytes (0..=512)
                let n = rng.range(513);
                rng.fill_bytes(&mut buf[..n]);
                n
            }
            1 | 2 => {
                // Mutated valid leaf certificate
                buf[..leaf_der.len].copy_from_slice(leaf_der.as_slice());
                let mut n = leaf_der.len;
                mutate_buffer(&mut rng, &mut buf, &mut n);
                n
            }
            3 => {
                // Mutated valid CA root certificate
                buf[..root_der.len].copy_from_slice(root_der.as_slice());
                let mut n = root_der.len;
                mutate_buffer(&mut rng, &mut buf, &mut n);
                n
            }
            _ => {
                // Random depth nested SEQUENCE + mutated tail
                let depth = 1 + rng.range(48);
                let nested = build_nested_sequences::<1024>(depth, &[0x02, 0x01, 0x02]);
                buf[..nested.len].copy_from_slice(nested.as_slice());
                let mut n = nested.len;
                mutate_buffer(&mut rng, &mut buf, &mut n);
                n
            }
        };
        assert!(len <= buf.len());

        let sample = &buf[..len];
        exercise_der_cursor_all(sample);
        if parse_certificate(sample).is_err() {
            parse_err_count += 1;
        }
        let _ta_ok = parse_trust_anchor(sample).is_ok();
        let _san_ok = check_san_matches(Some(sample), &host).is_ok();
        let _dns_ok = dns_pattern_matches(sample, "fuzz.blaze.test");
        if let Ok(s) = core::str::from_utf8(sample) {
            let _sn_ok = ServerName::try_from_str(s).is_ok();
        }
        // Also exercise chain verification with mutated leaf + mutated intermediate.
        let split = len / 2;
        let inters: [&[u8]; 1] = [&sample[split..]];
        let _chain_ok = verify_server_chain(sample, &inters, &roots, &host, TEST_NOW_UNIX_SECS).is_ok();
    }

    assert!(parse_err_count > 2_000, "mutational fuzzing should overwhelmingly reject invalid DER");
}

// ---------------------------------------------------------------------------
// 2. TLS 1.3 Record Framing & AEAD Decryption Adversarial Fuzzer
// ---------------------------------------------------------------------------

#[test]
fn fuzz_tls13_record_framing_and_aead_open() {
    // Targeted framing regression seeds: zero-length, truncated, oversized, bad version/type.
    assert!(matches!(inspect_record(&[], false, MAX_PLAINTEXT_LEN), Ok(None)));
    assert!(matches!(inspect_record(&[22, 0x03, 0x03, 0x00], false, MAX_PLAINTEXT_LEN), Ok(None)));
    // Reject impossible lengths immediately, even before processing the fragment.
    assert!(matches!(
        inspect_record(&[22, 0x03, 0x03, 0x00, 0x00], false, MAX_PLAINTEXT_LEN),
        Err(RecordError::InvalidContentType(22))
    ));
    assert!(matches!(
        inspect_record(&[23, 0x03, 0x03, 0x00, 0x00], true, MAX_PLAINTEXT_LEN),
        Err(RecordError::TruncatedCiphertext { len: 0 })
    ));
    // Oversized plaintext (16385) and oversized ciphertext (16641, 65535).
    assert!(matches!(
        inspect_record(&[22, 0x03, 0x03, 0x40, 0x01], false, MAX_PLAINTEXT_LEN),
        Err(RecordError::OversizedPlaintext { len: 16_385, max: MAX_PLAINTEXT_LEN })
    ));
    assert!(matches!(
        inspect_record(&[23, 0x03, 0x03, 0x41, 0x01], true, MAX_PLAINTEXT_LEN),
        Err(RecordError::OversizedCiphertext { len: 16_641, max: MAX_CIPHERTEXT_LEN })
    ));
    assert!(matches!(
        inspect_record(&[23, 0x03, 0x03, 0xFF, 0xFF], true, MAX_PLAINTEXT_LEN),
        Err(RecordError::OversizedCiphertext { len: 65_535, max: MAX_CIPHERTEXT_LEN })
    ));
    // Bad legacy versions (SSL 3.0, TLS 1.3 wire version in header, TLS 1.0 when encrypted).
    for &bad_hdr in &[
        [22, 0x03, 0x00, 0x00, 0x04],
        [22, 0x03, 0x04, 0x00, 0x04],
        [22, 0x00, 0x00, 0x00, 0x04],
        [23, 0x03, 0x01, 0x00, 0x20],
        [23, 0x03, 0x02, 0x00, 0x20],
    ] {
        assert!(matches!(
            inspect_record(&bad_hdr, true, MAX_PLAINTEXT_LEN),
            Err(RecordError::BadRecordVersion(_))
        ));
    }
    // Invalid content types.
    for bad_ct in [0u8, 19, 24, 25, 255] {
        assert!(matches!(
            inspect_record(&[bad_ct, 0x03, 0x03, 0x00, 0x01, 0x00], false, MAX_PLAINTEXT_LEN),
            Err(RecordError::InvalidContentType(ct)) if ct == bad_ct
        ));
    }

    // Exercise AEAD `open_record` across all 3 TLS 1.3 cipher suites with valid + mutated records.
    let suites = [
        CipherSuite::TlsAes128GcmSha256,
        CipherSuite::TlsAes256GcmSha384,
        CipherSuite::TlsChacha20Poly1305Sha256,
    ];
    let key = [0x4Au8; 32];
    let iv = [0x7Bu8; 12];

    // Seed valid encrypted records for each suite.
    let mut seed_records = [[0u8; 256]; 3];
    let mut seed_lens = [0usize; 3];
    for (idx, &suite) in suites.iter().enumerate() {
        let mut sealer = RecordCipher::from_raw(suite, &key[..suite.key_len()], iv);
        seed_lens[idx] = must_ok(
            sealer.seal_record(
                ContentType::ApplicationData,
                b"blaze-tls-fuzz-seed-payload",
                MAX_PLAINTEXT_LEN,
                &mut seed_records[idx],
            ),
            "seed seal",
        );
    }

    // Short payloads (< AEAD_TAG_LEN + 1 = 17) must immediately return TruncatedCiphertext.
    for short_len in 0..=AEAD_TAG_LEN {
        let mut opener = RecordCipher::from_raw(CipherSuite::TlsAes128GcmSha256, &key[..16], iv);
        let mut short_buf = [0u8; AEAD_TAG_LEN];
        let hdr = [23, 0x03, 0x03, 0x00, must_ok(u8::try_from(short_len), "AEAD tag length")];
        assert!(matches!(
            opener.open_record(hdr, &mut short_buf[..short_len], MAX_PLAINTEXT_LEN),
            Err(RecordError::TruncatedCiphertext { len }) if len == short_len
        ));
    }

    // 2,500 deterministic SplitMix64 mutational iterations on record framing + AEAD open.
    let mut rng = SplitMix64::new(0xB1A2_E130_5EC0_0002);
    let mut buf = [0u8; 512];
    let mut inspect_errs = 0usize;
    let mut aead_errs = 0usize;

    for iter in 0..2_500usize {
        let suite_idx = iter % suites.len();
        let suite = suites[suite_idx];
        let len = if iter % 3 == 0 {
            let n = rng.range(buf.len() + 1);
            rng.fill_bytes(&mut buf[..n]);
            n
        } else {
            let s_len = seed_lens[suite_idx];
            buf[..s_len].copy_from_slice(&seed_records[suite_idx][..s_len]);
            let mut n = s_len;
            mutate_buffer(&mut rng, &mut buf, &mut n);
            n
        };
        assert!(len <= buf.len());

        let encrypted = (iter & 1) == 0;
        let max_pt = match iter % 4 {
            0 => 64,
            1 => 256,
            2 => 1024,
            _ => MAX_PLAINTEXT_LEN,
        };

        match inspect_record(&buf[..len], encrypted, max_pt) {
            Ok(Some((_ct, header, payload_len))) => {
                let mut opener = RecordCipher::from_raw(suite, &key[..suite.key_len()], iv);
                let mut work = [0u8; 512];
                if payload_len <= work.len() {
                    work[..payload_len]
                        .copy_from_slice(&buf[RECORD_HEADER_LEN..RECORD_HEADER_LEN + payload_len]);
                    if opener.open_record(header, &mut work[..payload_len], max_pt).is_err() {
                        aead_errs += 1;
                    }
                }
            }
            Ok(None) => {}
            Err(_) => {
                inspect_errs += 1;
            }
        }

        // Also hammer `open_record` directly with mutated header & arbitrary slice length.
        if len >= RECORD_HEADER_LEN {
            let hdr = [buf[0], buf[1], buf[2], buf[3], buf[4]];
            let mut opener = RecordCipher::from_raw(suite, &key[..suite.key_len()], iv);
            let mut body = [0u8; 512];
            let body_len = len - RECORD_HEADER_LEN;
            body[..body_len].copy_from_slice(&buf[RECORD_HEADER_LEN..len]);
            if opener.open_record(hdr, &mut body[..body_len], max_pt).is_err() {
                aead_errs += 1;
            }
        }
    }

    assert!(inspect_errs > 200, "mutated record headers should trigger framing errors");
    assert!(aead_errs > 1_000, "mutated ciphertexts should fail AEAD authentication");
}

// ---------------------------------------------------------------------------
// 3. TLS 1.3 Handshake Helpers (Pure `#![no_std]`, Real Crypto Advancement)
// ---------------------------------------------------------------------------

/// Parses `legacy_session_id` (32 bytes) and the client's `X25519` key share (32 bytes) out of
/// an emitted `ClientHello` TLS record (`record_header(5) || handshake_msg`).
fn extract_client_hello_fields(ch_record: &[u8]) -> ([u8; 32], [u8; 32]) {
    let ch = &ch_record[RECORD_HEADER_LEN..];
    assert_eq!(ch[0], 1, "expected ClientHello");
    // header(4) + legacy_version(2) + client_random(32) = 38
    assert_eq!(ch[38], 32, "expected 32-byte legacy_session_id");
    let mut session_id = [0u8; 32];
    session_id.copy_from_slice(&ch[39..71]);

    // Walk past cipher_suites and compression_methods to extensions.
    let mut pos = 71;
    let cs_len = usize::from(u16::from_be_bytes([ch[pos], ch[pos + 1]]));
    pos += 2 + cs_len;
    let comp_len = usize::from(ch[pos]);
    pos += 1 + comp_len;
    let exts_len = usize::from(u16::from_be_bytes([ch[pos], ch[pos + 1]]));
    pos += 2;
    let exts_end = pos + exts_len;

    let mut x25519_pk = [0u8; 32];
    let mut found_x25519 = false;
    while pos + 4 <= exts_end {
        let ext_type = u16::from_be_bytes([ch[pos], ch[pos + 1]]);
        let ext_len = usize::from(u16::from_be_bytes([ch[pos + 2], ch[pos + 3]]));
        pos += 4;
        if ext_type == 0x0033 {
            // key_share extension: client_shares_len(2) || entries...
            let mut kpos = pos + 2;
            let kend = pos + ext_len;
            while kpos + 4 <= kend {
                let grp = u16::from_be_bytes([ch[kpos], ch[kpos + 1]]);
                let slen = usize::from(u16::from_be_bytes([ch[kpos + 2], ch[kpos + 3]]));
                kpos += 4;
                if grp == NamedGroup::X25519.wire_code() && slen == 32 {
                    x25519_pk.copy_from_slice(&ch[kpos..kpos + 32]);
                    found_x25519 = true;
                }
                kpos += slen;
            }
        }
        pos += ext_len;
    }
    assert!(found_x25519, "ClientHello must contain X25519 key share");
    (session_id, x25519_pk)
}

/// Builds a handshake message `msg_type(1) || len(3) || body` into a fixed stack buffer.
fn frame_handshake_msg<const N: usize>(msg_type: u8, body: &[u8]) -> StackBuf<N> {
    let mut out = StackBuf::<N>::new();
    out.push(msg_type);
    out.extend(&must_ok(u24_bytes(body.len()), "handshake fixture length"));
    out.extend(body);
    out
}

/// Builds a `ServerHello` handshake message with customizable random, version, suite, and key_share.
fn build_server_hello_msg(
    random: [u8; 32],
    session_id_echo: &[u8],
    suite_code: u16,
    supported_version: Option<u16>,
    key_share: Option<(u16, &[u8])>,
    extra_ext: Option<(u16, &[u8])>,
) -> StackBuf<512> {
    let mut exts = StackBuf::<320>::new();
    if let Some(ver) = supported_version {
        exts.extend(&0x002Bu16.to_be_bytes());
        exts.extend(&2u16.to_be_bytes());
        exts.extend(&ver.to_be_bytes());
    }
    if let Some((group, share)) = key_share {
        exts.extend(&0x0033u16.to_be_bytes());
        let share_len = must_ok(u16::try_from(share.len()), "key share length");
        let ext_len = must_some(share_len.checked_add(4), "key share extension length");
        exts.extend(&ext_len.to_be_bytes());
        exts.extend(&group.to_be_bytes());
        exts.extend(&share_len.to_be_bytes());
        exts.extend(share);
    }
    if let Some((et, ed)) = extra_ext {
        exts.extend(&et.to_be_bytes());
        exts.extend(&must_ok(u16::try_from(ed.len()), "extension length").to_be_bytes());
        exts.extend(ed);
    }

    let mut body = StackBuf::<480>::new();
    body.extend(&LEGACY_VERSION_TLS12.to_be_bytes());
    body.extend(&random);
    body.push(must_ok(u8::try_from(session_id_echo.len()), "session ID length"));
    body.extend(session_id_echo);
    body.extend(&suite_code.to_be_bytes());
    body.push(0x00); // compression_method = 0
    body.extend(&must_ok(u16::try_from(exts.len), "extension list length").to_be_bytes());
    body.extend(exts.as_slice());

    frame_handshake_msg(2, body.as_slice())
}

// ---------------------------------------------------------------------------
// 4. TLS 1.3 ServerHello, Downgrade Sentinels & Wire-Level Connection Fuzzer
// ---------------------------------------------------------------------------

#[test]
fn fuzz_tls13_server_hello_and_downgrade_sentinels() {
    let host = must_ok(ServerName::try_from_str("tls-fuzz.blaze.test"), "valid host");
    let roots = RootCertStore::empty();
    let server_x_pk = x25519_public_key([0x5Au8; 32]);

    // Capture a fresh ClientHello's session_id so targeted ServerHello attacks reach deep checks.
    let cfg_classical = TlsClientConfig::with_policy(TlsPolicy::ClassicalOnly);
    let mut seed_conn = must_ok(
        TlsClientConnection::new(
            &cfg_classical,
            host.clone(),
            ClientEntropy::from_seed([0x21; 64]),
            TEST_NOW_UNIX_SECS,
        ),
        "client init",
    );
    let mut ch_wire = [0u8; 2_560];
    let ch_len = seed_conn.write_tls(&mut ch_wire);
    let (session_id, _) = extract_client_hello_fields(&ch_wire[..ch_len]);

    let run_server_hello_wire = |policy: TlsPolicy, sh_msg: &[u8]| -> Result<(), TlsError> {
        let cfg = TlsClientConfig::with_policy(policy);
        let mut conn = TlsClientConnection::new(
            &cfg,
            host.clone(),
            ClientEntropy::from_seed([0x21; 64]),
            TEST_NOW_UNIX_SECS,
        )?;
        let mut rec = [0u8; 1_024];
        let rec_len =
            write_plaintext_record(ContentType::Handshake, LEGACY_VERSION_TLS12, sh_msg, &mut rec)?;
        let accepted = conn.read_tls(&rec[..rec_len])?;
        assert_eq!(accepted, rec_len);
        conn.process_new_packets(&roots).map(|_| ())
    };

    // 1. Isolate the downgrade sentinel from missing or invalid supported_versions.
    for sentinel in [DOWNGRADE_TLS12_SENTINEL, DOWNGRADE_TLS11_SENTINEL] {
        let mut random = [0xAA; 32];
        random[24..].copy_from_slice(&sentinel);
        let sh = build_server_hello_msg(
            random,
            &session_id,
            CipherSuite::TlsAes128GcmSha256.wire_code(),
            Some(TLS_VERSION_13),
            Some((NamedGroup::X25519.wire_code(), &server_x_pk)),
            None,
        );
        assert!(matches!(
            run_server_hello_wire(TlsPolicy::ClassicalOnly, sh.as_slice()),
            Err(TlsError::Handshake(HandshakeError::InvalidServerHello("TLS downgrade sentinel")))
        ));
    }

    let sh_no_sv = build_server_hello_msg(
        [0xBB; 32],
        &session_id,
        CipherSuite::TlsAes128GcmSha256.wire_code(),
        None,
        Some((NamedGroup::X25519.wire_code(), &server_x_pk)),
        None,
    );
    assert!(matches!(
        run_server_hello_wire(TlsPolicy::ClassicalOnly, sh_no_sv.as_slice()),
        Err(TlsError::Handshake(HandshakeError::MissingExtension(0x002B)))
    ));

    for bad_ver in [0x0300u16, 0x0301, 0x0302, 0x0303, 0x0305, 0x7F12] {
        let sh = build_server_hello_msg(
            [0xAA; 32],
            &session_id,
            CipherSuite::TlsAes128GcmSha256.wire_code(),
            Some(bad_ver),
            Some((NamedGroup::X25519.wire_code(), &server_x_pk)),
            None,
        );
        assert!(matches!(
            run_server_hello_wire(TlsPolicy::ClassicalOnly, sh.as_slice()),
            Err(TlsError::Handshake(HandshakeError::UnsupportedVersion(v))) if v == bad_ver
        ));
    }

    // 2. Malformed key_share extensions: low-order all-zero X25519 point, truncated 31-byte share,
    //    oversized 33-byte share, missing key_share, disallowed group under PostQuantumRequired.
    let zero_x25519 = [0u8; 32];
    let sh_low_order = build_server_hello_msg(
        [0x12; 32],
        &session_id,
        CipherSuite::TlsAes128GcmSha256.wire_code(),
        Some(TLS_VERSION_13),
        Some((NamedGroup::X25519.wire_code(), &zero_x25519)),
        None,
    );
    assert!(matches!(
        run_server_hello_wire(TlsPolicy::ClassicalOnly, sh_low_order.as_slice()),
        Err(TlsError::Handshake(HandshakeError::InvalidKeyShare))
    ));

    for bad_share in [&[0x42u8; 0][..], &[0x42u8; 31][..], &[0x42u8; 33][..]] {
        let sh = build_server_hello_msg(
            [0x13; 32],
            &session_id,
            CipherSuite::TlsAes128GcmSha256.wire_code(),
            Some(TLS_VERSION_13),
            Some((NamedGroup::X25519.wire_code(), bad_share)),
            None,
        );
        assert!(matches!(
            run_server_hello_wire(TlsPolicy::ClassicalOnly, sh.as_slice()),
            Err(TlsError::Handshake(HandshakeError::InvalidKeyShare))
        ));
    }

    let sh_pq_downgrade = build_server_hello_msg(
        [0x14; 32],
        &session_id,
        CipherSuite::TlsAes256GcmSha384.wire_code(),
        Some(TLS_VERSION_13),
        Some((NamedGroup::X25519.wire_code(), &server_x_pk)),
        None,
    );
    assert!(matches!(
        run_server_hello_wire(TlsPolicy::PostQuantumRequired, sh_pq_downgrade.as_slice()),
        Err(TlsError::Handshake(HandshakeError::PolicyViolation(_)))
    ));

    // 3. Adversarial HelloRetryRequest sentinels: empty HRR (neither key_share nor cookie),
    //    unsolicited extension, and double HRR.
    let hrr_empty = build_server_hello_msg(
        HELLO_RETRY_REQUEST_RANDOM,
        &session_id,
        CipherSuite::TlsAes128GcmSha256.wire_code(),
        Some(TLS_VERSION_13),
        None,
        None,
    );
    assert!(matches!(
        run_server_hello_wire(TlsPolicy::ClassicalOnly, hrr_empty.as_slice()),
        Err(TlsError::Handshake(HandshakeError::InvalidHelloRetryRequest(_)))
    ));

    let sh_unsolicited = build_server_hello_msg(
        [0x15; 32],
        &session_id,
        CipherSuite::TlsAes128GcmSha256.wire_code(),
        Some(TLS_VERSION_13),
        Some((NamedGroup::X25519.wire_code(), &server_x_pk)),
        Some((0x0010, b"\x00\x03\x02h2")), // ALPN is illegal in ServerHello
    );
    assert!(matches!(
        run_server_hello_wire(TlsPolicy::ClassicalOnly, sh_unsolicited.as_slice()),
        Err(TlsError::Handshake(HandshakeError::UnexpectedExtension(0x0010)))
    ));

    // 4. Plaintext ApplicationData, malformed ChangeCipherSpec, excessive CCS flood (>4),
    //    malformed Alert records, and zero-length handshake record.
    let bad_wire_records: &[&[u8]] = &[
        &[23, 0x03, 0x03, 0x00, 0x04, 1, 2, 3, 4], // unexpected plaintext AppData
        &[20, 0x03, 0x03, 0x00, 0x01, 0x02],       // invalid CCS payload != 0x01
        &[20, 0x03, 0x03, 0x00, 0x00],             // empty CCS
        &[21, 0x03, 0x03, 0x00, 0x01, 0x02],       // 1-byte alert
        &[21, 0x03, 0x03, 0x00, 0x03, 2, 40, 0],   // 3-byte alert
        &[22, 0x03, 0x03, 0x00, 0x00],             // empty handshake record
    ];
    for &wire in bad_wire_records {
        let mut conn = must_ok(
            TlsClientConnection::new(
                &cfg_classical,
                host.clone(),
                ClientEntropy::from_seed([0x22; 64]),
                TEST_NOW_UNIX_SECS,
            ),
            "init",
        );
        let n = must_ok(conn.read_tls(wire), "read_tls");
        assert_eq!(n, wire.len());
        assert!(conn.process_new_packets(&roots).is_err(), "malformed record must fail");
    }

    // 5. 1,500 deterministic SplitMix64 wire-level fuzz runs across all 3 policies,
    //    mutating valid ServerHello records, HRR records, and raw adversarial byte streams
    //    (including chunked streaming delivery!).
    let valid_sh = build_server_hello_msg(
        [0x77; 32],
        &session_id,
        CipherSuite::TlsAes128GcmSha256.wire_code(),
        Some(TLS_VERSION_13),
        Some((NamedGroup::X25519.wire_code(), &server_x_pk)),
        None,
    );
    let mut valid_sh_rec = [0u8; 512];
    let valid_sh_rec_len = must_ok(
        write_plaintext_record(
            ContentType::Handshake,
            LEGACY_VERSION_TLS12,
            valid_sh.as_slice(),
            &mut valid_sh_rec,
        ),
        "frame valid sh",
    );

    let policies = [
        TlsPolicy::ClassicalOnly,
        TlsPolicy::HybridPostQuantumPreferred,
        TlsPolicy::PostQuantumRequired,
    ];
    let mut rng = SplitMix64::new(0xB1A2_E540_D046_0003);
    let mut wire = [0u8; 640];
    let mut rejected = 0usize;

    for iter in 0..1_500usize {
        let policy = policies[iter % policies.len()];
        let cfg = TlsClientConfig::with_policy(policy);
        let mut conn = must_ok(
            TlsClientConnection::new(
                &cfg,
                host.clone(),
                ClientEntropy::from_seed([0x21; 64]),
                TEST_NOW_UNIX_SECS,
            ),
            "init",
        );

        let len = if iter % 3 == 0 {
            let n = rng.range(wire.len() + 1);
            rng.fill_bytes(&mut wire[..n]);
            n
        } else {
            wire[..valid_sh_rec_len].copy_from_slice(&valid_sh_rec[..valid_sh_rec_len]);
            let mut n = valid_sh_rec_len;
            mutate_buffer(&mut rng, &mut wire, &mut n);
            n
        };
        assert!(len <= wire.len());

        // Feed in 1..=3 chunks to exercise reassembly across record/handshake boundaries.
        let mut off = 0usize;
        let mut failed = false;
        while off < len {
            let step = (1 + rng.range(64)).min(len - off);
            match conn.read_tls(&wire[off..off + step]) {
                Ok(0) => break,
                Ok(n) => off += n,
                Err(_) => {
                    failed = true;
                    break;
                }
            }
            if conn.process_new_packets(&roots).is_err() {
                failed = true;
                break;
            }
        }
        if failed {
            rejected += 1;
        }
    }

    assert!(rejected > 1_000, "mutated ServerHello/wire fuzzing should reject invalid flights");
}

// ---------------------------------------------------------------------------
// 5. Direct Multi-Phase Handshake Parser Fuzzer (Every Phase & Message Type)
// ---------------------------------------------------------------------------

struct HandshakeFixture {
    roots: RootCertStore,
    host: ServerName,
    valid_sh: StackBuf<512>,
    valid_ee: StackBuf<32>,
    valid_cr: StackBuf<32>,
    valid_cert: StackBuf<1200>,
    valid_cv: StackBuf<128>,
    valid_fin: StackBuf<64>,
    leaf_owned_pk: OwnedPublicKey,
    cv_hash: Digest,
}

/// Builds a complete, cryptographically valid TLS 1.3 handshake transcript fixture so every
/// downstream `HandshakeMachine` phase (`EncryptedExtensions`, `Certificate`,
/// `CertificateVerify`, `Finished`, `Connected`) can be reached cleanly and fuzzed in depth.
fn build_valid_handshake_fixture() -> HandshakeFixture {
    let host = must_ok(ServerName::try_from_str("phase-fuzz.blaze.test"), "valid host");
    let root_key = Ed25519SigningKey::from_seed(&[0x61; 32]);
    let leaf_key = Ed25519SigningKey::from_seed(&[0x62; 32]);
    let root_der = build_ed25519_cert_der(&root_key, &root_key, 1, b"Phase Root", b"Phase Root", true, None);
    let leaf_der = build_ed25519_cert_der(
        &leaf_key,
        &root_key,
        2,
        b"phase-fuzz.blaze.test",
        b"Phase Root",
        false,
        Some(b"phase-fuzz.blaze.test"),
    );

    let mut roots = RootCertStore::empty();
    must_ok(roots.add_der(root_der.as_slice()), "add root");

    // Generate ClientHello to extract exact transcript prefix, session_id, and client X25519 key.
    let mut ch_wire = [0u8; 2_560];
    let (_m0, ch_rec_len) = must_ok(
        HandshakeMachine::start(
            TlsPolicy::ClassicalOnly,
            host.clone(),
            AlpnList::empty(),
            ClientEntropy::from_seed([0x63; 64]),
            TEST_NOW_UNIX_SECS,
            &mut ch_wire,
        ),
        "start",
    );
    let (session_id, client_x_pk) = extract_client_hello_fields(&ch_wire[..ch_rec_len]);
    let ch_msg = &ch_wire[RECORD_HEADER_LEN..ch_rec_len];

    let server_x_sk = [0x64u8; 32];
    let server_x_pk = x25519_public_key(server_x_sk);
    let shared_secret = must_ok(x25519_checked(server_x_sk, client_x_pk), "x25519");

    let valid_sh = build_server_hello_msg(
        [0x65; 32],
        &session_id,
        CipherSuite::TlsAes128GcmSha256.wire_code(),
        Some(TLS_VERSION_13),
        Some((NamedGroup::X25519.wire_code(), &server_x_pk)),
        None,
    );
    let valid_ee = frame_handshake_msg::<32>(8, &[0x00, 0x00]); // empty EncryptedExtensions
    // Empty initial handshake context, signature_algorithms containing Ed25519.
    let valid_cr = frame_handshake_msg::<32>(13, &[0, 0, 8, 0, 13, 0, 4, 0, 2, 8, 7]);

    // Server Certificate message: context_len(1)=0 || list_len(3) || cert_len(3) || der || exts(2)=0
    let mut cert_entry = StackBuf::<1100>::new();
    cert_entry.extend(&must_ok(u24_bytes(leaf_der.len), "certificate length"));
    cert_entry.extend(leaf_der.as_slice());
    cert_entry.extend(&[0x00, 0x00]);
    let mut cert_body = StackBuf::<1150>::new();
    cert_body.push(0x00); // empty request context
    cert_body.extend(&must_ok(u24_bytes(cert_entry.len), "certificate list length"));
    cert_body.extend(cert_entry.as_slice());
    let valid_cert = frame_handshake_msg::<1200>(11, cert_body.as_slice());

    // Compute exact transcript through Certificate (without optional CR) for CertificateVerify.
    let alg = HashAlgorithm::Sha256;
    let mut tr = TranscriptHash::new();
    tr.update(ch_msg);
    tr.update(valid_sh.as_slice());
    let ch_sh_hash = tr.current_hash(alg);

    let mut ks = KeySchedule::new(alg);
    let (_client_hs, server_hs): (SecretBytes, SecretBytes) =
        ks.derive_handshake_traffic_secrets(&shared_secret, &ch_sh_hash);

    tr.update(valid_ee.as_slice());
    tr.update(valid_cert.as_slice());
    let cv_hash = tr.current_hash(alg);

    // Sign RFC 8446 §4.4.3 server CertificateVerify content.
    const CV_CTX: &[u8] = b"TLS 1.3, server CertificateVerify\0";
    let mut cv_signed = [0u8; 64 + 34 + 32];
    cv_signed[..64].fill(0x20);
    cv_signed[64..64 + CV_CTX.len()].copy_from_slice(CV_CTX);
    cv_signed[64 + CV_CTX.len()..].copy_from_slice(cv_hash.as_bytes());
    let cv_sig = leaf_key.sign(&cv_signed);
    let mut cv_body = StackBuf::<96>::new();
    cv_body.extend(&SignatureScheme::Ed25519.wire_code().to_be_bytes());
    cv_body.extend(&must_ok(u16::try_from(cv_sig.len()), "signature length").to_be_bytes());
    cv_body.extend(&cv_sig);
    let valid_cv = frame_handshake_msg::<128>(15, cv_body.as_slice());

    tr.update(valid_cv.as_slice());
    let before_sf_hash = tr.current_hash(alg);
    let fin_mac = compute_finished_verify_data(alg, &server_hs, &before_sf_hash);
    let valid_fin = frame_handshake_msg::<64>(20, fin_mac.as_bytes());

    let leaf_owned_pk = OwnedPublicKey::Ed25519(*leaf_key.public_key());

    HandshakeFixture {
        roots,
        host,
        valid_sh,
        valid_ee,
        valid_cr,
        valid_cert,
        valid_cv,
        valid_fin,
        leaf_owned_pk,
        cv_hash,
    }
}

/// Starts a fresh `HandshakeMachine` and advances it cleanly to `target_phase`.
fn advance_machine_to_phase(
    fx: &HandshakeFixture,
    target_phase: Phase,
) -> (HandshakeMachine, Option<RecordCipher>, Option<RecordCipher>) {
    let mut scratch = [0u8; 2_560];
    let (mut m, _) = must_ok(
        HandshakeMachine::start(
            TlsPolicy::ClassicalOnly,
            fx.host.clone(),
            AlpnList::empty(),
            ClientEntropy::from_seed([0x63; 64]),
            TEST_NOW_UNIX_SECS,
            &mut scratch,
        ),
        "start",
    );
    let mut send_c = None;
    let mut recv_c = None;

    if target_phase == Phase::ExpectServerHello {
        return (m, send_c, recv_c);
    }
    let verifier = crate::RootStoreVerifier(&fx.roots);
    let _s1 = must_ok(
        m.handle_message(
            fx.valid_sh.as_slice(),
            &verifier,
            &mut send_c,
            &mut recv_c,
            MAX_PLAINTEXT_LEN,
            &mut scratch,
        ),
        "advance SH",
    );
    assert_eq!(m.phase, Phase::ExpectEncryptedExtensions);
    if target_phase == Phase::ExpectEncryptedExtensions {
        return (m, send_c, recv_c);
    }

    let _s2 = must_ok(
        m.handle_message(
            fx.valid_ee.as_slice(),
            &verifier,
            &mut send_c,
            &mut recv_c,
            MAX_PLAINTEXT_LEN,
            &mut scratch,
        ),
        "advance EE",
    );
    assert_eq!(m.phase, Phase::ExpectCertificateOrRequest);
    if target_phase == Phase::ExpectCertificateOrRequest {
        return (m, send_c, recv_c);
    }

    if target_phase == Phase::ExpectCertificate {
        let _s_cr = must_ok(
            m.handle_message(
                fx.valid_cr.as_slice(),
                &verifier,
                &mut send_c,
                &mut recv_c,
                MAX_PLAINTEXT_LEN,
                &mut scratch,
            ),
            "advance CR",
        );
        assert_eq!(m.phase, Phase::ExpectCertificate);
        return (m, send_c, recv_c);
    }

    let _s3 = must_ok(
        m.handle_message(
            fx.valid_cert.as_slice(),
            &verifier,
            &mut send_c,
            &mut recv_c,
            MAX_PLAINTEXT_LEN,
            &mut scratch,
        ),
        "advance Cert",
    );
    assert_eq!(m.phase, Phase::ExpectCertificateVerify);
    if target_phase == Phase::ExpectCertificateVerify {
        return (m, send_c, recv_c);
    }

    let _s4 = must_ok(
        m.handle_message(
            fx.valid_cv.as_slice(),
            &verifier,
            &mut send_c,
            &mut recv_c,
            MAX_PLAINTEXT_LEN,
            &mut scratch,
        ),
        "advance CV",
    );
    assert_eq!(m.phase, Phase::ExpectServerFinished);
    if target_phase == Phase::ExpectServerFinished {
        return (m, send_c, recv_c);
    }

    let _s5 = must_ok(
        m.handle_message(
            fx.valid_fin.as_slice(),
            &verifier,
            &mut send_c,
            &mut recv_c,
            MAX_PLAINTEXT_LEN,
            &mut scratch,
        ),
        "advance Fin",
    );
    assert_eq!(m.phase, Phase::Connected);
    (m, send_c, recv_c)
}

#[test]
fn fuzz_tls13_all_handshake_phases_direct() {
    let fx = build_valid_handshake_fixture();
    let mut rng = SplitMix64::new(0xB1A2_E844_6F02_0004);
    let mut scratch = [0u8; 2_560];
    let mut msg_buf = [0u8; 1_280];

    let all_types: [u8; 11] = [0, 1, 2, 4, 8, 11, 13, 15, 20, 24, 255];

    // Seed messages for each phase (phase, expected_type, valid_seed_slice).
    let phases: [(Phase, u8, &[u8]); 7] = [
        (Phase::ExpectServerHello, 2, fx.valid_sh.as_slice()),
        (Phase::ExpectEncryptedExtensions, 8, fx.valid_ee.as_slice()),
        (Phase::ExpectCertificateOrRequest, 13, fx.valid_cr.as_slice()),
        (Phase::ExpectCertificate, 11, fx.valid_cert.as_slice()),
        (Phase::ExpectCertificateVerify, 15, fx.valid_cv.as_slice()),
        (Phase::ExpectServerFinished, 20, fx.valid_fin.as_slice()),
        (Phase::Connected, 4, &[4, 0, 0, 14, 0, 0, 0, 60, 1, 2, 3, 4, 0, 0, 1, 0xAA, 0, 0]),
    ];

    let mut total_cases = 0usize;
    let mut total_errs = 0usize;

    for &(phase, expected_type, seed) in &phases {
        // 200 deterministic adversarial cases per phase (1,400 handshake-state fuzz cases total).
        for iter in 0..200usize {
            let (mut m, mut send_c, mut recv_c) = advance_machine_to_phase(&fx, phase);
            let len = match iter % 4 {
                0 => {
                    // Mutate valid seed message while preserving handshake type header so we dive
                    // deep into that specific message parser's inner length/field decoding.
                    let s_len = seed.len().min(msg_buf.len());
                    msg_buf[..s_len].copy_from_slice(&seed[..s_len]);
                    let mut n = s_len;
                    mutate_buffer(&mut rng, &mut msg_buf, &mut n);
                    if n >= 4 {
                        msg_buf[0] = expected_type;
                        msg_buf[1..4]
                            .copy_from_slice(&must_ok(u24_bytes(n - 4), "mutated length"));
                    }
                    n
                }
                1 => {
                    // Pure bit-flip/truncation/length-extension including header corruption.
                    let s_len = seed.len().min(msg_buf.len());
                    msg_buf[..s_len].copy_from_slice(&seed[..s_len]);
                    let mut n = s_len;
                    mutate_buffer(&mut rng, &mut msg_buf, &mut n);
                    n
                }
                2 => {
                    // Random body wrapped under the expected handshake type (or KeyUpdate in Connected).
                    let body_len = rng.range(192);
                    let mt = if phase == Phase::Connected && (iter & 1) == 0 {
                        24 // KeyUpdate
                    } else {
                        expected_type
                    };
                    msg_buf[0] = mt;
                    msg_buf[1..4]
                        .copy_from_slice(&must_ok(u24_bytes(body_len), "random body length"));
                    rng.fill_bytes(&mut msg_buf[4..4 + body_len]);
                    4 + body_len
                }
                _ => {
                    // Unexpected handshake message type or short (<4 byte) message.
                    let n = rng.range(48);
                    rng.fill_bytes(&mut msg_buf[..n]);
                    if n > 0 {
                        msg_buf[0] = all_types[rng.range(all_types.len())];
                    }
                    n
                }
            };
            assert!(len <= msg_buf.len());

            let verifier = crate::RootStoreVerifier(&fx.roots);
            let res = m.handle_message(
                &msg_buf[..len],
                &verifier,
                &mut send_c,
                &mut recv_c,
                MAX_PLAINTEXT_LEN,
                &mut scratch,
            );
            if res.is_err() {
                total_errs += 1;
            }
            total_cases += 1;
        }
    }

    assert_eq!(total_cases, 1_400);
    assert!(total_errs > 1_100, "mutated handshake messages should overwhelmingly be rejected");

    // Also fuzz `verify_certificate_verify_sig` directly across mutated signatures & schemes.
    let schemes = [
        SignatureScheme::Ed25519,
        SignatureScheme::EcdsaSecp256r1Sha256,
        SignatureScheme::EcdsaSecp384r1Sha384,
        SignatureScheme::RsaPssRsaeSha256,
        SignatureScheme::RsaPssRsaeSha384,
        SignatureScheme::RsaPssRsaeSha512,
    ];
    let mut sig_buf = [0u8; 256];
    let mut sig_rejects = 0usize;
    for iter in 0..300usize {
        let slen = rng.range(sig_buf.len() + 1);
        rng.fill_bytes(&mut sig_buf[..slen]);
        let scheme = schemes[iter % schemes.len()];
        if !verify_certificate_verify_sig(&fx.leaf_owned_pk, scheme, &fx.cv_hash, &sig_buf[..slen])
        {
            sig_rejects += 1;
        }
    }
    assert_eq!(sig_rejects, 300, "random CertificateVerify signatures must never verify");
}
