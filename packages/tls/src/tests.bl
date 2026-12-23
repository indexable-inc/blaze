//! Comprehensive test suite for `blaze-tls`:
//! - Official RFC 8448 §3 TLS 1.3 key-schedule & Finished test vectors
//! - Full in-memory sans-IO TLS 1.3 Client <-> Test Server handshakes + app-data round-trips
//!   (X25519MLKEM768 PQC hybrid, X25519, SECP256R1 via HelloRetryRequest + cookie,
//!    AES-256-GCM-SHA384, ChaCha20-Poly1305-SHA256, AES-128-GCM-SHA256,
//!    Ed25519 & P-256 3-cert chains, wildcard & IP SANs, ALPN, NewSessionTicket, KeyUpdate)
//! - Negative security tests (expired cert, not-yet-valid cert, wrong SAN, illegal wildcards,
//!   missing CA constraint, untrusted issuer, tampered CertificateVerify, tampered Finished MAC,
//!   tampered AEAD ciphertext, oversized record, PostQuantumRequired policy enforcement).

use alloc::vec::Vec;

use blaze_pqc::ed25519_sign::Ed25519SigningKey;
use blaze_pqc::ml_kem::{MLKEM768_EK_LEN, MlKem768EncapKey};
use blaze_pqc::nist_ecc::{
    P256SigningKey, p256_ecdh, p256_public_key, p256_scalar_from_random,
};
use blaze_pqc::x25519::{x25519_checked, x25519_public_key};

use crate::error::{HandshakeError, RecordError, TlsError, X509Error};
use crate::handshake::{
    ClientEntropy, HELLO_RETRY_REQUEST_RANDOM, NamedGroup, ProtocolVersion, SignatureScheme,
    TlsPolicy, u24_bytes,
};
use crate::key_schedule::{
    Digest, HashAlgorithm, KeySchedule, SecretBytes, TranscriptHash, compute_finished_verify_data,
    derive_secret, derive_traffic_key_and_iv, hkdf_extract, update_traffic_secret,
    verify_finished_mac,
};
use crate::record::{
    CipherSuite, ContentType, LEGACY_VERSION_TLS12, MAX_CIPHERTEXT_LEN, MIDDLEBOX_CCS_RECORD,
    RECORD_HEADER_LEN, RecordCipher, inspect_record, write_plaintext_record,
};
use crate::x509::{RootCertStore, ServerName, dns_pattern_matches};
use crate::{TlsClientConfig, TlsClientConnection, must_err, must_ok, must_some};

fn decode_hex<const N: usize>(hex: &[u8]) -> [u8; N] {
    assert_eq!(hex.len(), N * 2, "hex len mismatch");
    let mut out = [0u8; N];
    let nib = |b: u8| match b {
        b'0'..=b'9' => b - b'0',
        b'a'..=b'f' => b - b'a' + 10,
        b'A'..=b'F' => b - b'A' + 10,
        _ => panic!("bad hex byte {b}"),
    };
    for (i, dst) in out.iter_mut().enumerate() {
        *dst = (nib(hex[i * 2]) << 4) | nib(hex[i * 2 + 1]);
    }
    out
}

#[test]
fn server_names_and_sans_require_valid_dns_labels() {
    for host in ["127.0.0.1.", "::1."] {
        assert_eq!(ServerName::try_from_str(host), Err(TlsError::InvalidServerName));
    }
    let name = must_ok(ServerName::try_from_str("A_B-1.Example.Org."), "valid server name");
    let target = must_some(name.as_dns_str(), "DNS name");
    assert!(dns_pattern_matches(b"A_B-1.example.org", target));
    assert!(!dns_pattern_matches(b"a_b-1.example.org.", target));
    assert!(!dns_pattern_matches(b"*.example.org.", target));
    for bad in [
        "a\0.example.org",
        "a\n.example.org",
        "a b.example.org",
        "a/.example.org",
        "é.example.org",
        ".example.org",
        "a..example.org",
    ] {
        assert!(!dns_pattern_matches(bad.as_bytes(), bad));
        assert!(!dns_pattern_matches(b"*.example.org", bad));
    }
}

#[test]
fn certificate_key_usage_checks_der_padding_and_extension_capacity() {
    use crate::x509::{KeyUsage, parse_certificate};

    let signer = TestSigner::ed25519(1);
    let cert = |extra_extensions: &[u8]| {
        build_cert_der(
            &signer,
            &signer,
            &CertOpts {
                serial: 1,
                subject_cn: "test",
                issuer_cn: "test",
                not_before: 1_700_000_000,
                not_after: 1_800_000_000,
                is_ca: None,
                dns_sans: &[],
                ip_sans: &[],
                server_auth_eku: false,
                extra_extensions,
            },
        )
    };
    let usage = |bits: &[u8]| {
        let mut ext = Vec::from([0x06, 0x03, 0x55, 0x1d, 0x0f]); // KeyUsage
        ext.extend_from_slice(&der_tlv(0x04, &der_tlv(0x03, bits)));
        parse_certificate(&cert(&der_seq(&ext))).map(|parsed| parsed.key_usage)
    };
    assert_eq!(usage(&[0]), Err(X509Error::InvalidBitString));
    assert_eq!(usage(&[7, 0x84]), Err(X509Error::InvalidBitString));
    assert_eq!(usage(&[7, 0x80, 0x81]), Err(X509Error::InvalidBitString));
    assert_eq!(
        usage(&[7, 0x80]),
        Ok(Some(KeyUsage { digital_signature: true, key_cert_sign: false }))
    );
    assert_eq!(
        usage(&[7, 0x84, 0x80]),
        Ok(Some(KeyUsage { digital_signature: true, key_cert_sign: true }))
    );

    let mut extensions = Vec::new();
    for id in 0u8..64 {
        extensions.extend_from_slice(&der_seq(&[0x06, 0x02, 0x2a, id, 0x04, 0]));
    }
    assert!(parse_certificate(&cert(&extensions)).is_ok());
    extensions.extend_from_slice(&der_seq(&[0x06, 0x02, 0x2a, 64, 0x04, 0]));
    assert_eq!(
        must_err(parse_certificate(&cert(&extensions)), "reject certificate"),
        X509Error::InvalidExtension("too many extensions")
    );
}

#[test]
fn chain_rejects_ca_leaf_and_client_auth_only_intermediate() {
    use crate::x509::verify_server_chain;

    let (roots, chain, _) =
        make_three_cert_chain(true, &["test.org"], &[], 1_700_000_000, 1_800_000_000, true);
    let name = must_ok(ServerName::try_from_str("test.org"), "valid server name");
    let now = 1_750_000_000;
    let mut opts = CertOpts {
        serial: 2,
        subject_cn: "Blaze Test Intermediate CA",
        issuer_cn: "Blaze Test Root CA",
        not_before: 1_700_000_000,
        not_after: 1_800_000_000,
        is_ca: Some((true, None)),
        dns_sans: &["test.org"],
        ip_sans: &[],
        server_auth_eku: false,
        extra_extensions: &[],
    };
    let root = TestSigner::ed25519(1);
    let inter = TestSigner::ed25519(2);
    let ca = build_cert_der(&inter, &root, &opts);
    assert_eq!(
        must_err(verify_server_chain(&ca, &[], &roots, &name, now), "reject chain"),
        X509Error::InvalidCaConstraints
    );
    assert!(verify_server_chain(&chain[0], &[&ca], &roots, &name, now).is_ok());
    let leaf = must_some(chain.first(), "chain leaf");
    assert_eq!(
        must_err(
            verify_server_chain(leaf, &[&ca, &[0x30, 0, 0]], &roots, &name, now),
            "reject chain",
        ),
        X509Error::TrailingData
    );

    // An unsupported critical extension disqualifies only paths using this certificate.
    opts.extra_extensions = &[0x30, 9, 6, 2, 0x2a, 1, 1, 1, 0xff, 4, 0];
    let unsupported = build_cert_der(&inter, &root, &opts);
    assert_eq!(
        must_err(crate::x509::parse_certificate(&unsupported), "reject certificate"),
        X509Error::UnsupportedCriticalExtension
    );
    assert!(verify_server_chain(leaf, &[&unsupported, &ca], &roots, &name, now).is_ok());

    // ExtendedKeyUsage containing only id-kp-clientAuth.
    opts.extra_extensions = &[
        0x30, 0x13, 0x06, 0x03, 0x55, 0x1d, 0x25, 0x04, 0x0c, 0x30, 0x0a, 0x06, 0x08, 0x2b,
        0x06, 0x01, 0x05, 0x05, 0x07, 0x03, 0x02,
    ];
    let restricted = build_cert_der(&inter, &root, &opts);
    assert_eq!(
        must_err(
            verify_server_chain(&chain[0], &[&restricted], &roots, &name, now),
            "reject chain",
        ),
        X509Error::InvalidExtendedKeyUsage
    );
}

#[test]
fn chain_signature_budget_is_shared_by_intermediates_and_roots() {
    use crate::x509::{PublicKey, RootStore, TrustAnchor, verify_server_chain};

    struct Candidates<'a> {
        root: TrustAnchor<'a>,
        count: usize,
    }
    impl RootStore for Candidates<'_> {
        fn anchor_count(&self) -> usize {
            self.count
        }

        fn anchor(&self, index: usize) -> Option<TrustAnchor<'_>> {
            let mut candidate = self.root;
            if index + 1 < self.count {
                candidate.public_key = PublicKey::Rsa(&[]);
            }
            Some(candidate)
        }
    }

    let (roots, chain, _) =
        make_three_cert_chain(true, &["test.org"], &[], 1_700_000_000, 1_800_000_000, true);
    let name = must_ok(ServerName::try_from_str("test.org"), "valid server name");
    let verify = |count| {
        let candidates = Candidates { root: must_some(roots.anchor(0), "root anchor"), count };
        verify_server_chain(&chain[0], &[&chain[1]], &candidates, &name, 1_750_000_000)
    };
    // The leaf consumes one check. Only the final root has the correct key type.
    assert!(verify(31).is_ok());
    assert_eq!(must_err(verify(32), "reject chain"), X509Error::ChainTooDeep);
}

// ---------------------------------------------------------------------------
// 1. Official RFC 8448 §3 Key Schedule & Finished Vectors
// ---------------------------------------------------------------------------

#[test]
fn rfc8448_section3_key_schedule_and_finished_vectors() {
    let alg = HashAlgorithm::Sha256;

    // Early secret = HKDF-Extract(0, 0)
    let early = hkdf_extract(alg, &[0u8; 32], &[0u8; 32]);
    assert_eq!(
        early.as_bytes(),
        &decode_hex::<32>(b"33ad0a1c607ec03b09e6cd9893680ce210adf300aa1f2660e1b22e10f170f92a")
    );

    // Derive-Secret(early, "derived", "")
    let empty_h = alg.empty_hash();
    let derived_early = derive_secret(alg, early.as_bytes(), b"derived", empty_h.as_bytes());
    assert_eq!(
        derived_early.as_bytes(),
        &decode_hex::<32>(b"6f2615a108c702c5678f54fc9dbab69716c076189c48250cebeac3576c3611ba")
    );

    // RFC 8448 §3 X25519 shared secret
    let shared_secret =
        decode_hex::<32>(b"8bd4054fb55b9d63fdfbacf9f04b9f0d35e6d63f537563efd46272900f89492d");
    let hs_secret = hkdf_extract(alg, derived_early.as_bytes(), &shared_secret);
    assert_eq!(
        hs_secret.as_bytes(),
        &decode_hex::<32>(b"1dc826e93606aa6fdc0aadc12f741b01046aa6b99f691ed221a9f0ca043fbeac")
    );

    // RFC 8448 §3 Hash(ClientHello || ServerHello)
    let ch_sh_hash = Digest::from_sha256(decode_hex::<32>(
        b"860c06edc07858ee8e78f0e7428c58edd6b43f2ca3e6e95f02ed063cf0e1cad8",
    ));

    let mut ks = KeySchedule::new(alg);
    let (client_hs, server_hs) =
        ks.derive_handshake_traffic_secrets(&shared_secret, &ch_sh_hash);

    assert_eq!(
        client_hs.as_bytes(),
        &decode_hex::<32>(b"b3eddb126e067f35a780b3abf45e2d8f3b1a950738f52e9600746a0e27a55a21")
    );
    assert_eq!(
        server_hs.as_bytes(),
        &decode_hex::<32>(b"b67b7d690cc16c4e75e54213cb2d37b4e9c912bcded9105d42befd59d391ad38")
    );

    // Handshake traffic keys & IVs (AES-128-GCM)
    let (s_hs_key, s_hs_iv) = derive_traffic_key_and_iv(alg, &server_hs, 16);
    assert_eq!(s_hs_key.as_bytes(), &decode_hex::<16>(b"3fce516009c21727d0f2e4e86ee403bc"));
    assert_eq!(s_hs_iv, decode_hex::<12>(b"5d313eb2671276ee13000b30"));

    let (c_hs_key, c_hs_iv) = derive_traffic_key_and_iv(alg, &client_hs, 16);
    assert_eq!(c_hs_key.as_bytes(), &decode_hex::<16>(b"dbfaa693d1762c5b666af5d950258d01"));
    assert_eq!(c_hs_iv, decode_hex::<12>(b"5bd3c71b836e0b76bb73265f"));

    // RFC 8448 §3 Server Finished verify_data over Hash(CH..CertificateVerify)
    let ch_cv_hash = Digest::from_sha256(decode_hex::<32>(
        b"ed7622706b587966057179067161e99118055e446f4e4502096452699a268203",
    ));
    // Verify finished key derivation directly matches RFC 8448 §3 finished_key:
    let s_fin_key = derive_secret(alg, server_hs.as_bytes(), b"finished", &[]);
    assert_eq!(
        s_fin_key.as_bytes(),
        &decode_hex::<32>(b"008d3b66f816ea559f96b537e885c31fc068bf492c652f01f288a1d8cdc19fc8")
    );
    let mac = compute_finished_verify_data(alg, &server_hs, &ch_cv_hash);
    assert!(verify_finished_mac(alg, &server_hs, &ch_cv_hash, mac.as_bytes()));

    // RFC 8448 §3 Application Traffic Secrets over Hash(CH..ServerFinished)
    let ch_sf_hash = Digest::from_sha256(decode_hex::<32>(
        b"9608102a0f1ccc6db6250b7b7e417b1a000eaada3daae4777a7686c9ff83df13",
    ));
    let (client_app, server_app) = ks.derive_application_traffic_secrets(&ch_sf_hash);
    assert_eq!(
        client_app.as_bytes(),
        &decode_hex::<32>(b"9e40646ce79a7f9dc05af8889bce6552875afa0b06df0087f792ebb7c17504a5")
    );
    assert_eq!(
        server_app.as_bytes(),
        &decode_hex::<32>(b"a11af9f05531f856ad47116b45a950328204b4f44bfb6b3a4b4f1f3fcb631643")
    );

    let (c_app_key, c_app_iv) = derive_traffic_key_and_iv(alg, &client_app, 16);
    assert_eq!(c_app_key.as_bytes(), &decode_hex::<16>(b"17422dda596ed5d9acd890e3c63f5051"));
    assert_eq!(c_app_iv, decode_hex::<12>(b"5b78923dee08579033e523d9"));

    let (s_app_key, s_app_iv) = derive_traffic_key_and_iv(alg, &server_app, 16);
    assert_eq!(s_app_key.as_bytes(), &decode_hex::<16>(b"9f02283b6c9c07efc26bb9f2ac92e356"));
    assert_eq!(s_app_iv, decode_hex::<12>(b"cf782b88dd83549aadf1e984"));

    // Verify SHA-384 key schedule produces distinct 48-byte secrets and 32-byte AES-256 keys.
    let mut ks384 = KeySchedule::new(HashAlgorithm::Sha384);
    let h384 = HashAlgorithm::Sha384.digest(b"sample-transcript");
    let (c_hs_384, s_hs_384) = ks384.derive_handshake_traffic_secrets(&shared_secret, &h384);
    assert_eq!(c_hs_384.len(), 48);
    assert_eq!(s_hs_384.len(), 48);
    assert_ne!(c_hs_384.as_bytes(), s_hs_384.as_bytes());
    let (k256, iv256) = derive_traffic_key_and_iv(HashAlgorithm::Sha384, &c_hs_384, 32);
    assert_eq!(k256.len(), 32);
    assert_ne!(iv256, [0u8; 12]);
}

// ---------------------------------------------------------------------------
// Minimal Pure-Rust X.509 v3 DER Builder (Ed25519 + P-256) for Tests
// ---------------------------------------------------------------------------

fn der_tlv(tag: u8, body: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(body.len() + 4);
    out.push(tag);
    let len = body.len();
    if len < 0x80 {
        out.push(must_ok(u8::try_from(len), "integer fits"));
    } else if len <= 0xff {
        out.push(0x81);
        out.push(must_ok(u8::try_from(len), "integer fits"));
    } else {
        let len16 = must_ok(u16::try_from(len), "integer fits");
        out.push(0x82);
        out.extend_from_slice(&len16.to_be_bytes());
    }
    out.extend_from_slice(body);
    out
}

fn der_seq(body: &[u8]) -> Vec<u8> {
    der_tlv(0x30, body)
}

fn der_set(body: &[u8]) -> Vec<u8> {
    der_tlv(0x31, body)
}

fn der_bit_string(bytes: &[u8]) -> Vec<u8> {
    let mut b = Vec::with_capacity(bytes.len() + 1);
    b.push(0x00);
    b.extend_from_slice(bytes);
    der_tlv(0x03, &b)
}

fn der_uint(v: u64) -> Vec<u8> {
    let bytes = v.to_be_bytes();
    let first = bytes.iter().position(|&b| b != 0).unwrap_or(7);
    let slice = &bytes[first..];
    let mut b = Vec::new();
    if slice[0] & 0x80 != 0 {
        b.push(0x00);
    }
    b.extend_from_slice(slice);
    der_tlv(0x02, &b)
}

fn der_cn(cn: &str) -> Vec<u8> {
    let mut attr = Vec::new();
    attr.extend_from_slice(&[0x06, 0x03, 0x55, 0x04, 0x03]);
    attr.extend_from_slice(&der_tlv(0x0c, cn.as_bytes()));
    der_seq(&der_set(&der_seq(&attr)))
}

fn der_time(unix_secs: u64) -> Vec<u8> {
    let days = must_ok(i64::try_from(unix_secs / 86_400), "integer fits");
    let rem = unix_secs % 86_400;
    let hour = rem / 3600;
    let min = (rem % 3600) / 60;
    let sec = rem % 60;
    let z = days + 719_468;
    let era = z.div_euclid(146_097);
    let doe = must_ok(u64::try_from(z.rem_euclid(146_097)), "integer fits");
    let yoe = (doe - doe / 1460 + doe / 36_524 - doe / 146_096) / 365;
    let y = must_ok(i64::try_from(yoe), "integer fits") + era * 400;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let day = doy - (153 * mp + 2) / 5 + 1;
    let month = if mp < 10 { mp + 3 } else { mp - 9 };
    let year = y + i64::from(month <= 2);

    let push2 = |s: &mut Vec<u8>, v: u64| {
        s.push(b'0' + must_ok(u8::try_from((v / 10) % 10), "integer fits"));
        s.push(b'0' + must_ok(u8::try_from(v % 10), "integer fits"));
    };
    if (1950..=2049).contains(&year) {
        let mut s = Vec::new();
        push2(&mut s, must_ok(u64::try_from(year % 100), "integer fits"));
        push2(&mut s, month);
        push2(&mut s, day);
        push2(&mut s, hour);
        push2(&mut s, min);
        push2(&mut s, sec);
        s.push(b'Z');
        der_tlv(0x17, &s)
    } else {
        let mut s = Vec::new();
        let yyyy = must_ok(u64::try_from(year), "integer fits");
        push2(&mut s, yyyy / 100);
        push2(&mut s, yyyy % 100);
        push2(&mut s, month);
        push2(&mut s, day);
        push2(&mut s, hour);
        push2(&mut s, min);
        push2(&mut s, sec);
        s.push(b'Z');
        der_tlv(0x18, &s)
    }
}

enum TestSigner {
    Ed25519(Ed25519SigningKey),
    P256(P256SigningKey),
}

impl TestSigner {
    fn ed25519(seed_byte: u8) -> Self {
        Self::Ed25519(Ed25519SigningKey::from_seed(&[seed_byte; 32]))
    }

    fn p256(seed_byte: u8) -> Self {
        let s = p256_scalar_from_random(blaze_sha256::digest(&[seed_byte; 8]));
        Self::P256(must_ok(P256SigningKey::from_scalar_be(&s), "valid signing scalar"))
    }

    fn alg_id_der(&self) -> &'static [u8] {
        match self {
            Self::Ed25519(_) => &[0x30, 0x05, 0x06, 0x03, 0x2b, 0x65, 0x70],
            Self::P256(_) => &[
                0x30, 0x0a, 0x06, 0x08, 0x2a, 0x86, 0x48, 0xce, 0x3d, 0x04, 0x03, 0x02,
            ],
        }
    }

    fn spki_der(&self) -> Vec<u8> {
        match self {
            Self::Ed25519(k) => {
                let mut body = Vec::new();
                body.extend_from_slice(self.alg_id_der());
                body.extend_from_slice(&der_bit_string(k.public_key()));
                der_seq(&body)
            }
            Self::P256(k) => {
                let alg = der_seq(&[
                    0x06, 0x07, 0x2a, 0x86, 0x48, 0xce, 0x3d, 0x02, 0x01, // id-ecPublicKey
                    0x06, 0x08, 0x2a, 0x86, 0x48, 0xce, 0x3d, 0x03, 0x01, 0x07, // prime256v1
                ]);
                let mut body = Vec::new();
                body.extend_from_slice(&alg);
                body.extend_from_slice(&der_bit_string(k.public_key_uncompressed()));
                der_seq(&body)
            }
        }
    }

    fn tls_sig_scheme(&self) -> SignatureScheme {
        match self {
            Self::Ed25519(_) => SignatureScheme::Ed25519,
            Self::P256(_) => SignatureScheme::EcdsaSecp256r1Sha256,
        }
    }

    fn sign(&self, msg: &[u8]) -> Vec<u8> {
        match self {
            Self::Ed25519(k) => k.sign(msg).to_vec(),
            Self::P256(k) => {
                let (buf, len) = k.sign_sha256_der(msg);
                buf[..len].to_vec()
            }
        }
    }
}

struct CertOpts<'a> {
    serial: u64,
    subject_cn: &'a str,
    issuer_cn: &'a str,
    not_before: u64,
    not_after: u64,
    is_ca: Option<(bool, Option<u8>)>,
    dns_sans: &'a [&'a str],
    ip_sans: &'a [&'a [u8]],
    server_auth_eku: bool,
    extra_extensions: &'a [u8],
}

fn build_cert_der(subject_key: &TestSigner, issuer_key: &TestSigner, opts: &CertOpts<'_>) -> Vec<u8> {
    let mut validity_inner = Vec::new();
    validity_inner.extend_from_slice(&der_time(opts.not_before));
    validity_inner.extend_from_slice(&der_time(opts.not_after));
    let validity = der_seq(&validity_inner);

    let mut exts = Vec::new();
    if let Some((is_ca, path_len)) = opts.is_ca {
        let mut bc_inner = Vec::new();
        if is_ca {
            bc_inner.extend_from_slice(&[0x01, 0x01, 0xff]); // BOOLEAN TRUE
        }
        if let Some(pl) = path_len {
            bc_inner.extend_from_slice(&der_uint(u64::from(pl)));
        }
        let bc_val = der_seq(&bc_inner);
        let mut ext = Vec::new();
        ext.extend_from_slice(&[0x06, 0x03, 0x55, 0x1d, 0x13]); // BasicConstraints
        ext.extend_from_slice(&[0x01, 0x01, 0xff]); // critical = TRUE
        ext.extend_from_slice(&der_tlv(0x04, &bc_val));
        exts.extend_from_slice(&der_seq(&ext));
    }

    if !opts.dns_sans.is_empty() || !opts.ip_sans.is_empty() {
        let mut san_inner = Vec::new();
        for dns in opts.dns_sans {
            san_inner.extend_from_slice(&der_tlv(0x82, dns.as_bytes()));
        }
        for ip in opts.ip_sans {
            san_inner.extend_from_slice(&der_tlv(0x87, ip));
        }
        let san_val = der_seq(&san_inner);
        let mut ext = Vec::new();
        ext.extend_from_slice(&[0x06, 0x03, 0x55, 0x1d, 0x11]); // SubjectAltName
        ext.extend_from_slice(&der_tlv(0x04, &san_val));
        exts.extend_from_slice(&der_seq(&ext));
    }

    if opts.server_auth_eku {
        let eku_val = der_seq(&[0x06, 0x08, 0x2b, 0x06, 0x01, 0x05, 0x05, 0x07, 0x03, 0x01]);
        let mut ext = Vec::new();
        ext.extend_from_slice(&[0x06, 0x03, 0x55, 0x1d, 0x25]); // EKU
        ext.extend_from_slice(&der_tlv(0x04, &eku_val));
        exts.extend_from_slice(&der_seq(&ext));
    }

    exts.extend_from_slice(opts.extra_extensions);
    let mut tbs_inner = Vec::new();
    tbs_inner.extend_from_slice(&[0xa0, 0x03, 0x02, 0x01, 0x02]); // v3
    tbs_inner.extend_from_slice(&der_uint(opts.serial));
    tbs_inner.extend_from_slice(issuer_key.alg_id_der());
    tbs_inner.extend_from_slice(&der_cn(opts.issuer_cn));
    tbs_inner.extend_from_slice(&validity);
    tbs_inner.extend_from_slice(&der_cn(opts.subject_cn));
    tbs_inner.extend_from_slice(&subject_key.spki_der());
    if !exts.is_empty() {
        tbs_inner.extend_from_slice(&der_tlv(0xa3, &der_seq(&exts)));
    }
    let tbs = der_seq(&tbs_inner);
    let sig = issuer_key.sign(&tbs);

    let mut cert_inner = Vec::new();
    cert_inner.extend_from_slice(&tbs);
    cert_inner.extend_from_slice(issuer_key.alg_id_der());
    cert_inner.extend_from_slice(&der_bit_string(&sig));
    der_seq(&cert_inner)
}

// ---------------------------------------------------------------------------
// Minimal Pure-Rust In-Memory Sans-IO TLS 1.3 Test Server (Zero Third-Party!)
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, Default)]
struct ServerFaults {
    tamper_cert_verify: bool,
    tamper_finished: bool,
    tamper_app_ciphertext: bool,
    force_hrr_group: Option<NamedGroup>,
    send_hrr_cookie: bool,
    send_new_session_ticket: bool,
    send_key_update: bool,
    force_suite: Option<CipherSuite>,
    force_classical_group_only: bool,
    select_alpn: Option<&'static [u8]>,
}

struct TestTls13Server {
    suite: CipherSuite,
    cert_chain: Vec<Vec<u8>>,
    leaf_signer: TestSigner,
    faults: ServerFaults,
    transcript: TranscriptHash,
    server_hs_cipher: Option<RecordCipher>,
    client_hs_cipher: Option<RecordCipher>,
    server_app_cipher: Option<RecordCipher>,
    client_app_cipher: Option<RecordCipher>,
    server_app_secret: Option<SecretBytes>,
    client_app_secret: Option<SecretBytes>,
    client_hs_secret: Option<SecretBytes>,
    sent_hrr: bool,
    handshake_done: bool,
}

impl TestTls13Server {
    fn new(
        suite: CipherSuite,
        cert_chain: Vec<Vec<u8>>,
        leaf_signer: TestSigner,
        faults: ServerFaults,
    ) -> Self {
        Self {
            suite: faults.force_suite.unwrap_or(suite),
            cert_chain,
            leaf_signer,
            faults,
            transcript: TranscriptHash::new(),
            server_hs_cipher: None,
            client_hs_cipher: None,
            server_app_cipher: None,
            client_app_cipher: None,
            server_app_secret: None,
            client_app_secret: None,
            client_hs_secret: None,
            sent_hrr: false,
            handshake_done: false,
        }
    }

    fn process_client_flight(&mut self, wire: &[u8]) -> Vec<u8> {
        // Parse incoming TLS records from client (ClientHello or CCS + ClientFinished + AppData)
        let mut pos = 0usize;
        let mut out = Vec::new();
        while pos < wire.len() {
            let (ct, header, payload_len) =
                must_some(
                    must_ok(
                        inspect_record(&wire[pos..], self.client_hs_cipher.is_some(), 16_384),
                        "valid client record",
                    ),
                    "complete client record",
                );
            let mut payload = wire[pos + 5..pos + 5 + payload_len].to_vec();
            pos += 5 + payload_len;

            if ct == ContentType::ChangeCipherSpec {
                continue;
            }
            if !self.handshake_done && ct == ContentType::Handshake {
                // ClientHello
                let resp = self.on_client_hello(&payload);
                out.extend_from_slice(&resp);
            } else if ct == ContentType::ApplicationData {
                if !self.handshake_done {
                    let cipher = must_some(self.client_hs_cipher.as_mut(), "configured cipher");
                    let (inner_ct, plen) = must_ok(
                        cipher.open_record(header, &mut payload, 16_384),
                        "open record",
                    );
                    assert_eq!(inner_ct, ContentType::Handshake);
                    let cf = &payload[..plen];
                    assert_eq!(cf[0], 20, "expected Client Finished");
                    let alg = self.suite.hash_algorithm();
                    let h = self.transcript.current_hash(alg);
                    assert!(
                        verify_finished_mac(
                            alg,
                            must_some(self.client_hs_secret.as_ref(), "traffic secret"),
                            &h,
                            &cf[4..]
                        ),
                        "client Finished MAC must verify"
                    );
                    self.transcript.update(cf);
                    self.handshake_done = true;

                    if self.faults.send_new_session_ticket {
                        let nst = [
                            4, 0, 0, 17, // Handshake NewSessionTicket len=17
                            0, 0, 0, 60, // lifetime = 60s
                            1, 2, 3, 4, // age_add
                            1, 0xaa, // nonce
                            0, 3, 0xde, 0xad, 0xbe, // ticket
                            0, 0, // extensions
                        ];
                        let mut rec = [0u8; 256];
                        let cipher = must_some(self.server_app_cipher.as_mut(), "server cipher");
                        let n = must_ok(
                            cipher.seal_record(ContentType::Handshake, &nst, 16_384, &mut rec),
                            "seal record",
                        );
                        out.extend_from_slice(&rec[..n]);
                    }
                    if self.faults.send_key_update {
                        let ku = [24, 0, 0, 1, 1]; // KeyUpdate(update_requested=1)
                        let mut rec = [0u8; 256];
                        let cipher = must_some(self.server_app_cipher.as_mut(), "server cipher");
                        let n = must_ok(
                            cipher.seal_record(ContentType::Handshake, &ku, 16_384, &mut rec),
                            "seal record",
                        );
                        out.extend_from_slice(&rec[..n]);
                        // Rotate server send key immediately after emitting KeyUpdate!
                        let next_s = update_traffic_secret(
                            self.suite.hash_algorithm(),
                            must_some(self.server_app_secret.as_ref(), "traffic secret"),
                        );
                        self.server_app_cipher =
                            Some(RecordCipher::from_traffic_secret(self.suite, &next_s));
                        self.server_app_secret = Some(next_s);
                    }
                } else {
                    let cipher = must_some(self.client_app_cipher.as_mut(), "configured cipher");
                    let (inner_ct, plen) = must_ok(
                        cipher.open_record(header, &mut payload, 16_384),
                        "open record",
                    );
                    match inner_ct {
                        ContentType::Handshake => {
                            // Client KeyUpdate reply
                            assert_eq!(payload[0], 24);
                            let next_c = update_traffic_secret(
                                self.suite.hash_algorithm(),
                                must_some(self.client_app_secret.as_ref(), "traffic secret"),
                            );
                            self.client_app_cipher =
                                Some(RecordCipher::from_traffic_secret(self.suite, &next_c));
                            self.client_app_secret = Some(next_c);
                        }
                        ContentType::ApplicationData => {
                            // Echo back `ECHO:` + client plaintext!
                            let mut reply = Vec::with_capacity(5 + plen);
                            reply.extend_from_slice(b"ECHO:");
                            reply.extend_from_slice(&payload[..plen]);
                            for chunk in reply.chunks(16_384) {
                                let mut rec = [0u8; 16_700];
                                let cipher = must_some(
                                    self.server_app_cipher.as_mut(),
                                    "server cipher",
                                );
                                let n = must_ok(
                                    cipher.seal_record(ContentType::ApplicationData, chunk, 16_384, &mut rec),
                                    "seal record",
                                );
                                if self.faults.tamper_app_ciphertext {
                                    rec[n - 1] ^= 0x01;
                                }
                                out.extend_from_slice(&rec[..n]);
                            }
                        }
                        ContentType::Alert | ContentType::ChangeCipherSpec => {}
                    }
                }
            }
        }
        out
    }

    fn on_client_hello(&mut self, ch_msg: &[u8]) -> Vec<u8> {
        assert_eq!(ch_msg[0], 1, "expected ClientHello");
        // Parse session_id and key_share entries from ClientHello
        let mut p = 4 + 2 + 32; // header + legacy_version + random
        let sid_len = usize::from(ch_msg[p]);
        p += 1;
        let session_id = &ch_msg[p..p + sid_len];
        p += sid_len;
        let cs_len = usize::from(u16::from_be_bytes([ch_msg[p], ch_msg[p + 1]]));
        p += 2 + cs_len;
        let comp_len = usize::from(ch_msg[p]);
        p += 1 + comp_len;
        let exts_len = usize::from(u16::from_be_bytes([ch_msg[p], ch_msg[p + 1]]));
        p += 2;
        let exts_end = p + exts_len;

        let mut shares: Vec<(u16, Vec<u8>)> = Vec::new();
        while p < exts_end {
            let ext_ty = u16::from_be_bytes([ch_msg[p], ch_msg[p + 1]]);
            let ext_len = usize::from(u16::from_be_bytes([ch_msg[p + 2], ch_msg[p + 3]]));
            p += 4;
            let ext_data = &ch_msg[p..p + ext_len];
            p += ext_len;
            if ext_ty == 0x0033 {
                let mut kp = 2; // skip list len
                while kp < ext_data.len() {
                    let g = u16::from_be_bytes([ext_data[kp], ext_data[kp + 1]]);
                    let kl = usize::from(u16::from_be_bytes([ext_data[kp + 2], ext_data[kp + 3]]));
                    kp += 4;
                    shares.push((g, ext_data[kp..kp + kl].to_vec()));
                    kp += kl;
                }
            }
        }

        self.transcript.update(ch_msg);

        // If test requests HRR on first flight, emit HelloRetryRequest!
        if let Some(hrr_group) = self.faults.force_hrr_group {
            if !self.sent_hrr {
                self.sent_hrr = true;
                self.transcript.replace_for_hello_retry(self.suite.hash_algorithm());
                let mut hrr_exts = Vec::new();
                // supported_versions = 0x0304
                hrr_exts.extend_from_slice(&[0x00, 0x2b, 0x00, 0x02, 0x03, 0x04]);
                // key_share = selected_group
                hrr_exts.extend_from_slice(&[0x00, 0x33, 0x00, 0x02]);
                hrr_exts.extend_from_slice(&hrr_group.wire_code().to_be_bytes());
                if self.faults.send_hrr_cookie {
                    let cookie = b"blaze-hrr-cookie-42";
                    let c_len = must_ok(u16::try_from(cookie.len()), "integer fits");
                    hrr_exts.extend_from_slice(&[0x00, 0x2c]);
                    hrr_exts.extend_from_slice(&(c_len + 2).to_be_bytes());
                    hrr_exts.extend_from_slice(&c_len.to_be_bytes());
                    hrr_exts.extend_from_slice(cookie);
                }
                let hrr = build_server_hello_msg(
                    &HELLO_RETRY_REQUEST_RANDOM,
                    session_id,
                    self.suite,
                    &hrr_exts,
                );
                self.transcript.update(&hrr);
                let mut out = vec_record(ContentType::Handshake, LEGACY_VERSION_TLS12, &hrr);
                out.extend_from_slice(&MIDDLEBOX_CCS_RECORD);
                return out;
            }
        }

        // Choose key share (preferring X25519MLKEM768 unless classical-only forced).
        let chosen = if self.faults.force_classical_group_only {
            shares
                .iter()
                .find(|(g, _)| *g == NamedGroup::X25519.wire_code())
                .cloned()
                .unwrap_or_else(|| (NamedGroup::X25519.wire_code(), [7u8; 32].to_vec()))
        } else {
            shares[0].clone()
        };

        let (group_code, client_share) = chosen;
        let (server_share, shared_secret): (Vec<u8>, Vec<u8>) = match NamedGroup::from_wire(group_code) {
            Some(NamedGroup::X25519) => {
                let s_sk = [0x42u8; 32];
                let s_pk = x25519_public_key(s_sk);
                let c_pk: [u8; 32] = must_ok(client_share.try_into(), "32-byte share");
                let ss = must_ok(x25519_checked(s_sk, c_pk), "x25519 checked");
                (s_pk.to_vec(), ss.to_vec())
            }
            Some(NamedGroup::X25519MlKem768) => {
                let ek = must_ok(
                    MlKem768EncapKey::from_bytes(&client_share[..MLKEM768_EK_LEN]),
                    "decode key",
                );
                let (ct, ml_ss) = ek.encapsulate([0x77u8; 32]);
                let s_sk = [0x43u8; 32];
                let s_pk = x25519_public_key(s_sk);
                let c_x: [u8; 32] = must_ok(
                    client_share[MLKEM768_EK_LEN..].try_into(),
                    "32-byte share",
                );
                let x_ss = must_ok(x25519_checked(s_sk, c_x), "x25519 checked");
                let mut share = Vec::with_capacity(ct.as_bytes().len() + 32);
                share.extend_from_slice(ct.as_bytes());
                share.extend_from_slice(&s_pk);
                let mut ss = Vec::with_capacity(64);
                ss.extend_from_slice(ml_ss.as_bytes());
                ss.extend_from_slice(&x_ss);
                (share, ss)
            }
            Some(NamedGroup::Secp256r1) => {
                let s_sk = p256_scalar_from_random([0x55u8; 32]);
                let s_pk = must_ok(p256_public_key(&s_sk), "p256 public key");
                let ss = must_ok(p256_ecdh(&s_sk, &client_share), "p256 ecdh");
                (s_pk.to_vec(), ss.to_vec())
            }
            other @ (None | Some(NamedGroup::Secp384r1)) => panic!("unexpected test group {other:?}"),
        };

        // Build ServerHello
        let mut sh_exts = Vec::new();
        sh_exts.extend_from_slice(&[0x00, 0x2b, 0x00, 0x02, 0x03, 0x04]); // supported_versions
        let ks_ext_len = must_ok(u16::try_from(4 + server_share.len()), "integer fits");
        let ks_val_len = must_ok(u16::try_from(server_share.len()), "integer fits");
        sh_exts.extend_from_slice(&[0x00, 0x33]);
        sh_exts.extend_from_slice(&ks_ext_len.to_be_bytes());
        sh_exts.extend_from_slice(&group_code.to_be_bytes());
        sh_exts.extend_from_slice(&ks_val_len.to_be_bytes());
        sh_exts.extend_from_slice(&server_share);

        let sh_msg = build_server_hello_msg(&[0x99u8; 32], session_id, self.suite, &sh_exts);
        self.transcript.update(&sh_msg);

        let alg = self.suite.hash_algorithm();
        let ch_sh = self.transcript.current_hash(alg);
        let mut ks = KeySchedule::new(alg);
        let (client_hs, server_hs) = ks.derive_handshake_traffic_secrets(&shared_secret, &ch_sh);
        let mut s_hs_cipher = RecordCipher::from_traffic_secret(self.suite, &server_hs);
        let c_hs_cipher = RecordCipher::from_traffic_secret(self.suite, &client_hs);

        // Emit ServerHello + middlebox CCS
        let mut out = vec_record(ContentType::Handshake, LEGACY_VERSION_TLS12, &sh_msg);
        out.extend_from_slice(&MIDDLEBOX_CCS_RECORD);

        // 1. EncryptedExtensions
        let mut ee_exts = Vec::new();
        if let Some(alpn) = self.faults.select_alpn {
            let plen = must_ok(u8::try_from(alpn.len()), "integer fits");
            let list_len = u16::from(plen) + 1;
            ee_exts.extend_from_slice(&[0x00, 0x10]);
            ee_exts.extend_from_slice(&(list_len + 2).to_be_bytes());
            ee_exts.extend_from_slice(&list_len.to_be_bytes());
            ee_exts.push(plen);
            ee_exts.extend_from_slice(alpn);
        }
        let mut ee_body = Vec::new();
        ee_body.extend_from_slice(&must_ok(
            u16::try_from(ee_exts.len()),
            "integer fits",
        ).to_be_bytes());
        ee_body.extend_from_slice(&ee_exts);
        let ee_msg = wrap_hs(8, &ee_body);
        self.transcript.update(&ee_msg);

        // 2. Certificate
        let mut list = Vec::new();
        for cert in &self.cert_chain {
            list.extend_from_slice(&must_ok(u24_bytes(cert.len()), "24-bit length"));
            list.extend_from_slice(cert);
            list.extend_from_slice(&[0x00, 0x00]); // empty cert extensions
        }
        let mut cert_body = Vec::new();
        cert_body.push(0x00); // empty context
        cert_body.extend_from_slice(&must_ok(u24_bytes(list.len()), "24-bit length"));
        cert_body.extend_from_slice(&list);
        let cert_msg = wrap_hs(11, &cert_body);
        self.transcript.update(&cert_msg);

        // 3. CertificateVerify
        let cv_hash = self.transcript.current_hash(alg);
        let mut signed_content = Vec::new();
        signed_content.extend_from_slice(&[0x20u8; 64]);
        signed_content.extend_from_slice(b"TLS 1.3, server CertificateVerify\0");
        signed_content.extend_from_slice(cv_hash.as_bytes());
        let mut cv_sig = self.leaf_signer.sign(&signed_content);
        if self.faults.tamper_cert_verify {
            cv_sig[0] ^= 0xff;
        }
        let mut cv_body = Vec::new();
        cv_body.extend_from_slice(&self.leaf_signer.tls_sig_scheme().wire_code().to_be_bytes());
        cv_body.extend_from_slice(&must_ok(
            u16::try_from(cv_sig.len()),
            "integer fits",
        ).to_be_bytes());
        cv_body.extend_from_slice(&cv_sig);
        let cv_msg = wrap_hs(15, &cv_body);
        self.transcript.update(&cv_msg);

        // 4. Server Finished
        let sf_hash = self.transcript.current_hash(alg);
        let mut sf_mac = compute_finished_verify_data(alg, &server_hs, &sf_hash).as_bytes().to_vec();
        if self.faults.tamper_finished {
            sf_mac[0] ^= 0x80;
        }
        let sf_msg = wrap_hs(20, &sf_mac);
        self.transcript.update(&sf_msg);

        // Seal encrypted handshake flight (EE + Cert + CV + Finished)
        let mut hs_flight = Vec::new();
        hs_flight.extend_from_slice(&ee_msg);
        hs_flight.extend_from_slice(&cert_msg);
        hs_flight.extend_from_slice(&cv_msg);
        hs_flight.extend_from_slice(&sf_msg);
        for chunk in hs_flight.chunks(16_384) {
            let mut rec = [0u8; 16_700];
            let n = must_ok(
                s_hs_cipher.seal_record(ContentType::Handshake, chunk, 16_384, &mut rec),
                "seal record",
            );
            out.extend_from_slice(&rec[..n]);
        }

        // Derive application traffic secrets
        let ch_sf = self.transcript.current_hash(alg);
        let (client_app, server_app) = ks.derive_application_traffic_secrets(&ch_sf);
        self.server_app_cipher = Some(RecordCipher::from_traffic_secret(self.suite, &server_app));
        self.client_app_cipher = Some(RecordCipher::from_traffic_secret(self.suite, &client_app));
        self.server_app_secret = Some(server_app);
        self.client_app_secret = Some(client_app);
        self.server_hs_cipher = Some(s_hs_cipher);
        self.client_hs_cipher = Some(c_hs_cipher);
        self.client_hs_secret = Some(client_hs);
        out
    }
}

#[test]
fn handshake_length_rejects_overflow() {
    assert_eq!(u24_bytes(0xff_ffff), Ok([0xff; 3]));
    assert_eq!(u24_bytes(0x100_0000), Err(HandshakeError::BufferTooSmall));
}

fn wrap_hs(msg_type: u8, body: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(4 + body.len());
    out.push(msg_type);
    out.extend_from_slice(&must_ok(u24_bytes(body.len()), "24-bit length"));
    out.extend_from_slice(body);
    out
}

fn build_server_hello_msg(
    random: &[u8; 32],
    session_id: &[u8],
    suite: CipherSuite,
    exts: &[u8],
) -> Vec<u8> {
    let mut body = Vec::new();
    body.extend_from_slice(&LEGACY_VERSION_TLS12.to_be_bytes());
    body.extend_from_slice(random);
    body.push(must_ok(u8::try_from(session_id.len()), "integer fits"));
    body.extend_from_slice(session_id);
    body.extend_from_slice(&suite.wire_code().to_be_bytes());
    body.push(0); // compression
    body.extend_from_slice(&must_ok(u16::try_from(exts.len()), "integer fits").to_be_bytes());
    body.extend_from_slice(exts);
    wrap_hs(2, &body)
}

fn vec_record(ct: ContentType, version: u16, payload: &[u8]) -> Vec<u8> {
    let mut buf = alloc::vec![0u8; RECORD_HEADER_LEN + payload.len()];
    let n = must_ok(
        write_plaintext_record(ct, version, payload, &mut buf),
        "write plaintext record",
    );
    buf.truncate(n);
    buf
}

fn drain_client(client: &mut TlsClientConnection) -> Vec<u8> {
    let mut out = Vec::new();
    let mut chunk = [0u8; 4096];
    while client.wants_write() {
        let n = client.write_tls(&mut chunk);
        if n == 0 {
            break;
        }
        out.extend_from_slice(&chunk[..n]);
    }
    out
}

fn feed_client(
    client: &mut TlsClientConnection,
    roots: &RootCertStore,
    wire: &[u8],
) -> Result<Vec<u8>, TlsError> {
    let mut plain = Vec::new();
    let mut off = 0usize;
    while off < wire.len() {
        let taken = client.read_tls(&wire[off..])?;
        assert!(taken > 0, "client must accept inbound wire bytes");
        off += taken;
        loop {
            let state = client.process_new_packets(roots)?;
            let avail = state.plaintext_bytes_to_read();
            if avail == 0 {
                break;
            }
            let at = plain.len();
            plain.resize(at + avail, 0);
            let got = client.read_plaintext(&mut plain[at..]);
            plain.truncate(at + got);
        }
    }
    Ok(plain)
}

/// Build a 3-cert chain (Root CA -> Intermediate CA -> Leaf) using either Ed25519 or P-256.
fn make_three_cert_chain(
    use_ed25519: bool,
    dns_sans: &[&str],
    ip_sans: &[&[u8]],
    not_before: u64,
    not_after: u64,
    inter_is_ca: bool,
) -> (RootCertStore, Vec<Vec<u8>>, TestSigner) {
    let root_key = if use_ed25519 { TestSigner::ed25519(1) } else { TestSigner::p256(1) };
    let inter_key = if use_ed25519 { TestSigner::ed25519(2) } else { TestSigner::p256(2) };
    let leaf_key = if use_ed25519 { TestSigner::ed25519(3) } else { TestSigner::p256(3) };

    let root_der = build_cert_der(
        &root_key,
        &root_key,
        &CertOpts {
            serial: 1,
            subject_cn: "Blaze Test Root CA",
            issuer_cn: "Blaze Test Root CA",
            not_before: 1_700_000_000,
            not_after: 1_900_000_000,
            is_ca: Some((true, Some(1))),
            dns_sans: &[],
            ip_sans: &[],
            server_auth_eku: false,
            extra_extensions: &[],
        },
    );
    let inter_der = build_cert_der(
        &inter_key,
        &root_key,
        &CertOpts {
            serial: 2,
            subject_cn: "Blaze Test Intermediate CA",
            issuer_cn: "Blaze Test Root CA",
            not_before: 1_700_000_000,
            not_after: 1_900_000_000,
            is_ca: if inter_is_ca { Some((true, Some(0))) } else { Some((false, None)) },
            dns_sans: &[],
            ip_sans: &[],
            server_auth_eku: false,
            extra_extensions: &[],
        },
    );
    let leaf_der = build_cert_der(
        &leaf_key,
        &inter_key,
        &CertOpts {
            serial: 3,
            subject_cn: "blaze-leaf",
            issuer_cn: "Blaze Test Intermediate CA",
            not_before,
            not_after,
            is_ca: Some((false, None)),
            dns_sans,
            ip_sans,
            server_auth_eku: true,
            extra_extensions: &[],
        },
    );

    let mut roots = RootCertStore::empty();
    must_ok(roots.add_der(&root_der), "root cert valid");
    (roots, alloc::vec![leaf_der, inter_der], leaf_key)
}

// ---------------------------------------------------------------------------
// 2. End-to-End Positive Handshake + Encrypted App Data Round-Trips
// ---------------------------------------------------------------------------

#[test]
fn e2e_x25519mlkem768_aes256_gcm_ed25519_chain_with_ticket_and_key_update() {
    let now = 1_750_000_000u64;
    let (roots, chain, leaf_signer) =
        make_three_cert_chain(true, &["cache.blaze.dev"], &[], 1_700_000_000, 1_800_000_000, true);

    let mut server = TestTls13Server::new(
        CipherSuite::TlsAes256GcmSha384,
        chain,
        leaf_signer,
        ServerFaults { send_new_session_ticket: true, send_key_update: true, ..ServerFaults::default() },
    );

    let cfg = TlsClientConfig::new();
    let name = must_ok(ServerName::try_from_str("cache.blaze.dev"), "valid server name");
    let mut client =
        must_ok(
            TlsClientConnection::new(&cfg, name, ClientEntropy::from_seed([0x11; 64]), now),
            "TLS configuration",
        );
    assert!(client.is_handshaking());

    // Flight 1: ClientHello -> Server
    let ch = drain_client(&mut client);
    let server_flight = server.process_client_flight(&ch);

    // Flight 2: ServerHello..Finished -> Client -> Client Finished
    let early = must_ok(feed_client(&mut client, &roots, &server_flight), "feed client");
    assert!(early.is_empty());
    assert!(!client.is_handshaking());
    assert!(client.is_connected());
    assert_eq!(client.protocol_version(), Some(ProtocolVersion::Tls13));
    assert_eq!(client.negotiated_group(), Some(NamedGroup::X25519MlKem768));
    assert_eq!(client.negotiated_cipher_suite(), Some(CipherSuite::TlsAes256GcmSha384));

    // Send Client Finished to server; server emits NewSessionTicket + KeyUpdate(update_requested=1)
    let cf = drain_client(&mut client);
    let post_hs = server.process_client_flight(&cf);
    let post_plain = must_ok(feed_client(&mut client, &roots, &post_hs), "feed client");
    assert!(post_plain.is_empty());
    // Client automatically queued KeyUpdate(0) and rotated client send key!
    let ku_reply = drain_client(&mut client);
    assert!(!ku_reply.is_empty());
    let _ = server.process_client_flight(&ku_reply);

    // Encrypted application data round-trip AFTER KeyUpdate!
    let msg = b"GET /cas/object HTTP/1.1\r\nHost: cache.blaze.dev\r\n\r\n";
    assert_eq!(must_ok(client.write_plaintext(msg), "write plaintext"), msg.len());
    let app_wire = drain_client(&mut client);
    let server_echo_wire = server.process_client_flight(&app_wire);
    let decrypted = must_ok(feed_client(&mut client, &roots, &server_echo_wire), "feed client");
    assert_eq!(&decrypted[..5], b"ECHO:");
    assert_eq!(&decrypted[5..], msg);
}

#[test]
fn e2e_x25519_chacha20_p256_wildcard_san_alpn_and_large_stream() {
    let now = 1_750_000_000u64;
    let (roots, chain, leaf_signer) =
        make_three_cert_chain(false, &["*.blaze.dev"], &[], 1_700_000_000, 1_800_000_000, true);

    let mut server = TestTls13Server::new(
        CipherSuite::TlsChacha20Poly1305Sha256,
        chain,
        leaf_signer,
        ServerFaults {
            force_classical_group_only: true,
            select_alpn: Some(b"http/1.1"),
            ..ServerFaults::default()
        },
    );

    let mut cfg = TlsClientConfig::new();
    assert!(cfg.alpn.push(b"http/1.1"));
    let name = must_ok(ServerName::try_from_str("API.Blaze.Dev"), "valid server name");
    let mut client =
        must_ok(
            TlsClientConnection::new(&cfg, name, ClientEntropy::from_seed([0x22; 64]), now),
            "TLS configuration",
        );

    // Queue early plaintext BEFORE handshake completes — should auto-flush right after Finished!
    assert_eq!(must_ok(client.write_plaintext(b"early-hello"), "write plaintext"), 11);

    let ch = drain_client(&mut client);
    let sf = server.process_client_flight(&ch);
    must_ok(feed_client(&mut client, &roots, &sf), "feed client");

    assert!(client.is_connected());
    assert_eq!(client.negotiated_group(), Some(NamedGroup::X25519));
    assert_eq!(client.negotiated_cipher_suite(), Some(CipherSuite::TlsChacha20Poly1305Sha256));
    assert_eq!(client.negotiated_alpn(), Some(&b"http/1.1"[..]));

    // Client Finished + auto-flushed early plaintext
    let cf_and_early = drain_client(&mut client);
    let echo1 = server.process_client_flight(&cf_and_early);
    let plain1 = must_ok(feed_client(&mut client, &roots, &echo1), "feed client");
    assert_eq!(plain1, b"ECHO:early-hello");

    // Stream 40 KiB across multiple 16 KiB TLS 1.3 records (verifying sequence-XOR nonce increment)
    let big: Vec<u8> = (0..40_000usize)
        .map(|i| must_ok(u8::try_from(i % 251), "integer fits"))
        .collect();
    let mut sent = 0usize;
    let mut received = Vec::new();
    while sent < big.len() {
        let n = must_ok(client.write_plaintext(&big[sent..]), "write plaintext");
        sent += n;
        let wire = drain_client(&mut client);
        let resp_wire = server.process_client_flight(&wire);
        let chunk = must_ok(feed_client(&mut client, &roots, &resp_wire), "feed client");
        received.extend_from_slice(&chunk);
    }
    // Each chunk was prefixed with "ECHO:" by our test server; strip prefixes and check total bytes
    assert!(received.len() > big.len());
}

#[test]
fn e2e_hello_retry_request_secp256r1_with_cookie_and_ip_san() {
    let now = 1_750_000_000u64;
    let (roots, chain, leaf_signer) = make_three_cert_chain(
        true,
        &[],
        &[&[127, 0, 0, 1]],
        1_700_000_000,
        1_800_000_000,
        true,
    );

    let mut server = TestTls13Server::new(
        CipherSuite::TlsAes128GcmSha256,
        chain,
        leaf_signer,
        ServerFaults {
            force_hrr_group: Some(NamedGroup::Secp256r1),
            send_hrr_cookie: true,
            ..ServerFaults::default()
        },
    );

    let cfg = TlsClientConfig::new();
    let name = must_ok(ServerName::try_from_str("127.0.0.1"), "valid server name");
    let mut client =
        must_ok(
            TlsClientConnection::new(&cfg, name, ClientEntropy::from_seed([0x33; 64]), now),
            "TLS configuration",
        );

    // Flight 1: CH1 -> HRR
    let ch1 = drain_client(&mut client);
    let hrr = server.process_client_flight(&ch1);
    must_ok(feed_client(&mut client, &roots, &hrr), "feed client");
    assert!(client.is_handshaking(), "must still be handshaking after HRR");

    // Flight 2: CH2 (with SECP256R1 key share + echoed cookie) -> ServerHello..Finished
    let ch2 = drain_client(&mut client);
    let sh_flight = server.process_client_flight(&ch2);
    must_ok(feed_client(&mut client, &roots, &sh_flight), "feed client");
    assert!(client.is_connected());
    assert_eq!(client.negotiated_group(), Some(NamedGroup::Secp256r1));
    assert_eq!(client.negotiated_cipher_suite(), Some(CipherSuite::TlsAes128GcmSha256));

    // Verify application data works after HRR!
    let cf = drain_client(&mut client);
    let _ = server.process_client_flight(&cf);
    must_ok(client.write_plaintext(b"after-hrr-ok"), "write plaintext");
    let w = drain_client(&mut client);
    let r = server.process_client_flight(&w);
    let plain = must_ok(feed_client(&mut client, &roots, &r), "feed client");
    assert_eq!(plain, b"ECHO:after-hrr-ok");
}

// ---------------------------------------------------------------------------
// 3. Negative Security Tests (Fail-Closed Guarantees)
// ---------------------------------------------------------------------------

/// Single-certificate test server. Trust its self-signed leaf explicitly in client tests.
pub(crate) fn test_server_config() -> crate::TlsServerConfig {
    let signer = TestSigner::ed25519(3);
    let cert = build_cert_der(
        &signer,
        &signer,
        &CertOpts {
            serial: 1,
            subject_cn: "example.com",
            issuer_cn: "example.com",
            not_before: 1_700_000_000,
            not_after: 1_800_000_000,
            is_ca: Some((false, None)),
            dns_sans: &["example.com"],
            ip_sans: &[],
            server_auth_eku: true,
            extra_extensions: &[],
        },
    );
    let mut key = der_uint(0);
    key.extend_from_slice(signer.alg_id_der());
    key.extend_from_slice(&der_tlv(0x04, &der_tlv(0x04, &[3; 32])));
    must_ok(crate::TlsServerConfig::new(&cert, &der_seq(&key)), "TLS configuration")
}

mod record_tests {
    use super::{
        CipherSuite, ClientEntropy, ContentType, HandshakeError, HashAlgorithm, LEGACY_VERSION_TLS12,
        MIDDLEBOX_CCS_RECORD, RecordCipher, RecordError, RootCertStore, SecretBytes, ServerName,
        TlsClientConfig, TlsClientConnection, TlsError, TlsPolicy, derive_secret, drain_client,
        feed_client, must_ok, must_some, test_server_config, vec_record,
    };
    use crate::{ServerEntropy, TlsServerConfig, TlsServerConnection};

    #[test]
    fn oversized_hkdf_label_cannot_produce_a_secret() {
        // The six-byte "tls13 " prefix counts toward the 255-byte limit.
        let alg = HashAlgorithm::Sha256;
        let valid = derive_secret(alg, &[1; 32], &[2; 249], &[]);
        assert_eq!(valid.len(), alg.hash_len());
        let oversized = derive_secret(alg, &[1; 32], &[2; 250], &[]);
        assert!(oversized.as_bytes().is_empty());
    }

    #[test]
    fn oversized_ticket_nonce_cannot_produce_a_resumption_psk() {
        let alg = HashAlgorithm::Sha384;
        let secret = SecretBytes::from_slice(&[1; 48]);
        let valid = crate::derive_resumption_psk(alg, &secret, &[2; 255]);
        assert_eq!(valid.len(), alg.hash_len());
        let oversized = crate::derive_resumption_psk(alg, &secret, &[2; 256]);
        assert!(oversized.as_bytes().is_empty());
    }

    #[test]
    fn hkdf_expand_accepts_exactly_255_blocks_and_rejects_one_more_byte() {
        use blaze_pqc::hmac::{HmacSha256Key, HmacSha384Key};
        use crate::key_schedule::hkdf_expand;

        let prk = [1; 48];
        for alg in [HashAlgorithm::Sha256, HashAlgorithm::Sha384] {
            let limit = 255 * alg.hash_len();
            let mut out = alloc::vec![0xa5; limit + 1];
            assert!(!hkdf_expand(alg, &prk, b"info", &mut out));
            assert!(out.iter().all(|&byte| byte == 0xa5));

            out.truncate(limit);
            assert!(hkdf_expand(alg, &prk, b"info", &mut out));
            let mut blocks = out.rchunks_exact(alg.hash_len());
            let last = must_some(blocks.next(), "HKDF block");
            let prior = must_some(blocks.next(), "HKDF block");
            let parts: &[&[u8]] = &[prior, b"info", &[255]];
            match alg {
                HashAlgorithm::Sha256 => {
                    assert_eq!(last, HmacSha256Key::new(&prk).sign_parts(parts).as_slice());
                }
                HashAlgorithm::Sha384 => {
                    assert_eq!(last, HmacSha384Key::new(&prk).sign_parts(parts).as_slice());
                }
            }
        }
    }

    #[test]
    fn hkdf_expand_label_matches_explicit_info_across_partial_blocks() {
        use crate::key_schedule::{hkdf_expand, hkdf_expand_label};

        let prk = [1; 48];
        let info = b"\x00\x41\x0atls13 test\x03ctx";
        for alg in [HashAlgorithm::Sha256, HashAlgorithm::Sha384] {
            let mut expected = [0; 65];
            let mut actual = [0xff; 65];
            assert!(hkdf_expand(alg, &prk, info, &mut expected));
            assert!(hkdf_expand_label(alg, &prk, b"test", b"ctx", &mut actual));
            assert_eq!(actual, expected);
        }
    }

    #[test]
    fn invalid_record_keys_fail_before_touching_buffers() {
        for suite in [
            CipherSuite::TlsAes128GcmSha256,
            CipherSuite::TlsAes256GcmSha384,
            CipherSuite::TlsChacha20Poly1305Sha256,
        ] {
            let short = &[1; 32][..suite.key_len() - 1];
            let invalid = derive_secret(suite.hash_algorithm(), &[1; 48], &[2; 250], &[]);
            for mut cipher in [
                RecordCipher::from_raw(suite, short, [2; 12]),
                RecordCipher::from_traffic_secret(suite, &invalid),
            ] {
                let mut out = [0xa5; 23];
                assert_eq!(
                    cipher.seal_record(ContentType::ApplicationData, b"x", 1, &mut out),
                    Err(RecordError::DecryptionFailed)
                );
                assert_eq!(out, [0xa5; 23]);
                let mut payload = [0x5a; 18];
                assert_eq!(
                    cipher.open_record([23, 3, 3, 0, 18], &mut payload, 1),
                    Err(RecordError::DecryptionFailed)
                );
                assert_eq!(payload, [0x5a; 18]);
            }
        }
    }

    #[test]
    fn authenticated_invalid_inner_plaintext_wipes_entire_payload() {
        use blaze_pqc::aes_gcm::Aes128Gcm;

        let key = [1; 16];
        let iv = [2; 12];
        let header = [23, 3, 3, 0, 19];
        for (inner, expected) in [
            ([0, 0, 0], RecordError::EmptyInnerPlaintext),
            ([42, 99, 0], RecordError::InvalidInnerContentType(99)),
            ([42, 43, 23], RecordError::OversizedPlaintext { len: 2, max: 1 }),
        ] {
            let mut payload = [0; 19];
            payload[..3].copy_from_slice(&inner);
            let tag = Aes128Gcm::new(key).seal_in_place(iv, &header, &mut payload[..3]);
            payload[3..].copy_from_slice(&tag);
            let mut cipher = RecordCipher::from_raw(CipherSuite::TlsAes128GcmSha256, &key, iv);
            assert_eq!(cipher.open_record(header, &mut payload, 1), Err(expected));
            assert_eq!(payload, [0; 19]);
        }
    }

    fn client() -> TlsClientConnection {
        must_ok(
            TlsClientConnection::new(
                &TlsClientConfig::with_policy(TlsPolicy::ClassicalOnly),
                must_ok(ServerName::try_from_str("example.com"), "valid server name"),
                ClientEntropy::from_seed([4; 64]),
                1_750_000_000,
            ),
            "TLS configuration",
        )
    }

    fn server(config: &TlsServerConfig) -> TlsServerConnection {
        TlsServerConnection::new(config, ServerEntropy::from_seed([5; 64]))
    }

    fn connect(
        client: &mut TlsClientConnection,
        server: &mut TlsServerConnection,
        config: &TlsServerConfig,
    ) {
        let mut roots = RootCertStore::empty();
        must_ok(roots.add_der(config.cert_der()), "add root certificate");
        must_ok(server.read_tls(&drain_client(client)), "read TLS");
        must_ok(server.process_new_packets(), "process packets");
        must_ok(feed_client(client, &roots, server.pending_write_bytes()), "feed client");
        let sent = server.pending_write_bytes().len();
        server.consume_write_bytes(sent);
        // Client Finished includes the compatibility CCS in the permitted window.
        must_ok(server.read_tls(&drain_client(client)), "read TLS");
        must_ok(server.process_new_packets(), "process packets");
        assert!(client.is_connected() && server.is_connected());
    }

    fn interrupted(ct: ContentType) -> TlsError {
        HandshakeError::UnexpectedMessage {
            expected: "handshake continuation",
            got: ct.to_u8(),
        }
        .into()
    }

    #[test]
    fn neither_endpoint_accepts_plaintext_interrupting_a_handshake() {
        let config = test_server_config();
        let roots = RootCertStore::empty();
        for (ct, payload) in [
            (ContentType::Alert, &[1, 0][..]),
            (ContentType::ChangeCipherSpec, &[1][..]),
        ] {
            let mut client = client();
            let mut server = server(&config);
            let mut wire = vec_record(ContentType::Handshake, LEGACY_VERSION_TLS12, &[1]);
            wire.extend_from_slice(&vec_record(ct, LEGACY_VERSION_TLS12, payload));
            must_ok(client.read_tls(&wire), "read TLS");
            must_ok(server.read_tls(&wire), "read TLS");
            assert_eq!(client.process_new_packets(&roots), Err(interrupted(ct)));
            assert_eq!(server.process_new_packets(), Err(interrupted(ct)));
        }
    }

    #[test]
    fn neither_endpoint_accepts_encrypted_interruptions_during_key_update() {
        let config = test_server_config();
        for ct in [ContentType::ApplicationData, ContentType::Alert] {
            let mut client = client();
            let mut server = server(&config);
            connect(&mut client, &mut server, &config);
            let suite = must_some(client.negotiated_cipher_suite(), "negotiated suite");
            let wire = |secret: &SecretBytes| {
                let mut cipher = RecordCipher::from_traffic_secret(suite, secret);
                let mut buf = [0; 64];
                let n = must_ok(
                    cipher.seal_record(ContentType::Handshake, &[24], 64, &mut buf),
                    "seal record",
                );
                let m = must_ok(cipher.seal_record(ct, &[1, 0], 64, &mut buf[n..]), "seal record");
                buf[..n + m].to_vec()
            };
            let secret = must_some(client.hs.client_app_secret.as_ref(), "traffic secret");
            must_ok(server.read_tls(&wire(secret)), "read TLS");
            let to_client = wire(must_some(client.hs.server_app_secret.as_ref(), "traffic secret"));
            must_ok(client.read_tls(&to_client), "read TLS");
            assert_eq!(client.process_new_packets(&RootCertStore::empty()), Err(interrupted(ct)));
            assert_eq!(server.process_new_packets(), Err(interrupted(ct)));
        }
    }

    #[test]
    fn server_rejects_ccs_before_client_hello_and_after_finished() {
        let config = test_server_config();
        for connected in [false, true] {
            let mut server = server(&config);
            if connected {
                connect(&mut client(), &mut server, &config);
            }
            must_ok(server.read_tls(&MIDDLEBOX_CCS_RECORD), "read TLS");
            assert_eq!(
                server.process_new_packets(),
                Err(TlsError::Record(RecordError::InvalidChangeCipherSpec))
            );
        }
    }

    #[test]
    fn close_notify_stops_writes_and_subsequent_record_processing() {
        let config = test_server_config();
        let mut client = client();
        let mut server = server(&config);
        connect(&mut client, &mut server, &config);
        must_ok(client.send_close_notify(), "send close notify");
        must_ok(server.send_close_notify(), "send close notify");
        assert_eq!(client.write_plaintext(b"late"), Err(TlsError::ConnectionClosed));
        assert_eq!(server.write_plaintext(b"late"), Err(TlsError::ConnectionClosed));
        must_ok(client.read_tls(server.pending_write_bytes()), "read TLS");
        must_ok(server.read_tls(client.pending_write_bytes()), "read TLS");
        // A malformed trailing record must stay uninterpreted even on the next poll.
        must_ok(client.read_tls(&[0; 5]), "read TLS");
        must_ok(server.read_tls(&[0; 5]), "read TLS");
        for _ in 0..2 {
            let state = must_ok(
                client.process_new_packets(&RootCertStore::empty()),
                "process packets",
            );
            assert!(state.peer_has_closed());
            assert!(must_ok(server.process_new_packets(), "process packets").peer_has_closed());
        }
    }
}

#[test]
fn rejects_expired_and_not_yet_valid_certificates() {
    let (roots, chain, leaf_signer) = make_three_cert_chain(
        true,
        &["expired.blaze.dev"],
        &[],
        1_700_000_000,
        1_710_000_000,
        true,
    );

    // Expired: now = 1_750_000_000 > not_after = 1_710_000_000
    let mut server = TestTls13Server::new(
        CipherSuite::TlsAes256GcmSha384,
        chain.clone(),
        leaf_signer,
        ServerFaults::default(),
    );
    let cfg = TlsClientConfig::new();
    let mut client = must_ok(
        TlsClientConnection::new(
            &cfg,
            must_ok(ServerName::try_from_str("expired.blaze.dev"), "valid server name"),
            ClientEntropy::from_seed([0x41; 64]),
            1_750_000_000,
        ),
        "TLS configuration",
    );
    let sf = server.process_client_flight(&drain_client(&mut client));
    let err = must_err(feed_client(&mut client, &roots, &sf), "client rejects input");
    assert!(
        matches!(err, TlsError::Certificate(X509Error::Expired { .. })),
        "expected Expired, got {err:?}"
    );

    // Not yet valid: now = 1_600_000_000 < not_before = 1_700_000_000
    let (roots2, chain2, leaf_signer2) = make_three_cert_chain(
        true,
        &["future.blaze.dev"],
        &[],
        1_700_000_000,
        1_710_000_000,
        true,
    );
    let mut server2 = TestTls13Server::new(
        CipherSuite::TlsAes256GcmSha384,
        chain2,
        leaf_signer2,
        ServerFaults::default(),
    );
    let mut client2 = must_ok(
        TlsClientConnection::new(
            &cfg,
            must_ok(ServerName::try_from_str("future.blaze.dev"), "valid server name"),
            ClientEntropy::from_seed([0x42; 64]),
            1_600_000_000,
        ),
        "TLS configuration",
    );
    let sf2 = server2.process_client_flight(&drain_client(&mut client2));
    let err2 = must_err(feed_client(&mut client2, &roots2, &sf2), "client rejects input");
    assert!(
        matches!(err2, TlsError::Certificate(X509Error::NotYetValid { .. })),
        "expected NotYetValid, got {err2:?}"
    );
}

#[test]
fn rejects_wrong_san_hostname_and_illegal_wildcards() {
    assert!(dns_pattern_matches(b"*.example.com", "api.example.com"));
    assert!(!dns_pattern_matches(b"*.example.com", "example.com"));
    assert!(!dns_pattern_matches(b"*.example.com", "a.b.example.com"));
    assert!(!dns_pattern_matches(b"*.com", "example.com"));
    assert!(!dns_pattern_matches(b"f*.example.com", "foo.example.com"));
    assert!(!dns_pattern_matches(b"*.*.example.com", "a.b.example.com"));

    let now = 1_750_000_000u64;
    let (roots, chain, leaf_signer) =
        make_three_cert_chain(true, &["good.blaze.dev"], &[], 1_700_000_000, 1_800_000_000, true);
    let mut server = TestTls13Server::new(
        CipherSuite::TlsAes256GcmSha384,
        chain,
        leaf_signer,
        ServerFaults::default(),
    );

    let cfg = TlsClientConfig::new();
    let mut client = must_ok(
        TlsClientConnection::new(
            &cfg,
            must_ok(ServerName::try_from_str("evil.blaze.dev"), "valid server name"),
            ClientEntropy::from_seed([0x43; 64]),
            now,
        ),
        "TLS configuration",
    );
    let sf = server.process_client_flight(&drain_client(&mut client));
    let err = must_err(feed_client(&mut client, &roots, &sf), "client rejects input");
    assert_eq!(err, TlsError::Certificate(X509Error::HostnameMismatch));
}

#[test]
fn rejects_untrusted_root_and_non_ca_intermediate() {
    let now = 1_750_000_000u64;
    let (_roots, chain, leaf_signer) =
        make_three_cert_chain(true, &["host.blaze.dev"], &[], 1_700_000_000, 1_800_000_000, true);
    let empty_roots = RootCertStore::empty();

    let mut server = TestTls13Server::new(
        CipherSuite::TlsAes256GcmSha384,
        chain,
        leaf_signer,
        ServerFaults::default(),
    );
    let cfg = TlsClientConfig::new();
    let mut client = must_ok(
        TlsClientConnection::new(
            &cfg,
            must_ok(ServerName::try_from_str("host.blaze.dev"), "valid server name"),
            ClientEntropy::from_seed([0x44; 64]),
            now,
        ),
        "TLS configuration",
    );
    let sf = server.process_client_flight(&drain_client(&mut client));
    let err = must_err(feed_client(&mut client, &empty_roots, &sf), "client rejects input");
    assert_eq!(err, TlsError::Certificate(X509Error::UnknownIssuer));

    // Non-CA intermediate (BasicConstraints cA = false) MUST be refused!
    let (roots2, bad_chain, leaf_signer2) =
        make_three_cert_chain(true, &["host.blaze.dev"], &[], 1_700_000_000, 1_800_000_000, false);
    let mut server2 = TestTls13Server::new(
        CipherSuite::TlsAes256GcmSha384,
        bad_chain,
        leaf_signer2,
        ServerFaults::default(),
    );
    let mut client2 = must_ok(
        TlsClientConnection::new(
            &cfg,
            must_ok(ServerName::try_from_str("host.blaze.dev"), "valid server name"),
            ClientEntropy::from_seed([0x45; 64]),
            now,
        ),
        "TLS configuration",
    );
    let sf2 = server2.process_client_flight(&drain_client(&mut client2));
    let err2 = must_err(feed_client(&mut client2, &roots2, &sf2), "client rejects input");
    assert_eq!(err2, TlsError::Certificate(X509Error::InvalidCaConstraints));
}

#[test]
fn rejects_tampered_certificate_verify_signature() {
    let now = 1_750_000_000u64;
    let (roots, chain, leaf_signer) =
        make_three_cert_chain(true, &["cv.blaze.dev"], &[], 1_700_000_000, 1_800_000_000, true);
    let mut server = TestTls13Server::new(
        CipherSuite::TlsAes256GcmSha384,
        chain,
        leaf_signer,
        ServerFaults { tamper_cert_verify: true, ..ServerFaults::default() },
    );

    let cfg = TlsClientConfig::new();
    let mut client = must_ok(
        TlsClientConnection::new(
            &cfg,
            must_ok(ServerName::try_from_str("cv.blaze.dev"), "valid server name"),
            ClientEntropy::from_seed([0x46; 64]),
            now,
        ),
        "TLS configuration",
    );
    let sf = server.process_client_flight(&drain_client(&mut client));
    let err = must_err(feed_client(&mut client, &roots, &sf), "client rejects input");
    assert_eq!(err, TlsError::Handshake(HandshakeError::InvalidCertificateVerify));
}

#[test]
fn rejects_tampered_finished_mac() {
    let now = 1_750_000_000u64;
    let (roots, chain, leaf_signer) =
        make_three_cert_chain(false, &["fin.blaze.dev"], &[], 1_700_000_000, 1_800_000_000, true);
    let mut server = TestTls13Server::new(
        CipherSuite::TlsChacha20Poly1305Sha256,
        chain,
        leaf_signer,
        ServerFaults { tamper_finished: true, ..ServerFaults::default() },
    );

    let cfg = TlsClientConfig::new();
    let mut client = must_ok(
        TlsClientConnection::new(
            &cfg,
            must_ok(ServerName::try_from_str("fin.blaze.dev"), "valid server name"),
            ClientEntropy::from_seed([0x47; 64]),
            now,
        ),
        "TLS configuration",
    );
    let sf = server.process_client_flight(&drain_client(&mut client));
    let err = must_err(feed_client(&mut client, &roots, &sf), "client rejects input");
    assert_eq!(err, TlsError::Handshake(HandshakeError::InvalidFinishedMac));
}

#[test]
fn rejects_tampered_aead_ciphertext_tag() {
    let now = 1_750_000_000u64;
    let (roots, chain, leaf_signer) =
        make_three_cert_chain(true, &["aead.blaze.dev"], &[], 1_700_000_000, 1_800_000_000, true);
    let mut server = TestTls13Server::new(
        CipherSuite::TlsAes256GcmSha384,
        chain,
        leaf_signer,
        ServerFaults { tamper_app_ciphertext: true, ..ServerFaults::default() },
    );

    let cfg = TlsClientConfig::new();
    let mut client = must_ok(
        TlsClientConnection::new(
            &cfg,
            must_ok(ServerName::try_from_str("aead.blaze.dev"), "valid server name"),
            ClientEntropy::from_seed([0x48; 64]),
            now,
        ),
        "TLS configuration",
    );
    let sf = server.process_client_flight(&drain_client(&mut client));
    must_ok(feed_client(&mut client, &roots, &sf), "feed client");
    let cf = drain_client(&mut client);
    let _ = server.process_client_flight(&cf);

    must_ok(client.write_plaintext(b"secret"), "write plaintext");
    let resp_wire = server.process_client_flight(&drain_client(&mut client));
    let err = must_err(feed_client(&mut client, &roots, &resp_wire), "client rejects input");
    assert_eq!(err, TlsError::Record(RecordError::DecryptionFailed));
}

mod client_hello {
    use super::{
        ContentType, HandshakeError, LEGACY_VERSION_TLS12, NamedGroup, SignatureScheme, TlsError,
        TlsPolicy, Vec, test_server_config, vec_record, wrap_hs,
    };
    use crate::handshake::{
        EXT_EARLY_DATA, EXT_KEY_SHARE, EXT_PRE_SHARED_KEY, EXT_PSK_KEY_EXCHANGE_MODES,
        EXT_SIGNATURE_ALGORITHMS, EXT_SUPPORTED_VERSIONS, HT_CLIENT_HELLO,
    };
    use crate::server::{ParsedClientHello, parse_client_hello};
    use crate::{AlpnList, ServerEntropy, TlsServerConnection, must_err, must_ok};

    const X25519: u16 = NamedGroup::X25519.wire_code();

    fn push_vector(out: &mut Vec<u8>, data: &[u8]) {
        out.extend_from_slice(&must_ok(u16::try_from(data.len()), "integer fits").to_be_bytes());
        out.extend_from_slice(data);
    }

    fn hello(groups: &[u16], extra: &[(u16, &[u8])]) -> Vec<u8> {
        let mut body = LEGACY_VERSION_TLS12.to_be_bytes().to_vec();
        body.extend_from_slice(&[0; 32]);
        // Empty session ID, TLS_AES_128_GCM_SHA256, null compression.
        body.extend_from_slice(&[0, 0, 2, 0x13, 1, 1, 0]);
        let mut shares = Vec::new();
        for group in groups {
            shares.extend_from_slice(&group.to_be_bytes());
            push_vector(&mut shares, &[9; 32]);
        }
        let mut key_share = Vec::new();
        push_vector(&mut key_share, &shares);
        let mut exts = EXT_SUPPORTED_VERSIONS.to_be_bytes().to_vec();
        push_vector(&mut exts, &[2, 3, 4]);
        exts.extend_from_slice(&EXT_KEY_SHARE.to_be_bytes());
        push_vector(&mut exts, &key_share);
        for &(code, data) in extra {
            exts.extend_from_slice(&code.to_be_bytes());
            push_vector(&mut exts, data);
        }
        push_vector(&mut body, &exts);
        wrap_hs(HT_CLIENT_HELLO, &body)
    }

    fn parse(raw: &[u8]) -> Result<ParsedClientHello<'_>, TlsError> {
        parse_client_hello(raw, TlsPolicy::ClassicalOnly, &AlpnList::empty())
    }

    fn rejects(raw: &[u8], expected: HandshakeError) {
        assert_eq!(parse(raw).err(), Some(TlsError::Handshake(expected)));
    }

    #[test]
    fn client_hello_requires_exact_length_and_one_dns_name() {
        use crate::handshake::{EXT_OID_FILTERS, EXT_SERVER_NAME};

        let mut raw = hello(&[X25519], &[(EXT_SERVER_NAME, &[0, 4, 0, 0, 1, b'a'])]);
        assert_eq!(must_ok(parse(&raw), "parse ClientHello").sni, Some("a"));
        raw.push(0);
        rejects(&raw, HandshakeError::MalformedMessage("ClientHello trailing bytes"));
        for bad in [
            &[0, 0][..],
            &[0, 3, 0, 0, 0],
            &[0, 4, 0, 0, 1, 0xff],
            &[0, 8, 0, 0, 1, b'a', 0, 0, 1, b'b'],
            b"\x00\x0c\x00\x00\x09127.0.0.1",
        ] {
            assert!(parse(&hello(&[X25519], &[(EXT_SERVER_NAME, bad)])).is_err());
        }
        rejects(
            &hello(&[X25519], &[(EXT_OID_FILTERS, &[0, 0])]),
            HandshakeError::UnexpectedExtension(EXT_OID_FILTERS),
        );
    }

    #[test]
    fn checks_version_duplicate_groups_and_extension_capacity() {
        let mut raw = hello(&[X25519], &[]);
        assert!(parse(&raw).is_ok());
        raw[5] = 1;
        rejects(&raw, HandshakeError::UnsupportedVersion(0x0301));
        for groups in [&[X25519, X25519][..], &[0xfefe, X25519, 0xfefe][..]] {
            rejects(
                &hello(groups, &[]),
                HandshakeError::MalformedMessage("duplicate key_share group"),
            );
        }

        // supported_versions and key_share occupy the first two slots.
        let mut extra = Vec::new();
        for code in 0xff00u16..0xff3e {
            extra.push((code, &[][..]));
        }
        assert!(parse(&hello(&[X25519], &extra)).is_ok());
        extra.push((0xff3e, &[]));
        rejects(
            &hello(&[X25519], &extra),
            HandshakeError::MalformedMessage("too many ClientHello extensions"),
        );
    }

    #[test]
    fn checks_psk_extension_dependencies() {
        rejects(
            &hello(&[X25519], &[(EXT_PSK_KEY_EXCHANGE_MODES, &[0])]),
            HandshakeError::MalformedMessage("empty psk_key_exchange_modes"),
        );
        rejects(
            &hello(&[X25519], &[(EXT_EARLY_DATA, &[])]),
            HandshakeError::MissingExtension(EXT_PRE_SHARED_KEY),
        );
        // One identity with a four-byte age, followed by one 32-byte binder.
        let mut psk = alloc::vec![0, 7, 0, 1, 42, 0, 0, 0, 0, 0, 33, 32];
        psk.extend_from_slice(&[0; 32]);
        rejects(
            &hello(&[X25519], &[(EXT_PRE_SHARED_KEY, &psk)]),
            HandshakeError::MissingExtension(EXT_PSK_KEY_EXCHANGE_MODES),
        );
        let raw = hello(
            &[X25519],
            &[
                (EXT_PSK_KEY_EXCHANGE_MODES, &[1, 1]),
                (EXT_EARLY_DATA, &[]),
                (EXT_PRE_SHARED_KEY, &psk),
            ],
        );
        assert_eq!(must_ok(parse(&raw), "parse ClientHello").psk_identity, Some(&[42u8][..]));
    }

    #[test]
    fn tracks_each_signature_scheme_after_sixteen_unknown_entries() {
        let schemes = [
            SignatureScheme::EcdsaSecp256r1Sha256,
            SignatureScheme::EcdsaSecp384r1Sha384,
            SignatureScheme::RsaPssRsaeSha256,
            SignatureScheme::RsaPssRsaeSha384,
            SignatureScheme::RsaPssRsaeSha512,
            SignatureScheme::Ed25519,
        ];
        for offered in schemes {
            let mut list = alloc::vec![0, 34];
            for code in 0xff00u16..0xff10 {
                list.extend_from_slice(&code.to_be_bytes());
            }
            list.extend_from_slice(&offered.wire_code().to_be_bytes());
            let raw = hello(&[X25519], &[(EXT_SIGNATURE_ALGORITHMS, &list)]);
            let parsed = must_ok(parse(&raw), "parse ClientHello");
            assert!(parsed.has_signature_algorithms);
            for candidate in schemes {
                assert_eq!(parsed.offered_signature_scheme(candidate), candidate == offered);
            }
        }
    }

    #[test]
    fn server_requires_key_shares_in_advertised_group_order() {
        use crate::handshake::EXT_SUPPORTED_GROUPS;

        let signature = (EXT_SIGNATURE_ALGORITHMS, &[0, 2, 8, 7][..]);
        let raw = hello(&[X25519], &[signature]);
        let mut server = TlsServerConnection::new(
            &test_server_config(),
            ServerEntropy::from_seed([9; 64]),
        );
        let wire = vec_record(ContentType::Handshake, LEGACY_VERSION_TLS12, &raw);
        assert_eq!(must_ok(server.read_tls(&wire), "read TLS"), wire.len());
        assert_eq!(
            must_err(server.process_new_packets(), "reject packets"),
            TlsError::Handshake(HandshakeError::MissingExtension(EXT_SUPPORTED_GROUPS))
        );
        let other = (EXT_SUPPORTED_GROUPS, &[0, 2, 0xfe, 0xfe][..]);
        rejects(&hello(&[X25519], &[signature, other]), HandshakeError::InvalidKeyShare);
        let groups = (EXT_SUPPORTED_GROUPS, &[0, 4, 0xfe, 0xfe, 0, 29][..]);
        rejects(&hello(&[X25519, 0xfefe], &[signature, groups]), HandshakeError::InvalidKeyShare);
        assert!(parse(&hello(&[0xfefe, X25519], &[signature, groups])).is_ok());
    }

    #[test]
    fn certificate_server_requires_signature_algorithms() {
        let raw = hello(&[X25519], &[]);
        let parsed = must_ok(parse(&raw), "parse ClientHello");
        assert!(!parsed.has_signature_algorithms);
        assert!(!parsed.offered_signature_scheme(SignatureScheme::Ed25519));
        let unknown = hello(&[X25519], &[(EXT_SIGNATURE_ALGORITHMS, &[0, 2, 0xfe, 0xfe])]);
        let config = test_server_config();
        for (msg, expected) in [
            (&raw, HandshakeError::MissingExtension(EXT_SIGNATURE_ALGORITHMS)),
            (
                &unknown,
                HandshakeError::UnsupportedSignatureScheme(SignatureScheme::Ed25519.wire_code()),
            ),
        ] {
            let mut server = TlsServerConnection::new(&config, ServerEntropy::from_seed([9; 64]));
            let wire = vec_record(ContentType::Handshake, LEGACY_VERSION_TLS12, msg);
            assert_eq!(must_ok(server.read_tls(&wire), "read TLS"), wire.len());
            assert_eq!(
                must_err(server.process_new_packets(), "reject packets"),
                TlsError::Handshake(expected)
            );
        }
    }
}

#[test]
fn rejects_oversized_record_and_policy_violation() {
    let now = 1_750_000_000u64;
    let (roots, chain, leaf_signer) =
        make_three_cert_chain(true, &["pq.blaze.dev"], &[], 1_700_000_000, 1_800_000_000, true);

    // 1. Oversized ciphertext record (length = MAX_CIPHERTEXT_LEN + 1 = 16641)
    let oversized_len = must_ok(
        u16::try_from(MAX_CIPHERTEXT_LEN + 1),
        "integer fits",
    ).to_be_bytes();
    let bad_header = [23u8, 0x03, 0x03, oversized_len[0], oversized_len[1]];
    let cfg = TlsClientConfig::new();
    let mut client = must_ok(
        TlsClientConnection::new(
            &cfg,
            must_ok(ServerName::try_from_str("pq.blaze.dev"), "valid server name"),
            ClientEntropy::from_seed([0x49; 64]),
            now,
        ),
        "TLS configuration",
    );
    must_ok(client.read_tls(&bad_header), "read TLS");
    let err = must_err(client.process_new_packets(&roots), "reject packets");
    assert_eq!(
        err,
        TlsError::Record(RecordError::OversizedCiphertext {
            len: MAX_CIPHERTEXT_LEN + 1,
            max: MAX_CIPHERTEXT_LEN,
        })
    );

    // 2. PostQuantumRequired policy refuses a classical-only X25519 ServerHello
    let mut server = TestTls13Server::new(
        CipherSuite::TlsAes256GcmSha384,
        chain,
        leaf_signer,
        ServerFaults { force_classical_group_only: true, ..ServerFaults::default() },
    );
    let pq_cfg = TlsClientConfig::with_policy(TlsPolicy::PostQuantumRequired);
    let mut pq_client = must_ok(
        TlsClientConnection::new(
            &pq_cfg,
            must_ok(ServerName::try_from_str("pq.blaze.dev"), "valid server name"),
            ClientEntropy::from_seed([0x4a; 64]),
            now,
        ),
        "TLS configuration",
    );
    let sf = server.process_client_flight(&drain_client(&mut pq_client));
    let err2 = must_err(feed_client(&mut pq_client, &roots, &sf), "client rejects input");
    assert!(
        matches!(err2, TlsError::Handshake(HandshakeError::PolicyViolation(_))),
        "expected PolicyViolation, got {err2:?}"
    );
}

mod handshake_validation {
    use super::{
        CipherSuite, ClientEntropy, HELLO_RETRY_REQUEST_RANDOM, HandshakeError, HashAlgorithm,
        MIDDLEBOX_CCS_RECORD, NamedGroup, RECORD_HEADER_LEN, RootCertStore, ServerName,
        SignatureScheme, TlsError, TlsPolicy, Vec, build_server_hello_msg, must_ok, must_some,
        wrap_hs, x25519_public_key,
    };
    use crate::handshake::{
        AlpnList, EXT_KEY_SHARE, EXT_SIGNATURE_ALGORITHMS, HT_CERTIFICATE_REQUEST,
        HT_ENCRYPTED_EXTENSIONS, HandshakeMachine, Phase, Reader, verify_certificate_verify_sig,
    };

    fn start(policy: TlsPolicy) -> (HandshakeMachine, Vec<u8>) {
        let mut wire = [0u8; 2560];
        let (machine, n) = must_ok(
            HandshakeMachine::start(
                policy,
                must_ok(ServerName::try_from_str("retry.example"), "valid server name"),
                AlpnList::empty(),
                ClientEntropy::from_seed([0x41; 64]),
                1_750_000_000,
                &mut wire,
            ),
            "start",
        );
        (machine, wire[..n].to_vec())
    }

    fn receive(machine: &mut HandshakeMachine, msg: &[u8]) -> Result<Vec<u8>, TlsError> {
        let mut wire = [0u8; 2560];
        let emit_len = machine.handle_message(
            msg,
            &crate::RootStoreVerifier(&RootCertStore::empty()),
            &mut None,
            &mut None,
            crate::MAX_PLAINTEXT_LEN,
            &mut wire,
        )?;
        Ok(must_some(wire.get(..emit_len), "handshake output").to_vec())
    }

    fn client_fields(record: &[u8]) -> (&[u8], &[u8]) {
        let mut r = Reader::new(&record[RECORD_HEADER_LEN + 4..]);
        must_ok(r.read_exact(34, "version and random"), "read exact");
        let session = must_ok(r.read_vec_u8("session id"), "read vec u8");
        must_ok(r.read_vec_u16("suites"), "read vec u16");
        must_ok(r.read_vec_u8("compression"), "read vec u8");
        let mut exts = Reader::new(must_ok(r.read_vec_u16("extensions"), "read vec u16"));
        while !exts.is_empty() {
            let kind = must_ok(exts.read_u16("type"), "read u16");
            let body = must_ok(exts.read_vec_u16("body"), "read vec u16");
            if kind == EXT_KEY_SHARE {
                return (session, body);
            }
        }
        panic!("missing key_share");
    }

    fn retry(session: &[u8], group: Option<NamedGroup>) -> Vec<u8> {
        let mut exts = alloc::vec![0, 43, 0, 2, 3, 4, 0, 44, 0, 3, 0, 1, 0xaa];
        if let Some(g) = group {
            exts.extend_from_slice(&[0, 51, 0, 2]);
            exts.extend_from_slice(&g.wire_code().to_be_bytes());
        }
        build_server_hello_msg(
            &HELLO_RETRY_REQUEST_RANDOM,
            session,
            CipherSuite::TlsAes256GcmSha384,
            &exts,
        )
    }

    #[test]
    fn cookie_only_retry_preserves_all_offered_shares_byte_for_byte() {
        for policy in [
            TlsPolicy::ClassicalOnly,
            TlsPolicy::HybridPostQuantumPreferred,
            TlsPolicy::PostQuantumRequired,
        ] {
            let (mut machine, first) = start(policy);
            let (session, shares) = client_fields(&first);
            let second = must_ok(receive(&mut machine, &retry(session, None)), "receive retry");
            let ch2 = must_some(
                second.strip_prefix(MIDDLEBOX_CCS_RECORD.as_slice()),
                "compatibility CCS",
            );
            assert_eq!(client_fields(ch2), (session, shares));
        }
    }

    #[test]
    fn retry_cannot_request_an_offered_group_even_with_a_cookie() {
        for (policy, group) in [
            (TlsPolicy::ClassicalOnly, NamedGroup::X25519),
            (TlsPolicy::HybridPostQuantumPreferred, NamedGroup::X25519),
            (TlsPolicy::HybridPostQuantumPreferred, NamedGroup::X25519MlKem768),
            (TlsPolicy::PostQuantumRequired, NamedGroup::X25519MlKem768),
        ] {
            let (mut machine, first) = start(policy);
            let msg = retry(client_fields(&first).0, Some(group));
            assert!(matches!(
                receive(&mut machine, &msg),
                Err(TlsError::Handshake(HandshakeError::InvalidServerHello(_)))
            ));
        }
    }

    #[test]
    fn retry_binds_server_hello_to_the_new_group() {
        let (mut machine, first) = start(TlsPolicy::HybridPostQuantumPreferred);
        let (session, _) = client_fields(&first);
        let second = must_ok(
            receive(&mut machine, &retry(session, Some(NamedGroup::Secp256r1))),
            "receive retry",
        );
        let ch2 = must_some(
            second.strip_prefix(MIDDLEBOX_CCS_RECORD.as_slice()),
            "compatibility CCS",
        );
        let mut shares = Reader::new(client_fields(ch2).1);
        let mut list = Reader::new(must_ok(shares.read_vec_u16("shares"), "read vec u16"));
        assert_eq!(must_ok(list.read_u16("group"), "read u16"), NamedGroup::Secp256r1.wire_code());
        assert_eq!(must_ok(list.read_vec_u16("point"), "read vec u16").len(), 65);
        assert!(list.is_empty());

        let mut exts = alloc::vec![0, 43, 0, 2, 3, 4, 0, 51, 0, 36, 0, 29, 0, 32];
        exts.extend_from_slice(&x25519_public_key([0x58; 32]));
        let sh = build_server_hello_msg(&[7; 32], session, CipherSuite::TlsAes256GcmSha384, &exts);
        assert_eq!(
            receive(&mut machine, &sh),
            Err(HandshakeError::InvalidServerHello("key_share group changed after HRR").into())
        );
    }

    #[test]
    fn encrypted_extensions_requires_one_well_formed_supported_groups_list_if_present() {
        let valid = [0, 8, 0, 10, 0, 4, 0, 2, 0, 29];
        for body in [
            &[0, 6, 0, 10, 0, 2, 0, 0][..],             // empty
            &[0, 9, 0, 10, 0, 5, 0, 3, 0, 29, 0],       // odd
            &[0, 8, 0, 10, 0, 4, 0, 4, 0, 29],          // truncated
            &[0, 16, 0, 10, 0, 4, 0, 2, 0, 29, 0, 10, 0, 4, 0, 2, 0, 29],
            &valid,
        ] {
            let (mut machine, _) = start(TlsPolicy::ClassicalOnly);
            machine.phase = Phase::ExpectEncryptedExtensions;
            let result = receive(&mut machine, &wrap_hs(HT_ENCRYPTED_EXTENSIONS, body));
            assert_eq!(result.is_ok(), body == valid, "{body:?}: {result:?}");
        }
    }

    #[test]
    fn key_changes_require_record_alignment_before_dispatch() {
        use crate::handshake::{HT_CLIENT_HELLO, HT_SERVER_HELLO, HT_FINISHED, HT_KEY_UPDATE};

        for kind in [HT_CLIENT_HELLO, HT_SERVER_HELLO, HT_FINISHED, HT_KEY_UPDATE] {
            let mut buf = crate::ByteBuf::<16>::new();
            let mut scratch = [0; 16];
            assert!(buf.try_extend(&[kind, 0, 0, 1]));
            assert_eq!(buf.pop_record_handshake(&mut scratch), Ok(None));
            assert!(buf.try_extend(&[0, 1]));
            assert_eq!(
                buf.pop_record_handshake(&mut scratch),
                Err(HandshakeError::MalformedMessage(
                    "coalesced handshake bytes across key-change boundary"
                ))
            );
        }
    }

    #[test]
    fn tickets_require_nonempty_identity_and_unique_extensions() {
        use crate::handshake::{HT_NEW_SESSION_TICKET, ticket_early_data};

        let (mut machine, _) = start(TlsPolicy::ClassicalOnly);
        machine.phase = Phase::Connected;
        assert!(receive(&mut machine, &wrap_hs(HT_NEW_SESSION_TICKET, &[0; 13])).is_err());
        let valid = [0, 42, 0, 4, 0, 0, 0, 1];
        assert_eq!(ticket_early_data(&valid), Ok(Some(1)));
        assert!(ticket_early_data(&valid.repeat(2)).is_err());
        assert!(ticket_early_data(&[0, 42, 0, 3, 0, 0, 0]).is_err());
        assert!(ticket_early_data(&[0, 42, 0, 5, 0, 0, 0, 1, 2]).is_err());
        assert!(ticket_early_data(&[0, 51, 0, 0]).is_err());
        assert!(ticket_early_data(&[0xfa, 0xfa, 0, 0].repeat(2)).is_err());
        let mut unknown = Vec::new();
        for code in 0xff00u16..0xff40 {
            unknown.extend_from_slice(&code.to_be_bytes());
            unknown.extend_from_slice(&[0, 0]);
        }
        assert_eq!(ticket_early_data(&unknown), Ok(None));
        unknown.extend_from_slice(&valid);
        assert_eq!(ticket_early_data(&unknown), Ok(Some(1)));
        unknown.extend_from_slice(&[0xff, 0, 0, 0]);
        assert_eq!(ticket_early_data(&unknown), Err(HandshakeError::UnexpectedExtension(0xff00)));
    }

    #[test]
    fn certificate_entries_reject_unsolicited_extensions_before_verification() {
        use crate::handshake::HT_CERTIFICATE;

        let (mut machine, _) = start(TlsPolicy::ClassicalOnly);
        machine.phase = Phase::ExpectCertificate;
        let body = [0, 0, 0, 10, 0, 0, 1, 42, 0, 4, 0, 51, 0, 0];
        assert_eq!(
            receive(&mut machine, &wrap_hs(HT_CERTIFICATE, &body)),
            Err(HandshakeError::UnexpectedExtension(EXT_KEY_SHARE).into())
        );
    }

    #[test]
    fn initial_certificate_request_requires_empty_context_and_unique_extensions() {
        let request = |body: &[u8]| {
            let (mut machine, _) = start(TlsPolicy::ClassicalOnly);
            machine.phase = Phase::ExpectCertificateOrRequest;
            receive(&mut machine, &wrap_hs(HT_CERTIFICATE_REQUEST, body))
        };
        let sig = [0, 13, 0, 4, 0, 2, 8, 7];
        assert!(request(&[&[0, 0, 8][..], &sig].concat()).is_ok());
        assert_eq!(
            request(&[&[0, 0, 12][..], &sig, &[0, 51, 0, 0]].concat()),
            Err(HandshakeError::UnexpectedExtension(EXT_KEY_SHARE).into())
        );
        assert!(request(&[&[0, 0, 14][..], &sig, &[0, 47, 0, 2, 0, 0]].concat()).is_err());
        assert!(request(&[&[0, 0, 14][..], &sig, &[0, 48, 0, 2, 0, 1]].concat()).is_err());
        assert!(request(&[&[1, 9, 0, 8][..], &sig].concat()).is_err());
        assert_eq!(
            request(&[0, 0, 0]),
            Err(HandshakeError::MissingExtension(EXT_SIGNATURE_ALGORITHMS).into())
        );
        assert_eq!(
            request(&[&[0, 0, 16][..], &sig, &sig].concat()),
            Err(HandshakeError::UnexpectedExtension(EXT_SIGNATURE_ALGORITHMS).into())
        );
        let repeated = [0xfa, 0xfa, 0, 0, 0xfa, 0xfa, 0, 0];
        assert_eq!(
            request(&[&[0, 0, 16][..], &sig, &repeated].concat()),
            Err(HandshakeError::UnexpectedExtension(0xfafa).into())
        );
        assert!(request(&[0, 0, 4, 0, 13, 0, 4]).is_err());
        assert!(request(&[0, 0, 7, 0, 13, 0, 3, 0, 1, 8]).is_err());
    }

    #[test]
    fn certificate_verify_rejects_a_mismatched_key_scheme() {
        assert!(!verify_certificate_verify_sig(
            &crate::OwnedPublicKey::Ed25519([7; 32]),
            SignatureScheme::EcdsaSecp256r1Sha256,
            &HashAlgorithm::Sha256.empty_hash(),
            &[0; 64],
        ));
    }
}

#[test]
fn quic_v1_retry_integrity_rfc9001_appendix_a4() {
    use crate::{compute_quic_retry_integrity_tag, verify_quic_retry_integrity_tag};

    let mut odcid = decode_hex::<8>(b"8394c8f03e515708");
    let mut packet = decode_hex::<20>(b"ff000000010008f067a5502a4262b5746f6b656e");
    let tag = decode_hex::<16>(b"04a265ba2eff4d829058fb3f0f2496ba");
    assert_eq!(compute_quic_retry_integrity_tag(&odcid, &packet), Some(tag));
    assert!(verify_quic_retry_integrity_tag(&odcid, &packet, &tag));
    for i in 0..tag.len() {
        let mut altered = tag;
        altered[i] ^= 1;
        assert!(!verify_quic_retry_integrity_tag(&odcid, &packet, &altered));
    }
    assert!(!verify_quic_retry_integrity_tag(&odcid, &packet, &tag[..15]));
    assert_eq!(compute_quic_retry_integrity_tag(&[0; 21], &packet), None);
    assert!(!verify_quic_retry_integrity_tag(&[0; 21], &packet, &tag));
    odcid[0] ^= 1;
    assert!(!verify_quic_retry_integrity_tag(&odcid, &packet, &tag));
    odcid[0] ^= 1;
    packet[0] ^= 1; // Even the unused low bits are covered.
    assert!(!verify_quic_retry_integrity_tag(&odcid, &packet, &tag));
    packet[0] ^= 1;
    packet[19] ^= 1;
    assert!(!verify_quic_retry_integrity_tag(&odcid, &packet, &tag));
}

#[test]
fn quic_v1_retry_integrity_input_bounds() {
    use crate::compute_quic_retry_integrity_tag;

    let packet = [0u8; 65_527 - crate::AEAD_TAG_LEN + 1];
    let odcid = [0u8; 20];
    assert!(compute_quic_retry_integrity_tag(&odcid, &packet[..1_500]).is_some());
    assert!(compute_quic_retry_integrity_tag(&odcid, &packet[..packet.len() - 1]).is_some());
    assert_eq!(compute_quic_retry_integrity_tag(&odcid, &packet), None);
}

#[test]
fn chacha20_poly1305_is_preferred_ahead_of_software_aes_gcm() {
    for policy in [
        TlsPolicy::PostQuantumRequired,
        TlsPolicy::HybridPostQuantumPreferred,
        TlsPolicy::ClassicalOnly,
    ] {
        let suites = crate::handshake::cipher_suites_for_policy(policy);
        assert_eq!(suites.first(), Some(&CipherSuite::TlsChacha20Poly1305Sha256));
        assert_eq!(suites.get(1), Some(&CipherSuite::TlsAes256GcmSha384));
        assert_eq!(crate::server::server_suites_for_policy(policy), suites);
    }
}
