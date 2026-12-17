//! Pure-Rust X.509 v3 self-signed P-256 test certificate builder (zero `rcgen`).
//!
//! Generates distinct, valid DER-encoded ECDSA P-256 certificates for `localhost` signed with
//! `blaze_pqc::nist_ecc::P256SigningKey`, accepted by both `rustls-webpki` and
//! `h3::config::check_pinned`.

use core::sync::atomic::{AtomicU64, Ordering};
use std::time::{SystemTime, UNIX_EPOCH};
use std::vec::Vec;

use blaze_pqc::nist_ecc::{P256SigningKey, p256_scalar_from_random};

use crate::must_ok;

static NEXT_SERIAL: AtomicU64 = AtomicU64::new(1);

/// Self-signed P-256 certificate + PKCS#8 private key DER for `localhost`.
pub(crate) struct TestCert {
    pub(crate) cert_der: Vec<u8>,
    pub(crate) key_der: Vec<u8>,
}

/// Generate a fresh self-signed P-256 certificate for `localhost` valid from `not_before_s`
/// through `not_after_s` (Unix timestamps in seconds).
pub(crate) fn self_signed_localhost(not_before_s: u64, not_after_s: u64) -> TestCert {
    let serial = NEXT_SERIAL.fetch_add(1, Ordering::Relaxed);
    let seed = blaze_sha256::digest(&serial.to_le_bytes());
    let scalar = p256_scalar_from_random(seed);
    let key = must_ok(P256SigningKey::from_scalar_be(&scalar), "valid P-256 scalar");

    // AlgorithmIdentifier: ecdsa-with-SHA256 (1.2.840.10045.4.3.2).
    const ECDSA_WITH_SHA256_ALG: &[u8] = &[
        0x30, 0x0a, 0x06, 0x08, 0x2a, 0x86, 0x48, 0xce, 0x3d, 0x04, 0x03, 0x02,
    ];
    // Name: SEQUENCE { SET { SEQUENCE { OID(2.5.4.3 CN), UTF8String("localhost") } } }.
    let cn_name = der_seq(&der_set(&der_seq(&concat_slices(&[
        &[0x06, 0x03, 0x55, 0x04, 0x03],
        &der_tlv(0x0c, b"localhost"),
    ]))));

    let validity = der_seq(&concat_slices(&[&der_time(not_before_s), &der_time(not_after_s)]));

    // SubjectPublicKeyInfo: SEQUENCE { SEQUENCE { id-ecPublicKey, prime256v1 }, BIT STRING(0x00 || pubkey) }.
    let spki_alg = der_seq(&[
        0x06, 0x07, 0x2a, 0x86, 0x48, 0xce, 0x3d, 0x02, 0x01, // 1.2.840.10045.2.1
        0x06, 0x08, 0x2a, 0x86, 0x48, 0xce, 0x3d, 0x03, 0x01, 0x07, // 1.2.840.10045.3.1.7
    ]);
    let spki = der_seq(&concat_slices(&[&spki_alg, &der_bit_string(key.public_key_uncompressed())]));

    // Extension: subjectAltName (2.5.29.17) = SEQUENCE { [2] IMPLICIT "localhost" }.
    let san_value = der_seq(&der_tlv(0x82, b"localhost"));
    let san_ext = der_seq(&concat_slices(&[
        &[0x06, 0x03, 0x55, 0x1d, 0x11],
        &der_tlv(0x04, &san_value),
    ]));
    let extensions = der_tlv(0xa3, &der_seq(&san_ext));

    let tbs = der_seq(&concat_slices(&[
        &[0xa0, 0x03, 0x02, 0x01, 0x02], // version = v3 (2)
        &der_uint(serial),
        ECDSA_WITH_SHA256_ALG,
        &cn_name,
        &validity,
        &cn_name,
        &spki,
        &extensions,
    ]));

    let (sig_buf, sig_len) = key.sign_sha256_der(&tbs);
    let sig_bits = der_bit_string(&sig_buf[..sig_len]);

    let cert_der = der_seq(&concat_slices(&[&tbs, ECDSA_WITH_SHA256_ALG, &sig_bits]));
    TestCert { cert_der, key_der: key.to_pkcs8_der().to_vec() }
}

/// Generate a fresh self-signed P-256 certificate for `localhost` valid around the wall clock
/// (`now - 60s` through `now + 13 days`, satisfying both TLS and WebTransport 14-day pin limits).
pub(crate) fn self_signed_localhost_now() -> TestCert {
    let now_s = must_ok(SystemTime::now().duration_since(UNIX_EPOCH), "wall clock past unix epoch")
        .as_secs();
    self_signed_localhost(now_s.saturating_sub(60), now_s.saturating_add(13 * 86_400))
}

fn der_tlv(tag: u8, body: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(body.len() + 4);
    out.push(tag);
    let len = body.len();
    if len < 0x80 {
        out.push(must_ok(u8::try_from(len), "len < 128"));
    } else if len <= 0xff {
        out.push(0x81);
        out.push(must_ok(u8::try_from(len), "len <= 255"));
    } else {
        let len16 = must_ok(u16::try_from(len), "DER test element fits u16");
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
    let mut body = Vec::with_capacity(bytes.len() + 1);
    body.push(0x00);
    body.extend_from_slice(bytes);
    der_tlv(0x03, &body)
}

fn der_uint(value: u64) -> Vec<u8> {
    let bytes = value.to_be_bytes();
    let first = bytes.iter().position(|&b| b != 0).unwrap_or(7);
    let slice = &bytes[first..];
    let mut body = Vec::with_capacity(slice.len() + 1);
    if slice[0] & 0x80 != 0 {
        body.push(0x00);
    }
    body.extend_from_slice(slice);
    der_tlv(0x02, &body)
}

fn der_time(unix_secs: u64) -> Vec<u8> {
    let days = must_ok(i64::try_from(unix_secs / 86_400), "days fit i64");
    let rem = unix_secs % 86_400;
    let hour = rem / 3600;
    let min = (rem % 3600) / 60;
    let sec = rem % 60;

    // Howard Hinnant's civil-from-days algorithm (exact proleptic Gregorian calendar).
    let z = days + 719_468;
    let era = z.div_euclid(146_097);
    let doe = must_ok(u64::try_from(z.rem_euclid(146_097)), "non-negative");
    let yoe = (doe - doe / 1460 + doe / 36_524 - doe / 146_096) / 365;
    let y = must_ok(i64::try_from(yoe), "fits") + era * 400;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let day = doy - (153 * mp + 2) / 5 + 1;
    let month = if mp < 10 { mp + 3 } else { mp - 9 };
    let year = y + i64::from(month <= 2);

    let push_2 = |out: &mut Vec<u8>, v: u64| {
        out.push(b'0' + must_ok(u8::try_from((v / 10) % 10), "digit"));
        out.push(b'0' + must_ok(u8::try_from(v % 10), "digit"));
    };

    if (1950..=2049).contains(&year) {
        let mut s = Vec::with_capacity(13);
        let yy = must_ok(u64::try_from(year % 100), "2-digit year");
        push_2(&mut s, yy);
        push_2(&mut s, month);
        push_2(&mut s, day);
        push_2(&mut s, hour);
        push_2(&mut s, min);
        push_2(&mut s, sec);
        s.push(b'Z');
        der_tlv(0x17, &s)
    } else {
        let mut s = Vec::with_capacity(15);
        let yyyy = must_ok(u64::try_from(year), "positive year");
        push_2(&mut s, yyyy / 100);
        push_2(&mut s, yyyy % 100);
        push_2(&mut s, month);
        push_2(&mut s, day);
        push_2(&mut s, hour);
        push_2(&mut s, min);
        push_2(&mut s, sec);
        s.push(b'Z');
        der_tlv(0x18, &s)
    }
}

fn concat_slices(parts: &[&[u8]]) -> Vec<u8> {
    let total: usize = parts.iter().map(|p| p.len()).sum();
    let mut out = Vec::with_capacity(total);
    for &p in parts {
        out.extend_from_slice(p);
    }
    out
}
