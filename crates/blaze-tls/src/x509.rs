//! Pure `#![no_std]`, zero-`unsafe`, zero-allocation ASN.1 DER cursor and X.509 v3
//! certificate chain + RFC 6125 hostname verifier.
//!
//! Replaces `untrusted` + `rustls-webpki` + `rustls-pki-types` using `blaze-pqc::{nist_ecc, rsa}`
//! and `blaze-ed25519`.

#![blaze::sans_io]

use core::fmt;
use core::net::IpAddr;

use blaze_pqc::nist_ecc::{
    p256_verify_ecdsa_sha256, p256_verify_ecdsa_sha384, p384_verify_ecdsa_sha256,
    p384_verify_ecdsa_sha384,
};
use blaze_pqc::rsa::{MAX_RSA_BYTES, RsaHash, rsa_verify_pkcs1v15, rsa_verify_pss};

use crate::error::{TlsError, X509Error};

/// Maximum certificate chain depth verified (leaf + intermediates -> root).
pub const MAX_CHAIN_DEPTH: usize = 8;

// Bound nested sub-cursors independently of the number of peer certificates.
pub(crate) const MAX_SEQUENCE_DEPTH: u8 = 16;

/// Maximum RSA SPKI DER size accepted (8192-bit modulus + DER wrapper overhead).
pub const MAX_RSA_SPKI_LEN: usize = MAX_RSA_BYTES + 64;

/// Default maximum number of roots in the inline `#![no_std]` [`RootCertStore`].
pub const INLINE_MAX_ROOTS: usize = 16;

/// Default inline DER byte capacity of [`RootCertStore`].
pub const INLINE_ROOT_BYTES: usize = 24_576;

// ---------------------------------------------------------------------------
// ASN.1 DER Tags & OIDs
// ---------------------------------------------------------------------------

const TAG_BOOLEAN: u8 = 0x01;
const TAG_INTEGER: u8 = 0x02;
const TAG_BIT_STRING: u8 = 0x03;
const TAG_OCTET_STRING: u8 = 0x04;
const TAG_NULL: u8 = 0x05;
const TAG_OID: u8 = 0x06;
const TAG_UTC_TIME: u8 = 0x17;
const TAG_GENERALIZED_TIME: u8 = 0x18;
const TAG_SEQUENCE: u8 = 0x30;

// Signature Algorithm OIDs (raw DER value bytes, without tag/len):
// 1.3.101.112 (Ed25519)
const OID_ED25519: &[u8] = &[0x2b, 0x65, 0x70];
// 1.2.840.10045.4.3.2 (ecdsa-with-SHA256)
const OID_ECDSA_SHA256: &[u8] = &[0x2a, 0x86, 0x48, 0xce, 0x3d, 0x04, 0x03, 0x02];
// 1.2.840.10045.4.3.3 (ecdsa-with-SHA384)
const OID_ECDSA_SHA384: &[u8] = &[0x2a, 0x86, 0x48, 0xce, 0x3d, 0x04, 0x03, 0x03];
// 1.2.840.113549.1.1.1 (rsaEncryption)
const OID_RSA_ENCRYPTION: &[u8] = &[0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x01, 0x01];
// 1.2.840.113549.1.1.10 (id-RSASSA-PSS)
const OID_RSA_PSS: &[u8] = &[0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x01, 0x0a];
// 1.2.840.113549.1.1.8 (id-mgf1)
const OID_MGF1: &[u8] = &[0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x01, 0x08];
// 1.2.840.113549.1.1.11 (sha256WithRSAEncryption)
const OID_RSA_PKCS1_SHA256: &[u8] = &[0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x01, 0x0b];
// 1.2.840.113549.1.1.12 (sha384WithRSAEncryption)
const OID_RSA_PKCS1_SHA384: &[u8] = &[0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x01, 0x0c];
// 1.2.840.113549.1.1.13 (sha512WithRSAEncryption)
const OID_RSA_PKCS1_SHA512: &[u8] = &[0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x01, 0x0d];

// Hash OIDs for RSASSA-PSS parameters:
// 2.16.840.1.101.3.4.2.1 (SHA-256)
const OID_SHA256: &[u8] = &[0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x02, 0x01];
// 2.16.840.1.101.3.4.2.2 (SHA-384)
const OID_SHA384: &[u8] = &[0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x02, 0x02];
// 2.16.840.1.101.3.4.2.3 (SHA-512)
const OID_SHA512: &[u8] = &[0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x02, 0x03];

// SPKI EC Public Key & Named Curves:
// 1.2.840.10045.2.1 (id-ecPublicKey)
const OID_EC_PUBLIC_KEY: &[u8] = &[0x2a, 0x86, 0x48, 0xce, 0x3d, 0x02, 0x01];
// 1.2.840.10045.3.1.7 (prime256v1 / secp256r1)
const OID_SECP256R1: &[u8] = &[0x2a, 0x86, 0x48, 0xce, 0x3d, 0x03, 0x01, 0x07];
// 1.3.132.0.34 (secp384r1)
const OID_SECP384R1: &[u8] = &[0x2b, 0x81, 0x04, 0x00, 0x22];

// X.509 v3 Extension OIDs:
// 2.5.29.15 (keyUsage)
const OID_EXT_KEY_USAGE: &[u8] = &[0x55, 0x1d, 0x0f];
// 2.5.29.17 (subjectAltName)
const OID_EXT_SAN: &[u8] = &[0x55, 0x1d, 0x11];
// 2.5.29.19 (basicConstraints)
const OID_EXT_BASIC_CONSTRAINTS: &[u8] = &[0x55, 0x1d, 0x13];
// 2.5.29.37 (extKeyUsage)
const OID_EXT_EKU: &[u8] = &[0x55, 0x1d, 0x25];
// 2.5.29.32 (certificatePolicies) — widely marked critical by public CAs; policy-neutral here
const OID_EXT_CERT_POLICIES: &[u8] = &[0x55, 0x1d, 0x20];
// 1.3.6.1.5.5.7.3.1 (id-kp-serverAuth)
const OID_EKU_SERVER_AUTH: &[u8] = &[0x2b, 0x06, 0x01, 0x05, 0x05, 0x07, 0x03, 0x01];
// 2.5.29.37.0 (anyExtendedKeyUsage)
const OID_EKU_ANY: &[u8] = &[0x55, 0x1d, 0x25, 0x00];

// ---------------------------------------------------------------------------
// Bounded Zero-Panic Canonical ASN.1 DER Cursor
// ---------------------------------------------------------------------------

/// Bounded, zero-panic, zero-allocation canonical ASN.1 DER cursor (replaces `untrusted`).
#[derive(Clone, Copy, Debug)]
pub struct DerCursor<'a> {
    bytes: &'a [u8],
    remaining_depth: u8,
}

impl<'a> DerCursor<'a> {
    /// Wrap a DER byte slice.
    #[inline]
    #[must_use]
    pub const fn new(bytes: &'a [u8]) -> Self {
        Self { bytes, remaining_depth: MAX_SEQUENCE_DEPTH }
    }

    /// Whether all bytes have been consumed.
    #[inline]
    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.bytes.is_empty()
    }

    /// Remaining unconsumed bytes.
    #[inline]
    #[must_use]
    pub const fn remaining(&self) -> &'a [u8] {
        self.bytes
    }

    /// Peek the next tag byte without advancing.
    #[inline]
    #[must_use]
    pub fn peek_tag(&self) -> Option<u8> {
        self.bytes.first().copied()
    }

    /// Require that no trailing bytes remain.
    #[inline]
    pub fn expect_empty(&self) -> Result<(), X509Error> {
        if self.bytes.is_empty() { Ok(()) } else { Err(X509Error::TrailingData) }
    }

    /// Read one canonical DER TLV, returning `(tag, value_slice, full_tlv_slice)`.
    pub fn read_tlv(&mut self) -> Result<(u8, &'a [u8], &'a [u8]), X509Error> {
        let start = self.bytes;
        let (&tag, rest) = start.split_first().ok_or(X509Error::UnexpectedEof)?;
        let (&len_byte, rest) = rest.split_first().ok_or(X509Error::UnexpectedEof)?;

        let (len, after_len) = if len_byte < 0x80 {
            (usize::from(len_byte), rest)
        } else {
            let num_octets = usize::from(len_byte & 0x7f);
            if num_octets == 0 || num_octets > 4 {
                return Err(X509Error::InvalidDerLength);
            }
            let len_bytes = rest.get(..num_octets).ok_or(X509Error::UnexpectedEof)?;
            let tail = rest.get(num_octets..).ok_or(X509Error::UnexpectedEof)?;
            // Canonical DER: no leading zero octet in long-form length.
            if len_bytes.first() == Some(&0) {
                return Err(X509Error::InvalidDerLength);
            }
            let mut val = 0usize;
            for &b in len_bytes {
                val = val
                    .checked_mul(256)
                    .and_then(|n| n.checked_add(usize::from(b)))
                    .ok_or(X509Error::InvalidDerLength)?;
            }
            // Canonical DER: long form only allowed for lengths >= 128.
            if val < 0x80 {
                return Err(X509Error::InvalidDerLength);
            }
            (val, tail)
        };

        let value = after_len.get(..len).ok_or(X509Error::UnexpectedEof)?;
        let tail = after_len.get(len..).ok_or(X509Error::UnexpectedEof)?;
        let consumed = start.len().checked_sub(tail.len()).ok_or(X509Error::InvalidDerLength)?;
        let whole = start.get(..consumed).ok_or(X509Error::UnexpectedEof)?;
        self.bytes = tail;
        Ok((tag, value, whole))
    }

    /// Read a TLV and require its tag equals `expected`, returning `(value_slice, whole_tlv)`.
    pub fn expect_tag(&mut self, expected: u8) -> Result<(&'a [u8], &'a [u8]), X509Error> {
        let (tag, value, whole) = self.read_tlv()?;
        if tag != expected {
            return Err(X509Error::UnexpectedTag { expected, got: tag });
        }
        Ok((value, whole))
    }

    /// Read a `SEQUENCE` and return a sub-cursor over its inner contents plus its full TLV slice.
    pub fn read_sequence(&mut self) -> Result<(DerCursor<'a>, &'a [u8]), X509Error> {
        let remaining_depth = self.remaining_depth.checked_sub(1).ok_or(X509Error::InvalidDerLength)?;
        let (value, whole) = self.expect_tag(TAG_SEQUENCE)?;
        Ok((Self { bytes: value, remaining_depth }, whole))
    }

    /// Read an `OBJECT IDENTIFIER` value slice (raw DER OID content bytes).
    pub fn read_oid(&mut self) -> Result<&'a [u8], X509Error> {
        let (value, _) = self.expect_tag(TAG_OID)?;
        if value.is_empty() {
            return Err(X509Error::InvalidOid);
        }
        // Each base-128 subidentifier must be minimal and terminated, including
        // the combined first two arcs. No integer conversion is needed.
        let mut at_start = true;
        for &octet in value {
            if at_start && octet == 0x80 {
                return Err(X509Error::InvalidOid);
            }
            at_start = octet & 0x80 == 0;
        }
        if !at_start {
            return Err(X509Error::InvalidOid);
        }
        Ok(value)
    }

    /// Read an `OCTET STRING` value slice.
    pub fn read_octet_string(&mut self) -> Result<&'a [u8], X509Error> {
        let (value, _) = self.expect_tag(TAG_OCTET_STRING)?;
        Ok(value)
    }

    /// Read a `BIT STRING` requiring 0 unused bits (standard for keys and signatures).
    pub fn read_bit_string_zero_unused(&mut self) -> Result<&'a [u8], X509Error> {
        let (value, _) = self.expect_tag(TAG_BIT_STRING)?;
        let (&unused, bits) = value.split_first().ok_or(X509Error::InvalidBitString)?;
        if unused != 0 {
            return Err(X509Error::InvalidBitString);
        }
        Ok(bits)
    }

    /// Read a `BIT STRING` returning `(unused_bits, raw_bytes)` (used for `KeyUsage`).
    pub fn read_bit_string_raw(&mut self) -> Result<(u8, &'a [u8]), X509Error> {
        let (value, _) = self.expect_tag(TAG_BIT_STRING)?;
        let (&unused, bits) = value.split_first().ok_or(X509Error::InvalidBitString)?;
        if unused > 7 || (bits.is_empty() && unused != 0) {
            return Err(X509Error::InvalidBitString);
        }
        if unused > 0 {
            let mask = 1u8
                .checked_shl(u32::from(unused))
                .and_then(|n| n.checked_sub(1))
                .ok_or(X509Error::InvalidBitString)?;
            if *bits.last().ok_or(X509Error::InvalidBitString)? & mask != 0 {
                return Err(X509Error::InvalidBitString);
            }
        }
        Ok((unused, bits))
    }

    /// Read a canonical DER `BOOLEAN` (`0x00` = false, `0xFF` = true).
    pub fn read_bool(&mut self) -> Result<bool, X509Error> {
        let (value, _) = self.expect_tag(TAG_BOOLEAN)?;
        match value {
            [0x00] => Ok(false),
            [0xff] => Ok(true),
            _ => Err(X509Error::InvalidExtension("boolean")),
        }
    }

    /// Read a canonical DER non-negative small integer (`INTEGER` fitting in `u8`).
    pub fn read_small_uint_u8(&mut self) -> Result<u8, X509Error> {
        let (value, _) = self.expect_tag(TAG_INTEGER)?;
        match value {
            [b] if *b < 0x80 => Ok(*b),
            [0x00, b] if *b >= 0x80 => Ok(*b),
            _ => Err(X509Error::InvalidExtension("integer")),
        }
    }

    /// Read a DER `INTEGER` validating minimal canonical encoding (returning raw content bytes).
    pub fn read_integer(&mut self) -> Result<&'a [u8], X509Error> {
        let (value, _) = self.expect_tag(TAG_INTEGER)?;
        if matches!(value, [] | [0x00, 0..=0x7f, ..] | [0xff, 0x80..=0xff, ..]) {
            return Err(X509Error::InvalidDerLength);
        }
        Ok(value)
    }

    /// Read an optional NULL parameter; rejects any non-NULL trailing bytes.
    pub fn read_optional_null_and_end(&mut self) -> Result<(), X509Error> {
        if self.is_empty() {
            return Ok(());
        }
        let (val, _) = self.expect_tag(TAG_NULL)?;
        if !val.is_empty() {
            return Err(X509Error::InvalidDerLength);
        }
        self.expect_empty()
    }
}

// ---------------------------------------------------------------------------
// Validated Server Name (DNS Name or IP Address) — Zero Allocation
// ---------------------------------------------------------------------------

/// Validated TLS server name (DNS hostname or literal IP address) for SNI and SAN matching.
#[derive(Clone, PartialEq, Eq)]
pub enum ServerName {
    /// Lowercased ASCII DNS hostname (1..=253 bytes, no trailing dot).
    DnsName { bytes: [u8; 255], len: u8 },
    /// Literal IPv4 or IPv6 address (never sent in SNI per RFC 6066 §3; matched against IP SANs).
    IpAddress(IpAddr),
}

fn valid_dns_labels(name: &str) -> bool {
    name.len() <= 253
        && name.split('.').all(|label| {
            (1..=63).contains(&label.len())
                && label.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'-' || b == b'_')
        })
}

impl ServerName {
    /// Parse and validate a host string (DNS name or IPv4/IPv6 literal without brackets).
    pub fn try_from_str(host: &str) -> Result<Self, TlsError> {
        // Only DNS names may carry a trailing root dot.
        let trimmed = host.strip_suffix('.').unwrap_or(host);
        if let Ok(ip) = trimmed.parse::<IpAddr>() {
            if trimmed.len() != host.len() {
                return Err(TlsError::InvalidServerName);
            }
            return Ok(Self::IpAddress(ip));
        }
        if !valid_dns_labels(trimmed) {
            return Err(TlsError::InvalidServerName);
        }

        let mut bytes = [0u8; 255];
        let name = bytes.get_mut(..trimmed.len()).ok_or(TlsError::InvalidServerName)?;
        name.copy_from_slice(trimmed.as_bytes());
        name.make_ascii_lowercase();
        let Ok(len) = u8::try_from(trimmed.len()) else {
            return Err(TlsError::InvalidServerName);
        };
        Ok(Self::DnsName { bytes, len })
    }

    /// Borrow the normalized DNS hostname if this is a [`ServerName::DnsName`].
    #[must_use]
    pub fn as_dns_str(&self) -> Option<&str> {
        match self {
            Self::DnsName { bytes, len } => {
                let name = bytes.get(..usize::from(*len))?;
                match core::str::from_utf8(name) {
                    Ok(dns) => Some(dns),
                    Err(_) => None,
                }
            }
            Self::IpAddress(_) => None,
        }
    }
}

impl fmt::Debug for ServerName {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::DnsName { .. } => {
                let s = self.as_dns_str().unwrap_or("<dns>");
                write!(f, "ServerName::DnsName({s:?})")
            }
            Self::IpAddress(ip) => write!(f, "ServerName::IpAddress({ip})"),
        }
    }
}

// ---------------------------------------------------------------------------
// Public Keys, Signature Algorithms, and X.509 Extensions
// ---------------------------------------------------------------------------

/// Borrowed SubjectPublicKeyInfo key material.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum PublicKey<'a> {
    Ed25519([u8; 32]),
    EcdsaP256(&'a [u8]),
    EcdsaP384(&'a [u8]),
    Rsa(&'a [u8]),
}

/// Owned copy of a verified leaf certificate's public key (proof token for `CertificateVerify`).
#[derive(Clone, Debug)]
pub enum OwnedPublicKey {
    Ed25519([u8; 32]),
    EcdsaP256([u8; 65]),
    EcdsaP384([u8; 97]),
    Rsa { der: [u8; MAX_RSA_SPKI_LEN], len: usize },
}

impl OwnedPublicKey {
    /// Copy a borrowed [`PublicKey`] into an owned fixed-size buffer.
    pub fn from_borrowed(pk: PublicKey<'_>) -> Result<Self, X509Error> {
        match pk {
            PublicKey::Ed25519(k) => Ok(Self::Ed25519(k)),
            PublicKey::EcdsaP256(bytes) => Ok(Self::EcdsaP256(bytes.try_into()?)),
            PublicKey::EcdsaP384(bytes) => Ok(Self::EcdsaP384(bytes.try_into()?)),
            PublicKey::Rsa(bytes) => {
                let mut der = [0u8; MAX_RSA_SPKI_LEN];
                der.get_mut(..bytes.len()).ok_or(X509Error::InvalidPublicKey)?.copy_from_slice(bytes);
                Ok(Self::Rsa { der, len: bytes.len() })
            }
        }
    }

    /// Borrow as [`PublicKey`]. A manually constructed out-of-range RSA length
    /// yields empty (invalid) DER so verification cannot accept a truncated key.
    #[must_use]
    pub fn as_borrowed(&self) -> PublicKey<'_> {
        match self {
            Self::Ed25519(k) => PublicKey::Ed25519(*k),
            Self::EcdsaP256(k) => PublicKey::EcdsaP256(k),
            Self::EcdsaP384(k) => PublicKey::EcdsaP384(k),
            Self::Rsa { der, len } => PublicKey::Rsa(der.get(..*len).unwrap_or(&[])),
        }
    }
}

/// X.509 certificate signature algorithm.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum CertSignatureAlgorithm {
    Ed25519,
    EcdsaSha256,
    EcdsaSha384,
    RsaPkcs1Sha256,
    RsaPkcs1Sha384,
    RsaPkcs1Sha512,
    RsaPss(RsaHash),
}

/// Parsed X.509 `BasicConstraints` extension (`2.5.29.19`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct BasicConstraints {
    pub is_ca: bool,
    pub path_len: Option<u8>,
}

/// Parsed X.509 `KeyUsage` extension (`2.5.29.15`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct KeyUsage {
    pub digital_signature: bool,
    pub key_cert_sign: bool,
}

/// Zero-copy parsed X.509 certificate borrowing slices from the original DER buffer.
#[derive(Clone, Copy, Debug)]
pub struct ParsedCert<'a> {
    pub tbs_der: &'a [u8],
    pub sig_alg: CertSignatureAlgorithm,
    pub sig_value: &'a [u8],
    pub issuer_raw: &'a [u8],
    pub subject_raw: &'a [u8],
    pub not_before: u64,
    pub not_after: u64,
    pub public_key: PublicKey<'a>,
    pub basic_constraints: Option<BasicConstraints>,
    pub key_usage: Option<KeyUsage>,
    pub eku_present: bool,
    pub eku_server_auth: bool,
    pub san_raw: Option<&'a [u8]>,
}

/// Parsed X.509 root trust anchor (verified once on load).
#[derive(Clone, Copy, Debug)]
pub struct TrustAnchor<'a> {
    pub subject_raw: &'a [u8],
    pub public_key: PublicKey<'a>,
    pub not_before: u64,
    pub not_after: u64,
    pub cert_sha256: [u8; 32],
}

/// Trait implemented by trust anchor stores (both inline `#![no_std]` [`RootCertStore`]
/// and heap-backed system root stores in `blaze-http`).
pub trait RootStore {
    /// Total number of trusted root anchors in this store.
    fn anchor_count(&self) -> usize;

    /// Borrow the parsed trust anchor at `index`.
    fn anchor(&self, index: usize) -> Option<TrustAnchor<'_>>;

    /// Whether the store holds zero roots.
    fn is_empty(&self) -> bool {
        self.anchor_count() == 0
    }
}

/// Custom server certificate verification hook (e.g. WebPKI root store OR WebTransport
/// `serverCertificateHashes` SHA-256 pinning).
pub trait CertVerifier {
    /// Verify the server's certificate chain and return the verified leaf public key.
    fn verify_server_cert(
        &self,
        leaf_der: &[u8],
        intermediate_ders: &[&[u8]],
        server_name: &ServerName,
        now_unix_secs: u64,
    ) -> Result<OwnedPublicKey, X509Error>;
}

/// Standard RFC 5280 + RFC 6125 WebPKI certificate verifier backed by any [`RootStore`].
pub struct RootStoreVerifier<'a>(pub &'a dyn RootStore);

impl CertVerifier for RootStoreVerifier<'_> {
    fn verify_server_cert(
        &self,
        leaf_der: &[u8],
        intermediate_ders: &[&[u8]],
        server_name: &ServerName,
        now_unix_secs: u64,
    ) -> Result<OwnedPublicKey, X509Error> {
        verify_server_chain(leaf_der, intermediate_ders, self.0, server_name, now_unix_secs)
    }
}

/// Parse and validate a single DER-encoded root certificate as a [`TrustAnchor`].
pub fn parse_trust_anchor(der: &[u8]) -> Result<TrustAnchor<'_>, X509Error> {
    let cert = parse_certificate(der)?;
    Ok(TrustAnchor {
        subject_raw: cert.subject_raw,
        public_key: cert.public_key,
        not_before: cert.not_before,
        not_after: cert.not_after,
        cert_sha256: blaze_sha256::digest(der),
    })
}

/// Inline, fixed-capacity `#![no_std]` root certificate store (zero heap allocation).
///
/// Holds up to [`INLINE_MAX_ROOTS`] DER root certificates in a contiguous inline byte slab.
/// For large OS trust stores (150+ CAs), callers can implement [`RootStore`] over a flat slab.
pub struct RootCertStore {
    // Valid DER is nonempty. Each exclusive end starts the next certificate,
    // and zero marks the unused suffix of this 24 KiB slab's directory.
    ends: [u16; INLINE_MAX_ROOTS],
    der_bytes: [u8; INLINE_ROOT_BYTES],
}

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<RootCertStore>() == 24_608);

impl RootCertStore {
    /// Create an empty root store (refuses every server certificate).
    #[must_use]
    pub const fn empty() -> Self {
        Self { ends: [0; INLINE_MAX_ROOTS], der_bytes: [0u8; INLINE_ROOT_BYTES] }
    }

    /// Validate and add a DER-encoded X.509 root certificate to the store.
    pub fn add_der(&mut self, der: &[u8]) -> Result<(), X509Error> {
        let _validated = parse_trust_anchor(der)?;
        let count = self.len();
        let start = self.start(count).ok_or(X509Error::RootStoreFull)?;
        let slot = self.ends.get_mut(count).ok_or(X509Error::RootStoreFull)?;
        let end = start.checked_add(der.len()).ok_or(X509Error::RootStoreFull)?;
        let Ok(offset) = u16::try_from(end) else {
            return Err(X509Error::RootStoreFull);
        };
        self.der_bytes
            .get_mut(start..end)
            .ok_or(X509Error::RootStoreFull)?
            .copy_from_slice(der);
        *slot = offset;
        Ok(())
    }

    fn start(&self, index: usize) -> Option<usize> {
        Some(usize::from(self.ends.get(..index)?.last().copied().unwrap_or(0)))
    }

    /// Number of stored root certificates.
    #[inline]
    #[must_use]
    pub const fn len(&self) -> usize {
        let mut used = self.ends.as_slice();
        while let Some((&0, rest)) = used.split_last() {
            used = rest;
        }
        used.len()
    }

    /// Whether the store is empty.
    #[inline]
    #[must_use]
    pub const fn is_empty(&self) -> bool {
        matches!(self.ends.first(), None | Some(&0))
    }
}

impl RootStore for RootCertStore {
    fn anchor_count(&self) -> usize {
        self.len()
    }

    fn anchor(&self, index: usize) -> Option<TrustAnchor<'_>> {
        let end = usize::from(*self.ends.get(index)?);
        if end == 0 {
            return None;
        }
        let start = self.start(index)?;
        match parse_trust_anchor(self.der_bytes.get(start..end)?) {
            Ok(anchor) => Some(anchor),
            Err(_) => None,
        }
    }
}

impl fmt::Debug for RootCertStore {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let count = self.len();
        let der_len = self.start(count).ok_or(fmt::Error)?;
        f.debug_struct("RootCertStore")
            .field("count", &count)
            .field("der_len", &der_len)
            .finish()
    }
}

// ---------------------------------------------------------------------------
// Parsing X.509 Certificates (RFC 5280)
// ---------------------------------------------------------------------------

fn parse_hash_alg_id(der: &[u8]) -> Result<RsaHash, X509Error> {
    let mut seq = DerCursor::new(der);
    let (mut inner, _) = seq.read_sequence()?;
    seq.expect_empty()?;
    let oid = inner.read_oid()?;
    inner.read_optional_null_and_end()?;
    if oid == OID_SHA256 {
        Ok(RsaHash::Sha256)
    } else if oid == OID_SHA384 {
        Ok(RsaHash::Sha384)
    } else if oid == OID_SHA512 {
        Ok(RsaHash::Sha512)
    } else {
        Err(X509Error::UnsupportedSignatureAlgorithm)
    }
}

fn parse_rsa_pss_params(params: &[u8]) -> Result<RsaHash, X509Error> {
    let mut outer = DerCursor::new(params);
    let (mut seq, _) = outer.read_sequence()?;
    outer.expect_empty()?;

    let mut hash = None;
    let mut mgf_hash = None;
    let mut salt_len: Option<u8> = None;

    if seq.peek_tag() == Some(0xa0) {
        let (v, _) = seq.expect_tag(0xa0)?;
        hash = Some(parse_hash_alg_id(v)?);
    }
    if seq.peek_tag() == Some(0xa1) {
        let (v, _) = seq.expect_tag(0xa1)?;
        let mut mgf_outer = DerCursor::new(v);
        let (mut mgf_seq, _) = mgf_outer.read_sequence()?;
        mgf_outer.expect_empty()?;
        let mgf_oid = mgf_seq.read_oid()?;
        if mgf_oid != OID_MGF1 {
            return Err(X509Error::UnsupportedSignatureAlgorithm);
        }
        mgf_hash = Some(parse_hash_alg_id(mgf_seq.remaining())?);
    }
    if seq.peek_tag() == Some(0xa2) {
        let (v, _) = seq.expect_tag(0xa2)?;
        let mut sl = DerCursor::new(v);
        salt_len = Some(sl.read_small_uint_u8()?);
        sl.expect_empty()?;
    }
    if seq.peek_tag() == Some(0xa3) {
        let (v, _) = seq.expect_tag(0xa3)?;
        let mut tf = DerCursor::new(v);
        let trailer = tf.read_small_uint_u8()?;
        tf.expect_empty()?;
        if trailer != 1 {
            return Err(X509Error::UnsupportedSignatureAlgorithm);
        }
    }
    seq.expect_empty()?;

    let h = hash.ok_or(X509Error::UnsupportedSignatureAlgorithm)?;
    if mgf_hash != Some(h) {
        return Err(X509Error::UnsupportedSignatureAlgorithm);
    }
    let expected_salt = match h {
        RsaHash::Sha256 => 32u8,
        RsaHash::Sha384 => 48u8,
        RsaHash::Sha512 => 64u8,
    };
    if salt_len != Some(expected_salt) {
        return Err(X509Error::UnsupportedSignatureAlgorithm);
    }
    Ok(h)
}

fn parse_signature_algorithm<'a>(
    cursor: &mut DerCursor<'a>,
) -> Result<(CertSignatureAlgorithm, &'a [u8]), X509Error> {
    let (mut seq, whole) = cursor.read_sequence()?;
    let oid = seq.read_oid()?;
    let alg = if oid == OID_ED25519 {
        seq.expect_empty()?;
        CertSignatureAlgorithm::Ed25519
    } else if oid == OID_ECDSA_SHA256 {
        seq.expect_empty()?;
        CertSignatureAlgorithm::EcdsaSha256
    } else if oid == OID_ECDSA_SHA384 {
        seq.expect_empty()?;
        CertSignatureAlgorithm::EcdsaSha384
    } else if oid == OID_RSA_PKCS1_SHA256 {
        seq.read_optional_null_and_end()?;
        CertSignatureAlgorithm::RsaPkcs1Sha256
    } else if oid == OID_RSA_PKCS1_SHA384 {
        seq.read_optional_null_and_end()?;
        CertSignatureAlgorithm::RsaPkcs1Sha384
    } else if oid == OID_RSA_PKCS1_SHA512 {
        seq.read_optional_null_and_end()?;
        CertSignatureAlgorithm::RsaPkcs1Sha512
    } else if oid == OID_RSA_PSS {
        let h = parse_rsa_pss_params(seq.remaining())?;
        CertSignatureAlgorithm::RsaPss(h)
    } else {
        return Err(X509Error::UnsupportedSignatureAlgorithm);
    };
    Ok((alg, whole))
}

fn parse_spki<'a>(cursor: &mut DerCursor<'a>) -> Result<PublicKey<'a>, X509Error> {
    let (mut spki, _) = cursor.read_sequence()?;
    let (mut alg_seq, _) = spki.read_sequence()?;
    let oid = alg_seq.read_oid()?;
    let key_bits = spki.read_bit_string_zero_unused()?;
    spki.expect_empty()?;

    if oid == OID_ED25519 {
        alg_seq.expect_empty()?;
        let arr: [u8; 32] = key_bits.try_into()?;
        // Validate canonical Ed25519 key once at parse time.
        blaze_ed25519::VerifyingKey::decode(&arr).map_err(X509Error::Ed25519Key)?;
        Ok(PublicKey::Ed25519(arr))
    } else if oid == OID_EC_PUBLIC_KEY {
        let curve_oid = alg_seq.read_oid()?;
        alg_seq.expect_empty()?;
        if curve_oid == OID_SECP256R1 {
            if key_bits.len() != 65 || key_bits.first() != Some(&0x04) {
                return Err(X509Error::InvalidPublicKey);
            }
            Ok(PublicKey::EcdsaP256(key_bits))
        } else if curve_oid == OID_SECP384R1 {
            if key_bits.len() != 97 || key_bits.first() != Some(&0x04) {
                return Err(X509Error::InvalidPublicKey);
            }
            Ok(PublicKey::EcdsaP384(key_bits))
        } else {
            Err(X509Error::UnsupportedPublicKey)
        }
    } else if oid == OID_RSA_ENCRYPTION {
        alg_seq.read_optional_null_and_end()?;
        // Basic structural validation of RSAPublicKey ::= SEQUENCE { n INTEGER, e INTEGER }.
        let mut rsa_c = DerCursor::new(key_bits);
        let (mut rsa_seq, _) = rsa_c.read_sequence()?;
        rsa_c.expect_empty()?;
        let _n = rsa_seq.read_integer()?;
        let _e = rsa_seq.read_integer()?;
        rsa_seq.expect_empty()?;
        Ok(PublicKey::Rsa(key_bits))
    } else {
        Err(X509Error::UnsupportedPublicKey)
    }
}

fn parse_2_digits(bytes: &mut &[u8]) -> Result<u32, X509Error> {
    let [tens, ones, rest @ ..] = *bytes else {
        return Err(X509Error::InvalidValidityTime);
    };
    let tens = char::from(*tens).to_digit(10).ok_or(X509Error::InvalidValidityTime)?;
    let ones = char::from(*ones).to_digit(10).ok_or(X509Error::InvalidValidityTime)?;
    *bytes = rest;
    tens.checked_mul(10)
        .and_then(|n| n.checked_add(ones))
        .ok_or(X509Error::InvalidValidityTime)
}

fn is_leap_year(year: i64) -> bool {
    (year % 4 == 0 && year % 100 != 0) || (year % 400 == 0)
}

fn days_in_month(year: i64, month: u32) -> u32 {
    match month {
        1 | 3 | 5 | 7 | 8 | 10 | 12 => 31,
        4 | 6 | 9 | 11 => 30,
        2 => {
            if is_leap_year(year) {
                29
            } else {
                28
            }
        }
        _ => 0,
    }
}

/// Convert a validated proleptic Gregorian UTC timestamp to Unix seconds (Howard Hinnant's
/// `days_from_civil`).
fn civil_to_unix_secs(
    year: i64,
    month: u32,
    day: u32,
    hour: u32,
    min: u32,
    sec: u32,
) -> Result<i64, X509Error> {
    if !(1..=12).contains(&month) {
        return Err(X509Error::InvalidValidityTime);
    }
    let max_day = days_in_month(year, month);
    if day == 0 || day > max_day || hour > 23 || min > 59 || sec > 59 {
        return Err(X509Error::InvalidValidityTime);
    }
    let invalid = X509Error::InvalidValidityTime;
    let y = year.checked_sub(i64::from(month <= 2)).ok_or(invalid)?;
    let era = y.checked_div_euclid(400).ok_or(invalid)?;
    let yoe = y.rem_euclid(400);
    // Number the months from March, placing leap day at the end of the year.
    let m = i64::from(month).checked_add(if month > 2 { -3 } else { 9 }).ok_or(invalid)?;
    let doy = m
        .checked_mul(153)
        .and_then(|n| n.checked_add(2))
        .and_then(|n| n.checked_div(5))
        .and_then(|n| n.checked_add(i64::from(day)))
        .and_then(|n| n.checked_sub(1))
        .ok_or(invalid)?;
    let doe = yoe
        .checked_mul(365)
        .and_then(|n| n.checked_add(yoe.checked_div(4)?))
        .and_then(|n| n.checked_sub(yoe.checked_div(100)?))
        .and_then(|n| n.checked_add(doy))
        .ok_or(invalid)?;
    let days = era
        .checked_mul(146_097)
        .and_then(|n| n.checked_add(doe))
        .and_then(|n| n.checked_sub(719_468))
        .ok_or(invalid)?;
    days.checked_mul(24)
        .and_then(|n| n.checked_add(i64::from(hour)))
        .and_then(|n| n.checked_mul(60))
        .and_then(|n| n.checked_add(i64::from(min)))
        .and_then(|n| n.checked_mul(60))
        .and_then(|n| n.checked_add(i64::from(sec)))
        .ok_or(invalid)
}

fn parse_x509_time(cursor: &mut DerCursor<'_>) -> Result<i64, X509Error> {
    let (tag, mut value, _) = cursor.read_tlv()?;
    let invalid = X509Error::InvalidValidityTime;
    let year = match tag {
        TAG_UTC_TIME => {
            // RFC 5280 §4.1.2.5.1: YYMMDDHHMMSSZ (13 bytes).
            let yy = parse_2_digits(&mut value)?;
            yy.checked_add(if yy >= 50 { 1900 } else { 2000 }).ok_or(invalid)?
        }
        TAG_GENERALIZED_TIME => {
            // RFC 5280 §4.1.2.5.2: YYYYMMDDHHMMSSZ (15 bytes).
            let cc = parse_2_digits(&mut value)?;
            let yy = parse_2_digits(&mut value)?;
            cc.checked_mul(100).and_then(|n| n.checked_add(yy)).ok_or(invalid)?
        }
        _ => return Err(invalid),
    };
    let month = parse_2_digits(&mut value)?;
    let day = parse_2_digits(&mut value)?;
    let hour = parse_2_digits(&mut value)?;
    let min = parse_2_digits(&mut value)?;
    let sec = parse_2_digits(&mut value)?;
    if value != b"Z" {
        return Err(invalid);
    }
    civil_to_unix_secs(i64::from(year), month, day, hour, min, sec)
}

fn parse_basic_constraints(bytes: &[u8]) -> Result<BasicConstraints, X509Error> {
    let mut outer = DerCursor::new(bytes);
    let (mut seq, _) = outer.read_sequence()?;
    outer.expect_empty()?;
    let mut is_ca = false;
    let mut path_len = None;
    if seq.peek_tag() == Some(TAG_BOOLEAN) {
        is_ca = seq.read_bool()?;
    }
    if seq.peek_tag() == Some(TAG_INTEGER) {
        if !is_ca {
            return Err(X509Error::InvalidExtension("pathLenConstraint requires CA"));
        }
        path_len = Some(seq.read_small_uint_u8()?);
    }
    seq.expect_empty()?;
    Ok(BasicConstraints { is_ca, path_len })
}

fn parse_key_usage(bytes: &[u8]) -> Result<KeyUsage, X509Error> {
    let mut outer = DerCursor::new(bytes);
    let (_, bits) = outer.read_bit_string_raw()?;
    outer.expect_empty()?;
    // read_bit_string_raw already rejects nonzero unused bits.
    let first = *bits.first().ok_or(X509Error::InvalidBitString)?;
    // ASN.1 BIT STRING bit 0 is MSB (0x80) = digitalSignature; bit 5 (0x04) = keyCertSign.
    let digital_signature = (first & 0x80) != 0;
    let key_cert_sign = (first & 0x04) != 0;
    Ok(KeyUsage { digital_signature, key_cert_sign })
}

fn parse_eku_allows_server_auth(bytes: &[u8]) -> Result<bool, X509Error> {
    let mut outer = DerCursor::new(bytes);
    let (mut seq, _) = outer.read_sequence()?;
    outer.expect_empty()?;
    let mut allowed = false;
    while !seq.is_empty() {
        let oid = seq.read_oid()?;
        if oid == OID_EKU_SERVER_AUTH || oid == OID_EKU_ANY {
            allowed = true;
        }
    }
    Ok(allowed)
}

/// Parse a DER-encoded X.509 certificate without heap allocation.
pub fn parse_certificate(der: &[u8]) -> Result<ParsedCert<'_>, X509Error> {
    if der.len() > crate::HS_REASSEMBLY_CAP {
        return Err(X509Error::InvalidDerLength);
    }
    let mut root = DerCursor::new(der);
    let (mut cert_seq, _) = root.read_sequence()?;
    root.expect_empty()?;

    let (mut tbs, tbs_der) = cert_seq.read_sequence()?;
    let (outer_sig_alg, outer_alg_raw) = parse_signature_algorithm(&mut cert_seq)?;
    let sig_value = cert_seq.read_bit_string_zero_unused()?;
    cert_seq.expect_empty()?;

    // Optional [0] EXPLICIT version (default v1 = 0).
    let version = if tbs.peek_tag() == Some(0xa0) {
        let (v_bytes, _) = tbs.expect_tag(0xa0)?;
        let mut vc = DerCursor::new(v_bytes);
        let v = vc.read_small_uint_u8()?;
        vc.expect_empty()?;
        v
    } else {
        0
    };
    if version != 0 && version != 2 {
        return Err(X509Error::UnsupportedVersion(version));
    }

    // serialNumber
    let _serial = tbs.read_integer()?;
    // signature (must match outer signatureAlgorithm per RFC 5280 §4.1.1.2)
    let (_inner_sig_alg, inner_alg_raw) = parse_signature_algorithm(&mut tbs)?;
    if inner_alg_raw != outer_alg_raw {
        return Err(X509Error::SignatureAlgorithmMismatch);
    }

    // issuer (raw DER SEQUENCE)
    let (_, issuer_raw) = tbs.read_sequence()?;

    // validity
    let (mut validity, _) = tbs.read_sequence()?;
    let not_before = parse_x509_time(&mut validity)?;
    let not_after = parse_x509_time(&mut validity)?;
    validity.expect_empty()?;
    if not_before > not_after {
        return Err(X509Error::InvalidValidityTime);
    }
    // Only the start can be clamped to the unsigned clock's epoch. An earlier
    // expiration would otherwise make an expired certificate valid at second zero.
    let (Ok(not_before), Ok(not_after)) = (u64::try_from(not_before.max(0)), u64::try_from(not_after)) else {
        return Err(X509Error::InvalidValidityTime);
    };

    // subject (raw DER SEQUENCE)
    let (_, subject_raw) = tbs.read_sequence()?;

    // subjectPublicKeyInfo
    let public_key = parse_spki(&mut tbs)?;

    // Optional [1] issuerUniqueID and [2] subjectUniqueID (v2/v3).
    if tbs.peek_tag() == Some(0x81) {
        tbs.expect_tag(0x81)?;
    }
    if tbs.peek_tag() == Some(0x82) {
        tbs.expect_tag(0x82)?;
    }

    // Optional [3] EXPLICIT extensions (v3 only).
    let mut basic_constraints = None;
    let mut key_usage = None;
    let mut eku_present = false;
    let mut eku_server_auth = false;
    let mut san_raw = None;

    if tbs.peek_tag() == Some(0xa3) {
        if version != 2 {
            return Err(X509Error::UnsupportedVersion(version));
        }
        let (ext_wrap, _) = tbs.expect_tag(0xa3)?;
        let mut ew = DerCursor::new(ext_wrap);
        let (mut ext_list, _) = ew.read_sequence()?;
        ew.expect_empty()?;

        let mut seen_oids: [&[u8]; 64] = [&[]; 64];
        let mut seen_count = 0usize;

        while !ext_list.is_empty() {
            let full = X509Error::InvalidExtension("too many extensions");
            if seen_count >= seen_oids.len() {
                return Err(full);
            }
            let seen = seen_oids.get(..seen_count).ok_or(full)?;
            let (mut ext, _) = ext_list.read_sequence()?;
            let oid = ext.read_oid()?;

            // Reject duplicate extension OIDs (RFC 5280 §4.2).
            if seen.contains(&oid) {
                return Err(X509Error::DuplicateExtension);
            }
            *seen_oids.get_mut(seen_count).ok_or(full)? = oid;
            seen_count = seen_count.checked_add(1).ok_or(full)?;

            let critical = if ext.peek_tag() == Some(TAG_BOOLEAN) {
                ext.read_bool()?
            } else {
                false
            };
            let ext_val = ext.read_octet_string()?;
            ext.expect_empty()?;

            if oid == OID_EXT_BASIC_CONSTRAINTS {
                basic_constraints = Some(parse_basic_constraints(ext_val)?);
            } else if oid == OID_EXT_KEY_USAGE {
                key_usage = Some(parse_key_usage(ext_val)?);
            } else if oid == OID_EXT_EKU {
                eku_present = true;
                eku_server_auth = parse_eku_allows_server_auth(ext_val)?;
            } else if oid == OID_EXT_SAN {
                let mut sc = DerCursor::new(ext_val);
                let (san_seq, _) = sc.read_sequence()?;
                sc.expect_empty()?;
                san_raw = Some(san_seq.remaining());
            } else if oid == OID_EXT_CERT_POLICIES {
                // Policy-neutral WebPKI client accepts certificatePolicies even when critical.
            } else if critical {
                return Err(X509Error::UnsupportedCriticalExtension);
            }
        }
    }
    tbs.expect_empty()?;

    Ok(ParsedCert {
        tbs_der,
        sig_alg: outer_sig_alg,
        sig_value,
        issuer_raw,
        subject_raw,
        not_before,
        not_after,
        public_key,
        basic_constraints,
        key_usage,
        eku_present,
        eku_server_auth,
        san_raw,
    })
}

// ---------------------------------------------------------------------------
// RFC 6125 Hostname & IP Matching over SubjectAltName
// ---------------------------------------------------------------------------

/// RFC 6125 §6.4.3 DNS pattern matching against a lowercased validated `target`.
///
/// Wildcard `*` is ONLY allowed as the complete leftmost label (`*.example.com`) with at least
/// two remaining labels (`*.com` refused) and matches exactly one non-empty label.
#[must_use]
pub fn dns_pattern_matches(pattern_raw: &[u8], target: &str) -> bool {
    let Ok(pattern) = core::str::from_utf8(pattern_raw) else {
        return false;
    };
    if pattern.len() > 253 || !valid_dns_labels(target) || target.parse::<IpAddr>().is_ok() {
        return false;
    }

    if let Some(suffix) = pattern.strip_prefix("*.") {
        // Must have at least two labels after `*.` (e.g. `example.com`, never `*.com`).
        if !suffix.contains('.') || !valid_dns_labels(suffix) {
            return false;
        }
        // Target must have `<leftmost-label>.<suffix>` with exactly one leftmost label.
        let Some((_, rest)) = target.split_once('.') else {
            return false;
        };
        rest.eq_ignore_ascii_case(suffix)
    } else {
        valid_dns_labels(pattern) && pattern.eq_ignore_ascii_case(target)
    }
}

/// Check whether `san_raw` (inner bytes of the SAN `SEQUENCE`) contains a matching DNS or IP
/// entry for `server_name`.
pub fn check_san_matches(san_raw: Option<&[u8]>, server_name: &ServerName) -> Result<(), X509Error> {
    let Some(raw) = san_raw else {
        return Err(X509Error::HostnameMismatch);
    };
    let mut cursor = DerCursor::new(raw);
    let mut matched = false;
    while !cursor.is_empty() {
        let (tag, value, _) = cursor.read_tlv()?;
        if tag == 0x87 && !matches!(value.len(), 4 | 16) {
            return Err(X509Error::InvalidExtension("invalid iPAddress SAN length"));
        }
        match (tag, server_name) {
            // [2] IMPLICIT IA5String (dNSName)
            (0x82, ServerName::DnsName { .. }) => {
                if let Some(target) = server_name.as_dns_str() {
                    matched |= dns_pattern_matches(value, target);
                }
            }
            // [7] IMPLICIT OCTET STRING (iPAddress)
            (0x87, ServerName::IpAddress(IpAddr::V4(v4))) => {
                matched |= value == v4.octets();
            }
            (0x87, ServerName::IpAddress(IpAddr::V6(v6))) => {
                matched |= value == v6.octets();
            }
            (_, ServerName::DnsName { .. } | ServerName::IpAddress(IpAddr::V4(_) | IpAddr::V6(_))) => {}
        }
    }
    if matched { Ok(()) } else { Err(X509Error::HostnameMismatch) }
}

// ---------------------------------------------------------------------------
// Cryptographic Signature Verification & Chain Building
// ---------------------------------------------------------------------------

/// Verify `cert`'s TBSCertificate signature using `issuer_key`.
pub fn verify_cert_signature(
    issuer_key: PublicKey<'_>,
    cert: &ParsedCert<'_>,
) -> Result<(), X509Error> {
    let ok = match (issuer_key, cert.sig_alg) {
        (PublicKey::Ed25519(pk), CertSignatureAlgorithm::Ed25519) => {
            let Ok(sig): Result<[u8; 64], _> = cert.sig_value.try_into() else {
                return Err(X509Error::BadSignature);
            };
            blaze_ed25519::verify(&pk, cert.tbs_der, &sig).is_ok()
        }
        (PublicKey::EcdsaP256(pk), CertSignatureAlgorithm::EcdsaSha256) => {
            p256_verify_ecdsa_sha256(pk, cert.tbs_der, cert.sig_value)
        }
        (PublicKey::EcdsaP256(pk), CertSignatureAlgorithm::EcdsaSha384) => {
            p256_verify_ecdsa_sha384(pk, cert.tbs_der, cert.sig_value)
        }
        (PublicKey::EcdsaP384(pk), CertSignatureAlgorithm::EcdsaSha384) => {
            p384_verify_ecdsa_sha384(pk, cert.tbs_der, cert.sig_value)
        }
        (PublicKey::EcdsaP384(pk), CertSignatureAlgorithm::EcdsaSha256) => {
            p384_verify_ecdsa_sha256(pk, cert.tbs_der, cert.sig_value)
        }
        (PublicKey::Rsa(pk), CertSignatureAlgorithm::RsaPkcs1Sha256) => {
            rsa_verify_pkcs1v15(pk, RsaHash::Sha256, cert.tbs_der, cert.sig_value)
        }
        (PublicKey::Rsa(pk), CertSignatureAlgorithm::RsaPkcs1Sha384) => {
            rsa_verify_pkcs1v15(pk, RsaHash::Sha384, cert.tbs_der, cert.sig_value)
        }
        (PublicKey::Rsa(pk), CertSignatureAlgorithm::RsaPkcs1Sha512) => {
            rsa_verify_pkcs1v15(pk, RsaHash::Sha512, cert.tbs_der, cert.sig_value)
        }
        (PublicKey::Rsa(pk), CertSignatureAlgorithm::RsaPss(hash)) => {
            rsa_verify_pss(pk, hash, cert.tbs_der, cert.sig_value)
        }
        (
            PublicKey::EcdsaP256(_) | PublicKey::EcdsaP384(_) | PublicKey::Rsa(_),
            CertSignatureAlgorithm::Ed25519,
        )
        | (
            PublicKey::Ed25519(_) | PublicKey::Rsa(_),
            CertSignatureAlgorithm::EcdsaSha256 | CertSignatureAlgorithm::EcdsaSha384,
        )
        | (
            PublicKey::Ed25519(_) | PublicKey::EcdsaP256(_) | PublicKey::EcdsaP384(_),
            CertSignatureAlgorithm::RsaPkcs1Sha256
            | CertSignatureAlgorithm::RsaPkcs1Sha384
            | CertSignatureAlgorithm::RsaPkcs1Sha512
            | CertSignatureAlgorithm::RsaPss(_),
        ) => return Err(X509Error::BadSignature),
    };
    if ok { Ok(()) } else { Err(X509Error::BadSignature) }
}

fn check_validity(not_before: u64, not_after: u64, now_unix_secs: u64) -> Result<(), X509Error> {
    if now_unix_secs < not_before {
        return Err(X509Error::NotYetValid { now: now_unix_secs, not_before });
    }
    if now_unix_secs > not_after {
        return Err(X509Error::Expired { now: now_unix_secs, not_after });
    }
    Ok(())
}

fn verify_path_recursive(
    current: &ParsedCert<'_>,
    intermediates: &[ParsedCert<'_>],
    used_mask: u32,
    depth: usize,
    roots: &dyn RootStore,
    now_unix_secs: u64,
    sig_budget: &mut usize,
) -> Result<(), X509Error> {
    if depth >= MAX_CHAIN_DEPTH {
        return Err(X509Error::ChainTooDeep);
    }

    let mut last_err: Option<X509Error> = None;

    // 1. Try matching directly against a trusted root anchor in `roots`.
    let anchor_count = roots.anchor_count();
    for i in 0..anchor_count {
        let Some(anchor) = roots.anchor(i) else {
            continue;
        };
        if anchor.subject_raw != current.issuer_raw {
            continue;
        }
        if let Err(e) = check_validity(anchor.not_before, anchor.not_after, now_unix_secs) {
            last_err = Some(e);
            continue;
        }
        *sig_budget = sig_budget.checked_sub(1).ok_or(X509Error::ChainTooDeep)?;
        match verify_cert_signature(anchor.public_key, current) {
            Ok(()) => return Ok(()),
            Err(e) => last_err = Some(e),
        }
    }

    // 2. Try stepping through an unused intermediate CA certificate.
    for (idx, inter) in intermediates.iter().enumerate() {
        let Ok(shift) = u32::try_from(idx) else {
            return Err(X509Error::ChainTooDeep);
        };
        let bit = 1u32.checked_shl(shift).ok_or(X509Error::ChainTooDeep)?;
        if (used_mask & bit) != 0 {
            continue;
        }
        if inter.subject_raw != current.issuer_raw {
            continue;
        }
        // RFC 5280 §6.1.4: intermediate CA MUST assert BasicConstraints cA = true.
        let Some(bc) = inter.basic_constraints else {
            last_err = Some(X509Error::InvalidCaConstraints);
            continue;
        };
        if !bc.is_ca {
            last_err = Some(X509Error::InvalidCaConstraints);
            continue;
        }
        // pathLenConstraint counts the maximum number of non-self-issued intermediate CAs
        // below this CA (`depth` intermediates are already below `inter`).
        if let Some(max_below) = bc.path_len {
            if depth > usize::from(max_below) {
                last_err = Some(X509Error::InvalidCaConstraints);
                continue;
            }
        }
        // If KeyUsage is present on an intermediate CA, keyCertSign MUST be set.
        if let Some(ku) = inter.key_usage {
            if !ku.key_cert_sign {
                last_err = Some(X509Error::InvalidCaConstraints);
                continue;
            }
        }
        if inter.eku_present && !inter.eku_server_auth {
            last_err = Some(X509Error::InvalidExtendedKeyUsage);
            continue;
        }
        if let Err(e) = check_validity(inter.not_before, inter.not_after, now_unix_secs) {
            last_err = Some(e);
            continue;
        }
        *sig_budget = sig_budget.checked_sub(1).ok_or(X509Error::ChainTooDeep)?;
        if let Err(e) = verify_cert_signature(inter.public_key, current) {
            last_err = Some(e);
            continue;
        }
        match verify_path_recursive(
            inter,
            intermediates,
            used_mask | bit,
            depth.checked_add(1).ok_or(X509Error::ChainTooDeep)?,
            roots,
            now_unix_secs,
            sig_budget,
        ) {
            Ok(()) => return Ok(()),
            Err(X509Error::ChainTooDeep) => {
                if *sig_budget == 0 {
                    return Err(X509Error::ChainTooDeep);
                }
                last_err = Some(X509Error::ChainTooDeep);
            }
            Err(e @ (X509Error::UnexpectedEof
            | X509Error::UnexpectedTag { .. }
            | X509Error::InvalidDerLength
            | X509Error::TrailingData
            | X509Error::InvalidBitString
            | X509Error::InvalidOid
            | X509Error::UnsupportedVersion(_)
            | X509Error::SignatureAlgorithmMismatch
            | X509Error::UnsupportedSignatureAlgorithm
            | X509Error::UnsupportedPublicKey
            | X509Error::InvalidPublicKey
            | X509Error::Ed25519Key(_)
            | X509Error::InvalidValidityTime
            | X509Error::NotYetValid { .. }
            | X509Error::Expired { .. }
            | X509Error::DuplicateExtension
            | X509Error::UnsupportedCriticalExtension
            | X509Error::InvalidExtension(_)
            | X509Error::HostnameMismatch
            | X509Error::InvalidExtendedKeyUsage
            | X509Error::InvalidKeyUsage
            | X509Error::InvalidCaConstraints
            | X509Error::BadSignature
            | X509Error::UnknownIssuer
            | X509Error::RootStoreFull)) => last_err = Some(e),
        }
    }

    Err(last_err.unwrap_or(X509Error::UnknownIssuer))
}

/// Verify a server's X.509 v3 certificate chain against `roots`, `server_name`, and explicit
/// `now_unix_secs` (no ambient clock).
///
/// Returns the verified leaf certificate's [`OwnedPublicKey`] on success.
/// More than [`MAX_CHAIN_DEPTH`] supplied intermediates yields [`X509Error::ChainTooDeep`].
/// The complete DER chain must fit the TLS handshake reassembly budget.
pub fn verify_server_chain(
    leaf_der: &[u8],
    intermediate_ders: &[&[u8]],
    roots: &dyn RootStore,
    server_name: &ServerName,
    now_unix_secs: u64,
) -> Result<OwnedPublicKey, X509Error> {
    if intermediate_ders.len() > MAX_CHAIN_DEPTH {
        return Err(X509Error::ChainTooDeep);
    }
    let mut remaining = crate::HS_REASSEMBLY_CAP;
    for der in core::iter::once(leaf_der).chain(intermediate_ders.iter().copied()) {
        remaining = remaining.checked_sub(der.len()).ok_or(X509Error::InvalidDerLength)?;
    }
    if roots.is_empty() {
        return Err(X509Error::UnknownIssuer);
    }

    let leaf = parse_certificate(leaf_der)?;
    if let Some(BasicConstraints { is_ca: true, .. }) = leaf.basic_constraints {
        return Err(X509Error::InvalidCaConstraints);
    }
    check_validity(leaf.not_before, leaf.not_after, now_unix_secs)?;
    check_san_matches(leaf.san_raw, server_name)?;

    if leaf.eku_present && !leaf.eku_server_auth {
        return Err(X509Error::InvalidExtendedKeyUsage);
    }
    if let Some(ku) = leaf.key_usage {
        if !ku.digital_signature {
            return Err(X509Error::InvalidKeyUsage);
        }
    }

    // Parse up to MAX_CHAIN_DEPTH intermediates on the stack (zero allocation).
    let mut inter_buf = [leaf; MAX_CHAIN_DEPTH];
    let mut count = 0usize;
    let mut unsupported = None;
    for &der in intermediate_ders {
        // RFC 8446 §4.4.2 allows extraneous certificates. Never use an
        // unsupported candidate, but let an independent trusted path succeed.
        match parse_certificate(der) {
            Ok(cert) => {
                *inter_buf.get_mut(count).ok_or(X509Error::ChainTooDeep)? = cert;
                count = count.checked_add(1).ok_or(X509Error::ChainTooDeep)?;
            }
            Err(e @ (X509Error::UnsupportedSignatureAlgorithm
                | X509Error::UnsupportedPublicKey
                | X509Error::UnsupportedCriticalExtension)) => unsupported = Some(e),
            Err(e) => return Err(e),
        }
    }

    // All candidate paths share the same bound on signature verification work.
    let mut sig_budget = 32;
    verify_path_recursive(
        &leaf,
        inter_buf.get(..count).ok_or(X509Error::ChainTooDeep)?,
        0,
        0,
        roots,
        now_unix_secs,
        &mut sig_budget,
    ).map_err(|error| {
        if error == X509Error::UnknownIssuer {
            unsupported.unwrap_or(error)
        } else {
            error
        }
    })?;
    OwnedPublicKey::from_borrowed(leaf.public_key)
}

#[cfg(test)]
#[test]
fn der_sequence_depth_is_per_branch() {
    let mut cursor = DerCursor::new(&[
        0x30, 32, 0x30, 30, 0x30, 28, 0x30, 26, 0x30, 24, 0x30, 22, 0x30, 20, 0x30, 18,
        0x30, 16, 0x30, 14, 0x30, 12, 0x30, 10, 0x30, 8, 0x30, 6, 0x30, 4, 0x30, 2, 0x30, 0,
        0x30, 0,
    ]);
    let (mut child, _) = crate::must_ok(cursor.read_sequence(), "outer sequence");
    for _ in 1..MAX_SEQUENCE_DEPTH {
        child = crate::must_ok(child.read_sequence(), "nested sequence").0;
    }
    assert_eq!(crate::must_err(child.read_sequence(), "depth limit"), X509Error::InvalidDerLength);
    assert_eq!(child.remaining(), &[0x30, 0]);
    assert!(cursor.read_sequence().is_ok());
    assert!(cursor.is_empty());
}

#[cfg(test)]
#[test]
fn der_oid_requires_minimal_terminated_arcs() {
    for encoded in [[6, 3, 0x80, 1, 2], [6, 3, 42, 0x80, 1], [6, 3, 42, 1, 0x81]] {
        assert_eq!(DerCursor::new(&encoded).read_oid(), Err(X509Error::InvalidOid));
    }
    assert!(DerCursor::new(&[6, 3, 0x81, 0, 0]).read_oid().is_ok());
}

#[cfg(test)]
#[test]
fn certificate_chain_byte_budget_includes_leaf_and_intermediates() {
    let roots = RootCertStore::empty();
    let name = crate::must_ok(ServerName::try_from_str("test.org"), "test hostname");
    let half = &[0u8; crate::HS_REASSEMBLY_CAP / 2];
    assert_eq!(
        crate::must_err(verify_server_chain(half, &[half], &roots, &name, 0), "untrusted chain"),
        X509Error::UnknownIssuer
    );
    assert_eq!(
        crate::must_err(
            verify_server_chain(half, &[half, &[0]], &roots, &name, 0),
            "oversized chain",
        ),
        X509Error::InvalidDerLength
    );
    assert_eq!(
        crate::must_err(
            parse_certificate(&[0; crate::HS_REASSEMBLY_CAP + 1]),
            "oversized certificate",
        ),
        X509Error::InvalidDerLength
    );
}

#[cfg(test)]
#[test]
fn validity_calendar_and_inclusive_endpoints() {
    let mut before_epoch = DerCursor::new(b"\x17\x0d691231235959Z");
    assert_eq!(parse_x509_time(&mut before_epoch), Ok(-1));
    assert!(civil_to_unix_secs(2000, 2, 29, 23, 59, 59).is_ok());
    for (year, month, day, hour, minute, second) in [
        (2100, 2, 29, 0, 0, 0),
        (2024, 13, 1, 0, 0, 0),
        (2024, 4, 31, 0, 0, 0),
        (2024, 1, 1, 24, 0, 0),
        (2024, 1, 1, 0, 60, 0),
        (2024, 1, 1, 0, 0, 60),
    ] {
        assert_eq!(
            civil_to_unix_secs(year, month, day, hour, minute, second),
            Err(X509Error::InvalidValidityTime)
        );
    }
    assert!(check_validity(10, 20, 9).is_err());
    assert!(check_validity(10, 20, 10).is_ok());
    assert!(check_validity(10, 20, 20).is_ok());
    assert!(check_validity(10, 20, 21).is_err());
}
