//! RFC 8446 §4 TLS 1.3 client handshake state machine.
//!
//! Pure `#![no_std]`, zero-`unsafe`, zero-allocation, deterministic (explicit caller entropy
//! and explicit `now_unix_secs` timestamp — zero ambient RNG or clock).
//!
//! Supports:
//! - Key exchange: `X25519MLKEM768` (`0x11EC`, FIPS 203 ML-KEM-768 + RFC 7748 X25519 hybrid),
//!   `X25519` (`0x001D`), `SECP256R1` (`0x0017`), `SECP384R1` (`0x0018`), including full
//!   `HelloRetryRequest` (RFC 8446 §4.1.4 + §4.4.1 `message_hash` + `cookie`).
//! - Cipher suites: `TLS_AES_256_GCM_SHA384`, `TLS_CHACHA20_POLY1305_SHA256`,
//!   `TLS_AES_128_GCM_SHA256`.
//! - Server authentication: X.509 v3 DER chain + RFC 6125 SAN verification (`x509.rs`) and
//!   TLS 1.3 `CertificateVerify` transcript signature verification (Ed25519, ECDSA P-256/P-384,
//!   RSA-PSS SHA-256/384/512).
//! - Post-handshake: `NewSessionTicket` and `KeyUpdate` (RFC 8446 §4.6.3).

#![blaze::sans_io]

use core::fmt;

use blaze_pqc::ml_kem::{
    MLKEM768_CT_LEN, MLKEM768_EK_LEN, MlKem768Ciphertext, MlKem768DecapKey, MlKem768KeyPair,
};
use blaze_pqc::nist_ecc::{
    p256_ecdh, p256_public_key, p256_scalar_from_random, p256_verify_ecdsa_sha256, p384_ecdh,
    p384_public_key, p384_scalar_from_random, p384_verify_ecdsa_sha384,
};
use blaze_pqc::rsa::{RsaHash, rsa_verify_pss};
use blaze_pqc::x25519::{x25519_checked, x25519_public_key};
use blaze_pqc::zeroize_bytes;

use crate::ZeroizeArray;
use crate::error::{HandshakeError, TlsError, X509Error};
use crate::key_schedule::{
    Digest, KeySchedule, SecretBytes, TranscriptHash, compute_finished_verify_data,
    update_traffic_secret, verify_finished_mac,
};
use crate::record::{
    CipherSuite, ContentType, LEGACY_VERSION_TLS10, LEGACY_VERSION_TLS12, MIDDLEBOX_CCS_RECORD,
    RecordCipher, write_plaintext_record,
};
use crate::x509::{CertVerifier, MAX_CHAIN_DEPTH, OwnedPublicKey, ServerName};

/// TLS 1.3 protocol version wire codepoint (`0x0304`).
pub const TLS_VERSION_13: u16 = 0x0304;

/// Maximum length of a single ALPN protocol identifier.
pub const MAX_ALPN_LEN: usize = 32;

/// Maximum number of ALPN protocols offered in `ClientHello`.
pub const MAX_ALPN_PROTOCOLS: usize = 4;

/// Maximum length of a `HelloRetryRequest` cookie echoed in `ClientHello2`.
const MAX_COOKIE_LEN: usize = 512;

/// Maximum serialized `ClientHello` handshake message size (holds X25519MLKEM768 + X25519 + cookie).
const MAX_CLIENT_HELLO_LEN: usize = 2_400;

/// RFC 8446 §4.1.3 special `ServerHello.random` sentinel identifying a `HelloRetryRequest`.
pub const HELLO_RETRY_REQUEST_RANDOM: [u8; 32] = [
    0xCF, 0x21, 0xAD, 0x74, 0xE5, 0x9A, 0x61, 0x11, 0xBE, 0x1D, 0x8C, 0x02, 0x1E, 0x65, 0xB8, 0x91,
    0xC2, 0xA2, 0x11, 0x16, 0x7A, 0xBB, 0x8C, 0x5E, 0x07, 0x9E, 0x09, 0xE2, 0xC8, 0xA8, 0x33, 0x9C,
];

// Handshake message types (RFC 8446 §4).
pub(crate) const HT_CLIENT_HELLO: u8 = 1;
pub(crate) const HT_SERVER_HELLO: u8 = 2;
pub(crate) const HT_NEW_SESSION_TICKET: u8 = 4;
pub(crate) const HT_ENCRYPTED_EXTENSIONS: u8 = 8;
pub(crate) const HT_CERTIFICATE: u8 = 11;
pub(crate) const HT_CERTIFICATE_REQUEST: u8 = 13;
pub(crate) const HT_CERTIFICATE_VERIFY: u8 = 15;
pub(crate) const HT_FINISHED: u8 = 20;
pub(crate) const HT_KEY_UPDATE: u8 = 24;

// TLS extension codepoints (RFC 8446 §4.2 + RFC 9001 §8.2).
pub(crate) const EXT_SERVER_NAME: u16 = 0x0000;
pub(crate) const EXT_SUPPORTED_GROUPS: u16 = 0x000A;
pub(crate) const EXT_SIGNATURE_ALGORITHMS: u16 = 0x000D;
pub(crate) const EXT_ALPN: u16 = 0x0010;
pub(crate) const EXT_PRE_SHARED_KEY: u16 = 0x0029;
pub(crate) const EXT_EARLY_DATA: u16 = 0x002A;
pub(crate) const EXT_SUPPORTED_VERSIONS: u16 = 0x002B;
pub(crate) const EXT_COOKIE: u16 = 0x002C;
pub(crate) const EXT_PSK_KEY_EXCHANGE_MODES: u16 = 0x002D;
pub(crate) const EXT_CERTIFICATE_AUTHORITIES: u16 = 47;
pub(crate) const EXT_OID_FILTERS: u16 = 48;
pub(crate) const EXT_POST_HANDSHAKE_AUTH: u16 = 49;
pub(crate) const EXT_SIGNATURE_ALGORITHMS_CERT: u16 = 50;
pub(crate) const EXT_KEY_SHARE: u16 = 0x0033;
pub(crate) const EXT_QUIC_TRANSPORT_PARAMETERS: u16 = 0x0039;

/// TLS protocol version.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ProtocolVersion {
    /// TLS 1.3 (`0x0304`, RFC 8446).
    Tls13,
}

/// TLS 1.3 NamedGroup key-exchange codepoints.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum NamedGroup {
    /// Classical RFC 7748 X25519 (`0x001D`).
    X25519,
    /// Classical NIST P-256 (`0x0017`).
    Secp256r1,
    /// Classical NIST P-384 (`0x0018`).
    Secp384r1,
    /// Post-quantum hybrid `X25519MLKEM768` (`0x11EC`, draft-ietf-tls-ecdhe-mlkem).
    X25519MlKem768,
}

impl NamedGroup {
    /// Wire codepoint.
    #[inline]
    #[must_use]
    pub const fn wire_code(self) -> u16 {
        match self {
            Self::X25519 => 0x001D,
            Self::Secp256r1 => 0x0017,
            Self::Secp384r1 => 0x0018,
            Self::X25519MlKem768 => 0x11EC,
        }
    }

    /// Decode a wire codepoint.
    #[inline]
    #[must_use]
    pub const fn from_wire(code: u16) -> Option<Self> {
        match code {
            0x001D => Some(Self::X25519),
            0x0017 => Some(Self::Secp256r1),
            0x0018 => Some(Self::Secp384r1),
            0x11EC => Some(Self::X25519MlKem768),
            _ => None,
        }
    }

    /// Whether this group provides post-quantum hybrid key exchange.
    #[inline]
    #[must_use]
    pub const fn is_post_quantum(self) -> bool {
        matches!(self, Self::X25519MlKem768)
    }
}

/// TLS 1.3 signature scheme codepoints (RFC 8446 §4.2.3).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SignatureScheme {
    EcdsaSecp256r1Sha256,
    EcdsaSecp384r1Sha384,
    RsaPssRsaeSha256,
    RsaPssRsaeSha384,
    RsaPssRsaeSha512,
    Ed25519,
}

impl SignatureScheme {
    /// Wire codepoint.
    #[inline]
    #[must_use]
    pub const fn wire_code(self) -> u16 {
        match self {
            Self::EcdsaSecp256r1Sha256 => 0x0403,
            Self::EcdsaSecp384r1Sha384 => 0x0503,
            Self::RsaPssRsaeSha256 => 0x0804,
            Self::RsaPssRsaeSha384 => 0x0805,
            Self::RsaPssRsaeSha512 => 0x0806,
            Self::Ed25519 => 0x0807,
        }
    }

    /// Decode a wire signature scheme permitted in TLS 1.3 `CertificateVerify`.
    #[inline]
    #[must_use]
    pub const fn from_wire_tls13(code: u16) -> Option<Self> {
        match code {
            0x0403 => Some(Self::EcdsaSecp256r1Sha256),
            0x0503 => Some(Self::EcdsaSecp384r1Sha384),
            0x0804 => Some(Self::RsaPssRsaeSha256),
            0x0805 => Some(Self::RsaPssRsaeSha384),
            0x0806 => Some(Self::RsaPssRsaeSha512),
            0x0807 => Some(Self::Ed25519),
            _ => None,
        }
    }
}

/// Cryptographic negotiation policy for TLS 1.3 client handshakes.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum TlsPolicy {
    /// Default: send both `X25519MLKEM768` and `X25519` key shares on flight 1 (1-RTT with
    /// both PQ servers and classical servers), preferring 256-bit TLS 1.3 cipher suites.
    HybridPostQuantumPreferred,
    /// Strict post-quantum: offer ONLY `X25519MLKEM768` and 256-bit TLS 1.3 cipher suites
    /// (`TLS_AES_256_GCM_SHA384`, `TLS_CHACHA20_POLY1305_SHA256`). Refuses classical-only peers.
    PostQuantumRequired,
    /// Classical ECDHE only (`X25519`, `SECP256R1`, `SECP384R1`).
    ClassicalOnly,
}

/// Caller-supplied deterministic entropy for a single TLS 1.3 client handshake (no ambient RNG).
///
/// Redacts itself in `Debug` and zeroizes all bytes on `Drop`.
pub struct ClientEntropy {
    client_random: [u8; 32],
    legacy_session_id: [u8; 32],
    x25519_sk: [u8; 32],
    hybrid_x25519_sk: [u8; 32],
    mlkem_d: [u8; 32],
    mlkem_z: [u8; 32],
    hrr_seed: [u8; 48],
}

impl ClientEntropy {
    /// Deterministically expand a 64-byte CSPRNG seed into domain-separated handshake entropy.
    #[must_use]
    pub fn from_seed(mut seed: [u8; 64]) -> Self {
        let derive32 = |domain: &[u8]| -> [u8; 32] {
            let mut h = blaze_sha256::Sha256::new();
            h.update(b"blaze-tls-entropy-v1:");
            h.update(domain);
            h.update(&seed);
            h.finish()
        };
        let hrr_a = ZeroizeArray(derive32(b"hrr-a"));
        let hrr_b = ZeroizeArray(derive32(b"hrr-b"));
        let mut entropy = Self {
            client_random: derive32(b"client-random"),
            legacy_session_id: derive32(b"legacy-session-id"),
            x25519_sk: derive32(b"x25519-sk"),
            hybrid_x25519_sk: derive32(b"hybrid-x25519-sk"),
            mlkem_d: derive32(b"mlkem-d"),
            mlkem_z: derive32(b"mlkem-z"),
            hrr_seed: [0u8; 48],
        };
        zeroize_bytes(&mut seed);
        for (dst, src) in entropy.hrr_seed.iter_mut().zip(hrr_a.0.iter().chain(&hrr_b.0)) {
            *dst = *src;
        }
        entropy
    }

    pub(crate) fn quic_parts(&self) -> ([u8; 32], [u8; 32], [u8; 32], [u8; 32], [u8; 32]) {
        (self.client_random, self.x25519_sk, self.hybrid_x25519_sk, self.mlkem_d, self.mlkem_z)
    }
}

impl fmt::Debug for ClientEntropy {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("ClientEntropy([REDACTED])")
    }
}

impl Drop for ClientEntropy {
    fn drop(&mut self) {
        zeroize_bytes(&mut self.client_random);
        zeroize_bytes(&mut self.legacy_session_id);
        zeroize_bytes(&mut self.x25519_sk);
        zeroize_bytes(&mut self.hybrid_x25519_sk);
        zeroize_bytes(&mut self.mlkem_d);
        zeroize_bytes(&mut self.mlkem_z);
        zeroize_bytes(&mut self.hrr_seed);
    }
}

/// Inline ALPN protocol list (up to 4 protocols of up to 32 bytes each, zero heap allocation).
#[derive(Clone, Debug)]
pub struct AlpnList {
    items: [[u8; MAX_ALPN_LEN]; MAX_ALPN_PROTOCOLS],
    // TLS forbids empty tokens, so zero marks an unused slot.
    lens: [u8; MAX_ALPN_PROTOCOLS],
}

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<AlpnList>() == 132);

impl AlpnList {
    #[must_use]
    pub const fn empty() -> Self {
        Self { items: [[0u8; MAX_ALPN_LEN]; MAX_ALPN_PROTOCOLS], lens: [0; MAX_ALPN_PROTOCOLS] }
    }

    /// Add an ALPN protocol token (e.g. `b"http/1.1"`, `b"h2"`). Returns `false` if invalid or full.
    pub fn push(&mut self, proto: &[u8]) -> bool {
        if proto.is_empty() || proto.len() > MAX_ALPN_LEN {
            return false;
        }
        let Ok(len_u8) = u8::try_from(proto.len()) else {
            return false;
        };
        let slot = self.len();
        let Some(dst) = self.items.get_mut(slot).and_then(|row| row.get_mut(..proto.len())) else {
            return false;
        };
        let Some(len) = self.lens.get_mut(slot) else {
            return false;
        };
        dst.copy_from_slice(proto);
        *len = len_u8;
        true
    }

    #[must_use]
    pub const fn is_empty(&self) -> bool {
        matches!(self.lens.first(), None | Some(&0))
    }

    #[must_use]
    pub const fn len(&self) -> usize {
        let mut used = self.lens.as_slice();
        while let Some((&0, rest)) = used.split_last() {
            used = rest;
        }
        used.len()
    }

    #[must_use]
    pub fn get(&self, idx: usize) -> Option<&[u8]> {
        let len = *self.lens.get(idx)?;
        if len == 0 {
            return None;
        }
        self.items.get(idx)?.get(..usize::from(len))
    }

    #[must_use]
    pub fn contains(&self, proto: &[u8]) -> bool {
        for i in 0..self.len() {
            if self.get(i) == Some(proto) {
                return true;
            }
        }
        false
    }
}

pub(crate) fn x25519_secret(sk: &[u8; 32], peer: &[u8]) -> Result<ZeroizeArray<32>, HandshakeError> {
    let Ok(pk) = <[u8; 32]>::try_from(peer) else {
        return Err(HandshakeError::InvalidKeyShare);
    };
    x25519_checked(*sk, pk).map(ZeroizeArray)
        .map_err(|blaze_pqc::x25519::WeakSharedSecret| HandshakeError::InvalidKeyShare)
}

/// The hybrid server share is an ML-KEM ciphertext followed by an X25519 key.
pub(crate) fn hybrid_client_secret(
    dk: &MlKem768DecapKey,
    sk: &[u8; 32],
    peer: &[u8],
    out: &mut [u8; 64],
) -> Result<usize, HandshakeError> {
    let ct = peer.get(..MLKEM768_CT_LEN).ok_or(HandshakeError::InvalidKeyShare)?;
    let x = peer.get(MLKEM768_CT_LEN..).ok_or(HandshakeError::InvalidKeyShare)?;
    let ct = MlKem768Ciphertext::from_bytes(ct).map_err(HandshakeError::MlKem)?;
    let x_ss = x25519_secret(sk, x)?;
    let ml_ss = dk.decapsulate(&ct);
    let mut secret = Writer::new(out);
    secret.push_slice(ml_ss.as_bytes())?;
    secret.push_slice(&x_ss.0)?;
    Ok(secret.pos)
}

/// Ephemeral client key shares kept only until `ServerHello` completes key agreement.
struct EphemeralKeys {
    x25519_sk: Option<[u8; 32]>,
    hybrid_x25519_sk: Option<[u8; 32]>,
    mlkem_dk: Option<MlKem768DecapKey>,
    p256_sk: Option<[u8; 32]>,
    p384_sk: Option<[u8; 48]>,
    hrr_seed: [u8; 48],
}

impl EphemeralKeys {
    fn empty() -> Self {
        Self {
            x25519_sk: None,
            hybrid_x25519_sk: None,
            mlkem_dk: None,
            p256_sk: None,
            p384_sk: None,
            hrr_seed: [0u8; 48],
        }
    }

    fn wipe_shares(&mut self) {
        if let Some(ref mut sk) = self.x25519_sk {
            zeroize_bytes(sk);
        }
        self.x25519_sk = None;
        if let Some(ref mut sk) = self.hybrid_x25519_sk {
            zeroize_bytes(sk);
        }
        self.hybrid_x25519_sk = None;
        self.mlkem_dk = None; // MlKem768DecapKey zeroizes on Drop
        if let Some(ref mut sk) = self.p256_sk {
            zeroize_bytes(sk);
        }
        self.p256_sk = None;
        if let Some(ref mut sk) = self.p384_sk {
            zeroize_bytes(sk);
        }
        self.p384_sk = None;
    }

    fn wipe(&mut self) {
        self.wipe_shares();
        zeroize_bytes(&mut self.hrr_seed);
    }
}

impl Drop for EphemeralKeys {
    fn drop(&mut self) {
        self.wipe();
    }
}

/// Encode a TLS uint24 without discarding the high byte of an oversized length.
pub(crate) fn u24_bytes(len: usize) -> Result<[u8; 3], HandshakeError> {
    let [high, a, b, c] = u32::try_from(len)?.to_be_bytes();
    if high != 0 {
        return Err(HandshakeError::BufferTooSmall);
    }
    Ok([a, b, c])
}

/// Fixed-capacity handshake byte writer (zero heap allocation, zero panics).
pub(crate) struct Writer<'a> {
    pub(crate) buf: &'a mut [u8],
    pub(crate) pos: usize,
}

impl<'a> Writer<'a> {
    pub(crate) fn new(buf: &'a mut [u8]) -> Self {
        Self { buf, pos: 0 }
    }

    pub(crate) fn push_u8(&mut self, v: u8) -> Result<(), HandshakeError> {
        self.push_slice(&[v])
    }

    pub(crate) fn push_u16(&mut self, v: u16) -> Result<(), HandshakeError> {
        self.push_slice(&v.to_be_bytes())
    }

    pub(crate) fn push_u24(&mut self, v: usize) -> Result<(), HandshakeError> {
        self.push_slice(&u24_bytes(v)?)
    }

    pub(crate) fn push_u32(&mut self, v: u32) -> Result<(), HandshakeError> {
        self.push_slice(&v.to_be_bytes())
    }

    pub(crate) fn push_vec_u8(&mut self, bytes: &[u8]) -> Result<(), HandshakeError> {
        self.push_u8(u8::try_from(bytes.len())?)?;
        self.push_slice(bytes)
    }

    pub(crate) fn push_vec_u16(&mut self, bytes: &[u8]) -> Result<(), HandshakeError> {
        self.push_u16(u16::try_from(bytes.len())?)?;
        self.push_slice(bytes)
    }

    pub(crate) fn push_slice(&mut self, src: &[u8]) -> Result<(), HandshakeError> {
        let end = self.pos.checked_add(src.len()).ok_or(HandshakeError::BufferTooSmall)?;
        self.buf.get_mut(self.pos..end).ok_or(HandshakeError::BufferTooSmall)?
            .copy_from_slice(src);
        self.pos = end;
        Ok(())
    }

    pub(crate) fn reserve_u16(&mut self) -> Result<usize, HandshakeError> {
        let at = self.pos;
        self.push_u16(0)?;
        Ok(at)
    }

    pub(crate) fn reserve_u24(&mut self) -> Result<usize, HandshakeError> {
        let at = self.pos;
        self.push_u24(0)?;
        Ok(at)
    }

    pub(crate) fn patch_u16(&mut self, at: usize) -> Result<(), HandshakeError> {
        let end = at.checked_add(2).ok_or(HandshakeError::BufferTooSmall)?;
        let len = self.pos.checked_sub(end).ok_or(HandshakeError::BufferTooSmall)?;
        let len_u16 = u16::try_from(len)?;
        self.buf.get_mut(at..end).ok_or(HandshakeError::BufferTooSmall)?
            .copy_from_slice(&len_u16.to_be_bytes());
        Ok(())
    }

    pub(crate) fn patch_u24(&mut self, at: usize) -> Result<(), HandshakeError> {
        let end = at.checked_add(3).ok_or(HandshakeError::BufferTooSmall)?;
        let len = self.pos.checked_sub(end).ok_or(HandshakeError::BufferTooSmall)?;
        self.buf.get_mut(at..end).ok_or(HandshakeError::BufferTooSmall)?
            .copy_from_slice(&u24_bytes(len)?);
        Ok(())
    }

    pub(crate) fn written(&self) -> &[u8] {
        // Only successful writes advance pos. An invalid cursor exposes no bytes.
        self.buf.get(..self.pos).unwrap_or_default()
    }
}

/// Bounded zero-panic byte reader for TLS wire structures.
pub(crate) struct Reader<'a> {
    bytes: &'a [u8],
}

impl<'a> Reader<'a> {
    pub(crate) const fn new(bytes: &'a [u8]) -> Self {
        Self { bytes }
    }

    pub(crate) const fn is_empty(&self) -> bool {
        self.bytes.is_empty()
    }

    pub(crate) fn read_u8(&mut self, what: &'static str) -> Result<u8, HandshakeError> {
        let (&b, rest) = self.bytes.split_first().ok_or(HandshakeError::MalformedMessage(what))?;
        self.bytes = rest;
        Ok(b)
    }

    fn read_array<const N: usize>(&mut self, what: &'static str) -> Result<[u8; N], HandshakeError> {
        let mut bytes = [0; N];
        bytes.copy_from_slice(self.read_exact(N, what)?);
        Ok(bytes)
    }

    pub(crate) fn read_u16(&mut self, what: &'static str) -> Result<u16, HandshakeError> {
        Ok(u16::from_be_bytes(self.read_array(what)?))
    }

    pub(crate) fn read_u24(&mut self, what: &'static str) -> Result<usize, HandshakeError> {
        let [a, b, c] = self.read_array::<3>(what)?;
        let Ok(len) = usize::try_from(u32::from_be_bytes([0, a, b, c])) else {
            return Err(HandshakeError::MalformedMessage(what));
        };
        Ok(len)
    }

    pub(crate) fn read_u32(&mut self, what: &'static str) -> Result<u32, HandshakeError> {
        Ok(u32::from_be_bytes(self.read_array(what)?))
    }

    pub(crate) fn read_exact(&mut self, n: usize, what: &'static str) -> Result<&'a [u8], HandshakeError> {
        let head = self.bytes.get(..n).ok_or(HandshakeError::MalformedMessage(what))?;
        self.bytes = self.bytes.get(n..).ok_or(HandshakeError::MalformedMessage(what))?;
        Ok(head)
    }

    pub(crate) fn read_vec_u8(&mut self, what: &'static str) -> Result<&'a [u8], HandshakeError> {
        let len = usize::from(self.read_u8(what)?);
        self.read_exact(len, what)
    }

    pub(crate) fn read_vec_u16(&mut self, what: &'static str) -> Result<&'a [u8], HandshakeError> {
        let len = usize::from(self.read_u16(what)?);
        self.read_exact(len, what)
    }

    pub(crate) fn read_vec_u24(&mut self, what: &'static str) -> Result<&'a [u8], HandshakeError> {
        let len = self.read_u24(what)?;
        self.read_exact(len, what)
    }

    pub(crate) fn expect_empty(&self, what: &'static str) -> Result<(), HandshakeError> {
        if self.bytes.is_empty() { Ok(()) } else { Err(HandshakeError::MalformedMessage(what)) }
    }
}

/// Track every extension, including unknown types, or reject the entire message.
pub(crate) struct SeenExtensions {
    types: [u16; 64],
    len: u8,
}

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<SeenExtensions>() == 130);

impl SeenExtensions {
    pub(crate) const fn new() -> Self {
        Self { types: [0u16; 64], len: 0 }
    }

    pub(crate) fn contains(&self, ty: u16) -> bool {
        self.types.iter().take(usize::from(self.len)).any(|&seen| seen == ty)
    }

    pub(crate) fn insert(&mut self, ty: u16, overflow: &'static str) -> Result<(), HandshakeError> {
        if self.contains(ty) {
            return Err(HandshakeError::UnexpectedExtension(ty));
        }
        *self.types.get_mut(usize::from(self.len)).ok_or(HandshakeError::MalformedMessage(overflow))? = ty;
        self.len = self.len.saturating_add(1);
        Ok(())
    }
}

/// Neither client offers any extension requesting a CertificateEntry response.
pub(crate) fn check_certificate_extensions(exts: &[u8]) -> Result<(), HandshakeError> {
    let mut r = Reader::new(exts);
    if r.is_empty() {
        return Ok(());
    }
    let ty = r.read_u16("CertificateEntry extension type")?;
    let _data = r.read_vec_u16("CertificateEntry extension data")?;
    Err(HandshakeError::UnexpectedExtension(ty))
}

/// RFC 8446 §4.2. Unknown request extensions can be ignored, but recognized
/// extensions are only legal in the messages that define them.
fn hello_extension(ty: u16) -> bool {
    matches!(
        ty,
        EXT_SERVER_NAME | EXT_SUPPORTED_GROUPS | EXT_ALPN | EXT_PRE_SHARED_KEY
            | EXT_SUPPORTED_VERSIONS | EXT_COOKIE | EXT_PSK_KEY_EXCHANGE_MODES
            | EXT_POST_HANDSHAKE_AUTH | EXT_KEY_SHARE | EXT_QUIC_TRANSPORT_PARAMETERS
            | 1 | 14 | 15 | 19 | 20 | 21 // MFL, SRTP, heartbeat, certificate types, padding
    )
}

/// Track the entire u16 code space in one pass, including unknown values.
pub(crate) fn mark_codepoint(
    seen: &mut [u8; 65536 / 8],
    code: u16,
    duplicate: HandshakeError,
) -> Result<(), HandshakeError> {
    let slot = seen.get_mut(usize::from(code >> 3)).ok_or(duplicate)?;
    let bit = 1u8.checked_shl(u32::from(code & 7)).ok_or(duplicate)?;
    if *slot & bit != 0 {
        return Err(duplicate);
    }
    *slot |= bit;
    Ok(())
}

pub(crate) fn ticket_early_data(exts: &[u8]) -> Result<Option<u32>, HandshakeError> {
    let mut r = Reader::new(exts);
    let mut seen = [0u8; 65536 / 8];
    let mut limit = None;
    while !r.is_empty() {
        let ty = r.read_u16("NewSessionTicket extension type")?;
        let data = r.read_vec_u16("NewSessionTicket extension data")?;
        mark_codepoint(&mut seen, ty, HandshakeError::UnexpectedExtension(ty))?;
        match ty {
            EXT_EARLY_DATA => {
                let mut value = Reader::new(data);
                limit = Some(value.read_u32("NewSessionTicket early_data")?);
                value.expect_empty("NewSessionTicket early_data trailing")?;
            }
            EXT_SIGNATURE_ALGORITHMS | EXT_SIGNATURE_ALGORITHMS_CERT
            | EXT_CERTIFICATE_AUTHORITIES | EXT_OID_FILTERS | 5 | 18 => {
                return Err(HandshakeError::UnexpectedExtension(ty));
            }
            other if hello_extension(other) => return Err(HandshakeError::UnexpectedExtension(ty)),
            _unknown => {}
        }
    }
    Ok(limit)
}

pub(crate) fn validate_authorities(data: &[u8]) -> Result<(), HandshakeError> {
    let mut r = Reader::new(data);
    let mut names = Reader::new(r.read_vec_u16("certificate_authorities")?);
    r.expect_empty("certificate_authorities trailing")?;
    if names.is_empty() {
        return Err(HandshakeError::MalformedMessage("empty certificate_authorities"));
    }
    while !names.is_empty() {
        if names.read_vec_u16("distinguished name")?.is_empty() {
            return Err(HandshakeError::MalformedMessage("empty distinguished name"));
        }
    }
    Ok(())
}

/// RFC 8446 §4.1.3 forbids either downgrade marker in a TLS 1.3 ServerHello.
pub(crate) fn check_downgrade_sentinel(random: &[u8]) -> Result<(), HandshakeError> {
    if random.len() != 32 {
        return Err(HandshakeError::InvalidServerHello("invalid random length"));
    }
    if random.ends_with(b"DOWNGRD\x01") || random.ends_with(b"DOWNGRD\x00") {
        return Err(HandshakeError::InvalidServerHello("TLS downgrade sentinel"));
    }
    Ok(())
}

/// Validate an extension containing a single non-empty vector of u16 codepoints.
pub(crate) fn validate_codepoints(data: &[u8], what: &'static str) -> Result<(), HandshakeError> {
    let mut r = Reader::new(data);
    let list = r.read_vec_u16(what)?;
    if list.len() < 2 || list.len() % 2 != 0 {
        return Err(HandshakeError::MalformedMessage(what));
    }
    r.expect_empty(what)
}

/// Internal phase of the TLS 1.3 client handshake.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Phase {
    ExpectServerHello,
    ExpectEncryptedExtensions,
    ExpectCertificateOrRequest,
    ExpectCertificate,
    ExpectCertificateVerify,
    ExpectServerFinished,
    Connected,
}

/// Complete sans-IO TLS 1.3 client handshake + key-schedule state.
pub(crate) struct HandshakeMachine {
    pub phase: Phase,
    policy: TlsPolicy,
    server_name: ServerName,
    alpn_offered: AlpnList,
    now_unix_secs: u64,
    client_random: [u8; 32],
    legacy_session_id: [u8; 32],
    ephemeral: EphemeralKeys,
    initial_hybrid_share: Option<[u8; MLKEM768_EK_LEN + 32]>,
    transcript: TranscriptHash,
    hrr_received: bool,
    hrr_cipher_suite: Option<CipherSuite>,
    hrr_selected_group: Option<NamedGroup>,
    ccs_sent: bool,
    cert_requested: bool,
    pub negotiated_suite: Option<CipherSuite>,
    pub negotiated_group: Option<NamedGroup>,
    negotiated_alpn_buf: [u8; MAX_ALPN_LEN],
    negotiated_alpn_len: usize,
    key_schedule: Option<KeySchedule>,
    client_hs_secret: Option<SecretBytes>,
    server_hs_secret: Option<SecretBytes>,
    pub client_app_secret: Option<SecretBytes>,
    pub server_app_secret: Option<SecretBytes>,
    leaf_public_key: Option<OwnedPublicKey>,
}

impl Drop for HandshakeMachine {
    fn drop(&mut self) {
        self.wipe_initial_hybrid_share();
    }
}

impl HandshakeMachine {
    fn wipe_initial_hybrid_share(&mut self) {
        if let Some(share) = self.initial_hybrid_share.as_mut() {
            zeroize_bytes(share);
        }
        self.initial_hybrid_share = None;
    }

    /// Create a fresh client handshake machine and serialize the initial `ClientHello` record
    /// into `wire_out`, returning `(machine, bytes_written)`.
    pub(crate) fn start(
        policy: TlsPolicy,
        server_name: ServerName,
        alpn_offered: AlpnList,
        entropy: ClientEntropy,
        now_unix_secs: u64,
        wire_out: &mut [u8],
    ) -> Result<(Self, usize), TlsError> {
        let mut ephemeral = EphemeralKeys::empty();
        ephemeral.hrr_seed = entropy.hrr_seed;

        let mut x25519_pk_opt = None;
        let mut hybrid_share_opt: Option<[u8; MLKEM768_EK_LEN + 32]> = None;

        match policy {
            TlsPolicy::HybridPostQuantumPreferred | TlsPolicy::PostQuantumRequired => {
                let ml_kp = MlKem768KeyPair::generate(entropy.mlkem_d, entropy.mlkem_z);
                let (ek, dk) = ml_kp.into_parts();
                let hyb_x_pk = x25519_public_key(entropy.hybrid_x25519_sk);
                let mut combined = [0u8; MLKEM768_EK_LEN + 32];
                let mut share = Writer::new(&mut combined);
                share.push_slice(ek.as_bytes())?;
                share.push_slice(&hyb_x_pk)?;
                ephemeral.mlkem_dk = Some(dk);
                ephemeral.hybrid_x25519_sk = Some(entropy.hybrid_x25519_sk);
                hybrid_share_opt = Some(combined);
            }
            TlsPolicy::ClassicalOnly => {}
        }
        match policy {
            TlsPolicy::PostQuantumRequired => {}
            TlsPolicy::HybridPostQuantumPreferred | TlsPolicy::ClassicalOnly => {
                let x_pk = x25519_public_key(entropy.x25519_sk);
                ephemeral.x25519_sk = Some(entropy.x25519_sk);
                x25519_pk_opt = Some(x_pk);
            }
        }

        let mut machine = Self {
            phase: Phase::ExpectServerHello,
            policy,
            server_name,
            alpn_offered,
            now_unix_secs,
            client_random: entropy.client_random,
            legacy_session_id: entropy.legacy_session_id,
            ephemeral,
            initial_hybrid_share: hybrid_share_opt,
            transcript: TranscriptHash::new(),
            hrr_received: false,
            hrr_cipher_suite: None,
            hrr_selected_group: None,
            ccs_sent: false,
            cert_requested: false,
            negotiated_suite: None,
            negotiated_group: None,
            negotiated_alpn_buf: [0u8; MAX_ALPN_LEN],
            negotiated_alpn_len: 0,
            key_schedule: None,
            client_hs_secret: None,
            server_hs_secret: None,
            client_app_secret: None,
            server_app_secret: None,
            leaf_public_key: None,
        };

        let mut ch_buf = [0u8; MAX_CLIENT_HELLO_LEN];
        let ch_len = machine.build_client_hello(
            machine.initial_hybrid_share.as_ref().map(|a| a.as_slice()),
            x25519_pk_opt.as_ref().map(|a| a.as_slice()),
            None,
            None,
            &mut ch_buf,
        )?;
        let ch_msg = ch_buf.get(..ch_len).ok_or(HandshakeError::BufferTooSmall)?;
        machine.transcript.update(ch_msg);

        let record_len =
            write_plaintext_record(ContentType::Handshake, LEGACY_VERSION_TLS10, ch_msg, wire_out)?;
        Ok((machine, record_len))
    }

    pub(crate) fn negotiated_alpn(&self) -> Option<&[u8]> {
        if self.negotiated_alpn_len == 0 {
            None
        } else {
            self.negotiated_alpn_buf.get(..self.negotiated_alpn_len)
        }
    }

    fn cipher_suites_for_policy(&self) -> &'static [CipherSuite] {
        match self.policy {
            TlsPolicy::PostQuantumRequired => &[
                CipherSuite::TlsAes256GcmSha384,
                CipherSuite::TlsChacha20Poly1305Sha256,
            ],
            TlsPolicy::HybridPostQuantumPreferred | TlsPolicy::ClassicalOnly => &[
                CipherSuite::TlsAes256GcmSha384,
                CipherSuite::TlsChacha20Poly1305Sha256,
                CipherSuite::TlsAes128GcmSha256,
            ],
        }
    }

    fn groups_for_policy(&self) -> &'static [NamedGroup] {
        match self.policy {
            TlsPolicy::HybridPostQuantumPreferred => &[
                NamedGroup::X25519MlKem768,
                NamedGroup::X25519,
                NamedGroup::Secp256r1,
                NamedGroup::Secp384r1,
            ],
            TlsPolicy::PostQuantumRequired => &[NamedGroup::X25519MlKem768],
            TlsPolicy::ClassicalOnly => {
                &[NamedGroup::X25519, NamedGroup::Secp256r1, NamedGroup::Secp384r1]
            }
        }
    }

    fn is_suite_allowed(&self, suite: CipherSuite) -> bool {
        self.cipher_suites_for_policy().contains(&suite)
    }

    fn is_group_allowed(&self, group: NamedGroup) -> bool {
        self.groups_for_policy().contains(&group)
    }

    fn build_client_hello(
        &self,
        hybrid_share: Option<&[u8]>,
        x25519_share: Option<&[u8]>,
        hrr_single_share: Option<(NamedGroup, &[u8])>,
        cookie: Option<&[u8]>,
        out: &mut [u8],
    ) -> Result<usize, HandshakeError> {
        let mut w = Writer::new(out);
        w.push_u8(HT_CLIENT_HELLO)?;
        let body_len_at = w.reserve_u24()?;

        // legacy_version = 0x0303
        w.push_u16(LEGACY_VERSION_TLS12)?;
        // random (32 bytes)
        w.push_slice(&self.client_random)?;
        // legacy_session_id (32 bytes for middlebox compatibility)
        w.push_u8(32)?;
        w.push_slice(&self.legacy_session_id)?;

        // cipher_suites
        let suites = self.cipher_suites_for_policy();
        let cs_len_at = w.reserve_u16()?;
        for &s in suites {
            w.push_u16(s.wire_code())?;
        }
        w.patch_u16(cs_len_at)?;

        // legacy_compression_methods = [0]
        w.push_u8(1)?;
        w.push_u8(0)?;

        // extensions
        let exts_len_at = w.reserve_u16()?;

        // 1. server_name (SNI) — only for DNS names (RFC 6066 §3 forbids IP literals in SNI).
        if let Some(dns) = self.server_name.as_dns_str() {
            w.push_u16(EXT_SERVER_NAME)?;
            let ext_len_at = w.reserve_u16()?;
            let list_len_at = w.reserve_u16()?;
            w.push_u8(0)?; // host_name(0)
            w.push_vec_u16(dns.as_bytes())?;
            w.patch_u16(list_len_at)?;
            w.patch_u16(ext_len_at)?;
        }

        // 2. supported_versions = [0x0304] (TLS 1.3 only)
        w.push_u16(EXT_SUPPORTED_VERSIONS)?;
        w.push_u16(3)?;
        w.push_u8(2)?;
        w.push_u16(TLS_VERSION_13)?;

        // 3. supported_groups
        let groups = self.groups_for_policy();
        w.push_u16(EXT_SUPPORTED_GROUPS)?;
        let sg_ext_at = w.reserve_u16()?;
        let sg_list_at = w.reserve_u16()?;
        for &g in groups {
            w.push_u16(g.wire_code())?;
        }
        w.patch_u16(sg_list_at)?;
        w.patch_u16(sg_ext_at)?;

        // 4. signature_algorithms
        const SIG_ALGS: [u16; 9] = [
            0x0807, // ed25519
            0x0403, // ecdsa_secp256r1_sha256
            0x0503, // ecdsa_secp384r1_sha384
            0x0804, // rsa_pss_rsae_sha256
            0x0805, // rsa_pss_rsae_sha384
            0x0806, // rsa_pss_rsae_sha512
            0x0401, // rsa_pkcs1_sha256 (for certificate chains)
            0x0501, // rsa_pkcs1_sha384 (for certificate chains)
            0x0601, // rsa_pkcs1_sha512 (for certificate chains)
        ];
        w.push_u16(EXT_SIGNATURE_ALGORITHMS)?;
        let sa_ext_at = w.reserve_u16()?;
        let sa_list_at = w.reserve_u16()?;
        for code in SIG_ALGS {
            w.push_u16(code)?;
        }
        w.patch_u16(sa_list_at)?;
        w.patch_u16(sa_ext_at)?;

        // 5. ALPN (if configured)
        if !self.alpn_offered.is_empty() {
            w.push_u16(EXT_ALPN)?;
            let ext_len_at = w.reserve_u16()?;
            let list_len_at = w.reserve_u16()?;
            for i in 0..self.alpn_offered.len() {
                let proto = self.alpn_offered.get(i).ok_or(HandshakeError::InvalidAlpn)?;
                w.push_vec_u8(proto)?;
            }
            w.patch_u16(list_len_at)?;
            w.patch_u16(ext_len_at)?;
        }

        // 6. cookie (if echoing from HelloRetryRequest)
        if let Some(c) = cookie {
            w.push_u16(EXT_COOKIE)?;
            let c_len = u16::try_from(c.len())?;
            w.push_u16(c_len.checked_add(2).ok_or(HandshakeError::BufferTooSmall)?)?;
            w.push_u16(c_len)?;
            w.push_slice(c)?;
        }

        // 7. key_share
        w.push_u16(EXT_KEY_SHARE)?;
        let ks_ext_at = w.reserve_u16()?;
        let ks_list_at = w.reserve_u16()?;
        if let Some((group, share)) = hrr_single_share {
            w.push_u16(group.wire_code())?;
            w.push_vec_u16(share)?;
        } else {
            if let Some(hyb) = hybrid_share {
                w.push_u16(NamedGroup::X25519MlKem768.wire_code())?;
                w.push_vec_u16(hyb)?;
            }
            if let Some(x) = x25519_share {
                w.push_u16(NamedGroup::X25519.wire_code())?;
                w.push_vec_u16(x)?;
            }
        }
        w.patch_u16(ks_list_at)?;
        w.patch_u16(ks_ext_at)?;

        w.patch_u16(exts_len_at)?;
        w.patch_u24(body_len_at)?;
        Ok(w.written().len())
    }

    /// Process one complete handshake message and return the number of bytes emitted.
    pub(crate) fn handle_message(
        &mut self,
        raw_msg: &[u8],
        verifier: &dyn CertVerifier,
        send_cipher: &mut Option<RecordCipher>,
        recv_cipher: &mut Option<RecordCipher>,
        max_plaintext: usize,
        wire_out: &mut [u8],
    ) -> Result<usize, TlsError> {
        let mut header = Reader::new(raw_msg);
        let msg_type = header.read_u8("handshake header")?;
        let body = header.read_vec_u24("handshake header")?;
        header.expect_empty("handshake trailing bytes")?;

        match self.phase {
            Phase::ExpectServerHello => {
                if msg_type != HT_SERVER_HELLO {
                    return Err(HandshakeError::UnexpectedMessage {
                        expected: "ServerHello",
                        got: msg_type,
                    }
                    .into());
                }
                self.handle_server_hello(raw_msg, body, send_cipher, recv_cipher, wire_out)
            }
            Phase::ExpectEncryptedExtensions => {
                if msg_type != HT_ENCRYPTED_EXTENSIONS {
                    return Err(HandshakeError::UnexpectedMessage {
                        expected: "EncryptedExtensions",
                        got: msg_type,
                    }
                    .into());
                }
                self.handle_encrypted_extensions(raw_msg, body)
            }
            Phase::ExpectCertificateOrRequest => match msg_type {
                HT_CERTIFICATE_REQUEST => self.handle_certificate_request(raw_msg, body),
                HT_CERTIFICATE => self.handle_certificate(raw_msg, body, verifier),
                other => Err(HandshakeError::UnexpectedMessage {
                    expected: "Certificate or CertificateRequest",
                    got: other,
                }
                .into()),
            },
            Phase::ExpectCertificate => {
                if msg_type != HT_CERTIFICATE {
                    return Err(HandshakeError::UnexpectedMessage {
                        expected: "Certificate",
                        got: msg_type,
                    }
                    .into());
                }
                self.handle_certificate(raw_msg, body, verifier)
            }
            Phase::ExpectCertificateVerify => {
                if msg_type != HT_CERTIFICATE_VERIFY {
                    return Err(HandshakeError::UnexpectedMessage {
                        expected: "CertificateVerify",
                        got: msg_type,
                    }
                    .into());
                }
                self.handle_certificate_verify(raw_msg, body)
            }
            Phase::ExpectServerFinished => {
                if msg_type != HT_FINISHED {
                    return Err(HandshakeError::UnexpectedMessage {
                        expected: "Finished",
                        got: msg_type,
                    }
                    .into());
                }
                self.handle_server_finished(
                    raw_msg,
                    body,
                    send_cipher,
                    recv_cipher,
                    max_plaintext,
                    wire_out,
                )
            }
            Phase::Connected => {
                self.handle_post_handshake(msg_type, body, send_cipher, recv_cipher, max_plaintext, wire_out)
            }
        }
    }

    fn handle_server_hello(
        &mut self,
        raw_msg: &[u8],
        body: &[u8],
        send_cipher: &mut Option<RecordCipher>,
        recv_cipher: &mut Option<RecordCipher>,
        wire_out: &mut [u8],
    ) -> Result<usize, TlsError> {
        let mut r = Reader::new(body);
        let legacy_version = r.read_u16("ServerHello.legacy_version")?;
        if legacy_version != LEGACY_VERSION_TLS12 {
            return Err(HandshakeError::InvalidServerHello("legacy_version != 0x0303").into());
        }
        let server_random = r.read_exact(32, "ServerHello.random")?;
        let is_hrr = server_random == HELLO_RETRY_REQUEST_RANDOM;
        if !is_hrr {
            self.wipe_initial_hybrid_share();
            check_downgrade_sentinel(server_random)?;
        }
        let session_id_echo = r.read_vec_u8("ServerHello.legacy_session_id_echo")?;
        if session_id_echo != self.legacy_session_id {
            return Err(HandshakeError::InvalidServerHello("session_id_echo mismatch").into());
        }
        let suite_code = r.read_u16("ServerHello.cipher_suite")?;
        let suite = CipherSuite::from_wire(suite_code)
            .ok_or(HandshakeError::UnsupportedCipherSuite(suite_code))?;
        if !self.is_suite_allowed(suite) {
            return Err(HandshakeError::PolicyViolation("server chose unoffered cipher suite").into());
        }
        let compression = r.read_u8("ServerHello.compression_method")?;
        if compression != 0 {
            return Err(HandshakeError::InvalidServerHello("non-zero compression method").into());
        }

        let exts_bytes = r.read_vec_u16("ServerHello.extensions")?;
        r.expect_empty("ServerHello trailing bytes")?;

        let mut selected_version: Option<u16> = None;
        let mut key_share_ext: Option<&[u8]> = None;
        let mut cookie_ext: Option<&[u8]> = None;

        let mut er = Reader::new(exts_bytes);
        while !er.is_empty() {
            let ext_type = er.read_u16("ServerHello extension type")?;
            let ext_data = er.read_vec_u16("ServerHello extension data")?;
            match ext_type {
                EXT_SUPPORTED_VERSIONS => {
                    if selected_version.is_some() {
                        return Err(HandshakeError::UnexpectedExtension(ext_type).into());
                    }
                    let &[hi, lo] = ext_data else {
                        return Err(HandshakeError::UnexpectedExtension(ext_type).into());
                    };
                    selected_version = Some(u16::from_be_bytes([hi, lo]));
                }
                EXT_KEY_SHARE => {
                    if key_share_ext.is_some() {
                        return Err(HandshakeError::UnexpectedExtension(ext_type).into());
                    }
                    key_share_ext = Some(ext_data);
                }
                EXT_COOKIE if is_hrr => {
                    if cookie_ext.is_some() {
                        return Err(HandshakeError::UnexpectedExtension(ext_type).into());
                    }
                    let mut cr = Reader::new(ext_data);
                    let c = cr.read_vec_u16("HRR cookie")?;
                    cr.expect_empty("HRR cookie trailing")?;
                    if c.is_empty() || c.len() > MAX_COOKIE_LEN {
                        return Err(HandshakeError::InvalidHelloRetryRequest("cookie length").into());
                    }
                    cookie_ext = Some(c);
                }
                other => {
                    return Err(HandshakeError::UnexpectedExtension(other).into());
                }
            }
        }

        let version = selected_version.ok_or(HandshakeError::MissingExtension(EXT_SUPPORTED_VERSIONS))?;
        if version != TLS_VERSION_13 {
            return Err(HandshakeError::UnsupportedVersion(version).into());
        }

        if is_hrr {
            return self.handle_hello_retry_request(raw_msg, suite, key_share_ext, cookie_ext, wire_out);
        }

        // If HRR occurred earlier, ServerHello MUST select the same cipher suite (RFC 8446 §4.1.4).
        if let Some(prev_suite) = self.hrr_cipher_suite {
            if prev_suite != suite {
                return Err(
                    HandshakeError::InvalidServerHello("cipher suite changed after HRR").into()
                );
            }
        }

        let ks_bytes = key_share_ext.ok_or(HandshakeError::MissingExtension(EXT_KEY_SHARE))?;
        let mut kr = Reader::new(ks_bytes);
        let group_code = kr.read_u16("ServerHello.key_share.group")?;
        let peer_share = kr.read_vec_u16("ServerHello.key_share.key_exchange")?;
        kr.expect_empty("ServerHello.key_share trailing")?;

        let group = NamedGroup::from_wire(group_code)
            .ok_or(HandshakeError::UnsupportedGroup(group_code))?;
        if let Some(expected_group) = self.hrr_selected_group {
            if group != expected_group {
                return Err(HandshakeError::InvalidServerHello(
                    "key_share group changed after HRR",
                )
                .into());
            }
        }
        if !self.is_group_allowed(group) {
            return Err(HandshakeError::PolicyViolation("server chose disallowed key group").into());
        }

        // Perform key agreement and immediately wipe all ephemeral secret keys.
        let mut shared_buf = ZeroizeArray([0u8; 64]);
        let agreement = self.complete_key_agreement(group, peer_share, &mut shared_buf.0);
        self.ephemeral.wipe();
        let shared_len = agreement?;

        // Feed ServerHello into transcript and derive handshake keys.
        self.transcript.update(raw_msg);
        let alg = suite.hash_algorithm();
        let ch_to_sh = self.transcript.current_hash(alg);

        let mut ks = KeySchedule::new(alg);
        let shared = shared_buf.0.get(..shared_len).ok_or(HandshakeError::InvalidKeyShare)?;
        let (client_hs, server_hs) = ks.derive_handshake_traffic_secrets(shared, &ch_to_sh);
        drop(shared_buf);

        *send_cipher = Some(RecordCipher::from_traffic_secret(suite, &client_hs));
        *recv_cipher = Some(RecordCipher::from_traffic_secret(suite, &server_hs));

        self.negotiated_suite = Some(suite);
        self.negotiated_group = Some(group);
        self.key_schedule = Some(ks);
        self.client_hs_secret = Some(client_hs);
        self.server_hs_secret = Some(server_hs);
        self.phase = Phase::ExpectEncryptedExtensions;

        Ok(0)
    }

    fn handle_hello_retry_request(
        &mut self,
        raw_msg: &[u8],
        suite: CipherSuite,
        key_share_ext: Option<&[u8]>,
        cookie_ext: Option<&[u8]>,
        wire_out: &mut [u8],
    ) -> Result<usize, TlsError> {
        if self.hrr_received {
            return Err(HandshakeError::SecondHelloRetryRequest.into());
        }
        self.hrr_received = true;
        self.hrr_cipher_suite = Some(suite);

        // RFC 8446 §4.1.4: HRR MUST cause a change in ClientHello (cookie or new key_share group).
        if key_share_ext.is_none() && cookie_ext.is_none() {
            return Err(
                HandshakeError::InvalidHelloRetryRequest("no key_share or cookie in HRR").into()
            );
        }

        // Transform transcript: replace CH1 with synthetic message_hash, then feed HRR.
        let alg = suite.hash_algorithm();
        self.transcript.replace_for_hello_retry(alg);
        self.transcript.update(raw_msg);

        // Determine key share for ClientHello2.
        let mut share_buf = [0u8; 97]; // Largest unoffered share is uncompressed P-384.
        let hrr_single_share: Option<(NamedGroup, usize)> = if let Some(ks) = key_share_ext {
            let &[hi, lo] = ks else {
                return Err(HandshakeError::InvalidHelloRetryRequest("bad key_share len").into());
            };
            let bytes = [hi, lo];
            let group_code = u16::from_be_bytes(bytes);
            let group = NamedGroup::from_wire(group_code)
                .ok_or(HandshakeError::UnsupportedGroup(group_code))?;
            if !self.is_group_allowed(group) {
                return Err(
                    HandshakeError::PolicyViolation("HRR requested disallowed group").into()
                );
            }
            let share_len = self.generate_hrr_key_share(group, &mut share_buf)?;
            self.hrr_selected_group = Some(group);
            Some((group, share_len))
        } else {
            None
        };

        let mut ch2_buf = [0u8; MAX_CLIENT_HELLO_LEN];
        let ch2_len = if let Some((group, slen)) = hrr_single_share {
            self.build_client_hello(
                None,
                None,
                Some((group, share_buf.get(..slen).ok_or(HandshakeError::InvalidKeyShare)?)),
                cookie_ext,
                &mut ch2_buf,
            )?
        } else {
            // Re-offer same shares if HRR only sent a cookie.
            let x_pk = self.ephemeral.x25519_sk.as_ref().map(|sk| x25519_public_key(*sk));
            self.build_client_hello(
                self.initial_hybrid_share.as_ref().map(|a| a.as_slice()),
                x_pk.as_ref().map(|a| a.as_slice()),
                None,
                cookie_ext,
                &mut ch2_buf,
            )?
        };
        let ch2_msg = ch2_buf.get(..ch2_len).ok_or(HandshakeError::BufferTooSmall)?;
        self.transcript.update(ch2_msg);

        // Emit middlebox CCS (once) + ClientHello2 record.
        let mut pos = 0usize;
        if !self.ccs_sent {
            crate::copy_prefix(wire_out, &MIDDLEBOX_CCS_RECORD)?;
            pos = MIDDLEBOX_CCS_RECORD.len();
            self.ccs_sent = true;
        }
        let rec_len = write_plaintext_record(
            ContentType::Handshake,
            LEGACY_VERSION_TLS12,
            ch2_msg,
            wire_out.get_mut(pos..).ok_or(HandshakeError::BufferTooSmall)?,
        )?;
        pos = pos.checked_add(rec_len).ok_or(HandshakeError::BufferTooSmall)?;

        Ok(pos)
    }

    fn generate_hrr_key_share(
        &mut self,
        group: NamedGroup,
        out: &mut [u8; 97],
    ) -> Result<usize, HandshakeError> {
        self.ephemeral.wipe_shares();
        let derive32 = |tag: &[u8]| {
            let mut h = blaze_sha256::Sha256::new();
            h.update(b"blaze-tls-hrr-v1:");
            h.update(tag);
            h.update(&self.ephemeral.hrr_seed);
            ZeroizeArray(h.finish())
        };
        match group {
            // Every policy advertising either of these groups also sent its share in CH1.
            NamedGroup::X25519 | NamedGroup::X25519MlKem768 => {
                Err(HandshakeError::InvalidServerHello("HRR requested an offered key share"))
            }
            NamedGroup::Secp256r1 => {
                let raw = derive32(b"p256");
                let sk = ZeroizeArray(p256_scalar_from_random(raw.0));
                let pk = p256_public_key(&sk.0)?;
                self.ephemeral.p256_sk = Some(sk.0);
                crate::copy_prefix(out, &pk)?;
                Ok(65)
            }
            NamedGroup::Secp384r1 => {
                let mut raw = ZeroizeArray([0u8; 48]);
                let a = derive32(b"p384-a");
                let b = derive32(b"p384-b");
                for (dst, src) in raw.0.iter_mut().zip(a.0.iter().chain(&b.0)) {
                    *dst = *src;
                }
                let sk = ZeroizeArray(p384_scalar_from_random(raw.0));
                let pk = p384_public_key(&sk.0)?;
                self.ephemeral.p384_sk = Some(sk.0);
                *out = pk;
                Ok(97)
            }
        }
    }

    fn complete_key_agreement(
        &self,
        group: NamedGroup,
        peer_share: &[u8],
        out: &mut [u8; 64],
    ) -> Result<usize, HandshakeError> {
        match group {
            NamedGroup::X25519 => {
                let sk = self.ephemeral.x25519_sk.as_ref().ok_or(HandshakeError::InvalidKeyShare)?;
                let ss = x25519_secret(sk, peer_share)?;
                crate::copy_prefix(out, &ss.0)?;
                Ok(32)
            }
            NamedGroup::Secp256r1 => {
                let sk = self.ephemeral.p256_sk.as_ref().ok_or(HandshakeError::InvalidKeyShare)?;
                let ss = ZeroizeArray(p256_ecdh(sk, peer_share)?);
                crate::copy_prefix(out, &ss.0)?;
                Ok(32)
            }
            NamedGroup::Secp384r1 => {
                let sk = self.ephemeral.p384_sk.as_ref().ok_or(HandshakeError::InvalidKeyShare)?;
                let ss = ZeroizeArray(p384_ecdh(sk, peer_share)?);
                crate::copy_prefix(out, &ss.0)?;
                Ok(48)
            }
            NamedGroup::X25519MlKem768 => {
                let dk = self.ephemeral.mlkem_dk.as_ref().ok_or(HandshakeError::InvalidKeyShare)?;
                let x_sk = self
                    .ephemeral
                    .hybrid_x25519_sk
                    .as_ref()
                    .ok_or(HandshakeError::InvalidKeyShare)?;

                hybrid_client_secret(dk, x_sk, peer_share, out)
            }
        }
    }

    fn handle_encrypted_extensions(
        &mut self,
        raw_msg: &[u8],
        body: &[u8],
    ) -> Result<usize, TlsError> {
        let mut r = Reader::new(body);
        let exts = r.read_vec_u16("EncryptedExtensions.extensions")?;
        r.expect_empty("EncryptedExtensions trailing")?;

        let mut er = Reader::new(exts);
        let mut seen_sni = false;
        let mut seen_alpn = false;
        let mut seen_groups = false;

        while !er.is_empty() {
            let ext_type = er.read_u16("EncryptedExtensions type")?;
            let ext_data = er.read_vec_u16("EncryptedExtensions data")?;
            match ext_type {
                EXT_SERVER_NAME => {
                    if seen_sni || !ext_data.is_empty() || self.server_name.as_dns_str().is_none() {
                        return Err(HandshakeError::UnexpectedExtension(ext_type).into());
                    }
                    seen_sni = true;
                }
                EXT_ALPN => {
                    if seen_alpn || self.alpn_offered.is_empty() {
                        return Err(HandshakeError::UnexpectedExtension(ext_type).into());
                    }
                    seen_alpn = true;
                    let mut ar = Reader::new(ext_data);
                    let list = ar.read_vec_u16("ALPN list")?;
                    ar.expect_empty("ALPN trailing")?;
                    let mut lr = Reader::new(list);
                    let proto = lr.read_vec_u8("ALPN protocol")?;
                    lr.expect_empty("ALPN extra protocol")?;
                    if !self.alpn_offered.contains(proto) || proto.len() > MAX_ALPN_LEN {
                        return Err(HandshakeError::InvalidAlpn.into());
                    }
                    crate::copy_prefix(&mut self.negotiated_alpn_buf, proto)?;
                    self.negotiated_alpn_len = proto.len();
                }
                EXT_SUPPORTED_GROUPS => {
                    if seen_groups {
                        return Err(HandshakeError::UnexpectedExtension(ext_type).into());
                    }
                    validate_codepoints(ext_data, "supported_groups")?;
                    seen_groups = true;
                }
                other => {
                    return Err(HandshakeError::UnexpectedExtension(other).into());
                }
            }
        }

        self.transcript.update(raw_msg);
        self.phase = Phase::ExpectCertificateOrRequest;
        Ok(0)
    }

    fn handle_certificate_request(
        &mut self,
        raw_msg: &[u8],
        body: &[u8],
    ) -> Result<usize, TlsError> {
        let mut r = Reader::new(body);
        let ctx = r.read_vec_u8("CertificateRequest.context")?;
        if !ctx.is_empty() {
            return Err(HandshakeError::MalformedMessage("non-empty CertificateRequest context").into());
        }
        let exts = r.read_vec_u16("CertificateRequest.extensions")?;
        r.expect_empty("CertificateRequest trailing")?;

        let mut er = Reader::new(exts);
        let mut seen = SeenExtensions::new();
        while !er.is_empty() {
            let ty = er.read_u16("CertificateRequest extension type")?;
            let data = er.read_vec_u16("CertificateRequest extension data")?;
            seen.insert(ty, "too many CertificateRequest extensions")?;
            match ty {
                EXT_SIGNATURE_ALGORITHMS | EXT_SIGNATURE_ALGORITHMS_CERT => {
                    validate_codepoints(data, "signature_algorithms")?;
                }
                EXT_CERTIFICATE_AUTHORITIES => validate_authorities(data)?,
                EXT_OID_FILTERS => {
                    let mut fields = Reader::new(data);
                    let mut filters = Reader::new(fields.read_vec_u16("oid_filters")?);
                    fields.expect_empty("oid_filters trailing")?;
                    while !filters.is_empty() {
                        if filters.read_vec_u8("filter OID")?.is_empty() {
                            return Err(HandshakeError::MalformedMessage("empty filter OID").into());
                        }
                        let _values = filters.read_vec_u16("filter values")?;
                    }
                }
                other if other == EXT_EARLY_DATA || hello_extension(other) => {
                    return Err(HandshakeError::UnexpectedExtension(other).into());
                }
                _unknown => {}
            }
        }
        if !seen.contains(EXT_SIGNATURE_ALGORITHMS) {
            return Err(HandshakeError::MissingExtension(EXT_SIGNATURE_ALGORITHMS).into());
        }

        self.cert_requested = true;
        self.transcript.update(raw_msg);
        self.phase = Phase::ExpectCertificate;
        Ok(0)
    }

    fn handle_certificate(
        &mut self,
        raw_msg: &[u8],
        body: &[u8],
        verifier: &dyn CertVerifier,
    ) -> Result<usize, TlsError> {
        let mut r = Reader::new(body);
        let ctx = r.read_vec_u8("Certificate.request_context")?;
        // RFC 8446 §4.4.2: server Certificate MUST have empty certificate_request_context.
        if !ctx.is_empty() {
            return Err(
                HandshakeError::MalformedMessage("non-empty server certificate context").into()
            );
        }
        let list_bytes = r.read_vec_u24("Certificate.certificate_list")?;
        r.expect_empty("Certificate trailing")?;

        let mut lr = Reader::new(list_bytes);
        let mut leaf_der: Option<&[u8]> = None;
        let mut inter_ders: [&[u8]; MAX_CHAIN_DEPTH] = [&[]; MAX_CHAIN_DEPTH];
        let mut inter_count = 0usize;

        while !lr.is_empty() {
            let cert_data = lr.read_vec_u24("CertificateEntry.cert_data")?;
            check_certificate_extensions(lr.read_vec_u16("CertificateEntry.extensions")?)?;
            if cert_data.is_empty() {
                return Err(HandshakeError::MalformedMessage("empty CertificateEntry").into());
            }
            if leaf_der.is_none() {
                leaf_der = Some(cert_data);
            } else {
                *inter_ders.get_mut(inter_count).ok_or(X509Error::ChainTooDeep)? = cert_data;
                inter_count = inter_count.checked_add(1).ok_or(X509Error::ChainTooDeep)?;
            }
        }

        let leaf = leaf_der.ok_or(HandshakeError::EmptyCertificateChain)?;
        let verified_leaf_pk = verifier.verify_server_cert(
            leaf,
            inter_ders.get(..inter_count).ok_or(X509Error::ChainTooDeep)?,
            &self.server_name,
            self.now_unix_secs,
        )?;

        self.leaf_public_key = Some(verified_leaf_pk);
        self.transcript.update(raw_msg);
        self.phase = Phase::ExpectCertificateVerify;
        Ok(0)
    }

    fn handle_certificate_verify(
        &mut self,
        raw_msg: &[u8],
        body: &[u8],
    ) -> Result<usize, TlsError> {
        let mut r = Reader::new(body);
        let scheme_code = r.read_u16("CertificateVerify.algorithm")?;
        let sig = r.read_vec_u16("CertificateVerify.signature")?;
        r.expect_empty("CertificateVerify trailing")?;

        let scheme = SignatureScheme::from_wire_tls13(scheme_code)
            .ok_or(HandshakeError::UnsupportedSignatureScheme(scheme_code))?;
        let suite = self
            .negotiated_suite
            .ok_or(HandshakeError::MalformedMessage("missing suite"))?;
        let leaf_pk = self
            .leaf_public_key
            .as_ref()
            .ok_or(HandshakeError::MalformedMessage("missing leaf public key"))?;

        // Transcript hash BEFORE CertificateVerify is added (RFC 8446 §4.4.3).
        let transcript_hash = self.transcript.current_hash(suite.hash_algorithm());
        let ok = verify_certificate_verify_sig(leaf_pk, scheme, &transcript_hash, sig);
        if !ok {
            return Err(HandshakeError::InvalidCertificateVerify.into());
        }

        // Leaf public key no longer needed after verification.
        self.leaf_public_key = None;
        self.transcript.update(raw_msg);
        self.phase = Phase::ExpectServerFinished;
        Ok(0)
    }

    fn handle_server_finished(
        &mut self,
        raw_msg: &[u8],
        body: &[u8],
        send_cipher: &mut Option<RecordCipher>,
        recv_cipher: &mut Option<RecordCipher>,
        max_plaintext: usize,
        wire_out: &mut [u8],
    ) -> Result<usize, TlsError> {
        let suite = self
            .negotiated_suite
            .ok_or(HandshakeError::MalformedMessage("missing suite"))?;
        let alg = suite.hash_algorithm();
        if body.len() != alg.hash_len() {
            return Err(HandshakeError::InvalidFinishedMac.into());
        }

        // Verify Server Finished MAC in constant time over transcript BEFORE Server Finished.
        let before_sf_hash = self.transcript.current_hash(alg);
        let server_hs = self
            .server_hs_secret
            .as_ref()
            .ok_or(HandshakeError::MalformedMessage("missing server_hs_secret"))?;
        if !verify_finished_mac(alg, server_hs, &before_sf_hash, body) {
            return Err(HandshakeError::InvalidFinishedMac.into());
        }

        // Update transcript with Server Finished and derive application traffic secrets.
        self.transcript.update(raw_msg);
        let ch_to_sf = self.transcript.current_hash(alg);

        let ks = self
            .key_schedule
            .take()
            .ok_or(HandshakeError::MalformedMessage("missing key schedule"))?;
        let (client_app, server_app) = ks.derive_application_traffic_secrets(&ch_to_sf);

        // Emit middlebox CCS (if not already sent on HRR), optional empty Client Certificate,
        // and encrypted Client Finished under `client_hs_traffic`.
        let mut pos = 0usize;
        if !self.ccs_sent {
            crate::copy_prefix(wire_out, &MIDDLEBOX_CCS_RECORD)?;
            pos = MIDDLEBOX_CCS_RECORD.len();
            self.ccs_sent = true;
        }

        let hs_send = send_cipher
            .as_mut()
            .ok_or(HandshakeError::MalformedMessage("missing client hs cipher"))?;

        // If server sent CertificateRequest, emit an empty Client Certificate message first
        // (RFC 8446 §4.4.2) and include it in the transcript before Client Finished.
        if self.cert_requested {
            // Four-byte body: empty request context and empty certificate_list.
            let msg = &[HT_CERTIFICATE, 0, 0, 4, 0, 0, 0, 0];
            self.transcript.update(msg);
            let rec = hs_send.seal_record(
                ContentType::Handshake,
                msg,
                max_plaintext,
                wire_out.get_mut(pos..).ok_or(HandshakeError::BufferTooSmall)?,
            )?;
            pos = pos.checked_add(rec).ok_or(HandshakeError::BufferTooSmall)?;
        }

        // Compute Client Finished over transcript up to Server Finished (+ empty Client Cert if sent).
        let before_cf_hash = self.transcript.current_hash(alg);
        let client_hs = self
            .client_hs_secret
            .take()
            .ok_or(HandshakeError::MalformedMessage("missing client_hs_secret"))?;
        let verify_data = compute_finished_verify_data(alg, &client_hs, &before_cf_hash);
        drop(client_hs);
        self.server_hs_secret = None;

        let mut cf_msg = [0u8; 4 + 48];
        let mut finished = Writer::new(&mut cf_msg);
        finished.push_u8(HT_FINISHED)?;
        finished.push_u24(verify_data.len())?;
        finished.push_slice(verify_data.as_bytes())?;
        let cf_slice = finished.written();
        self.transcript.update(cf_slice);

        let rec = hs_send.seal_record(
            ContentType::Handshake,
            cf_slice,
            max_plaintext,
            wire_out.get_mut(pos..).ok_or(HandshakeError::BufferTooSmall)?,
        )?;
        pos = pos.checked_add(rec).ok_or(HandshakeError::BufferTooSmall)?;

        // Install application traffic ciphers for all subsequent application records.
        *send_cipher = Some(RecordCipher::from_traffic_secret(suite, &client_app));
        *recv_cipher = Some(RecordCipher::from_traffic_secret(suite, &server_app));
        self.client_app_secret = Some(client_app);
        self.server_app_secret = Some(server_app);
        self.phase = Phase::Connected;

        Ok(pos)
    }

    fn handle_post_handshake(
        &mut self,
        msg_type: u8,
        body: &[u8],
        send_cipher: &mut Option<RecordCipher>,
        recv_cipher: &mut Option<RecordCipher>,
        max_plaintext: usize,
        wire_out: &mut [u8],
    ) -> Result<usize, TlsError> {
        match msg_type {
            HT_NEW_SESSION_TICKET => {
                // Validate framing strictly and ignore ticket (stateless 1-RTT client).
                let mut r = Reader::new(body);
                let _lifetime = r.read_exact(4, "NewSessionTicket.lifetime")?;
                let _age_add = r.read_exact(4, "NewSessionTicket.age_add")?;
                let _nonce = r.read_vec_u8("NewSessionTicket.nonce")?;
                if r.read_vec_u16("NewSessionTicket.ticket")?.is_empty() {
                    return Err(HandshakeError::MalformedMessage("empty NewSessionTicket ticket").into());
                }
                let _early_data = ticket_early_data(r.read_vec_u16("NewSessionTicket.extensions")?)?;
                r.expect_empty("NewSessionTicket trailing")?;
                Ok(0)
            }
            HT_KEY_UPDATE => {
                // RFC 8446 §4.6.3 KeyUpdate: 1 byte (0 = update_not_requested, 1 = update_requested).
                let mut r = Reader::new(body);
                let request = r.read_u8("KeyUpdate")?;
                r.expect_empty("KeyUpdate")?;
                if request > 1 {
                    return Err(HandshakeError::MalformedMessage("KeyUpdate").into());
                }
                let suite = self
                    .negotiated_suite
                    .ok_or(HandshakeError::MalformedMessage("missing suite"))?;
                let alg = suite.hash_algorithm();

                let cur_server = self
                    .server_app_secret
                    .as_ref()
                    .ok_or(HandshakeError::MalformedMessage("missing server_app_secret"))?;
                let next_server = update_traffic_secret(alg, cur_server);
                *recv_cipher = Some(RecordCipher::from_traffic_secret(suite, &next_server));
                self.server_app_secret = Some(next_server);

                let mut emit_len = 0usize;
                if request == 1 {
                    // Reply with KeyUpdate(update_not_requested = 0) under OLD client key,
                    // then rotate client send key!
                    let ku_msg = [HT_KEY_UPDATE, 0, 0, 1, 0];
                    let sender = send_cipher
                        .as_mut()
                        .ok_or(HandshakeError::MalformedMessage("missing client app cipher"))?;
                    emit_len = sender.seal_record(
                        ContentType::Handshake,
                        &ku_msg,
                        max_plaintext,
                        wire_out,
                    )?;
                    let cur_client = self
                        .client_app_secret
                        .as_ref()
                        .ok_or(HandshakeError::MalformedMessage("missing client_app_secret"))?;
                    let next_client = update_traffic_secret(alg, cur_client);
                    *send_cipher = Some(RecordCipher::from_traffic_secret(suite, &next_client));
                    self.client_app_secret = Some(next_client);
                }
                Ok(emit_len)
            }
            other => Err(HandshakeError::UnexpectedMessage {
                expected: "NewSessionTicket or KeyUpdate",
                got: other,
            }
            .into()),
        }
    }
}

/// Build the RFC 8446 §4.4.3 server `CertificateVerify` signed payload:
/// `64 × 0x20 || "TLS 1.3, server CertificateVerify\0" || transcript_hash`
/// and verify `signature` against the verified leaf public key.
#[must_use]
pub fn verify_certificate_verify_sig(
    leaf_pk: &OwnedPublicKey,
    scheme: SignatureScheme,
    transcript_hash: &Digest,
    signature: &[u8],
) -> bool {
    const CONTEXT: &[u8] = b"TLS 1.3, server CertificateVerify\0";
    // Max size: 64 + 34 + 48 = 146 bytes.
    let mut content = [0u8; 64 + 34 + 48];
    let mut signed = Writer::new(&mut content);
    if signed.push_slice(&[0x20; 64]).is_err()
        || signed.push_slice(CONTEXT).is_err()
        || signed.push_slice(transcript_hash.as_bytes()).is_err()
    {
        return false;
    }
    let msg = signed.written();

    match (leaf_pk, scheme) {
        (OwnedPublicKey::Ed25519(pk), SignatureScheme::Ed25519) => {
            let Ok(sig_arr): Result<[u8; 64], _> = signature.try_into() else {
                return false;
            };
            blaze_ed25519::verify(pk, msg, &sig_arr).is_ok()
        }
        (OwnedPublicKey::EcdsaP256(pk), SignatureScheme::EcdsaSecp256r1Sha256) => {
            p256_verify_ecdsa_sha256(pk, msg, signature)
        }
        (OwnedPublicKey::EcdsaP384(pk), SignatureScheme::EcdsaSecp384r1Sha384) => {
            p384_verify_ecdsa_sha384(pk, msg, signature)
        }
        (OwnedPublicKey::Rsa { der, len }, SignatureScheme::RsaPssRsaeSha256) => {
            der.get(..*len).is_some_and(|key| rsa_verify_pss(key, RsaHash::Sha256, msg, signature))
        }
        (OwnedPublicKey::Rsa { der, len }, SignatureScheme::RsaPssRsaeSha384) => {
            der.get(..*len).is_some_and(|key| rsa_verify_pss(key, RsaHash::Sha384, msg, signature))
        }
        (OwnedPublicKey::Rsa { der, len }, SignatureScheme::RsaPssRsaeSha512) => {
            der.get(..*len).is_some_and(|key| rsa_verify_pss(key, RsaHash::Sha512, msg, signature))
        }
        (
            OwnedPublicKey::EcdsaP256(_) | OwnedPublicKey::EcdsaP384(_) | OwnedPublicKey::Rsa { .. },
            SignatureScheme::Ed25519,
        )
        | (
            OwnedPublicKey::Ed25519(_) | OwnedPublicKey::EcdsaP384(_) | OwnedPublicKey::Rsa { .. },
            SignatureScheme::EcdsaSecp256r1Sha256,
        )
        | (
            OwnedPublicKey::Ed25519(_) | OwnedPublicKey::EcdsaP256(_) | OwnedPublicKey::Rsa { .. },
            SignatureScheme::EcdsaSecp384r1Sha384,
        )
        | (
            OwnedPublicKey::Ed25519(_) | OwnedPublicKey::EcdsaP256(_) | OwnedPublicKey::EcdsaP384(_),
            SignatureScheme::RsaPssRsaeSha256
            | SignatureScheme::RsaPssRsaeSha384
            | SignatureScheme::RsaPssRsaeSha512,
        ) => false,
    }
}
