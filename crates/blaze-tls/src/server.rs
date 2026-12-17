//! RFC 8446 §4 TLS 1.3 server handshake and sans-IO [`TlsServerConnection`].
//!
//! Pure `#![no_std]`, zero-`unsafe`, zero-allocation, deterministic (explicit caller entropy,
//! zero ambient RNG or clock).
//!
//! Supports:
//! - Key exchange: `X25519MLKEM768` (`0x11EC`, FIPS 203 ML-KEM-768 + RFC 7748 X25519 hybrid),
//!   `X25519` (`0x001D`), `SECP256R1` (`0x0017`), `SECP384R1` (`0x0018`).
//! - Cipher suites: `TLS_AES_256_GCM_SHA384`, `TLS_CHACHA20_POLY1305_SHA256`,
//!   `TLS_AES_128_GCM_SHA256`.
//! - Server signing keys: PKCS#8 DER `Ed25519`, `ECDSA P-256` (`secp256r1`), `ECDSA P-384`
//!   (`secp384r1`).
//! - ALPN negotiation, TLS 1.3 record encryption, and reusable handshake primitives shared with
//!   [`crate::quic_keys::QuicTlsServer`].

#![blaze::sans_io]

use core::fmt;

use blaze_pqc::ed25519_sign::Ed25519SigningKey;
use blaze_pqc::ml_kem::{MLKEM768_CT_LEN, MLKEM768_EK_LEN, MlKem768EncapKey};
use blaze_pqc::nist_ecc::{
    P256SigningKey, P384SigningKey, p256_ecdh, p256_public_key, p256_scalar_from_random, p384_ecdh,
    p384_public_key, p384_scalar_from_random,
};
use blaze_pqc::x25519::{x25519_checked, x25519_public_key};
use blaze_pqc::zeroize_bytes;

use crate::error::{AlertDescription, HandshakeError, RecordError, TlsError};
use crate::handshake::{
    AlpnList, EXT_ALPN, EXT_EARLY_DATA, EXT_KEY_SHARE, EXT_PRE_SHARED_KEY,
    EXT_PSK_KEY_EXCHANGE_MODES, EXT_QUIC_TRANSPORT_PARAMETERS, EXT_SERVER_NAME,
    EXT_SIGNATURE_ALGORITHMS, EXT_SUPPORTED_GROUPS, EXT_SUPPORTED_VERSIONS, HT_CERTIFICATE, HT_CERTIFICATE_VERIFY,
    HT_CLIENT_HELLO, HT_ENCRYPTED_EXTENSIONS, HT_FINISHED, HT_KEY_UPDATE, HT_SERVER_HELLO,
    MAX_ALPN_LEN, NamedGroup, ProtocolVersion, Reader, SeenExtensions, SignatureScheme,
    TLS_VERSION_13, TlsPolicy, Writer,
};
use crate::key_schedule::{
    Digest, KeySchedule, SecretBytes, TranscriptHash, compute_finished_verify_data,
    update_traffic_secret, verify_finished_mac,
};
use crate::record::{
    CipherSuite, ContentType, LEGACY_VERSION_TLS12, MAX_CIPHERTEXT_LEN,
    MAX_PLAINTEXT_LEN, MIDDLEBOX_CCS_RECORD, RECORD_HEADER_LEN, RecordCipher,
    check_handshake_fragment, inspect_record, write_plaintext_record,
};
use crate::x509::{PublicKey, parse_certificate};
use crate::{
    ByteBuf, EARLY_PLAIN_CAP, HS_REASSEMBLY_CAP, IoState, PLAIN_BUF_CAP, WIRE_BUF_CAP, ZeroizeArray,
    copy_prefix, seal_plaintext_chunks,
};

/// Maximum DER byte length of a server leaf certificate held inline.
pub const MAX_SERVER_CERT_LEN: usize = 4_096;

/// Maximum DER byte length of a server PKCS#8 private key held inline.
pub const MAX_SERVER_KEY_LEN: usize = 256;

/// Maximum server key-share length (`ML-KEM-768` ciphertext 1088 + X25519 32 = 1120).
pub(crate) const MAX_SERVER_SHARE_LEN: usize = MLKEM768_CT_LEN + 32;

/// Maximum serialized `ServerHello` message size.
pub(crate) const MAX_SERVER_HELLO_LEN: usize = 1_400;

/// Maximum serialized `Certificate` message size.
pub(crate) const MAX_CERT_MSG_LEN: usize = MAX_SERVER_CERT_LEN + 64;

/// Maximum serialized `EncryptedExtensions` message size.
pub(crate) const MAX_EE_MSG_LEN: usize = 768;

/// Maximum TLS 1.3 `CertificateVerify` signature length (ECDSA P-384 DER max 104 bytes).
pub(crate) const MAX_CERT_VERIFY_SIG_LEN: usize = 104;

/// Parsed server private signing key (Ed25519, ECDSA P-256, or ECDSA P-384).
pub enum ServerSigningKey {
    Ed25519(Ed25519SigningKey),
    P256(P256SigningKey),
    P384(P384SigningKey),
}

impl ServerSigningKey {
    /// Parse a PKCS#8 v1/v2 DER private key (Ed25519, NIST P-256, or NIST P-384).
    pub fn from_pkcs8_der(der: &[u8]) -> Result<Self, HandshakeError> {
        if let Ok(k) = Ed25519SigningKey::from_pkcs8_der(der) {
            return Ok(Self::Ed25519(k));
        }
        if let Ok(k) = P256SigningKey::from_pkcs8_der(der) {
            return Ok(Self::P256(k));
        }
        if let Ok(k) = P384SigningKey::from_pkcs8_der(der) {
            return Ok(Self::P384(k));
        }
        Err(HandshakeError::MalformedMessage("unsupported server PKCS#8 private key"))
    }

    /// TLS 1.3 signature scheme produced by this key.
    #[must_use]
    pub const fn scheme(&self) -> SignatureScheme {
        match self {
            Self::Ed25519(_) => SignatureScheme::Ed25519,
            Self::P256(_) => SignatureScheme::EcdsaSecp256r1Sha256,
            Self::P384(_) => SignatureScheme::EcdsaSecp384r1Sha384,
        }
    }

    /// Check that this private key matches `cert_pub`.
    #[must_use]
    pub fn matches_public_key(&self, cert_pub: PublicKey<'_>) -> bool {
        match (self, cert_pub) {
            (Self::Ed25519(k), PublicKey::Ed25519(pk)) => k.public_key() == &pk,
            (Self::P256(k), PublicKey::EcdsaP256(pk)) => k.public_key_uncompressed().as_slice() == pk,
            (Self::P384(k), PublicKey::EcdsaP384(pk)) => k.public_key_uncompressed().as_slice() == pk,
            (Self::Ed25519(_), PublicKey::EcdsaP256(_) | PublicKey::EcdsaP384(_) | PublicKey::Rsa(_))
            | (Self::P256(_), PublicKey::Ed25519(_) | PublicKey::EcdsaP384(_) | PublicKey::Rsa(_))
            | (Self::P384(_), PublicKey::Ed25519(_) | PublicKey::EcdsaP256(_) | PublicKey::Rsa(_)) => false,
        }
    }

    /// Sign the RFC 8446 §4.4.3 server `CertificateVerify` payload over `transcript_hash`,
    /// writing the signature bytes into `out` and returning its length. Zero indicates
    /// that the signing input or signature violated the fixed buffer bounds.
    #[must_use]
    pub fn sign_certificate_verify(
        &self,
        transcript_hash: &Digest,
        out: &mut [u8; MAX_CERT_VERIFY_SIG_LEN],
    ) -> usize {
        const CONTEXT: &[u8] = b"TLS 1.3, server CertificateVerify\0";
        let mut content = [0u8; 64 + CONTEXT.len() + 48];
        let mut input = Writer::new(&mut content);
        if input.push_slice(&[0x20; 64]).is_err()
            || input.push_slice(CONTEXT).is_err()
            || input.push_slice(transcript_hash.as_bytes()).is_err()
        {
            return 0;
        }
        let msg = input.written();
        let (sig, len) = match self {
            Self::Ed25519(k) => {
                let sig = k.sign(msg);
                return match copy_prefix(out, &sig) {
                    Ok(bytes) => bytes.len(),
                    Err(_) => 0,
                };
            }
            Self::P256(k) => k.sign_sha256_der(msg),
            Self::P384(k) => k.sign_sha384_der(msg),
        };
        let Some(src) = sig.get(..len) else { return 0 };
        match copy_prefix(out, src) {
            Ok(bytes) => bytes.len(),
            Err(_) => 0,
        }
    }
}

impl fmt::Debug for ServerSigningKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Ed25519(_) => f.write_str("ServerSigningKey::Ed25519([REDACTED])"),
            Self::P256(_) => f.write_str("ServerSigningKey::P256([REDACTED])"),
            Self::P384(_) => f.write_str("ServerSigningKey::P384([REDACTED])"),
        }
    }
}

/// Caller-supplied deterministic entropy for a single TLS 1.3 server handshake (no ambient RNG).
///
/// Redacts itself in `Debug` and zeroizes all bytes on `Drop`.
pub struct ServerEntropy {
    pub(crate) server_random: [u8; 32],
    pub(crate) x25519_sk: [u8; 32],
    pub(crate) hybrid_x25519_sk: [u8; 32],
    pub(crate) mlkem_m: [u8; 32],
    pub(crate) p256_seed: [u8; 32],
    pub(crate) p384_seed: [u8; 48],
    pub(crate) ticket_nonce: [u8; 8],
    pub(crate) ticket_aead_nonce: [u8; 12],
    pub(crate) ticket_age_add: u32,
}

impl ServerEntropy {
    /// Deterministically expand a 64-byte CSPRNG seed into domain-separated server handshake entropy.
    #[must_use]
    pub fn from_seed(mut seed: [u8; 64]) -> Self {
        let derive32 = |domain: &[u8]| -> [u8; 32] {
            let mut h = blaze_sha256::Sha256::new();
            h.update(b"blaze-tls-server-entropy-v1:");
            h.update(domain);
            h.update(&seed);
            h.finish()
        };
        let p384_a = ZeroizeArray(derive32(b"p384-a"));
        let p384_b = ZeroizeArray(derive32(b"p384-b"));
        let tick = ZeroizeArray(derive32(b"ticket"));
        let [
            n0, n1, n2, n3, n4, n5, n6, n7, a, b, c, d,
            t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, ..
        ] = tick.0;
        let mut entropy = Self {
            server_random: derive32(b"server-random"),
            x25519_sk: derive32(b"x25519-sk"),
            hybrid_x25519_sk: derive32(b"hybrid-x25519-sk"),
            mlkem_m: derive32(b"mlkem-m"),
            p256_seed: derive32(b"p256-sk"),
            p384_seed: [0u8; 48],
            ticket_nonce: [n0, n1, n2, n3, n4, n5, n6, n7],
            ticket_aead_nonce: [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11],
            ticket_age_add: u32::from_be_bytes([a, b, c, d]),
        };
        zeroize_bytes(&mut seed);
        let seed_bytes = p384_a.0.iter().chain(p384_b.0.iter());
        for (dst, src) in entropy.p384_seed.iter_mut().zip(seed_bytes) {
            *dst = *src;
        }
        entropy
    }
}

impl fmt::Debug for ServerEntropy {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("ServerEntropy([REDACTED])")
    }
}

impl Drop for ServerEntropy {
    fn drop(&mut self) {
        zeroize_bytes(&mut self.server_random);
        zeroize_bytes(&mut self.x25519_sk);
        zeroize_bytes(&mut self.hybrid_x25519_sk);
        zeroize_bytes(&mut self.mlkem_m);
        zeroize_bytes(&mut self.p256_seed);
        zeroize_bytes(&mut self.p384_seed);
        zeroize_bytes(&mut self.ticket_nonce);
        zeroize_bytes(&mut self.ticket_aead_nonce);
        self.ticket_age_add = 0;
    }
}

/// Configuration for a TLS 1.3 server connection (validated leaf certificate + PKCS#8 private key).
///
/// Zeroizes private key and ticket encryption key bytes on `Drop`.
pub struct TlsServerConfig {
    cert_der: [u8; MAX_SERVER_CERT_LEN],
    cert_len: usize,
    key_pkcs8: [u8; MAX_SERVER_KEY_LEN],
    key_len: usize,
    /// Post-quantum / classical key-exchange and cipher-suite policy.
    pub policy: TlsPolicy,
    /// ALPN protocols supported by this server (empty = ignore client ALPN).
    pub alpn: AlpnList,
    /// Maximum plaintext bytes per TLS record (clamped to `64..=16384`).
    pub max_record_size: usize,
    /// Ephemeral symmetric key for sealing/opening stateless TLS 1.3 resumption tickets (QUIC 0-RTT).
    pub ticket_key: [u8; 32],
    /// Whether the server accepts 0-RTT early data on valid tickets (QUIC).
    pub accept_early_data: bool,
}

impl TlsServerConfig {
    /// Validate `cert_der` and `key_pkcs8_der` (checking ASN.1 DER structure and public/private key
    /// match) and construct a server config with `HybridPostQuantumPreferred` policy.
    pub fn new(cert_der: &[u8], key_pkcs8_der: &[u8]) -> Result<Self, TlsError> {
        if cert_der.is_empty() || cert_der.len() > MAX_SERVER_CERT_LEN {
            return Err(HandshakeError::MalformedMessage("server certificate length").into());
        }
        if key_pkcs8_der.is_empty() || key_pkcs8_der.len() > MAX_SERVER_KEY_LEN {
            return Err(HandshakeError::MalformedMessage("server private key length").into());
        }
        let parsed = parse_certificate(cert_der)?;
        let signing_key = ServerSigningKey::from_pkcs8_der(key_pkcs8_der)?;
        if !signing_key.matches_public_key(parsed.public_key) {
            return Err(
                HandshakeError::MalformedMessage("server private key does not match certificate")
                    .into(),
            );
        }

        let mut cert_buf = [0u8; MAX_SERVER_CERT_LEN];
        copy_prefix(&mut cert_buf, cert_der)?;
        let mut key_buf = ZeroizeArray([0u8; MAX_SERVER_KEY_LEN]);
        copy_prefix(&mut key_buf.0, key_pkcs8_der)?;

        Ok(Self {
            cert_der: cert_buf,
            cert_len: cert_der.len(),
            key_pkcs8: key_buf.0,
            key_len: key_pkcs8_der.len(),
            policy: TlsPolicy::HybridPostQuantumPreferred,
            alpn: AlpnList::empty(),
            max_record_size: MAX_PLAINTEXT_LEN,
            ticket_key: [0u8; 32],
            accept_early_data: false,
        })
    }

    /// Clone this server configuration (redacted and zeroized on drop).
    #[must_use]
    pub fn clone_config(&self) -> Self {
        Self {
            cert_der: self.cert_der,
            cert_len: self.cert_len,
            key_pkcs8: self.key_pkcs8,
            key_len: self.key_len,
            policy: self.policy,
            alpn: self.alpn.clone(),
            max_record_size: self.max_record_size,
            ticket_key: self.ticket_key,
            accept_early_data: self.accept_early_data,
        }
    }

    /// Borrow the validated leaf certificate DER bytes. An invalid internal length
    /// yields an empty slice, which the certificate serializer rejects.
    #[inline]
    #[must_use]
    pub fn cert_der(&self) -> &[u8] {
        self.cert_der.get(..self.cert_len).unwrap_or_default()
    }

    /// Reconstruct the validated [`ServerSigningKey`].
    pub(crate) fn signing_key(&self) -> Result<ServerSigningKey, HandshakeError> {
        let der = self.key_pkcs8.get(..self.key_len).ok_or(HandshakeError::BufferTooSmall)?;
        ServerSigningKey::from_pkcs8_der(der)
    }

    /// Effective clamped record plaintext limit (`64..=16384`).
    #[inline]
    #[must_use]
    pub const fn effective_max_record_size(&self) -> usize {
        if self.max_record_size < 64 {
            64
        } else if self.max_record_size > MAX_PLAINTEXT_LEN {
            MAX_PLAINTEXT_LEN
        } else {
            self.max_record_size
        }
    }
}

impl fmt::Debug for TlsServerConfig {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("TlsServerConfig")
            .field("cert_len", &self.cert_len)
            .field("policy", &self.policy)
            .field("alpn", &self.alpn)
            .field("accept_early_data", &self.accept_early_data)
            .finish_non_exhaustive()
    }
}

impl Drop for TlsServerConfig {
    fn drop(&mut self) {
        zeroize_bytes(&mut self.key_pkcs8);
        zeroize_bytes(&mut self.ticket_key);
        self.key_len = 0;
    }
}

// ---------------------------------------------------------------------------
// Reusable RFC 8446 Server Handshake Helpers (shared with QuicTlsServer)
// ---------------------------------------------------------------------------

/// Parsed `ClientHello` fields needed by both TLS record server and QUIC TLS server.
pub(crate) struct ParsedClientHello<'a> {
    pub(crate) legacy_session_id: &'a [u8],
    pub(crate) suite: CipherSuite,
    pub(crate) offered_suites: [Option<CipherSuite>; 4],
    pub(crate) group: NamedGroup,
    // Only expose key material for a share covered by supported_groups.
    peer_key_share: Option<&'a [u8]>,
    pub(crate) has_signature_algorithms: bool,
    offered_sig_schemes: u8,
    pub(crate) negotiated_alpn: Option<&'a [u8]>,
    pub(crate) sni: Option<&'a str>,
    pub(crate) quic_transport_params: Option<&'a [u8]>,
    pub(crate) has_early_data: bool,
    pub(crate) psk_identity: Option<&'a [u8]>,
    pub(crate) psk_obfuscated_age: Option<u32>,
    pub(crate) psk_binder: Option<&'a [u8]>,
    /// Byte offset inside `raw_msg` where the `binders` vector begins (for truncated transcript hash).
    pub(crate) psk_binders_offset: Option<usize>,
}

const fn signature_scheme_bit(scheme: SignatureScheme) -> u8 {
    match scheme {
        SignatureScheme::EcdsaSecp256r1Sha256 => 1,
        SignatureScheme::EcdsaSecp384r1Sha384 => 1 << 1,
        SignatureScheme::RsaPssRsaeSha256 => 1 << 2,
        SignatureScheme::RsaPssRsaeSha384 => 1 << 3,
        SignatureScheme::RsaPssRsaeSha512 => 1 << 4,
        SignatureScheme::Ed25519 => 1 << 5,
    }
}

impl ParsedClientHello<'_> {
    pub(crate) fn offered_suite(&self, wanted: CipherSuite) -> bool {
        self.offered_suites.iter().any(|s| *s == Some(wanted))
    }

    pub(crate) fn offered_signature_scheme(&self, scheme: SignatureScheme) -> bool {
        self.offered_sig_schemes & signature_scheme_bit(scheme) != 0
    }
}

pub(crate) fn server_suites_for_policy(policy: TlsPolicy) -> &'static [CipherSuite] {
    match policy {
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

pub(crate) fn server_groups_for_policy(policy: TlsPolicy) -> &'static [NamedGroup] {
    match policy {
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

/// Parse a complete `ClientHello` handshake message (`raw_msg = 0x01 || len24 || body`)
/// and negotiate cipher suite, key-exchange group, and ALPN according to `policy` and `server_alpn`.
pub(crate) fn parse_client_hello<'a>(
    raw_msg: &'a [u8],
    policy: TlsPolicy,
    server_alpn: &AlpnList,
) -> Result<ParsedClientHello<'a>, TlsError> {
    let [HT_CLIENT_HELLO, _, _, _, body @ ..] = raw_msg else {
        return Err(HandshakeError::UnexpectedMessage {
            expected: "ClientHello",
            got: raw_msg.first().copied().unwrap_or(0),
        }
        .into());
    };
    let mut r = Reader::new(body);
    let legacy_version = r.read_u16("ClientHello.legacy_version")?;
    if legacy_version != LEGACY_VERSION_TLS12 {
        return Err(HandshakeError::UnsupportedVersion(legacy_version).into());
    }
    let _client_random = r.read_exact(32, "ClientHello.random")?;
    let legacy_session_id = r.read_vec_u8("ClientHello.legacy_session_id")?;
    if legacy_session_id.len() > 32 {
        return Err(HandshakeError::MalformedMessage("ClientHello session_id > 32").into());
    }
    let cs_bytes = r.read_vec_u16("ClientHello.cipher_suites")?;
    if cs_bytes.is_empty() || cs_bytes.len() % 2 != 0 {
        return Err(HandshakeError::MalformedMessage("ClientHello cipher_suites").into());
    }
    let comp_bytes = r.read_vec_u8("ClientHello.compression_methods")?;
    // RFC 8446 §4.1.2: TLS 1.3 ClientHello MUST offer exactly [0x00] (null compression).
    if comp_bytes != [0] {
        return Err(HandshakeError::MalformedMessage("ClientHello compression").into());
    }
    let exts_bytes = r.read_vec_u16("ClientHello.extensions")?;
    r.expect_empty("ClientHello trailing bytes")?;

    // Collect offered supported cipher suites & select highest-priority allowed by server policy.
    let mut offered_suites: [Option<CipherSuite>; 4] = [None; 4];
    {
        let mut csr = Reader::new(cs_bytes);
        while !csr.is_empty() {
            let code = csr.read_u16("cipher_suite")?;
            if let Some(cs) = CipherSuite::from_wire(code) {
                if !offered_suites.contains(&Some(cs)) {
                    let slot = offered_suites
                        .iter_mut()
                        .find(|entry| entry.is_none())
                        .ok_or(HandshakeError::BufferTooSmall)?;
                    *slot = Some(cs);
                }
            }
        }
    }
    let mut chosen_suite: Option<CipherSuite> = None;
    for &wanted in server_suites_for_policy(policy) {
        if offered_suites.contains(&Some(wanted)) {
            chosen_suite = Some(wanted);
            break;
        }
    }
    let suite = chosen_suite.ok_or(HandshakeError::UnsupportedCipherSuite(0))?;

    // Parse ClientHello extensions (rejecting duplicates per RFC 8446 §4.2).
    let mut seen_exts = SeenExtensions::new();
    let mut supports_tls13 = false;
    let mut supported_groups = None;
    let mut shares = None;
    let mut has_signature_algorithms = false;
    let mut offered_sig_schemes = 0u8;
    let mut negotiated_alpn: Option<&'a [u8]> = None;
    let mut sni: Option<&'a str> = None;
    let mut quic_transport_params: Option<&'a [u8]> = None;
    let mut has_early_data = false;
    let mut has_psk_dhe_ke = false;
    let mut psk_identity: Option<&'a [u8]> = None;
    let mut psk_obfuscated_age: Option<u32> = None;
    let mut psk_binder: Option<&'a [u8]> = None;
    let mut psk_binders_offset: Option<usize> = None;

    let mut extensions = Reader::new(exts_bytes);
    while !extensions.is_empty() {
        let ext_type = extensions.read_u16("ClientHello extension header")?;
        let ext_len = extensions.read_u16("ClientHello extension header")?;
        seen_exts.insert(ext_type, "too many ClientHello extensions")?;
        let ext_data =
            extensions.read_exact(usize::from(ext_len), "ClientHello extension truncated")?;

        match ext_type {
            EXT_SUPPORTED_VERSIONS => {
                let mut vr = Reader::new(ext_data);
                let vlist = vr.read_vec_u8("supported_versions")?;
                vr.expect_empty("supported_versions trailing")?;
                if vlist.is_empty() || vlist.len() % 2 != 0 {
                    return Err(HandshakeError::MalformedMessage("supported_versions len").into());
                }
                let mut lr = Reader::new(vlist);
                while !lr.is_empty() {
                    if lr.read_u16("version")? == TLS_VERSION_13 {
                        supports_tls13 = true;
                    }
                }
            }
            EXT_SIGNATURE_ALGORITHMS => {
                let mut sr = Reader::new(ext_data);
                let slist = sr.read_vec_u16("signature_algorithms")?;
                sr.expect_empty("signature_algorithms trailing")?;
                if slist.is_empty() || slist.len() % 2 != 0 {
                    return Err(
                        HandshakeError::MalformedMessage("signature_algorithms len").into()
                    );
                }
                has_signature_algorithms = true;
                let mut lr = Reader::new(slist);
                while !lr.is_empty() {
                    let scheme = lr.read_u16("signature_scheme")?;
                    if let Some(scheme) = SignatureScheme::from_wire_tls13(scheme) {
                        offered_sig_schemes |= signature_scheme_bit(scheme);
                    }
                }
            }
            EXT_KEY_SHARE => {
                let mut kr = Reader::new(ext_data);
                let list = kr.read_vec_u16("client_shares")?;
                kr.expect_empty("key_share trailing")?;
                shares = Some(list);
            }
            EXT_SUPPORTED_GROUPS => {
                let mut gr = Reader::new(ext_data);
                let list = gr.read_vec_u16("supported_groups")?;
                gr.expect_empty("supported_groups trailing")?;
                if list.is_empty() || list.len() % 2 != 0 {
                    return Err(HandshakeError::MalformedMessage("supported_groups len").into());
                }
                supported_groups = Some(list);
            }
            EXT_ALPN => {
                let mut ar = Reader::new(ext_data);
                let list = ar.read_vec_u16("ALPN list")?;
                ar.expect_empty("ALPN trailing")?;
                // Validate the entire list, even after a match or when TLS ALPN is disabled.
                if list.is_empty() {
                    return Err(HandshakeError::MalformedMessage("empty ALPN list").into());
                }
                let mut entries = Reader::new(list);
                let mut rank = server_alpn.len();
                while !entries.is_empty() {
                    let offered = entries.read_vec_u8("ALPN entry")?;
                    if offered.is_empty() {
                        return Err(HandshakeError::MalformedMessage("empty ALPN entry").into());
                    }
                    if let Some(idx) = (0..rank).find(|&i| server_alpn.get(i) == Some(offered)) {
                        negotiated_alpn = Some(offered);
                        rank = idx;
                    }
                }
            }
            EXT_SERVER_NAME => {
                let mut sr = Reader::new(ext_data);
                let list = sr.read_vec_u16("SNI list")?;
                sr.expect_empty("SNI trailing")?;
                let mut lr = Reader::new(list);
                while !lr.is_empty() {
                    let kind = lr.read_u8("SNI name_type")?;
                    let name = lr.read_vec_u16("SNI host_name")?;
                    if kind == 0 {
                        if let Ok(s) = core::str::from_utf8(name) {
                            sni = Some(s);
                        }
                    }
                }
            }
            EXT_QUIC_TRANSPORT_PARAMETERS => {
                quic_transport_params = Some(ext_data);
            }
            EXT_EARLY_DATA => {
                if !ext_data.is_empty() {
                    return Err(HandshakeError::MalformedMessage("ClientHello early_data").into());
                }
                has_early_data = true;
            }
            EXT_PSK_KEY_EXCHANGE_MODES => {
                let mut pr = Reader::new(ext_data);
                let modes = pr.read_vec_u8("psk_key_exchange_modes")?;
                pr.expect_empty("psk_key_exchange_modes trailing")?;
                if modes.is_empty() {
                    return Err(HandshakeError::MalformedMessage("empty psk_key_exchange_modes").into());
                }
                if modes.contains(&1) {
                    has_psk_dhe_ke = true;
                }
            }
            EXT_PRE_SHARED_KEY => {
                // RFC 8446 §4.2.11: pre_shared_key MUST be the last extension in ClientHello.
                if !extensions.is_empty() {
                    return Err(HandshakeError::MalformedMessage(
                        "pre_shared_key is not last extension",
                    )
                    .into());
                }
                let mut pr = Reader::new(ext_data);
                let identities = pr.read_vec_u16("psk identities")?;
                let binders = pr.read_vec_u16("psk binders")?;
                pr.expect_empty("psk trailing")?;
                // The final vector ends at the end of ClientHello. Include its u16 prefix.
                let binders_abs = raw_msg
                    .len()
                    .checked_sub(binders.len())
                    .and_then(|end| end.checked_sub(2))
                    .ok_or(HandshakeError::MalformedMessage("psk binders offset"))?;

                // Validate full identities and binders vectors and matching entry count (RFC 8446 §4.2.11).
                let mut ir = Reader::new(identities);
                let mut id_count = 0usize;
                let mut first_id: Option<&'a [u8]> = None;
                let mut first_obf_age: Option<u32> = None;
                while !ir.is_empty() {
                    let id = ir.read_vec_u16("psk identity")?;
                    let obf_age = ir.read_u32("psk obfuscated_ticket_age")?;
                    if id.is_empty() {
                        return Err(HandshakeError::MalformedMessage("empty psk identity").into());
                    }
                    if id_count == 0 {
                        first_id = Some(id);
                        first_obf_age = Some(obf_age);
                    }
                    id_count = id_count
                        .checked_add(1)
                        .ok_or(HandshakeError::MalformedMessage("psk entry count"))?;
                }
                let mut br = Reader::new(binders);
                let mut binder_count = 0usize;
                let mut first_binder: Option<&'a [u8]> = None;
                while !br.is_empty() {
                    let b = br.read_vec_u8("psk binder")?;
                    if b.len() < 32 {
                        return Err(HandshakeError::MalformedMessage("short psk binder").into());
                    }
                    if binder_count == 0 {
                        first_binder = Some(b);
                    }
                    binder_count = binder_count
                        .checked_add(1)
                        .ok_or(HandshakeError::MalformedMessage("psk entry count"))?;
                }
                if id_count == 0 || id_count != binder_count {
                    return Err(
                        HandshakeError::MalformedMessage("psk identity/binder count mismatch")
                            .into(),
                    );
                }
                if has_psk_dhe_ke {
                    psk_identity = first_id;
                    psk_obfuscated_age = first_obf_age;
                    psk_binder = first_binder;
                    psk_binders_offset = Some(binders_abs);
                }
            }
            _unknown_extension => {
                // Ignore unknown ClientHello extensions per RFC 8446 §4.2.
            }
        }
    }

    if !supports_tls13 {
        return Err(HandshakeError::UnsupportedVersion(0x0303).into());
    }
    if seen_exts.contains(EXT_PRE_SHARED_KEY) {
        if !seen_exts.contains(EXT_PSK_KEY_EXCHANGE_MODES) {
            return Err(HandshakeError::MissingExtension(EXT_PSK_KEY_EXCHANGE_MODES).into());
        }
    } else if has_early_data {
        return Err(HandshakeError::MissingExtension(EXT_PRE_SHARED_KEY).into());
    }

    if !server_alpn.is_empty() && negotiated_alpn.is_none() {
        return Err(TlsError::AlertReceived {
            level: 2,
            description: AlertDescription::NoApplicationProtocol,
        });
    }

    // Process shares after both extensions have been read, in either wire order.
    let groups = server_groups_for_policy(policy);
    let mut advertised = supported_groups.map(|list| list.chunks_exact(2));
    let mut chosen_group = None;
    let mut best_rank = groups.len();
    // Track all 16-bit group codes, including unknown ones, in one linear pass.
    let mut seen_groups = [0u8; 65536 / 8];
    let mut lr = Reader::new(shares.ok_or(HandshakeError::MissingExtension(EXT_KEY_SHARE))?);
    while !lr.is_empty() {
        let gcode = lr.read_u16("key_share group")?;
        let share = lr.read_vec_u16("key_share bytes")?;
        if share.is_empty() {
            return Err(HandshakeError::InvalidKeyShare.into());
        }
        let byte = gcode.checked_div(8).ok_or(HandshakeError::InvalidKeyShare)?;
        let slot = seen_groups
            .get_mut(usize::from(byte))
            .ok_or(HandshakeError::InvalidKeyShare)?;
        let bit = 1u8
            .checked_shl(u32::from(gcode % 8))
            .ok_or(HandshakeError::InvalidKeyShare)?;
        if *slot & bit != 0 {
            return Err(HandshakeError::MalformedMessage("duplicate key_share group").into());
        }
        *slot |= bit;
        // RFC 8446 §4.2.8: shares form an ordered subset, including unknown codes.
        if let Some(ref mut remaining) = advertised {
            if !remaining.any(|code| code == gcode.to_be_bytes()) {
                return Err(HandshakeError::InvalidKeyShare.into());
            }
        }
        if let Some(g) = NamedGroup::from_wire(gcode) {
            let mut preferred = groups.iter().take(best_rank);
            if let Some(rank) = preferred.position(|&wanted| wanted == g) {
                chosen_group = Some((g, share));
                best_rank = rank;
            }
        }
    }
    let (group, peer_key_share) = chosen_group.ok_or(HandshakeError::UnsupportedGroup(0))?;

    Ok(ParsedClientHello {
        legacy_session_id,
        suite,
        offered_suites,
        group,
        peer_key_share: supported_groups.map(|_| peer_key_share),
        offered_sig_schemes,
        has_signature_algorithms,
        negotiated_alpn,
        sni,
        quic_transport_params,
        has_early_data,
        psk_identity,
        psk_obfuscated_age,
        psk_binder,
        psk_binders_offset,
    })
}

/// Complete server-side ECDHE / PQ-hybrid key agreement against the advertised peer share, writing the
/// server's wire key share into `share_out` and the shared secret into `secret_out`.
///
/// Returns `(server_share_len, shared_secret_len)`.
pub(crate) fn server_key_agreement(
    parsed: &ParsedClientHello<'_>,
    entropy: &ServerEntropy,
    share_out: &mut [u8; MAX_SERVER_SHARE_LEN],
    secret_out: &mut [u8; 64],
) -> Result<(usize, usize), HandshakeError> {
    let peer_share = parsed.peer_key_share.ok_or(HandshakeError::MissingExtension(EXT_SUPPORTED_GROUPS))?;
    match parsed.group {
        NamedGroup::X25519 => {
            let client_pk: [u8; 32] =
                peer_share.try_into().map_err(|_| HandshakeError::InvalidKeyShare)?;
            let server_pk = x25519_public_key(entropy.x25519_sk);
            let ss = ZeroizeArray(
                x25519_checked(entropy.x25519_sk, client_pk)
                    .map_err(|_| HandshakeError::InvalidKeyShare)?,
            );
            copy_prefix(share_out, &server_pk)?;
            copy_prefix(secret_out, &ss.0)?;
            Ok((server_pk.len(), ss.0.len()))
        }
        NamedGroup::Secp256r1 => {
            let sk = ZeroizeArray(p256_scalar_from_random(entropy.p256_seed));
            let server_pk = p256_public_key(&sk.0).map_err(|_| HandshakeError::InvalidKeyShare)?;
            let ss = ZeroizeArray(
                p256_ecdh(&sk.0, peer_share).map_err(|_| HandshakeError::InvalidKeyShare)?,
            );
            copy_prefix(share_out, &server_pk)?;
            copy_prefix(secret_out, &ss.0)?;
            Ok((server_pk.len(), ss.0.len()))
        }
        NamedGroup::Secp384r1 => {
            let sk = ZeroizeArray(p384_scalar_from_random(entropy.p384_seed));
            let server_pk = p384_public_key(&sk.0).map_err(|_| HandshakeError::InvalidKeyShare)?;
            let ss = ZeroizeArray(
                p384_ecdh(&sk.0, peer_share).map_err(|_| HandshakeError::InvalidKeyShare)?,
            );
            copy_prefix(share_out, &server_pk)?;
            copy_prefix(secret_out, &ss.0)?;
            Ok((server_pk.len(), ss.0.len()))
        }
        NamedGroup::X25519MlKem768 => {
            if peer_share.len() != MLKEM768_EK_LEN + 32 {
                return Err(HandshakeError::InvalidKeyShare);
            }
            let ek_bytes = peer_share.get(..MLKEM768_EK_LEN).ok_or(HandshakeError::InvalidKeyShare)?;
            let x_bytes = peer_share.get(MLKEM768_EK_LEN..).ok_or(HandshakeError::InvalidKeyShare)?;
            let ek = MlKem768EncapKey::from_bytes(ek_bytes)
                .map_err(|_| HandshakeError::InvalidKeyShare)?;
            let client_x: [u8; 32] =
                x_bytes.try_into().map_err(|_| HandshakeError::InvalidKeyShare)?;

            let (ct, ml_ss) = ek.encapsulate(entropy.mlkem_m);
            let server_x_pk = x25519_public_key(entropy.hybrid_x25519_sk);
            let x_ss = ZeroizeArray(
                x25519_checked(entropy.hybrid_x25519_sk, client_x)
                    .map_err(|_| HandshakeError::InvalidKeyShare)?,
            );

            // draft-ietf-tls-ecdhe-mlkem: server share = ct (1088) || x25519_pk (32)
            let mut share = Writer::new(share_out);
            share.push_slice(ct.as_bytes())?;
            share.push_slice(&server_x_pk)?;
            // shared_secret = mlkem768_ss (32) || x25519_ss (32)
            let mut secret = Writer::new(secret_out);
            secret.push_slice(ml_ss.as_bytes())?;
            secret.push_slice(&x_ss.0)?;
            Ok((share.written().len(), secret.written().len()))
        }
    }
}

/// Serialize a TLS 1.3 `ServerHello` handshake message into `out`.
pub(crate) fn build_server_hello(
    server_random: &[u8; 32],
    legacy_session_id: &[u8],
    suite: CipherSuite,
    group: NamedGroup,
    server_share: &[u8],
    selected_psk: Option<u16>,
    out: &mut [u8],
) -> Result<usize, HandshakeError> {
    let mut w = Writer::new(out);
    w.push_u8(HT_SERVER_HELLO)?;
    let body_at = w.reserve_u24()?;

    w.push_u16(LEGACY_VERSION_TLS12)?;
    w.push_slice(server_random)?;
    let sid_len = u8::try_from(legacy_session_id.len()).map_err(|_| HandshakeError::BufferTooSmall)?;
    w.push_u8(sid_len)?;
    w.push_slice(legacy_session_id)?;
    w.push_u16(suite.wire_code())?;
    w.push_u8(0)?; // legacy_compression_method

    let exts_at = w.reserve_u16()?;

    // supported_versions = 0x0304
    w.push_u16(EXT_SUPPORTED_VERSIONS)?;
    w.push_u16(2)?;
    w.push_u16(TLS_VERSION_13)?;

    // key_share = (group, server_share)
    w.push_u16(EXT_KEY_SHARE)?;
    let ks_at = w.reserve_u16()?;
    w.push_u16(group.wire_code())?;
    let share_len = u16::try_from(server_share.len()).map_err(|_| HandshakeError::BufferTooSmall)?;
    w.push_u16(share_len)?;
    w.push_slice(server_share)?;
    w.patch_u16(ks_at)?;

    // Optional pre_shared_key (selected_identity)
    if let Some(id_idx) = selected_psk {
        w.push_u16(EXT_PRE_SHARED_KEY)?;
        w.push_u16(2)?;
        w.push_u16(id_idx)?;
    }

    w.patch_u16(exts_at)?;
    w.patch_u24(body_at)?;
    Ok(w.written().len())
}

/// Serialize a TLS 1.3 `EncryptedExtensions` handshake message into `out`.
pub(crate) fn build_encrypted_extensions(
    alpn: Option<&[u8]>,
    quic_transport_params: Option<&[u8]>,
    early_data_accepted: bool,
    out: &mut [u8],
) -> Result<usize, HandshakeError> {
    let mut w = Writer::new(out);
    w.push_u8(HT_ENCRYPTED_EXTENSIONS)?;
    let body_at = w.reserve_u24()?;
    let exts_at = w.reserve_u16()?;

    if let Some(proto) = alpn {
        w.push_u16(EXT_ALPN)?;
        let ext_at = w.reserve_u16()?;
        let list_at = w.reserve_u16()?;
        let plen = u8::try_from(proto.len()).map_err(|_| HandshakeError::BufferTooSmall)?;
        w.push_u8(plen)?;
        w.push_slice(proto)?;
        w.patch_u16(list_at)?;
        w.patch_u16(ext_at)?;
    }

    if early_data_accepted {
        w.push_u16(EXT_EARLY_DATA)?;
        w.push_u16(0)?;
    }

    if let Some(tp) = quic_transport_params {
        w.push_u16(EXT_QUIC_TRANSPORT_PARAMETERS)?;
        let tp_len = u16::try_from(tp.len()).map_err(|_| HandshakeError::BufferTooSmall)?;
        w.push_u16(tp_len)?;
        w.push_slice(tp)?;
    }

    w.patch_u16(exts_at)?;
    w.patch_u24(body_at)?;
    Ok(w.written().len())
}

/// Serialize a TLS 1.3 `Certificate` handshake message containing a single leaf DER certificate.
pub(crate) fn build_certificate_msg(cert_der: &[u8], out: &mut [u8]) -> Result<usize, HandshakeError> {
    if cert_der.is_empty() {
        return Err(HandshakeError::EmptyCertificateChain);
    }
    let mut w = Writer::new(out);
    w.push_u8(HT_CERTIFICATE)?;
    let body_at = w.reserve_u24()?;
    w.push_u8(0)?; // empty certificate_request_context
    let list_at = w.reserve_u24()?;
    w.push_u24(cert_der.len())?;
    w.push_slice(cert_der)?;
    w.push_u16(0)?; // empty CertificateEntry.extensions
    w.patch_u24(list_at)?;
    w.patch_u24(body_at)?;
    Ok(w.written().len())
}

/// Serialize a TLS 1.3 `CertificateVerify` handshake message signed over `transcript_hash`.
pub(crate) fn build_certificate_verify_msg(
    key: &ServerSigningKey,
    transcript_hash: &Digest,
    out: &mut [u8],
) -> Result<usize, HandshakeError> {
    let mut sig_buf = [0u8; MAX_CERT_VERIFY_SIG_LEN];
    let sig_len = key.sign_certificate_verify(transcript_hash, &mut sig_buf);
    if sig_len == 0 {
        return Err(HandshakeError::InvalidCertificateVerify);
    }

    let mut w = Writer::new(out);
    w.push_u8(HT_CERTIFICATE_VERIFY)?;
    let body_at = w.reserve_u24()?;
    w.push_u16(key.scheme().wire_code())?;
    let slen = u16::try_from(sig_len).map_err(|_| HandshakeError::BufferTooSmall)?;
    w.push_u16(slen)?;
    w.push_slice(sig_buf.get(..sig_len).ok_or(HandshakeError::InvalidCertificateVerify)?)?;
    w.patch_u24(body_at)?;
    Ok(w.written().len())
}

/// Serialize a TLS 1.3 `Finished` handshake message.
pub(crate) fn build_finished_msg(verify_data: &Digest, out: &mut [u8]) -> Result<usize, HandshakeError> {
    let mut w = Writer::new(out);
    w.push_u8(HT_FINISHED)?;
    w.push_u24(verify_data.len())?;
    w.push_slice(verify_data.as_bytes())?;
    Ok(w.written().len())
}

// ---------------------------------------------------------------------------
// Sans-IO RFC 8446 TLS 1.3 Record Server (`TlsServerConnection`)
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum ServerPhase {
    ExpectClientHello,
    ExpectClientFinished,
    Connected,
}

/// Sans-IO TLS 1.3 server connection (RFC 8446), mirroring [`crate::TlsClientConnection`].
pub struct TlsServerConnection {
    config: TlsServerConfig,
    entropy: Option<ServerEntropy>,
    phase: ServerPhase,
    transcript: TranscriptHash,
    negotiated_suite: Option<CipherSuite>,
    negotiated_group: Option<NamedGroup>,
    negotiated_alpn: [u8; MAX_ALPN_LEN],
    negotiated_alpn_len: usize,
    client_sni: [u8; 255],
    client_sni_len: usize,
    client_hs_secret: Option<SecretBytes>,
    client_app_secret: Option<SecretBytes>,
    server_app_secret: Option<SecretBytes>,
    send_cipher: Option<RecordCipher>,
    recv_cipher: Option<RecordCipher>,
    in_wire: ByteBuf<WIRE_BUF_CAP>,
    out_wire: ByteBuf<WIRE_BUF_CAP>,
    in_plain: ByteBuf<PLAIN_BUF_CAP>,
    early_plain: ByteBuf<EARLY_PLAIN_CAP>,
    hs_buf: ByteBuf<HS_REASSEMBLY_CAP>,
    peer_closed: bool,
    local_closed: bool,
    closed_or_failed: bool,
    ccs_received_count: u8,
}

impl TlsServerConnection {
    /// Create a fresh TLS 1.3 server connection waiting for `ClientHello`.
    #[must_use]
    pub fn new(config: &TlsServerConfig, entropy: ServerEntropy) -> Self {
        Self {
            config: config.clone_config(),
            entropy: Some(entropy),
            phase: ServerPhase::ExpectClientHello,
            transcript: TranscriptHash::new(),
            negotiated_suite: None,
            negotiated_group: None,
            negotiated_alpn: [0u8; MAX_ALPN_LEN],
            negotiated_alpn_len: 0,
            client_sni: [0u8; 255],
            client_sni_len: 0,
            client_hs_secret: None,
            client_app_secret: None,
            server_app_secret: None,
            send_cipher: None,
            recv_cipher: None,
            in_wire: ByteBuf::new(),
            out_wire: ByteBuf::new(),
            in_plain: ByteBuf::new(),
            early_plain: ByteBuf::new(),
            hs_buf: ByteBuf::new(),
            peer_closed: false,
            local_closed: false,
            closed_or_failed: false,
            ccs_received_count: 0,
        }
    }

    #[inline]
    #[must_use]
    pub const fn is_handshaking(&self) -> bool {
        !matches!(self.phase, ServerPhase::Connected)
    }

    #[inline]
    #[must_use]
    pub const fn is_connected(&self) -> bool {
        matches!(self.phase, ServerPhase::Connected) && !self.closed_or_failed
    }

    #[inline]
    #[must_use]
    pub const fn protocol_version(&self) -> Option<ProtocolVersion> {
        if self.negotiated_suite.is_some() { Some(ProtocolVersion::Tls13) } else { None }
    }

    #[inline]
    #[must_use]
    pub const fn negotiated_cipher_suite(&self) -> Option<CipherSuite> {
        self.negotiated_suite
    }

    #[inline]
    #[must_use]
    pub const fn negotiated_group(&self) -> Option<NamedGroup> {
        self.negotiated_group
    }

    #[inline]
    #[must_use]
    pub fn negotiated_alpn(&self) -> Option<&[u8]> {
        if self.negotiated_alpn_len == 0 {
            None
        } else {
            self.negotiated_alpn.get(..self.negotiated_alpn_len)
        }
    }

    /// Client SNI hostname offered in `ClientHello`, if present and valid UTF-8.
    #[inline]
    #[must_use]
    pub fn server_name(&self) -> Option<&str> {
        if self.client_sni_len == 0 {
            None
        } else {
            let name = self.client_sni.get(..self.client_sni_len)?;
            match core::str::from_utf8(name) {
                Ok(host) => Some(host),
                Err(_) => None,
            }
        }
    }

    #[inline]
    #[must_use]
    pub const fn wants_write(&self) -> bool {
        !self.out_wire.is_empty()
    }

    #[inline]
    #[must_use]
    pub fn pending_write_bytes(&self) -> &[u8] {
        self.out_wire.as_slice()
    }

    #[inline]
    pub fn consume_write_bytes(&mut self, n: usize) {
        self.out_wire.consume(n);
    }

    pub fn write_tls(&mut self, out: &mut [u8]) -> usize {
        self.out_wire.drain_into(out)
    }

    pub fn read_tls(&mut self, data: &[u8]) -> Result<usize, TlsError> {
        if self.closed_or_failed {
            return Err(TlsError::ConnectionClosed);
        }
        Ok(self.in_wire.push_slice(data))
    }

    pub fn read_plaintext(&mut self, out: &mut [u8]) -> usize {
        self.in_plain.drain_into(out)
    }

    #[inline]
    #[must_use]
    pub const fn plaintext_bytes_available(&self) -> usize {
        self.in_plain.len()
    }

    pub fn write_plaintext(&mut self, plain: &[u8]) -> Result<usize, TlsError> {
        if self.closed_or_failed || self.local_closed {
            return Err(TlsError::ConnectionClosed);
        }
        if plain.is_empty() {
            return Ok(0);
        }
        if self.is_handshaking() {
            return Ok(self.early_plain.push_slice(plain));
        }
        seal_plaintext_chunks(
            &mut self.send_cipher,
            &mut self.out_wire,
            self.config.effective_max_record_size(),
            plain,
        )
    }

    pub fn send_close_notify(&mut self) -> Result<(), TlsError> {
        if self.closed_or_failed || self.local_closed {
            return Ok(());
        }
        let alert_payload = [1u8, AlertDescription::CloseNotify.to_u8()];
        let max_rec = self.config.effective_max_record_size();
        if let Some(cipher) = self.send_cipher.as_mut() {
            let written = cipher.seal_record(
                ContentType::Alert,
                &alert_payload,
                max_rec,
                self.out_wire.spare_mut(),
            )?;
            self.out_wire.commit(written);
        } else {
            let written = write_plaintext_record(
                ContentType::Alert,
                LEGACY_VERSION_TLS12,
                &alert_payload,
                self.out_wire.spare_mut(),
            )?;
            self.out_wire.commit(written);
        }
        self.local_closed = true;
        self.early_plain.zeroize();
        Ok(())
    }

    pub fn process_new_packets(&mut self) -> Result<IoState, TlsError> {
        if self.closed_or_failed {
            return Err(TlsError::ConnectionClosed);
        }
        let max_rec = self.config.effective_max_record_size();

        while !self.peer_closed {
            let encrypted = self.recv_cipher.is_some();
            let (outer_ct, header, payload_len) =
                match inspect_record(self.in_wire.as_slice(), encrypted, max_rec) {
                    Ok(Some(v)) => v,
                    Ok(None) => break,
                    Err(e) => {
                        self.closed_or_failed = true;
                        return Err(e.into());
                    }
                };

            if encrypted
                && matches!(self.phase, ServerPhase::Connected)
                && outer_ct == ContentType::ApplicationData
                && self.in_plain.remaining_capacity() < payload_len
            {
                break;
            }

            let mut rec_buf = [0u8; MAX_CIPHERTEXT_LEN];
            let payload = self.in_wire.pop_record(payload_len, &mut rec_buf)?;
            let res = self.process_one_record(outer_ct, header, payload);
            zeroize_bytes(payload);
            if let Err(e) = res {
                self.closed_or_failed = true;
                return Err(e);
            }
        }

        if !self.is_handshaking() && !self.early_plain.is_empty() {
            let accepted = seal_plaintext_chunks(
                &mut self.send_cipher,
                &mut self.out_wire,
                max_rec,
                self.early_plain.as_slice(),
            )?;
            self.early_plain.consume(accepted);
        }

        Ok(IoState {
            plaintext_bytes_to_read: self.in_plain.len(),
            peer_has_closed: self.peer_closed,
            handshake_complete: matches!(self.phase, ServerPhase::Connected),
        })
    }

    fn process_one_record(
        &mut self,
        outer_ct: ContentType,
        header: [u8; RECORD_HEADER_LEN],
        payload: &mut [u8],
    ) -> Result<(), TlsError> {
        let max_rec = self.config.effective_max_record_size();
        if outer_ct != ContentType::ApplicationData {
            check_handshake_fragment(outer_ct, !self.hs_buf.is_empty())?;
        }
        match outer_ct {
            ContentType::ChangeCipherSpec => {
                if !matches!(self.phase, ServerPhase::ExpectClientFinished)
                    || payload != [0x01]
                    || self.ccs_received_count >= 4
                {
                    return Err(RecordError::InvalidChangeCipherSpec.into());
                }
                self.ccs_received_count = self.ccs_received_count
                    .checked_add(1)
                    .ok_or(RecordError::InvalidChangeCipherSpec)?;
                Ok(())
            }
            ContentType::Alert => {
                if self.recv_cipher.is_some() {
                    return Err(RecordError::UnexpectedPlaintextRecord(outer_ct.to_u8()).into());
                }
                self.handle_alert(payload)
            }
            ContentType::Handshake => {
                if self.recv_cipher.is_some() {
                    return Err(RecordError::UnexpectedPlaintextRecord(outer_ct.to_u8()).into());
                }
                self.handle_handshake_bytes(payload)
            }
            ContentType::ApplicationData => {
                let cipher = self
                    .recv_cipher
                    .as_mut()
                    .ok_or(RecordError::UnexpectedPlaintextRecord(outer_ct.to_u8()))?;
                let (inner_ct, plain_len) = cipher.open_record(header, payload, max_rec)?;
                let plain = payload.get(..plain_len).ok_or(TlsError::BufferFull)?;
                check_handshake_fragment(inner_ct, !self.hs_buf.is_empty())?;
                match inner_ct {
                    ContentType::ApplicationData => {
                        if !matches!(self.phase, ServerPhase::Connected) {
                            return Err(HandshakeError::UnexpectedMessage {
                                expected: "handshake record",
                                got: ContentType::ApplicationData.to_u8(),
                            }
                            .into());
                        }
                        if !self.in_plain.try_extend(plain) {
                            return Err(TlsError::BufferFull);
                        }
                        Ok(())
                    }
                    ContentType::Handshake => self.handle_handshake_bytes(plain),
                    ContentType::Alert => self.handle_alert(plain),
                    ContentType::ChangeCipherSpec => {
                        Err(RecordError::InvalidChangeCipherSpec.into())
                    }
                }
            }
        }
    }

    fn handle_alert(&mut self, payload: &[u8]) -> Result<(), TlsError> {
        let &[level, description] = payload else {
            return Err(HandshakeError::MalformedMessage("alert record").into());
        };
        let desc = AlertDescription::from_u8(description);
        if desc == AlertDescription::CloseNotify {
            self.peer_closed = true;
            return Ok(());
        }
        Err(TlsError::AlertReceived { level, description: desc })
    }

    fn handle_handshake_bytes(&mut self, chunk: &[u8]) -> Result<(), TlsError> {
        if chunk.is_empty() {
            return Err(HandshakeError::MalformedMessage("empty handshake record").into());
        }
        if !self.hs_buf.try_extend(chunk) {
            return Err(HandshakeError::MessageTooLarge {
                len: self.hs_buf.len().saturating_add(chunk.len()),
                max: HS_REASSEMBLY_CAP,
            }
            .into());
        }

        let mut scratch = [0u8; HS_REASSEMBLY_CAP];
        while let Some((kind, msg)) = self.hs_buf.pop_handshake(&mut scratch)? {
            let key_change = match self.phase {
                ServerPhase::ExpectClientHello => self.on_client_hello(msg)?,
                ServerPhase::ExpectClientFinished => self.on_client_finished(msg)?,
                ServerPhase::Connected => {
                    if kind != HT_KEY_UPDATE {
                        return Err(HandshakeError::UnexpectedMessage {
                            expected: "KeyUpdate",
                            got: kind,
                        }
                        .into());
                    }
                    self.on_key_update(msg)?
                }
            };
            if key_change && !self.hs_buf.is_empty() {
                return Err(HandshakeError::MalformedMessage(
                    "coalesced handshake bytes across key-change boundary",
                )
                .into());
            }
        }
        Ok(())
    }

    fn on_client_hello(&mut self, raw_ch: &[u8]) -> Result<bool, TlsError> {
        let parsed = parse_client_hello(raw_ch, self.config.policy, &self.config.alpn)?;
        if !parsed.has_signature_algorithms {
            return Err(HandshakeError::MissingExtension(EXT_SIGNATURE_ALGORITHMS).into());
        }
        let entropy = self
            .entropy
            .take()
            .ok_or(HandshakeError::MalformedMessage("missing server entropy"))?;
        let signing_key = self.config.signing_key()?;
        if !parsed.offered_signature_scheme(signing_key.scheme()) {
            return Err(HandshakeError::UnsupportedSignatureScheme(
                signing_key.scheme().wire_code(),
            )
            .into());
        }

        let mut server_share = [0u8; MAX_SERVER_SHARE_LEN];
        let mut shared_secret = ZeroizeArray([0u8; 64]);
        let (share_len, ss_len) = server_key_agreement(
            &parsed,
            &entropy,
            &mut server_share,
            &mut shared_secret.0,
        )?;

        if let Some(proto) = parsed.negotiated_alpn {
            self.negotiated_alpn_len = copy_prefix(&mut self.negotiated_alpn, proto)?.len();
        }
        if let Some(host) = parsed.sni {
            if host.len() > self.client_sni.len() {
                return Err(HandshakeError::MalformedMessage("SNI host_name too long").into());
            }
            self.client_sni_len = copy_prefix(&mut self.client_sni, host.as_bytes())?.len();
        }

        // Feed ClientHello to transcript.
        self.transcript.update(raw_ch);

        // Build ServerHello & emit plaintext record + middlebox CCS.
        let mut sh_buf = [0u8; MAX_SERVER_HELLO_LEN];
        let sh_len = build_server_hello(
            &entropy.server_random,
            parsed.legacy_session_id,
            parsed.suite,
            parsed.group,
            server_share.get(..share_len).ok_or(HandshakeError::InvalidKeyShare)?,
            None,
            &mut sh_buf,
        )?;
        let sh_msg = sh_buf.get(..sh_len).ok_or(HandshakeError::BufferTooSmall)?;
        self.transcript.update(sh_msg);

        let sh_rec = write_plaintext_record(
            ContentType::Handshake,
            LEGACY_VERSION_TLS12,
            sh_msg,
            self.out_wire.spare_mut(),
        )?;
        self.out_wire.commit(sh_rec);
        if !self.out_wire.try_extend(&MIDDLEBOX_CCS_RECORD) {
            return Err(TlsError::BufferFull);
        }

        // Derive handshake traffic keys.
        let alg = parsed.suite.hash_algorithm();
        let ch_to_sh = self.transcript.current_hash(alg);
        let mut ks = KeySchedule::new(alg);
        let secret = shared_secret.0.get(..ss_len).ok_or(HandshakeError::InvalidKeyShare)?;
        let (client_hs, server_hs) = ks.derive_handshake_traffic_secrets(secret, &ch_to_sh);
        drop(shared_secret);

        let mut hs_send = RecordCipher::from_traffic_secret(parsed.suite, &server_hs);
        let hs_recv = RecordCipher::from_traffic_secret(parsed.suite, &client_hs);
        let max_rec = self.config.effective_max_record_size();

        // EncryptedExtensions
        let mut ee_buf = [0u8; MAX_EE_MSG_LEN];
        let ee_len = build_encrypted_extensions(parsed.negotiated_alpn, None, false, &mut ee_buf)?;
        let ee_msg = ee_buf.get(..ee_len).ok_or(HandshakeError::BufferTooSmall)?;
        self.transcript.update(ee_msg);
        let ee_rec = hs_send.seal_record(
            ContentType::Handshake,
            ee_msg,
            max_rec,
            self.out_wire.spare_mut(),
        )?;
        self.out_wire.commit(ee_rec);

        // Certificate
        let mut cert_buf = [0u8; MAX_CERT_MSG_LEN];
        let cert_len = build_certificate_msg(self.config.cert_der(), &mut cert_buf)?;
        let cert_msg = cert_buf.get(..cert_len).ok_or(HandshakeError::BufferTooSmall)?;
        self.transcript.update(cert_msg);
        let cert_rec = hs_send.seal_record(
            ContentType::Handshake,
            cert_msg,
            max_rec,
            self.out_wire.spare_mut(),
        )?;
        self.out_wire.commit(cert_rec);

        // CertificateVerify
        let before_cv = self.transcript.current_hash(alg);
        let mut cv_buf = [0u8; MAX_CERT_VERIFY_SIG_LEN + 16];
        let cv_len = build_certificate_verify_msg(&signing_key, &before_cv, &mut cv_buf)?;
        let cv_msg = cv_buf.get(..cv_len).ok_or(HandshakeError::BufferTooSmall)?;
        self.transcript.update(cv_msg);
        let cv_rec = hs_send.seal_record(
            ContentType::Handshake,
            cv_msg,
            max_rec,
            self.out_wire.spare_mut(),
        )?;
        self.out_wire.commit(cv_rec);

        // Server Finished
        let before_sf = self.transcript.current_hash(alg);
        let sf_vd = compute_finished_verify_data(alg, &server_hs, &before_sf);
        let mut sf_buf = [0u8; 4 + 48];
        let sf_len = build_finished_msg(&sf_vd, &mut sf_buf)?;
        let sf_msg = sf_buf.get(..sf_len).ok_or(HandshakeError::BufferTooSmall)?;
        self.transcript.update(sf_msg);
        let sf_rec = hs_send.seal_record(
            ContentType::Handshake,
            sf_msg,
            max_rec,
            self.out_wire.spare_mut(),
        )?;
        self.out_wire.commit(sf_rec);

        // Derive application traffic secrets & switch server send cipher to application traffic.
        let ch_to_sf = self.transcript.current_hash(alg);
        let (client_app, server_app, _master_secret) =
            ks.derive_application_and_master_secrets(&ch_to_sf);

        self.send_cipher = Some(RecordCipher::from_traffic_secret(parsed.suite, &server_app));
        self.recv_cipher = Some(hs_recv);
        self.negotiated_suite = Some(parsed.suite);
        self.negotiated_group = Some(parsed.group);
        self.client_hs_secret = Some(client_hs);
        self.client_app_secret = Some(client_app);
        self.server_app_secret = Some(server_app);
        self.phase = ServerPhase::ExpectClientFinished;
        Ok(true)
    }

    fn on_client_finished(&mut self, raw_cf: &[u8]) -> Result<bool, TlsError> {
        let [HT_FINISHED, _, _, _, body @ ..] = raw_cf else {
            return Err(HandshakeError::UnexpectedMessage {
                expected: "Finished",
                got: raw_cf.first().copied().unwrap_or(0),
            }
            .into());
        };
        let suite = self
            .negotiated_suite
            .ok_or(HandshakeError::MalformedMessage("missing negotiated suite"))?;
        let alg = suite.hash_algorithm();
        let before_cf = self.transcript.current_hash(alg);
        let client_hs = self
            .client_hs_secret
            .take()
            .ok_or(HandshakeError::MalformedMessage("missing client_hs_secret"))?;
        if !verify_finished_mac(alg, &client_hs, &before_cf, body) {
            return Err(HandshakeError::InvalidFinishedMac.into());
        }
        drop(client_hs);
        self.transcript.update(raw_cf);

        let client_app = self
            .client_app_secret
            .as_ref()
            .ok_or(HandshakeError::MalformedMessage("missing client_app_secret"))?;
        self.recv_cipher = Some(RecordCipher::from_traffic_secret(suite, client_app));
        self.phase = ServerPhase::Connected;
        Ok(true)
    }

    /// Handle RFC 8446 §4.6.3 post-handshake `KeyUpdate` from the client.
    fn on_key_update(&mut self, raw_ku: &[u8]) -> Result<bool, TlsError> {
        let &[HT_KEY_UPDATE, _, _, _, req] = raw_ku else {
            return Err(HandshakeError::MalformedMessage("KeyUpdate length").into());
        };
        if req > 1 {
            return Err(HandshakeError::MalformedMessage("KeyUpdate request_update").into());
        }
        let suite = self
            .negotiated_suite
            .ok_or(HandshakeError::MalformedMessage("missing negotiated suite"))?;
        let alg = suite.hash_algorithm();
        let cur_client = self
            .client_app_secret
            .as_ref()
            .ok_or(HandshakeError::MalformedMessage("missing client_app_secret"))?;
        let next_client = update_traffic_secret(alg, cur_client);
        self.recv_cipher = Some(RecordCipher::from_traffic_secret(suite, &next_client));
        self.client_app_secret = Some(next_client);

        if req == 1 && !self.local_closed {
            let ku_msg = [HT_KEY_UPDATE, 0, 0, 1, 0];
            let max_rec = self.config.effective_max_record_size();
            let send_cipher = self
                .send_cipher
                .as_mut()
                .ok_or(TlsError::ConnectionClosed)?;
            let n = send_cipher.seal_record(
                ContentType::Handshake,
                &ku_msg,
                max_rec,
                self.out_wire.spare_mut(),
            )?;
            self.out_wire.commit(n);
            let cur_server = self
                .server_app_secret
                .as_ref()
                .ok_or(HandshakeError::MalformedMessage("missing server_app_secret"))?;
            let next_server = update_traffic_secret(alg, cur_server);
            self.send_cipher = Some(RecordCipher::from_traffic_secret(suite, &next_server));
            self.server_app_secret = Some(next_server);
        }
        Ok(true)
    }
}

impl fmt::Debug for TlsServerConnection {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("TlsServerConnection")
            .field("phase", &self.phase)
            .field("suite", &self.negotiated_suite)
            .field("group", &self.negotiated_group)
            .field("peer_closed", &self.peer_closed)
            .finish()
    }
}

impl Drop for TlsServerConnection {
    fn drop(&mut self) {
        self.in_plain.zeroize();
        self.early_plain.zeroize();
        self.hs_buf.zeroize();
    }
}
