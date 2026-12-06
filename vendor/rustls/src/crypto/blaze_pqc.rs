//! blaze: 100% Pure-Rust post-quantum, hybrid, and classical `CryptoProvider` built
//! exclusively on `blaze-pqc`, `blaze-sha256`, `blaze-ed25519`, and `blaze-sys` — **zero `ring`,
//! zero `aws-lc-sys`, zero C/assembly crates, and zero `unsafe`**.
//!
//! Provides:
//! - Post-quantum & hybrid key exchange: [`X25519MLKEM768`], [`BLAZE_QUAD_HYBRID`] (`0xFE01`),
//!   [`SECP256R1MLKEM768`], [`MLKEM768`], [`MLKEM1024`].
//! - Classical key exchange: [`kx_group::X25519`], [`kx_group::SECP256R1`], [`kx_group::SECP384R1`].
//! - TLS 1.3 cipher suites (with full RFC 9001 QUIC packet + header protection) and TLS 1.2 cipher
//!   suites over constant-time bitsliced AES-256-GCM, AES-128-GCM, and ChaCha20-Poly1305.
//! - WebPKI certificate & TLS handshake signature verification for ECDSA P-256/P-384, Ed25519,
//!   RSA-PSS (2048–8192 bit, SHA-256/384/512), and RSA PKCS#1 v1.5 (2048–8192 bit, SHA-256/384/512
//!   with present or absent NULL params).
//! - Server/client authentication key loading (`KeyProvider`) for ECDSA P-256/P-384 (PKCS#8/SEC1),
//!   Ed25519 (PKCS#8), and RSA (PKCS#1/PKCS#8).

use alloc::boxed::Box;
use alloc::vec;
use alloc::vec::Vec;

use blaze_ed25519::sha512::Sha384;
use blaze_pqc::aes_gcm::{
    AES_GCM_TAG_LEN, AES128_KEY_LEN, AES256_KEY_LEN, Aes128Gcm, Aes256Gcm, CHACHA20_KEY_LEN,
    ChaCha20Poly1305,
};
use blaze_pqc::ed25519_sign::Ed25519SigningKey;
use blaze_pqc::frodokem::{
    FRODO976_CT_LEN, FRODO976_ENCAPS_SEED_LEN, FRODO976_KEYGEN_SEED_LEN, FRODO976_PK_LEN,
    FRODO976_SK_LEN, decapsulate_ss32 as frodo_decapsulate_ss32,
    encapsulate_ss32_into as frodo_encapsulate_ss32_into, keygen_into as frodo_keygen_into,
};
use blaze_pqc::hmac::{HmacSha256Key, HmacSha384Key, SHA256_TAG_LEN, SHA384_TAG_LEN};
use blaze_pqc::hqc::{
    HQC128_CT_LEN, HQC128_ENCAPS_SEED_LEN, HQC128_KEYGEN_SEED_LEN, HQC128_PK_LEN,
    Hqc128Ciphertext, Hqc128KeyPair, Hqc128PublicKey, Hqc128SecretKey,
};
use blaze_pqc::ml_kem::{
    MLKEM768_CT_LEN, MLKEM768_EK_LEN, MlKem768Ciphertext, MlKem768DecapKey, MlKem768EncapKey,
    MlKem768KeyPair, MlKem1024Ciphertext, MlKem1024DecapKey, MlKem1024EncapKey, MlKem1024KeyPair,
};
use blaze_pqc::nist_ecc::{
    P256SigningKey, P384SigningKey, p256_ecdh, p256_public_key, p256_scalar_from_random,
    p256_verify_ecdsa_sha256, p256_verify_ecdsa_sha384, p384_ecdh, p384_public_key,
    p384_scalar_from_random, p384_verify_ecdsa_sha256, p384_verify_ecdsa_sha384,
};
use blaze_pqc::rsa::{RsaHash, RsaSigningKey, rsa_verify_pkcs1v15, rsa_verify_pss};
use blaze_pqc::x25519::{x25519_checked, x25519_public_key};
use blaze_pqc::zeroize_bytes;
use blaze_sha256::Sha256;
use pki_types::{
    AlgorithmIdentifier, InvalidSignature, PrivateKeyDer, SignatureVerificationAlgorithm,
    SubjectPublicKeyInfoDer, alg_id,
};

use crate::crypto::cipher::{
    AeadKey, InboundOpaqueMessage, InboundPlainMessage, Iv, KeyBlockShape, MessageDecrypter,
    MessageEncrypter, NONCE_LEN, Nonce, OutboundOpaqueMessage, OutboundPlainMessage,
    PrefixedPayload, Tls12AeadAlgorithm, Tls13AeadAlgorithm, UnsupportedOperationError,
    make_tls12_aad, make_tls13_aad,
};
use crate::crypto::hash::{self, Hash, HashAlgorithm, Output};
use crate::crypto::hmac::{self, Hmac};
use crate::crypto::tls12::PrfUsingHmac;
use crate::crypto::tls13::HkdfUsingHmac;
use crate::crypto::{
    ActiveKeyExchange, CipherSuiteCommon, CompletedKeyExchange, CryptoProvider, GetRandomFailed,
    KeyExchangeAlgorithm, KeyProvider, SecureRandom, SharedSecret as RustlsSharedSecret,
    SupportedKxGroup, WebPkiSupportedAlgorithms,
};
use crate::msgs::ffdhe_groups::FfdheGroup;
use crate::quic;
use crate::sign::{Signer, SigningKey};
use crate::sync::Arc;
use crate::{
    CipherSuite, ConnectionTrafficSecrets, ContentType, Error, NamedGroup, PeerMisbehaved,
    ProtocolVersion, SignatureAlgorithm, SignatureScheme, SupportedCipherSuite, Tls12CipherSuite,
    Tls13CipherSuite,
};

const INVALID_KEY_SHARE: Error = Error::PeerMisbehaved(PeerMisbehaved::InvalidKeyShare);
const X25519_SHARE_LEN: usize = 32;
const SECP256R1_SHARE_LEN: usize = 65;
const MAX_TLS12_FRAGMENT_LEN: usize = 16_384;

/// RFC 8446 Private Use TLS 1.3 `NamedGroup` codepoint (`0xFE01`) for Blaze's 4-family
/// Quad-Hybrid key exchange: `X25519` (ECC) + `ML-KEM-768` (structured lattice) +
/// `FrodoKEM-976-SHAKE` (unstructured LWE lattice) + `HQC-128` (error-correcting codes).
pub const BLAZE_QUAD_HYBRID_GROUP: NamedGroup = NamedGroup::Unknown(0xFE01);

/// TLS post-quantum cryptographic negotiation policy.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum TlsPolicy {
    /// Default client policy: send `X25519MLKEM768` on flight 1 (1-RTT with Cloudflare, GitHub,
    /// Google, and standard PQ servers), advertise [`BLAZE_QUAD_HYBRID_GROUP`] (`0xFE01`) so
    /// Blaze servers automatically upgrade to the 4-family Quad-Hybrid, and retain classical
    /// ECDHE groups (`X25519`, `SECP384R1`, `SECP256R1`) for legacy internet peers.
    HybridPostQuantumPreferred,
    /// Default Blaze server policy: prioritize [`BLAZE_QUAD_HYBRID_GROUP`] (`0xFE01`) first so
    /// Blaze clients automatically negotiate the 4-family Quad-Hybrid (`X25519 + ML-KEM-768 +
    /// FrodoKEM-976 + HQC-128`), while still serving `X25519MLKEM768` to browsers and curl.
    BlazeServerQuadHybridPreferred,
    /// Require post-quantum or hybrid post-quantum key exchange (`X25519MLKEM768`,
    /// `BLAZE_QUAD_HYBRID`, `secp256r1MLKEM768`, `MLKEM768`, `MLKEM1024`) and 256-bit TLS 1.3
    /// cipher suites ONLY. Handshakes with classical-only peers are refused.
    PostQuantumRequired,
    /// Require Blaze's 4-family Quad-Hybrid (`0xFE01`: `X25519 + ML-KEM-768 + FrodoKEM-976 +
    /// HQC-128`) and 256-bit TLS 1.3 cipher suites ONLY. Refuses every peer that does not speak
    /// all four cryptographic families.
    BlazeQuadHybridRequired,
}

// ---------------------------------------------------------------------------
// OS Secure Random via `blaze-sys` (zero `ring`, zero `getrandom` crate)
// ---------------------------------------------------------------------------

#[derive(Debug)]
struct BlazeRandom;

impl SecureRandom for BlazeRandom {
    fn fill(&self, buf: &mut [u8]) -> Result<(), GetRandomFailed> {
        blaze_sys::fill_os_random(buf).map_err(|_| GetRandomFailed)
    }
}

fn general_err(msg: &str) -> Error {
    Error::General(msg.into())
}

fn fill_random(buf: &mut [u8]) -> Result<(), Error> {
    BlazeRandom.fill(buf).map_err(|_| general_err("secure random generation failed"))
}

// ---------------------------------------------------------------------------
// Hashes (SHA-256 via `blaze-sha256`, SHA-384 via `blaze-ed25519::sha512::Sha384`)
// ---------------------------------------------------------------------------

struct Sha256Hash;
struct Sha384Hash;

struct Sha256Context(Sha256);
struct Sha384Context(Sha384);

impl Hash for Sha256Hash {
    fn start(&self) -> Box<dyn hash::Context> {
        Box::new(Sha256Context(Sha256::new()))
    }

    fn hash(&self, bytes: &[u8]) -> Output {
        Output::new(&blaze_sha256::digest(bytes))
    }

    fn output_len(&self) -> usize {
        32
    }

    fn algorithm(&self) -> HashAlgorithm {
        HashAlgorithm::SHA256
    }
}

impl hash::Context for Sha256Context {
    fn fork_finish(&self) -> Output {
        Output::new(&self.0.finish())
    }

    fn fork(&self) -> Box<dyn hash::Context> {
        Box::new(Self(self.0.clone()))
    }

    fn finish(self: Box<Self>) -> Output {
        Output::new(&self.0.finish())
    }

    fn update(&mut self, data: &[u8]) {
        self.0.update(data);
    }
}

impl Hash for Sha384Hash {
    fn start(&self) -> Box<dyn hash::Context> {
        Box::new(Sha384Context(Sha384::new()))
    }

    fn hash(&self, bytes: &[u8]) -> Output {
        Output::new(&blaze_ed25519::sha512::hash_384(bytes))
    }

    fn output_len(&self) -> usize {
        48
    }

    fn algorithm(&self) -> HashAlgorithm {
        HashAlgorithm::SHA384
    }
}

impl hash::Context for Sha384Context {
    fn fork_finish(&self) -> Output {
        Output::new(&self.0.clone().finalize())
    }

    fn fork(&self) -> Box<dyn hash::Context> {
        Box::new(Self(self.0.clone()))
    }

    fn finish(self: Box<Self>) -> Output {
        Output::new(&self.0.finalize())
    }

    fn update(&mut self, data: &[u8]) {
        self.0.update(data);
    }
}

static SHA256_HASH: Sha256Hash = Sha256Hash;
static SHA384_HASH: Sha384Hash = Sha384Hash;

// ---------------------------------------------------------------------------
// HMAC-SHA256 & HMAC-SHA384 (feeding rustls `HkdfUsingHmac` & `PrfUsingHmac`)
// ---------------------------------------------------------------------------

struct HmacSha256Alg;
struct HmacSha384Alg;

impl Hmac for HmacSha256Alg {
    fn with_key(&self, key: &[u8]) -> Box<dyn hmac::Key> {
        Box::new(HmacSha256Key::new(key))
    }

    fn hash_output_len(&self) -> usize {
        SHA256_TAG_LEN
    }
}

impl hmac::Key for HmacSha256Key {
    fn sign_concat(&self, first: &[u8], middle: &[&[u8]], last: &[u8]) -> hmac::Tag {
        let tag = Self::sign_concat(self, first, middle, last);
        hmac::Tag::new(&tag)
    }

    fn tag_len(&self) -> usize {
        SHA256_TAG_LEN
    }
}

impl Hmac for HmacSha384Alg {
    fn with_key(&self, key: &[u8]) -> Box<dyn hmac::Key> {
        Box::new(HmacSha384Key::new(key))
    }

    fn hash_output_len(&self) -> usize {
        SHA384_TAG_LEN
    }
}

impl hmac::Key for HmacSha384Key {
    fn sign_concat(&self, first: &[u8], middle: &[&[u8]], last: &[u8]) -> hmac::Tag {
        let tag = Self::sign_concat(self, first, middle, last);
        hmac::Tag::new(&tag)
    }

    fn tag_len(&self) -> usize {
        SHA384_TAG_LEN
    }
}

static HMAC_SHA256: HmacSha256Alg = HmacSha256Alg;
static HMAC_SHA384: HmacSha384Alg = HmacSha384Alg;

// ---------------------------------------------------------------------------
// Pure-Rust AEAD Wrappers (TLS 1.3, TLS 1.2, and QUIC RFC 9001)
// ---------------------------------------------------------------------------

enum AeadCipher {
    Aes128(Aes128Gcm),
    Aes256(Aes256Gcm),
    ChaCha20(ChaCha20Poly1305),
}

impl AeadCipher {
    fn new_aes128(key: &AeadKey) -> Self {
        let mut raw = [0u8; AES128_KEY_LEN];
        raw.copy_from_slice(&key.as_ref()[..AES128_KEY_LEN]);
        Self::Aes128(Aes128Gcm::new(raw))
    }

    fn new_aes256(key: &AeadKey) -> Self {
        let mut raw = [0u8; AES256_KEY_LEN];
        raw.copy_from_slice(&key.as_ref()[..AES256_KEY_LEN]);
        Self::Aes256(Aes256Gcm::new(raw))
    }

    fn new_chacha20(key: &AeadKey) -> Self {
        let mut raw = [0u8; CHACHA20_KEY_LEN];
        raw.copy_from_slice(&key.as_ref()[..CHACHA20_KEY_LEN]);
        Self::ChaCha20(ChaCha20Poly1305::new(raw))
    }

    fn seal_in_place(&self, nonce: [u8; 12], aad: &[u8], buf: &mut [u8]) -> [u8; AES_GCM_TAG_LEN] {
        match self {
            Self::Aes128(c) => c.seal_in_place(nonce, aad, buf),
            Self::Aes256(c) => c.seal_in_place(nonce, aad, buf),
            Self::ChaCha20(c) => c.seal_in_place(nonce, aad, buf),
        }
    }

    fn open_in_place(
        &self,
        nonce: [u8; 12],
        aad: &[u8],
        buf: &mut [u8],
        tag: &[u8; AES_GCM_TAG_LEN],
    ) -> Result<(), Error> {
        let res = match self {
            Self::Aes128(c) => c.open_in_place(nonce, aad, buf, tag),
            Self::Aes256(c) => c.open_in_place(nonce, aad, buf, tag),
            Self::ChaCha20(c) => c.open_in_place(nonce, aad, buf, tag),
        };
        res.map_err(|_| Error::DecryptError)
    }
}

#[derive(Clone, Copy)]
enum AeadKind {
    Aes128Gcm,
    Aes256Gcm,
    ChaCha20Poly1305,
}

impl AeadKind {
    const fn key_len(self) -> usize {
        match self {
            Self::Aes128Gcm => AES128_KEY_LEN,
            Self::Aes256Gcm => AES256_KEY_LEN,
            Self::ChaCha20Poly1305 => CHACHA20_KEY_LEN,
        }
    }

    fn build(self, key: &AeadKey) -> AeadCipher {
        match self {
            Self::Aes128Gcm => AeadCipher::new_aes128(key),
            Self::Aes256Gcm => AeadCipher::new_aes256(key),
            Self::ChaCha20Poly1305 => AeadCipher::new_chacha20(key),
        }
    }
}

// --- TLS 1.3 AEAD ---

struct Tls13Aead(AeadKind);

struct Tls13Cipher {
    cipher: AeadCipher,
    iv: Iv,
}

impl Tls13AeadAlgorithm for Tls13Aead {
    fn encrypter(&self, key: AeadKey, iv: Iv) -> Box<dyn MessageEncrypter> {
        Box::new(Tls13Cipher { cipher: self.0.build(&key), iv })
    }

    fn decrypter(&self, key: AeadKey, iv: Iv) -> Box<dyn MessageDecrypter> {
        Box::new(Tls13Cipher { cipher: self.0.build(&key), iv })
    }

    fn key_len(&self) -> usize {
        self.0.key_len()
    }

    fn extract_keys(
        &self,
        key: AeadKey,
        iv: Iv,
    ) -> Result<ConnectionTrafficSecrets, UnsupportedOperationError> {
        Ok(match self.0 {
            AeadKind::Aes128Gcm => ConnectionTrafficSecrets::Aes128Gcm { key, iv },
            AeadKind::Aes256Gcm => ConnectionTrafficSecrets::Aes256Gcm { key, iv },
            AeadKind::ChaCha20Poly1305 => ConnectionTrafficSecrets::Chacha20Poly1305 { key, iv },
        })
    }
}

impl MessageEncrypter for Tls13Cipher {
    fn encrypt(
        &mut self,
        msg: OutboundPlainMessage<'_>,
        seq: u64,
    ) -> Result<OutboundOpaqueMessage, Error> {
        let total_len = self.encrypted_payload_len(msg.payload.len());
        let mut payload = PrefixedPayload::with_capacity(total_len);
        payload.extend_from_chunks(&msg.payload);
        payload.extend_from_slice(&msg.typ.to_array());

        let nonce = Nonce::new(&self.iv, seq).0;
        let aad = make_tls13_aad(total_len);
        let tag = self.cipher.seal_in_place(nonce, &aad, payload.as_mut());
        payload.extend_from_slice(&tag);

        Ok(OutboundOpaqueMessage::new(
            ContentType::ApplicationData,
            ProtocolVersion::TLSv1_2,
            payload,
        ))
    }

    fn encrypted_payload_len(&self, payload_len: usize) -> usize {
        payload_len + 1 + AES_GCM_TAG_LEN
    }
}

impl MessageDecrypter for Tls13Cipher {
    fn decrypt<'a>(
        &mut self,
        mut msg: InboundOpaqueMessage<'a>,
        seq: u64,
    ) -> Result<InboundPlainMessage<'a>, Error> {
        let payload = &mut msg.payload;
        if payload.len() < AES_GCM_TAG_LEN {
            return Err(Error::DecryptError);
        }
        let aad = make_tls13_aad(payload.len());
        let nonce = Nonce::new(&self.iv, seq).0;
        let plain_len = payload.len() - AES_GCM_TAG_LEN;
        let mut tag = [0u8; AES_GCM_TAG_LEN];
        tag.copy_from_slice(&payload[plain_len..]);
        self.cipher.open_in_place(nonce, &aad, &mut payload[..plain_len], &tag)?;
        payload.truncate(plain_len);
        msg.into_tls13_unpadded_message()
    }
}

// --- TLS 1.2 AEAD ---

const TLS12_GCM_EXPLICIT_NONCE_LEN: usize = 8;
const TLS12_GCM_OVERHEAD: usize = TLS12_GCM_EXPLICIT_NONCE_LEN + AES_GCM_TAG_LEN;

struct Tls12GcmAead(AeadKind);
struct Tls12ChaChaAead;

struct Tls12GcmEncrypter {
    cipher: AeadCipher,
    iv: Iv,
}

struct Tls12GcmDecrypter {
    cipher: AeadCipher,
    salt: [u8; 4],
}

fn make_tls12_gcm_iv(write_iv: &[u8], explicit: &[u8]) -> Iv {
    let mut iv = [0u8; NONCE_LEN];
    iv[..4].copy_from_slice(&write_iv[..4]);
    iv[4..].copy_from_slice(&explicit[..8]);
    Iv::new(iv)
}

impl Tls12AeadAlgorithm for Tls12GcmAead {
    fn encrypter(&self, key: AeadKey, iv: &[u8], extra: &[u8]) -> Box<dyn MessageEncrypter> {
        Box::new(Tls12GcmEncrypter {
            cipher: self.0.build(&key),
            iv: make_tls12_gcm_iv(iv, extra),
        })
    }

    fn decrypter(&self, key: AeadKey, iv: &[u8]) -> Box<dyn MessageDecrypter> {
        let mut salt = [0u8; 4];
        salt.copy_from_slice(&iv[..4]);
        Box::new(Tls12GcmDecrypter { cipher: self.0.build(&key), salt })
    }

    fn key_block_shape(&self) -> KeyBlockShape {
        KeyBlockShape {
            enc_key_len: self.0.key_len(),
            fixed_iv_len: 4,
            explicit_nonce_len: TLS12_GCM_EXPLICIT_NONCE_LEN,
        }
    }

    fn extract_keys(
        &self,
        key: AeadKey,
        iv: &[u8],
        explicit: &[u8],
    ) -> Result<ConnectionTrafficSecrets, UnsupportedOperationError> {
        let iv = make_tls12_gcm_iv(iv, explicit);
        Ok(match self.0 {
            AeadKind::Aes128Gcm => ConnectionTrafficSecrets::Aes128Gcm { key, iv },
            AeadKind::Aes256Gcm => ConnectionTrafficSecrets::Aes256Gcm { key, iv },
            AeadKind::ChaCha20Poly1305 => return Err(UnsupportedOperationError),
        })
    }
}

impl MessageEncrypter for Tls12GcmEncrypter {
    fn encrypt(
        &mut self,
        msg: OutboundPlainMessage<'_>,
        seq: u64,
    ) -> Result<OutboundOpaqueMessage, Error> {
        let total_len = self.encrypted_payload_len(msg.payload.len());
        let mut payload = PrefixedPayload::with_capacity(total_len);
        let nonce = Nonce::new(&self.iv, seq).0;
        let aad = make_tls12_aad(seq, msg.typ, msg.version, msg.payload.len());

        payload.extend_from_slice(&nonce[4..]);
        payload.extend_from_chunks(&msg.payload);
        let tag = self.cipher.seal_in_place(
            nonce,
            &aad,
            &mut payload.as_mut()[TLS12_GCM_EXPLICIT_NONCE_LEN..],
        );
        payload.extend_from_slice(&tag);
        Ok(OutboundOpaqueMessage::new(msg.typ, msg.version, payload))
    }

    fn encrypted_payload_len(&self, payload_len: usize) -> usize {
        payload_len + TLS12_GCM_OVERHEAD
    }
}

impl MessageDecrypter for Tls12GcmDecrypter {
    fn decrypt<'a>(
        &mut self,
        mut msg: InboundOpaqueMessage<'a>,
        seq: u64,
    ) -> Result<InboundPlainMessage<'a>, Error> {
        if msg.payload.len() < TLS12_GCM_OVERHEAD {
            return Err(Error::DecryptError);
        }
        let plain_len = msg.payload.len() - TLS12_GCM_OVERHEAD;
        let mut nonce = [0u8; 12];
        nonce[..4].copy_from_slice(&self.salt);
        nonce[4..].copy_from_slice(&msg.payload[..TLS12_GCM_EXPLICIT_NONCE_LEN]);
        let aad = make_tls12_aad(seq, msg.typ, msg.version, plain_len);

        let tag_start = TLS12_GCM_EXPLICIT_NONCE_LEN + plain_len;
        let mut tag = [0u8; AES_GCM_TAG_LEN];
        tag.copy_from_slice(&msg.payload[tag_start..]);
        self.cipher.open_in_place(
            nonce,
            &aad,
            &mut msg.payload[TLS12_GCM_EXPLICIT_NONCE_LEN..tag_start],
            &tag,
        )?;
        if plain_len > MAX_TLS12_FRAGMENT_LEN {
            return Err(Error::PeerSentOversizedRecord);
        }
        msg.payload.copy_within(TLS12_GCM_EXPLICIT_NONCE_LEN..tag_start, 0);
        msg.payload.truncate(plain_len);
        Ok(msg.into_plain_message())
    }
}

struct Tls12ChaChaCipher {
    cipher: AeadCipher,
    offset: Iv,
}

impl Tls12AeadAlgorithm for Tls12ChaChaAead {
    fn encrypter(&self, key: AeadKey, iv: &[u8], _extra: &[u8]) -> Box<dyn MessageEncrypter> {
        Box::new(Tls12ChaChaCipher {
            cipher: AeadCipher::new_chacha20(&key),
            offset: Iv::copy(iv),
        })
    }

    fn decrypter(&self, key: AeadKey, iv: &[u8]) -> Box<dyn MessageDecrypter> {
        Box::new(Tls12ChaChaCipher {
            cipher: AeadCipher::new_chacha20(&key),
            offset: Iv::copy(iv),
        })
    }

    fn key_block_shape(&self) -> KeyBlockShape {
        KeyBlockShape { enc_key_len: CHACHA20_KEY_LEN, fixed_iv_len: 12, explicit_nonce_len: 0 }
    }

    fn extract_keys(
        &self,
        key: AeadKey,
        iv: &[u8],
        _explicit: &[u8],
    ) -> Result<ConnectionTrafficSecrets, UnsupportedOperationError> {
        Ok(ConnectionTrafficSecrets::Chacha20Poly1305 { key, iv: Iv::copy(iv) })
    }
}

impl MessageEncrypter for Tls12ChaChaCipher {
    fn encrypt(
        &mut self,
        msg: OutboundPlainMessage<'_>,
        seq: u64,
    ) -> Result<OutboundOpaqueMessage, Error> {
        let total_len = self.encrypted_payload_len(msg.payload.len());
        let mut payload = PrefixedPayload::with_capacity(total_len);
        let nonce = Nonce::new(&self.offset, seq).0;
        let aad = make_tls12_aad(seq, msg.typ, msg.version, msg.payload.len());
        payload.extend_from_chunks(&msg.payload);
        let tag = self.cipher.seal_in_place(nonce, &aad, payload.as_mut());
        payload.extend_from_slice(&tag);
        Ok(OutboundOpaqueMessage::new(msg.typ, msg.version, payload))
    }

    fn encrypted_payload_len(&self, payload_len: usize) -> usize {
        payload_len + AES_GCM_TAG_LEN
    }
}

impl MessageDecrypter for Tls12ChaChaCipher {
    fn decrypt<'a>(
        &mut self,
        mut msg: InboundOpaqueMessage<'a>,
        seq: u64,
    ) -> Result<InboundPlainMessage<'a>, Error> {
        if msg.payload.len() < AES_GCM_TAG_LEN {
            return Err(Error::DecryptError);
        }
        let plain_len = msg.payload.len() - AES_GCM_TAG_LEN;
        let nonce = Nonce::new(&self.offset, seq).0;
        let aad = make_tls12_aad(seq, msg.typ, msg.version, plain_len);
        let mut tag = [0u8; AES_GCM_TAG_LEN];
        tag.copy_from_slice(&msg.payload[plain_len..]);
        self.cipher.open_in_place(nonce, &aad, &mut msg.payload[..plain_len], &tag)?;
        if plain_len > MAX_TLS12_FRAGMENT_LEN {
            return Err(Error::PeerSentOversizedRecord);
        }
        msg.payload.truncate(plain_len);
        Ok(msg.into_plain_message())
    }
}

// --- QUIC RFC 9001 Packet Protection & Header Protection ---

struct QuicKeyBuilder {
    kind: AeadKind,
    confidentiality_limit: u64,
    integrity_limit: u64,
}

struct QuicPacketKeyImpl {
    cipher: AeadCipher,
    iv: Iv,
    confidentiality_limit: u64,
    integrity_limit: u64,
}

struct QuicHeaderProtectionKeyImpl(AeadCipher);

impl QuicHeaderProtectionKeyImpl {
    fn xor_in_place(
        &self,
        sample: &[u8],
        first: &mut u8,
        packet_number: &mut [u8],
        masked: bool,
    ) -> Result<(), Error> {
        let sample_arr: [u8; 16] =
            sample.try_into().map_err(|_| general_err("sample of invalid length"))?;
        let mask: [u8; 5] = match &self.0 {
            AeadCipher::Aes128(c) => {
                let block = c.encrypt_block(sample_arr);
                [block[0], block[1], block[2], block[3], block[4]]
            }
            AeadCipher::Aes256(c) => {
                let block = c.encrypt_block(sample_arr);
                [block[0], block[1], block[2], block[3], block[4]]
            }
            AeadCipher::ChaCha20(c) => c.quic_header_mask(sample_arr),
        };
        let (first_mask, pn_mask) = (mask[0], &mask[1..]);
        if packet_number.len() > pn_mask.len() {
            return Err(general_err("packet number too long"));
        }
        const LONG_HEADER_FORM: u8 = 0x80;
        let bits = if (*first & LONG_HEADER_FORM) == LONG_HEADER_FORM { 0x0f } else { 0x1f };
        let first_plain = if masked { *first ^ (first_mask & bits) } else { *first };
        let pn_len = usize::from(first_plain & 0x03) + 1;
        *first ^= first_mask & bits;
        for (dst, &m) in packet_number.iter_mut().zip(pn_mask.iter()).take(pn_len) {
            *dst ^= m;
        }
        Ok(())
    }
}

impl quic::HeaderProtectionKey for QuicHeaderProtectionKeyImpl {
    fn encrypt_in_place(
        &self,
        sample: &[u8],
        first: &mut u8,
        packet_number: &mut [u8],
    ) -> Result<(), Error> {
        self.xor_in_place(sample, first, packet_number, false)
    }

    fn decrypt_in_place(
        &self,
        sample: &[u8],
        first: &mut u8,
        packet_number: &mut [u8],
    ) -> Result<(), Error> {
        self.xor_in_place(sample, first, packet_number, true)
    }

    fn sample_len(&self) -> usize {
        16
    }
}

impl quic::PacketKey for QuicPacketKeyImpl {
    fn encrypt_in_place(
        &self,
        packet_number: u64,
        header: &[u8],
        payload: &mut [u8],
    ) -> Result<quic::Tag, Error> {
        let nonce = Nonce::new(&self.iv, packet_number).0;
        let tag = self.cipher.seal_in_place(nonce, header, payload);
        Ok(quic::Tag::from(tag.as_slice()))
    }

    fn encrypt_in_place_for_path(
        &self,
        path_id: u32,
        packet_number: u64,
        header: &[u8],
        payload: &mut [u8],
    ) -> Result<quic::Tag, Error> {
        let nonce = Nonce::for_path(path_id, &self.iv, packet_number).0;
        let tag = self.cipher.seal_in_place(nonce, header, payload);
        Ok(quic::Tag::from(tag.as_slice()))
    }

    fn decrypt_in_place<'a>(
        &self,
        packet_number: u64,
        header: &[u8],
        payload: &'a mut [u8],
    ) -> Result<&'a [u8], Error> {
        if payload.len() < AES_GCM_TAG_LEN {
            return Err(Error::DecryptError);
        }
        let plain_len = payload.len() - AES_GCM_TAG_LEN;
        let nonce = Nonce::new(&self.iv, packet_number).0;
        let mut tag = [0u8; AES_GCM_TAG_LEN];
        tag.copy_from_slice(&payload[plain_len..]);
        self.cipher.open_in_place(nonce, header, &mut payload[..plain_len], &tag)?;
        Ok(&payload[..plain_len])
    }

    fn decrypt_in_place_for_path<'a>(
        &self,
        path_id: u32,
        packet_number: u64,
        header: &[u8],
        payload: &'a mut [u8],
    ) -> Result<&'a [u8], Error> {
        if payload.len() < AES_GCM_TAG_LEN {
            return Err(Error::DecryptError);
        }
        let plain_len = payload.len() - AES_GCM_TAG_LEN;
        let nonce = Nonce::for_path(path_id, &self.iv, packet_number).0;
        let mut tag = [0u8; AES_GCM_TAG_LEN];
        tag.copy_from_slice(&payload[plain_len..]);
        self.cipher.open_in_place(nonce, header, &mut payload[..plain_len], &tag)?;
        Ok(&payload[..plain_len])
    }

    fn tag_len(&self) -> usize {
        AES_GCM_TAG_LEN
    }

    fn confidentiality_limit(&self) -> u64 {
        self.confidentiality_limit
    }

    fn integrity_limit(&self) -> u64 {
        self.integrity_limit
    }
}

impl quic::Algorithm for QuicKeyBuilder {
    fn packet_key(&self, key: AeadKey, iv: Iv) -> Box<dyn quic::PacketKey> {
        Box::new(QuicPacketKeyImpl {
            cipher: self.kind.build(&key),
            iv,
            confidentiality_limit: self.confidentiality_limit,
            integrity_limit: self.integrity_limit,
        })
    }

    fn header_protection_key(&self, key: AeadKey) -> Box<dyn quic::HeaderProtectionKey> {
        Box::new(QuicHeaderProtectionKeyImpl(self.kind.build(&key)))
    }

    fn aead_key_len(&self) -> usize {
        self.kind.key_len()
    }
}

// ---------------------------------------------------------------------------
// Pure-Rust Cipher Suites (TLS 1.3 & TLS 1.2)
// ---------------------------------------------------------------------------

static TLS12_ECDSA_SCHEMES: &[SignatureScheme] = &[
    SignatureScheme::ED25519,
    SignatureScheme::ECDSA_NISTP384_SHA384,
    SignatureScheme::ECDSA_NISTP256_SHA256,
];

static TLS12_RSA_SCHEMES: &[SignatureScheme] = &[
    SignatureScheme::RSA_PSS_SHA512,
    SignatureScheme::RSA_PSS_SHA384,
    SignatureScheme::RSA_PSS_SHA256,
    SignatureScheme::RSA_PKCS1_SHA512,
    SignatureScheme::RSA_PKCS1_SHA384,
    SignatureScheme::RSA_PKCS1_SHA256,
];

/// Pure-Rust TLS 1.3 and TLS 1.2 cipher suites.
pub mod cipher_suite {
    use super::*;

    pub static TLS13_AES_256_GCM_SHA384: SupportedCipherSuite =
        SupportedCipherSuite::Tls13(&Tls13CipherSuite {
            common: CipherSuiteCommon {
                suite: CipherSuite::TLS13_AES_256_GCM_SHA384,
                hash_provider: &SHA384_HASH,
                confidentiality_limit: 1 << 24,
            },
            hkdf_provider: &HkdfUsingHmac(&HMAC_SHA384),
            aead_alg: &Tls13Aead(AeadKind::Aes256Gcm),
            quic: Some(&QuicKeyBuilder {
                kind: AeadKind::Aes256Gcm,
                confidentiality_limit: 1 << 23,
                integrity_limit: 1 << 52,
            }),
        });

    pub static TLS13_CHACHA20_POLY1305_SHA256: SupportedCipherSuite =
        SupportedCipherSuite::Tls13(&Tls13CipherSuite {
            common: CipherSuiteCommon {
                suite: CipherSuite::TLS13_CHACHA20_POLY1305_SHA256,
                hash_provider: &SHA256_HASH,
                confidentiality_limit: u64::MAX,
            },
            hkdf_provider: &HkdfUsingHmac(&HMAC_SHA256),
            aead_alg: &Tls13Aead(AeadKind::ChaCha20Poly1305),
            quic: Some(&QuicKeyBuilder {
                kind: AeadKind::ChaCha20Poly1305,
                confidentiality_limit: u64::MAX,
                integrity_limit: 1 << 36,
            }),
        });

    pub static TLS13_AES_128_GCM_SHA256: SupportedCipherSuite =
        SupportedCipherSuite::Tls13(&Tls13CipherSuite {
            common: CipherSuiteCommon {
                suite: CipherSuite::TLS13_AES_128_GCM_SHA256,
                hash_provider: &SHA256_HASH,
                confidentiality_limit: 1 << 24,
            },
            hkdf_provider: &HkdfUsingHmac(&HMAC_SHA256),
            aead_alg: &Tls13Aead(AeadKind::Aes128Gcm),
            quic: Some(&QuicKeyBuilder {
                kind: AeadKind::Aes128Gcm,
                confidentiality_limit: 1 << 23,
                integrity_limit: 1 << 52,
            }),
        });

    pub static TLS_ECDHE_ECDSA_WITH_AES_256_GCM_SHA384: SupportedCipherSuite =
        SupportedCipherSuite::Tls12(&Tls12CipherSuite {
            common: CipherSuiteCommon {
                suite: CipherSuite::TLS_ECDHE_ECDSA_WITH_AES_256_GCM_SHA384,
                hash_provider: &SHA384_HASH,
                confidentiality_limit: 1 << 24,
            },
            kx: KeyExchangeAlgorithm::ECDHE,
            sign: TLS12_ECDSA_SCHEMES,
            aead_alg: &Tls12GcmAead(AeadKind::Aes256Gcm),
            prf_provider: &PrfUsingHmac(&HMAC_SHA384),
        });

    pub static TLS_ECDHE_ECDSA_WITH_CHACHA20_POLY1305_SHA256: SupportedCipherSuite =
        SupportedCipherSuite::Tls12(&Tls12CipherSuite {
            common: CipherSuiteCommon {
                suite: CipherSuite::TLS_ECDHE_ECDSA_WITH_CHACHA20_POLY1305_SHA256,
                hash_provider: &SHA256_HASH,
                confidentiality_limit: u64::MAX,
            },
            kx: KeyExchangeAlgorithm::ECDHE,
            sign: TLS12_ECDSA_SCHEMES,
            aead_alg: &Tls12ChaChaAead,
            prf_provider: &PrfUsingHmac(&HMAC_SHA256),
        });

    pub static TLS_ECDHE_RSA_WITH_AES_256_GCM_SHA384: SupportedCipherSuite =
        SupportedCipherSuite::Tls12(&Tls12CipherSuite {
            common: CipherSuiteCommon {
                suite: CipherSuite::TLS_ECDHE_RSA_WITH_AES_256_GCM_SHA384,
                hash_provider: &SHA384_HASH,
                confidentiality_limit: 1 << 24,
            },
            kx: KeyExchangeAlgorithm::ECDHE,
            sign: TLS12_RSA_SCHEMES,
            aead_alg: &Tls12GcmAead(AeadKind::Aes256Gcm),
            prf_provider: &PrfUsingHmac(&HMAC_SHA384),
        });

    pub static TLS_ECDHE_RSA_WITH_CHACHA20_POLY1305_SHA256: SupportedCipherSuite =
        SupportedCipherSuite::Tls12(&Tls12CipherSuite {
            common: CipherSuiteCommon {
                suite: CipherSuite::TLS_ECDHE_RSA_WITH_CHACHA20_POLY1305_SHA256,
                hash_provider: &SHA256_HASH,
                confidentiality_limit: u64::MAX,
            },
            kx: KeyExchangeAlgorithm::ECDHE,
            sign: TLS12_RSA_SCHEMES,
            aead_alg: &Tls12ChaChaAead,
            prf_provider: &PrfUsingHmac(&HMAC_SHA256),
        });

    pub static TLS_ECDHE_ECDSA_WITH_AES_128_GCM_SHA256: SupportedCipherSuite =
        SupportedCipherSuite::Tls12(&Tls12CipherSuite {
            common: CipherSuiteCommon {
                suite: CipherSuite::TLS_ECDHE_ECDSA_WITH_AES_128_GCM_SHA256,
                hash_provider: &SHA256_HASH,
                confidentiality_limit: 1 << 24,
            },
            kx: KeyExchangeAlgorithm::ECDHE,
            sign: TLS12_ECDSA_SCHEMES,
            aead_alg: &Tls12GcmAead(AeadKind::Aes128Gcm),
            prf_provider: &PrfUsingHmac(&HMAC_SHA256),
        });

    pub static TLS_ECDHE_RSA_WITH_AES_128_GCM_SHA256: SupportedCipherSuite =
        SupportedCipherSuite::Tls12(&Tls12CipherSuite {
            common: CipherSuiteCommon {
                suite: CipherSuite::TLS_ECDHE_RSA_WITH_AES_128_GCM_SHA256,
                hash_provider: &SHA256_HASH,
                confidentiality_limit: 1 << 24,
            },
            kx: KeyExchangeAlgorithm::ECDHE,
            sign: TLS12_RSA_SCHEMES,
            aead_alg: &Tls12GcmAead(AeadKind::Aes128Gcm),
            prf_provider: &PrfUsingHmac(&HMAC_SHA256),
        });
}

// ---------------------------------------------------------------------------
// Classical Pure-Rust Key Exchange Groups (X25519, SECP256R1, SECP384R1)
// ---------------------------------------------------------------------------

#[derive(Debug)]
struct X25519Group;

struct ActiveX25519 {
    secret: [u8; 32],
    public: [u8; 32],
}

impl Drop for ActiveX25519 {
    fn drop(&mut self) {
        zeroize_bytes(&mut self.secret);
    }
}

impl SupportedKxGroup for X25519Group {
    fn start(&self) -> Result<Box<dyn ActiveKeyExchange>, Error> {
        let mut secret = [0u8; 32];
        fill_random(&mut secret)?;
        let public = x25519_public_key(secret);
        Ok(Box::new(ActiveX25519 { secret, public }))
    }

    fn ffdhe_group(&self) -> Option<FfdheGroup<'static>> {
        None
    }

    fn name(&self) -> NamedGroup {
        NamedGroup::X25519
    }
}

impl ActiveKeyExchange for ActiveX25519 {
    fn complete(self: Box<Self>, peer_pub_key: &[u8]) -> Result<RustlsSharedSecret, Error> {
        let peer: [u8; 32] = peer_pub_key.try_into().map_err(|_| INVALID_KEY_SHARE)?;
        let shared = x25519_checked(self.secret, peer).map_err(|_| INVALID_KEY_SHARE)?;
        Ok(RustlsSharedSecret::from(shared.as_slice()))
    }

    fn pub_key(&self) -> &[u8] {
        &self.public
    }

    fn ffdhe_group(&self) -> Option<FfdheGroup<'static>> {
        None
    }

    fn group(&self) -> NamedGroup {
        NamedGroup::X25519
    }
}

#[derive(Debug)]
struct Secp256r1Group;

struct ActiveSecp256r1 {
    secret: [u8; 32],
    public: [u8; 65],
}

impl Drop for ActiveSecp256r1 {
    fn drop(&mut self) {
        zeroize_bytes(&mut self.secret);
    }
}

impl SupportedKxGroup for Secp256r1Group {
    fn start(&self) -> Result<Box<dyn ActiveKeyExchange>, Error> {
        let mut rand = [0u8; 32];
        fill_random(&mut rand)?;
        let secret = p256_scalar_from_random(rand);
        let public = p256_public_key(&secret).map_err(|_| INVALID_KEY_SHARE)?;
        Ok(Box::new(ActiveSecp256r1 { secret, public }))
    }

    fn ffdhe_group(&self) -> Option<FfdheGroup<'static>> {
        None
    }

    fn name(&self) -> NamedGroup {
        NamedGroup::secp256r1
    }
}

impl ActiveKeyExchange for ActiveSecp256r1 {
    fn complete(self: Box<Self>, peer_pub_key: &[u8]) -> Result<RustlsSharedSecret, Error> {
        let shared = p256_ecdh(&self.secret, peer_pub_key).map_err(|_| INVALID_KEY_SHARE)?;
        Ok(RustlsSharedSecret::from(shared.as_slice()))
    }

    fn pub_key(&self) -> &[u8] {
        &self.public
    }

    fn ffdhe_group(&self) -> Option<FfdheGroup<'static>> {
        None
    }

    fn group(&self) -> NamedGroup {
        NamedGroup::secp256r1
    }
}

#[derive(Debug)]
struct Secp384r1Group;

struct ActiveSecp384r1 {
    secret: [u8; 48],
    public: [u8; 97],
}

impl Drop for ActiveSecp384r1 {
    fn drop(&mut self) {
        zeroize_bytes(&mut self.secret);
    }
}

impl SupportedKxGroup for Secp384r1Group {
    fn start(&self) -> Result<Box<dyn ActiveKeyExchange>, Error> {
        let mut rand = [0u8; 48];
        fill_random(&mut rand)?;
        let secret = p384_scalar_from_random(rand);
        let public = p384_public_key(&secret).map_err(|_| INVALID_KEY_SHARE)?;
        Ok(Box::new(ActiveSecp384r1 { secret, public }))
    }

    fn ffdhe_group(&self) -> Option<FfdheGroup<'static>> {
        None
    }

    fn name(&self) -> NamedGroup {
        NamedGroup::secp384r1
    }
}

impl ActiveKeyExchange for ActiveSecp384r1 {
    fn complete(self: Box<Self>, peer_pub_key: &[u8]) -> Result<RustlsSharedSecret, Error> {
        let shared = p384_ecdh(&self.secret, peer_pub_key).map_err(|_| INVALID_KEY_SHARE)?;
        Ok(RustlsSharedSecret::from(shared.as_slice()))
    }

    fn pub_key(&self) -> &[u8] {
        &self.public
    }

    fn ffdhe_group(&self) -> Option<FfdheGroup<'static>> {
        None
    }

    fn group(&self) -> NamedGroup {
        NamedGroup::secp384r1
    }
}

/// Classical pure-Rust key exchange groups.
pub mod kx_group {
    use super::*;

    pub static X25519: &dyn SupportedKxGroup = &X25519Group;
    pub static SECP256R1: &dyn SupportedKxGroup = &Secp256r1Group;
    pub static SECP384R1: &dyn SupportedKxGroup = &Secp384r1Group;
}

// ---------------------------------------------------------------------------
// WebPKI Signature Verification Algorithms (Pure Rust)
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, Debug)]
enum VerifyKind {
    EcdsaP256Sha256,
    EcdsaP256Sha384,
    EcdsaP384Sha256,
    EcdsaP384Sha384,
    Ed25519,
    RsaPkcs1(RsaHash),
    RsaPss(RsaHash),
}

#[derive(Debug)]
struct BlazeVerifyAlg {
    public_key_alg_id: AlgorithmIdentifier,
    signature_alg_id: AlgorithmIdentifier,
    kind: VerifyKind,
}

impl SignatureVerificationAlgorithm for BlazeVerifyAlg {
    fn verify_signature(
        &self,
        public_key: &[u8],
        message: &[u8],
        signature: &[u8],
    ) -> Result<(), InvalidSignature> {
        let ok = match self.kind {
            VerifyKind::EcdsaP256Sha256 => p256_verify_ecdsa_sha256(public_key, message, signature),
            VerifyKind::EcdsaP256Sha384 => p256_verify_ecdsa_sha384(public_key, message, signature),
            VerifyKind::EcdsaP384Sha256 => p384_verify_ecdsa_sha256(public_key, message, signature),
            VerifyKind::EcdsaP384Sha384 => p384_verify_ecdsa_sha384(public_key, message, signature),
            VerifyKind::Ed25519 => {
                let Ok(pk) = <[u8; 32]>::try_from(public_key) else {
                    return Err(InvalidSignature);
                };
                let Ok(sig) = <[u8; 64]>::try_from(signature) else {
                    return Err(InvalidSignature);
                };
                blaze_ed25519::verify(&pk, message, &sig).is_ok()
            }
            VerifyKind::RsaPkcs1(hash) => rsa_verify_pkcs1v15(public_key, hash, message, signature),
            VerifyKind::RsaPss(hash) => rsa_verify_pss(public_key, hash, message, signature),
        };
        if ok { Ok(()) } else { Err(InvalidSignature) }
    }

    fn public_key_alg_id(&self) -> AlgorithmIdentifier {
        self.public_key_alg_id
    }

    fn signature_alg_id(&self) -> AlgorithmIdentifier {
        self.signature_alg_id
    }
}

const ALG_RSA_PKCS1_SHA256_ABSENT_PARAMS: AlgorithmIdentifier =
    AlgorithmIdentifier::from_slice(&[0x06, 0x09, 0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x01, 0x0b]);
const ALG_RSA_PKCS1_SHA384_ABSENT_PARAMS: AlgorithmIdentifier =
    AlgorithmIdentifier::from_slice(&[0x06, 0x09, 0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x01, 0x0c]);
const ALG_RSA_PKCS1_SHA512_ABSENT_PARAMS: AlgorithmIdentifier =
    AlgorithmIdentifier::from_slice(&[0x06, 0x09, 0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x01, 0x0d]);

static VERIFY_ECDSA_P256_SHA256: &dyn SignatureVerificationAlgorithm = &BlazeVerifyAlg {
    public_key_alg_id: alg_id::ECDSA_P256,
    signature_alg_id: alg_id::ECDSA_SHA256,
    kind: VerifyKind::EcdsaP256Sha256,
};
static VERIFY_ECDSA_P256_SHA384: &dyn SignatureVerificationAlgorithm = &BlazeVerifyAlg {
    public_key_alg_id: alg_id::ECDSA_P256,
    signature_alg_id: alg_id::ECDSA_SHA384,
    kind: VerifyKind::EcdsaP256Sha384,
};
static VERIFY_ECDSA_P384_SHA256: &dyn SignatureVerificationAlgorithm = &BlazeVerifyAlg {
    public_key_alg_id: alg_id::ECDSA_P384,
    signature_alg_id: alg_id::ECDSA_SHA256,
    kind: VerifyKind::EcdsaP384Sha256,
};
static VERIFY_ECDSA_P384_SHA384: &dyn SignatureVerificationAlgorithm = &BlazeVerifyAlg {
    public_key_alg_id: alg_id::ECDSA_P384,
    signature_alg_id: alg_id::ECDSA_SHA384,
    kind: VerifyKind::EcdsaP384Sha384,
};
static VERIFY_ED25519: &dyn SignatureVerificationAlgorithm = &BlazeVerifyAlg {
    public_key_alg_id: alg_id::ED25519,
    signature_alg_id: alg_id::ED25519,
    kind: VerifyKind::Ed25519,
};
static VERIFY_RSA_PSS_SHA256: &dyn SignatureVerificationAlgorithm = &BlazeVerifyAlg {
    public_key_alg_id: alg_id::RSA_ENCRYPTION,
    signature_alg_id: alg_id::RSA_PSS_SHA256,
    kind: VerifyKind::RsaPss(RsaHash::Sha256),
};
static VERIFY_RSA_PSS_SHA384: &dyn SignatureVerificationAlgorithm = &BlazeVerifyAlg {
    public_key_alg_id: alg_id::RSA_ENCRYPTION,
    signature_alg_id: alg_id::RSA_PSS_SHA384,
    kind: VerifyKind::RsaPss(RsaHash::Sha384),
};
static VERIFY_RSA_PSS_SHA512: &dyn SignatureVerificationAlgorithm = &BlazeVerifyAlg {
    public_key_alg_id: alg_id::RSA_ENCRYPTION,
    signature_alg_id: alg_id::RSA_PSS_SHA512,
    kind: VerifyKind::RsaPss(RsaHash::Sha512),
};
static VERIFY_RSA_PKCS1_SHA256: &dyn SignatureVerificationAlgorithm = &BlazeVerifyAlg {
    public_key_alg_id: alg_id::RSA_ENCRYPTION,
    signature_alg_id: alg_id::RSA_PKCS1_SHA256,
    kind: VerifyKind::RsaPkcs1(RsaHash::Sha256),
};
static VERIFY_RSA_PKCS1_SHA384: &dyn SignatureVerificationAlgorithm = &BlazeVerifyAlg {
    public_key_alg_id: alg_id::RSA_ENCRYPTION,
    signature_alg_id: alg_id::RSA_PKCS1_SHA384,
    kind: VerifyKind::RsaPkcs1(RsaHash::Sha384),
};
static VERIFY_RSA_PKCS1_SHA512: &dyn SignatureVerificationAlgorithm = &BlazeVerifyAlg {
    public_key_alg_id: alg_id::RSA_ENCRYPTION,
    signature_alg_id: alg_id::RSA_PKCS1_SHA512,
    kind: VerifyKind::RsaPkcs1(RsaHash::Sha512),
};
static VERIFY_RSA_PKCS1_SHA256_ABSENT: &dyn SignatureVerificationAlgorithm = &BlazeVerifyAlg {
    public_key_alg_id: alg_id::RSA_ENCRYPTION,
    signature_alg_id: ALG_RSA_PKCS1_SHA256_ABSENT_PARAMS,
    kind: VerifyKind::RsaPkcs1(RsaHash::Sha256),
};
static VERIFY_RSA_PKCS1_SHA384_ABSENT: &dyn SignatureVerificationAlgorithm = &BlazeVerifyAlg {
    public_key_alg_id: alg_id::RSA_ENCRYPTION,
    signature_alg_id: ALG_RSA_PKCS1_SHA384_ABSENT_PARAMS,
    kind: VerifyKind::RsaPkcs1(RsaHash::Sha384),
};
static VERIFY_RSA_PKCS1_SHA512_ABSENT: &dyn SignatureVerificationAlgorithm = &BlazeVerifyAlg {
    public_key_alg_id: alg_id::RSA_ENCRYPTION,
    signature_alg_id: ALG_RSA_PKCS1_SHA512_ABSENT_PARAMS,
    kind: VerifyKind::RsaPkcs1(RsaHash::Sha512),
};

static SUPPORTED_SIG_ALGS: WebPkiSupportedAlgorithms = WebPkiSupportedAlgorithms {
    all: &[
        VERIFY_ECDSA_P256_SHA256,
        VERIFY_ECDSA_P256_SHA384,
        VERIFY_ECDSA_P384_SHA256,
        VERIFY_ECDSA_P384_SHA384,
        VERIFY_ED25519,
        VERIFY_RSA_PSS_SHA256,
        VERIFY_RSA_PSS_SHA384,
        VERIFY_RSA_PSS_SHA512,
        VERIFY_RSA_PKCS1_SHA256,
        VERIFY_RSA_PKCS1_SHA384,
        VERIFY_RSA_PKCS1_SHA512,
        VERIFY_RSA_PKCS1_SHA256_ABSENT,
        VERIFY_RSA_PKCS1_SHA384_ABSENT,
        VERIFY_RSA_PKCS1_SHA512_ABSENT,
    ],
    mapping: &[
        (
            SignatureScheme::ECDSA_NISTP384_SHA384,
            &[VERIFY_ECDSA_P384_SHA384, VERIFY_ECDSA_P256_SHA384],
        ),
        (
            SignatureScheme::ECDSA_NISTP256_SHA256,
            &[VERIFY_ECDSA_P256_SHA256, VERIFY_ECDSA_P384_SHA256],
        ),
        (SignatureScheme::ED25519, &[VERIFY_ED25519]),
        (SignatureScheme::RSA_PSS_SHA512, &[VERIFY_RSA_PSS_SHA512]),
        (SignatureScheme::RSA_PSS_SHA384, &[VERIFY_RSA_PSS_SHA384]),
        (SignatureScheme::RSA_PSS_SHA256, &[VERIFY_RSA_PSS_SHA256]),
        (SignatureScheme::RSA_PKCS1_SHA512, &[VERIFY_RSA_PKCS1_SHA512]),
        (SignatureScheme::RSA_PKCS1_SHA384, &[VERIFY_RSA_PKCS1_SHA384]),
        (SignatureScheme::RSA_PKCS1_SHA256, &[VERIFY_RSA_PKCS1_SHA256]),
    ],
};

// ---------------------------------------------------------------------------
// Pure-Rust `KeyProvider` (ECDSA P-256, ECDSA P-384, Ed25519, RSA)
// ---------------------------------------------------------------------------

fn encode_spki(alg: &AlgorithmIdentifier, pub_key_bytes: &[u8]) -> SubjectPublicKeyInfoDer<'static> {
    fn write_len(out: &mut [u8], pos: &mut usize, len: usize) {
        if len < 128 {
            out[*pos] = u8::try_from(len).unwrap_or(0);
            *pos += 1;
        } else if len < 256 {
            out[*pos] = 0x81;
            out[*pos + 1] = u8::try_from(len).unwrap_or(0);
            *pos += 2;
        } else {
            out[*pos] = 0x82;
            out[*pos + 1] = u8::try_from(len >> 8).unwrap_or(0);
            out[*pos + 2] = u8::try_from(len & 0xff).unwrap_or(0);
            *pos += 3;
        }
    }

    fn tlv_len(body_len: usize) -> usize {
        let len_bytes = if body_len < 128 { 1 } else if body_len < 256 { 2 } else { 3 };
        1 + len_bytes + body_len
    }

    let alg_bytes = alg.as_ref();
    let alg_tlv_len = tlv_len(alg_bytes.len());
    let bit_body_len = 1 + pub_key_bytes.len();
    let bit_tlv_len = tlv_len(bit_body_len);
    let spki_body_len = alg_tlv_len + bit_tlv_len;
    let total_len = tlv_len(spki_body_len);

    let mut out = vec![0u8; total_len];
    let mut pos = 0usize;
    out[pos] = 0x30;
    pos += 1;
    write_len(&mut out, &mut pos, spki_body_len);

    out[pos] = 0x30;
    pos += 1;
    write_len(&mut out, &mut pos, alg_bytes.len());
    out[pos..pos + alg_bytes.len()].copy_from_slice(alg_bytes);
    pos += alg_bytes.len();

    out[pos] = 0x03;
    pos += 1;
    write_len(&mut out, &mut pos, bit_body_len);
    out[pos] = 0x00; // 0 unused bits
    pos += 1;
    out[pos..pos + pub_key_bytes.len()].copy_from_slice(pub_key_bytes);
    SubjectPublicKeyInfoDer::from(out)
}

#[derive(Debug)]
struct BlazeKeyProvider;

impl KeyProvider for BlazeKeyProvider {
    fn load_private_key(
        &self,
        key_der: PrivateKeyDer<'static>,
    ) -> Result<Arc<dyn SigningKey>, Error> {
        match &key_der {
            PrivateKeyDer::Pkcs1(pkcs1) => {
                if let Ok(rsa) = RsaSigningKey::from_pkcs1_der(pkcs1.secret_pkcs1_der()) {
                    return Ok(Arc::new(RustlsRsaKey(Arc::new(rsa))));
                }
            }
            PrivateKeyDer::Sec1(sec1) => {
                if let Ok(p256) = P256SigningKey::from_sec1_der(sec1.secret_sec1_der()) {
                    return Ok(Arc::new(RustlsP256Key(Arc::new(p256))));
                }
                if let Ok(p384) = P384SigningKey::from_sec1_der(sec1.secret_sec1_der()) {
                    return Ok(Arc::new(RustlsP384Key(Arc::new(p384))));
                }
            }
            PrivateKeyDer::Pkcs8(pkcs8) => {
                let bytes = pkcs8.secret_pkcs8_der();
                if let Ok(p256) = P256SigningKey::from_pkcs8_der(bytes) {
                    return Ok(Arc::new(RustlsP256Key(Arc::new(p256))));
                }
                if let Ok(p384) = P384SigningKey::from_pkcs8_der(bytes) {
                    return Ok(Arc::new(RustlsP384Key(Arc::new(p384))));
                }
                if let Ok(ed) = Ed25519SigningKey::from_pkcs8_der(bytes) {
                    return Ok(Arc::new(RustlsEd25519Key(Arc::new(ed))));
                }
                if let Ok(rsa) = RsaSigningKey::from_pkcs8_der(bytes) {
                    return Ok(Arc::new(RustlsRsaKey(Arc::new(rsa))));
                }
            }
            _ => {}
        }
        Err(general_err("failed to parse private key as ECDSA P-256/P-384, Ed25519, or RSA"))
    }
}

#[derive(Debug)]
struct RustlsP256Key(Arc<P256SigningKey>);

impl SigningKey for RustlsP256Key {
    fn choose_scheme(&self, offered: &[SignatureScheme]) -> Option<Box<dyn Signer>> {
        if offered.contains(&SignatureScheme::ECDSA_NISTP256_SHA256) {
            Some(Box::new(RustlsP256Signer(Arc::clone(&self.0))))
        } else {
            None
        }
    }

    fn public_key(&self) -> Option<SubjectPublicKeyInfoDer<'_>> {
        Some(encode_spki(&alg_id::ECDSA_P256, self.0.public_key_uncompressed()))
    }

    fn algorithm(&self) -> SignatureAlgorithm {
        SignatureAlgorithm::ECDSA
    }
}

#[derive(Debug)]
struct RustlsP256Signer(Arc<P256SigningKey>);

impl Signer for RustlsP256Signer {
    fn sign(&self, message: &[u8]) -> Result<Vec<u8>, Error> {
        let (buf, len) = self.0.sign_sha256_der(message);
        Ok(buf[..len].to_vec())
    }

    fn scheme(&self) -> SignatureScheme {
        SignatureScheme::ECDSA_NISTP256_SHA256
    }
}

#[derive(Debug)]
struct RustlsP384Key(Arc<P384SigningKey>);

impl SigningKey for RustlsP384Key {
    fn choose_scheme(&self, offered: &[SignatureScheme]) -> Option<Box<dyn Signer>> {
        if offered.contains(&SignatureScheme::ECDSA_NISTP384_SHA384) {
            Some(Box::new(RustlsP384Signer(Arc::clone(&self.0))))
        } else {
            None
        }
    }

    fn public_key(&self) -> Option<SubjectPublicKeyInfoDer<'_>> {
        Some(encode_spki(&alg_id::ECDSA_P384, self.0.public_key_uncompressed()))
    }

    fn algorithm(&self) -> SignatureAlgorithm {
        SignatureAlgorithm::ECDSA
    }
}

#[derive(Debug)]
struct RustlsP384Signer(Arc<P384SigningKey>);

impl Signer for RustlsP384Signer {
    fn sign(&self, message: &[u8]) -> Result<Vec<u8>, Error> {
        let (buf, len) = self.0.sign_sha384_der(message);
        Ok(buf[..len].to_vec())
    }

    fn scheme(&self) -> SignatureScheme {
        SignatureScheme::ECDSA_NISTP384_SHA384
    }
}

#[derive(Debug)]
struct RustlsEd25519Key(Arc<Ed25519SigningKey>);

impl SigningKey for RustlsEd25519Key {
    fn choose_scheme(&self, offered: &[SignatureScheme]) -> Option<Box<dyn Signer>> {
        if offered.contains(&SignatureScheme::ED25519) {
            Some(Box::new(RustlsEd25519Signer(Arc::clone(&self.0))))
        } else {
            None
        }
    }

    fn public_key(&self) -> Option<SubjectPublicKeyInfoDer<'_>> {
        Some(encode_spki(&alg_id::ED25519, self.0.public_key()))
    }

    fn algorithm(&self) -> SignatureAlgorithm {
        SignatureAlgorithm::ED25519
    }
}

#[derive(Debug)]
struct RustlsEd25519Signer(Arc<Ed25519SigningKey>);

impl Signer for RustlsEd25519Signer {
    fn sign(&self, message: &[u8]) -> Result<Vec<u8>, Error> {
        Ok(self.0.sign(message).to_vec())
    }

    fn scheme(&self) -> SignatureScheme {
        SignatureScheme::ED25519
    }
}

static ALL_RSA_SCHEMES: &[SignatureScheme] = &[
    SignatureScheme::RSA_PSS_SHA512,
    SignatureScheme::RSA_PSS_SHA384,
    SignatureScheme::RSA_PSS_SHA256,
    SignatureScheme::RSA_PKCS1_SHA512,
    SignatureScheme::RSA_PKCS1_SHA384,
    SignatureScheme::RSA_PKCS1_SHA256,
];

#[derive(Debug)]
struct RustlsRsaKey(Arc<RsaSigningKey>);

impl SigningKey for RustlsRsaKey {
    fn choose_scheme(&self, offered: &[SignatureScheme]) -> Option<Box<dyn Signer>> {
        ALL_RSA_SCHEMES
            .iter()
            .find(|scheme| offered.contains(scheme))
            .map(|&scheme| Box::new(RustlsRsaSigner { key: Arc::clone(&self.0), scheme }) as Box<dyn Signer>)
    }

    fn public_key(&self) -> Option<SubjectPublicKeyInfoDer<'_>> {
        Some(encode_spki(&alg_id::RSA_ENCRYPTION, self.0.public_key_pkcs1_der()))
    }

    fn algorithm(&self) -> SignatureAlgorithm {
        SignatureAlgorithm::RSA
    }
}

#[derive(Debug)]
struct RustlsRsaSigner {
    key: Arc<RsaSigningKey>,
    scheme: SignatureScheme,
}

impl Signer for RustlsRsaSigner {
    fn sign(&self, message: &[u8]) -> Result<Vec<u8>, Error> {
        let mut sig = vec![0u8; self.key.modulus_len()];
        let sign_err = |_| general_err("RSA signing failed");
        match self.scheme {
            SignatureScheme::RSA_PKCS1_SHA256 => {
                self.key.sign_pkcs1v15(RsaHash::Sha256, message, &mut sig).map_err(sign_err)?;
            }
            SignatureScheme::RSA_PKCS1_SHA384 => {
                self.key.sign_pkcs1v15(RsaHash::Sha384, message, &mut sig).map_err(sign_err)?;
            }
            SignatureScheme::RSA_PKCS1_SHA512 => {
                self.key.sign_pkcs1v15(RsaHash::Sha512, message, &mut sig).map_err(sign_err)?;
            }
            SignatureScheme::RSA_PSS_SHA256 => {
                let mut salt = [0u8; 32];
                fill_random(&mut salt)?;
                self.key.sign_pss(RsaHash::Sha256, message, &salt, &mut sig).map_err(sign_err)?;
            }
            SignatureScheme::RSA_PSS_SHA384 => {
                let mut salt = [0u8; 48];
                fill_random(&mut salt)?;
                self.key.sign_pss(RsaHash::Sha384, message, &salt, &mut sig).map_err(sign_err)?;
            }
            SignatureScheme::RSA_PSS_SHA512 => {
                let mut salt = [0u8; 64];
                fill_random(&mut salt)?;
                self.key.sign_pss(RsaHash::Sha512, message, &salt, &mut sig).map_err(sign_err)?;
            }
            _ => return Err(general_err("unsupported RSA scheme")),
        }
        Ok(sig)
    }

    fn scheme(&self) -> SignatureScheme {
        self.scheme
    }
}

// ---------------------------------------------------------------------------
// Pure ML-KEM-768 SupportedKxGroup
// ---------------------------------------------------------------------------

#[derive(Debug)]
struct MlKem768Group;

struct ActiveMlKem768 {
    decap_key: MlKem768DecapKey,
    encap_key: MlKem768EncapKey,
}

impl SupportedKxGroup for MlKem768Group {
    fn start(&self) -> Result<Box<dyn ActiveKeyExchange>, Error> {
        let mut d = [0u8; 32];
        let mut z = [0u8; 32];
        fill_random(&mut d)?;
        fill_random(&mut z)?;
        let kp = MlKem768KeyPair::generate(d, z);
        zeroize_bytes(&mut d);
        zeroize_bytes(&mut z);
        let (encap_key, decap_key) = kp.into_parts();
        Ok(Box::new(ActiveMlKem768 { decap_key, encap_key }))
    }

    fn start_and_complete(&self, client_share: &[u8]) -> Result<CompletedKeyExchange, Error> {
        let ek = MlKem768EncapKey::from_bytes(client_share).map_err(|_| INVALID_KEY_SHARE)?;
        let mut m = [0u8; 32];
        fill_random(&mut m)?;
        let (ct, ss) = ek.encapsulate(m);
        zeroize_bytes(&mut m);
        Ok(CompletedKeyExchange {
            group: NamedGroup::MLKEM768,
            pub_key: ct.as_bytes().to_vec(),
            secret: RustlsSharedSecret::from(ss.as_bytes().as_slice()),
        })
    }

    fn ffdhe_group(&self) -> Option<FfdheGroup<'static>> {
        None
    }

    fn name(&self) -> NamedGroup {
        NamedGroup::MLKEM768
    }

    fn usable_for_version(&self, version: ProtocolVersion) -> bool {
        version == ProtocolVersion::TLSv1_3
    }
}

impl ActiveKeyExchange for ActiveMlKem768 {
    fn complete(self: Box<Self>, peer_pub_key: &[u8]) -> Result<RustlsSharedSecret, Error> {
        let ct = MlKem768Ciphertext::from_bytes(peer_pub_key).map_err(|_| INVALID_KEY_SHARE)?;
        let ss = self.decap_key.decapsulate(&ct);
        Ok(RustlsSharedSecret::from(ss.as_bytes().as_slice()))
    }

    fn pub_key(&self) -> &[u8] {
        self.encap_key.as_bytes()
    }

    fn ffdhe_group(&self) -> Option<FfdheGroup<'static>> {
        None
    }

    fn group(&self) -> NamedGroup {
        NamedGroup::MLKEM768
    }
}

// ---------------------------------------------------------------------------
// Pure ML-KEM-1024 SupportedKxGroup
// ---------------------------------------------------------------------------

#[derive(Debug)]
struct MlKem1024Group;

struct ActiveMlKem1024 {
    decap_key: MlKem1024DecapKey,
    encap_key: MlKem1024EncapKey,
}

impl SupportedKxGroup for MlKem1024Group {
    fn start(&self) -> Result<Box<dyn ActiveKeyExchange>, Error> {
        let mut d = [0u8; 32];
        let mut z = [0u8; 32];
        fill_random(&mut d)?;
        fill_random(&mut z)?;
        let kp = MlKem1024KeyPair::generate(d, z);
        zeroize_bytes(&mut d);
        zeroize_bytes(&mut z);
        let (encap_key, decap_key) = kp.into_parts();
        Ok(Box::new(ActiveMlKem1024 { decap_key, encap_key }))
    }

    fn start_and_complete(&self, client_share: &[u8]) -> Result<CompletedKeyExchange, Error> {
        let ek = MlKem1024EncapKey::from_bytes(client_share).map_err(|_| INVALID_KEY_SHARE)?;
        let mut m = [0u8; 32];
        fill_random(&mut m)?;
        let (ct, ss) = ek.encapsulate(m);
        zeroize_bytes(&mut m);
        Ok(CompletedKeyExchange {
            group: NamedGroup::MLKEM1024,
            pub_key: ct.as_bytes().to_vec(),
            secret: RustlsSharedSecret::from(ss.as_bytes().as_slice()),
        })
    }

    fn ffdhe_group(&self) -> Option<FfdheGroup<'static>> {
        None
    }

    fn name(&self) -> NamedGroup {
        NamedGroup::MLKEM1024
    }

    fn usable_for_version(&self, version: ProtocolVersion) -> bool {
        version == ProtocolVersion::TLSv1_3
    }
}

impl ActiveKeyExchange for ActiveMlKem1024 {
    fn complete(self: Box<Self>, peer_pub_key: &[u8]) -> Result<RustlsSharedSecret, Error> {
        let ct = MlKem1024Ciphertext::from_bytes(peer_pub_key).map_err(|_| INVALID_KEY_SHARE)?;
        let ss = self.decap_key.decapsulate(&ct);
        Ok(RustlsSharedSecret::from(ss.as_bytes().as_slice()))
    }

    fn pub_key(&self) -> &[u8] {
        self.encap_key.as_bytes()
    }

    fn ffdhe_group(&self) -> Option<FfdheGroup<'static>> {
        None
    }

    fn group(&self) -> NamedGroup {
        NamedGroup::MLKEM1024
    }
}

// ---------------------------------------------------------------------------
// Hybrid SupportedKxGroup (draft-ietf-tls-ecdhe-mlkem)
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, Debug)]
struct HybridLayout {
    classical_share_len: usize,
    post_quantum_client_share_len: usize,
    post_quantum_server_share_len: usize,
    post_quantum_first: bool,
}

impl HybridLayout {
    fn split_client_share<'a>(&self, share: &'a [u8]) -> Option<(&'a [u8], &'a [u8])> {
        self.split(share, self.post_quantum_client_share_len)
    }

    fn split_server_share<'a>(&self, share: &'a [u8]) -> Option<(&'a [u8], &'a [u8])> {
        self.split(share, self.post_quantum_server_share_len)
    }

    fn split<'a>(&self, share: &'a [u8], pq_len: usize) -> Option<(&'a [u8], &'a [u8])> {
        if share.len() != self.classical_share_len + pq_len {
            return None;
        }
        if self.post_quantum_first {
            share.split_at_checked(pq_len)
        } else {
            let (classical, pq) = share.split_at_checked(self.classical_share_len)?;
            Some((pq, classical))
        }
    }

    fn concat(&self, post_quantum: &[u8], classical: &[u8]) -> Vec<u8> {
        let mut out = Vec::with_capacity(post_quantum.len() + classical.len());
        if self.post_quantum_first {
            out.extend_from_slice(post_quantum);
            out.extend_from_slice(classical);
        } else {
            out.extend_from_slice(classical);
            out.extend_from_slice(post_quantum);
        }
        out
    }
}

#[derive(Debug)]
struct HybridGroup {
    classical: &'static dyn SupportedKxGroup,
    post_quantum: &'static dyn SupportedKxGroup,
    name: NamedGroup,
    layout: HybridLayout,
}

struct ActiveHybrid {
    classical: Box<dyn ActiveKeyExchange>,
    post_quantum: Box<dyn ActiveKeyExchange>,
    name: NamedGroup,
    layout: HybridLayout,
    combined_pub_key: Vec<u8>,
}

impl SupportedKxGroup for HybridGroup {
    fn start(&self) -> Result<Box<dyn ActiveKeyExchange>, Error> {
        let classical = self.classical.start()?;
        let post_quantum = self.post_quantum.start()?;
        let combined_pub_key = self.layout.concat(post_quantum.pub_key(), classical.pub_key());
        Ok(Box::new(ActiveHybrid {
            classical,
            post_quantum,
            name: self.name,
            layout: self.layout,
            combined_pub_key,
        }))
    }

    fn start_and_complete(&self, client_share: &[u8]) -> Result<CompletedKeyExchange, Error> {
        let (pq_share, cl_share) =
            self.layout.split_client_share(client_share).ok_or(INVALID_KEY_SHARE)?;
        let cl = self.classical.start_and_complete(cl_share)?;
        let pq = self.post_quantum.start_and_complete(pq_share)?;

        let combined_pub_key = self.layout.concat(&pq.pub_key, &cl.pub_key);
        let secret = self.layout.concat(pq.secret.secret_bytes(), cl.secret.secret_bytes());

        Ok(CompletedKeyExchange {
            group: self.name,
            pub_key: combined_pub_key,
            secret: RustlsSharedSecret::from(secret),
        })
    }

    fn ffdhe_group(&self) -> Option<FfdheGroup<'static>> {
        None
    }

    fn name(&self) -> NamedGroup {
        self.name
    }

    fn usable_for_version(&self, version: ProtocolVersion) -> bool {
        version == ProtocolVersion::TLSv1_3
    }
}

impl ActiveKeyExchange for ActiveHybrid {
    fn complete(self: Box<Self>, peer_pub_key: &[u8]) -> Result<RustlsSharedSecret, Error> {
        let (pq_share, cl_share) =
            self.layout.split_server_share(peer_pub_key).ok_or(INVALID_KEY_SHARE)?;
        let cl = self.classical.complete(cl_share)?;
        let pq = self.post_quantum.complete(pq_share)?;
        let secret = self.layout.concat(pq.secret_bytes(), cl.secret_bytes());
        Ok(RustlsSharedSecret::from(secret))
    }

    fn hybrid_component(&self) -> Option<(NamedGroup, &[u8])> {
        Some((self.classical.group(), self.classical.pub_key()))
    }

    fn complete_hybrid_component(
        self: Box<Self>,
        peer_pub_key: &[u8],
    ) -> Result<RustlsSharedSecret, Error> {
        self.classical.complete(peer_pub_key)
    }

    fn pub_key(&self) -> &[u8] {
        &self.combined_pub_key
    }

    fn ffdhe_group(&self) -> Option<FfdheGroup<'static>> {
        None
    }

    fn group(&self) -> NamedGroup {
        self.name
    }
}

/// Stand-alone FIPS 203 ML-KEM-768 TLS 1.3 key exchange group (`NamedGroup::MLKEM768`).
pub static MLKEM768: &dyn SupportedKxGroup = &MlKem768Group;

/// Stand-alone FIPS 203 ML-KEM-1024 TLS 1.3 key exchange group (`NamedGroup::MLKEM1024`).
pub static MLKEM1024: &dyn SupportedKxGroup = &MlKem1024Group;

/// Hybrid `X25519MLKEM768` TLS 1.3 key exchange group (`draft-ietf-tls-ecdhe-mlkem`,
/// ML-KEM-768 share first).
pub static X25519MLKEM768: &dyn SupportedKxGroup = &HybridGroup {
    classical: kx_group::X25519,
    post_quantum: MLKEM768,
    name: NamedGroup::X25519MLKEM768,
    layout: HybridLayout {
        classical_share_len: X25519_SHARE_LEN,
        post_quantum_client_share_len: MLKEM768_EK_LEN,
        post_quantum_server_share_len: MLKEM768_CT_LEN,
        post_quantum_first: true,
    },
};

/// Hybrid `secp256r1MLKEM768` TLS 1.3 key exchange group (`draft-ietf-tls-ecdhe-mlkem`,
/// classical P-256 share first).
pub static SECP256R1MLKEM768: &dyn SupportedKxGroup = &HybridGroup {
    classical: kx_group::SECP256R1,
    post_quantum: MLKEM768,
    name: NamedGroup::secp256r1MLKEM768,
    layout: HybridLayout {
        classical_share_len: SECP256R1_SHARE_LEN,
        post_quantum_client_share_len: MLKEM768_EK_LEN,
        post_quantum_server_share_len: MLKEM768_CT_LEN,
        post_quantum_first: false,
    },
};

// ---------------------------------------------------------------------------
// Blaze 4-Family Quad-Hybrid TLS 1.3 Group (`0xFE01`)
// ---------------------------------------------------------------------------

const QUAD_CLIENT_SHARE_LEN: usize =
    MLKEM768_EK_LEN + X25519_SHARE_LEN + FRODO976_PK_LEN + HQC128_PK_LEN;
const QUAD_SERVER_SHARE_LEN: usize =
    MLKEM768_CT_LEN + X25519_SHARE_LEN + FRODO976_CT_LEN + HQC128_CT_LEN;

#[derive(Debug)]
struct BlazeQuadHybridGroup;

struct ZeroizingFrodoSk(Box<[u8; FRODO976_SK_LEN]>);

impl Drop for ZeroizingFrodoSk {
    fn drop(&mut self) {
        zeroize_bytes(self.0.as_mut());
    }
}

struct ActiveBlazeQuadHybrid {
    x25519: Box<dyn ActiveKeyExchange>,
    mlkem_dk: MlKem768DecapKey,
    frodo_sk: ZeroizingFrodoSk,
    hqc_sk: Box<Hqc128SecretKey>,
    combined_pub_key: Vec<u8>,
}

impl SupportedKxGroup for BlazeQuadHybridGroup {
    fn start(&self) -> Result<Box<dyn ActiveKeyExchange>, Error> {
        let x25519 = kx_group::X25519.start()?;

        let mut ml_d = [0u8; 32];
        let mut ml_z = [0u8; 32];
        fill_random(&mut ml_d)?;
        fill_random(&mut ml_z)?;
        let ml_kp = MlKem768KeyPair::generate(ml_d, ml_z);
        zeroize_bytes(&mut ml_d);
        zeroize_bytes(&mut ml_z);
        let (ml_ek, mlkem_dk) = ml_kp.into_parts();

        let mut frodo_seed = [0u8; FRODO976_KEYGEN_SEED_LEN];
        fill_random(&mut frodo_seed)?;
        let mut frodo_pk = Box::new([0u8; FRODO976_PK_LEN]);
        let mut frodo_sk = Box::new([0u8; FRODO976_SK_LEN]);
        frodo_keygen_into(&frodo_seed, &mut frodo_pk, &mut frodo_sk);
        zeroize_bytes(&mut frodo_seed);

        let mut hqc_seed = [0u8; HQC128_KEYGEN_SEED_LEN];
        fill_random(&mut hqc_seed)?;
        let hqc_kp = Hqc128KeyPair::generate(&hqc_seed);
        zeroize_bytes(&mut hqc_seed);
        let hqc_pk_bytes = *hqc_kp.public_key().as_bytes();
        let hqc_sk = Box::new(
            Hqc128SecretKey::from_bytes(hqc_kp.secret_key().as_bytes())
                .map_err(|_| INVALID_KEY_SHARE)?,
        );

        let mut combined_pub_key = Vec::with_capacity(QUAD_CLIENT_SHARE_LEN);
        combined_pub_key.extend_from_slice(ml_ek.as_bytes());
        combined_pub_key.extend_from_slice(x25519.pub_key());
        combined_pub_key.extend_from_slice(frodo_pk.as_ref());
        combined_pub_key.extend_from_slice(&hqc_pk_bytes);

        Ok(Box::new(ActiveBlazeQuadHybrid {
            x25519,
            mlkem_dk,
            frodo_sk: ZeroizingFrodoSk(frodo_sk),
            hqc_sk,
            combined_pub_key,
        }))
    }

    fn start_and_complete(&self, client_share: &[u8]) -> Result<CompletedKeyExchange, Error> {
        if client_share.len() != QUAD_CLIENT_SHARE_LEN {
            return Err(INVALID_KEY_SHARE);
        }
        let (ml_ek_slice, rest) =
            client_share.split_at_checked(MLKEM768_EK_LEN).ok_or(INVALID_KEY_SHARE)?;
        let (x25519_slice, rest) =
            rest.split_at_checked(X25519_SHARE_LEN).ok_or(INVALID_KEY_SHARE)?;
        let (frodo_pk_slice, hqc_pk_slice) =
            rest.split_at_checked(FRODO976_PK_LEN).ok_or(INVALID_KEY_SHARE)?;

        let ml_ek = MlKem768EncapKey::from_bytes(ml_ek_slice).map_err(|_| INVALID_KEY_SHARE)?;
        let frodo_pk: &[u8; FRODO976_PK_LEN] =
            frodo_pk_slice.try_into().map_err(|_| INVALID_KEY_SHARE)?;
        let hqc_pk = Hqc128PublicKey::from_bytes(hqc_pk_slice).map_err(|_| INVALID_KEY_SHARE)?;

        let x_done = kx_group::X25519.start_and_complete(x25519_slice)?;

        let mut ml_m = [0u8; 32];
        fill_random(&mut ml_m)?;
        let (ml_ct, ml_ss) = ml_ek.encapsulate(ml_m);
        zeroize_bytes(&mut ml_m);

        let mut frodo_mu = [0u8; FRODO976_ENCAPS_SEED_LEN];
        fill_random(&mut frodo_mu)?;
        let mut frodo_ct = Box::new([0u8; FRODO976_CT_LEN]);
        let frodo_ss = frodo_encapsulate_ss32_into(frodo_pk, &frodo_mu, &mut frodo_ct);
        zeroize_bytes(&mut frodo_mu);

        let mut hqc_rand = [0u8; HQC128_ENCAPS_SEED_LEN];
        fill_random(&mut hqc_rand)?;
        let (hqc_ct, hqc_ss) = hqc_pk.encapsulate(&hqc_rand);
        zeroize_bytes(&mut hqc_rand);

        let mut pub_key = Vec::with_capacity(QUAD_SERVER_SHARE_LEN);
        pub_key.extend_from_slice(ml_ct.as_bytes());
        pub_key.extend_from_slice(&x_done.pub_key);
        pub_key.extend_from_slice(frodo_ct.as_ref());
        pub_key.extend_from_slice(hqc_ct.as_bytes());

        let mut secret = Vec::with_capacity(128);
        secret.extend_from_slice(ml_ss.as_bytes());
        secret.extend_from_slice(x_done.secret.secret_bytes());
        secret.extend_from_slice(frodo_ss.as_bytes());
        secret.extend_from_slice(hqc_ss.as_bytes());

        Ok(CompletedKeyExchange {
            group: BLAZE_QUAD_HYBRID_GROUP,
            pub_key,
            secret: RustlsSharedSecret::from(secret),
        })
    }

    fn ffdhe_group(&self) -> Option<FfdheGroup<'static>> {
        None
    }

    fn name(&self) -> NamedGroup {
        BLAZE_QUAD_HYBRID_GROUP
    }

    fn usable_for_version(&self, version: ProtocolVersion) -> bool {
        version == ProtocolVersion::TLSv1_3
    }
}

impl ActiveKeyExchange for ActiveBlazeQuadHybrid {
    fn complete(self: Box<Self>, peer_pub_key: &[u8]) -> Result<RustlsSharedSecret, Error> {
        if peer_pub_key.len() != QUAD_SERVER_SHARE_LEN {
            return Err(INVALID_KEY_SHARE);
        }
        let (ml_ct_slice, rest) =
            peer_pub_key.split_at_checked(MLKEM768_CT_LEN).ok_or(INVALID_KEY_SHARE)?;
        let (x25519_slice, rest) =
            rest.split_at_checked(X25519_SHARE_LEN).ok_or(INVALID_KEY_SHARE)?;
        let (frodo_ct_slice, hqc_ct_slice) =
            rest.split_at_checked(FRODO976_CT_LEN).ok_or(INVALID_KEY_SHARE)?;

        let ml_ct = MlKem768Ciphertext::from_bytes(ml_ct_slice).map_err(|_| INVALID_KEY_SHARE)?;
        let frodo_ct: &[u8; FRODO976_CT_LEN] =
            frodo_ct_slice.try_into().map_err(|_| INVALID_KEY_SHARE)?;
        let hqc_ct = Hqc128Ciphertext::from_bytes(hqc_ct_slice).map_err(|_| INVALID_KEY_SHARE)?;

        let ml_ss = self.mlkem_dk.decapsulate(&ml_ct);
        let frodo_ss = frodo_decapsulate_ss32(&self.frodo_sk.0, frodo_ct);
        let hqc_ss = self.hqc_sk.decapsulate(&hqc_ct);
        let x_ss = self.x25519.complete(x25519_slice)?;

        let mut secret = Vec::with_capacity(128);
        secret.extend_from_slice(ml_ss.as_bytes());
        secret.extend_from_slice(x_ss.secret_bytes());
        secret.extend_from_slice(frodo_ss.as_bytes());
        secret.extend_from_slice(hqc_ss.as_bytes());
        Ok(RustlsSharedSecret::from(secret))
    }

    fn pub_key(&self) -> &[u8] {
        &self.combined_pub_key
    }

    fn ffdhe_group(&self) -> Option<FfdheGroup<'static>> {
        None
    }

    fn group(&self) -> NamedGroup {
        BLAZE_QUAD_HYBRID_GROUP
    }
}

/// Blaze 4-family Quad-Hybrid TLS 1.3 key exchange group (`0xFE01`):
/// `X25519` (ECC) + `ML-KEM-768` (structured lattice) + `FrodoKEM-976` (unstructured LWE) +
/// `HQC-128` (error-correcting codes).
pub static BLAZE_QUAD_HYBRID: &dyn SupportedKxGroup = &BlazeQuadHybridGroup;

// ---------------------------------------------------------------------------
// Provider Constructors
// ---------------------------------------------------------------------------

const SUITES_256_FIRST: &[SupportedCipherSuite] = &[
    cipher_suite::TLS13_AES_256_GCM_SHA384,
    cipher_suite::TLS13_CHACHA20_POLY1305_SHA256,
    cipher_suite::TLS13_AES_128_GCM_SHA256,
    cipher_suite::TLS_ECDHE_ECDSA_WITH_AES_256_GCM_SHA384,
    cipher_suite::TLS_ECDHE_ECDSA_WITH_CHACHA20_POLY1305_SHA256,
    cipher_suite::TLS_ECDHE_RSA_WITH_AES_256_GCM_SHA384,
    cipher_suite::TLS_ECDHE_RSA_WITH_CHACHA20_POLY1305_SHA256,
    cipher_suite::TLS_ECDHE_ECDSA_WITH_AES_128_GCM_SHA256,
    cipher_suite::TLS_ECDHE_RSA_WITH_AES_128_GCM_SHA256,
];

const SUITES_TLS13_256_ONLY: &[SupportedCipherSuite] = &[
    cipher_suite::TLS13_AES_256_GCM_SHA384,
    cipher_suite::TLS13_CHACHA20_POLY1305_SHA256,
];

/// Default blaze post-quantum-preferred client `rustls::crypto::CryptoProvider` (100% pure Rust).
#[must_use]
pub fn default_provider() -> CryptoProvider {
    provider_with_policy(TlsPolicy::HybridPostQuantumPreferred)
}

/// Default blaze server `rustls::crypto::CryptoProvider` (100% pure Rust).
#[must_use]
pub fn default_server_provider() -> CryptoProvider {
    provider_with_policy(TlsPolicy::BlazeServerQuadHybridPreferred)
}

/// Pure-Rust classical-only `CryptoProvider` (`X25519`, `SECP384R1`, `SECP256R1`), useful for
/// interoperability and policy-enforcement tests.
#[must_use]
pub fn classical_provider() -> CryptoProvider {
    CryptoProvider {
        cipher_suites: SUITES_256_FIRST.to_vec(),
        kx_groups: vec![kx_group::X25519, kx_group::SECP384R1, kx_group::SECP256R1],
        signature_verification_algorithms: SUPPORTED_SIG_ALGS,
        secure_random: &BlazeRandom,
        key_provider: &BlazeKeyProvider,
    }
}

/// Build a pure-Rust `rustls::crypto::CryptoProvider` configured for `policy`.
#[must_use]
pub fn provider_with_policy(policy: TlsPolicy) -> CryptoProvider {
    let (kx_groups, cipher_suites) = match policy {
        TlsPolicy::HybridPostQuantumPreferred => (
            vec![
                X25519MLKEM768,
                BLAZE_QUAD_HYBRID,
                SECP256R1MLKEM768,
                MLKEM768,
                MLKEM1024,
                kx_group::X25519,
                kx_group::SECP384R1,
                kx_group::SECP256R1,
            ],
            SUITES_256_FIRST.to_vec(),
        ),
        TlsPolicy::BlazeServerQuadHybridPreferred => (
            vec![
                BLAZE_QUAD_HYBRID,
                X25519MLKEM768,
                SECP256R1MLKEM768,
                MLKEM768,
                MLKEM1024,
                kx_group::X25519,
                kx_group::SECP384R1,
                kx_group::SECP256R1,
            ],
            SUITES_256_FIRST.to_vec(),
        ),
        TlsPolicy::PostQuantumRequired => (
            vec![X25519MLKEM768, BLAZE_QUAD_HYBRID, SECP256R1MLKEM768, MLKEM768, MLKEM1024],
            SUITES_TLS13_256_ONLY.to_vec(),
        ),
        TlsPolicy::BlazeQuadHybridRequired => {
            (vec![BLAZE_QUAD_HYBRID], SUITES_TLS13_256_ONLY.to_vec())
        }
    };
    CryptoProvider {
        cipher_suites,
        kx_groups,
        signature_verification_algorithms: SUPPORTED_SIG_ALGS,
        secure_random: &BlazeRandom,
        key_provider: &BlazeKeyProvider,
    }
}

