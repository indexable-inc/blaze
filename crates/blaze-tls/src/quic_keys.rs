//! RFC 9001 QUIC packet/header protection keys and sans-IO TLS 1.3 QUIC handshake engines.
//!
//! Pure `#![no_std]`, zero-`unsafe`, zero-allocation, deterministic (explicit caller entropy
//! and explicit `now_unix_secs` timestamp).
//!
//! Provides:
//! - RFC 9001 §5.2 Initial secret derivation (`QUIC_V1_INITIAL_SALT`, `"client in"`, `"server in"`).
//! - RFC 9001 §5.8 QUIC v1 Retry Integrity Tag computation and verification.
//! - RFC 9001 §5.1 / §5.4 packet protection (`"quic key"`, `"quic iv"`, `"quic hp"`) and key
//!   update (`"quic ku"`), supporting `AES-128-GCM`, `AES-256-GCM`, and `ChaCha20-Poly1305`.
//! - Sans-IO [`QuicTlsClient`] and [`QuicTlsServer`] driving raw TLS 1.3 handshake messages
//!   over QUIC `CRYPTO` frames (RFC 9001 §4.1.3), including `quic_transport_parameters`
//!   (`0x0039`), ALPN negotiation, `X25519MLKEM768` post-quantum hybrid key exchange, and
//!   RFC 9001 §4.6 0-RTT PSK session tickets.

#![blaze::sans_io]

use core::fmt;

use blaze_pqc::aes_gcm::{
    AES_GCM_TAG_LEN, AES128_KEY_LEN, AES256_KEY_LEN, Aes128Gcm, Aes256Gcm, CHACHA20_KEY_LEN,
    ChaCha20Poly1305,
};
use blaze_pqc::ct::ct_eq_bytes;
use blaze_pqc::ml_kem::{
    MLKEM768_CT_LEN, MLKEM768_EK_LEN, MlKem768Ciphertext, MlKem768DecapKey, MlKem768KeyPair,
};
use blaze_pqc::x25519::{x25519_checked, x25519_public_key};
use blaze_pqc::zeroize_bytes;

use crate::error::{AlertDescription, HandshakeError, RecordError, TlsError};
use crate::handshake::{
    AlpnList, ClientEntropy, EXT_ALPN, EXT_COOKIE, EXT_EARLY_DATA, EXT_KEY_SHARE, EXT_PRE_SHARED_KEY,
    EXT_PSK_KEY_EXCHANGE_MODES, EXT_QUIC_TRANSPORT_PARAMETERS, EXT_SERVER_NAME,
    EXT_SIGNATURE_ALGORITHMS, EXT_SUPPORTED_GROUPS, EXT_SUPPORTED_VERSIONS,
    HELLO_RETRY_REQUEST_RANDOM, HT_CERTIFICATE, HT_CERTIFICATE_VERIFY, HT_CLIENT_HELLO,
    HT_ENCRYPTED_EXTENSIONS, HT_FINISHED, HT_NEW_SESSION_TICKET, HT_SERVER_HELLO, MAX_ALPN_LEN,
    NamedGroup, Reader, SeenExtensions, SignatureScheme, TLS_VERSION_13, TlsPolicy, Writer,
    check_downgrade_sentinel, verify_certificate_verify_sig,
};
use crate::key_schedule::{
    HashAlgorithm, KeySchedule, MAX_HASH_LEN, MasterSecret, SecretBytes, TranscriptHash,
    compute_finished_verify_data, derive_resumption_psk, derive_secret, hkdf_expand_label,
    hkdf_extract, verify_finished_mac,
};
use crate::record::{AEAD_TAG_LEN, CipherSuite, LEGACY_VERSION_TLS12};
use crate::server::{
    MAX_CERT_MSG_LEN, MAX_CERT_VERIFY_SIG_LEN, MAX_EE_MSG_LEN, MAX_SERVER_HELLO_LEN,
    MAX_SERVER_SHARE_LEN, ServerEntropy, TlsServerConfig, build_certificate_msg,
    build_certificate_verify_msg, build_encrypted_extensions, build_finished_msg,
    build_server_hello, parse_client_hello, server_key_agreement, server_suites_for_policy,
};
use crate::x509::{CertVerifier, OwnedPublicKey, ServerName};
use crate::{ByteBuf, TlsClientConfig, ZeroizeArray};

/// RFC 9001 §5.2 QUIC v1 Initial salt (`0x38762cf7f55934b34d179ae6a4c80cadccbb7f0a`).
pub const QUIC_V1_INITIAL_SALT: [u8; 20] = [
    0x38, 0x76, 0x2c, 0xf7, 0xf5, 0x59, 0x34, 0xb3, 0x4d, 0x17, 0x9a, 0xe6, 0xa4, 0xc8, 0x0c, 0xad,
    0xcc, 0xbb, 0x7f, 0x0a,
];

/// Compute the QUIC v1 Retry Integrity Tag (RFC 9001 §5.8).
///
/// Pass the original client-chosen destination CID and the exact Retry wire bytes
/// through the token, preserving the unused header bits. Returns `None` for a CID
/// over 20 bytes or a tagged packet exceeding the 65,527-byte UDP payload limit.
#[must_use]
pub fn compute_quic_retry_integrity_tag(
    odcid: &[u8],
    retry_packet_without_tag: &[u8],
) -> Option<[u8; AES_GCM_TAG_LEN]> {
    const MAX_PACKET: usize = 65_527 - AES_GCM_TAG_LEN;
    const MAX_CID: usize = 20;
    if odcid.len() > MAX_CID || retry_packet_without_tag.len() > MAX_PACKET {
        return None;
    }

    // GCM takes contiguous AAD. Keep the full UDP scratch space off the common path.
    #[inline(never)]
    fn seal<const N: usize>(odcid: &[u8], packet: &[u8]) -> Option<[u8; AES_GCM_TAG_LEN]> {
        const KEY: [u8; AES128_KEY_LEN] = [
            0xbe, 0x0c, 0x69, 0x0b, 0x9f, 0x66, 0x57, 0x5a,
            0x1d, 0x76, 0x6b, 0x54, 0xe3, 0x68, 0xc8, 0x4e,
        ];
        const NONCE: [u8; 12] = [
            0x46, 0x15, 0x99, 0xd3, 0x5d, 0x63, 0x2b, 0xf2, 0x23, 0x98, 0x25, 0xbb,
        ];
        let Ok(len) = u8::try_from(odcid.len()) else { return None };
        let mut aad = ByteBuf::<N>::new();
        if !aad.try_extend(&[len]) || !aad.try_extend(odcid) || !aad.try_extend(packet) {
            return None;
        }
        Some(Aes128Gcm::new(KEY).seal_in_place(NONCE, aad.as_slice(), &mut []))
    }

    if retry_packet_without_tag.len() <= 1_500 {
        seal::<{ 1 + MAX_CID + 1_500 }>(odcid, retry_packet_without_tag)
    } else {
        seal::<{ 1 + MAX_CID + MAX_PACKET }>(odcid, retry_packet_without_tag)
    }
}

/// Verify all 16 bytes of a QUIC v1 Retry tag in constant time for fixed input lengths.
/// The public Retry key binds this packet to the original DCID. Server identity
/// still requires the TLS handshake and authenticated transport parameters.
#[must_use]
pub fn verify_quic_retry_integrity_tag(
    odcid: &[u8],
    retry_packet_without_tag: &[u8],
    tag: &[u8],
) -> bool {
    if tag.len() != AES_GCM_TAG_LEN {
        return false;
    }
    match compute_quic_retry_integrity_tag(odcid, retry_packet_without_tag) {
        Some(expected) => ct_eq_bytes(&expected, tag).declassify_bool(),
        None => false,
    }
}

/// Maximum encoded QUIC transport parameters byte length carried in TLS extension `0x0039`.
pub const MAX_QUIC_TRANSPORT_PARAMS_LEN: usize = 256;

/// Maximum opaque server ticket blob length.
pub const MAX_OPAQUE_TICKET_LEN: usize = 304;

/// Maximum serialized [`QuicTicketData`] length.
pub const MAX_SERIALIZED_TICKET_LEN: usize = 832;

/// RFC 8446 §4.6.1 maximum permitted ticket lifetime (7 days in seconds).
const MAX_TICKET_LIFETIME_SECS: u32 = 604_800;

/// Maximum QUIC TLS handshake message reassembly buffer.
const QUIC_HS_BUF_CAP: usize = 8_192;

/// Maximum outbound QUIC Initial CRYPTO bytes in one step.
const QUIC_INIT_OUT_CAP: usize = 3_072;

/// Maximum outbound QUIC Handshake CRYPTO bytes in one step.
const QUIC_HS_OUT_CAP: usize = 6_144;

/// Maximum outbound QUIC 1-RTT CRYPTO bytes in one step (e.g. `NewSessionTicket`).
const QUIC_APP_OUT_CAP: usize = 1_024;

/// Domain-separation AAD for server-sealed stateless resumption tickets.
const SERVER_TICKET_AAD: &[u8] = b"blaze-quic-ticket-v1";

/// Magic header for serialized client [`QuicTicketData`].
const CLIENT_TICKET_MAGIC: [u8; 4] = *b"BQT1";

fn ticket_is_current(issued_unix_s: u64, lifetime_s: u32, now_unix_secs: u64) -> bool {
    lifetime_s > 0
        && lifetime_s <= MAX_TICKET_LIFETIME_SECS
        && now_unix_secs >= issued_unix_s
        && now_unix_secs - issued_unix_s <= u64::from(lifetime_s)
}

/// QUIC encryption level (RFC 9001 §2.1).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum QuicEncryptionLevel {
    Initial,
    ZeroRtt,
    Handshake,
    OneRtt,
}

/// Directional QUIC packet & header protection keys (RFC 9001 §5.1).
///
/// Redacts all key material in `Debug` and zeroizes on `Drop`.
pub struct QuicPacketKeys {
    suite: CipherSuite,
    key: SecretBytes,
    iv: [u8; 12],
    hp_key: SecretBytes,
}

impl QuicPacketKeys {
    /// Derive `quic key` and `quic iv` from a TLS 1.3 traffic secret (RFC 9001 §5.1).
    fn derive_packet_key_and_iv(
        suite: CipherSuite,
        secret: &SecretBytes,
    ) -> (SecretBytes, [u8; 12]) {
        let alg = suite.hash_algorithm();
        let key_len = suite.key_len();

        let mut key_buf = [0u8; 32];
        assert!(
            hkdf_expand_label(alg, secret.as_bytes(), b"quic key", &[], &mut key_buf[..key_len]),
            "HKDF-Expand-Label bounds exceeded"
        );
        let key = SecretBytes::from_slice(&key_buf[..key_len]);
        zeroize_bytes(&mut key_buf);

        let mut iv = [0u8; 12];
        assert!(
            hkdf_expand_label(alg, secret.as_bytes(), b"quic iv", &[], &mut iv),
            "HKDF-Expand-Label bounds exceeded"
        );

        (key, iv)
    }

    /// Derive `quic key`, `quic iv`, and `quic hp` from a TLS 1.3 traffic secret (RFC 9001 §5.1).
    #[must_use]
    pub fn from_secret(suite: CipherSuite, secret: &SecretBytes) -> Self {
        let (key, iv) = Self::derive_packet_key_and_iv(suite, secret);
        let alg = suite.hash_algorithm();
        let key_len = suite.key_len();

        let mut hp_buf = [0u8; 32];
        assert!(
            hkdf_expand_label(alg, secret.as_bytes(), b"quic hp", &[], &mut hp_buf[..key_len]),
            "HKDF-Expand-Label bounds exceeded"
        );
        let hp_key = SecretBytes::from_slice(&hp_buf[..key_len]);
        zeroize_bytes(&mut hp_buf);

        Self { suite, key, iv, hp_key }
    }

    /// Negotiated cipher suite.
    #[inline]
    #[must_use]
    pub const fn suite(&self) -> CipherSuite {
        self.suite
    }

    /// Compute RFC 9001 §5.3 packet nonce (`iv XOR padded_be(packet_number)`).
    #[inline]
    #[must_use]
    pub fn packet_nonce(&self, packet_number: u64) -> [u8; 12] {
        let mut nonce = self.iv;
        let pn = packet_number.to_be_bytes();
        for i in 0..8 {
            nonce[4 + i] ^= pn[i];
        }
        nonce
    }

    /// Encrypt `payload` in place with `aad` (unprotected QUIC packet header) and `packet_number`,
    /// returning the 16-byte AEAD authentication tag.
    #[must_use]
    pub fn seal_in_place(
        &self,
        packet_number: u64,
        aad: &[u8],
        payload: &mut [u8],
    ) -> [u8; AEAD_TAG_LEN] {
        let nonce = self.packet_nonce(packet_number);
        match self.suite {
            CipherSuite::TlsAes128GcmSha256 => {
                let mut k = [0u8; AES128_KEY_LEN];
                k.copy_from_slice(&self.key.as_bytes()[..AES128_KEY_LEN]);
                let tag = Aes128Gcm::new(k).seal_in_place(nonce, aad, payload);
                zeroize_bytes(&mut k);
                tag
            }
            CipherSuite::TlsAes256GcmSha384 => {
                let mut k = [0u8; AES256_KEY_LEN];
                k.copy_from_slice(&self.key.as_bytes()[..AES256_KEY_LEN]);
                let tag = Aes256Gcm::new(k).seal_in_place(nonce, aad, payload);
                zeroize_bytes(&mut k);
                tag
            }
            CipherSuite::TlsChacha20Poly1305Sha256 => {
                let mut k = [0u8; CHACHA20_KEY_LEN];
                k.copy_from_slice(&self.key.as_bytes()[..CHACHA20_KEY_LEN]);
                let tag = ChaCha20Poly1305::new(k).seal_in_place(nonce, aad, payload);
                zeroize_bytes(&mut k);
                tag
            }
        }
    }

    /// Authenticate and decrypt `payload` in place with `aad`, `packet_number`, and `tag`.
    /// On failure, wipes `payload` to zeros and returns [`RecordError::DecryptionFailed`].
    pub fn open_in_place(
        &self,
        packet_number: u64,
        aad: &[u8],
        payload: &mut [u8],
        tag: &[u8; AEAD_TAG_LEN],
    ) -> Result<(), RecordError> {
        let nonce = self.packet_nonce(packet_number);
        let res = match self.suite {
            CipherSuite::TlsAes128GcmSha256 => {
                let mut k = [0u8; AES128_KEY_LEN];
                k.copy_from_slice(&self.key.as_bytes()[..AES128_KEY_LEN]);
                let r = Aes128Gcm::new(k).open_in_place(nonce, aad, payload, tag);
                zeroize_bytes(&mut k);
                r
            }
            CipherSuite::TlsAes256GcmSha384 => {
                let mut k = [0u8; AES256_KEY_LEN];
                k.copy_from_slice(&self.key.as_bytes()[..AES256_KEY_LEN]);
                let r = Aes256Gcm::new(k).open_in_place(nonce, aad, payload, tag);
                zeroize_bytes(&mut k);
                r
            }
            CipherSuite::TlsChacha20Poly1305Sha256 => {
                let mut k = [0u8; CHACHA20_KEY_LEN];
                k.copy_from_slice(&self.key.as_bytes()[..CHACHA20_KEY_LEN]);
                let r = ChaCha20Poly1305::new(k).open_in_place(nonce, aad, payload, tag);
                zeroize_bytes(&mut k);
                r
            }
        };
        res.map_err(|_| RecordError::DecryptionFailed)
    }

    /// Derive updated packet protection keys from `next_secret` while retaining this key set's
    /// original header-protection key per RFC 9001 §6.1.
    #[must_use]
    pub fn with_updated_packet_secret(&self, next_secret: &SecretBytes) -> Self {
        let (key, iv) = Self::derive_packet_key_and_iv(self.suite, next_secret);
        Self { suite: self.suite, key, iv, hp_key: self.hp_key.clone_secret() }
    }

    /// Compute the 5-byte QUIC header protection mask from a 16-byte ciphertext sample
    /// (RFC 9001 §5.4.3 AES-ECB, §5.4.4 ChaCha20).
    #[must_use]
    pub fn header_protection_mask(&self, sample: [u8; 16]) -> [u8; 5] {
        match self.suite {
            CipherSuite::TlsAes128GcmSha256 => {
                let mut k = [0u8; AES128_KEY_LEN];
                k.copy_from_slice(&self.hp_key.as_bytes()[..AES128_KEY_LEN]);
                let block = Aes128Gcm::new(k).encrypt_block(sample);
                zeroize_bytes(&mut k);
                [block[0], block[1], block[2], block[3], block[4]]
            }
            CipherSuite::TlsAes256GcmSha384 => {
                let mut k = [0u8; AES256_KEY_LEN];
                k.copy_from_slice(&self.hp_key.as_bytes()[..AES256_KEY_LEN]);
                let block = Aes256Gcm::new(k).encrypt_block(sample);
                zeroize_bytes(&mut k);
                [block[0], block[1], block[2], block[3], block[4]]
            }
            CipherSuite::TlsChacha20Poly1305Sha256 => {
                let mut k = [0u8; CHACHA20_KEY_LEN];
                k.copy_from_slice(&self.hp_key.as_bytes()[..CHACHA20_KEY_LEN]);
                let mask = ChaCha20Poly1305::new(k).quic_header_mask(sample);
                zeroize_bytes(&mut k);
                mask
            }
        }
    }
}

impl fmt::Debug for QuicPacketKeys {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("QuicPacketKeys")
            .field("suite", &self.suite)
            .finish_non_exhaustive()
    }
}

impl Drop for QuicPacketKeys {
    fn drop(&mut self) {
        zeroize_bytes(&mut self.iv);
    }
}

/// Bidirectional pair of QUIC packet keys (`local` = send, `remote` = receive).
#[derive(Debug)]
pub struct QuicKeyPair {
    pub local: QuicPacketKeys,
    pub remote: QuicPacketKeys,
}

/// Derive RFC 9001 §5.2 QUIC v1 Initial secrets `(client_initial_secret, server_initial_secret)`
/// from the client's Destination Connection ID.
#[must_use]
pub fn derive_initial_secrets(dcid: &[u8]) -> (SecretBytes, SecretBytes) {
    let initial_secret = hkdf_extract(HashAlgorithm::Sha256, &QUIC_V1_INITIAL_SALT, dcid);
    let client_in = derive_secret(HashAlgorithm::Sha256, initial_secret.as_bytes(), b"client in", &[]);
    let server_in = derive_secret(HashAlgorithm::Sha256, initial_secret.as_bytes(), b"server in", &[]);
    (client_in, server_in)
}

/// Derive RFC 9001 §5.2 QUIC v1 Initial [`QuicKeyPair`] (`local` = send, `remote` = recv)
/// for `dcid` (`AES-128-GCM-SHA256`).
#[must_use]
pub fn derive_initial_keys(dcid: &[u8], is_client: bool) -> QuicKeyPair {
    let (client_in, server_in) = derive_initial_secrets(dcid);
    let client_keys = QuicPacketKeys::from_secret(CipherSuite::TlsAes128GcmSha256, &client_in);
    let server_keys = QuicPacketKeys::from_secret(CipherSuite::TlsAes128GcmSha256, &server_in);
    if is_client {
        QuicKeyPair { local: client_keys, remote: server_keys }
    } else {
        QuicKeyPair { local: server_keys, remote: client_keys }
    }
}

/// Derive the next 1-RTT QUIC traffic secret for RFC 9001 §6.1 key update:
/// `HKDF-Expand-Label(current, "quic ku", "", Hash.length)`.
#[must_use]
pub fn update_quic_secret(alg: HashAlgorithm, current: &SecretBytes) -> SecretBytes {
    derive_secret(alg, current.as_bytes(), b"quic ku", &[])
}

// ---------------------------------------------------------------------------
// QUIC TLS 1.3 Session Tickets for 0-RTT Resumption (RFC 8446 §4.6.1 + RFC 9001 §4.6)
// ---------------------------------------------------------------------------

/// Client-side TLS 1.3 + QUIC resumption ticket (secret material; zeroized on `Drop`).
pub struct QuicTicketData {
    pub suite: CipherSuite,
    pub issued_unix_s: u64,
    pub lifetime_s: u32,
    pub age_add: u32,
    /// Whether the server's `NewSessionTicket` carried `early_data(0xFFFF_FFFF)` (RFC 9001 §4.6.1).
    pub early_data_allowed: bool,
    psk: SecretBytes,
    alpn: [u8; MAX_ALPN_LEN],
    alpn_len: usize,
    ticket: [u8; MAX_OPAQUE_TICKET_LEN],
    ticket_len: usize,
    transport_params: [u8; MAX_QUIC_TRANSPORT_PARAMS_LEN],
    transport_params_len: usize,
}

impl QuicTicketData {
    /// Borrow the resumption PSK.
    #[inline]
    #[must_use]
    pub fn psk(&self) -> &[u8] {
        self.psk.as_bytes()
    }

    /// Borrow the server's opaque ticket bytes.
    #[inline]
    #[must_use]
    pub fn ticket_bytes(&self) -> &[u8] {
        &self.ticket[..self.ticket_len]
    }

    /// Borrow the negotiated ALPN protocol.
    #[inline]
    #[must_use]
    pub fn alpn(&self) -> &[u8] {
        &self.alpn[..self.alpn_len]
    }

    /// Borrow the server's remembered QUIC transport parameters.
    #[inline]
    #[must_use]
    pub fn transport_params(&self) -> &[u8] {
        &self.transport_params[..self.transport_params_len]
    }

    /// Clone ticket data (preserving secret zeroization on drop).
    #[must_use]
    pub fn clone_ticket(&self) -> Self {
        Self {
            suite: self.suite,
            issued_unix_s: self.issued_unix_s,
            lifetime_s: self.lifetime_s,
            age_add: self.age_add,
            early_data_allowed: self.early_data_allowed,
            psk: self.psk.clone_secret(),
            alpn: self.alpn,
            alpn_len: self.alpn_len,
            ticket: self.ticket,
            ticket_len: self.ticket_len,
            transport_params: self.transport_params,
            transport_params_len: self.transport_params_len,
        }
    }

    /// Serialize into `out`, returning the byte count written (or `None` if `out` is too small).
    #[must_use]
    pub fn encode(&self, out: &mut [u8]) -> Option<usize> {
        let needed = 4
            + 2
            + 8
            + 4
            + 4
            + 1
            + 1
            + self.psk.len()
            + 1
            + self.alpn_len
            + 2
            + self.ticket_len
            + 2
            + self.transport_params_len;
        if out.len() < needed {
            return None;
        }
        let mut p = 0usize;
        out[p..p + 4].copy_from_slice(&CLIENT_TICKET_MAGIC);
        p += 4;
        out[p..p + 2].copy_from_slice(&self.suite.wire_code().to_be_bytes());
        p += 2;
        out[p..p + 8].copy_from_slice(&self.issued_unix_s.to_be_bytes());
        p += 8;
        out[p..p + 4].copy_from_slice(&self.lifetime_s.to_be_bytes());
        p += 4;
        out[p..p + 4].copy_from_slice(&self.age_add.to_be_bytes());
        p += 4;
        out[p] = u8::from(self.early_data_allowed);
        p += 1;
        out[p] = u8::try_from(self.psk.len()).ok()?;
        p += 1;
        out[p..p + self.psk.len()].copy_from_slice(self.psk.as_bytes());
        p += self.psk.len();
        out[p] = u8::try_from(self.alpn_len).ok()?;
        p += 1;
        out[p..p + self.alpn_len].copy_from_slice(&self.alpn[..self.alpn_len]);
        p += self.alpn_len;
        let tlen = u16::try_from(self.ticket_len).ok()?;
        out[p..p + 2].copy_from_slice(&tlen.to_be_bytes());
        p += 2;
        out[p..p + self.ticket_len].copy_from_slice(&self.ticket[..self.ticket_len]);
        p += self.ticket_len;
        let tpl = u16::try_from(self.transport_params_len).ok()?;
        out[p..p + 2].copy_from_slice(&tpl.to_be_bytes());
        p += 2;
        out[p..p + self.transport_params_len]
            .copy_from_slice(&self.transport_params[..self.transport_params_len]);
        p += self.transport_params_len;
        Some(p)
    }

    /// Decode a serialized [`QuicTicketData`], refusing malformed or unknown layouts.
    #[must_use]
    pub fn decode(bytes: &[u8]) -> Option<Self> {
        let mut r = Reader::new(bytes);
        let magic = r.read_exact(4, "ticket magic").ok()?;
        if magic != CLIENT_TICKET_MAGIC {
            return None;
        }
        let suite_code = r.read_u16("ticket suite").ok()?;
        let suite = CipherSuite::from_wire(suite_code)?;
        let issued_unix_s = u64::from_be_bytes(r.read_exact(8, "ticket issued").ok()?.try_into().ok()?);
        let lifetime_s = r.read_u32("ticket lifetime").ok()?;
        if lifetime_s == 0 || lifetime_s > MAX_TICKET_LIFETIME_SECS {
            return None;
        }
        let age_add = r.read_u32("ticket age_add").ok()?;
        let early_flag = r.read_u8("ticket early_data").ok()?;
        let early_data_allowed = match early_flag {
            0 => false,
            1 => true,
            _ => return None,
        };
        let psk_slice = r.read_vec_u8("ticket psk").ok()?;
        if psk_slice.len() != suite.hash_algorithm().hash_len() {
            return None;
        }
        let alpn_slice = r.read_vec_u8("ticket alpn").ok()?;
        if alpn_slice.len() > MAX_ALPN_LEN {
            return None;
        }
        let ticket_slice = r.read_vec_u16("ticket opaque").ok()?;
        if ticket_slice.is_empty() || ticket_slice.len() > MAX_OPAQUE_TICKET_LEN {
            return None;
        }
        let tp_slice = r.read_vec_u16("ticket tp").ok()?;
        if tp_slice.len() > MAX_QUIC_TRANSPORT_PARAMS_LEN {
            return None;
        }
        r.expect_empty("ticket trailing").ok()?;

        let mut alpn = [0u8; MAX_ALPN_LEN];
        alpn[..alpn_slice.len()].copy_from_slice(alpn_slice);
        let mut ticket = [0u8; MAX_OPAQUE_TICKET_LEN];
        ticket[..ticket_slice.len()].copy_from_slice(ticket_slice);
        let mut transport_params = [0u8; MAX_QUIC_TRANSPORT_PARAMS_LEN];
        transport_params[..tp_slice.len()].copy_from_slice(tp_slice);

        Some(Self {
            suite,
            issued_unix_s,
            lifetime_s,
            age_add,
            early_data_allowed,
            psk: SecretBytes::from_slice(psk_slice),
            alpn,
            alpn_len: alpn_slice.len(),
            ticket,
            ticket_len: ticket_slice.len(),
            transport_params,
            transport_params_len: tp_slice.len(),
        })
    }
}

impl fmt::Debug for QuicTicketData {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("QuicTicketData")
            .field("suite", &self.suite)
            .field("issued_unix_s", &self.issued_unix_s)
            .field("lifetime_s", &self.lifetime_s)
            .field("ticket_len", &self.ticket_len)
            .finish_non_exhaustive()
    }
}

impl Drop for QuicTicketData {
    fn drop(&mut self) {
        zeroize_bytes(&mut self.ticket);
        self.ticket_len = 0;
    }
}

/// Hash the connection-independent QUIC transport parameter limits (excluding per-connection CIDs
/// and stateless reset tokens: IDs `0x00`, `0x02`, `0x0f`, `0x10`) for 0-RTT ticket validation.
fn hash_stable_transport_params(tp: &[u8]) -> Option<[u8; 32]> {
    let mut h = blaze_sha256::Sha256::new();
    h.update(b"blaze-quic-tp-limits-v1:");
    // A truncated suffix must never authenticate as a shorter list of 0-RTT limits.
    let mut remaining = tp;
    while !remaining.is_empty() {
        let (id, id_n) = decode_quic_varint(remaining)?;
        let (len, len_n) = decode_quic_varint(&remaining[id_n..])?;
        let Ok(size) = usize::try_from(len) else {
            return None;
        };
        let (val, rest) = remaining[id_n + len_n..].split_at_checked(size)?;
        remaining = rest;
        if !matches!(id, 0x00 | 0x02 | 0x0f | 0x10) {
            h.update(&id.to_be_bytes());
            h.update(&len.to_be_bytes());
            h.update(val);
        }
    }
    Some(h.finish())
}

fn decode_quic_varint(buf: &[u8]) -> Option<(u64, usize)> {
    let first = *buf.first()?;
    let len = 1usize << (first >> 6);
    if buf.len() < len {
        return None;
    }
    let mut v = u64::from(first & 0x3f);
    for &b in &buf[1..len] {
        v = (v << 8) | u64::from(b);
    }
    Some((v, len))
}

/// Parameters bundled into a stateless AES-256-GCM server ticket.
struct ServerTicketSpec<'a> {
    aead_nonce: [u8; 12],
    replay_nonce: [u8; 8],
    suite: CipherSuite,
    issued_unix_s: u64,
    lifetime_s: u32,
    age_add: u32,
    psk: &'a SecretBytes,
    alpn: &'a [u8],
    tp_hash: [u8; 32],
}

/// Seal a stateless server ticket blob with AES-256-GCM under `ticket_key` using a full 96-bit nonce.
/// Wire layout:
/// `aead_nonce(12) || ciphertext(replay_nonce(8) || suite(2) || issued(8) || lifetime(4) || age_add(4) || tp_hash(32) || psk_len(1) || psk || alpn_len(1) || alpn) || tag(16)`.
fn seal_server_ticket(
    ticket_key: &[u8; 32],
    spec: &ServerTicketSpec<'_>,
    out: &mut [u8; MAX_OPAQUE_TICKET_LEN],
) -> Option<usize> {
    if spec.alpn.len() > MAX_ALPN_LEN {
        return None;
    }
    let alpn_len = u8::try_from(spec.alpn.len()).ok()?;
    let plain_len = 8 + 2 + 8 + 4 + 4 + 32 + 1 + spec.psk.len() + 1 + spec.alpn.len();
    let total = 12 + plain_len + AES_GCM_TAG_LEN;
    if total > out.len() {
        return None;
    }
    out[..12].copy_from_slice(&spec.aead_nonce);
    let mut p = 12usize;
    out[p..p + 8].copy_from_slice(&spec.replay_nonce);
    p += 8;
    out[p..p + 2].copy_from_slice(&spec.suite.wire_code().to_be_bytes());
    p += 2;
    out[p..p + 8].copy_from_slice(&spec.issued_unix_s.to_be_bytes());
    p += 8;
    out[p..p + 4].copy_from_slice(&spec.lifetime_s.to_be_bytes());
    p += 4;
    out[p..p + 4].copy_from_slice(&spec.age_add.to_be_bytes());
    p += 4;
    out[p..p + 32].copy_from_slice(&spec.tp_hash);
    p += 32;
    out[p] = u8::try_from(spec.psk.len()).ok()?;
    p += 1;
    out[p..p + spec.psk.len()].copy_from_slice(spec.psk.as_bytes());
    p += spec.psk.len();
    out[p] = alpn_len;
    p += 1;
    out[p..p + spec.alpn.len()].copy_from_slice(spec.alpn);

    let cipher = Aes256Gcm::new(*ticket_key);
    let tag = cipher.seal_in_place(spec.aead_nonce, SERVER_TICKET_AAD, &mut out[12..12 + plain_len]);
    out[12 + plain_len..total].copy_from_slice(&tag);
    Some(total)
}

/// Decoded stateless server ticket fields.
struct OpenedServerTicket {
    nonce8: [u8; 8],
    suite: CipherSuite,
    issued_unix_s: u64,
    lifetime_s: u32,
    age_add: u32,
    tp_hash: [u8; 32],
    psk: SecretBytes,
    alpn: [u8; MAX_ALPN_LEN],
    alpn_len: usize,
}

fn open_server_ticket(ticket_key: &[u8; 32], blob: &[u8]) -> Option<OpenedServerTicket> {
    // Refuse all-zero unset ticket keys.
    if ct_eq_bytes(ticket_key, &[0u8; 32]).declassify_bool() {
        return None;
    }
    const MIN_TICKET_BLOB_LEN: usize = 12 + 8 + 2 + 8 + 4 + 4 + 32 + 1 + 32 + 1 + AES_GCM_TAG_LEN;
    if !(MIN_TICKET_BLOB_LEN..=MAX_OPAQUE_TICKET_LEN).contains(&blob.len()) {
        return None;
    }
    let mut nonce12 = [0u8; 12];
    nonce12.copy_from_slice(&blob[..12]);

    let plain_len = blob.len() - 12 - AES_GCM_TAG_LEN;
    let mut scratch = ZeroizeArray([0u8; MAX_OPAQUE_TICKET_LEN]);
    let plain = &mut scratch.0[..plain_len];
    plain.copy_from_slice(&blob[12..12 + plain_len]);
    let mut tag = [0u8; AES_GCM_TAG_LEN];
    tag.copy_from_slice(&blob[12 + plain_len..]);

    let cipher = Aes256Gcm::new(*ticket_key);
    if cipher.open_in_place(nonce12, SERVER_TICKET_AAD, plain, &tag).is_err() {
        return None;
    }

    let mut r = Reader::new(plain);
    let nonce8: [u8; 8] = r.read_exact(8, "s-ticket nonce").ok()?.try_into().ok()?;
    let suite = CipherSuite::from_wire(r.read_u16("s-ticket suite").ok()?)?;
    let issued_unix_s =
        u64::from_be_bytes(r.read_exact(8, "s-ticket issued").ok()?.try_into().ok()?);
    let lifetime_s = r.read_u32("s-ticket lifetime").ok()?;
    let age_add = r.read_u32("s-ticket age_add").ok()?;
    let tp_hash: [u8; 32] = r.read_exact(32, "s-ticket tp_hash").ok()?.try_into().ok()?;
    let psk_slice = r.read_vec_u8("s-ticket psk").ok()?;
    if psk_slice.len() != suite.hash_algorithm().hash_len() {
        return None;
    }
    let alpn_slice = r.read_vec_u8("s-ticket alpn").ok()?;
    if alpn_slice.len() > MAX_ALPN_LEN || r.expect_empty("s-ticket trailing").is_err() {
        return None;
    }

    let psk = SecretBytes::from_slice(psk_slice);
    let mut alpn = [0u8; MAX_ALPN_LEN];
    alpn[..alpn_slice.len()].copy_from_slice(alpn_slice);
    let alpn_len = alpn_slice.len();

    Some(OpenedServerTicket {
        nonce8,
        suite,
        issued_unix_s,
        lifetime_s,
        age_add,
        tp_hash,
        psk,
        alpn,
        alpn_len,
    })
}

// ---------------------------------------------------------------------------
// QUIC TLS 1.3 Step Output
// ---------------------------------------------------------------------------

/// Outbound CRYPTO bytes, newly derived QUIC packet keys, and handshake milestones returned by
/// [`QuicTlsClient`] and [`QuicTlsServer`].
pub struct QuicTlsOutput {
    crypto_initial: ByteBuf<QUIC_INIT_OUT_CAP>,
    crypto_handshake: ByteBuf<QUIC_HS_OUT_CAP>,
    crypto_one_rtt: ByteBuf<QUIC_APP_OUT_CAP>,
    /// Newly derived 0-RTT keys (`Client` send key or `Server` receive key).
    pub zero_rtt_keys: Option<QuicPacketKeys>,
    /// Newly derived Handshake keys (`local` = send, `remote` = recv).
    pub handshake_keys: Option<QuicKeyPair>,
    /// Newly derived 1-RTT application keys (`local` = send, `remote` = recv).
    pub one_rtt_keys: Option<QuicKeyPair>,
    /// Whether the TLS 1.3 handshake just completed on this step.
    pub handshake_complete: bool,
    /// Whether 0-RTT early data was accepted by the server.
    pub early_data_accepted: bool,
    /// Fresh session ticket emitted by a server's `NewSessionTicket` (client-side only).
    pub new_ticket: Option<QuicTicketData>,
    /// Nonce of the ticket consumed on 0-RTT resume (server-side anti-replay check).
    pub consumed_ticket_nonce: Option<[u8; 8]>,
}

impl QuicTlsOutput {
    /// Construct an empty output buffer suitable for reuse via `handle_crypto_into`.
    #[must_use]
    pub fn empty() -> Self {
        Self {
            crypto_initial: ByteBuf::new(),
            crypto_handshake: ByteBuf::new(),
            crypto_one_rtt: ByteBuf::new(),
            zero_rtt_keys: None,
            handshake_keys: None,
            one_rtt_keys: None,
            handshake_complete: false,
            early_data_accepted: false,
            new_ticket: None,
            consumed_ticket_nonce: None,
        }
    }

    /// Reset all buffers and flags so a stack/heap output buffer can be reused across steps.
    pub fn clear(&mut self) {
        self.crypto_initial.clear();
        self.crypto_handshake.clear();
        self.crypto_one_rtt.clear();
        self.zero_rtt_keys = None;
        self.handshake_keys = None;
        self.one_rtt_keys = None;
        self.handshake_complete = false;
        self.early_data_accepted = false;
        self.new_ticket = None;
        self.consumed_ticket_nonce = None;
    }

    #[inline]
    #[must_use]
    pub fn crypto_initial(&self) -> &[u8] {
        self.crypto_initial.as_slice()
    }

    #[inline]
    #[must_use]
    pub fn crypto_handshake(&self) -> &[u8] {
        self.crypto_handshake.as_slice()
    }

    #[inline]
    #[must_use]
    pub fn crypto_one_rtt(&self) -> &[u8] {
        self.crypto_one_rtt.as_slice()
    }
}

// ---------------------------------------------------------------------------
// Sans-IO RFC 9001 QUIC TLS 1.3 Client (`QuicTlsClient`)
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum QuicClientPhase {
    ExpectServerHello,
    ExpectEncryptedExtensions,
    ExpectCertificate,
    ExpectCertificateVerify,
    ExpectServerFinished,
    Connected,
}

/// Sans-IO RFC 9001 TLS 1.3 client handshake machine driven by QUIC `CRYPTO` frames.
pub struct QuicTlsClient {
    phase: QuicClientPhase,
    failed: bool,
    policy: TlsPolicy,
    server_name: ServerName,
    alpn_offered: AlpnList,
    now_unix_secs: u64,
    x25519_sk: Option<ZeroizeArray<32>>,
    hybrid_x25519_sk: Option<ZeroizeArray<32>>,
    mlkem_dk: Option<MlKem768DecapKey>,
    transcript: TranscriptHash,
    offered_psk: Option<(CipherSuite, SecretBytes, [u8; MAX_ALPN_LEN], usize)>,
    offered_psk_suite: Option<CipherSuite>,
    offered_psk_alpn: [u8; MAX_ALPN_LEN],
    offered_psk_alpn_len: usize,
    has_0rtt: bool,
    psk_accepted: bool,
    early_data_accepted: bool,
    negotiated_suite: Option<CipherSuite>,
    negotiated_group: Option<NamedGroup>,
    negotiated_alpn: [u8; MAX_ALPN_LEN],
    negotiated_alpn_len: usize,
    peer_transport_params: [u8; MAX_QUIC_TRANSPORT_PARAMS_LEN],
    peer_transport_params_len: usize,
    key_schedule: Option<KeySchedule>,
    client_hs_secret: Option<SecretBytes>,
    server_hs_secret: Option<SecretBytes>,
    client_app_secret: Option<SecretBytes>,
    server_app_secret: Option<SecretBytes>,
    resumption_master_secret: Option<SecretBytes>,
    leaf_public_key: Option<OwnedPublicKey>,
    hs_buf: ByteBuf<QUIC_HS_BUF_CAP>,
}

impl QuicTlsClient {
    /// Start a QUIC TLS 1.3 client handshake, returning `(client, initial_output)` with
    /// `ClientHello` queued in `initial_output.crypto_initial()` (and `zero_rtt_keys` if a
    /// valid early-data `ticket` was supplied for an offered protocol). QUIC requires ALPN.
    pub fn new(
        config: &TlsClientConfig,
        server_name: ServerName,
        local_transport_params: &[u8],
        ticket: Option<&QuicTicketData>,
        entropy: ClientEntropy,
        now_unix_secs: u64,
    ) -> Result<(Self, QuicTlsOutput), TlsError> {
        if config.alpn.is_empty() {
            return Err(HandshakeError::InvalidAlpn.into());
        }
        if local_transport_params.len() > MAX_QUIC_TRANSPORT_PARAMS_LEN {
            return Err(HandshakeError::BufferTooSmall.into());
        }

        // Expand deterministic entropy from `ClientEntropy` by hashing a fresh seed derived from it
        // — we use `TlsClientConfig` policy directly to generate key shares.
        let mut x25519_sk = None;
        let mut hybrid_x25519_sk = None;
        let mut mlkem_dk = None;
        let mut hybrid_share: Option<[u8; MLKEM768_EK_LEN + 32]> = None;
        let mut x25519_share: Option<[u8; 32]> = None;

        // Derive deterministic bytes for QUIC ClientHello directly from `entropy` via a small helper.
        let ent = QuicClientEntropy::from_client_entropy(&entropy);

        match config.policy {
            TlsPolicy::HybridPostQuantumPreferred => {
                let kp = MlKem768KeyPair::generate(ent.mlkem_d, ent.mlkem_z);
                let (ek, dk) = kp.into_parts();
                let hyb_pk = x25519_public_key(ent.hybrid_x25519_sk);
                let mut combined = [0u8; MLKEM768_EK_LEN + 32];
                combined[..MLKEM768_EK_LEN].copy_from_slice(ek.as_bytes());
                combined[MLKEM768_EK_LEN..].copy_from_slice(&hyb_pk);
                mlkem_dk = Some(dk);
                hybrid_x25519_sk = Some(ZeroizeArray(ent.hybrid_x25519_sk));
                hybrid_share = Some(combined);

                let x_pk = x25519_public_key(ent.x25519_sk);
                x25519_sk = Some(ZeroizeArray(ent.x25519_sk));
                x25519_share = Some(x_pk);
            }
            TlsPolicy::PostQuantumRequired => {
                let kp = MlKem768KeyPair::generate(ent.mlkem_d, ent.mlkem_z);
                let (ek, dk) = kp.into_parts();
                let hyb_pk = x25519_public_key(ent.hybrid_x25519_sk);
                let mut combined = [0u8; MLKEM768_EK_LEN + 32];
                combined[..MLKEM768_EK_LEN].copy_from_slice(ek.as_bytes());
                combined[MLKEM768_EK_LEN..].copy_from_slice(&hyb_pk);
                mlkem_dk = Some(dk);
                hybrid_x25519_sk = Some(ZeroizeArray(ent.hybrid_x25519_sk));
                hybrid_share = Some(combined);
            }
            TlsPolicy::ClassicalOnly => {
                let x_pk = x25519_public_key(ent.x25519_sk);
                x25519_sk = Some(ZeroizeArray(ent.x25519_sk));
                x25519_share = Some(x_pk);
            }
        }

        // Never expose early keys for an application protocol the client no longer offers.
        let usable_ticket = ticket.filter(|t| {
            client_suites_for_policy(config.policy).contains(&t.suite)
                && config.alpn.contains(t.alpn())
                && ticket_is_current(t.issued_unix_s, t.lifetime_s, now_unix_secs)
        });

        let mut out = QuicTlsOutput::empty();
        let mut ch_buf = [0u8; QUIC_INIT_OUT_CAP];
        let mut w = Writer::new(&mut ch_buf);
        w.push_u8(HT_CLIENT_HELLO)?;
        let body_at = w.reserve_u24()?;
        w.push_u16(LEGACY_VERSION_TLS12)?;
        w.push_slice(&ent.client_random)?;
        // RFC 9001 §8.4: QUIC ClientHello uses empty legacy_session_id (no middlebox CCS).
        w.push_u8(0)?;

        let suites = client_suites_for_policy(config.policy);
        let cs_len = u16::try_from(suites.len() * 2).map_err(|_| HandshakeError::BufferTooSmall)?;
        w.push_u16(cs_len)?;
        for &s in suites {
            w.push_u16(s.wire_code())?;
        }
        w.push_u8(1)?;
        w.push_u8(0)?;

        let exts_at = w.reserve_u16()?;

        // 1. SNI
        if let Some(dns) = server_name.as_dns_str() {
            w.push_u16(EXT_SERVER_NAME)?;
            let ext_at = w.reserve_u16()?;
            let list_at = w.reserve_u16()?;
            w.push_u8(0)?;
            let nlen = u16::try_from(dns.len()).map_err(|_| HandshakeError::BufferTooSmall)?;
            w.push_u16(nlen)?;
            w.push_slice(dns.as_bytes())?;
            w.patch_u16(list_at)?;
            w.patch_u16(ext_at)?;
        }

        // 2. supported_versions = [0x0304]
        w.push_u16(EXT_SUPPORTED_VERSIONS)?;
        w.push_u16(3)?;
        w.push_u8(2)?;
        w.push_u16(TLS_VERSION_13)?;

        // 3. supported_groups
        let groups = client_groups_for_policy(config.policy);
        w.push_u16(EXT_SUPPORTED_GROUPS)?;
        let sg_list = u16::try_from(groups.len() * 2).map_err(|_| HandshakeError::BufferTooSmall)?;
        w.push_u16(sg_list + 2)?;
        w.push_u16(sg_list)?;
        for &g in groups {
            w.push_u16(g.wire_code())?;
        }

        // 4. signature_algorithms
        const SIG_ALGS: [u16; 6] = [0x0807, 0x0403, 0x0503, 0x0804, 0x0805, 0x0806];
        w.push_u16(EXT_SIGNATURE_ALGORITHMS)?;
        let sa_len = u16::try_from(SIG_ALGS.len() * 2).map_err(|_| HandshakeError::BufferTooSmall)?;
        w.push_u16(sa_len + 2)?;
        w.push_u16(sa_len)?;
        for code in SIG_ALGS {
            w.push_u16(code)?;
        }

        // 5. ALPN (RFC 9001 §8.1)
        {
            w.push_u16(EXT_ALPN)?;
            let ext_at = w.reserve_u16()?;
            let list_at = w.reserve_u16()?;
            for i in 0..config.alpn.len() {
                if let Some(proto) = config.alpn.get(i) {
                    let plen =
                        u8::try_from(proto.len()).map_err(|_| HandshakeError::BufferTooSmall)?;
                    w.push_u8(plen)?;
                    w.push_slice(proto)?;
                }
            }
            w.patch_u16(list_at)?;
            w.patch_u16(ext_at)?;
        }

        // 6. quic_transport_parameters (0x0039)
        w.push_u16(EXT_QUIC_TRANSPORT_PARAMETERS)?;
        let tp_len =
            u16::try_from(local_transport_params.len()).map_err(|_| HandshakeError::BufferTooSmall)?;
        w.push_u16(tp_len)?;
        w.push_slice(local_transport_params)?;

        // 7. key_share
        w.push_u16(EXT_KEY_SHARE)?;
        let ks_ext_at = w.reserve_u16()?;
        let ks_list_at = w.reserve_u16()?;
        if let Some(hyb) = hybrid_share.as_ref() {
            w.push_u16(NamedGroup::X25519MlKem768.wire_code())?;
            let slen = u16::try_from(hyb.len()).map_err(|_| HandshakeError::BufferTooSmall)?;
            w.push_u16(slen)?;
            w.push_slice(hyb)?;
        }
        if let Some(x) = x25519_share.as_ref() {
            w.push_u16(NamedGroup::X25519.wire_code())?;
            w.push_u16(32)?;
            w.push_slice(x)?;
        }
        w.patch_u16(ks_list_at)?;
        w.patch_u16(ks_ext_at)?;

        // 8. Optional early_data + psk_key_exchange_modes + pre_shared_key (MUST BE LAST!)
        let mut offered_psk: Option<(CipherSuite, SecretBytes, [u8; MAX_ALPN_LEN], usize)> = None;
        let mut psk_ks: Option<KeySchedule> = None;
        let mut binder_patch_at: Option<(usize, usize, HashAlgorithm)> = None;

        if let Some(t) = usable_ticket {
            if t.early_data_allowed {
                // early_data (0x002A, empty in ClientHello) — only when ticket authorizes 0-RTT!
                w.push_u16(EXT_EARLY_DATA)?;
                w.push_u16(0)?;
            }

            // psk_key_exchange_modes = [psk_dhe_ke(1)]
            w.push_u16(EXT_PSK_KEY_EXCHANGE_MODES)?;
            w.push_u16(2)?;
            w.push_u8(1)?;
            w.push_u8(1)?;

            // pre_shared_key (0x0029) — placeholder binder filled once lengths are patched.
            let alg = t.suite.hash_algorithm();
            let hash_len = alg.hash_len();
            w.push_u16(EXT_PRE_SHARED_KEY)?;
            let psk_ext_at = w.reserve_u16()?;
            let ids_at = w.reserve_u16()?;
            let tb = t.ticket_bytes();
            let tb_len = u16::try_from(tb.len()).map_err(|_| HandshakeError::BufferTooSmall)?;
            w.push_u16(tb_len)?;
            w.push_slice(tb)?;
            let age_ms = now_unix_secs
                .saturating_sub(t.issued_unix_s)
                .saturating_mul(1_000)
                .min(u64::from(u32::MAX)) as u32;
            w.push_u32(age_ms.wrapping_add(t.age_add))?;
            w.patch_u16(ids_at)?;

            let binders_start = w.pos;
            let binders_len = u16::try_from(1 + hash_len).map_err(|_| HandshakeError::BufferTooSmall)?;
            w.push_u16(binders_len)?;
            let b_len_u8 = u8::try_from(hash_len).map_err(|_| HandshakeError::BufferTooSmall)?;
            w.push_u8(b_len_u8)?;
            let binder_value_at = w.pos;
            let zeros = [0u8; MAX_HASH_LEN];
            w.push_slice(&zeros[..hash_len])?;
            w.patch_u16(psk_ext_at)?;

            let ks = KeySchedule::new_with_psk(alg, t.psk());
            let mut remembered_alpn = [0u8; MAX_ALPN_LEN];
            let talpn = t.alpn();
            remembered_alpn[..talpn.len()].copy_from_slice(talpn);
            offered_psk =
                Some((t.suite, SecretBytes::from_slice(t.psk()), remembered_alpn, talpn.len()));
            psk_ks = Some(ks);
            binder_patch_at = Some((binders_start, binder_value_at, alg));
        }

        w.patch_u16(exts_at)?;
        w.patch_u24(body_at)?;
        let ch_len = w.written().len();

        // Fill PSK binder over truncated ClientHello (RFC 8446 §4.2.11.2).
        if let (Some((binders_start, binder_val_at, alg)), Some(ks)) = (binder_patch_at, psk_ks.as_ref()) {
            let truncated_hash = alg.digest(&ch_buf[..binders_start]);
            let binder_key = ks.derive_binder_key();
            let binder = compute_finished_verify_data(alg, &binder_key, &truncated_hash);
            ch_buf[binder_val_at..binder_val_at + binder.len()].copy_from_slice(binder.as_bytes());
        }

        let ch_msg = &ch_buf[..ch_len];
        let mut transcript = TranscriptHash::new();
        transcript.update(ch_msg);

        if !out.crypto_initial.try_extend(ch_msg) {
            return Err(TlsError::BufferFull);
        }

        // If offering 0-RTT PSK (ticket authorized early_data), derive client 0-RTT keys immediately.
        let mut has_0rtt = false;
        let mut peer_tp = [0u8; MAX_QUIC_TRANSPORT_PARAMS_LEN];
        let mut peer_tp_len = 0usize;
        if let (Some(t), Some(ks)) = (usable_ticket, psk_ks.as_ref()) {
            if t.early_data_allowed {
                let ch_hash = transcript.current_hash(t.suite.hash_algorithm());
                let c_early = ks.derive_client_early_traffic_secret(&ch_hash);
                out.zero_rtt_keys = Some(QuicPacketKeys::from_secret(t.suite, &c_early));
                has_0rtt = true;
                let remembered = t.transport_params();
                peer_tp[..remembered.len()].copy_from_slice(remembered);
                peer_tp_len = remembered.len();
            }
        }

        let client = Self {
            phase: QuicClientPhase::ExpectServerHello,
            failed: false,
            policy: config.policy,
            server_name,
            alpn_offered: config.alpn.clone(),
            now_unix_secs,
            x25519_sk,
            hybrid_x25519_sk,
            mlkem_dk,
            transcript,
            offered_psk,
            offered_psk_suite: None,
            offered_psk_alpn: [0u8; MAX_ALPN_LEN],
            offered_psk_alpn_len: 0,
            has_0rtt,
            psk_accepted: false,
            early_data_accepted: false,
            negotiated_suite: None,
            negotiated_group: None,
            negotiated_alpn: [0u8; MAX_ALPN_LEN],
            negotiated_alpn_len: 0,
            peer_transport_params: peer_tp,
            peer_transport_params_len: peer_tp_len,
            key_schedule: None,
            client_hs_secret: None,
            server_hs_secret: None,
            client_app_secret: None,
            server_app_secret: None,
            resumption_master_secret: None,
            leaf_public_key: None,
            hs_buf: ByteBuf::new(),
        };
        Ok((client, out))
    }

    #[inline]
    #[must_use]
    pub const fn is_connected(&self) -> bool {
        !self.failed && matches!(self.phase, QuicClientPhase::Connected)
    }

    #[inline]
    #[must_use]
    pub const fn has_0rtt(&self) -> bool {
        self.has_0rtt
    }

    #[inline]
    #[must_use]
    pub const fn early_data_accepted(&self) -> bool {
        self.early_data_accepted
    }

    #[inline]
    #[must_use]
    pub const fn negotiated_suite(&self) -> Option<CipherSuite> {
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
            Some(&self.negotiated_alpn[..self.negotiated_alpn_len])
        }
    }

    #[inline]
    #[must_use]
    pub fn peer_transport_params(&self) -> Option<&[u8]> {
        if self.peer_transport_params_len == 0 {
            None
        } else {
            Some(&self.peer_transport_params[..self.peer_transport_params_len])
        }
    }

    /// Derive candidate next-phase 1-RTT packet protection keys WITHOUT mutating stored secrets,
    /// retaining original header-protection keys per RFC 9001 §6.1. Call
    /// [`Self::commit_one_rtt_key_update`] ONLY after authenticating a packet in the new phase.
    #[must_use]
    pub fn peek_next_one_rtt_keys(&self, current: &QuicKeyPair) -> Option<QuicKeyPair> {
        let suite = self.negotiated_suite?;
        let alg = suite.hash_algorithm();
        let next_client = update_quic_secret(alg, self.client_app_secret.as_ref()?);
        let next_server = update_quic_secret(alg, self.server_app_secret.as_ref()?);
        Some(QuicKeyPair {
            local: current.local.with_updated_packet_secret(&next_client),
            remote: current.remote.with_updated_packet_secret(&next_server),
        })
    }

    /// Commit an authenticated RFC 9001 §6.1 1-RTT key-phase update.
    pub fn commit_one_rtt_key_update(&mut self) {
        if let Some(suite) = self.negotiated_suite {
            let alg = suite.hash_algorithm();
            if let Some(cur_c) = self.client_app_secret.as_ref() {
                self.client_app_secret = Some(update_quic_secret(alg, cur_c));
            }
            if let Some(cur_s) = self.server_app_secret.as_ref() {
                self.server_app_secret = Some(update_quic_secret(alg, cur_s));
            }
        }
    }

    /// Feed inbound QUIC `CRYPTO` bytes received at `level` into `out`, advancing the TLS 1.3 handshake.
    /// An error permanently closes the handshake and discards the step's output.
    pub fn handle_crypto_into(
        &mut self,
        level: QuicEncryptionLevel,
        data: &[u8],
        verifier: &dyn CertVerifier,
        out: &mut QuicTlsOutput,
    ) -> Result<(), TlsError> {
        out.clear();
        if self.failed {
            return Err(TlsError::ConnectionClosed);
        }
        let result = self.process_crypto(level, data, verifier, out);
        if result.is_err() {
            self.failed = true;
            out.clear();
        }
        result
    }

    fn process_crypto(
        &mut self,
        level: QuicEncryptionLevel,
        data: &[u8],
        verifier: &dyn CertVerifier,
        out: &mut QuicTlsOutput,
    ) -> Result<(), TlsError> {
        if data.is_empty() {
            return Ok(());
        }
        // Check even a one-byte fragment before it can enter the shared reassembly buffer.
        // A transition below requires that the previous level was completely consumed.
        let expected_level = match self.phase {
            QuicClientPhase::ExpectServerHello => QuicEncryptionLevel::Initial,
            QuicClientPhase::ExpectEncryptedExtensions
            | QuicClientPhase::ExpectCertificate
            | QuicClientPhase::ExpectCertificateVerify
            | QuicClientPhase::ExpectServerFinished => QuicEncryptionLevel::Handshake,
            QuicClientPhase::Connected => QuicEncryptionLevel::OneRtt,
        };
        if level != expected_level {
            return Err(HandshakeError::UnexpectedMessage {
                expected: "CRYPTO at the current encryption level",
                got: data[0],
            }
            .into());
        }
        if !self.hs_buf.try_extend(data) {
            return Err(HandshakeError::MessageTooLarge {
                len: self.hs_buf.len().saturating_add(data.len()),
                max: QUIC_HS_BUF_CAP,
            }
            .into());
        }

        while self.hs_buf.len() >= 4 {
            let buf = self.hs_buf.as_slice();
            let body_len =
                (usize::from(buf[1]) << 16) | (usize::from(buf[2]) << 8) | usize::from(buf[3]);
            let total = 4usize.saturating_add(body_len);
            if total > QUIC_HS_BUF_CAP {
                return Err(HandshakeError::MessageTooLarge {
                    len: total,
                    max: QUIC_HS_BUF_CAP,
                }
                .into());
            }
            if self.hs_buf.len() < total {
                break;
            }

            let mut msg = [0u8; QUIC_HS_BUF_CAP];
            msg[..total].copy_from_slice(&self.hs_buf.as_slice()[..total]);
            self.hs_buf.consume(total);

            if matches!(msg[0], HT_SERVER_HELLO | HT_FINISHED) && !self.hs_buf.is_empty() {
                return Err(HandshakeError::QUIC_TRAILING_CRYPTO.into());
            }
            self.handle_one_message(&msg[..total], verifier, out)?;
        }
        Ok(())
    }

    /// Feed inbound QUIC `CRYPTO` bytes received at `level`, advancing the TLS 1.3 handshake.
    pub fn handle_crypto(
        &mut self,
        level: QuicEncryptionLevel,
        data: &[u8],
        verifier: &dyn CertVerifier,
    ) -> Result<QuicTlsOutput, TlsError> {
        let mut out = QuicTlsOutput::empty();
        self.handle_crypto_into(level, data, verifier, &mut out)?;
        Ok(out)
    }

    fn handle_one_message(
        &mut self,
        raw_msg: &[u8],
        verifier: &dyn CertVerifier,
        out: &mut QuicTlsOutput,
    ) -> Result<(), TlsError> {
        let msg_type = raw_msg[0];
        let body = &raw_msg[4..];

        match self.phase {
            QuicClientPhase::ExpectServerHello => {
                if msg_type != HT_SERVER_HELLO {
                    return Err(HandshakeError::UnexpectedMessage {
                        expected: "ServerHello",
                        got: msg_type,
                    }
                    .into());
                }
                self.on_server_hello(raw_msg, body, out)
            }
            QuicClientPhase::ExpectEncryptedExtensions => {
                if msg_type != HT_ENCRYPTED_EXTENSIONS {
                    return Err(HandshakeError::UnexpectedMessage {
                        expected: "EncryptedExtensions",
                        got: msg_type,
                    }
                    .into());
                }
                self.on_encrypted_extensions(raw_msg, body)
            }
            QuicClientPhase::ExpectCertificate => {
                if msg_type != HT_CERTIFICATE {
                    return Err(HandshakeError::UnexpectedMessage {
                        expected: "Certificate",
                        got: msg_type,
                    }
                    .into());
                }
                self.on_certificate(raw_msg, body, verifier)
            }
            QuicClientPhase::ExpectCertificateVerify => {
                if msg_type != HT_CERTIFICATE_VERIFY {
                    return Err(HandshakeError::UnexpectedMessage {
                        expected: "CertificateVerify",
                        got: msg_type,
                    }
                    .into());
                }
                self.on_certificate_verify(raw_msg, body)
            }
            QuicClientPhase::ExpectServerFinished => {
                if msg_type != HT_FINISHED {
                    return Err(HandshakeError::UnexpectedMessage {
                        expected: "Finished",
                        got: msg_type,
                    }
                    .into());
                }
                self.on_server_finished(raw_msg, body, out)
            }
            QuicClientPhase::Connected => {
                if msg_type == HT_NEW_SESSION_TICKET {
                    self.on_new_session_ticket(body, out)
                } else {
                    Err(HandshakeError::UnexpectedMessage {
                        expected: "NewSessionTicket",
                        got: msg_type,
                    }
                    .into())
                }
            }
        }
    }

    fn on_server_hello(
        &mut self,
        raw_msg: &[u8],
        body: &[u8],
        out: &mut QuicTlsOutput,
    ) -> Result<(), TlsError> {
        let mut r = Reader::new(body);
        if r.read_u16("SH.legacy_version")? != LEGACY_VERSION_TLS12 {
            return Err(HandshakeError::InvalidServerHello("legacy_version").into());
        }
        let server_random = r.read_exact(32, "SH.random")?;
        if server_random == HELLO_RETRY_REQUEST_RANDOM {
            return Err(HandshakeError::InvalidHelloRetryRequest(
                "HelloRetryRequest not supported on QUIC client",
            )
            .into());
        }
        check_downgrade_sentinel(server_random)?;
        let sid_echo = r.read_vec_u8("SH.session_id")?;
        if !sid_echo.is_empty() {
            return Err(HandshakeError::InvalidServerHello("session_id mismatch").into());
        }
        let suite_code = r.read_u16("SH.suite")?;
        let suite = CipherSuite::from_wire(suite_code)
            .ok_or(HandshakeError::UnsupportedCipherSuite(suite_code))?;
        if !client_suites_for_policy(self.policy).contains(&suite) {
            return Err(HandshakeError::PolicyViolation("unoffered cipher suite").into());
        }
        if r.read_u8("SH.compression")? != 0 {
            return Err(HandshakeError::InvalidServerHello("compression").into());
        }
        let exts = r.read_vec_u16("SH.extensions")?;
        r.expect_empty("SH.trailing")?;

        let mut selected_version = None;
        let mut key_share_ext = None;
        let mut psk_selected = false;

        let mut er = Reader::new(exts);
        while !er.is_empty() {
            let et = er.read_u16("SH ext type")?;
            let ed = er.read_vec_u16("SH ext data")?;
            match et {
                EXT_SUPPORTED_VERSIONS if ed.len() == 2 => {
                    if selected_version.is_some() {
                        return Err(HandshakeError::UnexpectedExtension(et).into());
                    }
                    selected_version = Some(u16::from_be_bytes([ed[0], ed[1]]));
                }
                EXT_KEY_SHARE => {
                    if key_share_ext.is_some() {
                        return Err(HandshakeError::UnexpectedExtension(et).into());
                    }
                    key_share_ext = Some(ed);
                }
                EXT_PRE_SHARED_KEY if ed.len() == 2 => {
                    if psk_selected
                        || u16::from_be_bytes([ed[0], ed[1]]) != 0
                        || self.offered_psk.is_none()
                    {
                        return Err(HandshakeError::UnexpectedExtension(et).into());
                    }
                    psk_selected = true;
                }
                other => return Err(HandshakeError::UnexpectedExtension(other).into()),
            }
        }
        if selected_version != Some(TLS_VERSION_13) {
            return Err(HandshakeError::UnsupportedVersion(selected_version.unwrap_or(0)).into());
        }

        let ks_bytes = key_share_ext.ok_or(HandshakeError::MissingExtension(EXT_KEY_SHARE))?;
        let mut kr = Reader::new(ks_bytes);
        let group_code = kr.read_u16("SH.ks.group")?;
        let peer_share = kr.read_vec_u16("SH.ks.share")?;
        kr.expect_empty("SH.ks.trailing")?;

        let group = NamedGroup::from_wire(group_code)
            .ok_or(HandshakeError::UnsupportedGroup(group_code))?;
        if !client_groups_for_policy(self.policy).contains(&group) {
            return Err(HandshakeError::PolicyViolation("disallowed key group").into());
        }

        // Complete key agreement and wipe ephemeral keys.
        let mut shared = ZeroizeArray([0u8; 64]);
        let shared_len = match group {
            NamedGroup::X25519 => {
                let sk = self.x25519_sk.as_ref().ok_or(HandshakeError::InvalidKeyShare)?;
                let pk: [u8; 32] =
                    peer_share.try_into().map_err(|_| HandshakeError::InvalidKeyShare)?;
                let ss = ZeroizeArray(
                    x25519_checked(sk.0, pk).map_err(|_| HandshakeError::InvalidKeyShare)?,
                );
                shared.0[..32].copy_from_slice(&ss.0);
                32
            }
            NamedGroup::X25519MlKem768 => {
                if peer_share.len() != MLKEM768_CT_LEN + 32 {
                    return Err(HandshakeError::InvalidKeyShare.into());
                }
                let dk = self.mlkem_dk.as_ref().ok_or(HandshakeError::InvalidKeyShare)?;
                let sk = self.hybrid_x25519_sk.as_ref().ok_or(HandshakeError::InvalidKeyShare)?;
                let (ct_bytes, x_bytes) = peer_share
                    .split_at_checked(MLKEM768_CT_LEN)
                    .ok_or(HandshakeError::InvalidKeyShare)?;
                let ct = MlKem768Ciphertext::from_bytes(ct_bytes)
                    .map_err(|_| HandshakeError::InvalidKeyShare)?;
                let pk: [u8; 32] =
                    x_bytes.try_into().map_err(|_| HandshakeError::InvalidKeyShare)?;
                let ml_ss = dk.decapsulate(&ct);
                let x_ss = ZeroizeArray(
                    x25519_checked(sk.0, pk).map_err(|_| HandshakeError::InvalidKeyShare)?,
                );
                shared.0[..32].copy_from_slice(ml_ss.as_bytes());
                shared.0[32..64].copy_from_slice(&x_ss.0);
                64
            }
            NamedGroup::Secp256r1 | NamedGroup::Secp384r1 => {
                return Err(HandshakeError::UnsupportedGroup(group_code).into());
            }
        };
        self.x25519_sk = None;
        self.hybrid_x25519_sk = None;
        self.mlkem_dk = None;

        self.transcript.update(raw_msg);
        let alg = suite.hash_algorithm();
        let ch_to_sh = self.transcript.current_hash(alg);

        let mut ks = if psk_selected {
            let (psk_suite, psk_bytes, psk_alpn, psk_alpn_len) = self
                .offered_psk
                .take()
                .ok_or(HandshakeError::MalformedMessage("missing offered PSK"))?;
            // RFC 8446 §4.2.11: PSK resumption requires matching KDF hash algorithm.
            if psk_suite.hash_algorithm() != suite.hash_algorithm() {
                return Err(HandshakeError::InvalidServerHello("PSK hash mismatch").into());
            }
            self.offered_psk_suite = Some(psk_suite);
            self.offered_psk_alpn = psk_alpn;
            self.offered_psk_alpn_len = psk_alpn_len;
            self.psk_accepted = true;
            KeySchedule::new_with_psk(alg, psk_bytes.as_bytes())
        } else {
            self.offered_psk = None;
            KeySchedule::new(alg)
        };

        let (client_hs, server_hs) =
            ks.derive_handshake_traffic_secrets(&shared.0[..shared_len], &ch_to_sh);
        drop(shared);

        out.handshake_keys = Some(QuicKeyPair {
            local: QuicPacketKeys::from_secret(suite, &client_hs),
            remote: QuicPacketKeys::from_secret(suite, &server_hs),
        });

        self.negotiated_suite = Some(suite);
        self.negotiated_group = Some(group);
        self.key_schedule = Some(ks);
        self.client_hs_secret = Some(client_hs);
        self.server_hs_secret = Some(server_hs);
        self.phase = QuicClientPhase::ExpectEncryptedExtensions;
        Ok(())
    }

    fn on_encrypted_extensions(&mut self, raw_msg: &[u8], body: &[u8]) -> Result<(), TlsError> {
        let mut r = Reader::new(body);
        let exts = r.read_vec_u16("EE.extensions")?;
        r.expect_empty("EE.trailing")?;

        let mut selected_alpn = None;
        let mut transport_params = None;
        let mut seen = SeenExtensions::new();
        let mut er = Reader::new(exts);
        while !er.is_empty() {
            let et = er.read_u16("EE ext type")?;
            let ed = er.read_vec_u16("EE ext data")?;
            seen.insert(et, "too many EncryptedExtensions")?;
            match et {
                EXT_ALPN => {
                    let mut ar = Reader::new(ed);
                    let list = ar.read_vec_u16("EE ALPN list")?;
                    ar.expect_empty("EE ALPN trailing")?;
                    let mut lr = Reader::new(list);
                    let proto = lr.read_vec_u8("EE ALPN proto")?;
                    lr.expect_empty("EE ALPN extra")?;
                    if !self.alpn_offered.contains(proto) || proto.len() > MAX_ALPN_LEN {
                        return Err(HandshakeError::InvalidAlpn.into());
                    }
                    selected_alpn = Some(proto);
                }
                EXT_QUIC_TRANSPORT_PARAMETERS => {
                    if ed.len() > MAX_QUIC_TRANSPORT_PARAMS_LEN {
                        return Err(HandshakeError::BufferTooSmall.into());
                    }
                    transport_params = Some(ed);
                }
                EXT_EARLY_DATA => {
                    if !ed.is_empty() || !self.psk_accepted || !self.has_0rtt {
                        return Err(HandshakeError::UnexpectedExtension(et).into());
                    }
                }
                EXT_SERVER_NAME => {
                    if !ed.is_empty() || self.server_name.as_dns_str().is_none() {
                        return Err(HandshakeError::UnexpectedExtension(et).into());
                    }
                }
                EXT_SUPPORTED_GROUPS => {
                    let mut gr = Reader::new(ed);
                    let list = gr.read_vec_u16("EE supported_groups")?;
                    gr.expect_empty("EE supported_groups trailing")?;
                    if list.is_empty() || list.len() % 2 != 0 {
                        return Err(HandshakeError::MalformedMessage("EE supported_groups").into());
                    }
                }
                // RFC 8446 §§4.2, 4.3.1: a known extension in the wrong message
                // is illegal_parameter. Unsolicited extensions use unsupported_extension.
                other => {
                    let violation = match other {
                        0x0005 => "status_request in EncryptedExtensions",
                        EXT_SIGNATURE_ALGORITHMS => "signature_algorithms in EncryptedExtensions",
                        0x0012 => "signed_certificate_timestamp in EncryptedExtensions",
                        0x0015 => "padding in EncryptedExtensions",
                        EXT_PRE_SHARED_KEY => "pre_shared_key in EncryptedExtensions",
                        EXT_SUPPORTED_VERSIONS => "supported_versions in EncryptedExtensions",
                        EXT_COOKIE => "cookie in EncryptedExtensions",
                        EXT_PSK_KEY_EXCHANGE_MODES => "psk_key_exchange_modes in EncryptedExtensions",
                        0x002f => "certificate_authorities in EncryptedExtensions",
                        0x0030 => "oid_filters in EncryptedExtensions",
                        0x0031 => "post_handshake_auth in EncryptedExtensions",
                        0x0032 => "signature_algorithms_cert in EncryptedExtensions",
                        EXT_KEY_SHARE => "key_share in EncryptedExtensions",
                        unknown => return Err(HandshakeError::UnexpectedExtension(unknown).into()),
                    };
                    return Err(HandshakeError::PolicyViolation(violation).into());
                }
            }
        }
        let params = transport_params
            .ok_or(HandshakeError::MissingExtension(EXT_QUIC_TRANSPORT_PARAMETERS))?;
        let proto = selected_alpn.ok_or(TlsError::AlertReceived {
            level: 2,
            description: AlertDescription::NoApplicationProtocol,
        })?;
        // RFC 8446 §4.2.10: early_data acceptance requires exact cipher suite and ALPN match.
        let seen_early = seen.contains(EXT_EARLY_DATA);
        if seen_early {
            if self.offered_psk_suite != self.negotiated_suite {
                return Err(HandshakeError::InvalidServerHello("0-RTT suite mismatch").into());
            }
            if &self.offered_psk_alpn[..self.offered_psk_alpn_len] != proto {
                return Err(HandshakeError::InvalidAlpn.into());
            }
        }
        // Publish the new peer settings together only after validating the entire message.
        self.negotiated_alpn[..proto.len()].copy_from_slice(proto);
        self.negotiated_alpn_len = proto.len();
        self.peer_transport_params[..params.len()].copy_from_slice(params);
        self.peer_transport_params_len = params.len();
        self.early_data_accepted = self.psk_accepted && seen_early;
        self.transcript.update(raw_msg);
        self.phase = if self.psk_accepted {
            QuicClientPhase::ExpectServerFinished
        } else {
            QuicClientPhase::ExpectCertificate
        };
        Ok(())
    }

    fn on_certificate(
        &mut self,
        raw_msg: &[u8],
        body: &[u8],
        verifier: &dyn CertVerifier,
    ) -> Result<(), TlsError> {
        let mut r = Reader::new(body);
        let ctx = r.read_vec_u8("Cert.ctx")?;
        if !ctx.is_empty() {
            return Err(HandshakeError::MalformedMessage("non-empty cert ctx").into());
        }
        let list = r.read_vec_u24("Cert.list")?;
        r.expect_empty("Cert.trailing")?;

        let mut lr = Reader::new(list);
        let mut leaf: Option<&[u8]> = None;
        let mut inters: [&[u8]; 8] = [&[]; 8];
        let mut inter_count = 0usize;
        while !lr.is_empty() {
            let data = lr.read_vec_u24("Cert.entry")?;
            let _exts = lr.read_vec_u16("Cert.entry_exts")?;
            if data.is_empty() {
                return Err(HandshakeError::MalformedMessage("empty cert entry").into());
            }
            if leaf.is_none() {
                leaf = Some(data);
            } else if inter_count < inters.len() {
                inters[inter_count] = data;
                inter_count += 1;
            }
        }
        let leaf_der = leaf.ok_or(HandshakeError::EmptyCertificateChain)?;
        let pk = verifier.verify_server_cert(
            leaf_der,
            &inters[..inter_count],
            &self.server_name,
            self.now_unix_secs,
        )?;
        self.leaf_public_key = Some(pk);
        self.transcript.update(raw_msg);
        self.phase = QuicClientPhase::ExpectCertificateVerify;
        Ok(())
    }

    fn on_certificate_verify(&mut self, raw_msg: &[u8], body: &[u8]) -> Result<(), TlsError> {
        let mut r = Reader::new(body);
        let scheme_code = r.read_u16("CV.scheme")?;
        let sig = r.read_vec_u16("CV.sig")?;
        r.expect_empty("CV.trailing")?;

        let scheme = SignatureScheme::from_wire_tls13(scheme_code)
            .ok_or(HandshakeError::UnsupportedSignatureScheme(scheme_code))?;
        let suite = self
            .negotiated_suite
            .ok_or(HandshakeError::MalformedMessage("missing suite"))?;
        let pk = self
            .leaf_public_key
            .as_ref()
            .ok_or(HandshakeError::MalformedMessage("missing leaf pk"))?;
        let hash = self.transcript.current_hash(suite.hash_algorithm());
        if !verify_certificate_verify_sig(pk, scheme, &hash, sig) {
            return Err(HandshakeError::InvalidCertificateVerify.into());
        }
        self.leaf_public_key = None;
        self.transcript.update(raw_msg);
        self.phase = QuicClientPhase::ExpectServerFinished;
        Ok(())
    }

    fn on_server_finished(
        &mut self,
        raw_msg: &[u8],
        body: &[u8],
        out: &mut QuicTlsOutput,
    ) -> Result<(), TlsError> {
        let suite = self
            .negotiated_suite
            .ok_or(HandshakeError::MalformedMessage("missing suite"))?;
        let alg = suite.hash_algorithm();
        let before_sf = self.transcript.current_hash(alg);
        let server_hs = self
            .server_hs_secret
            .take()
            .ok_or(HandshakeError::MalformedMessage("missing server_hs"))?;
        if !verify_finished_mac(alg, &server_hs, &before_sf, body) {
            return Err(HandshakeError::InvalidFinishedMac.into());
        }
        drop(server_hs);

        self.transcript.update(raw_msg);
        let ch_to_sf = self.transcript.current_hash(alg);
        let ks = self
            .key_schedule
            .take()
            .ok_or(HandshakeError::MalformedMessage("missing key schedule"))?;
        let (client_app, server_app, master_secret) =
            ks.derive_application_and_master_secrets(&ch_to_sf);

        // Build Client Finished (under Handshake encryption level).
        let client_hs = self
            .client_hs_secret
            .take()
            .ok_or(HandshakeError::MalformedMessage("missing client_hs"))?;
        let cf_vd = compute_finished_verify_data(alg, &client_hs, &ch_to_sf);
        drop(client_hs);

        let mut cf_buf = [0u8; 4 + 48];
        let cf_len = build_finished_msg(&cf_vd, &mut cf_buf)?;
        let cf_msg = &cf_buf[..cf_len];
        self.transcript.update(cf_msg);
        if !out.crypto_handshake.try_extend(cf_msg) {
            return Err(TlsError::BufferFull);
        }

        // Compute resumption_master_secret after Client Finished (RFC 8446 §7.1).
        let ch_to_cf = self.transcript.current_hash(alg);
        self.resumption_master_secret = Some(master_secret.derive_resumption_master_secret(&ch_to_cf));

        out.one_rtt_keys = Some(QuicKeyPair {
            local: QuicPacketKeys::from_secret(suite, &client_app),
            remote: QuicPacketKeys::from_secret(suite, &server_app),
        });
        out.handshake_complete = true;
        out.early_data_accepted = self.early_data_accepted;

        self.client_app_secret = Some(client_app);
        self.server_app_secret = Some(server_app);
        self.phase = QuicClientPhase::Connected;
        Ok(())
    }

    fn on_new_session_ticket(
        &mut self,
        body: &[u8],
        out: &mut QuicTlsOutput,
    ) -> Result<(), TlsError> {
        let mut r = Reader::new(body);
        let lifetime_s = r.read_u32("NST.lifetime")?;
        let age_add = r.read_u32("NST.age_add")?;
        let nonce = r.read_vec_u8("NST.nonce")?;
        let ticket = r.read_vec_u16("NST.ticket")?;
        let exts = r.read_vec_u16("NST.exts")?;
        r.expect_empty("NST.trailing")?;

        // Parse NST extensions: RFC 9001 §4.6.1 requires early_data max_early_data_size == 0xFFFF_FFFF.
        let mut early_data_allowed = false;
        let mut er = Reader::new(exts);
        while !er.is_empty() {
            let et = er.read_u16("NST ext type")?;
            let ed = er.read_vec_u16("NST ext data")?;
            if et == EXT_EARLY_DATA {
                if early_data_allowed {
                    return Err(HandshakeError::UnexpectedExtension(et).into());
                }
                if ed.len() != 4 {
                    return Err(HandshakeError::MalformedMessage("NST early_data len").into());
                }
                let max_early = u32::from_be_bytes([ed[0], ed[1], ed[2], ed[3]]);
                if max_early != u32::MAX {
                    return Err(HandshakeError::QUIC_INVALID_EARLY_DATA_SIZE.into());
                }
                early_data_allowed = true;
            }
        }

        // RFC 8446 §4.6.1: ignore zero-lifetime tickets; cap lifetime to 7 days.
        if lifetime_s == 0 || ticket.is_empty() || ticket.len() > MAX_OPAQUE_TICKET_LEN {
            return Ok(());
        }
        let lifetime_s = lifetime_s.min(MAX_TICKET_LIFETIME_SECS);
        let Some(suite) = self.negotiated_suite else {
            return Ok(());
        };
        let Some(rms) = self.resumption_master_secret.as_ref() else {
            return Ok(());
        };
        let psk = derive_resumption_psk(suite.hash_algorithm(), rms, nonce);
        let mut tbuf = [0u8; MAX_OPAQUE_TICKET_LEN];
        tbuf[..ticket.len()].copy_from_slice(ticket);
        out.new_ticket = Some(QuicTicketData {
            suite,
            issued_unix_s: self.now_unix_secs,
            lifetime_s,
            age_add,
            early_data_allowed,
            psk,
            alpn: self.negotiated_alpn,
            alpn_len: self.negotiated_alpn_len,
            ticket: tbuf,
            ticket_len: ticket.len(),
            transport_params: self.peer_transport_params,
            transport_params_len: self.peer_transport_params_len,
        });
        Ok(())
    }
}

impl Drop for QuicTlsClient {
    fn drop(&mut self) {
        self.hs_buf.zeroize();
    }
}

// ---------------------------------------------------------------------------
// Sans-IO RFC 9001 QUIC TLS 1.3 Server (`QuicTlsServer`)
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum QuicServerPhase {
    ExpectClientHello,
    ExpectClientFinished,
    Connected,
}

/// Sans-IO RFC 9001 TLS 1.3 server handshake machine driven by QUIC `CRYPTO` frames.
pub struct QuicTlsServer {
    config: TlsServerConfig,
    entropy: Option<ServerEntropy>,
    now_unix_secs: u64,
    phase: QuicServerPhase,
    failed: bool,
    local_transport_params: [u8; MAX_QUIC_TRANSPORT_PARAMS_LEN],
    local_transport_params_len: usize,
    local_tp_hash: [u8; 32],
    peer_transport_params: [u8; MAX_QUIC_TRANSPORT_PARAMS_LEN],
    peer_transport_params_len: usize,
    transcript: TranscriptHash,
    negotiated_suite: Option<CipherSuite>,
    negotiated_group: Option<NamedGroup>,
    negotiated_alpn: [u8; MAX_ALPN_LEN],
    negotiated_alpn_len: usize,
    early_data_accepted: bool,
    client_hs_secret: Option<SecretBytes>,
    client_app_secret: Option<SecretBytes>,
    server_app_secret: Option<SecretBytes>,
    master_secret: Option<MasterSecret>,
    ticket_nonce: [u8; 8],
    ticket_aead_nonce: [u8; 12],
    ticket_age_add: u32,
    hs_buf: ByteBuf<QUIC_HS_BUF_CAP>,
}

impl QuicTlsServer {
    /// Create a fresh QUIC TLS 1.3 server handshake machine.
    pub fn new(
        config: &TlsServerConfig,
        local_transport_params: &[u8],
        entropy: ServerEntropy,
        now_unix_secs: u64,
    ) -> Result<Self, TlsError> {
        if local_transport_params.len() > MAX_QUIC_TRANSPORT_PARAMS_LEN {
            return Err(HandshakeError::BufferTooSmall.into());
        }
        let mut tp = [0u8; MAX_QUIC_TRANSPORT_PARAMS_LEN];
        tp[..local_transport_params.len()].copy_from_slice(local_transport_params);
        let ticket_nonce = entropy.ticket_nonce;
        let ticket_aead_nonce = entropy.ticket_aead_nonce;
        let ticket_age_add = entropy.ticket_age_add;

        Ok(Self {
            config: config.clone_config(),
            entropy: Some(entropy),
            now_unix_secs,
            phase: QuicServerPhase::ExpectClientHello,
            failed: false,
            local_transport_params: tp,
            local_transport_params_len: local_transport_params.len(),
            local_tp_hash: hash_stable_transport_params(local_transport_params)
                .ok_or(HandshakeError::MalformedMessage("local QUIC transport parameters"))?,
            peer_transport_params: [0u8; MAX_QUIC_TRANSPORT_PARAMS_LEN],
            peer_transport_params_len: 0,
            transcript: TranscriptHash::new(),
            negotiated_suite: None,
            negotiated_group: None,
            negotiated_alpn: [0u8; MAX_ALPN_LEN],
            negotiated_alpn_len: 0,
            early_data_accepted: false,
            client_hs_secret: None,
            client_app_secret: None,
            server_app_secret: None,
            master_secret: None,
            ticket_nonce,
            ticket_aead_nonce,
            ticket_age_add,
            hs_buf: ByteBuf::new(),
        })
    }

    #[inline]
    #[must_use]
    pub const fn is_connected(&self) -> bool {
        !self.failed && matches!(self.phase, QuicServerPhase::Connected)
    }

    /// Whether the server has already processed the client's `ClientHello` (and decided on 0-RTT).
    #[inline]
    #[must_use]
    pub const fn is_client_hello_processed(&self) -> bool {
        !matches!(self.phase, QuicServerPhase::ExpectClientHello)
    }

    #[inline]
    #[must_use]
    pub const fn negotiated_group(&self) -> Option<NamedGroup> {
        self.negotiated_group
    }

    /// Derive candidate next-phase 1-RTT packet protection keys WITHOUT mutating stored secrets,
    /// retaining original header-protection keys per RFC 9001 §6.1. Call
    /// [`Self::commit_one_rtt_key_update`] ONLY after authenticating a packet in the new phase.
    #[must_use]
    pub fn peek_next_one_rtt_keys(&self, current: &QuicKeyPair) -> Option<QuicKeyPair> {
        let suite = self.negotiated_suite?;
        let alg = suite.hash_algorithm();
        let next_client = update_quic_secret(alg, self.client_app_secret.as_ref()?);
        let next_server = update_quic_secret(alg, self.server_app_secret.as_ref()?);
        Some(QuicKeyPair {
            local: current.local.with_updated_packet_secret(&next_server),
            remote: current.remote.with_updated_packet_secret(&next_client),
        })
    }

    /// Commit an authenticated RFC 9001 §6.1 1-RTT key-phase update.
    pub fn commit_one_rtt_key_update(&mut self) {
        if let Some(suite) = self.negotiated_suite {
            let alg = suite.hash_algorithm();
            if let Some(cur_c) = self.client_app_secret.as_ref() {
                self.client_app_secret = Some(update_quic_secret(alg, cur_c));
            }
            if let Some(cur_s) = self.server_app_secret.as_ref() {
                self.server_app_secret = Some(update_quic_secret(alg, cur_s));
            }
        }
    }

    #[inline]
    #[must_use]
    pub const fn early_data_accepted(&self) -> bool {
        self.early_data_accepted
    }

    #[inline]
    #[must_use]
    pub const fn negotiated_suite(&self) -> Option<CipherSuite> {
        self.negotiated_suite
    }

    #[inline]
    #[must_use]
    pub fn negotiated_alpn(&self) -> Option<&[u8]> {
        if self.negotiated_alpn_len == 0 {
            None
        } else {
            Some(&self.negotiated_alpn[..self.negotiated_alpn_len])
        }
    }

    #[inline]
    #[must_use]
    pub fn peer_transport_params(&self) -> Option<&[u8]> {
        if self.peer_transport_params_len == 0 {
            None
        } else {
            Some(&self.peer_transport_params[..self.peer_transport_params_len])
        }
    }

    /// Feed inbound QUIC `CRYPTO` bytes received at `level` into `out`.
    /// `is_ticket_replayed` lets the endpoint enforce single-use anti-replay on 0-RTT tickets.
    /// An error permanently closes the handshake and discards the step's output.
    pub fn handle_crypto_into(
        &mut self,
        level: QuicEncryptionLevel,
        data: &[u8],
        is_ticket_replayed: impl Fn(&[u8; 8]) -> bool,
        out: &mut QuicTlsOutput,
    ) -> Result<(), TlsError> {
        out.clear();
        if self.failed {
            return Err(TlsError::ConnectionClosed);
        }
        let result = self.process_crypto(level, data, is_ticket_replayed, out);
        if result.is_err() {
            self.failed = true;
            out.clear();
        }
        result
    }

    fn process_crypto(
        &mut self,
        level: QuicEncryptionLevel,
        data: &[u8],
        is_ticket_replayed: impl Fn(&[u8; 8]) -> bool,
        out: &mut QuicTlsOutput,
    ) -> Result<(), TlsError> {
        if data.is_empty() {
            return Ok(());
        }
        let valid_level = match self.phase {
            QuicServerPhase::ExpectClientHello => level == QuicEncryptionLevel::Initial,
            QuicServerPhase::ExpectClientFinished => level == QuicEncryptionLevel::Handshake,
            QuicServerPhase::Connected => false,
        };
        if !valid_level {
            return Err(HandshakeError::UnexpectedMessage {
                expected: "ClientHello at Initial or Finished at Handshake",
                got: data[0],
            }
            .into());
        }
        if !self.hs_buf.try_extend(data) {
            return Err(HandshakeError::MessageTooLarge {
                len: self.hs_buf.len().saturating_add(data.len()),
                max: QUIC_HS_BUF_CAP,
            }
            .into());
        }

        while self.hs_buf.len() >= 4 {
            let buf = self.hs_buf.as_slice();
            let body_len =
                (usize::from(buf[1]) << 16) | (usize::from(buf[2]) << 8) | usize::from(buf[3]);
            let total = 4usize.saturating_add(body_len);
            if total > QUIC_HS_BUF_CAP {
                return Err(HandshakeError::MessageTooLarge {
                    len: total,
                    max: QUIC_HS_BUF_CAP,
                }
                .into());
            }
            if self.hs_buf.len() < total {
                break;
            }

            let mut msg = [0u8; QUIC_HS_BUF_CAP];
            msg[..total].copy_from_slice(&self.hs_buf.as_slice()[..total]);
            self.hs_buf.consume(total);

            if matches!(msg[0], HT_CLIENT_HELLO | HT_FINISHED) && !self.hs_buf.is_empty() {
                return Err(HandshakeError::QUIC_TRAILING_CRYPTO.into());
            }
            match self.phase {
                QuicServerPhase::ExpectClientHello => {
                    self.on_client_hello(&msg[..total], &is_ticket_replayed, out)?;
                }
                QuicServerPhase::ExpectClientFinished => {
                    self.on_client_finished(&msg[..total], out)?;
                }
                QuicServerPhase::Connected => {
                    return Err(HandshakeError::UnexpectedMessage {
                        expected: "none",
                        got: msg[0],
                    }
                    .into());
                }
            }
        }
        Ok(())
    }

    /// Feed inbound QUIC `CRYPTO` bytes received at `level`.
    /// `is_ticket_replayed` lets the endpoint enforce single-use anti-replay on 0-RTT tickets.
    pub fn handle_crypto(
        &mut self,
        level: QuicEncryptionLevel,
        data: &[u8],
        is_ticket_replayed: impl Fn(&[u8; 8]) -> bool,
    ) -> Result<QuicTlsOutput, TlsError> {
        let mut out = QuicTlsOutput::empty();
        self.handle_crypto_into(level, data, is_ticket_replayed, &mut out)?;
        Ok(out)
    }

    fn on_client_hello(
        &mut self,
        raw_ch: &[u8],
        is_ticket_replayed: &impl Fn(&[u8; 8]) -> bool,
        out: &mut QuicTlsOutput,
    ) -> Result<(), TlsError> {
        let parsed = parse_client_hello(raw_ch, self.config.policy, &self.config.alpn)?;
        // RFC 9001 §8.4: QUIC forbids TLS 1.3 middlebox compatibility mode (legacy_session_id MUST be empty).
        if !parsed.legacy_session_id.is_empty() {
            return Err(HandshakeError::MalformedMessage(
                "QUIC ClientHello must have empty legacy_session_id",
            )
            .into());
        }
        let Some(peer_tp) = parsed.quic_transport_params else {
            return Err(HandshakeError::MissingExtension(EXT_QUIC_TRANSPORT_PARAMETERS).into());
        };
        if peer_tp.len() > MAX_QUIC_TRANSPORT_PARAMS_LEN {
            return Err(HandshakeError::BufferTooSmall.into());
        }
        let proto = parsed.negotiated_alpn.ok_or(HandshakeError::InvalidAlpn)?;
        self.peer_transport_params[..peer_tp.len()].copy_from_slice(peer_tp);
        self.peer_transport_params_len = peer_tp.len();
        self.negotiated_alpn[..proto.len()].copy_from_slice(proto);
        self.negotiated_alpn_len = proto.len();

        let entropy = self
            .entropy
            .take()
            .ok_or(HandshakeError::MalformedMessage("missing server entropy"))?;

        // Check if client offered a valid, unexpired, policy-permitted, non-replayed PSK ticket.
        let mut chosen_suite = parsed.suite;
        let mut accepted_psk: Option<OpenedServerTicket> = None;
        let mut allow_early_for_ticket = false;
        if let (true, Some(id_blob), Some(obf_age), Some(binder), Some(binders_off)) = (
            self.config.accept_early_data,
            parsed.psk_identity,
            parsed.psk_obfuscated_age,
            parsed.psk_binder,
            parsed.psk_binders_offset,
        ) {
            if let Some(opened) = open_server_ticket(&self.config.ticket_key, id_blob) {
                let suite_allowed = server_suites_for_policy(self.config.policy).contains(&opened.suite)
                    && parsed.offered_suite(opened.suite);
                let current = ticket_is_current(
                    opened.issued_unix_s,
                    opened.lifetime_s,
                    self.now_unix_secs,
                );
                let alpn_matches = opened.alpn[..opened.alpn_len]
                    == self.negotiated_alpn[..self.negotiated_alpn_len];
                if suite_allowed && current && alpn_matches && !is_ticket_replayed(&opened.nonce8) {
                    let alg = opened.suite.hash_algorithm();
                    let ks_check = KeySchedule::new_with_psk(alg, opened.psk.as_bytes());
                    let binder_key = ks_check.derive_binder_key();
                    let truncated = raw_ch
                        .get(..binders_off)
                        .ok_or(HandshakeError::InvalidFinishedMac)?;
                    let trunc_hash = alg.digest(truncated);
                    if !verify_finished_mac(alg, &binder_key, &trunc_hash, binder) {
                        return Err(HandshakeError::InvalidFinishedMac.into());
                    }
                    // RFC 8446 §4.2.10: compare the client's de-obfuscated age to elapsed time.
                    let client_age_ms = u64::from(obf_age.wrapping_sub(opened.age_add));
                    let server_age_ms =
                        (self.now_unix_secs - opened.issued_unix_s).saturating_mul(1_000);
                    let age_window_ok = client_age_ms.abs_diff(server_age_ms) <= 60_000;
                    chosen_suite = opened.suite;
                    allow_early_for_ticket =
                        parsed.has_early_data && age_window_ok && opened.tp_hash == self.local_tp_hash;
                    accepted_psk = Some(opened);
                }
            }
        }

        if accepted_psk.is_none() && !parsed.has_signature_algorithms {
            return Err(HandshakeError::MissingExtension(EXT_SIGNATURE_ALGORITHMS).into());
        }
        let mut server_share = [0u8; MAX_SERVER_SHARE_LEN];
        let mut shared_secret = ZeroizeArray([0u8; 64]);
        let (share_len, ss_len) = server_key_agreement(
            parsed.group,
            parsed.peer_key_share,
            &entropy,
            &mut server_share,
            &mut shared_secret.0,
        )?;

        self.transcript.update(raw_ch);
        let alg = chosen_suite.hash_algorithm();

        let (mut ks, psk_selected, early_accepted) = if let Some(ref opened) = accepted_psk {
            let ks = KeySchedule::new_with_psk(alg, opened.psk.as_bytes());
            let early = allow_early_for_ticket;
            if early {
                let ch_hash = self.transcript.current_hash(alg);
                let c_early = ks.derive_client_early_traffic_secret(&ch_hash);
                out.zero_rtt_keys = Some(QuicPacketKeys::from_secret(chosen_suite, &c_early));
                out.consumed_ticket_nonce = Some(opened.nonce8);
            }
            (ks, true, early)
        } else {
            (KeySchedule::new(alg), false, false)
        };
        self.early_data_accepted = early_accepted;
        out.early_data_accepted = early_accepted;

        // Validate server signing scheme before emitting ServerHello if full handshake is used.
        let signing_key = if !psk_selected {
            let sk = self.config.signing_key()?;
            if !parsed.offered_signature_scheme(sk.scheme()) {
                return Err(
                    HandshakeError::UnsupportedSignatureScheme(sk.scheme().wire_code()).into(),
                );
            }
            Some(sk)
        } else {
            None
        };

        // ServerHello -> Initial CRYPTO
        let mut sh_buf = [0u8; MAX_SERVER_HELLO_LEN];
        let sh_len = build_server_hello(
            &entropy.server_random,
            parsed.legacy_session_id,
            chosen_suite,
            parsed.group,
            &server_share[..share_len],
            psk_selected.then_some(0),
            &mut sh_buf,
        )?;
        let sh_msg = &sh_buf[..sh_len];
        self.transcript.update(sh_msg);
        if !out.crypto_initial.try_extend(sh_msg) {
            return Err(TlsError::BufferFull);
        }

        // Derive Handshake keys
        let ch_to_sh = self.transcript.current_hash(alg);
        let (client_hs, server_hs) =
            ks.derive_handshake_traffic_secrets(&shared_secret.0[..ss_len], &ch_to_sh);
        drop(shared_secret);
        out.handshake_keys = Some(QuicKeyPair {
            local: QuicPacketKeys::from_secret(chosen_suite, &server_hs),
            remote: QuicPacketKeys::from_secret(chosen_suite, &client_hs),
        });

        // EncryptedExtensions -> Handshake CRYPTO
        let mut ee_buf = [0u8; MAX_EE_MSG_LEN];
        let ee_len = build_encrypted_extensions(
            parsed.negotiated_alpn,
            Some(&self.local_transport_params[..self.local_transport_params_len]),
            early_accepted,
            &mut ee_buf,
        )?;
        let ee_msg = &ee_buf[..ee_len];
        self.transcript.update(ee_msg);
        if !out.crypto_handshake.try_extend(ee_msg) {
            return Err(TlsError::BufferFull);
        }

        // Certificate + CertificateVerify (only for non-PSK full handshake)
        if let Some(signing_key) = signing_key {
            let mut cert_buf = [0u8; MAX_CERT_MSG_LEN];
            let cert_len = build_certificate_msg(self.config.cert_der(), &mut cert_buf)?;
            let cert_msg = &cert_buf[..cert_len];
            self.transcript.update(cert_msg);
            if !out.crypto_handshake.try_extend(cert_msg) {
                return Err(TlsError::BufferFull);
            }

            let before_cv = self.transcript.current_hash(alg);
            let mut cv_buf = [0u8; MAX_CERT_VERIFY_SIG_LEN + 16];
            let cv_len = build_certificate_verify_msg(&signing_key, &before_cv, &mut cv_buf)?;
            let cv_msg = &cv_buf[..cv_len];
            self.transcript.update(cv_msg);
            if !out.crypto_handshake.try_extend(cv_msg) {
                return Err(TlsError::BufferFull);
            }
        }

        // Server Finished -> Handshake CRYPTO
        let before_sf = self.transcript.current_hash(alg);
        let sf_vd = compute_finished_verify_data(alg, &server_hs, &before_sf);
        let mut sf_buf = [0u8; 4 + 48];
        let sf_len = build_finished_msg(&sf_vd, &mut sf_buf)?;
        let sf_msg = &sf_buf[..sf_len];
        self.transcript.update(sf_msg);
        if !out.crypto_handshake.try_extend(sf_msg) {
            return Err(TlsError::BufferFull);
        }

        // Derive 1-RTT application keys
        let ch_to_sf = self.transcript.current_hash(alg);
        let (client_app, server_app, master_secret) =
            ks.derive_application_and_master_secrets(&ch_to_sf);
        out.one_rtt_keys = Some(QuicKeyPair {
            local: QuicPacketKeys::from_secret(chosen_suite, &server_app),
            remote: QuicPacketKeys::from_secret(chosen_suite, &client_app),
        });

        self.negotiated_suite = Some(chosen_suite);
        self.negotiated_group = Some(parsed.group);
        self.client_hs_secret = Some(client_hs);
        self.client_app_secret = Some(client_app);
        self.server_app_secret = Some(server_app);
        self.master_secret = Some(master_secret);
        self.phase = QuicServerPhase::ExpectClientFinished;
        Ok(())
    }

    fn on_client_finished(
        &mut self,
        raw_cf: &[u8],
        out: &mut QuicTlsOutput,
    ) -> Result<(), TlsError> {
        if raw_cf.len() < 4 || raw_cf[0] != HT_FINISHED {
            return Err(HandshakeError::UnexpectedMessage {
                expected: "Finished",
                got: raw_cf.first().copied().unwrap_or(0),
            }
            .into());
        }
        let body = &raw_cf[4..];
        let suite = self
            .negotiated_suite
            .ok_or(HandshakeError::MalformedMessage("missing suite"))?;
        let alg = suite.hash_algorithm();
        let before_cf = self.transcript.current_hash(alg);
        let client_hs = self
            .client_hs_secret
            .take()
            .ok_or(HandshakeError::MalformedMessage("missing client_hs"))?;
        if !verify_finished_mac(alg, &client_hs, &before_cf, body) {
            return Err(HandshakeError::InvalidFinishedMac.into());
        }
        drop(client_hs);

        self.transcript.update(raw_cf);
        self.phase = QuicServerPhase::Connected;
        out.handshake_complete = true;
        out.early_data_accepted = self.early_data_accepted;

        // Emit NewSessionTicket in 1-RTT CRYPTO when server accepts early data & has a non-zero ticket_key.
        if let Some(master) = self.master_secret.take() {
            if !self.config.accept_early_data
                || ct_eq_bytes(&self.config.ticket_key, &[0u8; 32]).declassify_bool()
            {
                return Ok(());
            }
            let ch_to_cf = self.transcript.current_hash(alg);
            let rms = master.derive_resumption_master_secret(&ch_to_cf);
            let lifetime_s: u32 = 3_600;
            let psk = derive_resumption_psk(alg, &rms, &self.ticket_nonce);
            let spec = ServerTicketSpec {
                aead_nonce: self.ticket_aead_nonce,
                replay_nonce: self.ticket_nonce,
                suite,
                issued_unix_s: self.now_unix_secs,
                lifetime_s,
                age_add: self.ticket_age_add,
                psk: &psk,
                alpn: &self.negotiated_alpn[..self.negotiated_alpn_len],
                tp_hash: self.local_tp_hash,
            };
            let mut blob = [0u8; MAX_OPAQUE_TICKET_LEN];
            if let Some(blob_len) = seal_server_ticket(&self.config.ticket_key, &spec, &mut blob) {
                let mut nst = [0u8; 448];
                let mut w = Writer::new(&mut nst);
                w.push_u8(HT_NEW_SESSION_TICKET)?;
                let body_at = w.reserve_u24()?;
                w.push_u32(lifetime_s)?;
                w.push_u32(self.ticket_age_add)?;
                w.push_u8(8)?;
                w.push_slice(&self.ticket_nonce)?;
                let blen = u16::try_from(blob_len).map_err(|_| HandshakeError::BufferTooSmall)?;
                w.push_u16(blen)?;
                w.push_slice(&blob[..blob_len])?;
                // Extensions: early_data(0x002A) with max_early_data_size = 0xFFFF_FFFF (RFC 9001 §4.6.1).
                w.push_u16(8)?;
                w.push_u16(EXT_EARLY_DATA)?;
                w.push_u16(4)?;
                w.push_u32(u32::MAX)?;
                w.patch_u24(body_at)?;
                let nst_msg = w.written();
                if !out.crypto_one_rtt.try_extend(nst_msg) {
                    return Err(TlsError::BufferFull);
                }
            }
        }
        Ok(())
    }
}

impl Drop for QuicTlsServer {
    fn drop(&mut self) {
        self.hs_buf.zeroize();
    }
}

// ---------------------------------------------------------------------------
// Internal helpers
// ---------------------------------------------------------------------------

struct QuicClientEntropy {
    client_random: [u8; 32],
    x25519_sk: [u8; 32],
    hybrid_x25519_sk: [u8; 32],
    mlkem_d: [u8; 32],
    mlkem_z: [u8; 32],
}

impl QuicClientEntropy {
    fn from_client_entropy(e: &ClientEntropy) -> Self {
        let (client_random, x25519_sk, hybrid_x25519_sk, mlkem_d, mlkem_z) = e.quic_parts();
        Self { client_random, x25519_sk, hybrid_x25519_sk, mlkem_d, mlkem_z }
    }
}

impl Drop for QuicClientEntropy {
    fn drop(&mut self) {
        zeroize_bytes(&mut self.x25519_sk);
        zeroize_bytes(&mut self.hybrid_x25519_sk);
        zeroize_bytes(&mut self.mlkem_d);
        zeroize_bytes(&mut self.mlkem_z);
    }
}

fn client_suites_for_policy(policy: TlsPolicy) -> &'static [CipherSuite] {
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

fn client_groups_for_policy(policy: TlsPolicy) -> &'static [NamedGroup] {
    match policy {
        // Advertise only groups for which the QUIC ClientHello sends initial key shares.
        TlsPolicy::HybridPostQuantumPreferred => &[NamedGroup::X25519MlKem768, NamedGroup::X25519],
        TlsPolicy::PostQuantumRequired => &[NamedGroup::X25519MlKem768],
        TlsPolicy::ClassicalOnly => &[NamedGroup::X25519],
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{RootCertStore, RootStoreVerifier};
    use QuicEncryptionLevel::{Handshake, Initial};

    const TICKET_KEY: [u8; 32] = [7; 32];
    const ISSUED: u64 = 100;

    fn client(
        name: &str,
        ticket: Option<&QuicTicketData>,
        now: u64,
    ) -> (QuicTlsClient, QuicTlsOutput) {
        let mut config = TlsClientConfig::with_policy(TlsPolicy::ClassicalOnly);
        assert!(config.alpn.push(b"h3"));
        QuicTlsClient::new(
            &config,
            ServerName::try_from_str(name).unwrap(),
            &[],
            ticket,
            ClientEntropy::from_seed([1; 64]),
            now,
        )
        .unwrap()
    }

    fn server(now: u64) -> QuicTlsServer {
        let mut config = crate::tests::test_server_config();
        assert!(config.alpn.push(b"h3"));
        config.policy = TlsPolicy::ClassicalOnly;
        config.accept_early_data = true;
        config.ticket_key = TICKET_KEY;
        QuicTlsServer::new(&config, &[], ServerEntropy::from_seed([2; 64]), now).unwrap()
    }

    fn ticket_spec<'a>(psk: &'a SecretBytes, alpn: &'a [u8]) -> ServerTicketSpec<'a> {
        ServerTicketSpec {
            aead_nonce: [3; 12],
            replay_nonce: [4; 8],
            suite: CipherSuite::TlsAes128GcmSha256,
            issued_unix_s: ISSUED,
            lifetime_s: 3600,
            age_add: 42,
            psk,
            alpn,
            tp_hash: hash_stable_transport_params(&[]).unwrap(),
        }
    }

    fn ticket() -> QuicTicketData {
        let psk = SecretBytes::from_slice(&[5; 32]);
        let spec = ticket_spec(&psk, b"h3");
        let mut alpn = [0; MAX_ALPN_LEN];
        alpn[..2].copy_from_slice(b"h3");
        let mut ticket = [0; MAX_OPAQUE_TICKET_LEN];
        let ticket_len = seal_server_ticket(&TICKET_KEY, &spec, &mut ticket).unwrap();
        QuicTicketData {
            suite: spec.suite,
            issued_unix_s: spec.issued_unix_s,
            lifetime_s: spec.lifetime_s,
            age_add: spec.age_add,
            early_data_allowed: true,
            psk,
            alpn,
            alpn_len: 2,
            ticket,
            ticket_len,
            transport_params: [0; MAX_QUIC_TRANSPORT_PARAMS_LEN],
            transport_params_len: 0,
        }
    }

    #[test]
    fn initial_client_keys_match_rfc9001_appendix_a() {
        let keys = derive_initial_keys(&[0x83, 0x94, 0xc8, 0xf0, 0x3e, 0x51, 0x57, 0x08], true);
        assert_eq!(
            keys.local.key.as_bytes(),
            b"\x1f\x36\x96\x13\xdd\x76\xd5\x46\x77\x30\xef\xcb\xe3\xb1\xa2\x2d"
        );
        assert_eq!(&keys.local.iv, b"\xfa\x04\x4b\x2f\x42\xa3\xfd\x3b\x46\xfb\x25\x5c");
        assert_eq!(
            keys.local.hp_key.as_bytes(),
            b"\x9f\x50\x44\x9e\x04\xa0\xe8\x10\x28\x3a\x1e\x99\x33\xad\xed\xd2"
        );
    }

    #[test]
    fn invalid_ticket_alpn_leaves_output_untouched_and_zero_key_never_opens() {
        let mut blob = [0xaa; MAX_OPAQUE_TICKET_LEN];
        let psk = SecretBytes::from_slice(&[5; 32]);
        let long_alpn = [b'x'; MAX_ALPN_LEN + 1];
        assert!(
            seal_server_ticket(&TICKET_KEY, &ticket_spec(&psk, &long_alpn), &mut blob).is_none()
        );
        assert_eq!(blob, [0xaa; MAX_OPAQUE_TICKET_LEN]);
        let len = seal_server_ticket(&[0; 32], &ticket_spec(&psk, &[]), &mut blob).unwrap();
        assert!(open_server_ticket(&[0; 32], &blob[..len]).is_none());
    }

    #[test]
    fn ticket_limits_require_complete_parameter_framing() {
        assert!(hash_stable_transport_params(&[4, 1, 7]).is_some());
        assert!(hash_stable_transport_params(&[4, 1, 7, 5]).is_none());
        assert!(hash_stable_transport_params(&[4, 1, 7, 5, 2, 0]).is_none());
    }

    #[test]
    fn quic_requires_alpn_and_filters_tickets_before_sending_early_data() {
        let config = TlsClientConfig::new();
        assert_eq!(
            QuicTlsClient::new(
                &config,
                ServerName::try_from_str("example.com").unwrap(),
                &[],
                None,
                ClientEntropy::from_seed([1; 64]),
                ISSUED,
            ).err(),
            Some(HandshakeError::InvalidAlpn.into())
        );
        let mut old = ticket();
        old.alpn[..2].copy_from_slice(b"h2");
        let (mut c, ch) = client("example.com", Some(&old), ISSUED);
        assert!(c.offered_psk.is_none() && ch.zero_rtt_keys.is_none());
        let mut s = server(ISSUED);
        s.config.alpn = AlpnList::empty();
        assert_eq!(
            s.handle_crypto(Initial, ch.crypto_initial(), |_| false).err(),
            Some(HandshakeError::InvalidAlpn.into())
        );
        let missing = [0, 4, 0, 57, 0, 0];
        assert_eq!(
            c.on_encrypted_extensions(&missing, &missing),
            Err(TlsError::AlertReceived {
                level: 2,
                description: AlertDescription::NoApplicationProtocol,
            })
        );
    }

    #[test]
    fn encrypted_extensions_distinguish_forbidden_from_unsolicited() {
        let (mut c, _) = client("example.com", None, ISSUED);
        for ty in [
            EXT_KEY_SHARE, EXT_SUPPORTED_VERSIONS, EXT_SIGNATURE_ALGORITHMS, EXT_COOKIE,
            EXT_PSK_KEY_EXCHANGE_MODES, EXT_PRE_SHARED_KEY, 5, 18, 21, 47, 48, 49, 50,
        ] {
            let [hi, lo] = ty.to_be_bytes();
            let body = [0, 4, hi, lo, 0, 0];
            assert!(matches!(
                c.on_encrypted_extensions(&body, &body),
                Err(TlsError::Handshake(HandshakeError::PolicyViolation(_)))
            ));
        }
        let unknown = [0, 4, 0xfa, 0xfa, 0, 0];
        assert_eq!(
            c.on_encrypted_extensions(&unknown, &unknown),
            Err(HandshakeError::UnexpectedExtension(0xfafa).into())
        );
    }

    #[test]
    fn encrypted_extensions_require_one_transport_extension_and_an_offered_protocol() {
        let (mut c, _) = client("example.com", None, ISSUED);
        let missing = [0, 9, 0, 16, 0, 5, 0, 3, 2, b'h', b'3'];
        assert_eq!(
            c.on_encrypted_extensions(&missing, &missing),
            Err(HandshakeError::MissingExtension(EXT_QUIC_TRANSPORT_PARAMETERS).into())
        );
        assert!(c.negotiated_alpn().is_none());
        let duplicate = [0, 8, 0, 57, 0, 0, 0, 57, 0, 0];
        assert_eq!(
            c.on_encrypted_extensions(&duplicate, &duplicate),
            Err(HandshakeError::UnexpectedExtension(EXT_QUIC_TRANSPORT_PARAMETERS).into())
        );
        let unoffered = [0, 13, 0, 57, 0, 0, 0, 16, 0, 5, 0, 3, 2, b'h', b'2'];
        assert_eq!(
            c.on_encrypted_extensions(&unoffered, &unoffered),
            Err(HandshakeError::InvalidAlpn.into())
        );
    }

    #[test]
    fn client_hello_rejects_empty_alpn_entry_after_a_match() {
        let (_, ch) = client("example.com", None, ISSUED);
        let mut bytes = ch.crypto_initial().to_vec();
        let at = bytes.windows(9).position(|w| w == [0, 16, 0, 5, 0, 3, 2, b'h', b'3']).unwrap();
        bytes[at + 6..at + 9].copy_from_slice(&[1, b'h', 0]);
        let mut s = server(ISSUED);
        assert!(s.config.alpn.push(b"h"));
        assert_eq!(
            s.handle_crypto(Initial, &bytes, |_| false).err(),
            Some(HandshakeError::MalformedMessage("empty ALPN entry").into())
        );
    }

    #[test]
    fn wrong_level_is_fatal_even_for_a_partial_header() {
        let roots = RootCertStore::empty();
        let verifier = RootStoreVerifier(&roots);
        for level in [QuicEncryptionLevel::ZeroRtt, Handshake, QuicEncryptionLevel::OneRtt] {
            let (mut c, ch) = client("example.com", None, ISSUED);
            let mut s = server(ISSUED);
            assert!(matches!(
                c.handle_crypto(level, &[HT_SERVER_HELLO], &verifier),
                Err(TlsError::Handshake(HandshakeError::UnexpectedMessage { .. }))
            ));
            assert!(matches!(
                s.handle_crypto(level, &[HT_CLIENT_HELLO], |_| false),
                Err(TlsError::Handshake(HandshakeError::UnexpectedMessage { .. }))
            ));
            assert_eq!(
                s.handle_crypto(Initial, ch.crypto_initial(), |_| false).err(),
                Some(TlsError::ConnectionClosed)
            );
        }
    }

    #[test]
    fn future_ticket_is_neither_offered_nor_accepted() {
        let t = ticket();
        let (early, out) = client("example.com", Some(&t), ISSUED - 1);
        assert!(early.offered_psk.is_none() && out.zero_rtt_keys.is_none());

        let (mut c, ch) = client("example.com", Some(&t), ISSUED);
        assert!(c.has_0rtt());
        let sh = server(ISSUED - 1).handle_crypto(Initial, ch.crypto_initial(), |_| false).unwrap();
        assert!(!sh.early_data_accepted);
        c.handle_crypto(Initial, sh.crypto_initial(), &RootStoreVerifier(&RootCertStore::empty()))
            .unwrap();
        assert!(!c.psk_accepted);
    }

    #[test]
    fn invalid_binder_is_fatal_and_poisons_server() {
        let (_, ch) = client("example.com", Some(&ticket()), ISSUED);
        let mut bytes = ch.crypto_initial().to_vec();
        // The binder is the last field of the last extension.
        *bytes.last_mut().unwrap() ^= 1;
        let mut s = server(ISSUED);
        let mut out = QuicTlsOutput::empty();
        assert_eq!(
            s.handle_crypto_into(Initial, &bytes, |_| false, &mut out),
            Err(HandshakeError::InvalidFinishedMac.into())
        );
        assert_eq!(
            s.handle_crypto_into(Initial, ch.crypto_initial(), |_| false, &mut out),
            Err(TlsError::ConnectionClosed)
        );
    }

    #[test]
    fn full_handshake_requires_signature_algorithms() {
        let (_, ch) = client("example.com", None, ISSUED);
        let mut bytes = ch.crypto_initial().to_vec();
        // Rename the signature_algorithms extension without changing framing.
        let at = bytes.windows(6).position(|w| w == [0, 13, 0, 14, 0, 12]).unwrap();
        bytes[at..at + 2].copy_from_slice(&0xfefeu16.to_be_bytes());
        assert_eq!(
            server(ISSUED).handle_crypto(Initial, &bytes, |_| false).err(),
            Some(HandshakeError::MissingExtension(EXT_SIGNATURE_ALGORITHMS).into())
        );
    }

    #[test]
    fn downgrade_sentinels_poison_client() {
        let roots = RootCertStore::empty();
        let verifier = RootStoreVerifier(&roots);
        for sentinel in [b"DOWNGRD\x00", b"DOWNGRD\x01"] {
            let (mut c, _) = client("example.com", None, ISSUED);
            let mut msg = [0; 38];
            msg[..6].copy_from_slice(&[HT_SERVER_HELLO, 0, 0, 34, 3, 3]);
            msg[30..].copy_from_slice(sentinel);
            let mut out = QuicTlsOutput::empty();
            assert_eq!(
                c.handle_crypto_into(Initial, &msg, &verifier, &mut out),
                Err(HandshakeError::InvalidServerHello("TLS downgrade sentinel").into())
            );
            assert_eq!(
                c.handle_crypto_into(Initial, &[], &verifier, &mut out),
                Err(TlsError::ConnectionClosed)
            );
        }
    }

    #[test]
    fn server_name_acknowledgment_requires_dns_offer_and_empty_body() {
        // Each list also carries the mandatory QUIC transport parameters.
        let empty = [0, 17, 0, 0, 0, 0, 0, 57, 0, 0, 0, 16, 0, 5, 0, 3, 2, b'h', b'3'];
        let nonempty = [0, 9, 0, 0, 0, 1, 1, 0, 57, 0, 0];
        let (mut dns, _) = client("example.com", None, ISSUED);
        let (mut ip, _) = client("127.0.0.1", None, ISSUED);
        let invalid: Result<(), TlsError> =
            Err(HandshakeError::UnexpectedExtension(EXT_SERVER_NAME).into());
        assert_eq!(ip.on_encrypted_extensions(&empty, &empty), invalid);
        assert_eq!(dns.on_encrypted_extensions(&nonempty, &nonempty), invalid);
        dns.on_encrypted_extensions(&empty, &empty).unwrap();
    }

    #[test]
    fn ticket_rejects_duplicate_early_data() {
        let (mut c, _) = client("example.com", None, ISSUED);
        c.negotiated_suite = Some(CipherSuite::TlsAes128GcmSha256);
        c.resumption_master_secret = Some(SecretBytes::from_slice(&[6; 32]));
        let mut body = [
            0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 7, 0, 16, 0, 42, 0, 4, 255, 255, 255, 255, 0, 42, 0,
            4, 255, 255, 255, 255,
        ];
        assert_eq!(
            c.on_new_session_ticket(&body, &mut QuicTlsOutput::empty()),
            Err(HandshakeError::UnexpectedExtension(EXT_EARLY_DATA).into())
        );
        body[13] = 8;
        let mut out = QuicTlsOutput::empty();
        c.on_new_session_ticket(&body[..22], &mut out).unwrap();
        assert!(out.new_ticket.unwrap().early_data_allowed);
    }

    #[test]
    fn rejects_partial_messages_after_each_encryption_level_transition() {
        let roots = RootCertStore::empty();
        let verifier = RootStoreVerifier(&roots);
        let t = ticket();
        let trailing: Result<(), TlsError> =
            Err(HandshakeError::MalformedMessage("trailing CRYPTO bytes at level change").into());
        // Exercise all four boundaries with valid authenticated flights, then a clean control.
        for boundary in 0..=4 {
            let (mut c, mut ch) = client("example.com", Some(&t), ISSUED);
            let mut s = server(ISSUED);
            let mut flight = QuicTlsOutput::empty();
            if boundary == 0 {
                assert!(ch.crypto_initial.try_extend(&[HT_FINISHED]));
                assert_eq!(
                    s.handle_crypto_into(Initial, ch.crypto_initial(), |_| false, &mut flight),
                    trailing
                );
                continue;
            }
            s.handle_crypto_into(Initial, ch.crypto_initial(), |_| false, &mut flight).unwrap();
            assert!(flight.early_data_accepted);
            let mut reply = QuicTlsOutput::empty();
            if boundary == 1 {
                assert!(flight.crypto_initial.try_extend(&[HT_ENCRYPTED_EXTENSIONS]));
                assert_eq!(
                    c.handle_crypto_into(Initial, flight.crypto_initial(), &verifier, &mut reply),
                    trailing
                );
                continue;
            }
            c.handle_crypto_into(Initial, flight.crypto_initial(), &verifier, &mut reply).unwrap();
            if boundary == 2 {
                assert!(flight.crypto_handshake.try_extend(&[HT_NEW_SESSION_TICKET]));
                assert_eq!(
                    c.handle_crypto_into(
                        Handshake,
                        flight.crypto_handshake(),
                        &verifier,
                        &mut reply
                    ),
                    trailing
                );
                continue;
            }
            c.handle_crypto_into(Handshake, flight.crypto_handshake(), &verifier, &mut reply)
                .unwrap();
            assert!(reply.handshake_complete);
            if boundary == 3 {
                assert!(reply.crypto_handshake.try_extend(&[HT_NEW_SESSION_TICKET]));
                assert_eq!(
                    s.handle_crypto_into(
                        Handshake,
                        reply.crypto_handshake(),
                        |_| false,
                        &mut flight
                    ),
                    trailing
                );
                continue;
            }
            s.config.ticket_key.fill(0);
            s.handle_crypto_into(Handshake, reply.crypto_handshake(), |_| false, &mut flight)
                .unwrap();
            assert!(flight.handshake_complete && flight.crypto_one_rtt().is_empty());
        }
    }
}
