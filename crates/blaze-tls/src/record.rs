//! RFC 8446 §5 TLS 1.3 record framing and AEAD encryption/decryption.
//!
//! Uses `blaze-pqc`'s constant-time, table-free, zero-`unsafe` `Aes128Gcm`, `Aes256Gcm`,
//! and `ChaCha20Poly1305` directly with RFC 8446 §5.3 sequence-XOR 96-bit nonces and
//! RFC 8446 §5.4 inner content type framing.

#![blaze::sans_io]

use core::fmt;

use blaze_pqc::aes_gcm::{
    AES_GCM_TAG_LEN, AES128_KEY_LEN, AES256_KEY_LEN, Aes128Gcm, Aes256Gcm, CHACHA20_KEY_LEN,
    ChaCha20Poly1305,
};
use blaze_pqc::zeroize_bytes;

use crate::error::{HandshakeError, RecordError};
use crate::key_schedule::{HashAlgorithm, SecretBytes, derive_traffic_key_and_iv};

/// TLS record header length in bytes (`type(1) || legacy_version(2) || length(2)`).
pub const RECORD_HEADER_LEN: usize = 5;

/// Maximum TLS 1.3 inner plaintext fragment length (RFC 8446 §5.1: `2^14 = 16384`).
pub const MAX_PLAINTEXT_LEN: usize = 16_384;

/// Maximum TLS 1.3 encrypted record payload length (RFC 8446 §5.2: `2^14 + 256 = 16640`).
pub const MAX_CIPHERTEXT_LEN: usize = MAX_PLAINTEXT_LEN + 256;

/// Maximum total TLS 1.3 record length on the wire (`5 + 16640 = 16645`).
pub const MAX_WIRE_RECORD_LEN: usize = RECORD_HEADER_LEN + MAX_CIPHERTEXT_LEN;

/// AEAD authentication tag length for all TLS 1.3 cipher suites (16 bytes).
pub const AEAD_TAG_LEN: usize = AES_GCM_TAG_LEN;

/// Legacy record version used for initial `ClientHello` (`TLS 1.0`, RFC 8446 §5.1).
pub const LEGACY_VERSION_TLS10: u16 = 0x0301;

/// Legacy record version used for all subsequent TLS 1.3 records (`TLS 1.2`, RFC 8446 §5.1).
pub const LEGACY_VERSION_TLS12: u16 = 0x0303;

/// Middlebox compatibility `ChangeCipherSpec` record bytes (RFC 8446 Appendix D.4).
pub const MIDDLEBOX_CCS_RECORD: [u8; 6] = [20, 0x03, 0x03, 0x00, 0x01, 0x01];

/// TLS 1.3 cipher suites (RFC 8446 §B.4).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum CipherSuite {
    /// `TLS_AES_128_GCM_SHA256` (`0x1301`).
    TlsAes128GcmSha256,
    /// `TLS_AES_256_GCM_SHA384` (`0x1302`).
    TlsAes256GcmSha384,
    /// `TLS_CHACHA20_POLY1305_SHA256` (`0x1303`).
    TlsChacha20Poly1305Sha256,
}

impl CipherSuite {
    /// Wire codepoint (big-endian `u16`).
    #[inline]
    #[must_use]
    pub const fn wire_code(self) -> u16 {
        match self {
            Self::TlsAes128GcmSha256 => 0x1301,
            Self::TlsAes256GcmSha384 => 0x1302,
            Self::TlsChacha20Poly1305Sha256 => 0x1303,
        }
    }

    /// Decode a wire cipher suite codepoint.
    #[inline]
    #[must_use]
    pub const fn from_wire(code: u16) -> Option<Self> {
        match code {
            0x1301 => Some(Self::TlsAes128GcmSha256),
            0x1302 => Some(Self::TlsAes256GcmSha384),
            0x1303 => Some(Self::TlsChacha20Poly1305Sha256),
            _ => None,
        }
    }

    /// Hash algorithm paired with this cipher suite.
    #[inline]
    #[must_use]
    pub const fn hash_algorithm(self) -> HashAlgorithm {
        match self {
            Self::TlsAes128GcmSha256 | Self::TlsChacha20Poly1305Sha256 => HashAlgorithm::Sha256,
            Self::TlsAes256GcmSha384 => HashAlgorithm::Sha384,
        }
    }

    /// AEAD symmetric key length in bytes (`16` or `32`).
    #[inline]
    #[must_use]
    pub const fn key_len(self) -> usize {
        match self {
            Self::TlsAes128GcmSha256 => AES128_KEY_LEN,
            Self::TlsAes256GcmSha384 => AES256_KEY_LEN,
            Self::TlsChacha20Poly1305Sha256 => CHACHA20_KEY_LEN,
        }
    }

    /// Whether this suite provides 256-bit symmetric security.
    #[inline]
    #[must_use]
    pub const fn is_256_bit(self) -> bool {
        match self {
            Self::TlsAes256GcmSha384 | Self::TlsChacha20Poly1305Sha256 => true,
            Self::TlsAes128GcmSha256 => false,
        }
    }
}

/// TLS record content type (RFC 8446 §5.1).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ContentType {
    /// `change_cipher_spec(20)` — only permitted for middlebox compatibility during handshake.
    ChangeCipherSpec,
    /// `alert(21)`.
    Alert,
    /// `handshake(22)`.
    Handshake,
    /// `application_data(23)`.
    ApplicationData,
}

impl ContentType {
    /// Decode a wire content type byte.
    #[inline]
    #[must_use]
    pub const fn from_u8(byte: u8) -> Option<Self> {
        match byte {
            20 => Some(Self::ChangeCipherSpec),
            21 => Some(Self::Alert),
            22 => Some(Self::Handshake),
            23 => Some(Self::ApplicationData),
            _ => None,
        }
    }

    /// Encode to wire content type byte.
    #[inline]
    #[must_use]
    pub const fn to_u8(self) -> u8 {
        match self {
            Self::ChangeCipherSpec => 20,
            Self::Alert => 21,
            Self::Handshake => 22,
            Self::ApplicationData => 23,
        }
    }
}

/// RFC 8446 §5.1 requires consecutive fragments of a handshake message.
/// For encrypted records, check the authenticated inner type.
pub(crate) fn check_handshake_fragment(ct: ContentType, pending: bool) -> Result<(), HandshakeError> {
    if pending && ct != ContentType::Handshake {
        return Err(HandshakeError::UnexpectedMessage {
            expected: "handshake continuation",
            got: ct.to_u8(),
        });
    }
    Ok(())
}

enum AeadEngine {
    Aes128(Aes128Gcm),
    Aes256(Aes256Gcm),
    ChaCha20(ChaCha20Poly1305),
}

impl AeadEngine {
    fn new(suite: CipherSuite, key_bytes: &[u8]) -> Option<Self> {
        match suite {
            CipherSuite::TlsAes128GcmSha256 => {
                let mut k = [0; AES128_KEY_LEN];
                k.copy_from_slice(key_bytes.get(..AES128_KEY_LEN)?);
                let engine = Self::Aes128(Aes128Gcm::new(k));
                zeroize_bytes(&mut k);
                Some(engine)
            }
            CipherSuite::TlsAes256GcmSha384 => {
                let mut k = [0; AES256_KEY_LEN];
                k.copy_from_slice(key_bytes.get(..AES256_KEY_LEN)?);
                let engine = Self::Aes256(Aes256Gcm::new(k));
                zeroize_bytes(&mut k);
                Some(engine)
            }
            CipherSuite::TlsChacha20Poly1305Sha256 => {
                let mut k = [0; CHACHA20_KEY_LEN];
                k.copy_from_slice(key_bytes.get(..CHACHA20_KEY_LEN)?);
                let engine = Self::ChaCha20(ChaCha20Poly1305::new(k));
                zeroize_bytes(&mut k);
                Some(engine)
            }
        }
    }

    fn seal_in_place(&self, nonce: [u8; 12], aad: &[u8], buf: &mut [u8]) -> [u8; AEAD_TAG_LEN] {
        match self {
            Self::Aes128(a) => a.seal_in_place(nonce, aad, buf),
            Self::Aes256(a) => a.seal_in_place(nonce, aad, buf),
            Self::ChaCha20(a) => a.seal_in_place(nonce, aad, buf),
        }
    }

    fn open_in_place(
        &self,
        nonce: [u8; 12],
        aad: &[u8],
        buf: &mut [u8],
        tag: &[u8; AEAD_TAG_LEN],
    ) -> Result<(), RecordError> {
        let res = match self {
            Self::Aes128(a) => a.open_in_place(nonce, aad, buf, tag),
            Self::Aes256(a) => a.open_in_place(nonce, aad, buf, tag),
            Self::ChaCha20(a) => a.open_in_place(nonce, aad, buf, tag),
        };
        res.map_err(|_| RecordError::DecryptionFailed)
    }
}

/// Stateful per-direction TLS 1.3 record cipher (AEAD key + 12-byte static IV + 64-bit sequence
/// counter). Zeroizes key and IV material on `Drop`.
pub struct RecordCipher {
    engine: Option<AeadEngine>,
    iv: [u8; 12],
    seq: u64,
}

impl RecordCipher {
    /// Construct a directional record cipher from a TLS 1.3 traffic secret (RFC 8446 §7.3).
    #[must_use]
    pub fn from_traffic_secret(suite: CipherSuite, traffic_secret: &SecretBytes) -> Self {
        let (key, iv) =
            derive_traffic_key_and_iv(suite.hash_algorithm(), traffic_secret, suite.key_len());
        let engine = AeadEngine::new(suite, key.as_bytes());
        Self { engine, iv, seq: 0 }
    }

    /// Construct directly from raw key and IV bytes (useful for RFC test vectors).
    /// A short key leaves the cipher unusable. Both record operations then fail.
    #[must_use]
    pub fn from_raw(suite: CipherSuite, key_bytes: &[u8], iv: [u8; 12]) -> Self {
        let engine = AeadEngine::new(suite, key_bytes);
        Self { engine, iv, seq: 0 }
    }

    /// Compute the RFC 8446 §5.3 per-record 96-bit nonce (`iv XOR padded_seq`).
    fn next_nonce(&self) -> Result<([u8; 12], u64), RecordError> {
        let next_seq = self.seq.checked_add(1).ok_or(RecordError::SequenceOverflow)?;
        let mut nonce = self.iv;
        for (byte, seq_byte) in nonce.iter_mut().skip(4).zip(self.seq.to_be_bytes()) {
            *byte ^= seq_byte;
        }
        Ok((nonce, next_seq))
    }

    /// Encrypt one TLS 1.3 inner plaintext `(plaintext || content_type)` into a complete wire
    /// record in `out`, returning the total wire byte count written.
    pub fn seal_record(
        &mut self,
        content_type: ContentType,
        plaintext: &[u8],
        max_plaintext: usize,
        out: &mut [u8],
    ) -> Result<usize, RecordError> {
        let cap = max_plaintext.min(MAX_PLAINTEXT_LEN);
        if plaintext.len() > cap {
            return Err(RecordError::OversizedPlaintext { len: plaintext.len(), max: cap });
        }
        let inner_len = plaintext.len().checked_add(1).ok_or(RecordError::OutputBufferFull)?;
        let ct_len = inner_len.checked_add(AEAD_TAG_LEN).ok_or(RecordError::OutputBufferFull)?;
        let total_len = RECORD_HEADER_LEN.checked_add(ct_len).ok_or(RecordError::OutputBufferFull)?;
        let ct_len_u16 = u16::try_from(ct_len).map_err(|_| RecordError::OversizedCiphertext {
            len: ct_len,
            max: MAX_CIPHERTEXT_LEN,
        })?;
        let [len_hi, len_lo] = ct_len_u16.to_be_bytes();
        let header = [ContentType::ApplicationData.to_u8(), 0x03, 0x03, len_hi, len_lo];

        let engine = self.engine.as_ref().ok_or(RecordError::DecryptionFailed)?;
        let (nonce, next_seq) = self.next_nonce()?;
        let wire = out.get_mut(..total_len).ok_or(RecordError::OutputBufferFull)?;
        wire.get_mut(..RECORD_HEADER_LEN)
            .ok_or(RecordError::OutputBufferFull)?
            .copy_from_slice(&header);
        let payload = wire.get_mut(RECORD_HEADER_LEN..).ok_or(RecordError::OutputBufferFull)?;
        let body = payload.get_mut(..inner_len).ok_or(RecordError::OutputBufferFull)?;
        let (kind, content) = body.split_last_mut().ok_or(RecordError::OutputBufferFull)?;
        if content.len() != plaintext.len() {
            return Err(RecordError::OutputBufferFull);
        }
        content.copy_from_slice(plaintext);
        *kind = content_type.to_u8();
        let tag = engine.seal_in_place(nonce, &header, body);
        payload.get_mut(inner_len..)
            .ok_or(RecordError::OutputBufferFull)?
            .copy_from_slice(&tag);
        self.seq = next_seq;
        Ok(total_len)
    }

    /// Authenticate and decrypt a TLS 1.3 ciphertext record payload in place.
    ///
    /// On success, strips RFC 8446 §5.4 trailing zero padding and inner content type byte,
    /// returning `(inner_content_type, plaintext_len)` where plaintext lives in `payload[..plaintext_len]`.
    /// Authentication consumes a sequence number even if the inner plaintext is malformed.
    /// On any error after decryption, wipes the entire payload.
    pub fn open_record(
        &mut self,
        header: [u8; RECORD_HEADER_LEN],
        payload: &mut [u8],
        max_plaintext: usize,
    ) -> Result<(ContentType, usize), RecordError> {
        if payload.len() > MAX_CIPHERTEXT_LEN {
            return Err(RecordError::OversizedCiphertext {
                len: payload.len(),
                max: MAX_CIPHERTEXT_LEN,
            });
        }
        let len = payload.len();
        let body_len = len.checked_sub(AEAD_TAG_LEN)
            .ok_or(RecordError::TruncatedCiphertext { len })?;
        let tag: [u8; AEAD_TAG_LEN] = payload.get(body_len..)
            .ok_or(RecordError::TruncatedCiphertext { len })?
            .try_into()
            .map_err(|_| RecordError::TruncatedCiphertext { len })?;
        let body = payload.get_mut(..body_len).ok_or(RecordError::TruncatedCiphertext { len })?;
        if body.is_empty() {
            return Err(RecordError::TruncatedCiphertext { len });
        }
        let engine = self.engine.as_ref().ok_or(RecordError::DecryptionFailed)?;
        let (nonce, next_seq) = self.next_nonce()?;
        engine.open_in_place(nonce, &header, body, &tag)?;
        self.seq = next_seq;

        // The index of the last nonzero byte is also the plaintext length.
        let Some((plain_len, &ct_byte)) = body.iter().enumerate().rfind(|(_, b)| **b != 0) else {
            zeroize_bytes(payload);
            return Err(RecordError::EmptyInnerPlaintext);
        };
        let Some(inner_ct) = ContentType::from_u8(ct_byte) else {
            zeroize_bytes(payload);
            return Err(RecordError::InvalidInnerContentType(ct_byte));
        };
        let cap = max_plaintext.min(MAX_PLAINTEXT_LEN);
        if plain_len > cap {
            zeroize_bytes(payload);
            return Err(RecordError::OversizedPlaintext { len: plain_len, max: cap });
        }
        Ok((inner_ct, plain_len))
    }
}

impl fmt::Debug for RecordCipher {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("RecordCipher").field("seq", &self.seq).finish_non_exhaustive()
    }
}

impl Drop for RecordCipher {
    fn drop(&mut self) {
        zeroize_bytes(&mut self.iv);
        self.seq = 0;
    }
}

/// Write an unencrypted TLS record (used for `ClientHello`, `ServerHello`, and middlebox CCS).
pub fn write_plaintext_record(
    content_type: ContentType,
    legacy_version: u16,
    payload: &[u8],
    out: &mut [u8],
) -> Result<usize, RecordError> {
    if payload.len() > MAX_PLAINTEXT_LEN {
        return Err(RecordError::OversizedPlaintext {
            len: payload.len(),
            max: MAX_PLAINTEXT_LEN,
        });
    }
    let total = RECORD_HEADER_LEN.checked_add(payload.len()).ok_or(RecordError::OutputBufferFull)?;
    let len_u16 = u16::try_from(payload.len()).map_err(|_| RecordError::OversizedPlaintext {
        len: payload.len(),
        max: MAX_PLAINTEXT_LEN,
    })?;
    let [v_hi, v_lo] = legacy_version.to_be_bytes();
    let [l_hi, l_lo] = len_u16.to_be_bytes();
    let wire = out.get_mut(..total).ok_or(RecordError::OutputBufferFull)?;
    let content = wire.get_mut(RECORD_HEADER_LEN..).ok_or(RecordError::OutputBufferFull)?;
    if content.len() != payload.len() {
        return Err(RecordError::OutputBufferFull);
    }
    content.copy_from_slice(payload);
    wire.get_mut(..RECORD_HEADER_LEN)
        .ok_or(RecordError::OutputBufferFull)?
        .copy_from_slice(&[content_type.to_u8(), v_hi, v_lo, l_hi, l_lo]);
    Ok(total)
}

/// Inspect the leading 5-byte TLS record header in `buf` and validate its framing bounds.
///
/// Returns:
/// - `Ok(None)` if fewer than 5 bytes or fewer than `5 + record_len` bytes are available yet.
/// - `Ok(Some((content_type, header, payload_len)))` when a full record is buffered in `buf`.
/// - `Err(RecordError)` immediately on invalid content type, bad legacy version, or oversized record.
pub fn inspect_record(
    buf: &[u8],
    encrypted: bool,
    max_plaintext: usize,
) -> Result<Option<(ContentType, [u8; RECORD_HEADER_LEN], usize)>, RecordError> {
    let &[kind, v_hi, v_lo, l_hi, l_lo, ref payload @ ..] = buf else {
        return Ok(None);
    };
    let header = [kind, v_hi, v_lo, l_hi, l_lo];
    let ct = ContentType::from_u8(kind).ok_or(RecordError::InvalidContentType(kind))?;
    let legacy_version = u16::from_be_bytes([v_hi, v_lo]);
    // RFC 8446 §5.1: legacy_record_version MUST be 0x0303 for all TLS 1.3 records,
    // except initial plaintext handshake/alert records where 0x0301..=0x0303 may appear.
    let version_ok = if encrypted && ct == ContentType::ApplicationData {
        legacy_version == LEGACY_VERSION_TLS12
    } else {
        matches!(legacy_version, 0x0301 | 0x0302 | 0x0303)
    };
    if !version_ok {
        return Err(RecordError::BadRecordVersion(legacy_version));
    }

    let payload_len = usize::from(u16::from_be_bytes([l_hi, l_lo]));
    if ct == ContentType::ApplicationData {
        if payload_len > MAX_CIPHERTEXT_LEN {
            return Err(RecordError::OversizedCiphertext {
                len: payload_len,
                max: MAX_CIPHERTEXT_LEN,
            });
        }
    } else {
        let cap = max_plaintext.min(MAX_PLAINTEXT_LEN);
        if payload_len > cap {
            return Err(RecordError::OversizedPlaintext { len: payload_len, max: cap });
        }
    }

    if payload.len() < payload_len {
        return Ok(None);
    }
    Ok(Some((ct, header, payload_len)))
}

#[cfg(test)]
#[test]
fn record_sequence_exhaustion_leaves_buffers_untouched() {
    let suite = CipherSuite::TlsAes128GcmSha256;
    let mut send = RecordCipher::from_raw(suite, &[7; 16], [8; 12]);
    let mut recv = RecordCipher::from_raw(suite, &[7; 16], [8; 12]);
    send.seq = u64::MAX - 1;
    recv.seq = send.seq;
    let mut wire = [0; RECORD_HEADER_LEN + 2 + AEAD_TAG_LEN];
    let kind = ContentType::ApplicationData;
    assert_eq!(send.seal_record(kind, b"x", 1, &mut wire), Ok(wire.len()));
    let saved = wire;
    assert_eq!(send.seal_record(kind, b"y", 1, &mut wire), Err(RecordError::SequenceOverflow));
    assert_eq!(wire, saved);
    let (head, payload) = wire.split_at_mut(RECORD_HEADER_LEN);
    let header = (&*head).try_into().unwrap();
    assert_eq!(recv.open_record(header, payload, 1), Ok((kind, 1)));
    let mut replay = saved;
    assert_eq!(
        recv.open_record(header, &mut replay[RECORD_HEADER_LEN..], 1),
        Err(RecordError::SequenceOverflow)
    );
    assert_eq!(replay, saved);
    assert_eq!((send.seq, recv.seq), (u64::MAX, u64::MAX));
}
