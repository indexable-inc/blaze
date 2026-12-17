//! Pure `#![no_std]`, sans-IO, `u32`-framed Blaze-to-Blaze Post-Quantum Secure Channel.
//!
//! Removes the 64 KiB TLS 1.3 handshake/record ceiling (`u32` framing up to 16 MiB) so full
//! 5-family post-quantum key exchange — including 261 KiB Classic McEliece (`mceliece348864`)
//! public keys — runs natively with zero heap allocation and zero `unsafe`.
//!
//! # Cryptographic Defense-in-Depth
//!
//! - **5 independent KEM hardness families combined simultaneously**:
//!   1. `X25519` (classical Curve25519 ECDH, RFC 7748) — ephemeral
//!   2. `ML-KEM-1024` (structured module lattice, FIPS 203 Category 5) — ephemeral
//!   3. `FrodoKEM-976-SHAKE` (unstructured plain LWE, ISO/IEC 18033-2) — ephemeral
//!   4. `HQC-128` (quasi-cyclic error-correcting codes) — ephemeral
//!   5. `Classic McEliece (mceliece348864)` (45-year binary Goppa codes, 261 KiB PK, 96 B CT) —
//!      encapsulated directly to the server's pinned static public key (and `u32` framing also
//!      carries full 261 KiB ephemeral public keys up to 16 MiB)
//! - **Optional 256-bit Pre-Shared Key ([`Psk`])**: mixed directly into the master secret.
//! - **Stateless pure hash-based authentication**: `SLH-DSA-SHAKE-128s` (FIPS 205) signs the
//!   full handshake transcript binding `ClientInit`, `ServerResp`, static McEliece PK, and
//!   server SLH-DSA identity key.
//! - **3-family multi-hash KDF ([`multi_hash_combine`])**: `SHA3-256 ⊕ BLAKE3 ⊕ SHA-256` with
//!   canonical length-prefixed domain separation (survives compromise of any 2 of the 3 hash
//!   families).
//! - **Cascaded record layer ([`CascadedAead`])**: every record is encrypted with inner
//!   `ChaCha20-Poly1305` (ARX) wrapped inside outer bitsliced `AES-256-GCM` (SPN) with strictly
//!   monotonic 64-bit sequence numbers and nonce-overflow refusal at `u64::MAX - 1`.

use core::fmt;

use crate::aes_gcm::{CASCADED_TAG_LEN, CascadedAead, multi_hash_parts};
use crate::ct::zeroize_bytes;
use crate::frodokem::{
    self, FRODO976_CT_LEN, FRODO976_ENCAPS_SEED_LEN, FRODO976_KEYGEN_SEED_LEN, FRODO976_PK_LEN,
    Frodo976SecretKey,
};
use crate::hqc::{
    HQC128_CT_LEN, HQC128_ENCAPS_SEED_LEN, HQC128_KEYGEN_SEED_LEN, HQC128_PK_LEN, Hqc128Ciphertext,
    Hqc128KeyPair, Hqc128PublicKey,
};
use crate::hybrid::Psk;
use crate::mceliece::{
    self, MCELIECE_348864_CT_LEN, MCELIECE_348864_PK_LEN, MCELIECE_348864_SEED_LEN,
    McEliece348864Ciphertext, McEliece348864SecretKey,
};
use crate::ml_kem::{
    MLKEM1024_CT_LEN, MLKEM1024_EK_LEN, MlKem1024Ciphertext, MlKem1024EncapKey, MlKem1024KeyPair,
    SharedSecret,
};
use crate::sha3::Shake256;
use crate::slh_dsa::{
    SLH_DSA_SHAKE_128S_SIG_LEN, SlhDsaShake128sPublicKey, SlhDsaShake128sSecretKey,
    SlhDsaShake128sSignature,
};
use crate::x25519::{x25519_checked, x25519_public_key};

/// Protocol magic bytes (`"BZPQ"`) placed at the start of every handshake payload.
pub const CHANNEL_MAGIC: [u8; 4] = *b"BZPQ";

/// Protocol version byte (`1`).
pub const CHANNEL_VERSION: u8 = 1;

/// Maximum payload size carried in a single `u32`-framed handshake or data record (16 MiB).
///
/// Easily accommodates 261 KiB Classic McEliece public keys with no 64 KiB TLS cap.
pub const MAX_FRAME_PAYLOAD_LEN: usize = 16 * 1024 * 1024;

/// X25519 public key length in bytes.
pub const X25519_PK_LEN: usize = 32;

/// `ClientInit` payload length (excluding the 4-byte `u32` length prefix):
/// `4 (magic) + 1 (ver) + 32 (X25519) + 1568 (ML-KEM-1024) + 15632 (FrodoKEM-976) + 2249 (HQC-128) + 96 (McEliece CT) = 19,582`.
pub const CLIENT_INIT_PAYLOAD_LEN: usize =
    4 + 1 + X25519_PK_LEN + MLKEM1024_EK_LEN + FRODO976_PK_LEN + HQC128_PK_LEN + MCELIECE_348864_CT_LEN;

/// Complete `u32`-framed `ClientInit` wire length (`4 + 19,582 = 19,586` bytes).
pub const CLIENT_INIT_FRAME_LEN: usize = 4 + CLIENT_INIT_PAYLOAD_LEN;

/// `ServerResp` unsigned body length (excluding 4-byte `u32` length prefix and 7,856-byte SLH-DSA signature):
/// `4 (magic) + 1 (ver) + 32 (X25519) + 1568 (ML-KEM-1024 CT) + 15744 (FrodoKEM-976 CT) + 4434 (HQC-128 CT) = 21,783`.
pub const SERVER_RESP_BODY_LEN: usize =
    4 + 1 + X25519_PK_LEN + MLKEM1024_CT_LEN + FRODO976_CT_LEN + HQC128_CT_LEN;

/// `ServerResp` payload length (excluding the 4-byte `u32` length prefix):
/// `21,783 + 7,856 (SLH-DSA-SHAKE-128s sig) = 29,639`.
pub const SERVER_RESP_PAYLOAD_LEN: usize = SERVER_RESP_BODY_LEN + SLH_DSA_SHAKE_128S_SIG_LEN;

/// Complete `u32`-framed `ServerResp` wire length (`4 + 29,639 = 29,643` bytes).
pub const SERVER_RESP_FRAME_LEN: usize = 4 + SERVER_RESP_PAYLOAD_LEN;

/// Data record header length (`4`-byte `u32` length prefix + `8`-byte big-endian sequence number).
pub const RECORD_HEADER_LEN: usize = 4 + 8;

/// Total per-record framing overhead (`4` B length + `8` B seq + `32` B [`CascadedAead`] tag = `44` B).
pub const RECORD_OVERHEAD_LEN: usize = RECORD_HEADER_LEN + CASCADED_TAG_LEN;

// Both handshake frames begin with length, magic, version and the X25519 key.
const OFF_MAGIC: usize = 4;
const OFF_VER: usize = OFF_MAGIC + CHANNEL_MAGIC.len();
const OFF_X25519: usize = OFF_VER + 1;
const OFF_MLKEM: usize = OFF_X25519 + X25519_PK_LEN;

// Remaining ClientInit offsets.
const OFF_CI_FRODO: usize = OFF_MLKEM + MLKEM1024_EK_LEN;
const OFF_CI_HQC: usize = OFF_CI_FRODO + FRODO976_PK_LEN;
const OFF_CI_MC: usize = OFF_CI_HQC + HQC128_PK_LEN;

// Wire offsets inside `ServerResp` frame.
const OFF_SR_FRODO: usize = OFF_MLKEM + MLKEM1024_CT_LEN;
const OFF_SR_HQC: usize = OFF_SR_FRODO + FRODO976_CT_LEN;
const OFF_SR_SIG: usize = OFF_SR_HQC + HQC128_CT_LEN;

// Direction tags for AEAD nonces and AAD.
const DIR_CLIENT_TO_SERVER: u8 = 0x01;
const DIR_SERVER_TO_CLIENT: u8 = 0x02;

// Domain labels.
const SLH_SIG_CONTEXT: &[u8] = b"blaze-pqc-channel-v1";
const DOMAIN_CINIT_HASH: &[u8] = b"blaze-pqc-channel-cinit-v1";
const DOMAIN_MCPK_HASH: &[u8] = b"blaze-pqc-channel-mcpk-v1";
const DOMAIN_SRESP_HASH: &[u8] = b"blaze-pqc-channel-sresp-v1";
const DOMAIN_SIG_DIGEST: &[u8] = b"blaze-pqc-channel-sig-v1";
const DOMAIN_FULL_TRANSCRIPT: &[u8] = b"blaze-pqc-channel-transcript-v1";
const DOMAIN_MASTER_SECRET: &[u8] = b"blaze-pqc-channel-master-v1";
const DOMAIN_C2S_KEY: &[u8] = b"blaze-pqc-channel-c2s-v1";
const DOMAIN_S2C_KEY: &[u8] = b"blaze-pqc-channel-s2c-v1";

/// Errors returned by `u32` framing, [`MaxSkepticHandshake`], and [`SecureChannel`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ChannelError {
    /// Caller-provided output buffer is smaller than required.
    BufferTooSmall { needed: usize, available: usize },
    /// Received frame was shorter than the minimum valid size for its message type.
    TruncatedFrame { expected: usize, got: usize },
    /// Frame payload exceeds [`MAX_FRAME_PAYLOAD_LEN`] (16 MiB).
    FrameTooLarge { len: usize, max: usize },
    /// Handshake frame magic did not equal `b"BZPQ"`.
    InvalidMagic,
    /// Handshake frame protocol version is unsupported.
    UnsupportedVersion { version: u8 },
    /// Frame length prefix did not match the supplied slice or violated structural bounds.
    MalformedFrame,
    /// Peer public key or ciphertext failed cryptographic validation (ML-KEM, HQC, or X25519).
    InvalidPeerKey,
    /// Server's `SLH-DSA-SHAKE-128s` handshake signature failed verification.
    SignatureVerificationFailed,
    /// Record AEAD tag generation or verification failed.
    AuthenticationFailed,
    /// Record sequence number did not match the expected strictly monotonic counter.
    SequenceMismatch { expected: u64, got: u64 },
    /// Monotonic 64-bit sequence counter reached `u64::MAX - 1`; rekey is mandatory.
    NonceOverflow,
    /// Ephemeral client handshake state was already consumed and zeroized.
    HandshakeAlreadyFinished,
}

impl fmt::Display for ChannelError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            ChannelError::BufferTooSmall { needed, available } => write!(
                f,
                "blaze-pqc::channel: output buffer too small (needed {needed} bytes, available {available})"
            ),
            ChannelError::TruncatedFrame { expected, got } => write!(
                f,
                "blaze-pqc::channel: truncated frame (expected {expected} bytes, got {got})"
            ),
            ChannelError::FrameTooLarge { len, max } => write!(
                f,
                "blaze-pqc::channel: frame payload {len} bytes exceeds maximum {max} bytes"
            ),
            ChannelError::InvalidMagic => {
                f.write_str("blaze-pqc::channel: invalid handshake magic (expected BZPQ)")
            }
            ChannelError::UnsupportedVersion { version } => {
                write!(f, "blaze-pqc::channel: unsupported handshake version {version}")
            }
            ChannelError::MalformedFrame => {
                f.write_str("blaze-pqc::channel: malformed u32-framed message")
            }
            ChannelError::InvalidPeerKey => {
                f.write_str("blaze-pqc::channel: peer key or ciphertext failed validation")
            }
            ChannelError::SignatureVerificationFailed => {
                f.write_str("blaze-pqc::channel: SLH-DSA-SHAKE-128s transcript signature invalid")
            }
            ChannelError::AuthenticationFailed => {
                f.write_str("blaze-pqc::channel: CascadedAead record authentication failed")
            }
            ChannelError::SequenceMismatch { expected, got } => write!(
                f,
                "blaze-pqc::channel: sequence mismatch (expected {expected}, got {got})"
            ),
            ChannelError::NonceOverflow => {
                f.write_str("blaze-pqc::channel: sequence counter reached u64::MAX - 1; rekey required")
            }
            ChannelError::HandshakeAlreadyFinished => {
                f.write_str("blaze-pqc::channel: ephemeral client handshake state already consumed")
            }
        }
    }
}

impl core::error::Error for ChannelError {}

// ---------------------------------------------------------------------------
// 3-Family Multi-Hash Combiner & Generic u32 Framing
// ---------------------------------------------------------------------------

/// Combine inputs across three independent 256-bit hash families:
/// `SHA3-256(domain || inputs) ⊕ BLAKE3(domain || inputs) ⊕ SHA-256(domain || inputs)`.
///
/// Uses canonical length-prefixed framing on both `domain` and every slice in `inputs`, so even
/// if two of the three hash families were compromised, the combined KDF output remains intact.
#[must_use]
pub fn multi_hash_combine(domain: &[u8], inputs: &[&[u8]]) -> [u8; 32] {
    multi_hash_parts(domain, inputs)
}

/// Encode an arbitrary payload (up to [`MAX_FRAME_PAYLOAD_LEN`] = 16 MiB, including 261 KiB
/// Classic McEliece public keys) into `out` with a big-endian `u32` length prefix.
pub fn encode_u32_frame(payload: &[u8], out: &mut [u8]) -> Result<usize, ChannelError> {
    check_length(payload.len())?;
    let needed = payload.len().saturating_add(4);
    check_output(out, needed)?;
    let len_u32 = u32::try_from(payload.len()).map_err(|_| ChannelError::FrameTooLarge {
        len: payload.len(),
        max: MAX_FRAME_PAYLOAD_LEN,
    })?;
    *output_field(out, 0)? = len_u32.to_be_bytes();
    out.get_mut(4..needed).ok_or(ChannelError::MalformedFrame)?.copy_from_slice(payload);
    Ok(needed)
}

/// Decode a complete `u32`-length-prefixed frame and return the borrowed payload slice.
pub fn decode_u32_frame(frame: &[u8]) -> Result<&[u8], ChannelError> {
    decode_length(frame, 0)?;
    frame.get(4..).ok_or(ChannelError::MalformedFrame)
}

fn check_output(out: &[u8], needed: usize) -> Result<(), ChannelError> {
    if out.len() < needed {
        return Err(ChannelError::BufferTooSmall { needed, available: out.len() });
    }
    Ok(())
}

fn check_length(len: usize) -> Result<(), ChannelError> {
    if len > MAX_FRAME_PAYLOAD_LEN {
        return Err(ChannelError::FrameTooLarge { len, max: MAX_FRAME_PAYLOAD_LEN });
    }
    Ok(())
}

// The frame limit applies to plaintext, excluding any sequence number and authentication tag.
fn decode_length(frame: &[u8], overhead: usize) -> Result<(u32, usize), ChannelError> {
    let expected = overhead.checked_add(4).ok_or(ChannelError::MalformedFrame)?;
    if frame.len() < expected {
        return Err(ChannelError::TruncatedFrame { expected, got: frame.len() });
    }
    let header: [u8; 4] = frame
        .get(..4)
        .ok_or(ChannelError::MalformedFrame)?
        .try_into()
        .map_err(|_| ChannelError::MalformedFrame)?;
    let wire_len = u32::from_be_bytes(header);
    let len = usize::try_from(wire_len).map_err(|_| ChannelError::MalformedFrame)?;
    let body_len = len.checked_sub(overhead).ok_or(ChannelError::MalformedFrame)?;
    check_length(body_len)?;
    if len.checked_add(4) != Some(frame.len()) {
        return Err(ChannelError::MalformedFrame);
    }
    Ok((wire_len, body_len))
}

fn read_handshake(frame: &[u8], expected: usize) -> Result<[u8; X25519_PK_LEN], ChannelError> {
    if frame.len() > expected {
        return Err(ChannelError::MalformedFrame);
    }
    if frame.len() < expected {
        return Err(ChannelError::TruncatedFrame { expected, got: frame.len() });
    }
    decode_u32_frame(frame)?;
    if frame.get(OFF_MAGIC..OFF_VER).ok_or(ChannelError::MalformedFrame)? != CHANNEL_MAGIC {
        return Err(ChannelError::InvalidMagic);
    }
    let version = *frame.get(OFF_VER).ok_or(ChannelError::MalformedFrame)?;
    if version != CHANNEL_VERSION {
        return Err(ChannelError::UnsupportedVersion { version });
    }
    frame.get(OFF_X25519..OFF_MLKEM)
        .ok_or(ChannelError::MalformedFrame)?
        .try_into()
        .map_err(|_| ChannelError::MalformedFrame)
}

fn output_field<const N: usize>(out: &mut [u8], offset: usize) -> Result<&mut [u8; N], ChannelError> {
    let end = offset.checked_add(N).ok_or(ChannelError::MalformedFrame)?;
    out.get_mut(offset..end)
        .ok_or(ChannelError::MalformedFrame)?
        .try_into()
        .map_err(|_| ChannelError::MalformedFrame)
}

fn write_handshake(
    out: &mut [u8],
    payload_len: usize,
    pk: &[u8; X25519_PK_LEN],
) -> Result<(), ChannelError> {
    let len = u32::try_from(payload_len).map_err(|_| ChannelError::MalformedFrame)?;
    *output_field(out, 0)? = len.to_be_bytes();
    *output_field(out, OFF_MAGIC)? = CHANNEL_MAGIC;
    *out.get_mut(OFF_VER).ok_or(ChannelError::MalformedFrame)? = CHANNEL_VERSION;
    *output_field(out, OFF_X25519)? = *pk;
    Ok(())
}

fn signature_digest(
    response: &[u8],
    client_init_hash: &[u8; 32],
    mc_pk_hash: &[u8; 32],
    server_slh_pk: &SlhDsaShake128sPublicKey,
) -> Result<[u8; 32], ChannelError> {
    let prefix = response.get(..OFF_SR_SIG).ok_or(ChannelError::MalformedFrame)?;
    let response_hash = multi_hash_combine(DOMAIN_SRESP_HASH, &[prefix]);
    Ok(multi_hash_combine(
        DOMAIN_SIG_DIGEST,
        &[client_init_hash, &response_hash, mc_pk_hash, server_slh_pk.as_bytes()],
    ))
}

// ---------------------------------------------------------------------------
// Server Identities & Client Ephemeral State
// ---------------------------------------------------------------------------

/// Long-lived public identity of a Blaze-to-Blaze server:
/// - `mc_pk`: 261,120-byte Classic McEliece (`mceliece348864`) static public key (pinned once or
///   exchanged in a `u32` frame up to 16 MiB).
/// - `slh_pk`: 32-byte FIPS 205 `SLH-DSA-SHAKE-128s` pure hash-based identity verifying key.
#[derive(Clone, Copy)]
pub struct ServerIdentity<'a> {
    /// Pinned 261 KiB Classic McEliece static public key.
    pub mc_pk: &'a [u8; MCELIECE_348864_PK_LEN],
    /// Pure hash-based `SLH-DSA-SHAKE-128s` public key.
    pub slh_pk: SlhDsaShake128sPublicKey,
}

impl fmt::Debug for ServerIdentity<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ServerIdentity")
            .field("mc_pk_len", &MCELIECE_348864_PK_LEN)
            .field("slh_pk", &self.slh_pk)
            .finish()
    }
}

/// Long-lived secret identity of a Blaze-to-Blaze server (borrows keys without copying).
pub struct ServerSecretIdentity<'a> {
    /// Server's 261 KiB Classic McEliece static public key (bound into the handshake transcript).
    pub mc_pk: &'a [u8; MCELIECE_348864_PK_LEN],
    /// Server's Classic McEliece decapsulation key.
    pub mc_sk: &'a McEliece348864SecretKey,
    /// Server's `SLH-DSA-SHAKE-128s` signing key.
    pub slh_sk: &'a SlhDsaShake128sSecretKey,
}

impl fmt::Debug for ServerSecretIdentity<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("ServerSecretIdentity([REDACTED])")
    }
}

/// Zeroizing wrapper for the ephemeral X25519 scalar inside [`ClientHandshakeState`].
struct EphemeralX25519Secret([u8; 32]);

impl Drop for EphemeralX25519Secret {
    fn drop(&mut self) {
        zeroize_bytes(&mut self.0);
    }
}

struct ClientEphemeralSecrets {
    x25519_sk: EphemeralX25519Secret,
    mlkem_kp: MlKem1024KeyPair,
    frodo_sk: Frodo976SecretKey,
    hqc_kp: Hqc128KeyPair,
    ss_mceliece: SharedSecret,
}

/// Ephemeral client handshake state held between [`MaxSkepticHandshake::client_init`] and
/// [`MaxSkepticHandshake::client_finish`].
///
/// Single-use: [`ClientHandshakeState::finish`] wipes all ephemeral secrets in place immediately
/// without copying the ~40 KiB key state across stack frames; redacts itself in `Debug` and
/// zeroizes all ephemeral secret keys and shared secrets on `Drop`.
pub struct ClientHandshakeState {
    secrets: Option<ClientEphemeralSecrets>,
    client_init_hash: [u8; 32],
    mc_pk_hash: [u8; 32],
    server_slh_pk: SlhDsaShake128sPublicKey,
}

impl core::fmt::Debug for ClientHandshakeState {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str("ClientHandshakeState([REDACTED])")
    }
}

impl ClientHandshakeState {
    /// Complete the client side of the 5-family handshake using `server_resp_frame` and optional
    /// 256-bit `psk`, immediately zeroizing all ephemeral secrets in place.
    pub fn finish(
        &mut self,
        psk: Option<&Psk>,
        server_resp_frame: &[u8],
    ) -> Result<SecureChannel, ChannelError> {
        let result = self.finish_once(psk, server_resp_frame);
        // Failed attempts consume the ephemeral keys too.
        self.secrets = None;
        result
    }

    fn finish_once(
        &self,
        psk: Option<&Psk>,
        server_resp_frame: &[u8],
    ) -> Result<SecureChannel, ChannelError> {
        let secrets = self.secrets.as_ref().ok_or(ChannelError::HandshakeAlreadyFinished)?;
        // 1. Validate u32 frame length, magic, and version.
        let server_x25519_pk = read_handshake(server_resp_frame, SERVER_RESP_FRAME_LEN)?;

        // 2. Verify the server's SLH-DSA-SHAKE-128s signature over the transcript BEFORE
        //    decapsulating any ciphertexts or deriving traffic keys.
        let sig_slice = server_resp_frame
            .get(OFF_SR_SIG..SERVER_RESP_FRAME_LEN)
            .ok_or(ChannelError::MalformedFrame)?;
        let slh_sig = SlhDsaShake128sSignature::from_bytes(sig_slice)
            .map_err(|_| ChannelError::SignatureVerificationFailed)?;

        let sig_digest = signature_digest(
            server_resp_frame,
            &self.client_init_hash,
            &self.mc_pk_hash,
            &self.server_slh_pk,
        )?;
        self.server_slh_pk
            .verify(&sig_digest, SLH_SIG_CONTEXT, &slh_sig)
            .map_err(|_| ChannelError::SignatureVerificationFailed)?;

        let full_transcript_hash =
            multi_hash_combine(DOMAIN_FULL_TRANSCRIPT, &[&sig_digest, slh_sig.as_bytes()]);

        // 3. Parse and decapsulate the 4 ephemeral server responses in place.
        let ss_x25519 = x25519_checked(secrets.x25519_sk.0, server_x25519_pk)
            .map(|mut bytes| SharedSecret::take_from(&mut bytes))
            .map_err(|_| ChannelError::InvalidPeerKey)?;

        let mlkem_ct_slice = server_resp_frame
            .get(OFF_MLKEM..OFF_SR_FRODO)
            .ok_or(ChannelError::MalformedFrame)?;
        let mlkem_ct = MlKem1024Ciphertext::from_bytes(mlkem_ct_slice)
            .map_err(|_| ChannelError::InvalidPeerKey)?;
        let ss_mlkem = secrets.mlkem_kp.decap_key().decapsulate(&mlkem_ct);

        let frodo_ct_slice = server_resp_frame
            .get(OFF_SR_FRODO..OFF_SR_HQC)
            .ok_or(ChannelError::MalformedFrame)?;
        let frodo_ct: &[u8; FRODO976_CT_LEN] = frodo_ct_slice
            .try_into()
            .map_err(|_| ChannelError::InvalidPeerKey)?;
        let ss_frodo = frodokem::decapsulate_ss32(secrets.frodo_sk.as_bytes(), frodo_ct);

        let hqc_ct_slice = server_resp_frame
            .get(OFF_SR_HQC..OFF_SR_SIG)
            .ok_or(ChannelError::MalformedFrame)?;
        let hqc_ct =
            Hqc128Ciphertext::from_bytes(hqc_ct_slice).map_err(|_| ChannelError::InvalidPeerKey)?;
        let ss_hqc = secrets.hqc_kp.secret_key().decapsulate(&hqc_ct);

        // 4. Derive directional CascadedAead keys from all 5 shared secrets + optional PSK + transcript.
        let channel = derive_channel_keys(
            ss_x25519.as_bytes(),
            &ss_mlkem,
            &ss_frodo,
            &ss_hqc,
            &secrets.ss_mceliece,
            psk,
            full_transcript_hash,
            true,
        );

        Ok(channel)
    }
}

// ---------------------------------------------------------------------------
// Maximal-Skepticism 5-Family Static+Ephemeral Handshake
// ---------------------------------------------------------------------------

/// Sans-IO driver for the 5-family post-quantum handshake (`X25519 + ML-KEM-1024 + FrodoKEM-976 +
/// HQC-128 + Classic McEliece 348864` + `SLH-DSA-SHAKE-128s` + optional 256-bit `Psk`).
pub struct MaxSkepticHandshake;

impl MaxSkepticHandshake {
    /// Client step 1: generate ephemeral keys for `X25519`, `ML-KEM-1024`, `FrodoKEM-976`, and
    /// `HQC-128`, encapsulate directly to the server's pinned 261 KiB `Classic McEliece` key, and
    /// write the `u32`-framed `ClientInit` message ([`CLIENT_INIT_FRAME_LEN`] = 19,586 bytes) into
    /// `out`.
    pub fn client_init(
        server_id: &ServerIdentity<'_>,
        mut client_entropy: [u8; 64],
        out: &mut [u8],
    ) -> Result<(ClientHandshakeState, usize), ChannelError> {
        if let Err(error) = check_output(out, CLIENT_INIT_FRAME_LEN) {
            zeroize_bytes(&mut client_entropy);
            return Err(error);
        }

        // Expand 512-bit explicit caller entropy into independent per-primitive seeds via SHAKE256.
        let mut xof = Shake256::new();
        xof.update(b"blaze-pqc-channel-client-seeds-v1\0");
        xof.update(&client_entropy);
        zeroize_bytes(&mut client_entropy);
        let mut reader = xof.finalize_xof();

        let mut x25519_sk = EphemeralX25519Secret([0u8; 32]);
        reader.read(&mut x25519_sk.0);

        // 1. Ephemeral X25519 key pair.
        let x25519_pk = x25519_public_key(x25519_sk.0);
        write_handshake(out, CLIENT_INIT_PAYLOAD_LEN, &x25519_pk)?;

        // 2. Ephemeral ML-KEM-1024 key pair.
        let mut mlkem_d = [0u8; 32];
        reader.read(&mut mlkem_d);
        let mut mlkem_z = [0u8; 32];
        reader.read(&mut mlkem_z);
        let mlkem_kp = MlKem1024KeyPair::generate(mlkem_d, mlkem_z);
        zeroize_bytes(&mut mlkem_d);
        zeroize_bytes(&mut mlkem_z);
        out.get_mut(OFF_MLKEM..OFF_CI_FRODO)
            .ok_or(ChannelError::MalformedFrame)?
            .copy_from_slice(mlkem_kp.encap_key().as_bytes());

        // 3. Ephemeral FrodoKEM-976 key pair (written directly into `out` to avoid a 15 KB stack copy).
        let mut frodo_sk = Frodo976SecretKey::zeroed();
        let frodo_out = output_field(out, OFF_CI_FRODO)?;
        let mut frodo_seed = [0u8; FRODO976_KEYGEN_SEED_LEN];
        reader.read(&mut frodo_seed);
        frodokem::keygen_into(&frodo_seed, frodo_out, frodo_sk.as_bytes_mut());
        zeroize_bytes(&mut frodo_seed);

        // 4. Ephemeral HQC-128 key pair.
        let mut hqc_seed = [0u8; HQC128_KEYGEN_SEED_LEN];
        reader.read(&mut hqc_seed);
        let hqc_kp = Hqc128KeyPair::generate(&hqc_seed);
        zeroize_bytes(&mut hqc_seed);
        out.get_mut(OFF_CI_HQC..OFF_CI_MC)
            .ok_or(ChannelError::MalformedFrame)?
            .copy_from_slice(hqc_kp.public_key().as_bytes());

        // 5. Static Classic McEliece encapsulation to the server's pinned 261 KiB PK.
        let mut mc_rand = [0u8; MCELIECE_348864_SEED_LEN];
        reader.read(&mut mc_rand);
        let (mc_ct, ss_mceliece) = mceliece::encapsulate(server_id.mc_pk, &mc_rand);
        zeroize_bytes(&mut mc_rand);
        out.get_mut(OFF_CI_MC..CLIENT_INIT_FRAME_LEN)
            .ok_or(ChannelError::MalformedFrame)?
            .copy_from_slice(mc_ct.as_bytes());

        // Bind ClientInit frame and server's pinned static McEliece PK into compact 32-byte hashes.
        let frame_bytes = out
            .get(..CLIENT_INIT_FRAME_LEN)
            .ok_or(ChannelError::MalformedFrame)?;
        let client_init_hash = multi_hash_combine(DOMAIN_CINIT_HASH, &[frame_bytes]);
        let mc_pk_hash = multi_hash_combine(DOMAIN_MCPK_HASH, &[server_id.mc_pk]);

        let state = ClientHandshakeState {
            secrets: Some(ClientEphemeralSecrets {
                x25519_sk,
                mlkem_kp,
                frodo_sk,
                hqc_kp,
                ss_mceliece,
            }),
            client_init_hash,
            mc_pk_hash,
            server_slh_pk: server_id.slh_pk,
        };

        Ok((state, CLIENT_INIT_FRAME_LEN))
    }

    /// Server step 2: validate `ClientInit`, encapsulate against the client's ephemeral keys,
    /// decapsulate Classic McEliece, sign the full transcript with `SLH-DSA-SHAKE-128s`, write the
    /// `u32`-framed `ServerResp` ([`SERVER_RESP_FRAME_LEN`] = 29,643 bytes) into `out`, and return
    /// the established server [`SecureChannel`].
    pub fn server_respond(
        server_sk: &ServerSecretIdentity<'_>,
        psk: Option<&Psk>,
        client_init_frame: &[u8],
        mut server_entropy: [u8; 64],
        out: &mut [u8],
    ) -> Result<(SecureChannel, usize), ChannelError> {
        // Expand 512-bit explicit server entropy into independent per-primitive coins via SHAKE256.
        let mut xof = Shake256::new();
        xof.update(b"blaze-pqc-channel-server-seeds-v1\0");
        xof.update(&server_entropy);
        zeroize_bytes(&mut server_entropy);
        let mut reader = xof.finalize_xof();

        check_output(out, SERVER_RESP_FRAME_LEN)?;
        let client_x25519_pk = read_handshake(client_init_frame, CLIENT_INIT_FRAME_LEN)?;

        // Parse & validate all remaining handshake components up front.
        let mlkem_ek = MlKem1024EncapKey::from_bytes(
            client_init_frame
                .get(OFF_MLKEM..OFF_CI_FRODO)
                .ok_or(ChannelError::MalformedFrame)?,
        )
        .map_err(|_| ChannelError::InvalidPeerKey)?;
        let frodo_pk: &[u8; FRODO976_PK_LEN] = client_init_frame
            .get(OFF_CI_FRODO..OFF_CI_HQC)
            .ok_or(ChannelError::MalformedFrame)?
            .try_into()
            .map_err(|_| ChannelError::InvalidPeerKey)?;
        let hqc_pk = Hqc128PublicKey::from_bytes(
            client_init_frame
                .get(OFF_CI_HQC..OFF_CI_MC)
                .ok_or(ChannelError::MalformedFrame)?,
        )
        .map_err(|_| ChannelError::InvalidPeerKey)?;
        let mc_ct = McEliece348864Ciphertext::from_bytes(
            client_init_frame
                .get(OFF_CI_MC..CLIENT_INIT_FRAME_LEN)
                .ok_or(ChannelError::MalformedFrame)?,
        )
        .map_err(|_| ChannelError::InvalidPeerKey)?;

        let mut x25519_sk = [0u8; 32];
        reader.read(&mut x25519_sk);

        // 1. Ephemeral X25519 key agreement (reject weak low-order client keys).
        let server_x25519_pk = x25519_public_key(x25519_sk);
        let ss_x25519_res = x25519_checked(x25519_sk, client_x25519_pk);
        zeroize_bytes(&mut x25519_sk);
        let ss_x25519 = ss_x25519_res
            .map(|mut bytes| SharedSecret::take_from(&mut bytes))
            .map_err(|_| ChannelError::InvalidPeerKey)?;

        write_handshake(out, SERVER_RESP_PAYLOAD_LEN, &server_x25519_pk)?;

        // 2. ML-KEM-1024 encapsulation.
        let mut mlkem_m = [0u8; 32];
        reader.read(&mut mlkem_m);
        let (mlkem_ct, ss_mlkem) = mlkem_ek.encapsulate(mlkem_m);
        zeroize_bytes(&mut mlkem_m);
        out.get_mut(OFF_MLKEM..OFF_SR_FRODO)
            .ok_or(ChannelError::MalformedFrame)?
            .copy_from_slice(mlkem_ct.as_bytes());

        // 3. FrodoKEM-976 encapsulation (ciphertext written directly into `out`).
        let frodo_out = output_field(out, OFF_SR_FRODO)?;
        let mut frodo_mu = [0u8; FRODO976_ENCAPS_SEED_LEN];
        reader.read(&mut frodo_mu);
        let ss_frodo = frodokem::encapsulate_ss32_into(frodo_pk, &frodo_mu, frodo_out);
        zeroize_bytes(&mut frodo_mu);

        // 4. HQC-128 encapsulation.
        let mut hqc_rand = [0u8; HQC128_ENCAPS_SEED_LEN];
        reader.read(&mut hqc_rand);
        let (hqc_ct, ss_hqc) = hqc_pk.encapsulate(&hqc_rand);
        zeroize_bytes(&mut hqc_rand);
        out.get_mut(OFF_SR_HQC..OFF_SR_SIG)
            .ok_or(ChannelError::MalformedFrame)?
            .copy_from_slice(hqc_ct.as_bytes());

        // 5. Classic McEliece decapsulation (constant-time implicit rejection on invalid CT).
        let ss_mceliece = mceliece::decapsulate(server_sk.mc_sk, &mc_ct);

        // Sign the full handshake transcript with pure hash-based SLH-DSA-SHAKE-128s.
        let server_slh_pk = server_sk.slh_sk.public_key();
        let client_init_hash = multi_hash_combine(DOMAIN_CINIT_HASH, &[client_init_frame]);
        let mc_pk_hash = multi_hash_combine(DOMAIN_MCPK_HASH, &[server_sk.mc_pk]);
        let sig_digest = signature_digest(out, &client_init_hash, &mc_pk_hash, &server_slh_pk)?;

        let mut slh_rand = [0u8; 16];
        reader.read(&mut slh_rand);
        let slh_sig = server_sk
            .slh_sk
            .sign(&sig_digest, SLH_SIG_CONTEXT, Some(slh_rand));
        zeroize_bytes(&mut slh_rand);
        let slh_sig = slh_sig.map_err(|_| ChannelError::SignatureVerificationFailed)?;

        out.get_mut(OFF_SR_SIG..SERVER_RESP_FRAME_LEN)
            .ok_or(ChannelError::MalformedFrame)?
            .copy_from_slice(slh_sig.as_bytes());

        let full_transcript_hash =
            multi_hash_combine(DOMAIN_FULL_TRANSCRIPT, &[&sig_digest, slh_sig.as_bytes()]);

        let channel = derive_channel_keys(
            ss_x25519.as_bytes(),
            &ss_mlkem,
            &ss_frodo,
            &ss_hqc,
            &ss_mceliece,
            psk,
            full_transcript_hash,
            false,
        );

        Ok((channel, SERVER_RESP_FRAME_LEN))
    }

    /// Client step 3: verify `ServerResp`, decapsulate all ephemeral KEMs, zeroize ephemeral
    /// handshake secrets in place, and derive the bidirectional [`SecureChannel`].
    pub fn client_finish(
        state: &mut ClientHandshakeState,
        psk: Option<&Psk>,
        server_resp_frame: &[u8],
    ) -> Result<SecureChannel, ChannelError> {
        state.finish(psk, server_resp_frame)
    }
}

/// Derive independent directional [`CascadedAead`] traffic keys from all 5 KEM shared secrets,
/// optional 256-bit `psk`, and the full handshake transcript hash via [`multi_hash_combine`].
fn derive_channel_keys(
    ss_x25519: &[u8; 32],
    ss_mlkem: &SharedSecret,
    ss_frodo: &SharedSecret,
    ss_hqc: &SharedSecret,
    ss_mceliece: &SharedSecret,
    psk: Option<&Psk>,
    full_transcript_hash: [u8; 32],
    is_client: bool,
) -> SecureChannel {
    let psk_present: [u8; 1] = [u8::from(psk.is_some())];
    let psk_slice: &[u8] = match psk {
        Some(p) => p.as_bytes(),
        None => &[],
    };

    let mut master_secret = multi_hash_combine(
        DOMAIN_MASTER_SECRET,
        &[
            ss_x25519,
            ss_mlkem.as_bytes(),
            ss_frodo.as_bytes(),
            ss_hqc.as_bytes(),
            ss_mceliece.as_bytes(),
            &psk_present,
            psk_slice,
            &full_transcript_hash,
        ],
    );

    let mut c2s_key = multi_hash_combine(DOMAIN_C2S_KEY, &[&master_secret, &full_transcript_hash]);
    let mut s2c_key = multi_hash_combine(DOMAIN_S2C_KEY, &[&master_secret, &full_transcript_hash]);
    zeroize_bytes(&mut master_secret);

    let (tx_key, rx_key, tx_dir, rx_dir) = if is_client {
        (&c2s_key, &s2c_key, DIR_CLIENT_TO_SERVER, DIR_SERVER_TO_CLIENT)
    } else {
        (&s2c_key, &c2s_key, DIR_SERVER_TO_CLIENT, DIR_CLIENT_TO_SERVER)
    };
    let tx = CascadedAead::new(*tx_key);
    let rx = CascadedAead::new(*rx_key);
    zeroize_bytes(&mut c2s_key);
    zeroize_bytes(&mut s2c_key);

    SecureChannel {
        tx,
        rx,
        tx_seq: 0,
        rx_seq: 0,
        tx_dir,
        rx_dir,
        session_id: full_transcript_hash,
    }
}

// ---------------------------------------------------------------------------
// Sans-IO Record Layer (`SecureChannel`)
// ---------------------------------------------------------------------------

/// Sans-IO bidirectional encrypted channel using `u32`-framed [`CascadedAead`] records.
///
/// Wire format of each record frame:
/// `be32(8 + pt_len + 32) || be64(seq) || ciphertext(pt_len) || cascaded_tag(32)`.
///
/// - Enforces strictly monotonic 64-bit sequence numbers (rejects any replay or reordering).
/// - Refuses nonce overflow once the sequence counter reaches `u64::MAX - 1`.
/// - Operates strictly into caller-provided `&mut [u8]` buffers with zero heap allocation.
/// - Redacts keys in `Debug` and zeroizes all cryptographic state on `Drop`.
pub struct SecureChannel {
    tx: CascadedAead,
    rx: CascadedAead,
    tx_seq: u64,
    rx_seq: u64,
    tx_dir: u8,
    rx_dir: u8,
    session_id: [u8; 32],
}

impl SecureChannel {
    #[inline]
    fn make_nonce(dir: u8, seq: u64) -> [u8; 12] {
        let [s0, s1, s2, s3, s4, s5, s6, s7] = seq.to_be_bytes();
        [dir, 0, 0, 0, s0, s1, s2, s3, s4, s5, s6, s7]
    }

    #[inline]
    fn make_aad(dir: u8, frame_payload_len: u32, seq: u64) -> [u8; 13] {
        let [l0, l1, l2, l3] = frame_payload_len.to_be_bytes();
        let [s0, s1, s2, s3, s4, s5, s6, s7] = seq.to_be_bytes();
        [dir, l0, l1, l2, l3, s0, s1, s2, s3, s4, s5, s6, s7]
    }

    /// Borrow the 32-byte handshake transcript hash (channel binding session ID).
    #[inline]
    #[must_use]
    pub const fn session_id(&self) -> &[u8; 32] {
        &self.session_id
    }

    /// Next transmit sequence number.
    #[inline]
    #[must_use]
    pub const fn tx_seq(&self) -> u64 {
        self.tx_seq
    }

    /// Next expected receive sequence number.
    #[inline]
    #[must_use]
    pub const fn rx_seq(&self) -> u64 {
        self.rx_seq
    }

    /// Encrypt and frame `plaintext` into `out` as a `u32`-prefixed [`CascadedAead`] record.
    ///
    /// Returns the total number of bytes written (`plaintext.len() + RECORD_OVERHEAD_LEN`).
    /// Refuses nonce overflow at `u64::MAX - 1`.
    pub fn seal_frame(&mut self, plaintext: &[u8], out: &mut [u8]) -> Result<usize, ChannelError> {
        if self.tx_seq >= u64::MAX - 1 {
            return Err(ChannelError::NonceOverflow);
        }
        check_length(plaintext.len())?;
        let total_len = plaintext.len().saturating_add(RECORD_OVERHEAD_LEN);
        check_output(out, total_len)?;

        let payload_len = plaintext.len().saturating_add(8 + CASCADED_TAG_LEN);
        let payload_len_u32 = u32::try_from(payload_len).map_err(|_| {
            ChannelError::FrameTooLarge {
                len: plaintext.len(),
                max: MAX_FRAME_PAYLOAD_LEN,
            }
        })?;

        let seq = self.tx_seq;
        let ct_end = RECORD_HEADER_LEN.saturating_add(plaintext.len());

        *output_field(out, 0)? = payload_len_u32.to_be_bytes();
        *output_field(out, 4)? = seq.to_be_bytes();

        let nonce = Self::make_nonce(self.tx_dir, seq);
        let aad = Self::make_aad(self.tx_dir, payload_len_u32, seq);

        let (prefix, trailer) = out.split_at_mut(ct_end);
        let tag_dst = output_field::<CASCADED_TAG_LEN>(trailer, 0)?;
        let ct_buf = prefix.get_mut(RECORD_HEADER_LEN..).ok_or(ChannelError::MalformedFrame)?;
        ct_buf.copy_from_slice(plaintext);
        let mut tag = self.tx.try_seal_in_place(nonce, &aad, ct_buf).map_err(|_| {
            zeroize_bytes(ct_buf);
            ChannelError::AuthenticationFailed
        })?;
        *tag_dst = tag;
        zeroize_bytes(&mut tag);

        self.tx_seq += 1;
        Ok(total_len)
    }

    /// Authenticate and decrypt a `u32`-framed [`CascadedAead`] record into `out`.
    ///
    /// Enforces strictly monotonic sequence numbers (preventing replay and reordering) and
    /// verifies both outer AES-256-GCM and inner ChaCha20-Poly1305 tags in constant time.
    /// On authentication failure, wipes `out[..pt_len]` to zeros and leaves `rx_seq` unchanged.
    pub fn open_frame(&mut self, frame: &[u8], out: &mut [u8]) -> Result<usize, ChannelError> {
        if self.rx_seq >= u64::MAX - 1 {
            return Err(ChannelError::NonceOverflow);
        }
        let (payload_len_u32, pt_len) = decode_length(frame, 8 + CASCADED_TAG_LEN)?;
        let seq_hdr: [u8; 8] = frame
            .get(4..RECORD_HEADER_LEN)
            .ok_or(ChannelError::MalformedFrame)?
            .try_into()
            .map_err(|_| ChannelError::MalformedFrame)?;
        let seq = u64::from_be_bytes(seq_hdr);
        if seq != self.rx_seq {
            return Err(ChannelError::SequenceMismatch { expected: self.rx_seq, got: seq });
        }

        check_output(out, pt_len)?;
        let ct_end = RECORD_HEADER_LEN.saturating_add(pt_len);
        let ct_src = frame
            .get(RECORD_HEADER_LEN..ct_end)
            .ok_or(ChannelError::MalformedFrame)?;
        let tag_arr: &[u8; CASCADED_TAG_LEN] = frame
            .get(ct_end..)
            .ok_or(ChannelError::MalformedFrame)?
            .try_into()
            .map_err(|_| ChannelError::MalformedFrame)?;

        let out_slice = out.get_mut(..pt_len).ok_or(ChannelError::MalformedFrame)?;
        out_slice.copy_from_slice(ct_src);

        let nonce = Self::make_nonce(self.rx_dir, seq);
        let aad = Self::make_aad(self.rx_dir, payload_len_u32, seq);
        if self.rx.open_in_place(nonce, &aad, out_slice, tag_arr).is_err() {
            // `CascadedAead::open_in_place` already zeroizes `out_slice`.
            return Err(ChannelError::AuthenticationFailed);
        }

        self.rx_seq += 1;
        Ok(pt_len)
    }
}

impl fmt::Debug for SecureChannel {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SecureChannel")
            .field("tx_seq", &self.tx_seq)
            .field("rx_seq", &self.rx_seq)
            .field("keys", &"[REDACTED]")
            .finish()
    }
}

impl Drop for SecureChannel {
    fn drop(&mut self) {
        zeroize_bytes(&mut self.session_id);
    }
}

#[cfg(test)]
mod tests {
    use std::boxed::Box;
    use std::sync::OnceLock;
    use std::vec;
    use std::vec::Vec;

    use super::{
        CASCADED_TAG_LEN, CLIENT_INIT_FRAME_LEN, ChannelError, MCELIECE_348864_PK_LEN,
        MCELIECE_348864_SEED_LEN, MaxSkepticHandshake, McEliece348864SecretKey, OFF_MLKEM,
        OFF_SR_SIG, Psk, RECORD_HEADER_LEN, RECORD_OVERHEAD_LEN, SERVER_RESP_FRAME_LEN,
        SecureChannel, ServerIdentity, ServerSecretIdentity, decode_length, decode_u32_frame,
        encode_u32_frame, output_field,
    };
    use crate::mceliece::{KeygenScratch, keygen_into as mceliece_keygen_into};
    use crate::slh_dsa::{SLH_DSA_SHAKE_128S_SEED_LEN, SlhDsaShake128sKeyPair};

    struct TestServerFixture {
        mc_pk: Box<[u8; MCELIECE_348864_PK_LEN]>,
        mc_sk: McEliece348864SecretKey,
        slh_kp: SlhDsaShake128sKeyPair,
    }

    fn server_fixture() -> &'static TestServerFixture {
        static FIXTURE: OnceLock<TestServerFixture> = OnceLock::new();
        FIXTURE.get_or_init(|| {
            let bytes = vec![0u8; MCELIECE_348864_PK_LEN].into_boxed_slice();
            let Ok(mut mc_pk): Result<Box<[u8; MCELIECE_348864_PK_LEN]>, _> = bytes.try_into() else {
                panic!("incorrect McEliece public key length");
            };
            let mut mc_sk = McEliece348864SecretKey::zeroed();
            let mut scratch = Box::new(KeygenScratch::new());
            if let Err(error) = mceliece_keygen_into(
                &[0x33u8; MCELIECE_348864_SEED_LEN],
                &mut mc_pk,
                &mut mc_sk,
                &mut scratch,
            ) {
                panic!("McEliece keygen failed: {error:?}");
            }

            let mut slh_seed = [0u8; SLH_DSA_SHAKE_128S_SEED_LEN];
            for (i, dst) in slh_seed.iter_mut().enumerate() {
                *dst = u8::try_from((i * 11 + 5) & 0xff).unwrap_or(0);
            }
            let slh_kp = SlhDsaShake128sKeyPair::generate(slh_seed);

            TestServerFixture { mc_pk, mc_sk, slh_kp }
        })
    }

    fn establish_pair(
        client_psk: Option<&Psk>,
        server_psk: Option<&Psk>,
        seed_tag: u8,
    ) -> Result<(SecureChannel, SecureChannel), ChannelError> {
        let fix = server_fixture();
        let server_pub = ServerIdentity {
            mc_pk: &fix.mc_pk,
            slh_pk: *fix.slh_kp.public_key(),
        };
        let server_sec = ServerSecretIdentity {
            mc_pk: &fix.mc_pk,
            mc_sk: &fix.mc_sk,
            slh_sk: fix.slh_kp.secret_key(),
        };

        let mut cinit_buf = vec![0u8; CLIENT_INIT_FRAME_LEN];
        let (mut cstate, cinit_len) = MaxSkepticHandshake::client_init(
            &server_pub,
            [seed_tag.wrapping_add(0x10); 64],
            &mut cinit_buf,
        )?;
        assert_eq!(cinit_len, CLIENT_INIT_FRAME_LEN);

        let mut sresp_buf = vec![0u8; SERVER_RESP_FRAME_LEN];
        let (server_ch, sresp_len) = MaxSkepticHandshake::server_respond(
            &server_sec,
            server_psk,
            &cinit_buf[..cinit_len],
            [seed_tag.wrapping_add(0x80); 64],
            &mut sresp_buf,
        )?;
        assert_eq!(sresp_len, SERVER_RESP_FRAME_LEN);

        let client_ch =
            MaxSkepticHandshake::client_finish(&mut cstate, client_psk, &sresp_buf[..sresp_len])?;
        // Single-use guarantee: reusing handshake state fails with HandshakeAlreadyFinished.
        assert_eq!(
            MaxSkepticHandshake::client_finish(&mut cstate, client_psk, &sresp_buf[..sresp_len])
                .err(),
            Some(ChannelError::HandshakeAlreadyFinished)
        );
        Ok((client_ch, server_ch))
    }

    #[test]
    fn full_5_family_handshake_with_psk_and_bidirectional_records() -> Result<(), ChannelError> {
        let psk = Psk::from_bytes([0xa5u8; 32]);
        let (mut client, mut server) = establish_pair(Some(&psk), Some(&psk), 1)?;
        assert_eq!(client.session_id(), server.session_id());

        // Client -> Server message.
        let msg1 = b"hello from 5-family post-quantum client (X25519+MLKEM1024+Frodo976+HQC128+McEliece)";
        let mut frame1 = vec![0u8; msg1.len() + RECORD_OVERHEAD_LEN];
        let f1_len = client.seal_frame(msg1, &mut frame1)?;
        assert_eq!(f1_len, msg1.len() + RECORD_OVERHEAD_LEN);
        assert_eq!(client.tx_seq(), 1);

        let mut out1 = vec![0u8; msg1.len()];
        let n1 = server.open_frame(&frame1[..f1_len], &mut out1)?;
        assert_eq!(&out1[..n1], msg1);
        assert_eq!(server.rx_seq(), 1);

        // Server -> Client message (exceeding 64 KiB TLS cap: 80 KiB payload!).
        let big_msg: Vec<u8> = (0..80 * 1024usize)
            .map(|i| u8::try_from((i * 13 + 3) & 0xff).unwrap_or(0))
            .collect();
        let mut big_frame = vec![0u8; big_msg.len() + RECORD_OVERHEAD_LEN];
        let bf_len = server.seal_frame(&big_msg, &mut big_frame)?;
        let mut big_out = vec![0u8; big_msg.len()];
        let bn = client.open_frame(&big_frame[..bf_len], &mut big_out)?;
        assert_eq!(bn, big_msg.len());
        assert_eq!(big_out, big_msg);

        // Also verify u32 framing directly carries a full 261 KiB Classic McEliece PK.
        let fix = server_fixture();
        let mut mc_frame = vec![0u8; MCELIECE_348864_PK_LEN + 4];
        let mc_n = encode_u32_frame(&fix.mc_pk[..], &mut mc_frame)?;
        assert_eq!(mc_n, MCELIECE_348864_PK_LEN + 4);
        assert_eq!(decode_u32_frame(&mc_frame[..mc_n])?, &fix.mc_pk[..]);
        Ok(())
    }

    #[test]
    fn wrong_psk_fails_cleanly() -> Result<(), ChannelError> {
        let psk_a = Psk::from_bytes([0x11u8; 32]);
        let psk_b = Psk::from_bytes([0x22u8; 32]);
        let (mut client, mut server) = establish_pair(Some(&psk_a), Some(&psk_b), 2)?;

        let msg = b"must not decrypt under mismatched PSK";
        let mut frame = vec![0u8; msg.len() + RECORD_OVERHEAD_LEN];
        let flen = client.seal_frame(msg, &mut frame)?;
        let mut out = vec![0xffu8; msg.len()];
        assert_eq!(
            server.open_frame(&frame[..flen], &mut out),
            Err(ChannelError::AuthenticationFailed)
        );
        assert!(out.iter().all(|&b| b == 0));

        // PSK vs no-PSK also fails cleanly.
        let (mut client2, mut server2) = establish_pair(Some(&psk_a), None, 3)?;
        let flen2 = client2.seal_frame(msg, &mut frame)?;
        let mut out2 = vec![0xffu8; msg.len()];
        assert_eq!(
            server2.open_frame(&frame[..flen2], &mut out2),
            Err(ChannelError::AuthenticationFailed)
        );
        assert!(out2.iter().all(|&b| b == 0));
        Ok(())
    }

    #[test]
    fn tampered_transcript_and_slh_dsa_signature_fail_authentication() -> Result<(), ChannelError> {
        let fix = server_fixture();
        let server_pub = ServerIdentity {
            mc_pk: &fix.mc_pk,
            slh_pk: *fix.slh_kp.public_key(),
        };
        let server_sec = ServerSecretIdentity {
            mc_pk: &fix.mc_pk,
            mc_sk: &fix.mc_sk,
            slh_sk: fix.slh_kp.secret_key(),
        };

        // Case 1: Tamper a ciphertext byte inside ServerResp body -> SLH-DSA signature rejects.
        let mut cinit = vec![0u8; CLIENT_INIT_FRAME_LEN];
        let (mut cstate, _) =
            MaxSkepticHandshake::client_init(&server_pub, [0x41u8; 64], &mut cinit)?;
        let mut sresp = vec![0u8; SERVER_RESP_FRAME_LEN];
        let (_srv1, _) = MaxSkepticHandshake::server_respond(
            &server_sec,
            None,
            &cinit,
            [0x42u8; 64],
            &mut sresp,
        )?;

        let mut tampered_body = sresp.clone();
        let Some(byte) = tampered_body.get_mut(OFF_MLKEM + 10) else {
            panic!("missing ML-KEM ciphertext byte");
        };
        *byte ^= 0x01;
        assert_eq!(
            MaxSkepticHandshake::client_finish(&mut cstate, None, &tampered_body).err(),
            Some(ChannelError::SignatureVerificationFailed)
        );

        assert!(cstate.secrets.is_none());
        assert_eq!(cstate.finish(None, &[]).err(), Some(ChannelError::HandshakeAlreadyFinished));
        assert_eq!(
            cstate.finish(None, &sresp).err(),
            Some(ChannelError::HandshakeAlreadyFinished)
        );

        // Case 2: Tamper a byte inside the SLH-DSA signature itself -> rejects.
        let (mut cstate2, _) =
            MaxSkepticHandshake::client_init(&server_pub, [0x43u8; 64], &mut cinit)?;
        let (_srv2, _) = MaxSkepticHandshake::server_respond(
            &server_sec,
            None,
            &cinit,
            [0x44u8; 64],
            &mut sresp,
        )?;
        let mut tampered_sig = sresp;
        tampered_sig[OFF_SR_SIG + 5] ^= 0x80;
        assert_eq!(
            MaxSkepticHandshake::client_finish(&mut cstate2, None, &tampered_sig).err(),
            Some(ChannelError::SignatureVerificationFailed)
        );
        Ok(())
    }

    #[test]
    fn replayed_and_reordered_frames_rejected() -> Result<(), ChannelError> {
        let (mut client, mut server) = establish_pair(None, None, 4)?;

        let m0 = b"frame zero";
        let m1 = b"frame one";
        let mut f0 = vec![0u8; m0.len() + RECORD_OVERHEAD_LEN];
        let mut f1 = vec![0u8; m1.len() + RECORD_OVERHEAD_LEN];
        let n0 = client.seal_frame(m0, &mut f0)?;
        let n1 = client.seal_frame(m1, &mut f1)?;

        // Out-of-order delivery (frame 1 before frame 0) is rejected.
        let mut out = vec![0u8; 64];
        assert_eq!(
            server.open_frame(&f1[..n1], &mut out),
            Err(ChannelError::SequenceMismatch { expected: 0, got: 1 })
        );
        assert_eq!(server.rx_seq(), 0);

        // In-order frame 0 succeeds.
        let pt0_len = server.open_frame(&f0[..n0], &mut out)?;
        assert_eq!(&out[..pt0_len], m0);

        // Replay of frame 0 is rejected.
        assert_eq!(
            server.open_frame(&f0[..n0], &mut out),
            Err(ChannelError::SequenceMismatch { expected: 1, got: 0 })
        );

        // In-order frame 1 succeeds.
        let pt1_len = server.open_frame(&f1[..n1], &mut out)?;
        assert_eq!(&out[..pt1_len], m1);
        Ok(())
    }

    #[test]
    fn record_length_requires_the_exact_tag_and_header() -> Result<(), ChannelError> {
        let overhead = 8 + CASCADED_TAG_LEN;
        let mut frame = [0u8; RECORD_OVERHEAD_LEN];
        *output_field(&mut frame, 0)? = 40u32.to_be_bytes();
        assert_eq!(decode_length(&frame, overhead), Ok((40, 0)));
        let [short @ .., _] = &frame;
        assert!(matches!(decode_length(short, overhead), Err(ChannelError::TruncatedFrame { .. })));
        *output_field(&mut frame, 0)? = 39u32.to_be_bytes();
        assert_eq!(decode_length(&frame, overhead), Err(ChannelError::MalformedFrame));
        *output_field(&mut frame, 0)? = 41u32.to_be_bytes();
        assert_eq!(decode_length(&frame, overhead), Err(ChannelError::MalformedFrame));
        assert_eq!(decode_length(&frame, usize::MAX), Err(ChannelError::MalformedFrame));
        Ok(())
    }

    #[test]
    fn tampered_ciphertext_or_tag_rejected_and_wiped_and_nonce_overflow_refused() -> Result<(), ChannelError> {
        let (mut client, mut server) = establish_pair(None, None, 5)?;

        let msg = b"secret payload requiring atomic wipe on tamper";
        let mut frame = vec![0u8; msg.len() + RECORD_OVERHEAD_LEN];
        let flen = client.seal_frame(msg, &mut frame)?;

        // Flip ciphertext bit, inner tag bit, and outer tag bit.
        let positions = [
            RECORD_HEADER_LEN + msg.len() / 2,
            RECORD_HEADER_LEN + msg.len(),
            flen - 1,
        ];
        for pos in positions {
            let mut bad = frame[..flen].to_vec();
            bad[pos] ^= 0x01;
            let mut out = vec![0xccu8; msg.len()];
            assert_eq!(
                server.open_frame(&bad, &mut out),
                Err(ChannelError::AuthenticationFailed)
            );
            assert!(out.iter().all(|&b| b == 0), "output buffer not wiped on tamper at {pos}");
            assert_eq!(server.rx_seq(), 0, "rx_seq must not advance on failed auth");
        }

        // Nonce overflow refusal at u64::MAX - 1.
        client.tx_seq = u64::MAX - 1;
        assert_eq!(
            client.seal_frame(b"overflow", &mut frame),
            Err(ChannelError::NonceOverflow)
        );
        server.rx_seq = u64::MAX - 1;
        let mut out = vec![0u8; msg.len()];
        assert_eq!(
            server.open_frame(&frame[..flen], &mut out),
            Err(ChannelError::NonceOverflow)
        );
        Ok(())
    }
}
