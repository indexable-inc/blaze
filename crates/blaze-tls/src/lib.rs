//! Pure `#![no_std]`, zero-`unsafe`, zero-third-party-dependencies sans-IO TLS 1.3 client
//! (RFC 8446) and X.509 v3 DER verifier (RFC 5280 / RFC 6125).
//!
//! Built exclusively over Blaze's in-house cryptography crates (`blaze-pqc`, `blaze-ed25519`,
//! `blaze-sha256`) with zero external crates, zero ambient RNG, and zero ambient clock.
//!
//! # Architecture
//!
//! - [`key_schedule`]: RFC 8446 §7.1 HKDF-Extract / HKDF-Expand-Label over SHA-256 and SHA-384,
//!   wiping all ephemeral secrets on `Drop` via `blaze_pqc::zeroize_bytes`.
//! - [`record`]: TLS 1.3 record framing, sequence-XOR 96-bit nonces, inner content-type/padding
//!   stripping, and AEAD (`AES-128-GCM`, `AES-256-GCM`, `ChaCha20-Poly1305`).
//! - [`x509`]: Bounded zero-panic canonical ASN.1 DER cursor (`DerCursor`), X.509 v3 TBS parser,
//!   chain signature verifier (Ed25519, ECDSA P-256/P-384, RSA PKCS#1 v1.5 / RSASSA-PSS),
//!   validity window check against explicit `now_unix_secs`, and RFC 6125 SAN hostname matching.
//! - [`handshake`]: TLS 1.3 client state machine (`X25519MLKEM768` post-quantum hybrid +
//!   classical `X25519`/`SECP256R1`/`SECP384R1`, `HelloRetryRequest`, `EncryptedExtensions`,
//!   `Certificate`, `CertificateVerify`, `Finished`, `NewSessionTicket`, `KeyUpdate`).

#![no_std]
#![feature(register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![blaze::sans_io]
#![deny(blaze::sans_io_core, blaze::std_use, blaze::implicit_allocator, blaze::process_static)]
#![forbid(unsafe_code)]

#[cfg(test)]
extern crate alloc;

#[cfg(test)]
#[track_caller]
pub(crate) fn must_ok<T, E: core::fmt::Debug>(result: Result<T, E>, msg: &str) -> T {
    match result {
        Ok(value) => value,
        Err(error) => panic!("{msg}: {error:?}"),
    }
}

#[cfg(test)]
#[track_caller]
pub(crate) fn must_err<T: core::fmt::Debug, E>(result: Result<T, E>, msg: &str) -> E {
    match result {
        Err(error) => error,
        Ok(value) => panic!("{msg}: unexpected success {value:?}"),
    }
}

#[cfg(test)]
#[track_caller]
pub(crate) fn must_some<T>(value: Option<T>, msg: &str) -> T {
    match value {
        Some(value) => value,
        None => panic!("{msg}"),
    }
}

pub mod error;
pub mod handshake;
pub mod key_schedule;
pub mod quic_keys;
pub mod record;
pub mod server;
pub mod x509;

#[cfg(test)]
mod fuzz_tests;
#[cfg(test)]
mod tests;

use core::fmt;

use blaze_pqc::zeroize_bytes;

pub use error::{AlertDescription, HandshakeError, RecordError, TlsError, X509Error};
pub use handshake::{
    AlpnList, ClientEntropy, HELLO_RETRY_REQUEST_RANDOM, NamedGroup, ProtocolVersion,
    SignatureScheme, TLS_VERSION_13, TlsPolicy,
};
pub use key_schedule::{
    Digest, HashAlgorithm, KeySchedule, MasterSecret, SecretBytes, TranscriptHash,
    derive_resumption_psk,
};
pub use quic_keys::{
    MAX_QUIC_TRANSPORT_PARAMS_LEN, MAX_SERIALIZED_TICKET_LEN, QUIC_V1_INITIAL_SALT,
    QuicEncryptionLevel, QuicKeyPair, QuicPacketKeys, QuicTicketData, QuicTlsClient,
    QuicTlsOutput, QuicTlsServer, compute_quic_retry_integrity_tag, derive_initial_keys,
    derive_initial_secrets, update_quic_secret, verify_quic_retry_integrity_tag,
};
pub use record::{
    AEAD_TAG_LEN, CipherSuite, ContentType, MAX_CIPHERTEXT_LEN, MAX_PLAINTEXT_LEN,
    MAX_WIRE_RECORD_LEN, RECORD_HEADER_LEN, RecordCipher,
};
pub use server::{
    MAX_SERVER_CERT_LEN, MAX_SERVER_KEY_LEN, ServerEntropy, ServerSigningKey, TlsServerConfig,
    TlsServerConnection,
};
pub use x509::{
    BasicConstraints, CertSignatureAlgorithm, CertVerifier, DerCursor, KeyUsage, OwnedPublicKey,
    ParsedCert, PublicKey, RootCertStore, RootStore, RootStoreVerifier, ServerName, TrustAnchor,
    parse_certificate, parse_trust_anchor, verify_server_chain,
};

use handshake::{HandshakeMachine, Phase};
use record::{inspect_record, LEGACY_VERSION_TLS12};

/// Wipe transient secret material even when returning early through `?`.
struct ZeroizeArray<const N: usize>([u8; N]);

impl<const N: usize> Drop for ZeroizeArray<N> {
    fn drop(&mut self) {
        blaze_pqc::ct::zeroize_bytes(&mut self.0);
    }
}

/// Bounded wire buffer capacity (holds a full max-size 16645-byte TLS 1.3 record + headroom).
pub(crate) const WIRE_BUF_CAP: usize = 18_432;

/// Bounded plaintext receive buffer capacity (holds a full max-size 16384-byte decrypted record).
pub(crate) const PLAIN_BUF_CAP: usize = 18_432;

/// Bounded early-plaintext buffer capacity for callers calling `write_plaintext` before the
/// handshake finishes.
pub(crate) const EARLY_PLAIN_CAP: usize = 4_096;

/// Bounded handshake message reassembly capacity (holds multi-record certificate chains up to 32 KiB).
pub(crate) const HS_REASSEMBLY_CAP: usize = 32_768;

/// Return exactly the initialized bytes, leaving the rest of the buffer untouched.
pub(crate) fn copy_prefix<'a>(
    dst: &'a mut [u8],
    src: &[u8],
) -> Result<&'a mut [u8], HandshakeError> {
    let prefix = dst.get_mut(..src.len()).ok_or(HandshakeError::BufferTooSmall)?;
    prefix.copy_from_slice(src);
    Ok(prefix)
}

/// Fixed-capacity inline byte buffer (zero heap allocation, zero panics).
pub(crate) struct ByteBuf<const N: usize> {
    data: [u8; N],
    // Only commit grows len, clamped to N. Both views expose zero bytes if
    // this invariant ever breaks, keeping stale bytes outside the readable view.
    len: usize,
}

impl<const N: usize> ByteBuf<N> {
    pub(crate) const fn new() -> Self {
        Self { data: [0u8; N], len: 0 }
    }

    #[inline]
    pub(crate) const fn len(&self) -> usize {
        self.len
    }

    #[inline]
    pub(crate) const fn is_empty(&self) -> bool {
        self.len == 0
    }

    #[inline]
    pub(crate) const fn remaining_capacity(&self) -> usize {
        N.saturating_sub(self.len)
    }

    #[inline]
    pub(crate) fn as_slice(&self) -> &[u8] {
        self.data.get(..self.len).unwrap_or_default()
    }

    #[inline]
    pub(crate) fn spare_mut(&mut self) -> &mut [u8] {
        self.data.get_mut(self.len..).unwrap_or_default()
    }

    pub(crate) fn push_slice(&mut self, src: &[u8]) -> usize {
        let take = src.len().min(self.remaining_capacity());
        let Some(prefix) = src.get(..take) else {
            return 0;
        };
        if self.try_extend(prefix) { take } else { 0 }
    }

    pub(crate) fn try_extend(&mut self, src: &[u8]) -> bool {
        if copy_prefix(self.spare_mut(), src).is_err() {
            return false;
        }
        self.commit(src.len());
        true
    }

    pub(crate) fn commit(&mut self, written: usize) {
        self.len = self.len.saturating_add(written).min(N);
    }

    pub(crate) fn consume(&mut self, n: usize) {
        if n >= self.len {
            self.len = 0;
        } else if n > 0 && self.len <= N {
            // n < len <= N, so the source fits and the destination is shorter than len.
            self.data.copy_within(n..self.len, 0);
            self.len = self.len.saturating_sub(n);
        }
    }

    pub(crate) fn drain_into(&mut self, dst: &mut [u8]) -> usize {
        let take = self.len.min(dst.len());
        let Some(prefix) = self.as_slice().get(..take) else {
            return 0;
        };
        if copy_prefix(dst, prefix).is_err() {
            return 0;
        }
        self.consume(take);
        take
    }

    /// Consume a complete record only after its inspected payload fits in scratch.
    pub(crate) fn pop_record<'a>(
        &mut self,
        payload_len: usize,
        scratch: &'a mut [u8; MAX_CIPHERTEXT_LEN],
    ) -> Result<&'a mut [u8], TlsError> {
        let oversized = RecordError::OversizedCiphertext {
            len: payload_len,
            max: MAX_CIPHERTEXT_LEN,
        };
        let total = RECORD_HEADER_LEN.checked_add(payload_len).ok_or(oversized)?;
        let src = self.as_slice().get(RECORD_HEADER_LEN..total).ok_or(
            RecordError::TruncatedCiphertext { len: self.len.saturating_sub(RECORD_HEADER_LEN) },
        )?;
        let payload = scratch.get_mut(..payload_len).ok_or(oversized)?;
        payload.copy_from_slice(src);
        self.consume(total);
        Ok(payload)
    }

    /// Keep incomplete frames buffered. TLS and QUIC have different reassembly limits.
    pub(crate) fn pop_handshake<'a>(
        &mut self,
        scratch: &'a mut [u8; N],
    ) -> Result<Option<(u8, &'a [u8])>, HandshakeError> {
        let bytes = self.as_slice();
        let Some(header) = bytes.get(..4) else {
            return Ok(None);
        };
        let mut reader = handshake::Reader::new(header);
        let kind = reader.read_u8("handshake type")?;
        let body_len = reader.read_u24("handshake length")?;
        let total = header.len().saturating_add(body_len);
        if total > N {
            return Err(HandshakeError::MessageTooLarge { len: total, max: N });
        }
        let Some(message) = bytes.get(..total) else {
            return Ok(None);
        };
        let copied = copy_prefix(scratch, message)?;
        self.consume(total);
        Ok(Some((kind, copied)))
    }

    /// RFC 8446 §5.1. Check the record boundary before installing keys or emitting replies.
    fn pop_record_handshake<'a>(
        &mut self,
        scratch: &'a mut [u8; N],
    ) -> Result<Option<(u8, &'a [u8])>, HandshakeError> {
        use handshake::{HT_CLIENT_HELLO, HT_FINISHED, HT_KEY_UPDATE, HT_SERVER_HELLO};

        let Some((kind, message)) = self.pop_handshake(scratch)? else {
            return Ok(None);
        };
        if matches!(kind, HT_CLIENT_HELLO | HT_SERVER_HELLO | HT_FINISHED | HT_KEY_UPDATE)
            && !self.is_empty()
        {
            return Err(HandshakeError::MalformedMessage(
                "coalesced handshake bytes across key-change boundary",
            ));
        }
        Ok(Some((kind, message)))
    }

    pub(crate) fn clear(&mut self) {
        self.len = 0;
    }

    pub(crate) fn zeroize(&mut self) {
        zeroize_bytes(&mut self.data);
        self.len = 0;
    }
}

/// Configuration for a TLS 1.3 client connection.
#[derive(Clone, Debug)]
pub struct TlsClientConfig {
    /// Post-quantum / classical key-exchange and cipher-suite negotiation policy.
    pub policy: TlsPolicy,
    /// Optional ALPN protocols to offer in `ClientHello`.
    pub alpn: AlpnList,
    /// Maximum plaintext bytes per outgoing/incoming TLS record (clamped to `64..=16384`).
    pub max_record_size: usize,
}

impl TlsClientConfig {
    /// Default Blaze TLS 1.3 client config: `HybridPostQuantumPreferred` (`X25519MLKEM768` +
    /// `X25519`), no ALPN, 16 KiB max record size.
    #[must_use]
    pub const fn new() -> Self {
        Self {
            policy: TlsPolicy::HybridPostQuantumPreferred,
            alpn: AlpnList::empty(),
            max_record_size: MAX_PLAINTEXT_LEN,
        }
    }

    /// Construct with an explicit [`TlsPolicy`].
    #[must_use]
    pub const fn with_policy(policy: TlsPolicy) -> Self {
        Self { policy, alpn: AlpnList::empty(), max_record_size: MAX_PLAINTEXT_LEN }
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

/// Status returned by [`TlsClientConnection::process_new_packets`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct IoState {
    /// Decrypted application plaintext bytes currently available to [`TlsClientConnection::read_plaintext`].
    pub plaintext_bytes_to_read: usize,
    /// Whether the peer has sent a clean `close_notify` alert.
    pub peer_has_closed: bool,
    /// Whether the TLS 1.3 handshake has completed and the connection is ready for application data.
    pub handshake_complete: bool,
}

impl IoState {
    #[inline]
    #[must_use]
    pub const fn plaintext_bytes_to_read(self) -> usize {
        self.plaintext_bytes_to_read
    }

    #[inline]
    #[must_use]
    pub const fn peer_has_closed(self) -> bool {
        self.peer_has_closed
    }
}

/// Sans-IO TLS 1.3 client connection (RFC 8446).
///
/// Feed wire bytes received from the network via [`read_tls`](Self::read_tls), drive protocol
/// progress via [`process_new_packets`](Self::process_new_packets), read decrypted plaintext via
/// [`read_plaintext`](Self::read_plaintext), queue application data via
/// [`write_plaintext`](Self::write_plaintext), and drain encrypted wire bytes via
/// [`write_tls`](Self::write_tls).
pub struct TlsClientConnection {
    hs: HandshakeMachine,
    max_record_size: usize,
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

impl TlsClientConnection {
    /// Start a new TLS 1.3 client connection for `server_name`, immediately queuing the
    /// `ClientHello` wire record for [`write_tls`](Self::write_tls).
    ///
    /// Requires explicit `entropy` (no ambient RNG) and explicit `now_unix_secs` (no ambient clock).
    pub fn new(
        config: &TlsClientConfig,
        server_name: ServerName,
        entropy: ClientEntropy,
        now_unix_secs: u64,
    ) -> Result<Self, TlsError> {
        let max_record_size = config.effective_max_record_size();
        let mut out_wire = ByteBuf::new();
        let (hs, written) = HandshakeMachine::start(
            config.policy,
            server_name,
            config.alpn.clone(),
            entropy,
            now_unix_secs,
            out_wire.spare_mut(),
        )?;
        out_wire.commit(written);

        Ok(Self {
            hs,
            max_record_size,
            send_cipher: None,
            recv_cipher: None,
            in_wire: ByteBuf::new(),
            out_wire,
            in_plain: ByteBuf::new(),
            early_plain: ByteBuf::new(),
            hs_buf: ByteBuf::new(),
            peer_closed: false,
            local_closed: false,
            closed_or_failed: false,
            ccs_received_count: 0,
        })
    }

    /// Whether the TLS 1.3 handshake is still in progress.
    #[inline]
    #[must_use]
    pub const fn is_handshaking(&self) -> bool {
        !matches!(self.hs.phase, Phase::Connected)
    }

    /// Whether the TLS 1.3 handshake has completed and the connection is open.
    #[inline]
    #[must_use]
    pub const fn is_connected(&self) -> bool {
        matches!(self.hs.phase, Phase::Connected) && !self.closed_or_failed
    }

    /// Negotiated TLS protocol version (always `Some(ProtocolVersion::Tls13)` once `ServerHello`
    /// is verified).
    #[inline]
    #[must_use]
    pub const fn protocol_version(&self) -> Option<ProtocolVersion> {
        if self.hs.negotiated_suite.is_some() { Some(ProtocolVersion::Tls13) } else { None }
    }

    /// Negotiated TLS 1.3 cipher suite once `ServerHello` has been processed.
    #[inline]
    #[must_use]
    pub const fn negotiated_cipher_suite(&self) -> Option<CipherSuite> {
        self.hs.negotiated_suite
    }

    /// Negotiated key-exchange group once `ServerHello` has been processed.
    #[inline]
    #[must_use]
    pub const fn negotiated_group(&self) -> Option<NamedGroup> {
        self.hs.negotiated_group
    }

    /// Negotiated ALPN protocol, if any.
    #[inline]
    #[must_use]
    pub fn negotiated_alpn(&self) -> Option<&[u8]> {
        self.hs.negotiated_alpn()
    }

    /// Whether outgoing TLS wire bytes are queued for [`write_tls`](Self::write_tls).
    #[inline]
    #[must_use]
    pub const fn wants_write(&self) -> bool {
        !self.out_wire.is_empty()
    }

    /// Number of outgoing TLS wire bytes ready for [`write_tls`](Self::write_tls).
    #[inline]
    #[must_use]
    pub const fn pending_write_len(&self) -> usize {
        self.out_wire.len()
    }

    /// Borrow currently queued outgoing TLS wire bytes directly without copying.
    #[inline]
    #[must_use]
    pub fn pending_write_bytes(&self) -> &[u8] {
        self.out_wire.as_slice()
    }

    /// Mark `n` bytes from [`pending_write_bytes`](Self::pending_write_bytes) as transmitted.
    #[inline]
    pub fn consume_write_bytes(&mut self, n: usize) {
        self.out_wire.consume(n);
    }

    /// Copy queued outgoing TLS wire bytes into `out`, returning the byte count written.
    pub fn write_tls(&mut self, out: &mut [u8]) -> usize {
        self.out_wire.drain_into(out)
    }

    /// Feed raw TLS wire bytes received from the network into the connection's inbound buffer.
    ///
    /// Returns the number of bytes accepted (may be less than `data.len()` if the inbound buffer
    /// is full — call [`process_new_packets`](Self::process_new_packets) and
    /// [`read_plaintext`](Self::read_plaintext) before feeding the remainder).
    pub fn read_tls(&mut self, data: &[u8]) -> Result<usize, TlsError> {
        if self.closed_or_failed {
            return Err(TlsError::ConnectionClosed);
        }
        Ok(self.in_wire.push_slice(data))
    }

    /// Read decrypted application plaintext into `out`, returning the byte count read.
    pub fn read_plaintext(&mut self, out: &mut [u8]) -> usize {
        self.in_plain.drain_into(out)
    }

    /// Number of decrypted plaintext bytes ready to read.
    #[inline]
    #[must_use]
    pub const fn plaintext_bytes_available(&self) -> usize {
        self.in_plain.len()
    }

    /// Queue application plaintext for encryption and transmission.
    ///
    /// If the handshake is still running, buffers up to 4 KiB in the internal early-send buffer
    /// (automatically encrypted and emitted once the handshake completes). Once connected, seals
    /// chunks up to `max_record_size` directly into the outgoing wire buffer.
    ///
    /// Returns the number of plaintext bytes accepted (`0` if the outgoing buffer needs draining
    /// via [`write_tls`](Self::write_tls)).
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
        seal_plaintext_chunks(&mut self.send_cipher, &mut self.out_wire, self.max_record_size, plain)
    }

    /// Queue an encrypted `close_notify` alert to shut down the write side cleanly.
    pub fn send_close_notify(&mut self) -> Result<(), TlsError> {
        if self.closed_or_failed || self.local_closed {
            return Ok(());
        }
        let alert_payload = [1u8, AlertDescription::CloseNotify.to_u8()];
        if let Some(cipher) = self.send_cipher.as_mut() {
            let written = cipher.seal_record(
                ContentType::Alert,
                &alert_payload,
                self.max_record_size,
                self.out_wire.spare_mut(),
            )?;
            self.out_wire.commit(written);
        } else {
            let written = record::write_plaintext_record(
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

    /// Process all complete TLS records buffered via [`read_tls`](Self::read_tls), verifying the
    /// server's certificate chain against `roots` during the handshake and decrypting application
    /// records once connected.
    pub fn process_new_packets(&mut self, roots: &dyn RootStore) -> Result<IoState, TlsError> {
        self.process_new_packets_with_verifier(&RootStoreVerifier(roots))
    }

    /// Process all complete TLS records buffered via [`read_tls`](Self::read_tls), verifying the
    /// server's certificate with a custom [`CertVerifier`].
    pub fn process_new_packets_with_verifier(
        &mut self,
        verifier: &dyn CertVerifier,
    ) -> Result<IoState, TlsError> {
        if self.closed_or_failed {
            return Err(TlsError::ConnectionClosed);
        }

        while !self.peer_closed {
            let encrypted = self.recv_cipher.is_some();
            let (outer_ct, header, payload_len) =
                match inspect_record(self.in_wire.as_slice(), encrypted, self.max_record_size) {
                    Ok(Some(v)) => v,
                    Ok(None) => break,
                    Err(e) => {
                        self.closed_or_failed = true;
                        return Err(e.into());
                    }
                };

            // If we are connected and might produce application plaintext, ensure `in_plain`
            // has room for this record before consuming it from `in_wire` so we never drop data.
            if encrypted
                && matches!(self.hs.phase, Phase::Connected)
                && outer_ct == ContentType::ApplicationData
                && self.in_plain.remaining_capacity() < payload_len
            {
                break;
            }

            // Copy record payload out to a stack buffer and consume from `in_wire` so `in_wire`
            // stays clean and compact even on streaming feeds.
            let mut rec_buf = [0u8; MAX_CIPHERTEXT_LEN];
            let payload = self.in_wire.pop_record(payload_len, &mut rec_buf)?;
            let res = self.process_one_record(outer_ct, header, payload, verifier);
            zeroize_bytes(payload);
            if let Err(e) = res {
                self.closed_or_failed = true;
                return Err(e);
            }
        }

        // Flush any early plaintext buffered before the handshake finished.
        if !self.is_handshaking() && !self.early_plain.is_empty() {
            let accepted = seal_plaintext_chunks(
                &mut self.send_cipher,
                &mut self.out_wire,
                self.max_record_size,
                self.early_plain.as_slice(),
            )?;
            self.early_plain.consume(accepted);
        }

        Ok(IoState {
            plaintext_bytes_to_read: self.in_plain.len(),
            peer_has_closed: self.peer_closed,
            handshake_complete: matches!(self.hs.phase, Phase::Connected),
        })
    }

    fn process_one_record(
        &mut self,
        outer_ct: ContentType,
        header: [u8; RECORD_HEADER_LEN],
        payload: &mut [u8],
        verifier: &dyn CertVerifier,
    ) -> Result<(), TlsError> {
        if outer_ct != ContentType::ApplicationData {
            record::check_handshake_fragment(outer_ct, !self.hs_buf.is_empty())?;
        }
        match outer_ct {
            ContentType::ChangeCipherSpec => {
                // RFC 8446 §5: middlebox compatibility CCS (`[0x01]`) is ignored ONLY during
                // handshake (after ClientHello, before Server Finished) and bounded in count.
                if matches!(self.hs.phase, Phase::Connected)
                    || payload != [0x01]
                    || self.ccs_received_count >= 4
                {
                    return Err(RecordError::InvalidChangeCipherSpec.into());
                }
                self.ccs_received_count = self.ccs_received_count.saturating_add(1);
                Ok(())
            }
            ContentType::Alert => {
                if self.recv_cipher.is_some() {
                    // RFC 8446 §5: plaintext alerts are disallowed once encrypted unless
                    // specifically sent before handshake encryption is active.
                    return Err(RecordError::UnexpectedPlaintextRecord(outer_ct.to_u8()).into());
                }
                self.handle_alert(payload)
            }
            ContentType::Handshake => {
                if self.recv_cipher.is_some() {
                    return Err(RecordError::UnexpectedPlaintextRecord(outer_ct.to_u8()).into());
                }
                self.handle_handshake_bytes(payload, verifier)
            }
            ContentType::ApplicationData => {
                let cipher = self
                    .recv_cipher
                    .as_mut()
                    .ok_or(RecordError::UnexpectedPlaintextRecord(outer_ct.to_u8()))?;
                let (inner_ct, plain_len) =
                    cipher.open_record(header, payload, self.max_record_size)?;
                record::check_handshake_fragment(inner_ct, !self.hs_buf.is_empty())?;
                let plain = payload.get(..plain_len).ok_or(RecordError::DecryptionFailed)?;
                match inner_ct {
                    ContentType::ApplicationData => {
                        if !matches!(self.hs.phase, Phase::Connected) {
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
                    ContentType::Handshake => self.handle_handshake_bytes(plain, verifier),
                    ContentType::Alert => self.handle_alert(plain),
                    ContentType::ChangeCipherSpec => {
                        // RFC 8446 §5: encrypted ChangeCipherSpec is forbidden.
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

    fn handle_handshake_bytes(
        &mut self,
        chunk: &[u8],
        verifier: &dyn CertVerifier,
    ) -> Result<(), TlsError> {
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
        while let Some((_, message)) = self.hs_buf.pop_record_handshake(&mut scratch)? {
            let emit_len = self.hs.handle_message(
                message,
                verifier,
                &mut self.send_cipher,
                &mut self.recv_cipher,
                self.max_record_size,
                self.out_wire.spare_mut(),
            )?;
            self.out_wire.commit(emit_len);
        }
        Ok(())
    }
}

fn seal_plaintext_chunks(
    send_cipher: &mut Option<RecordCipher>,
    out_wire: &mut ByteBuf<WIRE_BUF_CAP>,
    max_record_size: usize,
    plain: &[u8],
) -> Result<usize, TlsError> {
    const OVERHEAD: usize = RECORD_HEADER_LEN + 1 + AEAD_TAG_LEN;
    let cipher = send_cipher.as_mut().ok_or(TlsError::ConnectionClosed)?;
    let mut remaining = plain;
    while !remaining.is_empty() {
        let capacity = out_wire.remaining_capacity().saturating_sub(OVERHEAD);
        let fit = remaining.len().min(max_record_size).min(capacity);
        if fit == 0 {
            break;
        }
        let chunk = remaining.get(..fit).ok_or(TlsError::BufferFull)?;
        let rest = remaining.get(fit..).ok_or(TlsError::BufferFull)?;
        let written = cipher.seal_record(
            ContentType::ApplicationData,
            chunk,
            max_record_size,
            out_wire.spare_mut(),
        )?;
        out_wire.commit(written);
        remaining = rest;
    }
    Ok(plain.len().saturating_sub(remaining.len()))
}

impl fmt::Debug for TlsClientConnection {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("TlsClientConnection")
            .field("phase", &self.hs.phase)
            .field("suite", &self.hs.negotiated_suite)
            .field("group", &self.hs.negotiated_group)
            .field("peer_closed", &self.peer_closed)
            .finish()
    }
}

impl Drop for TlsClientConnection {
    fn drop(&mut self) {
        self.in_plain.zeroize();
        self.early_plain.zeroize();
        self.hs_buf.zeroize();
    }
}
