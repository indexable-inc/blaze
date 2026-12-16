//! Native sans-IO TLS 1.3 session bridge for `blaze-http` over `blaze-tls` (zero third-party
//! crates!).
//!
//! What came from the network goes in (`read_tls` + `process_new_packets`), plaintext comes out
//! (`read_plaintext`); plaintext goes in (`write_plaintext`), what to send comes out (`write_tls`).
//! The HTTP/1.1 core reaches TLS exclusively through [`Session`], [`Tls`], and [`TlsError`].

#![blaze::sans_io]

use core::{alloc::Allocator, fmt};

use blaze_own::{Box, SharedAlloc, Vec};
use blaze_tls::{ClientEntropy, RECORD_HEADER_LEN, ServerName, TlsClientConfig, TlsClientConnection};

use crate::roots::RootCertStore;

pub(crate) const HTTP_11: &[u8] = b"http/1.1";

pub(crate) struct TlsInner {
    pub(crate) roots: RootCertStore,
    pub(crate) client: TlsClientConfig,
}

/// Shared TLS 1.3 client configuration (roots + policy), made by [`crate::roots`].
#[derive(Clone)]
pub struct Tls(pub(crate) std::sync::Arc<TlsInner>);

impl fmt::Debug for Tls {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("Tls")
    }
}

/// Why TLS on a connection failed.
#[derive(Clone, Debug, PartialEq)]
pub enum TlsError {
    /// Native `blaze-tls` protocol, record, handshake, or X.509 error.
    Tls(blaze_tls::TlsError),
    /// Operating system CSPRNG failed to supply handshake entropy.
    RandomFailed,
    /// Wall clock was before the Unix epoch.
    ClockBeforeEpoch,
    /// Outgoing wire buffer refused to grow.
    OutOfMemory,
}

impl fmt::Display for TlsError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            TlsError::Tls(error) => fmt::Display::fmt(error, f),
            TlsError::RandomFailed => f.write_str("TLS: OS random generation failed"),
            TlsError::ClockBeforeEpoch => f.write_str("TLS: system clock before Unix epoch"),
            TlsError::OutOfMemory => f.write_str("TLS: output buffer allocation refused"),
        }
    }
}

impl core::error::Error for TlsError {}

impl From<blaze_tls::TlsError> for TlsError {
    fn from(error: blaze_tls::TlsError) -> TlsError {
        TlsError::Tls(error)
    }
}

/// Why a TLS session could not be started for a host.
pub(crate) enum TlsStart {
    /// The host is no name a certificate can be checked against.
    BadName,
    Failed(TlsError),
}

pub(crate) struct TlsSession<'a> {
    conn: TlsClientConnection,
    tls: Tls,
    incoming: RecordProgress,
    /// Application plaintext queued before the TLS 1.3 handshake completes (or when `out_wire`
    /// is temporarily full), encrypted and drained in [`Session::outgoing`].
    pending_send: Vec<u8, SharedAlloc<'a>>,
    pending_offset: usize,
}

// blaze-tls drains complete records but does not expose the length left in its
// wire buffer. Track only record boundaries, skipping the ciphertext in bulk.
#[derive(Default)]
struct RecordProgress {
    header: [u8; RECORD_HEADER_LEN],
    filled: usize,
    remaining: usize,
}

impl RecordProgress {
    fn accept(&mut self, mut bytes: &[u8]) {
        while !bytes.is_empty() {
            if self.remaining != 0 {
                let n = self.remaining.min(bytes.len());
                self.remaining -= n;
                bytes = &bytes[n..];
            } else {
                let n = (RECORD_HEADER_LEN - self.filled).min(bytes.len());
                self.header[self.filled..self.filled + n].copy_from_slice(&bytes[..n]);
                self.filled += n;
                bytes = &bytes[n..];
                if self.filled == RECORD_HEADER_LEN {
                    self.remaining = usize::from(u16::from_be_bytes([self.header[3], self.header[4]]));
                    self.filled = 0;
                }
            }
        }
    }
}

pub(crate) enum Session<'a> {
    Plain,
    Tls(Box<TlsSession<'a>, SharedAlloc<'a>>),
}

impl<'a> Session<'a> {
    /// Start a native TLS 1.3 session with `host` (DNS name or IP literal without brackets).
    pub(crate) fn tls(tls: &Tls, host: &str, alloc: SharedAlloc<'a>) -> Result<Session<'a>, TlsStart> {
        let name = ServerName::try_from_str(host).map_err(|_| TlsStart::BadName)?;
        let seed = crate::roots::os_handshake_seed()
            .map_err(|()| TlsStart::Failed(TlsError::RandomFailed))?;
        let now_unix_secs = crate::roots::wall_clock_unix_secs()
            .map_err(|()| TlsStart::Failed(TlsError::ClockBeforeEpoch))?;
        let conn = TlsClientConnection::new(
            &tls.0.client,
            name,
            ClientEntropy::from_seed(seed),
            now_unix_secs,
        )
        .map_err(|e| TlsStart::Failed(TlsError::Tls(e)))?;
        let session = Box::try_new_in(
            TlsSession {
                conn,
                tls: tls.clone(),
                incoming: RecordProgress::default(),
                pending_send: Vec::new_in(alloc),
                pending_offset: 0,
            },
            alloc,
        )
        .map_err(|_| TlsStart::Failed(TlsError::OutOfMemory))?;
        Ok(Session::Tls(session))
    }

    pub(crate) fn reusable(&self) -> bool {
        match self {
            Session::Plain => true,
            Session::Tls(s) => {
                !s.conn.is_handshaking()
                    && !s.conn.wants_write()
                    && s.pending_send.is_empty()
                    && s.conn.plaintext_bytes_available() == 0
                    && s.incoming.filled == 0
                    && s.incoming.remaining == 0
            }
        }
    }

    /// Whether its TLS handshake is still going: a failure now is the handshake's.
    pub(crate) fn handshaking(&self) -> bool {
        match self {
            Session::Plain => false,
            Session::Tls(s) => s.conn.is_handshaking(),
        }
    }

    /// Queue `plain` to send: for TLS, sealed once the handshake allows, as
    /// [`Session::outgoing`] hands it out.
    pub(crate) fn send<A: Allocator>(&mut self, plain: &[u8], out: &mut Vec<u8, A>) -> Result<(), TlsError> {
        match self {
            Session::Plain => {
                out.try_extend_from_slice(plain).map_err(|_| TlsError::OutOfMemory)?;
                Ok(())
            }
            Session::Tls(s) => {
                s.pending_send.try_extend_from_slice(plain).map_err(|_| TlsError::OutOfMemory)?;
                Ok(())
            }
        }
    }

    /// Drain queued TLS wire records (handshake flight and/or sealed application plaintext) into `out`.
    pub(crate) fn outgoing<A: Allocator>(&mut self, out: &mut Vec<u8, A>) -> Result<(), TlsError> {
        let Session::Tls(s) = self else { return Ok(()) };
        let TlsSession { conn, pending_send, pending_offset, .. } = &mut **s;

        loop {
            let pending = conn.pending_write_bytes();
            if !pending.is_empty() {
                out.try_extend_from_slice(pending).map_err(|_| TlsError::OutOfMemory)?;
                let n = pending.len();
                conn.consume_write_bytes(n);
            }
            if !conn.is_handshaking() && *pending_offset < pending_send.len() {
                let written = conn.write_plaintext(&pending_send[*pending_offset..])?;
                if written == 0 {
                    return Err(TlsError::Tls(blaze_tls::TlsError::BufferFull));
                }
                *pending_offset += written;
                if *pending_offset == pending_send.len() {
                    pending_send.clear();
                    *pending_offset = 0;
                }
                continue;
            }
            break;
        }
        Ok(())
    }

    /// Feed `bytes` received from the network, appending decrypted plaintext to `plain`.
    /// Returns whether the peer sent a clean `close_notify`.
    pub(crate) fn received<A: Allocator>(&mut self, bytes: &[u8], plain: &mut Vec<u8, A>) -> Result<bool, TlsError> {
        let s = match self {
            Session::Plain => {
                plain.try_extend_from_slice(bytes).map_err(|_| TlsError::OutOfMemory)?;
                return Ok(false);
            }
            Session::Tls(s) => s,
        };
        let TlsSession { conn, tls, incoming, .. } = &mut **s;
        let mut input = bytes;
        let mut closed = false;
        while !input.is_empty() {
            let taken = conn.read_tls(input)?;
            incoming.accept(&input[..taken]);
            input = &input[taken..];
            loop {
                let state = conn.process_new_packets(&tls.0.roots)?;
                // Check before exposing any coalesced plaintext or letting outgoing
                // release the queued request after Finished.
                if conn.is_handshaking() {
                    if state.peer_has_closed() {
                        return Err(blaze_tls::TlsError::ConnectionClosed.into());
                    }
                } else if matches!(conn.negotiated_alpn(), Some(proto) if proto != HTTP_11) {
                    return Err(blaze_tls::TlsError::Handshake(blaze_tls::HandshakeError::InvalidAlpn).into());
                }
                let ready = state.plaintext_bytes_to_read();
                if ready > 0 {
                    let at = plain.len();
                    let end = at.checked_add(ready).ok_or(TlsError::OutOfMemory)?;
                    plain.try_reserve(ready).map_err(|_| TlsError::OutOfMemory)?;
                    plain.resize(end, 0);
                    let got = conn.read_plaintext(&mut plain[at..]);
                    plain.truncate(at + got);
                }
                closed |= state.peer_has_closed();
                // Keep draining if more complete records remain in `in_wire` after freeing `in_plain`.
                if ready == 0 || closed {
                    break;
                }
            }
            if closed {
                // RFC 8446 §6.1 requires ignoring all data after close_notify.
                break;
            }
            if taken == 0 {
                // Should not happen because we drained `in_plain`, fail closed rather than spin.
                return Err(TlsError::Tls(blaze_tls::TlsError::BufferFull));
            }
        }
        Ok(closed)
    }
}
