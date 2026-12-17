//! Native sans-IO TLS 1.3 session bridge for `blaze-http` over `blaze-tls` (zero third-party
//! crates!).
//!
//! What came from the network goes in (`read_tls` + `process_new_packets`), plaintext comes out
//! (`read_plaintext`); plaintext goes in (`write_plaintext`), what to send comes out (`write_tls`).
//! The HTTP/1.1 core reaches TLS exclusively through [`Session`], [`Tls`], and [`TlsError`].

#![blaze::sans_io]

use core::fmt;

use blaze_own::{AllocFailure, DropWith, LinearGuard, SharedAlloc, cap};
use blaze_tls::{ClientEntropy, RECORD_HEADER_LEN, ServerName, TlsClientConfig, TlsClientConnection};

use crate::{Scratch, roots::RootCertStore};

pub(crate) const HTTP_11: &[u8] = b"http/1.1";
/// A request is queued in full, including its head, before the first write.
pub(crate) const MOST_REQUEST_BYTES: usize = 64 << 20;
/// One receive window plus a partial record carried from the previous read.
const MOST_PLAIN: usize = crate::WINDOW.saturating_add(blaze_tls::MAX_PLAINTEXT_LEN);

pub(crate) struct TlsInner {
    pub(crate) roots: RootCertStore,
    pub(crate) client: TlsClientConfig,
    pub(crate) alpn: Result<(), blaze_tls::HandshakeError>,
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
    RandomFailed(blaze_sys::Errno),
    /// Wall clock was before the Unix epoch.
    ClockBeforeEpoch(core::time::Duration),
    /// TLS session or buffer allocation failed.
    OutOfMemory(AllocFailure),
}

impl fmt::Display for TlsError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            TlsError::Tls(error) => fmt::Display::fmt(error, f),
            TlsError::RandomFailed(why) => write!(f, "TLS: OS random generation failed: {why}"),
            TlsError::ClockBeforeEpoch(by) => write!(f, "TLS: system clock before Unix epoch by {by:?}"),
            TlsError::OutOfMemory(why) => write!(f, "TLS: {why}"),
        }
    }
}

impl core::error::Error for TlsError {}

impl From<blaze_tls::TlsError> for TlsError {
    fn from(error: blaze_tls::TlsError) -> TlsError {
        TlsError::Tls(error)
    }
}

pub(crate) struct TlsSession<'a> {
    // The send queue can be replaced by a caller's buffer. Keep the box's own grant.
    grant: SharedAlloc<'a>,
    conn: TlsClientConnection,
    tls: Tls,
    incoming: RecordProgress,
    /// Application plaintext queued before the TLS 1.3 handshake completes (or when `out_wire`
    /// is temporarily full), encrypted and drained in [`Session::outgoing`].
    pending_send: Scratch<'a, u8>,
    pending_offset: usize,
}

// blaze-tls drains complete records but does not expose the length left in its
// wire buffer. Track only record boundaries, skipping the ciphertext in bulk.
#[derive(Default)]
struct RecordProgress {
    remaining: u16,
    filled: u8,
    /// Only the high length byte needs to survive a split header.
    length_hi: u8,
}

const _: () = assert!(RECORD_HEADER_LEN == 5);
#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<RecordProgress>() == 4);

impl RecordProgress {
    fn accept(&mut self, mut bytes: &[u8]) -> Result<(), blaze_tls::TlsError> {
        let full = blaze_tls::TlsError::BufferFull;
        while !bytes.is_empty() {
            if self.remaining != 0 {
                let left = usize::from(self.remaining);
                let n = left.min(bytes.len());
                let Ok(remaining) = u16::try_from(left.saturating_sub(n)) else { return Err(full) };
                self.remaining = remaining;
                bytes = bytes.get(n..).ok_or(full)?;
            } else {
                let (&byte, rest) = bytes.split_first().ok_or(full)?;
                self.filled = self.filled.checked_add(1).ok_or(full)?;
                bytes = rest;
                if self.filled == 4 {
                    self.length_hi = byte;
                } else if usize::from(self.filled) == RECORD_HEADER_LEN {
                    self.remaining = u16::from_be_bytes([self.length_hi, byte]);
                    self.filled = 0;
                }
            }
        }
        Ok(())
    }
}

#[test]
fn record_progress_handles_split_lengths_and_coalesced_headers() {
    let mut progress = RecordProgress::default();
    crate::must_ok(progress.accept(&[23, 3, 3, 1]), "split length");
    crate::must_ok(progress.accept(&[0, 42]), "first payload byte");
    assert_eq!((progress.filled, progress.remaining), (0, 255));
    crate::must_ok(progress.accept(&[0; 254]), "partial payload");
    crate::must_ok(progress.accept(&[0, 23, 3, 3, 0, 0]), "finish and read empty record");
    assert_eq!((progress.filled, progress.remaining), (0, 0));
}

pub(crate) enum Session<'a> {
    Plain,
    Tls(LinearGuard<cap::Box<TlsSession<'a>>, fn(cap::Box<TlsSession<'a>>)>),
}

impl<'a> Session<'a> {
    /// Start a native TLS 1.3 session with `host` (DNS name or IP literal without brackets).
    pub(crate) fn tls(tls: &Tls, host: &str, alloc: SharedAlloc<'a>) -> Result<Session<'a>, TlsError> {
        fn release(#[blaze::consumes] session: cap::Box<TlsSession<'_>>) {
            let local = session.grant.local();
            session.drop_with(local);
        }

        tls.0.alpn.map_err(blaze_tls::TlsError::Handshake)?;
        let name = ServerName::try_from_str(host)?;
        let seed = crate::roots::os_random::<64>().map_err(TlsError::RandomFailed)?;
        let now = crate::roots::wall_clock_unix_secs()
            .map_err(|why| TlsError::ClockBeforeEpoch(why.duration()))?;
        let conn = TlsClientConnection::new(&tls.0.client, name, ClientEntropy::from_seed(seed), now)?;
        let session = TlsSession {
            grant: alloc,
            conn,
            tls: tls.clone(),
            incoming: RecordProgress::default(),
            pending_send: Scratch::new(alloc),
            pending_offset: 0,
        };
        let session = with alloc = alloc.local() { cap::Box::try_new(session) }
            .map_err(|refused| TlsError::OutOfMemory(refused.why))?;
        Ok(Session::Tls(LinearGuard::new(session, release)))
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
    pub(crate) fn send(&mut self, plain: Scratch<'a, u8>, out: &mut Scratch<'a, u8>) -> Result<(), TlsError> {
        let queue = match self {
            Session::Plain => out,
            Session::Tls(s) => &mut s.pending_send,
        };
        if queue.len().saturating_add(plain.len()) > MOST_REQUEST_BYTES {
            return Err(blaze_tls::TlsError::BufferFull.into());
        }
        if queue.is_empty() {
            *queue = plain;
            return Ok(());
        }
        queue.try_extend_from_slice(plain.as_slice()).map_err(TlsError::OutOfMemory)
    }

    /// Drain queued TLS wire records (handshake flight and/or sealed application plaintext) into `out`.
    pub(crate) fn outgoing(&mut self, out: &mut Scratch<'_, u8>) -> Result<(), TlsError> {
        let Session::Tls(s) = self else { return Ok(()) };
        let TlsSession { conn, pending_send, pending_offset, .. } = &mut ***s;

        let full = blaze_tls::TlsError::BufferFull;
        loop {
            let pending = conn.pending_write_bytes();
            if !pending.is_empty() {
                // Completion::Sent resumes the drain on the next pump.
                if pending.len() > crate::WINDOW {
                    return Err(full.into());
                }
                if out.len().saturating_add(pending.len()) > crate::WINDOW {
                    break;
                }
                out.try_extend_from_slice(pending).map_err(TlsError::OutOfMemory)?;
                let n = pending.len();
                conn.consume_write_bytes(n);
            }
            if !conn.is_handshaking() && *pending_offset < pending_send.len() {
                let rest = pending_send.as_slice().get(*pending_offset..).ok_or(full)?;
                let written = conn.write_plaintext(rest)?;
                if written == 0 || written > rest.len() {
                    return Err(full.into());
                }
                *pending_offset = pending_offset.checked_add(written).ok_or(full)?;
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
    pub(crate) fn received(&mut self, bytes: &[u8], plain: &mut Scratch<'_, u8>) -> Result<bool, TlsError> {
        let full = blaze_tls::TlsError::BufferFull;
        let s = match self {
            Session::Plain => {
                if plain.len().saturating_add(bytes.len()) > MOST_PLAIN {
                    return Err(full.into());
                }
                plain.try_extend_from_slice(bytes).map_err(TlsError::OutOfMemory)?;
                return Ok(false);
            }
            Session::Tls(s) => s,
        };
        let TlsSession { conn, tls, incoming, .. } = &mut ***s;
        let mut input = bytes;
        let mut closed = false;
        while !input.is_empty() {
            let taken = conn.read_tls(input)?;
            incoming.accept(input.get(..taken).ok_or(full)?)?;
            input = input.get(taken..).ok_or(full)?;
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
                    let end = at.checked_add(ready).ok_or(full)?;
                    if end > MOST_PLAIN || ready > conn.plaintext_bytes_available() {
                        return Err(full.into());
                    }
                    plain.try_resize(end, 0).map_err(TlsError::OutOfMemory)?;
                    let got = conn.read_plaintext(plain.as_mut_slice().get_mut(at..end).ok_or(full)?);
                    if got != ready {
                        plain.truncate(at);
                        return Err(full.into());
                    }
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
