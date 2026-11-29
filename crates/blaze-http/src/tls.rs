//! Third-party boundary: a connection's bytes as HTTP reads and writes them, as they are for
//! `http`, through rustls's own sans-IO connection for `https` (`read_tls`,
//! `process_new_packets`, `reader`, `writer`, `write_tls`, driven by hand). It names `std` by
//! path, and only here and in [`crate::roots`]: rustls's config is shared through std's `Arc`
//! ([`Tls`]) and its connection reads and writes through `std::io::{Read, Write}`. What came
//! from the network goes in, plaintext comes out; plaintext goes in, what to send comes out.
//! The cores reach rustls only through [`Session`], [`Tls`] and [`TlsError`].

#![blaze::sans_io]

use core::{alloc::Allocator, fmt};
use std::io::{Read as _, Write as _};

use blaze_own::{Box, SharedAlloc, Vec};
use rustls::{ClientConnection, pki_types::ServerName};

/// The TLS every `https` connection of a client makes: rustls's config (its roots, versions
/// and crypto), made by [`crate::roots`]. The one rustls type a caller holds.
#[derive(Clone)] // clone: a refcount
pub struct Tls(pub(crate) std::sync::Arc<rustls::ClientConfig>);

/// rustls's config says nothing a message needs, and its roots are many.
impl fmt::Debug for Tls {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("Tls")
    }
}

/// Why TLS on a connection failed: rustls's own error, or the kind of the IO error rustls's
/// reader or writer gave (its plaintext buffers, or the client's vector refusing to grow).
#[derive(Clone, Debug, PartialEq)]
pub enum TlsError {
    Rustls(rustls::Error),
    Io(std::io::ErrorKind),
}

impl fmt::Display for TlsError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            TlsError::Rustls(error) => fmt::Display::fmt(error, f),
            TlsError::Io(kind) => write!(f, "rustls's buffers: {kind}"),
        }
    }
}

impl core::error::Error for TlsError {}

impl From<rustls::Error> for TlsError {
    fn from(error: rustls::Error) -> TlsError {
        TlsError::Rustls(error)
    }
}

impl From<std::io::Error> for TlsError {
    fn from(error: std::io::Error) -> TlsError {
        TlsError::Io(error.kind())
    }
}

/// Why a TLS session could not be started for a host.
pub(crate) enum TlsStart {
    /// The host is no name a certificate can be checked against.
    BadName,
    Failed(TlsError),
}

pub(crate) enum Session<'a> {
    Plain,
    // Boxed: rustls's connection is large, and a plain one carries nothing.
    Tls(Box<ClientConnection, SharedAlloc<'a>>),
}

/// rustls's `write_tls` writes to a `std::io::Write`: this one appends to the client's vector,
/// a refusal to grow it an `OutOfMemory` (rustls hands it back, [`TlsError::Io`]).
struct Append<'v, A: Allocator>(&'v mut Vec<u8, A>);

impl<A: Allocator> std::io::Write for Append<'_, A> {
    fn write(&mut self, bytes: &[u8]) -> std::io::Result<usize> {
        match self.0.try_extend_from_slice(bytes) {
            Ok(()) => Ok(bytes.len()),
            Err(_) => Err(std::io::Error::from(std::io::ErrorKind::OutOfMemory)),
        }
    }

    fn flush(&mut self) -> std::io::Result<()> {
        Ok(())
    }
}

impl<'a> Session<'a> {
    /// TLS with the server `host` (a name, or an address without brackets), as `tls` says (its
    /// roots, its versions, no ALPN), its state in `alloc`. Its handshake starts as the
    /// connection's first bytes are sent.
    pub(crate) fn tls(tls: &Tls, host: &str, alloc: SharedAlloc<'a>) -> Result<Session<'a>, TlsStart> {
        // rustls's own copy of the name, in its heap (the third party's).
        let name = ServerName::try_from(host).map_err(|_| TlsStart::BadName)?.to_owned();
        let mut conn = ClientConnection::new(std::sync::Arc::clone(&tls.0), name)
            .map_err(|e| TlsStart::Failed(TlsError::Rustls(e)))?;
        // Plaintext given before the handshake ends waits in rustls; the client bounds what it
        // gives (one request's head and body), so rustls need not.
        conn.set_buffer_limit(None);
        Ok(Session::Tls(Box::new_in(conn, alloc)))
    }

    /// Whether its TLS handshake is still going: a failure now is the handshake's.
    pub(crate) fn handshaking(&self) -> bool {
        match self {
            Session::Plain => false,
            Session::Tls(conn) => conn.is_handshaking(),
        }
    }

    /// Takes `plain` to send: for TLS, sealed once the handshake allows, as
    /// [`Session::outgoing`] hands it out.
    pub(crate) fn send<A: Allocator>(&mut self, plain: &[u8], out: &mut Vec<u8, A>) -> Result<(), TlsError> {
        match self {
            Session::Plain => {
                out.extend_from_slice(plain);
                Ok(())
            }
            Session::Tls(conn) => Ok(conn.writer().write_all(plain)?),
        }
    }

    /// Adds what is to be sent on the network to `out`: TLS's records (the handshake's, then
    /// sealed plaintext). Plain bytes went to `out` as they were sent.
    pub(crate) fn outgoing<A: Allocator>(&mut self, out: &mut Vec<u8, A>) -> Result<(), TlsError> {
        let Session::Tls(conn) = self else { return Ok(()) };
        while conn.wants_write() {
            conn.write_tls(&mut Append(out))?;
        }
        Ok(())
    }

    /// Takes `bytes` received from the network, adding the plaintext they hold to `plain`:
    /// whether the peer said it is done sending (TLS's `close_notify`).
    pub(crate) fn received<A: Allocator>(&mut self, bytes: &[u8], plain: &mut Vec<u8, A>) -> Result<bool, TlsError> {
        let conn = match self {
            Session::Plain => {
                plain.extend_from_slice(bytes);
                return Ok(false);
            }
            Session::Tls(conn) => conn,
        };
        let mut input = bytes;
        let mut closed = false;
        while !input.is_empty() {
            conn.read_tls(&mut input)?;
            let state = conn.process_new_packets()?;
            let ready = state.plaintext_bytes_to_read();
            if ready > 0 {
                let at = plain.len();
                plain.resize(at + ready, 0);
                conn.reader().read_exact(&mut plain[at..])?;
            }
            closed |= state.peer_has_closed();
        }
        Ok(closed)
    }
}
