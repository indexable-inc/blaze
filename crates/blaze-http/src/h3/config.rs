//! Native TLS 1.3 and QUIC configuration for [`Endpoint`](super::Endpoint), powered directly by
//! `blaze-tls` and `blaze-quic` (zero third-party crates!).
//!
//! A client trusts a server one of two ways ([`Trust`]). Pinned, it checks a server's
//! certificate as a browser's `serverCertificateHashes` does (the WebTransport API, 7.2): the
//! SHA-256 of the end-entity certificate's DER is one of the pinned hashes, its key is ECDSA
//! P-256, its validity is at most 14 days, and now is inside it; no name and no chain are
//! checked, the hash is the trust. With roots, it checks the chain and the name against them, as
//! any HTTPS client does (a public origin's, the remote cache's).
//!
//! Every client resumes: its TLS session tickets are kept in [`Tickets`], in memory, and given
//! out as [`Ticket`]s for the driver to keep across processes; with one, a connection's first
//! requests go as 0-RTT early data (the [`super::request`] module says which may).

#![blaze::sans_io]

use core::{fmt, time::Duration};
use std::sync::{Arc as StdArc, OnceLock};

use blaze_own::{Arc, FixedVec, SharedAlloc, String, Vec};
use blaze_quic::{SessionTicket, TransportConfig};
use blaze_tls::{
    CertVerifier, MAX_SERIALIZED_TICKET_LEN, OwnedPublicKey, QuicTicketData, ServerName,
    TlsClientConfig, TlsServerConfig, X509Error, parse_certificate, verify_server_chain,
};

use super::{Error, Step};
use crate::Scratch;
use crate::roots::RootCertStore;

/// The ALPN of HTTP/3.
pub const ALPN: &[u8] = b"h3";
/// The longest validity `serverCertificateHashes` takes.
pub const MOST_VALID: Duration = Duration::from_secs(14 * 86_400);
/// The most tickets kept for one server.
pub const MOST_TICKETS_PER_SERVER: usize = 4;
/// The most servers tickets are kept for.
pub const MOST_TICKET_SERVERS: usize = 8;
/// The most certificate hashes a pinned client takes.
pub const MOST_PINS: usize = 16;

/// A certificate and its PKCS #8 private key, both DER.
#[derive(Clone)]
pub struct Identity {
    pub cert_der: std::vec::Vec<u8>,
    pub key_der: std::vec::Vec<u8>,
}

impl fmt::Debug for Identity {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Identity").field("cert_der", &self.cert_der.len()).finish_non_exhaustive()
    }
}

/// The transport's limits, the same for every connection of an endpoint.
#[derive(Clone, Copy, Debug)]
pub struct Transport {
    /// A connection with nothing received for this long is closed (QUIC's idle timeout; the
    /// peer's, if shorter, wins).
    pub idle: Duration,
    /// How often a quiet connection is pinged, so a live one never idles out.
    pub keep_alive: Option<Duration>,
}

impl Default for Transport {
    /// wtransport's defaults, which the explorer used: 30 s idle, a ping every 5 s.
    fn default() -> Transport {
        Transport { idle: Duration::from_secs(30), keep_alive: Some(Duration::from_secs(5)) }
    }
}

/// How an endpoint serves.
#[derive(Clone, Debug)]
pub struct ServerConfig {
    pub identity: Identity,
    pub transport: Transport,
    /// Whether requests that are not a WebTransport CONNECT are the asker's
    /// ([`super::Event::Request`], answered with [`super::Endpoint::respond`]); without it they
    /// are answered 400 or 501 by the core, as a WebTransport-only server does.
    pub requests: bool,
}

/// How a client trusts the servers it connects to.
#[derive(Clone, Debug)]
pub enum Trust {
    /// `serverCertificateHashes`: the SHA-256s of the server certificates it takes, at most
    /// [`MOST_PINS`].
    Pinned(FixedVec<[u8; 32], MOST_PINS>),
    /// Web PKI: the chain and the name, checked against these roots.
    Roots(StdArc<RootCertStore>),
}

/// How an endpoint connects.
#[derive(Clone, Debug)]
pub struct ClientConfig {
    pub trust: Trust,
    pub transport: Transport,
}

/// A TLS 1.3 session ticket, as bytes a driver keeps between processes: given out as
/// [`super::Event::Ticket`] when a server sends one, and taken back by
/// [`super::Endpoint::add_ticket`]. In the endpoint's allocator.
#[derive(Clone, PartialEq, Eq)]
pub struct Ticket<'a> {
    /// The server name it resumes with (the name the connection was made to).
    pub server_name: String<SharedAlloc<'a>>,
    /// When the server issued it, in Unix seconds.
    pub issued_unix_s: u64,
    /// How long after `issued_unix_s` the server takes it.
    pub lifetime_s: u32,
    /// Opaque resumption state including the PSK. Storage must protect both confidentiality
    /// and integrity. The context digest avoids accidental reuse across trust policies.
    pub bytes: Vec<u8, SharedAlloc<'a>>,
}

impl fmt::Debug for Ticket<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Ticket")
            .field("server_name", &self.server_name)
            .field("issued_unix_s", &self.issued_unix_s)
            .field("lifetime_s", &self.lifetime_s)
            .field("bytes_len", &self.bytes.len())
            .finish_non_exhaustive()
    }
}

/// One server's kept tickets.
struct Kept<'a> {
    server: Scratch<'a, u8>,
    values: FixedVec<SessionTicket<'a>, MOST_TICKETS_PER_SERVER>,
}

/// The client's TLS 1.3 tickets, by server name, held directly in the endpoint's allocator.
pub(crate) struct Tickets<'a> {
    by_server: FixedVec<Kept<'a>, MOST_TICKET_SERVERS>,
    trust: [u8; 32],
}

impl fmt::Debug for Tickets<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Tickets").field("servers", &self.by_server.len()).finish_non_exhaustive()
    }
}

/// Pushes `value` onto `into`, dropping the oldest entry when full.
fn push_evicting<T, const N: usize>(into: &mut FixedVec<T, N>, value: T) -> Option<&mut T> {
    if into.is_full() {
        into.first()?;
        into.remove_shift(0);
    }
    if into.push(value).is_err() {
        return None;
    }
    into.as_mut_slice().last_mut()
}

impl<'a> Tickets<'a> {
    fn new(trust: &Trust) -> Self {
        // A resumed handshake skips certificate verification. A change of trust
        // policy must force a fresh handshake before application data can flow.
        let mut hash = blaze_sha256::Sha256::new();
        match trust {
            Trust::Pinned(pins) => {
                hash.update(b"h3 pins");
                for pin in pins.iter() {
                    hash.update(pin);
                }
            }
            Trust::Roots(roots) => {
                hash.update(b"h3 roots");
                for root in roots.certificate_hashes() {
                    hash.update(root);
                }
            }
        }
        Self { by_server: FixedVec::new(), trust: hash.finish() }
    }

    fn context(&self, server_name: &str) -> [u8; 32] {
        blaze_sha256::Sha256::new().update(&self.trust).update(server_name.as_bytes()).finish()
    }

    fn keep(
        &mut self,
        server_name: &str,
        value: SessionTicket<'a>,
        alloc: SharedAlloc<'a>,
    ) -> Result<(), Error<'a>> {
        let at = self.by_server.iter().position(|it| it.server.as_slice() == server_name.as_bytes());
        let kept = match at {
            Some(at) => self.by_server.as_mut_slice().get_mut(at),
            None => {
                let server = Scratch::try_from_slice_in(server_name.as_bytes(), alloc)
                    .map_err(|why| config_error(alloc, format_args!("cannot keep ticket name: {why:?}")))?;
                push_evicting(&mut self.by_server, Kept { server, values: FixedVec::new() })
            }
        }.ok_or_else(|| config_error(alloc, format_args!("cannot store HTTP/3 ticket server")))?;
        push_evicting(&mut kept.values, value)
            .ok_or_else(|| config_error(alloc, format_args!("cannot store HTTP/3 ticket")))?;
        Ok(())
    }

    /// Keep a freshly received `QuicTicketData` from `server_name` and serialize it into a
    /// driver-facing [`Ticket`].
    pub(crate) fn record_fresh(
        &mut self,
        server_name: &str,
        value: SessionTicket<'a>,
        alloc: SharedAlloc<'a>,
    ) -> Result<Ticket<'a>, Error<'a>> {
        ServerName::try_from_str(server_name).map_err(|why|
            config_error(alloc, format_args!("invalid ticket server name: {why}")))?;
        let mut raw = [0u8; MAX_SERIALIZED_TICKET_LEN];
        let n = value.data().encode(&mut raw).ok_or_else(||
            config_error(alloc, format_args!("cannot encode HTTP/3 ticket")))?;
        let encoded = raw.get(..n).ok_or_else(||
            config_error(alloc, format_args!("invalid encoded ticket size {n}")))?;
        let context = self.context(server_name);
        let size = b"H3T1".len().checked_add(context.len()).and_then(|n| n.checked_add(encoded.len()))
            .ok_or_else(|| config_error(alloc, format_args!("HTTP/3 ticket size overflow")))?;
        let allocation = |why| config_error(alloc, format_args!("cannot serialize HTTP/3 ticket: {why:?}"));
        let mut bytes = Vec::try_with_capacity_in(size, alloc).map_err(allocation)?;
        bytes.try_extend_from_slice(b"H3T1").map_err(allocation)?;
        bytes.try_extend_from_slice(&context).map_err(allocation)?;
        bytes.try_extend_from_slice(encoded).map_err(allocation)?;
        let ticket = Ticket {
            server_name: String::try_from_str_in(server_name, alloc).map_err(allocation)?,
            issued_unix_s: value.data().issued_unix_s,
            lifetime_s: value.data().lifetime_s,
            bytes,
        };
        self.keep(server_name, value, alloc)?;
        Ok(ticket)
    }

    /// Decode a persisted [`Ticket`] and keep it for future connections to its server.
    pub(crate) fn add(&mut self, ticket: &Ticket<'_>, alloc: SharedAlloc<'a>) -> Result<(), Error<'a>> {
        if ServerName::try_from_str(ticket.server_name.as_str()).is_err() {
            return Err(config_error(
                alloc,
                format_args!(
                    "the ticket's {}-byte TLS server name is invalid",
                    ticket.server_name.len()
                ),
            ));
        }
        let bytes = ticket.bytes.as_slice();
        let (context, raw): (&[u8], &[u8]) = match bytes.strip_prefix(b"H3T1") {
            Some(rest) => {
                let (Some(context), Some(raw)) = (rest.get(..32), rest.get(32..)) else {
                    return Err(config_error(alloc, format_args!("truncated HTTP/3 ticket context")));
                };
                (context, raw)
            }
            None => (&[], bytes),
        };
        if raw.len() > MAX_SERIALIZED_TICKET_LEN {
            return Err(config_error(alloc, format_args!("oversized HTTP/3 ticket")));
        }
        let value = QuicTicketData::decode(raw).ok_or_else(|| {
            config_error(
                alloc,
                format_args!(
                    "the ticket kept for {} (issued at {} s) is not a valid blaze-tls QUIC ticket",
                    ticket.server_name, ticket.issued_unix_s
                ),
            )
        })?;
        if value.alpn() != ALPN
            || value.issued_unix_s != ticket.issued_unix_s
            || value.lifetime_s != ticket.lifetime_s
        {
            return Err(config_error(
                alloc,
                format_args!("ticket for {} has inconsistent times or a non-h3 ALPN", ticket.server_name),
            ));
        }
        // Legacy tickets have no context. Treat them and tickets for a
        // different server or policy as expired, even for a 0-RTT request.
        if context == self.context(ticket.server_name.as_str()).as_slice() {
            let boxed = SessionTicket::try_new(value, alloc).map_err(|why|
                config_error(alloc, format_args!("cannot allocate HTTP/3 ticket: {why:?}")))?;
            self.keep(ticket.server_name.as_str(), boxed, alloc)?;
        }
        Ok(())
    }

    /// Take the newest ticket for `server_name` (single-use per RFC 8446).
    pub(crate) fn take(&mut self, server_name: &str) -> Option<SessionTicket<'a>> {
        let at = self.by_server.iter().position(|it| it.server.as_slice() == server_name.as_bytes())?;
        let kept = self.by_server.as_mut_slice().get_mut(at)?;
        let value = kept.values.pop();
        if kept.values.is_empty() {
            self.by_server.remove_shift(at);
        }
        value
    }
}

/// A client's native `blaze-quic` config and its resumption ticket store.
pub(crate) struct Client<'a> {
    pub(crate) quic: blaze_quic::ClientConfig<'a>,
    pub(crate) tickets: Tickets<'a>,
    pinned: Option<PinCheck<'a>>,
}

pub(super) type PinCheck<'a> = Arc<PinnedVerifier, SharedAlloc<'a>>;

impl<'a> Client<'a> {
    /// TLS can only return X509Error. Give each pinned connection its own
    /// verifier so concurrent handshakes never share a refusal.
    pub(super) fn connection(&self) -> Result<(blaze_quic::ClientConfig<'a>, Option<PinCheck<'a>>), Error<'a>> {
        let mut config = self.quic.clone();
        let pinned = if let Some(template) = &self.pinned {
            let alloc = *Arc::allocator(template);
            let check = Arc::try_new_in(PinnedVerifier::new(&template.pins), alloc).map_err(|err|
                config_error(alloc, format_args!("cannot allocate connection verifier: {:?}", err.why)))?;
            config.verifier = check.clone();
            Some(check)
        } else {
            None
        };
        Ok((config, pinned))
    }
}

/// A config error, its words in `alloc`.
pub(super) fn config_error<'a>(alloc: SharedAlloc<'a>, why: fmt::Arguments<'_>) -> Error<'a> {
    super::endpoint::error(alloc, None, Step::Config, why)
}

/// `blaze-quic`'s transport config of `limits`.
fn transport<'a>(limits: &Transport, alloc: SharedAlloc<'a>) -> Result<TransportConfig, Error<'a>> {
    let mut transport = TransportConfig::default();
    transport.max_idle_timeout(Some(limits.idle)).map_err(|()| {
        config_error(alloc, format_args!("the idle timeout {:?} is past QUIC's", limits.idle))
    })?;
    transport.keep_alive_interval(limits.keep_alive);
    Ok(transport)
}

/// Native `blaze-tls` server config of `identity`: TLS 1.3, ALPN `h3`, validated cert/key pair,
/// and ephemeral random ticket key for 0-RTT resumption.
pub fn server_tls<'a>(
    identity: &Identity,
    alloc: SharedAlloc<'a>,
) -> Result<TlsServerConfig, Error<'a>> {
    let mut tls = TlsServerConfig::new(&identity.cert_der, &identity.key_der).map_err(|why| {
        config_error(alloc, format_args!("blaze-tls did not take the certificate and key: {why}"))
    })?;
    if !tls.alpn.push(ALPN) {
        return Err(config_error(alloc, format_args!("server TLS refused the h3 ALPN")));
    }
    let ticket_key = crate::roots::os_random::<32>().map_err(|why| {
        config_error(alloc, format_args!("OS random for server ticket key failed: {why}"))
    })?;
    tls.ticket_key = ticket_key;
    tls.accept_early_data = true;
    Ok(tls)
}

/// `blaze-quic` server config of `config`; a refusal is in `alloc`.
pub(crate) fn server<'a>(
    config: &ServerConfig,
    alloc: SharedAlloc<'a>,
) -> Result<blaze_quic::ServerConfig, Error<'a>> {
    let tls = server_tls(&config.identity, alloc)?;
    let tp = transport(&config.transport, alloc)?;
    Ok(blaze_quic::ServerConfig::new(tls, tp))
}

/// `blaze-quic` client config of `config` with its resumption ticket store.
pub(crate) fn client<'a>(
    config: &ClientConfig,
    alloc: SharedAlloc<'a>,
) -> Result<Client<'a>, Error<'a>> {
    let mut tls = TlsClientConfig::new();
    if !tls.alpn.push(ALPN) {
        return Err(config_error(alloc, format_args!("client TLS refused the h3 ALPN")));
    }
    let mut pinned = None;
    let verifier: Arc<dyn CertVerifier + Send + Sync, SharedAlloc<'a>> = match &config.trust {
        Trust::Pinned(pins) => {
            let template = Arc::try_new_in(PinnedVerifier::new(pins), alloc).map_err(|err|
                config_error(alloc, format_args!("cannot allocate pin verifier: {:?}", err.why)))?;
            pinned = Some(template.clone());
            template
        }
        Trust::Roots(roots) => {
            let verifier = Arc::try_new_in(RootsVerifier { roots: StdArc::clone(roots) }, alloc)
                .map_err(|err| config_error(alloc, format_args!("cannot allocate root verifier: {:?}", err.why)))?;
            verifier
        }
    };
    let tp = transport(&config.transport, alloc)?;
    let quic = blaze_quic::ClientConfig::new(tls, verifier, tp);
    Ok(Client { quic, tickets: Tickets::new(&config.trust), pinned })
}

/// `serverCertificateHashes` verifier implementing [`blaze_tls::CertVerifier`].
pub(super) struct PinnedVerifier {
    pins: FixedVec<[u8; 32], MOST_PINS>,
    refusal: OnceLock<PinRefused>,
}

impl PinnedVerifier {
    fn new(pins: &FixedVec<[u8; 32], MOST_PINS>) -> Self {
        Self { pins: pins.clone(), refusal: OnceLock::new() }
    }

    pub(super) fn refusal(&self) -> Option<&PinRefused> {
        self.refusal.get()
    }
}

impl CertVerifier for PinnedVerifier {
    fn verify_server_cert(
        &self,
        leaf_der: &[u8],
        _intermediate_ders: &[&[u8]],
        _server_name: &ServerName,
        now_unix_secs: u64,
    ) -> Result<OwnedPublicKey, X509Error> {
        if let Err(why) = check_pinned(leaf_der, &self.pins, now_unix_secs) {
            return Err(match *self.refusal.get_or_init(|| why) {
                PinRefused::NotPinned { .. } => X509Error::UnknownIssuer,
                PinRefused::NotDer(_) => X509Error::InvalidDerLength,
                PinRefused::NotP256 => X509Error::UnsupportedPublicKey,
                PinRefused::ValidTooLong { .. } => X509Error::InvalidValidityTime,
                PinRefused::NotValidNow { not_before_s, not_after_s, now_s } => {
                    if now_s < not_before_s {
                        X509Error::NotYetValid { now: now_s, not_before: not_before_s }
                    } else {
                        X509Error::Expired { now: now_s, not_after: not_after_s }
                    }
                }
            });
        }
        let parsed = parse_certificate(leaf_der)?;
        OwnedPublicKey::from_borrowed(parsed.public_key)
    }
}

/// WebPKI root-store verifier implementing [`blaze_tls::CertVerifier`].
struct RootsVerifier {
    roots: StdArc<RootCertStore>,
}

impl CertVerifier for RootsVerifier {
    fn verify_server_cert(
        &self,
        leaf_der: &[u8],
        intermediate_ders: &[&[u8]],
        server_name: &ServerName,
        now_unix_secs: u64,
    ) -> Result<OwnedPublicKey, X509Error> {
        verify_server_chain(leaf_der, intermediate_ders, self.roots.as_ref(), server_name, now_unix_secs)
    }
}

/// Why `serverCertificateHashes` refused a server's certificate ([`check_pinned`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PinRefused {
    /// The certificate's SHA-256 is not one of the `pins` pinned.
    NotPinned { sha256: [u8; 32], pins: usize },
    /// The certificate is not DER this client reads.
    NotDer(DerWhy),
    /// The certificate's key is not ECDSA P-256.
    NotP256,
    /// The certificate is valid for `valid_s` seconds, past [`MOST_VALID`].
    ValidTooLong { valid_s: u64 },
    /// Now (`now_s`) is outside the certificate's validity; all Unix seconds.
    NotValidNow { not_before_s: u64, not_after_s: u64, now_s: u64 },
}

impl fmt::Display for PinRefused {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            PinRefused::NotPinned { sha256, pins } => {
                write!(f, "the server's certificate (SHA-256 {}) is not one of the {pins} pinned", blaze_hex::Hex(&sha256))
            }
            PinRefused::NotDer(why) => {
                write!(f, "the server's certificate is not DER this client reads: {why}")
            }
            PinRefused::NotP256 => f.write_str(
                "the server's certificate's key is not ECDSA P-256, which serverCertificateHashes needs",
            ),
            PinRefused::ValidTooLong { valid_s } => write!(
                f,
                "the server's certificate is valid {valid_s} s, past the 14 days serverCertificateHashes takes"
            ),
            PinRefused::NotValidNow { not_before_s, not_after_s, now_s } => write!(
                f,
                "the server's certificate is valid from {not_before_s} to {not_after_s} (Unix seconds), and now is {now_s}"
            ),
        }
    }
}

impl core::error::Error for PinRefused {}

pub use der::{DerPart, DerWhy};

/// Whether `der` is a certificate `serverCertificateHashes` with `pins` takes at `now_s` (Unix
/// seconds), or why not.
pub fn check_pinned(der: &[u8], pins: &[[u8; 32]], now_s: u64) -> Result<(), PinRefused> {
    let sha256 = blaze_sha256::digest(der);
    if !pins.contains(&sha256) {
        return Err(PinRefused::NotPinned { sha256, pins: pins.len() });
    }
    let facts = der::read(der).map_err(PinRefused::NotDer)?;
    if !facts.p256 {
        return Err(PinRefused::NotP256);
    }
    let valid_s = facts.not_after_s.checked_sub(facts.not_before_s)
        .ok_or(PinRefused::NotDer(DerWhy::TimeRange))?;
    if valid_s > MOST_VALID.as_secs() {
        return Err(PinRefused::ValidTooLong { valid_s });
    }
    if !(facts.not_before_s..=facts.not_after_s).contains(&now_s) {
        return Err(PinRefused::NotValidNow {
            not_before_s: facts.not_before_s,
            not_after_s: facts.not_after_s,
            now_s,
        });
    }
    Ok(())
}

/// Just enough DER (X.690) to read a certificate's validity and its key's algorithm.
mod der {
    use core::fmt;

    /// What the pin check needs of a certificate.
    pub(super) struct Facts {
        pub(super) not_before_s: u64,
        pub(super) not_after_s: u64,
        pub(super) p256: bool,
    }

    /// The part of a certificate that is not the element it should be.
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub enum DerPart {
        Certificate,
        TbsCertificate,
        Validity,
        SubjectPublicKeyInfo,
        KeyAlgorithm,
        KeyAlgorithmOid,
    }

    /// Why a certificate's DER is not read.
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub enum DerWhy {
        /// An element is cut off before its tag or length.
        Cut,
        /// An element's length is long-form with no bytes, more than 4, or cut off.
        LengthForm,
        /// An element runs past its parent.
        PastParent,
        /// `part` has another tag than its own.
        NotA(DerPart),
        /// A validity time is cut off.
        TimeCut,
        /// A validity time has a non-digit.
        TimeNonDigit,
        /// A validity time is neither UTCTime nor GeneralizedTime.
        TimeKind,
        /// A validity time is not `YYMMDDHHMMSSZ` (or its four-digit-year form).
        TimeForm,
        /// A validity time's month, day, hour, minute or second is out of range.
        TimeRange,
        /// A validity time is before 1970.
        TimeBefore1970,
    }

    impl fmt::Display for DerPart {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            f.write_str(match self {
                DerPart::Certificate => "the certificate is not a SEQUENCE",
                DerPart::TbsCertificate => "the TBSCertificate is not a SEQUENCE",
                DerPart::Validity => "the validity is not a SEQUENCE",
                DerPart::SubjectPublicKeyInfo => "the subject's public key info is not a SEQUENCE",
                DerPart::KeyAlgorithm => "the key's algorithm is not a SEQUENCE",
                DerPart::KeyAlgorithmOid => "the key's algorithm is not an OID",
            })
        }
    }

    impl fmt::Display for DerWhy {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            match self {
                DerWhy::Cut => f.write_str("an element is cut off"),
                DerWhy::LengthForm => f.write_str("an element's length is not one this reader takes"),
                DerWhy::PastParent => f.write_str("an element runs past its parent"),
                DerWhy::NotA(part) => write!(f, "{part}"),
                DerWhy::TimeCut => f.write_str("a time is cut off"),
                DerWhy::TimeNonDigit => f.write_str("a time has a non-digit"),
                DerWhy::TimeKind => {
                    f.write_str("a validity time is neither UTCTime nor GeneralizedTime")
                }
                DerWhy::TimeForm => f.write_str("a validity time is not YYMMDDHHMMSSZ"),
                DerWhy::TimeRange => f.write_str("a validity time is out of range"),
                DerWhy::TimeBefore1970 => f.write_str("a validity time is before 1970"),
            }
        }
    }

    impl core::error::Error for DerWhy {}

    const SEQUENCE: u8 = 0x30;
    const OID: u8 = 0x06;
    const UTC_TIME: u8 = 0x17;
    const GENERALIZED_TIME: u8 = 0x18;
    const VERSION: u8 = 0xa0;
    /// id-ecPublicKey (1.2.840.10045.2.1) and prime256v1 (1.2.840.10045.3.1.7).
    const EC_PUBLIC_KEY: &[u8] = &[0x2a, 0x86, 0x48, 0xce, 0x3d, 0x02, 0x01];
    const P256: &[u8] = &[0x2a, 0x86, 0x48, 0xce, 0x3d, 0x03, 0x01, 0x07];

    /// The element at the start of `bytes`: its tag, its contents, and what follows it.
    fn element(bytes: &[u8]) -> Result<(u8, &[u8], &[u8]), DerWhy> {
        let (&tag, rest) = bytes.split_first().ok_or(DerWhy::Cut)?;
        let (&first, rest) = rest.split_first().ok_or(DerWhy::Cut)?;
        let (len, rest) = if first < 0x80 {
            (usize::from(first), rest)
        } else {
            let n = usize::from(first & 0x7f);
            if !(1..=4).contains(&n) {
                return Err(DerWhy::LengthForm);
            }
            let encoded = rest.get(..n).ok_or(DerWhy::LengthForm)?;
            let tail = rest.get(n..).ok_or(DerWhy::LengthForm)?;
            let lead = *encoded.first().ok_or(DerWhy::LengthForm)?;
            if lead == 0 || (n == 1 && lead < 128) {
                return Err(DerWhy::LengthForm);
            }
            let len = encoded.iter().try_fold(0usize, |acc, byte| {
                acc.checked_mul(256)?.checked_add(usize::from(*byte))
            }).ok_or(DerWhy::LengthForm)?;
            (len, tail)
        };
        let contents = rest.get(..len).ok_or(DerWhy::PastParent)?;
        let tail = rest.get(len..).ok_or(DerWhy::PastParent)?;
        Ok((tag, contents, tail))
    }

    fn expect(bytes: &[u8], tag: u8, part: DerPart) -> Result<(&[u8], &[u8]), DerWhy> {
        let (got, contents, rest) = element(bytes)?;
        if got != tag {
            return Err(DerWhy::NotA(part));
        }
        Ok((contents, rest))
    }

    pub(super) fn read(cert: &[u8]) -> Result<Facts, DerWhy> {
        let (cert, trailing) = expect(cert, SEQUENCE, DerPart::Certificate)?;
        if !trailing.is_empty() {
            return Err(DerWhy::NotA(DerPart::Certificate));
        }
        let (tbs, _) = expect(cert, SEQUENCE, DerPart::TbsCertificate)?;
        let mut rest = tbs;
        if rest.first() == Some(&VERSION) {
            rest = element(rest)?.2;
        }
        // The serial number, the signature's algorithm and the issuer.
        for _ in 0..3 {
            rest = element(rest)?.2;
        }
        let (validity, rest) = expect(rest, SEQUENCE, DerPart::Validity)?;
        let (before_tag, before, validity) = element(validity)?;
        let (after_tag, after, trailing) = element(validity)?;
        if !trailing.is_empty() {
            return Err(DerWhy::NotA(DerPart::Validity));
        }
        let not_before_s = time(before_tag, before)?;
        let not_after_s = time(after_tag, after)?;
        // The subject, then the subject's public key info.
        let rest = element(rest)?.2;
        let (spki, _) = expect(rest, SEQUENCE, DerPart::SubjectPublicKeyInfo)?;
        let (algorithm, _) = expect(spki, SEQUENCE, DerPart::KeyAlgorithm)?;
        let (oid, params) = expect(algorithm, OID, DerPart::KeyAlgorithmOid)?;
        let p256 = if oid == EC_PUBLIC_KEY {
            let (curve, trailing) = expect(params, OID, DerPart::KeyAlgorithmOid)?;
            curve == P256 && trailing.is_empty()
        } else {
            false
        };
        Ok(Facts { not_before_s, not_after_s, p256 })
    }

    /// A UTCTime or GeneralizedTime, `Z` only, as Unix seconds.
    fn time(tag: u8, text: &[u8]) -> Result<u64, DerWhy> {
        let digits = |part: &[u8]| -> Result<u64, DerWhy> {
            part.iter().try_fold(0u64, |acc, it| {
                let digit = it.checked_sub(b'0').filter(|d| *d < 10).ok_or(DerWhy::TimeNonDigit)?;
                acc.checked_mul(10)
                    .and_then(|n| n.checked_add(u64::from(digit)))
                    .ok_or(DerWhy::TimeRange)
            })
        };
        let width = match tag {
            UTC_TIME => 2,
            GENERALIZED_TIME => 4,
            _ => return Err(DerWhy::TimeKind),
        };
        let prefix = text.get(..width).ok_or(DerWhy::TimeCut)?;
        let rest = text.get(width..).ok_or(DerWhy::TimeCut)?;
        let year = digits(prefix)?;
        let year = if tag == UTC_TIME {
            year.checked_add(if year < 50 { 2000 } else { 1900 }).ok_or(DerWhy::TimeRange)?
        } else {
            year
        };
        if rest.len() != 11 || rest.last() != Some(&b'Z') {
            return Err(DerWhy::TimeForm);
        }
        let mut fields = rest.chunks_exact(2);
        let mut field = || digits(fields.next().ok_or(DerWhy::TimeCut)?);
        let (month, day) = (field()?, field()?);
        let (hour, minute, second) = (field()?, field()?, field()?);
        let leap = year % 4 == 0 && (year % 100 != 0 || year % 400 == 0);
        let days = match month {
            2 if leap => 29,
            2 => 28,
            4 | 6 | 9 | 11 => 30,
            1 | 3 | 5 | 7 | 8 | 10 | 12 => 31,
            _ => return Err(DerWhy::TimeRange),
        };
        if !(1..=days).contains(&day) || hour > 23 || minute > 59 || second > 59 {
            return Err(DerWhy::TimeRange);
        }
        if year < 1970 {
            return Err(DerWhy::TimeBefore1970);
        }
        days_from_civil(year, month, day)
            .and_then(|n| n.checked_mul(24)?.checked_add(hour))
            .and_then(|n| n.checked_mul(60)?.checked_add(minute))
            .and_then(|n| n.checked_mul(60)?.checked_add(second))
            .ok_or(DerWhy::TimeRange)
    }

    /// Days from 1970-01-01 to the date, for years from 1970 (Howard Hinnant's algorithm).
    fn days_from_civil(year: u64, month: u64, day: u64) -> Option<u64> {
        let y = if month <= 2 { year.checked_sub(1)? } else { year };
        let era = y.checked_div(400)?;
        let yoe = y % 400;
        let mp = month.checked_add(9)? % 12;
        let month_start = mp.checked_mul(153)?.checked_add(2)?.checked_div(5)?;
        let doy = month_start.checked_add(day)?.checked_sub(1)?;
        let doe = yoe.checked_mul(365)?
            .checked_add(yoe.checked_div(4)?)?
            .checked_sub(yoe.checked_div(100)?)?
            .checked_add(doy)?;
        era.checked_mul(146_097)?.checked_add(doe)?.checked_sub(719_468)
    }

    #[cfg(test)]
    mod tests {
        use super::{DerWhy, GENERALIZED_TIME, SEQUENCE, UTC_TIME, element, time};

        #[test]
        fn lengths_use_the_shortest_der_form() {
            assert_eq!(element(&[SEQUENCE, 0x81, 0]), Err(DerWhy::LengthForm));
            assert_eq!(element(&[SEQUENCE, 0x82, 0, 128]), Err(DerWhy::LengthForm));
        }

        #[test]
        fn times_read_as_unix_seconds() {
            assert_eq!(time(UTC_TIME, b"700101000000Z"), Ok(0));
            assert_eq!(time(UTC_TIME, b"261031180000Z"), Ok(1_793_469_600));
            assert_eq!(time(GENERALIZED_TIME, b"20261031180000Z"), Ok(1_793_469_600));
            assert_eq!(time(GENERALIZED_TIME, b"20000229000000Z"), Ok(951_782_400));
            assert_eq!(time(UTC_TIME, b"261031180000+0100"), Err(DerWhy::TimeForm));
            assert_eq!(time(UTC_TIME, b"261331180000Z"), Err(DerWhy::TimeRange));
            assert_eq!(time(UTC_TIME, b"260229000000Z"), Err(DerWhy::TimeRange));
            assert_eq!(time(UTC_TIME, b"260431000000Z"), Err(DerWhy::TimeRange));
            assert_eq!(time(GENERALIZED_TIME, b"21000229000000Z"), Err(DerWhy::TimeRange));
        }
    }
}
