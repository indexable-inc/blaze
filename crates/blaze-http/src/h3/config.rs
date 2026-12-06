//! Third-party boundary: what an [`Endpoint`](super::Endpoint) is made with (the certificate it
//! serves, how it trusts a server as a client, the transport's limits) and the rustls and
//! quinn-proto configs made of them. std is named here by path where those crates force it and
//! nowhere else: their configs are held in std's `Arc`, a certificate and key are handed to
//! rustls as std vectors, and rustls's ticket store is a `'static` trait object (so it holds
//! fixed-size tables, no allocator of the endpoint's). Everything this module gives back to the
//! endpoint ([`Ticket`], [`Error`]) is in the endpoint's `SharedAlloc`.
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
// Third-party boundary: rustls and quinn-proto take and hold their configs in std's `Arc`.
use std::sync::Arc;

use blaze_core::lock::Lock;
use blaze_own::{FixedVec, SharedAlloc, String, Vec, format_in};
use quinn_proto::{
    IdleTimeout, TransportConfig,
    crypto::rustls::{QuicClientConfig, QuicServerConfig},
};
use rustls::{
    CertificateError, DigitallySignedStruct, NamedGroup, OtherError, RootCertStore,
    SignatureScheme,
    client::{
        ClientSessionStore, Resumption, Tls12ClientSessionValue, Tls13ClientSessionValue,
        danger::{HandshakeSignatureValid, ServerCertVerified, ServerCertVerifier},
    },
    crypto::{CryptoProvider, WebPkiSupportedAlgorithms},
    pki_types::{CertificateDer, PrivateKeyDer, PrivatePkcs8KeyDer, ServerName, UnixTime},
};

use super::{Error, Step};

/// The ALPN of HTTP/3.
pub const ALPN: &[u8] = b"h3";
/// The longest validity `serverCertificateHashes` takes.
pub const MOST_VALID: Duration = Duration::from_secs(14 * 86_400);
/// The most tickets kept for one server. rustls servers send two after each handshake, and one
/// is spent by each connection that resumes: four covers two connections opened at once with
/// one to spare, and the server sets how many it sends, so the store bounds it (rustls's
/// `ClientSessionStore` asks for a bound).
pub const MOST_TICKETS_PER_SERVER: usize = 4;
/// The most servers tickets are kept for. A process of blaze talks to one cache origin, and a
/// test to a few; past this, the server whose tickets were kept first loses them, so the store
/// stays bounded whatever the asker connects to.
pub const MOST_TICKET_SERVERS: usize = 8;
/// The most certificate hashes a pinned client takes. A server rotating its certificate is
/// pinned by two (the current and the next); the rest is room.
pub const MOST_PINS: usize = 16;
/// The most tickets held between two drains by the endpoint: what the store keeps in all.
const MOST_FRESH: usize = MOST_TICKETS_PER_SERVER * MOST_TICKET_SERVERS;

/// A certificate and its PKCS #8 private key, both DER.
#[derive(Clone)]
pub struct Identity {
    /// Third-party boundary: rustls takes the certificate as an owned std vector
    /// (`CertificateDer<'static>`).
    pub cert_der: std::vec::Vec<u8>,
    /// Third-party boundary: rustls takes the key as an owned std vector
    /// (`PrivatePkcs8KeyDer<'static>`).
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
    /// Web PKI: the chain and the name, checked against these roots. Third-party boundary:
    /// rustls takes its roots in std's `Arc`.
    Roots(Arc<RootCertStore>),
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
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Ticket<'a> {
    /// The server name it resumes with (the name the connection was made to).
    pub server_name: String<SharedAlloc<'a>>,
    /// When the server issued it, in Unix seconds (rustls's clock).
    pub issued_unix_s: u64,
    /// How long after `issued_unix_s` the server takes it.
    pub lifetime_s: u32,
    /// The ticket, its secret and the server's transport parameters, in the vendored rustls's
    /// layout (vendor/rustls/SOURCE.md). Secret: whoever has them can resume as this client.
    pub bytes: Vec<u8, SharedAlloc<'a>>,
}

/// The client's TLS 1.3 tickets, by server name: rustls's resumption store, and what the
/// endpoint drains to the driver.
///
/// The lock stays: rustls calls the store through `&self` from inside an
/// `Arc<dyn ClientSessionStore>` (`Send + Sync + 'static`), on whichever thread runs the
/// handshake, so its tables need interior mutability that is `Sync`. The same `'static` keeps
/// the endpoint's `SharedAlloc` out: the tables are fixed-size, bounded by
/// [`MOST_TICKET_SERVERS`] and [`MOST_TICKETS_PER_SERVER`], and allocate nothing of their own
/// (a ticket's bytes and a server name are rustls's).
pub(crate) struct Tickets {
    held: Lock<Held>,
}

struct Held {
    /// Each server's tickets, oldest first; the servers in the order they were first kept.
    by_server: FixedVec<Kept, MOST_TICKET_SERVERS>,
    /// Each server's key exchange group, as rustls hinted it.
    kx: FixedVec<(ServerName<'static>, NamedGroup), MOST_TICKET_SERVERS>,
    /// Tickets the servers sent since the endpoint last drained them, oldest first.
    fresh: FixedVec<Fresh, MOST_FRESH>,
}

/// One server's tickets.
struct Kept {
    server: ServerName<'static>,
    values: FixedVec<Tls13ClientSessionValue, MOST_TICKETS_PER_SERVER>,
}

/// A ticket a server sent, before the endpoint copies it into its allocator.
struct Fresh {
    server: ServerName<'static>,
    issued_unix_s: u64,
    lifetime_s: u32,
    /// Third-party boundary: rustls writes a ticket's bytes into a std vector.
    bytes: std::vec::Vec<u8>,
}

impl fmt::Debug for Tickets {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let held = self.held.lock();
        f.debug_struct("Tickets").field("servers", &held.by_server.len()).finish_non_exhaustive()
    }
}

/// Pushes `value` onto `into`, the oldest (first) one dropped when it is full: each table of the
/// store is bounded this way. Returns where `value` is.
fn push_evicting<T, const N: usize>(into: &mut FixedVec<T, N>, value: T) -> usize {
    if into.is_full() {
        into.remove_shift(0);
    }
    if into.push(value).is_err() {
        panic!("h3's ticket store: a table refused a push after its oldest entry was dropped");
    }
    into.len() - 1
}

impl Tickets {
    fn new() -> Tickets {
        Tickets {
            held: Lock::new(
                "h3.tickets",
                Held { by_server: FixedVec::new(), kx: FixedVec::new(), fresh: FixedVec::new() },
            ),
        }
    }

    /// Keeps `value` for `server`, in the bounds.
    fn keep(held: &mut Held, server: ServerName<'static>, value: Tls13ClientSessionValue) {
        let at = match held.by_server.iter().position(|it| it.server == server) {
            Some(at) => at,
            None => push_evicting(&mut held.by_server, Kept { server, values: FixedVec::new() }),
        };
        push_evicting(&mut held.by_server[at].values, value);
    }

    /// A ticket a driver kept, decoded under `tls` (the config every connection of this
    /// endpoint is made with, so rustls resumes with it); a refusal is in `alloc`.
    pub(crate) fn add<'a>(
        &self,
        tls: &rustls::ClientConfig,
        ticket: &Ticket<'_>,
        alloc: SharedAlloc<'a>,
    ) -> Result<(), Error<'a>> {
        let server = ServerName::try_from(ticket.server_name.as_str())
            .map_err(|why| {
                config_error(
                    alloc,
                    format_args!(
                        "the ticket kept for {} is not for a server name rustls takes: {why}",
                        ticket.server_name
                    ),
                )
            })?
            .to_owned();
        let value = tls.tls13_ticket_from_bytes(ticket.bytes.as_slice()).map_err(|why| {
            config_error(
                alloc,
                format_args!(
                    "the ticket kept for {} (issued at {} s) is not one this rustls reads: {why:?}",
                    ticket.server_name, ticket.issued_unix_s
                ),
            )
        })?;
        let mut held = self.held.lock();
        Tickets::keep(&mut held, server, value);
        Ok(())
    }

    /// The oldest ticket a server sent since the last call, copied into `alloc`.
    pub(crate) fn take_fresh<'a>(&self, alloc: SharedAlloc<'a>) -> Option<Ticket<'a>> {
        let fresh = {
            let mut held = self.held.lock();
            if held.fresh.is_empty() {
                return None;
            }
            held.fresh.remove_shift(0)
        };
        Some(Ticket {
            server_name: String::from_str_in(&fresh.server.to_str(), alloc),
            issued_unix_s: fresh.issued_unix_s,
            lifetime_s: fresh.lifetime_s,
            bytes: Vec::from_slice_in(&fresh.bytes, alloc),
        })
    }
}

impl ClientSessionStore for Tickets {
    fn set_kx_hint(&self, server_name: ServerName<'static>, group: NamedGroup) {
        let mut held = self.held.lock();
        match held.kx.iter_mut().find(|(name, _)| *name == server_name) {
            Some((_, kept)) => *kept = group,
            None => {
                push_evicting(&mut held.kx, (server_name, group));
            }
        }
    }

    fn kx_hint(&self, server_name: &ServerName<'_>) -> Option<NamedGroup> {
        let held = self.held.lock();
        held.kx.iter().find(|(name, _)| name == server_name).map(|&(_, group)| group)
    }

    // TLS 1.2 is never offered (every config here is TLS 1.3 only), so there is no TLS 1.2
    // session to keep, give or forget.
    fn set_tls12_session(&self, _: ServerName<'static>, _: Tls12ClientSessionValue) {}

    fn tls12_session(&self, _: &ServerName<'_>) -> Option<Tls12ClientSessionValue> {
        None
    }

    fn remove_tls12_session(&self, _: &ServerName<'static>) {}

    fn insert_tls13_ticket(&self, server_name: ServerName<'static>, value: Tls13ClientSessionValue) {
        let fresh = Fresh {
            server: server_name.clone(), // clone: rustls's name, kept twice (fresh and by server)
            issued_unix_s: value.issued().as_secs(),
            lifetime_s: value.lifetime_secs(),
            bytes: value.to_bytes(),
        };
        let mut held = self.held.lock();
        // The driver drains these after every call; a server that sends more between two calls
        // than the store keeps in all loses its oldest, as the store would.
        push_evicting(&mut held.fresh, fresh);
        Tickets::keep(&mut held, server_name, value);
    }

    fn take_tls13_ticket(&self, server_name: &ServerName<'static>) -> Option<Tls13ClientSessionValue> {
        let mut held = self.held.lock();
        // The newest: it has the most of its lifetime left. Each is given at most once, as
        // rustls's contract asks (a ticket used twice is a replay the server may refuse).
        let at = held.by_server.iter().position(|it| it.server == *server_name)?;
        let value = held.by_server[at].values.pop();
        if held.by_server[at].values.is_empty() {
            held.by_server.remove_shift(at);
        }
        value
    }
}

/// A client's configs: quinn-proto's, the rustls one inside it (tickets decode under it), and
/// its ticket store. Third-party boundary: each is held in std's `Arc`, as quinn-proto and
/// rustls take them.
pub(crate) struct Client {
    pub(crate) quic: quinn_proto::ClientConfig,
    pub(crate) tls: Arc<rustls::ClientConfig>,
    pub(crate) tickets: Arc<Tickets>,
}

/// A config error, its words in `alloc`.
fn config_error<'a>(alloc: SharedAlloc<'a>, why: fmt::Arguments<'_>) -> Error<'a> {
    Error { peer: None, step: Step::Config, why: format_in!(alloc, "{why}") }
}

/// `blaze-pqc`'s post-quantum hybrid provider; one per config, made as an endpoint starts or its
/// certificate rotates. Defaults to `X25519MLKEM768` + 256-bit TLS 1.3 cipher suites, advertising
/// Blaze's 4-family Quad-Hybrid (`0xFE01`) for Blaze servers. Third-party boundary: rustls takes
/// it in std's `Arc`.
fn provider() -> Arc<CryptoProvider> {
    Arc::new(rustls::crypto::blaze_pqc::default_provider())
}

fn server_provider() -> Arc<CryptoProvider> {
    // Prioritizes Blaze's 4-family Quad-Hybrid (`0xFE01`) for Blaze clients while serving
    // `X25519MLKEM768` to browsers and standard clients.
    Arc::new(rustls::crypto::blaze_pqc::default_server_provider())
}

/// quinn-proto's transport config of `limits`; one per config, in std's `Arc` as quinn-proto
/// takes it.
fn transport<'a>(limits: &Transport, alloc: SharedAlloc<'a>) -> Result<Arc<TransportConfig>, Error<'a>> {
    let mut transport = TransportConfig::default();
    let idle = IdleTimeout::try_from(limits.idle).map_err(|_| {
        config_error(alloc, format_args!("the idle timeout {:?} is past QUIC's", limits.idle))
    })?;
    transport.max_idle_timeout(Some(idle));
    transport.keep_alive_interval(limits.keep_alive);
    Ok(Arc::new(transport))
}

/// The rustls server config of `identity`: TLS 1.3, ALPN `h3`, no client certificates. Also
/// the check that rustls takes the certificate and key at all; a refusal is in `alloc`.
pub fn server_tls<'a>(identity: &Identity, alloc: SharedAlloc<'a>) -> Result<rustls::ServerConfig, Error<'a>> {
    let refused = |why: rustls::Error| {
        config_error(alloc, format_args!("rustls did not take the certificate and key: {why}"))
    };
    let mut tls = rustls::ServerConfig::builder_with_provider(server_provider())
        .with_protocol_versions(&[&rustls::version::TLS13])
        .map_err(refused)?
        .with_no_client_auth()
        .with_single_cert(
            // Third-party boundary: rustls owns its certificate chain and key as std vectors,
            // copied once per config.
            std::vec![CertificateDer::from(identity.cert_der.clone())],
            PrivateKeyDer::Pkcs8(PrivatePkcs8KeyDer::from(identity.key_der.clone())),
        )
        .map_err(refused)?;
    // Third-party boundary: rustls's ALPN list is std vectors.
    tls.alpn_protocols = std::vec![ALPN.to_vec()];
    // Honor server kx_group and cipher-suite priority so Blaze clients automatically upgrade
    // to the 4-family Quad-Hybrid (`0xFE01`) while standard browsers negotiate `X25519MLKEM768`.
    tls.ignore_client_order = true;
    Ok(tls)
}

/// quinn-proto's server config of `config`; a refusal is in `alloc`.
pub(crate) fn server<'a>(
    config: &ServerConfig,
    alloc: SharedAlloc<'a>,
) -> Result<Arc<quinn_proto::ServerConfig>, Error<'a>> {
    let mut tls = server_tls(&config.identity, alloc)?;
    // Early data is taken: QUIC allows only 0 or u32::MAX here (RFC 9001, 4.6.1), and
    // quinn-proto's conversion leaves it as given. rustls takes it only with its default,
    // stateful resumption (a ticket is a key into this config's session cache, so each is
    // taken once and a replayed first flight is refused by rustls).
    tls.max_early_data_size = u32::MAX;
    let quic = QuicServerConfig::try_from(tls).map_err(|why| {
        config_error(alloc, format_args!("quinn-proto did not take the TLS config: {why}"))
    })?;
    let mut server = quinn_proto::ServerConfig::with_crypto(Arc::new(quic));
    server.transport_config(transport(&config.transport, alloc)?);
    Ok(Arc::new(server))
}

/// quinn-proto's client config of `config`, with the rustls config inside it and its ticket
/// store: every connection made with it resumes from the store and offers early data. A
/// refusal is in `alloc`.
pub(crate) fn client<'a>(config: &ClientConfig, alloc: SharedAlloc<'a>) -> Result<Client, Error<'a>> {
    let provider = provider();
    let algorithms = provider.signature_verification_algorithms;
    let builder = rustls::ClientConfig::builder_with_provider(provider)
        .with_protocol_versions(&[&rustls::version::TLS13])
        .map_err(|why| config_error(alloc, format_args!("rustls refused TLS 1.3 with blaze-pqc: {why}")))?;
    let mut tls = match &config.trust {
        Trust::Pinned(pins) => builder
            .dangerous()
            .with_custom_certificate_verifier(Arc::new(Pinned { pins: pins.clone(), algorithms }))
            .with_no_client_auth(),
        Trust::Roots(roots) => builder.with_root_certificates(Arc::clone(roots)).with_no_client_auth(),
    };
    // Third-party boundary: rustls's ALPN list is std vectors.
    tls.alpn_protocols = std::vec![ALPN.to_vec()];
    let tickets = Arc::new(Tickets::new());
    tls.resumption = Resumption::store(Arc::clone(&tickets) as Arc<dyn ClientSessionStore>);
    tls.enable_early_data = true;
    let tls = Arc::new(tls);
    // From the Arc, so the config inside quinn-proto is this very one: a ticket decoded under
    // `tls` is `compatible_config` with the connections quinn-proto makes.
    let quic = QuicClientConfig::try_from(Arc::clone(&tls)).map_err(|why| {
        config_error(alloc, format_args!("quinn-proto did not take the TLS config: {why}"))
    })?;
    let mut client = quinn_proto::ClientConfig::new(Arc::new(quic));
    client.transport_config(transport(&config.transport, alloc)?);
    Ok(Client { quic: client, tls, tickets })
}

/// `serverCertificateHashes`' check, as rustls's verifier.
#[derive(Debug)]
struct Pinned {
    pins: FixedVec<[u8; 32], MOST_PINS>,
    algorithms: WebPkiSupportedAlgorithms,
}

impl ServerCertVerifier for Pinned {
    fn verify_server_cert(
        &self,
        end_entity: &CertificateDer<'_>,
        _intermediates: &[CertificateDer<'_>],
        _server_name: &ServerName<'_>,
        _ocsp_response: &[u8],
        now: UnixTime,
    ) -> Result<ServerCertVerified, rustls::Error> {
        // Third-party boundary: rustls carries a verifier's own error in std's `Arc`; it stays
        // typed there, and rustls sends the peer `bad_certificate`.
        check_pinned(end_entity.as_ref(), &self.pins, now.as_secs()).map_err(|why| {
            rustls::Error::InvalidCertificate(CertificateError::Other(OtherError(Arc::new(why))))
        })?;
        Ok(ServerCertVerified::assertion())
    }

    fn verify_tls12_signature(
        &self,
        message: &[u8],
        cert: &CertificateDer<'_>,
        dss: &DigitallySignedStruct,
    ) -> Result<HandshakeSignatureValid, rustls::Error> {
        rustls::crypto::verify_tls12_signature(message, cert, dss, &self.algorithms)
    }

    fn verify_tls13_signature(
        &self,
        message: &[u8],
        cert: &CertificateDer<'_>,
        dss: &DigitallySignedStruct,
    ) -> Result<HandshakeSignatureValid, rustls::Error> {
        rustls::crypto::verify_tls13_signature(message, cert, dss, &self.algorithms)
    }

    /// Third-party boundary: rustls's trait returns a std vector.
    fn supported_verify_schemes(&self) -> std::vec::Vec<SignatureScheme> {
        self.algorithms.supported_schemes()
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
    let valid_s = facts.not_after_s.saturating_sub(facts.not_before_s);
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
            if n == 0 || n > 4 || rest.len() < n {
                return Err(DerWhy::LengthForm);
            }
            (rest[..n].iter().fold(0usize, |acc, it| (acc << 8) | usize::from(*it)), &rest[n..])
        };
        if rest.len() < len {
            return Err(DerWhy::PastParent);
        }
        Ok((tag, &rest[..len], &rest[len..]))
    }

    fn expect(bytes: &[u8], tag: u8, part: DerPart) -> Result<(&[u8], &[u8]), DerWhy> {
        let (got, contents, rest) = element(bytes)?;
        if got != tag {
            return Err(DerWhy::NotA(part));
        }
        Ok((contents, rest))
    }

    pub(super) fn read(cert: &[u8]) -> Result<Facts, DerWhy> {
        let (cert, _) = expect(cert, SEQUENCE, DerPart::Certificate)?;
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
        let (after_tag, after, _) = element(validity)?;
        let not_before_s = time(before_tag, before)?;
        let not_after_s = time(after_tag, after)?;
        // The subject, then the subject's public key info.
        let rest = element(rest)?.2;
        let (spki, _) = expect(rest, SEQUENCE, DerPart::SubjectPublicKeyInfo)?;
        let (algorithm, _) = expect(spki, SEQUENCE, DerPart::KeyAlgorithm)?;
        let (oid, params) = expect(algorithm, OID, DerPart::KeyAlgorithmOid)?;
        let p256 =
            oid == EC_PUBLIC_KEY && matches!(element(params), Ok((OID, curve, _)) if curve == P256);
        Ok(Facts { not_before_s, not_after_s, p256 })
    }

    /// A UTCTime or GeneralizedTime, `Z` only, as Unix seconds.
    fn time(tag: u8, text: &[u8]) -> Result<u64, DerWhy> {
        let digits = |range: core::ops::Range<usize>| -> Result<u64, DerWhy> {
            let part = text.get(range).ok_or(DerWhy::TimeCut)?;
            part.iter().try_fold(0u64, |acc, it| {
                if it.is_ascii_digit() {
                    Ok(acc * 10 + u64::from(it - b'0'))
                } else {
                    Err(DerWhy::TimeNonDigit)
                }
            })
        };
        let (year, at) = match tag {
            UTC_TIME => {
                let yy = digits(0..2)?;
                (if yy < 50 { 2000 + yy } else { 1900 + yy }, 2)
            }
            GENERALIZED_TIME => (digits(0..4)?, 4),
            _ => return Err(DerWhy::TimeKind),
        };
        if text.len() != at + 11 || text[at + 10] != b'Z' {
            return Err(DerWhy::TimeForm);
        }
        let (month, day) = (digits(at..at + 2)?, digits(at + 2..at + 4)?);
        let (hour, minute, second) =
            (digits(at + 4..at + 6)?, digits(at + 6..at + 8)?, digits(at + 8..at + 10)?);
        if !(1..=12).contains(&month)
            || !(1..=31).contains(&day)
            || hour > 23
            || minute > 59
            || second > 60
        {
            return Err(DerWhy::TimeRange);
        }
        if year < 1970 {
            return Err(DerWhy::TimeBefore1970);
        }
        Ok(days_from_civil(year, month, day) * 86_400 + hour * 3600 + minute * 60 + second)
    }

    /// Days from 1970-01-01 to the date, for years from 1970 (Howard Hinnant's algorithm).
    fn days_from_civil(year: u64, month: u64, day: u64) -> u64 {
        let y = if month <= 2 { year - 1 } else { year };
        let era = y / 400;
        let yoe = y - era * 400;
        let mp = (month + 9) % 12;
        let doy = (153 * mp + 2) / 5 + day - 1;
        let doe = yoe * 365 + yoe / 4 - yoe / 100 + doy;
        era * 146_097 + doe - 719_468
    }

    #[cfg(test)]
    mod tests {
        use super::*;

        #[test]
        fn times_read_as_unix_seconds() {
            assert_eq!(time(UTC_TIME, b"700101000000Z"), Ok(0));
            assert_eq!(time(UTC_TIME, b"261031180000Z"), Ok(1_793_469_600));
            assert_eq!(time(GENERALIZED_TIME, b"20261031180000Z"), Ok(1_793_469_600));
            assert_eq!(time(GENERALIZED_TIME, b"20000229000000Z"), Ok(951_782_400));
            assert_eq!(time(UTC_TIME, b"261031180000+0100"), Err(DerWhy::TimeForm));
            assert_eq!(time(UTC_TIME, b"261331180000Z"), Err(DerWhy::TimeRange));
        }
    }
}
