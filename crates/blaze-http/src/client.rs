//! [`Client`]: the HTTP/1.1 client as a synchronous state machine on an injected clock. It owns
//! no socket, runtime, thread or timer: a driver opens connections and moves bytes as [`Io`]
//! asks, tells it how each went ([`Completion`], and the bytes received through
//! [`Client::received`]) and what time it is ([`Client::advance_clock`]), and hands its
//! [`Event`]s to the askers. The driver contract is in the crate's documentation.
//!
//! One request ([`Request`]) is one exchange: a connection to its origin (taken idle from the
//! pool, else a new one, with TLS for `https`), its head and body written, the answer's head
//! parsed, a redirect followed on another exchange of the same request (its connection reading
//! the redirect's body to its end in the background, to be kept), the final answer's body read
//! as its head frames it, decoded from gzip where the request asked for gzip, and held to the
//! request's bound. Then the connection goes back to the pool if it can take another request.
//!
//! Every wait is a deadline: the answer's head within the timeout of its exchange starting
//! (the connect, TLS and the head as one wait, as before), then each piece of the body within
//! the timeout of the last (not counting time the asker holds the body back), a redirect's
//! body within the timeout, and an idle connection within the pool's idle expiry.
//!
//! A connection goes through the proxy its [`Config::proxies`] names for its origin, if one
//! does ([`crate::proxy`]): an `https` origin, or any origin through SOCKS, through a tunnel
//! opened first ([`Handshake`]: the driver connects to the proxy, or resolves the origin's name
//! first for `socks4://` and `socks5://`), its TLS spoken inside the tunnel to the origin; an
//! `http` origin through an HTTP proxy by sending the proxy each request in absolute form. Its
//! pool key is still the origin: every connection to one origin goes the same way.
//!
//! # The one retry
//!
//! A request sent on a connection taken from the pool, which closes before any byte of its
//! answer comes (the server closed it as it was taken), is sent once more on a new connection
//! when its method is idempotent (RFC 9110 section 9.2.2), as hyper-util retried a request its
//! pooled connection had closed under. It is counted ([`Client::retries`]). Every other failure
//! is the request's. Why a request that is not idempotent is never sent twice: the only call of
//! `start` that skips the pool (`fresh`) is the one in `conn_failed`, behind a test whose first
//! term is [`Method::idempotent`]; every other call of `start` (a new request, a redirect) finds
//! `fresh` false, which `start` itself resets.
//!
//! # Memory
//!
//! [`Config::alloc`] backs the client's tables, queues, connection buffers, TLS sessions,
//! requests and events. URLs and shared TLS configuration use the global heap.

#![blaze::sans_io]
#![deny(blaze::sans_io_core)]

use core::{fmt, time::Duration};
// Spelled whole: the address type only, no IO; the `sans-io-core` lint reads a grouped `net::`
// as a bare (std's) head.
use core::net::IpAddr;

use blaze_h1::{HeaderFault, Limits, Out, Range};
use blaze_own::{Alloc, AllocFailure, BTreeMap, DropWith, SharedAlloc, String, Vec, cap, replace_linear};
use blaze_url::{Url, UrlWhy};

use crate::{
    Method, Scratch,
    gzip::Gunzip,
    pool::{Origin, Pool},
    proxy::{Handshake, Proxies, ProxyKind, TunnelWhy},
    tls::{Session, Tls, TlsError},
};

/// What an answer may hold as blaze-h1 reads it: a head of at most 64 KiB and 100 headers
/// (hyper's), a body of any length (the client holds it to the request's bound itself, as sent
/// and once decoded, [`Kind::TooBig`]).
pub(crate) const ANSWER: Limits = Limits { most_head: 64 << 10, most_headers: 100, most_body: u64::MAX, ..Limits::SHIPPED };

/// An answer read by blaze-h1, its buffers in the client's allocator.
type Answer<'a> = blaze_h1::Response<SharedAlloc<'a>>;

/// How many redirects one request follows.
pub const REDIRECTS: usize = 10;
/// How long an idle connection is kept for another request: hyper-util's default.
pub const IDLE_FOR: Duration = Duration::from_secs(90);
/// The most idle connections the pool keeps.
pub const IDLE_MOST: usize = 64;
/// How many bytes of a body the client reads ahead of its asker ([`Client::consumed`]): past
/// it, it asks the connection for no more until the asker catches up.
pub const WINDOW: usize = 256 << 10;
/// The most bytes of a redirect's body read to keep its connection; past it the connection
/// closes.
const DRAIN_MOST: u64 = 64 << 10;
// Stop admitting work while the driver is behind. Existing exchanges can still
// publish their terminal events and close their connections.
const MAX_ACTIVE: usize = crate::mailbox::INBOX_LIMIT;
const MAX_PENDING: usize = 64 << 10;
const MAX_HEAD: usize = 64 << 10;

/// A request, named by its driver: unique among the requests in flight.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct RequestId(pub u64);

/// A connection, named by the client: never reused.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ConnId(pub u64);

/// What every request of a [`Client`] shares.
#[derive(Clone, Debug)]
pub struct Config<'a> {
    /// HTTPS over TCP offers `http/1.1` and accepts that selection or omitted ALPN.
    /// Any other selection fails. QUIC requires ALPN and reports `0x0178` if no
    /// protocol is negotiated (RFC 9001 §8.1).
    pub tls: Tls,
    pub user_agent: &'a str,
    /// How long a connection or a transfer may go without a byte, cargo's `http.timeout`.
    pub timeout: Duration,
    /// How many redirects one request follows, capped at [`REDIRECTS`].
    pub redirects: usize,
    /// How long an idle connection is kept.
    pub idle_for: Duration,
    /// The most idle connections kept.
    pub idle_most: usize,
    /// The proxies connections go through, by their origin ([`crate::proxy_env::from_env`]
    /// reads the process's).
    pub proxies: Proxies<'a>,
    /// Where everything the client keeps and hands out is (the module's documentation): a
    /// `SharedAlloc`, as the client moves to its driver's thread.
    pub alloc: SharedAlloc<'a>,
}

/// A [`Config`]'s choices; [`Config::new`] fills in the tunables.
pub struct ConfigOpts<'a> {
    pub tls: Tls,
    pub user_agent: &'a str,
    pub timeout: Duration,
    pub alloc: SharedAlloc<'a>,
}

impl<'a> Config<'a> {
    /// `opts`, with [`REDIRECTS`], [`IDLE_FOR`], [`IDLE_MOST`] and no proxy.
    pub fn new(opts: ConfigOpts<'a>) -> Config<'a> {
        let ConfigOpts { tls, user_agent, timeout, alloc } = opts;
        Config {
            tls,
            user_agent,
            timeout,
            redirects: REDIRECTS,
            idle_for: IDLE_FOR,
            idle_most: IDLE_MOST,
            proxies: Proxies::none(alloc),
            alloc,
        }
    }
}

/// A request and its redirects. Credentials stay on the original origin. A 303, or a
/// 301/302 after POST, retrieves the new resource without replaying the request body.
#[derive(Clone)]
pub struct Request<'a> {
    pub method: Method,
    /// An `http` or `https` URL as blaze-url takes it: ASCII, no user part, no backslash.
    pub url: String<SharedAlloc<'a>>,
    /// The bytes asked for (`Range: bytes=first-last`), or all of them.
    pub range: Option<Range>,
    /// Sent after the client's `Host`, `Range`, `user-agent` and `accept-encoding`. `Host`,
    /// `Range`, `Content-Length`, `Transfer-Encoding` and `Connection` are the client's, and a
    /// request naming one is refused ([`Kind::Header`]).
    pub headers: Vec<(String<SharedAlloc<'a>>, String<SharedAlloc<'a>>), SharedAlloc<'a>>,
    pub body: Vec<u8, SharedAlloc<'a>>,
    /// Whether gzip is asked for (`Accept-Encoding: gzip`) and a gzip body decoded. Without it
    /// a body comes as it was sent, whatever its `Content-Encoding`. Automatic decoding
    /// limits output to 256 MiB and to 256 times the input size plus 4096 bytes.
    pub gzip: bool,
    /// The most bytes its body may be, as sent and once decoded, in addition to the
    /// automatic gzip limits. Reading past this bound fails with [`Kind::TooBig`].
    pub most: u64,
    /// Require HTTPS even for the initial request. Redirects never downgrade HTTPS.
    pub https_only: bool,
}

fn sensitive(name: &str) -> bool {
    name.eq_ignore_ascii_case("authorization")
        || name.eq_ignore_ascii_case("proxy-authorization")
        || name.eq_ignore_ascii_case("cookie")
        || name.eq_ignore_ascii_case("cookie2")
}

impl fmt::Debug for Request<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Request")
            .field("method", &self.method)
            .field("range", &self.range)
            .field("header_count", &self.headers.len())
            .field("body_len", &self.body.len())
            .field("gzip", &self.gzip)
            .field("most", &self.most)
            .field("https_only", &self.https_only)
            .finish()
    }
}

impl<'a> Request<'a> {
    /// A `GET` of `url`, gzip asked for, with only the automatic gzip limits.
    /// Its copy of `url` is in `alloc` (the
    /// client's), its headers and body empty (nothing allocated).
    pub fn get(url: &str, alloc: SharedAlloc<'a>) -> Request<'a> {
        Request {
            method: Method::Get,
            url: String::from_str_in(url, alloc),
            range: None,
            headers: Vec::new_in(alloc),
            body: Vec::new_in(alloc),
            gzip: true,
            most: u64::MAX,
            https_only: false,
        }
    }
}

/// IO the client asks its driver for.
#[derive(Clone, PartialEq, Eq)]
pub enum Io<'a> {
    /// A TCP connection to `host` (a name to resolve, or an IP address without brackets) at
    /// `port`: [`Completion::Connected`] or [`Completion::ConnectFailed`].
    Connect { conn: ConnId, host: String<SharedAlloc<'a>>, port: u16 },
    /// The addresses `host` (a name) resolves to, for a proxy that is given the origin by its
    /// address (`socks4://`, `socks5://`): [`Completion::Resolved`] or
    /// [`Completion::ResolveFailed`]. `conn` is the connection that will need them; its
    /// connect is asked after.
    Resolve { conn: ConnId, host: String<SharedAlloc<'a>> },
    /// All of `bytes` written to `conn`: [`Completion::Sent`] or [`Completion::Broken`].
    Send { conn: ConnId, bytes: Scratch<'a, u8> },
    /// The next bytes `conn`'s peer sends: [`Client::received`] or [`Completion::Broken`].
    Recv { conn: ConnId },
    /// `conn` dropped, what is in flight on it abandoned; no completion.
    Close { conn: ConnId },
}

impl fmt::Debug for Io<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Connect { conn, host, port } => f.debug_struct("Connect")
                .field("conn", conn).field("host", host).field("port", port).finish(),
            Self::Resolve { conn, host } => f.debug_struct("Resolve")
                .field("conn", conn).field("host", host).finish(),
            // A send may carry plaintext proxy credentials, headers or a request body.
            Self::Send { conn, bytes } => f.debug_struct("Send")
                .field("conn", conn).field("len", &bytes.len()).finish(),
            Self::Recv { conn } => f.debug_struct("Recv").field("conn", conn).finish(),
            Self::Close { conn } => f.debug_struct("Close").field("conn", conn).finish(),
        }
    }
}

/// How an [`Io`] went (the bytes of an [`Io::Recv`] go in borrowed, [`Client::received`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Completion<'a> {
    Connected {
        conn: ConnId,
    },
    /// `why` as the system said it.
    ConnectFailed {
        conn: ConnId,
        why: String<SharedAlloc<'a>>,
    },
    Sent {
        conn: ConnId,
    },
    /// What the name of an [`Io::Resolve`] resolves to, in the order the system gave them.
    Resolved {
        conn: ConnId,
        addresses: Scratch<'a, IpAddr>,
    },
    /// `why` as the system said it.
    ResolveFailed {
        conn: ConnId,
        why: String<SharedAlloc<'a>>,
    },
    /// A send or receive on `conn` failed: `why` as the system said it.
    Broken {
        conn: ConnId,
        why: String<SharedAlloc<'a>>,
    },
}

/// What the client tells a request's asker.
#[derive(Clone, PartialEq)]
pub enum Event<'a> {
    /// The final answer's head: `url` is the address that answered, after redirects; header
    /// names are in lower case.
    Head {
        request: RequestId,
        url: String<SharedAlloc<'a>>,
        status: u16,
        headers: Vec<(String<SharedAlloc<'a>>, String<SharedAlloc<'a>>), SharedAlloc<'a>>,
    },
    /// The body's next piece, decoded. The asker says it took it with [`Client::consumed`].
    Body {
        request: RequestId,
        bytes: Vec<u8, SharedAlloc<'a>>,
    },
    Done {
        request: RequestId,
    },
    Failed {
        request: RequestId,
        error: Error<'a>,
    },
}

impl fmt::Debug for Event<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Head { request, status, .. } => f.debug_struct("Head")
                .field("request", request).field("status", status).finish_non_exhaustive(),
            Self::Body { request, bytes } => f.debug_struct("Body")
                .field("request", request).field("len", &bytes.len()).finish(),
            Self::Done { request } => f.debug_struct("Done").field("request", request).finish(),
            Self::Failed { request, error } => f.debug_struct("Failed")
                .field("request", request).field("error", error).finish(),
        }
    }
}

impl Event<'_> {
    pub fn request(&self) -> RequestId {
        match self {
            Event::Head { request, .. }
            | Event::Body { request, .. }
            | Event::Done { request }
            | Event::Failed { request, .. } => *request,
        }
    }

    /// Whether it is the request's last: `Done` or `Failed`.
    pub fn ends(&self) -> bool {
        matches!(self, Event::Done { .. } | Event::Failed { .. })
    }
}

/// How many requests the client sent a second time (the module's "The one retry"): the
/// driver reads it after each step.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Retries {
    /// Idempotent requests sent once more on a new connection, their pooled one having closed
    /// before any byte of the answer came.
    pub idempotent: u64,
}

/// Why a request failed: `url` is the address it was asking then (the given one, or where a
/// redirect led), as given, credentials and all, so it is never part of the message; the asker
/// names it, redacted as it redacts.
#[derive(Clone, PartialEq)]
pub struct Error<'a> {
    pub url: String<SharedAlloc<'a>>,
    pub kind: Kind<'a>,
}

/// What went wrong. Only [`Kind::transient`] ones are worth asking again.
#[derive(Clone, PartialEq)]
pub enum Kind<'a> {
    /// Not an address this client asks: why.
    Url(UrlRefused<'a>),
    /// A header it can't send: why.
    Header(HeaderRefused<'a>),
    /// Not `https://`, and the request is over HTTPS only.
    NotHttps,
    /// A redirect to `to` would leave HTTPS.
    Downgraded { to: String<SharedAlloc<'a>> },
    /// More than `most` redirects.
    Redirects { most: usize },
    /// A redirect (`status`) with no `Location`.
    RedirectsNowhere { status: u16 },
    /// A body past `most`: as its `Content-Length` says (`said`), or as read (`decoded`: once
    /// its gzip was decoded), where reading stopped.
    TooBig { most: u64, said: Option<u64>, decoded: bool },
    /// No answer's head within `after` of asking `host:port`.
    NoAnswer { after: Duration, host: String<SharedAlloc<'a>>, port: u16 },
    /// No byte of the body within `after` of the last.
    Stalled { after: Duration, host: String<SharedAlloc<'a>>, port: u16 },
    /// `step` with `host:port` failed: `why`.
    Io { step: Step, host: String<SharedAlloc<'a>>, port: u16, why: IoWhy<'a> },
    /// A body its head says is gzip, which is not.
    Gzip(blaze_deflate::Error),
    /// Its [`RequestId`] is another request's, still in flight: the driver's mistake.
    InUse,
}

/// Why an address is not one this client asks.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum UrlRefused<'a> {
    /// blaze-url refused it: why (never quoting it).
    Parse(UrlWhy),
    /// A redirect's `Location` led to what blaze-url refused: why.
    Redirect(UrlWhy),
    /// A redirect to a relative path, which is not followed.
    RelativeRedirect,
    /// Its scheme, which is neither http nor https.
    Scheme(String<SharedAlloc<'a>>),
    /// It names no host.
    NoHost,
    /// Its path or query has a byte past ASCII.
    NotAscii,
    /// `host` is no name a TLS certificate can be checked against.
    TlsName { host: String<SharedAlloc<'a>> },
}

/// Why a header can't be sent.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum HeaderRefused<'a> {
    /// The caller's header `name`, as blaze-h1's check found it.
    Caller { name: String<SharedAlloc<'a>>, fault: HeaderFault },
    /// blaze-h1 would not write the head: why.
    Written(blaze_h1::Error),
}

/// Why a step of an exchange failed.
#[derive(Clone, Debug, PartialEq)]
pub enum IoWhy<'a> {
    /// The client could not reserve memory for this operation.
    Alloc(AllocFailure),
    /// The driver's connect, send or receive failed: the system's words.
    System(String<SharedAlloc<'a>>),
    /// Connecting to the proxy `via` (`host:port`) failed: the system's words.
    ProxyConnect { via: String<SharedAlloc<'a>>, why: String<SharedAlloc<'a>> },
    /// Resolving the origin's name, for the proxy `via` that is given it by its address,
    /// failed: the system's words.
    ProxyResolve { via: String<SharedAlloc<'a>>, why: String<SharedAlloc<'a>> },
    /// The tunnel through the proxy `via` did not open: why.
    Tunnel { via: String<SharedAlloc<'a>>, why: TunnelWhy },
    /// TLS setup or transport failed.
    Tls(TlsError),
    /// The answer is not HTTP as blaze-h1 reads it: why.
    Answer(blaze_h1::Error),
    /// The connection closed before any byte of the answer came.
    ClosedBeforeAnswer,
    /// The connection closed in the middle of the answer's head.
    ClosedInHead,
}

impl Kind<'_> {
    /// Whether asking again may get an answer: no answer came, or it was cut short or garbled
    /// on the way.
    pub fn transient(&self) -> bool {
        match self {
            Kind::NoAnswer { .. } | Kind::Stalled { .. } | Kind::Io { .. } | Kind::Gzip(_) => true,
            Kind::Url(_)
            | Kind::Header(_)
            | Kind::NotHttps
            | Kind::Downgraded { .. }
            | Kind::Redirects { .. }
            | Kind::RedirectsNowhere { .. }
            | Kind::TooBig { .. }
            | Kind::InUse => false,
        }
    }
}

/// The step of an exchange that failed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Step {
    Connect,
    /// Through the proxy: connecting to it, or the tunnel's handshake.
    Proxy,
    Tls,
    Send,
    Head,
    Body,
}

impl Step {
    /// The step as a message says it, before `host:port`.
    pub fn says(self) -> &'static str {
        match self {
            Step::Connect => "connecting to",
            Step::Proxy => "through a proxy to",
            Step::Tls => "TLS with",
            Step::Send => "sending to",
            Step::Head => "reading the answer's head from",
            Step::Body => "reading the body from",
        }
    }
}

impl fmt::Display for Step {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.says())
    }
}

impl fmt::Display for UrlRefused<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            UrlRefused::Parse(why) => write!(f, "it is no URL this client asks: it {}", why.says()),
            UrlRefused::Redirect(why) => write!(f, "its redirect leads to no address: it {}", why.says()),
            UrlRefused::RelativeRedirect => f.write_str(
                "its redirect is to a relative path, which is not followed: only an absolute URL, `//host/path` or `/path`",
            ),
            UrlRefused::Scheme(scheme) => {
                write!(f, "its scheme `{scheme}` is neither http nor https, the only ones this client speaks")
            }
            UrlRefused::NoHost => f.write_str("it names no host"),
            UrlRefused::NotAscii => f.write_str("its path or query has a byte past ASCII: percent-encode it"),
            UrlRefused::TlsName { host } => write!(f, "`{host}` is no name a TLS certificate can be checked against"),
        }
    }
}

impl fmt::Display for HeaderRefused<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            HeaderRefused::Caller { name, fault: HeaderFault::NotToken } => write!(f, "`{name}` is no header name"),
            HeaderRefused::Caller { name, fault: HeaderFault::Owned } => write!(
                f,
                "`{name}` is the client's to say: it frames the body, keeps the connection or is a field of the request"
            ),
            HeaderRefused::Caller { name, fault: HeaderFault::ControlByte } => {
                write!(f, "the value of `{name}` has a line break, a NUL or another control byte in it")
            }
            HeaderRefused::Written(why) => fmt::Display::fmt(why, f),
        }
    }
}

impl fmt::Display for IoWhy<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            IoWhy::Alloc(why) => fmt::Display::fmt(why, f),
            IoWhy::System(why) => f.write_str(why),
            IoWhy::ProxyConnect { via, why } => write!(f, "connecting to the proxy {via}: {why}"),
            IoWhy::ProxyResolve { via, why } => {
                write!(f, "resolving the origin's name, which the proxy {via} is given by its address: {why}")
            }
            IoWhy::Tunnel { via, why } if via.is_empty() => write!(f, "the configured proxy: {why}"),
            IoWhy::Tunnel { via, why } => write!(f, "the proxy {via}: {why}"),
            IoWhy::Tls(why) => fmt::Display::fmt(why, f),
            IoWhy::Answer(why) => fmt::Display::fmt(why, f),
            IoWhy::ClosedBeforeAnswer => f.write_str("the connection closed before any answer came"),
            IoWhy::ClosedInHead => f.write_str("the connection closed in the middle of the answer's head"),
        }
    }
}

impl fmt::Display for Kind<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Kind::Url(why) => write!(f, "no address this client asks: {why}"),
            Kind::Header(why) => write!(f, "a header the client can't send: {why}"),
            Kind::NotHttps => {
                f.write_str("not an https:// address, and this is fetched over HTTPS only")
            }
            Kind::Downgraded { .. } => {
                f.write_str("it redirects off https://, and HTTPS downgrades are forbidden")
            }
            Kind::Redirects { most } => write!(f, "more than {most} redirects"),
            Kind::RedirectsNowhere { status } => {
                write!(f, "it redirects ({status}) nowhere: its answer has no Location")
            }
            Kind::TooBig { most, said: Some(said), .. } => {
                write!(
                    f,
                    "its body is {said} bytes as its Content-Length says, more than the {most} it may be"
                )
            }
            Kind::TooBig { most, said: None, decoded } => write!(
                f,
                "its body is more than the {most} bytes it may be{}, and reading it stopped there",
                if *decoded { " once its gzip is decoded" } else { "" }
            ),
            Kind::NoAnswer { after, host, port } => {
                write!(f, "no answer from {host}:{port} in {after:?}")
            }
            Kind::Stalled { after, host, port } => {
                write!(f, "the transfer from {host}:{port} stalled for {after:?}")
            }
            Kind::Io { step, host, port, why } => write!(f, "{step} {host}:{port}: {why}"),
            Kind::Gzip(why) => write!(f, "its body is not the gzip its head says: {why}"),
            Kind::InUse => f.write_str("its request id is another request's, still in flight"),
        }
    }
}

// Use the same redaction for both formatters, including a downgrade's target URL.
impl fmt::Debug for Kind<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, f)
    }
}

impl fmt::Debug for Error<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, f)
    }
}

/// The kind alone: the address may hold credentials ([`Error`]).
impl fmt::Display for Error<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(&self.kind, f)
    }
}

impl core::error::Error for Error<'_> {}

/// A request in flight.
struct Exchange<'a> {
    request: Request<'a>,
    /// The address asked now: the request's, or where its redirects led.
    url: Url,
    /// Redirects followed so far.
    hops: usize,
    /// The connection asked on now, if one is.
    conn: Option<ConnId>,
    /// The origin asked now, for the messages of a timeout.
    origin: Option<Origin<'a>>,
    /// Whether it was sent once more after its pooled connection closed under it.
    retried: bool,
    /// Whether its next exchange takes a new connection, not a pooled one (it is that retry).
    fresh: bool,
    /// Whether the final answer's head came.
    answered: bool,
    /// When it fails if nothing comes: none while the asker holds its body back.
    deadline: Option<Duration>,
    /// Bytes of the body handed to the asker that it has not said it took.
    unconsumed: usize,
    /// The body's bytes as sent, and once decoded.
    raw: u64,
    decoded: u64,
    gzip: Option<Gunzip<'a>>,
}

/// A connection.
struct Conn<'a> {
    origin: Origin<'a>,
    /// The proxy it goes through, as a message names it (`host:port`); `None` when direct.
    via: Option<String<SharedAlloc<'a>>>,
    /// The tunnel through the proxy still being opened: until it is, the session's bytes wait.
    tunnel: Option<Handshake<'a>>,
    /// A plain session's bytes sent before the tunnel opened, held for it.
    held: Scratch<'a, u8>,
    session: Session<'a>,
    /// Whether the driver said it is open.
    connected: bool,
    /// Whether an [`Io::Send`] is in flight.
    sending: bool,
    /// Whether an [`Io::Recv`] is in flight.
    receiving: bool,
    /// Bytes to send once the send in flight is done.
    out: Scratch<'a, u8>,
    /// Plaintext received and not read yet.
    plain: Scratch<'a, u8>,
    /// Whether the peer closed it (or said it is done sending).
    eof: bool,
    work: Work<'a>,
    /// Whether the exchange on it now is not its first.
    reused: bool,
    /// Whether any byte of the answer to the exchange on it now came.
    got: bool,
}

/// What a connection is doing.
enum Work<'a> {
    /// In the pool.
    Idle,
    /// Asked by `request`, waiting for its answer's head, read into `answer`.
    Head { request: RequestId, answer: Answer<'a> },
    /// Reading `request`'s answer's body.
    Body { request: RequestId, answer: Answer<'a> },
    /// Reading a redirect's body to its end, for no one, to be kept if it can be; at most
    /// `left` bytes more, by `until`.
    Draining { answer: Answer<'a>, left: u64, until: Duration },
}

impl Out for Scratch<'_, u8> {
    fn try_reserve_more(&mut self, more: usize) -> Result<(), AllocFailure> {
        self.try_reserve(more)
    }

    fn try_put(&mut self, bytes: &[u8]) -> Result<(), AllocFailure> {
        self.try_extend_from_slice(bytes)
    }
}

/// A redirect's body as it is drained: counted, never kept.
struct Dropped(u64);

impl Out for Dropped {
    fn try_reserve_more(&mut self, _more: usize) -> Result<(), AllocFailure> {
        Ok(())
    }

    fn try_put(&mut self, bytes: &[u8]) -> Result<(), AllocFailure> {
        let overflow = AllocFailure::CapacityOverflow {
            what: "redirect body", len: usize::try_from(self.0).unwrap_or(usize::MAX), additional: bytes.len(),
        };
        let Ok(count) = u64::try_from(bytes.len()) else { return Err(overflow) };
        self.0 = self.0.checked_add(count).ok_or(overflow)?;
        Ok(())
    }
}

impl<'a> Conn<'a> {
    /// Its buffers empty in `alloc` (nothing allocated until its first bytes).
    fn new(origin: Origin<'a>, session: Session<'a>, alloc: SharedAlloc<'a>) -> Conn<'a> {
        Conn {
            origin,
            via: None,
            tunnel: None,
            held: Scratch::new(alloc),
            session,
            connected: false,
            sending: false,
            receiving: false,
            out: Scratch::new(alloc),
            plain: Scratch::new(alloc),
            eof: false,
            work: Work::Idle,
            reused: false,
            got: false,
        }
    }

    /// The request it is asked by, if one is.
    fn request(&self) -> Option<RequestId> {
        match self.work {
            Work::Head { request, .. } | Work::Body { request, .. } => Some(request),
            Work::Idle | Work::Draining { .. } => None,
        }
    }
}

/// The HTTP/1.1 client core (the module's documentation).
pub struct Client<'a> {
    config: Config<'a>,
    /// The clock as the driver last said it.
    now: Duration,
    // BTreeMaps: a deadline's failures and closes go out in id order, the same every run.
    conns: BTreeMap<ConnId, Conn<'a>, SharedAlloc<'a>>,
    exchanges: BTreeMap<RequestId, Exchange<'a>, SharedAlloc<'a>>,
    pool: Pool<'a>,
    io: cap::VecDeque<Io<'a>>,
    events: cap::VecDeque<Event<'a>>,
    next_conn: u64,
    retries: Retries,
}

impl Drop for Client<'_> {
    fn drop(&mut self) {
        let io = replace_linear(&mut self.io, cap::VecDeque::new());
        let events = replace_linear(&mut self.events, cap::VecDeque::new());
        (io, events).drop_with(self.config.alloc.local());
    }
}

impl<'a> Client<'a> {
    /// A client with nothing in flight, its tables and queues in [`Config::alloc`].
    pub fn new(config: Config<'a>) -> Client<'a> {
        let alloc = config.alloc;
        let pool = Pool::new(config.idle_most, config.idle_for, alloc);
        Client {
            config,
            now: Duration::ZERO,
            conns: BTreeMap::new_in(alloc),
            exchanges: BTreeMap::new_in(alloc),
            pool,
            io: cap::VecDeque::new(),
            events: cap::VecDeque::new(),
            next_conn: 0,
            retries: Retries::default(),
        }
    }

    /// The allocator everything the client keeps and hands out is in: a driver's tables of
    /// what it holds for the client go in it too.
    pub fn alloc(&self) -> SharedAlloc<'a> {
        self.config.alloc
    }

    /// The requests sent a second time so far (the module's "The one retry").
    pub fn retries(&self) -> Retries {
        self.retries
    }

    /// The time is `now`, since the driver started; it never goes back. What was due by then
    /// happens: requests past their deadline fail, redirects' connections still draining and
    /// idle connections past their expiry close.
    pub fn advance_clock(&mut self, now: Duration) {
        use core::ops::Bound::{Excluded, Unbounded};

        self.now = self.now.max(now);
        let now = self.now;
        let alloc = self.config.alloc;
        // Resume after each removed key. Each live entry is visited once and
        // only expirations require another tree seek.
        let mut start = Unbounded;
        loop {
            let Some((&request, exchange)) = self.exchanges.range_mut((start, Unbounded))
                .find(|(_, it)| it.deadline.is_some_and(|due| due <= now))
            else { break };
            start = Excluded(request);
            let after = self.config.timeout;
            let (host, port) = match exchange.origin.take() {
                Some(origin) => (origin.host, origin.port),
                None => (String::new_in(alloc), 0),
            };
            let kind = if exchange.answered {
                Kind::Stalled { after, host, port }
            } else {
                Kind::NoAnswer { after, host, port }
            };
            self.fail(request, kind);
        }
        let mut start = Unbounded;
        loop {
            let Some((&conn, _)) = self.conns.range((start, Unbounded))
                .find(|(_, it)| matches!(it.work, Work::Draining { until, .. } if until <= now))
            else { break };
            start = Excluded(conn);
            self.close(conn);
        }
        self.expire_idle();
    }

    /// When something is next due: a request's deadline, a redirect's drain, an idle
    /// connection's expiry. The driver calls [`Client::advance_clock`] then.
    pub fn next_deadline(&self) -> Option<Duration> {
        let requests = self.exchanges.values().filter_map(|it| it.deadline);
        let drains = self.conns.values().filter_map(|it| match it.work {
            Work::Draining { until, .. } => Some(until),
            Work::Idle | Work::Head { .. } | Work::Body { .. } => None,
        });
        requests.chain(drains).chain(self.pool.next_expiry()).min()
    }

    /// The next IO to do, in the order asked.
    pub fn next_io(&mut self) -> Option<Io<'a>> {
        self.io.pop_front()
    }

    /// The next event for an asker, in the order they happened.
    pub fn next_event(&mut self) -> Option<Event<'a>> {
        self.events.pop_front()
    }

    /// Starts `request` as `id`. A request that can't be asked (its address, a header, HTTPS
    /// only) fails at once, as an [`Event::Failed`]. An `id` already in flight is refused here,
    /// changing nothing: its events would go to the other request's asker. Admission
    /// also fails directly if the driver has fallen behind.
    pub fn request(&mut self, id: RequestId, request: Request<'a>) -> Result<(), Error<'a>> {
        let alloc = self.config.alloc;
        // Admission can fail before URL parsing has ruled out credentials.
        let unparsed = |url: String<SharedAlloc<'a>>| {
            if url.len() > MAX_HEAD || url.as_str().contains('@') {
                String::from_str_in("(unparsed URL omitted)", alloc)
            } else {
                url
            }
        };
        if self.exchanges.contains_key(&id) {
            return Err(Error { url: unparsed(request.url), kind: Kind::InUse });
        }
        if self.exchanges.len() >= MAX_ACTIVE
            || self.io.len() >= MAX_PENDING || self.events.len() >= MAX_PENDING
        {
            let kind = Kind::Io {
                step: Step::Connect, host: String::new_in(alloc), port: 0,
                why: IoWhy::System(String::from_str_in("HTTP client queue full", alloc)),
            };
            return Err(Error { url: unparsed(request.url), kind });
        }
        // Keep one terminal event slot per live request, including this one.
        let needed = self.exchanges.len().saturating_add(1);
        let reserved = with alloc = alloc.local() { self.events.try_reserve(needed) };
        if let Err(why) = reserved {
            let kind = Kind::Io {
                step: Step::Connect, host: String::new_in(alloc), port: 0, why: IoWhy::Alloc(why),
            };
            return Err(Error { url: String::new_in(alloc), kind });
        }
        if request.url.len() > MAX_HEAD {
            let why = blaze_h1::Why::HeadOver { most: ANSWER.most_head };
            let kind = Kind::Header(HeaderRefused::Written(blaze_h1::Error { at: 0, why }));
            let error = Error { url: unparsed(request.url), kind };
            with alloc = alloc.local() { self.events.push_back(Event::Failed { request: id, error }) };
            return Ok(());
        }
        let url = match Url::parse(&request.url) {
            Ok(url) => url,
            Err(e) => {
                let kind = Kind::Url(UrlRefused::Parse(e.why));
                // A user part may hold a password: the error never quotes such a URL.
                let url = if e.why == UrlWhy::UserInfo {
                    String::from_str_in("(a URL naming a user, not quoted)", alloc)
                } else {
                    unparsed(request.url)
                };
                let error = Error { url, kind };
                with alloc = alloc.local() { self.events.push_back(Event::Failed { request: id, error }) };
                return Ok(());
            }
        };
        let refused = if request.https_only && url.scheme().as_str() != "https" {
            Some(Kind::NotHttps)
        } else if request.headers.len() > usize::from(ANSWER.most_headers) {
            let why = blaze_h1::Why::HeadersOver { most: ANSWER.most_headers };
            Some(Kind::Header(HeaderRefused::Written(blaze_h1::Error { at: 0, why })))
        } else if request.headers.iter().fold(0usize, |n, (name, value)| {
            n.saturating_add(name.len()).saturating_add(value.len()).saturating_add(4)
        }) > MAX_HEAD {
            let why = blaze_h1::Why::HeadOver { most: ANSWER.most_head };
            Some(Kind::Header(HeaderRefused::Written(blaze_h1::Error { at: 0, why })))
        } else {
            request.headers.iter().find_map(|(name, value)| refuse_header(name, value, alloc)).map(Kind::Header)
        };
        if let Some(kind) = refused {
            let error = Error { url: request.url, kind };
            with alloc = alloc.local() { self.events.push_back(Event::Failed { request: id, error }) };
            return Ok(());
        }
        let exchange = Exchange {
            request,
            url,
            hops: 0,
            conn: None,
            origin: None,
            retried: false,
            fresh: false,
            answered: false,
            deadline: None,
            unconsumed: 0,
            raw: 0,
            decoded: 0,
            gzip: None,
        };
        if let Err(refused) = self.exchanges.try_insert(id, exchange) {
            let kind = Kind::Io {
                step: Step::Connect, host: String::new_in(alloc), port: 0, why: IoWhy::Alloc(refused.why),
            };
            return Err(Error { url: refused.value.1.request.url, kind });
        }
        self.start(id);
        Ok(())
    }

    /// The asker of `request` took `bytes` more of its body: the client reads on once it is
    /// less than [`WINDOW`] ahead.
    pub fn consumed(&mut self, request: RequestId, bytes: usize) {
        let now = self.now;
        let timeout = self.config.timeout;
        let Some(exchange) = self.exchanges.get_mut(&request) else { return };
        let held = exchange.unconsumed >= WINDOW;
        exchange.unconsumed = exchange.unconsumed.saturating_sub(bytes);
        let Some(conn) = exchange.conn else { return };
        if held && exchange.unconsumed < WINDOW {
            // The stall's clock starts again: the time held back was the asker's.
            exchange.deadline = Some(now.saturating_add(timeout));
            self.advance(conn);
            self.pump(conn);
        }
    }

    /// The asker of `request` went away: it ends with no more events, and its connection, if
    /// it was reading its answer, closes.
    pub fn cancel(&mut self, request: RequestId) {
        let Some(exchange) = self.exchanges.remove(&request) else { return };
        self.drop_conn_of(request, exchange.conn);
    }

    /// How an [`Io`] went.
    pub fn complete(&mut self, completion: Completion<'a>) {
        let alloc = self.config.alloc;
        match completion {
            Completion::Connected { conn } => {
                let Some(it) = self.conns.get_mut(&conn) else { return };
                it.connected = true;
                self.pump(conn);
            }
            Completion::ConnectFailed { conn, why } => {
                let Some(it) = self.conns.get_mut(&conn) else { return };
                let (step, why) = match it.via.take() {
                    Some(via) => (Step::Proxy, IoWhy::ProxyConnect { via, why }),
                    None => (Step::Connect, IoWhy::System(why)),
                };
                self.conn_failed(conn, step, why);
            }
            Completion::Resolved { conn, addresses } => {
                let needed = self.conns.len().saturating_add(1);
                let Some(it) = self.conns.get_mut(&conn) else { return };
                let Some(tunnel) = it.tunnel.as_mut() else { return };
                let reserved = with alloc = alloc.local() { self.io.try_reserve(needed) };
                if let Err(why) = reserved {
                    return self.conn_failed(conn, Step::Proxy, IoWhy::Alloc(why));
                }
                if let Err(why) = tunnel.resolved(addresses.as_slice()) {
                    let via = it.via.take().unwrap_or_else(|| String::new_in(alloc));
                    return self.conn_failed(conn, Step::Proxy, IoWhy::Tunnel { via, why });
                }
                let proxy = tunnel.proxy();
                // One per connection, the proxy's host the driver resolves.
                let host = match proxy.host.try_clone_in(alloc) {
                    Ok(host) => host,
                    Err(failure) => {
                        let via = it.via.take().unwrap_or_else(|| String::new_in(alloc));
                        let why = IoWhy::Tunnel { via, why: TunnelWhy::Alloc(failure) };
                        return self.conn_failed(conn, Step::Proxy, why);
                    }
                };
                with alloc = self.config.alloc.local() { self.io.push_back(Io::Connect { conn, host, port: proxy.port }) };
            }
            Completion::ResolveFailed { conn, why } => {
                let Some(it) = self.conns.get_mut(&conn) else { return };
                // A resolve is asked only for a tunnel's origin: one that comes for no tunnel
                // is for a connection the core no longer asks it for.
                if it.tunnel.is_none() { return; }
                let via = it.via.take().unwrap_or_else(|| String::new_in(alloc));
                self.conn_failed(conn, Step::Proxy, IoWhy::ProxyResolve { via, why });
            }
            Completion::Sent { conn } => {
                let Some(it) = self.conns.get_mut(&conn) else { return };
                it.sending = false;
                self.pump(conn);
            }
            Completion::Broken { conn, why } => {
                let Some(it) = self.conns.get(&conn) else { return };
                let step = if it.tunnel.is_some() {
                    Step::Proxy
                } else if it.session.handshaking() {
                    Step::Tls
                } else {
                    match it.work {
                        Work::Head { .. } if it.sending => Step::Send,
                        Work::Body { .. } => Step::Body,
                        Work::Head { .. } | Work::Idle | Work::Draining { .. } => Step::Head,
                    }
                };
                self.conn_failed(conn, step, IoWhy::System(why));
            }
        }
    }

    /// Starts the exchange `id` is on now: a connection to its origin, its head and body
    /// written to it.
    fn start(&mut self, id: RequestId) {
        self.expire_idle();
        let alloc = self.config.alloc;
        let Some(exchange) = self.exchanges.get(&id) else { return };
        let origin = match origin_of(&exchange.url, alloc) {
            Ok(origin) => origin,
            Err(kind) => return self.fail(id, kind),
        };
        let fresh = exchange.fresh;
        if self.io.len() >= MAX_PENDING {
            let why = IoWhy::System(String::from_str_in("HTTP connection queue full", alloc));
            return self.fail(id, Kind::Io { step: Step::Connect, host: origin.host, port: origin.port, why });
        }
        // The proxy every connection to this origin goes through: the config's, which never
        // changes, so a pooled connection went the way a new one would.
        let proxy = self.config.proxies.of_port(origin.https, &origin.host, origin.port);
        // An `http` origin through an HTTP proxy: each request to the proxy, in absolute form.
        let forward = proxy.filter(|it| !origin.https && it.kind == ProxyKind::Http);
        let proxy_authorization = match proxy.map(|via| via.check_size()).transpose()
            .and_then(|_| forward.and_then(|it| it.auth.as_ref()).map(|it| it.basic(alloc)).transpose())
        {
            Ok(credentials) => credentials,
            Err(why) => {
                let why = IoWhy::Tunnel { via: String::new_in(alloc), why };
                return self.fail(id, Kind::Io { step: Step::Proxy, host: origin.host, port: origin.port, why });
            }
        };
        let host = match host_of(&exchange.url, alloc) {
            Ok(host) => host,
            Err(why) => return self.fail(id, Kind::Io {
                step: Step::Send, host: origin.host, port: origin.port, why: IoWhy::Alloc(why),
            }),
        };
        let absolute = match forward.map(|_| absolute_of(&exchange.url, &host, alloc)).transpose() {
            Ok(target) => target,
            Err(why) => return self.fail(id, Kind::Io {
                step: Step::Send, host: origin.host, port: origin.port, why: IoWhy::Alloc(why),
            }),
        };
        let target = absolute.as_deref().unwrap_or_else(|| exchange.url.target());
        let method = exchange.request.method;
        let body = match u64::try_from(exchange.request.body.len()) {
            Ok(n) => n,
            Err(_) => return self.fail(id, Kind::TooBig { most: u64::MAX, said: None, decoded: false }),
        };
        // One per exchange, its headers as blaze-h1 takes them: the client's, then the
        // caller's, names as given (the client's in lower case, as hyper wrote them).
        let mut headers = Scratch::new(alloc);
        // At most three generated headers in addition to those from the caller.
        if let Err(failure) = headers.try_reserve(exchange.request.headers.len().saturating_add(3)) {
            let error = blaze_h1::Error { at: 0, why: blaze_h1::Why::Alloc(failure) };
            return self.fail(id, Kind::Header(HeaderRefused::Written(error)));
        }
        if let Some(credentials) = proxy_authorization.as_deref() {
            headers.push(("proxy-authorization", credentials));
        }
        headers.push(("user-agent", self.config.user_agent));
        if exchange.request.gzip {
            headers.push(("accept-encoding", "gzip"));
        }
        for (name, value) in exchange.request.headers.iter() {
            // Only a forward proxy can receive caller-supplied proxy credentials.
            if !name.as_str().eq_ignore_ascii_case("proxy-authorization")
                || (forward.is_some() && proxy_authorization.is_none())
            {
                headers.push((name.as_str(), value.as_str()));
            }
        }
        let head = blaze_h1::Request {
            method: method.as_str(),
            target,
            host: &host,
            range: exchange.request.range,
            headers: headers.as_slice(),
            body_len: (body > 0 || method.carries_body()).then_some(body),
            close: false,
        };
        // One per exchange, its head and body as written.
        let fields = headers.as_slice().iter().fold(target.len().saturating_add(host.len()), |n, (name, value)| {
            n.saturating_add(name.len()).saturating_add(value.len()).saturating_add(4)
        });
        let over = blaze_h1::Error { at: 0, why: blaze_h1::Why::HeadOver { most: ANSWER.most_head } };
        let mut written = Scratch::new(alloc);
        let result = if fields > MAX_HEAD { Err(over) } else { blaze_h1::write_request(&head, &mut written) };
        drop(headers);
        if let Err(e) = result {
            return self.fail(id, Kind::Header(HeaderRefused::Written(e)));
        }
        if written.len() > MAX_HEAD {
            return self.fail(id, Kind::Header(HeaderRefused::Written(over)));
        }
        let room = crate::tls::MOST_REQUEST_BYTES.saturating_sub(written.len());
        if exchange.request.body.len() > room {
            let most = u64::try_from(room).unwrap_or(u64::MAX);
            return self.fail(id, Kind::TooBig { most, said: Some(body), decoded: false });
        }
        if let Err(failure) = written.try_extend_from_slice(&exchange.request.body) {
            let error = blaze_h1::Error { at: 0, why: blaze_h1::Why::Alloc(failure) };
            return self.fail(id, Kind::Header(HeaderRefused::Written(error)));
        }
        let pooled = if fresh { None } else { self.pool.take(&origin) };
        let reused = pooled.is_some();
        let conn = match pooled {
            Some((conn, host)) => {
                if let Some(it) = self.conns.get_mut(&conn) {
                    it.origin.host = host;
                }
                conn
            }
            None => {
                if self.conns.len() >= MAX_ACTIVE {
                    let why = IoWhy::System(String::from_str_in("HTTP connection limit reached", alloc));
                    return self.fail(id, Kind::Io { step: Step::Connect, host: origin.host, port: origin.port, why });
                }
                // Reserve a close for every connection plus the initial resolve or connect.
                let connections = self.conns.len().saturating_add(1);
                let reserved = with alloc = alloc.local() { self.io.try_reserve(connections.saturating_add(1)) };
                if let Err(failure) = reserved.and_then(|()| self.pool.try_reserve(connections)) {
                    let why = IoWhy::Alloc(failure);
                    return self.fail(id, Kind::Io { step: Step::Connect, host: origin.host, port: origin.port, why });
                }
                let session = if origin.https {
                    match Session::tls(&self.config.tls, &origin.host, alloc) {
                        Ok(session) => session,
                        Err(TlsError::Tls(blaze_tls::TlsError::InvalidServerName)) => {
                            return self.fail(id, Kind::Url(UrlRefused::TlsName { host: origin.host }));
                        }
                        Err(why) => {
                            let (host, port) = (origin.host, origin.port);
                            return self.fail(id, Kind::Io { step: Step::Tls, host, port, why: IoWhy::Tls(why) });
                        }
                    }
                } else {
                    Session::Plain
                };
                let conn = ConnId(self.next_conn);
                let Some(next) = self.next_conn.checked_add(1) else {
                    let why = IoWhy::System(String::from_str_in("HTTP connection IDs exhausted", alloc));
                    return self.fail(id, Kind::Io { step: Step::Connect, host: origin.host, port: origin.port, why });
                };
                let copied = match origin.host.try_clone_in(alloc) {
                    Ok(host) => Origin { https: origin.https, host, port: origin.port },
                    Err(failure) => {
                        let why = IoWhy::Alloc(failure);
                        return self.fail(id, Kind::Io { step: Step::Connect, host: origin.host, port: origin.port, why });
                    }
                };
                let mut made = Conn::new(copied, session, alloc);
                let first = match proxy {
                    None => origin.host.try_clone_in(alloc).map(|host| Io::Connect { conn, host, port: origin.port }),
                    Some(proxy) => {
                        let via = match proxy.at(alloc) {
                            Ok(via) => via,
                            Err(why) => {
                                let why = IoWhy::Tunnel { via: String::new_in(alloc), why };
                                return self.fail(id, Kind::Io { step: Step::Proxy, host: origin.host, port: origin.port, why });
                            }
                        };
                        if forward.is_none() {
                            let tunnel = match Handshake::new(proxy, &origin.host, origin.port, alloc) {
                                Ok(tunnel) => tunnel,
                                Err(why) => {
                                    let (host, port) = (origin.host, origin.port);
                                    let kind = Kind::Io { step: Step::Proxy, host, port, why: IoWhy::Tunnel { via, why } };
                                    return self.fail(id, kind);
                                }
                            };
                            made.tunnel = Some(tunnel);
                        }
                        made.via = Some(via);
                        if made.tunnel.as_ref().is_some_and(Handshake::resolving) {
                            origin.host.try_clone_in(alloc).map(|host| Io::Resolve { conn, host })
                        } else {
                            proxy.host.try_clone_in(alloc).map(|host| Io::Connect { conn, host, port: proxy.port })
                        }
                    }
                };
                // Do not publish a connect or advance the ID until insertion succeeds.
                let started = first.and_then(|io| {
                    self.conns.try_insert(conn, made).map(|_| io).map_err(|refused| refused.why)
                });
                match started {
                    Ok(io) => with alloc = self.config.alloc.local() { self.io.push_back(io) },
                    Err(failure) => {
                        let why = IoWhy::Alloc(failure);
                        return self.fail(id, Kind::Io { step: Step::Connect, host: origin.host, port: origin.port, why });
                    }
                }
                self.next_conn = next;
                conn
            }
        };
        let deadline = self.now.saturating_add(self.config.timeout);
        if let Some(exchange) = self.exchanges.get_mut(&id) {
            exchange.conn = Some(conn);
            exchange.origin = Some(origin);
            exchange.fresh = false;
            exchange.answered = false;
            exchange.deadline = Some(deadline);
        }
        let Some(it) = self.conns.get_mut(&conn) else { return };
        let answer = Answer::new_in(ANSWER, method == Method::Head, alloc);
        it.work = Work::Head { request: id, answer };
        it.reused = reused;
        it.got = false;
        let Conn { session, out, held, tunnel, .. } = it;
        // A tunnel still opening holds a plain request's bytes until it is open (TLS holds its
        // own, its handshake not begun).
        if tunnel.is_some() && matches!(session, Session::Plain) {
            *held = written;
        } else if let Err(why) = session.send(written, out) {
            return self.conn_failed(conn, Step::Send, IoWhy::Tls(why));
        }
        self.pump(conn);
    }

    /// Asks the driver for what `id` needs next: a send of what is waiting, when none is in
    /// flight, and a receive, when none is and someone wants the bytes (an exchange that has
    /// room for them, a redirect's drain, or the pool, to hear a close).
    fn pump(&mut self, id: ConnId) {
        let alloc = self.config.alloc;
        let needed = self.conns.len().saturating_add(2);
        let Some(conn) = self.conns.get_mut(&id) else { return };
        if !conn.connected {
            return;
        }
        if self.io.len() >= MAX_PENDING {
            let why = IoWhy::System(String::from_str_in("HTTP IO queue full", alloc));
            return self.conn_failed(id, Step::Send, why);
        }
        // A pump adds at most one send and one receive. Preserve all close slots.
        let reserved = with alloc = alloc.local() { self.io.try_reserve(needed) };
        if let Err(why) = reserved {
            return self.conn_failed(id, Step::Send, IoWhy::Alloc(why));
        }
        if !conn.sending {
            // Through a tunnel still opening, only its handshake goes: the session waits.
            let bytes = if let Some(tunnel) = conn.tunnel.as_mut() {
                tunnel.outgoing()
            } else {
                if let Err(why) = conn.session.outgoing(&mut conn.out) {
                    let step = if conn.session.handshaking() { Step::Tls } else { Step::Send };
                    return self.conn_failed(id, step, IoWhy::Tls(why));
                }
                core::mem::replace(&mut conn.out, Scratch::new(alloc))
            };
            if !bytes.is_empty() {
                conn.sending = true;
                with alloc = self.config.alloc.local() { self.io.push_back(Io::Send { conn: id, bytes }) };
            }
        }
        let wants = match &conn.work {
            Work::Idle | Work::Head { .. } | Work::Draining { .. } => true,
            Work::Body { request, .. } => {
                self.exchanges.get(request).is_some_and(|it| it.unconsumed < WINDOW)
            }
        };
        if wants && !conn.receiving && !conn.eof {
            conn.receiving = true;
            with alloc = self.config.alloc.local() { self.io.push_back(Io::Recv { conn: id }) };
        }
    }

    /// What `conn`'s peer sent, for its [`Io::Recv`]: borrowed (the driver's buffer, nothing
    /// copied at the seam); at most [`WINDOW`] per receive, empty when the peer closed.
    pub fn received(&mut self, id: ConnId, bytes: &[u8]) {
        let alloc = self.config.alloc;
        let Some(conn) = self.conns.get_mut(&id) else { return };
        if bytes.len() > WINDOW || self.events.len() >= MAX_PENDING {
            let message = if bytes.len() > WINDOW { "HTTP receive exceeds window" } else { "HTTP event queue full" };
            let why = IoWhy::System(String::from_str_in(message, alloc));
            return self.conn_failed(id, Step::Body, why);
        }
        conn.receiving = false;
        // What came after a tunnel's handshake, the origin's first bytes.
        let mut after = None;
        if let Some(tunnel) = conn.tunnel.as_mut() {
            let opened =
                if bytes.is_empty() { Err(tunnel.closed()) } else { tunnel.received(bytes) };
            match opened {
                Ok(None) => return self.pump(id),
                Ok(Some(rest)) => {
                    conn.tunnel = None;
                    // The tunnel sent its own bytes. The connection now owns the held request.
                    conn.out = core::mem::replace(&mut conn.held, Scratch::new(alloc));
                    if rest.is_empty() {
                        return self.pump(id);
                    }
                    after = Some(rest);
                }
                Err(why) => {
                    let via = conn.via.take().unwrap_or_else(|| String::new_in(alloc));
                    return self.conn_failed(id, Step::Proxy, IoWhy::Tunnel { via, why });
                }
            }
        }
        let bytes = after.as_ref().map_or(bytes, Scratch::as_slice);
        let handshaking = conn.session.handshaking();
        if bytes.is_empty() {
            if handshaking {
                let why = IoWhy::Tls(TlsError::Tls(blaze_tls::TlsError::ConnectionClosed));
                return self.conn_failed(id, Step::Tls, why);
            }
            // A transport EOF cannot authenticate the end of a close-delimited TLS
            // response. A clean close_notify arrives through Session::received below.
            if matches!(conn.session, Session::Tls(_)) && matches!(conn.work, Work::Body { .. }) {
                let why = IoWhy::Tls(TlsError::Tls(blaze_tls::TlsError::ConnectionClosed));
                return self.conn_failed(id, Step::Body, why);
            }
            conn.eof = true;
        } else {
            let before = conn.plain.len();
            match conn.session.received(bytes, &mut conn.plain) {
                Ok(closed) => conn.eof |= closed,
                Err(why) => {
                    let step = if handshaking {
                        Step::Tls
                    } else {
                        match conn.work {
                            Work::Body { .. } => Step::Body,
                            Work::Idle | Work::Head { .. } | Work::Draining { .. } => Step::Head,
                        }
                    };
                    return self.conn_failed(id, step, IoWhy::Tls(why));
                }
            }
            conn.got |= conn.plain.len() > before;
        }
        self.advance(id);
        self.pump(id);
    }

    /// Reads what `id` has received as its work says, as far as it goes.
    fn advance(&mut self, id: ConnId) {
        let alloc = self.config.alloc;
        loop {
            let Some(conn) = self.conns.get_mut(&id) else { return };
            match &mut conn.work {
                Work::Idle => {
                    // An idle connection is sent nothing: bytes or a close end it.
                    if conn.eof || !conn.plain.is_empty() || !conn.session.reusable() {
                        self.close(id);
                    }
                    return;
                }
                Work::Draining { answer, left, .. } => {
                    let mut dropped = Dropped(0);
                    let Ok(fed) = answer.feed(conn.plain.as_slice(), &mut dropped) else {
                        return self.close(id);
                    };
                    if fed.consumed > conn.plain.len() {
                        return self.close(id);
                    }
                    conn.plain.discard_prefix(fed.consumed);
                    let Some(remaining) = left.checked_sub(dropped.0) else { return self.close(id) };
                    *left = remaining;
                    if fed.done && answer.reusable() && conn.plain.is_empty() && !conn.eof {
                        return self.idle(id);
                    }
                    if fed.done || conn.eof {
                        self.close(id);
                    }
                    return;
                }
                Work::Head { request, answer } => {
                    let request = *request;
                    // The head alone: its body is read as the asker takes it. Interim heads
                    // (100 Continue, 103 Early Hints) are read past; a 101 is refused.
                    let fed = match answer.feed_head(conn.plain.as_slice()) {
                        Ok(fed) => fed,
                        Err(e) => return self.conn_failed(id, Step::Head, IoWhy::Answer(e)),
                    };
                    if fed.consumed > conn.plain.len() {
                        let why = IoWhy::System(String::from_str_in("HTTP head parser consumed past input", alloc));
                        return self.conn_failed(id, Step::Head, why);
                    }
                    conn.plain.discard_prefix(fed.consumed);
                    if !answer.has_head() {
                        if conn.eof {
                            let why = if conn.got { IoWhy::ClosedInHead } else { IoWhy::ClosedBeforeAnswer };
                            self.conn_failed(id, Step::Head, why);
                        }
                        return;
                    }
                    let needed = self.exchanges.len().saturating_add(1);
                    let reserved = with alloc = alloc.local() { self.events.try_reserve(needed) };
                    if let Err(why) = reserved {
                        return self.conn_failed(id, Step::Head, IoWhy::Alloc(why));
                    }
                    let Work::Head { answer, .. } = core::mem::replace(&mut conn.work, Work::Idle) else {
                        return;
                    };
                    self.answer(id, request, answer);
                }
                Work::Body { request, answer } => {
                    let needed = self.exchanges.len().saturating_add(1);
                    let request = *request;
                    let Some(exchange) = self.exchanges.get_mut(&request) else {
                        return self.close(id);
                    };
                    if exchange.unconsumed >= WINDOW {
                        exchange.deadline = None;
                        return;
                    }
                    let reserved = with alloc = alloc.local() { self.events.try_reserve(needed) };
                    if let Err(why) = reserved {
                        return self.conn_failed(id, Step::Body, IoWhy::Alloc(why));
                    }
                    // One per piece of the body, handed to the asker.
                    let mut data: Vec<u8, SharedAlloc<'a>> = Vec::new_in(alloc);
                    let fed = match answer.feed(conn.plain.as_slice(), &mut data) {
                        Ok(fed) => fed,
                        Err(e) => return self.conn_failed(id, Step::Body, IoWhy::Answer(e)),
                    };
                    if fed.consumed > conn.plain.len() {
                        let why = IoWhy::System(String::from_str_in("HTTP body parser consumed past input", alloc));
                        return self.conn_failed(id, Step::Body, why);
                    }
                    conn.plain.discard_prefix(fed.consumed);
                    if fed.consumed > 0 {
                        exchange.deadline = Some(self.now.saturating_add(self.config.timeout));
                    }
                    let delivered = with alloc = alloc.local() { deliver(exchange, data, &mut self.events, request) };
                    if let Err(kind) = delivered {
                        return self.fail(request, kind);
                    }
                    if fed.done {
                        let keep = answer.reusable() && conn.plain.is_empty() && !conn.eof;
                        return self.finish(request, id, keep);
                    }
                    if conn.eof {
                        return match answer.closed() {
                            Ok(()) => self.finish(request, id, false),
                            Err(e) => self.conn_failed(id, Step::Body, IoWhy::Answer(e)),
                        };
                    }
                    return;
                }
            }
        }
    }

    /// `head` answered `request` on `conn`: a redirect starts its next exchange, leaving
    /// `conn` to read the redirect's body; the final answer is told to the asker.
    fn answer(&mut self, conn: ConnId, request: RequestId, answer: Answer<'a>) {
        let alloc = self.config.alloc;
        let status = answer.status();
        // Visible ASCII is UTF-8.
        fn text(value: &[u8]) -> Option<&str> {
            value.iter().all(|&b| (32..127).contains(&b) || b == b'\t').then(|| core::str::from_utf8(value).unwrap_or_default())
        }
        let gzip = {
            let mut fields = answer.headers().filter(|(name, _)| name.eq_ignore_ascii_case(b"content-encoding"));
            fields.next().is_some_and(|(_, value)| value.eq_ignore_ascii_case(b"gzip")) && fields.next().is_none()
        };
        let length = answer.content_length();
        // One per answer, its headers handed to the asker: each whose value is visible ASCII
        // (as hyper's `to_str` takes them), its name in lower case, in the order sent. A name
        // is always text: blaze-h1 refuses one that is no token.
        let mut headers = Vec::new_in(alloc);
        let copied = answer.headers().try_for_each(|(name, value)| {
            let (Ok(name), Some(value)) = (core::str::from_utf8(name), text(value)) else { return Ok(()) };
            let mut name = String::try_from_str_in(name, alloc)?;
            name.make_ascii_lowercase();
            let value = String::try_from_str_in(value, alloc)?;
            headers.try_push((name, value)).map_err(|refused| refused.why)
        });
        // Restore the request before reporting a failure so its connection closes.
        let Some(it) = self.conns.get_mut(&conn) else { return };
        it.work = Work::Body { request, answer };
        if let Err(why) = copied {
            return self.conn_failed(conn, Step::Head, IoWhy::Alloc(why));
        }
        // blaze-h1 rejects repeated Location before publishing the head.
        let location = headers.iter().find(|(name, _)| name.as_str() == "location").map(|(_, value)| value.as_str());
        let follow = blaze_h1::is_redirect(status) || (status == 300 && location.is_some());
        let now = self.now;
        let timeout = self.config.timeout;
        let redirects = self.config.redirects.min(REDIRECTS);
        let Some(exchange) = self.exchanges.get_mut(&request) else { return self.close(conn) };
        if follow {
            if exchange.hops >= redirects {
                return self.fail(request, Kind::Redirects { most: redirects });
            }
            let Some(location) = location else {
                return self.fail(request, Kind::RedirectsNowhere { status });
            };
            let (next, joined) = match redirect_to(&exchange.url, location, exchange.request.https_only, alloc) {
                Ok(next) => next,
                Err(kind) => return self.fail(request, kind),
            };
            // Keep the current URL ready for a terminal error, including a
            // timeout or allocation refusal, before committing the redirect.
            exchange.request.url = joined;
            exchange.hops = exchange.hops.saturating_add(1);
            let same_origin = exchange.url.origin().zip(next.origin()).is_some_and(|(a, b)| {
                a.scheme() == b.scheme()
                    && a.at().port() == b.at().port()
                    && a.at().host().eq_ignore_ascii_case(b.at().host())
            });
            if !same_origin {
                exchange.request.headers.retain(|(name, _)| !sensitive(name));
            }
            if status == 303 || (matches!(status, 301 | 302) && exchange.request.method == Method::Post) {
                if exchange.request.method != Method::Head {
                    exchange.request.method = Method::Get;
                }
                exchange.request.body.clear();
                exchange.request.headers.retain(|(name, _)| {
                    !["content-length", "transfer-encoding", "content-type", "content-encoding",
                      "content-language", "content-location",
                      "content-range", "content-digest", "repr-digest", "digest", "content-md5",
                      "expect", "trailer"]
                        .iter()
                        .any(|field| name.as_str().eq_ignore_ascii_case(field))
                });
            }
            exchange.url = next;
            exchange.conn = None;
            if let Work::Body { answer, .. } = core::mem::replace(&mut it.work, Work::Idle) {
                it.work = Work::Draining { answer, left: DRAIN_MOST, until: now.saturating_add(timeout) };
            }
            // The redirect's body first: when it is all here already (a short or empty one),
            // its connection is back in the pool for the next exchange to take, if that goes to
            // the same origin.
            self.advance(conn);
            return self.start(request);
        }
        let most = exchange.request.most;
        if let Some(length) = length.filter(|it| *it > most) {
            return self.fail(request, Kind::TooBig { most, said: Some(length), decoded: false });
        }
        if gzip && exchange.request.gzip && exchange.request.method != Method::Head && !matches!(status, 204 | 205 | 304) {
            exchange.gzip = Some(Gunzip::new(most, alloc));
        }
        exchange.answered = true;
        exchange.deadline = Some(now.saturating_add(timeout));
        // One per answer, the address that answered, for the asker.
        let url = match String::try_from_str_in(exchange.url.as_str(), alloc) {
            Ok(url) => url,
            Err(why) => return self.conn_failed(conn, Step::Head, IoWhy::Alloc(why)),
        };
        with alloc = self.config.alloc.local() { self.events.push_back(Event::Head { request, url, status, headers }) };
    }

    /// `request`'s body ended whole on `conn`: verify its gzip trailer, then `Done`, and `conn`
    /// back to the pool if `keep`.
    fn finish(&mut self, request: RequestId, conn: ConnId, keep: bool) {
        let Some(exchange) = self.exchanges.get(&request) else { return };
        if let Some(Err(kind)) = exchange.gzip.as_ref().map(Gunzip::finish) {
            return self.fail(request, kind);
        }
        self.exchanges.remove(&request);
        with alloc = self.config.alloc.local() { self.events.push_back(Event::Done { request }) };
        if keep { self.idle(conn) } else { self.close(conn) }
    }

    /// `id` into the pool, idle from now, with a receive asked of it to hear a close.
    fn idle(&mut self, id: ConnId) {
        let now = self.now;
        let Some(conn) = self.conns.get_mut(&id) else { return };
        // A response may arrive before the driver has finished sending its request.
        if conn.sending || !conn.out.is_empty() || !conn.held.is_empty() || !conn.session.reusable() {
            return self.close(id);
        }
        conn.work = Work::Idle;
        // While idle the pool owns the host. Taking the entry gives it back.
        let origin = Origin {
            https: conn.origin.https,
            host: core::mem::replace(&mut conn.origin.host, String::new_in(self.config.alloc)),
            port: conn.origin.port,
        };
        if let Some(gone) = self.pool.put(origin, id, now) {
            self.close(gone);
        }
        self.pump(id);
    }

    /// `id` closed, and the driver told to drop it. Whoever was asking on it is told by the
    /// caller.
    fn close(&mut self, id: ConnId) {
        if self.conns.remove(&id).is_some() {
            self.pool.remove(id);
            with alloc = self.config.alloc.local() { self.io.push_back(Io::Close { conn: id }) };
        }
    }

    /// Idle connections past their expiry, closed.
    fn expire_idle(&mut self) {
        while let Some(conn) = self.pool.pop_expired(self.now) {
            if self.conns.remove(&conn).is_some() {
                with alloc = self.config.alloc.local() { self.io.push_back(Io::Close { conn }) };
            }
        }
    }

    /// `step` failed on `id` with `why`: it closes, and the request asking on it fails, or is
    /// sent once more on a new connection (the module's "The one retry").
    fn conn_failed(&mut self, id: ConnId, step: Step, why: IoWhy<'a>) {
        let Some(conn) = self.conns.get_mut(&id) else { return };
        let request = conn.request();
        // The connection came from the pool and closed before any byte of the answer came:
        // the server closed it as it was taken, so the request was never read.
        let closed_as_taken = matches!(conn.work, Work::Head { .. }) && conn.reused && !conn.got
            && matches!(&why, IoWhy::ClosedBeforeAnswer | IoWhy::System(_));
        let port = conn.origin.port;
        let host = core::mem::replace(&mut conn.origin.host, String::new_in(self.config.alloc));
        self.close(id);
        let Some(request) = request else { return };
        let Some(exchange) = self.exchanges.get_mut(&request) else { return };
        exchange.conn = None;
        // The method first (RFC 9110 section 9.2.2): a request that is not idempotent fails
        // here whatever else holds. This is the only place `fresh` is set true.
        if exchange.request.method.idempotent() && closed_as_taken && !exchange.retried {
            exchange.retried = true;
            exchange.fresh = true;
            self.retries.idempotent = self.retries.idempotent.saturating_add(1);
            return self.start(request);
        }
        self.fail(request, Kind::Io { step, host, port, why });
    }

    /// `request` fails with `kind`: its connection, if it was asking on one, closes.
    fn fail(&mut self, request: RequestId, kind: Kind<'a>) {
        let Some(exchange) = self.exchanges.remove(&request) else { return };
        self.drop_conn_of(request, exchange.conn);
        let error = Error { url: exchange.request.url, kind };
        with alloc = self.config.alloc.local() { self.events.push_back(Event::Failed { request, error }) };
    }

    /// Closes `conn` if `request` is asking on it.
    fn drop_conn_of(&mut self, request: RequestId, conn: Option<ConnId>) {
        let Some(conn) = conn else { return };
        if self.conns.get(&conn).and_then(Conn::request) == Some(request) {
            self.close(conn);
        }
    }
}

/// `data`, the body's next bytes as sent, to the asker of `request`: decoded if it is gzip,
/// held to the request's bound.
fn deliver<'a>(
    exchange: &mut Exchange<'a>,
    data: Vec<u8, SharedAlloc<'a>>,
    events: &mut cap::VecDeque<Event<'a>>,
    request: RequestId,
) -> Result<(), Kind<'a>> using alloc: Alloc<'_> {
    if data.is_empty() {
        return Ok(());
    }
    let most = exchange.request.most;
    let too_big = || Kind::TooBig { most, said: None, decoded: false };
    let Ok(count) = u64::try_from(data.len()) else { return Err(too_big()) };
    exchange.raw = exchange.raw.checked_add(count).filter(|n| *n <= most).ok_or_else(too_big)?;
    let bytes = match exchange.gzip.as_mut() {
        Some(gzip) => gzip.feed(&data, *data.allocator())?,
        None => data,
    };
    give(exchange, bytes, events, request)
}

/// `bytes`, decoded, to the asker of `request` as an [`Event::Body`]; a gzip body's decoded
/// bytes held to the bound. A full window stops the stall's clock until the asker takes some.
fn give<'a>(
    exchange: &mut Exchange<'a>,
    bytes: Vec<u8, SharedAlloc<'a>>,
    events: &mut cap::VecDeque<Event<'a>>,
    request: RequestId,
) -> Result<(), Kind<'a>> using alloc: Alloc<'_> {
    if bytes.is_empty() {
        return Ok(());
    }
    if exchange.gzip.is_some() {
        let most = exchange.request.most;
        let too_big = || Kind::TooBig { most, said: None, decoded: true };
        let Ok(count) = u64::try_from(bytes.len()) else { return Err(too_big()) };
        exchange.decoded = exchange.decoded.checked_add(count).filter(|n| *n <= most).ok_or_else(too_big)?;
    }
    exchange.unconsumed = exchange.unconsumed.checked_add(bytes.len()).ok_or(Kind::TooBig {
        most: exchange.request.most, said: None, decoded: exchange.gzip.is_some(),
    })?;
    if exchange.unconsumed >= WINDOW {
        exchange.deadline = None;
    }
    events.push_back(Event::Body { request, bytes });
    Ok(())
}

/// Why a caller's header can't be sent as given: blaze-h1's check, the name copied into
/// `alloc` only when it fails.
fn refuse_header<'a>(name: &str, value: &str, alloc: SharedAlloc<'a>) -> Option<HeaderRefused<'a>> {
    blaze_h1::check_header(name, value)
        .err()
        .map(|fault| HeaderRefused::Caller { name: String::from_str_in(name, alloc), fault })
}

/// Where `from` redirecting to `location` (its `Location`) leads: an absolute URL, a
/// scheme-relative `//host/path` or an absolute path `/path`; a relative path is not followed
/// (blaze-h1's rule: no server blaze asks sends one). A redirect off HTTPS
/// is [`Kind::Downgraded`]. What a message holds is in `alloc`.
pub(crate) fn redirect_to<'a>(
    from: &Url,
    location: &str,
    https_only: bool,
    alloc: SharedAlloc<'a>,
) -> Result<(Url, String<SharedAlloc<'a>>), Kind<'a>> {
    let scheme = from.scheme().as_str();
    let refused = |why| Kind::Io {
        step: Step::Head, host: String::new_in(alloc), port: 0, why: IoWhy::Alloc(why),
    };
    let joined = if location.starts_with("//") {
        let size = scheme.len().saturating_add(1).saturating_add(location.len());
        let mut out = String::try_with_capacity_in(size, alloc).map_err(refused)?;
        out.try_push_str(scheme).map_err(refused)?;
        out.try_push(':').map_err(refused)?;
        out.try_push_str(location).map_err(refused)?;
        out
    } else if location.starts_with('/') {
        let at = from.origin().ok_or(Kind::Url(UrlRefused::NoHost))?.at();
        // Allow for :// and an optional colon plus five port digits.
        let size = scheme.len().saturating_add(at.host().len()).saturating_add(9).saturating_add(location.len());
        let mut out = String::try_with_capacity_in(size, alloc).map_err(refused)?;
        out.try_push_str(scheme).map_err(refused)?;
        out.try_push_str("://").map_err(refused)?;
        out.try_push_str(at.host()).map_err(refused)?;
        if from.scheme().default_port() != Some(at.port()) {
            blaze_own::text::format_into(&mut out, core::format_args!(":{}", at.port()));
        }
        out.try_push_str(location).map_err(refused)?;
        out
    } else if location.split_once(':').is_some_and(|(it, _)| !it.is_empty() && !it.contains('/')) {
        String::try_from_str_in(location, alloc).map_err(refused)?
    } else {
        return Err(Kind::Url(UrlRefused::RelativeRedirect));
    };
    let next = Url::parse(&joined).map_err(|e| Kind::Url(UrlRefused::Redirect(e.why)))?;
    if (https_only || scheme == "https") && next.scheme().as_str() != "https" {
        let host = host_of(&next, alloc).map_err(refused)?;
        let to = absolute_of(&next, &host, alloc).map_err(refused)?;
        return Err(Kind::Downgraded { to });
    }
    Ok((next, joined))
}

/// The origin `url` is asked of, its host in `alloc`: `http` or `https` only, its port the
/// scheme's when it names none, an IPv6 host without its brackets. A path and query of ASCII
/// only: a byte past it is the caller's to percent-encode, not this client's to guess at.
fn origin_of<'a>(url: &Url, alloc: SharedAlloc<'a>) -> Result<Origin<'a>, Kind<'a>> {
    let refused = |why| Kind::Io {
        step: Step::Connect, host: String::new_in(alloc), port: 0, why: IoWhy::Alloc(why),
    };
    let https = match url.scheme().as_str() {
        "https" => true,
        "http" => false,
        other => {
            let name = String::try_from_str_in(other, alloc).map_err(refused)?;
            return Err(Kind::Url(UrlRefused::Scheme(name)));
        }
    };
    let Some(at) = url.origin().map(|it| it.at()) else {
        return Err(Kind::Url(UrlRefused::NoHost));
    };
    if !url.target().is_ascii() {
        return Err(Kind::Url(UrlRefused::NotAscii));
    }
    let host = at.host();
    // One per exchange, the host its connection goes to.
    let host = host.strip_prefix('[').and_then(|it| it.strip_suffix(']')).unwrap_or(host);
    let host = String::try_from_str_in(host, alloc).map_err(refused)?;
    Ok(Origin { https, host, port: at.port() })
}

/// `url`'s `Host`, in `alloc`: its host as written (an IPv6 one in brackets), with its port
/// when that is not the scheme's.
fn host_of<'a>(url: &Url, alloc: SharedAlloc<'a>) -> Result<String<SharedAlloc<'a>>, AllocFailure> {
    let Some(at) = url.origin().map(|it| it.at()) else { return Ok(String::new_in(alloc)) };
    if url.scheme().default_port() == Some(at.port()) {
        return String::try_from_str_in(at.host(), alloc);
    }
    // One colon and at most five decimal digits for a u16 port.
    let mut host = String::try_with_capacity_in(at.host().len().saturating_add(6), alloc)?;
    blaze_own::text::format_into(&mut host, core::format_args!("{at}"));
    Ok(host)
}

/// `url`'s request target in absolute form, as a proxy is asked (RFC 9112 section 3.2.2): its
/// scheme, host and port as [`host_of`] says them, path and query; no fragment.
fn absolute_of<'a>(url: &Url, host: &str, alloc: SharedAlloc<'a>) -> Result<String<SharedAlloc<'a>>, AllocFailure> {
    let size = url.scheme().as_str().len().saturating_add(3).saturating_add(host.len()).saturating_add(url.target().len());
    let mut target = String::try_with_capacity_in(size, alloc)?;
    target.try_push_str(url.scheme().as_str())?;
    target.try_push_str("://")?;
    target.try_push_str(host)?;
    target.try_push_str(url.target())?;
    Ok(target)
}
