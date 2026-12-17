//! Plain HTTP/3 requests on the endpoint, over blaze-quic's streams:
//! the asks ([`Endpoint::connect_requests`], [`Endpoint::request`], [`Endpoint::request_early`],
//! [`Endpoint::cancel`], [`Endpoint::consumed_response`], [`Endpoint::respond`],
//! [`Endpoint::go_away`], [`Endpoint::add_ticket`]) and what each connection does for them.
//! It names no `std`: its tables, buffers, events and errors are in the endpoint's
//! `SharedAlloc`. The vocabulary and the rules are [`super::super::request`]'s.

#![blaze::sans_io]

use core::{fmt, time::Duration};
// Spelled whole: the address type only, no IO; the `sans-io-core` lint reads a grouped `net::` as a bare (std's) head.
use core::net::SocketAddr;

use blaze_h1::valid_authority;
use blaze_own::{DropWith, FixedString, LinearGuard, SharedAlloc, String, Vec, cap::BTreeMap, replace_linear};
use blaze_quic::{ConnectionError, Dir, Side, StreamId, TransportErrorCode};

use crate::Scratch;
use super::{
    super::{
        Error, Step, Ticket,
        frame::{self, code},
        qpack,
        request::{
            DATA_FRAME, Early, Length, NotStarted, Request, RequestEnd, RequestId, ResponseHead,
            Served, USER_AGENT,
        },
        varint,
    },
    Conn, Cx, End, Endpoint, Event, Kind, Stream, error, h3_code, next_matching,
};

/// The TLS alert `no_application_protocol` (RFC 8446, 6.2) as QUIC carries it: the server
/// does not speak ALPN `h3`.
const NO_APPLICATION_PROTOCOL: u8 = 0x78;

fn token(text: &str) -> bool {
    !text.is_empty() && text.bytes().all(|b| {
        b.is_ascii_alphanumeric() || b"!#$%&'*+-.^_`|~".contains(&b)
    })
}

pub(super) fn valid_value(value: &str) -> bool {
    !value.starts_with([' ', '\t'])
        && !value.ends_with([' ', '\t'])
        && value.bytes().all(|b| b == b'\t' || (b >= b' ' && b != 127))
}

fn valid_regular(name: &str, value: &str) -> bool {
    token(name)
        && !name.bytes().any(|b| b.is_ascii_uppercase())
        && valid_value(value)
        && !matches!(name, "connection" | "proxy-connection" | "keep-alive" | "transfer-encoding" | "upgrade")
        && (name != "te" || value.eq_ignore_ascii_case("trailers"))
}

pub(super) fn valid_target(authority: &str, path: &str) -> bool {
    valid_authority(authority)
        && path.starts_with('/')
        && path.bytes().all(|b| b.is_ascii_graphic() && b != b'#')
}

/// Validate every occurrence before any first-value lookup. RFC 9110 §8.6
/// allows rejecting repeated lengths even when the decimal values agree.
#[derive(Default)]
pub(super) struct Regular {
    seen: u8,
    pub(super) length: Option<u64>,
}

impl Regular {
    pub(super) fn add(&mut self, name: &str, value: &str) -> bool {
        if !valid_regular(name, value) {
            return false;
        }
        if name == "content-length" {
            if self.length.is_some() || !value.bytes().all(|b| b.is_ascii_digit()) {
                return false;
            }
            let Ok(n) = value.parse::<u64>() else { return false };
            self.length = Some(n);
        }
        const SINGLE: &[&str] = &["host", "range", "content-range", "etag", "location"];
        if let Some(i) = SINGLE.iter().position(|field| *field == name) {
            let Some(bit) = u32::try_from(i).ok().and_then(|i| 1u8.checked_shl(i)) else {
                return false;
            };
            if self.seen & bit != 0 {
                return false;
            }
            self.seen |= bit;
        }
        true
    }
}

const REQUEST_FIELDS: &[&str] = &[":method", ":scheme", ":authority", ":path", ":protocol"];

/// Enforce pseudo-field uniqueness and ordering before using first-value lookups.
fn valid_section(fields: &qpack::Section<'_, '_>, pseudo: &[&str]) -> Option<Regular> {
    let mut regular = false;
    let mut seen = 0u8;
    let mut headers = Regular::default();
    for (name, value) in fields.iter() {
        if name.starts_with(':') {
            let i = pseudo.iter().position(|p| *p == name)?;
            let bit = 1u8.checked_shl(u32::try_from(i).ok()?)?;
            if regular || seen & bit != 0 || !valid_value(value) {
                return None;
            }
            seen |= bit;
        } else {
            regular = true;
            if !headers.add(name, value)
                || (pseudo.is_empty() && matches!(name,
                    "content-length" | "host" | "range" | "content-range" | "location"
                    | "content-type" | "content-encoding" | "trailer"))
                || (name == "te" && pseudo != REQUEST_FIELDS)
            {
                return None;
            }
        }
    }
    Some(headers)
}

pub(super) fn valid_request(fields: &qpack::Section<'_, '_>) -> Option<Regular> {
    let headers = valid_section(fields, REQUEST_FIELDS)?;
    valid_request_target(fields).then_some(headers)
}

fn valid_request_target(fields: &qpack::Section<'_, '_>) -> bool {
    let Some(method) = fields.get(":method") else { return false };
    let host = fields.get("host");
    let Some(authority) = fields.get(":authority").or(host) else { return false };
    if !token(method) || !valid_authority(authority)
        || host.is_some_and(|h| !authority.eq_ignore_ascii_case(h))
    {
        return false;
    }
    let protocol = fields.get(":protocol");
    if method == "CONNECT" {
        if fields.get(":authority").is_none() {
            return false;
        }
        let Some(protocol) = protocol else {
            return fields.get(":scheme").is_none() && fields.get(":path").is_none();
        };
        if !token(protocol) {
            return false;
        }
    } else if protocol.is_some() {
        return false;
    }
    let Some(scheme) = fields.get(":scheme") else { return false };
    let Some(path) = fields.get(":path") else { return false };
    scheme.as_bytes().first().is_some_and(u8::is_ascii_alphabetic)
        && scheme.bytes().all(|b| b.is_ascii_alphanumeric() || b"+-.".contains(&b))
        && ((method == "OPTIONS" && path == "*") || valid_target(authority, path))
}

fn valid_trailers(fields: &qpack::Section<'_, '_>, head_etag: bool) -> bool {
    valid_section(fields, &[]).is_some() && !(head_etag && fields.get("etag").is_some())
}

pub(super) fn valid_response(fields: &qpack::Section<'_, '_>) -> Option<(u16, Option<u64>)> {
    let length = valid_section(fields, &[":status"])?.length;
    let text = fields.get(":status")?;
    if text.len() != 3 || !text.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    let Ok(status) = text.parse::<u16>() else { return None };
    if !(100..=599).contains(&status) || status == 101
        || ((status < 200 || status == 204) && length.is_some())
        || (status == 205 && length.is_some_and(|n| n != 0))
    {
        return None;
    }
    Some((status, length))
}

#[cfg(test)]
mod field_tests {
    use super::{Scratch, qpack, valid_request, valid_response, valid_trailers};
    use crate::h3::tests::alloc;

    #[test]
    fn decoded_singletons_are_unique_before_lookup() {
        let request = [
            (":method", "GET"), (":scheme", "https"), (":authority", "a"), (":path", "/"),
        ];
        let response = [(":status", "200")];
        for prefix in [&request[..], &response[..], &[][..]] {
            for (name, first, second) in [
                ("content-length", "1", "1"), ("content-length", "1", "2"),
                ("content-range", "bytes 0-0/2", "bytes 1-1/2"),
                ("etag", "\"one\"", "\"two\""), ("host", "a", "a"),
                ("location", "/a", "/b"), ("range", "bytes=0-", "bytes=1-"),
            ] {
                let mut lines = Scratch::from_slice_in(prefix, alloc());
                lines.extend_from_slice(&[(name, first), ("x", "ok"), (name, second)]);
                let mut block = Scratch::new(alloc());
                qpack::encode(lines.as_slice(), &mut block);
                let fields = crate::must_ok(qpack::decode(block.as_slice(), alloc()), "decode fields");
                let rejected = if prefix.is_empty() {
                    !valid_trailers(&fields, false)
                } else if prefix == &request[..] {
                    valid_request(&fields).is_none()
                } else {
                    valid_response(&fields).is_none()
                };
                assert!(rejected, "{lines:?}");
            }
        }
    }

    #[test]
    fn representation_and_trailer_fields_belong_in_the_head() {
        for field in [("content-type", "text/plain"), ("content-encoding", "gzip"), ("trailer", "etag")] {
            let mut block = Scratch::new(alloc());
            qpack::encode(&[field], &mut block);
            let fields = crate::must_ok(qpack::decode(block.as_slice(), alloc()), "decode fields");
            assert!(!valid_trailers(&fields, false), "{field:?}");
            let mut head = Scratch::new(alloc());
            qpack::encode(&[(":status", "200"), field], &mut head);
            assert!(valid_response(&crate::must_ok(qpack::decode(head.as_slice(), alloc()), "decode response")).is_some());
        }
    }

    #[test]
    fn trailers_can_supply_but_cannot_replace_an_etag() {
        let mut block = Scratch::new(alloc());
        qpack::encode(&[("etag", "\"v1\"")], &mut block);
        let fields = crate::must_ok(qpack::decode(block.as_slice(), alloc()), "decode fields");
        assert!(valid_trailers(&fields, false));
        assert!(!valid_trailers(&fields, true));
    }

    #[test]
    fn authority_te_and_length_depend_on_the_message() {
        for (name, value, accepted) in [
            ("host", "A", true), ("host", "b", false), ("te", "trailers", true),
            ("te", "gzip", false), ("connection", "close", false), ("upgrade", "h2", false),
            ("keep-alive", "1", false), ("transfer-encoding", "chunked", false),
            ("content-length", "1, 1", false), ("content-length", "1, 2", false),
        ] {
            let mut block = Scratch::new(alloc());
            qpack::encode(&[
                (":method", "GET"), (":scheme", "https"), (":authority", "a"), (":path", "/"),
                (name, value),
            ], &mut block);
            let fields = crate::must_ok(qpack::decode(block.as_slice(), alloc()), "decode fields");
            assert_eq!(valid_request(&fields).is_some(), accepted, "{name}: {value}");
        }
        for (status, length, expected) in [
            ("103", "0", None), ("204", "0", None), ("205", "1", None),
            ("205", "0", Some((205, Some(0)))), ("304", "9", Some((304, Some(9)))),
            ("200", "1, 1", None), ("200", "1, 2", None),
        ] {
            let mut block = Scratch::new(alloc());
            qpack::encode(&[(":status", status), ("content-length", length)], &mut block);
            let fields = crate::must_ok(qpack::decode(block.as_slice(), alloc()), "decode fields");
            assert_eq!(valid_response(&fields), expected);
        }
    }
}

/// A connection's requests, either side's.
pub(super) struct Requests<'a> {
    grant: SharedAlloc<'a>,
    /// Whether requests that are not a WebTransport CONNECT are the asker's (a server's).
    pub(super) serves: bool,
    /// The next request's number.
    next: u64,
    /// A client's requests not yet ended, by number.
    gets: BTreeMap<u64, Get<'a>>,
    /// A server's requests not yet answered, by number: their streams.
    served: BTreeMap<u64, Incoming<'a>>,
    /// Highest request stream with response HEADERS, including informational responses.
    answered: Option<u64>,
    /// The stream ID the server's GOAWAY carried: requests on it and past it were not started.
    goaway: Option<u64>,
    /// The stream ID this server's GOAWAY carried: requests from it on are refused.
    goaway_sent: Option<u64>,
    /// The first client bidirectional stream ID this server has not seen opened.
    unseen: u64,
    #[cfg(test)]
    pub(super) plant: Plant,
    /// Each request's HEADERS as it was put on a stream, and whether in early data.
    #[cfg(test)]
    pub(super) sent: Scratch<'a, (u64, bool)>,
}

impl Drop for Requests<'_> {
    fn drop(&mut self) {
        let grant = self.grant.local();
        let _gets = LinearGuard::new(replace_linear(&mut self.gets, BTreeMap::new()), |v| v.drop_with(grant));
        replace_linear(&mut self.served, BTreeMap::new()).drop_with(grant);
    }
}

impl<'a> Requests<'a> {
    /// A connection's requests, their tables in `alloc`.
    pub(super) fn new(serves: bool, alloc: SharedAlloc<'a>) -> Requests<'a> {
        Requests {
            grant: alloc,
            serves,
            next: 0,
            gets: BTreeMap::new(),
            served: BTreeMap::new(),
            answered: None,
            goaway: None,
            goaway_sent: None,
            unseen: 0,
            #[cfg(test)]
            plant: Plant::None,
            #[cfg(test)]
            sent: Scratch::new(alloc),
        }
    }

    /// The earliest deadline of a request not yet ended.
    pub(super) fn next_deadline(&self) -> Option<Duration> {
        self.gets.values().map(|it| it.request.deadline).min()
    }
}

/// A bug the DST plants to show its oracle catches it (`the_oracle_catches_*`).
#[cfg(test)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Plant {
    None,
    /// A body past its bound is delivered, not refused.
    NoBodyBound,
    /// A connection that ends ends none of its requests.
    NoOutcomeOnClose,
    /// A finished WebTransport stream's [`super::Event::StreamAcked`] comes as its FIN is
    /// handed to QUIC, not when the peer acknowledged it (`h3::tests`'s acknowledgement test).
    AckedAtSent,
}

struct Incoming<'a> {
    id: StreamId,
    head_etag: bool,
    pending: Option<Served<'a>>,
    head: bool,
    remaining: Option<u64>,
    framing: Framing,
}

#[derive(Default)]
struct Framing {
    left: u64,
    data: bool,
    trailers: bool,
}

/// A client's request.
struct Get<'a> {
    request: Request<'a>,
    /// Its stream, once sent; `None` while it waits for the handshake or a stream.
    stream: Option<StreamId>,
    /// Whether it may go before the handshake completes (it came as an [`Early`]).
    may_go_early: bool,
    responded: bool,
    /// None until final HEADERS arrive. A trailer cannot replace the head's ETag.
    head_has_etag: Option<bool>,
    framing: Framing,
    /// Body bytes delivered.
    body: u64,
    /// The most body bytes the answer may have, once its head came.
    most: u64,
    /// The body's exact length, when the asker or the content-length fixes it.
    exact: Option<u64>,
}

/// A request's error with `peer`, its words in `alloc`.
fn request_error<'a>(alloc: SharedAlloc<'a>, peer: SocketAddr, why: fmt::Arguments<'_>) -> Error<'a> {
    error(alloc, Some(peer), Step::Request, why)
}

/// What a handshake that failed says, in the words an asker can act on.
pub(super) struct HandshakeFailure<'r>(pub(super) &'r ConnectionError);

impl fmt::Display for HandshakeFailure<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let alpn = TransportErrorCode::crypto(NO_APPLICATION_PROTOCOL);
        let refused_alpn =
            "the host refused ALPN h3 (TLS no_application_protocol): it does not serve HTTP/3";
        match self.0 {
            ConnectionError::TimedOut => f.write_str(
                "the QUIC handshake timed out: nothing answered over UDP (the host may not serve HTTP/3, or UDP is blocked)",
            ),
            ConnectionError::VersionMismatch => f.write_str(
                "QUIC version negotiation failed: the host speaks no QUIC version this client does",
            ),
            ConnectionError::TransportError(error) if error.code == alpn => {
                f.write_str(refused_alpn)
            }
            ConnectionError::ConnectionClosed(close) if close.error_code == alpn => {
                f.write_str(refused_alpn)
            }
            ConnectionError::TransportError(_) | ConnectionError::ConnectionClosed(_)
            | ConnectionError::ApplicationClosed(_) | ConnectionError::LocallyClosed
            | ConnectionError::Reset => write!(f, "the QUIC handshake failed: {}", self.0),
        }
    }
}

impl<'a> Endpoint<'a> {
    /// Opens a connection for plain requests to `to`, named `server_name` (what TLS checks and
    /// tickets are kept by). A ticket for the name, if one was added, is used: requests asked
    /// with [`Endpoint::request_early`] before the handshake completes go as early data.
    pub fn connect_requests(
        &mut self,
        to: SocketAddr,
        server_name: &str,
    ) -> Result<super::ConnId, Error<'a>> {
        let alloc = self.alloc;
        if !self.can_connect() || server_name.len() > 255 {
            return Err(error(alloc, Some(to), Step::Connect,
                format_args!("endpoint or server name limit exceeded")));
        }
        let id = self.connect_quic(to, server_name, None)?;
        self.drive(id);
        Ok(id)
    }

    /// Asks `request` on connection `conn`. It is sent once the handshake is done (never as
    /// early data: only an [`Early`] may go early), and ends in exactly one
    /// [`Event::RequestEnded`].
    pub fn request(
        &mut self,
        conn: super::ConnId,
        request: Request<'a>,
    ) -> Result<RequestId, Error<'a>> {
        self.ask(conn, request, false)
    }

    /// Asks a GET or HEAD on connection `conn`, as early data when the connection resumed with
    /// a ticket and its handshake is not done; otherwise as [`Endpoint::request`] would.
    pub fn request_early(
        &mut self,
        conn: super::ConnId,
        early: Early<'a>,
    ) -> Result<RequestId, Error<'a>> {
        self.ask(conn, early.into_request(), true)
    }

    /// A test's way to send any request early, past the type that forbids it: what the DST's
    /// third planted bug does.
    #[cfg(test)]
    pub(crate) fn plant_early(
        &mut self,
        conn: super::ConnId,
        request: Request<'a>,
    ) -> Result<RequestId, Error<'a>> {
        self.ask(conn, request, true)
    }

    /// Plants `plant` on connection `conn`.
    #[cfg(test)]
    pub(crate) fn plant(&mut self, conn: super::ConnId, plant: Plant) {
        if let Some(it) = self.conns.get_mut(&conn) {
            it.reqs.plant = plant;
        }
    }

    /// Each request's sends on connection `conn` so far: its number, and whether it went early.
    #[cfg(test)]
    pub(crate) fn sent_log(&self, conn: super::ConnId) -> Scratch<'a, (u64, bool)> {
        match self.conns.get(&conn) {
            Some(it) => it.reqs.sent.clone(),
            None => Scratch::new(self.alloc),
        }
    }

    fn ask(
        &mut self,
        conn: super::ConnId,
        request: Request<'a>,
        may_go_early: bool,
    ) -> Result<RequestId, Error<'a>> {
        let peer = self.peer(conn);
        let alloc = self.alloc;
        let fail = |why: fmt::Arguments<'_>| error(alloc, peer, Step::Request, why);
        let star = request.method == crate::Method::Options && request.path.as_str() == "*";
        if !(valid_target(&request.authority, &request.path)
            || (star && valid_authority(&request.authority)))
        {
            return Err(fail(format_args!("invalid request authority or path")));
        }
        // Each field costs 32 bytes plus its name and value (RFC 9114 §4.2.2).
        let mut size = 160usize.saturating_add(":method:scheme:authority:pathuser-agent".len())
            .saturating_add(request.method.as_str().len()).saturating_add("https".len())
            .saturating_add(USER_AGENT.len());
        if let Some(range) = request.range {
            let header = range.header();
            if header.as_str().is_empty() {
                return Err(fail(format_args!(
                    "{}: a range is at least 1 byte and ends by 2^64",
                    request.object()
                )));
            }
            size = size.saturating_add(32).saturating_add("range".len())
                .saturating_add(header.as_str().len());
        }
        size = size.saturating_add(request.authority.len()).saturating_add(request.path.len());
        if u64::try_from(size).map_or(true, |n| n > frame::MOST_FRAME) {
            return Err(fail(format_args!("request fields too large")));
        }
        self.with(conn, |conn, cx| {
            if conn.side != Side::Client {
                return Err(conn.error(Step::Request, format_args!("a server does not ask requests")));
            }
            if conn.reqs.gets.len() >= super::MOST_STREAMS || cx.events.len() >= super::EVENT_HIGH_WATER {
                return Err(conn.error(Step::Request, format_args!("request queue full")));
            }
            let n = conn.reqs.next;
            conn.reqs.next = n.checked_add(1).ok_or_else(|| {
                conn.error(Step::Request, format_args!("request IDs exhausted"))
            })?;
            let id = RequestId { conn: cx.id, n };
            let get = Get {
                request,
                stream: None,
                may_go_early,
                responded: false,
                head_has_etag: None,
                framing: Framing::default(),
                body: 0,
                most: 0,
                exact: None,
            };
            let inserted = with alloc = conn.alloc.local() { conn.reqs.gets.try_insert(n, get) };
            inserted.map_err(|err| fail(format_args!("cannot store request {n}: {:?}", err.why)))?;
            if let Some(last) = conn.reqs.goaway {
                let why = NotStarted::GoAway { last };
                conn.end_get(n, RequestEnd::NotStarted { why }, cx);
            } else if conn.quic.is_closed() {
                conn.end_get(n, RequestEnd::NotStarted { why: NotStarted::Closing }, cx);
            } else if conn.connected || (may_go_early && conn.quic.has_0rtt()) {
                conn.send_get(n, cx);
            }
            Ok(id)
        })
    }

    /// Cancels a request: its stream is stopped and reset with `H3_REQUEST_CANCELLED`, and it
    /// ends [`RequestEnd::Cancelled`]. One that already ended is left as it ended.
    pub fn cancel(&mut self, request: RequestId) -> Result<(), Error<'a>> {
        self.with(request.conn, |conn, cx| {
            if conn.reqs.gets.contains_key(&request.n) {
                conn.end_get(request.n, RequestEnd::Cancelled, cx);
            }
            Ok(())
        })
    }

    /// Says `bytes` of a request's [`Event::ResponseData`] were taken, so more may be read.
    pub fn consumed_response(&mut self, request: RequestId, bytes: usize) {
        self.with_or(request.conn, || (), |conn, cx| {
            if let Some(id) = conn.reqs.gets.get(&request.n).and_then(|it| it.stream) {
                if let Some(stream) = conn.streams.get_mut(&id) {
                    stream.unconsumed = stream.unconsumed.saturating_sub(bytes);
                    conn.read(id, cx);
                }
            }
        });
    }

    /// Bypass response validation and leave the stream open for the client's STOP_SENDING.
    #[cfg(test)]
    pub(crate) fn raw_response(&mut self, request: RequestId, fields: &[(&str, &str)]) -> StreamId {
        crate::must_ok(self.with(request.conn, |conn, cx| {
            let id = conn.reqs.served.get(&request.n)
                .ok_or_else(|| conn.error(Step::Request, format_args!("unknown test request {}", request.n)))?.id;
            let mut head = Scratch::new(conn.alloc);
            qpack::encode(fields, &mut head);
            conn.send_frame(id, frame::HEADERS, head.as_slice(), cx);
            Ok(id)
        }), "send raw response")
    }

    /// Probe the peer's STOP_SENDING code without adding any response bytes.
    #[cfg(test)]
    pub(crate) fn assert_message_error(&mut self, conn: super::ConnId, id: StreamId) {
        let conn = crate::must_some(self.conns.get_mut(&conn), "connection under test");
        assert_eq!(
            conn.quic.send_stream(id).write(&[]),
            Err(blaze_quic::WriteError::Stopped(h3_code(code::H3_MESSAGE_ERROR)))
        );
    }

    /// A rejected request stops the upload and resets the response on the same stream.
    #[cfg(test)]
    pub(crate) fn assert_request_message_error(&mut self, conn: super::ConnId, id: StreamId) {
        self.assert_message_error(conn, id);
        let conn = crate::must_some(self.conns.get_mut(&conn), "connection under test");
        let mut recv = conn.quic.recv_stream(id);
        let mut chunks = crate::must_ok(recv.read(true), "read rejected request");
        assert_eq!(
            chunks.next(1).err(),
            Some(blaze_quic::ReadError::Reset(h3_code(code::H3_MESSAGE_ERROR)))
        );
        chunks.finalize();
    }

    /// Answers a request this server was handed ([`Event::Request`]): `status`, `headers`
    /// (lowercase names, no pseudo-fields) and `body`, in DATA frames of at most
    /// [`DATA_FRAME`] bytes, then FIN.
    pub fn respond(
        &mut self,
        request: RequestId,
        status: u16,
        headers: &[(&str, &str)],
        body: &[u8],
    ) -> Result<(), Error<'a>> {
        self.with(request.conn, |conn, cx| {
            let alloc = conn.alloc;
            let Some(incoming) = conn.reqs.served.get(&request.n).filter(|it| it.pending.is_none()) else {
                return Err(conn.error(
                    Step::Request,
                    format_args!(
                        "request {} was not handed to this server, or was answered",
                        request.n
                    ),
                ));
            };
            let id = incoming.id;
            let Some(stream) = conn.streams.get_mut(&id) else {
                return Err(conn.error(
                    Step::Request,
                    format_args!("request {}'s client cancelled it", request.n),
                ));
            };
            let mut regular = Regular::default();
            let mut size = 35usize.saturating_add(":status".len());
            if headers.len() >= qpack::MOST_FIELDS || !(200..=599).contains(&status) {
                return Err(conn.error(Step::Request, format_args!("invalid response status or field count")));
            }
            for &(name, value) in headers {
                size = size.saturating_add(32).saturating_add(name.len()).saturating_add(value.len());
                if u64::try_from(size).map_or(true, |n| n > frame::MOST_FRAME) || !regular.add(name, value)
                    || name == "te"
                {
                    return Err(conn.error(Step::Request, format_args!("invalid response field")));
                }
            }
            let length = regular.length;
            let metadata = incoming.head || status == 304;
            if ((metadata || matches!(status, 204 | 205)) && !body.is_empty())
                || (status == 204 && length.is_some())
                || (status == 205 && length.is_some_and(|n| n != 0))
                || body.len() > super::MOST_SEND
                || (!metadata && length.is_some_and(|n| usize::try_from(n) != Ok(body.len())))
            {
                return Err(conn.error(Step::Request, format_args!("invalid response body length")));
            }
            let peer = conn.peer;
            let reserve = |why| request_error(alloc, peer, format_args!("cannot buffer response on {id}: {why:?}"));
            let mut digits = FixedString::<3>::new();
            fmt::write(&mut digits, format_args!("{status}")).map_err(|why|
                request_error(alloc, peer, format_args!("cannot encode response status: {why}")))?;
            let mut fields = Scratch::new(alloc);
            fields.try_reserve(headers.len().saturating_add(1)).map_err(reserve)?;
            fields.push((":status", digits.as_str()));
            fields.extend_from_slice(headers);
            let mut head = Scratch::new(alloc);
            head.try_reserve(size.saturating_add(2)).map_err(reserve)?;
            qpack::encode(fields.as_slice(), &mut head);
            // A HEADERS frame and one frame per DATA chunk. Each carries two QUIC integers.
            let overhead = body.len().div_ceil(DATA_FRAME).saturating_add(1).saturating_mul(16);
            stream.out.try_reserve(head.len().saturating_add(body.len()).saturating_add(overhead))
                .map_err(reserve)?;
            with alloc = conn.alloc.local() { conn.reqs.served.remove(&request.n); }
            frame::put(&mut stream.out, frame::HEADERS, head.as_slice());
            for chunk in body.chunks(DATA_FRAME) {
                frame::put(&mut stream.out, frame::DATA, chunk);
            }
            stream.fin = true;
            conn.flush(id, cx);
            Ok(())
        })
    }

    /// Sends a server's GOAWAY on connection `conn`: requests the client opened so far are
    /// still answered, later ones are refused with `H3_REQUEST_REJECTED`.
    pub fn go_away(&mut self, conn: super::ConnId) -> Result<(), Error<'a>> {
        self.with(conn, |conn, cx| {
            if conn.side != Side::Server {
                return Err(
                    conn.error(Step::Request, format_args!("only a server sends GOAWAY here"))
                );
            }
            if conn.reqs.goaway_sent.is_some() {
                return Ok(());
            }
            let last = conn.reqs.unseen;
            if last > varint::MAX {
                return Err(conn.error(Step::Request, format_args!("no higher GOAWAY stream ID")));
            }
            let Some(control) =
                conn.streams.iter().find(|(_, it)| it.kind == Kind::Control).map(|(id, _)| *id)
            else {
                return Err(
                    conn.error(Step::Request, format_args!("the control stream is not open yet"))
                );
            };
            let mut payload = Scratch::new(conn.alloc);
            let reserve = |why| request_error(conn.alloc, conn.peer, format_args!("cannot buffer GOAWAY: {why:?}"));
            payload.try_reserve(varint::len(last)).map_err(reserve)?;
            varint::put(&mut payload, last);
            let Some(stream) = conn.streams.get_mut(&control) else {
                return Err(conn.error(Step::Request, format_args!("control stream disappeared")));
            };
            stream.out.try_reserve(payload.len().saturating_add(16)).map_err(reserve)?;
            conn.reqs.goaway_sent = Some(last);
            conn.send_frame(control, frame::GOAWAY, payload.as_slice(), cx);
            Ok(())
        })
    }

    /// Import a saved ticket. Legacy tickets and tickets from a different server name
    /// or trust policy are treated as expired, so they cannot enable early data.
    pub fn add_ticket(&mut self, ticket: &Ticket<'_>) -> Result<(), Error<'a>> {
        let Some(client) = self.client.as_mut() else {
            return Err(error(
                self.alloc,
                None,
                Step::Config,
                format_args!("this endpoint was made without a ClientConfig, so it keeps no ticket"),
            ));
        };
        client.tickets.add(ticket, self.alloc)
    }
}

impl<'a> Conn<'a> {
    /// Puts request `n` on a new stream, if the peer allows one now ([`Conn::send_waiting`]
    /// tries again as it does).
    fn send_get(&mut self, n: u64, cx: &mut Cx<'_, 'a>) {
        let alloc = self.alloc;
        let Some(get) = self.reqs.gets.get(&n) else { return };
        if get.stream.is_some() {
            return;
        }
        let Some(id) = self.quic.streams().open(Dir::Bi) else { return };
        #[cfg(test)]
        let early = !self.connected;
        let request = &get.request;
        let range = request.range.map(|it| it.header());
        let mut fields = Scratch::new(alloc);
        if let Err(why) = fields.try_reserve(6) {
            drop(fields);
            return self.fail(code::H3_EXCESSIVE_LOAD, Step::Request,
                format_args!("cannot buffer request {n} fields: {why:?}"), cx);
        }
        fields.push((":method", request.method.as_str()));
        fields.push((":scheme", "https"));
        fields.push((":authority", request.authority.as_str()));
        fields.push((":path", request.path.as_str()));
        if let Some(range) = &range {
            fields.push(("range", range.as_str()));
        }
        fields.push(("user-agent", USER_AGENT));
        let mut head = Scratch::new(alloc);
        let size = fields.as_slice().iter().fold(2usize, |len, (name, value)|
            len.saturating_add(name.len()).saturating_add(value.len()).saturating_add(32));
        if let Err(why) = head.try_reserve(size) {
            drop(fields);
            return self.fail(code::H3_EXCESSIVE_LOAD, Step::Request,
                format_args!("cannot encode request {n}: {why:?}"), cx);
        }
        qpack::encode(fields.as_slice(), &mut head);
        drop(fields);
        let mut stream = Stream::new(Kind::Get(n), alloc);
        if let Err(why) = stream.out.try_reserve(head.len().saturating_add(16)) {
            return self.fail(code::H3_EXCESSIVE_LOAD, Step::Request,
                format_args!("cannot queue request {n}: {why:?}"), cx);
        }
        frame::put(&mut stream.out, frame::HEADERS, head.as_slice());
        stream.fin = true;
        let inserted = with alloc = self.alloc.local() { self.streams.try_insert(id, stream) };
        if let Err(err) = inserted {
            return self.fail(code::H3_EXCESSIVE_LOAD, Step::Request,
                format_args!("cannot store request stream {id}: {:?}", err.why), cx);
        }
        if let Some(get) = self.reqs.gets.get_mut(&n) {
            get.stream = Some(id);
        }
        #[cfg(test)]
        self.reqs.sent.push((n, early));
        self.flush(id, cx);
    }

    /// Sends the requests that wait, in the order asked, as far as the peer allows streams
    /// and the handshake allows them (only those that may go early go before it).
    pub(super) fn send_waiting(&mut self, cx: &mut Cx<'_, 'a>) {
        let mut after = None;
        while let Some(n) = next_matching(&self.reqs.gets, after, |get| {
            get.stream.is_none() && (self.connected || (get.may_go_early && self.quic.has_0rtt()))
        }) {
            after = Some(n);
            self.send_get(n, cx);
            if self.failed.is_some() || self.reqs.gets.get(&n).is_some_and(|it| it.stream.is_none()) {
                // No stream allowed: the rest wait for StreamsAvailable.
                return;
            }
        }
    }

    /// The handshake completed. If the server refused this client's early data, blaze-quic
    /// has discarded every stream this side opened and will hand their IDs out again: each
    /// request that went early loses its stream and is sent again, once. This is QUIC's own
    /// rule for rejected 0-RTT (RFC 9001, 4.6.2: the client resends what the server never
    /// processed), not a retry: the server saw none of it, and no answer was lost.
    pub(super) fn requests_connected(&mut self) {
        if self.side != Side::Client || !self.quic.has_0rtt() || self.quic.accepted_0rtt() {
            return;
        }
        let side = self.side;
        with alloc = self.alloc.local() { self.streams.retain(|id, _| id.initiator() != side); }
        for get in self.reqs.gets.values_mut() {
            // connected() rejects duplicate handshake completion before this transition.
            get.stream = None;
        }
    }

    /// Ends request `n` with `end`: its stream, if open, is stopped and reset with
    /// `H3_REQUEST_CANCELLED` (its answer is not wanted) and forgotten.
    pub(super) fn end_get(&mut self, n: u64, end: RequestEnd<'a>, cx: &mut Cx<'_, 'a>) {
        self.finish_get(n, end, code::H3_REQUEST_CANCELLED, cx);
    }

    fn finish_get(&mut self, n: u64, end: RequestEnd<'a>, reason: u64, cx: &mut Cx<'_, 'a>) {
        let removed = with alloc = self.alloc.local() { self.reqs.gets.remove(&n) };
        let Some(get) = removed else { return };
        if let Some(id) = get.stream
            && let Some(stream) = (with alloc = self.alloc.local() { self.streams.remove(&id) })
        {
            let cancelled = h3_code(reason);
            if stream.recv_open {
                self.stop_recv(id, cancelled);
            }
            if !stream.finished || stream.out_at < stream.out.len() {
                self.reset_send(id, cancelled);
            }
        }
        cx.emit(Event::RequestEnded { request: RequestId { conn: cx.id, n }, end });
    }

    /// The connection is over: each request still in flight ends, as not started when it was
    /// never sent or the server's GOAWAY excluded it, and as lost otherwise.
    pub(super) fn end_requests(&mut self, error: &Error<'a>, cx: &mut Cx<'_, 'a>) {
        #[cfg(test)]
        if self.reqs.plant == Plant::NoOutcomeOnClose {
            return;
        }
        while let Some((&n, get)) = self.reqs.gets.first_key_value() {
            let end = match (get.stream, self.reqs.goaway) {
                (None, Some(_) | None) => RequestEnd::NotStarted { why: NotStarted::Unsent(error.clone()) },
                (Some(id), Some(last)) if !get.responded && u64::from(id) >= last => {
                    RequestEnd::NotStarted { why: NotStarted::GoAway { last } }
                }
                (Some(_), Some(_) | None) => RequestEnd::Lost(error.clone()),
            };
            self.end_get(n, end, cx);
        }
        with alloc = self.alloc.local() { self.reqs.served.clear(); }
    }

    /// Ends each request whose deadline is past.
    pub(super) fn request_deadlines(&mut self, cx: &mut Cx<'_, 'a>) {
        let mut after = None;
        while let Some(n) = next_matching(&self.reqs.gets, after, |get| get.request.deadline <= cx.now) {
            after = Some(n);
            self.end_get(n, RequestEnd::TimedOut, cx);
        }
    }

    /// The server's GOAWAY came, naming the first stream it did not start (`last`).
    pub(super) fn goaway_came(&mut self, last: u64, cx: &mut Cx<'_, 'a>) {
        if self.side == Side::Client && last % 4 != 0 {
            return self.fail(code::H3_ID_ERROR, Step::Request,
                format_args!("GOAWAY {last} is not a request stream ID"), cx);
        }
        let before = self.reqs.goaway;
        if before.is_some_and(|before| last > before) {
            return self.fail(
                code::H3_ID_ERROR,
                Step::Request,
                format_args!("a GOAWAY's stream ID rose from {before:?} to {last}"),
                cx,
            );
        }
        if self.reqs.answered.is_some_and(|id| id >= last) {
            return self.fail(code::H3_ID_ERROR, Step::Request,
                format_args!("GOAWAY {last} excludes an answered request"), cx);
        }
        self.reqs.goaway = Some(last);
        if self.side != Side::Client {
            // A client's GOAWAY names push IDs, and no push is ever allowed here.
            return;
        }
        let mut after = None;
        while let Some(n) = next_matching(&self.reqs.gets, after, |get| {
            get.stream.map_or(true, |id| u64::from(id) >= last)
        }) {
            after = Some(n);
            self.end_get(n, RequestEnd::NotStarted { why: NotStarted::GoAway { last } }, cx);
        }
    }

    /// Only move an incomplete suffix once per read. DATA and extension frames
    /// stream through without buffering their declared lengths.
    fn message_frames(&mut self, id: StreamId, n: u64, cx: &mut Cx<'_, 'a>) {
        let (alloc, peer) = (self.alloc, self.peer);
        let Some(stream) = self.streams.get_mut(&id) else { return };
        let mut input = core::mem::replace(&mut stream.inbuf, Scratch::new(alloc));
        let mut at = 0usize;
        while at < input.len() && self.failed.is_none() {
            let Some(stream) = self.streams.get_mut(&id) else { return };
            let framing = match self.side {
                Side::Client => {
                    let Some(get) = self.reqs.gets.get_mut(&n) else { return };
                    &mut get.framing
                }
                Side::Server => {
                    let Some(incoming) = self.reqs.served.get_mut(&n) else { return };
                    &mut incoming.framing
                }
            };
            if framing.left != 0 {
                let Ok(remaining) = u64::try_from(input.len().saturating_sub(at)) else {
                    return self.fail(code::H3_EXCESSIVE_LOAD, Step::Request,
                        format_args!("input size exceeds stream offset range"), cx);
                };
                let count = framing.left.min(remaining);
                let Ok(take) = usize::try_from(count) else {
                    return self.fail(code::H3_EXCESSIVE_LOAD, Step::Request,
                        format_args!("chunk length exceeds address space"), cx);
                };
                let end = at.saturating_add(take);
                let Some(bytes) = input.as_slice().get(at..end) else {
                    return self.fail(code::H3_FRAME_ERROR, Step::Request,
                        format_args!("invalid DATA range on stream {id}"), cx);
                };
                framing.left = framing.left.saturating_sub(count);
                at = end;
                if !framing.data || self.side == Side::Server {
                    continue;
                }
                let Some(get) = self.reqs.gets.get_mut(&n) else { return };
                // The entire DATA frame was checked against the body budget at its header.
                if cx.events.len() >= super::EVENT_HIGH_WATER {
                    return self.fail(code::H3_EXCESSIVE_LOAD, Step::Request,
                        format_args!("response event queue full"), cx);
                }
                let mut payload = Vec::new_in(alloc);
                if let Err(why) = payload.try_extend_from_slice(bytes) {
                    return self.fail(code::H3_EXCESSIVE_LOAD, Step::Request,
                        format_args!("cannot buffer response on stream {id}: {why:?}"), cx);
                }
                get.body = get.body.saturating_add(count);
                stream.unconsumed = stream.unconsumed.saturating_add(take);
                cx.emit(Event::ResponseData {
                    request: RequestId { conn: cx.id, n },
                    bytes: payload,
                });
                continue;
            }
            let Some((ty, a)) = input.as_slice().get(at..).and_then(varint::get) else { break };
            let Some(mid) = super::frame_end(at, a, input.len()) else {
                return self.fail(code::H3_FRAME_ERROR, Step::Request,
                    format_args!("invalid frame type width on stream {id}"), cx);
            };
            let Some((len, b)) = input.as_slice().get(mid..).and_then(varint::get) else { break };
            let Some(start) = super::frame_end(mid, b, input.len()) else {
                return self.fail(code::H3_FRAME_ERROR, Step::Request,
                    format_args!("invalid frame length width on stream {id}"), cx);
            };
            if frame::reserved(ty)
                || matches!(ty, frame::SETTINGS | frame::GOAWAY | frame::MAX_PUSH_ID
                    | frame::CANCEL_PUSH | frame::PUSH_PROMISE | frame::WEBTRANSPORT_STREAM)
                || (framing.trailers && matches!(ty, frame::DATA | frame::HEADERS))
            {
                return self.fail(code::H3_FRAME_UNEXPECTED, Step::Request,
                    format_args!("unexpected frame {ty:#x} on request stream {id}"), cx);
            }
            if ty == frame::HEADERS {
                let len = match usize::try_from(len) {
                    Ok(n) if len <= frame::MOST_FRAME => n,
                    Ok(_) | Err(_) => return self.fail(code::H3_EXCESSIVE_LOAD, Step::Request,
                        format_args!("HEADERS of {len} bytes on stream {id}"), cx),
                };
                let Some(end) = start.checked_add(len) else {
                    return self.fail(code::H3_EXCESSIVE_LOAD, Step::Request,
                        format_args!("HEADERS offset overflow on stream {id}"), cx);
                };
                let Some(block) = input.as_slice().get(start..end) else { break };
                at = end;
                match self.side {
                    Side::Client => self.head_came(n, block, cx),
                    Side::Server => {
                        framing.trailers = true;
                        match qpack::decode(block, alloc) {
                            Ok(fields) => {
                                let Some(incoming) = self.reqs.served.get(&n) else { return };
                                if !valid_trailers(&fields, incoming.head_etag) {
                                    return self.reject_message(id, n, cx);
                                }
                            }
                            Err(why) if why.code() == code::H3_MESSAGE_ERROR => {
                                self.reject_stream(id, why.code());
                                with alloc = self.alloc.local() { self.reqs.served.remove(&n); }
                                let error = self.error(Step::Request, format_args!("stream {id}: {why}"));
                                cx.emit(Event::Refused { peer: self.peer, error });
                                return;
                            }
                            Err(why) => return self.fail(why.code(),
                                Step::Request, format_args!("{why}"), cx),
                        }
                    }
                }
                continue;
            }
            at = start;
            framing.left = len;
            framing.data = ty == frame::DATA;
            if framing.data {
                match self.side {
                    Side::Client => {
                        let Some(get) = self.reqs.gets.get(&n) else { return };
                        if get.head_has_etag.is_none() {
                            return self.fail(code::H3_FRAME_UNEXPECTED, Step::Request,
                                format_args!("DATA before final HEADERS on stream {id}"), cx);
                        }
                        // Reject an overlong frame before delivering even its first fragment.
                        let past = get.body.checked_add(len).map_or(true, |end| end > get.most);
                        #[cfg(test)]
                        let past = past && self.reqs.plant != Plant::NoBodyBound;
                        if past {
                            let error = request_error(alloc, peer, format_args!(
                                "{}: the body ran past the {} bytes it may have",
                                get.request.object(), get.most
                            ));
                            return self.end_get(n, RequestEnd::Failed(error), cx);
                        }
                    }
                    Side::Server => {
                        let Some(incoming) = self.reqs.served.get_mut(&n) else { return };
                        if let Some(remaining) = incoming.remaining {
                            let Some(left) = remaining.checked_sub(len) else {
                                return self.reject_message(id, n, cx);
                            };
                            incoming.remaining = Some(left);
                        }
                    }
                }
            }
        }
        if let Some(stream) = self.streams.get_mut(&id) {
            input.discard_prefix(at);
            stream.inbuf = input;
        }
    }

    pub(super) fn get_frames(&mut self, id: StreamId, n: u64, cx: &mut Cx<'_, 'a>) {
        self.message_frames(id, n, cx);
    }

    /// A HEADERS frame came on request `n`'s stream: the answer's head (after any 1xx), or
    /// trailers, which nothing here reads.
    fn head_came(&mut self, n: u64, block: &[u8], cx: &mut Cx<'_, 'a>) {
        let (alloc, peer) = (self.alloc, self.peer);
        let fields = match qpack::decode(block, alloc) {
            Ok(it) => it,
            Err(why) if why.code() == code::H3_MESSAGE_ERROR => {
                let error = request_error(alloc, peer, format_args!("request {n}: malformed response headers: {why}"));
                return self.finish_get(n, RequestEnd::Failed(error), why.code(), cx);
            }
            Err(why) => {
                return self.fail(
                    why.code(),
                    Step::Request,
                    format_args!("{why}"),
                    cx,
                );
            }
        };
        let Some(get) = self.reqs.gets.get_mut(&n) else { return };
        get.responded = true;
        self.reqs.answered = self.reqs.answered.max(get.stream.map(u64::from));
        if let Some(has_etag) = get.head_has_etag {
            if !valid_trailers(&fields, has_etag) {
                let error = request_error(alloc, peer,
                    format_args!("{}: invalid trailers", get.request.object()));
                return self.finish_get(n, RequestEnd::Failed(error), code::H3_MESSAGE_ERROR, cx);
            }
            get.framing.trailers = true;
            return;
        }
        let Some((status, mut content_length)) = valid_response(&fields) else {
            let error = request_error(alloc, peer,
                format_args!("{}: malformed response headers", get.request.object()));
            return self.finish_get(n, RequestEnd::Failed(error), code::H3_MESSAGE_ERROR, cx);
        };
        if status < 200 {
            return;
        }
        let field = |name: &str| fields.get(name).map(|text| String::try_from_str_in(text, alloc)).transpose();
        let build = || -> Result<ResponseHead<'a>, blaze_own::AllocFailure> {
            Ok(ResponseHead {
                status,
                content_length,
                content_range: field("content-range")?,
                etag: field("etag")?,
            })
        };
        let head = match build() {
            Ok(head) => head,
            Err(why) => return self.fail(code::H3_EXCESSIVE_LOAD, Step::Request,
                format_args!("cannot store response fields for request {n}: {why:?}"), cx),
        };
        let request = RequestId { conn: cx.id, n };
        get.head_has_etag = Some(head.etag.is_some());
        cx.emit(Event::ResponseHead { request, head });
        if !(200..=299).contains(&status) {
            // Its body is not read: the status is the answer.
            return self.end_get(n, RequestEnd::Done, cx);
        }
        if get.request.method == crate::Method::Head {
            get.most = 0;
            get.exact = None;
            return;
        }
        if matches!(status, 204 | 205) {
            content_length = Some(0);
        }
        let (most, exact) = match get.request.length {
            Length::Exactly(it) => (it, Some(it)),
            Length::AtMost(it) => (it, None),
        };
        let object = get.request.object();
        let refused = match (content_length, exact) {
            (Some(said), Some(asked)) if said != asked => Some(request_error(
                alloc,
                peer,
                format_args!(
                    "{object}: the answer's content-length is {said}, and {asked} bytes were asked"
                ),
            )),
            (Some(said), None) if said > most => Some(request_error(
                alloc,
                peer,
                format_args!(
                    "{object}: the answer's content-length is {said}, past the {most} bytes it may have"
                ),
            )),
            (None | Some(_), None | Some(_)) => None,
        };
        if let Some(error) = refused {
            return self.end_get(n, RequestEnd::Failed(error), cx);
        }
        get.most = content_length.unwrap_or(most);
        get.exact = content_length.or(exact);
    }

    /// Request `n`'s stream ended (`end`), after all it had was parsed.
    pub(super) fn get_ended(&mut self, n: u64, end: End, cx: &mut Cx<'_, 'a>) {
        let (alloc, peer) = (self.alloc, self.peer);
        let Some(get) = self.reqs.gets.get(&n) else { return };
        let object = get.request.object();
        let failed = |why: fmt::Arguments<'_>| RequestEnd::Failed(request_error(alloc, peer, why));
        let partial = get.stream.and_then(|id| self.streams.get(&id))
            .is_some_and(|stream| !stream.inbuf.is_empty());
        if matches!(end, End::Fin) && (partial || get.framing.left != 0) {
            let error = request_error(alloc, peer, format_args!("{object}: stream ended inside a frame"));
            self.end_get(n, RequestEnd::Failed(error.clone()), cx);
            return self.fail_with(code::H3_FRAME_ERROR, error, cx);
        }
        let outcome = match end {
            End::Reset(code::H3_REQUEST_REJECTED) if !get.responded => {
                RequestEnd::NotStarted { why: NotStarted::Rejected }
            }
            End::Reset(code) => RequestEnd::Reset { code },
            End::Fin => match (get.head_has_etag, get.exact) {
                (None, Some(_) | None) => {
                    failed(format_args!("{object}: the stream ended before the answer's head"))
                }
                (Some(_), Some(exact)) if get.body != exact => failed(format_args!(
                    "{object}: the body ended at {} bytes, and {exact} were expected",
                    get.body
                )),
                (Some(_), Some(_) | None) => RequestEnd::Done,
            },
        };
        self.end_get(n, outcome, cx);
    }

    /// A server's request stream sent HEADERS that are not a WebTransport CONNECT: it is the
    /// asker's ([`Event::Request`]), or refused when this server sent a GOAWAY that excludes
    /// it. `false` when this server does not serve requests (the caller answers 400 or 501).
    pub(super) fn serve_came(
        &mut self,
        id: StreamId,
        fields: &qpack::Section<'_, 'a>,
        remaining: Option<u64>,
        cx: &mut Cx<'_, 'a>,
    ) -> bool {
        if !self.reqs.serves {
            return false;
        }
        let alloc = self.alloc;
        let field = |name: &str| fields.get(name);
        let (Some(method), Some(_), Some(authority), Some(path)) =
            (field(":method"), field(":scheme"), field(":authority").or_else(|| field("host")), field(":path"))
        else {
            return false;
        };
        if self.reqs.goaway_sent.is_some_and(|last| u64::from(id) >= last) {
            self.reject_stream(id, code::H3_REQUEST_REJECTED);
            return true;
        }
        let n = self.reqs.next;
        // A server assigns at most one request per client bidirectional stream
        // (at most 2^60 streams over the connection's lifetime).
        let Some(next) = n.checked_add(1) else {
            self.fail(code::H3_EXCESSIVE_LOAD, Step::Request,
                format_args!("request IDs exhausted"), cx);
            return true;
        };
        let owned = |text: &str| String::try_from_str_in(text, alloc);
        let build = || -> Result<Served<'a>, blaze_own::AllocFailure> {
            Ok(Served {
                peer: self.peer,
                method: owned(method)?,
                authority: owned(authority)?,
                path: owned(path)?,
                range: field("range").map(owned).transpose()?,
                early: !self.connected,
            })
        };
        let served = match build() {
            Ok(served) => served,
            Err(why) => {
                self.fail(code::H3_EXCESSIVE_LOAD, Step::Request,
                    format_args!("cannot store request fields on stream {id}: {why:?}"), cx);
                return true;
            }
        };
        // The application only sees the request after FIN. A sender waiting for
        // permission to send its body needs an interim response before then.
        let mut interim = Scratch::new(alloc);
        if remaining != Some(0)
            && self.streams.get(&id).is_some_and(|stream| stream.recv_open)
            && fields.iter().any(|(name, value)| name == "expect" && value.eq_ignore_ascii_case("100-continue"))
        {
            // Two prefix bytes and at most two bytes for the static table index.
            if let Err(why) = interim.try_reserve(4) {
                self.fail(code::H3_EXCESSIVE_LOAD, Step::Request,
                    format_args!("cannot buffer 100 Continue on stream {id}: {why:?}"), cx);
                return true;
            }
            qpack::encode(&[(":status", "100")], &mut interim);
        }
        let incoming = Incoming {
            id,
            head_etag: fields.get("etag").is_some(),
            pending: Some(served),
            head: method == "HEAD",
            remaining,
            framing: Framing::default(),
        };
        let inserted = with alloc = self.alloc.local() { self.reqs.served.try_insert(n, incoming) };
        if let Err(err) = inserted {
            self.fail(code::H3_EXCESSIVE_LOAD, Step::Request,
                format_args!("cannot store request on stream {id}: {:?}", err.why), cx);
            return true;
        }
        self.reqs.next = next;
        if let Some(stream) = self.streams.get_mut(&id) {
            stream.kind = Kind::Serve(n);
            stream.inbuf.clear();
        }
        if !interim.is_empty() {
            self.send_frame(id, frame::HEADERS, interim.as_slice(), cx);
        }
        true
    }

    fn reject_message(&mut self, id: StreamId, n: u64, cx: &mut Cx<'_, 'a>) {
        self.reject_stream(id, code::H3_MESSAGE_ERROR);
        with alloc = self.alloc.local() { self.reqs.served.remove(&n); }
        let error = self.error(Step::Request, format_args!("malformed request on stream {id}"));
        cx.emit(Event::Refused { peer: self.peer, error });
    }

    /// The server API has no request-body event. Drain DATA without storing it and
    /// hand the request to the application only once framing and length agree.
    pub(super) fn serve_frames(&mut self, id: StreamId, n: u64, cx: &mut Cx<'_, 'a>) {
        self.message_frames(id, n, cx);
        if self.failed.is_some() {
            return;
        }
        let Some(stream) = self.streams.get(&id) else { return };
        let Some(end) = stream.ended else { return };
        if let End::Reset(_) = end {
            self.reset_send(id, h3_code(code::H3_REQUEST_CANCELLED));
            with alloc = self.alloc.local() {
                self.reqs.served.remove(&n);
                self.streams.remove(&id);
            }
            return;
        }
        let Some(incoming) = self.reqs.served.get_mut(&n) else { return };
        if !stream.inbuf.is_empty() || incoming.framing.left != 0 {
            return self.fail(code::H3_FRAME_ERROR, Step::Request,
                format_args!("stream {id} ended inside a request frame"), cx);
        }
        if incoming.remaining.is_some_and(|left| left != 0) {
            return self.reject_message(id, n, cx);
        }
        if let Some(served) = incoming.pending.take() {
            cx.emit(Event::Request { request: RequestId { conn: cx.id, n }, served });
        }
    }

    /// A client opened bidirectional stream `id` on this server.
    pub(super) fn seen_bidi(&mut self, id: StreamId) {
        self.reqs.unseen = self.reqs.unseen.max(u64::from(id).saturating_add(4));
    }

    /// A served stream both of whose sides are over is forgotten, and its request with it.
    pub(super) fn forget_served(&mut self, id: StreamId, n: u64) {
        let Some(stream) = self.streams.get(&id) else { return };
        if stream.finished && !stream.recv_open {
            with alloc = self.alloc.local() {
                self.streams.remove(&id);
                self.reqs.served.remove(&n);
            }
        }
    }
}
