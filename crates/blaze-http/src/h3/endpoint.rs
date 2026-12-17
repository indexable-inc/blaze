//! Native sans-IO HTTP/3 & WebTransport core over `blaze-quic`'s endpoint and connections:
//! HTTP/3's control streams, the extended CONNECT of WebTransport sessions, their streams and
//! their datagrams. Everything of the core's own (its tables and queues, stream buffers, events,
//! errors) is in the `SharedAlloc` its maker hands [`Endpoint::new`]: events cross to the
//! asker's thread.
//!
//! A synchronous state machine: datagrams, asks and the time go in; datagrams, events and the
//! next deadline come out (the driver contract is in [`super`]). Plain HTTP/3 requests on the
//! same connections are [`requests`]'.

#![blaze::sans_io]

mod requests;

#[cfg(test)]
pub(crate) use requests::Plant;

use core::{fmt, time::Duration};
// Spelled whole: the address type only, no IO; the `sans-io-core` lint reads a grouped `net::` as a bare (std's) head.
use core::net::SocketAddr;
use std::time::Instant;

use blaze_own::{
    DropWith, FixedString, FixedVec, LinearGuard, SharedAlloc, String, Vec,
    cap::{self, BTreeMap, VecDeque},
    replace_linear,
};
use blaze_quic::{
    ConnectionError, ConnectionHandle, DatagramEvent, Dir, EndpointConfig, FinishError, ReadError,
    Side, StreamEvent, StreamId, TransportErrorCode, VarInt, WriteError,
};

use crate::Scratch;
use super::{
    ClientConfig, Error, ServerConfig, Step, Ticket, config,
    frame::{self, Settings, code},
    qpack,
    request::{RequestEnd, RequestId, ResponseHead, Served},
    varint,
};

/// How long after the handshake the peer's SETTINGS may take.
pub const SETTINGS_WAIT: Duration = Duration::from_secs(10);
/// How long after a session closes its connection waits for the close to be acknowledged
/// before it is closed anyway.
pub const LINGER: Duration = Duration::from_secs(1);
/// The most bytes of a WebTransport stream the core reads ahead of its asker.
pub const WINDOW: usize = 256 << 10;
/// The most WebTransport streams one connection holds for sessions not yet open.
pub const MOST_HELD: usize = 16;
/// Local admission limits. Leave room for terminal events from admitted work
/// after the event high-water mark stops new input.
pub(crate) const MOST_CONNECTIONS: usize = 1024;
pub(crate) const MOST_STREAMS: usize = 4096;
pub(crate) const MOST_SEND: usize = 64 << 20;
const EVENT_HIGH_WATER: usize = 16_384;
const MOST_TRANSMITS: usize = 4096;

/// A frame or capsule header has at most two eight-byte varints. Retain
/// at most one partial unit before adding a new read.
fn fits_buffer(retained: usize, incoming: usize, batch: usize) -> bool {
    incoming <= batch && u64::try_from(retained)
        .is_ok_and(|n| n <= frame::MOST_FRAME.saturating_add(16))
}

fn frame_end(at: usize, len: usize, available: usize) -> Option<usize> {
    at.checked_add(len).filter(|&end| end > at && end <= available)
}

/// A connection, numbered by the core; never reused.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ConnId(pub u64);

/// A WebTransport session: its connection and the ID of its CONNECT stream.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct SessionId {
    pub conn: ConnId,
    pub stream: u64,
}

/// A stream: its connection and its QUIC stream ID.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct StreamRef {
    pub conn: ConnId,
    pub stream: u64,
}

impl StreamRef {
    /// Which ways the stream carries bytes.
    pub fn direction(self) -> Direction {
        if self.stream & 0x2 == 0 { Direction::Bi } else { Direction::Uni }
    }
}

/// Which ways a stream carries bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Direction {
    /// Both ways.
    Bi,
    /// From its opener to its peer only.
    Uni,
}

impl Direction {
    fn quic(self) -> Dir {
        match self {
            Direction::Bi => Dir::Bi,
            Direction::Uni => Dir::Uni,
        }
    }
}

/// A UDP datagram to send.
#[derive(Debug)]
pub struct Transmit {
    pub to: SocketAddr,
    /// Driver boundary: UDP datagram bytes serialized by `blaze-quic`.
    pub bytes: std::vec::Vec<u8>,
}

/// A WebTransport CONNECT as the server's asker sees it, in the endpoint's allocator.
#[derive(Clone)]
pub struct SessionRequest<'a> {
    pub peer: SocketAddr,
    pub authority: String<SharedAlloc<'a>>,
    /// `:path`, with the query.
    pub path: String<SharedAlloc<'a>>,
    pub origin: Option<String<SharedAlloc<'a>>>,
    pub user_agent: Option<String<SharedAlloc<'a>>>,
    /// Every field, pseudo-fields too, in the order sent.
    pub headers: Scratch<'a, (String<SharedAlloc<'a>>, String<SharedAlloc<'a>>)>,
}

impl fmt::Debug for SessionRequest<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SessionRequest")
            .field("peer", &self.peer)
            .field("header_count", &self.headers.len())
            .finish_non_exhaustive()
    }
}

#[test]
fn session_request_debug_omits_headers_and_query() {
    let alloc = blaze_own::testing::heap().shared();
    let text = |value: &str| String::from_str_in(value, alloc);
    let mut headers = Scratch::new(alloc);
    headers.push((text("authorization"), text("Bearer private-token")));
    let request = SessionRequest {
        peer: SocketAddr::from(([127, 0, 0, 1], 443)),
        authority: text("example.test"),
        path: text("/?private-query"),
        origin: None,
        user_agent: None,
        headers,
    };
    assert!(!blaze_own::text::format(alloc, core::format_args!("{request:?}")).contains("private"));
}

/// How a session ended.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Closed<'a> {
    /// The server answered the CONNECT with this status.
    Refused { status: u16 },
    /// The peer closed it (CLOSE_WEBTRANSPORT_SESSION, or FIN as code 0).
    ByPeer { code: u32, reason: String<SharedAlloc<'a>> },
    /// This side closed it.
    Local { code: u32, reason: String<SharedAlloc<'a>> },
    /// Its connection or its CONNECT stream failed.
    Failed(Error<'a>),
}

impl fmt::Display for Closed<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Closed::Refused { status } => {
                write!(f, "the server refused the session with status {status}")
            }
            Closed::ByPeer { code, reason } => {
                write!(f, "the peer closed the session with code {code}: {reason:?}")
            }
            Closed::Local { code, reason } => {
                write!(f, "the session was closed here with code {code}: {reason:?}")
            }
            Closed::Failed(error) => write!(f, "{error}"),
        }
    }
}

/// What the core tells its asker, in the endpoint's allocator.
#[derive(Debug)]
pub enum Event<'a> {
    /// A WebTransport CONNECT: answer it with [`Endpoint::accept`] or [`Endpoint::refuse`].
    SessionRequest { session: SessionId, request: SessionRequest<'a> },
    /// The server accepted this client's session.
    SessionOpened { session: SessionId },
    /// The session ended; its streams have had their last event.
    SessionClosed { session: SessionId, closed: Closed<'a> },
    /// The peer opened a stream in an open session.
    StreamOpened { session: SessionId, stream: StreamRef },
    /// Bytes of a stream: say them taken with [`Endpoint::consumed`].
    StreamData { stream: StreamRef, bytes: Scratch<'a, u8> },
    /// The peer finished its side of the stream.
    StreamFinished { stream: StreamRef },
    /// The peer reset its side, with its WebTransport code; `None` when the code is not one
    /// (or the session went away).
    StreamReset { stream: StreamRef, code: Option<u32> },
    /// The peer stopped this side's sending, with its WebTransport code; `None` as above.
    StreamStopped { stream: StreamRef, code: Option<u32> },
    /// Everything given to [`Endpoint::send`] on the stream went into QUIC's send buffer:
    /// buffered here, not delivered. A session closed on this may still reset the stream at
    /// the peer before it has read it; wait for [`Event::StreamAcked`] for that.
    StreamSent { stream: StreamRef },
    /// The peer's QUIC acknowledged every byte sent on this side of the stream and its FIN
    /// ([`Endpoint::finish`]): the peer's endpoint has the whole of it, so a close after this
    /// cannot take any of it away (`blaze-quic`'s `StreamEvent::Finished`). It comes once a
    /// finished stream, after its [`Event::StreamSent`]; never for a stream not finished, nor
    /// one reset ([`Endpoint::reset`]); and in its place [`Event::StreamStopped`] when the peer
    /// stops the stream first, or nothing when the session ends first (its
    /// [`Event::SessionClosed`] is the stream's last word). Whether the peer's application
    /// read the bytes is not said: only that its QUIC holds them.
    StreamAcked { stream: StreamRef },
    /// The peer allows more streams: an [`Endpoint::open`] that was refused may now work.
    StreamsAvailable { session: SessionId },
    /// A datagram of an open session.
    Datagram { session: SessionId, bytes: Scratch<'a, u8> },
    /// A request the core answered itself (not a WebTransport CONNECT, or a refused handshake).
    Refused { peer: SocketAddr, error: Error<'a> },
    /// A connection is gone, and with it its sessions and requests; `error` when it failed.
    ConnectionClosed { conn: ConnId, peer: SocketAddr, error: Option<Error<'a>> },
    /// A server's asker is handed a request: answer it with [`Endpoint::respond`].
    Request { request: RequestId, served: Served<'a> },
    /// The head of a request's answer.
    ResponseHead { request: RequestId, head: ResponseHead<'a> },
    /// Bytes of a request's body: say them taken with [`Endpoint::consumed_response`].
    ResponseData { request: RequestId, bytes: Vec<u8, SharedAlloc<'a>> },
    /// A request ended: its last event, exactly one per request.
    RequestEnded { request: RequestId, end: RequestEnd<'a> },
    /// A server sent a session ticket: the driver keeps it (bytes) for a later process's
    /// [`Endpoint::add_ticket`].
    Ticket { ticket: Ticket<'a> },
}

/// Resume a mutating walk strictly after its last match, even if that key was removed.
/// Nonmatching entries are scanned once, without allocating during connection teardown.
fn next_matching<K: Copy + Ord, V>(
    table: &BTreeMap<K, V>,
    after: Option<K>,
    matches: impl Fn(&V) -> bool,
) -> Option<K> {
    use core::ops::Bound::{Excluded, Unbounded};
    table.range((after.map_or(Unbounded, Excluded), Unbounded))
        .find_map(|(&key, value)| matches(value).then_some(key))
}

/// The core. Its tables, queues, buffers and events are in `alloc`, the `SharedAlloc` its maker
/// named.
pub struct Endpoint<'a> {
    quic: blaze_quic::Endpoint<'a>,
    /// The server's transport limits, kept for a new identity.
    serving: Option<config::Transport>,
    /// Whether a server hands plain requests to its asker ([`ServerConfig::requests`]).
    serves_requests: bool,
    client: Option<config::Client<'a>>,
    now: Duration,
    next_conn: u64,
    conns: BTreeMap<ConnId, Conn<'a>>,
    handles: BTreeMap<usize, ConnId>,
    transmits: VecDeque<Transmit>,
    /// QUIC polling was paused until the driver drains a full batch.
    transmits_pending: bool,
    events: VecDeque<Event<'a>>,
    alloc: SharedAlloc<'a>,
}

impl Drop for Endpoint<'_> {
    fn drop(&mut self) {
        let grant = self.alloc.local();
        let _conns = LinearGuard::new(replace_linear(&mut self.conns, BTreeMap::new()), |v| v.drop_with(grant));
        let _handles = LinearGuard::new(replace_linear(&mut self.handles, BTreeMap::new()), |v| v.drop_with(grant));
        let _transmits = LinearGuard::new(replace_linear(&mut self.transmits, VecDeque::new()), |v| v.drop_with(grant));
        replace_linear(&mut self.events, VecDeque::new()).drop_with(grant);
    }
}

/// What a connection's handlers write to.
struct Cx<'c, 'a> {
    events: &'c mut VecDeque<Event<'a>>,
    grant: SharedAlloc<'a>,
    tickets: Option<&'c mut config::Tickets<'a>>,
    now: Duration,
    id: ConnId,
}

impl<'a> Cx<'_, 'a> {
    fn emit(&mut self, event: Event<'a>) {
        with alloc = self.grant.local() { self.events.push_back(event) }
    }
}

impl Drop for Conn<'_> {
    fn drop(&mut self) {
        let grant = self.alloc.local();
        let _name = LinearGuard::new(replace_linear(&mut self.server_name, cap::String::new()), |v| v.drop_with(grant));
        let _streams = LinearGuard::new(replace_linear(&mut self.streams, BTreeMap::new()), |v| v.drop_with(grant));
        let _sessions = LinearGuard::new(replace_linear(&mut self.sessions, BTreeMap::new()), |v| v.drop_with(grant));
        replace_linear(&mut self.acking, BTreeMap::new()).drop_with(grant);
    }
}

struct Conn<'a> {
    /// The endpoint's allocator: the connection's tables, buffers and errors are in it.
    alloc: SharedAlloc<'a>,
    quic: blaze_quic::Connection<'a>,
    pin_check: Option<config::PinCheck<'a>>,
    handle: ConnectionHandle,
    peer: SocketAddr,
    server_name: cap::String,
    side: Side,
    connected: bool,
    peer_control: Option<StreamId>,
    peer_encoder: Option<StreamId>,
    peer_decoder: Option<StreamId>,
    max_push_id: Option<u64>,
    peer_settings: Option<Settings>,
    settings_due: Option<Duration>,
    streams: BTreeMap<StreamId, Stream<'a>>,
    sessions: BTreeMap<StreamId, Session<'a>>,
    /// The CONNECT this client sends once the server's SETTINGS come.
    connect: Option<Connect<'a>>,
    /// When the connection is closed though its last close is not acknowledged.
    linger: Option<Duration>,
    /// The CONNECT stream whose FIN, once acknowledged, closes the connection.
    closing: Option<StreamId>,
    /// The WebTransport streams this side finished whose acknowledgement the asker is owed
    /// ([`Event::StreamAcked`]), each with its session's CONNECT stream.
    acking: BTreeMap<StreamId, StreamId>,
    /// The error that closed it, this side's.
    failed: Option<Error<'a>>,
    lost: Option<Error<'a>>,
    /// Its plain requests.
    reqs: requests::Requests<'a>,
}

struct Connect<'a> {
    /// Validated, static-table-only QPACK field section awaiting peer SETTINGS.
    head: Scratch<'a, u8>,
}

enum State<'a> {
    /// A server's CONNECT that came before the client's SETTINGS.
    Held(SessionRequest<'a>),
    /// A server's CONNECT handed to the asker.
    Requested {
        draft02: bool,
    },
    /// A client's session whose CONNECT waits for the server's SETTINGS.
    Waiting,
    /// A client's CONNECT sent, its answer not yet come.
    Connecting,
    Open,
}

struct Session<'a> {
    state: State<'a>,
    /// The CONNECT stream's DATA bytes, read as capsules.
    capsules: Scratch<'a, u8>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Kind {
    /// A peer's unidirectional stream whose type is not read yet.
    PeerUni,
    /// A peer's bidirectional stream whose first integer is not read yet.
    PeerBidi,
    /// This side's control stream.
    Control,
    /// The peer's control stream.
    PeerControl,
    /// Only zero-capacity updates and stream cancellations are valid, respectively.
    Qpack(Instructions),
    /// A CONNECT stream, this side's or the peer's.
    Request,
    /// A WebTransport stream; `open` once its session is open and the asker told.
    Wt { session: StreamId, open: bool },
    /// A client's plain request, by its number.
    Get(u64),
    /// A plain request this server was handed, by its number.
    Serve(u64),
}

/// Static QPACK permits only zero capacity updates on the encoder stream
/// and stream cancellations on the decoder stream. Leave a split ID buffered.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Instructions {
    Encoder,
    Decoder,
}

impl Instructions {
    #[blaze::pure]
    fn consumed(self, input: &[u8]) -> Result<usize, u64> {
        match self {
            Self::Encoder => {
                if input.iter().any(|&byte| byte != 0x20) {
                    return Err(code::QPACK_ENCODER_STREAM_ERROR);
                }
                Ok(input.len())
            }
            Self::Decoder => {
                let mut at = 0;
                while let Some(&first) = input.get(at) {
                    // Section acknowledgments use a seven-bit prefix, so e.g.
                    // 0xbf is already complete and must not wait for another byte.
                    if first >> 6 != 1 {
                        return Err(code::QPACK_DECODER_STREAM_ERROR);
                    }
                    let start = at;
                    match qpack::get_int(input, &mut at, 6) {
                        Ok((1, stream_id)) if stream_id <= varint::MAX => {}
                        Err(qpack::QpackError::CutInteger) => return Ok(start),
                        Ok(_) | Err(_) => return Err(code::QPACK_DECODER_STREAM_ERROR),
                    }
                }
                Ok(at)
            }
        }
    }
}

#[test]
fn static_qpack_consumes_only_complete_permitted_instructions() {
    use Instructions::{Decoder, Encoder};
    assert_eq!(Encoder.consumed(&[0x20, 0x20]), Ok(2));
    assert_eq!(Encoder.consumed(&[0x20, 0x21]), Err(code::QPACK_ENCODER_STREAM_ERROR));
    assert_eq!(Decoder.consumed(&[0x40, 0x7f, 0x80]), Ok(1));
    assert_eq!(Decoder.consumed(&[0x7f, 0x80, 1]), Ok(3));
    for byte in [0, 1, 0x3f, 0x80, 0xbf, 0xff] {
        assert_eq!(Decoder.consumed(&[byte]), Err(code::QPACK_DECODER_STREAM_ERROR));
    }
}

struct Stream<'a> {
    kind: Kind,
    /// Bytes read and not yet parsed, or held for a session not yet open.
    inbuf: Scratch<'a, u8>,
    /// Bytes to send, from `out_at` on.
    out: Scratch<'a, u8>,
    out_at: usize,
    /// Finish once `out` is sent.
    fin: bool,
    finished: bool,
    /// Bytes handed to the asker not yet taken.
    unconsumed: usize,
    recv_open: bool,
    /// How the peer's side ended, kept until the asker hears it.
    ended: Option<End>,
    /// The asker queued bytes not yet all handed to QUIC: [`Event::StreamSent`] is owed.
    asked: bool,
}

/// How the peer's side of a stream ended.
#[derive(Clone, Copy)]
enum End {
    Fin,
    Reset(u64),
}

impl<'a> Stream<'a> {
    /// A stream of `kind`, open to receive (one this side only sends on sets `recv_open`), its
    /// buffers in `alloc`.
    fn new(kind: Kind, alloc: SharedAlloc<'a>) -> Stream<'a> {
        Stream {
            kind,
            inbuf: Scratch::new(alloc),
            out: Scratch::new(alloc),
            out_at: 0,
            fin: false,
            finished: false,
            unconsumed: 0,
            recv_open: true,
            ended: None,
            asked: false,
        }
    }
}

fn quic_id(stream: u64) -> Option<StreamId> {
    VarInt::from_u64(stream).ok().map(StreamId::from)
}

fn h3_code(code: u64) -> VarInt {
    VarInt::from_u64(code).unwrap_or(VarInt::from_u32(0x102))
}

/// An error at `step` with `peer`, its words in `alloc`.
pub(super) fn error<'a>(
    alloc: SharedAlloc<'a>,
    peer: Option<SocketAddr>,
    step: Step,
    why: fmt::Arguments<'_>,
) -> Error<'a> {
    Error { peer, step, why: blaze_own::text::format(alloc, core::format_args!("{why}")) }
}

fn handshake<'a>(
    alloc: SharedAlloc<'a>,
    peer: SocketAddr,
    step: Step,
) -> Result<([u8; 64], u64), Error<'a>> {
    let seed = crate::roots::os_random::<64>().map_err(|why| {
        error(alloc, Some(peer), step, format_args!("OS random generation failed: {why}"))
    })?;
    let now = crate::roots::wall_clock_unix_secs().map_err(|why| {
        error(alloc, Some(peer), step, format_args!("system clock before Unix epoch: {why}"))
    })?;
    Ok((seed, now))
}

fn gone<'a>(alloc: SharedAlloc<'a>, stream: u64, conn: ConnId) -> Error<'a> {
    error(
        alloc,
        None,
        Step::Stream,
        format_args!("stream {stream} of connection {} is not open here", conn.0),
    )
}

/// Whether a CONNECT with `fields` is draft-02's, whose answer must name the draft.
fn draft02<'f>(mut fields: impl Iterator<Item = (&'f str, &'f str)>) -> bool {
    fields.any(|(n, v)| n == "sec-webtransport-http3-draft02" && v == "1")
}

impl<'a> Endpoint<'a> {
    /// An endpoint that serves with `server`, connects with `client`, or both; `epoch` is the
    /// instant the driver's clock counts from. Its tables, buffers and events are in `alloc`
    /// (a `SharedAlloc`: events cross to the asker's thread).
    pub fn new(
        _epoch: Instant,
        server: Option<ServerConfig>,
        client: Option<ClientConfig>,
        alloc: SharedAlloc<'a>,
    ) -> Result<Endpoint<'a>, Error<'a>> {
        let serving = server.as_ref().map(|it| it.transport);
        let serves_requests = server.as_ref().is_some_and(|it| it.requests);
        let server = server.map(|it| config::server(&it, alloc)).transpose()?;
        let client = client.map(|it| config::client(&it, alloc)).transpose()?;
        let cid_seed = crate::roots::os_random::<32>().map_err(|why| {
            error(alloc, None, Step::Config, format_args!("OS random for QUIC endpoint failed: {why}"))
        })?;
        let quic = blaze_quic::Endpoint::new(EndpointConfig::default(), server, cid_seed, alloc);
        Ok(Endpoint {
            quic,
            serving,
            serves_requests,
            client,
            now: Duration::ZERO,
            next_conn: 0,
            conns: BTreeMap::new(),
            handles: BTreeMap::new(),
            transmits: VecDeque::new(),
            transmits_pending: false,
            events: VecDeque::new(),
            alloc,
        })
    }

    /// Moves the core's time to `since` the epoch, and does what fell due.
    pub fn advance_clock(&mut self, since: Duration) {
        self.now = self.now.max(since);
        let mut after = None;
        while let Some(id) = next_matching(&self.conns, after, |_| true) {
            after = Some(id);
            let Some(conn) = self.conns.get_mut(&id) else { continue };
            if conn.quic.poll_timeout().is_some_and(|due| due <= self.now) {
                conn.quic.handle_timeout(self.now);
            }
            let mut cx = Cx {
                grant: self.alloc,
                events: &mut self.events,
                tickets: self.client.as_mut().map(|c| &mut c.tickets),
                now: self.now,
                id,
            };
            if conn.settings_due.is_some_and(|due| due <= self.now) {
                conn.settings_due = None;
                conn.fail(
                    code::H3_MISSING_SETTINGS,
                    Step::Settings,
                    format_args!("no SETTINGS within {} s of the handshake", SETTINGS_WAIT.as_secs()),
                    &mut cx,
                );
            }
            if conn.linger.is_some_and(|due| due <= self.now) {
                conn.linger = None;
                conn.quic.close(self.now, h3_code(code::H3_NO_ERROR), &[]);
            }
            conn.request_deadlines(&mut cx);
            self.drive(id);
        }
    }

    /// When the core next needs [`Endpoint::advance_clock`], on the epoch's scale.
    pub fn next_deadline(&mut self) -> Option<Duration> {
        let mut next: Option<Duration> = None;
        for conn in self.conns.values_mut() {
            let quic = conn.quic.poll_timeout();
            let request = conn.reqs.next_deadline();
            for due in [quic, conn.settings_due, conn.linger, request].into_iter().flatten() {
                next = Some(next.map_or(due, |it| it.min(due)));
            }
        }
        next
    }

    /// The next datagram to send.
    pub fn next_transmit(&mut self) -> Option<Transmit> {
        if self.transmits.is_empty() && core::mem::take(&mut self.transmits_pending) {
            // Resume polling after a full queue without losing a QUIC transmit.
            let mut after = None;
            while let Some(id) = next_matching(&self.conns, after, |_| true) {
                after = Some(id);
                self.drive(id);
                if self.transmits.len() == MOST_TRANSMITS {
                    break;
                }
            }
        }
        self.transmits.pop_front()
    }

    /// The next event for the asker.
    pub fn next_event(&mut self) -> Option<Event<'a>> {
        self.events.pop_front()
    }

    /// Whether every connection is closed (its CONNECTION_CLOSE made), as a driver stopping
    /// after [`Endpoint::close_all`] waits for.
    pub fn all_closed(&self) -> bool {
        self.conns.values().all(|it| it.quic.is_closed())
    }

    fn can_connect(&self) -> bool {
        self.next_conn < u64::MAX && self.conns.len() < MOST_CONNECTIONS
            && self.events.len() < EVENT_HIGH_WATER
    }

    /// Takes a UDP datagram from `from`. As on a full UDP socket, datagrams
    /// are lost until the driver drains the output queues.
    pub fn received(&mut self, from: SocketAddr, bytes: &[u8]) {
        if self.events.len() >= EVENT_HIGH_WATER || self.transmits.len() >= MOST_TRANSMITS
            || bytes.len() > usize::from(u16::MAX)
        {
            return;
        }
        let mut buf = blaze_quic::Buffer::new(self.alloc);
        match self.quic.handle(self.now, from, bytes) {
            Some(DatagramEvent::ConnectionEvent(handle, event)) => {
                let Some(&id) = self.handles.get(&handle.0) else { return };
                if let Some(conn) = self.conns.get_mut(&id) {
                    conn.quic.handle_event(event);
                }
                self.drive(id);
            }
            Some(DatagramEvent::NewConnection(incoming)) => {
                if self.serving.is_none() || !self.can_connect() {
                    let transmit = self.quic.refuse(&incoming, &mut buf);
                    // QUIC suppresses the response when it cannot send a refusal.
                    if transmit.size == 0 {
                        return;
                    }
                    let Some(packet) = buf.as_slice().get(..transmit.size) else {
                        let error = error(self.alloc, Some(from), Step::Datagram,
                            format_args!("QUIC refusal exceeds its output buffer"));
                        with alloc = self.alloc.local() { self.events.push_back(Event::Refused { peer: from, error }); }
                        return;
                    };
                    with alloc = self.alloc.local() { self.transmits.push_back(Transmit {
                        to: transmit.destination,
                        bytes: std::vec::Vec::from(packet),
                    }); }
                    return;
                }
                let (seed, now_unix_secs) = match handshake(self.alloc, from, Step::Handshake) {
                    Ok(inputs) => inputs,
                    Err(error) => {
                        with alloc = self.alloc.local() { self.events.push_back(Event::Refused { peer: from, error }); }
                        return;
                    }
                };
                match self.quic.accept(incoming, self.now, seed, now_unix_secs, &mut buf) {
                    Ok((handle, quic)) => {
                        match self.add(handle, quic, from, cap::String::new(), Side::Server, None, None) {
                            Ok(id) => self.drive(id),
                            Err(error) => {
                                with alloc = self.alloc.local() { self.events.push_back(Event::Refused { peer: from, error }); }
                            }
                        }
                    }
                    Err(refused) => {
                        if let Some(transmit) = refused.response {
                            let Some(packet) = buf.as_slice().get(..transmit.size) else {
                                let error = error(self.alloc, Some(from), Step::Datagram,
                                    format_args!("QUIC response exceeds its output buffer"));
                                with alloc = self.alloc.local() { self.events.push_back(Event::Refused { peer: from, error }); }
                                return;
                            };
                            with alloc = self.alloc.local() { self.transmits.push_back(Transmit {
                                to: transmit.destination,
                                bytes: std::vec::Vec::from(packet),
                            }); }
                        }
                        let error = error(
                            self.alloc,
                            Some(from),
                            Step::Handshake,
                            format_args!("{}", refused.cause),
                        );
                        with alloc = self.alloc.local() { self.events.push_back(Event::Refused { peer: from, error }); }
                    }
                }
            }
            None => {}
        }
    }

    fn connect_quic(
        &mut self,
        to: SocketAddr,
        name: &str,
        connect: Option<Connect<'a>>,
    ) -> Result<ConnId, Error<'a>> {
        let alloc = self.alloc;
        let Some(client) = self.client.as_mut() else {
            let step = if connect.is_some() { Step::Connect } else { Step::Config };
            return Err(error(alloc, Some(to), step, format_args!("this endpoint was made without a ClientConfig")));
        };
        let step = if connect.is_some() { Step::Connect } else { Step::Handshake };
        let (seed, now) = handshake(alloc, to, step)?;
        let (config, pin_check) = client.connection()?;
        let copied = with alloc = alloc.local() { cap::String::try_from_str(name) };
        let server_name = LinearGuard::new(
            copied.map_err(|why| error(alloc, Some(to), step, format_args!("cannot store server name: {why:?}")))?,
            |v| v.drop_with(alloc.local()),
        );
        let ticket = client.tickets.take(name);
        let (handle, quic) = self.quic
            .connect(self.now, config, to, name, ticket.as_ref().map(|it| it.data()), seed, now)
            .map_err(|why| error(alloc, Some(to), Step::Handshake, format_args!("{why}")))?;
        self.add(handle, quic, to, LinearGuard::dismiss(server_name), Side::Client, connect, pin_check)
    }

    fn add(
        &mut self,
        handle: ConnectionHandle,
        quic: blaze_quic::Connection<'a>,
        peer: SocketAddr,
        #[blaze::consumes] server_name: cap::String,
        side: Side,
        connect: Option<Connect<'a>>,
        pin_check: Option<config::PinCheck<'a>>,
    ) -> Result<ConnId, Error<'a>> {
        let id = ConnId(self.next_conn);
        // All admissions checked can_connect before creating the QUIC handle.
        self.next_conn = self.next_conn.saturating_add(1);
        let serves = side == Side::Server && self.serves_requests;
        let alloc = self.alloc;
        let conn = Conn {
            alloc,
            quic,
            pin_check,
            handle,
            peer,
            server_name,
            side,
            connected: false,
            peer_control: None,
            peer_encoder: None,
            peer_decoder: None,
            max_push_id: None,
            peer_settings: None,
            settings_due: None,
            streams: BTreeMap::new(),
            sessions: BTreeMap::new(),
            connect,
            linger: None,
            closing: None,
            acking: BTreeMap::new(),
            failed: None,
            lost: None,
            reqs: requests::Requests::new(serves, alloc),
        };
        // QUIC has installed CID routes already. Roll them back if either table refuses admission.
        let registered = with alloc = self.alloc.local() {
            self.handles.try_insert(handle.0, id).map_err(|err| err.why)
        };
        if let Err(why) = registered {
            drop(self.quic.handle_event(handle, blaze_quic::EndpointEvent::Drained));
            return Err(error(alloc, Some(peer), Step::Handshake,
                format_args!("cannot register connection handle: {why:?}")));
        }
        let inserted = with alloc = self.alloc.local() { self.conns.try_insert(id, conn) };
        if let Err(err) = inserted {
            with alloc = self.alloc.local() { self.handles.remove(&handle.0); }
            drop(self.quic.handle_event(handle, blaze_quic::EndpointEvent::Drained));
            return Err(error(alloc, Some(peer), Step::Handshake,
                format_args!("cannot register connection: {:?}", err.why)));
        }
        Ok(id)
    }

    /// Runs connection `id` until it has nothing more to say: its endpoint events, its
    /// events, its transmits; and forgets it once it is drained.
    fn drive(&mut self, id: ConnId) {
        let Some(conn) = self.conns.get_mut(&id) else { return };
        let mut cx = Cx {
            grant: self.alloc,
            events: &mut self.events,
            tickets: self.client.as_mut().map(|c| &mut c.tickets),
            now: self.now,
            id,
        };
        loop {
            let mut busy = false;
            while let Some(event) = conn.quic.poll_endpoint_events() {
                busy = true;
                if let Some(back) = self.quic.handle_event(conn.handle, event) {
                    conn.quic.handle_event(back);
                }
            }
            while let Some(event) = conn.quic.poll() {
                busy = true;
                conn.on_quic(event, &mut cx);
            }
            if busy {
                continue;
            }
            // A transmit failure can close QUIC and enqueue ConnectionLost. Deliver
            // it before sleeping, even when no datagram could be produced.
            let was_closed = conn.quic.is_closed();
            while self.transmits.len() < MOST_TRANSMITS {
                let mut buf = blaze_quic::Buffer::new(self.alloc);
                let Some(transmit) = conn.quic.poll_transmit(self.now, 1, &mut buf) else { break };
                let Some(packet) = buf.as_slice().get(..transmit.size) else {
                    conn.fail(code::H3_DATAGRAM_ERROR, Step::Datagram,
                        format_args!("QUIC transmit exceeds its output buffer"), &mut cx);
                    break;
                };
                with alloc = self.alloc.local() { self.transmits.push_back(Transmit {
                    to: transmit.destination,
                    bytes: std::vec::Vec::from(packet),
                }); }
            }
            if was_closed || !conn.quic.is_closed() {
                break;
            }
        }
        if self.transmits.len() == MOST_TRANSMITS {
            self.transmits_pending = true;
        }
        if conn.quic.is_drained() {
            let peer = conn.peer;
            let error = conn.failed.take().or(conn.lost.take());
            // Its loss ended its requests already; any left (none, unless a path above
            // missed one) end here, so none is left without an outcome.
            let gone = error.clone().unwrap_or_else(|| {
                conn.error(Step::Request, format_args!("the connection closed with no error"))
            });
            conn.end_requests(&gone, &mut cx);
            let handle = conn.handle.0;
            with alloc = self.alloc.local() {
                self.conns.remove(&id);
                self.handles.remove(&handle);
            }
            cx.emit(Event::ConnectionClosed { conn: id, peer, error });
        }
    }

    /// Runs `f` on connection `id` with a context, then drives it.
    fn with<T>(
        &mut self,
        id: ConnId,
        f: impl FnOnce(&mut Conn<'a>, &mut Cx<'_, 'a>) -> Result<T, Error<'a>>,
    ) -> Result<T, Error<'a>> {
        let alloc = self.alloc;
        self.with_or(id, || {
            Err(error(alloc, None, Step::Session, format_args!("connection {} is gone", id.0)))
        }, f)
    }

    fn with_or<T>(
        &mut self,
        id: ConnId,
        gone: impl FnOnce() -> T,
        f: impl FnOnce(&mut Conn<'a>, &mut Cx<'_, 'a>) -> T,
    ) -> T {
        let Some(conn) = self.conns.get_mut(&id) else { return gone() };
        let now = self.now;
        let mut cx = Cx {
            grant: self.alloc,
            events: &mut self.events,
            tickets: self.client.as_mut().map(|c| &mut c.tickets),
            now,
            id,
        };
        let out = f(conn, &mut cx);
        self.drive(id);
        out
    }

    /// Opens a WebTransport session to `to` at `url` (`https://host:port/path`), with `headers`
    /// (lowercase names, no pseudo-fields) on its CONNECT. Its outcome is
    /// [`Event::SessionOpened`] or [`Event::SessionClosed`].
    pub fn connect(
        &mut self,
        to: SocketAddr,
        url: &str,
        headers: &[(&str, &str)],
    ) -> Result<SessionId, Error<'a>> {
        let alloc = self.alloc;
        let fail = |why: fmt::Arguments<'_>| error(alloc, Some(to), Step::Connect, why);
        if !self.can_connect() || u64::try_from(url.len()).map_or(true, |n| n > frame::MOST_FRAME) {
            return Err(fail(format_args!("endpoint or CONNECT URL limit exceeded")));
        }
        if self.client.is_none() {
            return Err(fail(format_args!("this endpoint was made without a ClientConfig")));
        }
        let parsed = blaze_url::Url::parse(url).map_err(|why| fail(format_args!("{why}")))?;
        if parsed.scheme().as_str() != "https" {
            return Err(fail(format_args!("`{url}` is not https, which WebTransport needs")));
        }
        let Some(at) = parsed.origin().map(|it| it.at()) else {
            return Err(fail(format_args!("`{url}` has no host")));
        };
        // The server's name: an IPv6 address without its brackets.
        let name =
            at.host().strip_prefix('[').and_then(|it| it.strip_suffix(']')).unwrap_or(at.host());
        // The CONNECT's `:authority`: the host, and the port when it is not https's.
        let mut host_port = FixedString::<{ blaze_url::HOST_MOST + 6 }>::new();
        let authority = if at.port() == 443 {
            at.host()
        } else {
            fmt::write(&mut host_port, format_args!("{at}"))
                .map_err(|why| fail(format_args!("cannot format CONNECT authority: {why}")))?;
            host_port.as_str()
        };
        let pseudo = [
            (":method", "CONNECT"),
            (":scheme", "https"),
            (":authority", authority),
            (":path", parsed.target()),
            (":protocol", "webtransport"),
        ];
        let count = headers.len().saturating_add(pseudo.len());
        if count > qpack::MOST_FIELDS {
            return Err(fail(format_args!("too many CONNECT fields")));
        }
        let mut fields = Scratch::new(alloc);
        fields.try_reserve(count)
            .map_err(|why| fail(format_args!("cannot reserve CONNECT fields: {why:?}")))?;
        fields.extend_from_slice(&pseudo);
        fields.extend_from_slice(headers);
        let mut size = 0usize;
        for &(name, value) in fields.as_slice().iter() {
            size = size.saturating_add(name.len()).saturating_add(value.len()).saturating_add(32);
            if u64::try_from(size).map_or(true, |n| n > frame::MOST_FRAME) {
                return Err(fail(format_args!("CONNECT field section exceeds the size limit")));
            }
        }
        if !requests::valid_target(authority, parsed.target()) {
            return Err(fail(format_args!("invalid CONNECT target")));
        }
        let mut regular = requests::Regular::default();
        for &(name, value) in headers {
            if !regular.add(name, value) || name == "content-length" {
                return Err(fail(format_args!("invalid CONNECT header")));
            }
            if name == "host" && !value.eq_ignore_ascii_case(authority) {
                return Err(fail(format_args!("Host differs from :authority")));
            }
        }
        let mut head = Scratch::new(alloc);
        // The 32 bytes per field cover both QPACK lengths. The section prefix costs two.
        head.try_reserve(size.saturating_add(2))
            .map_err(|why| fail(format_args!("cannot encode CONNECT fields: {why:?}")))?;
        qpack::encode(fields.as_slice(), &mut head);
        let connect = Connect { head };
        let id = self.connect_quic(to, name, Some(connect))?;
        let stream = StreamId::new(Side::Client, Dir::Bi, 0);
        if let Some(conn) = self.conns.get_mut(&id) {
            let session = Session { state: State::Waiting, capsules: Scratch::new(alloc) };
            let inserted = with alloc = conn.alloc.local() { conn.sessions.try_insert(stream, session) };
            if let Err(err) = inserted {
                conn.quic.close(self.now, h3_code(code::H3_EXCESSIVE_LOAD), b"session allocation failed");
                self.drive(id);
                return Err(fail(format_args!("cannot store CONNECT session: {:?}", err.why)));
            }
        }
        self.drive(id);
        Ok(SessionId { conn: id, stream: u64::from(stream) })
    }

    /// Accepts a session the peer asked for ([`Event::SessionRequest`]): its CONNECT is
    /// answered 200 and its streams start coming.
    pub fn accept(&mut self, session: SessionId) -> Result<(), Error<'a>> {
        let alloc = self.alloc;
        let sid =
            quic_id(session.stream).ok_or_else(|| gone(alloc, session.stream, session.conn))?;
        self.with(session.conn, |conn, cx| {
            let Some(entry) = conn.sessions.get_mut(&sid) else {
                return Err(gone(alloc, session.stream, session.conn));
            };
            let State::Requested { draft02 } = entry.state else {
                return Err(conn.error(
                    Step::Session,
                    format_args!("session {} was not asked for, or was answered", session.stream),
                ));
            };
            let mut head = Scratch::new(alloc);
            // At most two short literals, their lengths and the two-byte section prefix.
            let reserve = |why| error(alloc, Some(conn.peer), Step::Session,
                format_args!("cannot buffer CONNECT acceptance: {why:?}"));
            head.try_reserve(96).map_err(reserve)?;
            if draft02 {
                qpack::encode(
                    &[(":status", "200"), ("sec-webtransport-http3-draft", "draft02")],
                    &mut head,
                );
            } else {
                qpack::encode(&[(":status", "200")], &mut head);
            }
            let Some(stream) = conn.streams.get_mut(&sid) else {
                return Err(gone(alloc, session.stream, session.conn));
            };
            stream.out.try_reserve(head.len().saturating_add(16)).map_err(reserve)?;
            entry.state = State::Open;
            conn.send_frame(sid, frame::HEADERS, head.as_slice(), cx);
            conn.release(sid, cx);
            Ok(())
        })
    }

    /// Refuses a session the peer asked for with `status` (300 to 599): its CONNECT is
    /// answered and finished, and the streams it held are reset.
    pub fn refuse(&mut self, session: SessionId, status: u16) -> Result<(), Error<'a>> {
        let alloc = self.alloc;
        let sid =
            quic_id(session.stream).ok_or_else(|| gone(alloc, session.stream, session.conn))?;
        self.with(session.conn, |conn, cx| {
            if !(300..=599).contains(&status) {
                return Err(conn.error(
                    Step::Session,
                    format_args!("a refusal's status is 300 to 599, and {status} is not"),
                ));
            }
            match conn.sessions.get(&sid).map(|it| &it.state) {
                Some(State::Requested { .. } | State::Held(_)) => {}
                None | Some(State::Connecting | State::Waiting | State::Open) => {
                    return Err(conn.error(
                        Step::Session,
                        format_args!(
                            "session {} was not asked for, or was answered",
                            session.stream
                        ),
                    ));
                }
            }
            conn.answer(sid, status, cx)?;
            with alloc = conn.alloc.local() { conn.sessions.remove(&sid); }
            conn.drop_session_streams(sid, cx);
            Ok(())
        })
    }

    /// Opens a stream in an open session: `Ok(None)` when the peer allows no more streams now
    /// ([`Event::StreamsAvailable`] says when to ask again).
    pub fn open(
        &mut self,
        session: SessionId,
        direction: Direction,
    ) -> Result<Option<StreamRef>, Error<'a>> {
        let alloc = self.alloc;
        let sid =
            quic_id(session.stream).ok_or_else(|| gone(alloc, session.stream, session.conn))?;
        self.with(session.conn, |conn, cx| {
            if !matches!(conn.sessions.get(&sid).map(|it| &it.state), Some(State::Open)) {
                return Err(conn.error(
                    Step::Session,
                    format_args!("session {} is not open", session.stream),
                ));
            }
            if conn.streams.len().saturating_add(conn.acking.len()) >= MOST_STREAMS
                || cx.events.len() >= EVENT_HIGH_WATER
            {
                return Err(conn.error(Step::Stream, format_args!("stream limit reached")));
            }
            let mut stream = Stream::new(Kind::Wt { session: sid, open: true }, alloc);
            let signal = match direction {
                Direction::Bi => frame::WEBTRANSPORT_STREAM,
                Direction::Uni => {
                    stream.recv_open = false;
                    frame::STREAM_WEBTRANSPORT
                }
            };
            let size = varint::len(signal).saturating_add(varint::len(session.stream));
            stream.out.try_reserve(size).map_err(|why|
                conn.error(Step::Stream, format_args!("cannot encode stream header: {why:?}")))?;
            varint::put(&mut stream.out, signal);
            varint::put(&mut stream.out, session.stream);
            let Some(id) = conn.quic.streams().open(direction.quic()) else { return Ok(None) };
            let inserted = with alloc = conn.alloc.local() { conn.streams.try_insert(id, stream) };
            if let Err(err) = inserted {
                let code = h3_code(code::H3_EXCESSIVE_LOAD);
                if direction == Direction::Bi {
                    conn.stop_recv(id, code);
                }
                conn.reset_send(id, code);
                return Err(conn.error(Step::Stream, format_args!("cannot store stream {id}: {:?}", err.why)));
            }
            conn.flush(id, cx);
            Ok(Some(StreamRef { conn: cx.id, stream: u64::from(id) }))
        })
    }

    /// Queues `bytes` on a stream this side may send on; [`Event::StreamSent`] says when they
    /// all went to QUIC. Writes queued while blocked share a single completion event.
    pub fn send(&mut self, stream: StreamRef, bytes: &[u8]) -> Result<(), Error<'a>> {
        let alloc = self.alloc;
        let id = quic_id(stream.stream).ok_or_else(|| gone(alloc, stream.stream, stream.conn))?;
        self.with(stream.conn, |conn, cx| {
            conn.may_send(id)?;
            let peer = conn.peer;
            let entry =
                conn.wt_stream(id).ok_or_else(|| gone(alloc, stream.stream, stream.conn))?;
            if entry.fin || entry.finished {
                return Err(conn.error(
                    Step::Stream,
                    format_args!("stream {} was finished", stream.stream),
                ));
            }
            let Some(pending) = entry.out.len().checked_sub(entry.out_at) else {
                return Err(conn.error(Step::Stream, format_args!("invalid send offset")));
            };
            if pending.saturating_add(bytes.len()) > MOST_SEND || cx.events.len() >= EVENT_HIGH_WATER {
                return Err(conn.error(Step::Stream, format_args!("send queue limit reached")));
            }
            if entry.out.len().saturating_add(bytes.len()) > MOST_SEND {
                entry.out.discard_prefix(entry.out_at);
                entry.out_at = 0;
            }
            entry.out.try_extend_from_slice(bytes).map_err(|why|
                error(alloc, Some(peer), Step::Stream, format_args!("cannot queue stream {id}: {why:?}")))?;
            entry.asked = true;
            conn.flush(id, cx);
            Ok(())
        })
    }

    /// Finishes a stream once what was queued on it is sent.
    pub fn finish(&mut self, stream: StreamRef) -> Result<(), Error<'a>> {
        let alloc = self.alloc;
        let id = quic_id(stream.stream).ok_or_else(|| gone(alloc, stream.stream, stream.conn))?;
        self.with(stream.conn, |conn, cx| {
            conn.may_send(id)?;
            let entry =
                conn.wt_stream(id).ok_or_else(|| gone(alloc, stream.stream, stream.conn))?;
            entry.fin = true;
            conn.flush(id, cx);
            Ok(())
        })
    }

    /// Resets this side of a stream with a WebTransport `code`, dropping what was queued.
    pub fn reset(&mut self, stream: StreamRef, code: u32) -> Result<(), Error<'a>> {
        let alloc = self.alloc;
        let id = quic_id(stream.stream).ok_or_else(|| gone(alloc, stream.stream, stream.conn))?;
        self.with(stream.conn, |conn, _| {
            conn.may_send(id)?;
            let entry =
                conn.wt_stream(id).ok_or_else(|| gone(alloc, stream.stream, stream.conn))?;
            entry.out.clear();
            entry.out_at = 0;
            entry.asked = false;
            entry.finished = true;
            // A reset stream is never acknowledged whole: nothing is owed.
            with alloc = conn.alloc.local() { conn.acking.remove(&id); }
            // A stream already reset or stopped has nothing left to reset.
            conn.reset_send(id, h3_code(frame::wt_to_h3(code)));
            conn.forget_if_done(id);
            Ok(())
        })
    }

    /// Stops the peer's sending on a stream with a WebTransport `code`.
    pub fn stop(&mut self, stream: StreamRef, code: u32) -> Result<(), Error<'a>> {
        let alloc = self.alloc;
        let id = quic_id(stream.stream).ok_or_else(|| gone(alloc, stream.stream, stream.conn))?;
        self.with(stream.conn, |conn, _| {
            if !conn.receives(id) {
                return Err(conn.error(
                    Step::Stream,
                    format_args!(
                        "stream {id} is this side's unidirectional stream: there is nothing to stop"
                    ),
                ));
            }
            let entry =
                conn.wt_stream(id).ok_or_else(|| gone(alloc, stream.stream, stream.conn))?;
            if !entry.recv_open {
                return Ok(());
            }
            entry.recv_open = false;
            entry.inbuf.clear();
            // A stream the peer already finished or reset has nothing left to stop.
            conn.stop_recv(id, h3_code(frame::wt_to_h3(code)));
            conn.forget_if_done(id);
            Ok(())
        })
    }

    /// Says `bytes` of a stream's [`Event::StreamData`] were taken, so more may be read.
    pub fn consumed(&mut self, stream: StreamRef, bytes: usize) {
        let Some(id) = quic_id(stream.stream) else { return };
        self.with_or(stream.conn, || (), |conn, cx| {
            if let Some(entry) = conn.streams.get_mut(&id) {
                entry.unconsumed = entry.unconsumed.saturating_sub(bytes);
                conn.read(id, cx);
            }
        });
    }

    /// Sends a datagram in an open session.
    pub fn send_datagram(&mut self, session: SessionId, bytes: &[u8]) -> Result<(), Error<'a>> {
        let alloc = self.alloc;
        let sid =
            quic_id(session.stream).ok_or_else(|| gone(alloc, session.stream, session.conn))?;
        self.with(session.conn, |conn, _| {
            if !matches!(conn.sessions.get(&sid).map(|it| &it.state), Some(State::Open)) {
                return Err(conn.error(
                    Step::Datagram,
                    format_args!("session {} is not open", session.stream),
                ));
            }
            if !conn.peer_settings.is_some_and(|it| it.h3_datagram) {
                return Err(conn.error(
                    Step::Datagram,
                    format_args!("the peer's SETTINGS have no SETTINGS_H3_DATAGRAM = 1"),
                ));
            }
            // Reject payloads larger than any UDP datagram before copying. QUIC enforces
            // the actual packet and peer limits on the prefixed payload.
            if bytes.len() > usize::from(u16::MAX) {
                return Err(conn.error(Step::Datagram, format_args!("datagram exceeds UDP limits")));
            }
            let Some(quarter) = session.stream.checked_div(4) else {
                return Err(conn.error(Step::Datagram, format_args!("invalid quarter stream ID")));
            };
            let size = bytes.len().saturating_add(varint::len(quarter));
            if size > usize::from(u16::MAX) {
                return Err(conn.error(Step::Datagram, format_args!("prefixed datagram exceeds UDP limits")));
            }
            let mut payload = Scratch::new(alloc);
            payload.try_reserve(size).map_err(|why|
                conn.error(Step::Datagram, format_args!("cannot buffer datagram: {why:?}")))?;
            varint::put(&mut payload, quarter);
            payload.extend_from_slice(bytes);
            let peer = conn.peer;
            conn.quic
                .datagrams()
                .send(payload.as_slice())
                .map_err(|why| error(alloc, Some(peer), Step::Datagram, format_args!("{why}")))
        })
    }

    /// Closes a session with `code` and `reason` (CLOSE_WEBTRANSPORT_SESSION, then FIN); its
    /// connection closes once that is acknowledged, or after [`LINGER`].
    pub fn close(&mut self, session: SessionId, code: u32, reason: &str) -> Result<(), Error<'a>> {
        let alloc = self.alloc;
        let sid =
            quic_id(session.stream).ok_or_else(|| gone(alloc, session.stream, session.conn))?;
        self.with(session.conn, |conn, cx| conn.close_session(sid, code, reason, cx))
    }

    /// Closes every session with `code` and `reason`, and then every connection; a driver
    /// that is stopping runs until [`Endpoint::all_closed`].
    pub fn close_all(&mut self, code: u32, reason: &str) {
        let reason = frame::close_reason(reason);
        let mut after = None;
        while let Some(id) = next_matching(&self.conns, after, |_| true) {
            after = Some(id);
            self.with_or(id, || (), |conn, cx| {
                while let Some((&sid, _)) = conn.sessions.first_key_value() {
                    if let Err(error) = conn.close_session(sid, code, reason, cx) {
                        return conn.fail_with(code::H3_EXCESSIVE_LOAD, error, cx);
                    }
                }
                if conn.linger.is_none() {
                    conn.quic.close(
                        cx.now,
                        h3_code(code::H3_NO_ERROR),
                        reason.as_bytes(),
                    );
                }
            });
        }
    }

    /// Serves `identity` to connections from now on; open ones keep theirs.
    pub fn set_identity(&mut self, identity: config::Identity) -> Result<(), Error<'a>> {
        let Some(transport) = self.serving else {
            return Err(error(
                self.alloc,
                None,
                Step::Config,
                format_args!("this endpoint does not serve"),
            ));
        };
        let server = config::server(
            &ServerConfig { identity, transport, requests: self.serves_requests },
            self.alloc,
        )?;
        self.quic.set_server_config(Some(server));
        Ok(())
    }

    /// Opens a bidirectional stream on connection `conn` and writes `bytes` and FIN, with no
    /// session: a test's hand-made request.
    #[cfg(test)]
    pub(crate) fn raw_request(&mut self, conn: ConnId, bytes: &[u8]) -> StreamId {
        self.raw_request_with_fin(conn, bytes, true)
    }

    #[cfg(test)]
    pub(crate) fn raw_request_with_fin(&mut self, conn: ConnId, bytes: &[u8], fin: bool) -> StreamId {
        crate::must_ok(self.with(conn, |conn, cx| {
            let id = crate::must_some(conn.quic.streams().open(Dir::Bi), "the peer allows a stream");
            let mut stream = Stream::new(Kind::Request, conn.alloc);
            stream.out.extend_from_slice(bytes);
            stream.fin = fin;
            with alloc = conn.alloc.local() { conn.streams.insert(id, stream); }
            conn.flush(id, cx);
            Ok(id)
        }), "send raw request")
    }

    /// The peer of connection `conn`, while it is open.
    pub fn peer(&self, conn: ConnId) -> Option<SocketAddr> {
        self.conns.get(&conn).map(|it| it.peer)
    }

    /// The SETTINGS the peer of connection `conn` sent, once they came.
    pub fn peer_settings(&self, conn: ConnId) -> Option<Settings> {
        self.conns.get(&conn)?.peer_settings
    }
}

impl<'a> Conn<'a> {
    // A peer can close either half before our cancellation reaches QUIC.
    fn stop_recv(&mut self, id: StreamId, code: VarInt) {
        match self.quic.recv_stream(id).stop(code) {
            Ok(()) | Err(blaze_quic::ClosedStream) => {}
        }
    }

    fn reset_send(&mut self, id: StreamId, code: VarInt) {
        match self.quic.send_stream(id).reset(code) {
            Ok(()) | Err(blaze_quic::ClosedStream) => {}
        }
    }

    fn reject_stream(&mut self, id: StreamId, reason: u64) {
        let code = h3_code(reason);
        self.stop_recv(id, code);
        self.reset_send(id, code);
        with alloc = self.alloc.local() { self.streams.remove(&id); }
    }

    /// An error with this connection's peer at `step`, its words in the endpoint's allocator.
    fn error(&self, step: Step, why: fmt::Arguments<'_>) -> Error<'a> {
        error(self.alloc, Some(self.peer), step, why)
    }

    /// Whether this side sends on stream `id`: a bidirectional one, or its own.
    fn sends(&self, id: StreamId) -> bool {
        id.dir() == Dir::Bi || id.initiator() == self.side
    }

    /// Whether this side receives on stream `id`: a bidirectional one, or the peer's.
    fn receives(&self, id: StreamId) -> bool {
        id.dir() == Dir::Bi || id.initiator() != self.side
    }

    fn may_send(&self, id: StreamId) -> Result<(), Error<'a>> {
        if self.sends(id) {
            return Ok(());
        }
        Err(self.error(
            Step::Stream,
            format_args!(
                "stream {id} is the peer's unidirectional stream: this side cannot send on it"
            ),
        ))
    }

    /// Tells the asker how the peer's side of stream `id` ended, once.
    fn tell_end(&mut self, id: StreamId, cx: &mut Cx<'_, 'a>) {
        let Some(stream) = self.streams.get_mut(&id) else { return };
        let at = StreamRef { conn: cx.id, stream: u64::from(id) };
        match stream.ended.take() {
            Some(End::Fin) => cx.emit(Event::StreamFinished { stream: at }),
            Some(End::Reset(code)) => {
                cx.emit(Event::StreamReset { stream: at, code: frame::h3_to_wt(code) })
            }
            None => {}
        }
    }

    /// Stream `id` of session `sid` is the asker's now: it hears of it, its bytes so far, and
    /// its end if that came.
    fn opened(&mut self, sid: StreamId, id: StreamId, cx: &mut Cx<'_, 'a>) {
        let Some(stream) = self.streams.get_mut(&id) else { return };
        stream.kind = Kind::Wt { session: sid, open: true };
        let session = SessionId { conn: cx.id, stream: u64::from(sid) };
        cx.emit(Event::StreamOpened {
            session,
            stream: StreamRef { conn: cx.id, stream: u64::from(id) },
        });
        self.deliver(id, cx);
        self.tell_end(id, cx);
        self.forget_if_done(id);
        self.read(id, cx);
    }

    fn wt_stream(&mut self, id: StreamId) -> Option<&mut Stream<'a>> {
        self.streams.get_mut(&id).filter(|it| matches!(it.kind, Kind::Wt { open: true, .. }))
    }

    /// Fails the connection with an HTTP/3 error: it is closed with `code`, and its sessions
    /// end with the error.
    fn fail(&mut self, h3: u64, step: Step, why: fmt::Arguments<'_>, cx: &mut Cx<'_, 'a>) {
        if self.failed.is_some() {
            return;
        }
        let error = self.error(step, why);
        self.fail_with(h3, error, cx);
    }

    /// [`Conn::fail`] with an error already made (one whose words borrow the connection).
    fn fail_with(&mut self, h3: u64, error: Error<'a>, cx: &mut Cx<'_, 'a>) {
        if self.failed.is_some() {
            return;
        }
        // Keep allocator diagnostics (including layouts and type names) local.
        let reason = match h3 {
            code::H3_INTERNAL_ERROR => "internal HTTP/3 error",
            code::H3_EXCESSIVE_LOAD => "HTTP/3 resource limit",
            _ => frame::reason_prefix(error.why.as_str(), 256),
        };
        self.quic.close(cx.now, h3_code(h3), reason.as_bytes());
        self.end_sessions(&Closed::Failed(error.clone()), cx);
        self.end_requests(&error, cx);
        self.failed = Some(error);
    }

    fn end_sessions(&mut self, closed: &Closed<'a>, cx: &mut Cx<'_, 'a>) {
        while let Some((&sid, session)) = self.sessions.first_key_value() {
            // A clean connection close cannot complete a pending CONNECT.
            let outcome = if matches!(closed, Closed::ByPeer { .. })
                && !matches!(session.state, State::Open)
            {
                Closed::Failed(self.error(
                    Step::Connect,
                    format_args!("the connection closed before CONNECT completed"),
                ))
            } else {
                closed.clone()
            };
            self.end_session(sid, outcome, cx);
        }
    }

    /// Ends session `sid`: its open streams get their last event and are reset, and the asker
    /// hears `closed`.
    fn end_session(&mut self, sid: StreamId, closed: Closed<'a>, cx: &mut Cx<'_, 'a>) {
        let removed = with alloc = self.alloc.local() { self.sessions.remove(&sid) };
        if removed.is_none() {
            return;
        }
        // Nothing more of the CONNECT stream matters: what the peer still sends on it is not
        // read.
        if let Some(stream) = self.streams.get_mut(&sid).filter(|stream| stream.recv_open) {
            stream.recv_open = false;
            stream.inbuf.clear();
            self.stop_recv(sid, h3_code(code::H3_NO_ERROR));
        }
        self.forget_if_done(sid);
        self.drop_session_streams(sid, cx);
        let session = SessionId { conn: cx.id, stream: u64::from(sid) };
        cx.emit(Event::SessionClosed { session, closed });
    }

    /// Resets and forgets every stream of session `sid`, telling the asker of each it knew.
    fn drop_session_streams(&mut self, sid: StreamId, cx: &mut Cx<'_, 'a>) {
        // The session's end is its streams' last word: no acknowledgement is told after it.
        with alloc = self.alloc.local() { self.acking.retain(|_, session| *session != sid); }
        let gone = h3_code(code::WEBTRANSPORT_SESSION_GONE);
        let mut after = None;
        while let Some(id) = next_matching(&self.streams, after, |stream| {
            matches!(stream.kind, Kind::Wt { session, .. } if session == sid)
        }) {
            after = Some(id);
            let Some(stream) = (with alloc = self.alloc.local() { self.streams.remove(&id) }) else { continue };
            let told = matches!(stream.kind, Kind::Wt { open: true, .. });
            let (sends, receives) = (self.sends(id), self.receives(id));
            let at = StreamRef { conn: cx.id, stream: u64::from(id) };
            if receives && stream.recv_open {
                self.stop_recv(id, gone);
                if told {
                    cx.emit(Event::StreamReset { stream: at, code: None });
                }
            }
            if sends && !stream.finished {
                self.reset_send(id, gone);
                if told {
                    cx.emit(Event::StreamStopped { stream: at, code: None });
                }
            }
        }
    }

    fn close_session(&mut self, sid: StreamId, code: u32, reason: &str, cx: &mut Cx<'_, 'a>) -> Result<(), Error<'a>> {
        let reason = frame::close_reason(reason);
        let Some(session) = self.sessions.get(&sid) else { return Ok(()) };
        let open = matches!(session.state, State::Open);
        let reserve = |why| error(self.alloc, Some(self.peer), Step::Session,
            format_args!("cannot buffer close on stream {sid}: {why:?}"));
        let closed = Closed::Local { code, reason: String::try_from_str_in(reason, self.alloc).map_err(reserve)? };
        if open && self.streams.contains_key(&sid) {
            if let Some(stream) = self.streams.get_mut(&sid) {
                // Four QUIC integers of at most eight bytes and the four-byte close code.
                stream.out.try_reserve(reason.len().saturating_add(36)).map_err(reserve)?;
                frame::put_close(&mut stream.out, code, reason);
                stream.fin = true;
            }
            self.flush(sid, cx);
            self.closing = Some(sid);
            self.linger = Some(cx.now.saturating_add(LINGER));
        } else {
            // Not open: no capsule to send, so the connection closes now.
            self.linger = Some(cx.now);
        }
        self.end_session(sid, closed, cx);
        Ok(())
    }

    /// Writes a frame on stream `id`.
    fn send_frame(&mut self, id: StreamId, ty: u64, payload: &[u8], cx: &mut Cx<'_, 'a>) {
        let Some(stream) = self.streams.get_mut(&id) else { return };
        if u64::try_from(payload.len()).map_or(true, |n| n > frame::MOST_FRAME)
            || stream.out.len().saturating_add(payload.len()).saturating_add(16) > MOST_SEND
        {
            return self.fail(code::H3_EXCESSIVE_LOAD, Step::Stream,
                format_args!("frame queue limit on stream {id}"), cx);
        }
        if let Err(why) = stream.out.try_reserve(payload.len().saturating_add(16)) {
            return self.fail(code::H3_EXCESSIVE_LOAD, Step::Stream,
                format_args!("cannot buffer frame on stream {id}: {why:?}"), cx);
        }
        frame::put(&mut stream.out, ty, payload);
        self.flush(id, cx);
    }

    /// Answers the CONNECT on `id` with `status` and finishes it, reading no more of it.
    fn answer(&mut self, id: StreamId, status: u16, cx: &mut Cx<'_, 'a>) -> Result<(), Error<'a>> {
        let mut digits = FixedString::<3>::new();
        fmt::write(&mut digits, format_args!("{status}")).map_err(|why|
            self.error(Step::Connect, format_args!("cannot encode CONNECT status: {why}")))?;
        let mut head = Scratch::new(self.alloc);
        let reserve = |why| error(self.alloc, Some(self.peer), Step::Connect,
            format_args!("cannot buffer CONNECT answer: {why:?}"));
        head.try_reserve(32).map_err(reserve)?;
        qpack::encode(&[(":status", digits.as_str())], &mut head);
        if let Some(stream) = self.streams.get_mut(&id) {
            stream.out.try_reserve(head.len().saturating_add(16)).map_err(reserve)?;
            frame::put(&mut stream.out, frame::HEADERS, head.as_slice());
            stream.fin = true;
            stream.recv_open = false;
            stream.inbuf.clear();
        }
        self.flush(id, cx);
        self.stop_recv(id, h3_code(code::H3_NO_ERROR));
        Ok(())
    }

    /// Hands what is queued on stream `id` to QUIC, as far as it takes it.
    fn flush(&mut self, id: StreamId, cx: &mut Cx<'_, 'a>) {
        let Some(stream) = self.streams.get_mut(&id) else { return };
        while stream.out_at < stream.out.len() {
            let Some(pending) = stream.out.as_slice().get(stream.out_at..) else {
                return self.fail(code::H3_FRAME_ERROR, Step::Stream,
                    format_args!("invalid write offset for stream {id}"), cx);
            };
            match self.quic.send_stream(id).write(pending) {
                Ok(0) => return,
                Ok(n) if n <= pending.len() => stream.out_at = stream.out_at.saturating_add(n),
                Ok(_) => return self.fail(code::H3_FRAME_ERROR, Step::Stream,
                    format_args!("QUIC wrote beyond the queued bytes for stream {id}"), cx),
                Err(WriteError::Blocked) => return,
                Err(WriteError::Stopped(_) | WriteError::ClosedStream) => {
                    // The peer's STOP_SENDING comes as its own event, which tells the asker.
                    stream.out.clear();
                    stream.out_at = 0;
                    stream.asked = false;
                    stream.finished = true;
                    return;
                }
            }
        }
        stream.out.clear();
        stream.out_at = 0;
        if core::mem::take(&mut stream.asked) {
            cx.emit(Event::StreamSent {
                stream: StreamRef { conn: cx.id, stream: u64::from(id) },
            });
        }
        if stream.fin && !stream.finished {
            stream.finished = true;
            match self.quic.send_stream(id).finish() {
                Ok(()) => {
                    // A stream the asker knows: its acknowledgement is owed to it.
                    if let Kind::Wt { session, open: true } = stream.kind {
                        #[cfg(test)]
                        if self.reqs.plant == requests::Plant::AckedAtSent {
                            let at = StreamRef { conn: cx.id, stream: u64::from(id) };
                            cx.emit(Event::StreamAcked { stream: at });
                            self.forget_if_done(id);
                            return;
                        }
                        let inserted = with alloc = self.alloc.local() { self.acking.try_insert(id, session) };
                        if let Err(err) = inserted {
                            return self.fail(code::H3_EXCESSIVE_LOAD, Step::Stream,
                                format_args!("cannot track acknowledgement for {id}: {:?}", err.why), cx);
                        }
                    }
                }
                // Stopped or gone: no acknowledgement comes, and the stop is its own event.
                Err(FinishError::Stopped(_) | FinishError::ClosedStream) => {}
            }
        }
        self.forget_if_done(id);
    }

    /// Forgets a WebTransport, CONNECT or served stream both of whose sides are over.
    fn forget_if_done(&mut self, id: StreamId) {
        let Some(stream) = self.streams.get(&id) else { return };
        if let Kind::Serve(n) = stream.kind {
            return self.forget_served(id, n);
        }
        if !matches!(stream.kind, Kind::Wt { .. })
            && !(stream.kind == Kind::Request && !self.sessions.contains_key(&id))
        {
            return;
        }
        if (!self.sends(id) || stream.finished) && (!self.receives(id) || !stream.recv_open) {
            with alloc = self.alloc.local() { self.streams.remove(&id); }
        }
    }

    fn on_quic(&mut self, event: blaze_quic::Event<'a>, cx: &mut Cx<'_, 'a>) {
        match event {
            blaze_quic::Event::HandshakeDataReady | blaze_quic::Event::DatagramsUnblocked => {}
            blaze_quic::Event::Connected => self.connected(cx),
            blaze_quic::Event::Ticket(ticket_data) => {
                if let Some(tickets) = cx.tickets.as_mut() {
                    match tickets.record_fresh(self.server_name.as_str(), ticket_data, self.alloc) {
                        Ok(ticket) => cx.emit(Event::Ticket { ticket }),
                        Err(error) => cx.emit(Event::Refused { peer: self.peer, error }),
                    }
                }
            }
            blaze_quic::Event::ConnectionLost { reason } => {
                // A timeout during QUIC draining must not replace the original cause.
                self.settings_due = None;
                self.linger = None;
                let clean = match &reason {
                    ConnectionError::LocallyClosed => self.failed.is_none(),
                    ConnectionError::ApplicationClosed(close) => {
                        self.connected && close.error_code.into_inner() == code::H3_NO_ERROR
                    }
                    ConnectionError::ConnectionClosed(close) => {
                        self.connected && close.error_code == TransportErrorCode::NO_ERROR
                    }
                    ConnectionError::VersionMismatch
                    | ConnectionError::TransportError(_)
                    | ConnectionError::TimedOut
                    | ConnectionError::Reset => false,
                };
                if clean {
                    let closed = Closed::ByPeer { code: 0, reason: String::new_in(self.alloc) };
                    self.end_sessions(&closed, cx);
                    let error = self.error(
                        Step::Request,
                        format_args!("the connection was closed with no error ({reason})"),
                    );
                    self.end_requests(&error, cx);
                    return;
                }
                let error = if let (Some(error), ConnectionError::LocallyClosed) = (&self.failed, &reason) {
                    error.clone()
                } else if !self.connected {
                    let failure = requests::HandshakeFailure(&reason);
                    match self.pin_check.as_ref().and_then(|check| check.refusal()) {
                        Some(why) => self.error(Step::Handshake, format_args!("{failure}: {why}")),
                        None => self.error(Step::Handshake, format_args!("{failure}")),
                    }
                } else {
                    self.error(Step::Session, format_args!("{reason}"))
                };
                self.end_sessions(&Closed::Failed(error.clone()), cx);
                self.end_requests(&error, cx);
                self.lost = Some(error);
            }
            blaze_quic::Event::Stream(StreamEvent::Opened { dir }) => loop {
                let Some(id) = self.quic.streams().accept(dir) else { break };
                if self.streams.len() >= MOST_STREAMS || cx.events.len() >= EVENT_HIGH_WATER {
                    return self.fail(code::H3_EXCESSIVE_LOAD, Step::Stream,
                        format_args!("peer stream or event limit reached"), cx);
                }
                let kind = if dir == Dir::Uni { Kind::PeerUni } else { Kind::PeerBidi };
                if dir == Dir::Bi && self.side == Side::Server {
                    self.seen_bidi(id);
                }
                let stream = Stream::new(kind, self.alloc);
                let inserted = with alloc = self.alloc.local() { self.streams.try_insert(id, stream) };
                if let Err(err) = inserted {
                    return self.fail(code::H3_EXCESSIVE_LOAD, Step::Stream,
                        format_args!("cannot store peer stream {id}: {:?}", err.why), cx);
                }
                self.read(id, cx);
            },
            blaze_quic::Event::Stream(StreamEvent::Readable { id }) => self.read(id, cx),
            blaze_quic::Event::Stream(StreamEvent::Writable { id }) => self.flush(id, cx),
            blaze_quic::Event::Stream(StreamEvent::Finished { id }) => {
                if self.closing == Some(id) {
                    self.closing = None;
                    self.linger = Some(cx.now);
                }
                let acked = with alloc = self.alloc.local() { self.acking.remove(&id) };
                if acked.is_some() {
                    cx.emit(Event::StreamAcked { stream: StreamRef { conn: cx.id, stream: u64::from(id) } });
                }
            }
            blaze_quic::Event::Stream(StreamEvent::Stopped { id, error_code }) => {
                self.stopped(id, error_code, cx)
            }
            blaze_quic::Event::Stream(StreamEvent::Available { .. }) => {
                self.send_waiting(cx);
                for (sid, session) in self.sessions.iter() {
                    if matches!(session.state, State::Open) {
                        let session = SessionId { conn: cx.id, stream: u64::from(*sid) };
                        cx.emit(Event::StreamsAvailable { session });
                    }
                }
            }
            blaze_quic::Event::DatagramReceived => {
                loop {
                    let Some(bytes) = self.quic.datagrams().pop_received() else { break };
                    let Some((sid, n)) = varint::get(bytes.as_slice()).and_then(|(quarter, n)| {
                        quarter.checked_mul(4).and_then(quic_id).map(|sid| (sid, n))
                    }) else {
                        self.fail(
                            code::H3_DATAGRAM_ERROR,
                            Step::Datagram,
                            format_args!("a datagram with no quarter stream ID (RFC 9297, 2.1)"),
                            cx,
                        );
                        return;
                    };
                    // A datagram of a session not open (yet, or any more) is dropped, as
                    // datagrams may be.
                    if matches!(self.sessions.get(&sid).map(|it| &it.state), Some(State::Open)) {
                        let session = SessionId { conn: cx.id, stream: u64::from(sid) };
                        let Some(data) = bytes.as_slice().get(n..) else {
                            return self.fail(code::H3_DATAGRAM_ERROR, Step::Datagram,
                                format_args!("truncated datagram stream ID"), cx);
                        };
                        if cx.events.len() >= EVENT_HIGH_WATER {
                            // DATAGRAM is unreliable. Keep draining the QUIC receive queue.
                            continue;
                        }
                        let bytes = match Scratch::try_from_slice_in(data, self.alloc) {
                            Ok(bytes) => bytes,
                            Err(why) => return self.fail(code::H3_EXCESSIVE_LOAD, Step::Datagram,
                                format_args!("cannot buffer datagram for {sid}: {why:?}"), cx),
                        };
                        cx.emit(Event::Datagram { session, bytes });
                    }
                }
            }
        }
    }

    /// The handshake is done: this side's control stream and SETTINGS go out.
    fn connected(&mut self, cx: &mut Cx<'_, 'a>) {
        // Repeating this transition could resend previously rejected early data.
        if self.connected {
            return self.fail(code::H3_STREAM_CREATION_ERROR, Step::Handshake,
                format_args!("duplicate handshake completion"), cx);
        }
        self.connected = true;
        // First, so the streams blaze-quic discarded with refused early data are forgotten
        // before any stream (the control stream's included) takes their IDs again.
        self.requests_connected();
        let Some(id) = self.quic.streams().open(Dir::Uni) else {
            self.fail(
                code::H3_STREAM_CREATION_ERROR,
                Step::Settings,
                format_args!("the peer allows no unidirectional stream for HTTP/3's control stream"),
                cx,
            );
            return;
        };
        let mut control = Stream::new(Kind::Control, self.alloc);
        control.recv_open = false;
        // One stream type and two frame integers, then two integers per setting.
        let size = 24usize.saturating_add(frame::OURS.len().saturating_mul(16));
        if let Err(why) = control.out.try_reserve(size) {
            return self.fail(code::H3_EXCESSIVE_LOAD, Step::Settings,
                format_args!("cannot buffer SETTINGS: {why:?}"), cx);
        }
        varint::put(&mut control.out, frame::STREAM_CONTROL);
        frame::put_settings(&mut control.out);
        let inserted = with alloc = self.alloc.local() { self.streams.try_insert(id, control) };
        if let Err(err) = inserted {
            return self.fail(code::H3_EXCESSIVE_LOAD, Step::Settings,
                format_args!("cannot store control stream: {:?}", err.why), cx);
        }
        self.flush(id, cx);
        if self.peer_settings.is_none() {
            self.settings_due = Some(cx.now.saturating_add(SETTINGS_WAIT));
        }
        // Requests need no SETTINGS first (RFC 9114, 6.2.1): the defaults allow them.
        self.send_waiting(cx);
    }

    fn stopped(&mut self, id: StreamId, code: VarInt, cx: &mut Cx<'_, 'a>) {
        // A finished stream the peer stopped before acknowledging it: the stop is what the
        // asker hears in place of [`Event::StreamAcked`], even when the stream was forgotten
        // (both its sides over).
        let acking = with alloc = self.alloc.local() { self.acking.remove(&id) };
        let Some(stream) = self.streams.get_mut(&id) else {
            if acking.is_some_and(|session| self.sessions.contains_key(&session)) {
                let at = StreamRef { conn: cx.id, stream: u64::from(id) };
                cx.emit(Event::StreamStopped { stream: at, code: frame::h3_to_wt(code.into_inner()) });
            }
            return;
        };
        stream.out.clear();
        stream.out_at = 0;
        stream.asked = false;
        stream.finished = true;
        match stream.kind {
            Kind::Control => {
                self.fail(
                    code::H3_CLOSED_CRITICAL_STREAM,
                    Step::Stream,
                    format_args!("the peer stopped this side's control stream"),
                    cx,
                );
            }
            Kind::Request => {
                // H3_NO_ERROR only says the peer wants no more of this side's request (RFC 9114
                // 4.1): its answer, a close capsule or its FIN still comes on the stream and ends
                // the session, and may already be here, behind this event. Read it first.
                self.read(id, cx);
                if code.into_inner() != code::H3_NO_ERROR && self.sessions.contains_key(&id) {
                    let error = self.error(
                        Step::Session,
                        format_args!(
                            "the peer stopped the session's CONNECT stream with code {code}"
                        ),
                    );
                    self.end_session(id, Closed::Failed(error), cx);
                }
                self.forget_if_done(id);
            }
            Kind::Wt { open: true, .. } => {
                let at = StreamRef { conn: cx.id, stream: u64::from(id) };
                cx.emit(Event::StreamStopped {
                    stream: at,
                    code: frame::h3_to_wt(code.into_inner()),
                });
                self.forget_if_done(id);
            }
            // The client cancelled: its answer is not sent (what was queued is dropped above).
            Kind::Serve(_) => self.forget_if_done(id),
            // A request is sent whole with its FIN, so a server that stops it wants nothing
            // more of it; a refusal comes as the reset of its answer, which ends it.
            Kind::Get(_) | Kind::PeerUni | Kind::PeerBidi | Kind::PeerControl
            | Kind::Qpack(_) | Kind::Wt { open: false, .. } => {}
        }
    }

    /// Reads stream `id` as far as blaze-quic has it and its window allows.
    fn read(&mut self, id: StreamId, cx: &mut Cx<'_, 'a>) {
        while self.failed.is_none() {
            let Some(stream) = self.streams.get(&id) else { return };
            if !stream.recv_open {
                return;
            }
            let room = match stream.kind {
                Kind::Wt { open: true, .. } | Kind::Get(_) => {
                    WINDOW.saturating_sub(stream.unconsumed)
                }
                // Held for a session not yet open: read no further than its header.
                Kind::Wt { open: false, .. } => 0,
                Kind::PeerUni | Kind::PeerBidi | Kind::PeerControl | Kind::Control
                | Kind::Qpack(_) | Kind::Request | Kind::Serve(_) => WINDOW,
            };
            if room == 0 {
                return;
            }
            // One read's bytes, at most WINDOW.
            let mut got = Scratch::new(self.alloc);
            let mut end = None;
            let mut invalid_chunk = false;
            let mut allocation_error = None;
            {
                let mut recv = self.quic.recv_stream(id);
                let Ok(mut chunks) = recv.read(true) else {
                    if let Some(stream) = self.streams.get_mut(&id) {
                        stream.recv_open = false;
                    }
                    return;
                };
                while got.len() < room {
                    let remaining = room.saturating_sub(got.len());
                    match chunks.next(remaining) {
                        Ok(Some(chunk)) if !chunk.bytes.is_empty() && chunk.bytes.len() <= remaining => {
                            if let Err(why) = got.try_extend_from_slice(chunk.bytes.as_slice()) {
                                allocation_error = Some(why);
                                break;
                            }
                        }
                        Ok(Some(_)) => {
                            invalid_chunk = true;
                            break;
                        }
                        Ok(None) => {
                            end = Some(End::Fin);
                            break;
                        }
                        Err(ReadError::Blocked) => break,
                        Err(ReadError::Reset(code)) => {
                            end = Some(End::Reset(code.into_inner()));
                            break;
                        }
                    }
                }
                // Whether a frame must go out for the credit freed: transmits are polled after
                // every call anyway.
                chunks.finalize();
            }
            if let Some(why) = allocation_error {
                return self.fail(code::H3_EXCESSIVE_LOAD, Step::Stream,
                    format_args!("cannot buffer read on stream {id}: {why:?}"), cx);
            }
            if invalid_chunk {
                return self.fail(code::H3_FRAME_ERROR, Step::Stream,
                    format_args!("invalid read size on stream {id}"), cx);
            }
            let more = got.len() >= room && end.is_none();
            self.took(id, got, end, cx);
            if !more {
                return;
            }
        }
    }

    /// Takes bytes read from stream `id`, and its end when it came.
    fn took(&mut self, id: StreamId, got: Scratch<'a, u8>, end: Option<End>, cx: &mut Cx<'_, 'a>) {
        let Some(stream) = self.streams.get_mut(&id) else { return };
        if end.is_some() {
            stream.ended = end;
            stream.recv_open = false;
        }
        if !fits_buffer(stream.inbuf.len(), got.len(), WINDOW) {
            return self.fail(code::H3_EXCESSIVE_LOAD, Step::Stream,
                format_args!("input buffer limit on stream {id}"), cx);
        }
        if stream.inbuf.is_empty() {
            stream.inbuf = got;
        } else if let Err(why) = stream.inbuf.try_extend_from_slice(got.as_slice()) {
            return self.fail(code::H3_EXCESSIVE_LOAD, Step::Stream,
                format_args!("cannot append input on stream {id}: {why:?}"), cx);
        }
        if let Kind::Wt { open: true, .. } = stream.kind {
            self.deliver(id, cx);
            self.tell_end(id, cx);
            self.forget_if_done(id);
            return;
        }
        // A stream that turns into an open WebTransport stream here is told its end by
        // `opened`; a held one keeps it until its session opens.
        self.parse(id, cx);
        let Some(stream) = self.streams.get(&id) else { return };
        let Some(end) = end else { return };
        match stream.kind {
            Kind::PeerControl | Kind::Qpack(_) => {
                self.fail(
                    code::H3_CLOSED_CRITICAL_STREAM,
                    Step::Stream,
                    format_args!("the peer closed one of its critical streams (control or QPACK)"),
                    cx,
                );
            }
            Kind::Request => {
                if matches!(end, End::Fin) && !stream.inbuf.is_empty() {
                    return self.fail(
                        code::H3_FRAME_ERROR,
                        Step::Connect,
                        format_args!("stream {id} ended inside a frame"),
                        cx,
                    );
                }
                if let Some(session) = self.sessions.get(&id) {
                    let closed = match end {
                        End::Reset(code) => Closed::Failed(self.error(
                            Step::Session,
                            format_args!(
                                "the peer reset the session's CONNECT stream with code {code:#x}"
                            ),
                        )),
                        End::Fin if !session.capsules.is_empty() || matches!(session.state, State::Connecting) => {
                            Closed::Failed(self.error(
                                Step::Session,
                                format_args!("CONNECT stream {id} ended inside a capsule or before its answer"),
                            ))
                        }
                        // A FIN with no capsule is a close with code 0 (the draft, 6).
                        End::Fin => Closed::ByPeer { code: 0, reason: String::new_in(self.alloc) },
                    };
                    self.peer_closed(id, closed, cx);
                } else if stream.fin {
                    self.forget_if_done(id);
                } else {
                    with alloc = self.alloc.local() { self.streams.remove(&id); }
                }
            }
            // A stream that ended before its header: nothing to say.
            Kind::PeerUni | Kind::PeerBidi => {
                with alloc = self.alloc.local() { self.streams.remove(&id); }
            }
            Kind::Get(n) => self.get_ended(n, end, cx),
            Kind::Serve(_) => self.forget_if_done(id),
            Kind::Wt { open: false, .. } | Kind::Control | Kind::Wt { open: true, .. } => {}
        }
    }

    /// The peer closed session `sid`: this side finishes its CONNECT stream and closes the
    /// connection once that is acknowledged.
    fn peer_closed(&mut self, sid: StreamId, closed: Closed<'a>, cx: &mut Cx<'_, 'a>) {
        if let Some(stream) = self.streams.get_mut(&sid) {
            stream.fin = true;
            stream.recv_open = false;
        }
        self.flush(sid, cx);
        self.closing = Some(sid);
        self.linger = Some(cx.now.saturating_add(LINGER));
        self.end_session(sid, closed, cx);
    }

    /// Hands an open WebTransport stream's buffered bytes to the asker.
    fn deliver(&mut self, id: StreamId, cx: &mut Cx<'_, 'a>) {
        let alloc = self.alloc;
        let Some(stream) = self.streams.get_mut(&id) else { return };
        if stream.inbuf.is_empty() {
            return;
        }
        // The buffer itself goes to the asker; the stream starts an empty one.
        let bytes = core::mem::replace(&mut stream.inbuf, Scratch::new(alloc));
        if cx.events.len() >= EVENT_HIGH_WATER {
            return self.fail(code::H3_EXCESSIVE_LOAD, Step::Stream,
                format_args!("event queue full on stream {id}"), cx);
        }
        stream.unconsumed = stream.unconsumed.saturating_add(bytes.len());
        cx.emit(Event::StreamData {
            stream: StreamRef { conn: cx.id, stream: u64::from(id) },
            bytes,
        });
    }

    /// Parses what stream `id` has buffered, as its kind reads it.
    fn parse(&mut self, id: StreamId, cx: &mut Cx<'_, 'a>) {
        loop {
            let Some(stream) = self.streams.get_mut(&id) else { return };
            match stream.kind {
                Kind::PeerUni => {
                    let Some((ty, n)) = varint::get(stream.inbuf.as_slice()) else { return };
                    match ty {
                        frame::STREAM_CONTROL => {
                            if self.peer_control.is_some() {
                                self.fail(
                                    code::H3_STREAM_CREATION_ERROR,
                                    Step::Settings,
                                    format_args!("the peer opened a second control stream"),
                                    cx,
                                );
                                return;
                            }
                            if n > stream.inbuf.len() {
                                return self.fail(code::H3_FRAME_ERROR, Step::Stream,
                                    format_args!("invalid control header length"), cx);
                            }
                            stream.inbuf.discard_prefix(n);
                            stream.kind = Kind::PeerControl;
                            self.peer_control = Some(id);
                        }
                        frame::STREAM_QPACK_ENCODER | frame::STREAM_QPACK_DECODER => {
                            let slot = if ty == frame::STREAM_QPACK_ENCODER {
                                &mut self.peer_encoder
                            } else {
                                &mut self.peer_decoder
                            };
                            if slot.is_some() {
                                return self.fail(
                                    code::H3_STREAM_CREATION_ERROR,
                                    Step::Stream,
                                    format_args!("duplicate QPACK stream of type {ty:#x}"),
                                    cx,
                                );
                            }
                            *slot = Some(id);
                            stream.inbuf.discard_prefix(n);
                            stream.kind = if ty == frame::STREAM_QPACK_ENCODER {
                                Kind::Qpack(Instructions::Encoder)
                            } else {
                                Kind::Qpack(Instructions::Decoder)
                            };
                        }
                        frame::STREAM_PUSH => {
                            // No MAX_PUSH_ID is ever sent, so no push ID is allowed (RFC 9114,
                            // 4.6), and a server never takes one.
                            let code = if self.side == Side::Server {
                                code::H3_STREAM_CREATION_ERROR
                            } else {
                                code::H3_ID_ERROR
                            };
                            self.fail(
                                code,
                                Step::Stream,
                                format_args!(
                                    "the peer opened push stream {id}, and no push was allowed"
                                ),
                                cx,
                            );
                            return;
                        }
                        frame::STREAM_WEBTRANSPORT => {
                            let Some((session, m)) = stream.inbuf.as_slice().get(n..).and_then(varint::get) else { return };
                            let Some(end) = frame_end(n, m, stream.inbuf.len()) else {
                                return self.fail(code::H3_FRAME_ERROR, Step::Stream,
                                    format_args!("invalid WebTransport header length"), cx);
                            };
                            stream.inbuf.discard_prefix(end);
                            self.wt_header(id, session, cx);
                        }
                        // A type this endpoint does not know, GREASE included (RFC 9114, 6.2).
                        _ => {
                            with alloc = self.alloc.local() { self.streams.remove(&id); }
                            self.stop_recv(id, h3_code(code::H3_STREAM_CREATION_ERROR));
                            return;
                        }
                    }
                }
                Kind::PeerBidi => {
                    let Some((first, n)) = varint::get(stream.inbuf.as_slice()) else { return };
                    if first == frame::WEBTRANSPORT_STREAM {
                        let Some((session, m)) = stream.inbuf.as_slice().get(n..).and_then(varint::get) else { return };
                        let Some(end) = frame_end(n, m, stream.inbuf.len()) else {
                            return self.fail(code::H3_FRAME_ERROR, Step::Stream,
                                format_args!("invalid WebTransport header length"), cx);
                        };
                        stream.inbuf.discard_prefix(end);
                        self.wt_header(id, session, cx);
                    } else if self.side == Side::Server {
                        stream.kind = Kind::Request;
                    } else {
                        self.fail(
                            code::H3_STREAM_CREATION_ERROR,
                            Step::Stream,
                            format_args!(
                                "the server opened bidirectional stream {id} that is not WebTransport's"
                            ),
                            cx,
                        );
                        return;
                    }
                }
                Kind::PeerControl => return self.control_frames(id, cx),
                Kind::Request => return self.request_frames(id, cx),
                Kind::Get(n) => return self.get_frames(id, n, cx),
                Kind::Serve(n) => return self.serve_frames(id, n, cx),
                Kind::Qpack(instructions) => {
                    match instructions.consumed(stream.inbuf.as_slice()) {
                        Ok(n) => stream.inbuf.discard_prefix(n),
                        Err(code) => return self.fail(code, Step::Stream,
                            format_args!("invalid QPACK instruction for static fields"), cx),
                    }
                    return;
                }
                Kind::Wt { open: true, .. } => return self.deliver(id, cx),
                Kind::Wt { open: false, .. } | Kind::Control => return,
            }
        }
    }

    /// A WebTransport stream named its session: it is the session's if that is open, held if
    /// the session may yet open, refused past [`MOST_HELD`].
    fn wt_header(&mut self, id: StreamId, session: u64, cx: &mut Cx<'_, 'a>) {
        let Some(sid) =
            quic_id(session).filter(|it| it.dir() == Dir::Bi && it.initiator() == Side::Client)
        else {
            with alloc = self.alloc.local() { self.streams.remove(&id); }
            self.fail(
                code::H3_ID_ERROR,
                Step::Stream,
                format_args!(
                    "stream {id} names session {session}, which is not a client's bidirectional stream"
                ),
                cx,
            );
            return;
        };
        let open = matches!(self.sessions.get(&sid).map(|it| &it.state), Some(State::Open));
        if !open {
            let held = self
                .streams
                .values()
                .filter(|it| matches!(it.kind, Kind::Wt { open: false, .. }))
                .count();
            if held >= MOST_HELD {
                with alloc = self.alloc.local() { self.streams.remove(&id); }
                let refused = h3_code(code::WEBTRANSPORT_BUFFERED_STREAM_REJECTED);
                self.stop_recv(id, refused);
                if id.dir() == Dir::Bi {
                    self.reset_send(id, refused);
                }
                return;
            }
        }
        if open {
            self.opened(sid, id, cx);
        } else if let Some(stream) = self.streams.get_mut(&id) {
            // Held: a stream may outrun its session's answer (the draft, 4.6), and one whose
            // session never opens stays held until its connection ends, at most MOST_HELD.
            stream.kind = Kind::Wt { session: sid, open: false };
        }
    }

    /// Session `sid` opened: the streams held for it are its now.
    fn release(&mut self, sid: StreamId, cx: &mut Cx<'_, 'a>) {
        let mut held = FixedVec::<StreamId, MOST_HELD>::new();
        let collected = self.streams.iter()
            .filter(|(_, stream)| stream.kind == Kind::Wt { session: sid, open: false })
            .try_for_each(|(id, _)| held.push(*id));
        if collected.is_err() {
            return self.fail(code::H3_EXCESSIVE_LOAD, Step::Stream,
                format_args!("too many streams held for {sid}"), cx);
        }
        for id in held.iter().copied() {
            self.opened(sid, id, cx);
        }
    }

    fn control_frames(&mut self, id: StreamId, cx: &mut Cx<'_, 'a>) {
        let mut at = 0;
        while self.failed.is_none() {
            let Some(stream) = self.streams.get_mut(&id) else { return };
            let Some(rest) = stream.inbuf.as_slice().get(at..) else {
                return self.fail(code::H3_FRAME_ERROR, Step::Settings,
                    format_args!("invalid control frame offset"), cx);
            };
            let found = match frame::next(rest) {
                Ok(None) => {
                    stream.inbuf.discard_prefix(at);
                    return;
                }
                Ok(Some(found)) => found,
                Err(error) => {
                    return self.fail(error.code(), Step::Settings, format_args!("{}", error.why), cx);
                }
            };
            let Some(end) = frame_end(at, found.len, stream.inbuf.len()) else {
                return self.fail(code::H3_FRAME_ERROR, Step::Settings,
                    format_args!("invalid control frame length"), cx);
            };
            at = end;
            let ty = found.ty;
            match ty {
                frame::SETTINGS if self.peer_settings.is_none() => {
                    let settings = match frame::parse_settings(found.payload) {
                        Ok(settings) => settings,
                        Err(error) => {
                            return self.fail(error.code(), Step::Settings, format_args!("{}", error.why), cx);
                        }
                    };
                    self.peer_settings = Some(settings);
                    self.settings_due = None;
                    self.settings_came(cx);
                }
                _ if self.peer_settings.is_none() => {
                    return self.fail(
                        code::H3_MISSING_SETTINGS,
                        Step::Settings,
                        format_args!("the control stream's first frame is {ty:#x}, not SETTINGS"),
                        cx,
                    );
                }
                frame::SETTINGS | frame::DATA | frame::HEADERS | frame::PUSH_PROMISE
                | frame::WEBTRANSPORT_STREAM => {
                    return self.fail(
                        code::H3_FRAME_UNEXPECTED,
                        Step::Settings,
                        format_args!("frame {ty:#x} on the control stream after SETTINGS"),
                        cx,
                    );
                }
                frame::MAX_PUSH_ID if self.side == Side::Client => {
                    return self.fail(
                        code::H3_FRAME_UNEXPECTED,
                        Step::Settings,
                        format_args!("the server sent MAX_PUSH_ID"),
                        cx,
                    );
                }
                frame::GOAWAY | frame::MAX_PUSH_ID | frame::CANCEL_PUSH => {
                    let Some((value, _)) =
                        varint::get(found.payload).filter(|(_, n)| *n == found.payload.len())
                    else {
                        return self.fail(
                            code::H3_FRAME_ERROR,
                            Step::Settings,
                            format_args!("control frame {ty:#x} must contain exactly one ID"),
                            cx,
                        );
                    };
                    if ty == frame::GOAWAY {
                        self.goaway_came(value, cx);
                        let sid = StreamId::new(Side::Client, Dir::Bi, 0);
                        if self.side == Side::Client && value == 0
                            && matches!(self.sessions.get(&sid).map(|s| &s.state), Some(State::Connecting))
                        {
                            let error = self.error(Step::Connect, format_args!("GOAWAY excluded CONNECT"));
                            self.linger = Some(cx.now);
                            self.end_session(sid, Closed::Failed(error), cx);
                        }
                    } else if ty == frame::MAX_PUSH_ID
                        && self.max_push_id.map_or(true, |before| value >= before)
                    {
                        self.max_push_id = Some(value);
                    } else {
                        // No push ID was issued, so none can be cancelled.
                        return self.fail(
                            code::H3_ID_ERROR,
                            Step::Settings,
                            format_args!("invalid push ID {value} in frame {ty:#x}"),
                            cx,
                        );
                    }
                }
                // Unknown and GREASE frames.
                _ => {}
            }
        }
    }

    /// The peer's SETTINGS came: a server hands over the CONNECTs that waited for them, and a
    /// client sends its CONNECT if the server takes WebTransport.
    fn settings_came(&mut self, cx: &mut Cx<'_, 'a>) {
        for (&sid, session) in self.sessions.iter_mut() {
            let State::Held(request) = &session.state else { continue };
            let draft02 = draft02(request.headers.as_slice().iter().map(|(n, v)| (n.as_str(), v.as_str())));
            let State::Held(request) =
                core::mem::replace(&mut session.state, State::Requested { draft02 })
            else { continue };
            cx.emit(Event::SessionRequest {
                session: SessionId { conn: cx.id, stream: u64::from(sid) },
                request,
            });
        }
        let Some(connect) = self.connect.take() else { return };
        let sid = StreamId::new(Side::Client, Dir::Bi, 0);
        let settings = self.peer_settings.unwrap_or_default();
        if let Err(missing) = settings.serves_webtransport() {
            let error = self.error(
                Step::Settings,
                format_args!("the server does not take WebTransport: {missing}"),
            );
            self.linger = Some(cx.now);
            self.end_session(sid, Closed::Failed(error), cx);
            return;
        }
        match self.quic.streams().open(Dir::Bi) {
            Some(id) if id == sid => {}
            None | Some(_) => {
                let error = self.error(
                    Step::Connect,
                    format_args!("the CONNECT's stream could not be opened as the connection's first"),
                );
                self.linger = Some(cx.now);
                self.end_session(sid, Closed::Failed(error), cx);
                return;
            }
        }
        let stream = Stream::new(Kind::Request, self.alloc);
        let inserted = with alloc = self.alloc.local() { self.streams.try_insert(sid, stream) };
        if let Err(err) = inserted {
            return self.fail(code::H3_EXCESSIVE_LOAD, Step::Connect,
                format_args!("cannot store CONNECT stream: {:?}", err.why), cx);
        }
        if let Some(session) = self.sessions.get_mut(&sid) {
            session.state = State::Connecting;
        }
        self.send_frame(sid, frame::HEADERS, connect.head.as_slice(), cx);
    }

    fn request_frames(&mut self, id: StreamId, cx: &mut Cx<'_, 'a>) {
        let Some(stream) = self.streams.get_mut(&id) else { return };
        // Process a batch in place. Only an incomplete suffix needs moving.
        let mut input = core::mem::replace(&mut stream.inbuf, Scratch::new(self.alloc));
        let mut at = 0;
        while at < input.len() {
            let Some(stream) = self.streams.get(&id) else { return };
            if stream.kind != Kind::Request || stream.fin || self.failed.is_some() {
                return;
            }
            let Some(rest) = input.as_slice().get(at..) else {
                return self.fail(code::H3_FRAME_ERROR, Step::Connect,
                    format_args!("invalid CONNECT frame offset"), cx);
            };
            let found = match frame::next(rest) {
                Ok(None) => break,
                Ok(Some(found)) => found,
                Err(error) => {
                    return self.fail(error.code(), Step::Connect, format_args!("{}", error.why), cx);
                }
            };
            let Some(end) = frame_end(at, found.len, input.len()) else {
                return self.fail(code::H3_FRAME_ERROR, Step::Connect,
                    format_args!("invalid CONNECT frame length"), cx);
            };
            at = end;
            let ty = found.ty;
            let state = self.sessions.get(&id).map(|it| &it.state);
            if state.is_none() && self.side == Side::Client {
                // An answer for no session of this client's (one that ended, or a test's raw
                // request): skipped.
                continue;
            }
            match ty {
                frame::HEADERS if state.is_none() => {
                    self.connect_came(id, found.payload, cx);
                    let Some(stream) = self.streams.get_mut(&id) else { return };
                    if let Kind::Serve(n) = stream.kind {
                        // A plain request may have DATA in the same read as its HEADERS.
                        input.discard_prefix(at);
                        stream.inbuf = input;
                        return self.serve_frames(id, n, cx);
                    }
                }
                frame::HEADERS if matches!(state, Some(State::Connecting)) => {
                    self.answer_came(id, found.payload, cx);
                }
                frame::DATA if matches!(state, Some(State::Open)) => {
                    self.capsules(id, found.payload, cx);
                }
                frame::DATA | frame::HEADERS | frame::SETTINGS | frame::GOAWAY
                | frame::MAX_PUSH_ID | frame::CANCEL_PUSH | frame::PUSH_PROMISE
                | frame::WEBTRANSPORT_STREAM => {
                    return self.fail(
                        code::H3_FRAME_UNEXPECTED,
                        Step::Connect,
                        format_args!("frame {ty:#x} on a CONNECT stream where it may not be"),
                        cx,
                    );
                }
                // Unknown and GREASE frames.
                _ => {}
            }
        }
        if let Some(stream) = self.streams.get_mut(&id) {
            if at != 0 {
                input.discard_prefix(at);
            }
            stream.inbuf = input;
        }
    }

    /// A CONNECT's field section came on stream `id`.
    fn connect_came(&mut self, id: StreamId, block: &[u8], cx: &mut Cx<'_, 'a>) {
        let alloc = self.alloc;
        let fields = match qpack::decode(block, alloc) {
            Ok(it) => it,
            Err(why) if why.code() == code::H3_MESSAGE_ERROR => {
                self.reject_stream(id, why.code());
                self.drop_session_streams(id, cx);
                let error = self.error(Step::Connect, format_args!("malformed request field section: {why}"));
                cx.emit(Event::Refused { peer: self.peer, error });
                return;
            }
            Err(why) => {
                return self.fail(
                    why.code(),
                    Step::Connect,
                    format_args!("{why}"),
                    cx,
                );
            }
        };
        let connect = fields.get(":method") == Some("CONNECT");
        let Some(headers) = requests::valid_request(&fields)
            .filter(|headers| !connect || headers.length.is_none())
        else {
            self.reject_stream(id, code::H3_MESSAGE_ERROR);
            self.drop_session_streams(id, cx);
            let error = self.error(Step::Connect, format_args!("malformed request field section"));
            cx.emit(Event::Refused { peer: self.peer, error });
            return;
        };
        if !connect && self.serve_came(id, &fields, headers.length, cx) {
            return;
        }
        let field = |name: &str| fields.get(name);
        let refused = match (
            field(":method"),
            field(":protocol"),
            field(":scheme"),
            field(":authority"),
            field(":path"),
        ) {
            (Some("CONNECT"), Some("webtransport"), Some("https"), Some(_), Some(_)) => {
                // Our SETTINGS advertise one concurrent session, including pending CONNECTs.
                if self.sessions.is_empty() {
                    None
                } else {
                    Some((429, self.error(Step::Connect, format_args!("a session is already active"))))
                }
            }
            (Some("CONNECT"), Some(protocol), Some(_) | None, Some(_) | None, Some(_) | None)
                if protocol != "webtransport" => Some((
                501,
                self.error(
                    Step::Connect,
                    format_args!(
                        "a CONNECT for `{protocol}`, which this endpoint does not speak (only webtransport)"
                    ),
                ),
            )),
            (
                method @ (None | Some(_)),
                protocol @ (None | Some(_)),
                scheme @ (None | Some(_)),
                authority @ (None | Some(_)),
                path @ (None | Some(_)),
            ) => Some((
                400,
                self.error(
                    Step::Connect,
                    format_args!(
                        "a request that is not a WebTransport CONNECT: :method {method:?}, :protocol {protocol:?}, :scheme {scheme:?}, :authority {authority:?}, :path {path:?}"
                    ),
                ),
            )),
        };
        if let Some((status, error)) = refused {
            if let Err(why) = self.answer(id, status, cx) {
                return self.fail_with(code::H3_EXCESSIVE_LOAD, why, cx);
            }
            self.drop_session_streams(id, cx);
            cx.emit(Event::Refused { peer: self.peer, error });
            return;
        }
        let owned = |text: &str| String::try_from_str_in(text, alloc);
        let build = || -> Result<SessionRequest<'a>, blaze_own::AllocFailure> {
            let mut headers = Scratch::new(alloc);
            for (name, value) in fields.iter() {
                headers.try_push((owned(name)?, owned(value)?))?;
            }
            Ok(SessionRequest {
                peer: self.peer,
                authority: owned(field(":authority").unwrap_or_default())?,
                path: owned(field(":path").unwrap_or_default())?,
                origin: field("origin").map(owned).transpose()?,
                user_agent: field("user-agent").map(owned).transpose()?,
                headers,
            })
        };
        let request = match build() {
            Ok(request) => request,
            Err(why) => return self.fail(code::H3_EXCESSIVE_LOAD, Step::Connect,
                format_args!("cannot store CONNECT fields on stream {id}: {why:?}"), cx),
        };
        let session = SessionId { conn: cx.id, stream: u64::from(id) };
        let (state, event) = if self.peer_settings.is_some() {
            (State::Requested { draft02: draft02(fields.iter()) }, Some(Event::SessionRequest { session, request }))
        } else {
            (State::Held(request), None)
        };
        let session = Session { state, capsules: Scratch::new(alloc) };
        let inserted = with alloc = self.alloc.local() { self.sessions.try_insert(id, session) };
        if let Err(err) = inserted {
            return self.fail(code::H3_EXCESSIVE_LOAD, Step::Connect,
                format_args!("cannot store CONNECT session: {:?}", err.why), cx);
        }
        if let Some(event) = event {
            cx.emit(event);
        }
    }

    /// The answer to this client's CONNECT came.
    fn answer_came(&mut self, id: StreamId, block: &[u8], cx: &mut Cx<'_, 'a>) {
        let fields = match qpack::decode(block, self.alloc) {
            Ok(it) => it,
            Err(why) if why.code() == code::H3_MESSAGE_ERROR => {
                let error = self.error(Step::Connect, format_args!("{why}"));
                self.reject_stream(id, why.code());
                self.linger = Some(cx.now);
                return self.end_session(id, Closed::Failed(error), cx);
            }
            Err(why) => {
                return self.fail(
                    why.code(),
                    Step::Connect,
                    format_args!("{why}"),
                    cx,
                );
            }
        };
        let status = requests::valid_response(&fields)
            .filter(|(status, length)| *status >= 300 || length.is_none())
            .map(|(status, _)| status);
        match status {
            Some(100..=199) => {}
            Some(200..=299) => {
                if let Some(session) = self.sessions.get_mut(&id) {
                    session.state = State::Open;
                }
                cx.emit(Event::SessionOpened {
                    session: SessionId { conn: cx.id, stream: u64::from(id) },
                });
                self.release(id, cx);
            }
            Some(status) => {
                self.linger = Some(cx.now);
                self.end_session(id, Closed::Refused { status }, cx);
            }
            None => {
                let error = self.error(Step::Connect, format_args!("malformed CONNECT response fields"));
                self.reject_stream(id, code::H3_MESSAGE_ERROR);
                self.linger = Some(cx.now);
                self.end_session(id, Closed::Failed(error), cx);
            }
        }
    }

    /// DATA on an open session's CONNECT stream: its capsules.
    fn capsules(&mut self, id: StreamId, payload: &[u8], cx: &mut Cx<'_, 'a>) {
        let Some(session) = self.sessions.get_mut(&id) else { return };
        // At most one partial capsule plus one bounded DATA payload.
        if !fits_buffer(session.capsules.len(), payload.len(), WINDOW)
            || u64::try_from(payload.len()).map_or(true, |n| n > frame::MOST_FRAME)
        {
            return self.fail(code::H3_EXCESSIVE_LOAD, Step::Session,
                format_args!("capsule buffer limit on stream {id}"), cx);
        }
        if let Err(why) = session.capsules.try_extend_from_slice(payload) {
            return self.fail(code::H3_EXCESSIVE_LOAD, Step::Session,
                format_args!("cannot buffer capsule on stream {id}: {why:?}"), cx);
        }
        let mut at = 0;
        while at < session.capsules.len() {
            let Some(rest) = session.capsules.as_slice().get(at..) else {
                return self.fail(code::H3_FRAME_ERROR, Step::Session,
                    format_args!("invalid capsule offset"), cx);
            };
            let (ty, body, len) = match frame::next_capsule(rest) {
                Ok(Some(capsule)) => capsule,
                Ok(None) => break,
                Err(error) => {
                    return self.fail(error.code(), Step::Session, format_args!("{}", error.why), cx);
                }
            };
            let Some(end) = frame_end(at, len, session.capsules.len()) else {
                return self.fail(code::H3_FRAME_ERROR, Step::Session,
                    format_args!("invalid capsule length"), cx);
            };
            at = end;
            if ty == frame::DRAIN_WEBTRANSPORT_SESSION && !body.is_empty() {
                return self.fail(
                    code::H3_MESSAGE_ERROR,
                    Step::Session,
                    format_args!("a DRAIN_WEBTRANSPORT_SESSION capsule with a payload"),
                    cx,
                );
            }
            if ty == frame::CLOSE_WEBTRANSPORT_SESSION {
                let [a, b, c, d, rest @ ..] = body else {
                    return self.fail(
                        code::H3_MESSAGE_ERROR,
                        Step::Session,
                        format_args!("a CLOSE_WEBTRANSPORT_SESSION capsule shorter than its 4-byte code"),
                        cx,
                    );
                };
                if rest.len() > 1024 {
                    return self.fail(
                        code::H3_MESSAGE_ERROR,
                        Step::Session,
                        format_args!("a CLOSE_WEBTRANSPORT_SESSION reason longer than 1024 bytes"),
                        cx,
                    );
                }
                let code = u32::from_be_bytes([*a, *b, *c, *d]);
                let mut reason = String::new_in(self.alloc);
                for chunk in rest.utf8_chunks() {
                    reason.push_str(chunk.valid());
                    if !chunk.invalid().is_empty() {
                        reason.push_str("\u{FFFD}");
                    }
                }
                return self.peer_closed(id, Closed::ByPeer { code, reason }, cx);
            }
            // Unknown capsules are ignored (RFC 9297, 3.2).
        }
        if at != 0 {
            session.capsules.discard_prefix(at);
        }
    }
}
