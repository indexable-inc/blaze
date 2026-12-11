//! Third-party boundary: plain HTTP/3 requests on the endpoint, over quinn-proto's streams:
//! the asks ([`Endpoint::connect_requests`], [`Endpoint::request`], [`Endpoint::request_early`],
//! [`Endpoint::cancel`], [`Endpoint::consumed_response`], [`Endpoint::respond`],
//! [`Endpoint::go_away`], [`Endpoint::add_ticket`]) and what each connection does for them.
//! It names no `std`: its tables, buffers, events and errors are in the endpoint's
//! `SharedAlloc`. The vocabulary and the rules are [`super::super::request`]'s.

#![blaze::sans_io]

use core::{fmt, time::Duration};
// Spelled whole: the address type only, no IO; the `sans-io-core` lint reads a grouped `net::` as a bare (std's) head.
use core::net::SocketAddr;

use blaze_own::{BTreeMap, SharedAlloc, String, Vec, format_in};
use blaze_quic::{ConnectionError, Dir, Side, StreamId, TransportErrorCode};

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
    Conn, Cx, End, Endpoint, Event, Kind, Stream, error, h3_code,
};

/// The TLS alert `no_application_protocol` (RFC 8446, 6.2) as QUIC carries it: the server
/// does not speak ALPN `h3`.
const NO_APPLICATION_PROTOCOL: u8 = 0x78;

/// A connection's requests, either side's.
pub(super) struct Requests<'a> {
    /// Whether requests that are not a WebTransport CONNECT are the asker's (a server's).
    pub(super) serves: bool,
    /// The next request's number.
    next: u64,
    /// A client's requests not yet ended, by number.
    gets: BTreeMap<u64, Get<'a>, SharedAlloc<'a>>,
    /// A server's requests not yet answered, by number: their streams.
    served: BTreeMap<u64, StreamId, SharedAlloc<'a>>,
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
    pub(super) sent: Vec<(u64, bool), SharedAlloc<'a>>,
}

impl<'a> Requests<'a> {
    /// A connection's requests, their tables in `alloc`.
    pub(super) fn new(serves: bool, alloc: SharedAlloc<'a>) -> Requests<'a> {
        Requests {
            serves,
            next: 0,
            gets: BTreeMap::new_in(alloc),
            served: BTreeMap::new_in(alloc),
            goaway: None,
            goaway_sent: None,
            unseen: 0,
            #[cfg(test)]
            plant: Plant::None,
            #[cfg(test)]
            sent: Vec::new_in(alloc),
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

/// A client's request.
struct Get<'a> {
    request: Request<'a>,
    /// Its stream, once sent; `None` while it waits for the handshake or a stream.
    stream: Option<StreamId>,
    /// Whether it may go before the handshake completes (it came as an [`Early`]).
    may_go_early: bool,
    /// Whether its HEADERS went as early data.
    early: bool,
    /// Whether it was sent again after the server refused the early data it went in.
    resent: bool,
    head: Option<ResponseHead<'a>>,
    /// Bytes of the frame being read still to come, and whether that frame is DATA.
    left: u64,
    data: bool,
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
            other => write!(f, "the QUIC handshake failed: {other}"),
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
        let (quic_cfg, ticket) = match self.client.as_mut() {
            Some(client) => (client.quic.clone(), client.tickets.take(server_name)),
            None => {
                return Err(error(
                    alloc,
                    Some(to),
                    Step::Config,
                    format_args!("this endpoint was made without a ClientConfig"),
                ));
            }
        };
        let seed = crate::roots::os_handshake_seed().map_err(|()| {
            error(alloc, Some(to), Step::Handshake, format_args!("OS random generation failed"))
        })?;
        let now_unix_secs = crate::roots::wall_clock_unix_secs().map_err(|()| {
            error(alloc, Some(to), Step::Handshake, format_args!("system clock before Unix epoch"))
        })?;
        let (handle, conn) = self
            .quic
            .connect(self.now, quic_cfg, to, server_name, ticket.as_deref(), seed, now_unix_secs)
            .map_err(|why| error(alloc, Some(to), Step::Handshake, format_args!("{why}")))?;
        let id = self.add(handle, conn, to, server_name, Side::Client, None);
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
    pub(crate) fn sent_log(&self, conn: super::ConnId) -> Vec<(u64, bool), SharedAlloc<'a>> {
        match self.conns.get(&conn) {
            Some(it) => Vec::from_slice_in(it.reqs.sent.as_slice(), self.alloc),
            None => Vec::new_in(self.alloc),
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
        if !request.path.starts_with('/') || request.authority.is_empty() {
            return Err(fail(format_args!(
                "{}: a request's path starts with `/` and its authority is not empty",
                request.object()
            )));
        }
        if request.range.is_some_and(|it| it.len == 0 || it.at.checked_add(it.len).is_none()) {
            return Err(fail(format_args!(
                "{}: a range is at least 1 byte and ends by 2^64",
                request.object()
            )));
        }
        self.with(conn, |conn, cx| {
            if conn.side != Side::Client {
                return Err(conn.error(Step::Request, format_args!("a server does not ask requests")));
            }
            let n = conn.reqs.next;
            conn.reqs.next += 1;
            let id = RequestId { conn: cx.id, n };
            let get = Get {
                request,
                stream: None,
                may_go_early,
                early: false,
                resent: false,
                head: None,
                left: 0,
                data: false,
                body: 0,
                most: 0,
                exact: None,
            };
            conn.reqs.gets.insert(n, get);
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
        _ = self.with(request.conn, |conn, cx| {
            if let Some(id) = conn.reqs.gets.get(&request.n).and_then(|it| it.stream)
                && let Some(stream) = conn.streams.get_mut(&id)
            {
                stream.unconsumed = stream.unconsumed.saturating_sub(bytes);
                conn.read(id, cx);
            }
            Ok(())
        });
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
            let Some(id) = conn.reqs.served.remove(&request.n) else {
                return Err(conn.error(
                    Step::Request,
                    format_args!(
                        "request {} was not handed to this server, or was answered",
                        request.n
                    ),
                ));
            };
            if !conn.streams.contains_key(&id) {
                return Err(conn.error(
                    Step::Request,
                    format_args!("request {}'s client cancelled it", request.n),
                ));
            }
            let status = format_in!(alloc, "{status}");
            let mut fields = Vec::with_capacity_in(1 + headers.len(), alloc);
            fields.push((":status", status.as_str()));
            fields.extend_from_slice(headers);
            let mut head = Vec::new_in(alloc);
            qpack::encode(fields.as_slice(), &mut head);
            let Some(stream) = conn.streams.get_mut(&id) else { return Ok(()) };
            frame::put(&mut stream.out, frame::HEADERS, &head);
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
            let last = conn.reqs.unseen;
            conn.reqs.goaway_sent = Some(last);
            let Some(control) =
                conn.streams.iter().find(|(_, it)| it.kind == Kind::Control).map(|(id, _)| *id)
            else {
                return Err(
                    conn.error(Step::Request, format_args!("the control stream is not open yet"))
                );
            };
            let mut payload = Vec::new_in(conn.alloc);
            varint::put(&mut payload, last);
            conn.send_frame(control, frame::GOAWAY, &payload, cx);
            Ok(())
        })
    }

    /// A ticket a driver kept: connections to its server made from now on resume with it.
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
        let early = !self.connected;
        let request = &get.request;
        let range = request.range.map(|it| it.header());
        let mut fields = Vec::with_capacity_in(6, alloc);
        fields.push((":method", request.method.as_str()));
        fields.push((":scheme", "https"));
        fields.push((":authority", request.authority.as_str()));
        fields.push((":path", request.path.as_str()));
        if let Some(range) = &range {
            fields.push(("range", range.as_str()));
        }
        fields.push(("user-agent", USER_AGENT));
        let mut head = Vec::new_in(alloc);
        qpack::encode(fields.as_slice(), &mut head);
        let mut stream = Stream::new(Kind::Get(n), alloc);
        frame::put(&mut stream.out, frame::HEADERS, &head);
        stream.fin = true;
        self.streams.insert(id, stream);
        if let Some(get) = self.reqs.gets.get_mut(&n) {
            get.stream = Some(id);
            get.early = early;
        }
        #[cfg(test)]
        self.reqs.sent.push((n, early));
        self.flush(id, cx);
    }

    /// Sends the requests that wait, in the order asked, as far as the peer allows streams
    /// and the handshake allows them (only those that may go early go before it).
    pub(super) fn send_waiting(&mut self, cx: &mut Cx<'_, 'a>) {
        let waiting = Vec::from_iter_in(
            self.reqs
                .gets
                .iter()
                .filter(|(_, it)| {
                    it.stream.is_none()
                        && (self.connected || (it.may_go_early && self.quic.has_0rtt()))
                })
                .map(|(n, _)| *n),
            self.alloc,
        );
        for n in waiting {
            self.send_get(n, cx);
            if self.reqs.gets.get(&n).is_some_and(|it| it.stream.is_none()) {
                // No stream allowed: the rest wait for StreamsAvailable.
                return;
            }
        }
    }

    /// The handshake completed. If the server refused this client's early data, quinn-proto
    /// has discarded every stream this side opened and will hand their IDs out again: each
    /// request that went early loses its stream and is sent again, once. This is QUIC's own
    /// rule for rejected 0-RTT (RFC 9001, 4.6.2: the client resends what the server never
    /// processed), not a retry: the server saw none of it, and no answer was lost.
    pub(super) fn requests_connected(&mut self) {
        if self.side != Side::Client || !self.quic.has_0rtt() || self.quic.accepted_0rtt() {
            return;
        }
        let side = self.side;
        self.streams.retain(|id, _| id.initiator() != side);
        for get in self.reqs.gets.values_mut() {
            if get.stream.take().is_some() {
                // A connection completes its handshake once, so a request is resent at most
                // once; `resent` says so to the DST.
                debug_assert!(!get.resent, "a request resent twice after rejected early data");
                get.resent = true;
                get.early = false;
            }
        }
    }

    /// Ends request `n` with `end`: its stream, if open, is stopped and reset with
    /// `H3_REQUEST_CANCELLED` (its answer is not wanted) and forgotten.
    pub(super) fn end_get(&mut self, n: u64, end: RequestEnd<'a>, cx: &mut Cx<'_, 'a>) {
        let Some(get) = self.reqs.gets.remove(&n) else { return };
        if let Some(id) = get.stream
            && let Some(stream) = self.streams.remove(&id)
        {
            let cancelled = h3_code(code::H3_REQUEST_CANCELLED);
            if stream.recv_open {
                _ = self.quic.recv_stream(id).stop(cancelled);
            }
            if !stream.finished || stream.out_at < stream.out.len() {
                _ = self.quic.send_stream(id).reset(cancelled);
            }
        }
        cx.events.push_back(Event::RequestEnded { request: RequestId { conn: cx.id, n }, end });
    }

    /// The connection is over: each request still in flight ends, as not started when it was
    /// never sent or the server's GOAWAY excluded it, and as lost otherwise.
    pub(super) fn end_requests(&mut self, error: &Error<'a>, cx: &mut Cx<'_, 'a>) {
        #[cfg(test)]
        if self.reqs.plant == Plant::NoOutcomeOnClose {
            return;
        }
        let numbers = Vec::from_iter_in(self.reqs.gets.keys().copied(), self.alloc);
        for n in numbers {
            let Some(get) = self.reqs.gets.get(&n) else { continue };
            let end = match (get.stream, self.reqs.goaway) {
                (None, _) => RequestEnd::NotStarted { why: NotStarted::Unsent(error.clone()) },
                (Some(id), Some(last)) if u64::from(id) >= last => {
                    RequestEnd::NotStarted { why: NotStarted::GoAway { last } }
                }
                (Some(_), _) => RequestEnd::Lost(error.clone()),
            };
            self.end_get(n, end, cx);
        }
        self.reqs.served.clear();
    }

    /// Ends each request whose deadline is past.
    pub(super) fn request_deadlines(&mut self, cx: &mut Cx<'_, 'a>) {
        let due = Vec::from_iter_in(
            self.reqs.gets.iter().filter(|(_, it)| it.request.deadline <= cx.now).map(|(n, _)| *n),
            self.alloc,
        );
        for n in due {
            self.end_get(n, RequestEnd::TimedOut, cx);
        }
    }

    /// The server's GOAWAY came, naming the first stream it did not start (`last`).
    pub(super) fn goaway_came(&mut self, last: u64, cx: &mut Cx<'_, 'a>) {
        if self.side != Side::Client {
            // A client's GOAWAY names push IDs, and no push is ever allowed here.
            return;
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
        self.reqs.goaway = Some(last);
        let excluded = Vec::from_iter_in(
            self.reqs
                .gets
                .iter()
                .filter(|(_, it)| it.stream.is_none_or(|id| u64::from(id) >= last))
                .map(|(n, _)| *n),
            self.alloc,
        );
        for n in excluded {
            self.end_get(n, RequestEnd::NotStarted { why: NotStarted::GoAway { last } }, cx);
        }
    }

    /// Parses what request stream `id` (request `n`'s) has buffered: frame headers, the
    /// answer's head, its DATA as it comes. Each turn takes at least one byte or returns, so
    /// the loop is bounded by the bytes buffered.
    pub(super) fn get_frames(&mut self, id: StreamId, n: u64, cx: &mut Cx<'_, 'a>) {
        let (alloc, peer) = (self.alloc, self.peer);
        loop {
            let Some(stream) = self.streams.get_mut(&id) else { return };
            let Some(get) = self.reqs.gets.get_mut(&n) else { return };
            if stream.inbuf.is_empty() {
                return;
            }
            if get.left > 0 {
                let take = (get.left.min(stream.inbuf.len() as u64)) as usize;
                get.left -= take as u64;
                if !get.data {
                    stream.inbuf.drain(..take);
                    continue;
                }
                let past = get.body + take as u64 > get.most;
                #[cfg(test)]
                let past = past && self.reqs.plant != Plant::NoBodyBound;
                if past {
                    let error = request_error(
                        alloc,
                        peer,
                        format_args!(
                            "{}: the body ran past the {} bytes it may have",
                            get.request.object(),
                            get.most
                        ),
                    );
                    return self.end_get(n, RequestEnd::Failed(error), cx);
                }
                let mut bytes = Vec::with_capacity_in(take, alloc);
                bytes.extend(stream.inbuf.drain(..take));
                get.body += take as u64;
                stream.unconsumed += take;
                cx.events
                    .push_back(Event::ResponseData { request: RequestId { conn: cx.id, n }, bytes });
                continue;
            }
            let Some((ty, a)) = varint::get(&stream.inbuf) else { return };
            let Some((len, b)) = varint::get(&stream.inbuf[a..]) else { return };
            match ty {
                frame::DATA => {
                    if get.head.is_none() {
                        let error = request_error(
                            alloc,
                            peer,
                            format_args!("{}: DATA before the answer's HEADERS", get.request.object()),
                        );
                        return self.fail_with(code::H3_FRAME_UNEXPECTED, error, cx);
                    }
                    stream.inbuf.drain(..a + b);
                    get.left = len;
                    get.data = true;
                }
                frame::HEADERS => {
                    if len > frame::MOST_FRAME {
                        let error = request_error(
                            alloc,
                            peer,
                            format_args!(
                                "{}: an answer's HEADERS of {len} bytes, past the {} this endpoint reads",
                                get.request.object(),
                                frame::MOST_FRAME
                            ),
                        );
                        return self.fail_with(code::H3_EXCESSIVE_LOAD, error, cx);
                    }
                    let end = a + b + len as usize;
                    if stream.inbuf.len() < end {
                        return;
                    }
                    // The block, copied out so the stream's buffer can be drained under it.
                    let block = Vec::from_slice_in(&stream.inbuf[a + b..end], alloc);
                    stream.inbuf.drain(..end);
                    self.head_came(n, &block, cx);
                }
                frame::SETTINGS
                | frame::GOAWAY
                | frame::MAX_PUSH_ID
                | frame::CANCEL_PUSH
                | frame::PUSH_PROMISE => {
                    return self.fail(
                        code::H3_FRAME_UNEXPECTED,
                        Step::Request,
                        format_args!("frame {ty:#x} on a request stream, where it may not be"),
                        cx,
                    );
                }
                // Unknown and GREASE frames: skipped as they come (RFC 9114, 9).
                _ => {
                    stream.inbuf.drain(..a + b);
                    get.left = len;
                    get.data = false;
                }
            }
        }
    }

    /// A HEADERS frame came on request `n`'s stream: the answer's head (after any 1xx), or
    /// trailers, which nothing here reads.
    fn head_came(&mut self, n: u64, block: &[u8], cx: &mut Cx<'_, 'a>) {
        let (alloc, peer) = (self.alloc, self.peer);
        let fields = match qpack::decode(block, alloc) {
            Ok(it) => it,
            Err(why) => {
                return self.fail(
                    code::QPACK_DECOMPRESSION_FAILED,
                    Step::Request,
                    format_args!("{why}"),
                    cx,
                );
            }
        };
        let Some(get) = self.reqs.gets.get_mut(&n) else { return };
        if get.head.is_some() {
            return;
        }
        let field = |name: &str| fields.get(name);
        let Some(status) = field(":status").and_then(|it| it.parse::<u16>().ok()) else {
            let error = request_error(
                alloc,
                peer,
                format_args!("{}: the answer has no :status", get.request.object()),
            );
            return self.fail_with(code::H3_MESSAGE_ERROR, error, cx);
        };
        if (100..=199).contains(&status) {
            return;
        }
        let content_length = match field("content-length").map(str::parse::<u64>) {
            None => None,
            Some(Ok(it)) => Some(it),
            Some(Err(_)) => {
                let error = request_error(
                    alloc,
                    peer,
                    format_args!(
                        "{}: the answer's content-length is not a number",
                        get.request.object()
                    ),
                );
                return self.end_get(n, RequestEnd::Failed(error), cx);
            }
        };
        let owned = |text: &str| String::from_str_in(text, alloc);
        let head = ResponseHead {
            status,
            content_length,
            content_range: field("content-range").map(owned),
            etag: field("etag").map(owned),
        };
        let request = RequestId { conn: cx.id, n };
        get.head = Some(head.clone());
        cx.events.push_back(Event::ResponseHead { request, head });
        if !(200..=299).contains(&status) {
            // Its body is not read: the status is the answer.
            return self.end_get(n, RequestEnd::Done, cx);
        }
        if get.request.method == crate::Method::Head {
            get.most = 0;
            get.exact = None;
            return;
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
            _ => None,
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
        let outcome = match end {
            End::Reset(code::H3_REQUEST_REJECTED) => {
                RequestEnd::NotStarted { why: NotStarted::Rejected }
            }
            End::Reset(code) => RequestEnd::Reset { code },
            End::Fin => match (&get.head, get.left, get.exact) {
                (None, ..) => {
                    failed(format_args!("{object}: the stream ended before the answer's head"))
                }
                (Some(_), 1.., _) => failed(format_args!("{object}: the stream ended inside a frame")),
                (Some(_), 0, Some(exact)) if get.body != exact => failed(format_args!(
                    "{object}: the body ended at {} bytes, and {exact} were expected",
                    get.body
                )),
                (Some(_), 0, _) => RequestEnd::Done,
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
        fields: &qpack::Section<'_, SharedAlloc<'a>>,
        cx: &mut Cx<'_, 'a>,
    ) -> bool {
        if !self.reqs.serves {
            return false;
        }
        let alloc = self.alloc;
        let field = |name: &str| fields.get(name).map(|it| String::from_str_in(it, alloc));
        let (Some(method), Some(_), Some(authority), Some(path)) =
            (field(":method"), field(":scheme"), field(":authority"), field(":path"))
        else {
            return false;
        };
        if self.reqs.goaway_sent.is_some_and(|last| u64::from(id) >= last) {
            let rejected = h3_code(code::H3_REQUEST_REJECTED);
            _ = self.quic.recv_stream(id).stop(rejected);
            _ = self.quic.send_stream(id).reset(rejected);
            self.streams.remove(&id);
            return true;
        }
        let n = self.reqs.next;
        self.reqs.next += 1;
        if let Some(stream) = self.streams.get_mut(&id) {
            stream.kind = Kind::Serve(n);
            stream.inbuf.clear();
        }
        self.reqs.served.insert(n, id);
        let served = Served {
            peer: self.peer,
            method,
            authority,
            path,
            range: field("range"),
            early: !self.connected,
        };
        cx.events.push_back(Event::Request { request: RequestId { conn: cx.id, n }, served });
        true
    }

    /// A client opened bidirectional stream `id` on this server.
    pub(super) fn seen_bidi(&mut self, id: StreamId) {
        self.reqs.unseen = self.reqs.unseen.max(u64::from(id) + 4);
    }

    /// A served stream both of whose sides are over is forgotten, and its request with it.
    pub(super) fn forget_served(&mut self, id: StreamId, n: u64) {
        let Some(stream) = self.streams.get(&id) else { return };
        if stream.finished && !stream.recv_open {
            self.streams.remove(&id);
            self.reqs.served.remove(&n);
        }
    }
}
