//! The connection (RFC 9113): one sans-IO machine for both roles. Bytes in
//! ([`Connection::received`]), bytes out ([`Connection::transmit`]), events out
//! ([`Connection::poll_event`]), time in (every entry point that can pass a deadline takes `now`;
//! [`Connection::next_deadline`] says when to call [`Connection::timed_out`]).
//!
//! **Preface** (section 3.4): "the client connection preface starts with a sequence of 24
//! octets ... followed by a SETTINGS frame ... The server connection preface consists of a
//! potentially empty SETTINGS frame that MUST be the first frame the server sends". Each side's
//! first frame must be SETTINGS; ours is made from [`Limits`], with SETTINGS_ENABLE_PUSH = 0, and
//! is followed by a WINDOW_UPDATE that raises the connection window from 65,535 to
//! [`Limits::conn_window`]. "Clients are permitted to send additional frames to the server
//! immediately after sending the client connection preface, without waiting to receive the
//! server connection preface."
//!
//! **SETTINGS** (section 6.5.3): the peer's values apply when received, and are acknowledged at
//! once; ours apply to the peer once it acknowledges them, and a deadline
//! ([`Limits::settings_timeout`]) ends the connection with SETTINGS_TIMEOUT when it does not.
//!
//! **Flow control** (sections 5.2, 6.9): both directions, per connection and per stream. Sending,
//! [`Connection::send_body`] takes what the smaller window allows and says how much. Receiving,
//! the peer's DATA is buffered within the window we gave; the window is given back only as the
//! caller reads ([`Connection::read`]), by one stated policy: a WINDOW_UPDATE for a stream, or
//! for the connection, once half its window has been read since the last one. So the buffered
//! bytes of a stream never pass [`Limits::stream_window`], nor those of the connection
//! [`Limits::conn_window`]: a slow reader is back-pressure, never memory. Section 6.9.1: "A sender
//! MUST NOT allow a flow-control window to exceed 2^31-1 octets"; section 6.9.2: a change of
//! SETTINGS_INITIAL_WINDOW_SIZE moves every stream's send window by the difference, which may
//! make it negative.
//!
//! **Streams**: the table holds the streams not yet closed, and closed ones whose body the
//! caller has not read; sorted by identifier, so every walk is in one order on every machine.
//! States move only through [`crate::stream::next`].
//!
//! **Caps** (rule 18, section 10.5): in addition to [`Limits`], a connection permits a burst
//! of 4096 control and empty DATA frames, refilling by 4096 per second plus one per 8 KiB sent.

#![blaze::sans_io]

use blaze_own::{Alloc, AllocFailure, DropWith, cap::VecDeque, planted::Planted, replace_linear};

use crate::{
    Buffer,
    error::{ErrorCode, Fault, H2Error, Refusal, Rule},
    frame::{self, FrameKind, HEADER_LEN, Header, MAX_31, PREFACE, StreamId, flags},
    head::{self, Field, Fields, Method, RequestHead, ResponseHead},
    hpack::{Decoder, Encoder, Halt, table::entry_size},
    plant::{Control, Plant},
    settings::{DEFAULT_WINDOW, Limits, Settings},
    stream::{self, State, Step},
    time::Instant,
};

/// Which end of the connection this machine is.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Role {
    Client,
    Server,
}

/// Who reset a stream.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ResetBy {
    /// The peer sent RST_STREAM.
    Peer,
    /// We did, for the peer's fault (`frame` is none for a deadline).
    Us { frame: Option<FrameKind>, rule: Rule },
    /// The peer's GOAWAY: the stream is above its last stream identifier and was not processed
    /// (section 6.8: such requests may be retried).
    GoAway,
}

/// What happened, for the caller.
pub enum Event<'a> {
    /// The peer's SETTINGS took effect (its first, then each change; told once per poll).
    Settings(Settings),
    /// The peer acknowledged our SETTINGS.
    SettingsAcked,
    /// A head: a request (server role), an informational or final response (client role), or
    /// trailers. `end`: the peer ended the stream with it (an [`Event::End`] follows).
    Headers { stream: StreamId, fields: Fields<'a>, end: bool },
    /// Body bytes are buffered for [`Connection::read`] (told once until the caller reads).
    Data { stream: StreamId },
    /// The peer ended the stream: what is buffered is the rest of the body.
    End { stream: StreamId },
    /// The stream was reset.
    Reset { stream: StreamId, code: ErrorCode, by: ResetBy },
    /// A stream that had more to send than its window allowed has window again.
    Writable { stream: StreamId },
    /// The peer is going away: no new stream; streams up to `last` go on.
    GoAway { last: StreamId, code: ErrorCode },
    /// A PING of ours was answered.
    Pong { data: [u8; 8] },
}

/// The connection's flow-control windows, for a driver's view and the tests' oracle.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Windows {
    /// What we may still send on the connection.
    pub conn_send: i64,
    /// What the peer may still send on the connection.
    pub conn_recv: i64,
}

struct Stream<'a> {
    id: StreamId,
    state: State,
    send_window: i64,
    recv_window: i64,
    /// Bytes read by the caller (or dropped) since the last WINDOW_UPDATE for the stream.
    recv_unacked: u32,
    /// Body bytes received and not read, from `buf_at`.
    buf: Buffer<'a, u8>,
    buf_at: usize,
    /// The body's length the head said (0 for a response to HEAD, a 204, 205 or 304).
    content_length: Option<u64>,
    /// A trailer may supply an ETag only if the corresponding head omitted it.
    received_etag: bool,
    sent_etag: bool,
    received: u64,
    send_remaining: Option<u64>,
    method: Method,
    /// The peer's final head (client: the final response; server: the request) came.
    final_head: bool,
    /// Our head (server: the response) was sent.
    head_sent: bool,
    informational: u8,
    data_told: bool,
    /// When `send_body` last took less than it was given for want of window.
    blocked_since: Option<Instant>,
}

impl Stream<'_> {
    fn buffered(&self) -> usize {
        self.buf.as_slice().len().saturating_sub(self.buf_at)
    }
}

const CONTROL_BURST: u16 = 4096;
const SECOND_NS: u64 = 1_000_000_000;

/// One frame costs `window` tokens. Keep partial refills between frames.
struct FrameBudget {
    tokens: u64,
    refilled: Instant,
    rate: u64,
    window: u64,
}

impl FrameBudget {
    fn new(now: Instant, most: u16, window: u64) -> Self {
        let rate = u64::from(most);
        Self { tokens: rate.saturating_mul(window), refilled: now, rate, window }
    }

    fn charge(&mut self, now: Instant) -> bool {
        let (rate, window) = (self.rate, self.window);
        let elapsed = now.nanos().saturating_sub(self.refilled.nanos()).min(window);
        self.refilled = self.refilled.max(now);
        self.tokens = self.tokens.saturating_add(elapsed.saturating_mul(rate)).min(rate.saturating_mul(window));
        let Some(left) = self.tokens.checked_sub(window) else { return false };
        self.tokens = left;
        true
    }
}

/// One HTTP/2 connection's machine.
pub struct Connection<'a> {
    pub(crate) plant: Control,
    role: Role,
    limits: Limits,
    alloc: Alloc<'a>,
    now: Instant,

    /// Server: bytes of the client's preface still to match.
    preface_left: usize,
    /// The peer's first SETTINGS came.
    got_settings: bool,
    /// A frame begun in an earlier `received`: at most a header and one frame's payload.
    inbuf: Buffer<'a, u8>,

    /// The field block being gathered (HEADERS then CONTINUATIONs).
    block: Buffer<'a, u8>,
    block_stream: Option<StreamId>,
    block_end_stream: bool,
    block_frames: u16,
    /// A stream error found in the block's first frame, applied once HPACK has taken the block.
    block_error: Option<(ErrorCode, Rule)>,
    decoder: Decoder<'a>,
    encoder: Encoder<'a>,
    scratch: Buffer<'a, u8>,

    peer: Settings,
    /// When our SETTINGS went out, while unacknowledged.
    settings_sent_at: Option<Instant>,
    /// Unsent bytes through the end of our initial SETTINGS.
    settings_left: usize,

    conn_send: i64,
    conn_recv: i64,
    conn_unacked: u32,

    streams: Buffer<'a, Stream<'a>>,
    /// Closed records can still own unread bytes but consume no concurrency slot.
    active: usize,
    /// Locally cancelled requests may still have trailers in flight (section 5.1).
    cancelled: VecDeque<StreamId>,
    /// Our next stream's identifier.
    next_id: u32,
    /// The highest stream identifier the peer opened.
    highest_peer: u32,

    goaway_sent: Option<StreamId>,
    goaway_received: Option<StreamId>,
    closed: bool,
    fault: Option<Fault>,

    out: Buffer<'a, u8>,
    out_at: usize,
    /// End offsets in out. A partial transmission can retire control frames while
    /// leaving DATA queued indefinitely.
    acks_pending: VecDeque<usize>,
    resets_pending: VecDeque<usize>,
    /// Opaque payload and end offset. Only fully transmitted PINGs can be acknowledged.
    pings_out: Buffer<'a, ([u8; 8], usize)>,
    resets: FrameBudget,
    controls: FrameBudget,

    events: VecDeque<Event<'a>>,
    settings_told: bool,
    queued_headers: u64,
}

impl Drop for Connection<'_> {
    #[blaze::consumes]
    fn drop(&mut self) {
        // Pair teardown guards the remaining queues while dropping unread events.
        let events = replace_linear(&mut self.events, VecDeque::new());
        let cancelled = replace_linear(&mut self.cancelled, VecDeque::new());
        let acks = replace_linear(&mut self.acks_pending, VecDeque::new());
        let resets = replace_linear(&mut self.resets_pending, VecDeque::new());
        ((events, cancelled), (acks, resets)).drop_with(self.alloc);
    }
}

fn conn_fault(code: ErrorCode, frame: Option<FrameKind>, stream: StreamId, rule: Rule) -> H2Error {
    H2Error::Connection(Fault { code, frame, stream, rule })
}

/// A previously located stream disappeared without a removal.
fn missing_stream() -> H2Error {
    conn_fault(ErrorCode::INTERNAL_ERROR, None, StreamId::ZERO, Rule::Idle)
}

fn bad_length(h: Header) -> H2Error {
    conn_fault(ErrorCode::FRAME_SIZE_ERROR, Some(h.kind), h.stream, Rule::Length { len: h.len })
}

fn copy_prefix(src: &[u8], dst: &mut [u8]) -> usize {
    for (to, from) in dst.iter_mut().zip(src) {
        *to = *from;
    }
    dst.len().min(src.len())
}

/// Validate the entire offer before flow control selects a prefix. A failed END_STREAM
/// can be retried without consuming bytes, credit, or an HPACK table update.
fn check_length(remaining: Option<u64>, offered: usize, end: bool) -> Result<(), Refusal> {
    if let Some(left) = remaining {
        let fault = Refusal::Head(head::HeadFault { index: None, why: head::HeadWhy::ContentLength });
        if !matches!(u64::try_from(offered), Ok(len) if len == left || (!end && len < left)) {
            return Err(fault);
        }
    }
    Ok(())
}

fn response_length(method: Method, status: u16, length: Option<u64>) -> Result<Option<u64>, head::HeadWhy> {
    // A successful CONNECT switches to a tunnel. No content length can frame it.
    if method == Method::Connect && (200..300).contains(&status) {
        if length.is_some() {
            return Err(head::HeadWhy::ContentLength);
        }
        return Ok(None);
    }
    if method == Method::Head || matches!(status, 204 | 205 | 304) {
        return Ok(Some(0));
    }
    Ok(length)
}

fn payload_error(rule: Rule) -> ErrorCode {
    if matches!(rule, Rule::Length { .. }) { ErrorCode::FRAME_SIZE_ERROR } else { ErrorCode::PROTOCOL_ERROR }
}

impl<'a> Connection<'a> {
    /// A client's machine: its preface, SETTINGS and connection WINDOW_UPDATE are queued for
    /// [`Connection::transmit`].
    pub fn client(limits: Limits, now: Instant, alloc: Alloc<'a>) -> Result<Connection<'a>, H2Error> {
        Connection::new(Role::Client, limits, now, alloc)
    }

    /// A server's machine: it expects the client's preface first; its SETTINGS and connection
    /// WINDOW_UPDATE are queued for [`Connection::transmit`].
    pub fn server(limits: Limits, now: Instant, alloc: Alloc<'a>) -> Result<Connection<'a>, H2Error> {
        Connection::new(Role::Server, limits, now, alloc)
    }

    fn new(role: Role, limits: Limits, now: Instant, alloc: Alloc<'a>) -> Result<Connection<'a>, H2Error> {
        limits.check().map_err(Refusal::Limits)?;
        let reset_window = limits.reset_window_nanos().map_err(Refusal::Limits)?;
        let mut conn = Connection {
            plant: Control::default(),
            role,
            limits,
            alloc,
            now,
            preface_left: if role == Role::Server { PREFACE.len() } else { 0 },
            got_settings: false,
            inbuf: Buffer::new_in(alloc),
            block: Buffer::new_in(alloc),
            block_stream: None,
            block_end_stream: false,
            block_frames: 0,
            block_error: None,
            // The peer's encoder may use the RFC's 4096 until it has our SETTINGS.
            decoder: Decoder::new(crate::settings::DEFAULT_TABLE, alloc),
            encoder: Encoder::new(limits.hpack_encoder_table, limits.strings, alloc),
            scratch: Buffer::new_in(alloc),
            peer: Settings::INITIAL,
            settings_sent_at: Some(now),
            settings_left: 0,
            conn_send: i64::from(DEFAULT_WINDOW),
            conn_recv: i64::from(limits.conn_window),
            conn_unacked: 0,
            streams: Buffer::new_in(alloc),
            active: 0,
            cancelled: VecDeque::new(),
            next_id: if role == Role::Client { 1 } else { 2 },
            highest_peer: 0,
            goaway_sent: None,
            goaway_received: None,
            closed: false,
            fault: None,
            out: Buffer::new_in(alloc),
            out_at: 0,
            acks_pending: VecDeque::new(),
            resets_pending: VecDeque::new(),
            pings_out: Buffer::new_in(alloc),
            resets: FrameBudget::new(now, limits.peer_resets, reset_window),
            controls: FrameBudget::new(now, CONTROL_BURST, SECOND_NS),
            events: VecDeque::new(),
            settings_told: false,
            queued_headers: 0,
        };
        with alloc = alloc {
            if role == Role::Client {
                conn.out.vec_mut().try_extend_from_slice(PREFACE)?;
            }
            frame::write_settings(conn.out.vec_mut(), &limits.entries())?;
            conn.settings_left = conn.out.as_slice().len();
            let raise = limits.conn_window.saturating_sub(DEFAULT_WINDOW);
            if raise > 0 {
                frame::write_window_update(conn.out.vec_mut(), StreamId::ZERO, raise)?;
            }
        }
        Ok(conn)
    }

    // ---- What the caller reads. ----

    /// Which end this is.
    pub fn role(&self) -> Role {
        self.role
    }

    /// The peer's settings in force.
    pub fn peer_settings(&self) -> Settings {
        self.peer
    }

    /// The fault that ended the connection, if one did.
    pub fn fault(&self) -> Option<Fault> {
        self.fault
    }

    /// Whether the connection takes nothing more.
    pub fn is_closed(&self) -> bool {
        self.closed
    }

    /// Whether a GOAWAY went either way and no stream is left: the driver may close the socket
    /// once [`Connection::pending_out`] is 0.
    pub fn is_done(&self) -> bool {
        self.closed || ((self.goaway_sent.is_some() || self.goaway_received.is_some()) && self.streams.as_slice().is_empty())
    }

    /// A stream's state; None once it is closed and its body read (or never opened).
    pub fn stream_state(&self, id: StreamId) -> Option<State> {
        Some(self.streams.as_slice().get(self.find(id)?)?.state)
    }

    /// A stream's (send, receive) windows.
    pub fn stream_windows(&self, id: StreamId) -> Option<(i64, i64)> {
        let s = self.streams.as_slice().get(self.find(id)?)?;
        Some((s.send_window, s.recv_window))
    }

    /// The connection's windows.
    pub fn windows(&self) -> Windows {
        Windows { conn_send: self.conn_send, conn_recv: self.conn_recv }
    }

    /// The streams in the table, in identifier order.
    pub fn streams(&self) -> impl Iterator<Item = StreamId> + '_ {
        self.streams.as_slice().iter().map(|s| s.id)
    }

    /// Body bytes buffered in all.
    pub fn buffered(&self) -> usize {
        self.streams.as_slice().iter().map(Stream::buffered).fold(0usize, usize::saturating_add)
    }

    /// Bytes waiting for [`Connection::transmit`].
    pub fn pending_out(&self) -> usize {
        self.out.as_slice().len().saturating_sub(self.out_at)
    }

    /// The HPACK decoder (the tests compare its table with the peer encoder's).
    pub fn decoder(&self) -> &Decoder<'a> {
        &self.decoder
    }

    /// The HPACK encoder.
    pub fn encoder(&self) -> &Encoder<'a> {
        &self.encoder
    }

    /// The next event.
    pub fn poll_event(&mut self) -> Option<Event<'a>> {
        let event = self.events.pop_front()?;
        if let Event::Headers { fields, .. } = &event {
            self.queued_headers = self.queued_headers.saturating_sub(fields.list_size());
        }
        if matches!(event, Event::Settings(_)) {
            self.settings_told = false;
            return Some(Event::Settings(self.peer));
        }
        Some(event)
    }

    /// Moves up to `out.len()` bytes of what is to be sent into `out`, and says how many.
    pub fn transmit(&mut self, out: &mut [u8]) -> usize {
        let Some(pending) = self.out.as_slice().get(self.out_at..) else { return 0 };
        let n = copy_prefix(pending, out);
        self.settings_left = self.settings_left.saturating_sub(n);
        self.out_at = self.out_at.saturating_add(n);
        let compact = self.out_at >= 64 << 10 && self.out_at >= self.pending_out();
        for pending in [&mut self.acks_pending, &mut self.resets_pending] {
            while pending.front().is_some_and(|&end| end <= self.out_at) {
                let _ = pending.pop_front();
            }
            if compact {
                for end in pending.iter_mut() {
                    *end = (*end).saturating_sub(self.out_at);
                }
            }
        }
        if compact || self.out_at == self.out.as_slice().len() {
            for (_, end) in self.pings_out.as_mut_slice() {
                *end = (*end).saturating_sub(self.out_at);
            }
        }
        if self.out_at == self.out.as_slice().len() {
            self.out.vec_mut().clear();
            self.out_at = 0;
        } else if compact {
            self.out.discard_prefix(self.out_at);
            self.out_at = 0;
        }
        n
    }

    /// When [`Connection::timed_out`] must next be called, if ever.
    pub fn next_deadline(&self) -> Option<Instant> {
        if self.closed {
            return None;
        }
        let settings = self.settings_sent_at.map(|at| at.after(self.limits.settings_timeout));
        let stalls = self.streams.as_slice().iter().filter_map(|s| s.blocked_since).map(|at| at.after(self.limits.stall_timeout));
        settings.into_iter().chain(stalls).min()
    }

    // ---- What the caller asks. ----

    /// Opens a stream with `head` (client role); `end`: no body follows.
    pub fn request(&mut self, head: &RequestHead<'_>, end: bool) -> Result<StreamId, H2Error> {
        self.open_for_calls()?;
        if self.role != Role::Client {
            return Err(Refusal::WrongRole { needs: Role::Client }.into());
        }
        if self.goaway_sent.is_some() || self.goaway_received.is_some() {
            return Err(Refusal::GoingAway.into());
        }
        let length = head::check_outgoing_request(head).map_err(Refusal::Head)?;
        check_length(length, 0, end)?;
        if let Some(most) = self.peer.max_concurrent_streams {
            if self.active >= usize::try_from(most).unwrap_or(usize::MAX) {
                return Err(Refusal::StreamsFull { most }.into());
            }
        }
        if self.next_id > MAX_31 {
            return Err(Refusal::IdsExhausted.into());
        }
        if let Some(most) = self.full_stream_table() {
            return Err(Refusal::StreamsFull { most }.into());
        }
        let pseudo = [
            Some(Field::new(b":method", head.method)),
            head.scheme.map(|v| Field::new(b":scheme", v)),
            head.authority.map(|v| Field::new(b":authority", v)),
            head.path.map(|v| Field::new(b":path", v)),
        ];
        let fields = || pseudo.iter().flatten().copied().chain(head.fields.iter().copied());
        self.check_peer_list(fields())?;
        let id = StreamId(self.next_id);
        let mut stream = self.new_stream(id);
        stream.method = Method::framing(head.method);
        stream.head_sent = true;
        stream.sent_etag = head.fields.iter().any(|field| field.name == b"etag");
        stream.send_remaining = length;
        stream.state = State::Open;
        if end {
            stream.state = State::HalfClosedLocal;
        }
        with alloc = self.alloc { self.streams.vec_mut().try_reserve(1) }?;
        self.send_block(id, fields(), end)?;
        self.next_id = self.next_id.saturating_add(2);
        self.insert(stream)?;
        Ok(id)
    }

    /// Sends the response head on `stream` (server role); `end`: no body follows.
    pub fn respond(&mut self, id: StreamId, head: &ResponseHead<'_>, end: bool) -> Result<(), H2Error> {
        self.open_for_calls()?;
        if self.role != Role::Server {
            return Err(Refusal::WrongRole { needs: Role::Server }.into());
        }
        let i = self.find(id).ok_or(Refusal::NoSuchStream { stream: id })?;
        let s = self.streams.as_slice().get(i).ok_or_else(missing_stream)?;
        let state = s.state;
        if !stream::sends(state) || s.head_sent {
            return Err(Refusal::NotSendable { stream: id, state }.into());
        }
        let declared = head::check_outgoing_response(head).map_err(Refusal::Head)?;
        if head.status < 200 && end {
            return Err(Refusal::Head(head::HeadFault { index: None, why: head::HeadWhy::InformationalEnd }).into());
        }
        let length = response_length(s.method, head.status, declared)
            .map_err(|why| Refusal::Head(head::HeadFault { index: None, why }))?;
        check_length(length, 0, end)?;
        let digits = head::status_digits(head.status);
        let status = [Field::new(b":status", &digits)];
        let fields = || status.iter().copied().chain(head.fields.iter().copied());
        self.check_peer_list(fields())?;
        self.send_block(id, fields(), end)?;
        if head.status < 200 {
            return Ok(());
        }
        let s = self.streams.as_mut_slice().get_mut(i).ok_or_else(missing_stream)?;
        s.head_sent = true;
        s.sent_etag = head.fields.iter().any(|field| field.name == b"etag");
        s.send_remaining = length;
        if s.method == Method::Connect && head.status < 300 {
            // From here on the client's DATA also carries tunnel bytes.
            s.content_length = None;
        }
        if end {
            advance(s, &mut self.active, Step::SendEnd);
        }
        self.settle(id);
        Ok(())
    }

    /// Sends trailers on `stream`, ending it.
    pub fn send_trailers(&mut self, id: StreamId, fields: &[Field<'_>]) -> Result<(), H2Error> {
        self.open_for_calls()?;
        let i = self.find(id).ok_or(Refusal::NoSuchStream { stream: id })?;
        let s = self.streams.as_slice().get(i).ok_or_else(missing_stream)?;
        if !stream::sends(s.state) {
            return Err(Refusal::NotSendable { stream: id, state: s.state }.into());
        }
        if !s.head_sent {
            return Err(Refusal::HeadFirst { stream: id }.into());
        }
        head::check_outgoing_trailers(fields).map_err(Refusal::Head)?;
        if s.sent_etag {
            if let Some(i) = fields.iter().position(|field| field.name == b"etag") {
                return Err(Refusal::Head(head::HeadFault {
                    index: Some(u16::try_from(i).unwrap_or(u16::MAX)),
                    why: head::HeadWhy::RepeatedField,
                }).into());
            }
        }
        check_length(s.send_remaining, 0, true)?;
        self.check_peer_list(fields.iter().copied())?;
        self.send_block(id, fields.iter().copied(), true)?;
        let s = self.streams.as_mut_slice().get_mut(i).ok_or_else(missing_stream)?;
        s.blocked_since = None;
        advance(s, &mut self.active, Step::SendEnd);
        self.settle(id);
        Ok(())
    }

    /// Sends what flow control and the out buffer allow of `bytes` on `stream`, and says how
    /// many bytes were taken; `end` ends the stream once every byte given is taken. A stream
    /// that took less for want of window is told [`Event::Writable`] when it has window again.
    pub fn send_body(&mut self, id: StreamId, bytes: &[u8], end: bool) -> Result<usize, H2Error> {
        self.open_for_calls()?;
        let i = self.find(id).ok_or(Refusal::NoSuchStream { stream: id })?;
        let s = self.streams.as_slice().get(i).ok_or_else(missing_stream)?;
        let (state, head_sent, send_window) = (s.state, s.head_sent, s.send_window);
        if !stream::sends(state) {
            return Err(Refusal::NotSendable { stream: id, state }.into());
        }
        if !head_sent {
            return Err(Refusal::HeadFirst { stream: id }.into());
        }
        check_length(s.send_remaining, bytes.len(), end)?;
        let window = send_window.min(self.conn_send).max(0);
        let room = usize::try_from(self.limits.out_buffer).unwrap_or(usize::MAX).saturating_sub(self.pending_out());
        let take = bytes.len().min(usize::try_from(window).unwrap_or(usize::MAX)).min(room);
        let count = crate::wire_len("HTTP/2 DATA window", take)?;
        let ends = end && take == bytes.len();
        let max_frame = usize::try_from(self.peer.max_frame_size).unwrap_or(usize::MAX).max(1);
        let prefix = bytes.get(..take).ok_or(AllocFailure::CapacityOverflow {
            what: "HTTP/2 DATA prefix", len: bytes.len(), additional: take,
        })?;
        with alloc = self.alloc {
            if take > 0 || ends {
                let additional = frame::framed_len(take, max_frame)?;
                self.check_output(additional)?;
                self.out.vec_mut().try_reserve(additional)?;
            }
            let mut pieces = prefix.chunks(max_frame).peekable();
            while let Some(piece) = pieces.next() {
                frame::write_data(self.out.vec_mut(), id, piece, ends && pieces.peek().is_none())?;
            }
            if ends && take == 0 {
                frame::write_data(self.out.vec_mut(), id, &[], true)?;
            }
        }
        let taken = i64::from(count);
        self.conn_send = self.conn_send.saturating_sub(taken);
        // Credit ordinary WINDOW_UPDATE traffic in proportion to actual DATA sent.
        let earned = u64::from(count).saturating_mul(SECOND_NS) / 8192;
        self.controls.tokens = self.controls.tokens.saturating_add(earned).min(u64::from(CONTROL_BURST) * SECOND_NS);
        let now = self.now;
        let s = self.streams.as_mut_slice().get_mut(i).ok_or_else(missing_stream)?;
        s.send_window = s.send_window.saturating_sub(taken);
        if let Some(left) = &mut s.send_remaining {
            *left = (*left).saturating_sub(u64::from(count));
        }
        // A short write due only to output space needs transmit(), not WINDOW_UPDATE.
        if take < bytes.len() && taken == window {
            s.blocked_since = s.blocked_since.or(Some(now));
        } else {
            s.blocked_since = None;
        }
        if ends {
            advance(s, &mut self.active, Step::SendEnd);
            s.blocked_since = None;
        }
        self.settle(id);
        Ok(take)
    }

    /// Moves up to `into.len()` buffered body bytes of `stream` into `into`, gives window back
    /// by the policy, and says how many.
    pub fn read(&mut self, id: StreamId, into: &mut [u8]) -> Result<usize, H2Error> {
        if self.closed {
            return Err(H2Error::Closed);
        }
        let i = self.find(id).ok_or(Refusal::NoSuchStream { stream: id })?;
        let s = self.streams.as_mut_slice().get_mut(i).ok_or_else(missing_stream)?;
        let unread = s.buf.as_slice().get(s.buf_at..).ok_or_else(missing_stream)?;
        let n = unread.len().min(into.len());
        let rest = unread.get(n..).ok_or_else(missing_stream)?;
        // A nearly drained stream must not pin its peak body capacity indefinitely.
        // Prepare the replacement before committing the read or returning credit.
        if n > 0 && s.buf.capacity() / 4 > rest.len().max(128) {
            let mut compact = Buffer::new_in(self.alloc);
            with alloc = self.alloc { compact.vec_mut().try_extend_from_slice(rest) }?;
            copy_prefix(unread, into);
            s.buf = compact;
            s.buf_at = 0;
        } else {
            copy_prefix(unread, into);
            s.buf_at = s.buf_at.saturating_add(n);
            if s.buf_at >= s.buffered() {
                s.buf.discard_prefix(s.buf_at);
                s.buf_at = 0;
            }
        }
        s.data_told = false;
        s.recv_unacked = s.recv_unacked.saturating_add(u32::try_from(n).unwrap_or(u32::MAX));
        self.conn_unacked = self.conn_unacked.saturating_add(u32::try_from(n).unwrap_or(u32::MAX));
        let grant = self.grant(Some(i));
        self.finish(grant)?;
        self.settle(id);
        Ok(n)
    }

    /// Resets `stream` with `code` (the caller no longer wants it).
    pub fn reset(&mut self, id: StreamId, code: ErrorCode) -> Result<(), H2Error> {
        self.open_for_calls()?;
        let i = self.find(id).ok_or(Refusal::NoSuchStream { stream: id })?;
        let state = self.streams.as_slice().get(i).ok_or_else(missing_stream)?.state;
        if state == State::Closed {
            return Err(Refusal::NotSendable { stream: id, state }.into());
        }
        self.remember_cancel(id)?;
        let reset = self.owe_reset(id, code).and_then(|()| self.close_stream(i));
        self.finish(reset)
    }

    /// Sends a PING with `data`; its answer is an [`Event::Pong`].
    pub fn ping(&mut self, data: [u8; 8]) -> Result<(), H2Error> {
        self.open_for_calls()?;
        if self.pings_out.as_slice().len() >= usize::from(self.limits.pings) {
            return Err(Refusal::PingsFull { most: self.limits.pings }.into());
        }
        self.check_output(HEADER_LEN + 8)?;
        with alloc = self.alloc {
            self.pings_out.vec_mut().try_reserve(1)?;
            frame::write_ping(self.out.vec_mut(), data, false)?;
            self.pings_out.vec_mut().try_push((data, self.out.as_slice().len()))
                .map_err(|refused| H2Error::Alloc(refused.why))?;
        }
        Ok(())
    }

    /// Sends GOAWAY with `code`: no new stream either way; streams up to the last one the peer
    /// opened go on (section 6.8).
    pub fn go_away(&mut self, code: ErrorCode) -> Result<(), H2Error> {
        self.open_for_calls()?;
        self.check_output(HEADER_LEN + 8)?;
        let last = self.goaway_sent.unwrap_or(StreamId(self.highest_peer));
        with alloc = self.alloc { frame::write_goaway(self.out.vec_mut(), last, code) }?;
        self.goaway_sent = Some(last);
        Ok(())
    }

    /// Takes bytes from the peer at `now`. A connection error queues GOAWAY and is returned;
    /// the machine then takes nothing more.
    pub fn received(&mut self, bytes: &[u8], now: Instant) -> Result<(), H2Error> {
        if self.closed {
            return Err(H2Error::Closed);
        }
        self.now = now;
        let result = self.ingest(bytes);
        self.finish(result)
    }

    /// Passes every deadline at or before `now`: an unacknowledged SETTINGS ends the
    /// connection; a stream stalled past its deadline is reset with CANCEL.
    pub fn timed_out(&mut self, now: Instant) -> Result<(), H2Error> {
        if self.closed {
            return Err(H2Error::Closed);
        }
        self.now = now;
        let result = self.pass_deadlines(now);
        self.finish(result)
    }

    // ---- Inside. ----

    fn open_for_calls(&self) -> Result<(), H2Error> {
        if self.closed { Err(H2Error::Closed) } else { Ok(()) }
    }

    /// A fault ends the connection with a GOAWAY; a failed allocation ends it with none (its
    /// state may be half moved).
    fn finish(&mut self, result: Result<(), H2Error>) -> Result<(), H2Error> {
        match result {
            Ok(()) => Ok(()),
            Err(H2Error::Connection(fault)) => {
                self.closed = true;
                self.fault = Some(fault);
                let last = self.goaway_sent.unwrap_or(StreamId(self.highest_peer));
                with alloc = self.alloc { frame::write_goaway(self.out.vec_mut(), last, fault.code) }?;
                Err(H2Error::Connection(fault))
            }
            Err(other @ (H2Error::Closed | H2Error::Refused(_) | H2Error::Alloc(_))) => {
                self.closed = true;
                Err(other)
            }
        }
    }

    fn pass_deadlines(&mut self, now: Instant) -> Result<(), H2Error> {
        if self.settings_sent_at.is_some_and(|at| now >= at.after(self.limits.settings_timeout)) {
            return Err(conn_fault(ErrorCode::SETTINGS_TIMEOUT, None, StreamId::ZERO, Rule::SettingsTimeout));
        }
        let mut i = 0;
        while i < self.streams.as_slice().len() {
            let s = self.streams.as_slice().get(i).ok_or_else(missing_stream)?;
            if s.blocked_since.is_some_and(|since| now >= since.after(self.limits.stall_timeout)) {
                let id = s.id;
                self.remember_cancel(id)?;
                self.owe_reset(id, ErrorCode::CANCEL)?;
                self.push_event(Event::Reset {
                    stream: id,
                    code: ErrorCode::CANCEL,
                    by: ResetBy::Us { frame: None, rule: Rule::SendStalled },
                })?;
                self.close_stream(i)?;
                continue;
            }
            i = i.saturating_add(1);
        }
        Ok(())
    }

    fn find(&self, id: StreamId) -> Option<usize> {
        match self.streams.as_slice().binary_search_by_key(&id, |s| s.id) {
            Ok(i) => Some(i),
            Err(_) => None,
        }
    }

    fn new_stream(&self, id: StreamId) -> Stream<'a> {
        Stream {
            id,
            state: State::Idle,
            send_window: i64::from(self.peer.initial_window_size),
            recv_window: i64::from(self.limits.stream_window),
            recv_unacked: 0,
            buf: Buffer::new_in(self.alloc),
            buf_at: 0,
            content_length: None,
            received_etag: false,
            sent_etag: false,
            received: 0,
            send_remaining: None,
            method: Method::Other,
            final_head: false,
            head_sent: false,
            informational: 0,
            data_told: false,
            blocked_since: None,
        }
    }

    /// Closed streams with a single unread byte can outlive their concurrency slot.
    /// Budget one connection window of records, with room for the advertised concurrency.
    fn full_stream_table(&self) -> Option<u32> {
        let budget = usize::try_from(self.limits.conn_window).unwrap_or(usize::MAX);
        let records = budget / core::mem::size_of::<Stream<'a>>();
        let most = self.limits.concurrent_streams.max(u32::try_from(records).unwrap_or(u32::MAX));
        (self.streams.as_slice().len() >= usize::try_from(most).unwrap_or(usize::MAX)).then_some(most)
    }

    /// Every admission is a new client identifier above the last one.
    fn insert(&mut self, stream: Stream<'a>) -> Result<(), H2Error> {
        let pushed = with alloc = self.alloc { self.streams.vec_mut().try_push(stream) };
        pushed.map_err(|refused| H2Error::Alloc(refused.why))?;
        self.active = self.active.saturating_add(1);
        Ok(())
    }

    /// Whether `id` is idle: above every identifier of its parity used so far.
    fn is_idle(&self, id: StreamId) -> bool {
        let ours = (self.role == Role::Client) == id.by_client();
        if ours { id.0 >= self.next_id } else { id.0 > self.highest_peer }
    }

    fn push_event(&mut self, event: Event<'a>) -> Result<(), H2Error> {
        // A stream can end before its events are polled. Bound retained records and
        // their decoded lists separately, allowing at least one full-sized head.
        let most = self.limits.conn_window.max(self.limits.header_list);
        let count = usize::try_from(most).unwrap_or(usize::MAX) / core::mem::size_of::<Event<'a>>();
        if self.events.len() >= count {
            let rule = Rule::StreamsOverCap { most: u32::try_from(count).unwrap_or(u32::MAX) };
            return Err(conn_fault(ErrorCode::ENHANCE_YOUR_CALM, None, StreamId::ZERO, rule));
        }
        let queued_headers = if let Event::Headers { stream, fields, .. } = &event {
            let bytes = self.queued_headers.saturating_add(fields.list_size());
            if bytes > u64::from(most) {
                let rule = Rule::HeaderListOverCap { most };
                return Err(conn_fault(ErrorCode::ENHANCE_YOUR_CALM, Some(FrameKind::Headers), *stream, rule));
            }
            bytes
        } else {
            self.queued_headers
        };
        with alloc = self.alloc {
            self.events.try_push_back(event).map_err(|refused| H2Error::Alloc(refused.why))?;
        }
        self.queued_headers = queued_headers;
        Ok(())
    }

    /// Bound the list before moving the encoder or growing scratch, even if the peer
    /// advertises no limit. Forced Huffman coding expands a byte to at most 30 bits.
    fn check_peer_list<'f>(&self, fields: impl Iterator<Item = Field<'f>>) -> Result<(), H2Error> {
        let size = fields.fold(0u64, |sum, f| sum.saturating_add(entry_size(f.name, f.value)));
        if let Some(most) = self.peer.max_header_list_size {
            if size > u64::from(most) {
                return Err(Refusal::HeadOverPeerLimit { size, most }.into());
            }
        }
        if size > self.output_cap() {
            return Err(AllocFailure::CapacityOverflow {
                what: "HTTP/2 outgoing field list", len: 0, additional: usize::try_from(size).unwrap_or(usize::MAX),
            }.into());
        }
        Ok(())
    }

    /// Bound queued bytes even when DATA is empty or PINGs are acknowledged before
    /// transmission. Allow the DATA budget, one window of control bytes and one
    /// header block. ACKs and resets also have count bounds. Reserve the final GOAWAY separately.
    fn output_cap(&self) -> u64 {
        u64::from(self.limits.out_buffer)
            .saturating_add(u64::from(self.limits.conn_window))
            .saturating_add(u64::from(self.limits.header_block))
    }

    fn fits_output(&self, additional: usize) -> bool {
        let cap = usize::try_from(self.output_cap()).unwrap_or(usize::MAX);
        self.pending_out().checked_add(additional).is_some_and(|total| total <= cap)
    }

    fn check_output(&self, additional: usize) -> Result<(), AllocFailure> {
        self.fits_output(additional).then_some(()).ok_or_else(|| AllocFailure::CapacityOverflow {
            what: "HTTP/2 queued bytes", len: self.pending_out(), additional,
        })
    }

    /// Encodes `fields` and writes them as HEADERS and CONTINUATIONs. A failure here leaves the
    /// encoder's table moved past what the peer will see, so it ends the connection.
    fn send_block<'f>(
        &mut self,
        id: StreamId,
        fields: impl Iterator<Item = Field<'f>>,
        end: bool,
    ) -> Result<(), H2Error> {
        self.scratch.vec_mut().clear();
        let encoded = with alloc = self.alloc { self.encoder.encode(fields, self.scratch.vec_mut()) };
        let max = usize::try_from(self.peer.max_frame_size).unwrap_or(usize::MAX);
        let written = encoded
            .and_then(|()| frame::framed_len(self.scratch.as_slice().len(), max))
            .and_then(|additional| self.check_output(additional))
            .and_then(|()| {
                with alloc = self.alloc {
                    frame::write_headers(self.out.vec_mut(), id, self.scratch.as_slice(), end, self.peer.max_frame_size)
                }
            });
        if let Err(failure) = written {
            self.closed = true;
            return Err(failure.into());
        }
        Ok(())
    }

    fn check_reply(&self, kind: FrameKind, id: StreamId, payload: usize) -> Result<(), H2Error> {
        if !self.fits_output(HEADER_LEN.saturating_add(payload)) {
            let rule = Rule::OutputOverCap { most: self.output_cap() };
            return Err(conn_fault(ErrorCode::ENHANCE_YOUR_CALM, Some(kind), id, rule));
        }
        Ok(())
    }

    /// Queues a RST_STREAM owed to the peer, within the cap.
    fn owe_reset(&mut self, id: StreamId, code: ErrorCode) -> Result<(), H2Error> {
        if self.resets_pending.len() >= usize::from(self.limits.pending_resets) {
            return Err(conn_fault(
                ErrorCode::ENHANCE_YOUR_CALM,
                None,
                id,
                Rule::ResetsOverCap { most: self.limits.pending_resets },
            ));
        }
        self.check_reply(FrameKind::RstStream, id, 4)?;
        with alloc = self.alloc {
            self.resets_pending.try_reserve(1)?;
            frame::write_rst(self.out.vec_mut(), id, code)?;
            self.resets_pending.try_push_back(self.out.as_slice().len()).map_err(|refused| H2Error::Alloc(refused.why))
        }
    }

    /// A stream error (section 5.4.2): RST_STREAM with `code`, the stream closed and its
    /// buffered body dropped, the caller told.
    fn stream_error(&mut self, id: StreamId, code: ErrorCode, frame: FrameKind, rule: Rule) -> Result<(), H2Error> {
        self.owe_reset(id, code)?;
        if let Some(i) = self.find(id) {
            self.remember_cancel(id)?;
            self.push_event(Event::Reset { stream: id, code, by: ResetBy::Us { frame: Some(frame), rule } })?;
            self.close_stream(i)?;
        }
        Ok(())
    }

    /// Remember only a bounded suffix of cancellations for in-flight trailers.
    fn remember_cancel(&mut self, id: StreamId) -> Result<(), H2Error> {
        if self.role == Role::Server {
            if self.cancelled.len() >= usize::from(self.limits.pending_resets) {
                let _ = self.cancelled.pop_front();
            }
            with alloc = self.alloc {
                self.cancelled.try_push_back(id).map_err(|refused| H2Error::Alloc(refused.why))?;
            }
        }
        Ok(())
    }

    /// Closes the stream at `i`, gives back the connection window its unread body held, and
    /// drops it from the table.
    fn close_stream(&mut self, i: usize) -> Result<(), H2Error> {
        if i >= self.streams.as_slice().len() {
            return Err(missing_stream());
        }
        let s = self.streams.vec_mut().remove_shift(i);
        if s.state != State::Closed {
            self.active = self.active.saturating_sub(1);
        }
        let dropped = u32::try_from(s.buffered()).unwrap_or(u32::MAX);
        self.conn_unacked = self.conn_unacked.saturating_add(dropped);
        self.grant(None)
    }

    /// Drops a stream that is closed and whose body is all read.
    fn settle(&mut self, id: StreamId) {
        if let Some(i) = self.find(id) {
            if self.streams.as_slice().get(i).is_some_and(|s| s.state == State::Closed && s.buffered() == 0) {
                drop(self.streams.vec_mut().remove_shift(i));
            }
        }
    }

    fn grant_credit(&mut self, id: StreamId, increment: u32) -> Result<(), H2Error> {
        // Padding and discarded data can trigger credit without an application read.
        self.check_reply(FrameKind::WindowUpdate, id, 4)?;
        with alloc = self.alloc { frame::write_window_update(self.out.vec_mut(), id, increment) }?;
        Ok(())
    }

    /// The window policy: a WINDOW_UPDATE once half a window has been read since the last.
    fn grant(&mut self, i: Option<usize>) -> Result<(), H2Error> {
        if self.conn_unacked >= self.limits.conn_window / 2 && self.conn_unacked > 0 {
            self.grant_credit(StreamId::ZERO, self.conn_unacked)?;
            self.conn_recv = self.conn_recv.saturating_add(i64::from(self.conn_unacked));
            self.conn_unacked = 0;
        }
        if let Some(i) = i {
            let half = self.limits.stream_window / 2;
            let s = self.streams.as_slice().get(i).ok_or_else(missing_stream)?;
            if stream::receives(s.state) && s.recv_unacked >= half && s.recv_unacked > 0 {
                let (id, inc) = (s.id, s.recv_unacked);
                self.grant_credit(id, inc)?;
                let s = self.streams.as_mut_slice().get_mut(i).ok_or_else(missing_stream)?;
                s.recv_window = s.recv_window.saturating_add(i64::from(inc));
                s.recv_unacked = 0;
            }
        }
        Ok(())
    }

    /// Tells a blocked stream it may send again, when both windows have room.
    fn wake(&mut self, i: usize) -> Result<(), H2Error> {
        let conn_open = self.conn_send > 0;
        let s = self.streams.as_mut_slice().get_mut(i).ok_or_else(missing_stream)?;
        if s.blocked_since.is_some() && s.send_window > 0 && conn_open && stream::sends(s.state) {
            s.blocked_since = None;
            let id = s.id;
            self.push_event(Event::Writable { stream: id })?;
        }
        Ok(())
    }

    fn wake_all(&mut self) -> Result<(), H2Error> {
        for i in 0..self.streams.as_slice().len() {
            self.wake(i)?;
        }
        Ok(())
    }

    fn frame_len(&self, header: Header) -> Result<usize, H2Error> {
        if header.len > self.limits.frame_size {
            return Err(conn_fault(
                ErrorCode::FRAME_SIZE_ERROR,
                Some(header.kind),
                header.stream,
                Rule::FrameOverMax { len: header.len, most: self.limits.frame_size },
            ));
        }
        // Reject invalid sequences and lengths before buffering any payload, even
        // when the frame header arrives one byte at a time.
        let fault = |code, rule| conn_fault(code, Some(header.kind), header.stream, rule);
        if !self.got_settings && (header.kind != FrameKind::Settings || header.has(flags::ACK)) {
            return Err(fault(ErrorCode::PROTOCOL_ERROR, Rule::FirstNotSettings));
        }
        if let Some(open) = self.block_stream {
            if header.kind != FrameKind::Continuation || header.stream != open {
                return Err(fault(ErrorCode::PROTOCOL_ERROR, Rule::ContinuationExpected));
            }
            if self.block_frames >= self.limits.continuations {
                let rule = Rule::ContinuationsOverCap { most: self.limits.continuations };
                return Err(fault(ErrorCode::ENHANCE_YOUR_CALM, rule));
            }
        } else if header.kind == FrameKind::Continuation {
            return Err(fault(ErrorCode::PROTOCOL_ERROR, Rule::ContinuationUnexpected));
        }
        let valid = match header.kind {
            FrameKind::WindowUpdate | FrameKind::RstStream => header.len == 4,
            FrameKind::Ping => header.len == 8,
            FrameKind::GoAway => header.len >= 8,
            FrameKind::Settings => header.len % 6 == 0 && (!header.has(flags::ACK) || header.len == 0),
            // A wrong PRIORITY length on an active stream is a stream error.
            FrameKind::Priority | FrameKind::Data | FrameKind::Headers
            | FrameKind::Continuation | FrameKind::PushPromise | FrameKind::Unknown(_) => true,
        };
        if !valid {
            return Err(bad_length(header));
        }
        let Ok(len) = usize::try_from(header.len) else { return Err(bad_length(header)) };
        if header.kind == FrameKind::Continuation {
            self.check_fragment(header, len)?;
        }
        HEADER_LEN.checked_add(len).ok_or_else(|| bad_length(header))
    }

    fn ingest(&mut self, mut input: &[u8]) -> Result<(), H2Error> {
        if self.preface_left > 0 {
            let fault = || conn_fault(ErrorCode::PROTOCOL_ERROR, None, StreamId::ZERO, Rule::Preface);
            let at = PREFACE.len().checked_sub(self.preface_left).ok_or_else(fault)?;
            let take = self.preface_left.min(input.len());
            let expected = PREFACE.get(at..).and_then(|rest| rest.get(..take)).ok_or_else(fault)?;
            input = input.strip_prefix(expected).ok_or_else(fault)?;
            self.preface_left = self.preface_left.saturating_sub(take);
        }
        if !self.inbuf.as_slice().is_empty() {
            if self.inbuf.as_slice().len() < HEADER_LEN {
                let needed = HEADER_LEN.saturating_sub(self.inbuf.as_slice().len());
                let (Some(prefix), Some(rest)) = (input.get(..needed), input.get(needed..)) else {
                    with alloc = self.alloc { self.inbuf.vec_mut().try_extend_from_slice(input) }?;
                    return Ok(());
                };
                with alloc = self.alloc { self.inbuf.vec_mut().try_extend_from_slice(prefix) }?;
                input = rest;
            }
            let Some(Ok(head)) = self.inbuf.as_slice().get(..HEADER_LEN).map(<&[u8; HEADER_LEN]>::try_from) else {
                return Ok(());
            };
            let header = frame::parse_header(head);
            let total = self.frame_len(header)?;
            let needed = total.checked_sub(self.inbuf.as_slice().len()).ok_or_else(|| bad_length(header))?;
            let (Some(prefix), Some(rest)) = (input.get(..needed), input.get(needed..)) else {
                with alloc = self.alloc { self.inbuf.vec_mut().try_extend_from_slice(input) }?;
                return Ok(());
            };
            with alloc = self.alloc { self.inbuf.vec_mut().try_extend_from_slice(prefix) }?;
            input = rest;
            let buf = core::mem::replace(&mut self.inbuf, Buffer::new_in(self.alloc));
            let payload = buf.as_slice().get(HEADER_LEN..total).ok_or_else(|| bad_length(header))?;
            let result = self.frame(header, payload);
            self.inbuf = buf;
            self.inbuf.vec_mut().clear();
            result?;
        }
        while let Some(Ok(head)) = input.get(..HEADER_LEN).map(<&[u8; HEADER_LEN]>::try_from) {
            let header = frame::parse_header(head);
            let total = self.frame_len(header)?;
            let Some(rest) = input.get(total..) else { break };
            let payload = input.get(HEADER_LEN..total).ok_or_else(|| bad_length(header))?;
            self.frame(header, payload)?;
            input = rest;
        }
        if !input.is_empty() {
            with alloc = self.alloc { self.inbuf.vec_mut().try_extend_from_slice(input) }?;
        }
        Ok(())
    }

    fn frame(&mut self, h: Header, payload: &[u8]) -> Result<(), H2Error> {
        let fault = |code, rule| conn_fault(code, Some(h.kind), h.stream, rule);
        if matches!(h.kind, FrameKind::Ping | FrameKind::Settings | FrameKind::WindowUpdate | FrameKind::Priority | FrameKind::GoAway) {
            self.charge_control(h)?;
        }
        match h.kind {
            FrameKind::Data => self.on_data(h, payload),
            FrameKind::Headers => self.on_headers(h, payload),
            FrameKind::Priority => self.on_priority(h, payload),
            FrameKind::RstStream => self.on_rst(h, payload),
            FrameKind::Settings => self.on_settings(h, payload),
            FrameKind::PushPromise => {
                if h.stream.is_zero() {
                    return Err(fault(ErrorCode::PROTOCOL_ERROR, Rule::StreamZero));
                }
                Err(fault(ErrorCode::PROTOCOL_ERROR, Rule::PushRefused))
            }
            FrameKind::Ping => self.on_ping(h, payload),
            FrameKind::GoAway => self.on_goaway(h, payload),
            FrameKind::WindowUpdate => self.on_window_update(h, payload),
            FrameKind::Continuation => self.on_continuation(h, payload),
            // Section 5.5: "Implementations MUST ignore and discard frames of unknown types."
            FrameKind::Unknown(_) => Ok(()),
        }
    }

    fn charge_control(&mut self, h: Header) -> Result<(), H2Error> {
        if !self.controls.charge(self.now) {
            let rule = Rule::ControlFlood { most: CONTROL_BURST };
            return Err(conn_fault(ErrorCode::ENHANCE_YOUR_CALM, Some(h.kind), h.stream, rule));
        }
        Ok(())
    }

    fn on_data(&mut self, h: Header, payload: &[u8]) -> Result<(), H2Error> {
        let fault = |code, rule| conn_fault(code, Some(h.kind), h.stream, rule);
        if h.stream.is_zero() {
            return Err(fault(ErrorCode::PROTOCOL_ERROR, Rule::StreamZero));
        }
        let body = frame::unpad(h, payload).map_err(|rule| fault(payload_error(rule), rule))?;
        if body.is_empty() {
            self.charge_control(h)?;
        }
        // Section 6.9.1: "The entire DATA frame payload is included in flow control, including
        // the Pad Length and Padding fields if present."
        let len = h.len;
        if i64::from(len) > self.conn_recv {
            return Err(fault(ErrorCode::FLOW_CONTROL_ERROR, Rule::FlowControl { len, window: self.conn_recv }));
        }
        self.conn_recv = self.conn_recv.saturating_sub(i64::from(len));
        let Some(i) = self.find(h.stream) else {
            if self.is_idle(h.stream) {
                return Err(fault(ErrorCode::PROTOCOL_ERROR, Rule::Idle));
            }
            // Closed: discarded, its bytes given back to the connection at once.
            self.conn_unacked = self.conn_unacked.saturating_add(len);
            return self.grant(None);
        };
        let state = self.streams.as_slice().get(i).ok_or_else(missing_stream)?.state;
        if !stream::receives(state) {
            self.conn_unacked = self.conn_unacked.saturating_add(len);
            self.grant(None)?;
            if state == State::HalfClosedRemote {
                return self.stream_error(h.stream, ErrorCode::STREAM_CLOSED, h.kind, Rule::HalfClosedRemote);
            }
            return Ok(());
        }
        let window = self.streams.as_slice().get(i).ok_or_else(missing_stream)?.recv_window;
        if i64::from(len) > window {
            self.conn_unacked = self.conn_unacked.saturating_add(len);
            self.grant(None)?;
            return self.stream_error(h.stream, ErrorCode::FLOW_CONTROL_ERROR, h.kind, Rule::FlowControl { len, window });
        }
        let Ok(body_len) = u32::try_from(body.len()) else { return Err(bad_length(h)) };
        let padding = len.checked_sub(body_len).ok_or_else(|| bad_length(h))?;
        let ends = h.has(flags::END_STREAM);
        let s = self.streams.as_mut_slice().get_mut(i).ok_or_else(missing_stream)?;
        s.recv_window = s.recv_window.saturating_sub(i64::from(len));
        if !s.final_head {
            self.conn_unacked = self.conn_unacked.saturating_add(len);
            let why = head::HeadWhy::PseudoMissing { which: head::Pseudo::Status };
            return self.stream_error(h.stream, ErrorCode::PROTOCOL_ERROR, h.kind, Rule::Malformed(why));
        }
        let Some(received) = s.received.checked_add(u64::from(body_len)) else {
            self.conn_unacked = self.conn_unacked.saturating_add(len);
            let rule = Rule::Malformed(head::HeadWhy::ContentLength);
            return self.stream_error(h.stream, ErrorCode::PROTOCOL_ERROR, h.kind, rule);
        };
        s.received = received;
        if let Some(said) = s.content_length.filter(|&n| received > n || (ends && received != n)) {
            self.conn_unacked = self.conn_unacked.saturating_add(len);
            self.grant(None)?;
            return self.stream_error(h.stream, ErrorCode::PROTOCOL_ERROR, h.kind, Rule::ContentLength { said, got: received });
        }
        with alloc = self.alloc { s.buf.vec_mut().try_extend_from_slice(body) }?;
        s.recv_unacked = s.recv_unacked.saturating_add(padding);
        let tell_data = !body.is_empty() && !s.data_told;
        if tell_data {
            s.data_told = true;
        }
        if ends {
            advance(s, &mut self.active, Step::RecvEnd);
        }
        self.conn_unacked = self.conn_unacked.saturating_add(padding);
        if tell_data {
            self.push_event(Event::Data { stream: h.stream })?;
        }
        if ends {
            self.push_event(Event::End { stream: h.stream })?;
        }
        self.grant(Some(i))?;
        self.settle(h.stream);
        Ok(())
    }

    fn on_headers(&mut self, h: Header, payload: &[u8]) -> Result<(), H2Error> {
        let fault = |code, rule| conn_fault(code, Some(h.kind), h.stream, rule);
        if h.stream.is_zero() {
            return Err(fault(ErrorCode::PROTOCOL_ERROR, Rule::StreamZero));
        }
        let (priority, fragment) = frame::headers_payload(h, payload).map_err(|rule| fault(payload_error(rule), rule))?;
        self.block_error = priority.filter(|p| p.depends_on == h.stream)
            .map(|_| (ErrorCode::PROTOCOL_ERROR, Rule::SelfDependency));
        self.block.vec_mut().clear();
        self.block_stream = Some(h.stream);
        self.block_end_stream = h.has(flags::END_STREAM);
        self.block_frames = 0;
        self.check_fragment(h, fragment.len())?;
        self.gather(h, fragment)
    }

    fn on_continuation(&mut self, h: Header, payload: &[u8]) -> Result<(), H2Error> {
        self.block_frames = self.block_frames.saturating_add(1);
        self.gather(h, payload)
    }

    fn check_fragment(&self, h: Header, len: usize) -> Result<(), H2Error> {
        let most = self.limits.header_block;
        let cap = usize::try_from(most).unwrap_or(usize::MAX);
        if self.block.as_slice().len().checked_add(len).map_or(true, |size| size > cap) {
            return Err(conn_fault(
                ErrorCode::ENHANCE_YOUR_CALM,
                Some(h.kind),
                h.stream,
                Rule::HeaderBlockOverCap { most },
            ));
        }
        Ok(())
    }

    /// Adds a checked fragment to the block and decodes it at END_HEADERS.
    fn gather(&mut self, h: Header, fragment: &[u8]) -> Result<(), H2Error> {
        with alloc = self.alloc { self.block.vec_mut().try_extend_from_slice(fragment) }?;
        if !h.has(flags::END_HEADERS) {
            return Ok(());
        }
        let id = self.block_stream.take().ok_or_else(|| {
            conn_fault(ErrorCode::PROTOCOL_ERROR, Some(h.kind), h.stream, Rule::ContinuationUnexpected)
        })?;
        let end = self.block_end_stream;
        let mut fields = Fields::new_in(self.alloc);
        let block = core::mem::replace(&mut self.block, Buffer::new_in(self.alloc));
        let decoded = self.decoder.decode(block.as_slice(), &mut fields, self.limits.header_list);
        self.block = block;
        self.block.vec_mut().clear();
        let decoded = match decoded {
            Ok(decoded) => decoded,
            Err(Halt::Fault(why)) => {
                return Err(conn_fault(ErrorCode::COMPRESSION_ERROR, Some(h.kind), id, Rule::Compression(why)));
            }
            Err(Halt::Alloc(failure)) => return Err(failure.into()),
        };
        self.on_head(id, fields, end, decoded.over)
    }

    /// A whole head received on `id`.
    fn on_head(&mut self, id: StreamId, fields: Fields<'a>, end: bool, over: bool) -> Result<(), H2Error> {
        let kind = FrameKind::Headers;
        let fault = |code, rule| conn_fault(code, Some(kind), id, rule);
        let error = self.block_error.take();
        let Some(i) = self.find(id) else {
            if self.role == Role::Client {
                // No server push. A late response on a former request still updates HPACK.
                if self.is_idle(id) {
                    return Err(fault(ErrorCode::PROTOCOL_ERROR, Rule::Idle));
                }
                return Ok(());
            }
            if !id.by_client() {
                return Err(fault(ErrorCode::PROTOCOL_ERROR, Rule::StreamIdParity { id: id.0 }));
            }
            // Ignore the entire stream beyond GOAWAY, including trailers. Keep tracking
            // the highest identifier so its DATA still consumes connection credit.
            if self.goaway_sent.is_some_and(|last| id > last) {
                self.highest_peer = self.highest_peer.max(id.0);
                return Ok(());
            }
            if id.0 <= self.highest_peer {
                if self.cancelled.iter().any(|&old| old == id) {
                    return Ok(());
                }
                let rule = Rule::StreamIdOrder { id: id.0, highest: self.highest_peer };
                return Err(fault(ErrorCode::PROTOCOL_ERROR, rule));
            }
            // Even refused streams consume their identifier.
            self.highest_peer = id.0;
            if let Some((code, rule)) = error {
                return self.refuse_new(id, code, rule);
            }
            return self.on_new_request(id, fields, end, over);
        };
        let state = self.streams.as_slice().get(i).ok_or_else(missing_stream)?.state;
        if !stream::receives(state) {
            if state == State::HalfClosedRemote {
                return self.stream_error(id, ErrorCode::STREAM_CLOSED, kind, Rule::HalfClosedRemote);
            }
            return Ok(());
        }
        if let Some((code, rule)) = error {
            return self.stream_error(id, code, kind, rule);
        }
        if over {
            let most = self.limits.header_list;
            return self.stream_error(id, ErrorCode::ENHANCE_YOUR_CALM, kind, Rule::HeaderListOverCap { most });
        }
        let final_head = self.streams.as_slice().get(i).ok_or_else(missing_stream)?.final_head;
        if self.role == Role::Client && !final_head {
            let checked = match head::check_response(&fields) {
                Ok(checked) => checked,
                Err(why) => return self.stream_error(id, ErrorCode::PROTOCOL_ERROR, kind, Rule::Malformed(why)),
            };
            if checked.status < 200 {
                if end {
                    let rule = Rule::Malformed(head::HeadWhy::InformationalEnd);
                    return self.stream_error(id, ErrorCode::PROTOCOL_ERROR, kind, rule);
                }
                let most = self.limits.informational;
                let s = self.streams.as_mut_slice().get_mut(i).ok_or_else(missing_stream)?;
                if s.informational >= most {
                    return self.stream_error(id, ErrorCode::ENHANCE_YOUR_CALM, kind, Rule::InformationalOverCap { most });
                }
                s.informational = s.informational.saturating_add(1);
                return self.push_event(Event::Headers { stream: id, fields, end: false });
            }
            let s = self.streams.as_mut_slice().get_mut(i).ok_or_else(missing_stream)?;
            s.final_head = true;
            s.received_etag = fields.iter().any(|field| field.name == b"etag");
            s.content_length = match response_length(s.method, checked.status, checked.content_length) {
                Ok(length) => length,
                Err(why) => return self.stream_error(id, ErrorCode::PROTOCOL_ERROR, kind, Rule::Malformed(why)),
            };
            if s.method == Method::Connect && checked.status < 300 {
                s.send_remaining = None;
            }
        } else {
            // Trailers: a head after the final one (both roles).
            if !end {
                let rule = Rule::Malformed(head::HeadWhy::TrailersNotEnd);
                return self.stream_error(id, ErrorCode::PROTOCOL_ERROR, kind, rule);
            }
            if let Err(why) = head::check_trailers(&fields) {
                return self.stream_error(id, ErrorCode::PROTOCOL_ERROR, kind, Rule::Malformed(why));
            }
            if self.streams.as_slice().get(i).ok_or_else(missing_stream)?.received_etag && fields.iter().any(|field| field.name == b"etag") {
                let rule = Rule::Malformed(head::HeadWhy::RepeatedField);
                return self.stream_error(id, ErrorCode::PROTOCOL_ERROR, kind, rule);
            }
        }
        self.head_arrived(i, fields, end)
    }

    /// A head that passed its checks: the body's length checked when it ends the stream, the
    /// caller told.
    fn head_arrived(&mut self, i: usize, fields: Fields<'a>, end: bool) -> Result<(), H2Error> {
        let s = self.streams.as_mut_slice().get_mut(i).ok_or_else(missing_stream)?;
        let id = s.id;
        let mismatch = s.content_length.filter(|&said| end && s.received != said);
        if let Some(said) = mismatch {
            let got = s.received;
            return self.stream_error(id, ErrorCode::PROTOCOL_ERROR, FrameKind::Headers, Rule::ContentLength { said, got });
        }
        if end {
            advance(s, &mut self.active, Step::RecvEnd);
        }
        self.push_event(Event::Headers { stream: id, fields, end })?;
        if end {
            self.push_event(Event::End { stream: id })?;
        }
        self.settle(id);
        Ok(())
    }

    /// A request on a new stream (server role).
    fn on_new_request(&mut self, id: StreamId, fields: Fields<'a>, end: bool, over: bool) -> Result<(), H2Error> {
        if over {
            let most = self.limits.header_list;
            return self.refuse_new(id, ErrorCode::ENHANCE_YOUR_CALM, Rule::HeaderListOverCap { most });
        }
        if self.active >= usize::try_from(self.limits.concurrent_streams).unwrap_or(usize::MAX) {
            let most = self.limits.concurrent_streams;
            return self.refuse_new(id, ErrorCode::REFUSED_STREAM, Rule::StreamsOverCap { most });
        }
        if let Some(most) = self.full_stream_table() {
            return self.refuse_new(id, ErrorCode::REFUSED_STREAM, Rule::StreamsOverCap { most });
        }
        let checked = match head::check_request(&fields) {
            Ok(request) => request,
            Err(why) => return self.refuse_new(id, ErrorCode::PROTOCOL_ERROR, Rule::Malformed(why)),
        };
        if let Some(said) = checked.content_length.filter(|&n| end && n != 0) {
            return self.refuse_new(id, ErrorCode::PROTOCOL_ERROR, Rule::ContentLength { said, got: 0 });
        }
        let mut stream = self.new_stream(id);
        stream.state = State::Open;
        stream.final_head = true;
        stream.received_etag = fields.iter().any(|field| field.name == b"etag");
        stream.content_length = checked.content_length;
        stream.method = checked.method;
        if end {
            stream.state = State::HalfClosedRemote;
        }
        self.insert(stream)?;
        self.push_event(Event::Headers { stream: id, fields, end })?;
        if end {
            self.push_event(Event::End { stream: id })?;
        }
        Ok(())
    }

    /// A new stream refused before the caller saw it: RST_STREAM, no event.
    fn refuse_new(&mut self, id: StreamId, code: ErrorCode, _rule: Rule) -> Result<(), H2Error> {
        if !self.block_end_stream {
            self.remember_cancel(id)?;
        }
        self.owe_reset(id, code)
    }

    fn on_priority(&mut self, h: Header, payload: &[u8]) -> Result<(), H2Error> {
        let fault = |code, rule| conn_fault(code, Some(h.kind), h.stream, rule);
        if h.stream.is_zero() {
            return Err(fault(ErrorCode::PROTOCOL_ERROR, Rule::StreamZero));
        }
        let state = self.stream_state(h.stream);
        let known = state.is_some() && state != Some(State::Closed);
        let Ok(five) = <[u8; 5]>::try_from(payload) else {
            // Section 6.3: a stream error FRAME_SIZE_ERROR; on a stream we hold no record of
            // (idle or closed) a RST_STREAM may not be sent (section 5.1), so the connection's.
            if known {
                return self.stream_error(h.stream, ErrorCode::FRAME_SIZE_ERROR, h.kind, Rule::Length { len: h.len });
            }
            return Err(fault(ErrorCode::FRAME_SIZE_ERROR, Rule::Length { len: h.len }));
        };
        if state == Some(State::Closed) {
            return Ok(());
        }
        if frame::parse_priority(five).depends_on == h.stream {
            if known {
                return self.stream_error(h.stream, ErrorCode::PROTOCOL_ERROR, h.kind, Rule::SelfDependency);
            }
            return Err(fault(ErrorCode::PROTOCOL_ERROR, Rule::SelfDependency));
        }
        // Parsed and ignored (section 5.3.2).
        Ok(())
    }

    fn on_rst(&mut self, h: Header, payload: &[u8]) -> Result<(), H2Error> {
        let fault = |code, rule| conn_fault(code, Some(h.kind), h.stream, rule);
        if h.stream.is_zero() {
            return Err(fault(ErrorCode::PROTOCOL_ERROR, Rule::StreamZero));
        }

        if self.is_idle(h.stream) {
            return Err(fault(ErrorCode::PROTOCOL_ERROR, Rule::Idle));
        }
        if !self.resets.charge(self.now) {
            return Err(fault(ErrorCode::ENHANCE_YOUR_CALM, Rule::RapidReset { most: self.limits.peer_resets }));
        }
        let code = ErrorCode(frame::checked_be32(payload, 0).map_err(|rule| fault(ErrorCode::FRAME_SIZE_ERROR, rule))?);
        if let Some(i) = self.find(h.stream) {
            if self.streams.as_slice().get(i).ok_or_else(missing_stream)?.state == State::Closed {
                return Ok(());
            }
            self.push_event(Event::Reset { stream: h.stream, code, by: ResetBy::Peer })?;
            self.close_stream(i)?;
        }
        Ok(())
    }

    fn on_settings(&mut self, h: Header, payload: &[u8]) -> Result<(), H2Error> {
        let fault = |code, rule| conn_fault(code, Some(h.kind), h.stream, rule);
        if !h.stream.is_zero() {
            return Err(fault(ErrorCode::PROTOCOL_ERROR, Rule::StreamNotZero));
        }
        if h.has(flags::ACK) {
            if self.settings_left != 0 || self.settings_sent_at.take().is_none() {
                return Err(fault(ErrorCode::PROTOCOL_ERROR, Rule::SettingsAckUnasked));
            }
            self.decoder.set_allowed(self.limits.hpack_table);
            return self.push_event(Event::SettingsAcked);
        }

        if self.acks_pending.len() >= usize::from(self.limits.pending_acks) {
            return Err(fault(ErrorCode::ENHANCE_YOUR_CALM, Rule::AcksOverCap { most: self.limits.pending_acks }));
        }
        self.check_reply(h.kind, h.stream, 0)?;
        let mut new = self.peer;
        let mut peak = new.initial_window_size;
        let mut smallest = new.header_table_size;
        for entry in frame::settings_entries(payload) {
            new.apply(entry, self.role).map_err(|(rule, code)| fault(code, rule))?;
            peak = peak.max(new.initial_window_size);
            smallest = smallest.min(new.header_table_size);
        }
        let delta = i64::from(new.initial_window_size).saturating_sub(i64::from(self.peer.initial_window_size));
        // Duplicate settings apply in wire order. Check every intermediate increase
        // with one maximum, then apply only the net change to each open window.
        let rise = i64::from(peak.saturating_sub(self.peer.initial_window_size));
        if delta != 0 || rise != 0 {
            for s in self.streams.as_mut_slice().iter_mut().filter(|s| s.state != State::Closed) {
                if s.send_window.checked_add(rise).map_or(true, |w| w > i64::from(MAX_31)) {
                    return Err(fault(ErrorCode::FLOW_CONTROL_ERROR, Rule::WindowOverflow));
                }
                s.send_window = s.send_window.checked_add(delta)
                    .ok_or_else(|| fault(ErrorCode::FLOW_CONTROL_ERROR, Rule::WindowOverflow))?;
            }
        }
        if smallest < new.header_table_size {
            self.encoder.peer_allows(smallest);
        }
        self.encoder.peer_allows(new.header_table_size);
        self.peer = new;
        self.got_settings = true;
        with alloc = self.alloc {
            self.acks_pending.try_reserve(1)?;
            frame::write_settings_ack(self.out.vec_mut())?;
            self.acks_pending.try_push_back(self.out.as_slice().len()).map_err(|refused| H2Error::Alloc(refused.why))?;
        }
        // The queued event returns the latest settings at poll time.
        if !self.settings_told {
            self.push_event(Event::Settings(new))?;
            self.settings_told = true;
        }
        if delta > 0 && self.conn_send > 0 {
            self.wake_all()?;
        }
        Ok(())
    }

    fn on_ping(&mut self, h: Header, payload: &[u8]) -> Result<(), H2Error> {
        let fault = |code, rule| conn_fault(code, Some(h.kind), h.stream, rule);
        if !h.stream.is_zero() {
            return Err(fault(ErrorCode::PROTOCOL_ERROR, Rule::StreamNotZero));
        }
        let Ok(data) = <[u8; 8]>::try_from(payload) else {
            return Err(fault(ErrorCode::FRAME_SIZE_ERROR, Rule::Length { len: h.len }));
        };
        if h.has(flags::ACK) {
            // Section 6.7: "Receivers of a PING frame that has the ACK flag set MUST NOT respond";
            // one we did not ask for is told to nobody.
            if let Some(i) = self.pings_out.as_slice().iter().position(|&(sent, end)| sent == data && end <= self.out_at) {
                let _ = self.pings_out.vec_mut().remove_shift(i);
                return self.push_event(Event::Pong { data });
            }
            return Ok(());
        }
        if self.acks_pending.len() >= usize::from(self.limits.pending_acks) {
            return Err(fault(ErrorCode::ENHANCE_YOUR_CALM, Rule::AcksOverCap { most: self.limits.pending_acks }));
        }
        self.check_reply(h.kind, h.stream, 8)?;
        with alloc = self.alloc {
            self.acks_pending.try_reserve(1)?;
            frame::write_ping(self.out.vec_mut(), data, true)?;
            self.acks_pending.try_push_back(self.out.as_slice().len()).map_err(|refused| H2Error::Alloc(refused.why))
        }
    }

    fn on_goaway(&mut self, h: Header, payload: &[u8]) -> Result<(), H2Error> {
        let fault = |code, rule| conn_fault(code, Some(h.kind), h.stream, rule);
        if !h.stream.is_zero() {
            return Err(fault(ErrorCode::PROTOCOL_ERROR, Rule::StreamNotZero));
        }

        let word = |at| frame::checked_be32(payload, at).map_err(|rule| fault(ErrorCode::FRAME_SIZE_ERROR, rule));
        let last = StreamId(word(0)? & MAX_31);
        let code = ErrorCode(word(4)?);
        if let Some(before) = self.goaway_received.filter(|&before| last > before) {
            return Err(fault(ErrorCode::PROTOCOL_ERROR, Rule::GoAwayLastIncreased { before: before.0, now: last.0 }));
        }
        self.goaway_received = Some(last);
        if self.role == Role::Client {
            while let Some(s) = self.streams.as_slice().last() {
                if s.id <= last {
                    break;
                }
                let id = s.id;
                self.push_event(Event::Reset { stream: id, code: ErrorCode::REFUSED_STREAM, by: ResetBy::GoAway })?;
                self.close_stream(self.streams.as_slice().len().checked_sub(1).ok_or_else(missing_stream)?)?;
            }
        }
        self.push_event(Event::GoAway { last, code })
    }

    fn on_window_update(&mut self, h: Header, payload: &[u8]) -> Result<(), H2Error> {
        let fault = |code, rule| conn_fault(code, Some(h.kind), h.stream, rule);

        let increment = frame::checked_be32(payload, 0).map_err(|rule| fault(ErrorCode::FRAME_SIZE_ERROR, rule))? & MAX_31;
        if h.stream.is_zero() {
            if increment == 0 {
                return Err(fault(ErrorCode::PROTOCOL_ERROR, Rule::WindowIncrementZero));
            }
            let moved = self.conn_send.checked_add(i64::from(increment))
                .filter(|&w| w <= i64::from(MAX_31))
                .ok_or_else(|| fault(ErrorCode::FLOW_CONTROL_ERROR, Rule::WindowOverflow))?;
            let reopened = self.conn_send == 0;
            self.conn_send = moved;
            return if reopened { self.wake_all() } else { Ok(()) };
        }
        if self.is_idle(h.stream) {
            return Err(fault(ErrorCode::PROTOCOL_ERROR, Rule::Idle));
        }
        if increment == 0 {
            // A late invalid update must not discard a completed body's unread bytes.
            if self.stream_state(h.stream) == Some(State::Closed) {
                return self.owe_reset(h.stream, ErrorCode::PROTOCOL_ERROR);
            }
            return self.stream_error(h.stream, ErrorCode::PROTOCOL_ERROR, h.kind, Rule::WindowIncrementZero);
        }
        let Some(named) = self.find(h.stream) else {
            // Closed: may come after our END_STREAM or RST_STREAM (section 5.1).
            return Ok(());
        };
        if self.streams.as_slice().get(named).ok_or_else(missing_stream)?.state == State::Closed {
            return Ok(());
        }
        let i = if self.plant.has(Plant::WindowUpdateWrongStream) { named.saturating_sub(1) } else { named };
        let s = self.streams.as_mut_slice().get_mut(i).ok_or_else(missing_stream)?;
        let Some(moved) = s.send_window.checked_add(i64::from(increment)).filter(|&w| w <= i64::from(MAX_31)) else {
            let id = s.id;
            return self.stream_error(id, ErrorCode::FLOW_CONTROL_ERROR, h.kind, Rule::WindowOverflow);
        };
        s.send_window = moved;
        self.wake(i)
    }
}

/// Moves `s` along `step`. Every caller checked [`stream::sends`] or [`stream::receives`] first,
/// so the edge exists in the table; a missing one leaves the state as it was.
fn advance(s: &mut Stream<'_>, active: &mut usize, step: Step) {
    if let Some(next) = stream::next(s.state, step) {
        if next == State::Closed {
            *active = (*active).saturating_sub(1);
        }
        s.state = next;
    }
}
