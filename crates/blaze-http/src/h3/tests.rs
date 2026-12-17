//! The core against itself, in memory: a server [`Endpoint`] and a client one (or a bare
//! blaze-quic client, for a peer that never speaks HTTP/3) handing each other their datagrams
//! directly, on one fake clock that moves only when the test moves it. No socket, no thread,
//! no sleep.
//!
//! Each endpoint starts from an `Instant`. The bare client lends its QUIC buffer to the
//! server for one datagram at a time.

use core::{
    fmt,
    net::{IpAddr, Ipv4Addr, SocketAddr},
    time::Duration,
};
use std::time::Instant;

use blaze_own::{FixedVec, SharedAlloc, String, testing::heap};
use blaze_quic::{DatagramEvent, EndpointConfig};
use crate::{Scratch, must_err, must_ok, must_some};

use super::{
    ClientConfig, Closed, Direction, Endpoint, Event, Identity, SETTINGS_WAIT, ServerConfig,
    SessionId, Step, StreamRef, Transport, Trust, config, frame,
};

mod requests;

/// The test heap: everything of the tests' own is in it.
pub(super) type Shared = SharedAlloc<'static>;

/// A test's finding, in words.
pub(super) type Why = String<Shared>;

pub(super) fn alloc() -> Shared {
    heap().shared()
}

/// A finding from its words.
pub(super) fn why(words: fmt::Arguments<'_>) -> Why {
    blaze_own::text::format(alloc(), format_args!("{words}"))
}

/// A finding from an error.
pub(super) fn shown(it: impl fmt::Display) -> Why {
    blaze_own::text::format(alloc(), format_args!("{it}"))
}

const SERVER: SocketAddr = SocketAddr::new(IpAddr::V4(Ipv4Addr::LOCALHOST), 4433);
const CLIENT: SocketAddr = SocketAddr::new(IpAddr::V4(Ipv4Addr::LOCALHOST), 50_000);
const URL: &str = "https://localhost:4433/explore/v1?x=1";
/// The most steps of the clock one wait takes before the test fails as stuck.
const MOST_STEPS: usize = 10_000;

/// A P-256 certificate valid from a minute ago for 13 days, and its SHA-256.
pub(super) fn identity() -> (Identity, [u8; 32]) {
    let cert = crate::test_cert::self_signed_localhost_now();
    let hash = blaze_sha256::digest(&cert.cert_der);
    (Identity { cert_der: cert.cert_der, key_der: cert.key_der }, hash)
}

/// Trust in the one certificate whose SHA-256 is `pin`.
pub(super) fn pinned(pin: [u8; 32]) -> Trust {
    let mut pins = FixedVec::new();
    assert!(pins.push(pin).is_ok(), "one pin fits");
    Trust::Pinned(pins)
}

/// The server's endpoint, and what a client pins to take its certificate.
fn server(epoch: Instant) -> (Endpoint<'static>, [u8; 32]) {
    let (identity, hash) = identity();
    let server = must_ok(
        Endpoint::new(
            epoch,
            Some(ServerConfig { identity, transport: Transport::default(), requests: false }),
            None,
            alloc(),
        ),
        "create HTTP/3 endpoint",
    );
    (server, hash)
}

/// The HTTP/3 core or a bare QUIC client that never speaks HTTP/3.
trait Peer {
    fn advance(&mut self, now: Duration);
    fn deadline(&mut self) -> Option<Duration>;
    fn transmit_to(&mut self, server: &mut Endpoint<'_>) -> bool;
    fn take(&mut self, from: SocketAddr, bytes: &[u8]);
}

impl Peer for Endpoint<'_> {
    fn advance(&mut self, now: Duration) {
        self.advance_clock(now);
    }

    fn deadline(&mut self) -> Option<Duration> {
        self.next_deadline()
    }

    fn transmit_to(&mut self, server: &mut Endpoint<'_>) -> bool {
        let Some(transmit) = self.next_transmit() else { return false };
        server.received(CLIENT, &transmit.bytes);
        true
    }

    fn take(&mut self, from: SocketAddr, bytes: &[u8]) {
        self.received(from, bytes);
    }
}

/// A `blaze-quic` client with ALPN `h3` and the pin, which finishes the handshake and then says
/// nothing: no control stream, no SETTINGS.
struct Mute {
    now: Duration,
    endpoint: blaze_quic::Endpoint<'static>,
    conn: blaze_quic::Connection<'static>,
    handle: blaze_quic::ConnectionHandle,
    lost: Option<blaze_quic::ConnectionError>,
}

impl Mute {
    fn new(_epoch: Instant, pin: [u8; 32]) -> Mute {
        let client = must_ok(
            config::client(
                &ClientConfig { trust: pinned(pin), transport: Transport::default() },
                alloc(),
            ),
            "configure QUIC client",
        ).quic;
        let mut endpoint =
            blaze_quic::Endpoint::new(EndpointConfig::default(), None, [0x42; 32], alloc());
        let now_unix_s = must_ok(crate::roots::wall_clock_unix_secs(), "read wall clock");
        let (handle, conn) = must_ok(
            endpoint.connect(Duration::ZERO, client, SERVER, "localhost", None, [0x43; 64], now_unix_s),
            "connect QUIC client",
        );
        Mute { now: Duration::ZERO, endpoint, conn, handle, lost: None }
    }

    fn poll(&mut self) {
        while let Some(event) = self.conn.poll() {
            if let blaze_quic::Event::ConnectionLost { reason } = event {
                self.lost = Some(reason);
            }
        }
    }
}

impl Peer for Mute {
    fn advance(&mut self, now: Duration) {
        self.now = now;
        if self.conn.poll_timeout().is_some_and(|due| due <= now) {
            self.conn.handle_timeout(now);
        }
        self.poll();
    }

    fn deadline(&mut self) -> Option<Duration> {
        self.conn.poll_timeout()
    }

    fn transmit_to(&mut self, server: &mut Endpoint<'_>) -> bool {
        let mut buf = blaze_quic::Buffer::new(alloc());
        let Some(transmit) = self.conn.poll_transmit(self.now, 1, &mut buf) else { return false };
        let bytes = must_some(
            buf.as_slice().get(..transmit.size),
            "QUIC reported a datagram larger than its buffer",
        );
        server.received(CLIENT, bytes);
        true
    }

    fn take(&mut self, from: SocketAddr, bytes: &[u8]) {
        if let Some(DatagramEvent::ConnectionEvent(_, event)) =
            self.endpoint.handle(self.now, from, bytes)
        {
            self.conn.handle_event(event);
        }
        while let Some(event) = self.conn.poll_endpoint_events() {
            if let Some(back) = self.endpoint.handle_event(self.handle, event) {
                self.conn.handle_event(back);
            }
        }
        self.poll();
    }
}

/// A server and a client on one fake clock, and the events each said.
struct Pair<C: Peer> {
    server: Endpoint<'static>,
    client: C,
    now: Duration,
    server_events: Scratch<'static, Event<'static>>,
    client_events: Scratch<'static, Event<'static>>,
}

impl<C: Peer> Pair<C> {
    /// A pair of `server` and `client` at time zero, no event said yet.
    fn of(server: Endpoint<'static>, client: C) -> Pair<C> {
        Pair {
            server,
            client,
            now: Duration::ZERO,
            server_events: Scratch::new(alloc()),
            client_events: Scratch::new(alloc()),
        }
    }

    /// Moves datagrams both ways until neither side has one to send.
    fn pump(&mut self) {
        for _ in 0..MOST_STEPS {
            let mut moved = false;
            while let Some(transmit) = self.server.next_transmit() {
                assert_eq!(transmit.to, CLIENT, "the server sends only to its one client");
                self.client.take(SERVER, &transmit.bytes);
                moved = true;
            }
            while self.client.transmit_to(&mut self.server) {
                moved = true;
            }
            self.drain();
            if !moved {
                return;
            }
        }
        panic!("the pair still sends after {MOST_STEPS} rounds at {:?}", self.now);
    }

    fn drain(&mut self) {
        must_ok(
            self.server_events.try_extend_from_iter(core::iter::from_fn(|| self.server.next_event())),
            "record server events",
        );
    }

    fn set(&mut self, now: Duration) {
        self.now = now;
        self.server.advance_clock(now);
        self.client.advance(now);
        self.pump();
    }

    /// Moves the clock to `until` through every deadline before it, pumping at each.
    fn run_until(&mut self, until: Duration) {
        self.pump();
        for _ in 0..MOST_STEPS {
            let next =
                [self.server.next_deadline(), self.client.deadline()].into_iter().flatten().min();
            match next {
                Some(at) if at <= until => self.set(at.max(self.now)),
                Some(_) | None => return self.set(until),
            }
        }
        panic!("the clock took {MOST_STEPS} steps before {until:?}");
    }
}

impl Pair<Endpoint<'static>> {
    fn new() -> Pair<Endpoint<'static>> {
        let epoch = Instant::now();
        let (server, pin) = server(epoch);
        let client = must_ok(
            Endpoint::new(
                epoch,
                None,
                Some(ClientConfig { trust: pinned(pin), transport: Transport::default() }),
                alloc(),
            ),
            "create HTTP/3 endpoint",
        );
        Pair::of(server, client)
    }

    fn settle(&mut self) {
        self.pump();
        must_ok(
            self.client_events.try_extend_from_iter(core::iter::from_fn(|| self.client.next_event())),
            "record client events",
        );
    }

    /// A session the server accepted: its ID on each side.
    fn open(&mut self) -> (SessionId, SessionId) {
        let client = must_ok(
            self.client.connect(SERVER, URL, &[("origin", "https://ix.dev")]),
            "connect session",
        );
        self.settle();
        let server = self.server_events.as_slice().iter().find_map(|it| {
            let Event::SessionRequest { session, .. } = it else { return None };
            Some(*session)
        });
        let server =
            server.unwrap_or_else(|| panic!("no SessionRequest: {:?}", self.server_events));
        must_ok(self.server.accept(server), "accept session");
        self.settle();
        assert!(
            self.client_events.as_slice()
                .iter()
                .any(|it| matches!(it, Event::SessionOpened { session } if *session == client)),
            "{:?}",
            self.client_events
        );
        (server, client)
    }
}

fn data_of(events: &[Event<'_>], stream: StreamRef) -> Scratch<'static, u8> {
    let mut out = Scratch::new(alloc());
    for event in events {
        let Event::StreamData { stream: at, bytes } = event else { continue };
        if *at == stream {
            out.extend_from_slice(bytes.as_slice());
        }
    }
    out
}

fn finished(events: &[Event<'_>], stream: StreamRef) -> bool {
    events.iter().any(|it| matches!(it, Event::StreamFinished { stream: at } if *at == stream))
}

fn opened(events: &[Event<'_>], session: SessionId, direction: Direction) -> Option<StreamRef> {
    events.iter().find_map(|it| {
        let Event::StreamOpened { session: at, stream } = it else { return None };
        (*at == session && stream.direction() == direction).then_some(*stream)
    })
}

#[test]
fn connect_rejects_invalid_extra_fields_before_dialing() {
    let mut pair = Pair::new();
    for field in [
        ("origin", "x\r\ny"),
        ("origin", "x\0y"),
        ("connection", "close"),
        (":injected", "x"),
        ("content-length", "1"),
    ] {
        assert!(pair.client.connect(SERVER, URL, &[field]).is_err(), "{field:?}");
    }
    assert!(pair.client.next_transmit().is_none());
}

#[test]
fn settings_are_exchanged_and_the_connect_is_accepted() {
    let mut pair = Pair::new();
    let client = must_ok(
        pair.client.connect(SERVER, URL, &[("origin", "https://ix.dev"), ("user-agent", "test")]),
        "connect session with extra fields",
    );
    pair.settle();
    let request = pair.server_events.as_slice().iter().find_map(|it| {
        let Event::SessionRequest { request, .. } = it else { return None };
        Some(request.clone())
    });
    let request = request.unwrap_or_else(|| panic!("{:?}", pair.server_events));
    assert_eq!(request.path, "/explore/v1?x=1");
    assert_eq!(request.authority, "localhost:4433");
    assert_eq!(request.origin.as_deref(), Some("https://ix.dev"));
    assert_eq!(request.user_agent.as_deref(), Some("test"));
    assert_eq!(request.peer, CLIENT);
    assert!(request.headers.as_slice().iter().any(|(n, v)| n == ":protocol" && v == "webtransport"));

    // Each side read the other's SETTINGS: the ones wtransport sent, which Chrome takes.
    for (side, conn) in [("server", 0), ("client", 0)] {
        let endpoint = if side == "server" { &pair.server } else { &pair.client };
        let settings = endpoint
            .peer_settings(super::ConnId(conn))
            .unwrap_or_else(|| panic!("{side} has no SETTINGS"));
        assert_eq!(settings.serves_webtransport(), Ok(()), "{side}");
        assert_eq!(settings.webtransport_max_sessions, 1, "{side}");
        assert_eq!(settings.qpack_max_table_capacity, 0, "{side}");
    }

    let session = pair.server_events.as_slice().iter().find_map(|it| {
        let Event::SessionRequest { session, .. } = it else { return None };
        Some(*session)
    });
    let session = must_some(session, "server received a session request");
    must_ok(pair.server.accept(session), "accept session");
    pair.settle();
    assert!(
        pair.client_events.as_slice()
            .iter()
            .any(|it| matches!(it, Event::SessionOpened { session } if *session == client))
    );
    assert_eq!(
        session.stream,
        0,
        "the session is the connection's first bidirectional stream"
    );
}

#[test]
fn a_bidirectional_stream_is_echoed() {
    let mut pair = Pair::new();
    let (server, client) = pair.open();
    let stream = must_some(
        must_ok(pair.client.open(client, Direction::Bi), "open stream"),
        "the server allows streams",
    );
    must_ok(pair.client.send(stream, b"ping"), "send stream data");
    must_ok(pair.client.finish(stream), "finish stream");
    pair.settle();
    assert!(
        pair.client_events.as_slice()
            .iter()
            .any(|it| matches!(it, Event::StreamSent { stream: at } if *at == stream))
    );

    let at = opened(pair.server_events.as_slice(), server, Direction::Bi)
        .unwrap_or_else(|| panic!("{:?}", pair.server_events));
    assert_eq!(at.stream, stream.stream, "one stream, seen from each side");
    assert_eq!(data_of(pair.server_events.as_slice(), at).as_slice(), b"ping");
    assert!(finished(pair.server_events.as_slice(), at));
    pair.server.consumed(at, 4);

    must_ok(pair.server.send(at, b"ping"), "send stream data");
    must_ok(pair.server.finish(at), "finish stream");
    pair.settle();
    assert_eq!(data_of(pair.client_events.as_slice(), stream).as_slice(), b"ping");
    assert!(finished(pair.client_events.as_slice(), stream));
}

#[test]
fn a_unidirectional_stream_is_echoed_on_one_the_server_opens() {
    let mut pair = Pair::new();
    let (server, client) = pair.open();
    let stream = must_some(
        must_ok(pair.client.open(client, Direction::Uni), "open stream"),
        "the server allows streams",
    );
    must_ok(pair.client.send(stream, b"one way"), "send stream data");
    must_ok(pair.client.finish(stream), "finish stream");
    pair.settle();
    let at = opened(pair.server_events.as_slice(), server, Direction::Uni)
        .unwrap_or_else(|| panic!("{:?}", pair.server_events));
    assert_eq!(data_of(pair.server_events.as_slice(), at).as_slice(), b"one way");
    assert!(finished(pair.server_events.as_slice(), at));
    assert!(
        pair.server.send(at, b"x").is_err_and(|it| it.step == Step::Stream),
        "the peer's unidirectional stream takes no bytes"
    );

    let back = must_some(
        must_ok(pair.server.open(server, Direction::Uni), "open stream"),
        "the client allows streams",
    );
    must_ok(pair.server.send(back, b"one way"), "send stream data");
    must_ok(pair.server.finish(back), "finish stream");
    pair.settle();
    let seen = opened(pair.client_events.as_slice(), client, Direction::Uni)
        .unwrap_or_else(|| panic!("{:?}", pair.client_events));
    assert_eq!(data_of(pair.client_events.as_slice(), seen).as_slice(), b"one way");
    assert!(finished(pair.client_events.as_slice(), seen));
}

#[test]
fn writes_queue_behind_a_blocked_webtransport_send() {
    let mut pair = Pair::new();
    let (_, client) = pair.open();
    let stream = must_some(
        must_ok(pair.client.open(client, Direction::Uni), "open stream"),
        "the server allows streams",
    );
    // Exceed QUIC's 512 KiB send buffer without pumping the peer.
    let bytes = Scratch::from_iter_in(core::iter::repeat(0u8).take(513 << 10), alloc());
    must_ok(pair.client.send(stream, bytes.as_slice()), "send stream data");
    must_ok(pair.client.send(stream, b"tail"), "send stream data");
    must_ok(pair.client.finish(stream), "finish stream");
}

#[test]
fn a_datagram_crosses_with_its_session() {
    let mut pair = Pair::new();
    let (server, client) = pair.open();
    must_ok(pair.client.send_datagram(client, b"dgram"), "send datagram");
    pair.settle();
    let got = pair.server_events.as_slice().iter().find_map(|it| {
        let Event::Datagram { session, bytes } = it else { return None };
        (*session == server).then_some(bytes.as_slice())
    });
    assert_eq!(got, Some(&b"dgram"[..]), "{:?}", pair.server_events);
}

#[test]
fn clean_connection_close_before_connect_answer_fails_the_session() {
    let mut pair = Pair::new();
    let client = must_ok(pair.client.connect(SERVER, URL, &[]), "connect session");
    pair.settle();
    assert!(pair.server_events.as_slice().iter().any(|it| matches!(it, Event::SessionRequest { .. })));
    pair.server.close_all(0, "");
    pair.set(pair.now);
    pair.settle();
    assert!(pair.client_events.as_slice().iter().any(|it| matches!(
        it,
        Event::SessionClosed { session, closed: Closed::Failed(error) }
            if *session == client && error.step == Step::Connect
    )), "{:?}", pair.client_events);
}

#[test]
fn a_refused_session_ends_with_its_status() {
    let mut pair = Pair::new();
    let client = must_ok(pair.client.connect(SERVER, "https://localhost:4433/elsewhere", &[]), "connect session");
    pair.settle();
    let session = pair.server_events.as_slice().iter().find_map(|it| {
        let Event::SessionRequest { session, .. } = it else { return None };
        Some(*session)
    });
    let session = must_some(session, "server received a session request");
    must_ok(pair.server.refuse(session, 404), "refuse session");
    pair.settle();
    let closed = pair.client_events.as_slice().iter().find_map(|it| {
        let Event::SessionClosed { session, closed } = it else { return None };
        (*session == client).then(|| closed.clone())
    });
    assert_eq!(closed, Some(Closed::Refused { status: 404 }), "{:?}", pair.client_events);
    assert_eq!(
        blaze_own::text::format(alloc(), format_args!("{}", must_some(closed, "session closed"))),
        "the server refused the session with status 404"
    );
    assert!(pair.server.refuse(session, 404).is_err(), "a session is answered once");
}

#[test]
fn a_certificate_not_pinned_fails_the_handshake_naming_the_server() {
    let epoch = Instant::now();
    let (server, _) = server(epoch);
    let client = must_ok(
        Endpoint::new(
            epoch,
            None,
            Some(ClientConfig { trust: pinned([7; 32]), transport: Transport::default() }),
            alloc(),
        ),
        "create HTTP/3 endpoint",
    );
    let mut pair = Pair::of(server, client);
    let session = must_ok(pair.client.connect(SERVER, URL, &[]), "connect session");
    pair.settle();
    let closed = pair.client_events.as_slice().iter().find_map(|it| {
        let Event::SessionClosed { session: at, closed: Closed::Failed(error) } = it else {
            return None;
        };
        (*at == session).then(|| error.clone())
    });
    let error = closed.unwrap_or_else(|| panic!("{:?}", pair.client_events));
    assert_eq!((error.peer, error.step), (Some(SERVER), Step::Handshake), "{error}");
    assert!(
        blaze_own::text::format(alloc(), format_args!("{error}")).starts_with("the QUIC handshake with 127.0.0.1:4433: "),
        "{error}"
    );
}

#[test]
fn a_closed_session_tells_the_peer_its_code_and_reason() {
    let mut pair = Pair::new();
    let (server, client) = pair.open();
    must_ok(pair.server.close(server, 7, "bye"), "close session");
    pair.settle();
    let closed = |events: &[Event<'static>], session: SessionId| {
        events.iter().find_map(|it| {
            let Event::SessionClosed { session: at, closed } = it else { return None };
            (*at == session).then(|| closed.clone())
        })
    };
    let bye = String::from_str_in("bye", alloc());
    assert_eq!(
        closed(pair.client_events.as_slice(), client),
        Some(Closed::ByPeer { code: 7, reason: bye.clone() })
    );
    assert_eq!(closed(pair.server_events.as_slice(), server), Some(Closed::Local { code: 7, reason: bye }));
    assert!(pair.client.open(client, Direction::Bi).is_err(), "a closed session opens no stream");

    // Then the connection closes, cleanly, and is forgotten by both.
    pair.run_until(pair.now + Duration::from_secs(5));
    must_ok(
        pair.client_events.try_extend_from_iter(core::iter::from_fn(|| pair.client.next_event())),
        "record client events",
    );
    for (side, events) in [("server", pair.server_events.as_slice()), ("client", pair.client_events.as_slice())] {
        assert!(
            events.iter().any(|it| matches!(it, Event::ConnectionClosed { error: None, .. })),
            "{side}: {events:?}"
        );
    }
}

#[test]
fn critical_streams_are_unique_and_control_frames_are_exact() {
    use super::frame::code::{H3_FRAME_ERROR, H3_FRAME_UNEXPECTED, H3_ID_ERROR, H3_STREAM_CREATION_ERROR};

    // Each slice starts a new unidirectional stream. Leave it open, since FIN on a
    // critical stream would itself be a connection error.
    let cases: &[(&[&[u8]], u64)] = &[
        (&[&[0, 4, 0], &[0]], H3_STREAM_CREATION_ERROR),
        (&[&[2], &[2]], H3_STREAM_CREATION_ERROR),
        (&[&[3], &[3]], H3_STREAM_CREATION_ERROR),
        (&[&[0, 4, 0, 4, 0]], H3_FRAME_UNEXPECTED),
        (&[&[0, 4, 0, 7, 2, 0, 0]], H3_FRAME_ERROR),
        // Client GOAWAY carries a push ID, which also cannot increase.
        (&[&[0, 4, 0, 7, 1, 0, 7, 1, 1]], H3_ID_ERROR),
    ];
    for &(streams, expected) in cases {
        let epoch = Instant::now();
        let (server, pin) = server(epoch);
        let mut pair = Pair::of(server, Mute::new(epoch, pin));
        pair.pump();
        for &bytes in streams {
            let id = must_some(pair.client.conn.streams().open(blaze_quic::Dir::Uni), "open QUIC stream");
            let written = must_ok(pair.client.conn.send_stream(id).write(bytes), "write QUIC stream");
            assert_eq!(written, bytes.len());
            pair.pump();
        }
        let Some(blaze_quic::ConnectionError::ApplicationClosed(close)) = &pair.client.lost else {
            panic!("expected an application close for {streams:?}, got {:?}", pair.client.lost);
        };
        assert_eq!(close.error_code.into_inner(), expected, "{streams:?}");
    }
}

#[test]
fn a_peer_with_no_settings_fails_at_exactly_the_settings_wait() {
    let epoch = Instant::now();
    let (server, pin) = server(epoch);
    let client = Mute::new(epoch, pin);
    let mut pair = Pair::of(server, client);
    pair.pump();
    assert!(!pair.client.conn.is_handshaking(), "the handshake is done at {:?}", pair.now);
    let connected = pair.now;

    pair.run_until(connected + SETTINGS_WAIT - Duration::from_millis(1));
    assert!(pair.client.lost.is_none(), "closed before the wait ended: {:?}", pair.client.lost);

    pair.run_until(connected + SETTINGS_WAIT);
    let Some(blaze_quic::ConnectionError::ApplicationClosed(close)) = &pair.client.lost else {
        panic!("the server did not close for missing SETTINGS: {:?}", pair.client.lost);
    };
    assert_eq!(close.error_code.into_inner(), frame::code::H3_MISSING_SETTINGS);
    let reason = core::str::from_utf8(close.reason.as_bytes());
    assert!(reason.is_ok_and(|it| it.contains("no SETTINGS within 10 s")), "{reason:?}");

    pair.run_until(connected + SETTINGS_WAIT + Duration::from_secs(5));
    let error = pair.server_events.as_slice().iter().find_map(|it| {
        let Event::ConnectionClosed { error: Some(error), .. } = it else { return None };
        Some(error.clone())
    });
    let error = error.unwrap_or_else(|| panic!("{:?}", pair.server_events));
    assert_eq!((error.peer, error.step), (Some(CLIENT), Step::Settings), "{error}");
}

#[test]
fn a_second_connect_is_refused_for_an_unknown_protocol_or_a_full_session_limit() {
    for (protocol, reason) in [("websocket", "websocket"), ("webtransport", "already active")] {
        let mut pair = Pair::new();
        pair.open();
        pair.server_events.clear();
        let conn = super::ConnId(0);
        let mut head = Scratch::new(alloc());
        super::qpack::encode(
            &[
                (":method", "CONNECT"),
                (":protocol", protocol),
                (":scheme", "https"),
                (":authority", "x"),
                (":path", "/"),
            ],
            &mut head,
        );
        let mut bytes = Scratch::new(alloc());
        frame::put(&mut bytes, frame::HEADERS, head.as_slice());
        pair.client.raw_request(conn, bytes.as_slice());
        pair.settle();
        let refused = pair.server_events.as_slice().iter().find_map(|it| {
            let Event::Refused { error, .. } = it else { return None };
            Some(error.clone())
        });
        let error = refused.unwrap_or_else(|| panic!("{:?}", pair.server_events));
        assert_eq!(error.step, Step::Connect);
        assert!(error.why.contains(reason), "{error}");
        assert!(!pair.server_events.as_slice().iter().any(|it| matches!(it, Event::SessionRequest { .. })));
    }
}

fn acks_of(events: &[Event<'_>], stream: StreamRef) -> usize {
    events.iter().filter(|it| matches!(it, Event::StreamAcked { stream: at } if *at == stream)).count()
}

/// The server answers a request stream with bytes and its FIN, the packets held at each step:
/// whether [`Event::StreamAcked`] kept its promise, with `plant` on the server's connection.
fn an_answer_acknowledged(plant: super::endpoint::Plant) -> Result<(), Why> {
    let mut pair = Pair::new();
    let (server, client) = pair.open();
    pair.server.plant(server.conn, plant);
    let stream = must_some(
        must_ok(pair.client.open(client, Direction::Bi), "open stream"),
        "the server allows streams",
    );
    must_ok(pair.client.send(stream, b"ask"), "send stream data");
    must_ok(pair.client.finish(stream), "finish stream");
    pair.settle();
    let at = opened(pair.server_events.as_slice(), server, Direction::Bi)
        .unwrap_or_else(|| panic!("{:?}", pair.server_events));
    pair.server.consumed(at, 3);
    pair.server_events.clear();
    pair.client_events.clear();
    // More than one packet's worth, so the FIN rides behind data that must come first.
    let answer = Scratch::from_iter_in((0..5_000u32).map(|it| {
        let [byte, ..] = it.to_le_bytes();
        byte
    }), alloc());
    must_ok(pair.server.send(at, answer.as_slice()), "send stream data");
    must_ok(pair.server.finish(at), "finish stream");
    pair.drain();
    if acks_of(pair.server_events.as_slice(), at) > 0 {
        return Err(why(format_args!("acknowledged before any byte of it left the server")));
    }
    // The answer's packets leave the server and reach the client; the client's own packets
    // (its acknowledgements) are held.
    let mut held = Scratch::new(alloc());
    while let Some(transmit) = pair.server.next_transmit() {
        held.push(transmit.bytes);
    }
    for bytes in held.as_slice() {
        pair.client.received(SERVER, bytes);
    }
    pair.client_events.try_extend_from_iter(core::iter::from_fn(|| pair.client.next_event()))
        .map_err(shown)?;
    if data_of(pair.client_events.as_slice(), stream) != answer || !finished(pair.client_events.as_slice(), stream) {
        return Err(why(format_args!(
            "the client did not read the whole answer and its FIN: {:?}",
            pair.client_events
        )));
    }
    pair.drain();
    if acks_of(pair.server_events.as_slice(), at) > 0 {
        return Err(why(format_args!(
            "acknowledged before the client's acknowledgement reached the server"
        )));
    }
    // The client's packets go; the clock runs past its acknowledgement delay.
    let until = pair.now + Duration::from_secs(1);
    pair.run_until(until);
    pair.drain();
    if acks_of(pair.server_events.as_slice(), at) != 1 {
        return Err(why(format_args!(
            "acknowledged {} times, not once: {:?}",
            acks_of(pair.server_events.as_slice(), at),
            pair.server_events
        )));
    }
    let sent = pair.server_events.as_slice().iter().position(|it| matches!(it, Event::StreamSent { stream: s } if *s == at));
    let acked = pair.server_events.as_slice().iter().position(|it| matches!(it, Event::StreamAcked { stream: s } if *s == at));
    if sent.map_or(true, |sent| acked.is_some_and(|acked| acked < sent)) {
        return Err(why(format_args!(
            "StreamAcked came before StreamSent: {:?}",
            pair.server_events
        )));
    }
    Ok(())
}

/// The invariant: a finished stream's [`Event::StreamAcked`] comes exactly once, after its
/// [`Event::StreamSent`], only once the peer's endpoint has read every byte of it and its FIN
/// and its acknowledgement came back: never while the bytes are still here or the peer's
/// acknowledgement is not.
#[test]
fn a_stream_is_acknowledged_once_the_peer_has_its_fin_and_never_before() {
    must_ok(an_answer_acknowledged(super::endpoint::Plant::None), "acknowledge answer");
}

/// Control: with the acknowledgement told as the FIN is handed to QUIC (the meaning of
/// `StreamSent`), the test above fails.
#[test]
fn the_oracle_catches_an_ack_told_at_sent() {
    let failed = must_err(
        an_answer_acknowledged(super::endpoint::Plant::AckedAtSent),
        "premature ack must fail",
    );
    assert!(failed.contains("before any byte of it left"), "{failed}");
}
