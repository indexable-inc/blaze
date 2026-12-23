//! Plain requests between two cores, with resumption and 0-RTT: a deterministic simulation of
//! a client endpoint and a server endpoint over a seeded network that drops, duplicates,
//! reorders and delays datagrams, on one virtual clock; and the first-flight and refused-early
//! data cases on a clean network. No socket, no thread, no sleep.
//!
//! The network joins the two endpoints directly. A seed fixes the network, objects and workload;
//! TLS draws its own randomness, so a replayed seed repeats the run's shape, not its bytes.
//! Everything of the test's own is in the test heap's `SharedAlloc`.

use core::{net::SocketAddr, time::Duration};
use std::time::Instant;

use blaze_core::sim::Rng;
use blaze_own::{BTreeMap, FixedVec, String};
use crate::{Scratch, must_err, must_ok, must_some};

use super::{
    super::{
        ClientConfig, ConnId, Early, Endpoint, Error, Event, Identity, Length, Range, Request,
        RequestEnd, RequestId, ServerConfig, Ticket, Transport, endpoint::Plant, frame, qpack, varint,
    },
    CLIENT, SERVER, Shared, Why, alloc, identity, pinned, why,
};

/// Seeds the lossy DST runs: each draws its own objects, ranges, cancels and network.
const SEEDS: u64 = 32;
/// One datagram in this many is lost: harsh enough that most handshakes and bodies lose
/// some, mild enough that QUIC's recovery finishes well inside the deadline.
const LOSE_ONE_IN: u64 = 8;
/// One datagram in this many arrives twice.
const DUPLICATE_ONE_IN: u64 = 16;
/// The most a datagram is delayed, in milliseconds: delays drawn up to it reorder datagrams
/// sent within it of each other.
const MOST_DELAY_MS: u64 = 40;
/// Objects the server holds.
const OBJECTS: usize = 6;
/// The most bytes of an object: past one stream window for some, so a body's flow control and
/// the asker's `consumed_response` are exercised.
const MOST_OBJECT: u64 = 300 << 10;
/// Requests asked on each connection of a run.
const REQUESTS: usize = 10;
/// One request in this many asks for an object the server lacks.
const MISSING_ONE_IN: u64 = 8;
/// One request in this many is a HEAD.
const HEAD_ONE_IN: u64 = 6;
/// One GET in this many asks for the whole object, not a range.
const WHOLE_ONE_IN: u64 = 4;
/// One request in this many is cancelled, at a random point of its first
/// [`MOST_CANCEL_AFTER_MS`].
const CANCEL_ONE_IN: u64 = 5;
/// The latest a cancel comes after its request, in milliseconds: around a lossy handshake and
/// a body's flight, so cancels land before, during and after the answer.
const MOST_CANCEL_AFTER_MS: u64 = 200;
/// How long a request may take: far past what a lossy run needs, so a time-out is a hang.
const DEADLINE: Duration = Duration::from_secs(20);
/// How long past the deadlines a run goes on, so a request that never ends is seen not to.
const AFTER: Duration = Duration::from_secs(5);
/// How long a holding server keeps its requests before it closes: long enough for every
/// request to reach it, far short of their deadline.
const HOLD: Duration = Duration::from_millis(300);
/// The most turns of the simulation's loop, so a run that livelocks fails rather than hangs.
const MOST_TURNS: usize = 1_000_000;
/// The server's name, as TLS and the tickets know it.
const NAME: &str = "localhost";
const AUTHORITY: &str = "localhost:4433";

/// The network: datagrams in flight, each with when it lands.
struct Net {
    rng: Rng,
    lose_one_in: u64,
    duplicate_one_in: u64,
    most_delay_ms: u64,
    /// (lands at, sent order, to, from, bytes).
    flight: Scratch<'static, (Duration, u64, SocketAddr, SocketAddr, Scratch<'static, u8>)>,
    sent: u64,
}

impl Net {
    fn new(seed: u64, lossy: bool) -> Net {
        Net {
            rng: Rng::new(seed),
            lose_one_in: if lossy { LOSE_ONE_IN } else { 0 },
            duplicate_one_in: if lossy { DUPLICATE_ONE_IN } else { 0 },
            most_delay_ms: if lossy { MOST_DELAY_MS } else { 0 },
            flight: Scratch::new(alloc()),
            sent: 0,
        }
    }

    fn send(&mut self, now: Duration, from: SocketAddr, to: SocketAddr, bytes: &[u8]) {
        if self.lose_one_in > 0 && self.rng.one_in(self.lose_one_in) {
            return;
        }
        let twice = self.duplicate_one_in > 0 && self.rng.one_in(self.duplicate_one_in);
        for _ in 0..if twice { 2 } else { 1 } {
            let delay = Duration::from_millis(self.rng.below(self.most_delay_ms + 1));
            let bytes = Scratch::from_slice_in(bytes, alloc());
            self.flight.push((now + delay, self.sent, to, from, bytes));
            self.sent += 1;
        }
    }

    fn next_landing(&self) -> Option<Duration> {
        self.flight.as_slice().iter().map(|it| it.0).min()
    }

    /// The datagrams landed by `now`, in landing order: (to, from, bytes).
    fn landed(
        &mut self,
        now: Duration,
    ) -> impl Iterator<Item = (SocketAddr, SocketAddr, Scratch<'static, u8>)> + '_ {
        // Pop in landing order, breaking ties by the unique sent order.
        self.flight.as_mut_slice().sort_unstable_by_key(|it| core::cmp::Reverse((it.0, it.1)));
        core::iter::from_fn(move || {
            if self.flight.as_slice().last()?.0 > now {
                return None;
            }
            let (_, _, to, from, bytes) = self.flight.pop()?;
            Some((to, from, bytes))
        })
    }
}

/// How the test's server answers.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Serving {
    /// From its objects, as asked.
    Honest,
    /// One byte past each range asked, with no content-length to give it away.
    OneByteMore,
    /// Not at all: requests are held unanswered until the server closes.
    Hold,
}

/// A request as the oracle knows it: the client process that asked it, and its id there. Each
/// process is a fresh [`Endpoint`], which numbers its connections from `ConnId(0)` again, so a
/// [`RequestId`] alone names one request of every process: keyed by it alone, the oracle would
/// hand one process's answers to another's requests.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct Key {
    process: u32,
    request: RequestId,
}

/// A request the workload asked, and what it expects.
struct Asked {
    object: String<Shared>,
    range: Option<Range>,
    head: bool,
    deadline: Duration,
}

/// What the client heard of one request.
struct Heard {
    status: Option<u16>,
    body: Scratch<'static, u8>,
    ends: Scratch<'static, (Duration, RequestEnd<'static>)>,
}

impl Heard {
    /// Nothing heard yet.
    fn new() -> Heard {
        Heard { status: None, body: Scratch::new(alloc()), ends: Scratch::new(alloc()) }
    }
}

/// The client, the server, the network and the clock.
struct World {
    epoch: Instant,
    identity: Identity,
    pin: [u8; 32],
    now: Duration,
    client: Endpoint<'static>,
    server: Endpoint<'static>,
    net: Net,
    rng: Rng,
    objects: BTreeMap<String<Shared>, Scratch<'static, u8>, Shared>,
    serving: Serving,
    held: Option<RequestId>,
    /// The current client process: 0 for the first, one more for each [`World::new_client`].
    process: u32,
    asked: BTreeMap<Key, Asked, Shared>,
    heard: BTreeMap<Key, Heard, Shared>,
    /// Cancels to make, of the current client's requests: when, and of which.
    cancels: FixedVec<(Duration, RequestId), REQUESTS>,
    /// Each request the server was handed: its method and whether it came early.
    served: Scratch<'static, (String<Shared>, bool)>,
    refused: Option<Error<'static>>,
    answer_errors: Scratch<'static, (RequestId, Error<'static>)>,
    tickets: Scratch<'static, Ticket<'static>>,
    /// Every datagram the current client sent, and whether a server datagram had reached it
    /// by then.
    client_sent: Scratch<'static, (Scratch<'static, u8>, bool)>,
    heard_server: bool,
}

fn client(epoch: Instant, pin: [u8; 32]) -> Endpoint<'static> {
    let config = ClientConfig { trust: pinned(pin), transport: Transport::default() };
    must_ok(Endpoint::new(epoch, None, Some(config), alloc()), "create HTTP/3 client")
}

fn server(epoch: Instant, identity: Identity) -> Endpoint<'static> {
    let config = ServerConfig { identity, transport: Transport::default(), requests: true };
    must_ok(Endpoint::new(epoch, Some(config), None, alloc()), "create HTTP/3 server")
}

/// `text` in the test heap.
fn text(text: &str) -> String<Shared> {
    String::from_str_in(text, alloc())
}

impl World {
    fn new(seed: u64, lossy: bool) -> World {
        let epoch = Instant::now();
        let (identity, pin) = identity();
        let mut rng = Rng::new(seed ^ 0x5eed);
        let mut objects = BTreeMap::new_in(alloc());
        for i in 0..OBJECTS {
            let len = 1 + rng.below(MOST_OBJECT);
            let bytes = Scratch::from_iter_in((0..len).map(|_| {
                let [byte, ..] = rng.next_u64().to_le_bytes();
                byte
            }), alloc());
            objects.insert(blaze_own::text::format(alloc(), format_args!("/o/{i}")), bytes);
        }
        World {
            epoch,
            client: client(epoch, pin),
            server: server(epoch, identity.clone()),
            identity,
            pin,
            now: Duration::ZERO,
            net: Net::new(seed, lossy),
            rng,
            objects,
            serving: Serving::Honest,
            held: None,
            process: 0,
            asked: BTreeMap::new_in(alloc()),
            heard: BTreeMap::new_in(alloc()),
            cancels: FixedVec::new(),
            served: Scratch::new(alloc()),
            refused: None,
            answer_errors: Scratch::new(alloc()),
            tickets: Scratch::new(alloc()),
            client_sent: Scratch::new(alloc()),
            heard_server: false,
        }
    }

    /// A fresh client, as a new process is: it knows only the tickets given it.
    /// Its requests are told from the last one's by [`Key::process`]; a cancel the last one had
    /// not made yet has no request left to cancel (the new one reuses its ids), so it goes.
    fn new_client(&mut self) {
        self.client = client(self.epoch, self.pin);
        self.process += 1;
        self.cancels.clear();
        for ticket in self.tickets.as_slice() {
            must_ok(self.client.add_ticket(ticket), "add ticket");
        }
        self.heard_server = false;
        self.client_sent.clear();
        self.served.clear();
        self.refused = None;
        self.held = None;
    }

    /// Moves every datagram each side has to send onto the network, and hands each side's
    /// events to the test.
    fn exchange(&mut self) {
        while let Some(transmit) = self.client.next_transmit() {
            assert_eq!(transmit.to, SERVER, "the client sends only to its server");
            let sent = Scratch::from_slice_in(&transmit.bytes, alloc());
            self.client_sent.push((sent, self.heard_server));
            self.net.send(self.now, CLIENT, SERVER, &transmit.bytes);
        }
        while let Some(transmit) = self.server.next_transmit() {
            self.net.send(self.now, SERVER, transmit.to, &transmit.bytes);
        }
        while let Some(event) = self.server.next_event() {
            if let Event::Request { request, served } = event {
                self.served.push((served.method.clone(), served.early));
                if let Err(error) = self.answer(request, &served.method, &served.path, served.range.as_deref()) {
                    // Cancellation can remove the stream before this answer. Keep the
                    // refusal for diagnostics while the oracle checks the client outcome.
                    self.answer_errors.push((request, error));
                }
            } else if let Event::Refused { error, .. } = event {
                self.refused = Some(error);
            }
        }
        while let Some(event) = self.client.next_event() {
            match event {
                Event::ResponseHead { request, head } => {
                    let key = self.key(request);
                    self.heard.entry(key).or_insert_with(Heard::new).status = Some(head.status);
                }
                Event::ResponseData { request, bytes } => {
                    self.client.consumed_response(request, bytes.len());
                    let key = self.key(request);
                    self.heard.entry(key).or_insert_with(Heard::new).body.extend_from_slice(&bytes);
                }
                Event::RequestEnded { request, end } => {
                    let key = self.key(request);
                    self.heard.entry(key).or_insert_with(Heard::new).ends.push((self.now, end));
                }
                Event::Ticket { ticket } => self.tickets.push(ticket),
                // Plain requests open no WebTransport stream to be acknowledged.
                Event::StreamAcked { .. } => unreachable!("a plain request's client was told a WebTransport stream's acknowledgement"),
                Event::SessionRequest { .. }
                | Event::SessionOpened { .. }
                | Event::SessionClosed { .. }
                | Event::StreamOpened { .. }
                | Event::StreamData { .. }
                | Event::StreamFinished { .. }
                | Event::StreamReset { .. }
                | Event::StreamStopped { .. }
                | Event::StreamSent { .. }
                | Event::StreamsAvailable { .. }
                | Event::Datagram { .. }
                | Event::Refused { .. }
                | Event::ConnectionClosed { .. }
                | Event::Request { .. } => {}
            }
        }
    }

    fn answer(
        &mut self, request: RequestId, method: &str, path: &str, range: Option<&str>,
    ) -> Result<(), Error<'static>> {
        if self.serving == Serving::Hold {
            self.held = Some(request);
            return Ok(());
        }
        let Some(object) = self.objects.get(path) else {
            return self.server.respond(request, 404, &[], &[]);
        };
        let etag = blaze_own::text::format(alloc(), format_args!("\"{}\"", object.len()));
        if method == "HEAD" {
            let len = blaze_own::text::format(alloc(), format_args!("{}", object.len()));
            let headers = [("content-length", len.as_str()), ("etag", etag.as_str())];
            return self.server.respond(request, 200, &headers, &[]);
        }
        if method != "GET" {
            return self.server.respond(request, 405, &[], &[]);
        }
        let range = range.map(|it| must_some(Range::parse(it), "the client sends one closed range"));
        let (status, bytes) = match range {
            Some(range) => {
                let at = must_ok(usize::try_from(range.at), "range starts inside the test object");
                let last = must_ok(
                    usize::try_from(must_some(range.last(), "closed range")),
                    "range ends inside the test object",
                );
                let Some(bytes) = object.as_slice().get(at..=last) else {
                    return self.server.respond(request, 416, &[], &[]);
                };
                (206, bytes)
            }
            None => (200, object.as_slice()),
        };
        if self.serving == Serving::OneByteMore {
            let mut body = Scratch::from_slice_in(bytes, alloc());
            body.push(0xa5);
            return self.server.respond(request, status, &[("etag", etag.as_str())], body.as_slice());
        }
        let length = blaze_own::text::format(alloc(), format_args!("{}", bytes.len()));
        let headers = [("content-length", length.as_str()), ("etag", etag.as_str())];
        self.server.respond(request, status, &headers, bytes)
    }

    /// Lands what is due, makes the cancels due, then moves the clock to the next thing due
    /// (a landing, a deadline or a cancel), at most to `until`. False when nothing is due by
    /// `until`.
    fn turn(&mut self, until: Duration) -> bool {
        for (to, from, bytes) in self.net.landed(self.now) {
            if to == SERVER {
                self.server.received(from, bytes.as_slice());
            } else {
                self.heard_server = true;
                self.client.received(from, bytes.as_slice());
            }
        }
        let now = self.now;
        self.cancels.retain(|&mut (at, request)| {
            if at > now {
                return true;
            }
            // One already ended stays as it ended; its connection may be gone.
            if let Err(error) = self.client.cancel(request) {
                assert!(self.client.peer(request.conn).is_none(), "cancel {request:?}: {error}");
            }
            false
        });
        self.exchange();
        let next = [
            self.net.next_landing(),
            self.client.next_deadline(),
            self.server.next_deadline(),
            self.cancels.iter().map(|it| it.0).min(),
        ]
        .into_iter()
        .flatten()
        .min();
        let Some(next) = next else { return false };
        if next > until {
            self.now = self.now.max(until);
            return false;
        }
        self.now = next.max(self.now);
        self.client.advance_clock(self.now);
        self.server.advance_clock(self.now);
        self.exchange();
        true
    }

    /// Runs until `done`, or nothing is due by `until`.
    fn run(&mut self, until: Duration, done: impl Fn(&World) -> bool) {
        for _ in 0..MOST_TURNS {
            if done(self) || !self.turn(until) {
                return;
            }
        }
        panic!("the simulation took {MOST_TURNS} turns by {:?}", self.now);
    }

    fn all_ended(&self) -> bool {
        self.asked.keys().all(|it| self.heard.get(it).is_some_and(|heard| !heard.ends.is_empty()))
    }

    /// The current client's request `request`, as the oracle keys it.
    fn key(&self, request: RequestId) -> Key {
        Key { process: self.process, request }
    }

    fn note(&mut self, id: RequestId, object: String<Shared>, range: Option<Range>, head: bool) {
        let deadline = self.now + DEADLINE;
        let key = self.key(id);
        let before = self.asked.insert(key, Asked { object, range, head, deadline });
        assert!(before.is_none(), "request {key:?} was noted twice");
    }

    /// Asks one request of the workload on `conn`: a ranged GET of a random object (sometimes
    /// one the server lacks), sometimes the whole object or a HEAD; early when `early`.
    fn ask_one(&mut self, conn: ConnId, early: bool) -> RequestId {
        let object = if self.rng.one_in(MISSING_ONE_IN) {
            text("/o/missing")
        } else {
            blaze_own::text::format(alloc(), format_args!("/o/{}", self.rng.index(OBJECTS)))
        };
        let size = self.objects.get(object.as_str()).map_or(MOST_OBJECT, |it| {
            must_ok(u64::try_from(it.len()), "object length fits u64")
        });
        let head = self.rng.one_in(HEAD_ONE_IN);
        let range = (!head && !self.rng.one_in(WHOLE_ONE_IN)).then(|| {
            let at = self.rng.below(size);
            Range { at, len: 1 + self.rng.below(size - at) }
        });
        let length = Length::Exactly(range.map_or(size, |it| it.len));
        let deadline = self.now + DEADLINE;
        let asked = if head {
            Early::head(text(AUTHORITY), object.clone(), deadline)
        } else {
            Early::get(text(AUTHORITY), object.clone(), range, length, deadline)
        };
        let id = if early {
            must_ok(self.client.request_early(conn, asked), "queue early request")
        } else {
            must_ok(self.client.request(conn, asked.request().clone()), "queue request")
        };
        if self.rng.one_in(CANCEL_ONE_IN) {
            let at = self.now + Duration::from_millis(self.rng.below(MOST_CANCEL_AFTER_MS));
            must_ok(self.cancels.push((at, id)), "at most one cancellation per request");
        }
        self.note(id, object, range, head);
        id
    }

    /// The invariant, checked over everything the run heard; the first breach found.
    fn check(&self) -> Result<(), Why> {
        if let Some((method, _)) =
            self.served.as_slice().iter().find(|(method, early)| *early && method != "GET" && method != "HEAD")
        {
            return Err(why(format_args!("a {method} came to the server in early data")));
        }
        for (id, asked) in &self.asked {
            let object = &asked.object;
            let heard = self.heard.get(id);
            let ends = heard.map_or(0, |it| it.ends.len());
            if ends != 1 {
                return Err(why(format_args!("request {id:?} of {object} ended {ends} times")));
            }
            let heard = must_some(heard, "one recorded outcome");
            let (at, end) = &heard.ends.as_slice()[0];
            if *at > asked.deadline {
                return Err(why(format_args!(
                    "request {id:?} of {object} ended at {at:?}, past its deadline {:?}",
                    asked.deadline
                )));
            }
            let bytes = self.objects.get(object);
            let expected: &[u8] = match (bytes.filter(|_| !asked.head), asked.range) {
                (None, Some(_) | None) => &[],
                (Some(bytes), Some(range)) => {
                    let at = usize::try_from(range.at).map_err(|e| why(format_args!("invalid range start {range:?}: {e}")))?;
                    let len = usize::try_from(range.len).map_err(|e| why(format_args!("invalid range length {range:?}: {e}")))?;
                    bytes.as_slice().get(at..).and_then(|tail| tail.get(..len))
                        .ok_or_else(|| why(format_args!("range {range:?} exceeds {object}")))?
                }
                (Some(bytes), None) => bytes.as_slice(),
            };
            if heard.body.len() > expected.len() {
                return Err(why(format_args!(
                    "request {id:?} of {object} was handed {} bytes, past the {} it asked",
                    heard.body.len(),
                    expected.len()
                )));
            }
            if *end != RequestEnd::Done {
                continue;
            }
            let status = heard.status;
            let fine = match bytes {
                None => status == Some(404) && heard.body.is_empty(),
                Some(_) => status.is_some_and(|it| (200..=299).contains(&it)) && heard.body.as_slice() == expected,
            };
            if !fine {
                return Err(why(format_args!(
                    "request {id:?} of {object} ended Done with {status:?} and {} bytes, not the {} asked",
                    heard.body.len(),
                    expected.len()
                )));
            }
        }
        Ok(())
    }
}

/// A connection, its first requests, and a ticket from it: the first process of a run.
fn first_connection(world: &mut World, early: bool) {
    let conn = must_ok(world.client.connect_requests(SERVER, NAME), "connect requests");
    for _ in 0..REQUESTS {
        let early = early && world.rng.one_in(2);
        world.ask_one(conn, early);
    }
    let until = world.now + DEADLINE + AFTER;
    world.run(until, |it| it.all_ended() && !it.tickets.is_empty());
    assert!(!world.tickets.is_empty(), "the first connection got no ticket");
}

/// A run of `seed`: a first process that gets tickets from an honest server, then a second
/// that resumes with them and sends all its requests as early data to a server `serving`, the
/// second client's connection carrying `plant`.
fn run(seed: u64, lossy: bool, serving: Serving, plant: Plant) -> World {
    let mut world = World::new(seed, lossy);
    first_connection(&mut world, true);
    world.serving = serving;
    world.new_client();
    let conn = must_ok(world.client.connect_requests(SERVER, NAME), "connect requests");
    world.client.plant(conn, plant);
    for _ in 0..REQUESTS {
        world.ask_one(conn, true);
    }
    if serving == Serving::Hold {
        let held = world.now + HOLD;
        world.run(held, |_| false);
        world.server.close_all(0, "the test's server stops");
    }
    let until = world.now + DEADLINE + AFTER;
    world.run(until, World::all_ended);
    world
}

#[test]
fn closed_ranges_require_digits_and_a_representable_length() {
    for invalid in ["bytes=2-1", "bytes=+1-2", "bytes=1-+2", "bytes=0-18446744073709551615"] {
        assert_eq!(Range::parse(invalid), None, "{invalid}");
    }
    let last = Range { at: u64::MAX, len: 1 };
    assert_eq!(last.header().as_str(), "bytes=18446744073709551615-18446744073709551615");
    assert_eq!(Range::parse(last.header().as_str()), Some(last));
}

#[test]
fn invalid_request_fields_are_refused_before_queueing() {
    let (_, pin) = identity();
    let mut client = client(Instant::now(), pin);
    let conn = must_ok(client.connect_requests(SERVER, NAME), "connect requests");
    for bad in ["a\rb", "a\nb", "a\0b"] {
        let authority = Early::head(text(bad), text("/"), DEADLINE);
        let path = Early::head(
            text(AUTHORITY),
            blaze_own::text::format(alloc(), format_args!("/{bad}")),
            DEADLINE,
        );
        assert!(client.request_early(conn, authority).is_err());
        assert!(client.request(conn, path.request().clone()).is_err());
    }
    let get = |len| Early::get(
        text(AUTHORITY), text("/"), Some(Range { at: u64::MAX, len }), Length::Exactly(len), DEADLINE,
    );
    assert!(client.request_early(conn, get(2)).is_err());
    assert_eq!(must_ok(client.request_early(conn, get(1)), "queue valid range").n, 0);
}

#[test]
fn malformed_response_fields_fail_before_the_client_sees_a_head() {
    for field in [
        (":status", "200"),
        ("content-length", "0"),
        ("content-range", "bytes 0-0/1"),
        ("etag", "\"v1\""),
        ("location", "/next"),
        ("X-Uppercase", "value"),
    ] {
        let mut world = World::new(7, false);
        world.serving = Serving::Hold;
        let conn = must_ok(world.client.connect_requests(SERVER, NAME), "connect requests");
        let get = Early::get(text(AUTHORITY), text("/"), None, Length::Exactly(0), DEADLINE);
        let id = must_ok(world.client.request(conn, get.request().clone()), "queue request");
        world.run(DEADLINE, |it| it.held.is_some());
        let request = must_some(world.held, "the server received the request");
        let stream = world.server.raw_response(request, &[(":status", "200"), field, field]);
        world.run(world.now + HOLD, |_| false);
        let heard = &world.heard[&world.key(id)];
        assert_eq!(heard.status, None, "{field:?}");
        let [(_, RequestEnd::Failed(error))] = heard.ends.as_slice() else {
            panic!("{field:?}: {:?}", heard.ends);
        };
        assert!(error.why.contains("malformed response headers"), "{field:?}: {error}");
        world.server.assert_message_error(request.conn, stream);
    }
}

#[test]
fn malformed_request_fields_are_refused_before_dispatch() {
    let cases: &[&[(&str, &str)]] = &[
        &[(":method", "GET")],
        &[("user-agent", "test"), (":path", "/")],
        &[("content-length", "0"), ("content-length", "0")],
        &[("host", AUTHORITY), ("host", AUTHORITY)],
        &[("range", "bytes=0-0"), ("range", "bytes=0-0")],
        &[("host", "other.test")],
        &[("X-Uppercase", "value")],
    ];
    for &fields in cases {
        let mut world = World::new(8, false);
        let conn = must_ok(world.client.connect_requests(SERVER, NAME), "connect requests");
        world.run(DEADLINE, |it| it.client.peer_settings(conn).is_some());
        let mut request = Scratch::from_slice_in(&[
            (":method", "GET"), (":scheme", "https"), (":authority", AUTHORITY),
        ], alloc());
        if !fields.iter().any(|&(name, _)| name == ":path") {
            request.push((":path", "/"));
        }
        request.extend_from_slice(fields);
        let mut head = Scratch::new(alloc());
        qpack::encode(request.as_slice(), &mut head);
        let mut bytes = Scratch::new(alloc());
        frame::put(&mut bytes, frame::HEADERS, head.as_slice());
        // QUIC cannot send STOP_SENDING once it has delivered the request FIN.
        let stream = world.client.raw_request_with_fin(conn, bytes.as_slice(), false);
        world.run(world.now + HOLD, |_| false);
        world.client.assert_request_message_error(conn, stream);
        assert!(world.served.is_empty(), "{fields:?}");
        let error = world.refused.unwrap_or_else(|| panic!("no refusal for {fields:?}"));
        assert!(error.why.contains("malformed request field section"), "{fields:?}: {error}");
    }
}

#[test]
fn refusing_a_malformed_answer_leaves_the_request_answerable() {
    let mut world = World::new(6, false);
    world.serving = Serving::Hold;
    let conn = must_ok(world.client.connect_requests(SERVER, NAME), "connect requests");
    let get = Early::get(text(AUTHORITY), text("/"), None, Length::Exactly(1), DEADLINE);
    let id = must_ok(world.client.request(conn, get.request().clone()), "queue request");
    world.note(id, text("/"), None, false);
    world.run(DEADLINE, |it| it.held.is_some());
    let request = must_some(world.held, "the server received the request");
    for status in [101, 600] {
        assert!(world.server.respond(request, status, &[], b"x").is_err());
    }
    for field in [
        (":status", "200"), ("X-Test", "x"), ("x-test", "a\rb"), ("connection", "close"),
        ("content-length", "+1"), ("content-length", "2"), ("content-length", "1, 1"),
        ("te", "trailers"), ("transfer-encoding", "chunked"),
    ] {
        assert!(world.server.respond(request, 200, &[field], b"x").is_err(), "{field:?}");
    }
    let conflicting = [("content-length", "1"), ("content-length", "2")];
    assert!(world.server.respond(request, 200, &conflicting, b"x").is_err());
    for name in ["content-length", "host", "content-range", "etag", "location", "range"] {
        let repeated = [(name, "1"), (name, "1")];
        assert!(world.server.respond(request, 200, &repeated, b"x").is_err(), "{name}");
    }
    must_ok(world.server.respond(request, 200, &[("content-length", "1")], b"x"), "respond with one byte");
    world.run(DEADLINE, World::all_ended);
    let heard = &world.heard[&world.key(id)];
    assert_eq!(heard.status, Some(200));
    assert_eq!(heard.body.as_slice(), b"x");
    assert_eq!(heard.ends.len(), 1);
    assert_eq!(heard.ends.as_slice()[0].1, RequestEnd::Done);
}

/// The invariant: every completed read returns exactly the asked bytes of the asked object,
/// and no request is handed a byte past what it asked; every request ends in exactly one
/// outcome, within its deadline on the virtual clock; and no request other than a GET or a
/// HEAD is ever carried in early data.
#[test]
fn requests_over_a_lossy_network_end_once_with_their_bytes() {
    let mut early = 0;
    for seed in 0..SEEDS {
        let world = run(seed, true, Serving::Honest, Plant::None);
        if let Err(why) = world.check() {
            panic!("seed {seed}: {why}, server answer failures: {:?}", world.answer_errors);
        }
        early += world.served.as_slice().iter().filter(|it| it.1).count();
    }
    assert!(early > 0, "no request of {SEEDS} seeds came early: the 0-RTT path was not run");
}

#[test]
fn the_oracle_catches_a_body_delivered_past_its_asked_length() {
    let honest = run(1, false, Serving::OneByteMore, Plant::None);
    assert_eq!(honest.check(), Ok(()), "the core refuses the extra byte, so the oracle passes");
    let planted = run(1, false, Serving::OneByteMore, Plant::NoBodyBound);
    let caught = must_err(planted.check(), "a body past its length is caught");
    assert!(caught.contains("past the"), "{caught}");
}

#[test]
fn the_oracle_catches_a_request_left_without_an_outcome_when_its_connection_closes() {
    let honest = run(2, false, Serving::Hold, Plant::None);
    assert_eq!(honest.check(), Ok(()), "every held request ends as its connection closes");
    let planted = run(2, false, Serving::Hold, Plant::NoOutcomeOnClose);
    let caught = must_err(planted.check(), "a request with no outcome is caught");
    assert!(caught.contains("ended 0 times"), "{caught}");
}

#[test]
fn the_oracle_catches_a_non_idempotent_request_sent_early() {
    let mut world = World::new(3, false);
    first_connection(&mut world, false);
    world.new_client();
    let conn = must_ok(world.client.connect_requests(SERVER, NAME), "connect requests");
    let post = Request {
        method: crate::Method::Post,
        authority: text(AUTHORITY),
        path: text("/o/0"),
        range: None,
        length: Length::AtMost(0),
        deadline: world.now + DEADLINE,
    };
    let id = must_ok(world.client.plant_early(conn, post), "plant early POST");
    world.note(id, text("/o/0"), None, true);
    world.run(world.now + DEADLINE + AFTER, World::all_ended);
    let caught = must_err(world.check(), "a POST in early data is caught");
    assert!(caught.contains("a POST came to the server in early data"), "{caught}");
}

/// The QUIC v1 long-header packet types in a datagram, coalesced packets included: 0 Initial,
/// 1 0-RTT, 2 Handshake, 3 Retry (RFC 9000, 17.2). A short header ends the datagram, as it
/// takes the rest of it.
fn long_types(mut datagram: &[u8]) -> Scratch<'static, u8> {
    let mut out = Scratch::new(alloc());
    while let Some(&first) = datagram.first() {
        if first & 0x80 == 0 {
            break;
        }
        let ty = (first >> 4) & 0x3;
        out.push(ty);
        if ty == 3 {
            break;
        }
        // The first byte, then the version.
        let mut at = 1 + 4;
        let Some(&dcid) = datagram.get(at) else { break };
        at += 1 + usize::from(dcid);
        let Some(&scid) = datagram.get(at) else { break };
        at += 1 + usize::from(scid);
        // An Initial has two length-prefixed fields (token, packet), the others one.
        let Some(mut rest) = datagram.get(at..) else { break };
        let fields = if ty == 0 { 2 } else { 1 };
        for _ in 0..fields {
            let Some((len, n)) = varint::get(rest) else { return out };
            let Ok(len) = usize::try_from(len) else { return out };
            let Some(tail) = rest.get(n..).and_then(|bytes| bytes.get(len..)) else { return out };
            rest = tail;
        }
        datagram = rest;
    }
    out
}

#[test]
fn persisted_tickets_do_not_bypass_new_pins_or_a_new_name() {
    let mut world = World::new(4, false);
    first_connection(&mut world, false);
    let ticket = must_some(world.tickets.as_slice().first(), "server issued a ticket");
    let mut changed = world.pin;
    changed[0] ^= 1;
    let make = |pin| must_ok(
        super::super::config::client(
            &ClientConfig { trust: pinned(pin), transport: Transport::default() },
            alloc(),
        ),
        "configure ticket store",
    ).tickets;
    let mut tickets = make(changed);
    must_ok(tickets.add(ticket, alloc()), "add ticket");
    assert!(tickets.take(NAME).is_none());

    let mut tickets = make(world.pin);
    let mut renamed = ticket.clone();
    renamed.server_name = text("other.test");
    must_ok(tickets.add(&renamed, alloc()), "add ticket");
    assert!(tickets.take("other.test").is_none());
    let mut legacy = ticket.clone();
    drop(legacy.bytes.drain(..36));
    must_ok(tickets.add(&legacy, alloc()), "add ticket");
    assert!(tickets.take(NAME).is_none());
    must_ok(tickets.add(ticket, alloc()), "add ticket");
    assert!(tickets.take(NAME).is_some());
}

#[test]
fn a_resumed_connection_sends_its_first_get_as_0rtt_before_hearing_the_server() {
    let mut world = World::new(4, false);
    first_connection(&mut world, false);
    world.new_client();
    let conn = must_ok(world.client.connect_requests(SERVER, NAME), "connect requests");
    let range = Some(Range { at: 0, len: 1 });
    let deadline = world.now + DEADLINE;
    let get = Early::get(text(AUTHORITY), text("/o/0"), range, Length::Exactly(1), deadline);
    let id = must_ok(world.client.request_early(conn, get), "queue early request");
    world.note(id, text("/o/0"), range, false);
    world.client.advance_clock(world.now);
    world.exchange();
    let first_flight = world.client_sent.as_slice().iter().filter(|(_, heard)| !heard).count();
    assert!(
        world.client_sent.as_slice().iter().filter(|(_, heard)| !heard).any(|(it, _)| long_types(it.as_slice()).as_slice().contains(&1)),
        "no 0-RTT packet in the {first_flight} datagrams sent before the server was heard"
    );
    assert_eq!(world.client.sent_log(conn).as_slice(), &[(0, true)], "the GET's HEADERS went early, once");
    world.run(world.now + DEADLINE + AFTER, World::all_ended);
    assert_eq!(world.check(), Ok(()));
    assert_eq!(world.heard[&world.key(id)].ends.as_slice()[0].1, RequestEnd::Done);
    let mut served = world.served.as_slice().iter().map(|(m, early)| (m.as_str(), *early));
    assert_eq!(served.next(), Some(("GET", true)), "the server took it as early data");
    assert_eq!(served.next(), None, "the early request was served once");
}

#[test]
fn refused_early_data_sends_each_early_request_again_exactly_once() {
    let mut world = World::new(5, false);
    first_connection(&mut world, false);
    // Another server process with the same certificate: it cannot open the ticket, so it
    // refuses the early data and makes a full handshake.
    world.server = server(world.epoch, world.identity.clone());
    world.new_client();
    let conn = must_ok(world.client.connect_requests(SERVER, NAME), "connect requests");
    let mut ids = Scratch::new(alloc());
    for i in 0..3 {
        let object = blaze_own::text::format(alloc(), format_args!("/o/{i}"));
        let length = Length::Exactly(must_ok(
            u64::try_from(world.objects[&object].len()),
            "object length fits u64",
        ));
        let deadline = world.now + DEADLINE;
        let get = Early::get(text(AUTHORITY), object.clone(), None, length, deadline);
        let id = must_ok(world.client.request_early(conn, get), "queue early request");
        world.note(id, object, None, false);
        ids.push(id);
    }
    world.run(world.now + DEADLINE + AFTER, World::all_ended);
    assert_eq!(world.check(), Ok(()));
    for id in ids.as_slice() {
        assert_eq!(world.heard[&world.key(*id)].ends.as_slice()[0].1, RequestEnd::Done, "{id:?}");
    }
    assert_eq!(
        world.client.sent_log(conn).as_slice(),
        &[(0, true), (1, true), (2, true), (0, false), (1, false), (2, false)],
        "each early request went early once and again once after the handshake"
    );
    assert_eq!(world.served.len(), 3, "the server saw each request once: {:?}", world.served);
    assert!(world.served.as_slice().iter().all(|(method, early)| method == "GET" && !early), "{:?}", world.served);
}
