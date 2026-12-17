//! The HTTP/3 bucket against an in-process server: blaze-http's own core serving the objects,
//! joined to the bucket by a [`Wire`] that is a simulated network on a virtual clock. No
//! socket, no thread, no sleep, no runtime. What this does not cover: a real UDP socket, a
//! real resolver, the machine's TLS roots, R2's public address (whether it serves HTTP/3 is
//! not known, and nothing here depends on it), and `Routed`'s split between the two
//! transports, whose HTTP/1.1 side runs only on blaze-http's driver thread.
//!
//! Everything is in the test heap ([`blaze_own::testing::heap`]). `std` is named by path where
//! a third party forces it: quinn-proto's datagrams ([`Transmit::bytes`]) and clock
//! ([`Wire::epoch`]), rustls's DER ([`Identity`]), and the wall clock rustls checks a
//! certificate and a ticket against (the test is its own entry, so it reads it).

use core::{
    net::{IpAddr, Ipv4Addr, SocketAddr},
    time::Duration,
};

use blaze_http::h3::{
    Endpoint, Event, Identity, Range, ServerConfig, Ticket as Kept, Transmit, Transport, Trust,
    Waited, Wire,
};
use blaze_own::{Alloc, BTreeMap, CollectIn, DropWith, FixedVec, LinearGuard, SharedAlloc, String, Vec, cap, format_in, testing::heap, vec_in};

use crate::{
    bucket::{Asked, Bucket, Cond, Op, Payload, Reply, Ticket},
    http3::{
        H3Bucket, H3BucketOpts, Origin, TICKETS_KEPT, TICKETS_LAYOUT, TICKETS_MAGIC, TicketsRefused,
        decode_tickets, encode_tickets, origin,
    },
    name::ObjectName,
};

const SERVER: SocketAddr = SocketAddr::new(IpAddr::V4(Ipv4Addr::LOCALHOST), 4433);
const CLIENT: SocketAddr = SocketAddr::new(IpAddr::V4(Ipv4Addr::LOCALHOST), 50_000);
const PUBLIC_URL: &str = "https://localhost:4433";
/// One way across the simulated network.
const LATENCY: Duration = Duration::from_millis(10);
/// The most steps of one wait on the simulated wire before the test fails as stuck.
const MOST_STEPS: usize = 100_000;
/// An ask's allowance in these tests: far past what a clean network needs.
const ALLOWED_MS: u64 = 15_000;
/// How long a certificate the test makes is valid: under the 14 days a pinned one may be.
const VALID: Duration = Duration::from_secs(13 * 86_400);

/// The machines' allocator, the bucket's and the simulation's.
fn alloc() -> Alloc<'static> {
    heap().alloc()
}

/// The endpoints' allocator.
fn shared() -> SharedAlloc<'static> {
    heap().shared()
}

/// The wall clock, in Unix seconds: rustls checks a certificate's validity and a ticket's age
/// against it, so the certificate and the tickets file are made against it too.
fn wall_unix_s() -> u64 {
    std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_secs()
}

/// An object's name, as a machine asks it.
fn name(text: &str) -> ObjectName {
    ObjectName::cut(text)
}

/// A DER element.
fn tlv(tag: u8, body: &[u8]) -> Vec<u8, Alloc<'static>> {
    let mut out = Vec::new_in(alloc());
    out.push(tag);
    match body.len() {
        len @ 0..=127 => out.push(u8::try_from(len).unwrap()),
        len @ 128..=255 => out.extend_from_slice(&[0x81, u8::try_from(len).unwrap()]),
        len => {
            out.push(0x82);
            out.extend_from_slice(&u16::try_from(len).unwrap().to_be_bytes());
        }
    }
    out.extend_from_slice(body);
    out
}

fn seq(parts: &[&[u8]]) -> Vec<u8, Alloc<'static>> {
    let mut body = Vec::new_in(alloc());
    for part in parts {
        body.extend_from_slice(part);
    }
    tlv(0x30, &body)
}

/// `unix_s` as an X.509 UTCTime (`YYMMDDHHMMSSZ`), by the civil-from-days rule.
fn utc_time(unix_s: u64) -> Vec<u8, Alloc<'static>> {
    let (days, secs) = (i64::try_from(unix_s / 86_400).unwrap(), unix_s % 86_400);
    let z = days + 719_468;
    let era = z.div_euclid(146_097);
    let doe = z - era * 146_097;
    let yoe = (doe - doe / 1_460 + doe / 36_524 - doe / 146_096) / 365;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let day = doy - (153 * mp + 2) / 5 + 1;
    let month = if mp < 10 { mp + 3 } else { mp - 9 };
    let year = yoe + era * 400 + i64::from(month <= 2);
    let text = format_in!(
        alloc(),
        "{:02}{month:02}{day:02}{:02}{:02}{:02}Z",
        year % 100,
        secs / 3_600,
        secs / 60 % 60,
        secs % 60
    );
    tlv(0x17, text.as_bytes())
}

/// A self-signed ECDSA P-256 certificate for `localhost`, valid from a minute ago for
/// [`VALID`] (rustls checks it against the wall clock), and its SHA-256 to pin. Made with
/// pure-Rust `blaze-pqc` (RFC 6979 deterministic ECDSA P-256), with zero `ring`.
fn identity() -> (Identity, [u8; 32]) {
    let seed = blaze_sha256::digest(b"blaze-remote-http3-test-p256-identity");
    let scalar = blaze_pqc::nist_ecc::p256_scalar_from_random(seed);
    let key = blaze_pqc::nist_ecc::P256SigningKey::from_scalar_be(&scalar).unwrap();
    let pkcs8 = key.to_pkcs8_der();
    let now = wall_unix_s();
    let ecdsa_sha256 = tlv(0x06, &[0x2a, 0x86, 0x48, 0xce, 0x3d, 0x04, 0x03, 0x02]);
    let algorithm = seq(&[&ecdsa_sha256]);
    let common_name = tlv(0x06, &[0x55, 0x04, 0x03]);
    let name = seq(&[&tlv(0x31, &seq(&[&common_name, &tlv(0x0c, b"localhost")]))]);
    let validity = seq(&[&utc_time(now - 60), &utc_time(now - 60 + VALID.as_secs())]);
    let ec_public_key = tlv(0x06, &[0x2a, 0x86, 0x48, 0xce, 0x3d, 0x02, 0x01]);
    let p256 = tlv(0x06, &[0x2a, 0x86, 0x48, 0xce, 0x3d, 0x03, 0x01, 0x07]);
    // A BIT STRING: no unused bits, then the bits.
    let mut point = vec_in![alloc(); 0u8];
    point.extend_from_slice(key.public_key_uncompressed());
    let spki = seq(&[&seq(&[&ec_public_key, &p256]), &tlv(0x03, &point)]);
    let version = tlv(0xa0, &tlv(0x02, &[2]));
    let serial = tlv(0x02, &[1]);
    let tbs = seq(&[&version, &serial, &algorithm, &name, &validity, &name, &spki]);
    let (sig_buf, sig_len) = key.sign_sha256_der(&tbs);
    let mut signature = vec_in![alloc(); 0u8];
    signature.extend_from_slice(&sig_buf[..sig_len]);
    let cert = seq(&[&tbs, &algorithm, &tlv(0x03, &signature)]);
    let pin = blaze_sha256::digest(&cert);
    // Third-party boundary: an `Identity` is rustls's DER, in std vectors.
    let identity = Identity { cert_der: std::vec::Vec::from(cert.as_slice()), key_der: std::vec::Vec::from(pkcs8.as_slice()) };
    (identity, pin)
}

/// Trust in the one certificate whose SHA-256 is `pin`.
fn pinned(pin: [u8; 32]) -> Trust {
    let mut pins = FixedVec::new();
    assert!(pins.push(pin).is_ok(), "one pin fits");
    Trust::Pinned(pins)
}

/// How the simulated server behaves.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Server {
    /// Answers from its objects.
    Serving,
    /// Returns the requested bytes with a different Content-Range.
    RangeField(&'static str),
    /// Takes requests and never answers them.
    Holding,
    /// Is not there: every datagram to it is lost.
    Gone,
}

/// A datagram in flight: when it lands, and its bytes (quinn-proto's std vector, handed on
/// as the core made it, never copied).
type InFlight = (Duration, std::vec::Vec<u8>);

/// The network, the clock, and the server at the other end.
struct Sim {
    /// Third-party boundary: quinn-proto counts from a std `Instant`.
    epoch: std::time::Instant,
    now: Duration,
    server: Endpoint<'static>,
    mode: Server,
    /// By path.
    objects: BTreeMap<String<Alloc<'static>>, Vec<u8, Alloc<'static>>, Alloc<'static>>,
    to_server: Vec<InFlight, Alloc<'static>>,
    to_client: Vec<InFlight, Alloc<'static>>,
    /// Each request the server took: its method, path and whether it came early.
    served: Vec<(String<SharedAlloc<'static>>, String<SharedAlloc<'static>>, bool), Alloc<'static>>,
}

impl Sim {
    fn new(objects: &[(&str, Vec<u8, Alloc<'static>>)]) -> (Sim, [u8; 32]) {
        // The test is its own entry: the one place this epoch is read.
        let epoch = std::time::Instant::now();
        let (identity, pin) = identity();
        let config = ServerConfig { identity, transport: Transport::default(), requests: true };
        let server = Endpoint::new(epoch, Some(config), None, shared()).unwrap();
        let mut by_path = BTreeMap::new_in(alloc());
        for (name, bytes) in objects {
            by_path.insert(format_in!(alloc(), "/{name}"), bytes.clone());
        }
        let sim = Sim {
            epoch,
            now: Duration::ZERO,
            server,
            mode: Server::Serving,
            objects: by_path,
            to_server: Vec::new_in(alloc()),
            to_client: Vec::new_in(alloc()),
            served: Vec::new_in(alloc()),
        };
        (sim, pin)
    }

    /// The server's work at `now`: its clock, its requests answered, its datagrams sent.
    fn serve(&mut self) {
        self.server.advance_clock(self.now);
        while let Some(event) = self.server.next_event() {
            let Event::Request { request, served } = event else { continue };
            self.served.push((served.method.clone(), served.path.clone(), served.early));
            if self.mode == Server::Holding {
                continue;
            }
            let Some(object) = self.objects.get(served.path.as_str()) else {
                self.server.respond(request, 404, &[], &[]).unwrap();
                continue;
            };
            let etag = format_in!(alloc(), "\"v{}\"", object.len());
            let len = format_in!(alloc(), "{}", object.len());
            if served.method == "HEAD" {
                self.server.respond(request, 200, &[("content-length", len.as_str()), ("etag", etag.as_str())], &[]).unwrap();
                continue;
            }
            match served.range.as_deref().map(|it| Range::parse(it).expect("one closed range")) {
                Some(range) => {
                    let end = usize::try_from((range.at + range.len).min(crate::wide(object.len()))).unwrap();
                    let body = &object[usize::try_from(range.at).unwrap()..end];
                    let length = format_in!(alloc(), "{}", body.len());
                    let span = format_in!(alloc(), "bytes {}-{}/{}", range.at, end - 1, object.len());
                    let field = if let Server::RangeField(value) = self.mode { value } else { span.as_str() };
                    let headers = [("content-length", length.as_str()), ("etag", etag.as_str()), ("content-range", field)];
                    self.server.respond(request, 206, &headers, body).unwrap();
                }
                None => {
                    let headers = [("content-length", len.as_str()), ("etag", etag.as_str())];
                    self.server.respond(request, 200, &headers, object).unwrap();
                }
            }
        }
        while let Some(transmit) = self.server.next_transmit() {
            assert_eq!(transmit.to, CLIENT, "the server sends only to its client");
            self.to_client.push((self.now + LATENCY, transmit.bytes));
        }
    }

    /// The datagrams for the client landed by now.
    fn landed(&mut self, received: &mut dyn FnMut(SocketAddr, &[u8])) -> bool {
        let now = self.now;
        let mut any = false;
        self.to_client.retain(|(at, bytes)| {
            if *at > now {
                return true;
            }
            received(SERVER, bytes);
            any = true;
            false
        });
        any
    }
}

impl Wire for Sim {
    fn epoch(&self) -> std::time::Instant {
        self.epoch
    }

    fn now(&mut self) -> Duration {
        self.now
    }

    fn send(&mut self, transmit: Transmit) {
        assert_eq!(transmit.to, SERVER, "the bucket sends only to its origin");
        if self.mode != Server::Gone {
            self.to_server.push((self.now + LATENCY, transmit.bytes));
        }
    }

    fn wait(&mut self, until: Duration, received: &mut dyn FnMut(SocketAddr, &[u8])) -> Waited {
        for _ in 0..MOST_STEPS {
            self.serve();
            if self.landed(received) {
                return Waited::Received;
            }
            let next = [
                self.to_server.iter().map(|it| it.0).min(),
                self.to_client.iter().map(|it| it.0).min(),
                self.server.next_deadline(),
            ]
            .into_iter()
            .flatten()
            .min();
            let Some(next) = next.filter(|it| *it <= until) else {
                self.now = self.now.max(until);
                self.serve();
                return if self.landed(received) { Waited::Received } else { Waited::Deadline };
            };
            self.now = self.now.max(next);
            self.server.advance_clock(self.now);
            // Each datagram due goes to the server as it is taken off the wire, in order.
            let (now, server) = (self.now, &mut self.server);
            self.to_server.retain(|(at, bytes)| {
                if *at > now {
                    return true;
                }
                server.received(CLIENT, bytes);
                false
            });
        }
        panic!("the simulated wire took {MOST_STEPS} steps in one wait by {:?}", self.now);
    }
}

fn bucket(sim: Sim, pin: [u8; 32], kept: &[Kept<'static>]) -> H3Bucket<'static, 'static, Sim> {
    H3Bucket::new(H3BucketOpts {
        wire: sim,
        public_url: PUBLIC_URL,
        peer: SERVER,
        trust: pinned(pin),
        kept,
        shared: shared(),
        alloc: alloc(),
    })
    .unwrap()
}

/// Sends `ops` and waits for every answer, by ticket.
fn ask_all(
    bucket: &mut H3Bucket<'static, 'static, Sim>,
    ops: impl IntoIterator<Item = Op<'static>>,
    allowed_ms: u64,
) -> BTreeMap<Ticket, Reply<'static>, Alloc<'static>> {
    let now = bucket.now_ms();
    let mut asked = crate::bucket::Asks::new(alloc());
    for (i, op) in ops.into_iter().enumerate() {
        asked.push(Asked { ticket: Ticket(crate::wide(i)), op, deadline_ms: now + allowed_ms });
    }
    let count = asked.len();
    bucket.send(asked);
    let mut out = BTreeMap::new_in(alloc());
    while bucket.in_flight() > 0 {
        out.extend(bucket.wait());
    }
    assert_eq!(out.len(), count, "each ask answered once");
    out
}

fn objects() -> [(&'static str, Vec<u8, Alloc<'static>>); 2] {
    let segment = (0..100_000u32).map(|it| u8::try_from(it * 31 % 251).unwrap()).collect_in(alloc());
    [("public/t/tc/segments/aa", segment), ("public/t/tc/roots/main", Vec::from_slice_in(b"root", alloc()))]
}

/// What a read answered with `bytes` and `etag` is, in the test heap.
fn got(bytes: &[u8], etag: &str) -> Reply<'static> {
    Reply::Got { bytes: Payload::from_slice(bytes, alloc()).unwrap(), etag: String::from_str_in(etag, alloc()) }
}

#[test]
fn reads_over_http3_are_answered_as_over_http1() {
    let objects = objects();
    let (sim, pin) = Sim::new(&objects);
    let mut bucket = bucket(sim, pin, &[]);
    let segment = &objects[0].1;
    let replies = ask_all(
        &mut bucket,
        [
            Op::Get { name: name(objects[0].0), range: Some((1_000, 70_000)), most: 1 << 20 },
            Op::Get { name: name(objects[0].0), range: None, most: 1 << 20 },
            Op::Head { name: name(objects[1].0) },
            Op::Get { name: name("public/t/tc/segments/missing"), range: None, most: 1 << 20 },
        ],
        ALLOWED_MS,
    );
    let etag = format_in!(alloc(), "\"v{}\"", segment.len());
    assert_eq!(replies[&Ticket(0)], got(&segment[1_000..71_000], &etag));
    assert_eq!(replies[&Ticket(1)], got(segment, &etag));
    assert_eq!(replies[&Ticket(2)], Reply::Exists { len: 4 });
    assert_eq!(replies[&Ticket(3)], Reply::Missing);
    let counts = bucket.counts();
    assert_eq!((counts.requests, counts.received), (4, 70_000 + crate::wide(segment.len())));
}

#[test]
fn http3_refuses_shifted_and_combined_ranges_even_when_the_body_length_matches() {
    let objects = objects();
    let (sim, pin) = Sim::new(&objects);
    let mut bucket = bucket(sim, pin, &[]);
    for field in ["bytes 1-3/4", "bytes 0-2/4, bytes 1-3/4"] {
        bucket.wire().mode = Server::RangeField(field);
        let read = Op::Get { name: name(objects[1].0), range: Some((0, 3)), most: 3 };
        let replies = ask_all(&mut bucket, [read], ALLOWED_MS);
        assert!(matches!(&replies[&Ticket(0)], Reply::Failed { .. }), "{field}");
    }
}

#[test]
fn a_body_past_what_was_asked_is_a_failure_naming_the_object() {
    let objects = objects();
    let (sim, pin) = Sim::new(&objects);
    let mut bucket = bucket(sim, pin, &[]);
    let object = objects[1].0;
    let replies = ask_all(
        &mut bucket,
        [
            Op::Get { name: name(object), range: None, most: 3 },
            Op::Get { name: name(objects[0].0), range: None, most: 100_000 },
        ],
        ALLOWED_MS,
    );
    assert_eq!(replies[&Ticket(1)], got(&objects[0].1, "\"v100000\""));
    let Reply::Failed { why } = &replies[&Ticket(0)] else { panic!("{replies:?}") };
    assert!(why.contains(object), "{why}");
}

#[test]
fn a_second_process_reads_in_0rtt_with_the_tickets_the_first_kept() {
    let objects = objects();
    let (sim, pin) = Sim::new(&objects);
    let mut first = bucket(sim, pin, &[]);
    ask_all(&mut first, [Op::Head { name: name(objects[1].0) }], ALLOWED_MS);
    let tickets = first.take_tickets();
    assert!(!tickets.is_empty(), "the server sent a ticket");
    let scratch = alloc();
    let mut file = LinearGuard::new(cap::Vec::new(), |v| v.drop_with(scratch));
    encode_tickets(&tickets, &mut file, scratch).unwrap();
    let kept = decode_tickets(file.as_slice(), wall_unix_s(), shared()).unwrap();
    assert_eq!(kept.as_slice(), tickets.as_slice(), "the tickets file round-trips");

    let mut sim = first.into_wire();
    sim.served.clear();
    let mut second = bucket(sim, pin, &kept);
    let range = Some((0, 4));
    let replies = ask_all(&mut second, [Op::Get { name: name(objects[1].0), range, most: 4 }], ALLOWED_MS);
    assert_eq!(replies[&Ticket(0)], got(b"root", "\"v4\""));
    let served = &second.wire().served;
    assert_eq!(served.len(), 1, "{served:?}");
    assert!(served[0].2, "the resumed read came as early data: {served:?}");
}

#[test]
fn a_read_not_answered_by_its_deadline_is_timed_out() {
    let objects = objects();
    let (mut sim, pin) = Sim::new(&objects);
    sim.mode = Server::Holding;
    let mut bucket = bucket(sim, pin, &[]);
    let allowed_ms = 500;
    let replies = ask_all(&mut bucket, [Op::Head { name: name(objects[1].0) }], allowed_ms);
    assert_eq!(replies[&Ticket(0)], Reply::TimedOut);
    let now = bucket.wire().now;
    assert!(now >= Duration::from_millis(allowed_ms), "answered at {now:?}, before its deadline");
}

#[test]
fn a_host_that_does_not_answer_over_udp_fails_naming_the_host_how_and_the_setting() {
    let objects = objects();
    let (mut sim, pin) = Sim::new(&objects);
    sim.mode = Server::Gone;
    let mut bucket = bucket(sim, pin, &[]);
    let object = objects[1].0;
    // Past the QUIC idle timeout, so the handshake's failure answers it, not its deadline.
    let replies = ask_all(&mut bucket, [Op::Head { name: name(object) }], 60_000);
    let Reply::Failed { why } = &replies[&Ticket(0)] else { panic!("{replies:?}") };
    for part in [object, "localhost", "handshake timed out", "bucket.transport (BLAZE_CACHE_TRANSPORT)", "\"h1\""] {
        assert!(why.contains(part), "{part:?} not in {why}");
    }
}

#[test]
fn a_signed_request_is_never_sent_over_http3() {
    let objects = objects();
    let (sim, pin) = Sim::new(&objects);
    let mut bucket = bucket(sim, pin, &[]);
    let put = Op::Put { name: name("public/t/tc/roots/main"), bytes: Payload::from_slice(b"x", alloc()).unwrap(), cond: Cond::Any };
    let private = Op::Get { name: name("0123456789abcdef/t/tc/roots/main"), range: None, most: 10 };
    let replies = ask_all(&mut bucket, [put, private], ALLOWED_MS);
    for reply in replies.values() {
        let Reply::Failed { why } = reply else { panic!("{replies:?}") };
        assert!(why.contains("HTTP/1.1"), "{why}");
    }
    assert!(bucket.wire().served.is_empty(), "nothing reached the server");
}

/// Invariant: a tickets file decodes to the tickets encoded, at most [`TICKETS_KEPT`] of
/// them, without those past their age; a file of another layout, cut short, or with bytes
/// past its last ticket is refused, saying so and naming the file.
#[test]
fn the_tickets_file_round_trips_and_refuses_what_it_is_not() {
    let ticket = |i: u64, lifetime_s: u32| Kept {
        server_name: String::from_str_in("localhost", shared()),
        issued_unix_s: 1_000 + i,
        lifetime_s,
        bytes: Vec::from_elem_in(u8::try_from(i).unwrap(), 40, shared()),
    };
    let tickets: [Kept<'static>; TICKETS_KEPT + 2] = core::array::from_fn(|i| ticket(crate::wide(i), 3_600));
    let scratch = alloc();
    let mut file = LinearGuard::new(cap::Vec::new(), |v| v.drop_with(scratch));
    encode_tickets(&tickets, &mut file, scratch).unwrap();
    assert!(decode_tickets(file.as_slice(), 1_000, shared()).unwrap().is_empty(), "future tickets");
    let now = 1_000 + crate::wide(tickets.len());
    let kept = decode_tickets(file.as_slice(), now, shared()).unwrap();
    assert_eq!(kept.as_slice(), &tickets[2..], "the newest are kept");
    let past = decode_tickets(file.as_slice(), now + 3_600, shared()).unwrap();
    assert!(past.is_empty(), "all are past their lifetime");

    file.as_mut_slice()[TICKETS_MAGIC.len()] = TICKETS_LAYOUT + 1;
    let why = decode_tickets(file.as_slice(), 1_000, shared()).unwrap_err();
    file.as_mut_slice()[TICKETS_MAGIC.len()] = TICKETS_LAYOUT;
    assert_eq!(why, TicketsRefused::Layout { layout: TICKETS_LAYOUT + 1 });
    let said = format_in!(alloc(), "{why}");
    let layout = format_in!(alloc(), "layout {}", TICKETS_LAYOUT + 1);
    assert!(said.contains("remote-tickets.bin") && said.contains(layout.as_str()), "{said}");
    let cut = decode_tickets(&file.as_slice()[..file.len() - 1], 1_000, shared()).unwrap_err();
    assert_eq!(cut, TicketsRefused::Cut { ticket: TICKETS_KEPT - 1 });
    assert!(format_in!(alloc(), "{cut}").contains("cut short"));
    with alloc = scratch { file.push(0) };
    let trailing = decode_tickets(file.as_slice(), 1_000, shared()).unwrap_err();
    assert_eq!(trailing, TicketsRefused::Trailing { bytes: 1 });
    assert!(format_in!(alloc(), "{trailing}").contains("past its last ticket"));
    assert_eq!(decode_tickets(b"not a tickets file", 1_000, shared()).unwrap_err(), TicketsRefused::NotATicketsFile);
}

#[test]
fn the_origin_of_a_public_address() {
    assert_eq!(origin("https://cache.example").unwrap(), Origin { host: "cache.example", authority: "cache.example", port: 443 });
    assert_eq!(origin("https://localhost:4433/").unwrap(), Origin { host: "localhost", authority: "localhost:4433", port: 4433 });
    assert_eq!(origin("https://[::1]:8443").unwrap(), Origin { host: "::1", authority: "[::1]:8443", port: 8443 });
    for refused in ["http://cache.example", "https://", "https://a/b", "https://u@a", "https://a:x", "https://[::1", "https://a:0", "https://x\r\nfoo", "https://a\\b"] {
        assert!(origin(refused).is_err(), "{refused}");
    }
}

#[test]
fn invalid_reads_never_reach_the_wire() {
    let objects = objects();
    let (sim, pin) = Sim::new(&objects);
    let mut bucket = bucket(sim, pin, &[]);
    let reads = [
        Op::Get { name: name(objects[0].0), range: Some((u64::MAX, 1)), most: 1 },
        Op::Get { name: name(objects[0].0), range: Some((0, 0)), most: 1 },
        Op::Head { name: name("public/../other") }
    ];
    let replies = ask_all(&mut bucket, reads, ALLOWED_MS);
    assert!(replies.values().all(|r| matches!(r, Reply::Failed { .. })));
    assert!(bucket.wire().served.is_empty());
}

#[test]
fn ambiguous_response_headers_are_refused() {
    use crate::http::{Want, reply};
    assert!(crate::http::valid_range(Some((4, 3)), Some("bytes 4-6/7"), 3));
    for field in [None, Some("bytes 3-5/7"), Some("bytes 4-6/6"), Some("bytes 4-7/9")] {
        assert!(!crate::http::valid_range(Some((4, 3)), field, 3));
    }
    for headers in [
        [("ETag", "\"ok\""), ("etag", "\"other\"")],
        [("ETag", "\"bad\"\r\nX: 1"), ("Content-Length", "0")],
        [("Content-Length", "0"), ("content-length", "1")],
    ] {
        let got = reply("public/x", Want::Get { ranged: false }, 200, &headers, Payload::new(alloc()), alloc()).unwrap();
        assert!(matches!(got, Reply::Failed { .. }));
    }
}
