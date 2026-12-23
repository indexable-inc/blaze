//! [`Loop`] under blaze-core's deterministic simulation: a scripted HTTP/1.1 server on the
//! same [`Sim`] (its own tags, past the loop's), simulated TCP between them, a name from the
//! simulation's table, completions delayed and shuffled by the seed, and with faults on, failed
//! listens, connects, resolves, sends and receives. The TLS stack test alone runs on a real
//! driver thread with the system clock and entropy, still without opening a socket.
//!
//! Everything the tests keep is blaze-own's, in the test heap
//! (`blaze_own::testing::heap().shared()`, the clients' allocator too). `std` is named by path
//! only where another crate's type forces it: blaze-core's effect and completion vectors (and
//! the bytes an [`Effect::Send`] carries), and blaze-sim's [`Broke`], whose reason is a `std`
//! string.

use core::{
    net::{IpAddr, Ipv4Addr, SocketAddr},
    sync::atomic::AtomicU64,
    time::Duration,
};

use blaze_core::{
    Address, Completion as Finished, Conn, Done, Driver, Effect, Tag, Waker,
    chan::{self, Receiver, TryRecvError},
    dgram::{Batch, Ecn},
    // The server is locked: a simulated process's step is `Send` (`Sim::other_process`).
    lock::Lock,
    sim::{Faults, Sim},
    wait::Deadline,
};
use blaze_own::{
    Alloc, Arc, BTreeMap, DropWith, SharedAlloc, String, VecDeque, cap::Vec, replace_linear, testing::heap, text::format,
};
use blaze_sim::{Broke, Config as SimConfig, Tape};

use super::{
    Answer, Asker, FetchEvent, Fetched, IN_FLIGHT_MOST, Inbox, Loop, Message, NEXT_EVENT, PeerDriver, PeerState, Plant,
    ProbeStopped, Shared, SpawnError, TAG_UDP_RECV, Told, UDP_BASE, UdpBindWhy, UdpOut, UdpState, serve,
};
use crate::{Client, Config, Event, Kind, NetDone, Request, RequestId, Step, client::ConfigOpts, mailbox::Unanswered, must_ok, must_some};

/// Every request's timeout: the client's deadline for an answer that does not come.
const TIMEOUT: Duration = Duration::from_secs(5);
/// What a request may take past [`TIMEOUT`] on the virtual clock: the simulation's latency on
/// each of its few effects, far under this.
const SLACK: Duration = Duration::from_secs(1);
/// The most turns one run takes: far more than the requests need, so a run that is not done
/// by then is one whose requests did not end (a deadline never reached).
const TURNS_MOST: usize = 20_000;
/// The server's tags: past every tag of the loop's (`0..TAGS`).
const SERVER: u64 = 1 << 50;
/// Seeds each property runs under.
const SEEDS: u64 = 48;

/// A text in the test heap.
type Text = String<SharedAlloc<'static>>;

/// The test heap, as everything here allocates.
fn a() -> SharedAlloc<'static> {
    heap().shared()
}

fn at() -> SocketAddr {
    SocketAddr::from((Ipv4Addr::LOCALHOST, 8080))
}

fn client() -> Client<'static> {
    let tls = must_ok(crate::roots::with_roots(crate::roots::empty_roots()), "configure test TLS");
    Client::new(Config::new(ConfigOpts { tls, user_agent: "blaze-test", timeout: TIMEOUT, alloc: a() }))
}

/// Exercise TLS construction on the driver's stack, independent of the test harness's stack.
#[test]
fn https_client_hello_fits_driver_stack() {
    let driver = crate::driver_thread("blaze-http h1")
        .spawn(|| {
            let mut client = client();
            must_ok(client.request(RequestId(1), Request::get("https://example.test/", a())), "queue HTTPS request");
            let Some(crate::Io::Connect { conn, port: 443, .. }) = client.next_io() else {
                panic!("expected an HTTPS connection");
            };
            client.complete(crate::Completion::Connected { conn });
            let Some(crate::Io::Send { conn: on, bytes }) = client.next_io() else {
                panic!("expected a TLS ClientHello");
            };
            assert_eq!(on, conn);
            assert_eq!(bytes.as_slice().first(), Some(&0x16), "TLS handshake record");
            assert_eq!(bytes.as_slice().get(5), Some(&1), "ClientHello after the five-byte record header");
        });
    let thread = must_ok(driver, "start the HTTP driver thread");
    must_ok(thread.join(), "construct and send the ClientHello");
}

/// What `it` displays as, in the test heap: a reason is matched by its words whether the
/// client carries it as text or typed.
fn said(it: impl core::fmt::Display) -> Text {
    format(a(), core::format_args!("{it}"))
}

/// What `serve` and its handles share, its inbox waking `waker`.
fn shared(waker: Waker) -> Arc<Shared, SharedAlloc<'static>> {
    Arc::new_in(Shared { inbox: Inbox::new(waker), retries: AtomicU64::new(0) }, a())
}

/// The body the scripted server answers a path of `len` with.
fn body_of(len: usize) -> Vec<u8> using alloc: Alloc<'_> {
    let mut body = Vec::with_capacity(len);
    for i in 0..len {
        let [low, ..] = (i.wrapping_mul(31) ^ len).to_le_bytes();
        body.push(low);
    }
    body
}

/// What one of the server's effects was.
enum Did {
    Listen,
    Recv(Conn),
    Send(Conn),
    Hangup,
}

/// One connection the server accepted.
struct Peer {
    asked: Vec<u8>,
    sending: bool,
    /// Each a `std` vector: what `Effect::Send` carries.
    queue: VecDeque<std::vec::Vec<u8>, SharedAlloc<'static>>,
    /// Hang up once the queue is sent: a `/cut/` answer is on it.
    hang: bool,
}

impl Drop for Peer {
    #[blaze::consumes]
    fn drop(&mut self) {
        replace_linear(&mut self.asked, Vec::new()).drop_with(a().local());
    }
}

impl Peer {
    fn new() -> Peer {
        Peer { asked: Vec::new(), sending: false, queue: VecDeque::new_in(a()), hang: false }
    }
}

/// The scripted server: `/n/<len>/<i>` is answered with a body of `len` bytes drawn from the
/// path, kept alive; `/cut/<len>/<i>` with the same head and only the first half of that body,
/// then the connection is hung up; `/silent/<i>` is never answered.
struct Server {
    next: u64,
    tags: BTreeMap<u64, Did, SharedAlloc<'static>>,
    peers: BTreeMap<Conn, Peer, SharedAlloc<'static>>,
    /// Each path answered, with the body sent for it.
    sent: BTreeMap<Text, Vec<u8>, SharedAlloc<'static>>,
}

impl Drop for Server {
    fn drop(&mut self) {
        while let Some((_, body)) = self.sent.pop_first() {
            body.drop_with(a().local());
        }
    }
}

impl Server {
    fn new() -> Server {
        Server { next: 0, tags: BTreeMap::new_in(a()), peers: BTreeMap::new_in(a()), sent: BTreeMap::new_in(a()) }
    }

    fn tag(&mut self, did: Did) -> Tag {
        let tag = SERVER + self.next;
        self.next += 1;
        self.tags.insert(tag, did);
        Tag(tag)
    }

    fn listen(&mut self, effects: &mut std::vec::Vec<Effect>) {
        let tag = self.tag(Did::Listen);
        effects.push(Effect::Listen { at: Address::Tcp(at()), options: blaze_core::sockopt::Tcp::DEFAULT, tag });
    }

    fn recv(&mut self, conn: Conn, effects: &mut std::vec::Vec<Effect>) {
        let tag = self.tag(Did::Recv(conn));
        effects.push(Effect::Recv { conn, most: 1 << 16, into: std::vec::Vec::new(), tag });
    }

    fn pump(&mut self, conn: Conn, effects: &mut std::vec::Vec<Effect>) {
        let Some(peer) = self.peers.get_mut(&conn) else { return };
        if peer.sending {
            return;
        }
        let Some(bytes) = peer.queue.pop_front() else { return };
        peer.sending = true;
        let tag = self.tag(Did::Send(conn));
        effects.push(Effect::Send { conn, bytes, tag });
    }

    /// The bytes that answer `path`, and whether the connection is hung up after them.
    fn answer(&mut self, path: &str) -> Option<(std::vec::Vec<u8>, bool)> {
        let mut parts = path.trim_start_matches('/').split('/');
        let cut = match parts.next()? {
            "n" => false,
            "cut" => true,
            _ => return None,
        };
        let len: usize = parts.next()?.parse().ok()?;
        with alloc = a().local() {
            let mut sent = body_of(len);
            if cut {
                sent.truncate(len / 2);
            }
            let head = format(a(), core::format_args!("HTTP/1.1 200 OK\r\nContent-Length: {len}\r\n\r\n"));
            let mut bytes = std::vec::Vec::new();
            bytes.extend_from_slice(head.as_bytes());
            bytes.extend_from_slice(&sent);
            if let Some(previous) = self.sent.insert(String::from_str_in(path, a()), sent) {
                previous.drop_with(a().local());
            }
            Some((bytes, cut))
        }
    }

    fn complete(&mut self, completion: Finished, effects: &mut std::vec::Vec<Effect>) {
        let Some(did) = self.tags.remove(&completion.tag.0) else { panic!("the server's {:?} was never asked", completion.tag) };
        match (did, crate::NetDone::classify(completion.done)) {
            (Did::Listen, NetDone::Accepted(conn)) => {
                // The listen stays in flight: its tag is kept for the next.
                self.tags.insert(completion.tag.0, Did::Listen);
                self.peers.insert(conn, Peer::new());
                self.recv(conn, effects);
            }
            (Did::Recv(conn), NetDone::Read(bytes)) if bytes.is_empty() => {
                self.peers.remove(&conn);
                let tag = self.tag(Did::Hangup);
                effects.push(Effect::Hangup { conn, tag });
            }
            (Did::Recv(conn), NetDone::Read(bytes)) => with alloc = a().local() {
                let mut answers = Vec::new();
                if let Some(peer) = self.peers.get_mut(&conn) {
                    peer.asked.extend_from_slice(&bytes);
                    while let Some(end) = peer.asked.windows(4).position(|it| it == b"\r\n\r\n") {
                        let consumed = end + 4;
                        let head = must_some(peer.asked.get(..consumed), "complete request header");
                        let line = core::str::from_utf8(head).unwrap_or("");
                        answers.push(String::from_str_in(line.split(' ').nth(1).unwrap_or(""), a()));
                        peer.asked.copy_within(consumed.., 0);
                        peer.asked.truncate(peer.asked.len() - consumed);
                    }
                }
                for path in answers.iter() {
                    if let Some((bytes, cut)) = self.answer(path) {
                        if let Some(peer) = self.peers.get_mut(&conn) {
                            peer.queue.push_back(bytes);
                            peer.hang |= cut;
                        }
                    }
                }
                self.pump(conn, effects);
                self.recv(conn, effects);
            },
            (Did::Send(conn), NetDone::Sent(_)) => {
                let hang = match self.peers.get_mut(&conn) {
                    Some(peer) => {
                        peer.sending = false;
                        peer.hang && peer.queue.is_empty()
                    }
                    None => false,
                };
                if hang {
                    // The peer closes mid-response: its client reads the end of the stream
                    // before the body its head promised.
                    self.peers.remove(&conn);
                    let tag = self.tag(Did::Hangup);
                    effects.push(Effect::Hangup { conn, tag });
                } else {
                    self.pump(conn, effects);
                }
            }
            // A fault the seed drew: the server lets go of the connection, and its client's
            // request ends by its deadline.
            (Did::Recv(conn) | Did::Send(conn), NetDone::Broken(_) | NetDone::Failed(_)) => {
                self.peers.remove(&conn);
            }
            (Did::Listen, NetDone::Failed(_)) => {}
            (
                did @ (Did::Listen | Did::Recv(_) | Did::Send(_) | Did::Hangup),
                done @ (NetDone::Read(_) | NetDone::Accepted(_) | NetDone::Connected(_) | NetDone::Sent(_)
                    | NetDone::Broken(_) | NetDone::HungUp | NetDone::Resolved(_) | NetDone::Unresolved(_)
                    | NetDone::Bound { .. } | NetDone::Datagrams(_) | NetDone::SentDatagrams(_)
                    | NetDone::DatagramsFailed { .. } | NetDone::Other(_) | NetDone::Fired
                    | NetDone::Failed(_)),
            ) => {
                if !matches!(did, Did::Hangup) {
                    panic!("the server's effect completed with {done:?}");
                }
            }
        }
    }
}

/// What one request told.
#[derive(Debug)]
struct Seen {
    status: Option<u16>,
    body: Vec<u8>,
    /// How many times it ended (`Done`, `Failed`, `TimedOut`).
    ends: u32,
    done: bool,
    ended_at: Option<Duration>,
    /// Something it told after it ended.
    after_end: bool,
}

impl Drop for Seen {
    #[blaze::consumes]
    fn drop(&mut self) {
        replace_linear(&mut self.body, Vec::new()).drop_with(a().local());
    }
}

impl Seen {
    fn new() -> Seen {
        Seen { status: None, body: Vec::new(), ends: 0, done: false, ended_at: None, after_end: false }
    }
}

/// The requests one run asks: paths of the scripted server, by origin.
fn requests() -> Vec<(Text, Text)> using alloc: Alloc<'_> {
    let mut asked = Vec::new();
    for (i, len) in [0usize, 10, 70_000, 200_000].into_iter().enumerate() {
        asked.push((
            format(a(), core::format_args!("http://127.0.0.1:8080/n/{len}/{i}")),
            format(a(), core::format_args!("/n/{len}/{i}")),
        ));
    }
    asked.push((String::from_str_in("http://origin.test:8080/n/5/4", a()), String::from_str_in("/n/5/4", a())));
    asked.push((String::from_str_in("http://127.0.0.1:8080/silent/5", a()), String::from_str_in("/silent/5", a())));
    asked
}

/// One run under `seed`: the requests asked at once, driven to their ends, then the oracle.
fn run(seed: u64, faults: Faults, plant: Plant) -> Result<(), Text> using alloc: Alloc<'_> {
    let faulty = faults.fail_one_in != 0;
    let mut sim = Sim::new(seed, faults);
    sim.name("origin.test", &[IpAddr::V4(Ipv4Addr::LOCALHOST)]);
    let mut core = Loop::new(client(), 0, IN_FLIGHT_MOST);
    core.plant(plant);
    let mut server = Server::new();
    let mut effects = std::vec::Vec::new();
    server.listen(&mut effects);
    sim.submit(&mut effects);
    let asked = requests();
    for (i, (url, _)) in (0u64..).zip(asked.iter()) {
        core.ask(RequestId(i), Request::get(url, a()), None);
    }
    let mut seen: BTreeMap<RequestId, Seen, SharedAlloc<'static>> = BTreeMap::new_in(a());
    let mut done = std::vec::Vec::new();
    for _ in 0..TURNS_MOST {
        core.step(sim.now(), &mut effects);
        while let Some(told) = core.next_told() {
            let (id, ends) = match &told {
                Told::Event(event) => (event.request(), event.ends()),
                Told::TimedOut(id) => (*id, true),
                Told::Woke(key) => return Err(format(a(), core::format_args!("woke sleep {key}, which no one asked"))),
            };
            let it = seen.entry(id).or_insert_with(Seen::new);
            if it.ends > 0 {
                it.after_end = true;
            }
            match told {
                Told::Event(Event::Head { status, .. }) => it.status = Some(status),
                Told::Event(Event::Body { bytes, .. }) => {
                    with alloc = a().local() { it.body.extend_from_slice(&bytes) };
                    core.consumed(id, bytes.len());
                }
                Told::Event(Event::Done { .. }) => it.done = true,
                Told::Event(Event::Failed { .. }) | Told::TimedOut(_) | Told::Woke(_) => {}
            }
            if ends {
                it.ends += 1;
                it.ended_at = Some(sim.now());
            }
        }
        if core.requests() == 0 && seen.len() == asked.len() {
            break;
        }
        sim.submit(&mut effects);
        sim.poll(&mut done, core.deadline());
        for completion in done.drain(..) {
            if core.owns(completion.tag) {
                core.complete(completion);
            } else {
                server.complete(completion, &mut effects);
            }
        }
    }
    for (i, (url, path)) in (0u64..).zip(asked.iter()) {
        let id = RequestId(i);
        let Some(it) = seen.get(&id) else { return Err(format(a(), core::format_args!("seed {seed}: {url} told nothing"))) };
        if it.ends != 1 || it.after_end {
            return Err(format(a(), core::format_args!(
                "seed {seed}: {url} ended {} times (told after its end: {})", it.ends, it.after_end
            )));
        }
        let ended = it.ended_at.unwrap_or(Duration::MAX);
        if ended > TIMEOUT + SLACK {
            return Err(format(a(), core::format_args!("seed {seed}: {url} ended at {ended:?}, past its deadline")));
        }
        let silent = path.starts_with("/silent");
        let sent = server.sent.get(path.as_str());
        match (silent, it.done) {
            (true, true) => return Err(format(a(), core::format_args!("seed {seed}: {url} is never answered, and was done"))),
            (true, false) => {}
            (false, true) if it.status == Some(200) && sent == Some(&it.body) => {}
            (false, true) => {
                return Err(format(a(), core::format_args!(
                    "seed {seed}: {url} was done with {:?} and {} bytes; the server sent {:?} bytes",
                    it.status,
                    it.body.len(),
                    sent.map(|it| it.len())
                )));
            }
            (false, false) if faulty => {}
            (false, false) => {
                return Err(format(a(), core::format_args!(
                    "seed {seed}: {url} failed with no fault drawn; the server sent {:?} bytes",
                    sent.map(|it| it.len())
                )));
            }
        }
    }
    Ok(())
}

fn faults(fail_one_in: u32) -> Faults {
    Faults { fail_one_in, max_latency: Duration::from_millis(2), ..Faults::default() }
}

/// The invariant: every request ends in exactly one outcome, within its deadline on the
/// virtual clock; one the server answered and that is done delivers exactly the bytes the
/// server sent; with no fault drawn, every answered request is done and the one never
/// answered fails by its timeout.
#[test]
fn every_request_ends_once_by_its_deadline_with_the_servers_bytes() {
    for seed in 0..SEEDS {
        must_ok(with alloc = a().local() { run(seed, faults(0), Plant::None) }, "run without faults");
        must_ok(with alloc = a().local() { run(seed, faults(16), Plant::None) }, "run with faults");
    }
}

/// Control: a receive's completion dropped leaves its request waiting for bytes that came;
/// the oracle sees it fail (or end short) where it should be done.
#[test]
fn the_oracle_catches_a_dropped_completion() {
    let caught = (0..SEEDS).filter(|seed| {
        with alloc = a().local() { run(*seed, faults(0), Plant::DropCompletion { nth: 1 + seed % 3 }).is_err() }
    }).count();
    assert!(caught > 0, "a dropped receive completion went unseen under {SEEDS} seeds");
}

/// Control: with the deadline never armed, the silent request never ends (the simulation's
/// clock reaches no deadline it was not given), and the oracle says so.
#[test]
fn the_oracle_catches_a_deadline_never_armed() {
    let caught = (0..SEEDS).filter(|seed| {
        with alloc = a().local() { run(*seed, faults(0), Plant::NoDeadline).is_err() }
    }).count();
    assert_eq!(u64::try_from(caught), Ok(SEEDS), "a deadline never armed went unseen");
}

/// The invariant: a request is timed from the step that starts it, wherever the client's clock
/// stood when it was asked. Here the driver's clock moves past a whole timeout with no step of
/// the loop's (as `serve`'s thread waits to a deadline, then reads its inbox), then a request
/// is asked of a port nothing listens on: it ends at once in the refused connect, naming the
/// address, the port and the step, and never in a timeout spent before it began.
///
/// This is the registry client's test on Linux (`requests_reuse_a_pooled_connection_and_a_
/// refused_one_says_where`), which failed with "no answer ... in 10s" when the driver's thread
/// slept to its old deadline: `Loop::ask` started the request on the client's clock as the last
/// step left it, so it was late by the whole wait. The control is the same run with the start
/// moved back into `Loop::ask`: the request then ends in `Kind::NoAnswer` at its first step.
#[test]
fn a_request_asked_after_a_long_wait_is_timed_from_its_start() {
    let refused = SocketAddr::from((Ipv4Addr::LOCALHOST, 9));
    let url = format(a(), core::format_args!("http://{refused}/a"));
    let refused_said = said(refused);
    for seed in 0..SEEDS {
        let mut sim = Sim::new(seed, faults(0));
        let mut core = Loop::new(client(), 0, IN_FLIGHT_MOST);
        let mut effects = std::vec::Vec::new();
        core.step(sim.now(), &mut effects);
        assert!(effects.is_empty(), "seed {seed}: an idle loop asked {effects:?}");
        // The driver's wait, on a timer of the test's own: past the client's whole timeout.
        let waited = TIMEOUT + SLACK;
        let mut waiting = std::vec::Vec::new();
        waiting.push(Effect::Timer { after: waited, tag: Tag(SERVER) });
        sim.submit(&mut waiting);
        let mut done = std::vec::Vec::new();
        sim.poll(&mut done, Deadline::NEVER);
        assert!(
            matches!(&done[..], [Finished { tag: Tag(SERVER), done: Done::Fired }]),
            "seed {seed}: the wait ended with {done:?}"
        );
        done.clear();
        let asked_at = sim.now();
        assert!(asked_at >= waited, "seed {seed}: the wait ended at {asked_at:?}");
        // Asked before the loop's next step, as a driver thread reads its inbox.
        core.ask(RequestId(0), Request::get(&url, a()), None);
        with alloc = a().local() {
            let mut told = Vec::new();
            for _ in 0..TURNS_MOST {
                core.step(sim.now(), &mut effects);
                while let Some(it) = core.next_told() {
                    told.push((sim.now(), it));
                }
                if core.requests() == 0 {
                    break;
                }
                sim.submit(&mut effects);
                sim.poll(&mut done, core.deadline());
                for completion in done.drain(..) {
                    assert!(core.owns(completion.tag), "seed {seed}: {completion:?} is no effect of the loop's");
                    core.complete(completion);
                }
            }
            let [(when, Told::Event(Event::Failed { request: RequestId(0), error }))] = &told[..] else {
                panic!("seed {seed}: the request told {told:?}, not one failure");
            };
            assert!(
                matches!(
                    &error.kind,
                    Kind::Io { step: Step::Connect, host, port: 9, why }
                        if host.as_str() == "127.0.0.1" && said(why).contains("refused") && said(why).contains(refused_said.as_str())
                ),
                "seed {seed}: the request failed with {error:?}, not the refused connect"
            );
            assert!(*when < asked_at + SLACK, "seed {seed}: the refusal came at {when:?}, asked at {asked_at:?}");
        }
    }
}

#[test]
fn denied_request_index_rolls_back_queued_entry() {
    use blaze_own::{Erased, testing::FailAt};

    let grant = Erased::new(FailAt::never(a()));
    let tls = must_ok(crate::roots::with_roots(crate::roots::empty_roots()), "configure test TLS");
    let config = Config::new(ConfigOpts {
        tls, user_agent: "blaze-test", timeout: TIMEOUT, alloc: grant.shared(),
    });
    let mut core = Loop::new(Client::new(config), 0, 1);
    // Make the ID index the only allocation in ask.
    let reserved = with alloc = grant.shared().local() { core.queued.try_reserve(1) };
    must_ok(reserved, "reserve the request queue entry");
    grant.inner().fail_at(grant.inner().seen());
    core.ask(RequestId(1), Request::get("http://127.0.0.1/", a()), None);
    assert!(core.failure().is_some());
    assert_eq!(core.requests(), 0);
    assert!(!core.queued_ids.contains(&RequestId(1)));
}

#[test]
fn queued_cancellation_and_expiry_preserve_fifo_and_release_ids() {
    let mut core = Loop::new(client(), 0, 1);
    let request = || Request::get("http://127.0.0.1/", a());
    for id in 0..6 {
        let until = (id == 1 || id == 4).then_some(TIMEOUT);
        core.ask(RequestId(id), request(), until);
    }
    core.cancel(RequestId(2));
    core.advance(TIMEOUT);
    assert!(matches!(core.next_told(), Some(Told::TimedOut(RequestId(1)))));
    assert!(matches!(core.next_told(), Some(Told::TimedOut(RequestId(4)))));
    for id in [2, 1, 4] {
        core.ask(RequestId(id), request(), None);
    }
    assert!(core.failure().is_none());
    assert!(core.next_told().is_none());
    assert!(core.queued.iter().map(|(id, ..)| id.0).eq([0, 3, 5, 2, 1, 4]));
}

/// Past `most` requests the rest wait in order, and an asker's deadline ends a request that
/// was never answered: [`Told::TimedOut`], once, at that deadline, and nothing after.
#[test]
fn requests_past_the_bound_wait_and_an_askers_deadline_ends_one() {
    let mut sim = Sim::new(7, faults(0));
    let mut core = Loop::new(client(), 0, 1);
    let mut server = Server::new();
    let mut effects = std::vec::Vec::new();
    server.listen(&mut effects);
    sim.submit(&mut effects);
    let within = Duration::from_secs(1);
    core.ask(RequestId(0), Request::get("http://127.0.0.1:8080/silent/0", a()), Some(within));
    core.ask(RequestId(1), Request::get("http://127.0.0.1:8080/n/3/1", a()), None);
    with alloc = a().local() {
        let mut told = Vec::new();
        let mut done = std::vec::Vec::new();
        for _ in 0..TURNS_MOST {
            core.step(sim.now(), &mut effects);
            while let Some(it) = core.next_told() {
                if let Told::Event(Event::Body { request, bytes }) = &it {
                    core.consumed(*request, bytes.len());
                }
                told.push((sim.now(), it));
            }
            if core.requests() == 0 {
                break;
            }
            sim.submit(&mut effects);
            sim.poll(&mut done, core.deadline());
            for completion in done.drain(..) {
                if core.owns(completion.tag) {
                    core.complete(completion);
                } else {
                    server.complete(completion, &mut effects);
                }
            }
        }
        let first = must_some(
            told.iter().position(|(_, it)| matches!(it, Told::TimedOut(RequestId(0)))),
            "the first request timed out",
        );
        let (when, _) = &told[first];
        assert!(*when >= within && *when < within + SLACK, "timed out at {when:?}");
        let second = must_some(
            told.iter().position(|(_, it)| matches!(it, Told::Event(Event::Head { request: RequestId(1), .. }))),
            "the second was answered",
        );
        assert!(second > first, "the second started before the first ended: the bound was not held");
        assert!(told.iter().any(|(_, it)| matches!(it, Told::Event(Event::Done { request: RequestId(1) }))));
        assert_eq!(told.iter().filter(|(_, it)| matches!(it, Told::TimedOut(_))).count(), 1);
    }
}

// --- `serve`, the driver thread's loop, under the simulation's waker -----------------------

/// A port nothing listens on in the simulation: a connect there is refused.
const REFUSED: u16 = 9;
/// The longest idle the requests are posted after: past [`TIMEOUT`], so a request timed from a
/// clock set before the wait starts with its timeout spent.
const GAP_MOST_US: u64 = 15_000_000;
/// What the oracle says of a request that ended past its timeout.
const LATE: &str = "past its timeout";
/// What the oracle says of a request that ended in something other than what it asked.
const WRONG: &str = "not its answer";
/// The cases a control may spend to catch its plant.
const CONTROL_CASES: u32 = 64;

/// A fault the serve test can be run with: a safeguard removed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Fault {
    None,
    /// [`Sim::lose_wakes_while_parked`]: the io_uring driver's lost wake.
    LoseParkedWakes,
    /// [`Plant::StaleClock`]: the request started on the clock the last step left.
    StaleClock,
}

/// What one asked request is.
#[derive(Clone, Copy, Debug)]
enum Asked {
    /// The scripted server answers `len` bytes.
    Answered { len: usize },
    /// Nothing listens: the connect is refused.
    Refused,
}

/// The simulation, as `serve` drives it, stamping each request's end with the virtual time it
/// was told at: `serve` tells its askers, then submits, at one time.
struct Timed<'s> {
    sim: &'s mut Sim,
    from: &'s Receiver<(u64, Fetched<'static>)>,
    ended: BTreeMap<u64, (Duration, Fetched<'static>), SharedAlloc<'static>>,
    /// A request told an end twice: the first such.
    twice: Option<u64>,
}

impl Timed<'_> {
    fn stamp(&mut self) {
        while let Ok((key, fetched)) = self.from.try_recv() {
            let now = self.sim.now();
            if self.ended.insert(key, (now, fetched)).is_some() {
                self.twice.get_or_insert(key);
            }
        }
    }
}

impl Driver for Timed<'_> {
    fn submit(&mut self, effects: &mut std::vec::Vec<Effect>) {
        self.stamp();
        self.sim.submit(effects);
    }

    fn poll(&mut self, out: &mut std::vec::Vec<Finished>, until: Deadline) -> usize {
        self.sim.poll(out, until)
    }

    fn in_flight(&self) -> usize {
        self.sim.in_flight()
    }

    fn now(&self) -> Duration {
        self.sim.now()
    }

    fn wall_ns(&self) -> u64 {
        Driver::wall_ns(&*self.sim)
    }

    fn boot(&self) -> Result<blaze_core::Boot, blaze_core::NoBoot> {
        Driver::boot(&*self.sim)
    }

    fn waker(&self) -> Option<Waker> {
        self.sim.waker()
    }
}

/// One case: `serve` itself, on the simulation with its waker handed out, a scripted HTTP/1.1
/// server as another process on the same machine; requests posted to its inbox by other
/// threads' wakes at drawn times, after drawn idles, then `Stop`; then the oracle.
fn served_run(tape: &Tape, fault: Fault) -> Result<(), Broke> {
    let faults = Faults { max_latency: Duration::from_micros(tape.int_in(0..=2_000u64, "max latency us")), ..Faults::default() };
    let mut sim = Sim::new(tape.next_u64("the simulation's seed"), faults);
    sim.give_wakers();
    if fault == Fault::LoseParkedWakes {
        sim.lose_wakes_while_parked();
    }
    let Some(waker) = sim.waker() else {
        return Err(Broke::Harness(std::string::String::from("Sim::give_wakers gave no waker")));
    };
    let server = Arc::new_in(Lock::new("test.server", Server::new()), a());
    // clone: the server, for the process that runs it
    let running = Arc::clone(&server);
    sim.other_process(SERVER..u64::MAX, move |_, completion, effects| running.lock().complete(completion, effects));
    let mut effects = std::vec::Vec::new();
    server.lock().listen(&mut effects);
    sim.submit(&mut effects);
    let shared = shared(waker);
    let (to, from) = chan::unbounded::<(u64, Fetched<'static>)>();
    let asked = tape.vec(1..=8, "requests", |tape| {
        let gap = Duration::from_micros(tape.int_in(0..=GAP_MOST_US, "idle before it, us"));
        let asked = match tape.index(3, "what it asks") {
            0 => Asked::Answered { len: 10 },
            1 => Asked::Answered { len: 70_000 },
            _ => Asked::Refused,
        };
        (gap, asked)
    });
    with alloc = a().local() {
        let mut posted = Vec::new();
        let mut at = Duration::ZERO;
        for (key, (gap, what)) in (0u64..).zip(asked.iter()) {
            at += *gap;
            if *gap > TIMEOUT {
                tape.reached("a request was posted after an idle past its timeout");
            }
            let url = match what {
                Asked::Answered { len } => format(a(), core::format_args!("http://127.0.0.1:8080/n/{len}/{key}")),
                Asked::Refused => format(a(), core::format_args!("http://127.0.0.1:{REFUSED}/r/{key}")),
            };
            // clone: the shared inbox, the answer's sender and the address, for the other thread's act
            let (posting, to, asking) = (Arc::clone(&shared), to.clone(), url.clone());
            sim.wake_at(at, move || {
                let asker = Asker::Collect { key, to: super::CollectTo::Direct(to), response: None };
                posting.inbox.post(Message::Ask { id: RequestId(key), request: Request::get(&asking, a()), within: None, asker });
            });
            posted.push((at, *what, url));
        }
        drop(to);
        // Every request has ended by then, its timeout and the simulation's latency past its post.
        let stop_at = at + TIMEOUT + SLACK * 2;
        // clone: the shared inbox, for the act that stops the loop
        let stopping = Arc::clone(&shared);
        sim.wake_at(stop_at, move || stopping.inbox.post(Message::Stop));
        // A sleep of the loop's own past the stop: with every wake lost, the loop still turns, reads
        // the stop and returns, so a lost wake is a late request the oracle names, never a hang.
        let (woke, _sleeping) = chan::bounded(1);
        shared.inbox.post(Message::Sleep { after: stop_at + TIMEOUT * 3, woke });
        let mut core = Loop::new(client(), 0, IN_FLIGHT_MOST);
        if fault == Fault::StaleClock {
            core.plant(Plant::StaleClock);
        }
        let mut timed = Timed { sim: &mut sim, from: &from, ended: BTreeMap::new_in(a()), twice: None };
        serve(&mut timed, core, &shared);
        timed.stamp();
        let Timed { ended, twice, .. } = timed;
        if let Some(key) = twice {
            return Err(Broke::Oracle(std::format!("request {key} told two ends")));
        }
        if sim.wakes_landed().parked > 0 {
            tape.reached("a wake landed while the loop was parked");
        }
        let server = server.lock();
        for (i, (at, what, url)) in (0u64..).zip(posted.iter()) {
            let Some((when, fetched)) = ended.get(&i) else {
                return Err(Broke::Oracle(std::format!("{url}, posted at {at:?}, never ended: {LATE}")));
            };
            if *when > *at + TIMEOUT + SLACK {
                return Err(Broke::Oracle(std::format!("{url}, posted at {at:?}, ended at {when:?}: {LATE}")));
            }
            match (what, fetched) {
                (Asked::Answered { len }, Fetched::Answered { status: 200, body, .. })
                    if server.sent.get(format(a(), core::format_args!("/n/{len}/{i}")).as_str())
                        .map(|sent| sent.as_slice()) == Some(body.as_slice()) =>
                {
                    tape.reached("a request was answered");
                }
                (Asked::Refused, Fetched::Failed(error))
                    if matches!(&error.kind, Kind::Io { step: Step::Connect, port: REFUSED, why, .. } if said(why).contains("refused")) =>
                {
                    tape.reached("a request was refused");
                }
                (Asked::Answered { .. } | Asked::Refused, Fetched::Answered { .. } | Fetched::Failed(_) | Fetched::TimedOut) => {
                    return Err(Broke::Oracle(std::format!("{url}, posted at {at:?}, ended at {when:?} in {fetched:?}: {WRONG}")));
                }
            }
        }
        Ok(())
    }
}

/// The invariant: every request posted to `serve`'s inbox at virtual time t, with a wake of its
/// driver, ends by t plus its timeout, with the server's bytes or the refusal of its connect,
/// whatever the seed places each wake at (before the poll looks, between its look and its
/// park, or while it is parked) and however long the loop was idle before it. `serve` runs as
/// on its thread, on the simulation's waker (`blaze_core::sim::Sim::give_wakers`), the server
/// a second process on the machine.
#[test]
fn every_request_posted_to_serve_ends_by_its_timeout_wherever_its_wake_lands() {
    let config = SimConfig::cases(128).must_reach(&[
        "a request was answered",
        "a request was refused",
        "a wake landed while the loop was parked",
        "a request was posted after an idle past its timeout",
    ]);
    blaze_sim::check(config, |tape| served_run(tape, Fault::None));
}

/// Control: a wake that lands while the driver is parked is lost (the io_uring driver before
/// its fix); a request posted then waits for the loop's next timer, and ends past its timeout.
#[test]
fn the_oracle_catches_a_wake_lost_while_the_driver_is_parked() {
    blaze_sim::control(SimConfig::cases(CONTROL_CASES), Fault::None, Fault::LoseParkedWakes, LATE, served_run);
}

/// Control: the order before the fix (the request started in `Loop::ask` on the client's clock
/// as the last step left it, and `serve` not advancing the loop as a wait ends); a request
/// posted after an idle past its timeout ends at once in "no answer", not its answer.
#[test]
fn the_oracle_catches_a_request_timed_from_a_clock_set_before_the_wait() {
    blaze_sim::control(SimConfig::cases(CONTROL_CASES), Fault::None, Fault::StaleClock, WRONG, served_run);
}

// --- the stepped driver, read through its handle's answer -------------------------------------

/// How long a test's receive waits for what is already there once `serve` has returned: never
/// reached.
const THERE: Duration = Duration::from_secs(5);
/// Seeds each of these cases runs under.
const SERVED_SEEDS: u64 = 8;

/// The scripted server on `sim` as another process, listening; the inbox `serve` drains, on
/// the simulation's waker; a sleep of the loop's own at `guard` (so the loop turns then,
/// whatever else it waits for); and the stop at `stop`.
fn served(sim: &mut Sim, guard: Duration, stop: Duration) -> Arc<Shared, SharedAlloc<'static>> {
    sim.give_wakers();
    let Some(waker) = sim.waker() else { panic!("Sim::give_wakers gave no waker") };
    let server = Arc::new_in(Lock::new("test.server", Server::new()), a());
    // clone: the server, for the process that runs it
    let running = Arc::clone(&server);
    sim.other_process(SERVER..u64::MAX, move |_, completion, effects| running.lock().complete(completion, effects));
    let mut effects = std::vec::Vec::new();
    server.lock().listen(&mut effects);
    sim.submit(&mut effects);
    let shared = shared(waker);
    // The sleeper goes at once: its timer is the loop's guard, its wake no one's.
    let (woke, _sleeping) = chan::bounded(1);
    shared.inbox.post(Message::Sleep { after: guard, woke });
    // clone: the shared inbox, for the act that stops the loop
    let stopping = Arc::clone(&shared);
    sim.wake_at(stop, move || stopping.inbox.post(Message::Stop));
    shared
}

/// `url` asked through `serve` on `sim`, its events to an [`Answer`]: once `serve` has
/// returned, every event the request told is in the answer's channel.
fn asked_through_serve(sim: &mut Sim, url: &str) -> Answer {
    let shared = served(sim, TIMEOUT * 3, TIMEOUT * 4);
    let (events, from_loop) = chan::unbounded();
    shared.inbox.post(Message::Ask { id: RequestId(0), request: Request::get(url, a()), within: None, asker: Asker::Events(events) });
    serve(&mut *sim, Loop::new(client(), 0, IN_FLIGHT_MOST), &shared);
    Answer { id: RequestId(0), from_loop, shared, taken: 0, over: false }
}

/// `/silent/0` asked through `serve` on the simulation under `seed`, `plant` in its loop: when
/// (on the virtual clock) and how it ended; `None` when it never did.
fn silent_run(seed: u64, plant: Plant) -> Option<(Duration, Fetched<'static>)> {
    let mut sim = Sim::new(seed, faults(0));
    let shared = served(&mut sim, TIMEOUT * 3, TIMEOUT * 4);
    let (to, from) = chan::unbounded::<(u64, Fetched<'static>)>();
    let asker = Asker::Collect { key: 0, to: super::CollectTo::Direct(to), response: None };
    let request = Request::get("http://127.0.0.1:8080/silent/0", a());
    shared.inbox.post(Message::Ask { id: RequestId(0), request, within: None, asker });
    let mut core = Loop::new(client(), 0, IN_FLIGHT_MOST);
    core.plant(plant);
    let mut timed = Timed { sim: &mut sim, from: &from, ended: BTreeMap::new_in(a()), twice: None };
    serve(&mut timed, core, &shared);
    timed.stamp();
    timed.ended.remove(&0)
}

#[test]
fn collecting_a_full_window_resumes_reads_before_poll() {
    let mut core = Loop::new(client(), 0, 1);
    let mut effects = std::vec::Vec::new();
    core.ask(RequestId(0), Request::get("http://127.0.0.1/", a()), None);
    core.step(Duration::ZERO, &mut effects);
    let [Effect::Connect { tag, .. }, ..] = &effects[..] else { panic!("no connect") };
    core.complete(Finished { tag: *tag, done: Done::Connected { conn: Conn(1) } });
    effects.clear();
    core.step(Duration::ZERO, &mut effects);
    let [Effect::Send { .. }, Effect::Recv { tag, .. }, ..] = &effects[..] else { panic!("no receive") };
    // A single receive can deliver a window of decoded bytes before the last
    // chunk. The next receive depends on the collector's acknowledgement.
    let mut wire = std::vec::Vec::new();
    with alloc = a().local() {
        let mut zipped = blaze_own::Vec::new_in(a());
        let plain = body_of(crate::WINDOW);
        must_ok(
            blaze_deflate::gzip(&plain, blaze_deflate::Level::Default, a(), &mut zipped),
            "compress a window of test data",
        );
        let head = format(a(), core::format_args!(
            "HTTP/1.1 200 OK\r\nContent-Encoding: gzip\r\nTransfer-Encoding: chunked\r\n\r\n{:x}\r\n", zipped.len()
        ));
        wire.extend_from_slice(head.as_bytes());
        wire.extend_from_slice(&zipped);
        wire.extend_from_slice(b"\r\n");
    };
    assert!(wire.len() <= super::RECV_MOST);
    core.complete(Finished { tag: *tag, done: Done::Read(wire) });
    effects.clear();
    let mut collected = 0;
    core.step_with(Duration::ZERO, &mut effects, |core| {
        while let Some(told) = core.next_told() {
            if let Told::Event(Event::Body { request, bytes }) = told {
                collected += bytes.len();
                core.consumed(request, bytes.len());
            }
        }
    });
    assert_eq!(collected, crate::WINDOW);
    assert!(matches!(&effects[..], [Effect::Recv { .. }, ..]));
}

#[test]
fn tags_wrap_inside_the_loops_range() {
    let mut core = Loop::new(client(), u64::MAX, 1);
    core.sleep(1, TIMEOUT);
    core.sleep(2, TIMEOUT);
    assert!(core.owns(Tag(u64::MAX)));
    assert!(core.owns(Tag(0)));
    assert!(!core.owns(Tag(u64::MAX - 1)));
    core.complete(Finished { tag: Tag(0), done: Done::Fired });
    assert!(matches!(core.next_told(), Some(Told::Woke(2))));
}

/// A request through the stepped driver (`serve` on the simulation, the scripted server its
/// peer) is read whole through its handle's answer, one timed receive per event: the head, the
/// server's bytes, the end, then the answer's end once the driver is gone. Prints nothing; a
/// wrong driver panics with "seed N: the answer read <what> before its end".
#[test]
fn a_request_through_the_stepped_driver_is_read_whole_through_its_answer() {
    for seed in 0..SERVED_SEEDS {
        let mut sim = Sim::new(seed, faults(0));
        let mut answer = asked_through_serve(&mut sim, "http://127.0.0.1:8080/n/10/0");
        with alloc = a().local() {
            let mut status = None;
            let mut body = Vec::new();
            let mut done = false;
            while !done {
                match answer.next(THERE) {
                    Ok(Some(Event::Head { status: it, .. })) => status = Some(it),
                    Ok(Some(Event::Body { bytes, .. })) => body.extend_from_slice(&bytes),
                    Ok(Some(Event::Done { .. })) => done = true,
                    other @ (Ok(Some(Event::Failed { .. }) | None) | Err(Unanswered::TimedOut { .. })) => {
                        panic!("seed {seed}: the answer read {other:?} before its end")
                    }
                }
            }
            let expected = body_of(10);
            assert_eq!(status, Some(200), "seed {seed}");
            assert_eq!(body, expected, "seed {seed}");
            assert!(matches!(answer.next(THERE), Ok(None)), "seed {seed}: the answer read past its end");
        }
    }
}

/// A deadline that passes with no bytes is a typed timeout naming what was waited for, at both
/// waits: the client's, on the simulation's clock (a request the server never answers ends in
/// `Kind::NoAnswer` naming the host and port, by its timeout), and an asker's (a receive on an
/// answer nothing is told on ends at its `within` in `Unanswered::TimedOut` naming
/// [`NEXT_EVENT`]). Prints nothing; a wrong one panics with "seed N: it ended in <what>".
#[test]
fn a_deadline_that_passes_with_no_bytes_is_the_typed_timeout_naming_what_was_waited_for() {
    for seed in 0..SERVED_SEEDS {
        let Some((when, fetched)) = silent_run(seed, Plant::None) else { panic!("seed {seed}: the silent request never ended") };
        assert!(when >= TIMEOUT && when <= TIMEOUT + SLACK, "seed {seed}: it ended at {when:?}");
        assert!(
            matches!(&fetched, Fetched::Failed(error) if matches!(&error.kind, Kind::NoAnswer { host, port: 8080, .. } if host.as_str() == "127.0.0.1")),
            "seed {seed}: it ended in {fetched:?}"
        );
    }
    let mut sim = Sim::new(0, faults(0));
    sim.give_wakers();
    let Some(waker) = sim.waker() else { panic!("Sim::give_wakers gave no waker") };
    let (told, from_loop) = chan::unbounded::<Event<'static>>();
    let mut answer = Answer { id: RequestId(0), from_loop, shared: shared(waker), taken: 0, over: false };
    let within = Duration::from_millis(5);
    assert_eq!(answer.next(within).map(|_| ()), Err(Unanswered::TimedOut { what: NEXT_EVENT, within }));
    drop(told);
    assert!(matches!(answer.next(within), Ok(None)), "an answer whose driver is gone did not read its end");
}

/// A peer that closes mid-response is the typed error: the server sends the head and half the
/// body its `Content-Length` promised, then hangs up; the answer reads the head, at most that
/// half, then `Event::Failed` in `Kind::Io { step: Step::Body, .. }` naming the host and port.
/// Prints nothing; a wrong one panics with "seed N: it failed with <what>".
#[test]
fn a_peer_that_closes_mid_response_is_the_typed_error() {
    for seed in 0..SERVED_SEEDS {
        let mut sim = Sim::new(seed, faults(0));
        let mut answer = asked_through_serve(&mut sim, "http://127.0.0.1:8080/cut/1000/0");
        with alloc = a().local() {
            let mut body = Vec::new();
            let failed = loop {
                match answer.next(THERE) {
                    Ok(Some(Event::Head { status: 200, .. })) => {}
                    Ok(Some(Event::Body { bytes, .. })) => body.extend_from_slice(&bytes),
                    Ok(Some(Event::Failed { error, .. })) => break error,
                    other @ (Ok(Some(Event::Head { .. } | Event::Done { .. }) | None) | Err(Unanswered::TimedOut { .. })) => {
                        panic!("seed {seed}: the answer read {other:?}, not the failure of a body cut short")
                    }
                }
            };
            assert!(
                matches!(&failed.kind, Kind::Io { step: Step::Body, host, port: 8080, .. } if host.as_str() == "127.0.0.1"),
                "seed {seed}: it failed with {failed:?}"
            );
            let expected = body_of(1000);
            assert!(body.len() <= 500 && expected.starts_with(&body), "seed {seed}: it read {} bytes of the half sent", body.len());
        }
    }
}

/// Control: the loop's wait given no deadline ([`Plant::NoDeadline`]: no timer armed at the
/// client's deadline, the driver's poll to `Deadline::NEVER`) leaves the silent request
/// waiting past its timeout: it ends only when the loop's guard sleep turns the loop, at three
/// timeouts, or never, which the case above refuses. Prints nothing; a planted wait the oracle
/// misses panics with "seed N: a wait with no deadline went unseen".
#[test]
fn the_oracle_catches_a_wait_with_no_deadline() {
    for seed in 0..SERVED_SEEDS {
        let ended = silent_run(seed, Plant::NoDeadline);
        assert!(
            ended.as_ref().map_or(true, |(when, _)| *when > TIMEOUT + SLACK),
            "seed {seed}: a wait with no deadline went unseen: {ended:?}"
        );
    }
}

// --- the LAN probe socket: its bind decided up front, its failure told once ----------------

/// The probe socket's address in these cases: a port the simulation's host has free.
fn probe_at() -> SocketAddr {
    SocketAddr::from((Ipv4Addr::LOCALHOST, 47_000))
}

/// The peer side of `spawn_with_peer`, made on `sim` as the driver thread makes it before it
/// says it is ready, its events to the returned receiver.
fn peer_on(sim: &mut Sim, udp_bind: Option<SocketAddr>) -> (Result<PeerState, SpawnError>, Receiver<FetchEvent>) {
    let (events, heard) = chan::unbounded::<FetchEvent>();
    (PeerState::new(sim, PeerDriver { client: client(), udp_bind, events }, 1), heard)
}

/// One completion of `tag`, the simulation polled until it comes (each other completion is a
/// test effect's, dropped).
fn completion_of(sim: &mut Sim, tag: Tag) -> Finished {
    let mut done = std::vec::Vec::new();
    for _ in 0..TURNS_MOST {
        sim.poll(&mut done, Deadline::NEVER);
        if let Some(at) = done.iter().position(|it| it.tag == tag) {
            return done.swap_remove(at);
        }
        done.clear();
    }
    panic!("the simulation told no completion of {tag:?} in {TURNS_MOST} polls")
}

/// A probe socket whose bind fails fails the spawn with the typed error naming the address and
/// blaze-core's reason, before any request: here another socket holds the address. The cause
/// removed (the address free), the same bind succeeds and the socket is ready; with no bind
/// asked (`udp_bind: None`) there is no socket, and nothing is received or sent. Prints
/// nothing; a wrong one panics naming what the spawn gave.
#[test]
fn a_probe_socket_whose_bind_fails_fails_the_spawn_naming_why() {
    // The cause removed: the address is free.
    let mut sim = Sim::new(1, faults(0));
    let (made, _heard) = peer_on(&mut sim, Some(probe_at()));
    let Ok(ps) = made else { panic!("a bind at a free address failed the spawn") };
    assert!(matches!(ps.udp, UdpState::Ready { .. }), "a bound probe socket is {:?}", ps.udp);
    // The cause: another socket of the host's holds the address.
    let mut sim = Sim::new(1, faults(0));
    let mut asked = std::vec::Vec::new();
    asked.push(Effect::Bind { at: probe_at(), options: super::udp_probe_options(), tag: Tag(SERVER) });
    sim.submit(&mut asked);
    assert!(matches!(completion_of(&mut sim, Tag(SERVER)).done, Done::Bound { .. }), "the test's own bind failed");
    let (made, _heard) = peer_on(&mut sim, Some(probe_at()));
    match made {
        Err(SpawnError::UdpBind { at, why: UdpBindWhy::Refused(error) }) => {
            assert_eq!(at, probe_at());
            assert!(error.0.contains("in use"), "the bind failed for {error:?}, not the address in use");
        }
        Err(other @ (
            SpawnError::Thread(_) | SpawnError::Driver(_) | SpawnError::NoWaker | SpawnError::Ended
            | SpawnError::TimedOut(_) | SpawnError::UdpBind { why: UdpBindWhy::Unanswered { .. }, .. }
        )) => panic!("a bind at a held address failed the spawn with {other}"),
        Ok(ps) => panic!("a bind at a held address left the probe socket {:?}", ps.udp),
    }
    // No probing asked: no socket, nothing received or sent.
    let mut sim = Sim::new(1, faults(0));
    let (made, _heard) = peer_on(&mut sim, None);
    let Ok(mut ps) = made else { panic!("a spawn with no probe socket failed") };
    assert_eq!(ps.udp, UdpState::Off);
    let mut effects = std::vec::Vec::new();
    ps.first_recv(&mut effects);
    ps.send(&UdpOut { targets: [Some(probe_at()), None], len: 1, bytes: [1; super::MAX_UDP_PAYLOAD] }, &mut effects);
    assert!(effects.is_empty(), "a peer with no probe socket asked {effects:?}");
}

/// A receive on the probe socket that fails stops probing and is told once on the events, as
/// `FetchEvent::ProbeStopped` naming the socket, never silently: first a reply comes (the
/// control: a working socket hands its datagrams on and receives again), then the socket is
/// unbound under the receive in flight, which fails it. After that nothing more is received or
/// sent, and a second failure tells nothing more. Prints nothing; a wrong one panics naming
/// what the events held.
#[test]
fn a_failed_probe_receive_stops_probing_and_is_told_once() {
    let mut sim = Sim::new(3, faults(0));
    let (made, heard) = peer_on(&mut sim, Some(probe_at()));
    let Ok(mut ps) = made else { panic!("a bind at a free address failed the spawn") };
    let UdpState::Ready { sock } = ps.udp else { panic!("a bound probe socket is {:?}", ps.udp) };
    let mut effects = std::vec::Vec::new();
    ps.first_recv(&mut effects);
    sim.submit(&mut effects);
    // A replier on another socket sends one `HAS`-sized datagram.
    let replier_at = SocketAddr::from((Ipv4Addr::LOCALHOST, 47_001));
    effects.push(Effect::Bind { at: replier_at, options: super::udp_probe_options(), tag: Tag(SERVER) });
    sim.submit(&mut effects);
    let Done::Bound { sock: replier, .. } = completion_of(&mut sim, Tag(SERVER)).done else { panic!("the replier's bind failed") };
    let mut batch = Batch::new();
    batch.push(probe_at(), Ecn::NotEct, &[7; super::MAX_UDP_REPLY]);
    effects.push(Effect::SendTo { sock: replier, batch, tag: Tag(SERVER + 1) });
    sim.submit(&mut effects);
    let got = completion_of(&mut sim, TAG_UDP_RECV);
    ps.udp_done(got, &mut effects);
    match heard.try_recv() {
        Ok(FetchEvent::Datagram { from, bytes }) => assert_eq!((from, bytes), (replier_at, [7; super::MAX_UDP_REPLY])),
        other @ (Ok(FetchEvent::Http { .. } | FetchEvent::ProbeStopped { .. })
            | Err(TryRecvError::Empty | TryRecvError::Disconnected)) => {
            panic!("a reply on a working probe socket was told as {other:?}")
        }
    }
    assert!(
        matches!(&effects[..], [Effect::RecvFrom { tag: TAG_UDP_RECV, .. }]),
        "a working probe socket did not receive again: {effects:?}"
    );
    sim.submit(&mut effects);
    // The cause: the socket unbound under the receive in flight.
    effects.push(Effect::Unbind { sock, tag: Tag(SERVER + 2) });
    sim.submit(&mut effects);
    let failed = completion_of(&mut sim, TAG_UDP_RECV);
    ps.udp_done(failed, &mut effects);
    assert!(effects.is_empty(), "a stopped probe socket asked {effects:?}");
    assert_eq!(ps.udp, UdpState::Stopped { sock });
    let why = match heard.try_recv() {
        Ok(FetchEvent::ProbeStopped { why: ProbeStopped::Recv(error) }) if error.sock == sock => ProbeStopped::Recv(error),
        other @ (Ok(FetchEvent::Http { .. } | FetchEvent::Datagram { .. }
            | FetchEvent::ProbeStopped { why: ProbeStopped::Send(_) | ProbeStopped::Recv(_) })
            | Err(TryRecvError::Empty | TryRecvError::Disconnected)) => {
            panic!("a failed probe receive was told as {other:?}")
        }
    };
    // Told once: a second failure, and a send after the stop, tell and ask nothing.
    ps.stop_probing(why);
    ps.send(&UdpOut { targets: [Some(replier_at), None], len: 1, bytes: [1; super::MAX_UDP_PAYLOAD] }, &mut effects);
    assert!(effects.is_empty(), "a stopped probe socket sent: {effects:?}");
    assert!(heard.try_recv().is_err(), "the probe's stop was told twice");
    // The socket's range of tags is the probe's: the loop's completions never land there.
    assert!(TAG_UDP_RECV.0 >= UDP_BASE);
}
