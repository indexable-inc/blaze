//! [`Loop`] under blaze-core's deterministic simulation: a server [`Endpoint`] and a client
//! one, each on its own loop (its own tags) on one [`Sim`], their datagrams crossing the
//! simulation's network, lost, duplicated and delayed by the seed. No socket, thread or real
//! clock: QUIC's own timers (its handshake, its losses, its idle timeout) run on the virtual
//! clock, reached only through the loops' armed deadlines. Everything of the test's own is in
//! the test heap's `SharedAlloc`.

use core::{
    net::{Ipv4Addr, SocketAddr},
    time::Duration,
};
use std::time::Instant;

use blaze_core::{
    Driver as _,
    sim::{Datagrams, Faults, Sim},
};
use blaze_own::BTreeMap;

use super::{Loop, Plant, TAGS};
use crate::Scratch;
use crate::h3::{
    ClientConfig, Endpoint, Event, ServerConfig, SessionId, StreamRef, Transport,
    tests::{Shared, Why, alloc, identity, pinned, shown, why},
};

const URL: &str = "https://localhost:4433/explore/v1?x=1";
/// The most turns one run takes: far more than the streams need, so a run that is not done by
/// then is one whose streams did not end (a deadline never reached, a receive never asked
/// again).
const TURNS_MOST: usize = 200_000;
/// By when on the virtual clock every stream has ended: the handshake and the bodies take
/// well under a second of the simulation's delays, and a lost packet's recovery a few probe
/// timeouts more; the connection's idle timeout (30 s) is the latest any stream could fail.
const BOUND: Duration = Duration::from_secs(40);
/// Seeds each property runs under.
const SEEDS: u64 = 24;
/// The bodies the server answers with: empty, small, more than a datagram, and more than the
/// stream's window (so the reader's [`Endpoint::consumed`] is what moves it).
const LENGTHS: [usize; 4] = [0, 10, 70_000, 300_000];

fn server_at() -> SocketAddr {
    SocketAddr::from((Ipv4Addr::LOCALHOST, 4433))
}

/// The body the server answers stream `i` with: `len` bytes drawn from both.
fn body(len: usize, i: usize) -> Scratch<'static, u8> {
    Scratch::from_iter_in((0..len).map(|at| {
        let [byte, ..] = (at.wrapping_mul(31) ^ i ^ len).to_le_bytes();
        byte
    }), alloc())
}

/// What one of the client's streams saw.
#[derive(Debug)]
struct Seen {
    body: Scratch<'static, u8>,
    /// How many times it ended: finished, reset, or its session closed.
    ends: u32,
    finished: bool,
    ended_at: Option<Duration>,
    /// Something it told after it ended.
    after_end: bool,
}

impl Seen {
    /// Nothing seen yet.
    fn new() -> Seen {
        Seen { body: Scratch::new(alloc()), ends: 0, finished: false, ended_at: None, after_end: false }
    }

    fn end(&mut self, now: Duration, finished: bool) {
        self.ends += 1;
        self.finished |= finished && self.ends == 1;
        self.ended_at.get_or_insert(now);
    }
}

/// The server's side: each stream's request as it comes, answered once it is finished.
struct Served {
    asked: BTreeMap<StreamRef, Scratch<'static, u8>, Shared>,
    /// Each stream's index, with the body sent on it.
    sent: BTreeMap<usize, Scratch<'static, u8>, Shared>,
}

impl Served {
    /// Nothing asked or sent yet.
    fn new() -> Served {
        Served { asked: BTreeMap::new_in(alloc()), sent: BTreeMap::new_in(alloc()) }
    }

    fn events(&mut self, endpoint: &mut Endpoint<'static>) -> Result<(), Why> {
        while let Some(event) = endpoint.next_event() {
            match event {
                Event::SessionRequest { session, .. } => endpoint.accept(session).map_err(shown)?,
                Event::StreamOpened { stream, .. } => {
                    self.asked.insert(stream, Scratch::new(alloc()));
                }
                Event::StreamData { stream, bytes } => {
                    endpoint.consumed(stream, bytes.len());
                    match self.asked.get_mut(&stream) {
                        Some(asked) => asked.extend_from_slice(bytes.as_slice()),
                        None => {
                            self.asked.insert(stream, bytes);
                        }
                    }
                }
                Event::StreamFinished { stream } => {
                    let asked = self.asked.remove(&stream).unwrap_or_else(|| Scratch::new(alloc()));
                    let asked = core::str::from_utf8(asked.as_slice()).map_err(shown)?;
                    let Some((len, i)) = asked.split_once('/') else {
                        return Err(why(format_args!("the server was asked {asked:?}")));
                    };
                    let parse = |part: &str| part.parse::<usize>().map_err(|error| {
                        why(format_args!("invalid {part:?} in {asked:?}: {error}"))
                    });
                    let (len, i) = (parse(len)?, parse(i)?);
                    let answer = body(len, i);
                    if !answer.is_empty() {
                        endpoint.send(stream, answer.as_slice()).map_err(shown)?;
                    }
                    endpoint.finish(stream).map_err(shown)?;
                    if self.sent.insert(i, answer).is_some() {
                        return Err(why(format_args!("the server was asked for stream {i} twice")));
                    }
                }
                Event::SessionOpened { .. }
                | Event::SessionClosed { .. }
                | Event::StreamReset { .. }
                | Event::StreamStopped { .. }
                | Event::StreamSent { .. }
                | Event::StreamAcked { .. }
                | Event::StreamsAvailable { .. }
                | Event::Datagram { .. }
                | Event::Refused { .. }
                | Event::ConnectionClosed { .. }
                | Event::Request { .. }
                | Event::ResponseHead { .. }
                | Event::ResponseData { .. }
                | Event::RequestEnded { .. }
                | Event::Ticket { .. } => {}
            }
        }
        Ok(())
    }
}

/// The client's side: one session, a stream per length, each asking for its body.
struct Asker {
    session: SessionId,
    /// Streams still to open, by index.
    to_open: core::ops::Range<usize>,
    streams: BTreeMap<StreamRef, usize, Shared>,
    seen: BTreeMap<usize, Seen, Shared>,
}

impl Asker {
    fn open(&mut self, endpoint: &mut Endpoint<'static>) -> Result<(), Why> {
        while let Some(i) = self.to_open.clone().next() {
            let Some(stream) = endpoint.open(self.session, crate::h3::Direction::Bi).map_err(shown)? else {
                return Ok(());
            };
            self.to_open.start += 1;
            self.streams.insert(stream, i);
            self.seen.insert(i, Seen::new());
            let request = blaze_own::text::format(alloc(), core::format_args!("{}/{i}", LENGTHS[i]));
            endpoint.send(stream, request.as_bytes()).map_err(shown)?;
            endpoint.finish(stream).map_err(shown)?;
        }
        Ok(())
    }

    fn seen(&mut self, stream: StreamRef) -> Option<&mut Seen> {
        let i = self.streams.get(&stream)?;
        let seen = self.seen.get_mut(i)?;
        if seen.ends > 0 {
            seen.after_end = true;
        }
        Some(seen)
    }

    fn events(&mut self, endpoint: &mut Endpoint<'static>, now: Duration) -> Result<(), Why> {
        while let Some(event) = endpoint.next_event() {
            match event {
                Event::SessionOpened { session } | Event::StreamsAvailable { session } if session == self.session => self.open(endpoint)?,
                Event::StreamData { stream, bytes } => {
                    endpoint.consumed(stream, bytes.len());
                    if let Some(seen) = self.seen(stream) {
                        seen.body.extend_from_slice(bytes.as_slice());
                    }
                }
                Event::StreamFinished { stream } => {
                    if let Some(seen) = self.seen(stream) {
                        seen.end(now, true);
                    }
                }
                Event::StreamReset { stream, .. } => {
                    if let Some(seen) = self.seen(stream) {
                        seen.end(now, false);
                    }
                }
                Event::SessionClosed { session, .. } if session == self.session => {
                    // Every stream not yet ended ends with its session.
                    for seen in self.seen.values_mut().filter(|it| it.ends == 0) {
                        seen.end(now, false);
                    }
                    for i in self.to_open.by_ref().rev() {
                        self.seen.entry(i).or_insert_with(Seen::new).end(now, false);
                    }
                }
                // The page's own sends need no acknowledgement for the oracle.
                Event::StreamAcked { .. }
                | Event::SessionRequest { .. }
                | Event::SessionOpened { .. }
                | Event::SessionClosed { .. }
                | Event::StreamsAvailable { .. }
                | Event::StreamOpened { .. }
                | Event::StreamStopped { .. }
                | Event::StreamSent { .. }
                | Event::Datagram { .. }
                | Event::Refused { .. }
                | Event::ConnectionClosed { .. }
                | Event::Request { .. }
                | Event::ResponseHead { .. }
                | Event::ResponseData { .. }
                | Event::RequestEnded { .. }
                | Event::Ticket { .. } => {}
            }
        }
        Ok(())
    }

    fn ended(&self) -> bool {
        self.to_open.is_empty() && self.seen.len() == LENGTHS.len() && self.seen.values().all(|it| it.ends > 0)
    }
}

fn net(lose_one_in: u32, duplicate_one_in: u32) -> Datagrams {
    Datagrams { lose_one_in, duplicate_one_in, max_delay: Duration::from_millis(5) }
}

/// One run under `seed`: a session, a stream per length, driven to their ends, then the
/// oracle.
fn run(seed: u64, net: Datagrams, plant: Plant) -> Result<(), Why> {
    let alloc = alloc();
    let mut sim = Sim::new(seed, Faults { max_latency: Duration::from_millis(1), ..Faults::default() });
    sim.datagrams(net);
    let epoch = Instant::now();
    let (identity, pin) = identity();
    let server_config = ServerConfig { identity, transport: Transport::default(), requests: false };
    let server = Endpoint::new(epoch, Some(server_config), None, alloc).map_err(shown)?;
    let client_config = ClientConfig { trust: pinned(pin), transport: Transport::default() };
    let client = Endpoint::new(epoch, None, Some(client_config), alloc).map_err(shown)?;
    let mut server = Loop::new(server, 0, server_at(), alloc);
    let mut client = Loop::new(client, TAGS, SocketAddr::from((Ipv4Addr::LOCALHOST, 0)), alloc);
    client.plant(plant);
    let session = client.endpoint().connect(server_at(), URL, &[]).map_err(shown)?;
    let mut served = Served::new();
    let mut asker = Asker {
        session,
        to_open: 0..LENGTHS.len(),
        streams: BTreeMap::new_in(alloc),
        seen: BTreeMap::new_in(alloc),
    };
    // Driver: blaze-core's effects and completions are in std vectors.
    let mut effects = std::vec::Vec::new();
    let mut done = std::vec::Vec::new();
    for _ in 0..TURNS_MOST {
        let now = sim.now();
        if now > BOUND {
            break;
        }
        server.endpoint().advance_clock(now);
        client.endpoint().advance_clock(now);
        served.events(server.endpoint())?;
        asker.events(client.endpoint(), now)?;
        if asker.ended() {
            break;
        }
        server.step(now, &mut effects);
        client.step(now, &mut effects);
        sim.submit(&mut effects);
        sim.poll(&mut done, server.deadline().min(client.deadline()));
        let now = sim.now();
        server.endpoint().advance_clock(now);
        client.endpoint().advance_clock(now);
        for completion in done.drain(..) {
            if server.owns(completion.tag) {
                server.complete(completion);
            } else if client.owns(completion.tag) {
                client.complete(completion);
            } else {
                return Err(why(format_args!("seed {seed}: {:?} is no loop's", completion.tag)));
            }
        }
        if let Some(failed) = server.failed().or(client.failed()) {
            return Err(why(format_args!("seed {seed}: a loop's socket failed: {failed}")));
        }
    }
    for (i, len) in LENGTHS.iter().enumerate() {
        let Some(seen) = asker.seen.get(&i) else {
            return Err(why(format_args!("seed {seed}: stream {i} was never opened")));
        };
        if seen.ends != 1 || seen.after_end {
            return Err(why(format_args!(
                "seed {seed}: stream {i} ended {} times (told after its end: {})",
                seen.ends, seen.after_end
            )));
        }
        let ended = seen.ended_at.unwrap_or(Duration::MAX);
        if ended > BOUND {
            return Err(why(format_args!("seed {seed}: stream {i} ended at {ended:?}, past {BOUND:?}")));
        }
        // QUIC recovers what the network loses: every stream finishes, lossy or not.
        if !seen.finished {
            return Err(why(format_args!(
                "seed {seed}: stream {i} ended without finishing, at {ended:?}"
            )));
        }
        match served.sent.get(&i) {
            Some(sent) if *sent == seen.body => {}
            sent @ (Some(_) | None) => {
                return Err(why(format_args!(
                    "seed {seed}: stream {i} ({len} bytes asked) finished with {} bytes; the server sent {:?}",
                    seen.body.len(),
                    sent.map(|it| it.len())
                )));
            }
        }
    }
    Ok(())
}

#[test]
fn tags_wrap_within_the_loops_range_and_skip_live_effects() {
    let (_, pin) = identity();
    let config = ClientConfig { trust: pinned(pin), transport: Transport::default() };
    let endpoint = crate::must_ok(Endpoint::new(Instant::now(), None, Some(config), alloc()), "client endpoint");
    let mut driver = Loop::new(endpoint, u64::MAX, server_at(), alloc());
    // The bind still owns u64::MAX.
    driver.next = TAGS - 1;
    let last = driver.tag(super::Op::Send);
    assert!(driver.owns(last));
    assert!(!driver.owns(super::Tag(TAGS - 1)));
    let next = driver.tag(super::Op::Recv);
    assert_eq!(next.0, 0);
    assert!(driver.owns(next));
}

#[test]
fn oversized_datagrams_do_not_extend_the_batch() {
    let mut batch = super::Batch::new();
    assert!(!super::pack(&mut batch, server_at(), b"one"));
    let oversized = Scratch::from_iter_in((0..=super::RUN_MOST).map(|_| 0u8), alloc());
    assert!(!super::pack(&mut batch, server_at(), oversized.as_slice()));
    assert_eq!(batch.datagrams(), 1);
    assert_eq!(batch.bytes.as_slice(), b"one");
}

/// The invariant: every stream the client opens ends exactly once, within its bound on the
/// virtual clock, finished with exactly the bytes the server sent on it, whether the network
/// is clean or loses, duplicates and reorders datagrams.
#[test]
fn every_stream_ends_once_by_its_bound_with_the_servers_bytes() {
    for seed in 0..SEEDS {
        crate::must_ok(run(seed, net(0, 0), Plant::None), "clean network");
        crate::must_ok(run(seed, net(16, 8), Plant::None), "lossy network");
    }
}

/// Control: a receive's completion dropped leaves the client deaf (no receive is asked
/// again), and its streams end only as the connection idles out; the oracle sees them end
/// unfinished.
#[test]
fn the_oracle_catches_a_dropped_completion() {
    let caught = (0..SEEDS).filter(|seed| {
        let nth = 1 + crate::must_ok(u32::try_from(*seed % 3), "remainder fits u32");
        run(*seed, net(0, 0), Plant::DropCompletion { nth }).is_err()
    }).count();
    assert_eq!(u64::try_from(caught), Ok(SEEDS), "a dropped receive completion went unseen");
}

/// Control: with the client's deadline never armed, a lost packet is never sent again (QUIC's
/// probe timeout is a deadline the simulation's clock never reaches), and the oracle says so.
#[test]
fn the_oracle_catches_a_deadline_never_armed() {
    let caught = (0..SEEDS).filter(|seed| run(*seed, net(4, 0), Plant::NoDeadline).is_err()).count();
    assert!(caught > 0, "a deadline never armed went unseen under {SEEDS} seeds");
}
