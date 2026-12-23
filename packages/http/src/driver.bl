//! Driver: the driver of [`Client`] on blaze-core's effects: sockets, names and timers, nothing
//! else, and no runtime of its own. It names `std` by path where blaze-core's effects force it
//! and nowhere else: the vectors an [`Effect`] carries and a [`Driver`] takes (`std::vec::Vec`
//! of effects and completions, a receive's and a send's byte buffer, a name to resolve), and
//! [`Handle`]'s thread (`std::thread`, whose refusal is a `std::io::Error`). Everything the
//! driver keeps itself (its effects in flight, connections, queued requests, askers, sleeps,
//! the inbox it shares with its handle) is blaze-own's, in the client's allocator
//! ([`Client::alloc`], a `SharedAlloc`: the tables cross to the driver's thread with it).
//!
//! What it reads that is not handed to it: [`Loop`] reads nothing; its time comes from its
//! caller ([`Loop::step`], [`Loop::advance`]). [`Handle`]'s thread reads the clock of the
//! blaze-core native driver it makes (over `/`, asking no file effect) and nothing else: no
//! environment, no wall clock.
//!
//! [`Loop`] is the driver, a synchronous state machine over the client: it turns the client's
//! [`Io`] into blaze-core [`Effect`]s (a connect is [`Effect::Resolve`], then
//! [`Effect::Connect`] to each address the name gave in turn; a send [`Effect::Send`]; a
//! receive [`Effect::Recv`] of at most [`RECV_MOST`]; a close [`Effect::Hangup`]), turns their
//! completions back into the client's [`Completion`]s (and a receive's bytes into
//! [`Client::received`], lent from the connection's one receive buffer, which goes back to its
//! next receive: no allocation per receive once it has grown), and arms the client's next
//! deadline as an [`Effect::Timer`], so a driver (the native one, or
//! [`blaze_core::sim::Sim`]) reaches it on its own clock. It names its effects with tags from a
//! base the caller gives ([`Loop::new`], [`Loop::owns`]), so one driver can carry it beside
//! other machines: a test's scripted server on the same simulation, or the daemon's loop. It
//! holds at most `most` requests in the client at once and queues the rest in order, and ends a
//! request whose asker gave it a deadline of its own ([`Told::TimedOut`]).
//!
//! [`Handle`] runs one [`Loop`] on blaze-core's native driver on a thread of its own, for
//! callers that have no loop: askers on any thread post to its inbox and wake its driver
//! ([`blaze_core::Waker`]); [`serve`] is that thread's loop, written once as a plain blocking
//! loop: drain the inbox, step the machine, submit its effects, wait on the driver to the
//! machine's deadline, hand the completions back. An asker reads its [`Answer`] with
//! [`Answer::next`], one timed receive on blaze-core's channel ([`crate::mailbox::answer`]):
//! no future, waker or executor is anywhere in it. Taking the next event says the last piece
//! of the body was taken ([`Client::consumed`]), so a slow asker holds the transfer back
//! rather than the driver buffering it; dropping an answer before its end cancels the request
//! ([`Client::cancel`]), closing its connection.
//!
//! TLS stays the client's: the driver moves bytes.
//!
//! The client's one retry (a request of an idempotent method whose pooled connection closed
//! before any byte of its answer, RFC 9110 section 9.2.2) is counted by the client
//! ([`Client::retries`]); the driver hands the count on ([`Loop::retries`],
//! [`Handle::retries`]). blaze-core offers a driver no span or counter of its own to record it
//! in (`spans.rs` is the registry of memory spans effects read into, `wait.rs` the waits), so
//! the count is a value its caller reads.
//!
//! # The floor, and what this costs against it
//!
//! A small GET on a warm (kept-alive, idle) connection needs, at the floor, one system call
//! that sends the request and one that receives the answer. Driven by [`Loop`] on a caller's
//! own driver, this costs the floor plus the driver's wait: the client keeps a receive asked of
//! every idle connection, so the GET asks one [`Effect::Send`], and the answer completes the
//! receive already in flight. On io_uring the send and the wait for both completions are one
//! `io_uring_enter` (a ratio of 1 against the floor of two operations, both on the ring); on
//! kqueue the send is one `send`, the answer one `kevent` and one `recv` (3 against 2). Through
//! [`Handle`] each ask also costs the hand-off to the driver's thread, its wake (one `kevent`
//! trigger, or one ring message) and the asker's park and unpark (one futex wait and wake),
//! about 2 to 3 calls more: 2.5x the floor on kqueue, so a caller that makes many small
//! requests drives [`Loop`] on its own loop. A deadline re-armed earlier than the one in flight
//! costs one more timer (`EVFILT_TIMER`, or a ring timeout). By construction from the effects
//! asked; not measured.
//!
//! # The waits
//!
//! The driver's one wait is [`Driver::poll`], to the client's next deadline (armed as a timer)
//! or the next completion or wake. An asker's wait on a [`Handle`] is a receive on blaze-core's
//! channel that takes how long it may wait and ends in [`Unanswered::TimedOut`] naming what
//! it waited for; every request also ends by the client's deadlines (its timeout). The LAN
//! probe socket's bind ([`Handle::spawn_with_peer`]) is waited for on the thread to
//! [`BIND_WAIT`], and the spawn to [`START_WAIT`].

use core::{
    fmt,
    mem,
    net::{IpAddr, SocketAddr},
    sync::atomic::{AtomicU64, Ordering},
    time::Duration,
};

use blaze_core::{
    self as effects, Address, Conn, Dgram, Driver, Effect, IoError, Tag,
    chan::{self, Receiver, Sender},
    dgram::{Batch, DgramError, Ecn, Options as DgramOptions, Slots},
    sockopt::{Ask as SockAsk, UdpOptions},
};
use blaze_own::{Arc, BTreeMap, BTreeSet, DropWith, SharedAlloc, String, Vec, cap, replace_linear};

use crate::{
    Client, Completion, ConnId, Error, Event, Io, Kind, NetDone, Request, RequestId, Scratch,
    client::Retries,
    mailbox::{self, Unanswered},
};

/// What [`Answer::next`] says it waits for.
pub const NEXT_EVENT: &str = "the next event of an HTTP request";

/// The most bytes one receive reads: enough for a TLS record's worth of an answer many times
/// over, and the bound of the buffer each connection's receives reuse.
pub const RECV_MOST: usize = 64 << 10;

/// How many tags one [`Loop`] names its effects with, from its base: far more than one process
/// asks in its life, so a loop never runs out, and few enough that many loops share a driver.
pub const TAGS: u64 = 1 << 40;

/// How many requests a [`Handle`] made by [`Handle::spawn`] holds in the client at once, each
/// on a connection of its own (HTTP/1), when its caller says no other bound.
pub const IN_FLIGHT_MOST: usize = 64;

// Bound pending work separately from the caller's concurrency limit.
const REQUEST_LIMIT: usize = mailbox::INBOX_LIMIT;
const EFFECT_LIMIT: usize = 16 * REQUEST_LIMIT;
const ADDRESS_LIMIT: usize = 256;
const COLLECT_LIMIT: u64 = 1 << 30;

/// How long [`Handle::spawn`] waits for its thread to make its driver: the native driver is
/// made in a few milliseconds; past this the thread is stuck and the spawn says so.
pub const START_WAIT: Duration = Duration::from_secs(10);

/// How long the thread of [`Handle::spawn_with_peer`] waits for its probe socket's bind: a
/// bind completes at once on every native driver; under [`START_WAIT`], so the spawn hears
/// why rather than its own timeout.
pub const BIND_WAIT: Duration = Duration::from_secs(5);

/// A test-only switch in [`Loop`]: a safeguard removed, which the simulation's oracle must
/// catch (`the_oracle_catches_*` in the tests).
#[cfg(test)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Plant {
    None,
    /// The `nth` receive's completion (from 1) is dropped, never handed to the client.
    DropCompletion { nth: u64 },
    /// The client's deadline is never armed: no timer is asked, and the loop's wait has none.
    NoDeadline,
    /// The order before the fix of `agents/annoyances/uring-waker-lost-without-offloaded-work.json`:
    /// [`Loop::ask`] starts the request in the client at once, on the client's clock as the
    /// last step left it, and [`serve`] does not advance the loop as each wait ends.
    StaleClock,
}

/// What an effect in flight was asked for.
#[derive(Debug)]
enum Op<'a> {
    /// The name of `conn`'s connect (`connect`), or of a proxy's [`Io::Resolve`].
    Resolve { conn: ConnId, connect: bool },
    /// `conn`'s connect to `at`, then to each of `rest` while they fail; `tried` says how each
    /// tried before failed.
    Connect { conn: ConnId, at: SocketAddr, rest: std::vec::IntoIter<SocketAddr>, tried: String<SharedAlloc<'a>> },
    Send { conn: ConnId },
    Recv { conn: ConnId },
    /// The socket of a connection let go of.
    Hangup,
    /// The client's deadline at `due`.
    Timer { due: Duration },
    /// An asker's sleep ([`Loop::sleep`]).
    Sleep { key: u64 },
}

/// A connection the client asked for, as the driver holds it.
#[derive(Debug)]
enum Slot {
    /// Being resolved or connected.
    Opening,
    /// Open on `socket`. `recv` and `send` are the byte buffers of its next receive and send:
    /// blaze-core's effects take a buffer and hand it back as they complete (a receive's
    /// holding the bytes, a send's cleared), so each connection grows one of each once and
    /// reuses them. Empty (and allocating nothing) while the effect that holds it is in flight.
    /// `std` vectors: [`Effect::Recv`] and [`Effect::Send`] carry `std::vec::Vec<u8>`.
    Open { socket: Conn, recv: std::vec::Vec<u8>, send: std::vec::Vec<u8> },
}

/// What a [`Loop`] tells its caller, in order.
#[derive(Debug)]
pub enum Told<'a> {
    /// One of a request's events, from the client.
    Event(Event<'a>),
    /// A request's asker's own deadline ([`Loop::ask`]'s `until`) passed first: it is
    /// cancelled, and tells nothing more.
    TimedOut(RequestId),
    /// An asker's sleep ([`Loop::sleep`]) is over.
    Woke(u64),
}

/// The driver of one [`Client`], on whichever blaze-core [`Driver`] its caller polls.
pub struct Loop<'a> {
    client: Client<'a>,
    /// The client's: every table of the loop's, and every text it tells the client.
    alloc: SharedAlloc<'a>,
    /// Its tags are `base..base + TAGS`, wrapping at u64::MAX.
    base: u64,
    /// The next tag, from `base`.
    next: u64,
    failure: Option<IoError>,
    flying: BTreeMap<u64, Op<'a>, SharedAlloc<'a>>,
    conns: BTreeMap<ConnId, Slot, SharedAlloc<'a>>,
    /// What [`Loop::step`] moves to its caller: a `std` vector, as [`Driver::submit`] takes one.
    effects: std::vec::Vec<Effect>,
    told: cap::VecDeque<Told<'a>>,
    /// At most this many requests in the client at once.
    most: usize,
    /// The requests in the client, each with its asker's deadline, if it gave one.
    running: BTreeMap<RequestId, Option<Duration>, SharedAlloc<'a>>,
    /// The requests past `most`, in the order asked.
    queued: cap::VecDeque<(RequestId, Request<'a>, Option<Duration>)>,
    queued_ids: BTreeSet<RequestId, SharedAlloc<'a>>,
    /// The deadline of the timer in flight, if one is.
    armed: Option<Duration>,
    now: Duration,
    #[cfg(test)]
    plant: Plant,
    #[cfg(test)]
    reads: u64,
}

impl Drop for Loop<'_> {
    #[blaze::consumes]
    fn drop(&mut self) {
        let told = replace_linear(&mut self.told, cap::VecDeque::new());
        let queued = replace_linear(&mut self.queued, cap::VecDeque::new());
        (told, queued).drop_with(self.alloc.local());
    }
}

impl<'a> Loop<'a> {
    /// The driver of `client`, naming its effects with tags from `base` ([`TAGS`] of them),
    /// holding at most `most` requests in the client at once (at least one). Its tables are in
    /// the client's allocator.
    pub fn new(client: Client<'a>, base: u64, most: usize) -> Loop<'a> {
        let alloc = client.alloc();
        Loop {
            client,
            alloc,
            base,
            next: 0,
            failure: None,
            flying: BTreeMap::new_in(alloc),
            conns: BTreeMap::new_in(alloc),
            effects: std::vec::Vec::new(),
            told: cap::VecDeque::new(),
            most: most.max(1),
            running: BTreeMap::new_in(alloc),
            queued: cap::VecDeque::new(),
            queued_ids: BTreeSet::new_in(alloc),
            armed: None,
            now: Duration::ZERO,
            #[cfg(test)]
            plant: Plant::None,
            #[cfg(test)]
            reads: 0,
        }
    }

    #[cfg(test)]
    pub(crate) fn plant(&mut self, plant: Plant) {
        self.plant = plant;
    }

    /// Whether `tag` is one of this loop's: its completion goes to [`Loop::complete`].
    pub fn owns(&self, tag: Tag) -> bool {
        tag.0.wrapping_sub(self.base) < TAGS
    }

    /// The client, for what it says (its pool, its config).
    pub fn client(&self) -> &Client<'a> {
        &self.client
    }

    /// How many requests the client has asked again ([`Client::retries`]): a driver with no
    /// recorder of its own reads it here.
    pub fn retries(&self) -> Retries {
        self.client.retries()
    }

    /// Requests in the client or queued.
    pub fn requests(&self) -> usize {
        self.running.len().saturating_add(self.queued.len())
    }

    /// A terminal driver fault. After a fault discard the loop and its outstanding work.
    pub fn failure(&self) -> Option<&IoError> {
        self.failure.as_ref()
    }

    fn fail(&mut self, why: &str) {
        if self.failure.is_none() {
            self.failure = Some(IoError(why.into()));
        }
    }

    fn report(&mut self, result: Told<'a>) {
        let pushed = with alloc = self.alloc.local() { self.told.try_push_back(result) };
        if let Err(refused) = pushed {
            self.failure = Some(IoError(std::format!("HTTP driver result queue: {}", refused.why)));
        }
    }

    fn tag(&mut self, op: Op<'a>) -> Option<Tag> {
        if self.failure.is_some() {
            return None;
        }
        if self.next >= TAGS || self.flying.len() >= EFFECT_LIMIT || self.effects.len() >= EFFECT_LIMIT {
            self.fail("HTTP driver exhausted its tags or pending effect budget");
            return None;
        }
        let tag = self.base.wrapping_add(self.next);
        if let Err(refused) = self.flying.try_insert(tag, op) {
            self.failure = Some(IoError(std::format!("HTTP driver tracking operation: {}", refused.why)));
            return None;
        }
        self.next = self.next.saturating_add(1);
        Some(Tag(tag))
    }

    /// `what`, in the client's allocator.
    fn text(&self, what: &str) -> String<SharedAlloc<'a>> {
        String::from_str_in(what, self.alloc)
    }

    /// Queues `request` as `id`, unique among this loop's requests; with `until`, a deadline of
    /// its asker's on the driver's clock, past which it ends in [`Told::TimedOut`]. An id in
    /// use ends it at once in [`Event::Failed`] ([`Kind::InUse`]), leaving the other be.
    ///
    /// It starts in the client at the next [`Loop::step`], after the client's clock is moved to
    /// that step's `now`, never here: the client times a request from its own clock, which
    /// stands where the last step left it, and a driver that waited since (to its deadline, or
    /// until an asker woke it) would start the request already late by that wait, its timeout
    /// spent before it asked anything.
    pub fn ask(&mut self, id: RequestId, request: Request<'a>, until: Option<Duration>) {
        if self.failure.is_some() || self.told.len() >= EFFECT_LIMIT {
            self.fail("HTTP driver result queue full");
            return;
        }
        if self.running.contains_key(&id) || self.queued_ids.contains(&id) {
            let error = Error { url: self.text("(unparsed URL omitted)"), kind: Kind::InUse };
            self.report(Told::Event(Event::Failed { request: id, error }));
            return;
        }
        if self.requests() >= REQUEST_LIMIT {
            let error = self.driver_error(self.text("(unparsed URL omitted)"), "HTTP driver request queue full");
            self.report(Told::Event(Event::Failed { request: id, error }));
            return;
        }
        #[cfg(test)]
        if self.plant == Plant::StaleClock {
            self.start_request(id, request, until);
            return;
        }
        let pushed = with alloc = self.alloc.local() { self.queued.try_push_back((id, request, until)) };
        if let Err(refused) = pushed {
            self.failure = Some(IoError(std::format!("HTTP driver request queue: {}", refused.why)));
            return;
        }
        if let Err(refused) = self.queued_ids.try_insert(id) {
            // The request and its cancellation index must be published together.
            drop(self.queued.pop_back());
            self.failure = Some(IoError(std::format!("HTTP driver indexing request: {}", refused.why)));
        }
    }

    /// The asker of `id` took `bytes` of its body.
    pub fn consumed(&mut self, id: RequestId, bytes: usize) {
        self.client.consumed(id, bytes);
    }

    /// The asker of `id` went away: it tells nothing more. A queued request that takes its
    /// place starts at the next [`Loop::step`] ([`Loop::ask`]).
    pub fn cancel(&mut self, id: RequestId) {
        if self.queued_ids.contains(&id) {
            self.remove_queued(Some(id));
        }
        if self.running.remove(&id).is_some() {
            self.client.cancel(id);
        }
    }

    /// Remove the cancelled request, or all expired requests on a clock advance.
    /// One turn keeps survivors in FIFO order. Each pop frees the slot for its push.
    fn remove_queued(&mut self, cancelled: Option<RequestId>) {
        for _ in 0..self.queued.len() {
            let Some(entry @ (id, _, until)) = self.queued.pop_front() else {
                self.fail("HTTP request queue shortened during removal");
                return;
            };
            if cancelled == Some(id) {
                self.queued_ids.remove(&id);
            } else if cancelled.is_none() && until.is_some_and(|at| at <= self.now) {
                self.queued_ids.remove(&id);
                self.report(Told::TimedOut(id));
                if self.failure.is_some() {
                    return;
                }
            } else {
                let pushed = with alloc = self.alloc.local() { self.queued.try_push_back(entry) };
                if let Err(refused) = pushed {
                    self.failure = Some(IoError(std::format!("HTTP driver restoring request: {}", refused.why)));
                    return;
                }
            }
        }
    }

    /// [`Told::Woke`] of `key` once `after` has passed.
    pub fn sleep(&mut self, key: u64, after: Duration) {
        let Some(tag) = self.tag(Op::Sleep { key }) else { return };
        self.effects.push(Effect::Timer { after, tag });
    }

    fn start_request(&mut self, id: RequestId, request: Request<'a>, until: Option<Duration>) {
        match self.client.request(id, request) {
            Ok(()) => {
                if let Err(refused) = self.running.try_insert(id, until) {
                    self.client.cancel(id);
                    self.failure = Some(IoError(std::format!("HTTP driver tracking request: {}", refused.why)));
                }
            }
            Err(error) => self.report(Told::Event(Event::Failed { request: id, error })),
        }
    }

    /// Starts queued requests while fewer than `most` are in the client: whether it started any.
    /// Called only from [`Loop::step`], after the client's clock is moved to now.
    fn fill(&mut self) -> bool {
        let mut any = false;
        while self.failure.is_none() && self.running.len() < self.most && self.told.len() < EFFECT_LIMIT {
            let Some((id, request, until)) = self.queued.pop_front() else { break };
            self.queued_ids.remove(&id);
            any = true;
            self.start_request(id, request, until);
        }
        any
    }

    /// The time is `now` on the driver's clock: the client's clock moves to it and what was due
    /// by then happens (a request past its deadline ends). A driver calls it as each wait ends,
    /// before it hands the loop what came in ([`Loop::complete`], [`Loop::consumed`]), so that
    /// what those start (a redirect's hop, a retry, a stall's clock) is timed from now and not
    /// from before the wait; [`Loop::step`] calls it first.
    pub fn advance(&mut self, now: Duration) {
        if self.failure.is_some() || self.told.len().saturating_add(self.requests()) > EFFECT_LIMIT {
            self.fail("HTTP driver has no room to report pending timeouts");
            return;
        }
        self.now = self.now.max(now);
        self.client.advance_clock(self.now);
        let now = self.now;
        let (client, told, failure) = (&mut self.client, &mut self.told, &mut self.failure);
        let grant = self.alloc.local();
        self.running.retain(|id, until| {
            let over = failure.is_none() && until.is_some_and(|at| at <= now);
            if over {
                let pushed = with alloc = grant { told.try_push_back(Told::TimedOut(*id)) };
                if let Err(refused) = pushed {
                    *failure = Some(IoError(std::format!("HTTP driver reporting timeout: {}", refused.why)));
                    return true;
                }
                client.cancel(*id);
            }
            !over
        });
        if self.failure.is_none() && self.queued.iter().any(|(_, _, until)| until.is_some_and(|at| at <= now)) {
            self.remove_queued(None);
        }
    }

    /// The time is `now` on the driver's clock: what was due happens ([`Loop::advance`]),
    /// queued requests start on the client's clock as it now stands, the client's IO is turned
    /// into effects and moved to `out` (with this loop's own), and its deadline is armed. `out`
    /// is a `std` vector: [`Driver::submit`] takes one.
    pub fn step(&mut self, now: Duration, out: &mut std::vec::Vec<Effect>) {
        self.step_with(now, out, |_| {});
    }

    fn step_with(&mut self, now: Duration, out: &mut std::vec::Vec<Effect>, mut report: impl FnMut(&mut Self)) {
        self.advance(now);
        // Each pass drains what the client asked; doing it may tell the client more (a send on
        // a connection not open is broken at once), and an end lets a queued request start.
        while self.failure.is_none() {
            let mut any = false;
            while let Some(io) = self.client.next_io() {
                any = true;
                self.io(io);
                if self.failure.is_some() {
                    return;
                }
            }
            while let Some(event) = self.client.next_event() {
                if self.told.len() >= EFFECT_LIMIT {
                    self.fail("HTTP driver result queue full");
                    return;
                }
                any = true;
                if event.ends() {
                    self.running.remove(&event.request());
                }
                self.report(Told::Event(event));
                if self.failure.is_some() {
                    return;
                }
            }
            // A collector acknowledging a body can reopen its receive window.
            // Drain those asks before arming the timer and going to sleep.
            if !self.told.is_empty() {
                report(self);
            }
            if !self.fill() && !any {
                break;
            }
        }
        if self.failure.is_some() {
            return;
        }
        self.arm();
        if self.failure.is_none() {
            out.append(&mut self.effects);
        }
    }

    /// The first of the client's deadline and the askers' own.
    fn due(&self) -> Option<Duration> {
        let asked = self.running.values().chain(self.queued.iter().map(|(_, _, until)| until)).filter_map(|it| *it).min();
        match (self.client.next_deadline(), asked) {
            (Some(a), Some(b)) => Some(a.min(b)),
            (Some(due), None) | (None, Some(due)) => Some(due),
            (None, None) => None,
        }
    }

    /// A timer for the next deadline, unless one in flight comes first: a driver's clock
    /// reaches a deadline only through an effect due then (the simulation's does not move
    /// otherwise), and a poll's wait ends at it ([`Loop::deadline`]).
    fn arm(&mut self) {
        #[cfg(test)]
        if self.plant == Plant::NoDeadline {
            return;
        }
        let Some(due) = self.due() else { return };
        if self.armed.is_some_and(|armed| armed <= due) {
            return;
        }
        let Some(tag) = self.tag(Op::Timer { due }) else { return };
        self.effects.push(Effect::Timer { after: due.saturating_sub(self.now), tag });
        self.armed = Some(due);
    }

    /// Until when a poll of the driver may wait: the armed deadline, or none.
    pub fn deadline(&self) -> effects::wait::Deadline {
        #[cfg(test)]
        if self.plant == Plant::NoDeadline {
            return effects::wait::Deadline::NEVER;
        }
        self.armed.map_or(effects::wait::Deadline::NEVER, effects::wait::Deadline::at)
    }

    /// What it has to tell, in order.
    pub fn next_told(&mut self) -> Option<Told<'a>> {
        self.told.pop_front()
    }

    fn hangup(&mut self, conn: Conn) {
        let Some(tag) = self.tag(Op::Hangup) else { return };
        self.effects.push(Effect::Hangup { conn, tag });
    }

    fn opening(&self, conn: ConnId) -> bool {
        matches!(self.conns.get(&conn), Some(Slot::Opening))
    }

    fn open(&self, conn: ConnId) -> Option<Conn> {
        match self.conns.get(&conn) {
            Some(Slot::Open { socket, .. }) => Some(*socket),
            Some(Slot::Opening) | None => None,
        }
    }

    /// `conn`'s receive buffer, taken for its next receive (empty while one is in flight).
    fn take_recv(&mut self, conn: ConnId) -> Option<(Conn, std::vec::Vec<u8>)> {
        match self.conns.get_mut(&conn) {
            Some(Slot::Open { socket, recv, .. }) => Some((*socket, mem::take(recv))),
            Some(Slot::Opening) | None => None,
        }
    }

    /// `conn`'s send buffer, taken for its next send.
    fn take_send(&mut self, conn: ConnId) -> Option<(Conn, std::vec::Vec<u8>)> {
        match self.conns.get_mut(&conn) {
            Some(Slot::Open { socket, send, .. }) => Some((*socket, mem::take(send))),
            Some(Slot::Opening) | None => None,
        }
    }

    /// `buffer`, cleared, back as `conn`'s next receive's; dropped when `conn` is gone.
    fn keep_recv(&mut self, conn: ConnId, mut buffer: std::vec::Vec<u8>) {
        if buffer.capacity() > RECV_MOST {
            return;
        }
        if let Some(Slot::Open { recv, .. }) = self.conns.get_mut(&conn) {
            buffer.clear();
            *recv = buffer;
        }
    }

    /// `buffer`, cleared, back as `conn`'s next send's; dropped when `conn` is gone.
    fn keep_send(&mut self, conn: ConnId, mut buffer: std::vec::Vec<u8>) {
        if buffer.capacity() > crate::WINDOW {
            return;
        }
        if let Some(Slot::Open { send, .. }) = self.conns.get_mut(&conn) {
            buffer.clear();
            *send = buffer;
        }
    }

    /// The resolver's completion owns the remaining addresses. A literal has none.
    fn connect(&mut self, conn: ConnId, at: SocketAddr, rest: std::vec::IntoIter<SocketAddr>, tried: String<SharedAlloc<'a>>) {
        let Some(tag) = self.tag(Op::Connect { conn, at, rest, tried }) else { return };
        self.effects.push(Effect::Connect { at: Address::Tcp(at), options: blaze_core::sockopt::Tcp::DEFAULT, tag });
    }

    /// Why `what` on `conn` was not asked of the system.
    fn not_open(&self, conn: ConnId, what: &str) -> String<SharedAlloc<'a>> {
        blaze_own::text::format(self.alloc, core::format_args!(
            "{conn:?} is not open in blaze-http's driver: a {what} asked before its connect completed or after its close (the client's driver contract)"
        ))
    }

    fn driver_error(&self, url: String<SharedAlloc<'a>>, why: &str) -> Error<'a> {
        Error {
            url,
            kind: Kind::Io {
                step: crate::Step::Head,
                host: self.text("HTTP driver"),
                port: 0,
                why: crate::IoWhy::System(self.text(why)),
            },
        }
    }

    /// Does `io`, the client's ask.
    fn io(&mut self, io: Io<'a>) {
        match io {
            Io::Connect { conn, host, port } => {
                if let Err(refused) = self.conns.try_insert(conn, Slot::Opening) {
                    self.failure = Some(IoError(std::format!("HTTP driver tracking connection: {}", refused.why)));
                    return;
                }
                match host.parse::<IpAddr>() {
                    Ok(ip) => {
                        self.connect(conn, SocketAddr::new(ip, port), std::vec::Vec::new().into_iter(), String::new_in(self.alloc));
                    }
                    Err(_) => {
                        let Some(tag) = self.tag(Op::Resolve { conn, connect: true }) else { return };
                        // A copy into the `std` string `Effect::Resolve` carries: it goes when
                        // blaze-core's effects take a named allocator.
                        self.effects.push(Effect::Resolve { name: std::string::String::from(host.as_str()), port, tag });
                    }
                }
            }
            Io::Resolve { conn, host } => {
                if !self.conns.contains_key(&conn)
                    && let Err(refused) = self.conns.try_insert(conn, Slot::Opening)
                {
                    self.failure = Some(IoError(std::format!("HTTP driver tracking resolution: {}", refused.why)));
                    return;
                }
                let Some(tag) = self.tag(Op::Resolve { conn, connect: false }) else { return };
                // The copy into `std`, as for a connect's name above.
                self.effects.push(Effect::Resolve { name: std::string::String::from(host.as_str()), port: 0, tag });
            }
            Io::Send { conn, bytes } => match self.take_send(conn) {
                Some((socket, mut out)) => {
                    // A copy of the client's bytes into the connection's `std` send buffer, which
                    // `Effect::Send` carries (grown once, reused): it goes when blaze-core's
                    // effects take a named allocator.
                    if out.try_reserve(bytes.len()).is_err() {
                        let why = self.text("HTTP send buffer allocation failed");
                        self.client.complete(Completion::Broken { conn, why });
                        return;
                    }
                    out.extend_from_slice(bytes.as_slice());
                    let Some(tag) = self.tag(Op::Send { conn }) else { return };
                    self.effects.push(Effect::Send { conn: socket, bytes: out, tag });
                }
                None => {
                    let why = self.not_open(conn, "send");
                    self.client.complete(Completion::Broken { conn, why });
                }
            },
            Io::Recv { conn } => match self.take_recv(conn) {
                Some((socket, into)) => {
                    let Some(tag) = self.tag(Op::Recv { conn }) else { return };
                    self.effects.push(Effect::Recv { conn: socket, most: RECV_MOST, into, tag });
                }
                None => {
                    let why = self.not_open(conn, "receive");
                    self.client.complete(Completion::Broken { conn, why });
                }
            },
            Io::Close { conn } => {
                // What is in flight on it completes later, into nothing: its id is not reused.
                if let Some(Slot::Open { socket, .. }) = self.conns.remove(&conn) {
                    self.hangup(socket);
                }
            }
        }
    }

    /// Takes the completion of one of this loop's effects ([`Loop::owns`]).
    pub fn complete(&mut self, completion: effects::Completion) {
        if self.failure.is_some() {
            return;
        }
        let effects::Completion { tag, done } = completion;
        let Some(op) = self.flying.remove(&tag.0) else {
            self.fail("HTTP driver received an unknown or repeated effect tag");
            return;
        };
        #[cfg(test)]
        if let (Plant::DropCompletion { nth }, Op::Recv { .. }) = (self.plant, &op) {
            self.reads += 1;
            if self.reads == nth {
                return;
            }
        }
        match (op, crate::NetDone::classify(done)) {
            (Op::Resolve { conn, connect: true }, done) => {
                if !self.opening(conn) {
                    // Closed while it resolved.
                    return;
                }
                let why = match done {
                    NetDone::Resolved(at) if at.len() > ADDRESS_LIMIT => self.text("too many resolved addresses"),
                    NetDone::Resolved(at) => {
                        let mut rest = at.into_iter();
                        if let Some(first) = rest.next() {
                            return self.connect(conn, first, rest, String::new_in(self.alloc));
                        }
                        self.text("the name resolved to no address")
                    }
                    NetDone::Unresolved(unresolved) => blaze_own::text::format(self.alloc, core::format_args!("{unresolved}")),
                    NetDone::Failed(error) => self.text(&error.0),
                    NetDone::Other(_) | NetDone::Bound { .. } | NetDone::Datagrams(_)
                        | NetDone::SentDatagrams(_) | NetDone::DatagramsFailed { .. } | NetDone::Fired
                        | NetDone::Accepted(_) | NetDone::Read(_) | NetDone::Connected(_)
                        | NetDone::Sent(_) | NetDone::Broken(_) | NetDone::HungUp => {
                        self.text("unexpected completion resolving HTTP connection")
                    }
                };
                self.conns.remove(&conn);
                self.client.complete(Completion::ConnectFailed { conn, why });
            }
            (Op::Resolve { conn, connect: false }, done) => {
                if !self.conns.contains_key(&conn) {
                    return;
                }
                let completion = match done {
                    NetDone::Resolved(at) if at.len() > ADDRESS_LIMIT => {
                        Completion::ResolveFailed { conn, why: self.text("too many resolved addresses") }
                    }
                    NetDone::Resolved(at) => {
                        let mut addresses = Scratch::new(self.alloc);
                        if let Err(why) = addresses.try_extend_from_iter(at.iter().map(SocketAddr::ip)) {
                            self.failure = Some(IoError(std::format!("HTTP proxy resolution: {why}")));
                            return;
                        }
                        Completion::Resolved { conn, addresses }
                    }
                    NetDone::Unresolved(unresolved) => Completion::ResolveFailed {
                        conn,
                        why: blaze_own::text::format(self.alloc, core::format_args!("{unresolved}")),
                    },
                    NetDone::Failed(error) => Completion::ResolveFailed { conn, why: self.text(&error.0) },
                    NetDone::Other(_) | NetDone::Bound { .. } | NetDone::Datagrams(_)
                        | NetDone::SentDatagrams(_) | NetDone::DatagramsFailed { .. } | NetDone::Fired
                        | NetDone::Accepted(_) | NetDone::Read(_) | NetDone::Connected(_)
                        | NetDone::Sent(_) | NetDone::Broken(_) | NetDone::HungUp => {
                        Completion::ResolveFailed { conn, why: self.text("unexpected proxy resolve completion") }
                    }
                };
                self.client.complete(completion);
            }
            (Op::Connect { conn, at, mut rest, mut tried }, done) => match done {
                NetDone::Connected(socket) => {
                    if self.opening(conn) {
                        let open = Slot::Open { socket, recv: std::vec::Vec::new(), send: std::vec::Vec::new() };
                        self.conns.insert(conn, open);
                        self.client.complete(Completion::Connected { conn });
                    } else {
                        // Closed while it connected: the socket goes.
                        self.hangup(socket);
                    }
                }
                NetDone::Failed(error) => {
                    if !self.opening(conn) {
                        return;
                    }
                    if !tried.is_empty() {
                        tried.push_str("; ");
                    }
                    // Bound diagnostics per address, including driver-supplied error text.
                    blaze_own::text::format_into(&mut tried, core::format_args!("{at}: {:.256}", error.0));
                    if let Some(next) = rest.next() {
                        self.connect(conn, next, rest, tried);
                    } else {
                        self.conns.remove(&conn);
                        self.client.complete(Completion::ConnectFailed { conn, why: tried });
                    }
                }
                NetDone::Other(_) | NetDone::Bound { .. } | NetDone::Datagrams(_)
                    | NetDone::SentDatagrams(_) | NetDone::DatagramsFailed { .. } | NetDone::Fired
                    | NetDone::Accepted(_) | NetDone::Read(_) | NetDone::Sent(_)
                    | NetDone::Broken(_) | NetDone::HungUp | NetDone::Resolved(_) | NetDone::Unresolved(_) => {
                    self.conns.remove(&conn);
                    let why = self.text("unexpected HTTP connect completion");
                    self.client.complete(Completion::ConnectFailed { conn, why });
                }
            },
            (Op::Send { conn }, done) => {
                if self.open(conn).is_none() {
                    return;
                }
                let completion = match done {
                    NetDone::Sent(spent) => {
                        self.keep_send(conn, spent);
                        Completion::Sent { conn }
                    }
                    NetDone::Broken(error) | NetDone::Failed(error) => Completion::Broken { conn, why: self.text(&error.0) },
                    NetDone::Other(_) | NetDone::Bound { .. } | NetDone::Datagrams(_)
                        | NetDone::SentDatagrams(_) | NetDone::DatagramsFailed { .. } | NetDone::Fired
                        | NetDone::Accepted(_) | NetDone::Read(_) | NetDone::Connected(_)
                        | NetDone::HungUp | NetDone::Resolved(_) | NetDone::Unresolved(_) => {
                        Completion::Broken { conn, why: self.text("unexpected HTTP send completion") }
                    }
                };
                self.client.complete(completion);
            }
            (Op::Recv { conn }, done) => {
                if self.open(conn).is_none() {
                    return;
                }
                match done {
                    // Lent to the client, then back as the connection's next receive's buffer:
                    // empty means the peer closed.
                    NetDone::Read(bytes) if bytes.len() > RECV_MOST => {
                        let why = self.text("HTTP receive exceeded the requested size");
                        self.client.complete(Completion::Broken { conn, why });
                    }
                    NetDone::Read(bytes) => {
                        self.client.received(conn, &bytes);
                        self.keep_recv(conn, bytes);
                    }
                    NetDone::Broken(error) | NetDone::Failed(error) => {
                        let why = self.text(&error.0);
                        self.client.complete(Completion::Broken { conn, why });
                    }
                    NetDone::Other(_) | NetDone::Bound { .. } | NetDone::Datagrams(_)
                        | NetDone::SentDatagrams(_) | NetDone::DatagramsFailed { .. } | NetDone::Fired
                        | NetDone::Accepted(_) | NetDone::Sent(_) | NetDone::Connected(_)
                        | NetDone::HungUp | NetDone::Resolved(_) | NetDone::Unresolved(_) => {
                        let why = self.text("unexpected HTTP receive completion");
                        self.client.complete(Completion::Broken { conn, why });
                    }
                }
            }
            // A hangup's one failure is a socket already gone, which is what it asked.
            (Op::Hangup, NetDone::HungUp | NetDone::Failed(_)) => {}
            (Op::Timer { due }, NetDone::Fired) => {
                if self.armed == Some(due) {
                    self.armed = None;
                }
            }
            (Op::Sleep { key }, NetDone::Fired) => {
                if self.told.len() < EFFECT_LIMIT {
                    self.report(Told::Woke(key));
                } else {
                    self.fail("HTTP driver result queue full on wake");
                }
            }
            (Op::Hangup, NetDone::Other(_) | NetDone::Bound { .. } | NetDone::Datagrams(_)
                | NetDone::SentDatagrams(_) | NetDone::DatagramsFailed { .. } | NetDone::Fired
                | NetDone::Read(_) | NetDone::Accepted(_) | NetDone::Connected(_) | NetDone::Sent(_)
                | NetDone::Broken(_) | NetDone::Resolved(_) | NetDone::Unresolved(_))
            | (Op::Timer { .. } | Op::Sleep { .. },
                NetDone::Other(_) | NetDone::Read(_) | NetDone::Accepted(_) | NetDone::Connected(_)
                    | NetDone::Sent(_) | NetDone::Broken(_) | NetDone::HungUp | NetDone::Resolved(_)
                    | NetDone::Unresolved(_) | NetDone::Bound { .. } | NetDone::Datagrams(_)
                    | NetDone::SentDatagrams(_) | NetDone::DatagramsFailed { .. } | NetDone::Failed(_)) => {
                self.fail("unexpected HTTP timer or hangup completion");
            }
        }
    }
}

/// Maximum payload size accepted by [`Handle::send_udp`] (fits a `BLZP` `HAVE` datagram).
pub const MAX_UDP_PAYLOAD: usize = 1040;
/// Fixed byte size forwarded as [`FetchEvent::Datagram`] (matches a `BLZP` `HAS` datagram).
pub const MAX_UDP_REPLY: usize = 24;

/// Tag space for the shared UDP probe socket on the fetch driver thread (disjoint from the WAN
/// loop at `0..TAGS` and the optional LAN peer loop at `TAGS..2*TAGS`).
const UDP_BASE: u64 = 2 * TAGS;
const TAG_UDP_BIND: Tag = Tag(UDP_BASE);
const TAG_UDP_RECV: Tag = Tag(UDP_BASE + 1);
const TAG_UDP_SEND_BASE: u64 = UDP_BASE + 2;
/// What one receive on the probe socket takes at once.
const PROBE_SLOTS: Slots = Slots { most: 16, size: 64 };

/// One request's answer, collected whole on the driver's thread ([`Handle::fetch`]).
pub enum Fetched<'a> {
    /// `url` answered (after redirects) with `status`, `headers` and all of `body`.
    Answered {
        url: String<SharedAlloc<'a>>,
        status: u16,
        headers: Vec<(String<SharedAlloc<'a>>, String<SharedAlloc<'a>>), SharedAlloc<'a>>,
        body: Vec<u8, SharedAlloc<'a>>,
    },
    Failed(Error<'a>),
    /// The asker's deadline passed first.
    TimedOut,
}

impl fmt::Debug for Fetched<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Answered { status, body, .. } => f.debug_struct("Answered")
                .field("status", status).field("body_len", &body.len()).finish_non_exhaustive(),
            Self::Failed(error) => f.debug_tuple("Failed").field(error).finish(),
            Self::TimedOut => f.write_str("TimedOut"),
        }
    }
}

/// Unified event delivered by a [`Handle`] spawned with [`Handle::spawn_with_peer`].
#[derive(Debug)]
pub enum FetchEvent {
    /// An HTTP answer (from either WAN or LAN peer) for `key`.
    Http { key: u64, fetched: Fetched<'static> },
    /// A fixed-size UDP reply datagram received on the shared probe socket.
    Datagram { from: SocketAddr, bytes: [u8; MAX_UDP_REPLY] },
    /// The probe socket failed, told once: from now on nothing is sent or received on it
    /// ([`Handle::send_udp`] sends nothing). Whether to go on without LAN probing, and to say
    /// so, is the receiver's to decide; the driver never turns probing off unsaid.
    ProbeStopped { why: ProbeStopped },
}

/// Why the probe socket stopped ([`FetchEvent::ProbeStopped`]): blaze-core's error, naming the
/// socket, its address, the peer where one was asked and the error number.
#[derive(Clone, PartialEq, Eq, Debug)] // clone: an error
pub enum ProbeStopped {
    /// A receive on it failed.
    Recv(DgramError),
    /// A probe's send from it failed.
    Send(DgramError),
}

impl fmt::Display for ProbeStopped {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ProbeStopped::Recv(error) => write!(f, "the LAN probe socket's receive failed: {error}"),
            ProbeStopped::Send(error) => write!(f, "a LAN probe's send failed: {error}"),
        }
    }
}

impl core::error::Error for ProbeStopped {}

/// Optional LAN peer HTTP client + shared UDP probe socket driven on the same `blaze-core`
/// native driver thread as the primary WAN [`Loop`]. The peer's tables are in its client's
/// allocator.
pub struct PeerDriver {
    /// Plain-HTTP LAN peer client (caller configures `redirects: 0` and `Proxies::none(..)`).
    pub client: Client<'static>,
    /// Local UDP address to bind for non-blocking peer probes; `None` is the caller's "no
    /// probing". A bind that fails fails the spawn ([`SpawnError::UdpBind`]).
    pub udp_bind: Option<SocketAddr>,
    /// Unified unbounded channel receiving both WAN/peer HTTP answers and UDP datagrams.
    pub events: Sender<FetchEvent>,
}

/// Why [`Handle::spawn`] or [`Handle::spawn_with_peer`] did not start its driver thread.
#[derive(Debug)]
pub enum SpawnError {
    /// The system refused the thread.
    Thread(std::io::Error),
    /// blaze-core's native driver could not be made on the thread.
    Driver(std::io::Error),
    /// blaze-core's native driver gives no waker: an asker could not end its wait.
    NoWaker,
    /// The thread ended before it made its driver.
    Ended,
    /// The thread said nothing within [`START_WAIT`].
    TimedOut(Unanswered),
    /// The LAN probe socket could not be bound at `at` ([`PeerDriver::udp_bind`]). The caller
    /// decides: it may spawn again with `udp_bind: None`, and say that LAN probing is off and
    /// why.
    UdpBind { at: SocketAddr, why: UdpBindWhy },
}

/// Why the probe socket's bind failed ([`SpawnError::UdpBind`]).
#[derive(Clone, PartialEq, Eq, Debug)] // clone: an error
pub enum UdpBindWhy {
    /// The system refused it, as blaze-core said (an address in use, an option refused, no UDP
    /// in this sandbox).
    Refused(IoError),
    /// blaze-core's driver told no completion of the bind within `within`.
    Unanswered { within: Duration },
}

impl fmt::Display for UdpBindWhy {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            UdpBindWhy::Refused(error) => write!(f, "{error}"),
            UdpBindWhy::Unanswered { within } => write!(f, "blaze-core's driver told no completion of the bind in {within:?}"),
        }
    }
}

impl fmt::Display for SpawnError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            SpawnError::Thread(error) => write!(f, "starting blaze-http's driver thread: {error}"),
            SpawnError::Driver(error) => write!(f, "making blaze-core's native driver on blaze-http's driver thread: {error}"),
            SpawnError::NoWaker => f.write_str("blaze-core's native driver gives no waker: an asker could not end its wait"),
            SpawnError::Ended => f.write_str("blaze-http's driver thread ended before it made its driver"),
            SpawnError::TimedOut(unanswered) => write!(f, "{unanswered}"),
            SpawnError::UdpBind { at, why } => write!(f, "binding blaze-http's LAN probe socket at {at}: {why}"),
        }
    }
}

impl core::error::Error for SpawnError {}

/// Inline UDP send packet (no heap allocation per probe).
struct UdpOut {
    targets: [Option<SocketAddr>; 2],
    len: u16,
    bytes: [u8; MAX_UDP_PAYLOAD],
}

/// Where a collected request's [`Fetched`] answer goes.
enum CollectTo {
    Direct(Sender<(u64, Fetched<'static>)>),
    Unified,
}

/// What an asker of a [`Handle`] gets its request's events by.
enum Asker {
    Events(Sender<Event<'static>>),
    /// Collect directly in the outgoing answer once its head arrives.
    Collect { key: u64, to: CollectTo, response: Option<Fetched<'static>> },
}

/// What a [`Handle`]'s askers post to its thread.
enum Message {
    /// `within`: from when the thread takes it, on the driver's clock, so it is never early.
    Ask { id: RequestId, request: Request<'static>, within: Option<Duration>, asker: Asker },
    /// Unified WAN or LAN peer fetch tracked by `key` so it can be cancelled via [`Message::CancelKey`].
    AskPeer { id: RequestId, key: u64, peer: bool, request: Request<'static>, within: Duration },
    Consumed { id: RequestId, bytes: usize },
    Cancel { id: RequestId },
    CancelKey { key: u64 },
    SendUdp(UdpOut),
    Sleep { after: Duration, woke: Sender<()> },
    Stop,
}

type Inbox = mailbox::Inbox<Message>;

/// What a [`Handle`]'s askers and its thread share: the inbox, and the client's retry count as
/// the thread last read it ([`Handle::retries`]).
struct Shared {
    inbox: Inbox,
    /// [`Retries::idempotent`], of the WAN client and the LAN peer's together.
    retries: AtomicU64,
}

/// The askers' side of a [`Handle`]; its drop stops the thread.
struct Owner {
    shared: Arc<Shared, SharedAlloc<'static>>,
    ids: AtomicU64,
}

impl Drop for Owner {
    fn drop(&mut self) {
        self.shared.inbox.post(Message::Stop);
    }
}

/// A [`Loop`] on the native driver, on a thread of its own, asked from any thread; cheap to
/// clone. The last clone dropped stops it, and every answer still waiting reads its end.
#[derive(Clone)] // clone: a handle on the one thread, once per asker
pub struct Handle {
    owner: Arc<Owner, SharedAlloc<'static>>,
}

impl Handle {
    /// Starts the thread driving `client`, at most `most` requests in it at once. The handle's
    /// own tables are in the client's allocator.
    pub fn spawn(client: Client<'static>, most: usize) -> Result<Handle, SpawnError> {
        Self::spawn_inner(client, most, None)
    }

    /// Starts the thread driving `wan`, a second LAN peer [`Loop`], and, with
    /// [`PeerDriver::udp_bind`], a non-blocking UDP probe socket on the same single
    /// `blaze-core` native driver. The socket is bound on the thread before this returns: a
    /// bind that fails is [`SpawnError::UdpBind`], and a receive that fails later is
    /// [`FetchEvent::ProbeStopped`].
    pub fn spawn_with_peer(wan: Client<'static>, most: usize, peer: PeerDriver) -> Result<Handle, SpawnError> {
        Self::spawn_inner(wan, most, Some(peer))
    }

    fn spawn_inner(client: Client<'static>, most: usize, peer: Option<PeerDriver>) -> Result<Handle, SpawnError> {
        let alloc = client.alloc();
        let (ready_to, ready) = chan::bounded::<Result<Arc<Shared, SharedAlloc<'static>>, SpawnError>>(1);
        // `send`s to `ready_to` below that fail find the spawner gone: it stopped waiting
        // (`START_WAIT`) and returned its own error.
        let thread = crate::driver_thread("blaze-http h1").spawn(move || {
            // No file effect is asked: the root is never read.
            let start = || {
                let mut driver = effects::native(std::path::Path::new("/"), 1).map_err(SpawnError::Driver)?;
                let waker = driver.waker().ok_or(SpawnError::NoWaker)?;
                let peer = peer.map(|cfg| PeerState::new(&mut driver, cfg, most)).transpose()?;
                Ok((driver, waker, peer))
            };
            let (mut driver, waker, peer) = match start() {
                Ok(started) => started,
                Err(error) => {
                    mailbox::deliver(&ready_to, Err(error));
                    return;
                }
            };
            let shared = Arc::new_in(Shared { inbox: Inbox::new(waker), retries: AtomicU64::new(0) }, alloc);
            if ready_to.send(Ok(Arc::clone(&shared))).is_err() {
                return;
            }
            drop(ready_to);
            serve_with_peer(&mut driver, Loop::new(client, 0, most), peer, &shared);
        });
        if let Err(error) = thread {
            return Err(SpawnError::Thread(error));
        }
        let shared = match mailbox::answer("blaze-http's driver thread to make its driver", &ready, START_WAIT) {
            Ok(Some(made)) => made?,
            Ok(None) => return Err(SpawnError::Ended),
            Err(unanswered) => return Err(SpawnError::TimedOut(unanswered)),
        };
        let owner = Owner { shared, ids: AtomicU64::new(0) };
        Ok(Handle { owner: Arc::new_in(owner, alloc) })
    }

    fn id(&self) -> RequestId {
        RequestId(self.owner.ids.fetch_add(1, Ordering::Relaxed))
    }

    /// How many requests the thread's clients have asked again (the WAN client's and the LAN
    /// peer's together), as of the thread's last turn.
    pub fn retries(&self) -> Retries {
        Retries { idempotent: self.owner.shared.retries.load(Ordering::Relaxed) }
    }

    /// Starts `request`: its events come from the [`Answer`].
    pub fn ask(&self, request: Request<'static>) -> Answer {
        let id = self.id();
        // Not bounded: the body's pieces in it are held to the client's window
        // ([`crate::WINDOW`]) ahead of what the asker took.
        let (events, from_loop) = chan::unbounded();
        self.owner.shared.inbox.post(Message::Ask { id, request, within: None, asker: Asker::Events(events) });
        Answer { id, from_loop, shared: Arc::clone(&self.owner.shared), taken: 0, over: false }
    }

    /// Starts `request`, collected whole on the driver's thread and handed to `to` as `key`'s
    /// [`Fetched`], [`Fetched::TimedOut`] once `within` passes first. `to` is an unbounded
    /// channel (`blaze_core::chan::unbounded`). A full bounded channel loses the reply.
    /// Whole-response collection accepts at most 1 GiB, or the request's smaller limit.
    pub fn fetch(&self, request: Request<'static>, within: Duration, key: u64, to: &Sender<(u64, Fetched<'static>)>) {
        let id = self.id();
        let asker = Asker::Collect { key, to: CollectTo::Direct(to.clone()), response: None };
        self.owner.shared.inbox.post(Message::Ask { id, request, within: Some(within), asker });
    }

    /// Starts a WAN or LAN peer request on a [`Handle`] spawned with [`Handle::spawn_with_peer`],
    /// delivering [`FetchEvent::Http`] to the unified event channel and enabling cancellation via
    /// [`Handle::cancel_fetch`]. Collection has the same 1 GiB ceiling as [`Handle::fetch`].
    pub fn fetch_for_race(&self, request: Request<'static>, within: Duration, key: u64, peer: bool) {
        let id = self.id();
        self.owner.shared.inbox.post(Message::AskPeer { id, key, peer, request, within });
    }

    /// Cancels an in-flight request previously started with [`Handle::fetch_for_race`].
    pub fn cancel_fetch(&self, key: u64) {
        self.owner.shared.inbox.post(Message::CancelKey { key });
    }

    /// Sends `payload` (at most [`MAX_UDP_PAYLOAD`] bytes) to up to two UDP destinations on the
    /// shared probe socket. Sends nothing on a handle with no probe socket (`udp_bind: None`,
    /// or [`Handle::spawn`]) or one whose socket stopped ([`FetchEvent::ProbeStopped`], told
    /// once), and nothing for an empty or too long payload or no target.
    pub fn send_udp(&self, targets: &[SocketAddr], payload: &[u8]) {
        let Ok(len) = u16::try_from(payload.len()) else { return };
        if payload.is_empty() || payload.len() > MAX_UDP_PAYLOAD {
            return;
        }
        let mut bytes = [0u8; MAX_UDP_PAYLOAD];
        let Some(dst) = bytes.get_mut(..payload.len()) else { return };
        dst.copy_from_slice(payload);
        let t0 = targets.first().copied();
        let t1 = targets.get(1).copied();
        if t0.is_none() {
            return;
        }
        self.owner.shared.inbox.post(Message::SendUdp(UdpOut { targets: [t0, t1], len, bytes }));
    }

    /// A timer on the driver's clock: the receiver gets `()` once `after` has passed there, and
    /// reads its end ([`blaze_core::chan::RecvTimeoutError::Disconnected`]) if the driver stopped first. The
    /// caller's receive on it takes its own bound, as every wait does.
    pub fn sleep(&self, after: Duration) -> Receiver<()> {
        let (woke, waking) = chan::bounded(1);
        self.owner.shared.inbox.post(Message::Sleep { after, woke });
        waking
    }
}

/// One request's events, as they come.
pub struct Answer {
    id: RequestId,
    from_loop: Receiver<Event<'static>>,
    shared: Arc<Shared, SharedAlloc<'static>>,
    /// The bytes of the last piece of the body handed out, said taken at the next ask.
    taken: usize,
    /// Whether its last event (`Done` or `Failed`) came.
    over: bool,
}

impl Answer {
    /// The request's next event, waiting at most `within` on this thread ([`NEXT_EVENT`] in
    /// [`Unanswered::TimedOut`] once it passes; the request goes on, and the next call waits
    /// again); `Ok(None)` when the driver stopped first (its handle dropped, or its thread
    /// panicked), which no deadline of the client's can then end.
    pub fn next(&mut self, within: Duration) -> Result<Option<Event<'static>>, Unanswered> {
        if self.taken > 0 {
            let bytes = mem::take(&mut self.taken);
            self.shared.inbox.post(Message::Consumed { id: self.id, bytes });
        }
        let Some(event) = mailbox::answer(NEXT_EVENT, &self.from_loop, within)? else { return Ok(None) };
        match &event {
            Event::Body { bytes, .. } => self.taken = bytes.len(),
            Event::Done { .. } | Event::Failed { .. } => self.over = true,
            Event::Head { .. } => {}
        }
        Ok(Some(event))
    }
}

impl Drop for Answer {
    fn drop(&mut self) {
        if !self.over {
            self.shared.inbox.post(Message::Cancel { id: self.id });
        }
    }
}

/// The probe socket, as the thread holds it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum UdpState {
    /// None was asked (`udp_bind: None`).
    Off,
    Ready { sock: Dgram },
    /// It failed, and [`FetchEvent::ProbeStopped`] was told; still bound until the thread stops.
    Stopped { sock: Dgram },
}

struct PeerState {
    peer_loop: Loop<'static>,
    events: Sender<FetchEvent>,
    key_to_req: BTreeMap<u64, (bool, RequestId), SharedAlloc<'static>>,
    udp: UdpState,
    next_send_tag: u64,
}

impl PeerState {
    /// The peer's loop, and its probe socket bound on `driver` ([`bind_probe`]) when `cfg` asks
    /// for one: a bind that fails is [`SpawnError::UdpBind`].
    fn new(driver: &mut impl Driver, cfg: PeerDriver, most: usize) -> Result<PeerState, SpawnError> {
        let alloc = cfg.client.alloc();
        let udp = match cfg.udp_bind {
            Some(at) => UdpState::Ready { sock: bind_probe(driver, at).map_err(|why| SpawnError::UdpBind { at, why })? },
            None => UdpState::Off,
        };
        Ok(PeerState {
            peer_loop: Loop::new(cfg.client, TAGS, most),
            events: cfg.events,
            key_to_req: BTreeMap::new_in(alloc),
            udp,
            next_send_tag: TAG_UDP_SEND_BASE,
        })
    }

    /// The probe socket's first receive, when it has one.
    fn first_recv(&self, effects: &mut std::vec::Vec<Effect>) {
        if let UdpState::Ready { sock } = self.udp {
            effects.push(Effect::RecvFrom { sock, into: Batch::new(), slots: PROBE_SLOTS, tag: TAG_UDP_RECV });
        }
    }

    /// `out` sent from the probe socket while it is ready; nothing once it stopped or with none.
    fn send(&mut self, out: &UdpOut, effects: &mut std::vec::Vec<Effect>) {
        let UdpState::Ready { sock } = self.udp else { return };
        let len = usize::from(out.len);
        let Some(payload) = out.bytes.get(..len) else { return };
        for dest in out.targets.into_iter().flatten() {
            let mut batch = Batch::new();
            batch.push(dest, Ecn::NotEct, payload);
            let tag = Tag(self.next_send_tag);
            let Some(next) = self.next_send_tag.checked_add(1) else {
                self.probe_fault(false, "UDP send tags exhausted");
                return;
            };
            self.next_send_tag = next;
            effects.push(Effect::SendTo { sock, batch, tag });
        }
    }

    /// Takes a completion of the probe socket's (a tag from `UDP_BASE`): a receive's
    /// datagrams go to `events` and the next receive is asked; a failed receive or send stops
    /// probing, told once ([`FetchEvent::ProbeStopped`]).
    fn udp_done(&mut self, completion: effects::Completion, effects: &mut std::vec::Vec<Effect>) {
        let effects::Completion { tag, done } = completion;
        let why = match (tag == TAG_UDP_RECV, crate::NetDone::classify(done)) {
            (true, NetDone::Datagrams(mut batch)) => {
                if crate::check_batch(&batch, PROBE_SLOTS).is_none() {
                    self.probe_fault(true, "invalid LAN probe receive batch");
                    return;
                }
                for (head, raw) in batch.each() {
                    // A datagram of another size is no `HAS` reply: not this probe's answer.
                    if let Ok(arr) = <&[u8; MAX_UDP_REPLY]>::try_from(raw) {
                        mailbox::try_deliver(&self.events, FetchEvent::Datagram { from: head.peer, bytes: *arr });
                    }
                }
                batch.clear();
                if let UdpState::Ready { sock } = self.udp {
                    effects.push(Effect::RecvFrom { sock, into: batch, slots: PROBE_SLOTS, tag: TAG_UDP_RECV });
                }
                return;
            }
            (true, NetDone::DatagramsFailed { error, .. }) => ProbeStopped::Recv(*error),
            (false, NetDone::SentDatagrams(_)) => return,
            (false, NetDone::DatagramsFailed { error, .. }) => ProbeStopped::Send(*error),
            (true, NetDone::SentDatagrams(_))
            | (false, NetDone::Datagrams(_))
            | (true | false, NetDone::Other(_) | NetDone::Read(_) | NetDone::Accepted(_)
                | NetDone::Connected(_) | NetDone::Sent(_) | NetDone::Broken(_) | NetDone::HungUp
                | NetDone::Resolved(_) | NetDone::Unresolved(_) | NetDone::Bound { .. } | NetDone::Fired
                | NetDone::Failed(_)) => {
                self.probe_fault(tag == TAG_UDP_RECV, "unexpected LAN probe completion");
                return;
            }
        };
        self.stop_probing(why);
    }

    fn probe_fault(&mut self, recv: bool, why: &str) {
        let UdpState::Ready { sock } = self.udp else { return };
        let error = DgramError { sock, local: None, peer: None, errno: None, why: why.into() };
        self.stop_probing(if recv { ProbeStopped::Recv(error) } else { ProbeStopped::Send(error) });
    }

    /// Probing stops for `why`, told once on `events`.
    fn stop_probing(&mut self, why: ProbeStopped) {
        if let UdpState::Ready { sock } = self.udp {
            self.udp = UdpState::Stopped { sock };
            mailbox::try_deliver(&self.events, FetchEvent::ProbeStopped { why });
        }
    }
}

fn udp_probe_options() -> DgramOptions {
    DgramOptions {
        tuning: UdpOptions {
            broadcast: SockAsk::WhereAvailable(true),
            multicast_ttl: SockAsk::WhereAvailable(1),
            multicast_loop: SockAsk::WhereAvailable(true),
            ..UdpOptions::DEFAULT
        },
        ..DgramOptions::default()
    }
}

/// The probe socket bound at `at` on `driver`, its completion waited for to [`BIND_WAIT`] on
/// the driver's clock, before anything else is asked of the driver.
fn bind_probe(driver: &mut impl Driver, at: SocketAddr) -> Result<Dgram, UdpBindWhy> {
    // `std` vectors: `Driver::submit` and `Driver::poll` take them.
    let mut asked = std::vec::Vec::new();
    asked.push(Effect::Bind { at, options: udp_probe_options(), tag: TAG_UDP_BIND });
    driver.submit(&mut asked);
    let until = effects::wait::Deadline::after(driver.now(), BIND_WAIT);
    let mut done = std::vec::Vec::new();
    loop {
        driver.poll(&mut done, until);
        if let Some(completion) = done.pop() {
            if !done.is_empty() || completion.tag != TAG_UDP_BIND {
                return Err(UdpBindWhy::Refused(IoError("unexpected LAN bind effect tag or count".into())));
            }
            return match crate::NetDone::classify(completion.done) {
                NetDone::Bound { sock, .. } => Ok(sock),
                NetDone::Failed(error) => Err(UdpBindWhy::Refused(error)),
                NetDone::Other(_) | NetDone::Read(_) | NetDone::Accepted(_) | NetDone::Connected(_)
                    | NetDone::Sent(_) | NetDone::Broken(_) | NetDone::HungUp | NetDone::Resolved(_)
                    | NetDone::Unresolved(_) | NetDone::Fired | NetDone::Datagrams(_)
                    | NetDone::SentDatagrams(_) | NetDone::DatagramsFailed { .. } => {
                    Err(UdpBindWhy::Refused(IoError("unexpected LAN bind completion".into())))
                }
            };
        }
        if until.passed(driver.now()) {
            return Err(UdpBindWhy::Unanswered { within: BIND_WAIT });
        }
    }
}

/// The thread's loop: the askers' messages in, the loop's effects out, its tellings to their
/// askers, until the handle is dropped.
#[cfg(test)]
fn serve(driver: &mut impl Driver, core: Loop<'static>, shared: &Shared) {
    serve_with_peer(driver, core, None, shared);
}

fn serve_with_peer(driver: &mut impl Driver, mut core: Loop<'static>, mut peer: Option<PeerState>, shared: &Shared) {
    let alloc = core.alloc;
    let mut askers: BTreeMap<RequestId, Asker, SharedAlloc<'static>> = BTreeMap::new_in(alloc);
    let mut sleeps: BTreeMap<u64, Sender<()>, SharedAlloc<'static>> = BTreeMap::new_in(alloc);
    let mut next_sleep = 0u64;
    let mut messages = Scratch::new(alloc);
    // `std` vectors: `Driver::submit` and `Driver::poll` take them.
    let mut effects = std::vec::Vec::new();
    let mut done = std::vec::Vec::new();
    if let Some(ps) = peer.as_ref() {
        ps.first_recv(&mut effects);
    }
    loop {
        shared.inbox.take_batch(&mut messages);
        if shared.inbox.overloaded() {
            core.fail("HTTP driver inbox overloaded");
        }
        while let Some(message) = messages.pop() {
            match message {
                Message::Ask { id, mut request, within, asker } => {
                    if matches!(&asker, Asker::Collect { .. }) {
                        request.most = request.most.min(COLLECT_LIMIT);
                    }
                    askers.insert(id, asker);
                    core.ask(id, request, within.map(|it| driver.now().saturating_add(it)));
                }
                Message::AskPeer { id, key, peer: is_peer, mut request, within } => {
                    request.most = request.most.min(COLLECT_LIMIT);
                    let until = Some(driver.now().saturating_add(within));
                    askers.insert(id, Asker::Collect { key, to: CollectTo::Unified, response: None });
                    if let Some(ps) = peer.as_mut() {
                        ps.key_to_req.insert(key, (is_peer, id));
                        if is_peer {
                            ps.peer_loop.ask(id, request, until);
                        } else {
                            core.ask(id, request, until);
                        }
                    } else {
                        core.ask(id, request, until);
                    }
                }
                Message::Consumed { id, bytes } => core.consumed(id, bytes),
                Message::Cancel { id } => {
                    askers.remove(&id);
                    core.cancel(id);
                }
                Message::CancelKey { key } => {
                    if let Some(ps) = peer.as_mut() {
                        if let Some((is_peer, id)) = ps.key_to_req.remove(&key) {
                            askers.remove(&id);
                            if is_peer {
                                ps.peer_loop.cancel(id);
                            } else {
                                core.cancel(id);
                            }
                        }
                    }
                }
                // With no probe socket, or one stopped (told once), nothing is sent: as
                // `Handle::send_udp` says.
                Message::SendUdp(out) => {
                    if let Some(ps) = peer.as_mut() {
                        ps.send(&out, &mut effects);
                    }
                }
                Message::Sleep { after, woke } => {
                    if let Some(next) = next_sleep.checked_add(1) {
                        sleeps.insert(next_sleep, woke);
                        core.sleep(next_sleep, after);
                        next_sleep = next;
                    } else {
                        core.fail("HTTP driver exhausted sleep keys");
                    }
                }
                Message::Stop => {
                    shared.inbox.stop();
                    if let Some(ps) = peer.as_ref() {
                        if let UdpState::Ready { sock } | UdpState::Stopped { sock } = ps.udp {
                            effects.push(Effect::Unbind { sock, tag: Tag(ps.next_send_tag) });
                            driver.submit(&mut effects);
                        }
                    }
                    return;
                }
            }
        }
        let now = driver.now();
        core.step_with(now, &mut effects, |core| {
            while let Some(told) = core.next_told() {
                let (unified, keys) = match peer.as_mut() {
                    Some(ps) => (Some(&ps.events), Some(&mut ps.key_to_req)),
                    None => (None, None),
                };
                tell(core, &mut askers, &mut sleeps, unified, keys, told);
            }
        });
        let mut retries = core.retries().idempotent;
        if let Some(ps) = peer.as_mut() {
            ps.peer_loop.step_with(now, &mut effects, |core| {
                while let Some(told) = core.next_told() {
                    tell(core, &mut askers, &mut sleeps, Some(&ps.events), Some(&mut ps.key_to_req), told);
                }
            });
            retries = retries.saturating_add(ps.peer_loop.retries().idempotent);
        }
        shared.retries.store(retries, Ordering::Relaxed);
        if let Some(fault) = core.failure().or_else(|| peer.as_ref().and_then(|ps| ps.peer_loop.failure())) {
            let why = fault.0.clone();
            shared.inbox.stop();
            loop {
                let Some(id) = askers.keys().next().copied() else { break };
                let error = core.driver_error(core.text(""), &why);
                let failed = Told::Event(Event::Failed { request: id, error });
                tell(&mut core, &mut askers, &mut sleeps, peer.as_ref().map(|ps| &ps.events), None, failed);
            }
            return;
        }
        driver.submit(&mut effects);
        let deadline = match peer.as_ref() {
            Some(ps) => core.deadline().min(ps.peer_loop.deadline()),
            None => core.deadline(),
        };
        driver.poll(&mut done, deadline);
        // The wait just ended: what came in during it (these completions, then the messages at
        // the top of the next turn) is timed from now.
        #[cfg(test)]
        let advance = core.plant != Plant::StaleClock;
        #[cfg(not(test))]
        let advance = true;
        if advance {
            let after = driver.now();
            core.advance(after);
            if let Some(ps) = peer.as_mut() {
                ps.peer_loop.advance(after);
            }
        }
        for completion in done.drain(..) {
            if core.owns(completion.tag) {
                core.complete(completion);
                continue;
            }
            match peer.as_mut() {
                Some(ps) if ps.peer_loop.owns(completion.tag) => ps.peer_loop.complete(completion),
                Some(ps) if completion.tag.0 >= UDP_BASE => ps.udp_done(completion, &mut effects),
                Some(_) | None => core.fail("HTTP driver received an unowned completion"),
            }
        }
    }
}

/// Hands `told` to whoever waits for it.
fn tell(
    core: &mut Loop<'static>,
    askers: &mut BTreeMap<RequestId, Asker, SharedAlloc<'static>>,
    sleeps: &mut BTreeMap<u64, Sender<()>, SharedAlloc<'static>>,
    unified: Option<&Sender<FetchEvent>>,
    key_to_req: Option<&mut BTreeMap<u64, (bool, RequestId), SharedAlloc<'static>>>,
    told: Told<'static>,
) {
    // Both loops collect in the handle's allocator, including LAN peer answers.
    let alloc = *askers.allocator();
    let id = match &told {
        Told::Event(event) => event.request(),
        Told::TimedOut(id) => *id,
        Told::Woke(key) => {
            if let Some(woke) = sleeps.remove(key) {
                // A sleeper that went away has nothing to wake; its one slot is empty, so the
                // loop's thread never waits here.
                mailbox::try_deliver(&woke, ());
            }
            return;
        }
    };
    let mut ends = !matches!(&told, Told::Event(event) if !event.ends());
    let Some(asker) = askers.get_mut(&id) else { return };
    let mut ended_key = None;
    match (asker, told) {
        // An asker that went away has posted its cancel, which the loop reads next.
        (Asker::Events(events), Told::Event(event)) => mailbox::deliver(events, event),
        (Asker::Events(_), Told::TimedOut(_) | Told::Woke(_)) => {}
        (Asker::Collect { key, to, response }, told) => {
            let fetched = match told {
                Told::Event(Event::Head { url, status, headers, .. }) => {
                    *response = Some(Fetched::Answered { url, status, headers, body: Vec::new_in(alloc) });
                    None
                }
                Told::Event(Event::Body { bytes, .. }) => match response.as_mut() {
                    Some(Fetched::Answered { url, body, .. }) => {
                        let len = bytes.len();
                        let fits = body.len().checked_add(len)
                            .is_some_and(|n| u64::try_from(n).is_ok_and(|n| n <= COLLECT_LIMIT));
                        if fits && body.try_extend_from_slice(&bytes).is_ok() {
                            core.consumed(id, len);
                            None
                        } else {
                            core.cancel(id);
                            ends = true;
                            let url = mem::replace(url, String::new_in(alloc));
                            Some(Fetched::Failed(core.driver_error(url, "HTTP response collection exceeded available space")))
                        }
                    }
                    None | Some(Fetched::Failed(_) | Fetched::TimedOut) => {
                        core.cancel(id);
                        ends = true;
                        Some(Fetched::Failed(core.driver_error(core.text(""), "HTTP response body arrived before its head")))
                    }
                },
                Told::Event(Event::Done { .. }) => response.take().or_else(|| {
                    Some(Fetched::Failed(core.driver_error(core.text(""), "HTTP response ended without a head")))
                }),
                Told::Event(Event::Failed { error, .. }) => Some(Fetched::Failed(error)),
                Told::TimedOut(_) => Some(Fetched::TimedOut),
                Told::Woke(_) => None,
            };
            if let Some(fetched) = fetched {
                match to {
                    CollectTo::Direct(to) => mailbox::try_deliver(to, (*key, fetched)),
                    CollectTo::Unified => {
                        if let Some(events) = unified {
                            mailbox::try_deliver(events, FetchEvent::Http { key: *key, fetched });
                        }
                    }
                }
            }
            if ends && matches!(to, CollectTo::Unified) {
                ended_key = Some(*key);
            }
        }
    }
    if ends {
        askers.remove(&id);
        if let (Some(key), Some(map)) = (ended_key, key_to_req) {
            if map.get(&key).is_some_and(|(_, current)| *current == id) {
                map.remove(&key);
            }
        }
    }
}

#[cfg(test)]
mod tests;
