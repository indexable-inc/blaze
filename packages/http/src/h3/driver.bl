//! The driver of [`Endpoint`] on blaze-core's effects: one UDP socket and the timer, nothing
//! else, and no runtime of its own.
//!
//! [`Loop`] is the driver, a synchronous state machine over the endpoint: it binds its socket
//! ([`Effect::Bind`] with [`Options::QUIC`]: ECN read, the address each datagram arrived at,
//! no fragmentation, received runs coalesced), keeps one batch receive in flight
//! ([`Effect::RecvFrom`] into [`RECV_SLOTS`] slots of a run each) and hands each datagram of
//! what comes to [`Endpoint::received`], moves the endpoint's transmits out as datagram
//! batches ([`Effect::SendTo`]: datagrams to one peer of one length after another are one run,
//! sent with segmentation offload), and arms the endpoint's next deadline as an
//! [`Effect::Timer`] so its driver (the native one, or [`blaze_core::sim::Sim`]) reaches it. It
//! names its effects from a base ([`Loop::new`], [`Loop::owns`]), so a test runs a server's
//! loop and a client's on one simulation.
//!
//! [`Driver`] runs one [`Loop`] on the native driver on a thread of its own ([`serve`], a
//! plain blocking loop: drain the inbox, step the machine, submit, wait on the driver to the
//! machine's deadline, hand the completions back), with handles ([`Request`], [`Session`],
//! [`SendStream`], [`RecvStream`]) that post asks to its inbox and wait for its answers with
//! one timed receive each on blaze-core's channel ([`crate::mailbox::answer`]): every wait of
//! a handle's takes how long it may wait and ends in [`Unanswered::TimedOut`] naming what it
//! waited for; no future, waker or executor is under them. A
//! [`RecvStream`] says each piece taken ([`Endpoint::consumed`]) as its reader takes the last
//! of it, so a slow reader holds its stream back rather than the driver buffering it; a
//! [`SendStream::write_all`] returns once QUIC took all of its bytes ([`Event::StreamSent`]).
//! Datagrams for a reader that is behind by [`DATAGRAMS_HELD`] are dropped, as the network may
//! drop them. The thread stops when the last [`Driver`] clone is dropped; every handle left
//! then reads the driver's end.
//!
//! [`Wired`] is the same socket work as [`super::Wire`], for a caller that runs its endpoint in
//! a state machine of its own on its own thread (blaze-remote's HTTP/3 bucket).
//!
//! # The floor, and what this costs against it
//!
//! The floor of moving datagrams is one system call per batch the endpoint has ready at once
//! each way. A send here is one `sendmmsg` (Linux: up to [`BATCH_MOST`] runs, each up to
//! [`SEGMENTS_MOST`] datagrams by `UDP_SEGMENT`) or one `sendmsg_x` (macOS's private batch
//! call, one message per datagram), for every transmit the endpoint had queued: a ratio of 1.
//! A receive is one `recvmmsg` (Linux, [`RECV_SLOTS`] runs, each a `UDP_GRO` run of up to 64
//! KiB) or one `recvmsg_x` (macOS, one datagram a slot) per wake; blaze-core's host waits for
//! the socket on a thread of its own (one `poll`) and hands the batch to the driver (its wake
//! and its wait, two calls), so a receive costs about 4 calls against the floor's 2 (the wait
//! and the read): 2x, which a ring-native receive (io_uring's multishot `RECVMSG`, kqueue's
//! `EVFILT_READ` on the driver's own queue) brings to the floor. Datagrams per system call: up
//! to `BATCH_MOST x SEGMENTS_MOST` sent and `RECV_SLOTS` runs received on Linux; one per
//! message, in one call, on macOS. By construction from the effects asked; not measured.
//!
//! # The waits
//!
//! The driver's one wait is its poll, to the endpoint's next deadline (armed as a timer) or the
//! next completion or wake. A handle's wait is bounded by the `within` it is given; and every
//! connection ends by its idle timeout, and with it every session and stream, whose handles
//! then fail.
//!
//! # What it names outside core
//!
//! The driver uses `std` for blaze-core's effects and completions in its `Driver::submit` and `Driver::poll`
//! vectors, the root path its native driver is made with, an effect's errno read as an
//! `io::ErrorKind`, the loop's thread, and its epoch (`Instant`). It reads no clock:
//! [`Driver::spawn`] and [`Wired::bind`] take the epoch from their caller. Everything of its
//! own (its tables, the handles' shared state, what they carry) is in the `SharedAlloc` its
//! maker names; the handles' is `'static`, as the loop's thread outlives no borrow.

use core::{fmt, net::SocketAddr, time::Duration};
use std::time::Instant;

use blaze_core::{
    self as effects, Dgram, Driver as _, Effect, Tag,
    chan::{self, Receiver, Sender},
    dgram::{BATCH_MOST, Batch, Ecn, Options, RUN_MOST, SEGMENTS_MOST, Slots},
};
use blaze_own::{AllocFailure, Arc, BTreeMap, DropWith, FixedVec, SharedAlloc, String, cap, replace_linear};

use super::{
    ClientConfig, Closed, Direction, Endpoint, Error, Event, Identity, ServerConfig, SessionId,
    SessionRequest, Step, StreamRef, Transmit, Waited, Wire, config::config_error,
    endpoint::{self, error as error_in}, frame, qpack,
};
use crate::{NetDone, Scratch, mailbox::{self, Latch, Setter, Unanswered, deliver, try_deliver}};

/// The allocator of the handles and the loop on its own thread: a `SharedAlloc` (the handles
/// cross threads) that lives as long as the thread may.
type Shared = SharedAlloc<'static>;

/// Whether an effect's errno is an ICMP error a peer's datagram caused (refused or reset).
fn refused_by_peer(errno: Option<i32>) -> bool {
    // Driver: the errno is the OS's, read as std's `io::ErrorKind` so it means one thing on
    // every target.
    errno.map(std::io::Error::from_raw_os_error).is_some_and(|it| {
        matches!(
            it.kind(),
            std::io::ErrorKind::ConnectionRefused | std::io::ErrorKind::ConnectionReset
        )
    })
}

/// How many runs one receive takes: each slot one run of up to [`RUN_MOST`] bytes, so a
/// receive holds about a mebibyte, enough for a full congestion window's burst at a time.
pub const RECV_SLOTS: usize = 16;
const RECV_BYTES: usize = RECV_SLOTS * RUN_MOST;

fn receive_slots<'a>(alloc: SharedAlloc<'a>) -> Result<Slots, Error<'a>> {
    Ok(Slots {
        most: u16::try_from(RECV_SLOTS)
            .map_err(|why| config_error(alloc, format_args!("UDP slot count {RECV_SLOTS}: {why}")))?,
        size: u32::try_from(RUN_MOST)
            .map_err(|why| config_error(alloc, format_args!("UDP slot size {RUN_MOST}: {why}")))?,
    })
}

fn check_batch<'a>(batch: &Batch, alloc: SharedAlloc<'a>) -> Result<(), Error<'a>> {
    crate::check_batch(batch, receive_slots(alloc)?)
        .ok_or_else(|| error_in(alloc, None, Step::Datagram, format_args!("invalid UDP receive batch")))
}

/// The most datagrams held for a session whose reader is behind.
pub const DATAGRAMS_HELD: usize = 256;
/// Completed streams and expired CONNECTs can outlive their QUIC credit in a queue.
const ACCEPT_BACKLOG: usize = 256;
/// Includes superseded timers that have yet to fire. Keep two slots for receive and timer.
const MOST_EFFECTS: usize = 1024;
const MOST_SPARE: usize = 8;
/// How many tags one [`Loop`] names its effects with, from its base.
pub const TAGS: u64 = 1 << 40;
/// How long [`Driver::spawn`] waits for its thread to make its driver and bind its socket:
/// both take milliseconds; past this the thread is stuck and the spawn says so.
const START_WAIT: Duration = Duration::from_secs(10);

/// A test-only switch in [`Loop`]: a safeguard removed, which the simulation's oracle must
/// catch.
#[cfg(test)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Plant {
    None,
    /// The `nth` receive's completion (from 1) is dropped: its datagrams never reach the
    /// endpoint, and no receive is asked again.
    DropCompletion { nth: u32 },
    /// The endpoint's deadline is never armed: no timer is asked, the loop's wait has none.
    NoDeadline,
}

/// What an effect in flight was asked for.
#[derive(Debug)]
enum Op {
    Bind,
    Send,
    Recv,
    Timer { due: Duration },
}

/// The driver of one [`Endpoint`], on whichever blaze-core driver its caller polls.
pub struct Loop<'a> {
    endpoint: Endpoint<'a>,
    base: u64,
    next: u64,
    flying: BTreeMap<u64, Op, SharedAlloc<'a>>,
    /// Where it was asked to bind.
    at: SocketAddr,
    sock: Option<(Dgram, SocketAddr)>,
    /// Driver: blaze-core's `Driver::submit` takes its effects in a std vector.
    effects: std::vec::Vec<Effect>,
    /// Batches back from their effects, cleared, their capacity kept for the next.
    spare: FixedVec<Batch, MOST_SPARE>,
    receiving: bool,
    armed: Option<Duration>,
    now: Duration,
    /// Why the socket can no longer be used: its bind failed, or a receive did.
    failed: Option<Error<'a>>,
    /// Batches whose send failed, dropped as the network may drop them (QUIC sends again).
    sends_failed: u64,
    alloc: SharedAlloc<'a>,
    #[cfg(test)]
    plant: Plant,
    #[cfg(test)]
    receives: u32,
}

impl<'a> Loop<'a> {
    /// The driver of `endpoint`, its socket bound at `at`, naming its effects from `base`; its
    /// tables and errors are in `alloc`.
    pub fn new(endpoint: Endpoint<'a>, base: u64, at: SocketAddr, alloc: SharedAlloc<'a>) -> Loop<'a> {
        let mut it = Loop {
            endpoint,
            base,
            next: 0,
            flying: BTreeMap::new_in(alloc),
            at,
            sock: None,
            effects: std::vec::Vec::new(),
            spare: FixedVec::new(),
            receiving: false,
            armed: None,
            now: Duration::ZERO,
            failed: None,
            sends_failed: 0,
            alloc,
            #[cfg(test)]
            plant: Plant::None,
            #[cfg(test)]
            receives: 0,
        };
        let tag = it.tag(Op::Bind);
        it.effects.push(Effect::Bind { at, options: Options::QUIC, tag });
        it
    }

    #[cfg(test)]
    pub(crate) fn plant(&mut self, plant: Plant) {
        self.plant = plant;
    }

    pub fn endpoint(&mut self) -> &mut Endpoint<'a> {
        &mut self.endpoint
    }

    /// The address its socket is bound at, once it is.
    pub fn local(&self) -> Option<SocketAddr> {
        self.sock.map(|(_, at)| at)
    }

    /// Why its socket can no longer be used, if it cannot.
    pub fn failed(&self) -> Option<&Error<'a>> {
        self.failed.as_ref()
    }

    /// How many batches' sends failed and were dropped.
    pub fn sends_failed(&self) -> u64 {
        self.sends_failed
    }

    pub fn owns(&self, tag: Tag) -> bool {
        tag.0.wrapping_sub(self.base) < TAGS
    }

    fn tag(&mut self, op: Op) -> Tag {
        // A long-running loop can wrap its range while an older timer is still live.
        loop {
            let tag = self.base.wrapping_add(self.next);
            self.next = self.next.wrapping_add(1) % TAGS;
            if !self.flying.contains_key(&tag) {
                self.flying.insert(tag, op);
                return Tag(tag);
            }
        }
    }

    /// The time is `now` on the driver's clock: the endpoint is told, its transmits go out, a
    /// receive is kept in flight, its deadline is armed, and the effects are moved to `out`
    /// (the std vector blaze-core's `Driver::submit` takes).
    pub fn step(&mut self, now: Duration, out: &mut std::vec::Vec<Effect>) {
        self.now = self.now.max(now);
        self.endpoint.advance_clock(self.now);
        self.transmit();
        let can_receive = !self.receiving && self.failed.is_none() && self.flying.len() < MOST_EFFECTS;
        if let Some((sock, _)) = self.sock.filter(|_| can_receive) {
            let slots = match receive_slots(self.alloc) {
                Ok(slots) => slots,
                Err(error) => {
                    self.failed = Some(error);
                    return;
                }
            };
            let into = self.spare.pop().unwrap_or_else(|| Batch::with_capacity(RECV_SLOTS, RECV_BYTES));
            let tag = self.tag(Op::Recv);
            self.effects.push(Effect::RecvFrom { sock, into, slots, tag });
            self.receiving = true;
        }
        self.arm();
        out.append(&mut self.effects);
    }

    /// The endpoint's transmits, as batches of at most [`BATCH_MOST`] runs: a datagram to the
    /// peer of the run before it, no longer than that run's datagrams, which are all whole,
    /// joins it (segmentation offload), up to [`RUN_MOST`] bytes and [`SEGMENTS_MOST`]
    /// datagrams. Held in the endpoint until the socket is bound.
    fn transmit(&mut self) {
        let Some((sock, _)) = self.sock else { return };
        if self.failed.is_some() {
            return;
        }
        while self.flying.len() < MOST_EFFECTS.saturating_sub(2) {
            let mut batch = self.spare.pop().unwrap_or_default();
            batch.clear();
            let mut full = false;
            while let Some(transmit) = self.endpoint.next_transmit() {
                if pack(&mut batch, transmit.to, &transmit.bytes) {
                    full = true;
                    break;
                }
            }
            if batch.is_empty() {
                recycle(&mut self.spare, batch);
                return;
            }
            let tag = self.tag(Op::Send);
            self.effects.push(Effect::SendTo { sock, batch, tag });
            if !full {
                return;
            }
        }
    }

    fn arm(&mut self) {
        if self.failed.is_some() {
            return;
        }
        #[cfg(test)]
        if self.plant == Plant::NoDeadline {
            return;
        }
        let Some(due) = self.endpoint.next_deadline() else { return };
        if self.armed.is_some_and(|armed| armed <= due) {
            return;
        }
        if self.flying.len() >= MOST_EFFECTS {
            self.failed = Some(error_in(
                self.alloc, None, Step::Session, format_args!("too many HTTP/3 effects in flight"),
            ));
            return;
        }
        let tag = self.tag(Op::Timer { due });
        self.effects.push(Effect::Timer { after: due.saturating_sub(self.now), tag });
        self.armed = Some(due);
    }
}

fn recycle(spare: &mut FixedVec<Batch, MOST_SPARE>, mut batch: Batch) {
    batch.clear();
    // The batch has completed. Release excess capacity once the spare pool is full.
    if let Err(full) = spare.push(batch) {
        drop(full.value);
    }
}

/// Puts the datagram `bytes` to `to` in `batch`: joining its last run (segmentation offload)
/// when that run is to the same peer, its datagrams are all whole and no shorter than this
/// one, and the run stays within [`RUN_MOST`] bytes and [`SEGMENTS_MOST`] datagrams; else as a
/// run of its own. Whether the batch is now full ([`BATCH_MOST`] runs). An empty datagram is
/// no packet, and a datagram larger than a run cannot be sent over UDP.
fn pack(batch: &mut Batch, to: SocketAddr, bytes: &[u8]) -> bool {
    if bytes.is_empty() || bytes.len() > RUN_MOST {
        return false;
    }
    let Ok(len) = u32::try_from(bytes.len()) else { return false };
    let mut joined = false;
    if let Some(run) = batch.heads.last_mut() {
        if let Some(total) = run.len.checked_add(len) {
            if run.peer == to
                && run.len.checked_rem(run.segment) == Some(0)
                && len <= run.segment
                && usize::try_from(total).is_ok_and(|n| n <= RUN_MOST)
                && run.datagrams() < SEGMENTS_MOST
            {
                run.len = total;
                joined = true;
            }
        }
    }
    if joined {
        batch.bytes.extend_from_slice(bytes);
    } else {
        // The core says no codepoint: ECN-Capable Transport is not claimed.
        batch.push(to, Ecn::NotEct, bytes);
    }
    batch.heads.len() == BATCH_MOST
}

impl Loop<'_> {
    /// Until when a poll of the driver may wait: the armed deadline, or none.
    pub fn deadline(&self) -> effects::wait::Deadline {
        #[cfg(test)]
        if self.plant == Plant::NoDeadline {
            return effects::wait::Deadline::NEVER;
        }
        self.armed.map_or(effects::wait::Deadline::NEVER, effects::wait::Deadline::at)
    }

    /// Takes the completion of one of this loop's effects ([`Loop::owns`]).
    pub fn complete(&mut self, completion: effects::Completion) {
        let effects::Completion { tag, done } = completion;
        let Some(op) = self.flying.remove(&tag.0) else {
            self.failed = Some(error_in(
                self.alloc, None, Step::Session, format_args!("no HTTP/3 effect in flight for {tag:?}"),
            ));
            return;
        };
        #[cfg(test)]
        if matches!(op, Op::Recv) {
            self.receives = self.receives.saturating_add(1);
            if self.plant == (Plant::DropCompletion { nth: self.receives }) {
                return;
            }
        }
        match (op, crate::NetDone::classify(done)) {
            (Op::Bind, NetDone::Bound { sock, local }) => self.sock = Some((sock, local)),
            (Op::Bind, NetDone::Failed(error)) => {
                self.failed = Some(error_in(
                    self.alloc,
                    None,
                    Step::Config,
                    format_args!("binding the UDP socket at {}: {error}", self.at),
                ));
            }
            (Op::Recv, NetDone::Datagrams(batch)) => {
                self.receiving = false;
                if let Err(error) = check_batch(&batch, self.alloc) {
                    self.failed = Some(error);
                    return;
                }
                for (head, bytes) in batch.each() {
                    // A datagram cut short is not a QUIC packet: it goes, as the network may
                    // drop it.
                    if !head.truncated {
                        self.endpoint.received(head.peer, bytes);
                    }
                }
                recycle(&mut self.spare, batch);
            }
            (Op::Recv, NetDone::DatagramsFailed { batch, error }) => {
                self.receiving = false;
                recycle(&mut self.spare, batch);
                // An ICMP error a peer's datagram caused (macOS reports them on the next read):
                // that peer's connection times out on its own; the next step receives again.
                if !refused_by_peer(error.errno) {
                    self.failed = Some(error_in(
                        self.alloc,
                        None,
                        Step::Session,
                        format_args!("the UDP socket failed: {error}"),
                    ));
                }
            }
            (Op::Send, NetDone::SentDatagrams(batch)) => {
                recycle(&mut self.spare, batch);
            }
            (Op::Send, NetDone::DatagramsFailed { batch, .. }) => {
                self.sends_failed = self.sends_failed.saturating_add(1);
                recycle(&mut self.spare, batch);
            }
            (Op::Timer { due }, NetDone::Fired) => {
                if self.armed == Some(due) {
                    self.armed = None;
                }
            }
            (op @ Op::Bind, done @ (NetDone::Other(_) | NetDone::Read(_) | NetDone::Accepted(_)
                | NetDone::Connected(_) | NetDone::Sent(_) | NetDone::Broken(_) | NetDone::HungUp
                | NetDone::Resolved(_) | NetDone::Unresolved(_) | NetDone::Fired | NetDone::Datagrams(_)
                | NetDone::SentDatagrams(_) | NetDone::DatagramsFailed { .. }))
            | (op @ Op::Recv, done @ NetDone::SentDatagrams(_))
            | (op @ Op::Send, done @ NetDone::Datagrams(_))
            | (op @ (Op::Recv | Op::Send),
                done @ (NetDone::Other(_) | NetDone::Read(_) | NetDone::Accepted(_) | NetDone::Connected(_)
                    | NetDone::Sent(_) | NetDone::Broken(_) | NetDone::HungUp | NetDone::Resolved(_)
                    | NetDone::Unresolved(_) | NetDone::Bound { .. } | NetDone::Fired | NetDone::Failed(_)))
            | (op @ Op::Timer { .. }, done @ (NetDone::Other(_) | NetDone::Read(_) | NetDone::Accepted(_)
                | NetDone::Connected(_) | NetDone::Sent(_) | NetDone::Broken(_) | NetDone::HungUp
                | NetDone::Resolved(_) | NetDone::Unresolved(_) | NetDone::Bound { .. }
                | NetDone::Datagrams(_) | NetDone::SentDatagrams(_) | NetDone::DatagramsFailed { .. }
                | NetDone::Failed(_))) => {
                self.failed = Some(error_in(
                    self.alloc, None, Step::Session,
                    format_args!("{op:?} got unexpected completion {:?}", core::mem::discriminant(&done)),
                ));
            }
        }
    }
}

/// What the driver's thread is told by the handles.
enum Message {
    Connect {
        to: SocketAddr,
        url: String<Shared>,
        headers: Scratch<'static, (String<Shared>, String<Shared>)>,
        reply: Sender<Result<Session, Closed<'static>>>,
    },
    Accept { session: SessionId, reply: Sender<Result<Session, Closed<'static>>> },
    Refuse { session: SessionId, status: u16 },
    Open { session: SessionId, open: Opening },
    Send { stream: StreamRef, bytes: Scratch<'static, u8>, reply: Sender<Result<(), StreamError>> },
    Finish { stream: StreamRef },
    Reset { stream: StreamRef, code: u32 },
    Stop { stream: StreamRef, code: u32 },
    Consumed { stream: StreamRef, bytes: usize },
    Datagram {
        session: SessionId,
        bytes: Scratch<'static, u8>,
        reply: Sender<Result<(), Error<'static>>>,
    },
    Close { session: SessionId, code: u32, reason: String<Shared> },
    SetIdentity { identity: Identity, reply: Sender<Result<(), Error<'static>>> },
    CloseAll { code: u32, reason: String<Shared>, reply: Sender<Result<(), AskError<Error<'static>>>> },
    /// The last [`Driver`] is gone.
    Quit,
}

type Inbox = mailbox::Inbox<Message>;

/// A stream asked for, waiting for the peer to allow one.
enum Opening {
    Bi(Sender<Result<(SendStream, RecvStream), Closed<'static>>>),
    Uni(Sender<Result<SendStream, Closed<'static>>>),
}

impl Opening {
    fn direction(&self) -> Direction {
        match self {
            Opening::Bi(_) => Direction::Bi,
            Opening::Uni(_) => Direction::Uni,
        }
    }

    fn fail(self, closed: Closed<'static>) {
        // An asker that went away wants no answer; the one slot is empty, so the loop never
        // waits here.
        match self {
            Opening::Bi(reply) => try_deliver(&reply, Err(closed)),
            Opening::Uni(reply) => try_deliver(&reply, Err(closed)),
        }
    }
}

/// A reply channel: one slot the loop fills once, so its one send finds the slot empty and the
/// driver's thread never waits on a handle.
fn reply<T>() -> (Sender<T>, Receiver<T>) {
    chan::bounded(1)
}

/// What a stream's reader gets from the loop.
enum Piece {
    Data(Scratch<'static, u8>),
    Fin,
    Reset(Option<u32>),
}

/// Why a stream's read or write failed.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum StreamError {
    /// The caller could not copy the stream bytes into the driver's mailbox.
    Allocation(AllocFailure),
    /// The peer stopped this side's sending, with its WebTransport code if it was one.
    Stopped(Option<u32>),
    /// The peer reset its sending, with its WebTransport code if it was one.
    Reset(Option<u32>),
    /// The core refused the ask.
    Refused(Error<'static>),
    /// The stream's session or the driver is gone.
    Gone,
    /// The wait for the loop's answer passed its bound.
    Unanswered(Unanswered),
}

impl fmt::Display for StreamError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            StreamError::Allocation(why) => write!(f, "copying stream bytes: {why}"),
            StreamError::Stopped(code) => write!(f, "the peer stopped the stream (code {code:?})"),
            StreamError::Reset(code) => write!(f, "the peer reset the stream (code {code:?})"),
            StreamError::Refused(error) => write!(f, "{error}"),
            StreamError::Gone => f.write_str("the stream's session, or the HTTP/3 driver, is gone"),
            StreamError::Unanswered(unanswered) => write!(f, "{unanswered}"),
        }
    }
}

impl core::error::Error for StreamError {}

/// How a handle's ask of the loop ended without what it asked for.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum AskError<E> {
    /// The caller or driver could not allocate storage for the ask.
    Allocation(AllocFailure),
    /// The loop answered, or stopped, with `E`.
    Failed(E),
    /// The wait for the answer passed its bound; the ask may still be answered later, into
    /// nothing.
    Unanswered(Unanswered),
}

impl<E: fmt::Display> fmt::Display for AskError<E> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            AskError::Allocation(why) => write!(f, "allocating the HTTP/3 ask: {why}"),
            AskError::Failed(error) => write!(f, "{error}"),
            AskError::Unanswered(unanswered) => write!(f, "{unanswered}"),
        }
    }
}

impl<E: fmt::Debug + fmt::Display> core::error::Error for AskError<E> {}

/// The error a handle reads once the loop stopped, at `step` with `peer`.
fn driver_stopped<'a>(alloc: SharedAlloc<'a>, peer: Option<SocketAddr>, step: Step) -> Error<'a> {
    error_in(alloc, peer, step, format_args!("the HTTP/3 driver stopped"))
}

fn driver_gone<'a>(alloc: SharedAlloc<'a>, peer: Option<SocketAddr>) -> Closed<'a> {
    Closed::Failed(driver_stopped(alloc, peer, Step::Session))
}

/// The answer the loop gives once, waiting at most `within` for `what`: the loop stopping
/// first is `gone`.
fn answer<T, E>(
    what: &'static str,
    from: &Receiver<Result<T, E>>,
    within: Duration,
    gone: impl FnOnce() -> E,
) -> Result<T, AskError<E>> {
    match mailbox::answer(what, from, within) {
        Ok(Some(Ok(it))) => Ok(it),
        Ok(Some(Err(error))) => Err(AskError::Failed(error)),
        Ok(None) => Err(AskError::Failed(gone())),
        Err(unanswered) => Err(AskError::Unanswered(unanswered)),
    }
}

/// The last clone dropped stops the thread.
struct Owner {
    inbox: Arc<Inbox, Shared>,
    local: SocketAddr,
}

impl Drop for Owner {
    fn drop(&mut self) {
        self.inbox.post(Message::Quit);
    }
}

/// A handle on a running driver, cheap to clone into any task or thread.
#[derive(Clone)] // clone: a handle on the one thread, once per asker
pub struct Driver {
    owner: Arc<Owner, Shared>,
    /// What the handles' asks carry is in it.
    alloc: Shared,
}

/// The sessions peers ask for, as they come.
pub type Requests = Receiver<Request>;

/// What [`Driver::spawn`]'s wait for the thread names.
pub const BIND: &str = "the HTTP/3 driver's thread to bind its socket";

impl Driver {
    /// Starts the loop on a thread of its own, its socket bound at `at` (port 0: one the system
    /// picks, [`Driver::local_addr`]), serving with `server`, connecting with `client`, or
    /// both. The receiver gets each session a peer asks for; a request it does not take (the
    /// receiver gone or 256 requests queued) is refused with 503. A server that takes plain requests
    /// ([`ServerConfig::requests`]) is refused: these handles serve WebTransport only.
    ///
    /// The caller supplies the `epoch`. QUIC sees elapsed durations from the driver's
    /// clock, which starts on the new thread. The driver and handles use `alloc`.
    pub fn spawn(
        at: SocketAddr,
        server: Option<ServerConfig>,
        client: Option<ClientConfig>,
        epoch: Instant,
        alloc: Shared,
    ) -> Result<(Driver, Requests), Error<'static>> {
        if server.as_ref().is_some_and(|it| it.requests) {
            return Err(config_error(
                alloc,
                format_args!(
                    "the HTTP/3 driver's handles serve WebTransport sessions only: a server that takes plain requests runs its Endpoint in a loop of its own (Loop)"
                ),
            ));
        }
        let (ready_to, ready) = reply::<Result<(Arc<Inbox, Shared>, SocketAddr), Error<'static>>>();
        let (incoming, requests) = chan::bounded(ACCEPT_BACKLOG);
        crate::driver_thread("blaze-http h3")
            .spawn(move || {
                // No file effect is asked: the root is never read. Driver: blaze-core's native
                // driver is made with a std path.
                let mut driver = match effects::native(std::path::Path::new("/"), 1) {
                    Ok(it) => it,
                    Err(why) => {
                        deliver(&ready_to, Err(config_error(
                            alloc,
                            format_args!("blaze-core's native driver: {why}"),
                        )));
                        return;
                    }
                };
                let Some(waker) = driver.waker() else {
                    deliver(&ready_to, Err(config_error(
                        alloc,
                        format_args!(
                            "blaze-core's native driver gives no waker: a handle could not end its wait"
                        ),
                    )));
                    return;
                };
                let endpoint = match Endpoint::new(epoch, server, client, alloc) {
                    Ok(it) => it,
                    Err(error) => {
                        deliver(&ready_to, Err(error));
                        return;
                    }
                };
                let mut core = Loop::new(endpoint, 0, at, alloc);
                // Driver: blaze-core's effects and completions are in std vectors.
                let mut effects = std::vec::Vec::new();
                let mut done = std::vec::Vec::new();
                // Bound before any handle asks: the driver's own bind, bounded by START_WAIT.
                let local = loop {
                    if let Some(local) = core.local() {
                        break local;
                    }
                    if let Some(error) = core.failed() {
                        deliver(&ready_to, Err(error.clone()));
                        return;
                    }
                    if driver.now() >= START_WAIT {
                        deliver(&ready_to, Err(config_error(
                            alloc,
                            format_args!(
                                "binding the UDP socket at {at}: not bound in {START_WAIT:?}"
                            ),
                        )));
                        return;
                    }
                    core.step(driver.now(), &mut effects);
                    driver.submit(&mut effects);
                    driver.poll(&mut done, effects::wait::Deadline::at(START_WAIT));
                    for completion in done.drain(..) {
                        core.complete(completion);
                    }
                };
                let inbox = Arc::new_in(Inbox::new(waker), alloc);
                if ready_to.send(Ok((Arc::clone(&inbox), local))).is_err() {
                    return;
                }
                drop(ready_to);
                let routes = Routes::new(Arc::clone(&inbox), incoming, alloc);
                serve(&mut driver, core, &inbox, routes, alloc);
                inbox.stop();
            })
            .map_err(|why| {
                config_error(alloc, format_args!("starting the HTTP/3 driver's thread: {why}"))
            })?;
        // The thread's own bind ends by START_WAIT; the wait here is bounded by twice that.
        let (inbox, local) = match mailbox::answer(BIND, &ready, START_WAIT.saturating_mul(2)) {
            Ok(Some(started)) => started?,
            Ok(None) => {
                return Err(config_error(
                    alloc,
                    format_args!("the HTTP/3 driver's thread ended before it bound its socket"),
                ));
            }
            Err(unanswered) => return Err(config_error(alloc, format_args!("{unanswered}"))),
        };
        Ok((Driver { owner: Arc::new_in(Owner { inbox, local }, alloc), alloc }, requests))
    }

    fn post(&self, message: Message) {
        self.owner.inbox.post(message);
    }

    /// The address the socket is bound to.
    pub fn local_addr(&self) -> SocketAddr {
        self.owner.local
    }

    /// Opens a session to `to` at `url` (`https://host:port/path`), sending `headers`
    /// (lowercase names, no pseudo-fields) with its CONNECT, waiting at most `within` for it.
    pub fn connect(
        &self,
        to: SocketAddr,
        url: &str,
        headers: &[(&str, &str)],
        within: Duration,
    ) -> Result<Session, AskError<Closed<'static>>> {
        let alloc = self.alloc;
        // Limit the mailbox copy before the endpoint checks the full pseudo-field section.
        if headers.len() > qpack::MOST_FIELDS || !u64::try_from(
            headers.iter().fold(url.len(), |size, (name, value)| {
                size.saturating_add(name.len()).saturating_add(value.len())
            }),
        ).is_ok_and(|size| size <= frame::MOST_FRAME) {
            return Err(AskError::Failed(Closed::Failed(error_in(
                alloc, Some(to), Step::Connect, format_args!("CONNECT fields exceed HTTP/3 limits"),
            ))));
        }
        let mut owned = Scratch::new(alloc);
        owned.try_reserve(headers.len()).map_err(AskError::Allocation)?;
        for &(name, value) in headers {
            let name = String::try_from_str_in(name, alloc).map_err(AskError::Allocation)?;
            let value = String::try_from_str_in(value, alloc).map_err(AskError::Allocation)?;
            owned.try_push((name, value)).map_err(AskError::Allocation)?;
        }
        let url = String::try_from_str_in(url, alloc).map_err(AskError::Allocation)?;
        let (reply, answered) = reply();
        self.post(Message::Connect { to, url, headers: owned, reply });
        answer("an HTTP/3 session to open", &answered, within, || driver_gone(alloc, Some(to)))
    }

    /// Serves `identity` to connections from now on; open ones keep theirs.
    pub fn set_identity(
        &self,
        identity: Identity,
        within: Duration,
    ) -> Result<(), AskError<Error<'static>>> {
        let alloc = self.alloc;
        let (reply, answered) = reply();
        self.post(Message::SetIdentity { identity, reply });
        answer("the HTTP/3 driver to take a new identity", &answered, within, || {
            driver_stopped(alloc, None, Step::Config)
        })
    }

    /// Closes every session with `code` and `reason`, then every connection; returns once each
    /// connection's close is sent (at most [`super::LINGER`] after the sessions' closes, when
    /// a peer does not acknowledge them), or the driver stopped, or `within` passed.
    pub fn close(&self, code: u32, reason: &str, within: Duration) -> Result<(), AskError<Error<'static>>> {
        let reason = String::try_from_str_in(frame::close_reason(reason), self.alloc)
            .map_err(AskError::Allocation)?;
        let (reply, answered) = reply();
        self.post(Message::CloseAll { code, reason, reply });
        mailbox::answer("the HTTP/3 driver's connections to close", &answered, within)
            .map_err(AskError::Unanswered)?
            .ok_or_else(|| AskError::Failed(driver_stopped(self.alloc, None, Step::Session)))?
    }
}

/// A session a peer asked for: [`Request::accept`] or [`Request::refuse`] it. Dropped
/// unanswered, it is refused with 500.
pub struct Request {
    session: SessionId,
    request: SessionRequest<'static>,
    inbox: Arc<Inbox, Shared>,
    answered: bool,
    alloc: Shared,
}

impl Request {
    /// `:path`, with the query.
    pub fn path(&self) -> &str {
        &self.request.path
    }

    pub fn authority(&self) -> &str {
        &self.request.authority
    }

    pub fn origin(&self) -> Option<&str> {
        self.request.origin.as_deref()
    }

    pub fn user_agent(&self) -> Option<&str> {
        self.request.user_agent.as_deref()
    }

    /// Every field of the CONNECT, pseudo-fields too, in the order sent.
    pub fn headers(&self) -> &[(String<Shared>, String<Shared>)] {
        self.request.headers.as_slice()
    }

    pub fn peer(&self) -> SocketAddr {
        self.request.peer
    }

    /// Accepts the session: its CONNECT is answered 200; waits at most `within` for the loop.
    pub fn accept(mut self, within: Duration) -> Result<Session, AskError<Closed<'static>>> {
        self.answered = true;
        let (peer, alloc) = (self.request.peer, self.alloc);
        let (reply, answered) = reply();
        self.inbox.post(Message::Accept { session: self.session, reply });
        answer("an HTTP/3 session to be accepted", &answered, within, || {
            driver_gone(alloc, Some(peer))
        })
    }

    /// Refuses the session with `status` (300 to 599). Invalid statuses get 500.
    pub fn refuse(mut self, status: u16) {
        // Invalid refusals leave the request unanswered. Let Drop issue its 500.
        if !(300..=599).contains(&status) {
            return;
        }
        self.answered = true;
        self.inbox.post(Message::Refuse { session: self.session, status });
    }
}

impl Drop for Request {
    fn drop(&mut self) {
        if !self.answered {
            self.inbox.post(Message::Refuse { session: self.session, status: 500 });
        }
    }
}

/// An open session, cheap to clone; the last clone dropped closes it with code 0.
#[derive(Clone)] // clone: a handle on one session, once per task reading it
pub struct Session {
    inner: Arc<SessionInner, Shared>,
}

struct SessionInner {
    id: SessionId,
    peer: SocketAddr,
    inbox: Arc<Inbox, Shared>,
    bi: Receiver<(SendStream, RecvStream)>,
    uni: Receiver<RecvStream>,
    datagrams: Receiver<Scratch<'static, u8>>,
    closed: Latch<'static, Closed<'static>>,
    alloc: Shared,
}

impl Session {
    pub fn id(&self) -> SessionId {
        self.inner.id
    }

    pub fn peer(&self) -> SocketAddr {
        self.inner.peer
    }

    /// How the session ended, once it has, waiting at most `within`.
    pub fn closed(&self, within: Duration) -> Result<Closed<'static>, Unanswered> {
        Ok(self.inner.closed.wait("an HTTP/3 session to end", within)?.unwrap_or_else(|| self.gone()))
    }

    /// How the session ended, read once its channels closed: the loop sets the latch before it
    /// drops their senders, so an unset latch means the driver went away.
    fn ended(&self) -> Closed<'static> {
        self.inner.closed.get().unwrap_or_else(|| self.gone())
    }

    fn gone(&self) -> Closed<'static> {
        driver_gone(self.inner.alloc, Some(self.inner.peer))
    }

    /// The next item of one of the session's channels, waiting at most `within` for `what`.
    fn next<T>(
        &self,
        what: &'static str,
        from: &Receiver<T>,
        within: Duration,
    ) -> Result<T, AskError<Closed<'static>>> {
        match mailbox::answer(what, from, within) {
            Ok(Some(it)) => Ok(it),
            Ok(None) => Err(AskError::Failed(self.ended())),
            Err(unanswered) => Err(AskError::Unanswered(unanswered)),
        }
    }

    /// The next bidirectional stream the peer opens, waiting at most `within`.
    /// With 256 waiting for acceptance, new bidirectional streams are reset and stopped.
    pub fn accept_bi(
        &self,
        within: Duration,
    ) -> Result<(SendStream, RecvStream), AskError<Closed<'static>>> {
        self.next("the peer to open a bidirectional stream", &self.inner.bi, within)
    }

    /// The next unidirectional stream the peer opens, waiting at most `within`.
    /// With 256 waiting for acceptance, new unidirectional streams are stopped.
    pub fn accept_uni(&self, within: Duration) -> Result<RecvStream, AskError<Closed<'static>>> {
        self.next("the peer to open a unidirectional stream", &self.inner.uni, within)
    }

    /// The next datagram, waiting at most `within`.
    pub fn receive_datagram(
        &self,
        within: Duration,
    ) -> Result<Scratch<'static, u8>, AskError<Closed<'static>>> {
        self.next("the peer's next datagram", &self.inner.datagrams, within)
    }

    /// Opens a bidirectional stream, waiting while the peer allows no more, at most `within`.
    pub fn open_bi(
        &self,
        within: Duration,
    ) -> Result<(SendStream, RecvStream), AskError<Closed<'static>>> {
        let (reply, answered) = reply();
        self.inner.inbox.post(Message::Open { session: self.inner.id, open: Opening::Bi(reply) });
        answer("a bidirectional stream to open", &answered, within, || self.gone())
    }

    /// Opens a unidirectional stream, waiting while the peer allows no more, at most `within`.
    pub fn open_uni(&self, within: Duration) -> Result<SendStream, AskError<Closed<'static>>> {
        let (reply, answered) = reply();
        self.inner.inbox.post(Message::Open { session: self.inner.id, open: Opening::Uni(reply) });
        answer("a unidirectional stream to open", &answered, within, || self.gone())
    }

    /// Sends a datagram; it may be lost, as datagrams may. Waits at most `within` for the
    /// loop to take it.
    pub fn send_datagram(
        &self,
        bytes: &[u8],
        within: Duration,
    ) -> Result<(), AskError<Error<'static>>> {
        let (peer, alloc) = (self.inner.peer, self.inner.alloc);
        if bytes.len() > RUN_MOST {
            return Err(AskError::Failed(error_in(
                alloc, Some(peer), Step::Datagram, format_args!("datagram exceeds UDP run limit"),
            )));
        }
        let bytes = Scratch::try_from_slice_in(bytes, alloc).map_err(AskError::Allocation)?;
        let (reply, answered) = reply();
        self.inner.inbox.post(Message::Datagram { session: self.inner.id, bytes, reply });
        answer("the HTTP/3 driver to take a datagram", &answered, within, || {
            driver_stopped(alloc, Some(peer), Step::Datagram)
        })
    }

    /// Closes the session with `code` and `reason`.
    pub fn close(&self, code: u32, reason: &str) -> Result<(), AllocFailure> {
        let reason = String::try_from_str_in(frame::close_reason(reason), self.inner.alloc)?;
        self.inner.inbox.post(Message::Close { session: self.inner.id, code, reason });
        Ok(())
    }
}

impl Drop for SessionInner {
    /// The last handle gone closes the session, as nothing could read it any more.
    fn drop(&mut self) {
        let reason = String::new_in(self.alloc);
        self.inbox.post(Message::Close { session: self.id, code: 0, reason });
    }
}

/// This side's half of a stream. Dropped, it is finished.
pub struct SendStream {
    stream: StreamRef,
    inbox: Arc<Inbox, Shared>,
    stopped: Latch<'static, Option<u32>>,
    done: bool,
    alloc: Shared,
}

impl SendStream {
    pub fn id(&self) -> StreamRef {
        self.stream
    }

    /// Sends `bytes`, returning once QUIC took all of them, waiting at most `within`.
    pub fn write_all(&mut self, bytes: &[u8], within: Duration) -> Result<(), StreamError> {
        if self.done {
            return Err(StreamError::Gone);
        }
        if bytes.is_empty() {
            return Ok(());
        }
        if bytes.len() > endpoint::MOST_SEND {
            return Err(StreamError::Refused(error_in(
                self.alloc, None, Step::Stream, format_args!("stream write exceeds send buffer limit"),
            )));
        }
        let bytes = Scratch::try_from_slice_in(bytes, self.alloc).map_err(StreamError::Allocation)?;
        let (reply, answered) = reply();
        self.inbox.post(Message::Send { stream: self.stream, bytes, reply });
        match answer("QUIC to take a stream's bytes", &answered, within, || StreamError::Gone) {
            Ok(()) => Ok(()),
            Err(AskError::Allocation(why)) => Err(StreamError::Allocation(why)),
            Err(AskError::Failed(error)) => Err(error),
            Err(AskError::Unanswered(unanswered)) => Err(StreamError::Unanswered(unanswered)),
        }
    }

    /// Finishes the stream once what was written is sent.
    pub fn finish(&mut self) {
        if !core::mem::replace(&mut self.done, true) {
            self.inbox.post(Message::Finish { stream: self.stream });
        }
    }

    /// Resets the stream with `code`, dropping what was not sent.
    pub fn reset(&mut self, code: u32) {
        if !core::mem::replace(&mut self.done, true) {
            self.inbox.post(Message::Reset { stream: self.stream, code });
        }
    }

    /// Waits at most `within` for the peer to stop the stream: its WebTransport code, if it
    /// was one; `None` too when the stream is gone; [`Unanswered::TimedOut`] while it lives and
    /// is not stopped.
    pub fn stopped(&mut self, within: Duration) -> Result<Option<u32>, Unanswered> {
        Ok(self.stopped.wait("the peer to stop a stream", within)?.flatten())
    }
}

impl Drop for SendStream {
    fn drop(&mut self) {
        self.finish();
    }
}

/// The peer's half of a stream. Dropped before its end, it is stopped with code 0.
pub struct RecvStream {
    stream: StreamRef,
    inbox: Arc<Inbox, Shared>,
    pieces: Receiver<Piece>,
    piece: Scratch<'static, u8>,
    at: usize,
    ended: bool,
}

impl RecvStream {
    pub fn id(&self) -> StreamRef {
        self.stream
    }

    /// Reads into `out`: the bytes read, or `None` at the stream's end; waits at most `within`
    /// for the next bytes, a wait that passes being [`StreamError::Unanswered`] (the stream
    /// still readable after it).
    pub fn read(&mut self, out: &mut [u8], within: Duration) -> Result<Option<usize>, StreamError> {
        // Each pass either hands out bytes, or takes the next piece; a piece that is data has
        // bytes, so the second pass hands them out.
        loop {
            let remaining = self.piece.as_slice().get(self.at..).ok_or(StreamError::Gone)?;
            if !remaining.is_empty() {
                let n = out.len().min(remaining.len());
                let next = self.at.checked_add(n).ok_or(StreamError::Gone)?;
                let source = remaining.get(..n).ok_or(StreamError::Gone)?;
                let target = out.get_mut(..n).ok_or(StreamError::Gone)?;
                target.copy_from_slice(source);
                self.at = next;
                if self.at == self.piece.len() {
                    let bytes = self.piece.len();
                    self.piece.clear();
                    self.at = 0;
                    self.inbox.post(Message::Consumed { stream: self.stream, bytes });
                }
                return Ok(Some(n));
            }
            if self.ended {
                return Ok(None);
            }
            match mailbox::answer("the peer's next bytes on a stream", &self.pieces, within).map_err(StreamError::Unanswered)? {
                Some(Piece::Data(bytes)) => {
                    self.piece = bytes;
                    self.at = 0;
                }
                Some(Piece::Fin) => {
                    self.ended = true;
                    return Ok(None);
                }
                Some(Piece::Reset(code)) => {
                    self.ended = true;
                    return Err(StreamError::Reset(code));
                }
                None => {
                    self.ended = true;
                    return Err(StreamError::Gone);
                }
            }
        }
    }

    /// Asks the peer to stop sending, with `code`.
    pub fn stop(&mut self, code: u32) {
        if !core::mem::replace(&mut self.ended, true) {
            self.piece.clear();
            self.at = 0;
            self.inbox.post(Message::Stop { stream: self.stream, code });
        }
    }
}

impl Drop for RecvStream {
    fn drop(&mut self) {
        self.stop(0);
    }
}

/// Which side opened a stream.
#[derive(Clone, Copy)]
enum Opener {
    Here,
    Peer,
}

/// The loop's side of a session.
struct SessionTx {
    bi: Sender<(SendStream, RecvStream)>,
    uni: Sender<RecvStream>,
    datagrams: Sender<Scratch<'static, u8>>,
    closed: Setter<'static, Closed<'static>>,
    opening: PendingOpens,
}

/// The session's close setter is consumed independently of queued replies.
struct PendingOpens {
    queue: cap::VecDeque<Opening>,
    grant: Shared,
}

impl PendingOpens {
    fn fail(mut self, closed: &Closed<'static>) {
        while let Some(open) = self.queue.pop_front() {
            open.fail(closed.clone());
        }
    }
}

impl Drop for PendingOpens {
    #[blaze::consumes]
    fn drop(&mut self) {
        replace_linear(&mut self.queue, cap::VecDeque::new()).drop_with(self.grant.local());
    }
}

/// The loop's side of a stream.
struct StreamTx {
    pieces: Option<Sender<Piece>>,
    stopped: Option<Setter<'static, Option<u32>>>,
    sent: Option<Sender<Result<(), StreamError>>>,
}

impl StreamTx {
    fn over(&self) -> bool {
        self.pieces.is_none() && self.stopped.is_none()
    }
}

/// Where the endpoint's events go: the handles' channels.
struct Routes {
    inbox: Arc<Inbox, Shared>,
    incoming: Sender<Request>,
    connects: BTreeMap<SessionId, Sender<Result<Session, Closed<'static>>>, Shared>,
    sessions: BTreeMap<SessionId, SessionTx, Shared>,
    streams: BTreeMap<StreamRef, StreamTx, Shared>,
    closing: cap::Vec<Sender<Result<(), AskError<Error<'static>>>>>,
    alloc: Shared,
}

/// The thread's loop: the handles' asks in, the endpoint's events to the handles, the loop's
/// effects out, until the last [`Driver`] is gone or the socket fails.
fn serve(
    driver: &mut impl effects::Driver,
    mut core: Loop<'static>,
    inbox: &Inbox,
    mut routes: Routes,
    alloc: Shared,
) {
    let mut messages = Scratch::new(alloc);
    // Driver: blaze-core's effects and completions are in std vectors.
    let mut effects = std::vec::Vec::new();
    let mut done = std::vec::Vec::new();
    loop {
        if let Some(error) = core.failed() {
            let error = error.clone();
            routes.fail_all(&error);
            return;
        }
        let now = driver.now();
        core.endpoint().advance_clock(now);
        inbox.take_batch(&mut messages);
        if inbox.overloaded() {
            routes.fail_all(&error_in(alloc, None, Step::Session, format_args!("HTTP/3 inbox full")));
            return;
        }
        while let Some(message) = messages.pop() {
            if matches!(message, Message::Quit) {
                return;
            }
            if matches!(message, Message::CloseAll { .. }) && routes.closing.len() >= mailbox::INBOX_LIMIT {
                routes.fail_all(&error_in(alloc, None, Step::Session, format_args!("close backlog full")));
                return;
            }
            routes.ask(core.endpoint(), message);
        }
        if let Err(error) = routes.events(core.endpoint()) {
            routes.fail_all(&error);
            return;
        }
        core.step(now, &mut effects);
        if let Some(error) = core.failed() {
            routes.fail_all(error);
            return;
        }
        if !routes.closing.is_empty() && core.endpoint().all_closed() {
            for closed in routes.closing.iter() {
                deliver(closed, Ok(()));
            }
            routes.closing.clear();
        }
        driver.submit(&mut effects);
        driver.poll(&mut done, core.deadline());
        // What came is received at the time it came, not at the time the poll began.
        core.endpoint().advance_clock(driver.now());
        for completion in done.drain(..) {
            core.complete(completion);
        }
    }
}

impl Drop for Routes {
    #[blaze::consumes]
    fn drop(&mut self) {
        replace_linear(&mut self.closing, cap::Vec::new()).drop_with(self.alloc.local());
    }
}

impl Routes {
    fn new(inbox: Arc<Inbox, Shared>, incoming: Sender<Request>, alloc: Shared) -> Routes {
        Routes {
            inbox,
            incoming,
            connects: BTreeMap::new_in(alloc),
            sessions: BTreeMap::new_in(alloc),
            streams: BTreeMap::new_in(alloc),
            closing: cap::Vec::new(),
            alloc,
        }
    }

    /// Ends every session and handle with `error`, as the loop stops.
    fn fail_all(&mut self, error: &Error<'static>) {
        while let Some(reply) = self.closing.pop() {
            deliver(&reply, Err(AskError::Failed(error.clone())));
        }
        while let Some((_, reply)) = self.connects.pop_first() {
            deliver(&reply, Err(Closed::Failed(error.clone())));
        }
        while let Some((_, session)) = self.sessions.pop_first() {
            let failure = Closed::Failed(error.clone());
            session.opening.fail(&failure);
            session.closed.set(failure);
        }
        self.streams.clear();
    }

    fn ask(&mut self, endpoint: &mut Endpoint<'static>, message: Message) {
        match message {
            Message::Connect { to, url, headers, reply } => {
                if self.connects.len() >= endpoint::MOST_CONNECTIONS {
                    deliver(&reply, Err(Closed::Failed(error_in(
                        self.alloc, Some(to), Step::Connect, format_args!("too many pending connections"),
                    ))));
                    return;
                }
                let mut fields = FixedVec::<_, { qpack::MOST_FIELDS }>::new();
                for (name, value) in headers.as_slice() {
                    if let Err(full) = fields.push((name.as_str(), value.as_str())) {
                        deliver(&reply, Err(Closed::Failed(error_in(
                            self.alloc, Some(to), Step::Connect, format_args!("CONNECT fields: {full}"),
                        ))));
                        return;
                    }
                }
                match endpoint.connect(to, &url, fields.as_slice()) {
                    Ok(session) => {
                        self.connects.insert(session, reply);
                    }
                    Err(error) => deliver(&reply, Err(Closed::Failed(error))),
                }
            }
            Message::Accept { session, reply } => {
                let accepted = endpoint.accept(session).map_err(Closed::Failed)
                    .and_then(|()| self.session(endpoint, session));
                deliver(&reply, accepted);
            }
            Message::Refuse { session, status } => {
                if let Err(error) = endpoint.refuse(session, status) {
                    self.closed(session, Closed::Failed(error));
                }
            }
            Message::Open { session, open } => match self.sessions.get_mut(&session) {
                Some(tx) if tx.opening.queue.len() >= ACCEPT_BACKLOG => {
                    open.fail(Closed::Failed(error_in(
                        self.alloc, endpoint.peer(session.conn), Step::Stream,
                        format_args!("too many pending stream opens"),
                    )));
                }
                Some(tx) => {
                    let first = tx.opening.queue.is_empty();
                    let queued = with alloc = tx.opening.grant.local() {
                        tx.opening.queue.try_push_back(open)
                    };
                    if let Err(refused) = queued {
                        refused.value.fail(Closed::Failed(error_in(
                            self.alloc, endpoint.peer(session.conn), Step::Stream,
                            format_args!("queueing a stream open: {}", refused.why),
                        )));
                    } else if first {
                        self.open(endpoint, session);
                    }
                }
                None => open.fail(gone_session(self.alloc, endpoint, session)),
            },
            Message::Send { stream, bytes, reply } => match self.streams.get_mut(&stream) {
                None => deliver(&reply, Err(StreamError::Gone)),
                // A timed-out write can still have a StreamSent event pending.
                Some(tx) if tx.sent.is_some() => {
                    deliver(&reply, Err(StreamError::Refused(error_in(
                        self.alloc, endpoint.peer(stream.conn), Step::Stream,
                        format_args!("a previous write on stream {} is still pending", stream.stream),
                    ))));
                }
                Some(tx) => match endpoint.send(stream, bytes.as_slice()) {
                    Ok(()) => tx.sent = Some(reply),
                    Err(error) => deliver(&reply, Err(StreamError::Refused(error))),
                },
            },
            Message::Finish { stream } => self.send_over(stream, endpoint.finish(stream)),
            Message::Reset { stream, code } => self.send_over(stream, endpoint.reset(stream, code)),
            Message::Stop { stream, code } => {
                if let Some(tx) = self.streams.get_mut(&stream) {
                    tx.pieces = None;
                }
                // A receive handle can only stop a receiving stream. If it is gone,
                // any outstanding write on its other half is gone too.
                match endpoint.stop(stream, code) {
                    Ok(()) => self.forget(stream),
                    Err(error) => self.send_over(stream, Err(error)),
                }
            }
            Message::Consumed { stream, bytes } => endpoint.consumed(stream, bytes),
            Message::Datagram { session, bytes, reply } => {
                deliver(&reply, endpoint.send_datagram(session, bytes.as_slice()))
            }
            Message::Close { session, code, reason } => {
                if let Err(error) = endpoint.close(session, code, &reason) {
                    self.closed(session, Closed::Failed(error));
                }
            }
            Message::SetIdentity { identity, reply } => deliver(&reply, endpoint.set_identity(identity)),
            Message::CloseAll { code, reason, reply } => {
                let queued = with alloc = self.alloc.local() { self.closing.try_push(reply) };
                match queued {
                    Ok(()) => endpoint.close_all(code, &reason),
                    Err(refused) => deliver(&refused.value, Err(AskError::Allocation(refused.why))),
                }
            }
            Message::Quit => {}
        }
    }

    /// The handle of a session that just opened, and the loop's side of it.
    fn session(&mut self, endpoint: &mut Endpoint<'static>, id: SessionId) -> Result<Session, Closed<'static>> {
        let alloc = self.alloc;
        let peer = endpoint.peer(id.conn).ok_or_else(|| gone_session(alloc, endpoint, id))?;
        if self.sessions.len() >= endpoint::MOST_CONNECTIONS {
            endpoint.close(id, 0, "").map_err(Closed::Failed)?;
            return Err(Closed::Failed(error_in(
                alloc, Some(peer), Step::Session, format_args!("too many open sessions"),
            )));
        }
        let (bi, bi_rx) = chan::bounded(ACCEPT_BACKLOG);
        let (uni, uni_rx) = chan::bounded(ACCEPT_BACKLOG);
        let (datagrams, datagrams_rx) = chan::bounded(DATAGRAMS_HELD);
        let (closed, closed_rx) = mailbox::latch(alloc);
        let opening = PendingOpens { queue: cap::VecDeque::new(), grant: alloc };
        self.sessions.insert(id, SessionTx { bi, uni, datagrams, closed, opening });
        let inner = SessionInner {
            id,
            peer,
            inbox: Arc::clone(&self.inbox),
            bi: bi_rx,
            uni: uni_rx,
            datagrams: datagrams_rx,
            closed: closed_rx,
            alloc,
        };
        Ok(Session { inner: Arc::new_in(inner, alloc) })
    }

    fn closed(&mut self, session: SessionId, closed: Closed<'static>) {
        if let Some(reply) = self.connects.remove(&session) {
            deliver(&reply, Err(closed.clone()));
        }
        if let Some(tx) = self.sessions.remove(&session) {
            tx.opening.fail(&closed);
            tx.closed.set(closed);
        }
    }

    /// The handles of a stream, and the loop's side of it: a [`SendStream`] unless it is the
    /// peer's unidirectional one, a [`RecvStream`] unless it is this side's.
    fn stream(&mut self, stream: StreamRef, opener: Opener) -> (Option<SendStream>, Option<RecvStream>) {
        if self.streams.len() >= endpoint::MOST_CONNECTIONS.saturating_mul(endpoint::MOST_STREAMS) {
            return (None, None);
        }
        let (sends, receives) = match (stream.direction(), opener) {
            (Direction::Bi, Opener::Here | Opener::Peer) => (true, true),
            (Direction::Uni, Opener::Here) => (true, false),
            (Direction::Uni, Opener::Peer) => (false, true),
        };
        let alloc = self.alloc;
        let mut tx = StreamTx { pieces: None, stopped: None, sent: None };
        let send = sends.then(|| {
            let (stopped, stopped_rx) = mailbox::latch(alloc);
            tx.stopped = Some(stopped);
            let inbox = Arc::clone(&self.inbox);
            SendStream { stream, inbox, stopped: stopped_rx, done: false, alloc }
        });
        let recv = receives.then(|| {
            // Grow on demand instead of preallocating WINDOW one-byte pieces per stream.
            // The sole producer in events checks the piece count before every data send.
            let (pieces, pieces_rx) = chan::unbounded();
            tx.pieces = Some(pieces);
            let inbox = Arc::clone(&self.inbox);
            let piece = Scratch::new(alloc);
            RecvStream { stream, inbox, pieces: pieces_rx, piece, at: 0, ended: false }
        });
        self.streams.insert(stream, tx);
        (send, recv)
    }

    /// Opens the streams asked for in `session`, in order, as far as the peer allows.
    fn open(&mut self, endpoint: &mut Endpoint<'static>, session: SessionId) {
        // Each pass opens one stream or stops: at most as many passes as asks queued.
        loop {
            let Some(tx) = self.sessions.get_mut(&session) else { return };
            let Some(next) = tx.opening.queue.front() else { return };
            let Some(result) = endpoint.open(session, next.direction()).transpose() else { return };
            let Some(open) = tx.opening.queue.pop_front() else { return };
            match result {
                Ok(stream) => match (open, self.stream(stream, Opener::Here)) {
                    (Opening::Bi(reply), (Some(send), Some(recv))) => deliver(&reply, Ok((send, recv))),
                    (Opening::Uni(reply), (Some(send), Some(_) | None)) => deliver(&reply, Ok(send)),
                    (open @ Opening::Bi(_), (Some(_), None))
                    | (open @ (Opening::Bi(_) | Opening::Uni(_)), (None, Some(_) | None)) => {
                        let reset = endpoint.reset(stream, 0);
                        let stop = match stream.direction() {
                            Direction::Bi => endpoint.stop(stream, 0),
                            Direction::Uni => Ok(()),
                        };
                        let failure = match (reset, stop) {
                            (Err(reset), Err(stop)) => error_in(
                                self.alloc, endpoint.peer(stream.conn), Step::Stream,
                                format_args!("reset failed: {reset}, stop failed: {stop}"),
                            ),
                            (Err(error), Ok(())) | (Ok(()), Err(error)) => error,
                            (Ok(()), Ok(())) => error_in(
                                self.alloc, endpoint.peer(stream.conn), Step::Stream,
                                format_args!("no handles available for stream {}", stream.stream),
                            ),
                        };
                        open.fail(Closed::Failed(failure));
                    }
                },
                Err(error) => open.fail(Closed::Failed(error)),
            }
        }
    }

    /// This side's half of `stream` is over: no `stopped` to tell.
    fn send_over(&mut self, stream: StreamRef, outcome: Result<(), Error<'static>>) {
        if let Some(tx) = self.streams.get_mut(&stream) {
            tx.stopped = None;
            if let Err(error) = outcome {
                if let Some(sent) = tx.sent.take() {
                    deliver(&sent, Err(StreamError::Refused(error)));
                }
            }
        }
        self.forget(stream);
    }

    fn forget(&mut self, stream: StreamRef) {
        if self.streams.get(&stream).is_some_and(StreamTx::over) {
            self.streams.remove(&stream);
        }
    }

    /// Hands each of the endpoint's events to the handle it is for.
    fn events(&mut self, endpoint: &mut Endpoint<'static>) -> Result<(), Error<'static>> {
        while let Some(event) = endpoint.next_event() {
            match event {
                Event::SessionRequest { session, request } => {
                    let inbox = Arc::clone(&self.inbox);
                    let request =
                        Request { session, request, inbox, answered: false, alloc: self.alloc };
                    if let Err(error) = self.incoming.try_send(request) {
                        let mut unsent = error.into_inner();
                        unsent.answered = true;
                        self.ask(endpoint, Message::Refuse { session, status: 503 });
                    }
                }
                Event::SessionOpened { session } => {
                    let Some(reply) = self.connects.remove(&session) else { continue };
                    deliver(&reply, self.session(endpoint, session));
                }
                Event::SessionClosed { session, closed } => self.closed(session, closed),
                Event::StreamOpened { session, stream } => {
                    if !self.sessions.contains_key(&session) {
                        continue;
                    }
                    let handles = self.stream(stream, Opener::Peer);
                    let Some(tx) = self.sessions.get(&session) else { continue };
                    match handles {
                        (Some(send), Some(recv)) => {
                            if let Err(error) = tx.bi.try_send((send, recv)) {
                                let (mut send, mut recv) = error.into_inner();
                                send.reset(0);
                                recv.stop(0);
                            }
                        }
                        (None, Some(recv)) => {
                            if let Err(error) = tx.uni.try_send(recv) {
                                error.into_inner().stop(0);
                            }
                        }
                        (Some(_), None) | (None, None) => {
                            return Err(error_in(
                                self.alloc, endpoint.peer(stream.conn), Step::Stream,
                                format_args!("peer stream {} has no receiver", stream.stream),
                            ));
                        }
                    }
                }
                Event::StreamData { stream, bytes } => {
                    let len = bytes.len();
                    let pieces = self.streams.get(&stream).and_then(|it| it.pieces.as_ref());
                    if len == 0 || len > super::WINDOW || pieces.is_some_and(|it| it.len() >= super::WINDOW) {
                        return Err(error_in(
                            self.alloc, endpoint.peer(stream.conn), Step::Stream,
                            format_args!("invalid receive window on stream {}", stream.stream),
                        ));
                    }
                    let taken = pieces.is_some_and(|it| it.try_send(Piece::Data(bytes)).is_ok());
                    if !taken {
                        // No reader: its drop stops the stream, and what came meanwhile is let go.
                        endpoint.consumed(stream, len);
                    }
                }
                Event::StreamFinished { stream } => self.recv_end(stream, Piece::Fin),
                Event::StreamReset { stream, code } => self.recv_end(stream, Piece::Reset(code)),
                Event::StreamStopped { stream, code } => {
                    if let Some(tx) = self.streams.get_mut(&stream) {
                        if let Some(sent) = tx.sent.take() {
                            deliver(&sent, Err(StreamError::Stopped(code)));
                        }
                        if let Some(stopped) = tx.stopped.take() {
                            stopped.set(code);
                        }
                    }
                    self.forget(stream);
                }
                Event::StreamSent { stream } => {
                    if let Some(sent) = self.streams.get_mut(&stream).and_then(|it| it.sent.take()) {
                        deliver(&sent, Ok(()));
                    }
                }
                // A handle's `finish` promises the FIN handed to QUIC, not its acknowledgement:
                // no handle waits on it.
                Event::StreamAcked { .. } => {}
                Event::StreamsAvailable { session } => self.open(endpoint, session),
                Event::Datagram { session, bytes } => {
                    if let Some(tx) = self.sessions.get(&session) {
                        // Full (the reader is behind) or gone: dropped, as datagrams may be.
                        try_deliver(&tx.datagrams, bytes);
                    }
                }
                // The core answered it; the explorer's peers are browsers, whose errors are
                // theirs to show.
                Event::Refused { .. } => {}
                Event::ConnectionClosed { conn, .. } => {
                    // Every session of it was closed first; what is left of its streams goes.
                    self.streams.retain(|stream, _| stream.conn != conn);
                }
                // The handles keep no tickets: a process that resumes sessions runs its
                // Endpoint in a loop of its own and keeps them (blaze-remote's HTTP/3 reads).
                Event::Ticket { .. } => {}
                Event::Request { .. } | Event::ResponseHead { .. } | Event::ResponseData { .. } | Event::RequestEnded { .. } => {
                    return Err(error_in(
                        self.alloc, None, Step::Request,
                        format_args!("plain HTTP/3 request event on a WebTransport driver"),
                    ));
                }
            }
        }
        Ok(())
    }

    fn recv_end(&mut self, stream: StreamRef, piece: Piece) {
        if let Some(pieces) = self.streams.get_mut(&stream).and_then(|tx| tx.pieces.take()) {
            deliver(&pieces, piece);
        }
        self.forget(stream);
    }
}

fn gone_session<'a>(
    alloc: SharedAlloc<'a>,
    endpoint: &Endpoint<'_>,
    session: SessionId,
) -> Closed<'a> {
    Closed::Failed(error_in(
        alloc,
        endpoint.peer(session.conn),
        Step::Session,
        format_args!("session {} of connection {} is not open", session.stream, session.conn.0),
    ))
}

/// What an effect of a [`Wired`] in flight was asked for.
#[derive(Debug)]
enum WireOp {
    Send,
    Recv,
    Timer { due: Duration },
}

/// [`Wire`] on blaze-core's driver, for a caller that runs an [`Endpoint`] in its own state
/// machine on its own thread (blaze-remote's HTTP/3 bucket): one UDP socket, bound with
/// [`Options::QUIC`]. Sends are gathered into one batch ([`pack`], segmentation offload) and
/// go out as the wait begins, or as the batch fills; the wait keeps one batch receive in
/// flight and arms a timer at its bound, so it ends at the first datagrams or the bound, on
/// the native driver and the simulation alike. Its floor and cost are [`Loop`]'s, less the
/// handles' thread hops: one `sendmmsg`/`sendmsg_x` per wait, one receive per wake.
pub struct Wired<'a, D: effects::Driver> {
    driver: D,
    alloc: SharedAlloc<'a>,
    failed: Option<Error<'a>>,
    epoch: Instant,
    sock: Dgram,
    local: SocketAddr,
    out: Batch,
    spare: FixedVec<Batch, MOST_SPARE>,
    next: u64,
    flying: BTreeMap<u64, WireOp, SharedAlloc<'a>>,
    receiving: bool,
    armed: Option<Duration>,
    // Driver: blaze-core's completions and effects are in std vectors.
    done: std::vec::Vec<effects::Completion>,
    effects: std::vec::Vec<Effect>,
}

impl<'a> Wired<'a, effects::Native> {
    /// A wire on the native driver, its socket bound at `at` (port 0: one the system picks,
    /// [`Wired::local`]). Read `epoch` just before binding. Elapsed time starts when
    /// the native driver starts. The wire's tables are in `alloc`.
    pub fn bind(
        at: SocketAddr,
        epoch: Instant,
        alloc: SharedAlloc<'a>,
    ) -> Result<Wired<'a, effects::Native>, Error<'a>> {
        // No file effect is asked: the root is never read. Driver: blaze-core's native driver
        // is made with a std path.
        let driver = effects::native(std::path::Path::new("/"), 1).map_err(|why| {
            config_error(alloc, format_args!("blaze-core's native driver: {why}"))
        })?;
        Wired::on(driver, epoch, at, alloc)
    }
}

impl<'a, D: effects::Driver> Wired<'a, D> {
    /// A wire on `driver`, whose clock started at `epoch`, its socket bound at `at`; waits at
    /// most [`START_WAIT`] for the bind. Its own tables are in `alloc`.
    pub fn on(
        mut driver: D,
        epoch: Instant,
        at: SocketAddr,
        alloc: SharedAlloc<'a>,
    ) -> Result<Wired<'a, D>, Error<'a>> {
        // Driver: blaze-core's effects and completions are in std vectors.
        let mut effects = std::vec::Vec::new();
        effects.push(Effect::Bind { at, options: Options::QUIC, tag: Tag(0) });
        let until = effects::wait::Deadline::after(driver.now(), START_WAIT);
        effects.push(Effect::Timer { after: START_WAIT, tag: Tag(1) });
        driver.submit(&mut effects);
        let mut done = std::vec::Vec::new();
        // Bounded: each poll waits at most to `until`, and the timer armed at it ends the
        // last; past it the bind is said stuck.
        let (sock, local) = loop {
            driver.poll(&mut done, until);
            if done.len() > 2 || done.iter().any(|it| it.tag.0 > 1)
                || done.iter().any(|it| it.tag == Tag(1) && !matches!(&it.done, effects::Done::Fired))
                || (done.len() == 2 && done.first().map(|it| it.tag) == done.last().map(|it| it.tag))
            {
                return Err(config_error(alloc, format_args!("unexpected UDP bind completions")));
            }
            if let Some(at_bind) = done.iter().position(|it| it.tag == Tag(0)) {
                match crate::NetDone::classify(done.swap_remove(at_bind).done) {
                    NetDone::Bound { sock, local } => break (sock, local),
                    NetDone::Failed(why) => {
                        return Err(config_error(
                            alloc,
                            format_args!("binding the UDP socket at {at}: {why}"),
                        ));
                    }
                    other @ (NetDone::Other(_) | NetDone::Read(_) | NetDone::Accepted(_)
                        | NetDone::Connected(_) | NetDone::Sent(_) | NetDone::Broken(_) | NetDone::HungUp
                        | NetDone::Resolved(_) | NetDone::Unresolved(_) | NetDone::Fired
                        | NetDone::Datagrams(_) | NetDone::SentDatagrams(_)
                        | NetDone::DatagramsFailed { .. }) => {
                        return Err(config_error(alloc, format_args!(
                            "unexpected UDP bind completion {:?}", core::mem::discriminant(&other),
                        )));
                    }
                }
            }
            if until.passed(driver.now()) {
                return Err(config_error(
                    alloc,
                    format_args!("binding the UDP socket at {at}: not bound in {START_WAIT:?}"),
                ));
            }
        };
        let mut flying = BTreeMap::new_in(alloc);
        // The bind's timer is still in flight unless it fired: it completes in a later wait.
        if !done.iter().any(|it| it.tag == Tag(1)) {
            flying.insert(1, WireOp::Timer { due: START_WAIT });
        }
        done.clear();
        Ok(Wired {
            driver,
            alloc,
            failed: None,
            epoch,
            sock,
            local,
            out: Batch::new(),
            spare: FixedVec::new(),
            next: 2,
            flying,
            receiving: false,
            armed: None,
            done,
            effects,
        })
    }

    /// The address its socket is bound at.
    pub fn local(&self) -> SocketAddr {
        self.local
    }

    /// A terminal socket or effect error. Wire has no failure variant, so after
    /// failure a finite wait only runs its timer and sends are dropped.
    pub fn failed(&self) -> Option<&Error<'a>> {
        self.failed.as_ref()
    }

    fn tag(&mut self, op: WireOp) -> Tag {
        while self.flying.contains_key(&self.next) {
            self.next = self.next.wrapping_add(1);
        }
        let tag = self.next;
        self.next = self.next.wrapping_add(1);
        self.flying.insert(tag, op);
        Tag(tag)
    }

    /// The batch gathered so far, sent.
    fn flush(&mut self) {
        if self.out.is_empty() {
            return;
        }
        if self.flying.len() >= MOST_EFFECTS.saturating_sub(2) {
            // Datagram loss is allowed. Leave space for a receive and a timer.
            self.out.clear();
            return;
        }
        let next = self.spare.pop().unwrap_or_default();
        let batch = core::mem::replace(&mut self.out, next);
        let tag = self.tag(WireOp::Send);
        self.effects.push(Effect::SendTo { sock: self.sock, batch, tag });
    }
}

impl<D: effects::Driver> Wire for Wired<'_, D> {
    fn epoch(&self) -> Instant {
        self.epoch
    }

    fn now(&mut self) -> Duration {
        self.driver.now()
    }

    fn send(&mut self, transmit: Transmit) {
        if self.failed.is_none() && pack(&mut self.out, transmit.to, &transmit.bytes) {
            self.flush();
            self.driver.submit(&mut self.effects);
        }
    }

    fn wait(&mut self, until: Duration, received: &mut dyn FnMut(SocketAddr, &[u8])) -> Waited {
        self.flush();
        // Bounded: each pass polls to `until` at most, and the timer armed at it ends that
        // poll; the loop ends at the first datagrams, or once `until` has passed.
        loop {
            if self.failed.is_some() && until == Duration::MAX {
                return Waited::Deadline;
            }
            if self.failed.is_none() && !self.receiving && self.flying.len() < MOST_EFFECTS {
                let slots = match receive_slots(self.alloc) {
                    Ok(slots) => slots,
                    Err(error) => {
                        self.failed = Some(error);
                        continue;
                    }
                };
                let into = self.spare.pop().unwrap_or_else(|| Batch::with_capacity(RECV_SLOTS, RECV_BYTES));
                let tag = self.tag(WireOp::Recv);
                self.effects.push(Effect::RecvFrom { sock: self.sock, into, slots, tag });
                self.receiving = true;
            }
            if self.armed.map_or(true, |armed| armed > until) && until != Duration::MAX {
                if self.flying.len() >= MOST_EFFECTS {
                    self.failed = Some(error_in(
                        self.alloc, None, Step::Session, format_args!("too many HTTP/3 effects in flight"),
                    ));
                    return Waited::Deadline;
                }
                let tag = self.tag(WireOp::Timer { due: until });
                self.effects.push(Effect::Timer { after: until.saturating_sub(self.driver.now()), tag });
                self.armed = Some(until);
            }
            self.driver.submit(&mut self.effects);
            self.driver.poll(&mut self.done, effects::wait::Deadline::at(until));
            let mut came = false;
            let mut done = core::mem::take(&mut self.done);
            for completion in done.drain(..) {
                let Some(op) = self.flying.remove(&completion.tag.0) else {
                    self.failed = Some(error_in(
                        self.alloc, None, Step::Session,
                        format_args!("no HTTP/3 effect in flight for {:?}", completion.tag),
                    ));
                    continue;
                };
                match (op, crate::NetDone::classify(completion.done)) {
                    (WireOp::Recv, NetDone::Datagrams(batch)) => {
                        self.receiving = false;
                        if let Err(error) = check_batch(&batch, self.alloc) {
                            self.failed = Some(error);
                            continue;
                        }
                        for (head, bytes) in batch.each() {
                            // A datagram cut short is not a QUIC packet: it goes, as the
                            // network may drop it.
                            if !head.truncated {
                                received(head.peer, bytes);
                                came = true;
                            }
                        }
                        recycle(&mut self.spare, batch);
                    }
                    (WireOp::Recv, NetDone::DatagramsFailed { batch, error }) => {
                        self.receiving = false;
                        recycle(&mut self.spare, batch);
                        // An ICMP error a peer's datagram caused: that peer's connection times
                        // out on its own, and the next pass receives again. Any other is the
                        // socket's, recorded for Wired::failed.
                        if !refused_by_peer(error.errno) {
                            self.failed = Some(error_in(
                                self.alloc, None, Step::Datagram,
                                format_args!("the UDP socket at {} failed: {error}", self.local),
                            ));
                        }
                    }
                    // A send that failed is dropped, as the network may drop it: QUIC sends again.
                    (WireOp::Send, NetDone::SentDatagrams(batch) | NetDone::DatagramsFailed { batch, .. }) => recycle(&mut self.spare, batch),
                    (WireOp::Timer { due }, NetDone::Fired) => {
                        if self.armed == Some(due) {
                            self.armed = None;
                        }
                    }
                    (op @ WireOp::Recv, done @ NetDone::SentDatagrams(_))
                    | (op @ WireOp::Send, done @ NetDone::Datagrams(_))
                    | (op @ (WireOp::Recv | WireOp::Send),
                        done @ (NetDone::Other(_) | NetDone::Read(_) | NetDone::Accepted(_)
                            | NetDone::Connected(_) | NetDone::Sent(_) | NetDone::Broken(_)
                            | NetDone::HungUp | NetDone::Resolved(_) | NetDone::Unresolved(_)
                            | NetDone::Bound { .. } | NetDone::Fired | NetDone::Failed(_)))
                    | (op @ WireOp::Timer { .. }, done @ (NetDone::Other(_) | NetDone::Read(_)
                        | NetDone::Accepted(_) | NetDone::Connected(_) | NetDone::Sent(_)
                        | NetDone::Broken(_) | NetDone::HungUp | NetDone::Resolved(_)
                        | NetDone::Unresolved(_) | NetDone::Bound { .. } | NetDone::Datagrams(_)
                        | NetDone::SentDatagrams(_) | NetDone::DatagramsFailed { .. } | NetDone::Failed(_))) => {
                        self.armed = None;
                        self.failed = Some(error_in(
                            self.alloc, None, Step::Session,
                            format_args!("{op:?} got unexpected completion {:?}", core::mem::discriminant(&done)),
                        ));
                    }
                }
            }
            self.done = done;
            if came {
                return Waited::Received;
            }
            if self.driver.now() >= until {
                return Waited::Deadline;
            }
        }
    }
}

#[cfg(test)]
mod tests;
