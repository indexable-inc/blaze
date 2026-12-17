//! The bucket as effects: what a machine asks ([`Op`]), what it is answered ([`Reply`]), and
//! the contract of whatever carries a machine's asks to a bucket ([`Bucket`]). The machines own
//! no IO and no clock: the time is given with every step, and each ask carries its own deadline.
//! The loop that carries a machine's asks is a driver, [`drive::drive`], outside this core.
//!
//! Requests are never retried. A failed or timed-out request ends the machine with a typed
//! [`Failure`] naming the object. The one loop that asks again is the root's compare-and-swap,
//! when another pusher moved the root, and it is bounded ([`crate::push::ROOT_TRIES`]).
//!
//! Everything a machine asks or is answered is in the allocator `'a` its caller names; object
//! names are inline ([`ObjectName`]).

#![blaze::sans_io]
#![deny(blaze::sans_io_core)]

use core::fmt;

use blaze_own::{Alloc, AllocFailure, BTreeMap, DropWith, FixedVec, String, cap, replace_linear};

use crate::{name::ObjectName, trust::Refusal};

pub mod drive;

/// Names one ask of a machine.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Ticket(pub u64);

/// An object body or ordered part list transferred with a bucket operation.
/// Only the receiving transport can append chunks before handing off a reply.
pub struct Payload<'a, T> {
    data: cap::Vec<T>,
    alloc: Alloc<'a>,
}

impl<'a, T> Payload<'a, T> {
    pub(crate) fn seal(#[blaze::consumes] data: cap::Vec<T>, alloc: Alloc<'a>) -> Self {
        Self { data, alloc }
    }

    pub fn from_slice(items: &[T], alloc: Alloc<'a>) -> Result<Self, AllocFailure>
    where
        T: Clone,
    {
        let data = with alloc = alloc { cap::Vec::try_from_slice(items)? };
        Ok(Self::seal(data, alloc))
    }

    pub fn as_slice(&self) -> &[T] {
        self.data.as_slice()
    }
}

#[cfg(feature = "sign")]
impl<'a> Payload<'a, u8> {
    pub(crate) fn new(alloc: Alloc<'a>) -> Self {
        Self::seal(cap::Vec::new(), alloc)
    }

    pub(crate) fn try_extend_from_slice(&mut self, bytes: &[u8]) -> Result<(), AllocFailure> {
        with alloc = self.alloc { self.data.try_extend_from_slice(bytes) }
    }
}

impl<T> core::ops::Deref for Payload<'_, T> {
    type Target = [T];

    fn deref(&self) -> &[T] {
        self.as_slice()
    }
}

impl<T: PartialEq> PartialEq for Payload<'_, T> {
    fn eq(&self, other: &Self) -> bool {
        self.as_slice() == other.as_slice()
    }
}

impl<T: Eq> Eq for Payload<'_, T> {}

impl<T: fmt::Debug> fmt::Debug for Payload<'_, T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(self.as_slice(), f)
    }
}

impl<T> Drop for Payload<'_, T> {
    fn drop(&mut self) {
        replace_linear(&mut self.data, cap::Vec::new()).drop_with(self.alloc);
    }
}

/// A put's precondition.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Cond<'a> {
    /// None.
    Any,
    /// The object does not exist (`If-None-Match: *`).
    Absent,
    /// The object's etag is this (`If-Match`).
    Matches(String<Alloc<'a>>),
}

#[derive(PartialEq, Eq, Debug)]
pub enum Op<'a> {
    /// The object, or `len` bytes of it at `at`. More than `most` bytes is a failure.
    Get { name: ObjectName, range: Option<(u64, u64)>, most: u64 },
    /// Whether the object exists, and its length.
    Head { name: ObjectName },
    Put { name: ObjectName, bytes: Payload<'a, u8>, cond: Cond<'a> },
    /// Starts a multipart upload.
    Begin { name: ObjectName },
    Part { name: ObjectName, upload: String<Alloc<'a>>, number: u32, bytes: Payload<'a, u8> },
    Finish { name: ObjectName, upload: String<Alloc<'a>>, parts: Payload<'a, (u32, String<Alloc<'a>>)>, cond: Cond<'a> },
}

impl Op<'_> {
    pub fn name(&self) -> &ObjectName {
        match self {
            Op::Get { name, .. } | Op::Head { name } | Op::Put { name, .. } | Op::Begin { name } | Op::Part { name, .. } | Op::Finish { name, .. } => name,
        }
    }

    /// The bytes it sends.
    pub fn sends(&self) -> u64 {
        match self {
            Op::Put { bytes, .. } | Op::Part { bytes, .. } => crate::wide(bytes.len()),
            Op::Get { .. } | Op::Head { .. } | Op::Begin { .. } | Op::Finish { .. } => 0,
        }
    }

    /// The bytes it may receive.
    pub fn receives(&self) -> u64 {
        match self {
            Op::Get { range: Some((_, len)), .. } => *len,
            Op::Get { most, .. } => *most,
            Op::Head { .. } | Op::Put { .. } | Op::Begin { .. } | Op::Part { .. } | Op::Finish { .. } => 0,
        }
    }
}

#[derive(PartialEq, Eq, Debug)]
pub enum Reply<'a> {
    Got { bytes: Payload<'a, u8>, etag: String<Alloc<'a>> },
    Missing,
    Exists { len: u64 },
    /// A put, part or finish took effect.
    Done { etag: String<Alloc<'a>> },
    Begun { upload: String<Alloc<'a>> },
    /// A put's precondition did not hold.
    Precondition,
    /// The request failed: why, as the driver says it, never holding a credential.
    Failed { why: String<Alloc<'a>> },
    /// No answer by the ask's deadline.
    TimedOut,
}

/// One ask: the op and the time (ms on the machine's clock) it must be answered by.
#[derive(PartialEq, Eq, Debug)]
pub struct Asked<'a> {
    pub ticket: Ticket,
    pub op: Op<'a>,
    pub deadline_ms: u64,
}

/// The asks of one step, in the machine's allocator.
pub type Asks<'a> = Messages<'a, Asked<'a>>;
/// The answers handed to one step, in the machine's allocator.
pub type Replies<'a> = Messages<'a, (Ticket, Reply<'a>)>;

/// A step transfers a whole FIFO. Keep the first refusal until the step boundary
/// so a failed enqueue cannot silently turn into a missing ticket. Count even
/// refused replies as delivered when retiring the transport's in-flight work.
pub struct Messages<'a, T> {
    pending: cap::VecDeque<T>,
    alloc: Alloc<'a>,
    failure: Option<AllocFailure>,
    delivered: usize,
}

impl<'a, T> Messages<'a, T> {
    pub fn new(alloc: Alloc<'a>) -> Self {
        Self { pending: cap::VecDeque::new(), alloc, failure: None, delivered: 0 }
    }

    pub fn failure(&self) -> Option<AllocFailure> {
        self.failure
    }

    pub fn len(&self) -> usize {
        self.delivered
    }

    pub fn is_empty(&self) -> bool {
        self.delivered == 0
    }

    pub fn iter(&self) -> impl Iterator<Item = &T> {
        self.pending.iter()
    }

    #[cfg(feature = "bucket")]
    pub(crate) fn refuse(&mut self, cause: AllocFailure) {
        self.failure = self.failure.or(Some(cause));
        self.delivered = self.delivered.saturating_add(1);
    }

    /// Enqueue an item, retaining any refusal for the consumer of this step.
    pub fn push(&mut self, item: T) {
        self.delivered = self.delivered.saturating_add(1);
        if self.failure.is_none() {
            let result = with alloc = self.alloc { self.pending.try_push_back(item) };
            if let Err(refused) = result {
                self.failure = Some(refused.why);
            }
        }
    }

    #[cfg(feature = "sign")]
    pub(crate) fn extend(&mut self, other: Self) {
        if let Some(cause) = other.failure {
            self.failure = self.failure.or(Some(cause));
            self.delivered = self.delivered.saturating_add(other.delivered);
        } else {
            for item in other {
                self.push(item);
            }
        }
    }
}

impl<T> Iterator for Messages<'_, T> {
    type Item = T;

    fn next(&mut self) -> Option<T> {
        let item = self.pending.pop_front()?;
        self.delivered -= 1;
        Some(item)
    }
}

impl<T: fmt::Debug> fmt::Debug for Messages<'_, T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Messages").field("count", &self.delivered).field("failure", &self.failure).finish()
    }
}

impl<T> Drop for Messages<'_, T> {
    fn drop(&mut self) {
        replace_linear(&mut self.pending, cap::VecDeque::new()).drop_with(self.alloc);
    }
}

/// A request's base allowance.
pub const BASE_MS: u64 = 15_000;
/// The slowest transfer allowed: 1 MiB/s, so 1 KiB a millisecond.
pub const BYTES_PER_MS: u64 = 1 << 10;

/// The deadline of `op` asked at `now_ms`: [`BASE_MS`] plus its bytes at [`BYTES_PER_MS`].
pub fn deadline(now_ms: u64, op: &Op<'_>) -> u64 {
    now_ms.saturating_add(BASE_MS).saturating_add(op.sends().saturating_add(op.receives().min(4 << 30)) / BYTES_PER_MS)
}

/// What a machine ended with when it did not succeed.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Failure<'a> {
    /// A request or response allocation was refused.
    Allocation(AllocFailure),
    /// An object was refused.
    Refused(Refusal),
    /// The bucket did not answer a request for `object`: why, as the driver said it.
    Unreachable { object: ObjectName, why: String<Alloc<'a>> },
    /// No answer for `object` by its deadline.
    TimedOut { object: ObjectName },
    /// An object a signed object names is not in the bucket.
    Missing { object: ObjectName },
    /// The root moved under each of `tries` attempts.
    Contended { root: ObjectName, tries: u32 },
    /// Without compare-and-swap, the root read back is not the one put.
    LostRace { root: ObjectName },
    /// What a command needs and is not set: each by its setting's name.
    NotConfigured { missing: FixedVec<String<Alloc<'a>>, 5> },
    /// A sink refused what was handed to it: why, in the sink's words.
    Sink(String<Alloc<'a>>),
    /// A machine or driver was used against its contract.
    Misused(Misuse<'a>),
}

/// How a machine or driver was used against its contract: a bug, named.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Misuse<'a> {
    /// A machine asked to wait with nothing in flight.
    WaitsWithNothingAsked,
    /// A machine took `steps` steps without ending.
    NoEnd { steps: u64 },
    /// An answer to a ticket that was not asked or was already answered.
    UnknownTicket(Ticket),
    /// An answer of the wrong kind for what was asked of `object`.
    WrongAnswer { object: ObjectName, kind: &'static str },
    /// Blocks of `object` answered before its head was held.
    BlocksWithoutHead { object: ObjectName },
    /// No key list held after reading one.
    NoKeyList,
    /// An answer for the segment `object`, not asked.
    SegmentNotAsked { object: ObjectName },
    /// A bundle's segment not held after fetching it.
    BundleSegmentNotHeld,
    /// A shard loaded with no merge going on.
    ShardWithoutMerge,
    /// The root's answer did not move the push on.
    RootAnswerStalled,
    /// A find that ended before it asked anything.
    FindEndedBeforeAsking,
    /// A driver could not start: what it was starting, and why in its words.
    Driver { what: &'static str, why: String<Alloc<'a>> },
}

#[cfg(feature = "sign")]
impl<'a> Failure<'a> {
    pub(crate) fn not_configured(why: String<Alloc<'a>>) -> Self {
        let mut missing = FixedVec::new();
        match missing.push(why) {
            Ok(()) => Self::NotConfigured { missing },
            Err(full) => Self::Allocation(AllocFailure::CapacityOverflow {
                what: "missing cache settings", len: full.cap, additional: 1,
            }),
        }
    }
}

impl From<AllocFailure> for Failure<'_> {
    fn from(why: AllocFailure) -> Self {
        Self::Allocation(why)
    }
}

impl<'a> From<Refusal> for Failure<'a> {
    fn from(refusal: Refusal) -> Failure<'a> {
        Failure::Refused(refusal)
    }
}

impl fmt::Display for Failure<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Failure::Allocation(why) => write!(f, "{why}"),
            Failure::Refused(refusal) => write!(f, "{refusal}"),
            Failure::Unreachable { object, why } => write!(f, "{object}: the bucket did not answer: {why} (not asked again)"),
            Failure::TimedOut { object } => write!(f, "{object}: no answer by its deadline (not asked again)"),
            Failure::Missing { object } => write!(f, "{object}: named by a signed object but not in the bucket"),
            Failure::Contended { root, tries } => write!(f, "{root}: another pusher moved the root under each of {tries} attempts"),
            Failure::LostRace { root } => write!(f, "{root}: the root read back is another pusher's (the bucket has no compare-and-swap); this push's run is not indexed, push again"),
            Failure::NotConfigured { missing } => {
                f.write_str("not configured: ")?;
                for (i, it) in missing.iter().enumerate() {
                    if i > 0 {
                        f.write_str(", ")?;
                    }
                    f.write_str(it)?;
                }
                Ok(())
            }
            Failure::Sink(why) => write!(f, "what was fetched was not taken: {why}"),
            Failure::Misused(misuse) => write!(f, "misused: {misuse}"),
        }
    }
}

impl core::error::Error for Failure<'_> {}

impl fmt::Display for Misuse<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Misuse::WaitsWithNothingAsked => f.write_str("a machine waits with nothing asked"),
            Misuse::NoEnd { steps } => write!(f, "a machine took {steps} steps without ending"),
            Misuse::UnknownTicket(ticket) => write!(f, "an answer to ticket {} that was not asked or was answered", ticket.0),
            Misuse::WrongAnswer { object, kind } => write!(f, "{object}: an answer of the wrong kind: {kind}"),
            Misuse::BlocksWithoutHead { object } => write!(f, "{object}: blocks without a head"),
            Misuse::NoKeyList => f.write_str("no key list after reading it"),
            Misuse::SegmentNotAsked { object } => write!(f, "{object}: an answer for a segment not asked"),
            Misuse::BundleSegmentNotHeld => f.write_str("a bundle's segment not held"),
            Misuse::ShardWithoutMerge => f.write_str("a shard loaded with no merge"),
            Misuse::RootAnswerStalled => f.write_str("the root's answer did not move the push on"),
            Misuse::FindEndedBeforeAsking => f.write_str("a find that ended before it asked"),
            Misuse::Driver { what, why } => write!(f, "starting {what}: {why}"),
        }
    }
}

/// A failure for a reply that is not a success to what was asked of `object`.
pub(crate) fn failed(object: ObjectName, reply: Reply<'_>) -> Failure<'_> {
    match reply {
        Reply::Failed { why } => Failure::Unreachable { object, why },
        Reply::TimedOut => Failure::TimedOut { object },
        Reply::Missing => Failure::Missing { object },
        other @ (Reply::Got { .. } | Reply::Exists { .. } | Reply::Done { .. } | Reply::Begun { .. } | Reply::Precondition) =>
            Failure::Misused(Misuse::WrongAnswer { object, kind: kind(&other) }),
    }
}

fn kind(reply: &Reply<'_>) -> &'static str {
    match reply {
        Reply::Got { .. } => "got",
        Reply::Missing => "missing",
        Reply::Exists { .. } => "exists",
        Reply::Done { .. } => "done",
        Reply::Begun { .. } => "begun",
        Reply::Precondition => "precondition failed",
        Reply::Failed { .. } => "failed",
        Reply::TimedOut => "timed out",
    }
}

/// A machine's step.
#[derive(Debug)]
pub enum Step<'a, T> {
    /// These asks, and then the next replies (possibly none new, when it waits on earlier ones).
    Ask(Asks<'a>),
    Done(Result<T, Failure<'a>>),
}

impl<'a, T> Step<'a, T> {
    pub(crate) fn ask(asks: Asks<'a>) -> Self {
        match asks.failure() {
            Some(cause) => Self::Done(Err(Failure::Allocation(cause))),
            None => Self::Ask(asks),
        }
    }
}

/// A sans-IO machine over a bucket, in the allocator `'a`.
pub trait Machine<'a> {
    type Out;
    /// What it hands on as it goes (a fetched segment), taken by the driver's sink.
    type Item;

    fn step(&mut self, now_ms: u64, replies: Replies<'a>) -> Step<'a, Self::Out>;

    /// The next item ready to hand on.
    fn take(&mut self) -> Option<Self::Item> {
        None
    }
}

/// Requests and bytes, both ways.
#[derive(Clone, Copy, PartialEq, Eq, Default, Debug)]
pub struct Counts {
    pub requests: u64,
    pub sent: u64,
    pub received: u64,
}

/// What carries asks to a bucket: the HTTP drivers, or the fake in tests. Its answers are in the
/// allocator `'a` of the machines it serves.
pub trait Bucket<'a> {
    /// Its clock, in ms.
    fn now_ms(&mut self) -> u64;
    fn send(&mut self, asked: Asks<'a>);
    /// Asks not yet answered.
    fn in_flight(&self) -> usize;
    /// Blocks until at least one ask is answered (or its deadline passes, answered
    /// [`Reply::TimedOut`]); every answer ready.
    fn wait(&mut self) -> Replies<'a>;
    fn counts(&self) -> Counts;
}

/// The most steps a machine may take: past it, it is not making progress.
pub const STEPS_MOST: u64 = 1 << 24;

/// Hands out tickets and remembers what each was for.
#[derive(Debug)]
pub(crate) struct Pending<'a, P> {
    next: u64,
    asked: BTreeMap<u64, P, Alloc<'a>>,
}

impl<'a, P> Pending<'a, P> {
    pub(crate) fn new(alloc: Alloc<'a>) -> Pending<'a, P> {
        Pending { next: 0, asked: BTreeMap::new_in(alloc) }
    }

    pub(crate) fn ask(&mut self, out: &mut Asks<'a>, now_ms: u64, op: Op<'a>, what: P) -> Result<(), Failure<'a>> {
        let ticket = Ticket(self.next);
        let Some(next) = self.next.checked_add(1) else {
            return Err(AllocFailure::CapacityOverflow { what: "bucket tickets", len: self.asked.len(), additional: 1 }.into());
        };
        self.asked.try_insert(ticket.0, what).map_err(|error| error.why)?;
        out.push(Asked { ticket, deadline_ms: deadline(now_ms, &op), op });
        if let Some(cause) = out.failure() {
            self.asked.remove(&ticket.0);
            return Err(cause.into());
        }
        self.next = next;
        Ok(())
    }

    pub(crate) fn take(&mut self, ticket: Ticket) -> Result<P, Failure<'a>> {
        self.asked.remove(&ticket.0).ok_or(Failure::Misused(Misuse::UnknownTicket(ticket)))
    }

    pub(crate) fn is_empty(&self) -> bool {
        self.asked.is_empty()
    }

    #[cfg(feature = "sign")]
    pub(crate) fn len(&self) -> usize {
        self.asked.len()
    }
}
