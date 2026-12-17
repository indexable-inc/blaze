//! The in-memory bucket of the simulation: one shared object map, any number of clients on it,
//! each with its own virtual clock, latency, faults and counts. An op takes effect when its
//! answer is delivered, so clients stepped in turn interleave at request grain.
//!
//! Faults, per client, each drawn from the tape the client is given (a case's one tape, so a
//! failure shrinks with its schedule):
//! - `fail_one_in`: the op does not take effect, answered [`Reply::Failed`];
//! - `ambiguous_one_in`: the op takes effect, answered [`Reply::Failed`] (the answer was lost);
//! - `timeout_one_in`: no answer by the deadline, answered [`Reply::TimedOut`]; it takes effect
//!   or not, by a coin;
//! - `crash_after`: after that many ops took effect, the client is dead: nothing more takes
//!   effect, every answer is [`Reply::Failed`]. A crash at every step is a run per value.
//!
//! A test core on blaze-own, with no std: the store, its clients and every answer are in the
//! allocator the store is made in ([`shared`]), the test's heap.

use core::cell::RefCell;

use blaze_own::{Alloc, BTreeMap, Rc, String, Vec, format_in};
use blaze_sim::Tape;

use crate::{
    bucket::{Asked, Asks, Bucket, Cond, Counts, Op, Replies, Reply, Ticket},
    name::ObjectName,
};

#[derive(Clone, Debug)]
pub(crate) struct Object<'a> {
    pub(crate) bytes: Vec<u8, Alloc<'a>>,
    pub(crate) version: u64,
}

impl<'a> Object<'a> {
    fn etag(&self, alloc: Alloc<'a>) -> String<Alloc<'a>> {
        format_in!(alloc, "\"v{}\"", self.version)
    }
}

/// The etag of part `number`, `len` bytes long.
fn part_etag(number: u32, len: usize, alloc: Alloc<'_>) -> String<Alloc<'_>> {
    format_in!(alloc, "\"p{number}-{len}\"")
}

/// An upload begun: the object it is for, and its parts by number.
type Upload<'a> = (ObjectName, BTreeMap<u32, Vec<u8, Alloc<'a>>, Alloc<'a>>);

#[derive(Clone)]
pub(crate) struct Store<'a> {
    alloc: Alloc<'a>,
    pub(crate) objects: BTreeMap<String<Alloc<'a>>, Object<'a>, Alloc<'a>>,
    uploads: BTreeMap<String<Alloc<'a>>, Upload<'a>, Alloc<'a>>,
    next_version: u64,
    next_upload: u64,
    /// Requests asked of the bucket by every client.
    pub(crate) requests: u64,
    /// Parts of multipart uploads taken, and uploads finished into an object.
    pub(crate) parts: u64,
    pub(crate) multipart: u64,
}

impl<'a> Store<'a> {
    /// No objects, everything in `alloc`.
    pub(crate) fn new(alloc: Alloc<'a>) -> Store<'a> {
        Store { alloc, objects: BTreeMap::new_in(alloc), uploads: BTreeMap::new_in(alloc), next_version: 0, next_upload: 0, requests: 0, parts: 0, multipart: 0 }
    }

    /// The allocator everything of the store is in.
    pub(crate) fn alloc(&self) -> Alloc<'a> {
        self.alloc
    }

    fn version(&mut self) -> u64 {
        self.next_version += 1;
        self.next_version
    }

    fn holds(&self, name: &str, cond: &Cond<'_>) -> bool {
        match (cond, self.objects.get(name)) {
            (Cond::Any, _) => true,
            (Cond::Absent, found) => found.is_none(),
            (Cond::Matches(etag), Some(it)) => it.etag(self.alloc) == *etag,
            (Cond::Matches(_), None) => false,
        }
    }

    /// `op` taking effect: its answer.
    pub(crate) fn apply(&mut self, op: &Op<'_>) -> Reply<'a> {
        let alloc = self.alloc;
        let name: &str = op.name();
        match op {
            Op::Get { range, most, .. } => {
                let Some(it) = self.objects.get(name) else { return Reply::Missing };
                let bytes = match range {
                    None => it.bytes.as_slice(),
                    Some((at, len)) => {
                        let (Ok(start), Ok(size)) = (usize::try_from(*at), usize::try_from(*len)) else {
                            return Reply::Failed { why: format_in!(alloc, "{name}: range exceeds address space") };
                        };
                        let Some(part) = it.bytes.as_slice().get(start..).and_then(|tail| tail.get(..size)) else {
                            return Reply::Failed { why: format_in!(alloc, "{name}: range outside the object") };
                        };
                        part
                    },
                };
                if crate::wide(bytes.len()) > *most {
                    return Reply::Failed { why: format_in!(alloc, "{name}: {} bytes, more than the {most} asked at most", bytes.len()) };
                }
                Reply::Got { bytes: crate::bucket::Payload::from_slice(bytes, alloc).expect("fake reply"), etag: it.etag(alloc) }
            }
            Op::Head { .. } => self.objects.get(name).map_or(Reply::Missing, |it| Reply::Exists { len: crate::wide(it.bytes.len()) }),
            Op::Put { bytes, cond, .. } => {
                if !self.holds(name, cond) {
                    return Reply::Precondition;
                }
                let version = self.version();
                let object = Object { bytes: Vec::from_slice_in(bytes, alloc), version };
                let etag = object.etag(alloc);
                self.objects.insert(String::from_str_in(name, alloc), object);
                Reply::Done { etag }
            }
            Op::Begin { .. } => {
                self.next_upload += 1;
                let upload = format_in!(alloc, "upload-{}", self.next_upload);
                self.uploads.insert(upload.clone(), (*op.name(), BTreeMap::new_in(alloc)));
                Reply::Begun { upload }
            }
            Op::Part { name: object, upload, number, bytes } => match self.uploads.get_mut(upload.as_str()) {
                Some((for_name, parts)) if *for_name == *object => {
                    parts.insert(*number, Vec::from_slice_in(bytes, alloc));
                    self.parts += 1;
                    Reply::Done { etag: part_etag(*number, bytes.len(), alloc) }
                }
                Some(_) | None => Reply::Failed { why: format_in!(alloc, "{name}: no such upload") },
            },
            Op::Finish { name: object, upload, parts, cond } => {
                let Some((for_name, held)) = self.uploads.get(upload.as_str()) else {
                    return Reply::Failed { why: format_in!(alloc, "{name}: no such upload") };
                };
                let wrong = *for_name != *object || parts.len() != held.len()
                    || parts.iter().zip(held.iter()).any(|((n, etag), (number, bytes))| {
                        n != number || part_etag(*n, bytes.len(), alloc) != *etag
                    });
                if wrong {
                    return Reply::Failed { why: format_in!(alloc, "{name}: parts not the ones uploaded") };
                }
                if !self.holds(name, cond) {
                    self.uploads.remove(upload.as_str());
                    return Reply::Precondition;
                }
                let (_, held) = self.uploads.remove(upload.as_str()).expect("just seen");
                let mut bytes = Vec::new_in(alloc);
                for part in held.values() {
                    bytes.extend_from_slice(part);
                }
                self.multipart += 1;
                let version = self.version();
                let object = Object { bytes, version };
                let etag = object.etag(alloc);
                self.objects.insert(String::from_str_in(name, alloc), object);
                Reply::Done { etag }
            }
        }
    }
}

pub(crate) type Shared<'a> = Rc<RefCell<Store<'a>>, Alloc<'a>>;

/// An empty bucket, everything of it in `alloc`.
pub(crate) fn shared(alloc: Alloc<'_>) -> Shared<'_> {
    Rc::new_in(RefCell::new(Store::new(alloc)), alloc)
}

/// A copy of the bucket as it is: a run from this point that leaves the original as it was.
pub(crate) fn fork<'a>(store: &Shared<'a>) -> Shared<'a> {
    let copy = store.borrow().clone();
    let alloc = copy.alloc;
    Rc::new_in(RefCell::new(copy), alloc)
}

#[derive(Clone, Copy, Default, Debug)]
pub(crate) struct Faults {
    /// Latency of an answer: up to this many ms.
    pub(crate) latency_ms: u64,
    pub(crate) fail_one_in: u64,
    pub(crate) ambiguous_one_in: u64,
    pub(crate) timeout_one_in: u64,
    pub(crate) crash_after: Option<u64>,
}

struct Flying<'a> {
    ticket: Ticket,
    op: Op<'a>,
    ready_ms: u64,
    deadline_ms: u64,
}

impl Flying<'_> {
    /// When it is delivered: when ready, or just past its deadline.
    fn due(&self) -> u64 {
        self.ready_ms.min(self.deadline_ms + 1)
    }
}

/// One client of the fake bucket, answering in its store's allocator.
pub(crate) struct Fake<'a> {
    store: Shared<'a>,
    alloc: Alloc<'a>,
    /// Where the client's latencies and faults are drawn from.
    tape: Tape,
    faults: Faults,
    now: u64,
    flying: Vec<Flying<'a>, Alloc<'a>>,
    applied: u64,
    counts: Counts,
}

impl<'a> Fake<'a> {
    /// A client drawing from `tape`. With `Faults::default()` it draws nothing.
    pub(crate) fn new(store: &Shared<'a>, tape: &Tape, faults: Faults) -> Fake<'a> {
        let alloc = store.borrow().alloc;
        Fake { store: Rc::clone(store), alloc, tape: tape.clone(), faults, now: 0, flying: Vec::new_in(alloc), applied: 0, counts: Counts::default() }
    }

    pub(crate) fn dead(&self) -> bool {
        self.faults.crash_after.is_some_and(|it| self.applied >= it)
    }

    fn deliver(&mut self, it: Flying<'a>) -> (Ticket, Reply<'a>) {
        let alloc = self.alloc;
        if self.dead() {
            return (it.ticket, Reply::Failed { why: String::from_str_in("the client crashed", alloc) });
        }
        let late = it.ready_ms > it.deadline_ms;
        if late {
            // Calm: the late op took effect.
            if !self.tape.coin("a late op is lost") {
                self.applied += 1;
                drop(self.store.borrow_mut().apply(&it.op));
            }
            return (it.ticket, Reply::TimedOut);
        }
        if self.tape.one_in(self.faults.fail_one_in, "the op fails") {
            return (it.ticket, Reply::Failed { why: format_in!(alloc, "{}: injected failure", it.op.name()) });
        }
        self.applied += 1;
        let reply = self.store.borrow_mut().apply(&it.op);
        if self.tape.one_in(self.faults.ambiguous_one_in, "the answer is lost") {
            return (it.ticket, Reply::Failed { why: format_in!(alloc, "{}: injected failure after it took effect", it.op.name()) });
        }
        if let Reply::Got { bytes, .. } = &reply {
            self.counts.received += crate::wide(bytes.len());
        }
        (it.ticket, reply)
    }

    /// Delivers every answer ready by now, the earliest first; `None` with nothing in flight.
    pub(crate) fn deliver_next(&mut self) -> Option<Replies<'a>> {
        let first = self.flying.iter().map(Flying::due).min()?;
        self.now = self.now.max(first);
        let mut out = Replies::new(self.alloc);
        let mut i = 0;
        while i < self.flying.len() {
            if self.flying[i].due() <= self.now {
                let it = self.flying.remove_shift(i);
                out.push(self.deliver(it));
            } else {
                i += 1;
            }
        }
        Some(out)
    }
}

impl<'a> Bucket<'a> for Fake<'a> {
    fn now_ms(&mut self) -> u64 {
        self.now
    }

    fn send(&mut self, asked: Asks<'a>) {
        for Asked { ticket, op, deadline_ms } in asked {
            assert!(self.flying.iter().all(|it| it.ticket != ticket), "ticket {} asked twice while in flight", ticket.0);
            self.counts.requests += 1;
            self.counts.sent += op.sends();
            self.store.borrow_mut().requests += 1;
            let latency = if self.faults.latency_ms == 0 { 1 } else { 1 + self.tape.below(self.faults.latency_ms, "latency ms") };
            let ready_ms = if self.tape.one_in(self.faults.timeout_one_in, "the op times out") { deadline_ms + 1 } else { self.now + latency };
            self.flying.push(Flying { ticket, op, ready_ms, deadline_ms });
        }
    }

    fn in_flight(&self) -> usize {
        self.flying.len()
    }

    fn wait(&mut self) -> Replies<'a> {
        let alloc = self.alloc;
        self.deliver_next().unwrap_or_else(|| Replies::new(alloc))
    }

    fn counts(&self) -> Counts {
        self.counts
    }
}
