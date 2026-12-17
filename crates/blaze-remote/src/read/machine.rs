//! The read path as a sans-IO machine (rule 14): given a batch of keys the command misses
//! locally, it decides which objects and byte ranges to ask an origin for, checks every byte it
//! is answered, and answers each key found (its bytes, verified), absent (the origin proves it
//! does not hold it) or not fetched (why). It owns no IO and no clock: the time comes with each
//! step, and each ask carries its deadline.
//!
//! A batch goes in waves, each wave's asks in parallel up to [`Limits::in_flight_most`]:
//!
//! 1. the head (once a command), its signature checked;
//! 2. the manifest it names (once a command), checked against the head's digest;
//! 3. each segment's summary (once a command), checked against its row: its fuse filter and its
//!    pages' first keys say, with no request, which page of which segment may hold each key;
//! 4. those index pages (each once a command), each checked against its digest in the summary;
//! 5. the payloads, read in place from the segments by range: payloads of one segment that lie
//!    within [`Limits::gap_most`] of each other are one range, up to [`Limits::range_most`];
//!    each payload is checked against its value digest before it is answered.
//!
//! With [`Limits::prefix_most`] above 0 (the published set's reader, published.md), waves 1 to 3
//! are one: the `prefix` object, the head, the manifest and every summary in one read, each
//! part checked as its own object is. A batch is then at most three waves.
//!
//! A failure (an origin's error, a short read, an ask past its deadline, a refused object) is
//! kept for the rest of the command against what it was about (the head, the manifest, or one
//! segment), so it is never asked again (no retry, rule 3); each key it leaves unknown is
//! answered [`Answer::Unfetched`] with the failure. That is the one place the command goes on
//! without what it asked for, and it is the design: reading the cache is an optimisation of a
//! local computation that makes the same bytes (rule 25), so its absence changes no output; it
//! is never silent, as the caller prints what was not fetched and why (remote-read.md).

#![blaze::sans_io]
#![deny(blaze::sans_io_core)]

use core::fmt;

use blaze_cas::plain::{Entry, Namespace};
use blaze_ids::ContentId;
use blaze_keyed::kind::Tag;
use blaze_own::{Alloc, AllocFailure, BTreeMap, DropWith, LinearGuard, cap, replace_linear};

use super::form::{self, HEAD_LEN, Head, HeadCheck, Object, REMOTE_ENTRY, Refused, Row, Summary};

/// Every bound of the read path (rule 18): what a batch may ask, hold and wait for.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Limits {
    /// Keys one batch asks for.
    pub keys_most: u32,
    /// One record's bytes: a longer one is not fetched.
    pub record_most: u32,
    /// Payload bytes one batch fetches.
    pub batch_bytes_most: u64,
    /// One coalesced range's bytes (a record longer than this is a range of its own).
    pub range_most: u32,
    /// Bytes between two payloads still read as one range.
    pub gap_most: u32,
    /// Requests one batch makes.
    pub asks_most: u32,
    /// Requests in flight at once.
    pub in_flight_most: u32,
    /// Each request's deadline, from when it is asked.
    pub ask_ns: u64,
    /// The batch's deadline, from its start: no request outlives it.
    pub batch_ns: u64,
    /// Index pages held for the command.
    pub pages_most: u32,
    /// Bytes of the `prefix` object asked in place of the head, the manifest and the summaries
    /// (published.md, "The reader's waves"): 0 asks those three one wave each, as an origin
    /// without a prefix needs; above 0 they come in one wave, so a batch is at most three
    /// (prefix, index pages, payloads). A prefix longer than this, or than `form::PREFIX_MOST`,
    /// is refused.
    pub prefix_most: u32,
}

impl Limits {
    pub const DEFAULT: Limits = Limits {
        keys_most: 4096,
        record_most: 64 << 20,
        batch_bytes_most: 256 << 20,
        range_most: 1 << 20,
        gap_most: 4 << 10,
        asks_most: 4096,
        in_flight_most: 32,
        ask_ns: 2_000_000_000,
        batch_ns: 10_000_000_000,
        pages_most: 4096,
        prefix_most: 0,
    };

    /// The published set's reader: [`Limits::DEFAULT`] with the prefix asked, 1 MiB of it.
    pub const PUBLISHED: Limits = Limits { prefix_most: 1 << 20, ..Limits::DEFAULT };
}

/// How an origin failed one read.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum OriginError {
    /// It holds no object of that name.
    Missing,
    /// It failed the read: its IO, or its own wait stopped.
    Unreadable,
}

/// Why a key was not fetched: each names the object it was about (rule 19).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Unfetched {
    Origin { object: Object, error: OriginError },
    /// The origin answered fewer bytes than asked.
    Short { object: Object, got: u64, wanted: u64 },
    /// No answer by the ask's deadline.
    Late { object: Object, waited_ns: u64 },
    Refused(Refused),
    /// A length past a bound of this reader, refused before anything was asked or allocated.
    Limit { what: &'static str, len: u64, most: u64 },
}

impl From<AllocFailure> for Unfetched {
    fn from(error: AllocFailure) -> Self {
        Self::Refused(Refused::Allocation(error))
    }
}

impl fmt::Display for Unfetched {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Unfetched::Origin { object, error: OriginError::Missing } => write!(f, "{object}: the origin holds no such object"),
            Unfetched::Origin { object, error: OriginError::Unreadable } => write!(f, "{object}: the origin failed the read"),
            Unfetched::Short { object, got, wanted } => write!(f, "{object}: the origin answered {got} of {wanted} bytes"),
            Unfetched::Late { object, waited_ns } => write!(f, "{object}: no answer in {} ms", waited_ns / 1_000_000),
            Unfetched::Refused(refused) => write!(f, "{refused}"),
            Unfetched::Limit { what, len, most } => write!(f, "{what} is {len} bytes, past the {most} a batch takes"),
        }
    }
}

/// One request for an origin: `len` bytes of `object` from `at`, wanted by `deadline_ns`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Ask {
    pub id: u32,
    pub object: Object,
    pub at: u64,
    pub len: u32,
    pub deadline_ns: u64,
}

/// What a batch answered for one key.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Answer {
    /// Not answered yet.
    Pending,
    /// Its bytes, checked: [`Reader::found`].
    Found { range: u32, at: u32, len: u32, tag: Tag },
    /// The origin holds no record of this key: every segment's filter, fences or page says so.
    Absent,
    Unfetched(Unfetched),
}

/// What [`Reader::poll`] says.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Poll {
    /// Asks are in flight: call again with a reply, or at `until` at the latest.
    Waiting { until: u64 },
    /// Every key of the batch is answered.
    Done,
}

/// Why a batch was not begun.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum BatchError {
    Allocation(AllocFailure),
    TooManyKeys { keys: u64, most: u32 },
    /// A batch was begun before the last one was done: the caller's bug.
    Busy,
}

impl fmt::Display for BatchError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            BatchError::TooManyKeys { keys, most } => write!(f, "a batch of {keys} keys, past the {most} the read path takes"),
            BatchError::Allocation(error) => write!(f, "preparing a read batch: {error}"),
            BatchError::Busy => f.write_str("a batch begun while another was in flight"),
        }
    }
}

/// Counts over the command, for its profile line.
#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
pub struct Report {
    pub batches: u32,
    pub keys: u32,
    pub found: u32,
    pub absent: u32,
    pub unfetched: u32,
    pub asks: u32,
    pub bytes_fetched: u64,
    /// Bytes of records answered found.
    pub bytes_used: u64,
    /// Replies that came after their ask's deadline, not used.
    pub late: u32,
    pub head_asks: u32,
    pub manifest_asks: u32,
    pub summary_asks: u32,
    pub page_asks: u32,
    pub payload_asks: u32,
    pub prefix_asks: u32,
    /// Round trips: waves that made at least one ask (each wave's asks go out together, up to
    /// `in_flight_most` at once).
    pub waves: u32,
}

enum Held<T> {
    No,
    Yes(T),
    Failed(Unfetched),
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Want {
    Head,
    Prefix,
    Manifest,
    Summary(u32),
    Page { row: u32, page: u32 },
    Payload(u32),
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Phase {
    Idle,
    Begun,
    Head,
    Prefix,
    Manifest,
    Summaries,
    Pages,
    Payloads,
    Done,
}

#[blaze::linear]
struct Slot {
    ask: Ask,
    want: Want,
    asked_ns: u64,
    buf: cap::Vec<u8>,
}

impl Slot {
    #[blaze::consumes]
    fn into_buf(self) -> cap::Vec<u8> {
        self.buf
    }
}

impl<'a> DropWith<Alloc<'a>> for Slot {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        self.into_buf().drop_with(alloc);
    }
}

#[blaze::linear]
struct Page {
    row: u32,
    page: u32,
    bytes: cap::Vec<u8>,
}

impl<'a> DropWith<Alloc<'a>> for Page {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        self.bytes.drop_with(alloc);
    }
}

/// Preserve the order of survivors and consume every evicted owner exactly once.
fn retain_with<'a, T: DropWith<Alloc<'a>>>(
    #[blaze::consumes] items: &mut cap::Vec<T>,
    alloc: Alloc<'a>,
    keep: impl Fn(&T) -> bool,
) {
    let mut kept = 0;
    for read in 0..items.len() {
        if items.as_slice().get(read).is_some_and(&keep) {
            if read != kept {
                items.as_mut_slice().swap(kept, read);
            }
            kept += 1;
        }
    }
    while items.len() > kept {
        let Some(item) = items.pop() else { break };
        item.drop_with(alloc);
    }
}

#[derive(Clone, Copy)]
struct Probe {
    key: u32,
    row: u32,
    page: u32,
}

#[derive(Clone, Copy)]
struct Part {
    key: u32,
    row: u32,
    entry: Entry,
    digest: ContentId,
}

#[blaze::linear]
struct Range {
    row: u32,
    at: u64,
    /// Half-open positions in the batch's parts.
    first: usize,
    end: usize,
    bytes: cap::Vec<u8>,
}

impl<'a> DropWith<Alloc<'a>> for Range {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        self.bytes.drop_with(alloc);
    }
}

/// The read path for one command against one origin: what it holds of the origin (head,
/// manifest, summaries, pages) lives as long as it, so a later batch asks only what is new.
pub struct Reader<'a> {
    alloc: Alloc<'a>,
    limits: Limits,
    namespace: Namespace,
    check: &'a dyn HeadCheck,
    head: Held<Head>,
    manifest: Held<()>,
    rows: cap::Vec<Row>,
    summaries: cap::Vec<Held<Summary<'a>>>,
    pages: cap::Vec<Page>,
    // The batch.
    phase: Phase,
    began_ns: u64,
    keys: cap::Vec<ContentId>,
    answers: cap::Vec<Answer>,
    doubt: cap::Vec<Option<Unfetched>>,
    probes: cap::Vec<Probe>,
    parts: cap::Vec<Part>,
    ranges: cap::Vec<Range>,
    queue: cap::Vec<(Want, Object, u64, u32)>,
    /// The queue's asks before this one are made.
    queued: usize,
    slots: cap::Vec<Slot>,
    batch_asks: u32,
    next_id: u32,
    report: Report,
}

impl Drop for Reader<'_> {
    fn drop(&mut self) {
        let alloc = self.alloc;
        replace_linear(&mut self.slots, cap::Vec::new()).drop_with_alloc_elems(alloc);
        replace_linear(&mut self.pages, cap::Vec::new()).drop_with_alloc_elems(alloc);
        replace_linear(&mut self.ranges, cap::Vec::new()).drop_with_alloc_elems(alloc);
        replace_linear(&mut self.rows, cap::Vec::new()).drop_with(alloc);
        replace_linear(&mut self.summaries, cap::Vec::new()).drop_with(alloc);
        replace_linear(&mut self.keys, cap::Vec::new()).drop_with(alloc);
        replace_linear(&mut self.answers, cap::Vec::new()).drop_with(alloc);
        replace_linear(&mut self.doubt, cap::Vec::new()).drop_with(alloc);
        replace_linear(&mut self.probes, cap::Vec::new()).drop_with(alloc);
        replace_linear(&mut self.parts, cap::Vec::new()).drop_with(alloc);
        replace_linear(&mut self.queue, cap::Vec::new()).drop_with(alloc);
    }
}

impl<'a> Reader<'a> {
    /// An internal position must always point into this batch's checked data.
    fn invalid(what: &'static str, at: u64) -> Unfetched {
        Unfetched::Refused(Refused::Malformed { object: Object::Prefix, what, at })
    }

    /// The default key, page and aggregate payload budgets are also the hard memory
    /// ceilings. A caller can tighten them and tune coalescing and concurrency separately.
    pub fn new_in(namespace: Namespace, check: &'a dyn HeadCheck, limits: Limits, alloc: Alloc<'a>) -> Reader<'a> {
        // At least one ask in flight, or no batch could end.
        let limits = Limits {
            keys_most: limits.keys_most.min(Limits::DEFAULT.keys_most),
            pages_most: limits.pages_most.min(Limits::DEFAULT.pages_most),
            batch_bytes_most: limits.batch_bytes_most.min(Limits::DEFAULT.batch_bytes_most),
            in_flight_most: limits.in_flight_most.max(1),
            ..limits
        };
        Reader {
            alloc,
            limits,
            namespace,
            check,
            head: Held::No,
            manifest: Held::No,
            rows: cap::Vec::new(),
            summaries: cap::Vec::new(),
            pages: cap::Vec::new(),
            phase: Phase::Idle,
            began_ns: 0,
            keys: cap::Vec::new(),
            answers: cap::Vec::new(),
            doubt: cap::Vec::new(),
            probes: cap::Vec::new(),
            parts: cap::Vec::new(),
            ranges: cap::Vec::new(),
            queue: cap::Vec::new(),
            queued: 0,
            slots: cap::Vec::new(),
            batch_asks: 0,
            next_id: 0,
            report: Report::default(),
        }
    }

    pub fn limits(&self) -> &Limits {
        &self.limits
    }

    pub fn report(&self) -> Report {
        self.report
    }

    /// The head, once checked: who signed what is read.
    pub fn head(&self) -> Option<&Head> {
        match &self.head {
            Held::Yes(head) => Some(head),
            Held::No | Held::Failed(_) => None,
        }
    }

    /// Begins a batch of `keys` (any order, repeats allowed); answers are by position.
    pub fn begin(&mut self, keys: &[ContentId], now: u64) -> Result<(), BatchError> {
        if !matches!(self.phase, Phase::Idle | Phase::Done) {
            return Err(BatchError::Busy);
        }
        if crate::wide(keys.len()) > u64::from(self.limits.keys_most) {
            return Err(BatchError::TooManyKeys { keys: crate::wide(keys.len()), most: self.limits.keys_most });
        }
        with alloc = self.alloc {
            // Do not discard the previous batch unless all three buffers can grow.
            self.keys.try_reserve(keys.len().saturating_sub(self.keys.len())).map_err(BatchError::Allocation)?;
            self.answers.try_reserve(keys.len().saturating_sub(self.answers.len())).map_err(BatchError::Allocation)?;
            self.doubt.try_reserve(keys.len().saturating_sub(self.doubt.len())).map_err(BatchError::Allocation)?;
            self.keys.clear();
            self.keys.extend_from_slice(keys);
            self.answers.clear();
            self.answers.resize(keys.len(), Answer::Pending);
            self.doubt.clear();
            self.doubt.resize(keys.len(), None);
        }
        self.probes.clear();
        self.parts.clear();
        while let Some(range) = self.ranges.pop() {
            range.drop_with(self.alloc);
        }
        self.queue.clear();
        self.queued = 0;
        self.batch_asks = 0;
        self.began_ns = now;
        self.phase = Phase::Begun;
        self.report.batches = self.report.batches.saturating_add(1);
        self.report.keys = self
            .report
            .keys
            .saturating_add(u32::try_from(keys.len()).unwrap_or(u32::MAX));
        Ok(())
    }

    /// The answer for the `i`th key of the batch.
    pub fn answer(&self, i: usize) -> Answer {
        self.answers.as_slice().get(i).copied().unwrap_or(Answer::Unfetched(Unfetched::Limit {
            what: "the answer position", len: crate::wide(i).saturating_add(1), most: crate::wide(self.answers.len()),
        }))
    }

    /// The bytes of a [`Answer::Found`], checked against their digest.
    pub fn found(&self, i: usize) -> Option<&[u8]> {
        match self.answer(i) {
            Answer::Found { range, at, len, .. } => {
                let (Ok(range), Ok(at), Ok(len)) = (usize::try_from(range), usize::try_from(at), usize::try_from(len)) else {
                    return None;
                };
                let bytes = &self.ranges.as_slice().get(range)?.bytes;
                bytes.as_slice().get(at..at.checked_add(len)?)
            }
            Answer::Pending | Answer::Absent | Answer::Unfetched(_) => None,
        }
    }

    /// The buffer an ask's reply is written into, `len` bytes: `None` when the ask is no longer
    /// in flight (answered, or past its deadline).
    pub fn buffer(&mut self, id: u32) -> Option<&mut [u8]> {
        let index = self.slots.iter().position(|slot| slot.ask.id == id)?;
        Some(self.slots.get_mut_at(index)?.buf.as_mut_slice())
    }

    /// Borrows the disjoint reply buffers of every active slot whose id appears in `ids`
    /// simultaneously, in the order of `ids` (skipping any id no longer in flight), so a caller
    /// can execute a wave of ranged reads in parallel with zero extra copies.
    pub fn with_pending_buffers<R>(
        &mut self,
        ids: &[u32],
        alloc: Alloc<'_>,
        f: impl FnOnce(&mut [super::origin::BatchRead<'_>]) -> R,
    ) -> Result<R, AllocFailure> {
        // Only live slots need space, even if the caller supplied many stale ids.
        let mut ranks = BTreeMap::new_in(alloc);
        for slot in self.slots.iter() {
            ranks.try_insert(slot.ask.id, None).map_err(|error| error.why)?;
        }
        for (rank, &id) in ids.iter().enumerate().rev() {
            if let Some(place) = ranks.get_mut(&id) {
                *place = Some(rank);
            }
        }
        let mut ranked = LinearGuard::new(cap::Vec::<(usize, &mut Slot)>::new(), |v| v.drop_with(alloc));
        with alloc = alloc { ranked.try_reserve(ids.len().min(self.slots.len()))?; }
        let mut remaining = self.slots.as_mut_slice();
        while let [slot, rest @ ..] = remaining {
            remaining = rest;
            if let Some(&Some(rank)) = ranks.get(&slot.ask.id) {
                with alloc = alloc { ranked.push((rank, slot)); }
            }
        }
        // Pop in ascending rank to match the outcome slots in origin::fetch.
        ranked.sort_unstable_by_key(|pair| core::cmp::Reverse(pair.0));
        let mut batch = LinearGuard::new(cap::Vec::<super::origin::BatchRead<'_>>::new(), |v| v.drop_with(alloc));
        with alloc = alloc { batch.try_reserve(ranked.len())?; }
        while let Some((_, slot)) = ranked.pop() {
            let read = super::origin::BatchRead {
                id: slot.ask.id,
                object: slot.ask.object,
                at: slot.ask.at,
                into: slot.buf.as_mut_slice(),
                deadline_ns: slot.ask.deadline_ns,
            };
            with alloc = alloc { batch.push(read); }
        }
        Ok(f(batch.as_mut_slice()))
    }

    /// Steps the batch at `now`: expires asks past their deadline, moves to the next wave when
    /// this one is answered, and emits the asks to make.
    pub fn poll(&mut self, now: u64, mut emit: impl FnMut(Ask) -> Result<(), AllocFailure>) -> Poll {
        self.expire(now);
        let batch_deadline = self.began_ns.saturating_add(self.limits.batch_ns);
        if self.phase == Phase::Idle || self.phase == Phase::Done {
            return Poll::Done;
        }
        while self.slots.is_empty() && self.queued == self.queue.len() {
            if self.phase == Phase::Done {
                return Poll::Done;
            }
            self.queue.clear();
            self.queued = 0;
            if let Err(why) = self.advance() {
                self.fail_all(why);
                return Poll::Done;
            }
            if !self.queue.is_empty() {
                self.report.waves = self.report.waves.saturating_add(1);
            }
        }
        while crate::wide(self.slots.len()) < u64::from(self.limits.in_flight_most) {
            let Some(&(want, object, at, len)) = self.queue.as_slice().get(self.queued) else { break };
            if now >= batch_deadline || self.limits.ask_ns == 0 {
                self.fail_all(Unfetched::Late { object, waited_ns: now.saturating_sub(self.began_ns) });
                return Poll::Done;
            }
            self.queued += 1;
            let ask = Ask { id: self.next_id, object, at, len, deadline_ns: now.saturating_add(self.limits.ask_ns).min(batch_deadline) };
            self.next_id = self.next_id.wrapping_add(1);
            with alloc = self.alloc {
                if let Err(error) = self.slots.try_reserve(1) {
                    self.fail_all(error.into());
                    return Poll::Done;
                }
                let buf = match cap::Vec::try_from_elem(0, crate::index(len)) {
                    Ok(buf) => buf,
                    Err(error) => {
                        self.fail_all(error.into());
                        return Poll::Done;
                    }
                };
                self.slots.push(Slot { ask, want, asked_ns: now, buf });
            }
            self.report.asks = self.report.asks.saturating_add(1);
            match want {
                Want::Head => self.report.head_asks = self.report.head_asks.saturating_add(1),
                Want::Prefix => self.report.prefix_asks = self.report.prefix_asks.saturating_add(1),
                Want::Manifest => {
                    self.report.manifest_asks = self.report.manifest_asks.saturating_add(1);
                }
                Want::Summary(_) => {
                    self.report.summary_asks = self.report.summary_asks.saturating_add(1);
                }
                Want::Page { .. } => {
                    self.report.page_asks = self.report.page_asks.saturating_add(1);
                }
                Want::Payload(_) => {
                    self.report.payload_asks = self.report.payload_asks.saturating_add(1);
                }
            }
            if let Err(error) = emit(ask) {
                self.fail_all(error.into());
                return Poll::Done;
            }
        }
        let until = self.slots.iter().map(|slot| slot.ask.deadline_ns).min().unwrap_or(now);
        Poll::Waiting { until }
    }

    /// The reply to ask `id`: `Ok(n)` when the origin wrote `n` bytes into its [`buffer`]
    /// (Self::buffer). A reply to an ask no longer in flight, or at or after its deadline, is not used.
    pub fn replied(&mut self, id: u32, result: Result<usize, OriginError>, now: u64) {
        let Some(at) = self.slots.iter().position(|slot| slot.ask.id == id) else {
            self.report.late = self.report.late.saturating_add(1);
            return;
        };
        let mut slot = self.slots.remove_swap(at);
        let object = slot.ask.object;
        let outcome = if now >= slot.ask.deadline_ns {
            self.report.late = self.report.late.saturating_add(1);
            Err(Unfetched::Late { object, waited_ns: now.saturating_sub(slot.asked_ns) })
        } else {
            match result {
                Err(error) => Err(Unfetched::Origin { object, error }),
                // The prefix is asked for up to `prefix_most` bytes, so fewer is its end: its
                // decode then holds it to the length its head and rows say.
                Ok(got) if slot.want == Want::Prefix && got <= slot.buf.len() => {
                    slot.buf.truncate(got);
                    self.report.bytes_fetched = self.report.bytes_fetched.saturating_add(crate::wide(got));
                    Ok(())
                }
                Ok(got) if got != slot.buf.len() => Err(Unfetched::Short { object, got: crate::wide(got), wanted: crate::wide(slot.buf.len()) }),
                Ok(got) => {
                    self.report.bytes_fetched = self.report.bytes_fetched.saturating_add(crate::wide(got));
                    Ok(())
                }
            }
        };
        if let Err(why) = self.take(slot.want, slot.into_buf(), outcome) {
            self.fail_all(why);
        }
    }

    fn expire(&mut self, now: u64) {
        let mut i = 0;
        while let Some(slot) = self.slots.as_slice().get(i) {
            if slot.ask.deadline_ns <= now {
                let slot = self.slots.remove_swap(i);
                let late = Unfetched::Late { object: slot.ask.object, waited_ns: now.saturating_sub(slot.asked_ns) };
                if let Err(why) = self.take(slot.want, slot.into_buf(), Err(late)) {
                    self.fail_all(why);
                    return;
                }
            } else {
                i += 1;
            }
        }
    }

    /// One reply, checked, into what the reader holds.
    fn take(&mut self, want: Want, #[blaze::consumes] bytes: cap::Vec<u8>, outcome: Result<(), Unfetched>) -> Result<(), Unfetched> {
        let alloc = self.alloc;
        let bytes = LinearGuard::new(bytes, |v| v.drop_with(alloc));
        match want {
            Want::Head => {
                self.head = match outcome.and_then(|()| Head::decode(&bytes, self.namespace, self.check).map_err(Unfetched::Refused)) {
                    Ok(head) => Held::Yes(head),
                    Err(why) => Held::Failed(why),
                };
            }
            Want::Prefix => {
                let most = u64::from(self.limits.prefix_most);
                match outcome.and_then(|()| form::decode_prefix(&bytes, most, self.namespace, self.check, self.alloc).map_err(Unfetched::Refused)) {
                    Ok(mut prefixed) => {
                        with alloc = alloc {
                            self.rows.try_reserve(prefixed.rows.len().saturating_sub(self.rows.len()))?;
                            self.summaries.try_reserve(prefixed.summaries.len().saturating_sub(self.summaries.len()))?;
                        }
                        self.head = Held::Yes(prefixed.head);
                        self.manifest = Held::Yes(());
                        with alloc = alloc {
                            self.rows.clear();
                            self.rows.extend_from_slice(&prefixed.rows);
                            self.summaries.clear();
                            while let Some(summary) = prefixed.summaries.pop() {
                                self.summaries.push(Held::Yes(summary));
                            }
                            self.summaries.as_mut_slice().reverse();
                        }
                    }
                    // What the head would have been: the manifest and summaries come only
                    // through it, so the batch fails as a failed head does.
                    Err(why) => self.head = Held::Failed(why),
                }
            }
            Want::Manifest => {
                let Held::Yes(head) = &self.head else { return Err(Self::invalid("missing head for manifest", 0)) };
                let head = *head;
                let mut rows = LinearGuard::new(cap::Vec::<Row>::new(), |v| v.drop_with(alloc));
                self.manifest = match outcome.and_then(|()| form::decode_manifest(&bytes, &head, |row| {
                    with alloc = alloc { rows.try_push(row).map_err(|error| error.why) }
                }).map_err(Unfetched::Refused)) {
                    Ok(()) => {
                        self.summaries.clear();
                        with alloc = alloc {
                            self.summaries.try_extend_from_iter((0..rows.len()).map(|_| Held::No))?;
                        }
                        replace_linear(&mut self.rows, LinearGuard::dismiss(rows)).drop_with(alloc);
                        Held::Yes(())
                    }
                    Err(why) => Held::Failed(why),
                };
            }
            Want::Summary(row) => {
                let description = self.rows.as_slice().get(crate::index(row)).ok_or_else(|| Self::invalid("missing manifest row", u64::from(row)))?;
                let held = match outcome.and_then(|()| Summary::decode(&bytes, description, self.alloc).map_err(Unfetched::Refused)) {
                    Ok(summary) => Held::Yes(summary),
                    Err(why) => Held::Failed(why),
                };
                *self.summaries.as_mut_slice().get_mut(crate::index(row)).ok_or_else(|| Self::invalid("missing summary slot", u64::from(row)))? = held;
            }
            Want::Page { row, page } => {
                let description = self.rows.as_slice().get(crate::index(row)).ok_or_else(|| Self::invalid("missing page row", u64::from(row)))?;
                let held = self.summaries.as_slice().get(crate::index(row)).ok_or_else(|| Self::invalid("missing page summary", u64::from(row)))?;
                let checked = outcome.and_then(|()| match held {
                    Held::Yes(summary) => summary.check_page(description, page, &bytes).map_err(Unfetched::Refused),
                    Held::Failed(why) => Err(*why),
                    Held::No => Err(Unfetched::Refused(Refused::Digest { object: Object::Index(description.segment) })),
                });
                match checked {
                    Ok(()) => with alloc = alloc {
                        self.pages.try_reserve(1)?;
                        self.pages.push(Page { row, page, bytes: LinearGuard::dismiss(bytes) });
                    },
                    Err(why) => self.fail_row(row, why)?,
                }
            }
            Want::Payload(range) => {
                let index = crate::index(range);
                let previous = index.checked_sub(1).and_then(|i| self.ranges.as_slice().get(i)).map(|r| r.row);
                let current = self.ranges.get_mut_at(index).ok_or_else(|| Self::invalid("missing payload range", u64::from(range)))?;
                let (row, at) = (current.row, current.at);
                let parts = self.parts.as_slice().get(current.first..current.end).ok_or_else(|| Self::invalid("missing payload parts", at))?;
                let description = self.rows.as_slice().get(crate::index(row)).ok_or_else(|| Self::invalid("missing payload row", u64::from(row)))?;
                let object = Object::Segment(description.segment);
                let mut failure = outcome.err();
                if failure.is_none() {
                    replace_linear(&mut current.bytes, LinearGuard::dismiss(bytes)).drop_with(alloc);
                }
                // Ranges are laid in segment order, so a range after one of its own
                // segment is that segment's second or later.
                let unverified = crate::planted(crate::Plant::SecondRangeUnverified) && previous == Some(row);
                for part in parts {
                    let answer = self.answers.as_mut_slice().get_mut(crate::index(part.key)).ok_or_else(|| Self::invalid("missing payload answer", u64::from(part.key)))?;
                    if let Err(why) = outcome {
                        *answer = Answer::Unfetched(why);
                        continue;
                    }
                    let outside = || Unfetched::Refused(Refused::Malformed { object, what: "record outside payload range", at: part.entry.at });
                    let offset = part.entry.at.checked_sub(at).ok_or_else(outside)?;
                    let Ok(start) = u32::try_from(offset) else { return Err(outside()) };
                    let len = crate::index(part.entry.len);
                    let payload = current.bytes.as_slice().get(crate::index(start)..)
                        .and_then(|tail| tail.get(..len)).ok_or_else(outside)?;
                    let checked = crate::planted(crate::Plant::PayloadBeforeDigest)
                        || unverified
                        || (blaze_cas::plain::record_crc(&part.entry.key, part.entry.tag, payload) == part.entry.crc
                            && crate::segment::value_digest(part.entry.tag, payload) == part.digest);
                    *answer = if checked {
                        Answer::Found { range, at: start, len: part.entry.len, tag: part.entry.tag }
                    } else {
                        let why = Unfetched::Refused(Refused::Digest { object });
                        failure = Some(why);
                        Answer::Unfetched(why)
                    };
                }
                if let Some(why) = failure {
                    self.fail_row(row, why)?;
                }
            }
        }
        Ok(())
    }

    /// A segment that failed is not read again this command.
    fn fail_row(&mut self, row: u32, why: Unfetched) -> Result<(), Unfetched> {
        *self.summaries.as_mut_slice().get_mut(crate::index(row)).ok_or_else(|| Self::invalid("missing failed summary", u64::from(row)))? = Held::Failed(why);
        retain_with(&mut self.pages, self.alloc, |page| page.row != row);
        Ok(())
    }

    fn want(&mut self, want: Want, object: Object, at: u64, len: u64) -> Result<(), Unfetched> {
        // Each metadata object fits the prefix ceiling. Payloads share the batch budget.
        let most = match want {
            Want::Payload(_) => self.limits.batch_bytes_most,
            Want::Head | Want::Prefix | Want::Manifest | Want::Summary(_) | Want::Page { .. } => form::PREFIX_MOST,
        }.min(crate::wide(usize::MAX >> 1));
        if len > most {
            return Err(Unfetched::Limit { what: "one request", len, most });
        }
        let Ok(len) = u32::try_from(len) else {
            return Err(Unfetched::Limit { what: "one request", len, most: u64::from(u32::MAX) });
        };
        if self.batch_asks >= self.limits.asks_most {
            return Err(Unfetched::Limit { what: "the batch's requests", len: u64::from(self.batch_asks) + 1, most: u64::from(self.limits.asks_most) });
        }
        self.batch_asks += 1;
        with alloc = self.alloc { self.queue.try_push((want, object, at, len)).map_err(|error| error.why)?; }
        Ok(())
    }

    /// Every key not yet answered, answered `why`.
    pub(super) fn fail_all(&mut self, why: Unfetched) {
        // Discard ongoing requests so a reply cannot update this or a later batch.
        while let Some(slot) = self.slots.pop() {
            slot.drop_with(self.alloc);
        }
        self.queue.clear();
        self.queued = 0;
        // A deadline may interrupt the page wave before lookup sorts the replies.
        self.sort_pages();
        for answer in self.answers.iter_mut() {
            if *answer == Answer::Pending {
                *answer = Answer::Unfetched(why);
            }
        }
        self.finish();
    }

    /// The batch is answered: its counts into the command's.
    fn finish(&mut self) {
        for answer in self.answers.iter_mut() {
            if *answer == Answer::Pending {
                // A key no wave answered: every path answers each key, so this is the reader's
                // own bug, named.
                *answer = Answer::Unfetched(Unfetched::Limit { what: "a key no wave answered", len: 0, most: 0 });
            }
        }
        for answer in self.answers.iter() {
            match answer {
                Answer::Found { len, .. } => {
                    self.report.found = self.report.found.saturating_add(1);
                    self.report.bytes_used = self.report.bytes_used.saturating_add(u64::from(*len));
                }
                Answer::Absent => self.report.absent = self.report.absent.saturating_add(1),
                Answer::Unfetched(_) => {
                    self.report.unfetched = self.report.unfetched.saturating_add(1);
                }
                Answer::Pending => {}
            }
        }
        self.phase = Phase::Done;
    }

    /// The wave just answered is taken; the next one's asks are queued.
    fn advance(&mut self) -> Result<(), Unfetched> {
        match self.phase {
            Phase::Begun if self.keys.is_empty() => self.finish(),
            Phase::Begun if self.limits.prefix_most > 0 && matches!(self.head, Held::No) => {
                self.phase = Phase::Prefix;
                // A bound of this reader, not a length from the wire.
                let most = u64::from(self.limits.prefix_most).min(form::PREFIX_MOST);
                if let Err(why) = self.want(Want::Prefix, Object::Prefix, 0, most) {
                    self.fail_all(why);
                }
            }
            Phase::Prefix => match &self.head {
                Held::Failed(why) => self.fail_all(*why),
                Held::No => self.fail_all(Unfetched::Late { object: Object::Prefix, waited_ns: 0 }),
                // The head, the manifest and every summary are held: the next turn probes.
                Held::Yes(_) => self.phase = Phase::Summaries,
            },
            Phase::Begun => {
                self.phase = Phase::Head;
                if matches!(self.head, Held::No) {
                    // The head's length is fixed: nothing from the wire sizes this ask.
                    if let Err(why) = self.want(Want::Head, Object::Head, 0, crate::wide(HEAD_LEN)) {
                        self.fail_all(why);
                    }
                }
            }
            Phase::Head => match &self.head {
                Held::Failed(why) => self.fail_all(*why),
                Held::No => self.fail_all(Unfetched::Late { object: Object::Head, waited_ns: 0 }),
                Held::Yes(head) => {
                    let head = *head;
                    self.phase = Phase::Manifest;
                    if matches!(self.manifest, Held::No) {
                        // `manifest_len` is bounded by `Head::decode` (MANIFEST_MOST).
                        if let Err(why) = self.want(Want::Manifest, Object::Manifest(head.manifest), 0, head.manifest_len) {
                            self.fail_all(why);
                        }
                    }
                }
            },
            Phase::Manifest => match &self.manifest {
                Held::Failed(why) => self.fail_all(*why),
                Held::No => self.fail_all(Unfetched::Late { object: Object::Head, waited_ns: 0 }),
                Held::Yes(()) => {
                    self.phase = Phase::Summaries;
                    for row in 0..self.rows.len() {
                        let held = self.summaries.as_slice().get(row).ok_or_else(|| Self::invalid("missing summary slot", crate::wide(row)))?;
                        if matches!(held, Held::No) {
                            let r = self.rows.as_slice().get(row).ok_or_else(|| Self::invalid("missing summary row", crate::wide(row)))?;
                            let Ok(row) = u32::try_from(row) else { return Err(Self::invalid("summary row overflow", crate::wide(row))) };
                            if let Err(why) = self.want(Want::Summary(row), Object::Summary(r.segment), 0, r.summary_len) {
                                self.fail_row(row, why)?;
                            }
                        }
                    }
                }
            },
            Phase::Summaries => {
                self.phase = Phase::Pages;
                self.probe()?;
            }
            Phase::Pages => {
                self.phase = Phase::Payloads;
                self.lookup()?;
            }
            Phase::Payloads => self.finish(),
            Phase::Idle | Phase::Done => {}
        }
        Ok(())
    }

    /// Wave 4: for each key, the pages that may hold it, from the filters and fences alone.
    fn probe(&mut self) -> Result<(), Unfetched> {
        self.probes.clear();
        for (key, (id, doubt)) in (0u32..).zip(self.keys.iter().zip(self.doubt.iter_mut())) {
            for (row, held) in (0u32..).zip(self.summaries.iter()) {
                match held {
                    Held::Yes(summary) => {
                        if let Some(page) = summary.page_of(id) {
                            // A filter may match every key in every row. Bound both
                            // the probes and the parallel list of pages before growing.
                            const PROBES_MOST: usize = 1 << 20;
                            if self.probes.len() >= PROBES_MOST {
                                return Err(Unfetched::Limit {
                                    what: "key and page pairs", len: crate::wide(PROBES_MOST) + 1, most: crate::wide(PROBES_MOST),
                                });
                            }
                            with alloc = self.alloc { self.probes.try_push(Probe { key, row, page }).map_err(|error| error.why)?; }
                        }
                    }
                    Held::Failed(why) => {
                        if doubt.is_none() {
                            *doubt = Some(*why);
                        }
                    }
                    Held::No => {}
                }
            }
        }
        // Each page once, in segment and page order.
        let alloc = self.alloc;
        let mut wanted = LinearGuard::new(cap::Vec::<(u32, u32)>::new(), |v| v.drop_with(alloc));
        with alloc = alloc { wanted.try_reserve(self.probes.len())?; }
        for probe in self.probes.iter() {
            if self.pages.binary_search_by_key(&(probe.row, probe.page), |page| (page.row, page.page)).is_err() {
                with alloc = alloc { wanted.push((probe.row, probe.page)); }
            }
        }
        wanted.sort_unstable();
        wanted.dedup();
        // The pages held stay within their bound: those this batch does not need go first.
        let room = crate::index(self.limits.pages_most);
        if wanted.len() > room.saturating_sub(self.pages.len()) {
            self.probes.sort_unstable_by_key(|probe| (probe.row, probe.page, probe.key));
            let probes = &self.probes;
            retain_with(&mut self.pages, alloc, |page| {
                probes.binary_search_by_key(&(page.row, page.page), |probe| (probe.row, probe.page)).is_ok()
            });
        }
        for (i, &(row, page)) in wanted.iter().enumerate() {
            let r = *self.rows.as_slice().get(crate::index(row)).ok_or_else(|| Self::invalid("missing probe row", u64::from(row)))?;
            if i >= room.saturating_sub(self.pages.len()) {
                self.fail_row(row, Unfetched::Limit { what: "the index pages held", len: crate::wide(self.pages.len()) + crate::wide(i) + 1, most: u64::from(self.limits.pages_most) })?;
                continue;
            }
            let at = u64::from(page) * u64::from(r.page_entries) * crate::wide(REMOTE_ENTRY);
            // A page is at most PAGE_ENTRIES_MOST entries (the row's decode): 64 KiB.
            let len = u64::from(r.page_len(page)) * crate::wide(REMOTE_ENTRY);
            if let Err(why) = self.want(Want::Page { row, page }, Object::Index(r.segment), at, len) {
                self.fail_row(row, why)?;
            }
        }
        Ok(())
    }

    fn sort_pages(&mut self) {
        with alloc = self.alloc {
            self.pages.sort_unstable_by_key(|page| (page.row, page.page));
        }
    }

    /// Wave 5: each key's entry from its pages, then the payload ranges.
    fn lookup(&mut self) -> Result<(), Unfetched> {
        self.sort_pages();
        self.parts.clear();
        let alloc = self.alloc;
        let mut seen = LinearGuard::new(with alloc = alloc { cap::Vec::try_from_elem(false, self.keys.len())? }, |v| v.drop_with(alloc));
        for p in 0..self.probes.len() {
            let probe = *self.probes.as_slice().get(p).ok_or_else(|| Self::invalid("missing probe", crate::wide(p)))?;
            let key = crate::index(probe.key);
            let missing = || Self::invalid("missing probe key", u64::from(probe.key));
            let found = seen.as_mut_slice().get_mut(key).ok_or_else(missing)?;
            if *found {
                continue;
            }
            let no_row = || Self::invalid("missing lookup row", u64::from(probe.row));
            let row = self.rows.as_slice().get(crate::index(probe.row)).ok_or_else(no_row)?;
            let doubt = self.doubt.as_mut_slice().get_mut(key).ok_or_else(missing)?;
            if let Held::Failed(why) = self.summaries.as_slice().get(crate::index(probe.row)).ok_or_else(no_row)? {
                if doubt.is_none() {
                    *doubt = Some(*why);
                }
                continue;
            }
            let Ok(index) = self.pages.binary_search_by_key(&(probe.row, probe.page), |page| (page.row, page.page)) else {
                *doubt = Some(Unfetched::Origin { object: Object::Index(row.segment), error: OriginError::Missing });
                continue;
            };
            let page = self.pages.as_slice().get(index).ok_or_else(|| Self::invalid("missing lookup page", crate::wide(index)))?;
            let id = self.keys.as_slice().get(key).ok_or_else(missing)?;
            match form::lookup(&page.bytes, row, probe.page, id) {
                Ok(Some((entry, digest))) => {
                    *found = true;
                    with alloc = self.alloc { self.parts.try_push(Part { key: probe.key, row: probe.row, entry, digest }).map_err(|error| error.why)?; }
                }
                Ok(None) => {}
                Err(refused) => {
                    if doubt.is_none() {
                        *doubt = Some(Unfetched::Refused(refused));
                    }
                    self.fail_row(probe.row, Unfetched::Refused(refused))?;
                }
            }
        }
        // A key that is in no segment (and no segment left in doubt) is absent.
        for ((answer, &found), &doubt) in self.answers.iter_mut().zip(seen.iter()).zip(self.doubt.iter()) {
            if !found {
                *answer = match doubt {
                    Some(why) => Answer::Unfetched(why),
                    None => Answer::Absent,
                };
            }
        }
        // Bounds before any byte is asked: a record past `record_most`, and the batch's bytes.
        let mut total = 0u64;
        let limits = self.limits;
        let answers = &mut self.answers;
        let mut missing = None;
        self.parts.retain_mut(|part| {
            let key = crate::index(part.key);
            let Some(answer) = answers.as_mut_slice().get_mut(key) else {
                missing = Some(Self::invalid("missing record answer", u64::from(part.key)));
                return false;
            };
            let len = u64::from(part.entry.len);
            if !crate::planted(crate::Plant::SizeFromWire) && len > u64::from(limits.record_most) {
                *answer = Answer::Unfetched(Unfetched::Limit { what: "a record", len, most: u64::from(limits.record_most) });
                return false;
            }
            if total + len > limits.batch_bytes_most {
                *answer = Answer::Unfetched(Unfetched::Limit { what: "the batch's records", len: total + len, most: limits.batch_bytes_most });
                return false;
            }
            total += len;
            true
        });
        if let Some(why) = missing {
            return Err(why);
        }
        self.parts.sort_unstable_by_key(|part| (part.row, part.entry.at));
        // Coalesce: one range while the next payload starts within `gap_most` of this range's
        // end and the range stays within `range_most`.
        let mut gap_budget = limits.batch_bytes_most - total;
        let mut p = 0;
        while let Some(first) = self.parts.as_slice().get(p) {
            let (row, at) = (first.row, first.entry.at);
            let mut end = at + u64::from(first.entry.len);
            let mut q = p + 1;
            while let Some(next) = self.parts.as_slice().get(q) {
                let next_end = next.entry.at + u64::from(next.entry.len);
                let gap = next.entry.at.saturating_sub(end);
                if next.row != row || gap > u64::from(limits.gap_most).min(gap_budget) || next_end.max(end) - at > u64::from(limits.range_most) {
                    break;
                }
                gap_budget -= gap;
                end = end.max(next_end);
                q += 1;
            }
            let Ok(range) = u32::try_from(self.ranges.len()) else { return Err(Self::invalid("payload range overflow", crate::wide(self.ranges.len()))) };
            let (ask_at, ask_len) = if crate::planted(crate::Plant::RangeOffByOne) { (at + 1, end - at) } else { (at, end - at) };
            let segment = self.rows.as_slice().get(crate::index(row)).ok_or_else(|| Self::invalid("missing range row", u64::from(row)))?.segment;
            // `at` is where the parts are measured from; the ask is what goes to the origin.
            with alloc = self.alloc {
                self.ranges.try_reserve(1)?;
                self.ranges.push(Range { row, at, first: p, end: q, bytes: cap::Vec::new() });
            }
            if let Err(why) = self.want(Want::Payload(range), Object::Segment(segment), ask_at, ask_len) {
                for part in self.parts.as_slice().get(p..q).ok_or_else(|| Self::invalid("missing range parts", at))? {
                    let answer = self.answers.as_mut_slice().get_mut(crate::index(part.key)).ok_or_else(|| Self::invalid("missing range answer", u64::from(part.key)))?;
                    *answer = Answer::Unfetched(why);
                }
            }
            p = q;
        }
        Ok(())
    }
}
