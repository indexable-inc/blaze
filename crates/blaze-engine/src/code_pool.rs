//! The cold Code pool for one request. Construct it with [`CodePool::new`]. On each turn:
//!
//! 1. Call [`CodePool::next_wait`] for the named wait and its absolute deadline on the driver's
//!    clock. Receive one child, store, producer or worker event, or a tick at the deadline.
//!    `None` ends the request after the last child exits and outstanding work drains.
//! 2. Call [`CodePool::step`] with the time, event and an empty, reusable action buffer.
//!    Perform the actions appended to the buffer in order on success. On any error, discard
//!    the buffer and end the request. Announce each available worker with `Free`, including after a completion.
//!
//! Discovery claims the full key and emits its lookup in the same turn. A worker can
//! report sorted direct calls before emission (`Direct`), then the full sorted
//! list including legalization helpers at `Finished`. A hit carries the same classified list.
//! Declaration of an indirect target stays with the child. No build waits for a call edge.
//! `AwaitProducer` subscribes a key to a fact, including an already settled fact. Return
//! one answer per subscription. A blocked worker has returned and can serve another key.
//!
//! A delivery answers a specific demand. Slots here are per-child first-demand ordinals.
//! At adoption, Needs maps these to its declared wire slots and sends personality, declarations,
//! data/TLS and then Publish. Keep the parent's declarations, placement, hooks and warm image.
//! Replace its cold want/pump, per-slot build waiters and failure fanout with this pool
//! (blaze-run/src/parent.rs:575, :587, :767, :777, :820). A ready reply can leave on the
//! demand turn as soon as the preceding demands OF ITS CHILD have replies: the order kept is
//! each child's own (D194), so one child's long make never holds another child's reply.
//! Exit withdraws the child's undelivered receipts. A build already given to a worker
//! returns exactly once. Its completion can settle the key without writing to an exited child.
//!
//! The frontier counts outstanding speculative keys, including builds. At capacity, skip
//! further hints. Keep at most its width of sorted hints per caller for future demanders.
//! One worker disables hints. The request's demand budget bounds all demand receipts, slots
//! and waiters. The same number of additional claims is reserved for speculative discoveries
//! over the request's lifetime. Exhausting that reserve skips new hints. Speculation cannot
//! consume a demand receipt. The absolute deadline covers lookup, admission to a worker,
//! build, producer settlement, ordered delivery, and the children themselves.

#![blaze::sans_io]

use blaze_drive::table::{Hashed, Table, TableError};
pub use blaze_drive::Key as CodeKey;
use blaze_id::ContentId;
use blaze_own::{Alloc, AllocFailure, SharedAlloc, VecDeque, cap::Vec as CapVec};

use crate::{SMap, SSet};

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Child(pub usize);
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Thread(pub u64);
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Worker(pub usize);
/// Suite/context affinity tag used to route demands toward workers whose resident makers are
/// already warm for the same suite (avoiding cross-suite maker eviction and frame resets).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Affinity(pub u32);
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Slot(pub usize);
/// A tick of the monotonic clock chosen by the driver, in the same units as its deadline.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Time(pub u64);
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Producer(pub ContentId);

#[derive(Clone, Copy)]
pub struct Options<'a> {
    pub alloc: SharedAlloc<'a>,
    pub hash_seed: u64,
    /// Children and workers have dense ids starting at zero.
    pub children: usize,
    pub workers: usize,
    pub frontier: usize,
    pub demands: usize,
    pub deadline: Time,
}

/// The identity of the immutable diagnostic, and the semantic input when it failed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Cause {
    Store(ContentId),
    Build(ContentId),
    Producer { producer: Producer, diagnostic: ContentId },
}

#[derive(Clone, Copy, Debug)]
pub struct Record<'r> {
    pub identity: ContentId,
    pub direct: &'r [CodeKey],
}

#[derive(Clone, Copy, Debug)]
pub enum Finished<'r> {
    Made(Record<'r>),
    Need(Producer),
    Refused(Cause),
}

#[derive(Clone, Copy, Debug)]
pub enum Event<'r> {
    Demand { child: Child, thread: Thread, key: CodeKey, affinity: Affinity },
    Looked { key: CodeKey, result: Result<Option<Record<'r>>, Cause> },
    Direct { worker: Worker, key: CodeKey, callees: &'r [CodeKey] },
    Finished { worker: Worker, key: CodeKey, result: Finished<'r> },
    Produced { key: CodeKey, producer: Producer, result: Result<(), ContentId> },
    Exited(Child),
    /// Reopens an exited child slot for a new child incarnation, clearing per-child slot state
    /// so bounded slot pools can serve unbounded sequential children.
    Reopen(Child),
    Free(Worker),
    Tick,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Demand {
    pub child: Child,
    pub thread: Thread,
    pub slot: Slot,
    pub key: CodeKey,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Action {
    Lookup(CodeKey),
    Build { worker: Worker, key: CodeKey, speculative: bool },
    AwaitProducer { key: CodeKey, producer: Producer },
    Publish { demand: Demand, record: ContentId },
    Refuse { demand: Demand, cause: Cause },
    /// The key lost its last sponsor before build. Remove the queued preparation. Already
    /// issued lookups and producer subscriptions still return once, even across a new demand.
    Cancel(CodeKey),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Wait {
    Child(Child),
    Lookup(CodeKey),
    WorkerFor(CodeKey),
    Build { key: CodeKey, worker: Worker },
    Producer { key: CodeKey, producer: Producer },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    NoWorkers,
    Capacity(&'static str),
    Allocation { column: &'static str, cause: AllocFailure },
    Index(TableError),
    AskOrdinal { count: usize, cause: core::num::TryFromIntError },
    InvalidRow(usize),
    TicketExhausted,
    UnknownChild(Child),
    ExitedChild(Child),
    ChildAlreadyLive(Child),
    WorkerNotAvailable(Worker),
    UnexpectedLookup(CodeKey),
    NotOwner { key: CodeKey, worker: Worker },
    UnexpectedProducer { key: CodeKey, producer: Producer },
    UnsortedDirect(CodeKey),
    DemandLimit { child: Child, key: CodeKey, limit: usize },
    Deadline { waiting: Wait, deadline: Time },
}

impl core::fmt::Display for Error {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::Capacity(what) => write!(f, "Code pool capacity exceeded for {what}"),
            Self::Allocation { column, cause } => write!(f, "Code pool {column}: {cause}"),
            Self::Index(cause) => write!(f, "Code pool row index: {cause:?}"),
            Self::AskOrdinal { count, cause } => write!(f, "Code pool ask ordinal {count} exceeds u64: {cause}"),
            Self::InvalidRow(id) => write!(f, "inconsistent Code pool row {id}"),
            Self::TicketExhausted => f.write_str("Code pool enqueue ticket exhausted"),
            Self::NoWorkers => f.write_str("the Code pool requires at least one worker"),
            Self::UnknownChild(child) => write!(f, "child {} is outside this Code pool", child.0),
            Self::ExitedChild(child) => write!(f, "child {} has already exited", child.0),
            Self::ChildAlreadyLive(child) => write!(f, "child {} is already live", child.0),
            Self::WorkerNotAvailable(worker) => write!(f, "unexpected free notification for worker {}", worker.0),
            Self::UnexpectedLookup(key) => write!(f, "no lookup outstanding for {key}"),
            Self::NotOwner { key, worker } => write!(f, "worker {} does not own {key}", worker.0),
            Self::UnexpectedProducer { key, producer } => write!(f, "{key} was not waiting on producer {}", producer.0),
            Self::UnsortedDirect(key) => write!(f, "direct calls of {key} arrived out of order"),
            Self::DemandLimit { child, key, limit } => write!(f, "child {} demanded {key} beyond the {limit}-demand limit", child.0),
            Self::Deadline { waiting, deadline } => write!(f, "Code pool deadline {} reached waiting for {waiting:?}", deadline.0),
        }
    }
}

impl core::error::Error for Error {}

// Table compares all 256 bits. Seeding its probe changes no identity or scheduling order.
#[derive(Clone, Copy, PartialEq, Eq)]
struct Probe {
    key: CodeKey,
    seed: u64,
}

impl Hashed for Probe {
    fn hash(&self) -> u64 {
        self.key.hash() ^ self.seed
    }
}

type RowId = usize;
type Outcome = Result<ContentId, Cause>;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum State {
    Lookup,
    Queued(u64),
    Building(Worker),
    WaitingForProducer(Producer),
    /// A cancelled hint with a known miss and possibly a known missing producer.
    Dormant(Option<Producer>),
    Ready { record: ContentId, source: Source },
    Refused(Cause),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Source { Hit, Made }

impl State {
    fn outcome(self) -> Option<Outcome> {
        match self {
            Self::Ready { record, .. } => Some(Ok(record)),
            Self::Refused(cause) => Some(Err(cause)),
            Self::Lookup | Self::Queued(_) | Self::Building(_) | Self::WaitingForProducer(_) | Self::Dormant(_) => None,
        }
    }
}

/// Number of recent suite affinities tracked per worker (matches `SuiteMakers`'s 2-slot cap).
const WORKER_AFFINITY_SLOTS: usize = 2;
/// Maximum number of times a queued demanded row may be bypassed in favor of a queued demanded
/// row whose suite already matches an idle warm worker (rule 18: bounded, zero starvation).
const MAX_AFFINITY_SKIPS: u8 = 4;

struct Row<'a> {
    key: CodeKey,
    state: State,
    /// A relay job may expose its synthetic key. Keep its origin even after
    /// the sole asker has taken (and dropped) its private entry.
    unkeyed: bool,
    demanded: bool,
    /// Suite affinity of the demand that owns this row (`None` for purely speculative rows).
    affinity: Option<Affinity>,
    /// Bounded bypass count when an idle warm worker picks a matching suite ahead of this row.
    affinity_skips: u8,
    /// Live children which demanded this caller, even after their reply.
    callers: SSet<'a, Child>,
    /// Live children sponsoring preparation of this key.
    sponsors: SSet<'a, Child>,
    direct: CapVec<CodeKey>,
}

struct ChildState<'a> {
    slots: SMap<'a, CodeKey, Slot>,
    /// This child's demands not yet answered, in its own order (D194: the delivery order is
    /// per child; a global queue let one test's 77 s make hold every other test's reply).
    pending: VecDeque<(RowId, Demand), SharedAlloc<'a>>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum WorkerState {
    Unavailable { warm: bool },
    Free,
    Busy { row: RowId, speculative: bool },
}

// The same order in both trees makes the first matching worker the one a
// front-to-back deque search would have found, without scanning other suites.
type IdleOrder = (bool, u64, usize);
type AffinitySlots = [Option<Affinity>; WORKER_AFFINITY_SLOTS];

struct IdleWorkers<'a> {
    order: SSet<'a, IdleOrder>,
    by_suite: SSet<'a, (Option<u32>, IdleOrder)>,
    ticket: u64,
}

impl IdleWorkers<'_> {
    // None is the cold bucket. A worker returning from speculation can be
    // recent in the global order but still have no resident suite.
    fn suites([first, second]: AffinitySlots) -> impl Iterator<Item = Option<u32>> {
        core::iter::once(first.map(|suite| suite.0)).chain(second.map(|suite| Some(suite.0)))
    }

    fn insert(&mut self, worker: Worker, warm: bool, slots: AffinitySlots) -> Result<(), Error> {
        let ticket = self.ticket.checked_add(1).ok_or(Error::Capacity("idle worker tickets"))?;
        // Returning workers go to the front, newly available workers to the back.
        let order = (!warm, if warm { u64::MAX - ticket } else { ticket }, worker.0);
        self.order.try_insert(order).map_err(|err| Error::Allocation { column: "idle workers", cause: err.why })?;
        for suite in Self::suites(slots) {
            if let Err(err) = self.by_suite.try_insert((suite, order)) {
                self.remove(order, slots);
                return Err(Error::Allocation { column: "idle worker affinity", cause: err.why });
            }
        }
        self.ticket = ticket;
        Ok(())
    }

    fn remove(&mut self, order: IdleOrder, slots: AffinitySlots) {
        self.order.remove(&order);
        for suite in Self::suites(slots) {
            self.by_suite.remove(&(suite, order));
        }
    }

    fn first_for(&self, suite: Option<u32>) -> Option<IdleOrder> {
        let start = (suite, (false, 0, 0));
        let end = (suite, (true, u64::MAX, usize::MAX));
        self.by_suite.range(start..=end).next().map(|&(_, order)| order)
    }

    fn preferred(&self, affinity: Option<Affinity>) -> Option<IdleOrder> {
        match affinity {
            Some(target) => self.first_for(Some(target.0)).or_else(|| self.first_for(None)),
            None => self.order.first().copied(),
        }
    }
}

pub struct CodePool<'a> {
    opts: Options<'a>,
    index: Table<Probe, RowId, SharedAlloc<'a>>,
    rows: CapVec<Row<'a>>,
    children: CapVec<ChildState<'a>>,
    live: SSet<'a, Child>,
    waiting: SSet<'a, Child>,
    /// Demanded rows still draining, including after their last child exited.
    outstanding: SSet<'a, RowId>,
    workers: CapVec<WorkerState>,
    worker_affinity: CapVec<AffinitySlots>,
    idle: IdleWorkers<'a>,
    // Demands sort before hints. Tickets order each priority by enqueue time,
    // including retries and promotions, independently of row discovery order.
    queue: SSet<'a, (bool, u64, RowId)>,
    next_ticket: u64,
    frontier: SSet<'a, RowId>,
    background: usize,
    demands: usize,
    spec_claims: usize,
    #[cfg(test)]
    plant: Plant,
}

impl Drop for CodePool<'_> {
    fn drop(&mut self) {
        with alloc = self.opts.alloc.local() {
            // Direct-call storage belongs to the pool, like the row array itself.
            for row in self.rows.iter_mut() {
                row.direct.clear_and_free();
            }
            self.rows.clear_and_free();
            self.children.clear_and_free();
            self.workers.clear_and_free();
            self.worker_affinity.clear_and_free();
        }
    }
}

impl<'a> CodePool<'a> {
    pub fn new(opts: Options<'a>) -> Result<Self, Error> {
        if opts.workers == 0 {
            return Err(Error::NoWorkers);
        }
        let a = opts.alloc;
        // Install the owner before any allocation can fail.
        let mut pool = Self {
            opts, index: Table::new_in(a), rows: CapVec::new(), children: CapVec::new(),
            live: SSet::new_in(a), waiting: SSet::new_in(a), outstanding: SSet::new_in(a),
            workers: CapVec::new(), worker_affinity: CapVec::new(),
            idle: IdleWorkers { order: SSet::new_in(a), by_suite: SSet::new_in(a), ticket: 0 },
            queue: SSet::new_in(a), next_ticket: 0, frontier: SSet::new_in(a),
            background: 0, demands: 0, spec_claims: 0,
            #[cfg(test)]
            plant: Plant::None,
        };
        with alloc = a.local() {
            pool.children.try_reserve_exact(opts.children).map_err(|cause| Error::Allocation { column: "children", cause })?;
            pool.workers.try_reserve_exact(opts.workers).map_err(|cause| Error::Allocation { column: "workers", cause })?;
            pool.worker_affinity.try_reserve_exact(opts.workers).map_err(|cause| Error::Allocation { column: "affinity", cause })?;
            pool.workers.resize(opts.workers, WorkerState::Unavailable { warm: false });
            pool.worker_affinity.resize(opts.workers, [None; WORKER_AFFINITY_SLOTS]);
            for i in 0..opts.children {
                pool.children.push(ChildState { slots: SMap::new_in(a), pending: VecDeque::new_in(a) });
                pool.live.try_insert(Child(i)).map_err(|err| Error::Allocation { column: "live children", cause: err.why })?;
            }
        };
        Ok(pool)
    }

    /// The first child's head demand names the critical wait. With no waiter, outstanding
    /// operations still need draining, including builds whose last interested child has exited.
    pub fn next_wait(&self) -> Option<(Wait, Time)> {
        let waiting = self.waiting.first().and_then(|child| self.children.get(child.0)?.pending.front()).and_then(|(id, _)| self.row_wait(*id))
            .or_else(|| self.frontier.first().and_then(|&id| self.row_wait(id)))
            .or_else(|| self.live.first().copied().map(Wait::Child))
            .or_else(|| self.outstanding.first().and_then(|&id| self.row_wait(id)))?;
        Some((waiting, self.opts.deadline))
    }

    fn row_wait(&self, id: RowId) -> Option<Wait> {
        let row = self.rows.get(id)?;
        let key = row.key;
        Some(match row.state {
            State::Lookup => Wait::Lookup(key),
            State::Queued(_) => Wait::WorkerFor(key),
            State::Building(worker) => Wait::Build { key, worker },
            State::WaitingForProducer(producer) => Wait::Producer { key, producer },
            State::Dormant(_) | State::Ready { .. } | State::Refused(_) => return None,
        })
    }

    fn find(&self, key: CodeKey) -> Option<RowId> {
        self.index.get(&Probe { key, seed: self.opts.hash_seed }).copied()
    }

    /// The relay must leave a ready row in place until its last pending delivery.
    fn can_evict(&self, id: RowId) -> bool {
        let Some(row) = self.rows.get(id) else { return false };
        matches!(row.state, State::Ready { .. }) && row.callers.iter().all(|c| {
            self.children.get(c.0).is_some_and(|child| !child.pending.iter().any(|&(row, _)| row == id))
        })
    }

    /// Commit the relay's eviction after it has validated the matching queue slot.
    fn evict_ready(&mut self, id: RowId) -> Option<()> {
        let row = self.rows.get_mut(id)?;
        let key = row.key;
        let removed = self.index.remove(&Probe { key, seed: self.opts.hash_seed });
        if removed != Some(id) {
            return None;
        }
        row.callers.clear();
        row.state = State::Dormant(None);
        Some(())
    }

    fn claim(&mut self, key: CodeKey, out: &mut CapVec<Action>) -> Result<RowId, Error> using alloc: Alloc<'_> {
        // Reserve in the caller's allocator before publishing a lookup in the pool.
        out.try_reserve(1).map_err(|cause| Error::Allocation { column: "actions", cause })?;
        let id = self.rows.len();
        let a = self.opts.alloc;
        with alloc = a.local() {
            self.rows.try_reserve(1).map_err(|cause| Error::Allocation { column: "rows", cause })?;
            let probe = Probe { key, seed: self.opts.hash_seed };
            if let Some(previous) = self.index.insert(probe, id).map_err(Error::Index)? {
                return Err(Error::InvalidRow(previous));
            }
            self.rows.push(Row {
                key,
                state: State::Lookup,
                unkeyed: false,
                demanded: false,
                affinity: None,
                affinity_skips: 0,
                callers: SSet::new_in(a),
                sponsors: SSet::new_in(a),
                direct: CapVec::new(),
            });
        };
        Self::emit(out, Action::Lookup(key))?;
        Ok(id)
    }

    fn retract_lookup(&mut self, key: CodeKey, id: RowId) -> Result<(), Error> {
        if self.rows.len().checked_sub(1) != Some(id)
            || !self.rows.get(id).is_some_and(|row| row.key == key && row.state == State::Lookup)
            || self.index.remove(&Probe { key, seed: self.opts.hash_seed }) != Some(id)
        {
            return Err(Error::InvalidRow(id));
        }
        self.rows.truncate(id);
        Ok(())
    }

    // The relay answers Lookup with a miss in the same turn. If allocating the
    // queue ticket failed, undo that fresh claim and its sole receipt together.
    fn undo_relay_lookup(&mut self, child: Child, key: CodeKey, prior_slot: bool) -> Result<(), Error> {
        let Some(id) = self.find(key) else { return Ok(()) };
        let state = self.children.get(child.0).ok_or(Error::UnknownChild(child))?;
        let demands = self.demands.checked_sub(1).ok_or(Error::InvalidRow(id))?;
        if state.pending.len() != 1 || state.pending.front().map(|pair| pair.0) != Some(id) {
            return Err(Error::InvalidRow(id));
        }
        self.retract_lookup(key, id)?;
        let state = self.children.get_mut(child.0).ok_or(Error::UnknownChild(child))?;
        self.waiting.remove(&child);
        self.outstanding.remove(&id);
        state.pending.clear();
        if !prior_slot {
            state.slots.remove(&key);
        }
        self.demands = demands;
        Ok(())
    }

    fn live(&self, child: Child) -> Result<(), Error> {
        match self.children.get(child.0) {
            Some(_) if self.live.contains(&child) => Ok(()),
            Some(_) => Err(Error::ExitedChild(child)),
            None => Err(Error::UnknownChild(child)),
        }
    }

    fn emit(out: &mut CapVec<Action>, action: Action) -> Result<(), Error> using alloc: Alloc<'_> {
        out.try_push(action).map_err(|err| Error::Allocation { column: "actions", cause: err.why })
    }

    /// Append each action in scheduling order using the buffer's own allocator.
    pub fn step(&mut self, now: Time, event: Event<'_>, out: &mut CapVec<Action>) -> Result<(), Error> using alloc: Alloc<'_> {
        if now.0 >= self.opts.deadline.0 {
            if let Some((waiting, deadline)) = self.next_wait() {
                return Err(Error::Deadline { waiting, deadline });
            }
            if let Event::Reopen(child) = event {
                return Err(Error::Deadline { waiting: Wait::Child(child), deadline: self.opts.deadline });
            }
        }
        match event {
            Event::Demand { child, thread, key, affinity } => self.demand(child, thread, key, affinity, out)?,
            Event::Exited(child) => self.exit(child, out)?,
            Event::Reopen(child) => self.reopen(child)?,
            Event::Free(worker) => match self.workers.get_mut(worker.0) {
                Some(state @ WorkerState::Unavailable { .. }) => {
                    let warm = matches!(*state, WorkerState::Unavailable { warm: true });
                    let slots = *self.worker_affinity.get(worker.0).ok_or(Error::WorkerNotAvailable(worker))?;
                    self.idle.insert(worker, warm, slots)?;
                    *state = WorkerState::Free;
                }
                Some(WorkerState::Busy { .. } | WorkerState::Free) | None => return Err(Error::WorkerNotAvailable(worker)),
            },
            Event::Looked { key, result } => {
                let id = self.find(key).filter(|&id| self.rows.get(id).is_some_and(|r| r.state == State::Lookup))
                    .ok_or(Error::UnexpectedLookup(key))?;
                match result {
                    Ok(Some(record)) => self.record(id, record, Source::Hit, out)?,
                    Ok(None) => self.queue_miss(id)?,
                    Err(cause) => self.settle(id, State::Refused(cause), out)?,
                }
            }
            Event::Direct { key, worker, callees } => {
                let (id, _) = self.owner(worker, key)?;
                self.edges(id, callees, out)?;
            }
            Event::Finished { key, worker, result } => {
                let (id, speculative) = self.owner(worker, key)?;
                match result {
                    Finished::Made(record) => self.record(id, record, Source::Made, out)?,
                    Finished::Refused(cause) => self.settle(id, State::Refused(cause), out)?,
                    Finished::Need(producer) => {
                        let row = self.rows.get(id).ok_or(Error::InvalidRow(id))?;
                        if row.demanded || !row.sponsors.is_empty() {
                            self.await_producer(id, producer, out)?;
                        } else {
                            Self::emit(out, Action::Cancel(key))?;
                            self.rows.get_mut(id).ok_or(Error::InvalidRow(id))?.state = State::Dormant(Some(producer));
                            self.frontier.remove(&id);
                        }
                    }
                }
                *self.workers.get_mut(worker.0).ok_or(Error::WorkerNotAvailable(worker))? = WorkerState::Unavailable { warm: true };
                self.background = self.background.checked_sub(usize::from(speculative)).ok_or(Error::InvalidRow(id))?;
            }
            Event::Produced { key, producer, result } => {
                let id = self.find(key).filter(|&id| self.rows.get(id).is_some_and(|r| r.state == State::WaitingForProducer(producer)))
                    .ok_or(Error::UnexpectedProducer { key, producer })?;
                match result {
                    Ok(()) => self.queue_miss(id)?,
                    Err(diagnostic) => self.settle(id, State::Refused(Cause::Producer { producer, diagnostic }), out)?,
                }
            }
            Event::Tick => {}
        }
        self.dispatch(out)?;
        Ok(())
    }

    fn owner(&self, worker: Worker, key: CodeKey) -> Result<(RowId, bool), Error> {
        match self.workers.get(worker.0).copied() {
            Some(WorkerState::Busy { row, speculative }) if self.rows.get(row).is_some_and(|r| r.key == key) => Ok((row, speculative)),
            Some(WorkerState::Busy { .. } | WorkerState::Free | WorkerState::Unavailable { .. }) | None => Err(Error::NotOwner { key, worker }),
        }
    }

    fn check_demand_limit(&self, child: Child, key: CodeKey) -> Result<(), Error> {
        if self.demands >= self.opts.demands {
            return Err(Error::DemandLimit { child, key, limit: self.opts.demands });
        }
        Ok(())
    }

    fn demand(&mut self, child: Child, thread: Thread, key: CodeKey, affinity: Affinity, out: &mut CapVec<Action>) -> Result<(), Error> using alloc: Alloc<'_> {
        self.live(child)?;
        self.check_demand_limit(child, key)?;
        self.children.get_mut(child.0).ok_or(Error::UnknownChild(child))?.pending.try_reserve(1)
            .map_err(|cause| Error::Allocation { column: "pending demands", cause })?;
        let known = self.find(key);
        let before = out.len();
        let id = match known {
            Some(id) => id,
            None => self.claim(key, out)?,
        };
        let state = self.children.get_mut(child.0).ok_or(Error::UnknownChild(child))?;
        let row = self.rows.get_mut(id).ok_or(Error::InvalidRow(id))?;
        let next = Slot(state.slots.len());
        let previous = state.slots.get(&key).copied();
        let slot = previous.unwrap_or(next);
        let mut new_caller = false;
        let mut new_outstanding = false;
        // Stage only insertions. Rollback removes just the new memberships,
        // preserving earlier demands from the same child or for the same key.
        let mut stage = || -> Result<(), Error> {
            if previous.is_none() {
                state.slots.try_insert(key, slot).map_err(|err| Error::Allocation { column: "child slots", cause: err.why })?;
            }
            if state.pending.is_empty() {
                self.waiting.try_insert(child).map_err(|err| Error::Allocation { column: "waiters", cause: err.why })?;
            }
            new_caller = row.callers.try_insert(child).map_err(|err| Error::Allocation { column: "callers", cause: err.why })?;
            if !row.demanded && row.state.outcome().is_none() {
                new_outstanding = self.outstanding.try_insert(id).map_err(|err| Error::Allocation { column: "outstanding", cause: err.why })?;
            }
            if !row.demanded && matches!(row.state, State::Queued(_) | State::Dormant(None)) {
                let ticket = self.next_ticket;
                let next = ticket.checked_add(1).ok_or(Error::TicketExhausted)?;
                self.queue.try_insert((false, ticket, id)).map_err(|err| Error::Allocation { column: "queue", cause: err.why })?;
                if let State::Queued(old) = row.state {
                    self.queue.remove(&(true, old, id));
                }
                self.next_ticket = next;
                row.state = State::Queued(ticket);
                row.affinity_skips = 0;
            } else if let State::Dormant(Some(producer)) = row.state {
                Self::emit(out, Action::AwaitProducer { key, producer })?;
                row.state = State::WaitingForProducer(producer);
            } else if row.state.outcome().is_some() && state.pending.is_empty() {
                out.try_reserve(1).map_err(|cause| Error::Allocation { column: "actions", cause })?;
            }
            Ok(())
        };
        if let Err(error) = stage() {
            if previous.is_none() {
                state.slots.remove(&key);
            }
            if state.pending.is_empty() {
                self.waiting.remove(&child);
            }
            if new_caller {
                row.callers.remove(&child);
            }
            if new_outstanding {
                self.outstanding.remove(&id);
            }
            if known.is_none() {
                out.truncate(before);
                self.retract_lookup(key, id)?;
            }
            return Err(error);
        }
        self.demands += 1;
        state.pending.push_back((id, Demand { child, thread, key, slot }));
        if row.affinity.is_none() {
            row.affinity = Some(affinity);
        }
        if !row.demanded {
            self.frontier.remove(&id);
            row.sponsors.clear();
            row.demanded = true;
        }
        #[cfg(test)]
        if self.plant == Plant::DoubleOwner && matches!(self.rows.get(id).ok_or(Error::InvalidRow(id))?.state, State::Building(_)) {
            self.queue_miss(id)?;
        }
        if new_caller {
            self.expand(id, child, out)?;
        }
        if self.rows.get(id).ok_or(Error::InvalidRow(id))?.state.outcome().is_some() {
            self.deliver(id, Some(child), out)?;
        }
        Ok(())
    }

    fn edges(&mut self, id: RowId, direct: &[CodeKey], out: &mut CapVec<Action>) -> Result<(), Error> using alloc: Alloc<'_> {
        if direct.iter().zip(direct.iter().skip(1)).any(|(a, b)| a > b) {
            return Err(Error::UnsortedDirect(self.rows.get(id).ok_or(Error::InvalidRow(id))?.key));
        }
        let row = self.rows.get_mut(id).ok_or(Error::InvalidRow(id))?;
        row.direct.clear();
        if self.opts.workers > 1 {
            for &callee in direct {
                if row.direct.len() == self.opts.frontier {
                    break;
                }
                if callee != row.key && row.direct.last() != Some(&callee) {
                    with alloc = self.opts.alloc.local() {
                        row.direct.try_push(callee).map_err(|err| Error::Allocation { column: "direct calls", cause: err.why })?;
                    };
                }
            }
        }
        let callers = core::mem::replace(&mut row.callers, SSet::new_in(self.opts.alloc));
        let expanded = callers.iter().try_for_each(|&child| self.expand(id, child, out));
        self.rows.get_mut(id).ok_or(Error::InvalidRow(id))?.callers = callers;
        expanded
    }

    fn expand(&mut self, caller: RowId, child: Child, out: &mut CapVec<Action>) -> Result<(), Error> using alloc: Alloc<'_> {
        for i in 0..self.rows.get(caller).ok_or(Error::InvalidRow(caller))?.direct.len() {
            let key = *self.rows.get(caller).ok_or(Error::InvalidRow(caller))?.direct.get(i).ok_or(Error::InvalidRow(caller))?;
            let known = self.find(key);
            if known.and_then(|id| self.rows.get(id)).is_some_and(|row| row.demanded || row.state.outcome().is_some()) {
                continue;
            }
            if !known.is_some_and(|id| self.frontier.contains(&id)) && self.frontier.len() == self.opts.frontier {
                continue;
            }
            let before = out.len();
            let id = match known {
                Some(id) => id,
                None if self.spec_claims < self.opts.demands => self.claim(key, out)?,
                None => continue,
            };
            let mut added_frontier = false;
            let mut added_sponsor = false;
            let mut stage = || -> Result<(), Error> {
                added_frontier = self.frontier.try_insert(id).map_err(|err| Error::Allocation { column: "frontier", cause: err.why })?;
                let row = self.rows.get_mut(id).ok_or(Error::InvalidRow(id))?;
                added_sponsor = row.sponsors.try_insert(child).map_err(|err| Error::Allocation { column: "sponsors", cause: err.why })?;
                self.resume(id, out)
            };
            if let Err(error) = stage() {
                if added_frontier {
                    self.frontier.remove(&id);
                }
                if known.is_none() {
                    out.truncate(before);
                    self.retract_lookup(key, id)?;
                } else if added_sponsor {
                    self.rows.get_mut(id).ok_or(Error::InvalidRow(id))?.sponsors.remove(&child);
                }
                return Err(error);
            }
            if known.is_none() {
                self.spec_claims += 1;
            }
            #[cfg(test)]
            if self.plant == Plant::EnterHint {
                self.rows.get_mut(id).ok_or(Error::InvalidRow(id))?.demanded = true;
            }
        }
        Ok(())
    }

    fn resume(&mut self, id: RowId, out: &mut CapVec<Action>) -> Result<(), Error> using alloc: Alloc<'_> {
        match self.rows.get(id).ok_or(Error::InvalidRow(id))?.state {
            State::Dormant(Some(producer)) => self.await_producer(id, producer, out)?,
            State::Dormant(None) => self.queue_miss(id)?,
            State::Lookup | State::Queued(_) | State::Building(_) | State::WaitingForProducer(_) | State::Ready { .. } | State::Refused(_) => {}
        }
        Ok(())
    }

    fn await_producer(&mut self, id: RowId, producer: Producer, out: &mut CapVec<Action>) -> Result<(), Error> using alloc: Alloc<'_> {
        let row = self.rows.get_mut(id).ok_or(Error::InvalidRow(id))?;
        Self::emit(out, Action::AwaitProducer { key: row.key, producer })?;
        row.state = State::WaitingForProducer(producer);
        Ok(())
    }

    fn queue_miss(&mut self, id: RowId) -> Result<(), Error> {
        let row = self.rows.get_mut(id).ok_or(Error::InvalidRow(id))?;
        if row.demanded || !row.sponsors.is_empty() {
            let ticket = self.next_ticket;
            let next = ticket.checked_add(1).ok_or(Error::TicketExhausted)?;
            self.queue.try_insert((!row.demanded, ticket, id)).map_err(|err| Error::Allocation { column: "queue", cause: err.why })?;
            self.next_ticket = next;
            row.state = State::Queued(ticket);
            row.affinity_skips = 0;
        } else {
            row.state = State::Dormant(None);
            self.frontier.remove(&id);
        }
        Ok(())
    }

    fn settle(&mut self, id: RowId, state: State, out: &mut CapVec<Action>) -> Result<(), Error> using alloc: Alloc<'_> {
        // A single completion can unblock a prefix of several children's
        // receipts. Reserve all replies before relinquishing the owner's row.
        let mut replies = 0usize;
        for &caller in self.rows.get(id).ok_or(Error::InvalidRow(id))?.callers.iter() {
            let child = self.children.get(caller.0).ok_or(Error::UnknownChild(caller))?;
            for &(pending, _) in child.pending.iter() {
                if pending != id && self.rows.get(pending).ok_or(Error::InvalidRow(pending))?.state.outcome().is_none() {
                    break;
                }
                replies = replies.checked_add(1).ok_or(Error::Capacity("replies"))?;
            }
        }
        out.try_reserve(replies).map_err(|cause| Error::Allocation { column: "actions", cause })?;
        let row = self.rows.get_mut(id).ok_or(Error::InvalidRow(id))?;
        row.state = state;
        row.sponsors.clear();
        self.frontier.remove(&id);
        self.outstanding.remove(&id);
        self.deliver(id, None, out)?;
        Ok(())
    }

    fn record(&mut self, id: RowId, record: Record<'_>, source: Source, out: &mut CapVec<Action>) -> Result<(), Error> using alloc: Alloc<'_> {
        self.edges(id, record.direct, out)?;
        self.settle(id, State::Ready { record: record.identity, source }, out)?;
        Ok(())
    }

    fn record_worker_affinity(&mut self, worker: Worker, affinity: Option<Affinity>) {
        let Some(affinity) = affinity else { return };
        let Some([first, second]) = self.worker_affinity.get_mut(worker.0) else { return };
        if *first == Some(affinity) {
            return;
        }
        if *second == Some(affinity) || second.is_none() {
            *second = *first;
            *first = Some(affinity);
        } else {
            // A 3rd distinct suite evicts the LRU maker and resets the worker's frame: clear slot 1
            // so old evicted suites stop routing here while keeping sticky to `affinity`.
            *first = Some(affinity);
            *second = None;
        }
    }

    fn dispatch(&mut self, out: &mut CapVec<Action>) -> Result<(), Error> using alloc: Alloc<'_> {
        while let Some(&first) = self.queue.first() {
            let (speculative, _, head_id) = first;
            if speculative && self.background >= self.opts.workers - 1 {
                break;
            }
            if self.idle.order.is_empty() {
                break;
            }
            // No worker may become busy without a Build action for its driver.
            out.try_reserve(1).map_err(|cause| Error::Allocation { column: "actions", cause })?;
            let mut selected = first;
            let head = self.rows.get(head_id).ok_or(Error::InvalidRow(head_id))?;
            let mut preferred = self.idle.preferred(head.affinity);
            if preferred.is_none() && !speculative && head.affinity_skips < MAX_AFFINITY_SKIPS {
                // Bound the search too: all-cold suites otherwise rescan the entire tail
                // on every dispatch, even when no head is ever bypassed.
                for &candidate in self.queue.iter().skip(1).take(usize::from(MAX_AFFINITY_SKIPS)) {
                    let (is_spec, _, cand_id) = candidate;
                    if is_spec {
                        break;
                    }
                    let candidate_affinity = self.rows.get(cand_id).ok_or(Error::InvalidRow(cand_id))?.affinity;
                    if let Some(order) = candidate_affinity.and_then(|aff| self.idle.first_for(Some(aff.0))) {
                        self.rows.get_mut(head_id).ok_or(Error::InvalidRow(head_id))?.affinity_skips += 1;
                        selected = candidate;
                        preferred = Some(order);
                        break;
                    }
                }
            }
            let (_, _, id) = selected;
            let affinity = self.rows.get(id).ok_or(Error::InvalidRow(id))?.affinity;
            // With no matching or cold worker, reuse the least recently used one.
            let Some(order) = preferred.or_else(|| self.idle.order.last().copied()) else { break };
            let worker = Worker(order.2);
            let slots = *self.worker_affinity.get(worker.0).ok_or(Error::WorkerNotAvailable(worker))?;
            self.idle.remove(order, slots);
            self.queue.remove(&selected);
            *self.workers.get_mut(worker.0).ok_or(Error::WorkerNotAvailable(worker))? = WorkerState::Busy { row: id, speculative };
            self.record_worker_affinity(worker, affinity);
            self.background = self.background.checked_add(usize::from(speculative)).ok_or(Error::Capacity("background workers"))?;
            let row = self.rows.get_mut(id).ok_or(Error::InvalidRow(id))?;
            row.state = State::Building(worker);
            Self::emit(out, Action::Build { worker, key: row.key, speculative })?;
        }
        Ok(())
    }

    /// Only a new demand on a settled key or settlement itself can unblock a head.
    fn deliver(&mut self, id: RowId, new_caller: Option<Child>, out: &mut CapVec<Action>) -> Result<(), Error> using alloc: Alloc<'_> {
        #[cfg(test)]
        let plant = self.plant;
        let rows = &self.rows;
        let mut drain = |caller: Child| -> Result<(), Error> {
            let child = self.children.get_mut(caller.0).ok_or(Error::UnknownChild(caller))?;
            #[cfg(test)]
            if plant == Plant::CompletionOrder {
                for &(id, demand) in child.pending.iter() {
                    if let Some(result) = rows.get(id).and_then(|row| row.state.outcome()) {
                        Self::reply(demand, result, out)?;
                    }
                }
                child.pending.retain(|&(id, _)| rows.get(id).and_then(|row| row.state.outcome()).is_none());
                if child.pending.is_empty() {
                    self.waiting.remove(&caller);
                }
                return Ok(());
            }
            while let Some(&(id, demand)) = child.pending.front() {
                let Some(result) = rows.get(id).ok_or(Error::InvalidRow(id))?.state.outcome() else { break };
                #[cfg(test)]
                if plant == Plant::LostRefusal && result.is_err() {
                    break;
                }
                Self::reply(demand, result, out)?;
                child.pending.pop_front();
            }
            if child.pending.is_empty() {
                self.waiting.remove(&caller);
            }
            Ok(())
        };
        if let Some(child) = new_caller {
            drain(child)?;
        } else {
            for &child in rows.get(id).ok_or(Error::InvalidRow(id))?.callers.iter() {
                drain(child)?;
            }
        }
        Ok(())
    }

    fn reply(demand: Demand, result: Outcome, out: &mut CapVec<Action>) -> Result<(), Error> using alloc: Alloc<'_> {
        Self::emit(out, match result {
            Ok(record) => Action::Publish { demand, record },
            Err(cause) => Action::Refuse { demand, cause },
        })
    }

    fn exit(&mut self, child: Child, out: &mut CapVec<Action>) -> Result<(), Error> using alloc: Alloc<'_> {
        self.live(child)?;
        // At most one cancellation per speculative row. Do not detach the
        // child until the driver can receive every withdrawal.
        out.try_reserve(self.frontier.len()).map_err(|cause| Error::Allocation { column: "actions", cause })?;
        self.live.remove(&child);
        self.waiting.remove(&child);
        let state = self.children.get_mut(child.0).ok_or(Error::UnknownChild(child))?;
        state.pending.clear();
        for key in state.slots.keys() {
            if let Some(&id) = self.index.get(&Probe { key: *key, seed: self.opts.hash_seed }) {
                self.rows.get_mut(id).ok_or(Error::InvalidRow(id))?.callers.remove(&child);
            }
        }
        state.slots.clear();
        #[cfg(test)]
        if self.plant == Plant::KeepOrphans {
            return Ok(());
        }
        let mut valid = Ok(());
        self.frontier.retain(|&id| {
            if valid.is_err() {
                return true;
            }
            let Some(row) = self.rows.get_mut(id) else {
                valid = Err(Error::InvalidRow(id));
                return true;
            };
            if !row.sponsors.remove(&child) || !row.sponsors.is_empty() || matches!(row.state, State::Building(_)) {
                return true;
            }
            if let Err(error) = Self::emit(out, Action::Cancel(row.key)) {
                valid = Err(error);
                return true;
            }
            if let State::Queued(ticket) = row.state {
                self.queue.remove(&(true, ticket, id));
                row.state = State::Dormant(None);
                return false;
            }
            // An issued lookup/subscription keeps its permit until its answer arrives.
            true
        });
        valid
    }

    fn reopen(&mut self, child: Child) -> Result<(), Error> {
        let state = self.children.get_mut(child.0).ok_or(Error::UnknownChild(child))?;
        if !self.live.try_insert(child).map_err(|err| Error::Allocation { column: "live children", cause: err.why })? {
            return Err(Error::ChildAlreadyLive(child));
        }
        state.slots.clear();
        state.pending.clear();
        Ok(())
    }
}

#[cfg(test)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Plant { None, DoubleOwner, CompletionOrder, EnterHint, LostRefusal, KeepOrphans }

#[cfg(test)]
#[path = "code_pool_sim.rs"]
mod tests;

/// The relay that drives this pool for `blaze test`'s children (D194).
#[path = "code_pool_relay.rs"]
pub mod relay;
