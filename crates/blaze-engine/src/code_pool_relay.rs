//! The code relay of D194: making code never happens on the command thread. Each child (one
//! test's own process, by its runner row) asks for at most one instance at a time (its lazy
//! parent stops at the waiting frame, blaze-cli run_parent.rs `Lazy::asked`); the relay drives
//! the ONE [`CodePool`] (rule 30: no second table) so that an instance is made once while in
//! flight however many children ask it, by a worker of the command's pool, and the command
//! thread only relays: it hands each [`Relay::job`] to its worker, gives each result back
//! ([`Relay::made`], [`Relay::refused`]) and takes each child's answer ([`Relay::answer`]).
//!
//! What the pool is driven with here, and why:
//!
//! - **No speculation**: frontier 0 and no direct calls. A child's walk declares what a record
//!   calls; the instances are made when the program first calls them (run.md D124), never ahead.
//! - **No store here**: a child's walk looked in the home's store before it asked (blaze-ladder
//!   body_ids.rs `Walk::begin` answers a found entry itself), so every key the pool looks up is
//!   answered "absent" at once, and the made entry is put by the child's own walk
//!   (`Walk::finish`) on the command thread, where the store lives.
//! - **Unkeyed asks are their own**: an instance the walk cannot key (body_ids.rs `Unkeyed`) gets
//!   a key of its own, never another ask's, so it is made for its child alone.
//! - **One thread a child**: every ask is `Thread(0)`; the pool's per-child order (code_pool.rs
//!   `ChildState::pending`) means one child's long make never holds another child's answer.
//!
//! Bounded (rules 15, 18): every ask has its own deadline, [`Options::code_wait`] after it was
//! asked ([`Wait::Code`]); past it the ask is answered [`Reply::Late`] naming the key and the
//! child is withdrawn from the pool, so nothing is published to it after. The pool keeps the
//! request's deadline for the makes themselves. The bytes kept for later askers are capped
//! ([`Options::most_bytes`]); past the cap the make is refused by name ([`RelayError::Full`]).
//!
//! A made instance's entry and publication payload are kept under the same key: a child that
//! asks a key the pool already made is answered at once while that entry is kept. Its walk may
//! ask before the first asker's walk has put the entry in the store. An unkeyed instance's
//! completed make goes when its child takes it.
//! A refusal is kept, keyed, as made bytes are, and EVERY asker of its key is handed the same
//! refusal ([`Reply::Refused`], a borrow of the one kept): each test whose instance could not be
//! made prints the cause itself, never a pointer to another test (rule 19; tempo t2000p: 277 NOT
//! RUN lines said only "the cause is said with the test that asked it first"). A refusal's size
//! is its driver's (blaze-cli test_drive.rs `CodeRefusal`, its words capped there); there is one
//! a key, and the keys are bounded by [`Options::asks`].

#![blaze::sans_io]

use blaze_id::ContentId;
use blaze_own::LinearGuard;
use blaze_own::{SharedAlloc, VecDeque, cap::Vec as CapVec};

use super::{Action, Affinity, Cause, Child, CodeKey, CodePool, Error as PoolError, Event, Finished, Options as PoolOptions, Record, Thread, Time, Wait as PoolWait, Worker};
use crate::{SMap, SSet, SVec};

/// The domain of an unkeyed ask's own key (a counter under it): never a walk's key.
const UNKEYED: &str = "blaze code relay unkeyed ask 1";

#[derive(Clone, Copy)]
pub struct Options<'a> {
    pub alloc: SharedAlloc<'a>,
    pub hash_seed: u64,
    /// Children have dense ids from zero: the runner's rows.
    pub children: usize,
    /// Workers have dense ids from zero, each fed through its own queue by the driver.
    pub workers: usize,
    /// The most asks over the relay's life (the pool's demand budget).
    pub asks: usize,
    /// The request's absolute deadline, on the driver's clock.
    pub deadline: Time,
    /// How long one ask may wait for its code, in the clock's units.
    pub code_wait: u64,
    /// The most bytes of made entries kept at once.
    pub most_bytes: usize,
}

/// What the relay waits on, for the driver's named wait (rule 15).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Wait {
    /// Child `child`'s ask of `key`, by the ask's own deadline.
    Code { child: Child, key: CodeKey },
    /// The pool's wait (a worker for a key, a make), by the request's deadline.
    Pool(PoolWait),
}

/// A child's answer, taken once ([`Relay::answer`]).
#[derive(Debug)]
pub enum Reply<'r, E, M: ?Sized = [u8]> {
    /// The made entry: the child's walk finishes its pending row with it.
    Made(&'r M),
    /// The worker's refusal of the make, the same one to every asker of its key.
    Refused(&'r E),
    /// The ask of `key` waited `waited` (the clock's units) and its code did not come.
    Late { key: CodeKey, waited: u64 },
}

/// Why the relay stopped: each names the child, worker or key (rule 19). Every one is a fault of
/// the driver or a bound, never of one test's code.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RelayError {
    /// The pool refused a step (its own words: a deadline, the demand budget).
    Pool(PoolError),
    UnknownChild(Child),
    /// The child ended ([`Relay::exited`]) and asked, or ended again.
    ExitedChild(Child),
    /// The child is already live (or late and not yet ended) and was reopened before ending.
    ChildAlreadyLive(Child),
    /// The child asked while its ask of `asked` is unanswered or its answer not taken.
    TwoAsks { child: Child, asked: CodeKey },
    /// A synthetic job key must never be shared with a second ask.
    PrivateKey(CodeKey),
    /// The relay's cache bookkeeping disagrees with the pool.
    InconsistentEntry(CodeKey),
    /// A deadline no longer identifies the child's live ask.
    InconsistentDeadline { child: Child, due: Time },
    /// An answer of `key` for `child`, which is not asking it (or ended).
    NotAsking { child: Child, key: CodeKey },
    /// A result from `worker`, which was given no make.
    NotOwner { worker: Worker },
    /// The pool built `key` and no ask left its order.
    NoOrder(CodeKey),
    /// The pool sent `key` to a producer: a relay's worker never waits on one.
    Producer(CodeKey),
    /// The pool answered `key` and the relay holds nothing made for it.
    NotMade(CodeKey),
    /// Keeping `key`'s `bytes` would pass the cap of `most` kept bytes.
    Full { key: CodeKey, bytes: usize, most: usize },
}

impl core::fmt::Display for RelayError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        let rule = "the code relay (code_pool_relay.rs, D194)";
        match self {
            Self::Pool(why) => write!(f, "{rule}: {why}"),
            Self::UnknownChild(child) => write!(f, "{rule}: child {} is outside the relay", child.0),
            Self::ExitedChild(child) => write!(f, "{rule}: child {} ended and was told again", child.0),
            Self::ChildAlreadyLive(child) => write!(f, "{rule}: child {} is already live and cannot be reopened before it ends", child.0),
            Self::TwoAsks { child, asked } => write!(f, "{rule}: child {} asked again while its ask of {asked} is open", child.0),
            Self::PrivateKey(key) => write!(f, "{rule}: {key} conflicts with an unkeyed ask"),
            Self::InconsistentEntry(key) => write!(f, "{rule}: inconsistent cache entry for {key}"),
            Self::InconsistentDeadline { child, due } => write!(f, "{rule}: deadline {} has no matching live ask for child {}", due.0, child.0),
            Self::NotAsking { child, key } => write!(f, "{rule}: an answer of {key} for child {}, which is not asking it (an answer to an ended child is refused)", child.0),
            Self::NotOwner { worker } => write!(f, "{rule}: a result from worker {}, which was given no make", worker.0),
            Self::NoOrder(key) => write!(f, "{rule}: {key} was to be made and no ask left its order"),
            Self::Producer(key) => write!(f, "{rule}: {key} was sent to a producer, and a relay's maker never waits on one"),
            Self::NotMade(key) => write!(f, "{rule}: {key} was answered and nothing made is held for it"),
            Self::Full { key, bytes, most } => write!(f, "{rule}: keeping the {bytes} bytes made for {key} passes the cap of {most} kept bytes (rule 18)"),
        }
    }
}

impl core::error::Error for RelayError {}

#[derive(Clone, Copy, PartialEq, Eq)]
enum End {
    Live,
    /// Withdrawn from the pool by its ask's deadline; the driver still ends it.
    Late,
    Exited,
}

#[derive(Clone, Copy)]
struct Asked {
    key: CodeKey,
    started: u64,
    due: u64,
}

#[derive(Clone, Copy)]
enum Got {
    Made(CodeKey),
    Refused(CodeKey),
    Late { key: CodeKey, waited: u64 },
}

struct Asker {
    end: End,
    asked: Option<Asked>,
    got: Option<Got>,
}

/// A completed make held in the relay's bounded cache.
pub trait KeptEntry {
    /// What an asker borrows while it finishes its row.
    type View: ?Sized;

    /// Byte charge for the entry and any payload retained with it.
    fn held_bytes(&self) -> usize;

    fn view(&self) -> &Self::View;
}

impl KeptEntry for SVec<'_, u8> {
    type View = [u8];

    fn held_bytes(&self) -> usize {
        // A truncated entry still owns the whole allocation.
        self.capacity()
    }

    fn view(&self) -> &[u8] {
        self.as_slice()
    }
}

struct Entry<E, M> {
    /// `None`: the make was refused.
    made: Option<M>,
    /// Debit exactly the charge admitted, even if the borrowed view has interior mutability.
    charge: usize,
    /// The make's refusal, handed to every asker (never taken).
    refusal: Option<E>,
    unkeyed: bool,
    /// Answers set for this key (the planted dropped wake skips all but the first).
    #[cfg(test)]
    answered: usize,
}

pub struct Relay<'a, J, E, M = SVec<'a, u8>> {
    opts: Options<'a>,
    pool: CodePool<'a>,
    askers: CapVec<Asker>,
    /// Each ask's deadline, earliest first: (due, child).
    due: SSet<'a, (u64, usize)>,
    /// The order of each key the pool has not given a worker yet (the first asker's).
    orders: SMap<'a, CodeKey, J>,
    /// The key each worker makes after the driver takes its job.
    building: CapVec<Option<CodeKey>>,
    jobs: VecDeque<(Worker, CodeKey, J), SharedAlloc<'a>>,
    entries: SMap<'a, CodeKey, Entry<E, M>>,
    /// FIFO order of keyed made entries, for evicting idle entries under `most_bytes`.
    kept_order: VecDeque<CodeKey, SharedAlloc<'a>>,
    held: usize,
    actions: CapVec<Action>,
    #[cfg(test)]
    plant: Plant,
}

impl<J, E, M> Drop for Relay<'_, J, E, M> {
    fn drop(&mut self) {
        with alloc = self.opts.alloc.local() {
            self.askers.clear_and_free();
            self.building.clear_and_free();
            self.actions.clear_and_free();
        }
    }
}

impl<'a, J, E, M: KeptEntry> Relay<'a, J, E, M> {
    pub fn new(now: Time, opts: Options<'a>) -> Result<Self, RelayError> {
        let a = opts.alloc;
        let pool = CodePool::new(PoolOptions {
            alloc: a, hash_seed: opts.hash_seed, children: opts.children, workers: opts.workers, frontier: 0, demands: opts.asks, deadline: opts.deadline,
        })
        .map_err(RelayError::Pool)?;
        let mut relay = Relay {
            opts, pool, askers: CapVec::new(), due: SSet::new_in(a), orders: SMap::new_in(a),
            building: CapVec::new(), jobs: VecDeque::new_in(a), entries: SMap::new_in(a),
            kept_order: VecDeque::new_in(a), held: 0, actions: CapVec::new(),
            #[cfg(test)]
            plant: Plant::None,
        };
        // Each worker owns at most one job. One feed emits either Lookup +
        // Build or up to one answer per child. Free is a separate feed.
        relay.jobs.try_reserve(opts.workers)
            .map_err(|cause| RelayError::Pool(PoolError::Allocation { column: "jobs", cause }))?;
        with alloc = a.local() {
            relay.actions.try_reserve_exact(opts.children.min(opts.asks).max(2))
                .map_err(|cause| RelayError::Pool(PoolError::Allocation { column: "actions", cause }))?;
            relay.askers.try_reserve_exact(opts.children)
                .map_err(|cause| RelayError::Pool(PoolError::Allocation { column: "askers", cause }))?;
            for _ in 0..opts.children {
                relay.askers.push(Asker { end: End::Live, asked: None, got: None });
            }
            relay.building.try_reserve_exact(opts.workers)
                .map_err(|cause| RelayError::Pool(PoolError::Allocation { column: "building", cause }))?;
            relay.building.resize(opts.workers, None);
        };
        for worker in 0..opts.workers {
            relay.feed(now, Event::Free(Worker(worker)))?;
        }
        Ok(relay)
    }

    /// The earliest wait and its deadline. The pool wins ties, as in `expire`.
    pub fn next_wait(&self) -> Option<(Wait, Time)> {
        let code = self.due.first().and_then(|&(due, child)| self.askers.get(child)?.asked.map(|asked| (Wait::Code { child: Child(child), key: asked.key }, Time(due))));
        let pool = self.pool.next_wait().map(|(waiting, until)| (Wait::Pool(waiting), until));
        match (code, pool) {
            (Some(code), Some(pool)) => Some(if code.1.0 < pool.1.0 { code } else { pool }),
            (code, pool) => code.or(pool),
        }
    }

    /// Whether `child` has an ask open or an answer not taken.
    pub fn asking(&self, child: Child) -> bool {
        self.askers.get(child.0).is_some_and(|asker| asker.asked.is_some() || asker.got.is_some())
    }

    /// Whether `child`'s answer has come and is not taken ([`Relay::answer`]).
    pub fn ready(&self, child: Child) -> bool {
        self.askers.get(child.0).is_some_and(|asker| asker.got.is_some())
    }

    /// `child` asks for the instance under `key` (`None`: unkeyed, its own) with suite `affinity`,
    /// to be made by `order` unless another ask of the key is made or being made.
    pub fn ask(&mut self, now: Time, child: Child, key: Option<CodeKey>, affinity: Affinity, order: J) -> Result<(), RelayError> {
        self.expire(now)?;
        let asker = self.askers.get(child.0).ok_or(RelayError::UnknownChild(child))?;
        if asker.end != End::Live {
            return Err(RelayError::ExitedChild(child));
        }
        if let Some(open) = asker.asked.map(|asked| asked.key).or(match asker.got {
            Some(Got::Made(key) | Got::Refused(key) | Got::Late { key, .. }) => Some(key),
            None => None,
        }) {
            return Err(RelayError::TwoAsks { child, asked: open });
        }
        let (key, unkeyed) = match key {
            Some(key) => (key, false),
            None => (self.fresh()?, true),
        };
        #[cfg(test)]
        let key = if self.plant == Plant::MakeTwice { self.fresh()? } else { key };
        // A rejected demand must leave no receipt, deadline or order in the relay.
        self.pool.check_demand_limit(child, key).map_err(RelayError::Pool)?;
        let existing = self.pool.find(key);
        if existing.is_some_and(|id| unkeyed || self.pool.rows.get(id).map_or(true, |row| row.unkeyed)) {
            return Err(RelayError::PrivateKey(key));
        }
        let due = now.0.saturating_add(self.opts.code_wait);
        self.due.try_insert((due, child.0))
            .map_err(|err| RelayError::Pool(PoolError::Allocation { column: "deadlines", cause: err.why }))?;
        // A key the pool has never seen is made by this ask's order; otherwise it is made or
        // being made already, and this ask only waits for it.
        if existing.is_none() {
            if let Err(err) = self.orders.try_insert(key, order) {
                self.due.remove(&(due, child.0));
                return Err(RelayError::Pool(PoolError::Allocation { column: "orders", cause: err.why }));
            }
        }
        self.askers.get_mut(child.0).ok_or(RelayError::UnknownChild(child))?.asked = Some(Asked { key, started: now.0, due });
        let prior_slot = self.pool.children.get(child.0).ok_or(RelayError::UnknownChild(child))?.slots.contains_key(&key);
        if let Err(error) = self.feed(now, Event::Demand { child, thread: Thread(0), key, affinity }) {
            self.due.remove(&(due, child.0));
            self.askers.get_mut(child.0).ok_or(RelayError::UnknownChild(child))?.asked = None;
            if existing.is_none() {
                self.pool.undo_relay_lookup(child, key, prior_slot).map_err(RelayError::Pool)?;
                self.orders.remove(&key);
            }
            return Err(error);
        }
        if unkeyed {
            let id = self.pool.find(key).ok_or(RelayError::InconsistentEntry(key))?;
            self.pool.rows.get_mut(id).ok_or(RelayError::InconsistentEntry(key))?.unkeyed = true;
        }
        Ok(())
    }

    /// The next make for a worker, in the pool's order: the driver hands it to that worker.
    pub fn job(&mut self) -> Option<(Worker, CodeKey, J)> {
        // A recycled worker cannot complete its successor until the driver takes the job.
        let (worker, _, _) = self.jobs.front()?;
        let slot = self.building.get_mut(worker.0)?;
        let (worker, key, order) = self.jobs.pop_front()?;
        *slot = Some(key);
        Some((worker, key, order))
    }

    /// `worker` made its key's entry.
    pub fn made(&mut self, now: Time, worker: Worker, made: M) -> Result<(), RelayError> {
        // Withdraw expired waiters before Finished can consume their deadline entries.
        self.expire(now)?;
        let (key, unkeyed, asked) = self.owned(worker)?;
        // An unkeyed make whose one asker ended is answered to no one: nothing is kept.
        if !unkeyed || asked {
            let len = made.held_bytes();
            if !unkeyed {
                self.kept_order.try_reserve(1)
                    .map_err(|cause| RelayError::Pool(PoolError::Allocation { column: "kept order", cause }))?;
            }
            self.entries.try_insert(key, Entry {
                made: Some(made), charge: len, refusal: None, unkeyed,
                #[cfg(test)]
                answered: 0,
            }).map_err(|err| RelayError::Pool(PoolError::Allocation { column: "entries", cause: err.why }))?;
            // Reserve the map node before eviction. Undo this unpublished
            // entry on Full or if an evicted payload's destructor unwinds.
            let mut staged = LinearGuard::new(&mut *self, |relay: &mut Self| {
                drop(relay.entries.remove(&key));
            });
            staged.make_room(key, len)?;
            let held = staged.held.checked_add(len).ok_or(RelayError::InconsistentEntry(key))?;
            let relay = LinearGuard::dismiss(staged);
            if !unkeyed {
                relay.kept_order.push_back(key);
            }
            relay.held = held;
        }
        // Full leaves the pool's worker busy. Preserve its ownership until admission succeeds.
        *self.building.get_mut(worker.0).ok_or(RelayError::NotOwner { worker })? = None;
        self.feed(now, Event::Finished { worker, key, result: Finished::Made(Record { identity: key.0, direct: &[] }) })?;
        self.feed(now, Event::Free(worker))
    }

    /// `worker` refused its key's make: `why`.
    pub fn refused(&mut self, now: Time, worker: Worker, why: E) -> Result<(), RelayError> {
        self.expire(now)?;
        let (key, unkeyed, asked) = self.owned(worker)?;
        if !unkeyed || asked {
            self.entries.try_insert(key, Entry {
                made: None, charge: 0, refusal: Some(why), unkeyed,
                #[cfg(test)]
                answered: 0,
            }).map_err(|err| RelayError::Pool(PoolError::Allocation { column: "entries", cause: err.why }))?;
        }
        *self.building.get_mut(worker.0).ok_or(RelayError::NotOwner { worker })? = None;
        self.feed(now, Event::Finished { worker, key, result: Finished::Refused(Cause::Build(key.0)) })?;
        self.feed(now, Event::Free(worker))
    }

    /// The clock moved: each ask past its deadline is answered late.
    pub fn tick(&mut self, now: Time) -> Result<(), RelayError> {
        self.expire(now)?;
        self.feed(now, Event::Tick)
    }

    /// `child` ended: its open ask is withdrawn, and nothing is answered to it after.
    pub fn exited(&mut self, now: Time, child: Child) -> Result<(), RelayError> {
        let end = self.askers.get(child.0).ok_or(RelayError::UnknownChild(child))?.end;
        if end == End::Exited {
            return Err(RelayError::ExitedChild(child));
        }
        // Commit withdrawal before dropping a private payload. Its destructor may unwind.
        let withdraw = end == End::Live;
        #[cfg(test)]
        let withdraw = withdraw && self.plant != Plant::PublishExited;
        if withdraw {
            self.feed(now, Event::Exited(child))?;
        }
        let asker = self.askers.get_mut(child.0).ok_or(RelayError::UnknownChild(child))?;
        asker.end = End::Exited;
        let untaken = asker.got.take();
        if let Some(asked) = asker.asked.take() {
            self.due.remove(&(asked.due, child.0));
        }
        // An unkeyed answer it never took is no one else's.
        if let Some(Got::Made(key) | Got::Refused(key)) = untaken {
            drop(self.take_unkeyed(key)?);
        }
        Ok(())
    }

    /// Reopens an exited `child` slot for a new child incarnation, so a bounded slot pool
    /// (such as `test_bins`'s `MAX_CONNS` helper-binary peers) can serve unbounded sequential
    /// children without leaking per-child state or silently tolerating duplicate exits.
    pub fn reopen(&mut self, now: Time, child: Child) -> Result<(), RelayError> {
        self.expire(now)?;
        let asker = self.askers.get(child.0).ok_or(RelayError::UnknownChild(child))?;
        if asker.end != End::Exited {
            return Err(RelayError::ChildAlreadyLive(child));
        }
        #[cfg(test)]
        if self.plant == Plant::NoReopen {
            return Ok(());
        }
        self.feed(now, Event::Reopen(child))?;
        *self.askers.get_mut(child.0).ok_or(RelayError::UnknownChild(child))? = Asker { end: End::Live, asked: None, got: None };
        Ok(())
    }

    /// `child`'s answer, handed to `with` once; `None`: none has come.
    pub fn answer<R>(&mut self, child: Child, with: impl FnOnce(Reply<'_, E, M::View>) -> R) -> Result<Option<R>, RelayError> {
        let asker = self.askers.get_mut(child.0).ok_or(RelayError::UnknownChild(child))?;
        let Some(got) = asker.got.take() else { return Ok(None) };
        let key = match got {
            Got::Late { key, waited } => return Ok(Some(with(Reply::Late { key, waited }))),
            Got::Made(key) | Got::Refused(key) => key,
        };
        // The receipt is consumed. Debit its private entry before view() or with() can
        // unwind, and keep it alive on the stack for the duration of the borrow.
        let private = self.take_unkeyed(key)?;
        let entry = private.as_ref().or_else(|| self.entries.get(&key)).ok_or(RelayError::NotMade(key))?;
        let reply = if matches!(got, Got::Made(_)) {
            Reply::Made(entry.made.as_ref().ok_or(RelayError::NotMade(key))?.view())
        } else {
            Reply::Refused(entry.refusal.as_ref().ok_or(RelayError::NotMade(key))?)
        };
        Ok(Some(with(reply)))
    }

    fn take_unkeyed(&mut self, key: CodeKey) -> Result<Option<Entry<E, M>>, RelayError> {
        let Some(entry) = self.entries.get(&key) else { return Ok(None) };
        if !entry.unkeyed {
            return Ok(None);
        }
        let remaining = self.held.checked_sub(entry.charge).ok_or(RelayError::InconsistentEntry(key))?;
        let entry = self.entries.remove(&key).ok_or(RelayError::InconsistentEntry(key))?;
        self.held = remaining;
        Ok(Some(entry))
    }

    fn fresh(&self) -> Result<CodeKey, RelayError> {
        let count = self.pool.demands;
        let ordinal = u64::try_from(count).map_err(|cause| RelayError::Pool(PoolError::AskOrdinal { count, cause }))?;
        Ok(CodeKey(ContentId::of(UNKEYED, &ordinal.to_le_bytes())))
    }

    fn owned(&self, worker: Worker) -> Result<(CodeKey, bool, bool), RelayError> {
        let key = self.building.get(worker.0).copied().flatten().ok_or(RelayError::NotOwner { worker })?;
        let id = self.pool.find(key).ok_or(RelayError::InconsistentEntry(key))?;
        let row = self.pool.rows.get(id).ok_or(RelayError::InconsistentEntry(key))?;
        Ok((key, row.unkeyed, !row.callers.is_empty()))
    }

    fn pinned(&self, id: super::RowId) -> bool {
        let Some(row) = self.pool.rows.get(id) else { return true };
        let key = row.key;
        row.callers.iter().any(|child| {
            let Some(asker) = self.askers.get(child.0) else { return true };
            asker.asked.is_some_and(|asked| asked.key == key)
                || matches!(asker.got, Some(Got::Made(k) | Got::Refused(k)) if k == key)
        })
    }

    /// Check the whole admission before evicting anything. A pinned or private
    /// entry can prevent a fit even after reclaiming every idle entry.
    fn make_room(&mut self, incoming: CodeKey, bytes: usize) -> Result<(), RelayError> {
        let most = self.opts.most_bytes;
        let full = RelayError::Full { key: incoming, bytes, most };
        let target = most.checked_sub(bytes).ok_or(full)?;
        let mut projected = self.held;
        if projected <= target {
            return Ok(());
        }
        for &key in self.kept_order.iter() {
            let invalid = RelayError::InconsistentEntry(key);
            let id = self.pool.find(key).ok_or(invalid)?;
            if !self.pinned(id) && self.pool.can_evict(id) {
                let charge = self.entries.get(&key).ok_or(invalid)?.charge;
                projected = projected.checked_sub(charge).ok_or(invalid)?;
                if projected <= target {
                    break;
                }
            }
        }
        if projected > target {
            return Err(full);
        }
        // Pop an idle prefix directly. Past a pinned entry, compact once in FIFO order,
        // even if dropping an evicted payload unwinds. The map owns the live entries.
        let mut compact = LinearGuard::new((&mut *self, 0usize), |(relay, scanned): (&mut Self, usize)| {
            // Pack survivors against the untouched suffix. Walking backwards keeps
            // write >= read, so no move overwrites a key we still need to inspect.
            let mut write = scanned;
            for read in (0..scanned).rev() {
                if let Some(key) = relay.kept_order.get(read).copied().filter(|key| relay.entries.contains_key(key)) {
                    write -= 1;
                    if let Some(slot) = relay.kept_order.get_mut(write) {
                        *slot = key;
                    }
                }
            }
            for _ in 0..write {
                let _ = relay.kept_order.pop_front();
            }
        });
        let (relay, scanned) = &mut *compact;
        while relay.held > target {
            let key = *relay.kept_order.get(*scanned).ok_or(RelayError::Pool(PoolError::Capacity("eviction queue")))?;
            let invalid = RelayError::InconsistentEntry(key);
            let id = relay.pool.find(key).ok_or(invalid)?;
            if relay.pinned(id) || !relay.pool.can_evict(id) {
                *scanned += 1;
                continue;
            }
            let blaze_own::btree::Entry::Occupied(entry) = relay.entries.entry(key) else {
                return Err(invalid);
            };
            let remaining = relay.held.checked_sub(entry.get().charge).ok_or(invalid)?;
            // Commit only after every lookup, and debit before the payload can unwind.
            relay.pool.evict_ready(id).ok_or(invalid)?;
            if *scanned == 0 {
                if relay.kept_order.pop_front() != Some(key) {
                    return Err(invalid);
                }
            } else {
                *scanned += 1;
            }
            let removed = entry.remove();
            relay.held = remaining;
            drop(removed);
        }
        Ok(())
    }

    fn expire(&mut self, now: Time) -> Result<(), RelayError> {
        // Check the request deadline before committing a timeout, cache charge or
        // worker release that the pool would reject at the same instant. Every live
        // child keeps next_wait() nonempty, even before its first demand.
        if now.0 >= self.opts.deadline.0 {
            self.feed(now, Event::Tick)?;
        }
        while let Some(&(due, child)) = self.due.first() {
            if due > now.0 {
                break;
            }
            let asker = self.askers.get_mut(child).ok_or(RelayError::UnknownChild(Child(child)))?;
            let invalid = RelayError::InconsistentDeadline { child: Child(child), due: Time(due) };
            let asked = asker.asked.filter(|ask| ask.due == due && asker.end == End::Live).ok_or(invalid)?;
            let waited = now.0.checked_sub(asked.started).ok_or(invalid)?;
            self.due.remove(&(due, child));
            asker.asked = None;
            asker.got = Some(Got::Late { key: asked.key, waited });
            asker.end = End::Late;
            // Withdrawn: the pool answers it nothing more (its make, if begun, still returns once).
            self.feed(now, Event::Exited(Child(child)))?;
        }
        Ok(())
    }

    fn feed(&mut self, now: Time, event: Event<'_>) -> Result<(), RelayError> {
        let result = self.feed_in(now, event);
        self.actions.clear();
        result
    }

    fn feed_in(&mut self, now: Time, event: Event<'_>) -> Result<(), RelayError> {
        self.actions.clear();
        self.append_actions(now, event)?;
        let mut at = 0;
        while let Some(&action) = self.actions.get(at) {
            at += 1;
            match action {
                // The child's walk missed it in the store before it asked: made, never looked up again.
                Action::Lookup(key) => self.append_actions(now, Event::Looked { key, result: Ok(None) })?,
                Action::Build { worker, key, .. } => {
                    let order = self.orders.remove(&key).ok_or(RelayError::NoOrder(key))?;
                    self.jobs.push_back((worker, key, order));
                }
                Action::AwaitProducer { key, .. } => return Err(RelayError::Producer(key)),
                // Only speculation is cancelled, and the relay speculates nothing.
                Action::Cancel(_) => {}
                Action::Publish { demand, .. } => self.set(demand.child, Got::Made(demand.key))?,
                Action::Refuse { demand, .. } => self.set(demand.child, Got::Refused(demand.key))?,
            }
        }
        Ok(())
    }

    fn append_actions(&mut self, now: Time, event: Event<'_>) -> Result<(), RelayError> {
        with alloc = self.opts.alloc.local() {
            self.pool.step(now, event, &mut self.actions).map_err(RelayError::Pool)
        }
    }

    fn set(&mut self, child: Child, got: Got) -> Result<(), RelayError> {
        let key = match got {
            Got::Made(key) | Got::Refused(key) | Got::Late { key, .. } => key,
        };
        #[cfg(test)]
        if let Some(entry) = self.entries.get_mut(&key) {
            entry.answered += 1;
            if self.plant == Plant::DroppedWake && entry.answered > 1 {
                return Ok(());
            }
        }
        let asker = self.askers.get_mut(child.0).ok_or(RelayError::UnknownChild(child))?;
        match asker.asked {
            Some(asked) if asked.key == key && asker.end == End::Live => {
                asker.asked = None;
                asker.got = Some(got);
                self.due.remove(&(asked.due, child.0));
                Ok(())
            }
            Some(_) | None => Err(RelayError::NotAsking { child, key }),
        }
    }
}

#[cfg(test)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Plant {
    None,
    /// The second and later waiters of a key are never answered.
    DroppedWake,
    /// An ended child is not withdrawn from the pool, so its make's answer is published to it.
    PublishExited,
    /// Each keyed ask gets a key of its own, so one key is made once per asker.
    MakeTwice,
    /// Reopening an exited child slot is a no-op (reproduces the D194 `ExitedChild` crash on slot reuse).
    NoReopen,
}

/// The marker blaze-sim's `Plant` extends (blaze_own `planted`): the relay simulation's
/// `plants!` implements `Plant` over this enum (code_pool_relay_sim.rs).
#[cfg(test)]
impl blaze_own::planted::Plants for Plant {}

#[cfg(test)]
#[test]
fn stale_deadline_cannot_consume_a_new_ask() -> Result<(), RelayError> {
    let opts = Options {
        alloc: crate::sim::alloc(), hash_seed: 0, children: 1, workers: 1,
        asks: 1, deadline: Time(100), code_wait: 10, most_bytes: 1,
    };
    let mut relay: Relay<'_, (), ()> = Relay::new(Time(0), opts)?;
    let child = Child(0);
    relay.ask(Time(1), child, None, Affinity(0), ())?;
    relay.due.insert((2, child.0));
    assert_eq!(relay.tick(Time(2)), Err(RelayError::InconsistentDeadline { child, due: Time(2) }));
    assert!(relay.due.remove(&(2, child.0)));
    assert!(relay.asking(child) && !relay.ready(child));
    relay.tick(Time(11))?;
    assert!(relay.ready(child));
    Ok(())
}

#[cfg(test)]
#[path = "code_pool_relay_sim.rs"]
mod tests;
