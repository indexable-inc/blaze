//! The code relay's simulation (D194, rule 43): two to four children ask overlapping instances
//! one at a time over the relay, fake workers finish the makes in an order the tape picks, and
//! children take their answers, end early or end at the end, all interleaved by the tape.
//!
//! The oracle, against the serial driver (each child's asks made in turn on its own, the
//! content a function of the instance alone):
//!
//! - every ask of a child that did not end early is answered exactly once, with the bytes the
//!   serial driver makes for it (or refused where it refuses);
//! - nothing is answered to a child after it ended (the relay refuses that by name);
//! - a keyed instance is made at most once however many children ask it, and no worker is
//!   given a second make while one is in flight;
//! - nothing waits when every child has ended.
//!
//! Planted (code_pool_relay.rs `Plant`): a dropped wake, a publish to an ended child, a make
//! run twice for one key; each is caught by the invariant it names.

use crate::test_support::Require;
use ::alloc::collections::BTreeMap;
use ::alloc::{format, vec::Vec};

use blaze_sim::{Broken, Config, Tape, controls};

use super::{
    Affinity, Child, CodeKey, ContentId, Options, Plant, PoolError, PoolWait, Relay, RelayError,
    Reply, SVec, Time, UNKEYED, Wait, Worker,
};
use crate::sim::alloc;

const KEYS: usize = 6;
/// Never late in the interleaved runs: the code wait is its own test.
const CODE_WAIT: u64 = 1 << 40;
const DEADLINE: Time = Time(1 << 50);
const MOST_MOVES: usize = 2048;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Order {
    /// The instance asked (`None`: unkeyed, the child's own).
    key: Option<usize>,
    child: usize,
    epoch: usize,
    at: usize,
}

#[derive(Debug, PartialEq, Eq)]
struct Refusal(usize);

#[derive(Debug)]
enum Invariant {
    /// The relay refused a step of a run the serial driver serves.
    Relay(RelayError),
    /// Child `child`'s ask `at` was never answered.
    Unanswered { child: usize, at: usize },
    /// Child `child`'s ask `at` was answered other than the serial driver answers it.
    Wrong { child: usize, at: usize },
    /// An answer came to child `child` with no ask open.
    Unasked { child: usize },
    /// Keyed instance `key` was made twice.
    TwoMakes { key: usize },
    /// Worker `worker` was given a make while its last was in flight.
    WorkerTwice { worker: usize },
    /// Something still waits after every child ended.
    Survived,
}

impl core::fmt::Display for Invariant {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::Relay(why) => write!(f, "the relay refused: {why}"),
            Self::Unanswered { child, at } => write!(f, "child {child}'s ask {at} was never answered: a waiter not woken"),
            Self::Wrong { child, at } => write!(f, "child {child}'s ask {at} was answered other than the serial driver answers it"),
            Self::Unasked { child } => write!(f, "an answer came to child {child}, which asked nothing"),
            Self::TwoMakes { key } => write!(f, "instance {key} was made twice"),
            Self::WorkerTwice { worker } => write!(f, "worker {worker} was given a second make while its first was in flight"),
            Self::Survived => f.write_str("the relay still waits after every child ended"),
        }
    }
}

blaze_sim::plants! {
    impl Plant breaks Invariant {
        None,
        DroppedWake => Invariant::Unanswered { .. },
        PublishExited => Invariant::Relay(RelayError::NotAsking { .. }),
        MakeTwice => Invariant::TwoMakes { .. },
        NoReopen => Invariant::Relay(RelayError::ExitedChild(_)),
    }
}

fn key_of(i: usize) -> CodeKey {
    CodeKey(ContentId::of("blaze code relay sim key", &[i.to_le_bytes()[0]]))
}

/// What a make of `order` gives, on any worker (the serial driver's bytes too).
fn bytes_of(order: Order) -> Vec<u8> {
    match order.key {
        Some(i) => ::alloc::vec![i.to_le_bytes()[0]; 1 + i],
        None => ::alloc::vec![0xa0, order.child.to_le_bytes()[0], order.epoch.to_le_bytes()[0], order.at.to_le_bytes()[0]],
    }
}

#[derive(Debug, PartialEq, Eq)]
enum Seen {
    Made(Vec<u8>),
    /// The refusal of the key at this index: every asker of it sees the same one (rule 19).
    Refused(usize),
    Late,
}

struct Kid {
    script: Vec<Option<usize>>,
    next: usize,
    open: Option<usize>,
    epoch: usize,
    reopens_left: usize,
    live: bool,
}

#[derive(Clone, Copy)]
enum Move {
    Ask(usize),
    Finish(usize),
    Take(usize),
    Exit(usize),
    Reopen(usize),
}

struct Sim {
    relay: Relay<'static, Order, Refusal>,
    refuses: [bool; KEYS],
    kids: Vec<Kid>,
    inflight: Vec<(Worker, CodeKey, Order)>,
    makes: BTreeMap<usize, usize>,
    now: u64,
}

fn relayed<T>(result: Result<T, RelayError>) -> Result<T, Broken<Invariant>> {
    result.map_err(|why| Broken::Oracle(Invariant::Relay(why)))
}

impl Sim {
    fn tick(&mut self) -> Time {
        self.now += 1;
        Time(self.now)
    }

    /// The serial driver's answer of child `child`'s ask `at`.
    fn serial(&self, child: usize, at: usize) -> Seen {
        let kid = &self.kids[child];
        let key = kid.script[at];
        match key {
            Some(i) if self.refuses[i] => Seen::Refused(i),
            Some(_) | None => Seen::Made(bytes_of(Order { key, child, epoch: kid.epoch, at })),
        }
    }

    fn jobs(&mut self) -> Result<(), Broken<Invariant>> {
        while let Some((worker, key, order)) = self.relay.job() {
            if self.inflight.iter().any(|(w, ..)| *w == worker) {
                return Err(Broken::Oracle(Invariant::WorkerTwice { worker: worker.0 }));
            }
            if let Some(i) = order.key {
                let made = self.makes.entry(i).or_insert(0);
                *made += 1;
                if *made > 1 {
                    return Err(Broken::Oracle(Invariant::TwoMakes { key: i }));
                }
            }
            self.inflight.push((worker, key, order));
        }
        Ok(())
    }

    fn play(&mut self, step: Move) -> Result<(), Broken<Invariant>> {
        let now = self.tick();
        match step {
            Move::Ask(child) => {
                let kid = &mut self.kids[child];
                let at = kid.next;
                kid.next += 1;
                kid.open = Some(at);
                let epoch = kid.epoch;
                let key = kid.script[at];
                relayed(self.relay.ask(now, Child(child), key.map(key_of), Affinity(u32::try_from(child).unwrap_or(0)), Order { key, child, epoch, at }))?;
            }
            Move::Finish(j) => {
                let (worker, _, order) = self.inflight.swap_remove(j);
                match order.key {
                    Some(i) if self.refuses[i] => relayed(self.relay.refused(now, worker, Refusal(i)))?,
                    Some(_) | None => {
                        let mut made = SVec::new_in(alloc());
                        made.extend_from_slice(&bytes_of(order));
                        relayed(self.relay.made(now, worker, made))?;
                    }
                }
            }
            Move::Take(child) => {
                let seen = relayed(self.relay.answer(Child(child), |reply| match reply {
                    Reply::Made(bytes) => Seen::Made(bytes.to_vec()),
                    Reply::Refused(Refusal(i)) => Seen::Refused(*i),
                    Reply::Late { .. } => Seen::Late,
                }))?
                .ok_or_else(|| Broken::Harness(format!("child {child}'s answer was ready and none came")))?;
                let Some(at) = self.kids[child].open.take() else { return Err(Broken::Oracle(Invariant::Unasked { child })) };
                if seen != self.serial(child, at) {
                    return Err(Broken::Oracle(Invariant::Wrong { child, at }));
                }
            }
            Move::Exit(child) => {
                self.kids[child].live = false;
                self.kids[child].open = None;
                relayed(self.relay.exited(now, Child(child)))?;
            }
            Move::Reopen(child) => {
                let kid = &mut self.kids[child];
                kid.live = true;
                kid.epoch += 1;
                kid.next = 0;
                kid.open = None;
                kid.reopens_left -= 1;
                relayed(self.relay.reopen(now, Child(child)))?;
            }
        }
        self.jobs()
    }

    fn moves(&self, tape: &Tape, into: &mut Vec<Move>) {
        into.clear();
        for (child, kid) in self.kids.iter().enumerate() {
            if !kid.live {
                if kid.reopens_left > 0 {
                    into.push(Move::Reopen(child));
                }
                continue;
            }
            if kid.open.is_none() && kid.next < kid.script.len() {
                into.push(Move::Ask(child));
            }
            if self.relay.ready(Child(child)) {
                into.push(Move::Take(child));
            }
        }
        into.extend((0..self.inflight.len()).map(Move::Finish));
        // Now and then a live child ends early, with its ask open or not; a finished live child
        // with reopens remaining can also exit so its slot gets reused.
        if !into.is_empty() && tape.one_in(5, "an early end is offered") {
            into.extend(self.kids.iter().enumerate().filter(|(_, kid)| kid.live).map(|(child, _)| Move::Exit(child)));
        } else {
            into.extend(
                self.kids
                    .iter()
                    .enumerate()
                    .filter(|(_, kid)| kid.live && kid.open.is_none() && kid.next == kid.script.len() && kid.reopens_left > 0)
                    .map(|(child, _)| Move::Exit(child)),
            );
        }
    }
}

fn scenario(tape: &Tape, plant: Plant) -> Result<(), Broken<Invariant>> {
    let children = 2 + tape.index(3, "children");
    let workers = 1 + tape.index(4, "workers");
    let mut refuses = [false; KEYS];
    for refused in refuses.iter_mut() {
        *refused = tape.one_in(4, "an instance's make refuses");
    }
    let mut kids = Vec::new();
    for _ in 0..children {
        let asks = 1 + tape.index(6, "a child's asks");
        let script = (0..asks).map(|_| (!tape.one_in(5, "an unkeyed ask")).then(|| tape.index(KEYS, "the instance asked"))).collect();
        let reopens_left = tape.index(3, "a child's slot reopens");
        kids.push(Kid { script, next: 0, open: None, epoch: 0, reopens_left, live: true });
    }
    let opts = Options { alloc: alloc(), hash_seed: tape.next_u64("hash seed"), children, workers, asks: 256, deadline: DEADLINE, code_wait: CODE_WAIT, most_bytes: 1 << 20 };
    let mut relay = relayed(Relay::new(Time(0), opts))?;
    relay.plant = plant;
    let mut sim = Sim { relay, refuses, kids, inflight: Vec::new(), makes: BTreeMap::new(), now: 0 };
    let mut moves = Vec::new();
    for _ in 0..MOST_MOVES {
        sim.moves(tape, &mut moves);
        if moves.is_empty() {
            break;
        }
        let step = moves[tape.index(moves.len(), "the next move")];
        sim.play(step)?;
    }
    if !moves.is_empty() {
        return Err(Broken::Harness(format!("the run did not settle in {MOST_MOVES} moves")));
    }
    for (child, kid) in sim.kids.iter().enumerate() {
        if kid.live {
            if let Some(at) = kid.open {
                return Err(Broken::Oracle(Invariant::Unanswered { child, at }));
            }
        }
    }
    for child in 0..children {
        if sim.kids[child].live {
            sim.kids[child].live = false;
            let now = sim.tick();
            relayed(sim.relay.exited(now, Child(child)))?;
        }
    }
    match sim.relay.next_wait() {
        None => Ok(()),
        Some(_) => Err(Broken::Oracle(Invariant::Survived)),
    }
}

/// The refinement and its four controls: every ask answered once with the serial driver's
/// content, nothing to an ended child, one make a key, and slot reopen across sequential children;
/// each plant caught by its invariant.
#[test]
fn children_asking_overlapping_instances_match_the_serial_driver() {
    controls(Config::cases(256), scenario);
}

fn one(child: usize, key: usize, at: usize) -> Order {
    Order { key: Some(key), child, epoch: 0, at }
}

fn made(order: Order) -> SVec<'static, u8> {
    let mut bytes = SVec::new_in(alloc());
    bytes.extend_from_slice(&bytes_of(order));
    bytes
}

/// The D194 fault, removed: child 0's make is long (never finished here), child 1 asks
/// another instance, and child 1 is answered while child 0's make still runs. Control: with one
/// worker, child 1's make waits for a worker (the pool names that wait) and no answer comes.
#[test]
fn one_childs_long_make_never_holds_anothers_answer() {
    for workers in [2usize, 1] {
        let opts = Options { alloc: alloc(), hash_seed: 7, children: 2, workers, asks: 8, deadline: DEADLINE, code_wait: CODE_WAIT, most_bytes: 1 << 20 };
        let mut relay: Relay<'static, Order, Refusal> = Relay::new(Time(0), opts).require("a relay");
        relay.ask(Time(1), Child(0), Some(key_of(1)), Affinity(0), one(0, 1, 0)).require("child 0 asks");
        relay.ask(Time(2), Child(1), Some(key_of(2)), Affinity(1), one(1, 2, 0)).require("child 1 asks");
        let mut jobs = Vec::new();
        while let Some(job) = relay.job() {
            jobs.push(job);
        }
        match workers {
            2 => {
                assert_eq!(jobs.len(), 2, "each ask was not given a worker");
                let (worker, _, order) = jobs.into_iter().find(|(_, _, order)| order.child == 1).require("child 1's make");
                relay.made(Time(3), worker, made(order)).require("child 1's make lands");
                let got = relay.answer(Child(1), |reply| matches!(reply, Reply::Made(bytes) if bytes == bytes_of(order).as_slice())).require("an answer");
                assert_eq!(got, Some(true), "child 1 was not answered while child 0's make runs");
                assert!(relay.asking(Child(0)) && !relay.ready(Child(0)), "child 0 was answered with its make still running");
            }
            _ => {
                assert_eq!(jobs.len(), 1, "one worker was given two makes");
                assert!(!relay.ready(Child(1)), "child 1 was answered with no worker to make it");
                assert!(matches!(relay.next_wait(), Some((Wait::Pool(PoolWait::Build { .. }) | Wait::Code { .. }, _))), "{:?}", relay.next_wait());
            }
        }
    }
}

#[test]
fn pool_deadline_wins_a_tie_with_the_code_wait() {
    let deadline = Time(11);
    let opts = Options { alloc: alloc(), hash_seed: 3, children: 1, workers: 1, asks: 4, deadline, code_wait: 10, most_bytes: 1 << 20 };
    let mut relay: Relay<'static, Order, Refusal> = Relay::new(Time(0), opts).require("a relay");
    relay.ask(Time(1), Child(0), Some(key_of(4)), Affinity(0), one(0, 4, 0)).require("child 0 asks");
    let waiting = PoolWait::Build { key: key_of(4), worker: Worker(0) };
    assert_eq!(relay.next_wait(), Some((Wait::Pool(waiting), deadline)));
    assert_eq!(relay.tick(deadline), Err(RelayError::Pool(PoolError::Deadline { waiting, deadline })));
    assert!(!relay.ready(Child(0)));
}

/// The code wait: an ask whose code does not come by its deadline is answered `Late` naming the
/// key and how long it waited, its child is withdrawn (the make's later landing answers no one,
/// and is no error), and the driver's end of it is taken once. Control: one tick before the
/// deadline, no answer.
#[test]
fn a_late_ask_is_answered_late_and_withdrawn() {
    let opts = Options { alloc: alloc(), hash_seed: 3, children: 1, workers: 1, asks: 4, deadline: DEADLINE, code_wait: 10, most_bytes: 1 << 20 };
    let mut relay: Relay<'static, Order, Refusal> = Relay::new(Time(0), opts).require("a relay");
    relay.ask(Time(1), Child(0), Some(key_of(4)), Affinity(0), one(0, 4, 0)).require("child 0 asks");
    assert_eq!(relay.next_wait(), Some((Wait::Code { child: Child(0), key: key_of(4) }, Time(11))));
    let (worker, _, order) = relay.job().require("the make");
    relay.tick(Time(10)).require("a tick");
    assert!(!relay.ready(Child(0)), "answered before its deadline");
    relay.tick(Time(11)).require("a tick");
    let late = relay.answer(Child(0), |reply| match reply {
        Reply::Late { key, waited } => Some((key, waited)),
        Reply::Made(_) | Reply::Refused(_) => None,
    });
    assert_eq!(late, Ok(Some(Some((key_of(4), 10)))));
    relay.made(Time(12), worker, made(order)).require("the late make lands on no one");
    assert!(!relay.ready(Child(0)), "a withdrawn child was answered");
    relay.exited(Time(13), Child(0)).require("the driver ends it");
    assert_eq!(relay.exited(Time(14), Child(0)), Err(RelayError::ExitedChild(Child(0))));
    assert_eq!(relay.next_wait(), None);
}

#[test]
fn private_jobs_cannot_alias_keyed_asks() {
    let opts = Options { alloc: alloc(), hash_seed: 7, children: 2, workers: 1, asks: 2, deadline: DEADLINE, code_wait: CODE_WAIT, most_bytes: 1024 };
    let mut relay: Relay<'static, Order, Refusal> = Relay::new(Time(0), opts).checked_value();
    let private = Order { key: None, child: 0, epoch: 0, at: 0 };
    relay.ask(Time(1), Child(0), None, Affinity(0), private).checked_value();
    let (worker, key, order) = relay.job().checked_value();
    for now in [2, 4, 5] {
        assert_eq!(
            relay.ask(Time(now), Child(1), Some(key), Affinity(1), one(1, 1, 0)),
            Err(RelayError::PrivateKey(key)),
        );
        assert!(!relay.asking(Child(1)));
        if now == 2 {
            relay.made(Time(3), worker, made(order)).checked_value();
        } else if now == 4 {
            assert_eq!(relay.answer(Child(0), |r| matches!(r, Reply::Made(_))), Ok(Some(true)));
        }
    }
    assert_eq!(relay.held, 0);
    relay.ask(Time(6), Child(1), Some(key_of(1)), Affinity(1), one(1, 1, 0)).checked_value();
    assert_eq!(relay.job().checked_value().1, key_of(1));

    // In reverse order an existing public job can occupy the next private ordinal.
    let mut relay: Relay<'static, Order, Refusal> = Relay::new(Time(0), opts).checked_value();
    let reserved = CodeKey(ContentId::of(UNKEYED, &1u64.to_le_bytes()));
    relay.ask(Time(1), Child(1), Some(reserved), Affinity(1), one(1, 1, 0)).checked_value();
    assert_eq!(relay.ask(Time(2), Child(0), None, Affinity(0), private), Err(RelayError::PrivateKey(reserved)));
    assert!(!relay.asking(Child(0)));
}

#[test]
fn retained_capacity_counts_against_the_byte_limit() {
    let opts = Options { alloc: alloc(), hash_seed: 7, children: 1, workers: 1, asks: 1, deadline: DEADLINE, code_wait: CODE_WAIT, most_bytes: 16 };
    let mut relay: Relay<'static, Order, Refusal> = Relay::new(Time(0), opts).checked_value();
    relay.ask(Time(1), Child(0), Some(key_of(1)), Affinity(0), one(0, 1, 0)).checked_value();
    let (worker, key, _) = relay.job().checked_value();
    let entry = SVec::with_capacity_in(64, alloc());
    let bytes = entry.capacity();
    assert_eq!(relay.made(Time(2), worker, entry), Err(RelayError::Full { key, bytes, most: 16 }));
    relay.refused(Time(3), worker, Refusal(1)).checked_value();
    assert_eq!(relay.answer(Child(0), |r| matches!(r, Reply::Refused(Refusal(1)))), Ok(Some(true)));
}

#[test]
fn refused_ask_allocations_leave_no_receipt_or_job() -> Result<(), RelayError> {
    let mut points = 0;
    for offset in 0..64 {
        let fail = blaze_own::testing::FailAt::never(alloc());
        let erased = blaze_own::Erased::new(&fail);
        let opts = Options { alloc: erased.shared(), hash_seed: 7, children: 1, workers: 1, asks: 1, deadline: DEADLINE, code_wait: CODE_WAIT, most_bytes: 16 };
        let mut relay: Relay<'_, (), ()> = Relay::new(Time(0), opts)?;
        let child = Child(0);
        let key = key_of(1);
        fail.fail_at(fail.seen() + offset);
        let result = relay.ask(Time(1), child, Some(key), Affinity(0), ());
        fail.fail_at(usize::MAX);
        if result.is_ok() {
            assert!(points > 0);
            return Ok(());
        }
        assert!(matches!(result, Err(RelayError::Pool(PoolError::Allocation { .. } | PoolError::Index(_)))));
        points += 1;
        assert!(relay.due.is_empty() && relay.orders.is_empty() && !relay.asking(child));
        assert!(relay.pool.waiting.is_empty() && relay.pool.outstanding.is_empty());
        assert!(relay.pool.find(key).is_none() && relay.pool.rows.is_empty());
        assert!(relay.job().is_none());
        relay.ask(Time(2), child, Some(key), Affinity(0), ())?;
        let (worker, claimed, ()) = relay.job().require("retry");
        assert_eq!(claimed, key);
        relay.refused(Time(3), worker, ())?;
        assert_eq!(relay.answer(child, |r| matches!(r, Reply::Refused(_)))?, Some(true));
        relay.exited(Time(4), child)?;
        assert_eq!(relay.next_wait(), None);
    }
    panic!("first demand did not reach a successful allocation schedule");
}

#[test]
fn refused_entry_allocation_keeps_worker_and_waiters() -> Result<(), RelayError> {
    for offset in [0, 1] {
        let fail = blaze_own::testing::FailAt::never(alloc());
        let erased = blaze_own::Erased::new(&fail);
        let opts = Options { alloc: erased.shared(), hash_seed: 7, children: 2, workers: 1, asks: 2, deadline: DEADLINE, code_wait: CODE_WAIT, most_bytes: 16 };
        let mut relay: Relay<'_, (), ()> = Relay::new(Time(0), opts)?;
        for child in [Child(0), Child(1)] {
            relay.ask(Time(1), child, Some(key_of(1)), Affinity(0), ())?;
        }
        let (worker, _, ()) = relay.job().require("shared job");
        fail.fail_at(fail.seen() + offset);
        let result = relay.made(Time(2), worker, SVec::with_capacity_in(8, alloc()));
        assert!(matches!(result, Err(RelayError::Pool(PoolError::Allocation { .. }))));
        assert!(relay.entries.is_empty() && relay.kept_order.is_empty());
        assert_eq!(relay.held, 0);
        relay.exited(Time(3), Child(0))?;
        relay.refused(Time(4), worker, ())?;
        assert!(!relay.ready(Child(0)));
        assert_eq!(relay.answer(Child(1), |r| matches!(r, Reply::Refused(_)))?, Some(true));
        relay.exited(Time(5), Child(1))?;
        assert_eq!(relay.next_wait(), None);
    }
    Ok(())
}

#[test]
fn failed_admission_keeps_idle_answers_and_worker_ownership() -> Result<(), RelayError> {
    let opts = Options { alloc: alloc(), hash_seed: 7, children: 2, workers: 1, asks: 4, deadline: DEADLINE, code_wait: CODE_WAIT, most_bytes: 16 };
    let mut relay: Relay<'static, Order, Refusal> = Relay::new(Time(0), opts)?;
    for (child, key) in [(0, 1), (1, 2)] {
        relay.ask(Time(1), Child(child), Some(key_of(key)), Affinity(0), one(child, key, 0))?;
        let (worker, _, _) = relay.job().require("make");
        relay.made(Time(1), worker, SVec::with_capacity_in(8, alloc()))?;
    }
    // Only the second entry is pinned. Evicting the first cannot free enough.
    assert_eq!(relay.answer(Child(0), |_| ())?, Some(()));
    relay.ask(Time(2), Child(0), Some(key_of(3)), Affinity(0), one(0, 3, 1))?;
    let (worker, key, _) = relay.job().require("third make");
    assert_eq!(relay.made(Time(3), worker, SVec::with_capacity_in(16, alloc())), Err(RelayError::Full { key, bytes: 16, most: 16 }));
    assert_eq!(relay.held, 16);
    relay.refused(Time(4), worker, Refusal(3))?;
    assert_eq!(relay.answer(Child(0), |r| matches!(r, Reply::Refused(Refusal(3))))?, Some(true));
    relay.ask(Time(5), Child(0), Some(key_of(1)), Affinity(0), one(0, 1, 2))?;
    assert!(relay.job().is_none());
    for child in [Child(0), Child(1)] {
        assert_eq!(relay.answer(child, |r| matches!(r, Reply::Made(_)))?, Some(true));
        relay.exited(Time(6), child)?;
    }
    assert_eq!(relay.next_wait(), None);
    Ok(())
}

#[test]
fn idle_entries_evict_fifo_under_most_bytes_and_reask_cleanly() {
    let a = alloc();
    let payload = |tag: u8, n: usize| {
        let mut v = SVec::with_capacity_in(n, a);
        v.resize(n, tag);
        v
    };
    let opts = Options { alloc: a, hash_seed: 11, children: 2, workers: 1, asks: 8, deadline: DEADLINE, code_wait: 100, most_bytes: 16 };
    let mut relay: Relay<'static, Order, Refusal> = Relay::new(Time(0), opts).require("a relay");

    // 1. Key 1 (10 bytes) is made and taken by child 0 -> idle in cache (held = 10).
    relay.ask(Time(1), Child(0), Some(key_of(1)), Affinity(0), one(0, 1, 0)).require("ask 1");
    let (w, _, _) = relay.job().require("job 1");
    relay.made(Time(2), w, payload(1, 10)).require("made 1");
    let got1 = relay.answer(Child(0), |r| matches!(r, Reply::Made(b) if b.len() == 10 && b[0] == 1));
    assert_eq!(got1, Ok(Some(true)));

    // 2. Key 2 (10 bytes) exceeds 16-byte cap -> evicts idle key 1 (held becomes 10), succeeds.
    relay.ask(Time(3), Child(0), Some(key_of(2)), Affinity(0), one(0, 2, 0)).require("ask 2");
    let (w, _, _) = relay.job().require("job 2");
    relay.made(Time(4), w, payload(2, 10)).require("made 2 after evicting key 1");
    let got2 = relay.answer(Child(0), |r| matches!(r, Reply::Made(b) if b.len() == 10 && b[0] == 2));
    assert_eq!(got2, Ok(Some(true)));

    // 3. Re-asking evicted key 1 schedules a fresh make cleanly (evicting idle key 2).
    relay.ask(Time(5), Child(0), Some(key_of(1)), Affinity(0), one(0, 1, 1)).require("re-ask 1");
    let (w, k, _) = relay.job().require("re-job 1");
    assert_eq!(k, key_of(1));
    relay.made(Time(6), w, payload(9, 10)).require("re-made 1 after evicting key 2");
    // Child(0) exiting after key 2 was evicted from its slots must not panic.
    relay.exited(Time(7), Child(0)).require("child 0 exits cleanly with evicted slot");
    // Now Child(1) asks for key 3 (10 bytes), which evicts idle key 1, and leaves it pinned
    // while another relay tests `RelayError::Full` on pinned entries.
    relay.ask(Time(8), Child(1), Some(key_of(3)), Affinity(1), one(1, 3, 0)).require("ask 3");
    let (w, _, _) = relay.job().require("job 3");
    relay.made(Time(9), w, payload(3, 10)).require("made 3 after evicting key 1");
    relay.exited(Time(10), Child(1)).require("child 1 exits cleanly");

    let mut relay2: Relay<'static, Order, Refusal> = Relay::new(Time(0), opts).require("relay 2");
    relay2.ask(Time(1), Child(0), Some(key_of(1)), Affinity(0), one(0, 1, 0)).require("ask 1");
    let (w, _, _) = relay2.job().require("job 1");
    relay2.made(Time(2), w, payload(1, 10)).require("made 1");
    // Leave key 1 untaken (pinned by Child(0)) while Child(1) asks for key 2 (10 bytes) -> Full!
    relay2.ask(Time(3), Child(1), Some(key_of(2)), Affinity(1), one(1, 2, 0)).require("ask 2");
    let (w, _, _) = relay2.job().require("job 2");
    assert!(matches!(relay2.made(Time(4), w, payload(2, 10)), Err(RelayError::Full { .. })), "pinned entry must not be evicted");
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum SlotPhase {
    Idle,
    Live,
    Late,
}

struct ChurnSlot {
    phase: SlotPhase,
    epoch: usize,
    script: Vec<Option<usize>>,
    next: usize,
    open: Option<(usize, u64)>,
}

/// Multi-seed `blaze-sim` DST modeling `MultiSuitePool` + `BinServer`'s bounded slot pool
/// (`1..=64` concurrent slots serving unbounded sequential child incarnations):
/// interleaves concurrent spawns/reopens, keyed & unkeyed asks, in-flight worker completions,
/// early child exits while makes are in flight, immediate slot reuse while the previous
/// incarnation's make is still in flight, clock ticks causing `Late` timeouts, and late worker
/// completions arriving after exit/reuse.
fn churn_scenario(tape: &Tape, plant: Plant) -> Result<(), Broken<Invariant>> {
    const CHURN_KEYS: usize = 12;
    let slots_count = 1 + tape.index(64, "child slots");
    let workers = 1 + tape.index(8, "workers");
    let code_wait = tape.range(3..24, "code wait");
    let total_spawns = 8 + tape.index(72, "total spawns");
    let mut refuses = [false; CHURN_KEYS];
    for r in refuses.iter_mut() {
        *r = tape.one_in(5, "churn key refuses");
    }

    let opts = Options {
        alloc: alloc(),
        hash_seed: tape.next_u64("churn hash seed"),
        children: slots_count,
        workers,
        asks: 4096,
        deadline: DEADLINE,
        code_wait,
        most_bytes: 1 << 20,
    };
    let mut relay: Relay<'static, Order, Refusal> = relayed(Relay::new(Time(0), opts))?;
    relay.plant = plant;
    // Match `MultiSuiteDriver::start`: every slot starts closed (`End::Exited`) until opened.
    for s in 0..slots_count {
        relayed(relay.exited(Time(0), Child(s)))?;
    }

    let mut slots: Vec<ChurnSlot> = (0..slots_count)
        .map(|_| ChurnSlot { phase: SlotPhase::Idle, epoch: 0, script: Vec::new(), next: 0, open: None })
        .collect();
    let mut inflight: Vec<(Worker, CodeKey, Order)> = Vec::new();
    let mut makes: BTreeMap<usize, usize> = BTreeMap::new();
    let mut now: u64 = 1;
    let mut spawns_left = total_spawns;

    let drain_jobs = |relay: &mut Relay<'static, Order, Refusal>,
                      inflight: &mut Vec<(Worker, CodeKey, Order)>,
                      makes: &mut BTreeMap<usize, usize>|
     -> Result<(), Broken<Invariant>> {
        while let Some((worker, key, order)) = relay.job() {
            if inflight.iter().any(|(w, ..)| *w == worker) {
                return Err(Broken::Oracle(Invariant::WorkerTwice { worker: worker.0 }));
            }
            if let Some(i) = order.key {
                let count = makes.entry(i).or_insert(0);
                *count += 1;
                if *count > 1 {
                    return Err(Broken::Oracle(Invariant::TwoMakes { key: i }));
                }
            }
            inflight.push((worker, key, order));
        }
        Ok(())
    };

    // Sync any slot whose open ask expired in the relay (`expire(now)` runs inside `reopen`,
    // `ask`, `made`, `refused`, and `tick`). Note: if `made`/`refused` already answered an ask
    // on this turn before `expire`, `relay.ready` is true and its answer is `Made`/`Refused`,
    // not `Late`, so we only mark `SlotPhase::Late` once `Late` is observed or `due <= now`
    // while not answered.
    let sync_late = |relay: &Relay<'static, Order, Refusal>, slots: &mut [ChurnSlot], now: u64| {
        for (idx, slot) in slots.iter_mut().enumerate() {
            if let Some((_, due)) = slot.open {
                if slot.phase == SlotPhase::Live && due <= now && !relay.asking(Child(idx)) {
                    slot.phase = SlotPhase::Late;
                }
            }
        }
    };

    for _ in 0..MOST_MOVES {
        let mut live_slots: Vec<usize> = Vec::new();
        let mut idle_slots: Vec<usize> = Vec::new();
        let mut askable: Vec<usize> = Vec::new();
        let mut ready_slots: Vec<usize> = Vec::new();
        for (idx, slot) in slots.iter().enumerate() {
            match slot.phase {
                SlotPhase::Idle => idle_slots.push(idx),
                SlotPhase::Live => {
                    live_slots.push(idx);
                    if slot.open.is_none() && slot.next < slot.script.len() {
                        askable.push(idx);
                    }
                    if relay.ready(Child(idx)) {
                        ready_slots.push(idx);
                    }
                }
                SlotPhase::Late => {
                    live_slots.push(idx);
                    if relay.ready(Child(idx)) {
                        ready_slots.push(idx);
                    }
                }
            }
        }
        if spawns_left == 0 && live_slots.is_empty() && inflight.is_empty() {
            break;
        }

        // Build bounded action classes available in this state.
        let mut kinds: Vec<u8> = Vec::new();
        if spawns_left > 0 && !idle_slots.is_empty() {
            kinds.push(0); // reopen an idle slot with a new incarnation
        }
        if !askable.is_empty() {
            kinds.push(1); // live child asks next item
        }
        if !inflight.is_empty() {
            kinds.push(2); // worker finishes an in-flight make
        }
        if !ready_slots.is_empty() {
            kinds.push(3); // child takes ready answer
        }
        if !live_slots.is_empty() {
            kinds.push(4); // child exits (cleanly, early while asking, or after Late)
        }
        if !live_slots.is_empty() && tape.one_in(4, "advance clock tick") {
            kinds.push(5); // advance clock (may trigger Late expiry)
        }
        if kinds.is_empty() {
            break;
        }

        let kind = kinds[tape.index(kinds.len(), "churn move kind")];
        match kind {
            0 => {
                let s = idle_slots[tape.index(idle_slots.len(), "reopen slot")];
                spawns_left -= 1;
                let asks = tape.index(5, "incarnation asks");
                let script: Vec<Option<usize>> = (0..asks)
                    .map(|_| (!tape.one_in(4, "unkeyed churn ask")).then(|| tape.index(CHURN_KEYS, "churn key")))
                    .collect();
                let had_inflight_for_slot = inflight.iter().any(|(_, _, o)| o.child == s);
                if had_inflight_for_slot {
                    tape.reached("slot_reused_while_make_inflight");
                }
                let slot = &mut slots[s];
                slot.epoch += 1;
                slot.phase = SlotPhase::Live;
                slot.script = script;
                slot.next = 0;
                slot.open = None;
                now += 1;
                relayed(relay.reopen(Time(now), Child(s)))?;
                sync_late(&relay, &mut slots, now);
            }
            1 => {
                let s = askable[tape.index(askable.len(), "ask slot")];
                now += 1;
                let slot = &mut slots[s];
                let at = slot.next;
                slot.next += 1;
                let epoch = slot.epoch;
                let key = slot.script[at];
                slot.open = Some((at, now.saturating_add(code_wait)));
                relayed(relay.ask(
                    Time(now),
                    Child(s),
                    key.map(key_of),
                    Affinity(u32::try_from(s).unwrap_or(0)),
                    Order { key, child: s, epoch, at },
                ))?;
                sync_late(&relay, &mut slots, now);
            }
            2 => {
                let j = tape.index(inflight.len(), "finish job");
                let (worker, _, order) = inflight.swap_remove(j);
                now += 1;
                match order.key {
                    Some(i) if refuses[i] => relayed(relay.refused(Time(now), worker, Refusal(i)))?,
                    Some(_) | None => {
                        let mut bytes = SVec::new_in(alloc());
                        bytes.extend_from_slice(&bytes_of(order));
                        relayed(relay.made(Time(now), worker, bytes))?;
                    }
                }
                sync_late(&relay, &mut slots, now);
            }
            3 => {
                let s = ready_slots[tape.index(ready_slots.len(), "take slot")];
                let seen = relayed(relay.answer(Child(s), |reply| match reply {
                    Reply::Made(bytes) => Seen::Made(bytes.to_vec()),
                    Reply::Refused(Refusal(i)) => Seen::Refused(*i),
                    Reply::Late { .. } => Seen::Late,
                }))?
                .ok_or_else(|| Broken::Harness(format!("ready slot {s} had no answer")))?;
                let slot = &mut slots[s];
                let Some((at, due)) = slot.open.take() else {
                    return Err(Broken::Oracle(Invariant::Unasked { child: s }));
                };
                match seen {
                    Seen::Late => {
                        if now < due {
                            return Err(Broken::Oracle(Invariant::Wrong { child: s, at }));
                        }
                        slot.phase = SlotPhase::Late;
                        tape.reached("late_answer_observed");
                    }
                    Seen::Made(_) | Seen::Refused(_) => {
                        let key = slot.script[at];
                        let expected = match key {
                            Some(i) if refuses[i] => Seen::Refused(i),
                            Some(_) | None => Seen::Made(bytes_of(Order { key, child: s, epoch: slot.epoch, at })),
                        };
                        if seen != expected {
                            return Err(Broken::Oracle(Invariant::Wrong { child: s, at }));
                        }
                    }
                }
            }
            4 => {
                let s = live_slots[tape.index(live_slots.len(), "exit slot")];
                let was_late = slots[s].phase == SlotPhase::Late;
                slots[s].phase = SlotPhase::Idle;
                slots[s].open = None;
                now += 1;
                relayed(relay.exited(Time(now), Child(s)))?;
                if was_late {
                    tape.reached("exited_after_late");
                }
            }
            _ => {
                let jump = tape.range(1..code_wait + 2, "tick jump");
                now += jump;
                relayed(relay.tick(Time(now)))?;
                sync_late(&relay, &mut slots, now);
            }
        }
        drain_jobs(&mut relay, &mut inflight, &mut makes)?;
    }

    // Drain any remaining live slots and in-flight worker makes cleanly.
    while let Some((worker, _, order)) = inflight.pop() {
        now += 1;
        match order.key {
            Some(i) if refuses[i] => relayed(relay.refused(Time(now), worker, Refusal(i)))?,
            Some(_) | None => {
                let mut bytes = SVec::new_in(alloc());
                bytes.extend_from_slice(&bytes_of(order));
                relayed(relay.made(Time(now), worker, bytes))?;
            }
        }
        drain_jobs(&mut relay, &mut inflight, &mut makes)?;
    }
    for (s, slot) in slots.iter_mut().enumerate() {
        if slot.phase != SlotPhase::Idle {
            // Any live non-late slot with an open ask MUST now be ready (no dropped wake).
            if let (SlotPhase::Live, Some((at, due))) = (slot.phase, slot.open) {
                if due > now {
                    if !relay.ready(Child(s)) {
                        return Err(Broken::Oracle(Invariant::Unanswered { child: s, at }));
                    }
                    let seen = relayed(relay.answer(Child(s), |reply| match reply {
                        Reply::Made(bytes) => Seen::Made(bytes.to_vec()),
                        Reply::Refused(Refusal(i)) => Seen::Refused(*i),
                        Reply::Late { .. } => Seen::Late,
                    }))?
                    .ok_or_else(|| Broken::Harness(format!("slot {s} ready at drain with no answer")))?;
                    if seen != Seen::Late {
                        let key = slot.script[at];
                        let expected = match key {
                            Some(i) if refuses[i] => Seen::Refused(i),
                            Some(_) | None => Seen::Made(bytes_of(Order { key, child: s, epoch: slot.epoch, at })),
                        };
                        if seen != expected {
                            return Err(Broken::Oracle(Invariant::Wrong { child: s, at }));
                        }
                    }
                }
            }
            slot.phase = SlotPhase::Idle;
            slot.open = None;
            now += 1;
            relayed(relay.exited(Time(now), Child(s)))?;
        }
    }
    // Zero leaked child slots or dangling waits once all incarnations exit and workers drain.
    match relay.next_wait() {
        None => Ok(()),
        Some(_) => Err(Broken::Oracle(Invariant::Survived)),
    }
}

/// The invariant: up to 64 bounded child slots reused across sequential & concurrent incarnations
/// with interleaved in-flight makes, early exits, and `Late` timeouts never fail with
/// `ExitedChild`, never leak slots, and deliver every live child's exact serial answer.
#[test]
fn reused_child_slots_up_to_64_handle_concurrent_spawns_late_answers_and_churn() {
    let cfg = Config::cases(256).must_reach(&[
        "slot_reused_while_make_inflight",
        "late_answer_observed",
        "exited_after_late",
    ]);
    blaze_sim::check(cfg, |tape| churn_scenario(tape, Plant::None));
}

#[test]
fn the_oracle_catches_missing_reopen_on_slot_reuse() {
    let verdict = blaze_sim::search(Config::cases(32), |tape| churn_scenario(tape, Plant::NoReopen));
    assert!(
        matches!(
            verdict,
            blaze_sim::Verdict::Failed(ref failed)
                if failed.failure.origin == blaze_sim::Origin::Oracle
                    && failed.failure.text.contains("ended and was told again")
        ),
        "planted Plant::NoReopen must reproduce RelayError::ExitedChild (child N ended and was told again); got {verdict:?}"
    );
}

#[test]
fn reopen_and_exit_protocol_violations_still_fail_loudly() {
    let opts = Options {
        alloc: alloc(),
        hash_seed: 42,
        children: 2,
        workers: 1,
        asks: 512,
        deadline: DEADLINE,
        code_wait: 10,
        most_bytes: 1 << 20,
    };
    let mut relay: Relay<'static, Order, Refusal> = Relay::new(Time(0), opts).require("relay");

    // Reopening a live child fails loudly.
    assert_eq!(relay.reopen(Time(1), Child(0)), Err(RelayError::ChildAlreadyLive(Child(0))));
    // Out-of-bounds child fails loudly.
    assert_eq!(relay.reopen(Time(1), Child(2)), Err(RelayError::UnknownChild(Child(2))));

    // Reopening a timed-out (`End::Late`) child before the driver calls `exited` fails loudly.
    relay.ask(Time(2), Child(0), Some(key_of(1)), Affinity(0), one(0, 1, 0)).require("ask");
    let (w, _, order) = relay.job().require("job");
    relay.tick(Time(12)).require("expire to Late");
    assert_eq!(relay.reopen(Time(13), Child(0)), Err(RelayError::ChildAlreadyLive(Child(0))));
    // Driver exits the Late child -> double exit STILL fails loudly, ask after exit STILL fails loudly.
    relay.exited(Time(14), Child(0)).require("exit after Late");
    assert_eq!(relay.exited(Time(15), Child(0)), Err(RelayError::ExitedChild(Child(0))));
    assert_eq!(
        relay.ask(Time(16), Child(0), Some(key_of(2)), Affinity(0), one(0, 2, 0)),
        Err(RelayError::ExitedChild(Child(0))),
    );

    // Reopening Child(0) while the earlier make is STILL in flight, then landing that make,
    // must settle the cache cleanly without publishing to the idle reopened child.
    relay.reopen(Time(17), Child(0)).require("reopen after exit");
    relay.made(Time(18), w, made(order)).require("late make lands cleanly");
    assert!(!relay.ready(Child(0)), "reopened child must not receive prior incarnation's answer");

    // 128 sequential incarnations on Child(0) asking alternating keyed & unkeyed keys succeed cleanly.
    let mut t = 19u64;
    for epoch in 1..=128usize {
        let key = (epoch % 3 != 0).then_some(key_of(epoch % KEYS));
        let ord = Order { key: (epoch % 3 != 0).then_some(epoch % KEYS), child: 0, epoch, at: 0 };
        t += 1;
        relay.ask(Time(t), Child(0), key, Affinity(0), ord).require("ask in epoch");
        if let Some((worker, _, job_ord)) = relay.job() {
            t += 1;
            relay.made(Time(t), worker, made(job_ord)).require("made in epoch");
        }
        let got = relay
            .answer(Child(0), |r| match r {
                Reply::Made(b) => Some(b.to_vec()),
                Reply::Refused(_) | Reply::Late { .. } => None,
            })
            .require("answer in epoch");
        assert_eq!(got, Some(Some(bytes_of(ord))));
        t += 1;
        relay.exited(Time(t), Child(0)).require("exit epoch");
        if epoch < 128 {
            t += 1;
            relay.reopen(Time(t), Child(0)).require("reopen next epoch");
        }
    }
    t += 1;
    relay.exited(Time(t), Child(1)).require("exit unused child 1");
    assert_eq!(relay.next_wait(), None);
}
