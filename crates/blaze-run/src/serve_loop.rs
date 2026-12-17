//! [`ServeLoop`]: how `blaze test` serves its test processes, as one event-driven machine
//! (docs/plan/design/test-serving.md, piece 2).
//!
//! Each test runs in its own process (a child). At a function's first call a child asks the
//! parent for its code; the ask goes to a code worker, which walks the records and makes the
//! entry (piece 3: nothing that scales with the program runs on the command thread), and the
//! entry goes back to the child. The machine decides, per event, what the driver does: hand an
//! ask to an idle worker, write an answer, kill a child past its deadline, reap one that exited,
//! and when the run is over. It holds no clock: every event comes with the driver's `now`, and
//! the one time value it gives back is [`ServeLoop::next_wake`], the earliest live child's
//! deadline, which the driver passes to its one wait over every child's descriptors and the
//! workers' done channel. No round, no tick: the driver wakes for an event or for that deadline,
//! and a wake at the deadline always kills a child (the regression guard for the 1 ms tick the
//! old loop ran, 62.9M iterations on one CI run).
//!
//! States: the loop is [`State::Serving`] while children may start, [`State::Closed`] once
//! the driver says none will ([`Event::NoMore`]) or the command stops ([`Event::Stop`]), and
//! [`State::Ended`] once it is closed, every child has ended and no worker holds an ask
//! ([`Effect::Ended`], said once). A child is [`ChildState::Serving`] from its start,
//! [`ChildState::Closed`] once killed (dead to the loop: it gets nothing more), and
//! [`ChildState::Ended`] once its exit is reaped.
//!
//! Invariants (each with a planted bug in serve_loop_tests.rs that must be caught):
//! - every ask of a child that lives to the end is answered exactly once, in the child's order;
//! - no answer is written to a child that was killed or exited: an entry made for one is given
//!   back as [`Effect::Dropped`] (by design, said, rule 3);
//! - the run ends: every child ends by exit, by its deadline, or by the command's stop;
//! - a wake at [`ServeLoop::next_wake`] always has something to do;
//! - [`ServeLoop::steps`] stays at most [`STEPS_PER_EVENT`] times the events and effects;
//! - a worker holds at most one ask, and no ask waits while a worker is idle.

#![blaze::sans_io]

use core::fmt;

use blaze_own::blaze_int::{Cast, idx};
use blaze_own::planted::{NoPlant, Planted, Plants};
use blaze_own::{Alloc, cap::VecDeque};

use crate::guarded::{Guard, GuardedVec, guard};
use crate::Nanos;

/// A child, by its place in the order the driver started them: dense from zero.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct ChildId(pub u32);

/// A code worker, dense from zero below the count the loop was made with.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct WorkerId(pub u32);

/// An ask's place in its child's order: the child's first ask is 0.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Seq(pub u64);

/// What the driver's asks and answers are: opaque to the loop, moved through it.
pub trait Handles {
    /// What a worker is handed: one child's ask (its frame, decoded by the driver).
    type Ask;
    /// What a worker gives back for it: the entry or its refusal.
    type Answer;
}

/// What happened, as the driver saw it. Every event comes with the driver's `now`
/// ([`ServeLoop::step`]).
pub enum Event<H: Handles> {
    /// Child `child` (the next id) started; it is killed at `deadline` unless it ends first.
    Started { child: ChildId, deadline: Nanos },
    /// Child `child` asked.
    Asked { child: ChildId, ask: H::Ask },
    /// Worker `worker` finished the ask it held.
    Made { worker: WorkerId, answer: H::Answer },
    /// Child `child` exited (its own end, a crash, or after a kill). The driver reads a
    /// child's descriptors to their end before it says so: no ask of it comes after.
    Exited { child: ChildId },
    /// The clock reached [`ServeLoop::next_wake`]; nothing else happened.
    Woke,
    /// No child will start after this one: the run ends once the started ones have.
    NoMore,
    /// The command stops: every live child is killed and none starts.
    Stop,
}

/// Why a child is killed.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum KillWhy {
    /// Its deadline passed.
    Deadline { deadline: Nanos },
    /// The command stopped.
    Stopped,
}

/// What the driver is to do, in order.
pub enum Effect<H: Handles> {
    /// Hand `ask` (child `child`'s ask `seq`) to `worker`, which holds nothing else.
    Give { worker: WorkerId, child: ChildId, seq: Seq, ask: H::Ask },
    /// Write `answer` to child `child`: the answer to its ask `seq`.
    Answer { child: ChildId, seq: Seq, answer: H::Answer },
    /// `answer` was made for child `child`'s ask `seq`, and the child was killed or exited
    /// meanwhile: dropped by design, said here.
    Dropped { child: ChildId, seq: Seq, answer: H::Answer },
    /// Kill child `child`.
    Kill { child: ChildId, why: KillWhy },
    /// Reap child `child`, which exited; `unanswered` of its asks were never answered (it
    /// ended before they were made, or asked after it was killed). Those a worker still holds
    /// are among them, and come back as [`Effect::Dropped`] when made.
    Reap { child: ChildId, unanswered: u32 },
    /// The run is over: closed, every child ended, no worker holding an ask. Said once.
    Ended,
}

/// The loop's state.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum State {
    Serving,
    Closed,
    Ended,
}

/// A child's state.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ChildState {
    Serving,
    Closed,
    Ended,
}

/// The most [`ServeLoop::steps`] per event handed in and effect given out: the bound the
/// simulation holds the loop to (each queue entry is pushed once by an event and popped once).
pub const STEPS_PER_EVENT: u64 = 4;

/// Why an event was refused. Each names the event's subject.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ServeError {
    /// The loop was made with no workers: no ask could ever be answered.
    NoWorkers,
    /// A table of the loop (`what`) could not grow in its allocator.
    Full { what: &'static str },
    /// `now` is before the last event's time.
    ClockBack { now: Nanos, last: Nanos },
    /// A child started out of order: `child` where `next` was due.
    StartedOutOfOrder { child: ChildId, next: ChildId },
    /// A child started after [`Event::NoMore`] or [`Event::Stop`].
    StartedClosed { child: ChildId },
    /// An event names a child that never started.
    NoChild { child: ChildId },
    /// Child `child` asked after its exit was reaped.
    AskedAfterExit { child: ChildId },
    /// Child `child` exited twice.
    ExitedTwice { child: ChildId },
    /// An event names a worker past the loop's count.
    NoWorker { worker: WorkerId, workers: u32 },
    /// Worker `worker` finished while it held no ask.
    WorkerIdle { worker: WorkerId },
    /// An event came after [`Effect::Ended`].
    AfterEnd,
    /// A worker gave back an ask the loop no longer had in its child's order (a bug of the
    /// loop's own: the child's slots and the worker's hold disagree).
    LostSlot { child: ChildId, seq: Seq },
}

impl fmt::Display for ServeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            ServeError::NoWorkers => write!(f, "the serve loop was made with no code workers: no test's ask could be answered (serve_loop.rs `ServeLoop::new`)"),
            ServeError::Full { what } => write!(f, "the serve loop's {what} could not grow in its allocator"),
            ServeError::ClockBack { now, last } => write!(f, "the serve loop was handed time {} ns, before the last event's {} ns", now.0, last.0),
            ServeError::StartedOutOfOrder { child, next } => write!(f, "test child {} started where child {} was due (ids are dense, in start order)", child.0, next.0),
            ServeError::StartedClosed { child } => write!(f, "test child {} started after the serve loop was closed", child.0),
            ServeError::NoChild { child } => write!(f, "an event names test child {}, which never started", child.0),
            ServeError::AskedAfterExit { child } => write!(f, "test child {} asked after its exit was reaped (the driver must read a child's descriptors to their end first)", child.0),
            ServeError::ExitedTwice { child } => write!(f, "test child {} exited twice", child.0),
            ServeError::NoWorker { worker, workers } => write!(f, "an event names code worker {}, past the serve loop's {workers}", worker.0),
            ServeError::WorkerIdle { worker } => write!(f, "code worker {} finished while it held no ask", worker.0),
            ServeError::AfterEnd => write!(f, "an event came after the serve loop's run ended"),
            ServeError::LostSlot { child, seq } => write!(f, "code worker gave back test child {}'s ask {}, which the serve loop no longer holds (serve_loop.rs, a bug)", child.0, seq.0),
        }
    }
}

impl core::error::Error for ServeError {}

/// The bugs a control plants in the loop (serve_loop_tests.rs), each against one invariant.
/// Shipped code takes [`NoPlant`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ServePlant {
    /// The loop as it is.
    None,
    /// [`ServeLoop::made`] writes an answer as soon as it is made, ahead of the child's older
    /// asks (breaks: in the child's order).
    AnswerAsMade,
    /// [`ServeLoop::made`] writes an entry made for a dead child to it instead of dropping it
    /// (breaks: no answer to a dead child).
    AnswerTheDead,
    /// [`ServeLoop::exited`] reaps the child but leaves it serving (breaks: the run ends).
    ExitKeepsServing,
    /// [`ServeLoop::next_wake`] asks for a wake 1 ms on whatever is due, the old tick (breaks:
    /// a wake always has something to do).
    Tick,
    /// [`ServeLoop::step`] visits every child each step, the old sweep (breaks: steps bounded
    /// by the events).
    SweepEveryChild,
    /// [`ServeLoop::dispatch`] hands asks to worker 0 whether or not it is busy (breaks: one
    /// ask a worker).
    GiveBusy,
    /// [`ServeLoop::dispatch`] skips an ask of a child that already has one at a worker, so it
    /// is never answered (breaks: every ask answered).
    SkipSecondAsk,
}

impl Plants for ServePlant {}

/// The old tick the [`ServePlant::Tick`] plant brings back.
const TICK: Nanos = Nanos(1_000_000);

/// One ask in its child's order.
enum Slot<H: Handles> {
    /// Not yet handed to a worker.
    Waiting(H::Ask),
    /// Held by a worker.
    Given,
    /// Made, waiting for the child's older asks.
    Made(H::Answer),
    /// Written ahead of its turn ([`ServePlant::AnswerAsMade`] only).
    Written,
}

struct ChildRow<'a, H: Handles> {
    state: ChildState,
    deadline: Nanos,
    /// The child's asks not yet answered, oldest first; the front's seq is `first`.
    slots: Guard<'a, VecDeque<Slot<H>>>,
    first: u64,
    /// Asks held by workers now.
    given: u32,
    /// Accepted asks minus answers written. A dropped answer still counts at reap.
    unanswered: u32,
}

/// The serving machine. See the module's documentation.
pub struct ServeLoop<'a, H: Handles, P: Planted<ServePlant> = NoPlant> {
    state: State,
    children: GuardedVec<'a, ChildRow<'a, H>>,
    /// Children not yet ended.
    open: u32,
    /// What each worker holds: the child and seq of its ask.
    held: GuardedVec<'a, Option<(ChildId, Seq)>>,
    /// Workers holding nothing, the last freed on top.
    idle: GuardedVec<'a, WorkerId>,
    /// Asks waiting for a worker, oldest first (an entry whose child died is skipped when met).
    waiting: Guard<'a, VecDeque<(ChildId, Seq)>>,
    /// Live children's deadlines, a binary min-heap (an entry whose child left serving is
    /// dropped when it reaches the top).
    deadlines: GuardedVec<'a, (Nanos, ChildId)>,
    last: Nanos,
    steps: u64,
    plant: P,
}

impl<'a, H: Handles> ServeLoop<'a, H, NoPlant> {
    /// A loop over `workers` code workers, its tables in `alloc`.
    pub fn new(workers: u32) -> Result<ServeLoop<'a, H, NoPlant>, ServeError> using alloc: Alloc<'a> {
        ServeLoop::planted(workers, NoPlant)
    }
}

impl<'a, H: Handles, P: Planted<ServePlant>> ServeLoop<'a, H, P> {
    /// [`ServeLoop::new`] with a plant: the controls' constructor.
    pub fn planted(workers: u32, plant: P) -> Result<ServeLoop<'a, H, P>, ServeError> using alloc: Alloc<'a> {
        if workers == 0 {
            return Err(ServeError::NoWorkers);
        }
        let count = idx(workers);
        let mut held = GuardedVec::new();
        held.try_reserve(count).map_err(|_| ServeError::Full { what: "workers' holds" })?;
        let mut idle = GuardedVec::new();
        idle.try_reserve(count).map_err(|_| ServeError::Full { what: "idle workers" })?;
        // Worker 0 on top: the first ask goes to worker 0.
        for at in (0..workers).rev() {
            held.push(None);
            idle.push(WorkerId(at));
        }
        Ok(ServeLoop {
            state: State::Serving,
            children: GuardedVec::new(),
            open: 0,
            held,
            idle,
            waiting: guard(VecDeque::new(), alloc),
            deadlines: GuardedVec::new(),
            last: Nanos(0),
            steps: 0,
            plant,
        })
    }

    pub fn state(&self) -> State {
        self.state
    }

    /// Child `child`'s state, if it started.
    pub fn child(&self, child: ChildId) -> Option<ChildState> {
        self.children.get(idx(child.0)).map(|row| row.state)
    }

    /// The loop's own work so far, in units of one queue entry moved or one event taken.
    pub fn steps(&self) -> u64 {
        self.steps
    }

    /// When the driver must wake if nothing happens first: the earliest live child's
    /// deadline. `None`: nothing is due by time; the driver waits for an event alone (under
    /// the command's own bound, which it names).
    pub fn next_wake(&self) -> Option<Nanos> {
        let due = self.deadlines.first().map(|(at, _)| *at);
        if self.plant.has(ServePlant::Tick) && self.state != State::Ended {
            let tick = self.last.after(TICK);
            return Some(due.map_or(tick, |due| if due < tick { due } else { tick }));
        }
        due
    }

    /// Takes `event` at `now`, pushing what the driver is to do onto `effects` in order.
    pub fn step(&mut self, now: Nanos, event: Event<H>, effects: &mut GuardedVec<'_, Effect<H>>) -> Result<(), ServeError> {
        if self.state == State::Ended {
            return Err(ServeError::AfterEnd);
        }
        if now < self.last {
            return Err(ServeError::ClockBack { now, last: self.last });
        }
        self.last = now;
        self.steps = self.steps.saturating_add(1);
        if self.plant.has(ServePlant::SweepEveryChild) {
            self.steps = self.steps.saturating_add(Cast::<usize, u64>::widen(self.children.len()));
        }
        // An observed exit wins a tie with its own deadline. Other children
        // still expire before we emit the reap, in the usual deadline order.
        let exited = if let Event::Exited { child } = &event { Some(*child) } else { None };
        self.expire(now, exited, effects)?;
        match event {
            Event::Started { child, deadline } => self.started(child, deadline, now, effects)?,
            Event::Asked { child, ask } => self.asked(child, ask)?,
            Event::Made { worker, answer } => self.made(worker, answer, effects)?,
            Event::Exited { child } => self.exited(child, effects)?,
            Event::Woke => {}
            Event::NoMore => {
                if self.state == State::Serving {
                    self.state = State::Closed;
                }
            }
            Event::Stop => self.stop(effects)?,
        }
        self.dispatch(effects)?;
        self.prune();
        if self.state == State::Closed && self.open == 0 && self.idle.len() == self.held.len() {
            push(effects, Effect::Ended)?;
            self.state = State::Ended;
        }
        Ok(())
    }

    fn row(&mut self, child: ChildId) -> Result<&mut ChildRow<'a, H>, ServeError> {
        self.children.get_mut(idx(child.0)).ok_or(ServeError::NoChild { child })
    }

    fn started(&mut self, child: ChildId, deadline: Nanos, now: Nanos, effects: &mut GuardedVec<'_, Effect<H>>) -> Result<(), ServeError> {
        let next = ChildId(u32::try_from(self.children.len()).map_err(|_| ServeError::Full { what: "child ids" })?);
        if child != next {
            return Err(ServeError::StartedOutOfOrder { child, next });
        }
        if self.state != State::Serving {
            return Err(ServeError::StartedClosed { child });
        }
        let alloc = self.children.alloc();
        let open = self.open.checked_add(1).ok_or(ServeError::Full { what: "live children" })?;
        if deadline <= now {
            effects.try_reserve(1).map_err(|_| ServeError::Full { what: "effects" })?;
        } else {
            self.deadlines.try_reserve(1).map_err(|_| ServeError::Full { what: "deadlines" })?;
        }
        let row = ChildRow { state: ChildState::Serving, deadline, slots: guard(VecDeque::new(), alloc), first: 0, given: 0, unanswered: 0 };
        self.children.try_push(row).map_err(|_| ServeError::Full { what: "children" })?;
        self.open = open;
        if deadline <= now {
            return self.kill(child, KillWhy::Deadline { deadline }, effects);
        }
        self.heap_push((deadline, child))
    }

    fn asked(&mut self, child: ChildId, ask: H::Ask) -> Result<(), ServeError> {
        let row = self.children.get_mut(idx(child.0)).ok_or(ServeError::NoChild { child })?;
        if row.state == ChildState::Ended {
            return Err(ServeError::AskedAfterExit { child });
        }
        let unanswered = row.unanswered.checked_add(1).ok_or(ServeError::Full { what: "unanswered asks" })?;
        if row.state == ChildState::Serving {
            // Reserve both queues before publishing either half of an ask.
            let end = row.first.checked_add(u64::from(unanswered)).ok_or(ServeError::Full { what: "ask sequence" })?;
            with alloc = self.waiting.1 {
                self.waiting.0.try_reserve(1).map_err(|_| ServeError::Full { what: "asks waiting for a worker" })?;
                with alloc = row.slots.1 {
                    row.slots.0.try_push_back(Slot::Waiting(ask)).map_err(|_| ServeError::Full { what: "a child's asks" })?;
                }
                self.waiting.0.push_back((child, Seq(end - 1)));
            }
        }
        row.unanswered = unanswered;
        Ok(())
    }

    fn made(&mut self, worker: WorkerId, answer: H::Answer, effects: &mut GuardedVec<'_, Effect<H>>) -> Result<(), ServeError> {
        let workers = u32::try_from(self.held.len()).map_err(|_| ServeError::Full { what: "workers' holds" })?;
        let hold = self.held.get_mut(idx(worker.0)).ok_or(ServeError::NoWorker { worker, workers })?;
        let (child, seq) = (*hold).ok_or(ServeError::WorkerIdle { worker })?;
        // Before releasing the worker, reserve the whole answer prefix this
        // completion unlocks. Only the first outstanding ask scans ahead.
        let row = self.children.get(idx(child.0)).ok_or(ServeError::NoChild { child })?;
        let count = if row.state != ChildState::Serving || seq.0 < row.first || self.plant.has(ServePlant::AnswerAsMade) {
            1
        } else if seq.0 == row.first {
            1 + row.slots.0.iter().skip(1).take_while(|slot| matches!(slot, Slot::Made(_))).count()
        } else {
            0
        };
        effects.try_reserve(count).map_err(|_| ServeError::Full { what: "effects" })?;
        self.idle.try_push(worker).map_err(|_| ServeError::Full { what: "idle workers" })?;
        *hold = None;
        let plant = self.plant;
        let row = self.row(child)?;
        row.given = row.given.saturating_sub(1);
        // A child that left serving, or whose asks died with its exit, gets nothing.
        if row.state != ChildState::Serving || seq.0 < row.first {
            if plant.has(ServePlant::AnswerTheDead) {
                return push(effects, Effect::Answer { child, seq, answer });
            }
            return push(effects, Effect::Dropped { child, seq, answer });
        }
        let offset = seq.0.checked_sub(row.first).ok_or(ServeError::LostSlot { child, seq })?;
        let at = usize::try_from(offset).map_err(|_| ServeError::LostSlot { child, seq })?;
        let slot = row.slots.0.get_mut(at).ok_or(ServeError::LostSlot { child, seq })?;
        if plant.has(ServePlant::AnswerAsMade) {
            *slot = Slot::Written;
            push(effects, Effect::Answer { child, seq, answer })?;
        } else {
            *slot = Slot::Made(answer);
        }
        self.drain(child, effects)
    }

    /// Writes child `child`'s answers that are next in its order.
    fn drain(&mut self, child: ChildId, effects: &mut GuardedVec<'_, Effect<H>>) -> Result<(), ServeError> {
        let mut moved = 0u64;
        let row = self.row(child)?;
        loop {
            match row.slots.0.front() {
                Some(Slot::Made(_)) | Some(Slot::Written) => {}
                Some(Slot::Waiting(_) | Slot::Given) | None => break,
            }
            let seq = Seq(row.first);
            let Some(slot) = row.slots.0.pop_front() else { break };
            row.first += 1;
            row.unanswered -= 1;
            moved += 1;
            if let Slot::Made(answer) = slot {
                effects.push(Effect::Answer { child, seq, answer });
            }
        }
        self.steps = self.steps.saturating_add(moved);
        Ok(())
    }

    fn exited(&mut self, child: ChildId, effects: &mut GuardedVec<'_, Effect<H>>) -> Result<(), ServeError> {
        let plant = self.plant;
        let row = self.row(child)?;
        if row.state == ChildState::Ended {
            return Err(ServeError::ExitedTwice { child });
        }
        // Asks a worker holds come back as `Dropped`; the rest die with the child.
        let unanswered = row.unanswered;
        let full = ServeError::Full { what: "ask sequence" };
        let count = Cast::<usize, u64>::widen(row.slots.0.len());
        let end = row.first.checked_add(count).ok_or(full)?;
        push(effects, Effect::Reap { child, unanswered })?;
        row.first = end;
        row.slots = guard(VecDeque::new(), row.slots.1);
        if !plant.has(ServePlant::ExitKeepsServing) {
            row.state = ChildState::Ended;
            self.open -= 1;
        }
        Ok(())
    }

    fn kill(&mut self, child: ChildId, why: KillWhy, effects: &mut GuardedVec<'_, Effect<H>>) -> Result<(), ServeError> {
        let row = self.row(child)?;
        if row.state == ChildState::Serving {
            push(effects, Effect::Kill { child, why })?;
            row.state = ChildState::Closed;
        }
        Ok(())
    }

    fn stop(&mut self, effects: &mut GuardedVec<'_, Effect<H>>) -> Result<(), ServeError> {
        if self.state == State::Serving || self.state == State::Closed {
            self.state = State::Closed;
        }
        // Once per run: the live children, each killed once.
        let mut at = 0;
        while let Some(&(_, child)) = self.deadlines.first() {
            at += 1;
            self.kill(child, KillWhy::Stopped, effects)?;
            self.heap_pop();
        }
        self.steps = self.steps.saturating_add(at);
        Ok(())
    }

    /// Kills every serving child whose deadline is at or before `now`.
    fn expire(&mut self, now: Nanos, exited: Option<ChildId>, effects: &mut GuardedVec<'_, Effect<H>>) -> Result<(), ServeError> {
        // If another kill or the reap cannot be emitted, restore the exiting
        // child's deadline in the vacated heap slot.
        let mut deferred = None;
        let mut result = Ok(());
        while let Some(&(deadline, child)) = self.deadlines.first() {
            if deadline > now {
                break;
            }
            let serving = self.children.get(idx(child.0)).is_some_and(|row| row.state == ChildState::Serving && row.deadline == deadline);
            if serving {
                if exited == Some(child) {
                    deferred = Some((deadline, child));
                } else if let Err(error) = self.kill(child, KillWhy::Deadline { deadline }, effects) {
                    result = Err(error);
                    break;
                }
            }
            self.heap_pop();
            self.steps = self.steps.saturating_add(1);
        }
        if let Some(entry) = deferred {
            result = result.and_then(|()| effects.try_reserve(1).map_err(|_| ServeError::Full { what: "effects" }));
            if result.is_err() {
                self.heap_push(entry)?;
            }
        }
        result
    }

    /// Drops heap tops whose child left serving, so [`ServeLoop::next_wake`] names a live one.
    fn prune(&mut self) {
        while let Some(&(_, child)) = self.deadlines.first() {
            if self.children.get(idx(child.0)).is_some_and(|row| row.state == ChildState::Serving) {
                break;
            }
            self.heap_pop();
            self.steps = self.steps.saturating_add(1);
        }
    }

    /// Hands waiting asks to idle workers, oldest first.
    fn dispatch(&mut self, effects: &mut GuardedVec<'_, Effect<H>>) -> Result<(), ServeError> {
        let give_busy = self.plant.has(ServePlant::GiveBusy);
        let skip_second = self.plant.has(ServePlant::SkipSecondAsk);
        while !self.idle.is_empty() || (give_busy && !self.waiting.0.is_empty()) {
            let Some(&(child, seq)) = self.waiting.0.front() else { break };
            self.steps = self.steps.saturating_add(1);
            let row = self.children.get_mut(idx(child.0)).ok_or(ServeError::NoChild { child })?;
            if row.state != ChildState::Serving || seq.0 < row.first {
                self.waiting.0.pop_front();
                continue;
            }
            if skip_second && row.given > 0 {
                self.waiting.0.pop_front();
                continue;
            }
            let offset = seq.0.checked_sub(row.first).ok_or(ServeError::LostSlot { child, seq })?;
            let at = usize::try_from(offset).map_err(|_| ServeError::LostSlot { child, seq })?;
            let slot = row.slots.0.get_mut(at).ok_or(ServeError::LostSlot { child, seq })?;
            effects.try_reserve(1).map_err(|_| ServeError::Full { what: "effects" })?;
            let Slot::Waiting(ask) = core::mem::replace(slot, Slot::Given) else {
                return Err(ServeError::LostSlot { child, seq });
            };
            self.waiting.0.pop_front();
            row.given += 1;
            let worker = match self.idle.pop() {
                Some(worker) if !give_busy => worker,
                Some(_) | None => WorkerId(0),
            };
            if let Some(hold) = self.held.get_mut(idx(worker.0)) {
                *hold = Some((child, seq));
            }
            effects.push(Effect::Give { worker, child, seq, ask });
        }
        Ok(())
    }

    fn heap_push(&mut self, entry: (Nanos, ChildId)) -> Result<(), ServeError> {
        self.deadlines.try_push(entry).map_err(|_| ServeError::Full { what: "deadlines" })?;
        let heap = self.deadlines.as_mut_slice();
        let mut at = heap.len() - 1;
        while at > 0 {
            let up = (at - 1) / 2;
            if !heap.get(up).is_some_and(|parent| *parent > entry) {
                break;
            }
            heap.swap(up, at);
            at = up;
        }
        Ok(())
    }

    fn heap_pop(&mut self) -> Option<(Nanos, ChildId)> {
        let last = self.deadlines.pop()?;
        let heap = self.deadlines.as_mut_slice();
        let Some(first) = heap.first_mut() else { return Some(last) };
        let top = core::mem::replace(first, last);
        let mut at = 0;
        loop {
            let left = 2 * at + 1;
            let Some(left_child) = heap.get(left) else { break };
            let right = left + 1;
            let (least, child) = match heap.get(right) {
                Some(other) if other < left_child => (right, other),
                Some(_) | None => (left, left_child),
            };
            if last <= *child {
                break;
            }
            heap.swap(at, least);
            at = least;
        }
        Some(top)
    }
}

fn push<H: Handles>(effects: &mut GuardedVec<'_, Effect<H>>, effect: Effect<H>) -> Result<(), ServeError> {
    effects.try_push(effect).map_err(|_| ServeError::Full { what: "effects" })
}
