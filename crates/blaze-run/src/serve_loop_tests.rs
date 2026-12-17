//! [`crate::serve_loop::ServeLoop`]'s simulation (rule 43): up to 16 children, each with a
//! script of asks (several outstanding at once), some dying with asks in flight, some hanging
//! past a short deadline, the command's stop at a drawn point; up to five workers finishing in
//! a drawn (shuffled) order; a virtual clock that moves a drawn step per event and jumps to
//! [`ServeLoop::next_wake`] only when nothing else can happen. The simulation is the driver: it
//! carries out every effect and checks it as it does.
//!
//! The oracle ([`ServeBroken`]):
//! - every ask of a child that is not killed by the command or by a deadline it earned (a
//!   hanging child) and does not die is answered exactly once, in its order; a well-behaved
//!   child killed at its deadline is a child left waiting ([`ServeBroken::Unanswered`]);
//! - no answer after the child's kill or exit ([`ServeBroken::AnsweredDead`]);
//! - the run says [`Effect::Ended`] exactly once, and no reaped child is killed afterwards
//!   ([`ServeBroken::NeverEnded`]);
//! - every [`Event::Woke`] yields an effect ([`ServeBroken::IdleWake`]);
//! - [`ServeLoop::steps`] stays within [`STEPS_PER_EVENT`] times the events and effects
//!   ([`ServeBroken::Steps`]);
//! - no worker is handed an ask while it holds one ([`ServeBroken::TwoMakes`]).
//!
//! One planted bug per invariant, each a line of serve_loop.rs (`ServePlant`): `AnswerAsMade`
//! (`ServeLoop::made`, the answer pushed before `drain`), `AnswerTheDead` (`ServeLoop::made`, the
//! dead child's branch), `ExitKeepsServing` (`ServeLoop::exited`, the state left serving),
//! `Tick` (`ServeLoop::next_wake`, a wake 1 ms on), `SweepEveryChild` (`ServeLoop::step`, every
//! child visited), `GiveBusy` (`ServeLoop::dispatch`, worker 0 always), `SkipSecondAsk`
//! (`ServeLoop::dispatch`, a child's second outstanding ask skipped).
//!
//! Expected: `test serve_loop_tests::serving_answers_each_ask_once_in_order_and_ends ... ok`,
//! with stderr naming the case each of the seven plants was caught at.

use std::fmt;

use blaze_own::blaze_int::{Cast, idx};
use blaze_sim::{Broken, Config, Tape, controls, plants};

use crate::test_support::must_ok;
use crate::Nanos;
use crate::guarded::GuardedVec;
use crate::serve_loop::{ChildId, Effect, Event, Handles, KillWhy, STEPS_PER_EVENT, ServeError, ServeLoop, ServePlant, State, WorkerId};

/// A child's ask, and the answer a worker makes of it (the same token: the oracle checks the
/// answer is to the ask it names).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Token {
    child: u32,
    n: u64,
}

struct Sim;

impl Handles for Sim {
    type Ask = Token;
    type Answer = Token;
}

#[derive(Debug)]
enum ServeBroken {
    /// A child that should have been answered was not (or was killed waiting).
    Unanswered { child: u32, asked: u64, answered: u64 },
    /// An answer came twice.
    Twice { child: u32, n: u64 },
    /// An answer came ahead of an older ask of its child.
    OutOfOrder { child: u32, got: u64, want: u64 },
    /// An answer to a child after its kill or exit.
    AnsweredDead { child: u32, n: u64 },
    /// The run did not end (`child`: a reaped child the loop still served and killed).
    NeverEnded { child: Option<u32>, ended: u32 },
    /// A wake with nothing to do.
    IdleWake { at: u64 },
    /// The loop's steps past the bound.
    Steps { steps: u64, bound: u64 },
    /// An ask handed to a worker holding one.
    TwoMakes { worker: u32 },
}

impl fmt::Display for ServeBroken {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ServeBroken::Unanswered { child, asked, answered } => write!(f, "child {child} asked {asked} and was answered {answered} (unanswered)"),
            ServeBroken::Twice { child, n } => write!(f, "child {child}'s ask {n} was answered twice"),
            ServeBroken::OutOfOrder { child, got, want } => write!(f, "child {child} was answered ask {got} while ask {want} was older (out of order)"),
            ServeBroken::AnsweredDead { child, n } => write!(f, "dead child {child} was answered ask {n}"),
            ServeBroken::NeverEnded { child, ended } => write!(f, "the run never ended: reaped child {child:?} still served; Ended said {ended} times"),
            ServeBroken::IdleWake { at } => write!(f, "a wake at {at} ns had nothing to do (the tick)"),
            ServeBroken::Steps { steps, bound } => write!(f, "the loop took {steps} steps, past the bound {bound}"),
            ServeBroken::TwoMakes { worker } => write!(f, "worker {worker} was handed a second ask while making one"),
        }
    }
}

plants! {
    impl ServePlant breaks ServeBroken {
        None,
        AnswerAsMade => ServeBroken::OutOfOrder { .. },
        AnswerTheDead => ServeBroken::AnsweredDead { .. },
        ExitKeepsServing => ServeBroken::NeverEnded { .. },
        Tick => ServeBroken::IdleWake { .. },
        SweepEveryChild => ServeBroken::Steps { .. },
        GiveBusy => ServeBroken::TwoMakes { .. },
        SkipSecondAsk => ServeBroken::Unanswered { .. },
    }
}

/// A deadline no run of the simulation reaches by its steps: a well-behaved child's.
const FAR: u64 = 1 << 60;
/// The most events one case hands the loop: past it the harness, not the loop, is wrong.
const MOST_EVENTS: u64 = 20_000;

struct Script {
    asks: u64,
    /// Asks it may have outstanding at once.
    burst: u64,
    /// Dies (exits with asks outstanding) once it has issued this many.
    die: Option<u64>,
    /// Never exits by itself: killed at its short deadline.
    hang: bool,
    deadline_after: u64,
}

#[derive(Default)]
struct Kid {
    started: bool,
    issued: u64,
    answered: u64,
    killed: bool,
    by_deadline: bool,
    exited: bool,
    died: bool,
}

/// What the simulation may do next.
#[derive(Clone, Copy)]
enum Act {
    Start,
    NoMore,
    Stop,
    Ask(usize),
    Exit(usize),
    Made(usize),
}

fn harness(why: impl fmt::Display) -> Broken<ServeBroken> {
    Broken::Harness(why.to_string())
}

fn broke(broken: ServeBroken) -> Broken<ServeBroken> {
    Broken::Oracle(broken)
}

fn serve_case(tape: &Tape, plant: ServePlant) -> Result<(), Broken<ServeBroken>> {
    let n = must_ok(usize::try_from(tape.range(1..17, "children")), "small");
    let workers = must_ok(u32::try_from(tape.range(1..6, "workers")), "small");
    let width = must_ok(usize::try_from(tape.range(1..9, "width")), "small");
    let scripts: GuardedVec<'static, Script> = (0..n)
        .map(|_| {
            let asks = tape.below(6, "asks");
            let hang = tape.one_in(6, "hangs");
            Script {
                asks,
                burst: tape.range(1..4, "burst"),
                die: if tape.one_in(5, "dies") { Some(tape.below(asks + 1, "dies after")) } else { None },
                hang,
                // Microseconds to milliseconds: some fall before the steps reach them, some
                // after the old tick's 1 ms (so the `Tick` plant wakes with nothing due).
                deadline_after: if hang { tape.range(1..5000, "short deadline") * 1000 } else { FAR },
            }
        })
        .collect();
    let stop_after = if tape.one_in(6, "the command stops") { Some(tape.below(60, "stop after")) } else { None };

    let scratch = blaze_own::testing::heap().alloc();
    let mut serve: ServeLoop<'_, Sim, ServePlant> = with alloc = scratch { ServeLoop::planted(workers, plant).map_err(harness)? };
    let mut effects: GuardedVec<'_, Effect<Sim>> = GuardedVec::new_in(scratch);
    let mut kids: GuardedVec<'static, Kid> = (0..n).map(|_| Kid::default()).collect();
    let mut busy: GuardedVec<'static, Option<Token>> = with alloc = scratch { GuardedVec::from_elem(None, idx(workers)) };
    let mut next = 0usize;
    let mut no_more = false;
    let mut stopped = false;
    let mut ended = 0u32;
    let mut now = 0u64;
    let mut events = 0u64;
    let mut said = 0u64;
    let mut acts: GuardedVec<'static, Act> = GuardedVec::default();
    loop {
        acts.clear();
        let live = kids.iter().filter(|kid| kid.started && !kid.exited).count();
        if !stopped && !no_more && next < n && live < width {
            acts.push(Act::Start);
        }
        if !stopped && !no_more && next == n {
            acts.push(Act::NoMore);
        }
        if !stopped && ended == 0 && stop_after.is_some_and(|after| events >= after) {
            acts.push(Act::Stop);
        }
        for (at, kid) in kids.iter().enumerate() {
            let script = &scripts[at];
            if !kid.started || kid.exited {
                continue;
            }
            if kid.issued < script.asks && kid.issued - kid.answered.min(kid.issued) < script.burst {
                acts.push(Act::Ask(at));
            }
            let done = !kid.killed && !script.hang && kid.answered == script.asks;
            let dies = script.die.is_some_and(|after| kid.issued >= after);
            if kid.killed || done || dies {
                acts.push(Act::Exit(at));
            }
        }
        for (worker, held) in busy.iter().enumerate() {
            if held.is_some() {
                acts.push(Act::Made(worker));
            }
        }
        let event = match tape.pick(&acts, "act").copied() {
            Some(act) => {
                now += tape.below(3000, "step");
                match act {
                    Act::Start => {
                        let child = ChildId(u32::try_from(next).map_err(harness)?);
                        kids[next].started = true;
                        let deadline = Nanos(now + scripts[next].deadline_after);
                        next += 1;
                        Event::Started { child, deadline }
                    }
                    Act::NoMore => {
                        no_more = true;
                        Event::NoMore
                    }
                    Act::Stop => {
                        stopped = true;
                        Event::Stop
                    }
                    Act::Ask(at) => {
                        let kid = &mut kids[at];
                        let ask = Token { child: u32::try_from(at).map_err(harness)?, n: kid.issued };
                        kid.issued += 1;
                        Event::Asked { child: ChildId(ask.child), ask }
                    }
                    Act::Exit(at) => {
                        let kid = &mut kids[at];
                        kid.died = !kid.killed && kid.answered < scripts[at].asks;
                        kid.exited = true;
                        Event::Exited { child: ChildId(u32::try_from(at).map_err(harness)?) }
                    }
                    Act::Made(worker) => {
                        let answer = busy[worker].take().ok_or_else(|| harness("a made act for an idle worker"))?;
                        Event::Made { worker: WorkerId(u32::try_from(worker).map_err(harness)?), answer }
                    }
                }
            }
            None => match serve.next_wake() {
                Some(at) => {
                    now = now.max(at.0);
                    Event::Woke
                }
                None => break,
            },
        };
        let woke = matches!(event, Event::Woke);
        events += 1;
        if events > MOST_EVENTS {
            return Err(harness(format_args!("the case ran past {MOST_EVENTS} events")));
        }
        effects.clear();
        serve.step(Nanos(now), event, &mut effects).map_err(|error: ServeError| harness(error))?;
        if woke && effects.is_empty() {
            return Err(broke(ServeBroken::IdleWake { at: now }));
        }
        said += Cast::<usize, u64>::widen(effects.len());
        for effect in effects.drain(..) {
            match effect {
                Effect::Give { worker, child, seq, ask } => {
                    let slot = busy.get_mut(idx(worker.0)).ok_or_else(|| harness("a give to a worker past the count"))?;
                    if slot.is_some() {
                        return Err(broke(ServeBroken::TwoMakes { worker: worker.0 }));
                    }
                    if ask.child != child.0 || ask.n != seq.0 {
                        return Err(harness(format_args!("give of child {}'s ask {} carried {ask:?}", child.0, seq.0)));
                    }
                    *slot = Some(ask);
                }
                Effect::Answer { child, seq, answer } => {
                    let kid = &mut kids[idx(child.0)];
                    if kid.killed || kid.exited {
                        return Err(broke(ServeBroken::AnsweredDead { child: child.0, n: answer.n }));
                    }
                    if answer.child != child.0 || answer.n != seq.0 {
                        return Err(harness(format_args!("answer to child {}'s ask {} carried {answer:?}", child.0, seq.0)));
                    }
                    if answer.n < kid.answered {
                        return Err(broke(ServeBroken::Twice { child: child.0, n: answer.n }));
                    }
                    if answer.n > kid.answered {
                        return Err(broke(ServeBroken::OutOfOrder { child: child.0, got: answer.n, want: kid.answered }));
                    }
                    kid.answered += 1;
                }
                Effect::Dropped { .. } | Effect::Reap { .. } => {}
                Effect::Kill { child, why } => {
                    let at = idx(child.0);
                    let kid = &mut kids[at];
                    if kid.exited {
                        return Err(broke(ServeBroken::NeverEnded { child: Some(child.0), ended }));
                    }
                    kid.killed = true;
                    if matches!(why, KillWhy::Deadline { .. }) {
                        kid.by_deadline = true;
                        if !scripts[at].hang {
                            return Err(broke(ServeBroken::Unanswered { child: child.0, asked: kid.issued, answered: kid.answered }));
                        }
                    }
                }
                Effect::Ended => ended += 1,
            }
        }
        let bound = STEPS_PER_EVENT * (events + said) + STEPS_PER_EVENT;
        if serve.steps() > bound {
            return Err(broke(ServeBroken::Steps { steps: serve.steps(), bound }));
        }
    }
    // Quiet: nothing can happen, and nothing is due.
    for (at, kid) in kids.iter().enumerate() {
        if kid.started && !kid.killed && !kid.died && kid.answered != scripts[at].asks {
            return Err(broke(ServeBroken::Unanswered { child: u32::try_from(at).map_err(harness)?, asked: kid.issued, answered: kid.answered }));
        }
    }
    if ended != 1 || serve.state() != State::Ended {
        return Err(broke(ServeBroken::NeverEnded { child: None, ended }));
    }
    Ok(())
}

#[test]
fn serving_answers_each_ask_once_in_order_and_ends() {
    controls(Config::cases(512), serve_case);
}

#[test]
fn simultaneous_exit_and_deadline_only_kill_the_still_live_child() {
    let scratch = blaze_own::testing::heap().alloc();
    let mut serve: ServeLoop<'_, Sim> = with alloc = scratch { must_ok(ServeLoop::new(1), "one worker") };
    let mut effects = GuardedVec::new_in(scratch);
    for child in [ChildId(0), ChildId(1)] {
        must_ok(serve.step(Nanos(0), Event::Started { child, deadline: Nanos(10) }, &mut effects), "start");
    }
    must_ok(serve.step(Nanos(10), Event::Exited { child: ChildId(0) }, &mut effects), "exit");
    assert!(matches!(effects.as_slice(), [
        Effect::Kill { child: ChildId(1), .. }, Effect::Reap { child: ChildId(0), .. },
    ]));
    assert_eq!(serve.next_wake(), None);
}

#[test]
fn answers_dropped_before_reap_still_count_as_unanswered() {
    let scratch = blaze_own::testing::heap().alloc();
    let mut serve: ServeLoop<'_, Sim> = with alloc = scratch { must_ok(ServeLoop::new(1), "one worker") };
    let mut effects = GuardedVec::new_in(scratch);
    let child = ChildId(0);
    let token = Token { child: 0, n: 0 };
    for event in [
        Event::Started { child, deadline: Nanos(10) },
        Event::Asked { child, ask: token },
        Event::Stop,
        Event::Made { worker: WorkerId(0), answer: token },
        Event::Asked { child, ask: Token { child: 0, n: 1 } },
        Event::Exited { child },
    ] {
        must_ok(serve.step(Nanos(0), event, &mut effects), "legal event");
    }
    assert!(matches!(effects.as_slice(), [
        Effect::Give { .. }, Effect::Kill { .. }, Effect::Dropped { .. },
        Effect::Reap { unanswered: 2, .. }, Effect::Ended,
    ]));
}

/// The one time value: the earliest live child's deadline, and a wake at it kills that child.
#[test]
fn the_next_wake_is_the_earliest_live_deadline() {
    let scratch = blaze_own::testing::heap().alloc();
    let mut serve: ServeLoop<'_, Sim> = with alloc = scratch { must_ok(ServeLoop::new(1), "one worker") };
    let mut effects: GuardedVec<'_, Effect<Sim>> = GuardedVec::new_in(scratch);
    assert_eq!(serve.next_wake(), None, "no child: nothing due");
    must_ok(serve.step(Nanos(0), Event::Started { child: ChildId(0), deadline: Nanos(500) }, &mut effects), "starts");
    must_ok(serve.step(Nanos(0), Event::Started { child: ChildId(1), deadline: Nanos(200) }, &mut effects), "starts");
    assert_eq!(serve.next_wake(), Some(Nanos(200)));
    must_ok(serve.step(Nanos(200), Event::Woke, &mut effects), "wakes");
    assert!(matches!(effects.as_slice(), [Effect::Kill { child: ChildId(1), why: KillWhy::Deadline { .. } }]), "the wake kills child 1");
    assert_eq!(serve.next_wake(), Some(Nanos(500)), "child 1's deadline gone with it");
    assert_eq!(
        serve.step(Nanos(100), Event::Woke, &mut effects).err(),
        Some(ServeError::ClockBack { now: Nanos(100), last: Nanos(200) }),
        "time never goes back"
    );
}
