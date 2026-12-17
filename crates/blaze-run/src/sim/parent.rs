//! [`Parent`] against threads that need functions in any order, a store that has some records,
//! compiles that lack records and are entered again, lookups, compiles and makes that end in any
//! order, and compiles that fail.
//!
//! The oracle: one compile of a function is in flight at a time, and it is entered again only
//! once every record it lacked is made; each lacking record is made once; a function is published
//! once; every asker is answered, after the publish, and all askers of one function get the same
//! answer; a failed compile fails exactly its own callers with its typed error, and nothing stops
//! the run (rule 20); a waiting thread's function is never left idle while a worker is free (it
//! never waits behind speculation); the start is answered once.

use std::collections::{BTreeMap, BTreeSet};

use blaze_own::{BrandedAlloc, LinearGuard, blaze_int::idx};
use blaze_sim::{Broke, Config, Tape, check, control};

use super::{harness, key, oracle};
use crate::guarded::GuardedVec;
use crate::parent::{Answer, Compiled, Config as ParentConfig, Effect, FastRecord, Found, Function, Parent, Placement};
use crate::test_support::must_ok;
use crate::{
    CodeId, CodeRef, FindingsRef, InstanceKey, Nanos, Plant, RecordKey, SlotId, ThreadId, Why,
};

const FUNCTIONS: u32 = 6;
const THREADS: u64 = 4;
const WORKERS: u32 = 2;
const KEYS: u64 = 3;

/// Function `n`'s code record: what the store holds or the compiler makes for it.
fn code_of(slot: SlotId) -> CodeRef {
    CodeRef(key(1000 + u64::from(slot.0)))
}

/// What function `n` calls: the next one, and the one after.
fn callees_of(slot: SlotId) -> [SlotId; 2] {
    [SlotId((slot.0 + 1) % FUNCTIONS), SlotId((slot.0 + 2) % FUNCTIONS)]
}

pub(super) fn functions() -> GuardedVec<'static, Function> {
    (0..FUNCTIONS)
        .map(|n| Function { instance: InstanceKey(key(u64::from(n))), code: CodeId(key(100 + u64::from(n))) })
        .collect()
}

/// The simulation's view of what is out, and what the oracle has seen.
#[derive(Default)]
struct World {
    lookups: GuardedVec<'static, SlotId>,
    compiles: GuardedVec<'static, SlotId>,
    makes: GuardedVec<'static, RecordKey>,
    made: BTreeSet<RecordKey>,
    /// What each blocked function's last compile lacked.
    blocked: BTreeMap<SlotId, GuardedVec<'static, RecordKey>>,
    waiting: BTreeMap<ThreadId, SlotId>,
    published: BTreeSet<SlotId>,
    answers: BTreeMap<SlotId, Answer>,
    starts: u32,
}

impl World {
    fn see(&mut self, effects: &mut GuardedVec<'_, Effect>, failing: Option<SlotId>) -> Result<(), Broke> {
        for effect in effects.drain(..) {
            match effect {
                Effect::Lookup { slot, .. } => self.lookups.push(slot),
                Effect::Compile { slot, .. } => {
                    oracle(!self.compiles.contains(&slot), || format!("slot {} was compiled twice at once", slot.0))?;
                    if let Some(lacked) = self.blocked.remove(&slot) {
                        let early = lacked.iter().find(|it| !self.made.contains(*it));
                        oracle(early.is_none(), || {
                            format!("slot {}'s compile was re-entered before its records were made", slot.0)
                        })?;
                    }
                    self.compiles.push(slot);
                }
                Effect::Make { key, .. } => {
                    oracle(!self.made.contains(&key) && !self.makes.contains(&key), || {
                        format!("record {:?} was made twice", &key.0[..1])
                    })?;
                    self.makes.push(key);
                }
                Effect::Publish { slot, code, .. } => {
                    oracle(self.published.insert(slot), || format!("slot {} was published twice", slot.0))?;
                    oracle(code == code_of(slot), || format!("slot {} got another's code", slot.0))?;
                }
                Effect::Answer { thread, slot, answer } => {
                    oracle(self.waiting.remove(&thread) == Some(slot), || {
                        format!("thread {} was answered for slot {} it was not waiting on", thread.0, slot.0)
                    })?;
                    match answer {
                        Answer::Code { .. } => oracle(self.published.contains(&slot), || {
                            format!("thread {} was answered for slot {} before its publish", thread.0, slot.0)
                        })?,
                        Answer::Failed(error) => oracle(failing == Some(slot) && error.slot == slot, || {
                            format!("thread {} was failed for slot {}, which compiles", thread.0, slot.0)
                        })?,
                    }
                    let first = *self.answers.entry(slot).or_insert(answer);
                    oracle(first == answer, || format!("slot {}'s askers got two answers", slot.0))?;
                }
                Effect::Begin | Effect::NoStart(_) => self.starts += 1,
                Effect::Stop(error) => {
                    return Err(Broke::Oracle(format!("the run stopped at slot {}'s failed compile", error.slot.0)));
                }
                Effect::Hooks { slot, .. } => {
                    return Err(Broke::Harness(format!("slot {} given hooks with no toggle", slot.0)));
                }
                Effect::Say(_) | Effect::WriteImage => {}
                // Slots by symbol: this simulation's parent has a fixed list and asks by slot.
                Effect::Declare { .. } | Effect::Unresolved { .. } => {
                    return Err(Broke::Harness(format!("{effect:?} from a parent asked by slot alone")));
                }
            }
        }
        Ok(())
    }

    /// No thread waits on a function nothing is doing while a worker is free.
    fn never_starved(&self) -> Result<(), Broke> {
        if self.compiles.len() >= idx(WORKERS) {
            return Ok(());
        }
        for (thread, slot) in &self.waiting {
            let busy = self.lookups.contains(slot) || self.compiles.contains(slot) || self.blocked.contains_key(slot);
            oracle(busy, || {
                format!("thread {} waits on slot {}, which nothing is doing, with a worker free", thread.0, slot.0)
            })?;
        }
        Ok(())
    }
}

fn run(tape: &Tape, plant: Plant) -> Result<(), Broke> {
    BrandedAlloc::scope(blaze_own::testing::heap().alloc(), |alloc| {
        let functions = functions();
        let config = ParentConfig { workers: WORKERS, compile_bound: Nanos(u64::MAX / 4), most_waiters: 64 };
        let mut parent = LinearGuard::new(
            Parent::new(&functions, config, alloc).map_err(harness)?,
            |p| p.free(alloc),
        );
        parent.plant = plant;
        let failing = if tape.coin("a failure") {
            Some(SlotId(u32::try_from(tape.below(u64::from(FUNCTIONS), "failing")).map_err(harness)?))
        } else {
            None
        };
        let mut store: BTreeSet<SlotId> = (0..FUNCTIONS).filter(|_| tape.coin("in the store")).map(SlotId).collect();
        if let Some(failing) = failing {
            store.remove(&failing);
        }
        // What each function's compile reads that may not be made yet: shared, so makes coalesce.
        let lacks: GuardedVec<'static, GuardedVec<'static, RecordKey>> = (0..FUNCTIONS)
            .map(|_| (0..KEYS).filter(|_| tape.one_in(3, "lacks")).map(|n| RecordKey(key(50 + n))).collect())
            .collect();
        let mut world = World::default();
        let mut out = GuardedVec::new_in(blaze_own::testing::heap().alloc());
        let mut now = Nanos(0);
        let history: GuardedVec<'static, SlotId> = (0..FUNCTIONS).filter(|_| tape.one_in(3, "ran last time")).map(SlotId).collect();
        parent.start(&[SlotId(0)], &history, now, &mut out).map_err(harness)?;
        world.see(&mut out, failing)?;
        let steps = tape.range(1..120, "steps");
        let mut step = 0;
        // Past the drawn steps only deliveries, until nothing is out.
        while step < steps || !world.lookups.is_empty() || !world.compiles.is_empty() || !world.makes.is_empty() {
            step += 1;
            now = Nanos(now.0 + 1);
            let action = if step < steps { tape.below(5, "action") } else { 1 + step % 3 };
            match action {
                0 => {
                    let thread = ThreadId(tape.below(THREADS, "thread"));
                    if world.waiting.contains_key(&thread) {
                        continue;
                    }
                    let slot = SlotId(u32::try_from(tape.below(u64::from(FUNCTIONS), "needed")).map_err(harness)?);
                    world.waiting.insert(thread, slot);
                    parent.need(thread, slot, now, &mut out).map_err(harness)?;
                }
                1 if !world.lookups.is_empty() => {
                    let slot = world.lookups.remove_shift(tape.index(world.lookups.len(), "lookup")).ok_or_else(|| harness("invalid simulation queue index"))?;
                    let callees = callees_of(slot);
                    let found = store.contains(&slot).then(|| Found { fast: code_of(slot), callees: &callees, optimized: None });
                    parent.looked(slot, found, &mut out).map_err(harness)?;
                }
                2 if !world.compiles.is_empty() => {
                    let slot = world.compiles.remove_shift(tape.index(world.compiles.len(), "compile")).ok_or_else(|| harness("invalid simulation queue index"))?;
                    let mut callees = GuardedVec::new_in(blaze_own::testing::heap().alloc());
                    callees.extend_from_slice(&callees_of(slot));
                    let record = FastRecord { code: code_of(slot), callees, reads: GuardedVec::new_in(*alloc.alloc()) };
                    let missing: GuardedVec<'static, RecordKey> =
                        lacks[slot.index()].iter().filter(|it| !world.made.contains(*it)).copied().collect();
                    let ended = if failing == Some(slot) {
                        Compiled::Failed(Why::Refused(FindingsRef(key(7))))
                    } else if !missing.is_empty() {
                        world.blocked.insert(slot, missing.clone());
                        Compiled::Need(&missing)
                    } else {
                        store.insert(slot);
                        Compiled::Record(&record)
                    };
                    parent.compiled(slot, ended, now, &mut out).map_err(harness)?;
                }
                3 if !world.makes.is_empty() => {
                    let made = world.makes.remove_shift(tape.index(world.makes.len(), "made")).ok_or_else(|| harness("invalid simulation queue index"))?;
                    world.made.insert(made);
                    parent.made(made, Ok(()), &mut out).map_err(harness)?;
                }
                _ => continue,
            }
            world.see(&mut out, failing)?;
            world.never_starved()?;
        }
        oracle(world.waiting.is_empty(), || {
            format!("{} threads were never answered: {:?}", world.waiting.len(), world.waiting)
        })?;
        oracle(world.starts == 1, || format!("the start was answered {} times", world.starts))
    })
}

/// The invariant: at most one compile per function is in flight, a compile resumes only after all lacking records are ready, and a single compile failure fails only its own callers.
#[test]
fn one_compile_one_answer_and_failures_fail_only_their_callers() {
    check(Config::cases(500), |tape| run(tape, Plant::None));
}

#[test]
fn the_oracle_catches_a_second_compile_of_one_function() {
    control(Config::cases(4000), Plant::None, Plant::CompileTwice, "compiled twice", run);
}

#[test]
fn the_oracle_catches_a_run_stopped_by_one_failure() {
    control(Config::cases(4000), Plant::None, Plant::StopOnFailure, "stopped", run);
}

#[test]
fn the_oracle_catches_a_compile_entered_before_what_it_lacked() {
    control(Config::cases(4000), Plant::None, Plant::ReenterEarly, "re-entered before", run);
}

/// One run's start with every record in the store: each lookup it made, in order; how many of
/// them `warm` made in its one call; and the image it leaves, and whether it writes it.
struct Started {
    lookups: GuardedVec<'static, SlotId>,
    warmed: usize,
    image: GuardedVec<'static, Placement>,
    wrote: bool,
}

fn start_once(tape: &Tape, needed: &[SlotId], image: Option<&[Placement]>) -> Result<Started, Broke> {
    BrandedAlloc::scope(blaze_own::testing::heap().alloc(), |alloc| {
        let config = ParentConfig { workers: WORKERS, compile_bound: Nanos(u64::MAX / 4), most_waiters: 64 };
        let mut parent = LinearGuard::new(
            Parent::new(&functions(), config, alloc).map_err(harness)?,
            |p| p.free(alloc),
        );
        let mut out = GuardedVec::new_in(blaze_own::testing::heap().alloc());
        let mut lookups = GuardedVec::default();
        let mut pending = GuardedVec::default();
        let see = |out: &mut GuardedVec<'static, Effect>, lookups: &mut GuardedVec<'static, SlotId>, pending: &mut GuardedVec<'static, SlotId>| {
            for effect in out.drain(..) {
                match effect {
                    Effect::Lookup { slot, .. } => {
                        lookups.push(slot);
                        pending.push(slot);
                    }
                    Effect::Compile { slot, .. } => return Err(Broke::Harness(format!("slot {} compiled with every record stored", slot.0))),
                    Effect::Make { .. } | Effect::Publish { .. } | Effect::Hooks { .. }
                    | Effect::Answer { .. } | Effect::Begin | Effect::NoStart(_) | Effect::WriteImage
                    | Effect::Stop(_) | Effect::Say(_) | Effect::Declare { .. } | Effect::Unresolved { .. } => {}
                }
            }
            Ok(())
        };
        parent.warm(image, &mut out).map_err(harness)?;
        oracle(out.iter().all(|effect| matches!(effect, Effect::Lookup { .. })), || format!("warm did more than look up: {out:?}"))?;
        see(&mut out, &mut lookups, &mut pending)?;
        let warmed = lookups.len();
        parent.start(needed, &[], Nanos(0), &mut out).map_err(harness)?;
        see(&mut out, &mut lookups, &mut pending)?;
        let mut answered = 0;
        while !pending.is_empty() {
            // A warm run's first lookups are answered in the one pass's order; any order else.
            let at = if answered < warmed { 0 } else { tape.index(pending.len(), "answered") };
            answered += 1;
            let slot = pending.remove_shift(at).ok_or_else(|| harness("invalid pending lookup index"))?;
            let callees = callees_of(slot);
            let found = Found { fast: code_of(slot), callees: &callees, optimized: None };
            parent.looked(slot, Some(found), &mut out).map_err(harness)?;
            see(&mut out, &mut lookups, &mut pending)?;
        }
        parent.ended(&mut out);
        let wrote = out.iter().any(|effect| matches!(effect, Effect::WriteImage));
        Ok(Started { lookups, warmed, image: GuardedVec::from_iter(parent.image().iter().copied()), wrote })
    })
}

/// A run from the startup image asks for exactly the records a run without one does, each once,
/// only earlier: everything the image names is asked for in `warm`'s one call, before the start.
#[test]
fn a_run_with_an_image_asks_for_the_same_records_only_earlier_and_in_one_pass() {
    check(Config::cases(300), |tape| {
        let mut needed: GuardedVec<'static, SlotId> = (0..FUNCTIONS).filter(|_| tape.coin("needed")).map(SlotId).collect();
        if needed.is_empty() {
            needed.push(SlotId(0));
        }
        let cold = start_once(tape, &needed, None)?;
        oracle(cold.wrote && !cold.image.is_empty(), || "a run with no image wrote none".into())?;
        let warm = start_once(tape, &needed, Some(&cold.image))?;
        let set = |lookups: &[SlotId]| lookups.iter().copied().collect::<BTreeSet<SlotId>>();
        oracle(set(&cold.lookups) == set(&warm.lookups), || {
            format!("the image changed what was asked for: {:?} against {:?}", cold.lookups, warm.lookups)
        })?;
        oracle(warm.lookups.len() == set(&warm.lookups).len(), || format!("a record was asked for twice: {:?}", warm.lookups))?;
        let first: GuardedVec<'static, SlotId> = cold.image.iter().map(|row| row.slot).collect();
        oracle(warm.lookups[..warm.warmed] == first[..], || {
            format!("the image's rows {first:?} were not asked for first, in one pass: {:?}", warm.lookups)
        })?;
        oracle(needed.iter().all(|slot| first.contains(slot)), || "the image misses a slot the start needs".into())
    });
}

/// A compile past its bound fails its askers with `Overran`; its late success still serves the
/// next caller.
#[test]
fn an_overrun_compile_fails_its_askers_and_a_late_success_serves_later_ones() {
    BrandedAlloc::scope(blaze_own::testing::heap().alloc(), |alloc| {
        let functions = [Function { instance: InstanceKey(key(0)), code: CodeId(key(100)) }];
        let config = ParentConfig { workers: 2, compile_bound: Nanos(10), most_waiters: 8 };
        let mut parent = LinearGuard::new(
            must_ok(Parent::new(&functions, config, alloc), "a parent"),
            |p| p.free(alloc),
        );
        let mut out = GuardedVec::new_in(blaze_own::testing::heap().alloc());
        must_ok(parent.start(&[], &[], Nanos(0), &mut out), "started");
        out.clear();
        must_ok(parent.need(ThreadId(1), SlotId(0), Nanos(0), &mut out), "needed");
        must_ok(parent.looked(SlotId(0), None, &mut out), "looked");
        out.clear();
        parent.tick(Nanos(11), &mut out);
        let failed = out.iter().any(|effect| {
            matches!(effect, Effect::Answer { answer: Answer::Failed(error), .. }
                if matches!(error.why, Why::Overran { .. }))
        });
        assert!(failed, "the asker was not failed past the bound: {out:?}");
        out.clear();
        let record = FastRecord {
            code: CodeRef(key(5)),
            callees: GuardedVec::new_in(*alloc.alloc()),
            reads: GuardedVec::new_in(*alloc.alloc()),
        };
        must_ok(parent.compiled(SlotId(0), Compiled::Record(&record), Nanos(12), &mut out), "a late end");
        assert!(out.iter().any(|effect| matches!(effect, Effect::Publish { .. })), "{out:?}");
        out.clear();
        must_ok(parent.need(ThreadId(2), SlotId(0), Nanos(13), &mut out), "needed again");
        assert!(matches!(out.as_slice(), [Effect::Answer { answer: Answer::Code { .. }, .. }]), "{out:?}");
    });
}

#[test]
fn rejected_start_and_malformed_answers_leave_no_partial_work() {
    use crate::parent::Error;

    BrandedAlloc::scope(blaze_own::testing::heap().alloc(), |alloc| {
        let config = ParentConfig { workers: 2, compile_bound: Nanos(10), most_waiters: 1 };
        let mut parent = LinearGuard::new(
            must_ok(Parent::new(&functions(), config, alloc), "a parent"),
            |p| p.free(alloc),
        );
        let mut out = GuardedVec::new_in(*alloc.alloc());
        let slot = SlotId(0);
        assert_eq!(parent.start(&[slot, SlotId(1)], &[], Nanos(0), &mut out),
            Err(Error::TooManyWaiters { most: 1, slot: SlotId(1) }));
        assert!(out.is_empty());
        must_ok(parent.start(&[slot, slot], &[], Nanos(0), &mut out), "retry");
        assert!(matches!(out.as_slice(), [Effect::Lookup { .. }]));
        out.clear();
        let invalid = SlotId(FUNCTIONS);
        let bad = Error::NoSlot { slot: invalid, slots: FUNCTIONS };
        let found = Found { fast: code_of(slot), callees: &[invalid], optimized: None };
        assert_eq!(parent.looked(slot, Some(found), &mut out), Err(bad));
        assert!(out.is_empty());
        must_ok(parent.looked(slot, None, &mut out), "miss");
        out.clear();
        let record = FastRecord {
            code: code_of(slot),
            callees: GuardedVec::from_slice_in(&[invalid], *alloc.alloc()),
            reads: GuardedVec::new_in(*alloc.alloc()),
        };
        assert_eq!(parent.compiled(slot, Compiled::Record(&record), Nanos(1), &mut out), Err(bad));
        assert_eq!(parent.compiled(slot, Compiled::Need(&[]), Nanos(1), &mut out), Err(Error::EmptyNeed { slot }));
        assert!(out.is_empty());
        must_ok(parent.compiled(slot, Compiled::Failed(Why::Panicked), Nanos(2), &mut out), "worker still owned");
        assert!(matches!(out.as_slice(), [Effect::Say(_), Effect::NoStart(_)]));
        out.clear();
        parent.tick(Nanos(10), &mut out);
        assert!(out.is_empty());
    });
}

#[test]
fn shared_needs_resume_asked_work_on_the_reserved_worker() {
    use crate::parent::Priority;

    BrandedAlloc::scope(blaze_own::testing::heap().alloc(), |alloc| {
        let config = ParentConfig { workers: 2, compile_bound: Nanos(10), most_waiters: 2 };
        let mut parent = LinearGuard::new(
            must_ok(Parent::new(&functions(), config, alloc), "a parent"),
            |p| p.free(alloc),
        );
        let mut out = GuardedVec::new_in(*alloc.alloc());
        let a = SlotId(0);
        let b = SlotId(1);
        let c = SlotId(2);
        must_ok(parent.start(&[], &[a, b, c], Nanos(0), &mut out), "history");
        let key = RecordKey(key(17));
        for slot in [a, b] {
            must_ok(parent.looked(slot, None, &mut out), "miss");
            must_ok(parent.compiled(slot, Compiled::Need(&[key, key]), Nanos(1), &mut out), "blocked");
        }
        assert_eq!(out.iter().filter(|effect| matches!(effect, Effect::Make { .. })).count(), 1);
        must_ok(parent.looked(c, None, &mut out), "occupy background worker");
        for thread in [ThreadId(5), ThreadId(3), ThreadId(5)] {
            must_ok(parent.need(thread, a, Nanos(2), &mut out), "coalesce");
        }
        out.clear();
        must_ok(parent.made(key, Ok(()), &mut out), "made");
        assert!(matches!(out.as_slice(), [
            Effect::Compile { slot: SlotId(0), priority: Priority::Asked, deadline: Nanos(10), .. },
            Effect::Say(_),
        ]));
        out.clear();
        parent.tick(Nanos(10), &mut out);
        assert!(matches!(out.as_slice(), [
            Effect::Say(_), Effect::Answer { thread: ThreadId(5), .. },
            Effect::Answer { thread: ThreadId(3), .. },
        ]));
    });
}
