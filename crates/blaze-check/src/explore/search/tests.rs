//! The named strategies against programs whose bug needs a known number of preemptions or
//! ordering constraints, against a bug planted in the strategy itself, and against the default
//! search (S6, test.md "End state: the search itself"). Each test's doc holds the lines it
//! prints; counts marked "to verify" were reasoned, not run.

use core::cell::Cell as StdCell;
use std::rc::Rc as StdRc;

use super::{Refused, Runs, Searched, Strategy, priority_runs};
use crate::{
    Builder,
    path::schedules::Plant,
    sync::{
        Arc, Mutex,
        atomic::{AtomicUsize, Ordering::Relaxed},
    },
    tests::model_ok,
    thread,
};

fn builder() -> Builder {
    let mut builder = Builder::new();
    builder.max_preemptions = Some(3);
    builder.random = None;
    builder.replay = None;
    builder
}

/// A two-thread counter with a lost update: each thread reads the count under the lock, lets
/// it go, and writes the count it read plus one under the lock again. A Mutex, not an atomic,
/// so the value read is the last one written (no weak-memory choice): the bug is the
/// interleaving alone. Within one preemption it needs the closure's own thread (thread 0)
/// preempted between its read and its write; the spawned thread can run first only by a
/// preemption of thread 0 and would then need a second one.
fn lost_update() {
    let n = Arc::new(Mutex::new(0u32));
    let other = {
        let n = n.clone();
        thread::spawn(move || {
            let v = *model_ok(n.lock());
            *model_ok(n.lock()) = v + 1;
        })
    };
    let v = *model_ok(n.lock());
    *model_ok(n.lock()) = v + 1;
    model_ok(other.join());
    assert_eq!(*model_ok(n.lock()), 2, "a lost update");
}

/// (a)'s claim as a value: bound 0 finds nothing, bound 1 finds the lost update, and the
/// schedule line replays it. `Err`: which part failed.
fn lost_update_found(plant: Plant) -> Result<(Searched, Searched, Searched), String> {
    let builder = builder();
    let run = |bound| {
        builder
            .search_planted(Strategy::Preemption { bound }, plant, lost_update)
            .unwrap_or_else(|refused| panic!("{refused}"))
    };
    let none = run(0);
    let one = run(1);
    if let Some(found) = &none.found {
        return Err(format!("bound 0 found it: {}", found.what));
    }
    let Some(found) = &one.found else {
        return Err(format!("bound 1 did not find the lost update: {one}"));
    };
    if !found.what.contains("a lost update") {
        return Err(format!("bound 1 found something else: {}", found.what));
    }
    let again = builder
        .replay_line(&found.schedule, lost_update)
        .unwrap_or_else(|refused| panic!("{refused}"));
    match &again.found {
        Some(again_found)
            if again_found.what == found.what && again_found.schedule == found.schedule => {}
        Some(_) | None => return Err(format!("replaying `{}` did not fail the same way: {again}", found.schedule)),
    }
    Ok((none, one, again))
}

/// (a) Prints (counts to verify):
/// `blaze-check preemption bound 0: 1 schedules, nothing found`
/// `blaze-check preemption bound 1: <m> schedules, found at schedule <m>: thread 0 ... panicked: assertion `left == right` failed: a lost update ...`
/// `blaze-check schedule v1 <trail>`
/// `blaze-check replay: 1 schedules, found at schedule 1: <the same what>`
#[test]
fn a_lost_update_needs_one_preemption_and_replays_from_its_line() {
    let (none, one, again) = lost_update_found(Plant::None).unwrap_or_else(|why| panic!("{why}"));
    println!("{none}");
    println!("{one}");
    let Some(found) = one.found.as_ref() else { panic!("bound 1 missed the lost update") };
    println!("{}", found.schedule);
    println!("{again}");
    assert!(found.schedule.starts_with("blaze-check schedule v1 "), "{}", found.schedule);
    assert!(found.report.ends_with(&found.schedule), "{}", found.report);
    assert!(none.executions < one.executions, "{none} / {one}");
    assert_eq!(again.executions, 1, "{again}");
}

/// (c) The planted bug: a preemption bound that never preempts the first thread (thread 0)
/// misses the lost update, so (a)'s check fails. Prints:
/// `planted SpareFirstThread: (a) fails: bound 1 did not find the lost update: blaze-check preemption bound 1: <n> schedules, nothing found`
#[test]
fn a_bound_that_spares_the_first_thread_misses_the_lost_update() {
    match lost_update_found(Plant::SpareFirstThread) {
        Ok((_, one, _)) => panic!("the planted bug went unseen: {one}"),
        Err(why) => {
            println!("planted SpareFirstThread: (a) fails: {why}");
            assert!(why.starts_with("bound 1 did not find"), "{why}");
        }
    }
}

/// Three threads; the bug needs three ordering constraints: A's write of `x` before B reads it
/// (so B writes `s = 1`), B's write of `s = 1` before A reads `s`, and A's read before B's
/// write of `s = 2`. A third thread C counts on its own. Mutexes, so every read is the last
/// write (no weak-memory choice). With no priority drop each thread runs until it ends (they
/// never wait on each other's locks long enough to interleave: a thread holds a lock only while
/// it runs), so depth 1 can never find it; depth 3 (two drops: A after writing `x`, B after
/// writing `s = 1`) can.
fn depth_three() {
    let x = Arc::new(Mutex::new(0u32));
    let s = Arc::new(Mutex::new(0u32));
    let z = Arc::new(AtomicUsize::new(0));
    let a = {
        let (x, s) = (x.clone(), s.clone());
        thread::spawn(move || {
            *model_ok(x.lock()) = 1;
            let seen = *model_ok(s.lock());
            assert_ne!(seen, 1, "an ordering bug of depth 3");
        })
    };
    let b = thread::spawn(move || {
        let read = *model_ok(x.lock());
        if read == 1 {
            *model_ok(s.lock()) = 1;
        }
        *model_ok(s.lock()) = 2;
    });
    let c = thread::spawn(move || {
        z.fetch_add(1, Relaxed);
        z.fetch_add(1, Relaxed);
    });
    model_ok(a.join());
    model_ok(b.join());
    model_ok(c.join());
}

/// (b) Prints (counts to verify):
/// `blaze-check priority schedules depth 3 seed 7: <i> schedules (4 threads, <k> steps, budget <r> runs), found at schedule <i>: thread 1 ... panicked: ... an ordering bug of depth 3`
/// `blaze-check priority schedules depth 1 seed 7: <r> schedules (4 threads, <k> steps, budget <r> runs), nothing found`
/// where `r = priority_runs(4, k, 3, 2)`, about `4 * k^2 * 4.61`.
#[test]
fn priority_schedules_find_a_depth_three_bug() {
    let builder = builder();
    let chance = Runs::Chance { nines: 2, cap: 10_000_000 };
    let deep = builder
        .search(Strategy::Priority { depth: 3, runs: chance, seed: 7 }, depth_three)
        .unwrap_or_else(|refused| panic!("{refused}"));
    println!("{deep}");
    let Some(budget) = deep.priority else { panic!("missing priority search budget") };
    assert_eq!(budget.runs, priority_runs(budget.threads, budget.steps, 3, 2));
    let found = deep.found.as_ref().unwrap_or_else(|| panic!("depth 3 missed it: {deep}"));
    assert!(found.what.contains("an ordering bug of depth 3"), "{}", found.what);
    let flat = builder
        .search(
            Strategy::Priority { depth: 1, runs: Runs::Fixed(budget.runs), seed: 7 },
            depth_three,
        )
        .unwrap_or_else(|refused| panic!("{refused}"));
    println!("{flat}");
    assert!(flat.found.is_none(), "depth 1 found it: {flat}");
    assert_eq!(flat.executions, budget.runs, "{flat}");
}

/// The run count for a chance is integer arithmetic: n * k^(d-1) * nines * ln 10, rounded up.
/// Prints nothing.
#[test]
fn priority_runs_follow_the_bound() {
    // 2 threads, depth 1: 2 * 2 * 2.302585093 = 9.21 -> 10.
    assert_eq!(priority_runs(2, 50, 1, 2), 10);
    // 4 threads, 10 steps, depth 3: 400 * 2 * 2.302585093 = 1842.07 -> 1843.
    assert_eq!(priority_runs(4, 10, 3, 2), 1843);
    assert_eq!(priority_runs(8, u32::MAX, 9, 9), u64::MAX);
    assert_eq!(priority_runs(2, 1, u32::MAX, 2), 10);
    assert_eq!(priority_runs(2, 2, u32::MAX, 2), u64::MAX);
}

/// A schedule line of another version or form is refused by name. Prints nothing.
#[test]
fn a_schedule_line_of_another_version_is_refused() {
    let builder = builder();
    let Err(refused) = builder.replay_line("blaze-check schedule v2 0011", || ()) else {
        panic!("accepted an invalid schedule line");
    };
    assert_eq!(refused, Refused::ScheduleVersion { found: "v2".to_owned() });
    let Err(refused) = builder.replay_line("CHECK_REPLAY=0011", || ()) else {
        panic!("accepted an invalid schedule line");
    };
    assert!(matches!(refused, Refused::NotAScheduleLine { .. }), "{refused}");
}

/// (d) The default search is unchanged: `Builder::check` and `Strategy::Dpor` run the same
/// number of executions of `rmws_never_lose_an_update`'s model (tests.rs), counted by the
/// closure's own runs. Prints:
/// `Builder::check: <n> executions; blaze-check bounded DPOR: <n> schedules, nothing found`
/// (n to verify, then to pin here as a literal).
#[test]
fn dpor_explores_what_check_explores() {
    fn rmws(runs: &StdRc<StdCell<u64>>) -> impl Fn() + 'static {
        let runs = StdRc::clone(runs);
        move || {
            runs.set(runs.get() + 1);
            let n = Arc::new(AtomicUsize::new(0));
            let others: Vec<_> = (0..2)
                .map(|_| {
                    let n = n.clone();
                    thread::spawn(move || {
                        n.fetch_add(1, Relaxed);
                    })
                })
                .collect();
            n.fetch_add(1, Relaxed);
            for other in others {
                model_ok(other.join());
            }
            assert_eq!(n.load(Relaxed), 3);
        }
    }
    let builder = builder();
    let by_check = StdRc::new(StdCell::new(0));
    builder.check(rmws(&by_check));
    let by_search = StdRc::new(StdCell::new(0));
    let searched =
        builder.search(Strategy::Dpor, rmws(&by_search)).unwrap_or_else(|refused| panic!("{refused}"));
    println!("Builder::check: {} executions; {searched}", by_check.get());
    assert!(searched.found.is_none(), "{searched}");
    assert_eq!(searched.executions, by_search.get());
    assert_eq!(by_check.get(), by_search.get(), "{searched}");
    assert_eq!(
        by_check.get(),
        RMWS_EXECUTIONS,
        "pin: Builder::check ran {} executions of the rmws model (search: {}); set \
         RMWS_EXECUTIONS to it",
        by_check.get(),
        by_search.get()
    );
}

/// The executions `Builder::check` runs of `rmws_never_lose_an_update`'s model at
/// `max_preemptions = Some(3)`: to be set from the first run's failure message.
const RMWS_EXECUTIONS: u64 = 26;

#[test]
fn a_blocked_main_can_hand_off_to_either_child_without_preemption() {
    fn race() {
        let n = Arc::new(AtomicUsize::new(0));
        let first = {
            let n = n.clone();
            thread::spawn(move || assert_eq!(n.fetch_add(1, Relaxed), 0, "second child won"))
        };
        let second = thread::spawn(move || {
            n.fetch_add(1, Relaxed);
        });
        model_ok(first.join());
        model_ok(second.join());
    }
    let mut builder = builder();
    builder.max_preemptions = Some(0);
    for strategy in [Strategy::Dpor, Strategy::Preemption { bound: 0 }] {
        let run = model_ok(builder.search(strategy, race));
        let Some(found) = run.found else { panic!("missed the second child winning") };
        assert!(found.what.contains("second child won"), "{}", found.what);
    }
}

#[test]
fn replay_cannot_raise_the_branch_budget() {
    use crate::path::Path;

    assert!(Path::replay("{30}!", 1).is_ok());
    assert!(Path::replay("{30}a!", 1).is_err());
    let mut builder = builder();
    builder.max_branches = 0;
    assert!(matches!(
        builder.replay_line("blaze-check schedule v1 .", || ()),
        Err(Refused::BadSchedule { .. })
    ));
}

#[test]
fn replay_requires_a_recorded_branch_limit() {
    use crate::path::{Path, Stuck};

    let mut path = model_ok(Path::replay("a", 1));
    assert!(matches!(path.branch_load(2), Ok(0)));
    assert!(matches!(path.branch_spurious(), Err(Stuck::BadReplay(1, _))));

    let mut builder = builder();
    for limit in [0, 1] {
        builder.max_branches = limit;
        let Some(found) = model_ok(builder.search(Strategy::Dpor, thread::yield_now)).found else {
            panic!("expected a finding");
        };
        let Some(truncated) = found.schedule.strip_suffix('!') else { panic!("missing branch limit") };
        assert!(matches!(
            builder.replay_line(truncated, thread::yield_now),
            Err(Refused::BadSchedule { .. })
        ));
        // A recording carries its own bound, even with a larger local budget.
        builder.max_branches = 10;
        let Some(again) = model_ok(builder.replay_line(&found.schedule, thread::yield_now)).found else {
            panic!("expected a finding");
        };
        assert_eq!(again.what, found.what);
        assert_eq!(again.schedule, found.schedule);
    }
    // The terminal branch of an empty model consumes '.', leaving '!' unused.
    assert!(matches!(
        builder.replay_line("blaze-check schedule v1 .!", || ()),
        Err(Refused::BadSchedule { .. })
    ));
}

#[test]
fn replay_requires_exactly_the_recorded_branches() {
    let builder = builder();
    for trail in ["{27", "..", "1", "a", "@"] {
        let line = format!("blaze-check schedule v1 {trail}");
        assert!(matches!(builder.replay_line(&line, || ()), Err(Refused::BadSchedule { .. })));
    }
    let panic_first = || -> () { panic!("before any switch") };
    let Some(found) = model_ok(builder.search(Strategy::Dpor, panic_first)).found else {
        panic!("expected a finding");
    };
    let Some(again) = model_ok(builder.replay_line(&found.schedule, panic_first)).found else {
        panic!("expected a finding");
    };
    assert_eq!(found.what, again.what);
}

#[test]
fn a_one_step_priority_drop_always_changes_the_winner() {
    use crate::path::{Mark, Mode, Path};

    let mut marks = [Mark::Disabled; crate::MAX_THREADS];
    marks[0] = Mark::Active;
    marks[1] = Mark::Skip;
    let mut path = Path::new(Mode::Explore, None, 1);
    path.random(7, 1, 1);
    let first = path.branch_thread(marks).unwrap_or_else(|_| panic!("one step"));
    path.random(7, 2, 1);
    let dropped = path.branch_thread(marks).unwrap_or_else(|_| panic!("one step"));
    assert_ne!(first, dropped);
}

#[test]
fn unbounded_dpor_can_switch_more_than_255_times() {
    use crate::path::{Mark, Mode, Path};

    let mut path = Path::new(Mode::Explore, None, 300);
    for end in 0..=256 {
        for step in 0..=end {
            let mut marks = [Mark::Disabled; crate::MAX_THREADS];
            marks[step % 2] = Mark::Active;
            marks[1 - step % 2] = Mark::Skip;
            let chosen = path.branch_thread(marks).unwrap_or_else(|_| panic!("branch {step}"));
            let switched = if step != end { 1 } else { 0 };
            assert_eq!(chosen, Some((step + switched) % 2));
        }
        path.backtrack(end, 1 - end % 2);
        assert!(path.step());
    }
}

#[test]
fn bounded_search_reports_branch_exhaustion_before_the_terminal_switch() {
    let mut builder = builder();
    let strategy = Strategy::Preemption { bound: 0 };
    builder.max_branches = 1;
    let exhausted = model_ok(builder.search(strategy, thread::yield_now));
    let Some(found) = exhausted.found else { panic!("missing branch exhaustion") };
    assert!(found.schedule.ends_with('!'));
    builder.max_branches = 2;
    let complete = model_ok(builder.search(strategy, thread::yield_now));
    assert!(complete.found.is_none());
    assert_eq!(complete.executions, 1);
}

#[test]
fn bounded_search_explores_every_yielder_when_none_is_ready() {
    use crate::path::{Mark, Path, schedules::Bounded};

    let mut marks = [Mark::Disabled; crate::MAX_THREADS];
    marks[0] = Mark::Yield;
    marks[1] = Mark::Yield;
    let mut search = Bounded::new(0, Plant::None);
    let mut first = model_ok(Path::prefix("", 1));
    assert!(matches!(first.branch_thread(marks), Ok(Some(0))));
    model_ok(search.absorb(&first));
    assert!(search.next());
    let mut second = model_ok(Path::prefix(search.trail(), 1));
    assert!(matches!(second.branch_thread(marks), Ok(Some(1))));
    model_ok(search.absorb(&second));
    assert!(!search.next());
}

#[test]
fn bounded_search_rejects_new_alternatives_on_a_replayed_prefix() {
    use crate::path::{Mark, Path, schedules::Bounded};

    let mut marks = [Mark::Disabled; crate::MAX_THREADS];
    marks[0] = Mark::Active;
    let mut search = Bounded::new(1, Plant::None);
    let mut first = model_ok(Path::prefix("", 2));
    assert!(matches!(first.branch_thread(marks), Ok(Some(0))));
    assert!(matches!(first.branch_load(2), Ok(0)));
    model_ok(search.absorb(&first));
    assert!(search.next());
    for (other, stores) in [(Mark::Skip, 2), (Mark::Disabled, 3)] {
        marks[1] = other;
        let mut replay = model_ok(Path::prefix(search.trail(), 2));
        assert!(matches!(replay.branch_thread(marks), Ok(Some(0))));
        assert!(matches!(replay.branch_load(stores), Ok(1)));
        assert!(search.absorb(&replay).is_err());
    }
}

#[test]
fn dpor_rejects_a_disappearing_alternative_on_a_replayed_prefix() {
    use crate::path::{Mark, Mode, Path, Stuck};

    let mut marks = [Mark::Disabled; crate::MAX_THREADS];
    marks[0] = Mark::Active;
    marks[1] = Mark::Skip;
    let mut path = Path::new(Mode::Explore, None, 2);
    assert!(path.branch_thread(marks).is_ok());
    assert!(path.branch_spurious().is_ok());
    assert!(path.step());
    marks[1] = Mark::Disabled;
    assert!(matches!(path.branch_thread(marks), Err(Stuck::Nondeterministic(0, _))));
}

#[test]
fn replay_cannot_run_a_yielding_thread_ahead_of_a_runnable_one() {
    use crate::path::{Mark, Path, Stuck};

    let mut marks = [Mark::Disabled; crate::MAX_THREADS];
    marks[0] = Mark::Yield;
    marks[1] = Mark::Active;
    let mut path = model_ok(Path::replay("0", 1));
    assert!(matches!(path.branch_thread(marks), Err(Stuck::BadReplay(0, _))));
}

#[test]
fn backtracking_a_yielder_explores_the_threads_that_can_unblock_it() {
    use crate::path::{Mark, Mode, Path};

    let mut marks = [Mark::Disabled; crate::MAX_THREADS];
    marks[0] = Mark::Active;
    marks[1] = Mark::Yield;
    marks[2] = Mark::Skip;
    let mut path = Path::new(Mode::Explore, Some(1), 1);
    assert!(matches!(path.branch_thread(marks), Ok(Some(0))));
    path.backtrack(0, 1);
    assert!(path.step());
    assert!(matches!(path.branch_thread(marks), Ok(Some(2))));
}

#[test]
fn dpor_rejects_a_change_between_yielded_and_ready_alternatives() {
    use crate::path::{Mark, Mode, Path, Stuck};

    for (before, after) in [(Mark::Yield, Mark::Skip), (Mark::Skip, Mark::Yield)] {
        let mut marks = [Mark::Disabled; crate::MAX_THREADS];
        marks[0] = Mark::Active;
        marks[1] = before;
        let mut path = Path::new(Mode::Explore, None, 2);
        assert!(matches!(path.branch_thread(marks), Ok(Some(0))));
        assert!(path.branch_spurious().is_ok());
        assert!(path.step());
        marks[1] = after;
        assert!(matches!(path.branch_thread(marks), Err(Stuck::Nondeterministic(0, _))));
    }
}

#[test]
fn priority_drops_keep_demoting_past_the_thread_count() {
    use crate::path::{Mark, Mode, Path};

    let mut marks = [Mark::Disabled; crate::MAX_THREADS];
    marks[0] = Mark::Active;
    marks[1] = Mark::Skip;
    let mut path = Path::new(Mode::Explore, None, 12);
    // Sample enough drops to cover all twelve steps with this seed. With two ready
    // threads every drop must reverse the order, even after both have been demoted.
    path.random(7, 512, 12);
    let mut previous = None;
    for step in 1..=12 {
        let winner = path.branch_thread(marks).unwrap_or_else(|_| panic!("step {step}"));
        assert_ne!(winner, previous, "the priority drop at step {step} did not switch");
        previous = winner;
    }
}
