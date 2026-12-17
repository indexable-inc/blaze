//! Litmus tests for Rust atomic ordering, programs with a known race or deadlock,
//! and the checker's own replay and exploration bounds.

use core::{
    cell::Cell as StdCell,
    panic::{AssertUnwindSafe, Location},
    sync::atomic::AtomicU64 as Id,
    time::Duration,
};
use std::{collections::BTreeSet, panic::catch_unwind, sync::Arc as StdArc};

use crate::{
    Builder,
    cell::UnsafeCell,
    linear::{History, Spec},
    model,
    path::{Mode, Path},
    rt::{
        FENCE, Kind, Object, Op, Runtime,
        memory::{self, Value::Bits},
    },
    sync::{
        Arc, Condvar, Mutex, OnceLock, RwLock,
        atomic::{AtomicBool, AtomicI32, AtomicPtr, AtomicU32, AtomicUsize, Ordering, fence},
        lot,
    },
    thread,
};

use Ordering::{AcqRel, Acquire, Relaxed, Release, SeqCst};

/// Keep the model operation at its call site so reports point to the tested schedule.
#[track_caller]
pub(crate) fn model_ok<T, E: core::fmt::Debug>(result: Result<T, E>) -> T {
    match result {
        Ok(value) => value,
        Err(error) => panic!("unexpected model error: {error:?}"),
    }
}

/// Every outcome `f` returns over the model's executions.
fn outcomes<T: Ord + Clone + 'static>(
    builder: &Builder,
    f: impl Fn() -> T + 'static,
) -> BTreeSet<T> {
    let seen = StdArc::new(crate::held::Mutex::new(BTreeSet::new()));
    let into = StdArc::clone(&seen);
    builder.check(move || {
        let out = f();
        into.lock().insert(out);
    });
    let seen = seen.lock().clone();
    seen
}

/// The report of the finding `f` must make.
fn finding(builder: &Builder, f: impl Fn() + 'static) -> String {
    let out = catch_unwind(AssertUnwindSafe(|| builder.check(f)));
    match out {
        Ok(()) => panic!("the model found nothing"),
        Err(panic) => match panic.downcast::<String>() {
            Ok(report) => *report,
            Err(_) => panic!("the model's report is a String"),
        },
    }
}

fn builder() -> Builder {
    let mut builder = Builder::new();
    builder.max_preemptions = Some(3);
    builder.random = None;
    builder.replay = None;
    builder
}

fn store_buffering(store: Ordering, load: Ordering) -> BTreeSet<(u32, u32)> {
    outcomes(&builder(), move || {
        let x = Arc::new(AtomicU32::new(0));
        let y = Arc::new(AtomicU32::new(0));
        let other = {
            let (x, y) = (x.clone(), y.clone());
            thread::spawn(move || {
                y.store(1, store);
                x.load(load)
            })
        };
        x.store(1, store);
        let a = y.load(load);
        let b = model_ok(other.join());
        (a, b)
    })
}

#[test]
fn store_buffering_relaxed_reads_both_old_values() {
    let all = BTreeSet::from([(0, 0), (0, 1), (1, 0), (1, 1)]);
    assert_eq!(store_buffering(Relaxed, Relaxed), all);
    assert_eq!(store_buffering(Release, Acquire), all);
}

#[test]
fn store_buffering_seq_cst_never_reads_both_old_values() {
    assert_eq!(store_buffering(SeqCst, SeqCst), BTreeSet::from([(0, 1), (1, 0), (1, 1)]));
}

#[test]
fn store_buffering_with_seq_cst_fences_never_reads_both_old_values() {
    let seen = outcomes(&builder(), || {
        let x = Arc::new(AtomicU32::new(0));
        let y = Arc::new(AtomicU32::new(0));
        let other = {
            let (x, y) = (x.clone(), y.clone());
            thread::spawn(move || {
                y.store(1, Relaxed);
                fence(SeqCst);
                x.load(Relaxed)
            })
        };
        x.store(1, Relaxed);
        fence(SeqCst);
        let a = y.load(Relaxed);
        (a, model_ok(other.join()))
    });
    assert!(!seen.contains(&(0, 0)), "{seen:?}");
    assert!(seen.contains(&(1, 1)));
}

fn message_passing(flag_store: Ordering, flag_load: Ordering) -> BTreeSet<(bool, u32)> {
    outcomes(&builder(), move || {
        let data = Arc::new(AtomicU32::new(0));
        let flag = Arc::new(AtomicBool::new(false));
        let writer = {
            let (data, flag) = (data.clone(), flag.clone());
            thread::spawn(move || {
                data.store(42, Relaxed);
                flag.store(true, flag_store);
            })
        };
        let seen = flag.load(flag_load);
        let value = data.load(Relaxed);
        model_ok(writer.join());
        (seen, value)
    })
}

#[test]
fn message_passing_release_acquire_publishes() {
    let seen = message_passing(Release, Acquire);
    assert_eq!(seen, BTreeSet::from([(false, 0), (false, 42), (true, 42)]));
}

#[test]
fn message_passing_relaxed_may_read_the_flag_before_the_data() {
    assert!(message_passing(Relaxed, Relaxed).contains(&(true, 0)));
    assert!(message_passing(Release, Relaxed).contains(&(true, 0)));
}

#[test]
fn message_passing_through_fences_publishes() {
    let seen = outcomes(&builder(), || {
        let data = Arc::new(AtomicU32::new(0));
        let flag = Arc::new(AtomicBool::new(false));
        let writer = {
            let (data, flag) = (data.clone(), flag.clone());
            thread::spawn(move || {
                data.store(42, Relaxed);
                fence(Release);
                flag.store(true, Relaxed);
            })
        };
        let seen = flag.load(Relaxed);
        fence(Acquire);
        let value = data.load(Relaxed);
        model_ok(writer.join());
        (seen, value)
    });
    assert!(!seen.contains(&(true, 0)), "{seen:?}");
}

#[test]
fn a_release_sequence_goes_on_through_an_rmw() {
    let seen = outcomes(&builder(), || {
        let data = Arc::new(AtomicU32::new(0));
        let flag = Arc::new(AtomicU32::new(0));
        let writer = {
            let (data, flag) = (data.clone(), flag.clone());
            thread::spawn(move || {
                data.store(42, Relaxed);
                flag.store(1, Release);
            })
        };
        let bumper = {
            let flag = flag.clone();
            thread::spawn(move || {
                flag.fetch_add(1, Relaxed);
            })
        };
        let seen = flag.load(Acquire);
        let value = data.load(Relaxed);
        model_ok(writer.join());
        model_ok(bumper.join());
        (seen, value)
    });
    // 2 is read only after the release store (1) and the RMW on it: the data is published.
    assert!(!seen.contains(&(2, 0)), "{seen:?}");
    assert!(seen.contains(&(1, 0)) || seen.contains(&(1, 42)));
}

#[test]
fn coherence_never_reads_backwards() {
    let seen = outcomes(&builder(), || {
        let x = Arc::new(AtomicU32::new(0));
        let writer = {
            let x = x.clone();
            thread::spawn(move || {
                x.store(1, Relaxed);
                x.store(2, Relaxed);
            })
        };
        let a = x.load(Relaxed);
        let b = x.load(Relaxed);
        model_ok(writer.join());
        (a, b)
    });
    assert!(seen.iter().all(|&(a, b)| a <= b), "{seen:?}");
    assert!(seen.contains(&(0, 2)) && seen.contains(&(1, 1)));
}

#[test]
fn rmws_never_lose_an_update() {
    let seen = outcomes(&builder(), || {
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
        n.load(Relaxed)
    });
    assert_eq!(seen, BTreeSet::from([3]));
}

#[test]
fn a_load_then_store_increment_loses_updates() {
    let seen = outcomes(&builder(), || {
        let n = Arc::new(AtomicI32::new(0));
        let other = {
            let n = n.clone();
            thread::spawn(move || {
                let v = n.load(Relaxed);
                n.store(v + 1, Relaxed);
            })
        };
        let v = n.load(Relaxed);
        n.store(v + 1, Relaxed);
        model_ok(other.join());
        n.load(Relaxed)
    });
    assert_eq!(seen, BTreeSet::from([1, 2]));
}

#[test]
fn compare_exchange_elects_one_winner() {
    let seen = outcomes(&builder(), || {
        let owner = Arc::new(AtomicU32::new(0));
        let other = {
            let owner = owner.clone();
            thread::spawn(move || owner.compare_exchange(0, 2, AcqRel, Acquire).is_ok())
        };
        let mine = owner.compare_exchange(0, 1, AcqRel, Acquire).is_ok();
        let theirs = model_ok(other.join());
        (mine, theirs, owner.load(Relaxed))
    });
    assert_eq!(seen, BTreeSet::from([(true, false, 1), (false, true, 2)]));
}

// Model threads run on the same host thread. Share the tracked cell between
// them without making it Sync. Its shadow is reset by the execution epoch.
std::thread_local! {
    static SHARED: UnsafeCell<u32> = const { UnsafeCell::new(0) };
}

#[test]
fn an_unsynchronized_cell_write_is_a_race() {
    let report = finding(&builder(), || {
        let other = thread::spawn(|| SHARED.with(|cell| cell.with_mut(|_| ())));
        SHARED.with(|cell| cell.with(|_| ()));
        model_ok(other.join());
    });
    assert!(report.contains("data race"), "{report}");
    assert!(report.contains("CHECK_REPLAY="), "{report}");
}

#[test]
fn a_relaxed_flag_does_not_order_a_cell() {
    let report = finding(&builder(), || {
        let flag = Arc::new(AtomicBool::new(false));
        let writer = {
            let flag = flag.clone();
            thread::spawn(move || {
                SHARED.with(|cell| cell.with_mut(|_| ()));
                flag.store(true, Relaxed);
            })
        };
        if flag.load(Relaxed) {
            SHARED.with(|cell| cell.with(|_| ()));
        }
        model_ok(writer.join());
    });
    assert!(report.contains("data race"), "{report}");
}

#[test]
fn a_release_acquire_flag_orders_a_cell() {
    builder().check(|| {
        let flag = Arc::new(AtomicBool::new(false));
        let writer = {
            let flag = flag.clone();
            thread::spawn(move || {
                SHARED.with(|cell| cell.with_mut(|_| ()));
                flag.store(true, Release);
            })
        };
        if flag.load(Acquire) {
            SHARED.with(|cell| cell.with(|_| ()));
        }
        model_ok(writer.join());
        SHARED.with(|cell| cell.with(|_| ()));
    });
}

#[test]
fn a_mutex_orders_a_cell_and_counts_right() {
    let seen = outcomes(&builder(), || {
        let n = Arc::new(Mutex::new(0u32));
        let others: Vec<_> = (0..2)
            .map(|_| {
                let n = n.clone();
                thread::spawn(move || *model_ok(n.lock()) += 1)
            })
            .collect();
        *model_ok(n.lock()) += 1;
        for other in others {
            model_ok(other.join());
        }
        let n = *model_ok(n.lock());
        n
    });
    assert_eq!(seen, BTreeSet::from([3]));
}

#[test]
fn locks_taken_in_opposite_orders_deadlock() {
    let report = finding(&builder(), || {
        let a = Arc::new(Mutex::new(()));
        let b = Arc::new(Mutex::new(()));
        let other = {
            let (a, b) = (a.clone(), b.clone());
            thread::spawn(move || {
                let _b = model_ok(b.lock());
                let _a = model_ok(a.lock());
            })
        };
        {
            let _a = model_ok(a.lock());
            let _b = model_ok(b.lock());
        }
        model_ok(other.join());
    });
    assert!(report.contains("deadlock"), "{report}");
}

#[test]
fn a_rwlock_lets_readers_share_and_orders_writers() {
    let seen = outcomes(&builder(), || {
        let lock = Arc::new(RwLock::new(0u32));
        let writer = {
            let lock = lock.clone();
            thread::spawn(move || *model_ok(lock.write()) += 1)
        };
        let read = *model_ok(lock.read());
        model_ok(writer.join());
        (read, *model_ok(lock.read()))
    });
    assert_eq!(seen, BTreeSet::from([(0, 1), (1, 1)]));
}

#[test]
fn a_condvar_wakes_its_waiter() {
    builder().check(|| {
        let pair = Arc::new((Mutex::new(false), Condvar::new()));
        let notifier = {
            let pair = pair.clone();
            thread::spawn(move || {
                *model_ok(pair.0.lock()) = true;
                pair.1.notify_one();
            })
        };
        let ready = model_ok(pair.1.wait_while(model_ok(pair.0.lock()), |ready| !*ready));
        assert!(*ready);
        drop(ready);
        model_ok(notifier.join());
    });
}

#[test]
fn a_lost_wakeup_is_a_deadlock() {
    let report = finding(&builder(), || {
        let pair = Arc::new((Mutex::new(()), Condvar::new()));
        let notifier = {
            let pair = pair.clone();
            thread::spawn(move || pair.1.notify_one())
        };
        // Waits without a condition: the notify may come first and be lost.
        let guard = model_ok(pair.1.wait(model_ok(pair.0.lock())));
        drop(guard);
        model_ok(notifier.join());
    });
    assert!(report.contains("deadlock"), "{report}");
}

#[test]
fn the_lot_locks_count_right_and_wake_their_waiter() {
    let seen = outcomes(&builder(), || {
        let pair = Arc::new((lot::Mutex::new(0u32), lot::Condvar::new()));
        let others: Vec<_> = (0..2)
            .map(|_| {
                let pair = pair.clone();
                thread::spawn(move || {
                    *pair.0.lock() += 1;
                    pair.1.notify_all();
                })
            })
            .collect();
        let n = {
            let mut n = pair.0.lock();
            pair.1.wait_while(&mut n, |n| *n < 2);
            *n
        };
        for other in others {
            model_ok(other.join());
        }
        n
    });
    assert_eq!(seen, BTreeSet::from([2]));
}

#[test]
fn a_lot_condvar_timed_out_only_while_its_condition_holds() {
    builder().check(|| {
        let pair = Arc::new((lot::Mutex::new(false), lot::Condvar::new()));
        let notifier = {
            let pair = pair.clone();
            thread::spawn(move || {
                *pair.0.lock() = true;
                pair.1.notify_one();
            })
        };
        let mut ready = pair.0.lock();
        let waited = pair.1.wait_while_for(&mut ready, |ready| !*ready, Duration::from_secs(1));
        assert_eq!(waited.timed_out(), !*ready);
        drop(ready);
        model_ok(notifier.join());
    });
}

#[test]
fn a_lost_wakeup_on_a_lot_condvar_is_a_deadlock() {
    let report = finding(&builder(), || {
        let pair = Arc::new((lot::Mutex::new(()), lot::Condvar::new()));
        let notifier = {
            let pair = pair.clone();
            thread::spawn(move || pair.1.notify_one())
        };
        let mut guard = pair.0.lock();
        pair.1.wait(&mut guard);
        drop(guard);
        model_ok(notifier.join());
    });
    assert!(report.contains("deadlock"), "{report}");
}

#[test]
fn a_spin_loop_with_a_hint_ends() {
    builder().check(|| {
        let flag = Arc::new(AtomicBool::new(false));
        let setter = {
            let flag = flag.clone();
            thread::spawn(move || flag.store(true, Release))
        };
        while !flag.load(Acquire) {
            crate::hint::spin_loop();
        }
        model_ok(setter.join());
    });
}

/// Two threads spin, yielding, on a flag a third sets after a step of its own: a yielder waits
/// for every thread that could run when it yielded, so the two cannot hand the run to each
/// other past the setter until the bound on branches.
#[test]
fn two_spinners_let_the_thread_they_wait_for_run() {
    let mut builder = builder();
    builder.max_branches = 400;
    builder.check(|| {
        let flag = Arc::new(AtomicBool::new(false));
        let step = Arc::new(AtomicU32::new(0));
        let setter = {
            let (flag, step) = (flag.clone(), step.clone());
            thread::spawn(move || {
                step.store(1, Relaxed);
                flag.store(true, Release);
            })
        };
        let spinner = {
            let flag = flag.clone();
            thread::spawn(move || {
                while !flag.load(Acquire) {
                    thread::yield_now();
                }
            })
        };
        while !flag.load(Acquire) {
            thread::yield_now();
        }
        assert_eq!(step.load(Relaxed), 1);
        model_ok(setter.join());
        model_ok(spinner.join());
    });
}

#[test]
fn a_spin_loop_without_a_yield_is_a_finding() {
    let mut builder = builder();
    builder.max_branches = 200;
    let report = finding(&builder, || {
        let flag = Arc::new(AtomicBool::new(false));
        let setter = {
            let flag = flag.clone();
            thread::spawn(move || flag.store(true, Release))
        };
        while !flag.load(Acquire) {}
        model_ok(setter.join());
    });
    assert!(report.contains("branches"), "{report}");
}

#[test]
fn park_and_unpark_hand_over_a_token() {
    builder().check(|| {
        let flag = Arc::new(AtomicBool::new(false));
        let main = thread::current();
        let waker = {
            let flag = flag.clone();
            thread::spawn(move || {
                flag.store(true, Release);
                main.unpark();
            })
        };
        while !flag.load(Acquire) {
            thread::park();
        }
        model_ok(waker.join());
    });
}

#[test]
fn a_once_lock_runs_its_initializer_once() {
    let seen = outcomes(&builder(), || {
        let calls = Arc::new(AtomicU32::new(0));
        let cell = Arc::new(OnceLock::new());
        let other = {
            let (calls, cell) = (calls.clone(), cell.clone());
            thread::spawn(move || {
                *cell.get_or_init(|| {
                    calls.fetch_add(1, Relaxed);
                    2u32
                })
            })
        };
        let mine = *cell.get_or_init(|| {
            calls.fetch_add(1, Relaxed);
            1u32
        });
        let theirs = model_ok(other.join());
        assert_eq!(mine, theirs);
        (mine, calls.load(Relaxed))
    });
    assert_eq!(seen, BTreeSet::from([(1, 1), (2, 1)]));
}

crate::thread_local! {
    static COUNT: StdCell<u32> = const { StdCell::new(0) };
}

#[test]
fn each_model_thread_has_its_own_thread_local() {
    builder().check(|| {
        COUNT.set(COUNT.get() + 1);
        let other = thread::spawn(|| {
            COUNT.set(COUNT.get() + 10);
            COUNT.get()
        });
        assert_eq!(model_ok(other.join()), 10);
        assert_eq!(COUNT.get(), 1);
    });
}

#[test]
fn an_atomic_ptr_publishes_what_it_points_to() {
    let seen = outcomes(&builder(), || {
        let owner = Arc::new(AtomicU32::new(0));
        let slot = Arc::new(AtomicPtr::<AtomicU32>::new(core::ptr::null_mut()));
        let writer = {
            let slot = slot.clone();
            let owner = owner.clone();
            thread::spawn(move || {
                owner.store(7, Relaxed);
                slot.store(Arc::as_ptr(&owner).cast_mut(), Release);
            })
        };
        // Joining first would publish the payload even if the swap lost its acquire.
        let ptr = slot.swap(core::ptr::null_mut(), Acquire);
        if !ptr.is_null() {
            assert_eq!(ptr, Arc::as_ptr(&owner).cast_mut());
            assert_eq!(owner.load(Relaxed), 7);
        }
        model_ok(writer.join());
        !ptr.is_null()
    });
    assert_eq!(seen, BTreeSet::from([false, true]));
}

#[test]
fn pointer_cas_compares_addresses_and_returns_the_stored_pointer() {
    builder().check(|| {
        let mut bytes = [0u8; 2];
        let first = bytes.as_mut_ptr();
        let second = first.wrapping_add(1);
        let mut slot = AtomicPtr::new(first);
        let expected = core::ptr::null_mut::<u8>().wrapping_add(first.addr());
        assert_eq!(slot.compare_exchange(expected, second, AcqRel, Acquire), Ok(first));
        assert_eq!(slot.compare_exchange(first, first, AcqRel, Acquire), Err(second));
        *slot.get_mut() = first;
        assert_eq!(slot.load(Relaxed), first);
        assert_eq!(slot.into_inner(), first);
    });
}

#[test]
fn statics_start_again_in_each_execution() {
    let seen = outcomes(&builder(), || {
        static N: AtomicU32 = AtomicU32::new(5);
        let other = thread::spawn(|| {
            N.fetch_add(1, Relaxed);
        });
        let first = N.fetch_add(1, Relaxed);
        model_ok(other.join());
        first
    });
    assert_eq!(seen, BTreeSet::from([5, 6]));
}

#[test]
fn a_finding_replays_from_its_schedule() {
    fn racy() {
        let flag = Arc::new(AtomicBool::new(false));
        let writer = {
            let flag = flag.clone();
            thread::spawn(move || {
                SHARED.with(|cell| cell.with_mut(|_| ()));
                flag.store(true, Relaxed);
            })
        };
        if flag.load(Relaxed) {
            SHARED.with(|cell| cell.with(|_| ()));
        }
        model_ok(writer.join());
    }
    let report = finding(&builder(), racy);
    let Some(schedule) = report
        .split("CHECK_REPLAY=")
        .nth(1)
        .and_then(|rest| rest.split_whitespace().next())
    else {
        panic!("missing schedule in {report}");
    };
    let schedule = schedule.to_owned();
    let mut replay = builder();
    replay.replay = Some(schedule.clone());
    let again = finding(&replay, racy);
    assert!(again.contains("data race"), "{again}");
    assert!(again.contains(&format!("schedule {schedule}")), "{again}");
}

#[test]
fn random_runs_find_the_lost_update() {
    let mut random = builder();
    random.random = Some(200);
    random.seed = 7;
    let report = finding(&random, || {
        let n = Arc::new(AtomicU32::new(0));
        let other = {
            let n = n.clone();
            thread::spawn(move || {
                let v = n.load(Relaxed);
                n.store(v + 1, Relaxed);
            })
        };
        let v = n.load(Relaxed);
        n.store(v + 1, Relaxed);
        model_ok(other.join());
        assert_eq!(n.load(Relaxed), 2);
    });
    assert!(report.contains("random search"), "{report}");
    assert!(report.contains("panicked"), "{report}");
}

#[test]
fn model_runs_with_the_environments_bounds() {
    model(|| {
        let n = Arc::new(AtomicU32::new(0));
        let other = {
            let n = n.clone();
            thread::spawn(move || n.fetch_add(1, Relaxed))
        };
        n.fetch_add(1, Relaxed);
        model_ok(other.join());
        assert_eq!(n.load(Relaxed), 2);
    });
}

#[test]
fn outside_a_model_the_shims_are_std() {
    let n = AtomicU32::new(1);
    assert_eq!(n.fetch_add(2, SeqCst), 1);
    assert_eq!(n.compare_exchange(3, 4, SeqCst, SeqCst), Ok(3));
    let m = Mutex::new(5);
    *model_ok(m.lock()) += 1;
    assert_eq!(*model_ok(m.lock()), 6);
    let cell = OnceLock::new();
    assert_eq!(*cell.get_or_init(|| 9), 9);
    assert_eq!(model_ok(thread::spawn(|| 3).join()), 3);
    COUNT.set(4);
    assert_eq!(COUNT.get(), 4);
}

/// A stack behind a mutex, and its sequential model.
#[derive(Clone, PartialEq, Eq, Hash, Default)]
struct Stack(Vec<u32>);

#[derive(Debug)]
enum StackOp {
    Push(u32),
    Pop,
}

impl Spec for Stack {
    type Op = StackOp;
    type Ret = Option<u32>;

    fn apply(&mut self, op: &StackOp) -> Option<u32> {
        match op {
            StackOp::Push(value) => {
                self.0.push(*value);
                None
            }
            StackOp::Pop => self.0.pop(),
        }
    }
}

#[test]
fn a_locked_stack_is_linearizable() {
    builder().check(|| {
        let stack = Arc::new(Mutex::new(Vec::new()));
        let history = Arc::new(History::<Stack>::new());
        let other = {
            let (stack, history) = (stack.clone(), history.clone());
            thread::spawn(move || {
                history.record(StackOp::Push(1), |_| {
                    model_ok(stack.lock()).push(1);
                    None
                });
                history.record(StackOp::Pop, |_| model_ok(stack.lock()).pop());
            })
        };
        history.record(StackOp::Push(2), |_| {
            model_ok(stack.lock()).push(2);
            None
        });
        history.record(StackOp::Pop, |_| model_ok(stack.lock()).pop());
        model_ok(other.join());
        history.check(Stack::default());
    });
}

/// A counter and its sequential model, for a broken implementation.
#[derive(Clone, PartialEq, Eq, Hash, Default)]
struct Counter(u32);

impl Spec for Counter {
    type Op = ();
    type Ret = u32;

    fn apply(&mut self, (): &()) -> u32 {
        self.0 += 1;
        self.0
    }
}

#[test]
fn a_racy_counter_is_not_linearizable() {
    let report = finding(&builder(), || {
        let n = Arc::new(AtomicU32::new(0));
        let history = Arc::new(History::<Counter>::new());
        let bump = |n: &AtomicU32| {
            let v = n.load(Relaxed) + 1;
            n.store(v, Relaxed);
            v
        };
        let other = {
            let (n, history) = (n.clone(), history.clone());
            thread::spawn(move || history.record((), |()| bump(&n)))
        };
        history.record((), |()| bump(&n));
        model_ok(other.join());
        history.check(Counter::default());
    });
    assert!(report.contains("not linearizable"), "{report}");
}

/// A register and its sequential model.
#[derive(Clone, PartialEq, Eq, Hash, Default)]
struct Register(u32);

#[derive(Debug)]
enum RegisterOp {
    Set(u32),
    Get,
}

impl Spec for Register {
    type Op = RegisterOp;
    type Ret = Option<u32>;

    fn apply(&mut self, op: &RegisterOp) -> Option<u32> {
        match *op {
            RegisterOp::Set(value) => {
                self.0 = value;
                None
            }
            RegisterOp::Get => Some(self.0),
        }
    }
}

/// A relaxed register: a get run after a set returned, on a thread that never synchronized with
/// it, may read the old value (both orders of the two are allowed), so no execution is reported.
#[test]
fn a_history_orders_operations_by_happens_before_not_by_execution() {
    let reads = outcomes(&builder(), || {
        let x = Arc::new(AtomicU32::new(0));
        let history = Arc::new(History::<Register>::new());
        let other = {
            let (x, history) = (x.clone(), history.clone());
            thread::spawn(move || {
                history.record(RegisterOp::Set(1), |_| {
                    x.store(1, Relaxed);
                    None
                })
            })
        };
        let read = history.record(RegisterOp::Get, |_| Some(x.load(Relaxed)));
        model_ok(other.join());
        history.check(Register::default());
        read
    });
    assert_eq!(reads, BTreeSet::from([Some(0), Some(1)]));
}

/// A set ordered before a get through a release and an acquire outside both operations must be
/// seen by it: a register whose set writes elsewhere is a finding.
#[test]
fn a_history_orders_operations_across_threads_through_synchronization() {
    let report = finding(&builder(), || {
        let (x, lost) = (Arc::new(AtomicU32::new(0)), Arc::new(AtomicU32::new(0)));
        let done = Arc::new(AtomicBool::new(false));
        let history = Arc::new(History::<Register>::new());
        let other = {
            let (lost, done, history) = (lost.clone(), done.clone(), history.clone());
            thread::spawn(move || {
                history.record(RegisterOp::Set(1), |_| {
                    lost.store(1, Relaxed);
                    None
                });
                done.store(true, Release);
            })
        };
        if done.load(Acquire) {
            history.record(RegisterOp::Get, |_| Some(x.load(Relaxed)));
        }
        model_ok(other.join());
        history.check(Register::default());
    });
    assert!(report.contains("not linearizable"), "{report}");
}

#[test]
fn a_history_outside_a_model_checks_too() {
    let history = History::<Counter>::new();
    let mut n = 0;
    for _ in 0..3 {
        history.record((), |()| {
            n += 1;
            n
        });
    }
    history.check(Counter::default());
    assert_eq!(history.clear(), Ok(()));
    history.record((), |()| 5);
    assert!(catch_unwind(AssertUnwindSafe(|| history.check(Counter::default()))).is_err());
}

/// A buffer's address for the tracked-bytes tests: only its address matters, and it lives
/// across the model's executions.
fn buffer() -> *const u8 {
    static BUFFER: [u8; 64] = [0; 64];
    BUFFER.as_ptr()
}

#[test]
fn tracked_bytes_published_with_release_acquire_do_not_race() {
    builder().check(|| {
        let published = Arc::new(AtomicUsize::new(0));
        let writer = {
            let published = published.clone();
            thread::spawn(move || {
                crate::cell::write(buffer(), 16);
                published.store(16, Release);
                crate::cell::write(buffer().wrapping_add(16), 16);
                published.store(32, Release);
            })
        };
        let len = published.load(Acquire);
        crate::cell::read(buffer(), len);
        model_ok(writer.join());
    });
}

#[test]
fn tracked_bytes_read_past_what_was_published_race() {
    let report = finding(&builder(), || {
        let published = Arc::new(AtomicUsize::new(0));
        let writer = {
            let published = published.clone();
            thread::spawn(move || {
                crate::cell::write(buffer(), 10);
                published.store(10, Release);
                crate::cell::write(buffer().wrapping_add(10), 6);
            })
        };
        if published.load(Acquire) == 10 {
            crate::cell::read(buffer(), 11);
        }
        model_ok(writer.join());
    });
    assert!(report.contains("data race on the bytes"), "{report}");
}

#[test]
fn tracked_bytes_are_exact_to_the_byte() {
    builder().check(|| {
        crate::cell::write(buffer(), 13);
        let writer = thread::spawn(|| crate::cell::write(buffer().wrapping_add(13), 3));
        crate::cell::read(buffer(), 13);
        model_ok(writer.join());
    });
}

#[test]
fn a_free_not_ordered_after_a_read_is_a_use_after_reclaim() {
    let report = finding(&builder(), || {
        crate::cell::write(buffer(), 8);
        let reader = thread::spawn(|| crate::cell::read(buffer(), 8));
        crate::cell::free(buffer(), 8);
        model_ok(reader.join());
    });
    assert!(report.contains("data race") || report.contains("use after free"), "{report}");
}

#[test]
fn freed_bytes_can_not_be_read_but_can_be_allocated_again() {
    builder().check(|| {
        crate::cell::write(buffer(), 8);
        crate::cell::free(buffer(), 8);
        crate::cell::write(buffer(), 4);
        crate::cell::read(buffer(), 4);
    });
    let report = finding(&builder(), || {
        crate::cell::write(buffer(), 8);
        crate::cell::free(buffer(), 8);
        crate::cell::read(buffer().wrapping_add(4), 2);
    });
    assert!(report.contains("use after free"), "{report}");
    assert!(report.contains("bytes 0..2 of the 2-byte access"), "{report}");
    let report = finding(&builder(), || {
        crate::cell::write(buffer(), 8);
        crate::cell::free(buffer(), 8);
        crate::cell::free(buffer(), 8);
    });
    assert!(report.contains("double free"), "{report}");
}

#[test]
fn the_generator_is_splitmix64() {
    let mut rng = crate::rng::Rng::new(0);
    assert_eq!(rng.next_u64(), 0xE220_A839_7B1D_CDAF);
    assert_eq!(rng.next_u64(), 0x6E78_9E6A_A1B9_65F4);
    assert_eq!(rng.next_u64(), 0x06C4_5D18_8009_454F);
}

#[test]
fn a_schedule_reads_back_as_it_was_written() {
    let path = crate::path::Path::replay("01a0{30}+-.", 100).unwrap_or_else(|why| panic!("{why}"));
    assert_eq!(path.len(), 8);
    assert!(crate::path::Path::replay("01#", 100).is_err());
    assert!(crate::path::Path::replay("01{x}", 100).is_err());
}

#[global_allocator]
static ALLOC: blaze_alloc_count::Counting = blaze_alloc_count::Counting;

/// One schedule point and the operation after it, on a runtime driven directly (thread 0, no
/// coroutines), as `rt::op` does them.
fn point(rt: &mut Runtime, obj: u32, kind: Kind) {
    rt.threads[0].op = Some(Op { obj, kind });
    assert_eq!(rt.schedule(), Ok(false));
    rt.tick();
}

/// An execution of every kind of runtime operation: atomic stores, loads, RMWs, an SC fence, a
/// mutex, a cell and tracked bytes; then the reset to the next execution.
fn one_execution(rt: &mut Runtime, ids: &[Id; 3]) {
    let at = Location::caller();
    rt.begin();
    let x = rt.atomic(&ids[0], Bits(0));
    let lock = rt.mutex(&ids[1]);
    let cell = rt.object(&ids[2], |_| Object::Cell(memory::Cell::new()));
    for round in 0..50 {
        point(rt, x, Kind::Store);
        assert!(rt.store(x, Bits(round), Release, at, Bits(0)).is_ok());
        point(rt, x, Kind::Load);
        assert!(rt.load(x, Acquire, at, Bits(0)).is_ok());
        point(rt, x, Kind::Rmw);
        assert!(rt.rmw(x, AcqRel, Acquire, at, Bits(0), |old| {
            let Bits(old) = old else { unreachable!("numeric store") };
            Some(Bits(old + 1))
        }).is_ok());
        point(rt, FENCE, Kind::Rmw);
        rt.fence(SeqCst);
        point(rt, lock, Kind::Write);
        assert!(rt.mutex_take(lock));
        rt.mutex_release(lock);
        rt.threads[0].op = None;
        assert!(rt.cell_write(cell, at).is_ok());
        assert!(rt.cell_read(cell, at).is_ok());
        assert!(rt.bytes_access(0x2000, 16, at, memory::Bytes::Write).is_ok());
        assert!(rt.bytes_access(0x2004, 8, at, memory::Bytes::Read).is_ok());
    }
    rt.end();
    assert!(!rt.path.step(), "one thread leaves no other execution");
}

/// Once the first execution has sized the runtime's tables, an execution and the reset after
/// it allocate nothing: no schedule point, store, lock, cell or byte access, and no reset.
#[test]
fn an_execution_and_its_reset_allocate_nothing_when_warm() {
    assert!(blaze_alloc_count::installed());
    let ids: [Id; 3] = core::array::from_fn(|_| Id::new(0));
    let mut rt = Runtime::new(Path::new(Mode::Explore, Some(3), 10_000), 2);
    one_execution(&mut rt, &ids);
    let ((), used) = blaze_alloc_count::measure(|| one_execution(&mut rt, &ids));
    assert_eq!(used.allocations, 0, "a warm execution allocated {} bytes", used.bytes);
}

/// The same inside a model, through the shims and the coroutine: once warm, a round of every
/// shim operation allocates nothing.
#[test]
fn a_warm_scheduling_point_allocates_nothing() {
    assert!(blaze_alloc_count::installed());
    let mut builder = builder();
    builder.max_branches = 10_000;
    builder.check(|| {
        static LOCK: Mutex<u32> = Mutex::new(0);
        static RW: RwLock<u32> = RwLock::new(0);
        static CONDVAR: Condvar = Condvar::new();
        let x = AtomicU32::new(0);
        let cell = UnsafeCell::new(0u32);
        let once = OnceLock::new();
        let round = || {
            x.fetch_add(1, AcqRel);
            x.store(x.load(Acquire) + 1, Release);
            fence(SeqCst);
            *model_ok(LOCK.lock()) += 1;
            *model_ok(RW.write()) += 1;
            assert!(*model_ok(RW.read()) > 0);
            CONDVAR.notify_one();
            cell.with_mut(|_| ());
            cell.with(|_| ());
            assert_eq!(*once.get_or_init(|| 7), 7);
            crate::cell::write(buffer(), 16);
            crate::cell::read(buffer(), 8);
            thread::yield_now();
        };
        for _ in 0..200 {
            round();
        }
        let ((), used) = blaze_alloc_count::measure(|| {
            for _ in 0..100 {
                round();
            }
        });
        assert_eq!(used.allocations, 0, "100 warm rounds allocated {} bytes", used.bytes);
    });
}

/// The allocations of a random search of `runs` executions of one model.
fn allocations_of(runs: u64) -> u64 {
    let mut random = builder();
    random.random = Some(runs);
    random.seed = 3;
    random.max_branches = 10_000;
    let ((), used) = blaze_alloc_count::measure(|| {
        random.check(|| {
            static LOCK: Mutex<u32> = Mutex::new(0);
            static FLAG: AtomicBool = AtomicBool::new(false);
            let x = AtomicU32::new(0);
            let cell = UnsafeCell::new(0u32);
            for _ in 0..20 {
                x.fetch_add(1, AcqRel);
                FLAG.store(x.load(Acquire) % 2 == 0, Release);
                *model_ok(LOCK.lock()) += 1;
                cell.with_mut(|_| ());
                crate::cell::write(buffer(), 16);
                crate::cell::read(buffer(), 8);
            }
        });
    });
    used.allocations
}

/// Executions after the first allocate nothing: the explorer's own work between them (the
/// path's buffers, the main job, the runtime's tables) is reused.
#[test]
fn executions_after_the_first_allocate_nothing() {
    assert!(blaze_alloc_count::installed());
    allocations_of(2);
    assert_eq!(allocations_of(50), allocations_of(2));
}

/// Every execution's order of steps, in the order the search ran them.
fn interleavings() -> Vec<Vec<u8>> {
    let log = StdArc::new(crate::held::Mutex::new(Vec::new()));
    let runs = StdArc::new(crate::held::Mutex::new(Vec::new()));
    let (into_log, into_runs) = (log.clone(), runs.clone());
    let mut builder = builder();
    builder.max_preemptions = Some(2);
    builder.check(move || {
        into_log.lock().clear();
        let lock = Arc::new(Mutex::new(0u32));
        let x = Arc::new(AtomicU32::new(0));
        let workers: Vec<_> = (1..3u8)
            .map(|me| {
                let (log, lock, x) = (into_log.clone(), lock.clone(), x.clone());
                thread::spawn(move || {
                    for _ in 0..2 {
                        log.lock().push(me);
                        x.fetch_add(1, AcqRel);
                        log.lock().push(me);
                        *model_ok(lock.lock()) += 1;
                        thread::yield_now();
                    }
                })
            })
            .collect();
        into_log.lock().push(0);
        x.load(Acquire);
        into_log.lock().push(0);
        for worker in workers {
            model_ok(worker.join());
        }
        let trace = into_log.lock().clone();
        into_runs.lock().push(trace);
    });
    let runs = runs.lock().clone();
    runs
}

/// Threads that switch straight to each other run the same executions, in the same order, as
/// when every switch goes through the explorer (the reference for `coro::switch_to`).
#[test]
fn threads_switching_to_each_other_explore_what_the_explorer_does() {
    let direct = interleavings();
    crate::coro::DIRECT.with(|cell| cell.set(false));
    let through = interleavings();
    crate::coro::DIRECT.with(|cell| cell.set(true));
    assert!(direct.len() > 1, "the model has more than one execution");
    assert_eq!(direct, through);
}

#[test]
fn same_thread_plain_store_ends_a_release_sequence() {
    let seen = outcomes(&builder(), || {
        let data = Arc::new(AtomicU32::new(0));
        let flag = Arc::new(AtomicU32::new(0));
        let child = {
            let (data, flag) = (data.clone(), flag.clone());
            thread::spawn(move || {
                data.store(42, Relaxed);
                flag.store(1, Release);
                flag.store(2, Relaxed);
            })
        };
        let pair = (flag.load(Acquire), data.load(Relaxed));
        model_ok(child.join());
        pair
    });
    assert!(!seen.contains(&(1, 0)));
    assert!(seen.contains(&(2, 42)));
    assert!(seen.contains(&(2, 0)));
}

#[test]
fn lot_wait_while_for_max_duration_waits_for_notification_outside_a_model() {
    let lock = lot::Mutex::new(false);
    let condvar = lot::Condvar::new();
    std::thread::scope(|scope| {
        let mut ready = lock.lock();
        scope.spawn(|| {
            *lock.lock() = true;
            condvar.notify_one();
        });
        let result = condvar.wait_while_for(&mut ready, |ready| !*ready, Duration::MAX);
        assert!(!result.timed_out());
        assert!(*ready);
    });
}

#[test]
fn unrelated_sc_fences_do_not_publish_a_cell() {
    let report = finding(&builder(), || {
        let child = thread::spawn(|| {
            fence(SeqCst);
            SHARED.with(|cell| cell.with(|_| ()));
        });
        SHARED.with(|cell| cell.with_mut(|_| ()));
        fence(SeqCst);
        model_ok(child.join());
    });
    assert!(report.contains("data race"), "{report}");
}

#[test]
fn sc_observation_constrains_the_whole_modification_order_prefix() {
    let seen = outcomes(&builder(), || {
        let x = Arc::new(AtomicU32::new(0));
        let other = x.clone();
        let child = thread::spawn(move || {
            other.store(1, Relaxed);
            other.store(2, SeqCst);
            other.store(3, Relaxed);
        });
        let before = x.load(SeqCst);
        let after = x.load(SeqCst);
        model_ok(child.join());
        (before, after)
    });
    assert!(seen.contains(&(2, 3)));
    assert!(seen.iter().all(|(a, b)| a <= b));
}

#[test]
fn failed_cas_can_read_an_older_mismatch() {
    let seen = outcomes(&builder(), || {
        let x = Arc::new(AtomicU32::new(0));
        let flag = Arc::new(AtomicBool::new(false));
        let child = {
            let (x, flag) = (x.clone(), flag.clone());
            thread::spawn(move || {
                x.store(1, Release);
                flag.store(true, Relaxed);
            })
        };
        let pair = (flag.load(Relaxed), x.compare_exchange(1, 2, AcqRel, Acquire));
        model_ok(child.join());
        pair
    });
    assert!(seen.contains(&(true, Err(0))));
    assert!(seen.contains(&(true, Ok(1))));
}

#[test]
fn weak_failure_retries_fetch_update() {
    let seen = outcomes(&builder(), || {
        let x = AtomicU32::new(1);
        let mut calls = 0;
        let result = x.fetch_update(AcqRel, Acquire, |v| {
            calls += 1;
            if calls == 1 { Some(v + 1) } else { None }
        });
        (result, x.load(Relaxed))
    });
    assert_eq!(seen, BTreeSet::from([(Ok(1), 2), (Err(1), 1)]));
}

#[test]
fn coherent_history_survives_more_than_128_stores() {
    let mut b = builder();
    b.max_preemptions = Some(0);
    let seen = outcomes(&b, || {
        let x = Arc::new(AtomicU32::new(0));
        let other = x.clone();
        let reader = thread::spawn(move || other.load(Relaxed));
        for value in 1..=129 {
            x.store(value, Relaxed);
        }
        model_ok(reader.join())
    });
    assert_eq!(seen, (0..=129).collect::<BTreeSet<u32>>());
}

#[test]
fn consecutive_mutable_atomic_borrows_keep_the_edit() {
    builder().check(|| {
        let mut x = AtomicU32::new(1);
        *x.get_mut() = 2;
        assert_eq!(*x.get_mut(), 2);
        assert_eq!(x.into_inner(), 2);
    });
}

#[test]
fn debug_reads_the_modeled_value() {
    static X: AtomicU32 = AtomicU32::new(3);
    X.store(9, Relaxed);
    builder().check(|| assert_eq!(format!("{X:?}"), "3"));
}

#[test]
#[should_panic(expected = "clock exhausted")]
fn clock_rejects_unseen_sentinel() {
    let mut clock = crate::clock::Clock::ZERO;
    clock.set(0, u32::MAX - 1);
    clock.tick(0);
}

#[test]
fn callback_keeps_cell_borrowed_across_spawn() {
    let report = finding(&builder(), || {
        SHARED.with(|cell| {
            cell.with_mut(|_| {
                model_ok(thread::spawn(|| SHARED.with(|other| other.with(|_| ()))).join());
            });
        });
    });
    assert!(report.contains("data race"), "{report}");
}

#[test]
fn completed_callback_allows_cell_transfer() {
    builder().check(|| {
        let cell = UnsafeCell::new(7u32);
        cell.with_mut(|_| ());
        assert_eq!(model_ok(thread::spawn(move || cell.into_inner()).join()), 7);
    });
}

#[test]
fn every_read_guard_excludes_writers() {
    builder().check(|| {
        let lock = RwLock::new(());
        let first = model_ok(lock.read());
        drop(model_ok(lock.read()));
        assert!(lock.try_write().is_err());
        drop(first);
        assert!(lock.try_write().is_ok());
    });
}

#[test]
fn a_reader_does_not_acquire_another_reader() {
    let seen = outcomes(&builder(), || {
        let lock = Arc::new(RwLock::new(AtomicU32::new(0)));
        let flag = Arc::new(AtomicBool::new(false));
        let child = {
            let (lock, flag) = (lock.clone(), flag.clone());
            thread::spawn(move || (flag.load(Relaxed), model_ok(lock.read()).load(Relaxed)))
        };
        model_ok(lock.read()).store(1, Relaxed);
        flag.store(true, Relaxed);
        model_ok(child.join())
    });
    assert!(seen.contains(&(true, 0)));
}

#[test]
fn try_lock_can_race_with_unlock() {
    let seen = outcomes(&builder(), || {
        let lock = Arc::new(Mutex::new(()));
        let guard = model_ok(lock.lock());
        let other = lock.clone();
        let child = thread::spawn(move || other.try_lock().is_ok());
        drop(guard);
        model_ok(child.join())
    });
    assert_eq!(seen, BTreeSet::from([false, true]));
}

#[test]
fn once_lock_retries_after_initializer_unwinds() {
    builder().check(|| {
        let once = OnceLock::new();
        assert!(catch_unwind(AssertUnwindSafe(|| once.get_or_init(|| panic!("retry")))).is_err());
        assert_eq!(*once.get_or_init(|| 3u32), 3);
    });
}

#[test]
fn cloning_once_lock_observes_publication() {
    let seen = outcomes(&builder(), || {
        let once = Arc::new(OnceLock::<u32>::new());
        let other = once.clone();
        let observer = thread::spawn(move || (*other).clone().into_inner());
        model_ok(once.set(7u32));
        model_ok(observer.join())
    });
    assert_eq!(seen, BTreeSet::from([None, Some(7)]));
}

#[test]
fn timed_waits_need_no_notifier() {
    let seen = outcomes(&builder(), || {
        let lock = Mutex::new(());
        let (guard, result) = model_ok(
            Condvar::new().wait_timeout(model_ok(lock.lock()), Duration::from_secs(1)),
        );
        drop(guard);
        result.timed_out()
    });
    assert_eq!(seen, BTreeSet::from([false, true]));
    builder().check(|| {
        let lock = lot::Mutex::new(());
        let mut guard = lock.lock();
        assert!(lot::Condvar::new().wait_while_for(&mut guard, |_| true, Duration::MAX).timed_out());
        thread::park_timeout(Duration::from_secs(1));
    });
}

#[test]
fn notify_one_can_select_either_waiter() {
    let seen = outcomes(&builder(), || {
        let child = thread::spawn(|| ());
        let Some(first) = crate::rt::with(|rt| {
            let c = rt.condvar(&Id::new(0));
            rt.condvar_enqueue(c);
            rt.active = Some(1);
            rt.condvar_enqueue(c);
            rt.active = Some(0);
            model_ok(rt.condvar_notify(c, false));
            !rt.condvar_timeout(c)
        }) else { panic!("missing model runtime") };
        model_ok(child.join());
        first
    });
    assert_eq!(seen, BTreeSet::from([false, true]));
}

#[test]
fn timed_park_can_expire_or_acquire_an_unpark_without_preempting() {
    let mut b = builder();
    b.max_preemptions = Some(0);
    let seen = outcomes(&b, || {
        let flag = Arc::new(AtomicBool::new(false));
        let other = flag.clone();
        let main = thread::current();
        let child = thread::spawn(move || {
            other.store(true, Relaxed);
            main.unpark();
        });
        thread::park_timeout(Duration::from_secs(1));
        // Only consuming the child's token acquires its clock before join.
        let Some(acquired) = crate::rt::with(|rt| rt.threads[0].clock.get(1) != 0) else {
            panic!("missing model runtime");
        };
        let published = flag.load(Relaxed);
        model_ok(child.join());
        (acquired, published)
    });
    assert_eq!(seen, BTreeSet::from([(false, false), (true, true)]));
}

#[test]
fn park_can_return_spuriously_before_unpark() {
    let seen = outcomes(&builder(), || {
        let flag = Arc::new(AtomicBool::new(false));
        let other = flag.clone();
        let main = thread::current();
        let child = thread::spawn(move || {
            other.store(true, Relaxed);
            main.unpark();
        });
        thread::park();
        let value = flag.load(Relaxed);
        model_ok(child.join());
        value
    });
    assert_eq!(seen, BTreeSet::from([false, true]));
}

#[test]
fn first_set_skips_tls_initializer() {
    crate::thread_local! {
        static A: StdCell<u32> = panic!("unexpected initializer");
        static B: core::cell::RefCell<u32> = panic!("unexpected initializer");
    }
    builder().check(|| {
        A.set(3);
        B.set(4);
        assert_eq!(A.get(), 3);
        assert_eq!(B.take(), 4);
    });
}

#[test]
#[should_panic(expected = "unfinished operations")]
fn history_rejects_pending_calls() {
    let history = History::<Counter>::new();
    history.record((), |_| {
        assert_eq!(history.clear(), Err(crate::linear::PendingOperations));
        history.check(Counter::default());
        1
    });
}

#[test]
fn history_rejects_mixed_clocks() {
    let history = History::<Counter>::new();
    history.record((), |_| 1);
    let report = finding(&builder(), move || {
        history.record((), |_| 2);
    });
    assert!(report.contains("clear history between executions"), "{report}");
}

#[test]
fn stale_join_cannot_acquire_reused_thread_id() {
    let slot = StdArc::new(crate::held::Mutex::new(None));
    let save = slot.clone();
    builder().check(move || {
        *save.lock() = Some(thread::spawn(|| 1));
    });
    let report = finding(&builder(), move || {
        let _other = thread::spawn(|| 2);
        let Some(old) = slot.lock().take() else { panic!("missing saved thread") };
        model_ok(old.join());
    });
    assert!(report.contains("joined a thread from another execution"), "{report}");
}

#[cfg(unix)]
#[test]
#[should_panic(expected = "coroutine stack size overflow")]
fn refuse_stack_size_overflow() {
    let mut b = builder();
    b.stack_size = usize::MAX;
    b.check(|| {});
}

#[test]
fn unwind_operations_stay_on_the_panicking_stack() {
    struct Inspect<'a>(&'a Mutex<()>, &'a AtomicU32, &'a OnceLock<u32>);
    impl Drop for Inspect<'_> {
        fn drop(&mut self) {
            self.0.clear_poison();
            let _poison = self.0.is_poisoned();
            let _atomic = format!("{:?}", self.1);
            let _once = OnceLock::clone(self.2);
            thread::yield_now();
        }
    }

    builder().check(|| {
        let lock = Mutex::new(());
        let value = AtomicU32::new(1);
        let once = OnceLock::from(2u32);
        let child = thread::spawn(thread::panicking);
        let Some(before) = crate::rt::with(|rt| rt.path.pos()) else {
            panic!("missing model runtime");
        };
        let panic = catch_unwind(AssertUnwindSafe(|| {
            let _inspect = Inspect(&lock, &value, &once);
            panic!("inspect during unwind");
        }));
        assert!(panic.is_err());
        assert_eq!(crate::rt::with(|rt| rt.path.pos()), Some(before));
        assert!(!model_ok(child.join()));
    });
}

#[test]
fn blocking_park_during_unwind_is_reported_after_the_catch() {
    struct Park;
    impl Drop for Park {
        fn drop(&mut self) {
            thread::park();
        }
    }
    let report = finding(&builder(), || {
        let _caught = catch_unwind(|| {
            let _park = Park;
            panic!("drop the parker");
        });
    });
    assert!(report.contains("cannot block during unwinding"), "{report}");
}

#[test]
fn rejected_condvar_wait_does_not_retry_during_unwind() {
    struct Wait;
    impl Drop for Wait {
        fn drop(&mut self) {
            let lock = lot::Mutex::new(());
            let mut guard = lock.lock();
            lot::Condvar::new().wait_while(&mut guard, |_| true);
        }
    }
    let report = finding(&builder(), || {
        let _caught = catch_unwind(|| {
            let _wait = Wait;
            panic!("drop the waiter");
        });
    });
    assert!(report.contains("cannot block during unwinding"), "{report}");
}

#[test]
fn unwind_unlock_backtracks_to_the_last_safe_operation() {
    let seen = outcomes(&builder(), || {
        let lock = Arc::new(Mutex::new(()));
        let guard = model_ok(lock.lock());
        // The observer inherits the acquisition, so only the release can
        // request a backtrack to the unrelated store after the spawn.
        let other = lock.clone();
        let child = thread::spawn(move || other.is_poisoned());
        let panic = catch_unwind(AssertUnwindSafe(move || {
            let _guard = guard;
            AtomicU32::new(0).store(1, Relaxed);
            panic!("release while unwinding");
        }));
        assert!(panic.is_err());
        model_ok(child.join())
    });
    assert_eq!(seen, BTreeSet::from([false, true]));
}

#[test]
fn clearing_poison_races_with_observers() {
    let seen = outcomes(&builder(), || {
        let lock = Arc::new(Mutex::new(()));
        let panic = catch_unwind(AssertUnwindSafe(|| {
            let _guard = model_ok(lock.lock());
            panic!("poison");
        }));
        assert!(panic.is_err());
        let other = lock.clone();
        let child = thread::spawn(move || other.is_poisoned());
        lock.clear_poison();
        model_ok(child.join())
    });
    assert_eq!(seen, BTreeSet::from([false, true]));
}

#[test]
fn stale_unpark_cannot_signal_a_reused_thread() {
    let slot = StdArc::new(crate::held::Mutex::new(None));
    let save = slot.clone();
    builder().check(move || {
        *save.lock() = Some(thread::current());
    });
    let report = finding(&builder(), move || {
        let Some(old) = slot.lock().take() else { panic!("missing saved thread") };
        old.unpark();
    });
    assert!(report.contains("unpark of a thread from another execution"), "{report}");
}

#[test]
#[should_panic(expected = "zero random runs")]
fn empty_random_search_cannot_claim_success() {
    let mut b = builder();
    b.random = Some(0);
    b.check(|| ());
}

#[test]
fn failed_cas_uses_only_its_failure_order() {
    for failure in [Acquire, Relaxed] {
        let seen = outcomes(&builder(), move || {
            let data = Arc::new(AtomicU32::new(0));
            let flag = Arc::new(AtomicU32::new(0));
            let child = {
                let (data, flag) = (data.clone(), flag.clone());
                thread::spawn(move || {
                    data.store(42, Relaxed);
                    flag.store(1, Release);
                })
            };
            let Err(old) = flag.compare_exchange(2, 3, AcqRel, failure) else {
                panic!("CAS succeeded without a matching store");
            };
            let value = data.load(Relaxed);
            model_ok(child.join());
            (old, value)
        });
        assert!(seen.contains(&(1, 42)));
        assert_eq!(seen.contains(&(1, 0)), failure == Relaxed);
    }
}

#[test]
fn a_later_store_cannot_hide_an_unordered_writer_from_into_inner() {
    builder().check(|| {
        let child = thread::spawn(|| ());
        let Some(()) = crate::rt::with(|rt| {
            let at = Location::caller();
            let obj = rt.atomic(&Id::new(0), Bits(0));
            rt.active = Some(1);
            rt.tick();
            model_ok(rt.store(obj, Bits(1), Relaxed, at, Bits(0)));
            rt.active = Some(0);
            rt.tick();
            model_ok(rt.store(obj, Bits(2), Relaxed, at, Bits(0)));
            let Err(error) = rt.plain_read(obj, at, Bits(2)) else {
                panic!("plain read missed the data race");
            };
            assert!(error.contains("data race"), "{error}");
        }) else { panic!("missing model runtime") };
        model_ok(child.join());
    });
}

#[test]
fn compiler_fences_do_not_publish_to_other_threads() {
    use crate::sync::atomic::compiler_fence;

    let seen = outcomes(&builder(), || {
        let data = Arc::new(AtomicU32::new(0));
        let flag = Arc::new(AtomicBool::new(false));
        let child = {
            let (data, flag) = (data.clone(), flag.clone());
            thread::spawn(move || {
                data.store(42, Relaxed);
                compiler_fence(Release);
                flag.store(true, Relaxed);
            })
        };
        let ready = flag.load(Relaxed);
        compiler_fence(Acquire);
        let value = data.load(Relaxed);
        model_ok(child.join());
        (ready, value)
    });
    assert!(seen.contains(&(true, 0)));
}
