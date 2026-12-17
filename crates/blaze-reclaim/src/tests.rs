use std::{
    sync::{
        Arc, Barrier,
        atomic::{AtomicBool, AtomicPtr, AtomicU64, AtomicUsize, Ordering},
    },
    thread,
    time::{Duration, Instant},
};

use super::{
    Cell, Grace, Guard, Horizon, LATE, Limbo, Local, ManuallyDrop, OUT, PhantomData, SLOTS, begin,
    blocks, claim, enter, in_task, joined, leave, oldest, park, pinned, ptr, scans, unpark,
};

/// Drops set their flag.
struct Dropped(Arc<AtomicBool>);

impl Drop for Dropped {
    fn drop(&mut self) {
        self.0.store(true, Ordering::SeqCst);
    }
}

fn flag() -> Arc<AtomicBool> {
    Arc::new(AtomicBool::new(false))
}

/// Collects until `limbo` is empty. Other tests of this process hold guards of their own, so
/// a grace can take a moment to pass.
fn collect_all(limbo: &mut Limbo) {
    let deadline = Instant::now() + Duration::from_secs(20);
    while !limbo.is_empty() {
        limbo.collect();
        assert!(Instant::now() < deadline, "a grace never passed with no task of this test open");
        thread::yield_now();
    }
}

#[test]
fn collect_passed_tracks_out_of_order_graces() {
    let (g1, g2, g3) = (Grace(1), Grace(2), Grace(3));
    let (first, second, third) = (flag(), flag(), flag());
    let mut limbo = Limbo::new();
    limbo.hold(g3, Dropped(third.clone()));
    limbo.hold(g1, Dropped(first.clone()));
    limbo.hold(g2, Dropped(second.clone()));
    assert_eq!(limbo.min_grace, Some(g1));

    assert!(limbo.collect_passed(Horizon(g1.0)).is_empty());
    assert_eq!((limbo.len(), limbo.min_grace, limbo.held_visits), (3, Some(g1), 0));

    let passed = limbo.collect_passed(Horizon(g2.0));
    assert_eq!(passed.len(), 1);
    assert_eq!((limbo.len(), limbo.min_grace, limbo.held_visits), (2, Some(g2), 3));
    assert!(!first.load(Ordering::SeqCst));
    drop(passed);
    assert!(first.load(Ordering::SeqCst));
    assert!(!second.load(Ordering::SeqCst));
    assert!(!third.load(Ordering::SeqCst));

    assert!(limbo.collect_passed(Horizon(g2.0)).is_empty());
    assert_eq!((limbo.len(), limbo.min_grace, limbo.held_visits), (2, Some(g2), 3));

    drop(limbo.collect_passed(Horizon(g3.0)));
    assert_eq!((limbo.len(), limbo.min_grace), (1, Some(g3)));
    assert!(second.load(Ordering::SeqCst));
    assert!(!third.load(Ordering::SeqCst));

    drop(limbo.collect_passed(Horizon(g3.0 + 1)));
    assert_eq!((limbo.len(), limbo.min_grace), (0, None));
    assert!(third.load(Ordering::SeqCst));
}

#[test]
fn collect_tracks_out_of_order_graces_and_scans_once_when_nonempty() {
    // Epochs start at one, so even another test's pin cannot block this synthetic grace.
    let g1 = Grace(0);
    let pin = enter();
    let g2 = Grace::start();
    let g3 = Grace::start();
    let mut limbo = Limbo::default();
    limbo.hold(g3, ());
    limbo.hold(g1, ());
    limbo.hold(g2, ());
    assert_eq!(limbo.min_grace, Some(g1));
    let before = scans();
    assert_eq!(limbo.collect(), 1);
    assert_eq!((limbo.len(), limbo.min_grace, limbo.held_visits), (2, Some(g2), 3));
    assert_eq!(limbo.collect(), 0);
    assert_eq!((limbo.min_grace, limbo.held_visits), (Some(g2), 3));
    assert_eq!(scans(), before + 2);
    drop(pin);
    collect_all(&mut limbo);
    assert_eq!(limbo.min_grace, None);
    let before = scans();
    assert_eq!(limbo.collect(), 0);
    assert_eq!(scans(), before);
}

#[test]
fn collect_restores_the_remaining_minimum_when_drop_panics() {
    struct PanicOnce(Arc<AtomicUsize>);
    impl Drop for PanicOnce {
        fn drop(&mut self) {
            if self.0.fetch_add(1, Ordering::SeqCst) == 0 {
                panic!("retired destructor failed");
            }
        }
    }

    let pin = enter();
    let earlier = Grace::start();
    let later = Grace::start();
    let calls = Arc::new(AtomicUsize::new(0));
    let mut limbo = Limbo::new();
    limbo.hold(later, ());
    // Only epoch zero is guaranteed to pass even with other tests pinning.
    limbo.hold(Grace(0), PanicOnce(Arc::clone(&calls)));
    limbo.hold(earlier, ());
    let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| limbo.collect()));
    assert!(result.is_err());
    assert_eq!((limbo.len(), limbo.min_grace), (2, Some(earlier)));
    assert_eq!(limbo.collect(), 0);
    drop(pin);
    collect_all(&mut limbo);
    assert_eq!(limbo.min_grace, None);
    drop(limbo);
    assert_eq!(calls.load(Ordering::SeqCst), 1);
}

#[test]
fn pinned_limbo_rejects_each_retirement_in_o1() {
    const N: usize = 20_000;
    let pin = enter();
    let horizon = Horizon::now();
    let before = scans();
    let mut limbo = Limbo::new();
    let live = Arc::new(());
    let first_grace = Grace::start();
    limbo.hold(first_grace, live.clone());
    assert!(limbo.collect_passed(horizon).is_empty());
    for _ in 1..N {
        limbo.retire(live.clone());
        assert!(limbo.collect_passed(horizon).is_empty());
    }
    assert_eq!(scans(), before);
    assert_eq!(limbo.held_visits, 0, "pinned collect_passed must reject in O(1) without walking held");
    assert_eq!(limbo.len(), N);
    assert_eq!(limbo.min_grace, Some(first_grace));
    assert_eq!(Arc::strong_count(&live), N + 1);
    drop(pin);
    collect_all(&mut limbo);
    assert_eq!(Arc::strong_count(&live), 1);
    assert_eq!(limbo.min_grace, None);
    assert!(limbo.held_visits >= N);
}

#[test]
fn a_value_is_kept_while_a_task_that_began_before_its_grace_runs() {
    let (entered, leave) = (Arc::new(Barrier::new(2)), Arc::new(Barrier::new(2)));
    let reader = {
        let (entered, leave) = (entered.clone(), leave.clone());
        thread::spawn(move || {
            let guard = enter();
            entered.wait();
            leave.wait();
            drop(guard);
        })
    };
    entered.wait();
    let dropped = flag();
    let mut limbo = Limbo::new();
    limbo.retire(Dropped(dropped.clone()));
    for _ in 0..100 {
        limbo.collect();
    }
    assert!(!dropped.load(Ordering::SeqCst), "freed under a task that could read it");
    leave.wait();
    joined(reader.join());
    collect_all(&mut limbo);
    assert!(dropped.load(Ordering::SeqCst));
}

#[test]
fn a_task_that_begins_after_a_grace_does_not_hold_it() {
    let mut limbo = Limbo::new();
    let dropped = flag();
    limbo.retire(Dropped(dropped.clone()));
    let (entered, leave) = (Arc::new(Barrier::new(2)), Arc::new(Barrier::new(2)));
    let reader = {
        let (entered, leave) = (entered.clone(), leave.clone());
        thread::spawn(move || {
            let guard = enter();
            entered.wait();
            leave.wait();
            drop(guard);
        })
    };
    entered.wait();
    collect_all(&mut limbo);
    assert!(dropped.load(Ordering::SeqCst), "a later task held an earlier grace");
    leave.wait();
    joined(reader.join());
}

#[test]
fn only_the_outermost_guard_ends_a_task() {
    let outer = enter();
    let inner = enter();
    assert!(in_task());
    drop(inner);
    assert!(in_task(), "a pumped job's end is not its waiter's");
    let grace = Grace::start();
    assert!(!grace.passed(), "this thread is still in the task that began before the grace");
    drop(outer);
    assert!(!in_task());
    let deadline = Instant::now() + Duration::from_secs(20);
    while !grace.passed() {
        assert!(Instant::now() < deadline);
        thread::yield_now();
    }
}

#[test]
fn a_late_tls_destructor_can_nest_and_start_another_task() {
    struct Last(Cell<Option<(Guard, Arc<AtomicBool>)>>);

    impl Drop for Last {
        fn drop(&mut self) {
            let Some((outer, done)) = self.0.take() else { return };
            let mut limbo = Limbo::new();
            limbo.retire(());
            let inner = enter();
            let nested = ptr::eq(outer.slot, inner.slot);
            drop(outer);
            let protected = in_task() && limbo.collect() == 0;
            drop(inner);
            let idle = !in_task();
            let reentered = pinned(in_task);
            let released = LATE.with(|late| late.slot.get().is_none());
            done.store(nested && protected && idle && reentered && released, Ordering::Release);
        }
    }

    std::thread_local! {
        static LAST: Last = const { Last(Cell::new(None)) };
    }
    let done = flag();
    let finished = Arc::clone(&done);
    let worker = thread::spawn(move || {
        // Register LAST first so reverse-order teardown destroys LOCAL first.
        LAST.with(|last| last.0.set(Some((enter(), finished))));
    });
    joined(worker.join());
    assert!(done.load(Ordering::Acquire));
}

#[test]
fn a_task_resumed_on_another_thread_keeps_its_original_epoch() {
    let worker = thread::spawn(|| {
        let guard = enter();
        let slot = guard.slot;
        let epoch = slot.since.load(Ordering::SeqCst);
        // SAFETY: no protected borrows exist. Join transfers the sole guard's
        // slot and park word together for a single resume.
        let Some(word) = (unsafe { park() }) else { panic!("active task") };
        std::mem::forget(guard);
        assert!(!in_task());
        (word, slot, epoch)
    });
    let (word, slot, epoch) = joined(worker.join());

    let mut limbo = Limbo::new();
    limbo.retire(());
    let parked_epoch = slot.since.load(Ordering::SeqCst);
    let collected_while_parked = limbo.collect();
    // SAFETY: join synchronized the handoff. Restore the forgotten guard
    // exactly once on the thread now hosting its task.
    unsafe { unpark(word) };
    let resumed = Guard { slot, _thread: PhantomData };
    assert_ne!(epoch, OUT);
    assert_eq!(parked_epoch, epoch);
    assert_eq!(collected_while_parked, 0);
    assert!(in_task());
    assert_eq!(slot.since.load(Ordering::SeqCst), epoch);
    drop(enter());
    assert!(in_task());
    assert_eq!(limbo.collect(), 0);
    drop(resumed);
    assert!(!in_task());
    assert_eq!(slot.since.load(Ordering::SeqCst), OUT);
    collect_all(&mut limbo);
}

/// A parked task put on a thread that is in a task of its own is refused, and the refusal
/// ends it: its slot stops pinning the epoch it began at, so a grace started after it still
/// passes. Before, the panic came first and the slot pinned that epoch for the process's life.
#[test]
fn a_parked_task_a_busy_thread_refuses_is_ended_not_left_pinning() {
    let worker = thread::spawn(|| {
        let guard = enter();
        // SAFETY: the only guard is abandoned, and join transfers the word once.
        let Some(parked) = (unsafe { park() }) else { panic!("a thread in a task parks it") };
        // The guard went with the task: a job's guard stays on its fiber, never dropped here.
        std::mem::forget(guard);
        parked
    });
    let parked = joined(worker.join());
    let grace = Grace::start();
    let busy = enter();
    // SAFETY: this is the unique word from join; no guard or borrow will be reused.
    let refused = std::panic::catch_unwind(|| unsafe { unpark(parked) });
    assert!(refused.is_err(), "a thread in a task took a parked one");
    assert!(in_task(), "the refusal left this thread's own task");
    drop(busy);
    let deadline = Instant::now() + Duration::from_secs(20);
    while !grace.passed() {
        assert!(Instant::now() < deadline, "the refused parked task still pins its epoch");
        thread::yield_now();
    }
}

#[test]
fn simultaneous_claims_link_and_pin_an_overflow_block() {
    // Hold actual claims with Local's normal teardown without spawning a
    // thread per slot. Only the overflow slot needs to publish an epoch.
    let mut locals: Vec<_> = (0..=SLOTS)
        .map(|_| Local { slot: Cell::new(Some(claim())), depth: Cell::new(0) })
        .collect();
    let Some(index) = locals.iter().position(|local| {
        let Some(slot) = local.slot.get() else { panic!("claimed slot") };
        blocks().skip(1).any(|block| block.slots.iter().any(|s| ptr::eq(s, slot)))
    }) else {
        panic!("more live claims than inline slots");
    };
    let overflow = locals.swap_remove(index);
    let Some(slot) = overflow.slot.get() else { panic!("claimed overflow slot") };
    drop(locals);

    // A concurrent test's older pin must not mask a scan that skips overflow.
    // Release our pin before retrying since that test may be waiting on us.
    let deadline = Instant::now() + Duration::from_secs(20);
    let grace = loop {
        begin(&overflow);
        overflow.depth.set(1);
        let grace = Grace::start();
        let masked = blocks().flat_map(|block| &block.slots).any(|other| {
            let since = other.since.load(Ordering::SeqCst);
            !ptr::eq(other, slot) && since != OUT && since <= grace.0
        });
        if !masked {
            break grace;
        }
        leave(&overflow);
        assert!(Instant::now() < deadline, "could not isolate the overflow pin");
        thread::yield_now();
    };
    let epoch = slot.since.load(Ordering::SeqCst);
    let oldest_pinned = oldest();
    let passed_while_pinned = grace.passed();
    leave(&overflow);
    assert_ne!(epoch, OUT);
    assert_eq!(oldest_pinned, epoch);
    assert!(!passed_while_pinned);
    assert_eq!(slot.since.load(Ordering::SeqCst), OUT);
    let mut limbo = Limbo::new();
    limbo.hold(grace, ());
    collect_all(&mut limbo);
    assert!(grace.passed());
}

#[test]
fn a_thread_that_ends_gives_its_slot_back() {
    for _ in 0..(SLOTS * 3) {
        joined(thread::spawn(|| drop(enter())).join());
    }
    let taken: usize = blocks()
        .map(|block| block.slots.iter().filter(|it| it.taken.load(Ordering::SeqCst)).count())
        .sum();
    assert!(taken < SLOTS * 2, "{taken} slots held after their threads ended");
}

/// Readers swap through a shared pointer while a writer replaces what it points to and frees
/// the old nodes through a limbo. A node is marked freed when dropped; a reader that finds its
/// node marked while still in the task that loaded it has read freed memory.
#[test]
fn readers_never_see_a_node_freed_under_them() {
    struct Node {
        id: usize,
        freed: Arc<Vec<AtomicBool>>,
    }
    impl Drop for Node {
        fn drop(&mut self) {
            self.freed[self.id].store(true, Ordering::SeqCst);
        }
    }
    const NODES: usize = 20_000;
    const READS_PER_GUARD: u64 = 8;
    let freed: Arc<Vec<AtomicBool>> =
        Arc::new((0..NODES).map(|_| AtomicBool::new(false)).collect());
    // If the writer unwinds before all readers join, leak both sets of
    // owners. Dropping a JoinHandle detaches its reader.
    let mut linked = ManuallyDrop::new(Arc::new(Node { id: 0, freed: freed.clone() }));
    let mut limbo = ManuallyDrop::new(Limbo::new());
    let shared = Arc::new(AtomicPtr::new(Arc::as_ptr(&linked).cast_mut()));
    let stop = Arc::new(AtomicBool::new(false));
    struct StopReaders(Arc<AtomicBool>);
    impl Drop for StopReaders {
        fn drop(&mut self) {
            self.0.store(true, Ordering::Release);
        }
    }
    // Also signal detached readers if spawning or writing unwinds.
    let stop_readers = StopReaders(stop.clone());
    let (bad, reads) = (Arc::new(AtomicUsize::new(0)), Arc::new(AtomicU64::new(0)));
    let readers: Vec<_> = (0..4)
        .map(|_| {
            let (shared, stop, freed, bad, reads) =
                (shared.clone(), stop.clone(), freed.clone(), bad.clone(), reads.clone());
            thread::spawn(move || {
                while !stop.load(Ordering::Acquire) {
                    let guard = enter();
                    for _ in 0..READS_PER_GUARD {
                        // SAFETY: acquire sees an initialized Arc::as_ptr. The
                        // writer retains its owner through a post-unlink grace
                        // or until join, and our guard spans the read.
                        let node = unsafe { &*shared.load(Ordering::Acquire) };
                        let id = node.id;
                        thread::yield_now();
                        if freed[id].load(Ordering::SeqCst) {
                            bad.fetch_add(1, Ordering::SeqCst);
                        }
                    }
                    drop(guard);
                    reads.fetch_add(READS_PER_GUARD, Ordering::Release);
                }
            })
        })
        .collect();
    while reads.load(Ordering::Acquire) == 0 {
        thread::yield_now();
    }
    for id in 1..NODES {
        let new = ManuallyDrop::new(Arc::new(Node { id, freed: freed.clone() }));
        let previous = shared.swap(Arc::as_ptr(&new).cast_mut(), Ordering::AcqRel);
        assert_eq!(previous, Arc::as_ptr(&linked).cast_mut());
        let old = std::mem::replace(&mut linked, new);
        limbo.hold(Grace::start(), ManuallyDrop::into_inner(old));
        if id % 64 == 0 {
            limbo.collect();
        }
    }
    drop(stop_readers);
    for reader in readers {
        joined(reader.join());
    }
    let mut limbo = ManuallyDrop::into_inner(limbo);
    let linked = ManuallyDrop::into_inner(linked);
    collect_all(&mut limbo);
    assert_eq!(bad.load(Ordering::SeqCst), 0, "a node was freed while a task read it");
    assert!(reads.load(Ordering::Relaxed) > 0);
    drop(linked);
    assert!(freed.iter().all(|it| it.load(Ordering::SeqCst)), "every node was freed in the end");
}
