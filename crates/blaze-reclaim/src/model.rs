//! Model tests (docs/plan/design/model-checker.md) of the slots, `enter`/`Guard`, `Grace`,
//! `Horizon` and `Limbo`, from 2 or 3 threads under every interleaving to the preemption bound and every
//! value C11 lets a load read. A retired value holds a tracked cell its readers read and its
//! drop writes, so a free not ordered after a read is a data race the checker reports. What
//! reclaim promises is one-sided (a grace may pass later than it could, never earlier), so these
//! check it with asserts and the race check rather than a sequential model.

use std::{mem::ManuallyDrop, sync::Arc};

use blaze_check::{cell::UnsafeCell, hint, model, sync::lot::Mutex, thread};

use super::{Grace, Horizon, LOCAL, Limbo, blocks, enter, joined};
use crate::sync::atomic::{AtomicPtr, AtomicU32, AtomicUsize, Ordering};

/// A value behind a shared pointer: readers read `n` in their tasks, its drop writes it.
struct Node {
    n: UnsafeCell<u64>,
    drops: Arc<AtomicUsize>,
}

// SAFETY: shared accesses only read the tracked cell. Only Drop, with
// exclusive access, writes it. The shared drop counter is atomic.
unsafe impl Sync for Node {}

impl Node {
    // A failed join or writer panic must leave published nodes alive. Only
    // transfer ownership into a protected limbo or after joining the reader.
    fn new(n: u64, drops: &Arc<AtomicUsize>) -> ManuallyDrop<Arc<Node>> {
        ManuallyDrop::new(Arc::new(Node { n: UnsafeCell::new(n), drops: Arc::clone(drops) }))
    }

    fn n(&self) -> u64 {
        // SAFETY: with supplies the initialized cell's aligned pointer for this
        // callback. The shared borrow excludes Drop, its only writer.
        self.n.with(|n| unsafe { *n })
    }
}

impl Drop for Node {
    fn drop(&mut self) {
        *self.n.get_mut() = u64::MAX;
        self.drops.fetch_add(1, Ordering::Relaxed);
    }
}

/// One task of this thread, reading what `shared` points to.
fn read(shared: &AtomicPtr<Node>) -> u64 {
    let guard = enter();
    // SAFETY: acquire sees a published Arc::as_ptr. The current owner lives
    // through join and the retired owner waits for this guard's grace.
    let n = unsafe { &*shared.load(Ordering::Acquire) }.n();
    drop(guard);
    n
}

/// Links `new` in place of what `shared` points to and retires the old one.
fn unlink(shared: &AtomicPtr<Node>, old: ManuallyDrop<Arc<Node>>, new: &Arc<Node>, limbo: &mut Limbo) {
    let previous = shared.swap(Arc::as_ptr(new).cast_mut(), Ordering::AcqRel);
    assert_eq!(previous, Arc::as_ptr(&old).cast_mut());
    limbo.hold(Grace::start(), ManuallyDrop::into_inner(old));
}

/// The writer's side after its reader ended: the grace has passed, the unlinked node was freed
/// once, and the linked one is freed here.
fn settle(linked: ManuallyDrop<Arc<Node>>, limbo: ManuallyDrop<Limbo>, drops: &AtomicUsize) {
    let linked = ManuallyDrop::into_inner(linked);
    let mut limbo = ManuallyDrop::into_inner(limbo);
    limbo.collect();
    assert!(limbo.is_empty(), "a grace outlived every task");
    assert_eq!(drops.load(Ordering::Relaxed), 1, "the unlinked node was freed once");
    drop(linked);
    assert_eq!(drops.load(Ordering::Relaxed), 2);
}

/// A reader that loaded a node before the writer unlinked it reads it whole: the writer's
/// limbo frees it only once the reader's task has ended.
#[test]
fn model_a_value_outlives_the_task_that_read_it() {
    model(|| {
        let drops = Arc::new(AtomicUsize::new(0));
        let old = Node::new(1, &drops);
        let shared = Arc::new(AtomicPtr::new(Arc::as_ptr(&old).cast_mut()));
        let reader = {
            let shared = Arc::clone(&shared);
            thread::spawn(move || read(&shared))
        };
        let mut limbo = ManuallyDrop::new(Limbo::new());
        let linked = Node::new(2, &drops);
        unlink(&shared, old, &linked, &mut limbo);
        limbo.collect();
        let n = joined(reader.join());
        assert!(n == 1 || n == 2, "a reader read {n}");
        settle(linked, limbo, &drops);
    });
}

/// A reader's next task keeps the reads of its last one ordered before a writer that sees the
/// new task's epoch and frees what they read.
#[test]
fn model_a_readers_next_task_keeps_its_last_one_ordered() {
    model(|| {
        let drops = Arc::new(AtomicUsize::new(0));
        let old = Node::new(1, &drops);
        let shared = Arc::new(AtomicPtr::new(Arc::as_ptr(&old).cast_mut()));
        let reader = {
            let shared = Arc::clone(&shared);
            thread::spawn(move || {
                let n = read(&shared);
                drop(enter());
                n
            })
        };
        let mut limbo = ManuallyDrop::new(Limbo::new());
        let linked = Node::new(2, &drops);
        unlink(&shared, old, &linked, &mut limbo);
        limbo.collect();
        let n = joined(reader.join());
        assert!(n == 1 || n == 2, "a reader read {n}");
        settle(linked, limbo, &drops);
    });
}

/// A thread in a task until both are: gives the address of its slot.
fn meet(entered: Arc<AtomicU32>) -> impl FnOnce() -> usize + Send + 'static {
    move || {
        let guard = enter();
        entered.fetch_add(1, Ordering::AcqRel);
        while entered.load(Ordering::Acquire) < 2 {
            hint::spin_loop();
        }
        let slot = LOCAL.with(|local| local.slot.get());
        drop(guard);
        let Some(slot) = slot else {
            panic!("a thread in a task has a slot");
        };
        core::ptr::from_ref(slot).addr()
    }
}

/// Two threads in tasks at once hold two slots, and each gives its slot back when it ends.
#[test]
fn model_threads_in_tasks_at_once_hold_different_slots() {
    model(|| {
        let entered = Arc::new(AtomicU32::new(0));
        let a = thread::spawn(meet(Arc::clone(&entered)));
        let b = thread::spawn(meet(Arc::clone(&entered)));
        let (a, b) = (joined(a.join()), joined(b.join()));
        assert_ne!(a, b, "two threads in tasks at once share a slot");
        let taken = blocks()
            .flat_map(|block| &block.slots)
            .filter(|slot| slot.taken.load(Ordering::Acquire))
            .count();
        assert_eq!(taken, 0, "a slot is still taken after its thread ended");
    });
}

/// What the writers of tls_cache's tables share: values each retired under the table's lock,
/// with the grace it started there.
type Retired = Mutex<Vec<(Grace, Arc<Node>)>>;

/// T4's fix (v2-spinstuck.md): a writer takes its `Horizon` before it locks the limbo, so the
/// scan of every slot is out from under the lock, and frees by it under the lock what another
/// writer retired there meanwhile. A grace that writer started after the horizon was taken must
/// not count as passed: a reader may have entered after the scan, unseen by it, and loaded the
/// value before the other writer unlinked it. Reader, unlinker and freer are three threads; a
/// free not ordered after the reader's read is a race the checker reports.
///
/// Both halves of `Horizon::now` are load-bearing here: without the `min` with the epoch, a scan
/// that found no thread in a task passes every grace; with the epoch loaded after the scan, a
/// grace started between the two is passed although the scan never saw its reader.
#[test]
fn model_a_horizon_taken_before_a_lock_frees_nothing_retired_after_it() {
    model(|| {
        let drops = Arc::new(AtomicUsize::new(0));
        let old = Node::new(1, &drops);
        let shared = Arc::new(AtomicPtr::new(Arc::as_ptr(&old).cast_mut()));
        // Reserve the single entry before publication and keep the list
        // alive even if the coordinator unwinds before the reader joins.
        let retired: ManuallyDrop<Arc<Retired>> =
            ManuallyDrop::new(Arc::new(Mutex::new(Vec::with_capacity(1))));
        let reader = {
            let shared = Arc::clone(&shared);
            thread::spawn(move || read(&shared))
        };
        let unlinker = {
            let (shared, retired, drops) =
                (Arc::clone(&shared), Arc::clone(&retired), Arc::clone(&drops));
            thread::spawn(move || {
                let linked = Node::new(2, &drops);
                let previous = shared.swap(Arc::as_ptr(&linked).cast_mut(), Ordering::AcqRel);
                assert_eq!(previous, Arc::as_ptr(&old).cast_mut());
                let mut retired = retired.lock();
                retired.push((Grace::start(), ManuallyDrop::into_inner(old)));
                linked
            })
        };
        let horizon = Horizon::now();
        retired.lock().retain(|&(grace, _)| !horizon.passed(grace));
        let n = joined(reader.join());
        assert!(n == 1 || n == 2, "a reader read {n}");
        let linked = ManuallyDrop::into_inner(joined(unlinker.join()));
        let retired = ManuallyDrop::into_inner(retired);
        // Every task has ended: what is left is freed, and so is the node still linked.
        retired.lock().clear();
        assert_eq!(drops.load(Ordering::Relaxed), 1, "the unlinked node was freed once");
        drop(linked);
        assert_eq!(drops.load(Ordering::Relaxed), 2);
    });
}

#[test]
fn model_guards_survive_both_tls_drop_orders() {
    struct Last(core::cell::Cell<Option<super::Guard>>);

    impl Drop for Last {
        fn drop(&mut self) {
            let Some(outer) = self.0.take() else { return };
            let grace = Grace::start();
            let inner = enter();
            assert!(core::ptr::eq(inner.slot, outer.slot));
            drop(outer);
            // SAFETY: suspend the only task and resume immediately on the same thread.
            let Some(word) = (unsafe { super::park() }) else { panic!("late task is active") };
            assert!(!super::in_task());
            assert!(!grace.passed());
            // SAFETY: the unique word has not been consumed and the thread is idle.
            unsafe { super::unpark(word) };
            drop(inner);
            assert!(grace.passed());
            assert!(super::pinned(super::in_task));
        }
    }

    blaze_check::thread_local! {
        static LAST: Last = const { Last(core::cell::Cell::new(None)) };
    }
    for register_first in [true, false] {
        model(move || {
            if register_first {
                LAST.with(|_| ());
            }
            let guard = enter();
            LAST.with(|last| last.0.set(Some(guard)));
        });
    }
}
