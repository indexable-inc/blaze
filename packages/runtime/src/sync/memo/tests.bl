//! [`Memo`]'s proofs.
//!
//! - `plain` (a plain build): a value computed once and read in place at one address; a failure
//!   not kept; the bound refused by name; a racing loser gets the winner's value, and a loser
//!   that disagrees panics naming the memo; on 8 threads over overlapping keys every reader of a
//!   key gets one address, no key is computed more than once an asker, and every value is dropped
//!   once; the purity bound accepts a closure over `&str` and refuses one over a `Cell`, an
//!   atomic or a `&mut` (a probe of [`Immutable`], each acceptance beside its refused control).
//! - `model` (only under `--cfg blaze_check`): two model threads ask two keys in opposite
//!   orders of one core; under every interleaving blaze-check explores, every reader of a key
//!   gets one entry, a key is computed at most once an asker, a re-ask after both computes
//!   nothing, and the search explored more than one execution. Controls, each a planted bug the
//!   search must find ([`MemoPlant`]): a publish that overwrites the winner (two readers, two
//!   entries), a slot published Relaxed (an entry read before its bytes are ordered), and a
//!   compute run under the writer lock (a compute that asks another key of its shard waits on
//!   itself: a deadlock).

use super::MemoPlant;

/// The tests' writer lock (D64): std's on real threads, blaze-check's under the model, as
/// blaze-hash's tests have it.
pub(super) enum TestLock {}

#[cfg(not(blaze_check))]
#[expect(clippy::disallowed_types, reason = "a test's lock: the shipped memo takes blaze-core's named MapLock")]
// SAFETY: std's mutex: one guard at a time, each lock's writes before its next guard.
unsafe impl blaze_hash::shared::ShardLock for TestLock {
    type Lock<T> = std::sync::Mutex<T>;
    type Guard<'a, T: 'a> = std::sync::MutexGuard<'a, T>;

    fn new<T>(_name: &'static str, value: T) -> std::sync::Mutex<T> {
        std::sync::Mutex::new(value)
    }

    fn lock<T>(lock: &std::sync::Mutex<T>) -> std::sync::MutexGuard<'_, T> {
        lock.lock().unwrap_or_else(std::sync::PoisonError::into_inner)
    }
}

#[cfg(blaze_check)]
// SAFETY: the model checker's mutex, which it explores as a mutex.
unsafe impl blaze_hash::shared::ShardLock for TestLock {
    type Lock<T> = blaze_check::sync::Mutex<T>;
    type Guard<'a, T: 'a> = blaze_check::sync::MutexGuard<'a, T>;

    fn new<T>(_name: &'static str, value: T) -> blaze_check::sync::Mutex<T> {
        blaze_check::sync::Mutex::new(value)
    }

    fn lock<T>(lock: &blaze_check::sync::Mutex<T>) -> blaze_check::sync::MutexGuard<'_, T> {
        lock.lock().unwrap_or_else(|poisoned| poisoned.into_inner())
    }
}

/// The plants, named so the model's controls read as their bug.
const _: [MemoPlant; 4] = [MemoPlant::None, MemoPlant::OverwriteOnPublish, MemoPlant::LockAcrossCompute, MemoPlant::RelaxedPublish];

#[cfg(not(blaze_check))]
mod plain {
    use std::{
        sync::{
            Arc,
            atomic::{AtomicU32, AtomicUsize, Ordering},
        },
        thread,
        vec::Vec as StdVec,
    };

    use core::{cell::Cell, marker::PhantomData, ptr};

    use blaze_own::{SharedAlloc, planted::NoPlant};

    use super::TestLock;
    use crate::sync::memo::{Agree, Core, Immutable, Memo, MemoError, MemoOpts, MemoTryError};

    fn shared() -> SharedAlloc<'static> {
        blaze_own::testing::heap().shared()
    }

    fn memo(most: usize) -> Memo<u32, u64, SharedAlloc<'static>> {
        Memo::new(MemoOpts { name: "test.memo", alloc: shared(), most, agree: Agree::By(PartialEq::eq) })
    }

    /// Prints `test sync::memo::tests::plain::a_value_is_computed_once_and_read_in_place ... ok`.
    #[test]
    fn a_value_is_computed_once_and_read_in_place() {
        let memo = memo(16);
        assert_eq!(memo.get(&3), None);
        let first = memo.get_or_compute(3, |key: &u32| u64::from(*key) * 10).expect("room for one key");
        assert_eq!(*first, 30);
        let again = memo.get_or_compute(3, |_: &u32| -> u64 { panic!("computed a second time") }).expect("kept");
        assert!(ptr::eq(first, again), "a second ask got another entry");
        assert_eq!(memo.get(&3).map(|value| value as *const u64), Some(first as *const u64));
        assert_eq!(memo.len(), 1);
    }

    /// Prints `test sync::memo::tests::plain::a_failure_is_not_kept ... ok`.
    #[test]
    fn a_failure_is_not_kept() {
        let memo = memo(16);
        let failed = memo.get_or_try_compute(5, |_: &u32| Err::<u64, &str>("the row did not read"));
        assert_eq!(failed, Err(MemoTryError::Failed("the row did not read")));
        assert_eq!(memo.get(&5), None, "a failure was kept");
        assert!(memo.is_empty());
        assert_eq!(memo.get_or_try_compute(5, |_: &u32| Ok::<u64, &str>(50)), Ok(&50));
    }

    /// Prints `test sync::memo::tests::plain::past_its_bound_a_new_key_is_refused_by_name ... ok`.
    #[test]
    fn past_its_bound_a_new_key_is_refused_by_name() {
        let memo = memo(2);
        for key in 0..2 {
            memo.get_or_compute(key, |key: &u32| u64::from(*key)).expect("within the bound");
        }
        assert_eq!(memo.get_or_compute(9, |key: &u32| u64::from(*key)), Err(MemoError::Full { memo: "test.memo", most: 2 }));
        // A kept key is still answered at the bound.
        assert_eq!(memo.get_or_compute(1, |_: &u32| -> u64 { panic!("recomputed") }), Ok(&1));
    }

    type TestCore<V> = Core<u32, V, SharedAlloc<'static>, TestLock, 4>;

    fn test_core<V>(agree: Agree<V>) -> TestCore<V> {
        Core::new(MemoOpts { name: "test.core", alloc: shared(), most: 1 << 12, agree })
    }

    /// A racer publishes the key while this asker computes it (the nested ask stands for the
    /// other thread): the asker gets the racer's entry. Prints
    /// `test sync::memo::tests::plain::a_racing_loser_gets_the_winners_entry ... ok`.
    #[test]
    fn a_racing_loser_gets_the_winners_entry() {
        let core = test_core::<u64>(Agree::By(PartialEq::eq));
        let got = core
            .get_or_try_compute_planted(
                7,
                |key| {
                    let racer = core.get_or_try_compute_planted(*key, |_| Ok::<u64, ()>(70), NoPlant).expect("the racer publishes");
                    assert_eq!(*racer, 70);
                    Ok::<u64, ()>(70)
                },
                NoPlant,
            )
            .expect("the loser gets the winner's value");
        assert!(ptr::eq(got, core.get(&7).expect("published")), "the loser's own entry was kept");
        assert_eq!(core.len(), 1);
    }

    /// The same race with a compute that is not pure: the two values differ, and the memo
    /// panics naming itself. Its control is the test above (equal values: no panic).
    #[test]
    #[should_panic(expected = "blaze_runtime::sync::Memo test.core: two computations of one key gave different values")]
    fn a_racing_loser_that_disagrees_panics_naming_the_memo() {
        let core = test_core::<u64>(Agree::By(PartialEq::eq));
        let _ = core.get_or_try_compute_planted(
            7,
            |key| {
                let _ = core.get_or_try_compute_planted(*key, |_| Ok::<u64, ()>(70), NoPlant);
                Ok::<u64, ()>(71)
            },
            NoPlant,
        );
    }

    /// Counts its drops, so a test sees every value dropped once.
    struct Counted(u32, Arc<AtomicUsize>);

    impl Drop for Counted {
        fn drop(&mut self) {
            self.1.fetch_add(1, Ordering::Relaxed);
        }
    }

    /// Eight threads ask 64 keys each, in different orders, past several table copies. Prints
    /// `test sync::memo::tests::plain::threads_over_overlapping_keys_read_one_entry_a_key ... ok`.
    #[test]
    fn threads_over_overlapping_keys_read_one_entry_a_key() {
        const THREADS: usize = 8;
        const KEYS: u32 = 64;
        let drops = Arc::new(AtomicUsize::new(0));
        let computes: StdVec<AtomicU32> = (0..KEYS).map(|_| AtomicU32::new(0)).collect();
        let made = {
            let core = test_core::<Counted>(Agree::By(|a: &Counted, b: &Counted| a.0 == b.0));
            let seen: StdVec<StdVec<usize>> = thread::scope(|scope| {
                let workers: StdVec<_> = (0..THREADS)
                    .map(|t| {
                        let (core, computes, drops) = (&core, &computes, &drops);
                        scope.spawn(move || {
                            let mut at = StdVec::new();
                            for step in 0..KEYS {
                                let key = (step * 7 + u32::try_from(t).expect("few threads") * 13) % KEYS;
                                let value = core
                                    .get_or_try_compute_planted(
                                        key,
                                        |key| {
                                            computes[usize::try_from(*key).expect("a small key")].fetch_add(1, Ordering::Relaxed);
                                            Ok::<Counted, ()>(Counted(*key, Arc::clone(drops)))
                                        },
                                        NoPlant,
                                    )
                                    .expect("room for every key");
                                assert_eq!(value.0, key);
                                at.push((key, value as *const Counted as usize));
                            }
                            at.sort_unstable();
                            at.into_iter().map(|(_, address)| address).collect()
                        })
                    })
                    .collect();
                workers.into_iter().map(|worker| worker.join().expect("a worker ends")).collect()
            });
            for reader in &seen[1..] {
                assert_eq!(reader, &seen[0], "two readers of one key got two entries");
            }
            for (key, count) in computes.iter().enumerate() {
                let count = count.load(Ordering::Relaxed);
                assert!((1..=8).contains(&count), "key {key} was computed {count} times by {THREADS} askers");
            }
            // After every asker: a re-ask computes nothing.
            for key in 0..KEYS {
                let again = core.get_or_try_compute_planted(key, |_| -> Result<Counted, ()> { panic!("recomputed {key}") }, NoPlant);
                assert!(again.is_ok());
            }
            assert_eq!(core.len(), usize::try_from(KEYS).expect("few keys"));
            computes.iter().map(|count| blaze_int::idx(count.load(Ordering::Relaxed))).sum::<usize>()
        };
        // Every value made, kept or lost, is dropped once: losers at their race, the kept at
        // the memo's drop.
        assert_eq!(drops.load(Ordering::Relaxed), made);
    }

    /// Whether `T` is [`Immutable`], by autoref: the first method found is `Yes`'s when the
    /// bound holds, else `No`'s.
    struct Probe<T: ?Sized>(PhantomData<T>);

    trait Yes {
        fn immutable(&self) -> bool {
            true
        }
    }

    impl<T: Immutable + ?Sized> Yes for Probe<T> {}

    trait No {
        fn immutable(&self) -> bool {
            false
        }
    }

    impl<T: ?Sized> No for &Probe<T> {}

    fn probe<T>(_: &T) -> Probe<T> {
        Probe(PhantomData)
    }

    fn sets_cell(seen: &Cell<u32>) -> impl Fn(&u32) + '_ {
        move |key: &u32| seen.set(*key)
    }

    fn bumps_atomic(count: &AtomicU32) -> impl Fn(&u32) -> u32 + '_ {
        move |_: &u32| count.fetch_add(1, Ordering::Relaxed)
    }

    fn pushes_through_mut(held: &mut StdVec<u32>) -> impl FnMut(&u32) + '_ {
        move |key: &u32| held.push(*key)
    }

    /// Prints `test sync::memo::tests::plain::the_purity_bound_accepts_only_closures_over_immutable_captures ... ok`.
    #[test]
    fn the_purity_bound_accepts_only_closures_over_immutable_captures() {
        let text: &str = "#![blaze::comptime]";
        let rows: &[u64] = &[1, 2, 3];
        let over_text = move |_: &u32| text.len();
        let over_rows = move |key: &u32| rows.iter().filter(|row| **row > u64::from(*key)).count();
        assert!((&probe(&over_text)).immutable(), "a closure over `&str` was refused");
        assert!((&probe(&over_rows)).immutable(), "a closure over `&[u64]` was refused");

        // The refused controls are made by other functions: a closure of this body has its
        // captures inferred only after the body is typed, so at the probe `{closure}:
        // Immutable` is undecided, `Yes` is kept and picked, and the bound then fails (E0277),
        // in rustc as in blaze. An opaque type's hidden closure was typed in its own body, and
        // its auto traits leak to this one decided.
        let seen = Cell::new(0u32);
        let over_cell = sets_cell(&seen);
        let count = AtomicU32::new(0);
        let over_atomic = bumps_atomic(&count);
        let mut held: StdVec<u32> = StdVec::new();
        let over_mut = pushes_through_mut(&mut held);
        assert!(!(&probe(&over_cell)).immutable(), "a closure over a `Cell` was taken as pure");
        assert!(!(&probe(&over_atomic)).immutable(), "a closure over an atomic was taken as pure");
        assert!(!(&probe(&over_mut)).immutable(), "a closure over a `&mut` was taken as pure");

        let memo = memo(4);
        let over_memo = |key: &u32| memo.get(key).copied();
        assert!((&probe(&over_memo)).immutable(), "a closure over a memo (set once a key) was refused");
    }
}

#[cfg(blaze_check)]
mod model {
    //! `RUSTFLAGS="--cfg blaze_check" blaze test packages/runtime -- memo::tests::model`.

    use blaze_check::{
        Builder, Strategy,
        sync::{
            Arc,
            atomic::{AtomicU32, Ordering},
        },
        thread,
    };

    use blaze_own::SharedAlloc;

    use super::{MemoPlant, TestLock};
    use crate::sync::memo::{Agree, Core, MemoOpts};

    type ModelCore = Core<u32, u32, SharedAlloc<'static>, TestLock, 1>;

    fn model_core() -> ModelCore {
        Core::new(MemoOpts { name: "model.memo", alloc: blaze_own::testing::heap().shared(), most: 16, agree: Agree::By(PartialEq::eq) })
    }

    /// One asker of `key`: the entry's address, its value checked, the compute counted.
    fn ask(core: &ModelCore, computes: &[AtomicU32; 2], key: u32, plant: MemoPlant) -> usize {
        let value = core
            .get_or_try_compute_planted(
                key,
                |key| {
                    computes[usize::try_from(*key).expect("key 0 or 1")].fetch_add(1, Ordering::SeqCst);
                    Ok::<u32, ()>(*key * 10 + 1)
                },
                plant,
            )
            .expect("room for both keys");
        assert_eq!(*value, key * 10 + 1, "a reader got another key's value");
        value as *const u32 as usize
    }

    /// Two askers, keys 0 then 1 and 1 then 0; the oracle as in the module's doc.
    fn askers(plant: MemoPlant) {
        let core = Arc::new(model_core());
        let computes = Arc::new([AtomicU32::new(0), AtomicU32::new(0)]);
        let other = {
            let (core, computes) = (Arc::clone(&core), Arc::clone(&computes));
            thread::spawn(move || [ask(&core, &computes, 1, plant), ask(&core, &computes, 0, plant)])
        };
        let mine = [ask(&core, &computes, 0, plant), ask(&core, &computes, 1, plant)];
        let theirs = other.join().expect("the other asker ends");
        assert_eq!(mine[0], theirs[1], "two readers of key 0 got two entries");
        assert_eq!(mine[1], theirs[0], "two readers of key 1 got two entries");
        for (key, count) in computes.iter().enumerate() {
            assert!(count.load(Ordering::SeqCst) <= 2, "key {key} was computed more than once an asker");
        }
        let before = [computes[0].load(Ordering::SeqCst), computes[1].load(Ordering::SeqCst)];
        assert_eq!(ask(&core, &computes, 0, plant), mine[0], "a re-ask got another entry");
        assert_eq!([computes[0].load(Ordering::SeqCst), computes[1].load(Ordering::SeqCst)], before, "a re-ask computed");
    }

    /// A compute of key 0 that asks key 1 of the same (one) shard.
    fn nested(plant: MemoPlant) {
        let core = model_core();
        let outer = core.get_or_try_compute_planted(
            0,
            |_| {
                let inner = core.get_or_try_compute_planted(1, |_| Ok::<u32, ()>(11), plant).expect("the inner key");
                Ok::<u32, ()>(*inner - 10)
            },
            plant,
        );
        assert_eq!(outer, Ok(&1));
    }

    #[test]
    fn model_memo_readers_of_a_key_share_one_entry() {
        let searched = Builder::new().search(Strategy::Dpor, || askers(MemoPlant::None)).expect("the search runs");
        assert!(searched.found.is_none(), "the model found: {:?}", searched.found.map(|it| it.report));
        assert!(searched.executions > 1, "explored {} execution(s): nothing interleaved", searched.executions);
    }

    /// The control: a publish that overwrites the winner gives two readers two entries.
    #[test]
    fn model_memo_catches_a_publish_that_overwrites() {
        let searched = Builder::new().search(Strategy::Dpor, || askers(MemoPlant::OverwriteOnPublish)).expect("the search runs");
        assert!(searched.found.is_some(), "the model did not find two entries for one key in {} executions", searched.executions);
    }

    /// The control: a slot stored Relaxed lets a reader read an entry its write is not ordered
    /// before.
    #[test]
    fn model_memo_catches_a_value_read_before_its_publish() {
        let searched = Builder::new().search(Strategy::Dpor, || askers(MemoPlant::RelaxedPublish)).expect("the search runs");
        assert!(searched.found.is_some(), "the model did not find the unordered read in {} executions", searched.executions);
    }

    /// No lock is held across a compute: a nested ask of the same shard ends.
    #[test]
    fn model_memo_holds_no_lock_across_a_compute() {
        let searched = Builder::new().search(Strategy::Dpor, || nested(MemoPlant::None)).expect("the search runs");
        assert!(searched.found.is_none(), "the model found: {:?}", searched.found.map(|it| it.report));
    }

    /// The control: a compute under the writer lock deadlocks on the nested ask.
    #[test]
    fn model_memo_catches_a_lock_held_across_a_compute() {
        let searched = Builder::new().search(Strategy::Dpor, || nested(MemoPlant::LockAcrossCompute)).expect("the search runs");
        assert!(searched.found.is_some(), "the model did not find the self-deadlock in {} executions", searched.executions);
    }
}
