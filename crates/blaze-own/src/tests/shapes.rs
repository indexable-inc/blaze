//! `BTreeMap::get_or_insert_with` against std's `BTreeMap` (counting owned keys made: one per
//! miss, none per hit) and `SharedSegs` under concurrent readers. Every case runs under the
//! counting allocator, so every block is freed once.

use super::*;
use crate::{BTreeMap as OwnBTreeMap, SharedSegs};

// ---------------------------------------------------------------------------------------------
// `get_or_insert_with` on `BTreeMap`.

fn get_or_insert_case(tape: &Tape) -> Result<(), Broke> {
    let alloc = Counting::new();
    {
        let mut btree: OwnBTreeMap<crate::String<&Counting>, u64, &Counting> = OwnBTreeMap::new_in(&alloc);
        let mut model: BTreeMap<String, u64> = BTreeMap::new();
        let (mut made, mut misses) = (0usize, 0usize);
        // Enough distinct keys to split B-tree leaves, under Miri too.
        let keys = sized(64, 24);
        for _ in 0..tape.index(sized(200, 40), "steps") {
            let key = format!("k{}", tape.below(keys, "key"));
            let value = tape.below(1000, "value");
            if !model.contains_key(&key) {
                misses += 1;
            }
            let expect = *model.entry(key.clone()).or_insert(value);
            let mut make = |k: &str| {
                made += 1;
                (crate::String::from_str_in(k, &alloc), value)
            };
            let got_btree = *btree.get_or_insert_with(key.as_str(), &mut make);
            if got_btree != expect {
                return Err(Broke::Oracle(format!("{key}: {got_btree}, model {expect}")));
            }
            if made != misses {
                return Err(Broke::Oracle(format!("{made} keys made for {misses} misses")));
            }
        }
        same("btree map", btree.iter().map(|(k, v)| (String::from(k.as_str()), *v)), model.into_iter())?;
    }
    alloc.check()
}

#[test]
fn get_or_insert_with_makes_a_key_only_on_a_miss() {
    blaze_sim::check(cases(200), get_or_insert_case);
}

/// `make` giving a key not equal to the one looked up panics, and leaves the map as it was.
#[test]
fn get_or_insert_with_refuses_a_wrong_key() -> Result<(), Broke> {
    let alloc = Counting::new();
    {
        let mut btree: OwnBTreeMap<u64, u64, &Counting> = OwnBTreeMap::new_in(&alloc);
        btree.insert(1, 1);
        panics(|| drop(btree.get_or_insert_with(&2, |_| (3, 0))))?;
        same("btree map", btree.iter().map(|(k, v)| (*k, *v)), [(1, 1)].into_iter())?;
    }
    alloc.check()
}

// ---------------------------------------------------------------------------------------------
// SharedSegs.

/// The shared form on real threads (its interleavings are the model's, under `cfg(blaze_check)`):
/// one appender, readers that see a prefix that only grows and every value in it whole.
#[test]
fn shared_segs_readers_see_a_growing_prefix() -> Result<(), Broke> {
    let alloc = Counting::new();
    {
        let total = sized(20_000usize, 40);
        let segs: SharedSegs<u64, &Counting> = SharedSegs::new_in(&alloc);
        let wrong: Mutex<Option<String>> = Mutex::new(None);
        std::thread::scope(|scope| {
            for _ in 0..2 {
                scope.spawn(|| {
                    let mut seen = 0;
                    while seen < total {
                        let len = segs.len();
                        if len < seen {
                            *wrong.lock().unwrap_or_else(PoisonError::into_inner) = Some(format!("the length fell from {seen} to {len}"));
                            return;
                        }
                        for i in seen..len {
                            if segs.get(i).copied() != Some(u64::try_from(i).unwrap() * 3) {
                                *wrong.lock().unwrap_or_else(PoisonError::into_inner) = Some(format!("index {i} read wrong"));
                                return;
                            }
                        }
                        seen = len;
                        std::thread::yield_now();
                    }
                });
            }
            let mut appender = segs.appender().expect("the first appender");
            if segs.appender().is_some() {
                *wrong.lock().unwrap_or_else(PoisonError::into_inner) = Some(String::from("a second appender while one is out"));
            }
            for i in 0..total {
                appender.push(u64::try_from(i).unwrap() * 3);
            }
        });
        if let Some(wrong) = wrong.into_inner().unwrap_or_else(PoisonError::into_inner) {
            return Err(Broke::Oracle(wrong));
        }
        if segs.appender().is_none() {
            return Err(Broke::Oracle(String::from("no appender after the first dropped")));
        }
    }
    alloc.check()
}

/// Regression: if a `T::drop` panics during `clear_keep_first`, `SharedSegs` (and `cap::SharedSegs`)
/// must already have `len == 0` and detached segments `1..`, drop every element strictly once across
/// all segments, and free every trailing segment without double-drop or UAF.
#[test]
fn shared_segs_clear_keep_first_panic_safe() -> Result<(), Broke> {
    struct PanicDrop<'a> {
        id: usize,
        panic_on: usize,
        drops: &'a [AtomicUsize],
    }

    impl Drop for PanicDrop<'_> {
        fn drop(&mut self) {
            self.drops[self.id].fetch_add(1, SeqCst);
            if self.id == self.panic_on {
                panic!("planted drop panic at id {}", self.id);
            }
        }
    }

    // 1. `crate::SharedSegs`: 10 elements span segment 0 (8) and segment 1 (2); panic at id 1.
    let alloc = Counting::new();
    {
        let drops: [AtomicUsize; 12] = core::array::from_fn(|_| AtomicUsize::new(0));
        let mut segs: SharedSegs<PanicDrop<'_>, &Counting> = SharedSegs::new_in(&alloc);
        {
            let mut app = segs.appender().expect("appender");
            for id in 0..10 {
                app.push(PanicDrop { id, panic_on: 1, drops: &drops });
            }
        }
        assert_eq!(alloc.live(), 2, "10 elements must allocate segments 0 and 1");
        let caught = catch_unwind(AssertUnwindSafe(|| segs.clear_keep_first()));
        assert!(caught.is_err(), "planted drop panic must unwind");
        assert_eq!(segs.len(), 0, "len must be 0 after panicking clear_keep_first");
        assert!(segs.get(0).is_none(), "no dropped slot may remain readable");
        assert_eq!(alloc.live(), 1, "segment 1 must be freed immediately and segment 0 retained");
        for id in 0..10 {
            assert_eq!(
                drops[id].load(SeqCst),
                1,
                "SharedSegs element {id} must be dropped strictly once across unwind",
            );
        }
        // Reusing segment 0 after the caught panic must work cleanly and drop normally.
        {
            let mut app = segs.appender().expect("appender after clear");
            app.push(PanicDrop { id: 10, panic_on: usize::MAX, drops: &drops });
            app.push(PanicDrop { id: 11, panic_on: usize::MAX, drops: &drops });
        }
        drop(segs);
        for id in 0..12 {
            assert_eq!(
                drops[id].load(SeqCst),
                1,
                "SharedSegs element {id} must still be dropped strictly once after final drop",
            );
        }
    }
    alloc.check()?;

    // 2. `crate::cap::SharedSegs`: same multi-segment panic-safety guarantee under `using alloc`.
    let cap_alloc = Counting::new();
    {
        let erased = crate::Erased::new(&cap_alloc);
        let drops: [AtomicUsize; 12] = core::array::from_fn(|_| AtomicUsize::new(0));
        with alloc = erased.handle() {
            let mut segs: crate::cap::SharedSegs<PanicDrop<'_>> = crate::cap::SharedSegs::new();
            {
                let mut app = segs.appender().expect("cap appender");
                for id in 0..10 {
                    app.push(PanicDrop { id, panic_on: 1, drops: &drops });
                }
            }
            assert_eq!(cap_alloc.live(), 2, "10 elements must allocate segments 0 and 1");
            let caught = catch_unwind(AssertUnwindSafe(|| {
                with alloc = erased.handle() {
                    segs.clear_keep_first();
                }
            }));
            assert!(caught.is_err(), "planted drop panic in cap::SharedSegs must unwind");
            assert_eq!(segs.len(), 0, "cap::SharedSegs len must be 0 after panicking clear_keep_first");
            assert!(segs.get(0).is_none(), "no dropped slot may remain readable in cap::SharedSegs");
            assert_eq!(cap_alloc.live(), 1, "cap::SharedSegs segment 1 must be freed immediately and segment 0 retained");
            for id in 0..10 {
                assert_eq!(
                    drops[id].load(SeqCst),
                    1,
                    "cap::SharedSegs element {id} must be dropped strictly once across unwind",
                );
            }
            {
                let mut app = segs.appender().expect("cap appender after clear");
                app.push(PanicDrop { id: 10, panic_on: usize::MAX, drops: &drops });
                app.push(PanicDrop { id: 11, panic_on: usize::MAX, drops: &drops });
            }
            segs.free();
        }
        for id in 0..12 {
            assert_eq!(
                drops[id].load(SeqCst),
                1,
                "cap::SharedSegs element {id} must still be dropped strictly once after free",
            );
        }
    }
    cap_alloc.check()
}
