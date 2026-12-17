//! Zero-stored-allocator data-oriented primitives tests:
//! - `cap::Soa` & `FrameSoa` (16 B single-slab layout, ZST, non-Copy `Drop`, panic-unwind drop
//!   accounting, nested linear rows, `every_failure`, `blaze-sim` property test)
//! - `soa! { unmanaged ... }` & `soa! { frame ... }` + allocator-free `indexed_soa` (`with_soa_branded`,
//!   `with_soa_branded_mut`, `with_soa_cols!`, distinct `'alloc` vs `'len` brands)
//! - `UnmanagedLists` (`Counting::assert_empty()`, panic rollback, `every_failure`,
//!   `blaze-sim` property test)
//! - `cap::Buckets` (exact 1-allocation proof, `BucketCounts` two-pass scatter,
//!   `BucketBuilder` arena-scratch 1-alloc scatter, underflow/abort drop accounting, `every_failure`,
//!   `blaze-sim` property test)
//! - `UnmanagedBitCol`, `cap::BitCol`, `cap::SmallTagCol` (`Counting::assert_empty()`,
//!   word boundaries, `and_with`, `blaze-sim` property tests)
//! - Ordered removal and panic-safe teardown of nested capability vectors.

use core::{
    mem::size_of,
    sync::atomic::{AtomicUsize, Ordering::Relaxed},
};
use std::{
    format,
    panic::{AssertUnwindSafe, catch_unwind},
    vec::Vec as StdVec,
};

use blaze_sim::{Broke, Tape};

use super::{cases, same};
use crate::{
    AllocFailure, Arena, BrandedAlloc, BucketBuilder, BucketCounts, DropWith, Erased, FrameSoa,
    Inline, UnmanagedBitCol, UnmanagedLists, UnmanagedStringIdx, cap, soa,
    testing::{Counting, CountingBump, TestHeap, every_failure},
    with_soa_branded, with_soa_branded_mut, with_soa_cols,
};

soa! {
    unmanaged
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    struct NodeRow, NodeRows, NodeRowRef {
        id: u64 => ids / ids_mut,
        kind: u8 => kinds / kinds_mut,
        flags: u16 => flags / flags_mut,
    }
}

soa! {
    frame
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    struct TempRow, TempRows, TempRowRef {
        offset: u32 => offsets / offsets_mut,
        tag: u8 => tags / tags_mut,
    }
}

const ARENA_ROOM: usize = 1 << 18;

fn in_counting_arena(case: impl for<'a> FnOnce(Arena<'a>) -> Result<(), Broke>) -> Result<(), Broke> {
    let inline = Inline::<ARENA_ROOM>::new();
    let counted = Erased::new(CountingBump::new(&inline));
    case(Arena::of_frame(&counted))?;
    let bump = counted.inner();
    let (frees, grows, shrinks) = (bump.frees(), bump.grows(), bump.shrinks());
    if frees + grows + shrinks > 0 {
        return Err(Broke::Oracle(format!(
            "arena container called arena back: {frees} deallocate, {grows} grow, {shrinks} shrink"
        )));
    }
    Ok(())
}

// ---------------------------------------------------------------------------------------------
// 1. Hardware-floor sizes and niches.

#[test]
fn unmanaged_dod_sizes_and_niches() {
    assert_eq!(size_of::<cap::Soa<(u32, u64, u8)>>(), 16);
    assert_eq!(size_of::<Option<cap::Soa<(u32, u64, u8)>>>(), 16);
    assert_eq!(size_of::<FrameSoa<'_, (u32, u64, u8)>>(), 16);
    assert_eq!(size_of::<Option<FrameSoa<'_, (u32, u64, u8)>>>(), 16);
    assert_eq!(size_of::<NodeRows<'_>>(), 16);
    assert_eq!(size_of::<TempRows<'_>>(), 16);

    assert_eq!(size_of::<UnmanagedLists<'_, u64>>(), 32);
    assert_eq!(size_of::<Option<UnmanagedLists<'_, u64>>>(), 32);
    assert_eq!(size_of::<cap::Lists<u64>>(), 32);

    assert_eq!(size_of::<cap::Buckets<u64, 4>>(), 32);
    assert_eq!(size_of::<Option<cap::Buckets<u64, 4>>>(), 32);
    assert_eq!(size_of::<cap::Buckets<u64, 7>>(), 48);

    assert_eq!(size_of::<UnmanagedBitCol<'_>>(), 24);
    assert_eq!(size_of::<Option<UnmanagedBitCol<'_>>>(), 24);
    assert_eq!(size_of::<cap::BitCol>(), 24);
    assert_eq!(size_of::<cap::SmallTagCol<2>>(), 24);
    assert_eq!(size_of::<cap::SmallTagCol<4>>(), 24);
}

// ---------------------------------------------------------------------------------------------
// 2. cap::Soa & FrameSoa (zero-leak, Drop/panic safety, nested linear rows, every_failure,
//    and blaze-sim property tests).

#[test]
fn cap_soa_drop_panic_safety_and_zero_leaks() {
    struct BoomDrop<'a> {
        drops: &'a AtomicUsize,
        val: u32,
        panic_on_drop: bool,
    }
    impl Drop for BoomDrop<'_> {
        fn drop(&mut self) {
            self.drops.fetch_add(1, Relaxed);
            if self.panic_on_drop {
                panic!("intentional drop panic on {}", self.val);
            }
        }
    }

    let drops = AtomicUsize::new(0);
    let counting = Counting::new(TestHeap);
    let panicked = catch_unwind(AssertUnwindSafe(|| {
        let erased = Erased::new(&counting);
        with alloc = erased.handle() {
            let mut soa = cap::Soa::new();
            for i in 0..8u32 {
                soa.push((
                    i as u8,
                    BoomDrop { drops: &drops, val: i, panic_on_drop: i == 3 },
                    u64::from(i) * 100,
                    BoomDrop { drops: &drops, val: 100 + i, panic_on_drop: false },
                ));
            }
            // Single slab allocation at all times.
            assert_eq!(counting.live(), 1);
            assert_eq!(soa.column::<0>(), &[0, 1, 2, 3, 4, 5, 6, 7]);
            assert_eq!(soa.column::<2>(), &[0, 100, 200, 300, 400, 500, 600, 700]);
            soa.free();
        }
    }));
    assert!(panicked.is_err());
    // Column 1 had 8 elements (row 3 panicked, slice drop still drops the rest) and column 3
    // had 8 elements (per-column DropGuard drops every other column too) => 16 drops total!
    assert_eq!(drops.load(Relaxed), 16);
    counting.assert_empty();
}

#[test]
fn cap_soa_reuses_slab_after_draining_linear_rows() {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    with alloc = erased.handle() {
        let mut table = cap::Soa::new();
        for i in 0..6u32 {
            let mut s = cap::String::from_str("row-");
            s.push(char::from(b'0' + i as u8));
            table.push((i, s));
        }
        assert_eq!(table.len(), 6);
        assert_eq!(table.column::<1>()[4].as_str(), "row-4");
        let cap_before = table.capacity();
        while let Some((_, s)) = table.pop() {
            s.free();
        }
        assert_eq!(table.capacity(), cap_before);
        assert_eq!(counting.live(), 1);
        table.push((10, cap::String::from_str("reused")));
        let (id, text) = table.pop().expect("one reused row");
        assert_eq!(id, 10);
        assert_eq!(text.as_str(), "reused");
        text.free();
        table.free();
    }
    counting.assert_empty();
}

#[test]
fn cap_soa_zst_and_every_failure_zero_leaks() {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    with alloc = erased.handle() {
        let mut zst = cap::Soa::<((), [u64; 0])>::from_elem(((), []), 50);
        for _ in 50..120 {
            zst.push(((), []));
        }
        assert_eq!(zst.len(), 120);
        assert_eq!(counting.allocations(), 0);
        zst.free();
    }
    counting.assert_empty();

    let res = every_failure(&TestHeap, |failing| -> Result<(), AllocFailure> {
        let erased = Erased::new(failing);
        with alloc = erased.handle() {
            let mut soa = cap::Soa::<(u64, u8, u32)>::new();
            let run = (|| -> Result<(), AllocFailure> {
                soa.try_reserve(3)?;
                for i in 0..12u32 {
                    if let Err(refused) = soa.try_push((u64::from(i), i as u8, i * 2)) {
                        return Err(refused.why);
                    }
                }
                let copy = soa.try_clone_in()?;
                assert_eq!(copy.column::<0>(), soa.column::<0>());
                assert_eq!(copy.column::<1>(), soa.column::<1>());
                assert_eq!(copy.column::<2>(), soa.column::<2>());
                copy.free();
                Ok(())
            })();
            soa.free();
            run
        }
    });
    assert!(res.is_ok(), "cap::Soa every_failure leaked or failed: {res:?}");
}

#[test]
fn frame_soa_drops_elements_and_never_deallocates() -> Result<(), Broke> {
    struct Tracked<'a>(&'a AtomicUsize, u32);
    impl Drop for Tracked<'_> {
        fn drop(&mut self) {
            self.0.fetch_add(1, Relaxed);
        }
    }

    let drops = AtomicUsize::new(0);
    in_counting_arena(|arena| {
        let mut soa: FrameSoa<'_, (u8, Tracked<'_>, u64)> = FrameSoa::new();
        for i in 0..10u32 {
            soa.push(&arena, (i as u8, Tracked(&drops, i), u64::from(i) * 3));
        }
        assert_eq!(soa.len(), 10);
        soa.drop_elements();
        assert_eq!(drops.load(Relaxed), 10);
        assert!(soa.is_empty());

        for i in 10..15u32 {
            soa.push(&arena, (i as u8, Tracked(&drops, i), u64::from(i)));
        }
        drop(soa);
        assert_eq!(drops.load(Relaxed), 15);
        Ok(())
    })
}

#[test]
fn cap_and_frame_soa_match_model_under_blaze_sim() {
    blaze_sim::check(cases(200), |t: &Tape| -> Result<(), Broke> {
        let counting = Counting::new(TestHeap);
        let erased = Erased::new(&counting);
        let res = with alloc = erased.handle() {
            let mut soa: cap::Soa<(u64, u8, u16)> = cap::Soa::new();
            let mut model: StdVec<(u64, u8, u16)> = StdVec::new();
            let steps = t.index(40, "steps");
            let run = (|| -> Result<(), Broke> {
                for _ in 0..steps {
                    match t.index(8, "op") {
                        0..=2 => {
                            let row = (t.int::<u64>("a"), t.int::<u8>("b"), t.int::<u16>("c"));
                            soa.push(row);
                            model.push(row);
                        }
                        3 => {
                            let a = soa.pop();
                            let b = model.pop();
                            if a != b {
                                return Err(Broke::Oracle(format!("pop mismatch: {a:?} vs {b:?}")));
                            }
                        }
                        4 if !model.is_empty() => {
                            let idx = t.index(model.len(), "swap_idx");
                            let a = soa.remove_swap(idx);
                            let b = model.swap_remove(idx);
                            if a != b {
                                return Err(Broke::Oracle(format!("remove_swap mismatch: {a:?} vs {b:?}")));
                            }
                        }
                        5 if !model.is_empty() => {
                            let idx = t.index(model.len(), "shift_idx");
                            let a = soa.remove_shift(idx);
                            let b = model.remove(idx);
                            if a != b {
                                return Err(Broke::Oracle(format!("remove_shift mismatch: {a:?} vs {b:?}")));
                            }
                        }
                        6 => {
                            let idx = t.index(model.len() + 1, "ins_idx");
                            let row = (t.int::<u64>("a"), t.int::<u8>("b"), t.int::<u16>("c"));
                            soa.insert_shift(idx, row);
                            model.insert(idx, row);
                        }
                        _ => {
                            let new_len = t.index(model.len() + 1, "new_len");
                            soa.truncate(new_len);
                            model.truncate(new_len);
                        }
                    }
                    let got: StdVec<_> = soa.iter().map(|(a, b, c)| (*a, *b, *c)).collect();
                    same("cap::Soa rows", got.into_iter(), model.iter().copied())?;
                    if !soa.is_empty() && counting.live() != 1 {
                        return Err(Broke::Oracle(format!(
                            "cap::Soa must hold 1 slab, found {}",
                            counting.live()
                        )));
                    }
                }
                Ok(())
            })();
            soa.free();
            run
        };
        counting.assert_empty();
        res
    });

    blaze_sim::check(cases(150), |t: &Tape| -> Result<(), Broke> {
        in_counting_arena(|arena| {
            let mut soa: FrameSoa<'_, (u32, u8)> = FrameSoa::new();
            let mut model: StdVec<(u32, u8)> = StdVec::new();
            let steps = t.index(32, "steps");
            for _ in 0..steps {
                match t.index(5, "op") {
                    0..=1 => {
                        let row = (t.int::<u32>("a"), t.int::<u8>("b"));
                        soa.push(&arena, row);
                        model.push(row);
                    }
                    2 => {
                        if soa.pop() != model.pop() {
                            return Err(Broke::Oracle("FrameSoa pop mismatch".into()));
                        }
                    }
                    3 if !model.is_empty() => {
                        let idx = t.index(model.len(), "idx");
                        if soa.remove_shift(idx) != model.remove(idx) {
                            return Err(Broke::Oracle("FrameSoa remove_shift mismatch".into()));
                        }
                    }
                    _ => {
                        let new_len = t.index(model.len() + 1, "new_len");
                        soa.truncate(new_len);
                        model.truncate(new_len);
                    }
                }
                let got: StdVec<_> = soa.iter().map(|(a, b)| (*a, *b)).collect();
                same("FrameSoa rows", got.into_iter(), model.iter().copied())?;
            }
            Ok(())
        })
    });
}

// ---------------------------------------------------------------------------------------------
// 3. First-class `indexed_soa` + `soa! { unmanaged / frame }` with distinct `'alloc` vs `'len`.

#[test]
fn branded_indexing_works_with_unmanaged_and_frame_soa_and_bit_col() {
    let counting = Counting::new(TestHeap);
    BrandedAlloc::scope(&counting, |alloc| {
        let mut nodes = NodeRows::from_elem_in(
            alloc,
            NodeRow { id: 10, kind: 1, flags: 0 },
            6,
        );
        let mut active = UnmanagedBitCol::from_elem_in(alloc, false, 6);

        // `with_soa_cols!` binds `soa! { unmanaged ... }` and `UnmanagedBitCol` under one `'len`
        // brand completely separate from `'alloc`!
        let sum = with_soa_cols!(
            |len|
            mut ns = &mut nodes,
            mut act = &mut active
            => {
                let (mut ids, mut kinds, mut flags) = ns.columns_mut();
                let mut acc = 0u64;
                for i in len.iter() {
                    let odd = (i.raw() & 1) == 1;
                    act.set(i, odd);
                    ids[i] += u64::from(i.raw());
                    kinds[i] = i.raw() as u8;
                    if act.get(i) {
                        flags[i] = 1;
                        acc += ids[i];
                    }
                }
                acc
            }
        );
        // Active indices: 1 (11), 3 (13), 5 (15) => 39.
        assert_eq!(sum, Ok(39));
        assert_eq!(nodes.flags(), &[0, 1, 0, 1, 0, 1]);

        // `with_soa_branded` & `with_soa_branded_mut` directly on `cap::Soa`.
        let erased = Erased::new(&counting);
        let mut raw_soa = with alloc = erased.handle() {
            cap::Soa::<(u32, u64)>::from_elem((2, 100), 4)
        };
        with_soa_branded_mut(&mut raw_soa, |len, mut cols| {
            let (mut a, mut b) = cols.columns_mut();
            for i in len.iter() {
                a[i] += i.raw();
                b[i] += u64::from(a[i]);
            }
        });
        let total = with_soa_branded(&raw_soa, |len, cols| {
            let (a, b) = cols.columns();
            let mut s = 0u64;
            for i in len.iter() {
                s += u64::from(a[i]) + b[i];
            }
            s
        });
        // a = [2, 3, 4, 5] (sum 14), b = [102, 103, 104, 105] (sum 414) => 428.
        assert_eq!(total, 428);

        raw_soa.drop_with(erased.handle());
        active.drop_with(alloc);
        nodes.drop_with(alloc);
    });
    counting.assert_empty();

    // Same for `soa! { frame ... }` + `FrameSoa` + `cap::BitCol`.
    in_counting_arena(|arena| {
        let mut temps = TempRows::from_elem_in(&arena, TempRow { offset: 5, tag: 0 }, 5);
        let mut mask = with alloc = arena.alloc() { cap::BitCol::from_elem(true, 5) };
        let res = with_soa_cols!(
            |len|
            mut ts = &mut temps,
            mut m = &mut mask
            => {
                let (mut offsets, mut tags) = ts.columns_mut();
                for i in len.iter() {
                    if i.raw() % 2 == 0 {
                        m.set(i, false);
                    }
                    if m.get(i) {
                        offsets[i] *= 2;
                        tags[i] = 7;
                    }
                }
                m.count_ones()
            }
        );
        assert_eq!(res, Ok(2));
        assert_eq!(temps.offsets(), &[5, 10, 5, 10, 5]);
        assert_eq!(temps.tags(), &[0, 7, 0, 7, 0]);
        mask.drop_with(arena);
        Ok(())
    })
    .unwrap();
}

// ---------------------------------------------------------------------------------------------
// 4. UnmanagedLists (zero-leak, rollback, every_failure, blaze-sim).

#[test]
fn clear_detaches_rows_before_panicking_item_drop() {
    struct PanicOnDrop;
    impl Drop for PanicOnDrop {
        fn drop(&mut self) {
            panic!("injected item drop panic");
        }
    }

    BrandedAlloc::scope(TestHeap, |alloc| {
        let mut lists = UnmanagedLists::new();
        lists.push_row(alloc, [PanicOnDrop]);
        assert!(catch_unwind(AssertUnwindSafe(|| lists.clear())).is_err());
        assert_eq!(lists.len(), 0);
        assert_eq!(lists.items_len(), 0);
        assert!(lists.iter().next().is_none());
        lists.free(alloc);
    });
}

#[test]
fn unmanaged_lists_ops_rollback_every_failure_and_zero_leaks() {
    struct Tracked<'a>(&'a AtomicUsize, u32);
    impl Drop for Tracked<'_> {
        fn drop(&mut self) {
            self.0.fetch_add(1, Relaxed);
        }
    }

    let drops = AtomicUsize::new(0);
    let counting = Counting::new(TestHeap);
    BrandedAlloc::scope(&counting, |alloc| {
        let mut lists: UnmanagedLists<'_, Tracked<'_>> =
            UnmanagedLists::with_capacity_in(alloc, 2, 4);
        assert_eq!(lists.push_row(alloc, [Tracked(&drops, 1), Tracked(&drops, 2)]), 0);
        assert_eq!(lists.push_row(alloc, core::iter::empty()), 1);

        let panicked = catch_unwind(AssertUnwindSafe(|| {
            lists.push_row(
                alloc,
                (0..5u32).map(|i| {
                    if i == 3 {
                        panic!("boom mid-row");
                    }
                    Tracked(&drops, 10 + i)
                }),
            );
        }));
        assert!(panicked.is_err());
        assert_eq!(drops.load(Relaxed), 3);
        assert_eq!(lists.len(), 2);
        assert_eq!(lists.items_len(), 2);

        // Nested linear lists (`UnmanagedLists<'_, UnmanagedStringIdx<'_, u32>>`) via `open_row`.
        let mut str_lists: UnmanagedLists<'_, UnmanagedStringIdx<'_, u32>> = UnmanagedLists::new();
        let s1 = UnmanagedStringIdx::<u32>::from_str_in(alloc, "alpha");
        let s2 = UnmanagedStringIdx::<u32>::from_str_in(alloc, "beta");
        {
            let mut row = str_lists.open_row(alloc);
            row.push(s1);
            row.push(s2);
            assert_eq!(row.finish(), 0);
        }
        assert_eq!(str_lists.row(0)[1].as_str(), "beta");
        str_lists.free_elements_with(alloc);

        lists.drop_with(alloc);
    });
    assert_eq!(drops.load(Relaxed), 5);
    counting.assert_empty();

    let res = every_failure(&TestHeap, |alloc| -> Result<(), AllocFailure> {
        BrandedAlloc::scope(alloc, |branded| {
            let mut lists: UnmanagedLists<'_, u32> = UnmanagedLists::try_with_capacity_in(branded, 1, 2)?;
            let run = (|| -> Result<(), AllocFailure> {
                lists.try_push_slice(branded, &[1, 2, 3])?;
                lists.try_push_row(branded, core::iter::empty())?;
                lists.try_push_row(branded, 4..15u32)?;
                assert_eq!(lists.row(0), &[1, 2, 3]);
                assert_eq!(lists.row(1), &[]);
                assert_eq!(lists.row(2).len(), 11);
                Ok(())
            })();
            lists.free(branded);
            run
        })
    });
    assert!(res.is_ok(), "UnmanagedLists every_failure leaked: {res:?}");
}

#[test]
fn unmanaged_lists_matches_vec_of_vecs_under_blaze_sim() {
    blaze_sim::check(cases(150), |t: &Tape| -> Result<(), Broke> {
        let counting = Counting::new(TestHeap);
        let res = BrandedAlloc::scope(&counting, |alloc| -> Result<(), Broke> {
            let mut lists: UnmanagedLists<'_, u32> = UnmanagedLists::new();
            let mut model: StdVec<StdVec<u32>> = StdVec::new();
            let steps = t.index(30, "steps");
            let run = (|| -> Result<(), Broke> {
                for _ in 0..steps {
                    match t.index(5, "op") {
                        0..=2 => {
                            let n = t.index(8, "row_len");
                            let mut row = StdVec::with_capacity(n);
                            for _ in 0..n {
                                row.push(t.int::<u32>("elem"));
                            }
                            if t.bool("as_slice") {
                                lists.push_slice(alloc, &row);
                            } else {
                                lists.push_row(alloc, row.iter().copied());
                            }
                            model.push(row);
                        }
                        3 => {
                            if lists.pop_row() != model.pop().is_some() {
                                return Err(Broke::Oracle("UnmanagedLists pop_row mismatch".into()));
                            }
                        }
                        _ => {
                            lists.clear();
                            model.clear();
                        }
                    }
                    if lists.len() != model.len() {
                        return Err(Broke::Oracle("UnmanagedLists len mismatch".into()));
                    }
                    for (i, exp) in model.iter().enumerate() {
                        if lists.row(i) != exp.as_slice() {
                            return Err(Broke::Oracle(format!("UnmanagedLists row {i} mismatch")));
                        }
                    }
                }
                Ok(())
            })();
            lists.free(alloc);
            run
        });
        counting.assert_empty();
        res
    });
}

// ---------------------------------------------------------------------------------------------
// 5. cap::Buckets (1-allocation proof, BucketCounts, BucketBuilder, Drop/abort,
//    every_failure, and blaze-sim property tests).

#[test]
fn cap_buckets_single_allocation_and_drop_safety() {
    #[derive(Debug)]
    struct Item<'a>(&'a AtomicUsize, u32);
    impl PartialEq for Item<'_> {
        fn eq(&self, other: &Self) -> bool {
            self.1 == other.1
        }
    }
    impl Eq for Item<'_> {}
    impl Drop for Item<'_> {
        fn drop(&mut self) {
            self.0.fetch_add(1, Relaxed);
        }
    }

    let drops = AtomicUsize::new(0);
    let counting = Counting::new(TestHeap);
    let heap = Erased::new(&counting);
    with alloc = heap.handle() {
        // Path 1: Two-pass `BucketCounts` -> strictly 1 heap allocation!
        let mut counts = BucketCounts::<7>::new();
        counts.add(0, 2);
        counts.add(3, 3);
        counts.add(6, 1);
        let mut writer = cap::BucketWriter::begin(counts);
        assert_eq!(counting.allocations(), 1);
        assert_eq!(counting.live(), 1);
        writer.push(3, Item(&drops, 30));
        writer.push(0, Item(&drops, 1));
        writer.push(6, Item(&drops, 60));
        writer.push(3, Item(&drops, 31));
        writer.push(0, Item(&drops, 2));
        writer.push(3, Item(&drops, 32));
        assert!(writer.is_complete());
        let buckets = writer.finish();
        assert_eq!(counting.allocations(), 1, "two-pass scatter must allocate exactly once");
        assert_eq!(counting.live(), 1);
        assert_eq!(buckets.bucket(0).len(), 2);
        assert_eq!(buckets.bucket(0)[0].1, 1);
        assert_eq!(buckets.bucket(0)[1].1, 2);
        assert_eq!(buckets.bucket(1).len(), 0);
        assert_eq!(buckets.bucket(3).len(), 3);
        assert_eq!([buckets.bucket(3)[0].1, buckets.bucket(3)[1].1, buckets.bucket(3)[2].1], [30, 31, 32]);
        assert_eq!(buckets.bucket(6).len(), 1);
        assert_eq!(buckets.bucket(6)[0].1, 60);
        buckets.free();
        assert_eq!(drops.load(Relaxed), 6);

        // Aborted partial writer drops every written item and frees the slab with zero leaks.
        let mut partial = cap::BucketWriter::begin(counts);
        partial.push(0, Item(&drops, 100));
        partial.push(3, Item(&drops, 200));
        assert!(!partial.is_complete());
        let partial = match partial.try_finish() {
            Ok(done) => {
                done.free();
                panic!("incomplete writer must not seal");
            }
            Err(partial) => partial,
        };
        partial.abort();
        assert_eq!(drops.load(Relaxed), 8);

        // Path 2: One-pass arena-scratch `BucketBuilder` -> 1 exact-size heap allocation!
        let allocs_before = counting.allocations();
        let inline = Inline::<16384>::new();
        let erased = Erased::new(CountingBump::new(&inline));
        let arena = Arena::of_frame(&erased);
        let mut builder: BucketBuilder<'_, Item<'_>, 4> = BucketBuilder::new();
        builder.push(&arena, 2, Item(&drops, 20));
        builder.push(&arena, 0, Item(&drops, 10));
        builder.push(&arena, 2, Item(&drops, 21));
        builder.push(&arena, 3, Item(&drops, 30));
        let built = builder.finish();
        assert_eq!(
            counting.allocations() - allocs_before,
            1,
            "BucketBuilder::finish must perform strictly 1 heap allocation"
        );
        assert_eq!(built.bucket(0).len(), 1);
        assert_eq!(built.bucket(0)[0].1, 10);
        assert_eq!(built.bucket(1).len(), 0);
        assert_eq!(built.bucket(2).len(), 2);
        assert_eq!([built.bucket(2)[0].1, built.bucket(2)[1].1], [20, 21]);
        assert_eq!(built.bucket(3).len(), 1);
        assert_eq!(built.bucket(3)[0].1, 30);
        built.free();
        assert_eq!(drops.load(Relaxed), 12);
    };
    counting.assert_empty();
}

#[test]
fn cap_buckets_every_failure_and_blaze_sim() {
    let res = every_failure(&TestHeap, |alloc| -> Result<(), AllocFailure> {
        let erased = Erased::new(alloc);
        with alloc = erased.handle() {
            let pairs = [(2usize, 10u32), (0, 20), (2, 30), (3, 40), (0, 50)];
            let b = cap::Buckets::<u32, 4>::try_from_tagged_slice(&pairs)?;
            assert_eq!(b.bucket(0), &[20, 50]);
            assert_eq!(b.bucket(1), &[]);
            assert_eq!(b.bucket(2), &[10, 30]);
            assert_eq!(b.bucket(3), &[40]);
            b.free();
            Ok(())
        }
    });
    assert!(res.is_ok(), "cap::Buckets every_failure leaked: {res:?}");

    blaze_sim::check(cases(150), |t: &Tape| -> Result<(), Broke> {
        let counting = Counting::new(TestHeap);
        let erased = Erased::new(&counting);
        let res = with alloc = erased.handle() {
            in_counting_arena(|arena| {
                let mut builder: BucketBuilder<'_, u64, 7> = BucketBuilder::new();
                let mut model: [StdVec<u64>; 7] = Default::default();
                let n = t.index(48, "n");
                for _ in 0..n {
                    let b = t.index(7, "bucket");
                    let v = t.int::<u64>("val");
                    builder.push(&arena, b, v);
                    model[b].push(v);
                }
                let allocs_before = counting.allocations();
                let buckets = builder.finish();
                let expected_allocs = usize::from(n > 0);
                if counting.allocations() - allocs_before != expected_allocs {
                    buckets.free();
                    return Err(Broke::Oracle("cap::Buckets allocated more than once".into()));
                }
                for (k, exp) in model.iter().enumerate() {
                    if buckets.bucket(k) != exp.as_slice() {
                        buckets.free();
                        return Err(Broke::Oracle(format!("bucket {k} mismatch")));
                    }
                }
                let rev_collected: StdVec<&[u64]> = buckets.iter_buckets().rev().collect();
                for (i, exp) in model.iter().rev().enumerate() {
                    if rev_collected[i] != exp.as_slice() {
                        buckets.free();
                        return Err(Broke::Oracle("iter_buckets().rev() mismatch".into()));
                    }
                }
                buckets.free();
                Ok(())
            })
        };
        counting.assert_empty();
        res
    });

    // Also scatter into the scratch arena without any allocator callbacks.
    blaze_sim::check(cases(100), |t: &Tape| -> Result<(), Broke> {
        in_counting_arena(|arena| {
            let mut builder: BucketBuilder<'_, u32, 5> = BucketBuilder::with_capacity_in(&arena, 32);
            let mut model: [StdVec<u32>; 5] = Default::default();
            let n = t.index(32, "n");
            for _ in 0..n {
                let b = t.index(5, "bucket");
                let v = t.int::<u32>("val");
                builder.push(&arena, b, v);
                model[b].push(v);
            }
            let buckets = with alloc = arena.alloc() { builder.finish() };
            for (k, exp) in model.iter().enumerate() {
                if buckets.bucket(k) != exp.as_slice() {
                    buckets.drop_with(arena);
                    return Err(Broke::Oracle(format!("arena bucket {k} mismatch")));
                }
            }
            buckets.drop_with(arena);
            Ok(())
        })
    });
}

// ---------------------------------------------------------------------------------------------
// 6. UnmanagedBitCol and cap::SmallTagCol.

#[test]
fn unmanaged_bit_col_and_small_tag_col_zero_leaks_and_blaze_sim() {
    let counting = Counting::new(TestHeap);
    BrandedAlloc::scope(&counting, |alloc| {
        let mut a = UnmanagedBitCol::from_elem_in(alloc, true, 65);
        assert_eq!(a.words(), &[!0u64, 1u64]);
        assert_eq!(a.count_ones(), 65);
        let mut b = UnmanagedBitCol::from_elem_in(alloc, false, 65);
        b.set(0, true);
        b.set(64, true);
        a.and_with(&b);
        assert_eq!(a.count_ones(), 2);
        let ones: StdVec<usize> = a.iter_ones().collect();
        assert_eq!(ones, std::vec![0, 64]);
        a.drop_with(alloc);
        b.drop_with(alloc);
    });
    counting.assert_empty();

    blaze_sim::check(cases(150), |t: &Tape| -> Result<(), Broke> {
        let counting = Counting::new(TestHeap);
        let erased = Erased::new(&counting);
        let res = BrandedAlloc::scope(&counting, |branded| -> Result<(), Broke> {
            let mut bits = UnmanagedBitCol::new();
            let mut tags = cap::SmallTagCol::<4>::new();
            let mut model_bits: StdVec<bool> = StdVec::new();
            let mut model_tags: StdVec<u8> = StdVec::new();
            let steps = t.index(90, "steps");
            let run = (|| -> Result<(), Broke> {
                for _ in 0..steps {
                    match t.index(5, "op") {
                        0..=2 => {
                            let b = t.bool("bit");
                            let tag = t.int::<u8>("tag") & 0x0F;
                            bits.push(branded, b);
                            with alloc = erased.handle() { tags.push(tag) };
                            model_bits.push(b);
                            model_tags.push(tag);
                        }
                        3 if !model_bits.is_empty() => {
                            let i = t.index(model_bits.len(), "idx");
                            let b = t.bool("bit");
                            let tag = t.int::<u8>("tag") & 0x0F;
                            bits.set(i, b);
                            tags.set(i, tag);
                            model_bits[i] = b;
                            model_tags[i] = tag;
                        }
                        4 => {
                            if bits.pop() != model_bits.pop() || tags.pop() != model_tags.pop() {
                                return Err(Broke::Oracle("BitCol/SmallTagCol pop mismatch".into()));
                            }
                        }
                        _ => {
                            let cut = t.index(model_bits.len() + 1, "cut");
                            bits.truncate(cut);
                            tags.truncate(cut);
                            model_bits.truncate(cut);
                            model_tags.truncate(cut);
                        }
                    }
                    let exp_ones = model_bits.iter().filter(|&&x| x).count();
                    if bits.count_ones() != exp_ones {
                        return Err(Broke::Oracle("UnmanagedBitCol count_ones mismatch".into()));
                    }
                    for i in 0..model_bits.len() {
                        if bits.get(i) != Some(model_bits[i]) {
                            return Err(Broke::Oracle("UnmanagedBitCol get mismatch".into()));
                        }
                        if tags.get(i) != Some(model_tags[i]) {
                            return Err(Broke::Oracle("cap::SmallTagCol get mismatch".into()));
                        }
                    }
                }
                Ok(())
            })();
            bits.free(branded);
            tags.drop_with(erased.handle());
            run
        });
        counting.assert_empty();
        res
    });

    // Also verify `cap::SmallTagCol` across 1/2/4-bit widths with zero arena callbacks.
    in_counting_arena(|arena| {
        let (mut t1, mut t2, mut t4) = with alloc = arena.alloc() {
            (
                cap::SmallTagCol::<1>::with_capacity(70),
                cap::SmallTagCol::<2>::with_capacity(70),
                cap::SmallTagCol::<4>::with_capacity(70),
            )
        };
        with alloc = arena.alloc() {
            for i in 0..70u8 {
                t1.push(i & 1);
                t2.push(i & 3);
                t4.push(i & 15);
            }
        };
        for i in 0..70usize {
            assert_eq!(t1.get(i), Some((i as u8) & 1));
            assert_eq!(t2.get(i), Some((i as u8) & 3));
            assert_eq!(t4.get(i), Some((i as u8) & 15));
        }
        t4.truncate(17);
        assert_eq!(t4.len(), 17);
        assert_eq!(t4.get(16), Some(0));
        assert_eq!(t4.get(17), None);
        t1.drop_with(arena);
        t2.drop_with(arena);
        t4.drop_with(arena);
        Ok(())
    })
    .unwrap();
}

// ---------------------------------------------------------------------------------------------
// 7. Ordered removal and panic-safe teardown of nested capability vectors.

#[test]
fn cap_vec_remove_shift_and_unwind_teardown() {
    let counting = Counting::new(TestHeap);
    let erased = Erased::new(&counting);
    let handle = erased.handle();
    with alloc = handle {
        let mut v = cap::Vec::from_slice(&[10u32, 20, 30, 40, 50]);
        assert_eq!(v.remove_shift(1), 20);
        assert_eq!(v.as_slice(), &[10, 30, 40, 50]);
        assert_eq!(v.remove_shift(0), 10);
        assert_eq!(v.as_slice(), &[30, 40, 50]);
        assert_eq!(v.remove_shift(2), 50);
        assert_eq!(v.as_slice(), &[30, 40]);
        v.free();

        let mut nested = cap::Vec::new();
        for name in ["one", "two", "three", "four"] {
            nested.push(cap::String::from_str(name));
        }
        let mut seen = 0usize;
        let panicked = catch_unwind(AssertUnwindSafe(|| {
            nested.drop_with_fn(handle, |item| {
                seen += 1;
                item.drop_with(handle);
                if seen == 2 {
                    panic!("mid-teardown panic");
                }
            });
        }));
        assert!(panicked.is_err());
        assert_eq!(seen, 4, "unwind guard must tear down every remaining element");
    }
    counting.assert_empty();
}

#[test]
fn branded_cap_growth_and_nested_teardown() {
    let counting = Counting::new(TestHeap);
    BrandedAlloc::scope(&counting, |cx| {
        let mut values = cap::BrandedVecIdx::<u32, u16>::new();
        values.push(cx, 10);
        values.push(cx, 30);
        let old_capacity = values.capacity();
        values.reserve(cx, old_capacity);
        assert!(values.capacity() > old_capacity);
        values.insert(cx, 1, 20);
        let mut boxed = cap::BrandedBox::new(cx, values);
        boxed.as_mut_slice()[0] += 1;
        assert_eq!(boxed.as_slice(), &[11, 20, 30]);
        assert_eq!(counting.live(), 2);
        boxed.drop_with_alloc_inner(cx);
        counting.assert_empty();

        let mut rows = cap::BrandedVecIdx::<_, u32>::new();
        for n in 0..3u32 {
            rows.push(cx, cap::BrandedVecIdx::<_, u16>::from_slice_in(cx, &[n]));
        }
        assert_eq!(counting.live(), 4);
        rows.drop_with_each(cx, cx);
    });
    counting.assert_empty();
}

#[test]
fn branded_cap_refusal_preserves_values_and_prefix() {
    let counting = Counting::new(TestHeap);
    let failing = crate::testing::FailAt::at(&counting, 0);
    BrandedAlloc::scope(&failing, |cx| {
        let value = match cap::BrandedBox::try_new(cx, 42u32) {
            Err(refused) => refused.value,
            Ok(unexpected) => {
                unexpected.free(cx);
                panic!("expected box allocation refusal");
            }
        };
        assert_eq!(value, 42);
        let mut values = cap::BrandedVecIdx::<_, u16>::new();
        values.push(cx, 1u32);
        let capacity = values.capacity();
        while values.len() < capacity {
            values.push(cx, 1);
        }
        failing.fail_at(failing.seen());
        let refused = values.try_insert(cx, 0, value).expect_err("full vector must grow");
        assert_eq!(refused.value, 42);
        assert_eq!(values.len(), capacity);
        assert!(values.as_slice().iter().all(|&v| v == 1));
        values.insert(cx, 0, refused.value);
        assert_eq!(values.as_slice()[0], 42);
        values.free(cx);
    });
    counting.assert_empty();
}

#[test]
fn branded_cap_aligned_zsts_need_no_storage() {
    #[repr(align(64))]
    struct Aligned;
    let counting = Counting::new(TestHeap);
    BrandedAlloc::scope(&counting, |cx| {
        let mut values = cap::BrandedVecIdx::<Aligned, u16>::new();
        values.push(cx, Aligned);
        values.insert(cx, 0, cap::BrandedBox::new(cx, Aligned).into_inner(cx));
        assert_eq!(values.len(), 2);
        assert!(values.try_reserve(cx, usize::from(u16::MAX)).is_err());
        let mut seen = 0;
        values.drop_with_fn(cx, |_| seen += 1);
        assert_eq!(seen, 2);
        cap::BrandedBox::new(cx, Aligned).free(cx);
    });
    assert_eq!(counting.allocations(), 0);
    counting.assert_empty();
}

#[test]
fn branded_cap_unwind_finishes_lifo_and_frees_both_layers() {
    struct Item(u32);
    impl<'id, A> DropWith<&BrandedAlloc<'id, A>> for Item {
        fn drop_with(self, _cx: &BrandedAlloc<'id, A>) {
            if self.0 == 2 {
                panic!("mid-drain box teardown");
            }
        }
    }

    let counting = Counting::new(TestHeap);
    let mut seen = StdVec::new();
    let panicked = catch_unwind(AssertUnwindSafe(|| {
        BrandedAlloc::scope(&counting, |cx| {
            let mut items = cap::BrandedVecIdx::<_, u32>::new();
            for n in 1..=3 {
                items.push(cx, cap::BrandedBox::new(cx, Item(n)));
            }
            items.drop_with_fn(cx, |item| {
                seen.push((*item).0);
                item.drop_with_alloc_inner(cx);
            });
        });
    }));
    assert!(panicked.is_err());
    assert_eq!(seen.as_slice(), &[3, 2, 1]);
    counting.assert_empty();
}
