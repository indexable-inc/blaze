use std::{
    num::{NonZeroU32, NonZeroUsize},
    sync::atomic::{AtomicU32, AtomicUsize, Ordering},
    time::Instant,
};

use super::{Plant, root, world};
use crate::{Cx, io::Io, mem::TASK_FRAME, par::{self, Grain, ParError}, task::Class};

#[test]
fn par_weighted_and_dynamic_visit_every_item_exactly_once() {
    let io = world(8, Plant::None);
    let cx = root(&io);
    let scope = cx.scope();

    // 1. `for_each_weighted` with skewed item weights visits every item exactly once.
    let weights: Vec<u64> = (0..64).map(|i| if i % 13 == 0 { 1000 } else { 10 }).collect();
    let mut visits = vec![0u32; weights.len()];
    let res = par::for_each_weighted(
        &cx,
        &scope,
        &mut visits[..],
        &weights,
        50,
        64 * 1024,
        |chunk: &mut [u32]| {
            for v in chunk {
                *v += 1;
            }
        },
    );
    assert!(res.is_ok(), "for_each_weighted failed: {res:?}");
    assert!(visits.iter().all(|&v| v == 1), "every weighted item must be visited once");

    // Ragged weights length is refused with `ParError::Ragged`.
    let mut short = vec![0u32; 4];
    let ragged = par::for_each_weighted(&cx, &scope, &mut short[..], &weights, 50, 64 * 1024, |_| {});
    assert!(matches!(ragged, Err(ParError::Ragged { first: 4, other: 64 })));

    // 2. `for_each_dynamic` visits every index exactly once on simulated pool.
    let items: Vec<usize> = (0..128).collect();
    let seen: Vec<AtomicUsize> = (0..items.len()).map(|_| AtomicUsize::new(0)).collect();
    let dyn_res = par::for_each_dynamic(
        &cx,
        &scope,
        &items,
        NonZeroUsize::new(3).expect("non-zero grain"),
        64 * 1024,
        |_wcx, start, slice| {
            for (off, &val) in slice.iter().enumerate() {
                assert_eq!(val, start + off);
                seen[start + off].fetch_add(1, Ordering::Relaxed);
            }
        },
    );
    let joined = scope.join(&cx);
    assert!(dyn_res.is_ok(), "for_each_dynamic failed: {dyn_res:?}");
    assert!(joined.is_ok());
    assert!(seen.iter().all(|c| c.load(Ordering::Relaxed) == 1), "every dynamic item visited once");

    // Also run `for_each_dynamic` on a real 4-worker thread pool!
    let dir = std::env::temp_dir().join(format!("bstd-upgrades-par-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("temp dir");
    let native = crate::test::native(&dir).expect("native io");
    let nseen: Vec<AtomicUsize> = (0..256).map(|_| AtomicUsize::new(0)).collect();
    let nitems: Vec<usize> = (0..256).collect();
    let (ndyn, njoined) = native.with_test_workers(NonZeroU32::new(4).expect("4 workers"), |ncx| {
        let nscope = ncx.scope();
        let ndyn = par::for_each_dynamic(
            ncx,
            &nscope,
            &nitems,
            NonZeroUsize::new(2).expect("non-zero"),
            64 * 1024,
            |_wcx, start, slice| {
                for (off, &val) in slice.iter().enumerate() {
                    assert_eq!(val, start + off);
                    nseen[start + off].fetch_add(1, Ordering::Relaxed);
                }
            },
        );
        let njoined = nscope.join(ncx);
        (ndyn, njoined)
    });
    drop(native);
    let _ = std::fs::remove_dir_all(&dir);

    assert!(ndyn.is_ok(), "native for_each_dynamic failed: {ndyn:?}");
    assert!(njoined.is_ok());
    assert!(nseen.iter().all(|c| c.load(Ordering::Relaxed) == 1));
}

#[test]
fn par_by_group_steers_shards_across_l3_clusters_and_inline() {
    // 1. Inline world: `groups() == 1`, every shard runs once in order.
    let io = world(11, Plant::None);
    let cx = root(&io);
    let scope = cx.scope();
    assert_eq!(scope.groups(), 1);
    let mut shards = vec![0usize; 6];
    let res = par::by_group(&cx, &scope, &mut shards, 64 * 1024, |_wcx, idx, slot| {
        *slot = idx + 100;
    });
    let joined = scope.join(&cx);
    assert!(res.is_ok(), "inline by_group failed: {res:?}");
    assert!(joined.is_ok());
    assert_eq!(shards, vec![100, 101, 102, 103, 104, 105]);

    // 2. Multi-cluster pool (2 L3 groups x 2 workers = 4 workers): `scope.groups() == 2`.
    io.with_test_groups(&[(Class::Foreground, 2), (Class::Foreground, 2)], |pcx| {
        let deadline = pcx.deadline();
        let pscope = pcx.scope();
        assert_eq!(pscope.groups(), 2);
        let mut pshards = vec![0usize; 16];
        let pres = par::by_group(pcx, &pscope, &mut pshards, 64 * 1024, |wcx, idx, slot| {
            // Also exercise zero-atomic `Cx::span` / `Cx::until` from every cluster worker.
            let s = wcx.span("cluster.shard");
            let _u = s.until(deadline);
            *slot = idx * 3 + 1;
        });
        let pjoined = pscope.join(pcx);
        assert!(pres.is_ok(), "multi-cluster by_group failed: {pres:?}");
        assert!(pjoined.is_ok());
        let expected: Vec<usize> = (0..16).map(|i| i * 3 + 1).collect();
        assert_eq!(pshards, expected);
    });
}

/// A float sum by `par::reduce`: not associative, so equal only if the join order is fixed.
fn float_sum(cx: &Cx) -> f64 {
    let xs: Vec<f64> = (0..10_000).map(|i| 1.0 / (1.0 + f64::from(i))).collect();
    let scope = cx.scope();
    let grain = Grain::new(NonZeroUsize::new(64).expect("64"), TASK_FRAME);
    let sum = par::reduce(cx, &scope, &xs[..], grain, || 0.0, |sum, xs: &[f64]| sum + xs.iter().sum::<f64>(), |a, b| a + b);
    let joined = scope.join(cx);
    joined.expect("the par scope");
    sum.expect("the reduce")
}

#[test]
fn par_sum_is_identical_at_every_worker_count() {
    let io = Io::sim(11);
    let want = float_sum(&root(&io));
    for workers in [1, 2, 8] {
        io.with_test_workers(NonZeroU32::new(workers).expect("workers"), |cx| {
            assert_eq!(float_sum(cx).to_bits(), want.to_bits(), "{workers} workers");
        });
    }
}

#[test]
fn every_task_runs_exactly_once_at_one_two_four_and_eight_workers() {
    const TASKS: usize = 100_000;
    let io = Io::sim(5);
    for workers in [1, 2, 4, 8] {
        io.with_test_workers(NonZeroU32::new(workers).expect("workers"), |cx| {
            let ran: Vec<AtomicU32> = (0..TASKS).map(|_| AtomicU32::new(0)).collect();
            let began = Instant::now();
            let scope = cx.scope();
            let grain = Grain::new(NonZeroUsize::new(16).expect("16"), 64 << 10);
            let done = par::for_each(cx, &scope, &ran[..], grain, |chunk: &[AtomicU32]| {
                for it in chunk {
                    it.fetch_add(1, Ordering::Relaxed);
                }
            });
            let joined = scope.join(cx);
            let took = began.elapsed();
            done.expect("the for_each");
            joined.expect("its scope");
            assert!(ran.iter().all(|it| it.load(Ordering::Relaxed) == 1), "{workers} workers: each item exactly once");
            // A timing, printed, not asserted (a shared machine's timing proves nothing).
            eprintln!("threads scaling: {TASKS} items in chunks of 16 on {workers} worker(s): {took:?}");
        });
    }
}

/// Binary-tree fanout in `par::for_each_dynamic` and `par::by_group` across a hybrid P/E-core
/// topology visits every item and group exactly once without starvation.
#[test]
fn par_binary_fanout_and_hybrid_foreground_routing() {
    Io::sim(41).with_test_groups(&[(Class::Foreground, 2), (Class::Foreground, 2), (Class::Background, 2)], |cx| {
        // 1. `par::for_each_dynamic` binary-tree fanout over 128 items.
        let mut items = [0usize; 128];
        for (i, slot) in items.iter_mut().enumerate() {
            *slot = i;
        }
        let seen: [AtomicU32; 128] = [const { AtomicU32::new(0) }; 128];
        let scope = cx.scope();
        let dyn_res = par::for_each_dynamic(
            cx,
            &scope,
            &items,
            NonZeroUsize::new(2).expect("2"),
            64 << 10,
            |_wcx, start, slice| {
                for (off, &val) in slice.iter().enumerate() {
                    assert_eq!(val, start + off);
                    seen[start + off].fetch_add(1, Ordering::Relaxed);
                }
            },
        );
        scope.join(cx).expect("dynamic scope");
        dyn_res.expect("for_each_dynamic");
        assert!(seen.iter().all(|c| c.load(Ordering::Relaxed) == 1), "every dynamic item ran once");

        // 2. `par::by_group` binary-tree fanout over 32 groups.
        let mut groups = [0usize; 32];
        let gscope = cx.scope();
        let grp_res = par::by_group(cx, &gscope, &mut groups, 64 << 10, |_wcx, idx, slot| {
            *slot = idx * 7 + 3;
        });
        gscope.join(cx).expect("by_group scope");
        grp_res.expect("by_group");
        for (idx, &val) in groups.iter().enumerate() {
            assert_eq!(val, idx * 7 + 3, "group {idx} ran once");
        }
    });
}
