//! A thread's warm frames sized by its machine (frame.rs `ShelfSize`, `size_shelf`): eight
//! threads keep what they kept, 128 keep at most 512 MiB idle where they kept 4 GiB, and the
//! process's pool of spans stays under its bound. Each case on threads of its own, whose shelves
//! start empty.

use std::thread;

use super::{CHUNK, SHELF, SPAN_POOL, SPAN_WARM, SPANS, ShelfSize, WARM, WARM_ALL, pooled_span_bytes, size_shelf, spare_bytes, task, trim_spare};
use crate::Tag;

#[test]
fn a_shelf_is_sized_by_its_machine() {
    assert_eq!(ShelfSize::MOST.bytes(), WARM);
    assert_eq!(ShelfSize::for_threads(0), ShelfSize::MOST);
    assert_eq!(ShelfSize::for_threads(1), ShelfSize::MOST);
    assert_eq!(ShelfSize::for_threads(8), ShelfSize::MOST, "the 8-thread figure is today's");
    let wide = ShelfSize::for_threads(128);
    assert_eq!(wide, ShelfSize { chunks: 2, spans: 2 });
    assert!(128 * wide.bytes() <= 1024 << 20, "128 threads keep {} bytes warm at most", 128 * wide.bytes());
    for threads in 1..=512 {
        let size = ShelfSize::for_threads(threads);
        assert!(size.chunks >= 2 && size.spans >= 2 && size.chunks <= SHELF && size.spans <= SPANS);
        assert!(ShelfSize::for_threads(threads + 1).bytes() <= size.bytes(), "more threads never keep more each");
        if (8..=64).contains(&threads) {
            assert!(threads * size.bytes() <= WARM_ALL, "{threads} threads share the machine's budget");
        }
    }
}

/// A task of 100 allocations of 100 KiB, in chunks: about six chunks' worth, given back as it
/// ends; then what its thread keeps warm, trimmed after.
fn busy_then_spare() -> usize {
    for _ in 0..2 {
        task(Tag::Codegen, |frame| {
            for _ in 0..100 {
                frame.alloc_slice_fill_with(100 << 10, |i| i as u8);
            }
        });
    }
    let spare = spare_bytes();
    trim_spare(0);
    spare
}

/// Sixteen threads stand for a 128-thread machine's: each sized as one of its workers keeps at
/// most two chunks and two spans warm, so the machine's idle frames are under 1 GiB. The cause,
/// tested by removing it: a thread handed no size (today's shelf) keeps more than that bound
/// after the same work, and one sized for eight threads keeps exactly what today's does.
#[test]
fn a_128_thread_machine_keeps_its_idle_frames_under_its_bound() {
    let wide = ShelfSize::for_threads(128);
    let most = (0..16)
        .map(|_| {
            thread::spawn(move || {
                size_shelf(wide);
                busy_then_spare()
            })
        })
        .collect::<Vec<_>>()
        .into_iter()
        .map(|thread| thread.join().expect("a worker"))
        .max()
        .unwrap_or(0);
    assert!(most <= wide.bytes(), "a 128-thread machine's worker keeps {most} bytes warm, past {}", wide.bytes());
    assert!(128 * most <= 1024 << 20);
    let today = thread::spawn(busy_then_spare).join().expect("the control's thread");
    assert!(today > wide.bytes(), "the control: an unsized shelf keeps {today} bytes, no more than a sized one's {}", wide.bytes());
    assert!(today <= WARM);
    let eight = thread::spawn(|| {
        size_shelf(ShelfSize::for_threads(8));
        busy_then_spare()
    })
    .join()
    .expect("the eight-thread machine's worker");
    assert_eq!(eight, today, "a thread of an eight-thread machine keeps what it kept");
    assert!(today >= 3 * CHUNK, "the work leaves chunks warm: {today}");
}

/// Spans a shelf sized for 128 threads has no room for go to the process's pool, which keeps at
/// most [`SPAN_POOL`] of them, each down to [`SPAN_WARM`]; a thread that needs one takes it.
#[test]
fn spans_past_a_shelf_go_to_the_bounded_pool() {
    fn nested(depth: usize) {
        if depth == 0 {
            return;
        }
        task(Tag::Codegen, |frame| {
            let big = frame.alloc_slice_fill_with(3 << 20, |i| i as u8);
            assert_eq!(big[(3 << 20) - 1], ((3 << 20) - 1) as u8);
            nested(depth - 1);
        });
    }
    thread::spawn(|| {
        size_shelf(ShelfSize::for_threads(128));
        for _ in 0..3 {
            nested(SPAN_POOL + 4);
            assert!(spare_bytes() <= ShelfSize::for_threads(128).bytes());
            assert!(pooled_span_bytes() <= SPAN_POOL * SPAN_WARM, "the pool keeps {} bytes", pooled_span_bytes());
        }
        trim_spare(0);
    })
    .join()
    .expect("the spans' thread");
}

/// Non-task frames (`Frame::new`) reuse spans through the process's span pool, and cooling the
/// span pool sheds committed pages down to one granule per span without issuing `munmap`.
#[test]
fn non_task_frames_reuse_pooled_spans_and_cool_without_munmap() {
    use super::{Frame, cool_span_pool, trim_span_pool};

    // Warm one 3 MiB span via a non-task frame and release it into the pool.
    {
        let frame = Frame::new(Tag::Other).expect("non-task frame");
        let big = frame.alloc_slice_fill_with(3 << 20, |i| i as u8);
        assert_eq!(big[(3 << 20) - 1], ((3 << 20) - 1) as u8);
    }
    assert!(pooled_span_bytes() > 0, "non-task frame returned its span to the pool");
    assert!(pooled_span_bytes() <= SPAN_POOL * SPAN_WARM);

    // Cooling sheds committed bytes to one granule per span without unmapping.
    let before_cool = pooled_span_bytes();
    cool_span_pool();
    let after_cool = pooled_span_bytes();
    assert!(after_cool > 0 && after_cool < before_cool, "cool reduced {before_cool} -> {after_cool}");

    // A second non-task frame reuses the cooled span cleanly.
    {
        let frame = Frame::new(Tag::Other).expect("second non-task frame");
        let big = frame.alloc_slice_fill_with(3 << 20, |i| (i.wrapping_mul(3)) as u8);
        assert_eq!(big[(3 << 20) - 1], (((3usize << 20) - 1).wrapping_mul(3)) as u8);
    }
    trim_span_pool();
}

/// Hot-loop `Frame::trim` (including `with_reset(CHUNK, ...)` and `with_reset(0, ...)`) returns
/// excess chunks **warm** to the per-worker 128-way chunk magazine instead of calling
/// `give_cold()` / `madvise` per chunk: 64 consecutive multi-chunk trim cycles under the warm cap
/// incur zero purge syscalls during `Frame::trim` and zero global heap allocations.
#[test]
fn warm_frame_trim_reuses_chunks_with_zero_purges_under_cap() {
    use super::Frame;

    thread::spawn(|| {
        let mut frame = Frame::with_reserve(32 << 20, Tag::Other).expect("non-task frame");

        // Warm 4 chunks (<= MAG_CAP = 8) on this thread's magazine.
        frame.with_reset(CHUNK, |f| {
            for round in 0..4usize {
                let s = f.alloc_slice_fill_with(1 << 20, |i| (i.wrapping_add(round)) as u8);
                assert_eq!(s[(1 << 20) - 1], (((1usize << 20) - 1).wrapping_add(round)) as u8);
            }
        });

        let mut trim_other_calls = 0u64;
        let ((), used) = blaze_alloc_count::measure(|| {
            for cycle in 0..32usize {
                // Cycle A: allocate 4 chunks, then reset + `Frame::trim(CHUNK)`.
                for blk in 0..4usize {
                    let pat = ((cycle.wrapping_mul(7)).wrapping_add(blk)) as u8;
                    let slice = frame.alloc_slice_fill_with(1 << 20, |_| pat);
                    assert_eq!(slice[0], pat);
                    assert_eq!(slice[(1 << 20) - 1], pat);
                }
                assert!(frame.committed() >= 4 * CHUNK);
                let before =
                    blaze_meter::Meter::now().cells.calls[blaze_meter::Call::Other as usize];
                frame.reset();
                frame.trim(CHUNK);
                let after =
                    blaze_meter::Meter::now().cells.calls[blaze_meter::Call::Other as usize];
                trim_other_calls += after - before;
                assert_eq!(frame.committed(), CHUNK);

                // Cycle B: allocate 4 chunks, then reset + `Frame::trim(0)` (releases `current` warm too).
                for blk in 0..4usize {
                    let pat = ((cycle.wrapping_mul(13)).wrapping_add(blk)) as u8;
                    let slice = frame.alloc_slice_fill_with(1 << 20, |_| pat);
                    assert_eq!(slice[0], pat);
                    assert_eq!(slice[(1 << 20) - 1], pat);
                }
                assert!(frame.committed() >= 4 * CHUNK);
                let before =
                    blaze_meter::Meter::now().cells.calls[blaze_meter::Call::Other as usize];
                frame.reset();
                frame.trim(0);
                let after =
                    blaze_meter::Meter::now().cells.calls[blaze_meter::Call::Other as usize];
                trim_other_calls += after - before;
                assert_eq!(frame.committed(), 0);
            }
        });

        assert_eq!(
            trim_other_calls, 0,
            "warm Frame::trim under cap must issue 0 purge syscalls (saw {trim_other_calls})"
        );
        assert_eq!(used.allocations, 0, "warm Frame::trim loop allocates nothing on global heap");
    })
    .join()
    .expect("warm trim thread");
}

/// Over the warm cap, `Space::trim_to` enforces a single-trimmer `AtomicBool`, sorts and coalesces
/// contiguous chunk indices into merged ranges, purges them via `Region::purge_batch`, and
/// conserves every chunk. Also verifies dynamic CPU-scaled `(keep, most)` bounds.
#[cfg(not(blaze_check))]
#[test]
fn batched_coalesced_purge_over_cap_merges_contiguous_chunks_and_conserves_all() {
    use crate::chunks::{coalesce_chunk_ranges, test_support, warm_bounds_for_cpus};

    // Dynamic warm bounds scale linearly with cores inside [32, 256] (keep) and [64, 512] (most).
    assert_eq!(warm_bounds_for_cpus(0), (32, 64));
    assert_eq!(warm_bounds_for_cpus(1), (32, 64));
    assert_eq!(warm_bounds_for_cpus(16), (32, 64));
    assert_eq!(warm_bounds_for_cpus(18), (36, 72));
    assert_eq!(warm_bounds_for_cpus(64), (128, 256));
    assert_eq!(warm_bounds_for_cpus(128), (256, 512));
    assert_eq!(warm_bounds_for_cpus(512), (256, 512));

    // Coalescing contiguous ascending chunk indices merges adjacent 2 MiB chunks into single ranges.
    let mut out = [const { 0usize..0usize }; 16];
    let n = coalesce_chunk_ranges(&[0, 1, 2, 5, 6, 10], 2048, &mut out);
    assert_eq!(n, 3);
    assert_eq!(out[0], 0..(3 * CHUNK));
    assert_eq!(out[1], (5 * CHUNK)..(7 * CHUNK));
    assert_eq!(out[2], (10 * CHUNK)..(11 * CHUNK));

    let contig: Vec<u32> = (4..20).collect();
    let n_contig = coalesce_chunk_ranges(&contig, 2048, &mut out);
    assert_eq!(n_contig, 1, "16 contiguous chunks coalesce into 1 range");
    assert_eq!(out[0], (4 * CHUNK)..(20 * CHUNK));

    // Isolated Space<1> over-cap purge: single-trimmer gate + coalesced batch purge + conservation.
    test_support::run_batched_purge_over_cap();
}

/// Deterministic concurrency & conservation test (Rule 43):
/// 1. Seeded oracle simulation of 8 per-worker magazines over an isolated `Space<1>` asserting
///    exact chunk conservation `held + magazines + warm + cold == carved` at every step and exact
///    permutation `0..carved` at audit (zero lost chunks, zero duplicates).
/// 2. 16-thread concurrent stress over both `Frame::with_reserve` (`task == false`) and
///    `frame::task` (`task == true`) exercising per-worker 128-way magazines, batch-4 refill/spill,
///    warm `Frame::trim`, concurrent `settle_spare`, and `chunks::trim` with unique byte-pattern
///    verification (zero aliasing/corruption).
#[cfg(not(blaze_check))]
#[test]
fn deterministic_chunk_magazine_conservation_under_concurrent_load() {
    use super::{Frame, ask_spare_cool, settle_spare};
    use crate::chunks;

    // Part 1: Deterministic seeded conservation simulation with exact step-by-step oracle.
    for seed in [0x51a7_0001u64, 0x9e37_79b9_7f4a_7c15u64] {
        chunks::test_support::run_magazine_conservation_sim(seed, 2_000);
    }

    // Part 2: 16 concurrent threads exercising real per-worker magazines + Space + trim.
    let handles: Vec<_> = (0..16usize)
        .map(|tid| {
            thread::spawn(move || {
                let mut rng = blaze_rng::SplitMix64::new(0xfeed_face_0000_0000 ^ (tid as u64));
                let mut frame = Frame::with_reserve(32 << 20, Tag::Other).expect("non-task frame");
                for round in 0..24usize {
                    let blocks = 1 + (rng.next_u64() as usize) % 10;
                    let keep = if round % 3 == 0 { 0 } else { CHUNK };
                    // Non-task frame (`task == false`) hitting per-worker magazine & batch-4 spill.
                    frame.with_reset(keep, |f| {
                        let mut slices = Vec::with_capacity(blocks);
                        for blk in 0..blocks {
                            let tag_byte =
                                ((tid.wrapping_mul(31)) ^ (round.wrapping_mul(17)) ^ blk) as u8;
                            let s = f.alloc_slice_fill_with(1 << 20, |_| tag_byte);
                            slices.push((s.as_ptr(), s.len(), tag_byte));
                        }
                        for (ptr, len, expected) in slices {
                            // SAFETY: live inside `f`'s borrow for this `with_reset` scope.
                            let bytes = unsafe { core::slice::from_raw_parts(ptr, len) };
                            assert_eq!(bytes[0], expected, "chunk start corrupted on tid {tid}");
                            assert_eq!(
                                bytes[len - 1],
                                expected,
                                "chunk end corrupted on tid {tid}"
                            );
                        }
                    });
                    // Task frame (`task == true`) hitting Shelf + per-worker magazine.
                    task(Tag::Codegen, |f| {
                        let task_blocks = 1 + (rng.next_u64() as usize) % 6;
                        for blk in 0..task_blocks {
                            let pat = ((tid.wrapping_mul(19)).wrapping_add(round + blk)) as u8;
                            let s = f.alloc_slice_fill_with(1 << 20, |_| pat);
                            assert_eq!(s[0], pat);
                            assert_eq!(s[(1 << 20) - 1], pat);
                        }
                    });
                    if round == 12 && tid == 0 {
                        ask_spare_cool();
                    }
                    if round == 16 {
                        let _ = settle_spare();
                    }
                    if round == 20 && tid == 1 {
                        let _ = chunks::trim();
                    }
                }
                trim_spare(0);
            })
        })
        .collect();

    for handle in handles {
        handle.join().expect("magazine stress worker");
    }
    let _ = chunks::trim();
}

/// `settle_spare()` on `ask_spare_cool` cools ONLY the calling thread's own span shard
/// (`cool_span_pool_shard(thread_span_shard())`) using `discard_after` (zero `MAP_FIXED` calls),
/// leaving other workers' shards untouched instead of locking all 128 shards.
#[test]
fn settle_spare_cools_only_calling_thread_span_shard_without_map_fixed() {
    use std::sync::{
        Arc,
        atomic::{AtomicBool, AtomicUsize, Ordering},
    };

    use super::{
        Frame, ask_spare_cool, cool_span_pool_shard, pooled_span_bytes_shard, settle_spare,
        thread_span_shard, trim_span_pool_shard,
    };

    let ready_a = Arc::new(AtomicBool::new(false));
    let ready_b = Arc::new(AtomicBool::new(false));
    let cool_done_a = Arc::new(AtomicBool::new(false));
    let shard_a = Arc::new(AtomicUsize::new(usize::MAX));
    let shard_b = Arc::new(AtomicUsize::new(usize::MAX));

    let ha = {
        let (ready_a, ready_b, cool_done_a, shard_a, shard_b) = (
            Arc::clone(&ready_a),
            Arc::clone(&ready_b),
            Arc::clone(&cool_done_a),
            Arc::clone(&shard_a),
            Arc::clone(&shard_b),
        );
        thread::spawn(move || {
            while settle_spare() {}
            let my_shard = thread_span_shard();
            shard_a.store(my_shard, Ordering::Release);
            {
                let frame = Frame::new(Tag::Other).expect("frame a");
                let big = frame.alloc_slice_fill_with(3 << 20, |i| i as u8);
                assert_eq!(big[(3 << 20) - 1], ((3 << 20) - 1) as u8);
            }
            assert!(
                pooled_span_bytes_shard(my_shard) >= SPAN_WARM,
                "shard A holds a warm span before cool"
            );
            ready_a.store(true, Ordering::Release);
            while !ready_b.load(Ordering::Acquire) {
                thread::yield_now();
            }
            let other_shard = shard_b.load(Ordering::Acquire);
            assert_ne!(my_shard, other_shard, "two workers get distinct round-robin span shards");

            // Single-shard cool uses `discard_after` (0 MAP_FIXED/mmap calls) and never touches
            // thread B's shard.
            let before_mmap =
                blaze_meter::Meter::now().cells.calls[blaze_meter::Call::Mmap as usize];
            cool_span_pool_shard(my_shard);
            let after_mmap =
                blaze_meter::Meter::now().cells.calls[blaze_meter::Call::Mmap as usize];
            assert_eq!(
                after_mmap, before_mmap,
                "discard_after cooling must issue 0 MAP_FIXED/mmap syscalls"
            );
            let a_after = pooled_span_bytes_shard(my_shard);
            assert!(
                a_after > 0 && a_after < SPAN_WARM,
                "thread A's shard cooled to one granule (got {a_after})"
            );
            let b_while = pooled_span_bytes_shard(other_shard);
            assert!(
                b_while >= SPAN_WARM,
                "cooling shard A must not touch shard B (got {b_while})"
            );

            // Re-warm shard A and verify `ask_spare_cool()` + `settle_spare()` cools shard A
            // alone (leaving shard B warm).
            {
                let frame = Frame::new(Tag::Other).expect("frame a2");
                let big = frame.alloc_slice_fill_with(3 << 20, |i| i as u8);
                assert_eq!(big[(3 << 20) - 1], ((3 << 20) - 1) as u8);
            }
            ask_spare_cool();
            assert!(settle_spare(), "thread A answers ask_spare_cool");
            let a_settled = pooled_span_bytes_shard(my_shard);
            assert!(
                a_settled < SPAN_WARM,
                "thread A's settle_spare cooled its own shard (got {a_settled})"
            );
            let b_after_a_settle = pooled_span_bytes_shard(other_shard);
            assert!(
                b_after_a_settle >= SPAN_WARM,
                "thread A's settle_spare must not touch thread B's shard (got {b_after_a_settle})"
            );
            cool_done_a.store(true, Ordering::Release);
            trim_span_pool_shard(my_shard);
        })
    };

    let hb = {
        let (ready_a, ready_b, cool_done_a, shard_b) = (
            Arc::clone(&ready_a),
            Arc::clone(&ready_b),
            Arc::clone(&cool_done_a),
            Arc::clone(&shard_b),
        );
        thread::spawn(move || {
            while settle_spare() {}
            let my_shard = thread_span_shard();
            shard_b.store(my_shard, Ordering::Release);
            {
                let frame = Frame::new(Tag::Other).expect("frame b");
                let big = frame.alloc_slice_fill_with(3 << 20, |i| (i ^ 0x5a) as u8);
                assert_eq!(big[(3 << 20) - 1], (((3 << 20) - 1) ^ 0x5a) as u8);
            }
            assert!(
                pooled_span_bytes_shard(my_shard) >= SPAN_WARM,
                "shard B holds a warm span before cool"
            );
            ready_b.store(true, Ordering::Release);
            while !ready_a.load(Ordering::Acquire) || !cool_done_a.load(Ordering::Acquire) {
                thread::yield_now();
            }
            assert!(settle_spare(), "thread B answers ask_spare_cool on its own shard");
            let b_after = pooled_span_bytes_shard(my_shard);
            assert!(
                b_after < SPAN_WARM,
                "thread B's settle_spare cooled its own shard (got {b_after})"
            );
            trim_span_pool_shard(my_shard);
        })
    };

    ha.join().expect("thread A");
    hb.join().expect("thread B");
}
