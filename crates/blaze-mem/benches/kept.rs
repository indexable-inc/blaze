//! The fast paths of `blaze_mem::Kept`: a warm take and give of one block, timed per pair, on
//! one thread and on several at once (each with blocks of its own, all of one class, so they
//! share the class's stack), and a batch taken then given back, as a tree's or a token tree's
//! blocks are (128 KiB a thread, so every thread's together stay under the class's keep and
//! on the warm path). Sizes: a cache line, a small tree, a page; all below the classes that
//! give their pages back as they are given.
//!
//! The last case measures trimming. A 4 MiB request budget buys 4194 blocks of 1000 bytes.
//! Their 1024-byte class takes them past the 4 MiB keep. We never touch the payloads.
//!
//! What it holds blaze to: a change to the classes costs no more on the warm cases than the
//! tree before it. It prints ns per pair for each case, the best of `ROUNDS`; compare two
//! builds' lines (an A/B run alternating the two binaries).
//!
//! Run: `blaze bench -p blaze-mem --bench kept`.

#![feature(allocator_api)]

use std::{
    alloc::{Allocator, Layout, handle_alloc_error},
    hint::black_box,
    sync::Barrier,
    thread,
    time::Instant,
};

use blaze_mem::{Kept, Tag};

/// Pairs timed per round and case on one thread.
const PAIRS: usize = 1 << 22;
/// Pairs each thread times per round on several threads at once: fewer, as threads sharing a
/// class's stack each pay about a hundred times a lone thread's pair.
const SHARED_PAIRS: usize = PAIRS >> 6;
/// Rounds per case; the best is printed.
const ROUNDS: usize = 7;
/// Bytes a batch takes before giving them back, on the warm path.
const BATCH_BYTES: usize = 128 << 10;
/// Bytes a batch past the class's keep takes.
const PAST_KEEP_BYTES: usize = 4 << 20;

const KEPT: Kept = Kept(Tag::Other);

fn pairs(layout: Layout, count: usize) -> usize {
    for _ in 0..count {
        // A worker unwinding during warmup would strand its peers at the barrier.
        let block = KEPT.allocate(layout).unwrap_or_else(|_| handle_alloc_error(layout));
        black_box(block);
        // SAFETY: The cast preserves the live allocation's base address. We return it
        // once to KEPT with its original layout and never use the pointer again.
        unsafe { KEPT.deallocate(block.cast(), layout) };
    }
    count
}

fn batch_of(bytes: usize, layout: Layout, count: usize) -> usize {
    let blocks = (bytes / layout.size()).max(1);
    let batches = (count / blocks).max(1);
    let mut held = vec![std::ptr::NonNull::<u8>::dangling(); blocks]; // alloc: the bench's list of held blocks
    for _ in 0..batches {
        for slot in &mut held {
            *slot = KEPT.allocate(layout).unwrap_or_else(|_| handle_alloc_error(layout)).cast();
        }
        black_box(&held);
        for &block in held.iter().rev() {
            // SAFETY: Every slot was overwritten with a distinct live KEPT allocation's
            // base pointer. This pass returns each once with its original layout.
            unsafe { KEPT.deallocate(block, layout) };
        }
    }
    // Count only complete batches. The product is at most count or one batch.
    batches * blocks
}

fn batches(layout: Layout, count: usize) -> usize {
    batch_of(BATCH_BYTES, layout, count)
}

fn batches_past_keep(layout: Layout, count: usize) -> usize {
    batch_of(PAST_KEEP_BYTES, layout, count / 8)
}

/// The best of `ROUNDS` on `threads` threads at once, in ns per completed pair.
fn timed(threads: usize, run: fn(Layout, usize) -> usize, layout: Layout) -> f64 {
    let pairs = if threads == 1 { PAIRS } else { SHARED_PAIRS };
    let mut best = f64::MAX;
    for _ in 0..ROUNDS {
        let barrier = Barrier::new(threads);
        let ns = thread::scope(|scope| {
            let workers: Vec<_> = (0..threads)
                .map(|_| {
                    let barrier = &barrier;
                    let worker = move || {
                        run(layout, pairs / 16);
                        barrier.wait();
                        let start = Instant::now();
                        let completed = run(layout, pairs);
                        let elapsed = start.elapsed();
                        let Ok(completed) = u32::try_from(completed) else {
                            panic!("completed pair count exceeds u32");
                        };
                        elapsed.as_secs_f64() * 1e9 / f64::from(completed)
                    };
                    thread::Builder::new().spawn_scoped(scope, worker).unwrap_or_else(|err| {
                        // Returning from the scope would join workers waiting for this one.
                        eprintln!("failed to start a Kept benchmark worker: {err}");
                        std::process::exit(1)
                    })
                })
                .collect();
            workers
                .into_iter()
                .map(|worker| match worker.join() {
                    Ok(ns) => ns,
                    Err(payload) => std::panic::resume_unwind(payload),
                })
                .fold(0.0, f64::max)
        });
        best = best.min(ns);
    }
    best
}

fn main() -> std::io::Result<()> {
    let threads = thread::available_parallelism()?.get().min(8);
    for size in [64, 1000, 4096] {
        let layout = Layout::from_size_align(size, 8).map_err(std::io::Error::other)?;
        println!("pair  {size:>5} B, 1 thread:  {:.2} ns", timed(1, pairs, layout));
        println!("pair  {size:>5} B, {threads} threads: {:.2} ns", timed(threads, pairs, layout));
        println!("batch {size:>5} B, 1 thread:  {:.2} ns", timed(1, batches, layout));
        println!("batch {size:>5} B, {threads} threads: {:.2} ns", timed(threads, batches, layout));
    }
    let layout = Layout::from_size_align(1000, 8).map_err(std::io::Error::other)?;
    println!("past keep  1000 B, 1 thread:  {:.2} ns", timed(1, batches_past_keep, layout));
    Ok(())
}
