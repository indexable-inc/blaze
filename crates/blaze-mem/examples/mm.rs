//! The kernel's address-space lock under a cold build's memory traffic (2026-11-05: a cold
//! `blaze check --workspace --tests` on 64 cores spent 99.7% of its CPU in the page-fault
//! handler, each `madvise` or `mmap` taking 4 to 5 s).
//!
//! Every thread of the machine does what the query database's workers do on a cold build: takes
//! the next node of one shared column (`Dense::ensure`, then the store of its key, as
//! `node_of` does), carves a row page from one shared heap every few nodes (`Heap::alloc`), and
//! runs a frame task every few nodes, one in `SPAN_EVERY` of which allocates past a chunk (a
//! span). Every page each touches is a first touch.
//!
//! It prints the wall time, the process's user and system CPU and minor faults, and every
//! virtual-memory call blaze made (`blaze_mem::syscalls`), with its total and slowest time.
//! Compare two trees' lines.
//!
//! Run: `blaze run --release -p blaze-mem --example mm`.

use core::alloc::Layout;
use core::{
    hint::black_box,
    sync::atomic::{AtomicU64, AtomicUsize, Ordering},
};
// A measuring driver: the machine's threads, a barrier and the wall clock are what it measures.
use std::{
    sync::Barrier,
    time::{Duration, Instant},
};

use blaze_mem::{Region, Tag, frame, syscalls};

/// Nodes each thread takes.
const NODES_PER_THREAD: usize = 1 << 20;
/// A node row's bytes (`NodeRow`: key and color).
const NODE_BYTES: usize = 16;
/// The column's reservation: the query database's `NODES`.
const NODE_CAPACITY: usize = 1 << 28;
/// A row page carved every this many nodes, of `ROW_PAGE` bytes.
const ROW_EVERY: usize = 4;
const ROW_PAGE: usize = 512;
/// The heap's reservation.
const HEAP_BYTES: usize = 64 << 30;
/// A frame task every this many nodes, allocating `TASK_BYTES` in 256-byte pieces.
const TASK_EVERY: usize = 64;
const TASK_BYTES: usize = 64 << 10;
/// One task in this many also allocates `SPAN_BYTES` at once: past a chunk, so a span.
const SPAN_EVERY: usize = 256;
const SPAN_BYTES: usize = 4 << 20;

#[cfg(any(target_os = "linux", target_os = "macos"))]
fn rusage() -> Result<(f64, f64, i64), String> {
    let seconds = |sec: i64, usec: i64| -> Result<f64, String> {
        let sec = u64::try_from(sec).map_err(|err| format!("getrusage seconds: {err}"))?;
        let usec = u64::try_from(usec).map_err(|err| format!("getrusage microseconds: {err}"))?;
        Ok((Duration::from_secs(sec) + Duration::from_micros(usec)).as_secs_f64())
    };
    let usage = blaze_sys::posix::thread::process_rusage().map_err(|err| format!("getrusage: {err:?}"))?;
    #[cfg(target_os = "linux")]
    let (user, system, faults) = (
        seconds(usage.user[0], usage.user[1])?,
        seconds(usage.system[0], usage.system[1])?,
        usage.rest[3],
    );
    #[cfg(target_os = "macos")]
    let (user, system, faults) = (
        seconds(usage.user.sec, i64::from(usage.user.usec))?,
        seconds(usage.system.sec, i64::from(usage.system.usec))?,
        usage.minflt,
    );
    Ok((user, system, faults))
}

#[cfg(not(any(target_os = "linux", target_os = "macos")))]
fn rusage() -> Result<(f64, f64, i64), String> {
    Err("mm requires process resource usage on Linux or macOS".into())
}

fn main() -> Result<(), String> {
    let threads = std::thread::available_parallelism().map_err(|err| format!("parallelism: {err}"))?.get();
    // Bound both fetch_add counters before starting workers, even on hosts with over 256 CPUs.
    let total = threads.checked_mul(NODES_PER_THREAD).ok_or("node count overflow")?;
    let column = total.max(NODE_CAPACITY).checked_mul(NODE_BYTES).ok_or("column size overflow")?;
    let row_count = total / ROW_EVERY + usize::from(total % ROW_EVERY != 0);
    let rows = row_count.checked_mul(ROW_PAGE).ok_or("heap size overflow")?;
    let nodes = Region::reserve(column, Tag::Query).map_err(|err| format!("node column: {err:?}"))?;
    let heap = Region::reserve(rows.max(HEAP_BYTES), Tag::Query).map_err(|err| format!("row heap: {err:?}"))?;
    let next_node = AtomicUsize::new(0);
    let heap_top = AtomicUsize::new(0);
    let checksum = AtomicU64::new(0);
    let piece = Layout::from_size_align(256, 8).map_err(|err| format!("piece layout: {err}"))?;
    let big = Layout::from_size_align(SPAN_BYTES, 64).map_err(|err| format!("span layout: {err}"))?;
    let start = Barrier::new(threads + 1);
    let calls_before = syscalls::snapshot();
    let (user_before, sys_before, faults_before) = rusage()?;
    let began = std::thread::scope(|scope| {
        for _ in 0..threads {
            let (nodes, heap, next_node, heap_top, checksum, start) =
                (&nodes, &heap, &next_node, &heap_top, &checksum, &start);
            scope.spawn(move || {
                start.wait();
                let mut sum = 0u64;
                for i in 0..NODES_PER_THREAD {
                    let node = next_node.fetch_add(1, Ordering::Relaxed);
                    if let Err(err) = nodes.ensure((node + 1) * NODE_BYTES) {
                        panic!("grow node column: {err:?}");
                    }
                    let key = nodes.at(node * NODE_BYTES).cast::<AtomicU64>();
                    let Ok(node) = u64::try_from(node) else { panic!("node index exceeds u64") };
                    // SAFETY: ensure committed this fresh zero-filled slot. The page base and
                    // 16-byte stride align it, and fetch_add assigns it to this worker alone.
                    unsafe { key.as_ref() }.store(node + 1, Ordering::Relaxed);
                    if i % ROW_EVERY == 0 {
                        let at = heap_top.fetch_add(ROW_PAGE, Ordering::Relaxed);
                        if let Err(err) = heap.ensure(at + ROW_PAGE) {
                            panic!("grow row heap: {err:?}");
                        }
                        let row = heap.at(at).cast::<AtomicU64>();
                        let Ok(index) = u64::try_from(i) else { panic!("row index exceeds u64") };
                        // SAFETY: ensure committed this fresh zero-filled row. Its 512-byte
                        // stride keeps the slot aligned for AtomicU64 and fetch_add gives sole access.
                        unsafe { row.as_ref() }.store(index, Ordering::Relaxed);
                    }
                    if i % TASK_EVERY == 0 {
                        let span = (i / TASK_EVERY) % SPAN_EVERY == 0;
                        sum += frame::task(Tag::Other, |frame| {
                            let mut got = 0u64;
                            for _ in 0..TASK_BYTES / 256 {
                                let ptr = frame.alloc_layout(piece);
                                // SAFETY: alloc_layout returned 256 unique, live bytes for this task.
                                unsafe { ptr.as_ptr().write(1) };
                                got += 1;
                            }
                            if span {
                                let ptr = frame.alloc_layout(big);
                                for page in (0..SPAN_BYTES).step_by(4096) {
                                    // SAFETY: page is within the task's unique live SPAN_BYTES allocation.
                                    unsafe { ptr.as_ptr().add(page).write(1) };
                                }
                                got += 1;
                            }
                            black_box(got)
                        });
                    }
                }
                checksum.fetch_add(sum, Ordering::Relaxed);
            });
        }
        start.wait();
        Instant::now()
    });
    // The scope joined every thread: the wall time is from the start to that join.
    let wall = began.elapsed().as_secs_f64();
    let (user, sys, faults) = rusage()?;
    let calls = syscalls::snapshot();
    println!(
        "mm: {threads} threads, {} nodes, {} MiB of row pages, {} frame tasks ({} spans)",
        total,
        heap_top.load(Ordering::Relaxed) >> 20,
        total / TASK_EVERY,
        total / TASK_EVERY / SPAN_EVERY,
    );
    println!(
        "wall {wall:.3} s  user {:.2} s  sys {:.2} s  minor faults {}  (checksum {})",
        user - user_before,
        sys - sys_before,
        i128::from(faults) - i128::from(faults_before),
        checksum.load(Ordering::Relaxed),
    );
    println!("{:<28} {:>10} {:>12} {:>12}", "call", "count", "total ms", "slowest ms");
    for ((kind, after), (_, before)) in calls.iter().zip(calls_before.iter()) {
        let count = after.calls.wrapping_sub(before.calls);
        if count == 0 {
            continue;
        }
        println!(
            "{:<28} {:>10} {:>12.1} {:>12.3}",
            kind.name(),
            count,
            Duration::from_nanos(after.ns.wrapping_sub(before.ns)).as_secs_f64() * 1e3,
            Duration::from_nanos(after.max_ns).as_secs_f64() * 1e3,
        );
    }
    Ok(())
}
