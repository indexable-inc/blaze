//! What a span costs: ns per span (open, enter, exit, close) at 1 and 8 threads, for blaze_trace
//! with nothing recording and blaze_trace recording into its rings, plus the 1-thread ladder
//! against the raw counter + slot-write floor.
//!
//! The historical comparison against the third-party `tracing` crate is recorded in `src/lib.rs`
//! (D178); `tracing` has been removed from this crate's dev-dependencies.
//!
//! The rings are blaze_trace's: per thread, 32-byte slots (stamp, site and depth, tick, span),
//! overwrite-oldest with an exact lost count, the tick read from the CPU counter in user space
//! (`cntvct_el0` on arm64, `rdtsc` on x86-64). A span is two entries: one at enter, one at
//! exit. The floor line times that alone: two counter reads and two slot writes.

use std::{
    hint::black_box,
    sync::{Arc, Barrier, atomic::AtomicU64},
    time::{Duration, Instant},
};

use blaze_trace::record::{self, Rings};

const SPANS: u64 = 2_000_000;

/// One edge of a span written straight into the thread's ring: the floor.
#[inline(always)]
fn edge(site: u64, began: bool) {
    let _ = black_box(record::emit([0x80 | u64::from(began) | site << 32, record::counter(), site]));
}

#[derive(Clone, Copy)]
enum Case {
    OursOff,
    OursRing,
}

impl Case {
    fn name(self) -> &'static str {
        match self {
            Case::OursOff => "blaze_trace, no sink",
            Case::OursRing => "blaze_trace, ring",
        }
    }
}

/// Each case's loop has its own callsite, so no case's cached interest is another's.
fn ours_loop() {
    for i in 0..SPANS {
        let _span = blaze_trace::info_span!("cost").entered();
        black_box(i);
    }
}

fn ours_ring_loop() {
    for i in 0..SPANS {
        let _span = blaze_trace::info_span!("cost_ring").entered();
        black_box(i);
    }
}

/// ns per span on this thread.
fn one(case: Case) -> f64 {
    let start = Instant::now();
    match case {
        Case::OursOff => ours_loop(),
        Case::OursRing => ours_ring_loop(),
    }
    start.elapsed().div_duration_f64(Duration::from_nanos(SPANS))
}

/// The mean ns per span over `threads` threads running `case` at once.
fn run(case: Case, threads: u16) -> f64 {
    let gate = Arc::new(Barrier::new(usize::from(threads)));
    let handles: Vec<_> = (0..threads)
        .map(|_| {
            let gate = Arc::clone(&gate);
            std::thread::spawn(move || {
                gate.wait();
                one(case)
            })
        })
        .collect();
    let total: f64 = handles.into_iter().map(|handle| match handle.join() {
        Ok(ns) => ns,
        Err(payload) => std::panic::resume_unwind(payload),
    }).sum();
    total / f64::from(threads)
}

/// ns per iteration of `body`, run `SPANS` times on this thread.
#[inline(always)]
fn per(mut body: impl FnMut(u64)) -> f64 {
    let start = Instant::now();
    for i in 0..SPANS {
        body(black_box(i));
    }
    start.elapsed().div_duration_f64(Duration::from_nanos(SPANS))
}

/// The disabled path's intended cost: a static word, loaded relaxed, and a branch.
static FLAG: core::sync::atomic::AtomicU32 = core::sync::atomic::AtomicU32::new(0);

static LADDER_META: blaze_trace::Metadata<'static> = blaze_trace::Metadata::new(
    "ladder_site",
    "cost",
    blaze_trace::Level::INFO,
    Some(file!()),
    Some(line!()),
    Some(module_path!()),
    blaze_trace::field::FieldSet::new(&[]),
    blaze_trace::Kind::SPAN,
);
static LADDER_SITE: blaze_trace::Site = blaze_trace::Site::new(&LADDER_META);

/// The ladder: each line one step more than the last, on one thread, with its difference from
/// the line before. Its first part runs before the rings are installed (nothing records).
fn ladder_off(lines: &mut Vec<(&'static str, f64)>) {
    use core::sync::atomic::Ordering::Relaxed;
    lines.push(("(a) empty loop", per(|i| _ = black_box(i))));
    lines.push((
        "(b) static AtomicU32 load + branch",
        per(|i| {
            if black_box(&FLAG).load(Relaxed) & 3 != 0 {
                black_box(i);
            }
        }),
    ));
    lines.push(("(b2) Site::how alone, nothing records", per(|_| _ = black_box(LADDER_SITE.how().is_some()))));
    lines.push((
        "(c0) Span::none() made and dropped",
        per(|i| {
            let span = black_box(blaze_trace::Span::none());
            drop(span);
            black_box(i);
        }),
    ));
    lines.push((
        "(c1) the disabled macro, not entered",
        per(|i| {
            let _span = blaze_trace::info_span!("ladder_off_open");
            black_box(i);
        }),
    ));
    lines.push((
        "(c) the disabled macro, entered",
        per(|i| {
            let _span = blaze_trace::info_span!("ladder_off").entered();
            black_box(i);
        }),
    ));
    lines.push(("(d) one counter read", per(|_| _ = black_box(record::counter()))));
    lines.push((
        "(e) two counter reads",
        per(|_| {
            black_box(record::counter());
            black_box(record::counter());
        }),
    ));
    lines.push(("(f) the thread-state pointer (thread-local)", per(|_| _ = black_box(record::thread_state()))));
}

/// A ring of 32-byte slots of the example's own, to take the protocol's stores apart.
static SLOTS: [AtomicU64; 4 * 4096] = [const { AtomicU64::new(0) }; 4 * 4096];
static HEAD: AtomicU64 = AtomicU64::new(0);

#[inline(always)]
fn slot(i: u64) -> &'static [AtomicU64] {
    let Ok(index) = usize::try_from(i & 4095) else { panic!("12-bit slot index") };
    let at = index * 4;
    &black_box(&SLOTS)[at..at + 4]
}

/// The ladder's second part, once the rings are installed.
fn ladder_on(lines: &mut Vec<(&'static str, f64)>) {
    use core::sync::atomic::Ordering::{Relaxed, Release};
    lines.push((
        "(g1) 4 relaxed stores into a slot",
        per(|i| {
            let s = slot(i);
            for (w, it) in (0u64..).zip(s) {
                it.store(i + w, Relaxed);
            }
        }),
    ));
    lines.push((
        "(g2) 3 relaxed + the stamp Release",
        per(|i| {
            let s = slot(i);
            for (w, it) in (0u64..).zip(&s[1..]) {
                it.store(i + w, Relaxed);
            }
            s[0].store(i << 1, Release);
        }),
    ));
    lines.push((
        "(g3) + busy stamp first, dmb ishst",
        per(|i| {
            let s = slot(i);
            s[0].store(i << 1 | 1, Relaxed);
            #[cfg(target_arch = "aarch64")]
            // SAFETY: AArch64 DMB ISHST orders stores without touching registers, flags or stack.
            unsafe {
                core::arch::asm!("dmb ishst", options(nostack, preserves_flags));
            }
            for (w, it) in (0u64..).zip(&s[1..]) {
                it.store(i + w, Relaxed);
            }
            s[0].store(i << 1, Release);
        }),
    ));
    lines.push((
        "(g4) + the head Release",
        per(|i| {
            let s = slot(i);
            s[0].store(i << 1 | 1, Relaxed);
            #[cfg(target_arch = "aarch64")]
            // SAFETY: AArch64 DMB ISHST orders stores without touching registers, flags or stack.
            unsafe {
                core::arch::asm!("dmb ishst", options(nostack, preserves_flags));
            }
            for (w, it) in (0u64..).zip(&s[1..]) {
                it.store(i + w, Relaxed);
            }
            s[0].store(i << 1, Release);
            HEAD.store(i + 1, Release);
        }),
    ));
    lines.push((
        "(g5) the same stores, no barrier",
        per(|i| {
            let s = slot(i);
            s[0].store(i << 1 | 1, Relaxed);
            for (w, it) in (0u64..).zip(&s[1..]) {
                it.store(i + w, Relaxed);
            }
            s[0].store(i << 1, Release);
            HEAD.store(i + 1, Release);
        }),
    ));
    lines.push(("(g) one ring write, no counter", per(|i| _ = black_box(record::emit([0x80, i, i])))));
    lines.push((
        "(h) two slot writes",
        per(|i| {
            let _ = black_box(record::emit([0x80, i, i]));
            let _ = black_box(record::emit([0x81, i, i]));
        }),
    ));
    lines.push((
        "(h2) two slot writes, two counter reads",
        per(|i| {
            let _ = black_box(record::emit([0x80, record::counter(), i]));
            let _ = black_box(record::emit([0x81, record::counter(), i]));
        }),
    ));
    lines.push((
        "(i) the full span, rings",
        per(|i| {
            let _span = blaze_trace::info_span!("ladder_ring").entered();
            black_box(i);
        }),
    ));
}

fn main() {
    let mut ladder = Vec::new();
    ladder_off(&mut ladder);
    println!("{:<40} {:>10} {:>10}", "case", "1 thread", "8 threads");
    // The loop alone, to subtract from every line.
    let empty = {
        let start = Instant::now();
        for i in 0..SPANS {
            black_box(i);
        }
        start.elapsed().div_duration_f64(Duration::from_nanos(SPANS))
    };
    println!("{:<40} {:>10.2}", "empty loop", empty);
    // Nothing records until the rings are installed, once a process: the nothing-records case
    // runs first.
    println!("{:<40} {:>10.2} {:>10.2}", Case::OursOff.name(), run(Case::OursOff, 1), run(Case::OursOff, 8));
    // The example is its own entry: its heap is the test capability (blaze-own's `testing`).
    let heap = blaze_own::testing::heap().shared();
    let rings = match Rings::new_in(64, 1 << 12, heap) {
        Ok(rings) => blaze_own::Box::leak_static(blaze_own::Box::new_in(rings, heap)),
        Err(error) => panic!("ring creation failed {error:?}"),
    };
    if let Err(error) = blaze_trace::install_rings(blaze_trace::RingConfig {
        rings,
        wants: |_| true,
        clock: record::Clock::Counter,
        limits: blaze_trace::TraceLimits::SHIPPED,
    }) {
        panic!("ring installation failed {error:?}");
    }
    ladder_on(&mut ladder);
    println!("{:<40} {:>10.2} {:>10.2}", Case::OursRing.name(), run(Case::OursRing, 1), run(Case::OursRing, 8));
    let floor = {
        let start = Instant::now();
        for i in 0..SPANS {
            edge(i & 0xffff, true);
            edge(i & 0xffff, false);
        }
        start.elapsed().div_duration_f64(Duration::from_nanos(SPANS))
    };
    println!("{:<40} {:>10.2}", "floor: two ticks, two slot writes", floor);
    println!("counter: {:?} Hz; entries not recorded: {}", record::counter_hz(), record::unrecorded());
    println!();
    println!("{:<44} {:>8} {:>8}", "ladder (1 thread)", "ns", "step");
    let mut before = 0.0;
    for (name, ns) in &ladder {
        println!("{:<44} {:>8.2} {:>+8.2}", name, ns, ns - before);
        before = *ns;
    }
}
