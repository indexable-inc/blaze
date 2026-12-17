//! Round trips between two threads pinned to the CPUs named, through one cache line they
//! spin on and through a channel one of them sleeps on: what handing work from one core to
//! another costs. `cargo run --release -p blaze-core --example pingpong -- A B [ROUNDS]`
#![forbid(unsafe_code)]

use core::sync::atomic::{AtomicU64, Ordering};
use std::time::{Duration, Instant};

use crate::affinity::pin;

/// Pinning the calling thread to a CPU: `sched_setaffinity`, which std does not offer.
mod affinity {
    /// The calling thread pinned to `cpu` (Linux; elsewhere nothing).
    pub(crate) fn pin(cpu: usize) {
        #[cfg(target_os = "linux")]
        {
            use blaze_sys::posix::thread::{cpu_set_t, set_affinity};

            let mut set = cpu_set_t::EMPTY;
            assert!(set.insert(cpu), "CPU {cpu} exceeds the affinity mask");
            let pinned = set_affinity(&set);
            assert!(pinned.is_ok(), "pinning to CPU {cpu}: {pinned:?}");
        }
        #[cfg(not(target_os = "linux"))]
        let _ = cpu;
    }
}

/// A cache line of its own, and the one after it, which the prefetcher pulls in with it.
#[repr(align(128))]
struct Line(AtomicU64);

fn spun(a: usize, b: usize, rounds: u64) -> Duration {
    let line = Line(AtomicU64::new(0));
    std::thread::scope(|scope| {
        // Neither side should spin forever if the other fails to pin.
        pin(a);
        let (ready, started) = blaze_core::chan::bounded(1);
        let line = &line;
        scope.spawn(move || {
            pin(b);
            if let Err(error) = ready.send(()) {
                panic!("the timing thread is waiting: {error:?}");
            }
            for round in 0..rounds {
                while line.0.load(Ordering::Acquire) != 2 * round + 1 {
                    core::hint::spin_loop();
                }
                line.0.store(2 * round + 2, Ordering::Release);
            }
        });
        if let Err(error) = started.recv() {
            panic!("worker failed to pin: {error:?}");
        }
        let start = Instant::now();
        for round in 0..rounds {
            line.0.store(2 * round + 1, Ordering::Release);
            while line.0.load(Ordering::Acquire) != 2 * round + 2 {
                core::hint::spin_loop();
            }
        }
        start.elapsed()
    })
}

fn slept(a: usize, b: usize, rounds: u64) -> Duration {
    let (there, from_here) = blaze_core::chan::unbounded::<u64>();
    let (back, from_there) = blaze_core::chan::unbounded::<u64>();
    pin(a);
    std::thread::scope(|scope| {
        scope.spawn(move || {
            pin(b);
            for it in from_here {
                if back.send(it).is_err() {
                    break;
                }
            }
        });
        let start = Instant::now();
        for round in 0..rounds {
            if let Err(error) = there.send(round) {
                panic!("the other thread is there: {error:?}");
            }
            if let Err(error) = from_there.recv() {
                panic!("the other thread answers: {error:?}");
            }
        }
        let took = start.elapsed();
        drop(there);
        took
    })
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    use std::io::Write;
    let mut args = std::env::args().skip(1);
    let usage = "usage: pingpong A B [ROUNDS]";
    let a: usize = args.next().ok_or(usage)?.parse()?;
    let b: usize = args.next().ok_or(usage)?.parse()?;
    let rounds: u64 = args.next().map(|n| n.parse()).transpose()?.unwrap_or(1_000_000);
    if !(1..=u64::MAX / 2).contains(&rounds) {
        return Err("ROUNDS must be positive and fit two handoffs per round".into());
    }
    // One nanosecond per round makes the ratio the average round trip in nanoseconds.
    let per = |took: Duration, rounds: u64| took.div_duration_f64(Duration::from_nanos(rounds));
    let spin = per(spun(a, b, rounds), rounds);
    let sleep_rounds = (rounds / 10).max(1);
    let sleep = per(slept(a, b, sleep_rounds), sleep_rounds);
    writeln!(std::io::stdout(), "cpus {a} {b}: round trip spinning {spin:.0} ns, through a channel {sleep:.0} ns")?;
    Ok(())
}
