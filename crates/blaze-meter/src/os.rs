//! The system's readings of this thread and of the process, by blaze-sys (the one home of
//! system calls): what each system gives, and a typed [`Why`] for what it does not.
//!
//! | reading | macOS, a thread | Linux, a thread | macOS, the process | Linux, the process |
//! |---|---|---|---|---|
//! | instructions, cycles | `thread_selfcounts(THSC_TIME_CPI)` (private) | `perf_event_open` group, user mode | `proc_pid_rusage(V4)` `ri_instructions`, `ri_cycles` | not built: [`Why::NotOnThisSystem`] (one perf counter per thread is not a process total) |
//! | user, system time | the same call, Mach units | `getrusage(RUSAGE_THREAD)` | `getrusage(RUSAGE_SELF)` | `getrusage(RUSAGE_SELF)` |
//! | page faults | [`Why::NotPerThread`] | `getrusage(RUSAGE_THREAD)` | `getrusage(RUSAGE_SELF)` | `getrusage(RUSAGE_SELF)` |

use crate::{Process, Reading, System, Why};

/// Both getrusage ABIs return seconds and microseconds. Clamp at the same
/// limit as Reading::plus so a large process total cannot roll backwards.
#[cfg(any(all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64")), target_os = "macos", test))]
fn timeval_ns(sec: i64, usec: i64) -> u64 {
    sec.max(0).unsigned_abs().saturating_mul(1_000_000_000).saturating_add(usec.max(0).unsigned_abs().saturating_mul(1_000))
}

#[cfg(any(all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64")), test))]
fn rss_bytes(kib: i64) -> u64 {
    kib.max(0).unsigned_abs().saturating_mul(1024)
}

#[cfg(target_os = "macos")]
mod mach {
    use core::sync::atomic::{AtomicU64, Ordering};

    /// The timebase, read once: `numer << 32 | denom`, 0 before the first read. Two first reads
    /// that race read and store the same value.
    static TIMEBASE: AtomicU64 = AtomicU64::new(0);

    /// `units` of Mach absolute time in nanoseconds.
    pub(super) fn ns(units: u64) -> u64 {
        let mut base = TIMEBASE.load(Ordering::Relaxed);
        if base == 0 {
            let (numer, denom) = blaze_sys::macos::timebase();
            base = (u64::from(numer) << 32) | u64::from(denom.max(1));
            TIMEBASE.store(base, Ordering::Relaxed);
        }
        let (numer, denom) = (base >> 32, base & 0xffff_ffff);
        u64::try_from(u128::from(units) * u128::from(numer) / u128::from(denom)).map_or(u64::MAX, |ns| ns)
    }
}

#[cfg(target_os = "macos")]
pub(crate) fn thread() -> System {
    match blaze_sys::macos::thread_counts() {
        Err(errno) => System { minor_faults: Reading::Unavailable(Why::NotPerThread), major_faults: Reading::Unavailable(Why::NotPerThread), ..System::none(Why::Refused(errno.name())) },
        Ok(counts) => {
            let ran = counts.user_mach != 0 || counts.system_mach != 0;
            let (instructions, cycles) = if ran && counts.instructions == 0 && counts.cycles == 0 {
                (Reading::Unavailable(Why::ZeroOnThisHardware), Reading::Unavailable(Why::ZeroOnThisHardware))
            } else {
                (Reading::Got(counts.instructions), Reading::Got(counts.cycles))
            };
            System {
                instructions,
                cycles,
                user_ns: Reading::Got(mach::ns(counts.user_mach)),
                system_ns: Reading::Got(mach::ns(counts.system_mach)),
                minor_faults: Reading::Unavailable(Why::NotPerThread),
                major_faults: Reading::Unavailable(Why::NotPerThread),
            }
        }
    }
}

#[cfg(target_os = "macos")]
pub(crate) fn process() -> Process {
    use blaze_sys::macos::RusageInfoV4 as V4;
    match blaze_sys::macos::process_usage() {
        Err(errno) => Process { system: System::none(Why::Refused(errno.name())), most_resident: Reading::Unavailable(Why::Refused(errno.name())) },
        Ok((usage, info)) => {
            let ns = |t: blaze_sys::macos::Timeval| timeval_ns(t.sec, i64::from(t.usec));
            let word = |index: usize| info.words.get(index).copied().map_or(Reading::Unavailable(Why::NotOnThisSystem), Reading::Got);
            Process {
                system: System {
                    instructions: word(V4::INSTRUCTIONS),
                    cycles: word(V4::CYCLES),
                    user_ns: Reading::Got(ns(usage.user)),
                    system_ns: Reading::Got(ns(usage.system)),
                    minor_faults: Reading::Got(usage.minflt.max(0).unsigned_abs()),
                    major_faults: Reading::Got(usage.majflt.max(0).unsigned_abs()),
                },
                most_resident: word(V4::MOST_FOOTPRINT),
            }
        }
    }
}

#[cfg(all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64")))]
mod perf {
    use core::cell::Cell;

    use blaze_sys::Errno;
    use blaze_sys::linux::{PerfCounters, perf_counters_open, perf_counters_read};

    use crate::{Reading, Why};

    /// Keep both owners together so a failed read closes the entire group. A successful
    /// group still lives until process exit: native thread locals have no exit destructor.
    #[thread_local]
    static GROUP: Cell<Option<Result<PerfCounters, Errno>>> = Cell::new(None);

    pub(super) fn read() -> (Reading, Reading) {
        let group = match GROUP.take() {
            Some(group) => group,
            None => loop {
                match perf_counters_open() {
                    Err(Errno::Intr) => {}
                    Err(errno) => break Err(errno),
                    Ok(counters) => break Ok(counters),
                }
            },
        };
        let counts = group.and_then(|counters| -> Result<(PerfCounters, (u64, u64)), Errno> {
            loop {
                match perf_counters_read(counters.instructions.fd()) {
                    Err(Errno::Intr) => {}
                    Err(errno) => break Err(errno),
                    Ok(pair) => break Ok((counters, pair)),
                }
            }
        });
        match counts {
            Ok((counters, (instructions, cycles))) => {
                GROUP.set(Some(Ok(counters)));
                (Reading::Got(instructions), Reading::Got(cycles))
            }
            Err(errno) => {
                GROUP.set(Some(Err(errno)));
                let why = Reading::Unavailable(Why::Refused(errno.name()));
                (why, why)
            }
        }
    }
}

/// `getrusage(who)` as readings, and the most resident in bytes.
#[cfg(all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64")))]
fn usage(who: blaze_sys::linux::Who) -> Result<(System, u64), Why> {
    let usage = blaze_sys::linux::getrusage(who).map_err(|errno| Why::Refused(errno.name()))?;
    let ns = |[sec, usec]: [i64; 2]| timeval_ns(sec, usec);
    // `rest` is `ru_ixrss` on: `ru_minflt` is its fourth, `ru_majflt` its fifth.
    let [_, _, _, minor, major, ..] = usage.rest;
    let system = System {
        instructions: Reading::Unavailable(Why::NotOnThisSystem),
        cycles: Reading::Unavailable(Why::NotOnThisSystem),
        user_ns: Reading::Got(ns(usage.user)),
        system_ns: Reading::Got(ns(usage.system)),
        minor_faults: Reading::Got(minor.max(0).unsigned_abs()),
        major_faults: Reading::Got(major.max(0).unsigned_abs()),
    };
    Ok((system, rss_bytes(usage.max_rss_kb)))
}

#[cfg(test)]
#[test]
fn rusage_units_and_limits() {
    assert_eq!(timeval_ns(2, 17), 2_000_017_000);
    assert_eq!(timeval_ns(-1, -1), 0);
    assert_eq!(timeval_ns(i64::MAX, 1), u64::MAX);
    assert_eq!(timeval_ns(18_446_744_073, 709_552), u64::MAX);
    assert_eq!(rss_bytes(1_024), 1_048_576);
    assert_eq!(rss_bytes(i64::MAX), u64::MAX);
}

#[cfg(all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64")))]
pub(crate) fn thread() -> System {
    let (instructions, cycles) = perf::read();
    match usage(blaze_sys::linux::Who::Thread) {
        Ok((system, _)) => System { instructions, cycles, ..system },
        Err(why) => System { instructions, cycles, ..System::none(why) },
    }
}

#[cfg(all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64")))]
pub(crate) fn process() -> Process {
    match usage(blaze_sys::linux::Who::Process) {
        Ok((system, most)) => Process { system, most_resident: Reading::Got(most) },
        Err(why) => Process { system: System::none(why), most_resident: Reading::Unavailable(why) },
    }
}

#[cfg(not(any(all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64")), target_os = "macos")))]
pub(crate) fn thread() -> System {
    System::none(Why::NotOnThisSystem)
}

#[cfg(not(any(all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64")), target_os = "macos")))]
pub(crate) fn process() -> Process {
    Process { system: System::none(Why::NotOnThisSystem), most_resident: Reading::Unavailable(Why::NotOnThisSystem) }
}
