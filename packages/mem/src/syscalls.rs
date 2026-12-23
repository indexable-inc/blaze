//! Counts of the kernel's virtual-memory calls this process made through [`crate::os`], each
//! with the time spent in it and its slowest call: what a profile or a bench quotes when it asks
//! how often blaze maps, unmaps, protects or advises memory, and how long the kernel kept it
//! there. On Linux every one of these but a populate and a purge takes the process's
//! `mmap_lock` for writing, so a slow one is a convoy: the faults of every other thread wait
//! behind it (2026-11-05, a cold `blaze check` on 64 cores spent 99.7% of its CPU in the fault
//! handler, each `madvise` and `mmap` taking 4 to 5 s).
//!
//! Relaxed atomics, a pair of clock reads per call: nothing next to a system call that changes
//! the address space.

use core::sync::atomic::{AtomicU64, Ordering};

// The meter's clock around each call: blaze-sys's one path for both systems,
// `posix::io::clock_gettime(ClockId::Monotonic)` (Linux: the raw system call, macOS:
// libSystem's through the cold table). Unix only: only Unix's calls are timed ([`timed`]).
#[cfg(any(target_os = "linux", target_os = "macos"))]
use blaze_sys::posix::io::{ClockId, clock_gettime};

/// Which call.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    /// `mmap` of a fresh reservation (and its alignment trims, counted as [`Kind::Munmap`]).
    Reserve,
    /// `mmap` with `MAP_FIXED` over part of a reservation: a decommit, or a hugetlb commit.
    MapFixed,
    /// `munmap`: a reservation released, or a reservation's alignment trims.
    Munmap,
    /// `mprotect`: a commit of a `PROT_NONE` reservation.
    Mprotect,
    /// `madvise` that gives pages back (`MADV_DONTNEED`, `MADV_FREE`, macOS' reusable).
    Purge,
    /// `madvise` that reclaims previously purged pages for reuse (`MADV_FREE_REUSE` on macOS).
    Reuse,
    /// `madvise` that prefaults (`MADV_POPULATE_WRITE`).
    Populate,
    /// Any other `madvise` (huge-page advice, `MADV_COLLAPSE`, `MADV_DONTFORK`) and `mbind`.
    Advise,
}

/// Every [`Kind`], in the order [`snapshot`] lists them.
pub const KINDS: [Kind; 8] = [
    Kind::Reserve,
    Kind::MapFixed,
    Kind::Munmap,
    Kind::Mprotect,
    Kind::Purge,
    Kind::Reuse,
    Kind::Populate,
    Kind::Advise,
];

impl Kind {
    /// Its name in a report.
    pub fn name(self) -> &'static str {
        match self {
            Kind::Reserve => "mmap (reserve)",
            Kind::MapFixed => "mmap (MAP_FIXED)",
            Kind::Munmap => "munmap",
            Kind::Mprotect => "mprotect",
            Kind::Purge => "madvise (purge)",
            Kind::Reuse => "madvise (reuse)",
            Kind::Populate => "madvise (populate)",
            Kind::Advise => "madvise (advice) / mbind",
        }
    }
}

/// Per-kind virtual-memory syscall counters, padded to 128 bytes (rule 86) so concurrent
/// `mmap`/`mprotect`/`madvise` updates across distinct kinds never false-share a cache line.
#[repr(align(128))]
struct Counter {
    calls: AtomicU64,
    ns: AtomicU64,
    max_ns: AtomicU64,
}

const _: () = assert!(core::mem::align_of::<Counter>() == 128);

impl Kind {
    fn counter(self) -> &'static Counter {
        static COUNTERS: [Counter; KINDS.len()] = [const {
            Counter {
                calls: AtomicU64::new(0),
                ns: AtomicU64::new(0),
                max_ns: AtomicU64::new(0),
            }
        }; KINDS.len()];
        let [reserve, fixed, unmap, protect, purge, reuse, populate, advise] = &COUNTERS;
        match self {
            Kind::Reserve => reserve,
            Kind::MapFixed => fixed,
            Kind::Munmap => unmap,
            Kind::Mprotect => protect,
            Kind::Purge => purge,
            Kind::Reuse => reuse,
            Kind::Populate => populate,
            Kind::Advise => advise,
        }
    }
}

/// What one kind of call came to.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Calls {
    pub calls: u64,
    pub ns: u64,
    pub max_ns: u64,
}

/// The monotonic clock now, in nanoseconds. Cost: one `clock_gettime` (on Linux the system
/// call, a few hundred nanoseconds: nothing next to the `mmap`/`madvise` it brackets). A clock
/// that refuses (a seccomp filter) is a stop naming it, as `std::time::Instant::now`'s was:
/// a meter that read 0 would report a wrong time and say nothing.
#[cfg(any(target_os = "linux", target_os = "macos"))]
#[inline]
fn monotonic_ns() -> u64 {
    match clock_gettime(ClockId::Monotonic) {
        Ok(now) => {
            // CLOCK_MONOTONIC returns nonnegative seconds and normalized nanoseconds.
            let sec = u64::from_ne_bytes(now.sec.to_ne_bytes());
            let nsec = u64::from_ne_bytes(now.nsec.to_ne_bytes());
            sec.saturating_mul(1_000_000_000).saturating_add(nsec)
        }
        Err(errno) => panic!("blaze-mem's syscall meter (syscalls.rs): clock_gettime(CLOCK_MONOTONIC) refused: {errno:?}"),
    }
}

/// Runs `call`, a system call of `kind`, counting it and its time.
#[cfg(any(target_os = "linux", target_os = "macos"))]
#[inline]
pub(crate) fn timed<R>(kind: Kind, call: impl FnOnce() -> R) -> R {
    let start = monotonic_ns();
    let got = call();
    let ns = monotonic_ns().saturating_sub(start);
    let counter = kind.counter();
    counter.calls.fetch_add(1, Ordering::Relaxed);
    counter.ns.fetch_add(ns, Ordering::Relaxed);
    counter.max_ns.fetch_max(ns, Ordering::Relaxed);
    // The thread's meter (D169): the same call, by the meter's kind, on the thread that made it.
    let metered = kind.metered();
    blaze_meter::call(metered);
    blaze_meter::call_took(metered, ns);
    got
}

impl Kind {
    /// The meter's kind of this call: the maps, unmaps and protects by name, the advice as
    /// [`blaze_meter::Call::Other`].
    pub const fn metered(self) -> blaze_meter::Call {
        match self {
            Kind::Reserve | Kind::MapFixed => blaze_meter::Call::Mmap,
            Kind::Munmap => blaze_meter::Call::Munmap,
            Kind::Mprotect => blaze_meter::Call::Mprotect,
            Kind::Purge | Kind::Reuse | Kind::Populate | Kind::Advise => blaze_meter::Call::Other,
        }
    }
}

/// The counts so far, one per [`KINDS`] entry.
pub fn snapshot() -> [(Kind, Calls); KINDS.len()] {
    KINDS.map(|kind| {
        let counter = kind.counter();
        (
            kind,
            Calls {
                calls: counter.calls.load(Ordering::Relaxed),
                ns: counter.ns.load(Ordering::Relaxed),
                max_ns: counter.max_ns.load(Ordering::Relaxed),
            },
        )
    })
}
