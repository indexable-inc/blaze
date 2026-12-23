//! What bstd still takes from Rust's `std`, all of it, in one module.
//!
//! bstd is `#![no_std]`: every other module names only `core`, `alloc` and blaze's crates. The
//! few things Rust's `std` alone provides today are named here and nowhere else, and this
//! module is a row of S4's ban list (`tools/harness/nostd.json`): it shrinks as `bstd::rt` (the
//! process's entry, unwinding and exit on `blaze-sys`) is built, and is deleted with the row
//! (docs/plan/design/sys.md, "Runtime" and "Migration").
//!
//! | here | used by | replaced by |
//! |---|---|---|
//! | [`RootPath`] | `NativeWorld::root`, which blaze-core's drivers take as a `std::path::Path` | a `Dir` handle from the start block, when the drivers open beneath a handle |
//! | [`panicking`] | the debug check that a one-thread value and a started task end on the thread they began on (`sync::home`, `Cx`; the thread's mark itself is `blaze_sys`'s `thread_id`) | its unwinder's flag |
//! | [`exit`], [`fatal`] | `Host::exit` on a native `Io`, fatal startup errors | `blaze_sys`'s `exit_group`: `std::process::exit` also flushes Rust std's stdout buffer (`std::rt::cleanup`), which a linked Rust-edition crate's `println!` may still fill, so it moves with `lang_start` |
//! | [`catch_unwind`], [`resume_unwind`] | a task's panic failing only its task; the simulated exit's unwind | bstd's own unwinder entry (on `library/unwind`) |
//! | [`LazyLock`], [`OnceLock`] | `bstd::sync`'s `Lazy` and `Once` | the same two on bstd's one wait |
//! | [`run`], [`Exit`] | the entry of a program of the blaze edition (`bstd::entry`): the native world made from the process's arguments, environment and start directory, and the status handed to Rust std's `lang_start` | bstd's own entry on `blaze-sys`: the start block read directly, no `lang_start` |
//! | [`write_out`] | `Out` on a native `Io`, both streams | an effect of blaze-core's drivers that writes to a handle the process was started with |
//! | `Owns` for `HashMap`, `HashSet`, `Mutex`, `RwLock`, `OnceLock`, `LazyLock` | `bstd::own`'s reachability walk, for code that still holds one of Rust std's | nothing: gone with the last use of those types |

extern crate std;

pub(crate) use std::{
    panic::{catch_unwind, resume_unwind},
    path::Path as RootPath,
};

use alloc::{string::{String, ToString as _}, sync::Arc};
use core::{fmt::Write as _, time::Duration};

use crate::{
    args::ArgList,
    cx::Cx,
    entry::{Outcome, Status, run_on},
    env::Vars,
    io::{Io, Limits, NativeWorld},
    mem::Heap,
    task::threads::{Plants, Topology},
};

// The command line and environment where the kernel left them.
#[expect(unsafe_code, reason = "the start block's pointers, read as the kernel left them, each with its SAFETY")]
pub(crate) mod block;
// The running image's linker id, read in place from its mapped header.
#[expect(unsafe_code, reason = "the image's header and notes, read where the loader mapped them, each with its SAFETY")]
pub(crate) mod image;
// Whether a standard stream is a terminal, and its size.
pub(crate) mod tty;
// The launcher of `#[bstd::main]`: the run spec read from file descriptor 3 (crate::grant).
mod launch;
pub use launch::{SPEC_MARK, SPEC_MARK_VALUE, launch, launch_with};
// A test's native world, from a test's root of real-OS authority (`bstd::test::native`).
#[cfg(any(test, feature = "testing"))]
pub(crate) mod testing_native;
// A test's panic as a value (`bstd::test::catch`, `expect_panic`), its output suppressed.
#[cfg(any(test, feature = "testing"))]
pub(crate) mod caught;

/// The baseline threads the native driver runs file calls on where it has a pool (kqueue, IOCP):
/// scaled up to [`MAX_FILE_THREADS`] on wide-core hosts ([`machine::file_threads`], std.md).
pub(crate) const FILE_THREADS: usize = 4;

/// Upper bound on native driver file threads on large-core servers (e.g. 16 at 128 cores).
const MAX_FILE_THREADS: usize = 16;

/// What a program of the blaze edition hands Rust std's `lang_start`: its [`Status`], as the
/// one type of bstd that implements Rust std's `Termination`. Gone with `lang_start`, when
/// bstd's own entry reads the start block.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Exit(pub Status);

impl std::process::Termination for Exit {
    fn report(self) -> std::process::ExitCode {
        std::process::ExitCode::from(self.0.0)
    }
}

/// The process's entry for a `main` that takes its world: the native [`Io`] over the
/// directory the process was started in, with its command line, its environment and
/// [`Limits::USUAL`]; then [`run_in`]. What a failure says goes to standard error as one line,
/// `error: <what>`, and the caller receives the status in [`Exit`].
///
/// What the world is made from, each read here once and nowhere else:
/// - the command line: an argument that is not UTF-8 stops the program before `main`, naming
///   its place (`Args` holds text);
/// - the environment: a variable whose name or value is not UTF-8 is not in `Env`, which
///   holds text (a stated gap until `Env` holds bytes);
/// - the start directory, the root every `Path` is beneath;
/// - the seed of `Rng`, from the system's randomness as Rust std's hasher keys draw it;
/// - the host's name, empty: neither blaze-core nor Rust std asks the system for it yet.
///
/// `main`'s context is the root of the process's `Threads` pool (task/threads.rs): one worker
/// per core of the machine's [`topology`], read when a scope first asks about the workers,
/// each worker's thread started by the first wake that reaches it ([`pool::lazy`]). A program
/// that spawns nothing starts no thread, and one that runs k tasks at once starts about k.
/// When `main` returns, the runtime drains outstanding effects and stops the pool. Each
/// step has [`POOL_STOP`] to finish before the run fails naming what remains.
pub fn run<R: Outcome>(main: impl FnOnce(&Cx, Io) -> R) -> Exit {
    run_with(blaze_core::Os::process(), main)
}

/// [`run`] with the root of real-OS authority handed down by the program's entry (its `fn
/// main`, where `blaze_core::Os::process()` is taken, plan port27/bstd-capabilities.md P3): the
/// form an entry calls. [`run`], which reaches the root itself, goes in batch B1.
pub fn run_with<R: Outcome>(os: &'static blaze_core::Os, main: impl FnOnce(&Cx, Io) -> R) -> Exit {
    // An entry (D120): it takes the process's heap for the world, as `run_with_heap` does.
    run_io(native(os, crate::entry::process_heap()), main)
}

/// [`run_with`] for an entry that is also handed the process's heap as a grant (D102, D120):
/// the closure form of `fn main(cx: &Cx, .., heap: Heap)` for a plain binary's `main` (the
/// `blaze` command's). The heap is taken by bstd's entry (`entry::process_heap`), once; nothing
/// below `main` reaches for it, it is handed down.
pub fn run_with_heap<R: Outcome>(os: &'static blaze_core::Os, main: impl FnOnce(&Cx, Io, Heap) -> R) -> Exit {
    let heap = crate::entry::process_heap();
    run_io(native(os, heap), move |cx, io| main(cx, io, heap))
}

/// [`run_with_heap`] with the run's telemetry level chosen by the program from its arguments
/// (D178; [`crate::telemetry`], "Wiring", decision 3): `level` is called once, after the
/// command line is read and before the world's workers or the pool exist, so every worker's
/// cell is made at that level and nothing is raised after the start. It is a plain `fn`: it
/// sees the arguments and nothing else (no environment, no clock; nothing ambient). From
/// [`Level::Spans`](crate::telemetry::Level::Spans) the report is written to standard error as
/// text when the run ends: `main` returned, failed, or panicked; at `Totals` it is kept and
/// written nowhere.
pub fn run_with_heap_at<R: Outcome>(
    os: &'static blaze_core::Os,
    level: fn(&crate::args::Args) -> crate::telemetry::Level,
    main: impl FnOnce(&Cx, Io, Heap) -> R,
) -> Exit {
    run_from_start(os, process_start, level, main)
}

fn run_from_start<R: Outcome>(
    os: &'static blaze_core::Os,
    start: impl FnOnce() -> Result<&'static block::Block, String>,
    level: fn(&crate::args::Args) -> crate::telemetry::Level,
    main: impl FnOnce(&Cx, Io, Heap) -> R,
) -> Exit {
    #[cfg(any(target_os = "linux", target_os = "macos"))]
    let _fault_report = blaze_core::interrupt::FaultReport::install();
    let heap = crate::entry::process_heap();
    let world = start().and_then(|block| {
        let args = ArgList::process(block);
        // clone: the arguments' list (a borrow of the start block), read once by `level`.
        let chosen = level(&crate::args::Args::new(args.clone()));
        let alloc = heap.shared();
        let io = open_native_with_telemetry(
            os,
            args,
            Vars::process(block),
            start_dir(),
            u8::MAX,
            Some(TelemetryOpts { level: chosen, alloc }),
            heap,
        )?;
        Ok((io, AtExit { level: chosen, alloc }))
    });
    let (world, at_exit) = match world {
        Ok((io, at_exit)) => (Ok(io), Some(at_exit)),
        Err(why) => (Err(why), None),
    };
    run_io_with(world, at_exit, move |cx, io| main(cx, io, heap))
}

/// Telemetry registration passed into [`open_native_with_telemetry`] so the world's
/// [`Workers`](crate::workers::Workers) reservation is constructed once with telemetry configured.
#[derive(Clone, Copy, Debug)]
pub(crate) struct TelemetryOpts {
    pub(crate) level: crate::telemetry::Level,
    pub(crate) alloc: blaze_own::SharedAlloc<'static>,
}

/// What the runtime does with the run's telemetry when it ends: the level the cells keep and
/// the allocator the report is made in (the process heap's shared handle).
#[derive(Clone, Copy, Debug)]
pub(crate) struct AtExit {
    level: crate::telemetry::Level,
    alloc: blaze_own::SharedAlloc<'static>,
}

/// The run's report, armed from the pool's start to the exit: [`Reporting::end`] writes it
/// on the ways out that return; its drop writes it, as `Panicked`, on the unwind of a `main`
/// that panicked. Below `Spans` nothing is gathered or written.
struct Reporting {
    at: AtExit,
    world: Io,
    began_ns: u64,
    begun: blaze_meter::Process,
    armed: bool,
}

impl Reporting {
    fn new(at: AtExit, world: &Io) -> Reporting {
        // clone: the world kept to gather its workers' cells at the end.
        Reporting { at, world: world.clone(), began_ns: ns_of(world.now()), begun: blaze_meter::Process::now(), armed: true }
    }

    /// Gathers every worker's cell (each stopped at now) into one report, finishes it as
    /// `exit`, reconciles it against the process's totals, and writes its text to standard
    /// error. Once: a second call does nothing.
    fn end(&mut self, exit: crate::telemetry::Exit) -> Result<(), String> {
        use crate::telemetry::{Level, Report, ReportOpts};
        if !core::mem::replace(&mut self.armed, false) || !self.at.level.keeps(Level::Spans) {
            return Ok(());
        }
        let workers = self.world.workers();
        let now = ns_of(self.world.now());
        let opts = ReportOpts { level: self.at.level, most_workers: workers.cells() };
        // alloc: an error's message (each `to_string` below).
        let mut report = Report::new(opts, self.at.alloc).map_err(|error| error.to_string())?;
        let mut merged = Ok(());
        workers
            .each_made_held(|w| {
                if let Some((tally, cell)) = w.telemetry() {
                    cell.stop(now);
                    if merged.is_ok() {
                        merged = report.merge(tally, cell);
                    }
                }
            })
            // alloc: an error's message.
            .map_err(|busy| alloc::format!("bstd::rt: a worker's cell was held at the run's end: {busy:?}"))?;
        merged.map_err(|error| error.to_string())?;
        report.finish(exit).map_err(|error| error.to_string())?;
        report.reconcile(now.saturating_sub(self.began_ns), &self.begun, &blaze_meter::Process::now()).map_err(|error| error.to_string())?;
        let mut text = blaze_own::Vec::new_in(self.at.alloc);
        crate::telemetry::text_into(&report, &mut text).map_err(|error| error.to_string())?;
        write_out(crate::out::Stream::Err, &[&text[..]])
    }
}

impl Drop for Reporting {
    fn drop(&mut self) {
        if self.armed {
            if let Err(why) = self.end(crate::telemetry::Exit::Panicked) {
                error_line(&why);
            }
        }
    }
}

/// A reading of the world's clock as nanoseconds.
fn ns_of(at: Duration) -> u64 {
    u64::try_from(at.as_nanos()).unwrap_or(u64::MAX)
}

/// [`run_with_heap`] for a program that keeps state per worker (D171, [`crate::workers`]):
/// `register` adds every slot, with the process's heap to name their allocators, before the
/// world or the pool exists, and what it returns (the keys) is handed to `main` beside it.
/// `main`'s context and every task under it hold cells of these `Workers`. A registration
/// refused (too many slots, a cell too large) or a reservation the system refuses fails the
/// process before `main`, naming it.
pub fn run_with_workers<S, R: Outcome>(
    os: &'static blaze_core::Os,
    setup: crate::workers::WorkersSetup,
    register: impl FnOnce(&mut crate::workers::WorkersOpts, Heap) -> S,
    main: impl FnOnce(&Cx, Io, Heap, S) -> R,
) -> Exit {
    let heap = crate::entry::process_heap();
    let made = crate::workers::WorkersOpts::new(setup).and_then(|mut opts| {
        let keys = register(&mut opts, heap);
        crate::workers::Workers::new(opts).map(|workers| (workers, keys))
    });
    let (world, keys) = match made {
        Ok((workers, keys)) => (native_on(os, workers, heap), Some(keys)),
        // alloc: an error's message, once.
        Err(error) => (Err(error.to_string()), None),
    };
    // `keys` is `None` only with the world refused, so `main` never runs without them.
    run_io(world, move |cx, io| match keys {
        Some(keys) => main(cx, io, heap, keys),
        None => unreachable!("bstd::rt::run_with_workers: main ran over a refused world"),
    })
}

/// [`run`] in the world `world` made, or saying why it could not be: the one home of the
/// pool's start and stop for a program's `main` ([`run`], and `launch`'s spec-made world).
pub fn run_io<R: Outcome>(world: Result<Io, String>, main: impl FnOnce(&Cx, Io) -> R) -> Exit {
    run_io_with(world, None, main)
}

/// [`run_io`] with the run's telemetry written at its end ([`run_with_heap_at`]): after the
/// drain, on every way out of `main` (returned, failed, panicked: the last by the guard's drop).
/// A report that cannot be gathered or written fails the run, naming why.
pub(crate) fn run_io_with<R: Outcome>(world: Result<Io, String>, at_exit: Option<AtExit>, main: impl FnOnce(&Cx, Io) -> R) -> Exit {
    #[cfg(any(target_os = "linux", target_os = "macos"))]
    let _fault_report = blaze_core::interrupt::FaultReport::install();
    // alloc: once per process, what a failure says.
    let mut said = String::new();
    let status = match world {
        Ok(io) => {
            let running = pool::lazy(Plants::NONE);
            // clone: the world kept past `main`, to drain what it left in flight.
            let kept = io.clone();
            let mut reporting = at_exit.map(|at| Reporting::new(at, &kept));
            let mut status = run_on(io, running.pool().clone(), &mut said, main);
            // An in-process JIT host still has work to commit after the guest returns.
            // Finish this run's work here and leave process termination to the caller.
            let until = blaze_core::wait::Deadline::after(kept.now(), POOL_STOP);
            if let Err(stopped) = kept.drain(until) {
                if !said.is_empty() {
                    said.push_str("; ");
                }
                let _ = write!(said, "{stopped}");
                status = Status::FAILED;
            }
            if let Err(hung) = running.stop(POOL_STOP) {
                if !said.is_empty() {
                    said.push_str("; ");
                }
                let _ = write!(said, "{hung}");
                status = Status::FAILED;
            }
            let exit = if status.0 == Status::OK.0 { crate::telemetry::Exit::Returned } else { crate::telemetry::Exit::Failed };
            match reporting.as_mut().map(|reporting| reporting.end(exit)) {
                Some(Err(why)) => {
                    if !said.is_empty() {
                        said.push_str("; ");
                    }
                    let _ = write!(said, "bstd::telemetry: the run's report: {why}");
                    Status::FAILED
                }
                Some(Ok(())) | None => status,
            }
        }
        Err(why) => {
            said.push_str(&why);
            Status::FAILED
        }
    };
    if !said.is_empty() {
        error_line(&said);
    }
    Exit(status)
}

/// The process cannot go on (a worker's thread the system refused, from any thread): `said`
/// on standard error, and the process exits failed at once.
pub(crate) fn fatal(said: &str) -> ! {
    error_line(said);
    std::process::exit(i32::from(Status::FAILED.0))
}

/// How long the pool's workers have to leave their loops at the end of `main`: they leave
/// once they find nothing to run, so only a task that ignores its cancellation takes longer.
pub(crate) const POOL_STOP: Duration = Duration::from_secs(1);

/// A task that will not end while its scope must (crate::task, "A scope never ends while a
/// task of it runs"): the process stops, naming it, rather than free what the task borrows.
pub(crate) fn hang(scope: &'static str, task: &'static str) -> ! {
    // alloc: once, the process's last words.
    let mut said = String::new();
    let _ = write!(
        said,
        "bstd::task {task} of a scope in {scope} is still running past its deadline and the abandon wait, with the \
         scope cancelled: a hang (rule bounded-progress); the process stops rather than free what the task borrows"
    );
    error_line(&said);
    #[cfg(unix)]
    {
        blaze_sys::posix::signal::abort()
    }
    #[cfg(windows)]
    {
        blaze_sys::windows::threading::abort()
    }
}

/// The machine as the pool sees it (task/threads.rs, `Topology`): its cores in groups that
/// share a last-level cache, each pinned (Linux) or given its class's QoS (macOS).
///
/// - Linux: the cores this process may run on (`sched_getaffinity`), grouped by the
///   `shared_cpu_list` of each core's highest-level cache in
///   `/sys/devices/system/cpu/cpuN/cache/indexM/` (`index3` on EPYC; Graviton names its
///   last level the same way where the firmware exposes it, else its L2 groups it).
/// - macOS: one group per L2 cluster of each performance level (`hw.perflevelN.logicalcpu`,
///   `hw.perflevelN.cpusperl2`): level 0's foreground, the others background. macOS has no
///   pinning; a worker's QoS steers it.
pub(crate) fn topology() -> Result<Topology, TopologyError> {
    machine::read()
}

/// Why the machine's cores could not be read.
#[derive(Debug)]
pub(crate) struct TopologyError {
    pub(crate) what: &'static str,
    pub(crate) why: String,
}

impl core::fmt::Display for TopologyError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "bstd::rt: the machine's cores ({}): {}", self.what, self.why)
    }
}

/// One home for creating the monotonic clock inside `rt`.
fn monotonic_clock() -> blaze_core::wait::Monotonic {
    blaze_core::wait::Monotonic::new()
}

pub(crate) mod pool {
    //! Starting and stopping the pool's threads: the driver of task/threads.rs.

    // `std` is this module's (bstd is `no_std`: rt.rs is where Rust std is named).
    use super::std::{format, string::String, thread};

    use alloc::string::ToString as _;
    use core::time::Duration;

    use blaze_core::wait::{Clock, Deadline};

    use super::machine;
    use crate::task::threads::{Hung, Plants, Pool, Reader, Starter, Topology};

    /// Each worker's stack: tasks run on it to their end, and a waiting worker runs its own
    /// queued tasks on top of the wait, so it is deeper than a thread's usual 2 MiB.
    pub(crate) const WORKER_STACK: usize = 16 << 20;

    /// A pool and the stop of its threads, each started by the first wake that reaches its
    /// worker ([`starter`]).
    pub(crate) struct Running {
        pool: Pool,
    }

    /// Why the pool did not start: the worker, and what refused.
    #[derive(Debug)]
    pub(crate) struct StartError {
        pub(crate) worker: u32,
        pub(crate) why: String,
    }

    impl core::fmt::Display for StartError {
        fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
            write!(f, "bstd::rt: the pool's worker {} did not start: {}", self.worker, self.why)
        }
    }

    impl From<super::TopologyError> for StartError {
        fn from(error: super::TopologyError) -> StartError {
            StartError { worker: 0, why: error.to_string() }
        }
    }

    /// The machine's pool, nothing of it made: the topology is read when the pool is first
    /// asked about its workers ([`read`]), a worker's thread starts at the first wake that
    /// reaches it ([`starter`]), so a program that makes no scope reads no topology, one that
    /// spawns nothing makes no thread, and one with k tasks runnable at once makes about k.
    pub(crate) fn lazy(plants: Plants) -> Running {
        lazy_on(read, starter, plants)
    }

    /// [`lazy`] with its reader and starter given: a test's, to count starts or fix the
    /// topology.
    pub(crate) fn lazy_on(read: Reader, starter: Starter, plants: Plants) -> Running {
        Running { pool: Pool::lazy(read, super::monotonic_clock(), plants, starter) }
    }

    /// The pool of `topology`, every worker's thread started now (each parked until a wake
    /// reaches it): a test's pool, whose tests want every worker up.
    pub(crate) fn start(topology: &Topology, plants: Plants) -> Result<Running, StartError> {
        let running = Running { pool: Pool::new(topology, super::monotonic_clock(), plants, starter) };
        running.pool.start_all();
        Ok(running)
    }

    /// The pool's [`Reader`](crate::task::threads::Reader): the machine's topology, or the
    /// process stops naming why (a pool cannot be made without its cores).
    fn read() -> Topology {
        match super::topology() {
            Ok(topology) => topology,
            Err(why) => super::fatal(&why.to_string()),
        }
    }

    /// The pool's [`Starter`](crate::task::threads::Starter): the calling thread (the waker
    /// whose wake first reached worker `at`) starts that worker's thread and returns at once,
    /// without waiting for it. A burst of spawns fans out one worker at a time (task/idle.rs),
    /// so the threads come up as the work asks, each by the worker before it. The woken task
    /// waits on a worker that is parked until its thread runs (task/idle.rs). A thread the
    /// system refuses, or a placement it refuses, stops the process naming the worker (rule
    /// no-fallback): a pool with a hole in it would hold the tasks reserved to that worker
    /// forever.
    pub(crate) fn starter(pool: &Pool, at: u32) {
        // clone: one handle on the pool per thread.
        let mine = pool.clone();
        let spawned = thread::Builder::new()
            // alloc: once per thread, its name.
            .name(format!("bstd-worker-{at}"))
            .stack_size(WORKER_STACK)
            .spawn(move || {
                if let Some((cpu, class)) = mine.placement(at) {
                    if let Err(why) = machine::place(cpu, class) {
                        let mut buf = [0u8; 256];
                        let msg = machine::fmt_into(&mut buf, format_args!("{}", StartError { worker: at, why }));
                        super::fatal(msg);
                    }
                    let _ = blaze_mem::chunks::set_thread_node(machine::numa_node(cpu));
                }
                blaze_mem::frame::size_shelf(blaze_mem::frame::ShelfSize::for_threads(crate::int::idx(mine.workers())));
                mine.work(at);
            });
        // The handle is dropped: the thread is detached, and a stop waits on the workers'
        // own count of who left ([`Pool::wait_left`]), not on a join.
        if let Err(error) = spawned {
            super::fatal(&StartError { worker: at, why: error.to_string() }.to_string());
        }
    }

    impl Running {
        pub(crate) fn pool(&self) -> &Pool {
            &self.pool
        }

        /// Stops every worker once it finds nothing to run, and waits until the last has left
        /// its loop (it wakes this wait) or `within` passes; the rest are named, with the task
        /// each still runs. A pool whose threads never began stops at once.
        pub(crate) fn stop(self, within: Duration) -> Result<(), Hung> {
            self.pool.stop();
            let until = Deadline::after(self.pool.clock().now(), within);
            // A wait the kernel refused ends the wait early; what it waited for is then read
            // as it is: every worker that has not left is named below, so nothing is lost.
            let _left = self.pool.wait_left(until);
            match self.pool.hung() {
                None => Ok(()),
                Some(hung) => Err(hung),
            }
        }
    }
}

// Linux's calls (the affinity pair) are blaze-sys's safe ones; macOS's sysctl and QoS calls
// still go through the cold table here.
#[cfg_attr(
    target_os = "macos",
    expect(unsafe_code, reason = "the kernel's calls that place a thread and read the machine's cores: each states its contract")
)]
mod machine {
    //! The machine's cores, and placing a worker on one (rule 45 for macOS's).

    // `std` is this module's (bstd is `no_std`: rt.rs is where Rust std is named).
    #[cfg(target_os = "linux")]
    use super::std::fs;
    use super::std::{self, format, string::String, thread, vec::Vec as StdVec};

    use alloc::{alloc::Global, string::ToString as _};

    use blaze_own::Vec;

    use super::{FILE_THREADS, MAX_FILE_THREADS, TopologyError};
    use crate::task::threads::{Class, Group, Topology};

    /// Maximum workers placed in one `GroupState`: unified-LLC CPUs (e.g. 128-core Graviton 4/5)
    /// are split into virtual groups of at most 16 workers so all cores do not serialize on a
    /// single `bstd.task.inject` mutex.
    pub(super) const MAX_GROUP_WORKERS: usize = 16;

    /// Native file-IO thread count for a host of `cores` logical CPUs, bounded to `4..=16`.
    pub(super) const fn file_threads_for(cores: usize) -> usize {
        let scaled = cores / 8;
        if scaled < FILE_THREADS {
            FILE_THREADS
        } else if scaled > MAX_FILE_THREADS {
            MAX_FILE_THREADS
        } else {
            scaled
        }
    }

    /// Native file-IO thread count for this host (`4..=16`, spawning no threads here).
    pub(super) fn file_threads() -> usize {
        file_threads_for(logical_cpus())
    }

    /// Logical CPU count allowed for this process via one `sched_getaffinity(2)` call (no sysfs
    /// cache walk or heap allocation at process start).
    #[cfg(target_os = "linux")]
    pub(super) fn logical_cpus() -> usize {
        match blaze_sys::linux::host::sched_getaffinity(0) {
            Ok(set) => usize::try_from(set.count()).unwrap_or(usize::MAX),
            Err(_) => FILE_THREADS,
        }
    }

    /// Logical CPU count via a single `hw.logicalcpu` sysctl (no `Topology` allocation or
    /// per-perflevel sysctl walk at process start).
    #[cfg(target_os = "macos")]
    pub(super) fn logical_cpus() -> usize {
        sysctl(c"hw.logicalcpu").ok().and_then(|n| usize::try_from(n).ok()).unwrap_or(FILE_THREADS)
    }

    #[cfg(not(any(target_os = "linux", target_os = "macos")))]
    pub(super) fn logical_cpus() -> usize {
        FILE_THREADS
    }

    fn failed(what: &'static str, why: impl core::fmt::Display) -> TopologyError {
        TopologyError { what, why: why.to_string() }
    }

    /// `0-3,8,10-11` as its numbers.
    pub(super) fn cpu_list(text: &str) -> Result<StdVec<u32>, String> {
        let mut cpus = StdVec::new();
        for part in text.trim().split(',').filter(|part| !part.is_empty()) {
            let (low, high) = match part.split_once('-') {
                Some((low, high)) => (low, high),
                None => (part, part),
            };
            let low: u32 = low.parse().map_err(|error| format!("{part:?} in {text:?}: {error}"))?;
            let high: u32 = high.parse().map_err(|error| format!("{part:?} in {text:?}: {error}"))?;
            if high < low {
                return Err(format!("{part:?} in {text:?}: a range that runs backwards"));
            }
            cpus.extend(low..=high);
        }
        Ok(cpus)
    }

    /// The machine's cores in last-level-cache groups, all foreground, pinned.
    #[cfg(target_os = "linux")]
    pub(super) fn read() -> Result<Topology, TopologyError> {
        let mask = blaze_sys::linux::host::sched_getaffinity(0).map_err(|errno| failed("sched_getaffinity", errno))?;
        // A core at or past the set's 1024 is in no set (`CpuSet::contains`).
        let allowed = |cpu: u32| mask.contains(crate::int::idx(cpu));
        let online = std::fs::read_to_string("/sys/devices/system/cpu/online").map_err(|error| failed("/sys/devices/system/cpu/online", error))?;
        let online = cpu_list(&online).map_err(|why| failed("/sys/devices/system/cpu/online", why))?;
        let mut groups: StdVec<StdVec<u32>> = StdVec::new();
        let mut seen = blaze_sys::linux::host::CpuSet::EMPTY;
        for cpu in online.into_iter().filter(|&cpu| allowed(cpu)) {
            if seen.contains(crate::int::idx(cpu)) {
                continue;
            }
            let shared = last_level(cpu)?;
            let node = numa_node(cpu);
            let group: StdVec<u32> = shared
                .into_iter()
                .filter(|&it| allowed(it) && !seen.contains(crate::int::idx(it)) && numa_node(it) == node)
                .collect();
            for &member in &group {
                seen.insert(crate::int::idx(member));
            }
            if !group.is_empty() {
                groups.push(group);
            }
        }
        Ok(made(groups.into_iter().map(|cpus| (Class::Foreground, cpus)), true))
    }

    /// Formats `args` into a caller-supplied stack buffer without allocating.
    pub(super) fn fmt_into<'b>(buf: &'b mut [u8], args: core::fmt::Arguments<'_>) -> &'b str {
        struct Writer<'b> {
            buf: &'b mut [u8],
            len: usize,
        }
        impl core::fmt::Write for Writer<'_> {
            fn write_str(&mut self, s: &str) -> core::fmt::Result {
                let bytes = s.as_bytes();
                let room = self.buf.len().saturating_sub(self.len);
                let take = bytes.len().min(room);
                if let (Some(dst), Some(src)) = (self.buf.get_mut(self.len..self.len + take), bytes.get(..take)) {
                    dst.copy_from_slice(src);
                    self.len += take;
                }
                Ok(())
            }
        }
        let mut writer = Writer { buf, len: 0 };
        let _ = core::fmt::Write::write_fmt(&mut writer, args);
        let len = writer.len;
        core::str::from_utf8(buf.get(..len).unwrap_or(&[])).unwrap_or("")
    }

    /// The NUMA node of Linux CPU `cpu` from `/sys/devices/system/cpu/cpuN/nodeM`, or `None` when
    /// sysfs exposes no node or the node is past `blaze_mem::chunks::MAX_NODES`.
    #[cfg(target_os = "linux")]
    pub(super) fn numa_node(cpu: u32) -> Option<u32> {
        let mut buf = [0u8; 64];
        let dir = fmt_into(&mut buf, format_args!("/sys/devices/system/cpu/cpu{cpu}"));
        let entries = fs::read_dir(dir).ok()?;
        for entry in entries.flatten() {
            let name = entry.file_name();
            if let Some(num) = name.to_str().and_then(|it| it.strip_prefix("node")) {
                if let Ok(node) = num.parse::<u32>() {
                    if node < blaze_mem::chunks::MAX_NODES {
                        return Some(node);
                    }
                }
            }
        }
        None
    }

    /// The cores sharing `cpu`'s highest-level cache: itself alone when sysfs names no cache.
    #[cfg(target_os = "linux")]
    fn last_level(cpu: u32) -> Result<StdVec<u32>, TopologyError> {
        let mut best: Option<(u32, String)> = None;
        for index in 0..16 {
            let dir = format!("/sys/devices/system/cpu/cpu{cpu}/cache/index{index}");
            let Ok(level) = std::fs::read_to_string(format!("{dir}/level")) else {
                break;
            };
            let level: u32 = level.trim().parse().map_err(|error| failed("a cache's level", error))?;
            let shared = std::fs::read_to_string(format!("{dir}/shared_cpu_list")).map_err(|error| failed("a cache's shared_cpu_list", error))?;
            if best.as_ref().map_or(true, |(kept, _)| level > *kept) {
                best = Some((level, shared));
            }
        }
        match best {
            Some((_, shared)) => cpu_list(&shared).map_err(|why| failed("a cache's shared_cpu_list", why)),
            None => Ok(std::vec![cpu]),
        }
    }

    /// Pins the calling thread to `cpu` (Linux has no QoS class: `class` places nothing).
    #[cfg(target_os = "linux")]
    pub(super) fn place(cpu: u32, _class: Class) -> Result<(), String> {
        let mut mask = blaze_sys::linux::host::CpuSet::EMPTY;
        if !mask.insert(crate::int::idx(cpu)) {
            return Err(format!("core {cpu} is past cpu_set_t's 1024"));
        }
        // 0 is this thread.
        match blaze_sys::linux::host::sched_setaffinity(0, &mask) {
            Ok(()) => Ok(()),
            Err(errno) => Err(format!("sched_setaffinity to core {cpu}: {errno}")),
        }
    }

    #[cfg(target_os = "macos")]
    pub(super) mod darwin {
        /// `QOS_CLASS_USER_INITIATED` (`<sys/qos.h>`): what a foreground worker runs at.
        pub(crate) const QOS_USER_INITIATED: u32 = 0x19;
        /// `QOS_CLASS_UTILITY`: a background worker, which the scheduler keeps to efficiency
        /// cores when the performance cores are busy.
        pub(crate) const QOS_UTILITY: u32 = 0x11;

        /// `pthread_set_qos_class_self_np` (`<pthread/qos.h>`): Darwin's own call, not POSIX
        /// (rule 45): it is how a thread says what kind of work it does, which is what places
        /// it on a performance or an efficiency core; there is no affinity call on macOS. It is
        /// found at its first call through blaze-sys's table (`blaze_sys::macos::cold`), not
        /// bound at load: a program that starts no worker pays for it not at all. (The sysctls
        /// are `blaze_sys::macos::sysctl_u32`, through the same table.)
        pub(crate) use blaze_sys::macos::cold::pthread_set_qos_class_self_np;
    }

    /// A sysctl's 32-bit value, by name.
    #[cfg(target_os = "macos")]
    fn sysctl(name: &'static core::ffi::CStr) -> Result<u32, TopologyError> {
        match blaze_sys::macos::sysctl_u32(name) {
            Ok(Some(value)) => Ok(value),
            Ok(None) => Err(failed("sysctlbyname", format!("{name:?}: no such name on this macOS"))),
            Err(errno) => Err(failed("sysctlbyname", format!("{name:?}: {errno}"))),
        }
    }

    /// The machine's cores: a group per L2 cluster of each performance level.
    #[cfg(target_os = "macos")]
    pub(super) fn read() -> Result<Topology, TopologyError> {
        let levels = sysctl(c"hw.nperflevels")?;
        let mut groups = StdVec::new();
        let mut next = 0u32;
        for level in 0..levels.min(2) {
            let (cpus, per_l2) = match level {
                0 => (sysctl(c"hw.perflevel0.logicalcpu")?, sysctl(c"hw.perflevel0.cpusperl2")?),
                _ => (sysctl(c"hw.perflevel1.logicalcpu")?, sysctl(c"hw.perflevel1.cpusperl2")?),
            };
            let class = if level == 0 { Class::Foreground } else { Class::Background };
            let per_l2 = per_l2.clamp(1, cpus.max(1));
            let mut left = cpus;
            while left > 0 {
                let size = left.min(per_l2);
                let end = next.checked_add(size).ok_or_else(|| {
                    failed("sysctlbyname", format!("logical CPU count exceeds u32 at performance level {level}"))
                })?;
                groups.push((class, (next..end).collect::<StdVec<u32>>()));
                next = end;
                left -= size;
            }
        }
        Ok(made(groups.into_iter(), true))
    }

    /// Gives the calling thread its class's QoS (macOS places by QoS, not by core).
    #[cfg(target_os = "macos")]
    pub(super) fn place(_cpu: u32, class: Class) -> Result<(), String> {
        let qos = match class {
            Class::Foreground => darwin::QOS_USER_INITIATED,
            Class::Background => darwin::QOS_UTILITY,
        };
        // SAFETY: a plain call on the calling thread with a valid class and priority 0.
        match unsafe { darwin::pthread_set_qos_class_self_np(qos, 0) } {
            0 => Ok(()),
            errno => Err(format!("pthread_set_qos_class_self_np({qos:#x}): errno {errno}")),
        }
    }

    #[cfg(not(any(target_os = "linux", target_os = "macos")))]
    pub(super) fn read() -> Result<Topology, TopologyError> {
        let cores = std::thread::available_parallelism().map_err(|error| failed("available_parallelism", error))?;
        let cores = u32::try_from(cores.get()).unwrap_or(u32::MAX);
        let mut topology = Topology::flat(cores);
        topology.pin = false;
        Ok(topology)
    }

    #[cfg(not(any(target_os = "linux", target_os = "macos")))]
    pub(super) fn place(_cpu: u32, _class: Class) -> Result<(), String> {
        Ok(())
    }

    #[cfg(not(target_os = "linux"))]
    pub(super) fn numa_node(_cpu: u32) -> Option<u32> {
        None
    }

    fn made(groups: impl Iterator<Item = (Class, StdVec<u32>)>, pin: bool) -> Topology {
        let alloc = Global;
        let mut out = Vec::new_in(alloc);
        for (class, cpus) in groups {
            for chunk in cpus.chunks(MAX_GROUP_WORKERS) {
                let mut own = Vec::with_capacity_in(chunk.len(), alloc);
                for &cpu in chunk {
                    own.push(cpu);
                }
                out.push(Group { class, cpus: own });
            }
        }
        Topology { groups: out, pin }
    }

    #[cfg(test)]
    mod tests {
        use super::{Class, MAX_GROUP_WORKERS, StdVec, cpu_list, file_threads_for, made, std};

        #[test]
        fn a_cpu_list_reads_ranges_and_singles() {
            assert_eq!(cpu_list("0-3,8,10-11\n"), Ok(std::vec![0, 1, 2, 3, 8, 10, 11]));
            assert!(cpu_list("3-1").is_err());
        }

        #[test]
        fn unified_llc_group_splits_into_virtual_groups_of_at_most_16_and_file_threads_scale() {
            let unified_128: StdVec<u32> = (0..128).collect();
            let topo = made(core::iter::once((Class::Foreground, unified_128)), true);
            assert_eq!(topo.workers(), 128);
            assert_eq!(topo.groups.len(), 8);
            assert!(topo.groups.iter().all(|g| g.cpus.len() == MAX_GROUP_WORKERS));

            let mixed = made(
                [
                    (Class::Foreground, (0..20).collect()),
                    (Class::Background, (20..28).collect()),
                ]
                .into_iter(),
                false,
            );
            assert_eq!(mixed.workers(), 28);
            assert_eq!(mixed.groups.len(), 3);
            assert_eq!(mixed.groups[0].cpus.len(), 16);
            assert_eq!(mixed.groups[1].cpus.len(), 4);
            assert_eq!(mixed.groups[2].cpus.len(), 8);

            assert_eq!(file_threads_for(1), 4);
            assert_eq!(file_threads_for(16), 4);
            assert_eq!(file_threads_for(64), 8);
            assert_eq!(file_threads_for(128), 16);
            assert_eq!(file_threads_for(256), 16);
        }

        /// Rule 45: the Darwin calls the pool makes exist, and the QoS call works on this
        /// thread.
        #[cfg(target_os = "macos")]
        #[test]
        fn the_darwin_symbols_exist() {
            use super::darwin;
            // SAFETY: as `place`'s.
            assert_eq!(unsafe { darwin::pthread_set_qos_class_self_np(darwin::QOS_USER_INITIATED, 0) }, 0);
            let topology = super::read().expect("the machine's performance levels");
            assert!(topology.workers() >= 1, "at least one core");
            assert!(super::logical_cpus() >= 1, "hw.logicalcpu reports at least one core");
        }
    }
}

/// The process's world, made with the root of real-OS authority `os` and the process's `heap`
/// handed down by the entry, or why it cannot be made.
fn native(os: &blaze_core::Os, heap: Heap) -> Result<Io, String> {
    let block = process_start()?;
    open_native_heap(os, ArgList::process(block), Vars::process(block), start_dir(), u8::MAX, heap)
}

type StartError = String;

fn fmt_start_err(error: impl core::fmt::Display) -> StartError {
    // alloc: an error's message.
    error.to_string()
}

/// The process's world over pre-built `workers`, made with the root of real-OS authority `os`,
/// without constructing a throwaway bare [`Workers`](crate::workers::Workers) reservation first.
fn native_on(os: &blaze_core::Os, workers: crate::workers::Workers, heap: Heap) -> Result<Io, StartError> {
    let block = process_start()?;
    open_native_on(os, ArgList::process(block), Vars::process(block), start_dir(), u8::MAX, Some(workers), heap)
}

/// The root of a world over the directory the process was started in: `.`, so the start reads
/// no directory (std.md, "What a program pays for at start"); a call that needs an absolute
/// path makes it from this when it is made.
pub(crate) fn start_dir() -> &'static RootPath {
    RootPath::new(".")
}

/// Read-only view of the process's start block (arguments and raw environment entries), readable
/// before [`run_with_heap_at`] initializes the runtime (e.g. a thin Unix-socket daemon client).
#[derive(Clone, Copy)]
pub struct StartBlock {
    pub args: &'static [&'static str],
    pub env: &'static [&'static core::ffi::CStr],
}

/// Returns the process's start block without starting the bstd runtime (`None` if non-UTF-8 args
/// or unsupported platform).
pub fn start_block() -> Option<StartBlock> {
    let block = process_start().ok()?;
    Some(StartBlock { args: &block.args, env: &block.env })
}

/// What the process was started with: its command line (each argument UTF-8, or a refusal
/// naming it) and its environment, borrowed where the kernel left them (`block`).
pub(crate) fn process_start() -> Result<&'static block::Block, String> {
    block::read()
}

/// The native world over `root` with `args` and `env`: the process's, or a run spec's; it may
/// read `above` folders above `root` (`u8::MAX`: up to the filesystem's root). Made with the
/// root of real-OS authority `os` and the process's `heap`, both handed down from the entry
/// (D120): the heap is what the world's long-lived shared state (its pinned root, its lock
/// runtime) is made in.
pub(crate) fn open_native_heap(
    os: &blaze_core::Os,
    args: ArgList,
    env: Vars,
    root: &RootPath,
    above: u8,
    heap: Heap,
) -> Result<Io, String> {
    open_native_on(os, args, env, root, above, None, heap)
}

/// [`open_native_heap`] with optional [`TelemetryOpts`] registered directly on the world's
/// [`Workers`](crate::workers::Workers) so startup makes one reservation instead of two.
pub(crate) fn open_native_with_telemetry(
    os: &blaze_core::Os,
    args: ArgList,
    env: Vars,
    root: &RootPath,
    above: u8,
    telemetry: Option<TelemetryOpts>,
    heap: Heap,
) -> Result<Io, StartError> {
    let workers = match telemetry {
        Some(telemetry) => {
            let setup = crate::workers::WorkersSetup { limits: crate::workers::Limits::BARE, seed: None, models: 0 };
            let mut opts = crate::workers::WorkersOpts::new(setup).map_err(fmt_start_err)?;
            opts.telemetry(telemetry.level, telemetry.alloc);
            Some(crate::workers::Workers::new(opts).map_err(fmt_start_err)?)
        }
        None => None,
    };
    open_native_on(os, args, env, root, above, workers, heap)
}

fn open_native_on(
    os: &blaze_core::Os,
    args: ArgList,
    env: Vars,
    root: &RootPath,
    above: u8,
    workers: Option<crate::workers::Workers>,
    heap: Heap,
) -> Result<Io, StartError> {
    // Global `Trace` recording is off by default (`Limits::QUIET`, lock-free fast-path) so
    // `Cx::span` / `Cx::event` never contend on the global world lock in production runs; set
    // `BLAZE_TRACE=1` (any non-empty value other than `0`) to capture global trace records.
    let limits = match env.get("BLAZE_TRACE") {
        Some(v) if !v.is_empty() && v != "0" => Limits::USUAL,
        Some(_) | None => Limits::QUIET,
    };
    let world = NativeWorld {
        root,
        above,
        threads: machine::file_threads(),
        env,
        args,
        // alloc: once per process, the host's name (empty: see `run`).
        host_name: Arc::from(""),
        // Drawn at the first `Io::rng`, not here: the start draws no randomness.
        seed: None,
        limits,
    };
    let opened = match workers {
        Some(workers) => Io::native_in_on_heap(os, world, workers, heap),
        None => Io::native_in_heap(os, world, heap),
    };
    // alloc: an error's message.
    opened.map_err(|error| error.to_string())
}

/// `said` on standard error, as `error: <said>` and a line feed, in one vectored write
/// ([`write_out`]). A standard error that cannot be written to changes nothing: the status
/// still says the program failed, and there is nowhere left to say it.
fn error_line(said: &str) {
    let _unsaid = write_out(crate::out::Stream::Err, &[b"error: ", said.as_bytes(), b"\n"]);
}

/// `parts`, in order, on the process's `stream`, with the operating system when this
/// returns: all of them or the host's refusal as it says it. On unix they go to the file
/// descriptor itself in vectored writes, one system call when the kernel takes them whole:
/// the world's own buffer ([`crate::out`]) already made them a buffer's worth, and Rust std's
/// `LineWriter` in between would split a chunk that does not end in a line feed into two
/// writes and copy it. What std's handle holds is written first, so anything printed through
/// it stays before. Elsewhere it goes through std's handles, flushed here.
#[cfg(unix)]
pub(crate) fn write_out(stream: crate::out::Stream, parts: &[&[u8]]) -> Result<(), String> {
    use std::{
        io::{IoSlice, Write as _},
        os::fd::FromRawFd as _,
    };
    let fd = match stream {
        crate::out::Stream::Out => {
            // alloc: an error's message.
            std::io::stdout().lock().flush().map_err(|error| error.to_string())?;
            1
        }
        crate::out::Stream::Err => 2,
    };
    #[expect(
        unsafe_code,
        reason = "a File over the process's standard stream, never closed: writes go to the descriptor \
                  with no buffer of std's between"
    )]
    // SAFETY: descriptors 1 and 2 are open for the process's life (the runtime closes neither),
    // and `ManuallyDrop` keeps this `File` from closing it: it is a view, owning nothing.
    let mut file = core::mem::ManuallyDrop::new(unsafe { std::fs::File::from_raw_fd(fd) });
    // At most this many parts a call: a write, the buffer and one more piece, has two.
    const AT_ONCE: usize = 4;
    let mut at = 0;
    while at < parts.len() {
        let mut slices = [IoSlice::new(&[]); AT_ONCE];
        let mut n = 0;
        while n < AT_ONCE && at + n < parts.len() {
            slices[n] = IoSlice::new(parts[at + n]);
            n += 1;
        }
        at += n;
        let mut left: &mut [IoSlice<'_>] = &mut slices[..n];
        IoSlice::advance_slices(&mut left, 0);
        while !left.is_empty() {
            match file.write_vectored(left) {
                // alloc: an error's message.
                Ok(0) => return Err(std::io::Error::from(std::io::ErrorKind::WriteZero).to_string()),
                Ok(wrote) => IoSlice::advance_slices(&mut left, wrote),
                // A signal broke the call before it wrote: the same write again, as std's
                // `write_all` does; nothing was written, so nothing is said twice.
                Err(error) if error.kind() == std::io::ErrorKind::Interrupted => {}
                // alloc: an error's message.
                Err(error) => return Err(error.to_string()),
            }
        }
    }
    Ok(())
}

/// See the unix `write_out`: here through std's handles, flushed.
#[cfg(not(unix))]
pub(crate) fn write_out(stream: crate::out::Stream, parts: &[&[u8]]) -> Result<(), String> {
    use std::io::Write as _;
    fn all(mut to: impl std::io::Write, parts: &[&[u8]]) -> std::io::Result<()> {
        for part in parts {
            to.write_all(part)?;
        }
        to.flush()
    }
    let written = match stream {
        crate::out::Stream::Out => all(std::io::stdout().lock(), parts),
        crate::out::Stream::Err => all(std::io::stderr().lock(), parts),
    };
    // alloc: an error's message.
    written.map_err(|error| error.to_string())
}

/// The process's id.
#[blaze::nopanic]
#[blaze::noalloc]
#[blaze::nonblocking]
pub(crate) fn process_id() -> u32 {
    #[cfg(unix)]
    {
        // A process id is never negative (`getpid` cannot fail): the bits as they are.
        u32::from_ne_bytes(blaze_sys::posix::thread::getpid().to_ne_bytes())
    }
    #[cfg(windows)]
    {
        blaze_sys::windows::threading::get_current_process_id()
    }
}

/// Ends the process with `status`.
pub(crate) fn exit(status: i32) -> ! {
    std::process::exit(status)
}

/// Which OS thread this is: what a one-thread type ([`crate::sync::home`]) and a task's
/// context remember at their start, to check in a debug build that they end where they began.
/// The kernel's id of the thread (`gettid` on Linux, `pthread_threadid_np` on macOS), which,
/// unlike Rust std's `ThreadId`, the kernel may give again once the thread has ended: a check
/// on a thread that took a dead thread's id passes. A value whose thread ended is gone with it
/// in every use here (a task's context, a one-thread value on that thread's stack).
pub(crate) type ThreadMark = u64;

/// The calling thread's mark.
#[blaze::nopanic]
#[blaze::noalloc]
#[blaze::nonblocking]
pub(crate) fn thread_mark() -> ThreadMark {
    #[cfg(unix)]
    {
        blaze_sys::posix::thread::thread_id()
    }
    #[cfg(windows)]
    {
        u64::from(blaze_sys::windows::threading::get_current_thread_id())
    }
}

/// Whether the calling thread is unwinding: a debug check in a destructor says nothing then,
/// since a second panic would abort the process.
#[blaze::nopanic(trusted = "std::thread::panicking reads the per-thread panic counter without panicking")]
#[blaze::noalloc(trusted = "std::thread::panicking reads the per-thread panic counter without allocating")]
#[blaze::nonblocking(trusted = "std::thread::panicking reads the per-thread panic counter without blocking")]
pub(crate) fn panicking() -> bool {
    std::thread::panicking()
}

#[cfg(target_os = "linux")]
const MAX_REAPERS: usize = 64;
#[cfg(target_os = "linux")]
const MAX_REAPER_PENDING: usize = 64;

/// Typed failure when reserving a stalled-reader reaper slot at [`RootReader::new`] admission time,
/// distinguishing backlog capacity exhaustion from OS thread creation failure.
#[cfg(target_os = "linux")]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum ReaperReserveError {
    BacklogFull,
    SpawnFailed,
}

/// Reasons an error is dropped on purpose inside `bstd::rt` (`crate::error::ignored`).
#[cfg(any(target_os = "linux", target_os = "macos"))]
#[derive(Clone, Copy)]
enum RtIgnore {
    AttemptSignalPark,
    ReaperWait,
    ReaperUnlock,
    UnwindUnlink,
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
impl crate::error::Why for RtIgnore {
    fn id(self) -> &'static str {
        match self {
            RtIgnore::AttemptSignalPark => {
                "attempt-signal-park: caller re-checks completion flag and deadline on next poll"
            }
            RtIgnore::ReaperWait => {
                "reaper-wait: re-check the ring after a failed wait"
            }
            RtIgnore::ReaperUnlock => {
                "reaper-unlock: retired lock fd already closed; unlock failure cannot be reported to dropped owner"
            }
            RtIgnore::UnwindUnlink => {
                "unwind-unlink: the publishing worker is unwinding and cannot return an unlink error"
            }
        }
    }
}

/// Lock-free single-slot cell holding an optional `T` (written at most once, taken at most once).
#[cfg(any(target_os = "linux", target_os = "macos"))]
pub struct AtomicSlot<T> {
    state: core::sync::atomic::AtomicU8,
    value: core::cell::UnsafeCell<core::mem::MaybeUninit<T>>,
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
#[expect(unsafe_code, reason = "AtomicSlot transfers exclusive ownership of `T` via atomic state transitions")]
// SAFETY: `T` is moved across threads only through Acquire/Release state transitions.
unsafe impl<T: Send> Send for AtomicSlot<T> {}
#[cfg(any(target_os = "linux", target_os = "macos"))]
#[expect(unsafe_code, reason = "AtomicSlot synchronizes single-writer/single-taker access via AtomicU8 CAS")]
// SAFETY: `value` is only accessed exclusively by the thread that wins a CAS transition.
unsafe impl<T: Send> Sync for AtomicSlot<T> {}

#[cfg(any(target_os = "linux", target_os = "macos"))]
impl<T> AtomicSlot<T> {
    const EMPTY: u8 = 0;
    const WRITING: u8 = 1;
    const FULL: u8 = 2;
    const TAKING: u8 = 3;

    pub const fn empty() -> Self {
        Self {
            state: core::sync::atomic::AtomicU8::new(Self::EMPTY),
            value: core::cell::UnsafeCell::new(core::mem::MaybeUninit::uninit()),
        }
    }

    pub fn full(value: T) -> Self {
        Self {
            state: core::sync::atomic::AtomicU8::new(Self::FULL),
            value: core::cell::UnsafeCell::new(core::mem::MaybeUninit::new(value)),
        }
    }

    #[expect(unsafe_code, reason = "writes `value` exclusively after winning EMPTY -> WRITING CAS")]
    pub fn put(&self, value: T) {
        use core::sync::atomic::Ordering;
        if self
            .state
            .compare_exchange(Self::EMPTY, Self::WRITING, Ordering::Acquire, Ordering::Relaxed)
            .is_ok()
        {
            // SAFETY: We won `EMPTY -> WRITING`, so no other thread reads or writes `self.value`
            // until we release `FULL`.
            unsafe { (*self.value.get()).write(value) };
            self.state.store(Self::FULL, Ordering::Release);
        }
    }

    /// A writer still publishing has no result available yet.
    #[expect(unsafe_code, reason = "reads `value` out once after winning FULL -> TAKING CAS")]
    pub fn take(&self) -> Option<T> {
        use core::sync::atomic::Ordering;
        if self.state.compare_exchange(Self::FULL, Self::TAKING, Ordering::Acquire, Ordering::Relaxed).is_err() {
            return None;
        }
        // SAFETY: FULL was published with Release after initialization, and winning
        // FULL -> TAKING grants exclusive ownership to move the value out once.
        let value = unsafe { (*self.value.get()).assume_init_read() };
        self.state.store(Self::EMPTY, Ordering::Release);
        Some(value)
    }
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
impl<T> Drop for AtomicSlot<T> {
    #[expect(unsafe_code, reason = "drops initialized `value` on exclusive `&mut self` when state is FULL")]
    fn drop(&mut self) {
        if *self.state.get_mut() == Self::FULL {
            // SAFETY: `&mut self` guarantees exclusive access and `FULL` guarantees initialization.
            unsafe { self.value.get_mut().assume_init_drop() };
        }
    }
}

/// Lock-free handshake cell for one off-thread lock attempt (`Running` -> `Done` or `Abandoned`).
#[cfg(any(target_os = "linux", target_os = "macos"))]
struct AttemptCell<T> {
    state: core::sync::atomic::AtomicU8,
    value: core::cell::UnsafeCell<core::mem::MaybeUninit<T>>,
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
enum AttemptPoll<T> {
    StillRunning,
    Done(T),
    Abandoned,
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
#[expect(unsafe_code, reason = "AttemptCell transfers ownership of `T` across threads via atomic state")]
// SAFETY: `T` moves across threads only via Acquire/Release state transitions.
unsafe impl<T: Send> Send for AttemptCell<T> {}
#[cfg(any(target_os = "linux", target_os = "macos"))]
#[expect(unsafe_code, reason = "AttemptCell grants exclusive slot access to the CAS winner")]
// SAFETY: The writer owns the value until it publishes DONE. On abandonment it
// retains ownership. Only a caller winning DONE -> TAKEN reads a published value.
unsafe impl<T: Send> Sync for AttemptCell<T> {}

#[cfg(any(target_os = "linux", target_os = "macos"))]
impl<T> AttemptCell<T> {
    const RUNNING: u8 = 0;
    const WRITING: u8 = 1;
    const DONE: u8 = 2;
    const ABANDONED: u8 = 3;
    const TAKEN: u8 = 4;

    const fn new() -> Self {
        Self {
            state: core::sync::atomic::AtomicU8::new(Self::RUNNING),
            value: core::cell::UnsafeCell::new(core::mem::MaybeUninit::uninit()),
        }
    }

    #[expect(unsafe_code, reason = "writes attempt result exclusively after winning RUNNING -> WRITING CAS")]
    fn worker_finish(&self, res: T, before_publish: impl FnOnce()) -> Option<T> {
        use core::sync::atomic::Ordering;
        match self
            .state
            .compare_exchange(Self::RUNNING, Self::WRITING, Ordering::Acquire, Ordering::Acquire)
        {
            Ok(_) => {
                before_publish();
                // SAFETY: won RUNNING -> WRITING. Cancellation changes only the state.
                unsafe { (*self.value.get()).write(res) };
                if self.state.compare_exchange(Self::WRITING, Self::DONE, Ordering::Release, Ordering::Relaxed).is_ok() {
                    None
                } else {
                    // SAFETY: the only competing transition is WRITING -> ABANDONED.
                    // DONE was never published, so the worker still owns the initialized value.
                    Some(unsafe { (*self.value.get()).assume_init_read() })
                }
            }
            Err(_) => Some(res),
        }
    }

    #[expect(unsafe_code, reason = "reads attempt result once after winning DONE -> TAKEN CAS")]
    fn caller_poll(&self, abandon_if_running: bool) -> AttemptPoll<T> {
        use core::sync::atomic::Ordering;
        loop {
            match self.state.load(Ordering::Acquire) {
                Self::DONE => {
                    if self
                        .state
                        .compare_exchange(Self::DONE, Self::TAKEN, Ordering::Acquire, Ordering::Relaxed)
                        .is_ok()
                    {
                        // SAFETY: `DONE` was stored with Release after initialization and we won
                        // the sole `DONE -> TAKEN` transition.
                        let res = unsafe { (*self.value.get()).assume_init_read() };
                        return AttemptPoll::Done(res);
                    }
                }
                state @ (Self::RUNNING | Self::WRITING) => {
                    if !abandon_if_running {
                        return AttemptPoll::StillRunning;
                    }
                    if self
                        .state
                        .compare_exchange(state, Self::ABANDONED, Ordering::AcqRel, Ordering::Acquire)
                        .is_ok()
                    {
                        return AttemptPoll::Abandoned;
                    }
                }
                _ => return AttemptPoll::StillRunning,
            }
        }
    }
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
impl<T> Drop for AttemptCell<T> {
    #[expect(unsafe_code, reason = "drops unconsumed attempt result on exclusive `&mut self` when state is DONE")]
    fn drop(&mut self) {
        if *self.state.get_mut() == Self::DONE {
            // SAFETY: `&mut self` guarantees exclusive access and `DONE` guarantees initialization.
            unsafe { self.value.get_mut().assume_init_drop() };
        }
    }
}

/// One slot in the bounded lock-free MPMC [`PendingRing`].
#[cfg(any(target_os = "linux", target_os = "macos"))]
struct RingSlot<T> {
    seq: core::sync::atomic::AtomicUsize,
    cell: core::cell::UnsafeCell<core::mem::MaybeUninit<T>>,
}

/// Bounded Vyukov sequence-numbered lock-free MPMC queue for retired handles/drivers.
#[cfg(any(target_os = "linux", target_os = "macos"))]
struct PendingRing<T> {
    slots: blaze_own::Vec<RingSlot<T>, blaze_own::SharedAlloc<'static>>,
    mask: usize,
    enqueue_pos: core::sync::atomic::AtomicUsize,
    dequeue_pos: core::sync::atomic::AtomicUsize,
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
#[expect(unsafe_code, reason = "PendingRing transfers ownership of `T` via sequence-numbered atomics")]
// SAFETY: `T` is moved between threads only via Acquire/Release slot sequence transitions.
unsafe impl<T: Send> Send for PendingRing<T> {}
#[cfg(any(target_os = "linux", target_os = "macos"))]
#[expect(unsafe_code, reason = "PendingRing synchronizes concurrent producers/consumers via Vyukov sequence protocol")]
// SAFETY: Each slot's `cell` is written only by the producer claiming `seq == pos` and read only
// by the consumer claiming `seq == pos + 1`.
unsafe impl<T: Send> Sync for PendingRing<T> {}

#[cfg(any(target_os = "linux", target_os = "macos"))]
impl<T> PendingRing<T> {
    fn new(min_cap: usize, alloc: blaze_own::SharedAlloc<'static>) -> Self {
        let cap = min_cap.max(2).next_power_of_two();
        let mut slots = blaze_own::Vec::with_capacity_in(cap, alloc);
        for i in 0..cap {
            slots.push(RingSlot {
                seq: core::sync::atomic::AtomicUsize::new(i),
                cell: core::cell::UnsafeCell::new(core::mem::MaybeUninit::uninit()),
            });
        }
        Self {
            slots,
            mask: cap - 1,
            enqueue_pos: core::sync::atomic::AtomicUsize::new(0),
            dequeue_pos: core::sync::atomic::AtomicUsize::new(0),
        }
    }

    #[expect(unsafe_code, reason = "writes into ring slot exclusively after claiming sequence number `pos`")]
    fn try_push(&self, item: T) -> Result<(), T> {
        use core::sync::atomic::Ordering;
        let mut pos = self.enqueue_pos.load(Ordering::Relaxed);
        loop {
            let Some(slot) = self.slots.get(pos & self.mask) else {
                return Err(item);
            };
            let seq = slot.seq.load(Ordering::Acquire);
            let diff = seq.wrapping_sub(pos);
            if diff == 0 {
                if self
                    .enqueue_pos
                    .compare_exchange_weak(pos, pos.wrapping_add(1), Ordering::Relaxed, Ordering::Relaxed)
                    .is_ok()
                {
                    // SAFETY: Claimed unique `pos` with `slot.seq == pos`; no consumer reads until
                    // `slot.seq` is released as `pos + 1`.
                    unsafe { (*slot.cell.get()).write(item) };
                    slot.seq.store(pos.wrapping_add(1), Ordering::Release);
                    return Ok(());
                }
                // The winner can stall before publishing. Follow the new tail.
                pos = self.enqueue_pos.load(Ordering::Relaxed);
            } else if diff > usize::MAX / 2 {
                return Err(item);
            } else {
                pos = self.enqueue_pos.load(Ordering::Relaxed);
            }
        }
    }

    #[expect(unsafe_code, reason = "reads out of ring slot exclusively after claiming sequence number `pos + 1`")]
    fn pop(&self) -> Option<T> {
        use core::sync::atomic::Ordering;
        let cap = self.mask + 1;
        let mut pos = self.dequeue_pos.load(Ordering::Relaxed);
        loop {
            let Some(slot) = self.slots.get(pos & self.mask) else {
                return None;
            };
            let seq = slot.seq.load(Ordering::Acquire);
            let expected = pos.wrapping_add(1);
            let diff = seq.wrapping_sub(expected);
            if diff == 0 {
                if self
                    .dequeue_pos
                    .compare_exchange_weak(pos, expected, Ordering::Relaxed, Ordering::Relaxed)
                    .is_ok()
                {
                    // SAFETY: Claimed unique `pos` with `slot.seq == pos + 1` (Acquire paired with
                    // producer's Release after write); moving the value out once before recycling
                    // the slot at `pos + cap`.
                    let item = unsafe { (*slot.cell.get()).assume_init_read() };
                    slot.seq.store(pos.wrapping_add(cap), Ordering::Release);
                    return Some(item);
                }
                // The winner can stall before recycling. Follow the new head.
                pos = self.dequeue_pos.load(Ordering::Relaxed);
            } else if diff > usize::MAX / 2 {
                // A later producer can increment pending before the head is published.
                return None;
            } else {
                pos = self.dequeue_pos.load(Ordering::Relaxed);
            }
        }
    }
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
impl<T> Drop for PendingRing<T> {
    #[expect(unsafe_code, reason = "drops remaining initialized ring items under exclusive `&mut self`")]
    fn drop(&mut self) {
        let mut pos = *self.dequeue_pos.get_mut();
        let tail = *self.enqueue_pos.get_mut();
        while pos != tail {
            if let Some(slot) = self.slots.get_mut(pos & self.mask) {
                // SAFETY: Every index in `dequeue_pos..enqueue_pos` holds one initialized `T`.
                unsafe { slot.cell.get_mut().assume_init_drop() };
            }
            pos = pos.wrapping_add(1);
        }
    }
}

/// Unpacked counters of [`LockFreeReaper`] (five 12-bit fields packed into one `AtomicU64`).
#[cfg(any(target_os = "linux", target_os = "macos"))]
#[derive(Clone, Copy)]
struct ReaperCounts {
    active: usize,
    idle: usize,
    spawning: usize,
    reserved: usize,
    pending: usize,
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
impl ReaperCounts {
    fn pack(self) -> u64 {
        use blaze_int::Int as _;
        let a = self.active.widen_to::<u64>() & 0xfff;
        let i = self.idle.widen_to::<u64>() & 0xfff;
        let s = self.spawning.widen_to::<u64>() & 0xfff;
        let r = self.reserved.widen_to::<u64>() & 0xfff;
        let p = self.pending.widen_to::<u64>() & 0xfff;
        a | (i << 12) | (s << 24) | (r << 36) | (p << 48)
    }

    fn unpack(bits: u64) -> Self {
        use blaze_int::Int as _;
        let field = |shift: u32| usize::from(((bits >> shift) & 0xfff).truncate_to::<u16>());
        Self {
            active: field(0),
            idle: field(12),
            spawning: field(24),
            reserved: field(36),
            pending: field(48),
        }
    }

    fn needed_standby(self, max_workers: usize) -> usize {
        let demand = self.pending.saturating_add(self.reserved);
        demand.min(max_workers.saturating_sub(self.active))
    }
}

/// Lock-free standby reaper pool state machine (zero locks: packed 60-bit atomic counters +
/// bounded Vyukov MPMC ring + futex/ulock wake sequence word).
#[cfg(any(target_os = "linux", target_os = "macos"))]
struct LockFreeReaper<T> {
    max_workers: usize,
    total_cap: usize,
    state: core::sync::atomic::AtomicU64,
    wake_seq: core::sync::atomic::AtomicU64,
    ring: PendingRing<T>,
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
impl<T> LockFreeReaper<T> {
    fn new(max_workers: usize, max_pending: usize, alloc: blaze_own::SharedAlloc<'static>) -> Self {
        let max_workers = max_workers.clamp(1, 2047);
        let max_pending = max_pending.clamp(1, 2047);
        let total_cap = max_workers.saturating_add(max_pending);
        Self {
            max_workers,
            total_cap,
            state: core::sync::atomic::AtomicU64::new(0),
            wake_seq: core::sync::atomic::AtomicU64::new(0),
            ring: PendingRing::new(total_cap, alloc),
        }
    }

    fn counts(&self) -> ReaperCounts {
        ReaperCounts::unpack(self.state.load(core::sync::atomic::Ordering::Acquire))
    }

    fn wake_seq(&self) -> &core::sync::atomic::AtomicU64 {
        &self.wake_seq
    }

    fn begin_reserve(&self) -> Result<bool, ()> {
        use core::sync::atomic::Ordering;
        let mut cur = self.state.load(Ordering::SeqCst);
        loop {
            let mut next = ReaperCounts::unpack(cur);
            if next.active.saturating_add(next.pending).saturating_add(next.reserved) >= self.total_cap {
                return Err(());
            }
            next.reserved += 1;
            let needed = next.needed_standby(self.max_workers);
            let need_spawn = next.idle.saturating_add(next.spawning) < needed;
            if need_spawn {
                next.spawning += 1;
            }
            match self.state.compare_exchange_weak(cur, next.pack(), Ordering::SeqCst, Ordering::SeqCst) {
                Ok(_) => return Ok(need_spawn),
                Err(seen) => cur = seen,
            }
        }
    }

    fn abort_spawn_failed(&self) {
        use core::sync::atomic::Ordering;
        let mut cur = self.state.load(Ordering::SeqCst);
        loop {
            let mut next = ReaperCounts::unpack(cur);
            next.spawning = next.spawning.saturating_sub(1);
            next.reserved = next.reserved.saturating_sub(1);
            match self.state.compare_exchange_weak(cur, next.pack(), Ordering::SeqCst, Ordering::SeqCst) {
                Ok(_) => break,
                Err(seen) => cur = seen,
            }
        }
        self.wake_seq.fetch_add(1, Ordering::SeqCst);
    }

    fn on_worker_started(&self) {
        use core::sync::atomic::Ordering;
        let mut cur = self.state.load(Ordering::SeqCst);
        loop {
            let mut next = ReaperCounts::unpack(cur);
            next.spawning = next.spawning.saturating_sub(1);
            next.idle += 1;
            match self.state.compare_exchange_weak(cur, next.pack(), Ordering::SeqCst, Ordering::SeqCst) {
                Ok(_) => return,
                Err(seen) => cur = seen,
            }
        }
    }

    fn release_reservation(&self) -> bool {
        use core::sync::atomic::Ordering;
        let mut cur = self.state.load(Ordering::SeqCst);
        let wake_surplus = loop {
            let mut next = ReaperCounts::unpack(cur);
            next.reserved = next.reserved.saturating_sub(1);
            let wake = next.idle > next.needed_standby(self.max_workers);
            match self.state.compare_exchange_weak(cur, next.pack(), Ordering::SeqCst, Ordering::SeqCst) {
                Ok(_) => break wake,
                Err(seen) => cur = seen,
            }
        };
        if wake_surplus {
            self.wake_seq.fetch_add(1, Ordering::SeqCst);
        }
        wake_surplus
    }

    fn retire_reserved(&self, mut item: T) {
        // Admission reserves capacity, but a worker can be preempted between claiming
        // and recycling a slot. Keep ownership and retry without burning a CPU on wrap.
        let mut spin = crate::sync::SpinWait::new();
        while let Err(held) = self.ring.try_push(item) {
            item = held;
            if !spin.pause() {
                match blaze_sys::posix::io::nanosleep(blaze_sys::Timespec { sec: 0, nsec: 1_000_000 }) {
                    Ok(()) | Err(blaze_sys::Errno::Intr) => {}
                    Err(errno) => crate::error::ignored(errno, RtIgnore::ReaperWait),
                }
            }
        }
        self.published();
    }

    fn published(&self) {
        use core::sync::atomic::Ordering;
        let mut cur = self.state.load(Ordering::SeqCst);
        loop {
            let mut next = ReaperCounts::unpack(cur);
            next.reserved = next.reserved.saturating_sub(1);
            next.pending += 1;
            match self.state.compare_exchange_weak(cur, next.pack(), Ordering::SeqCst, Ordering::SeqCst) {
                Ok(_) => break,
                Err(seen) => cur = seen,
            }
        }
        self.wake_seq.fetch_add(1, Ordering::SeqCst);
    }

    fn worker_poll(&self) -> crate::procs::hermetic::StandbyWorkerStep<T> {
        use crate::procs::hermetic::StandbyWorkerStep;
        use core::sync::atomic::Ordering;
        let mut cur = self.state.load(Ordering::SeqCst);
        loop {
            let mut next = ReaperCounts::unpack(cur);
            if next.active < self.max_workers && next.pending > 0 {
                next.pending -= 1;
                next.idle = next.idle.saturating_sub(1);
                next.active += 1;
                match self.state.compare_exchange_weak(cur, next.pack(), Ordering::SeqCst, Ordering::SeqCst) {
                    Ok(_) => {
                        return match self.ring.pop() {
                            Some(item) => StandbyWorkerStep::Work(item),
                            None => {
                                // Return both the work credit and the worker. The head producer
                                // advances wake_seq after publishing, so a park using the sequence
                                // sampled before this poll cannot miss its publication.
                                self.worker_idle(true);
                                StandbyWorkerStep::Wait
                            }
                        };
                    }
                    Err(seen) => cur = seen,
                }
            } else if next.pending == 0 && next.idle > next.needed_standby(self.max_workers) {
                next.idle = next.idle.saturating_sub(1);
                match self.state.compare_exchange_weak(cur, next.pack(), Ordering::SeqCst, Ordering::SeqCst) {
                    Ok(_) => return StandbyWorkerStep::Exit,
                    Err(seen) => cur = seen,
                }
            } else {
                return StandbyWorkerStep::Wait;
            }
        }
    }

    fn worker_idle(&self, restore_pending: bool) {
        use core::sync::atomic::Ordering;
        let mut cur = self.state.load(Ordering::SeqCst);
        loop {
            let mut next = ReaperCounts::unpack(cur);
            next.active -= 1;
            next.idle += 1;
            if restore_pending {
                next.pending += 1;
            }
            match self.state.compare_exchange_weak(cur, next.pack(), Ordering::SeqCst, Ordering::SeqCst) {
                Ok(_) => return,
                Err(seen) => cur = seen,
            }
        }
    }
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
fn park_on_wake_seq(wake_seq: &core::sync::atomic::AtomicU64, expected_seq: u64) {
    use blaze_core::wait::Clock as _;
    use blaze_int::Int as _;
    let clock = monotonic_clock();
    let deadline = blaze_core::wait::Deadline::after(clock.now(), core::time::Duration::from_secs(60));
    match blaze_core::wait::wait_shared(
        "bstd.rt.reaper.wake",
        wake_seq,
        expected_seq.truncate_to::<u32>(),
        deadline,
        &clock,
    ) {
        Ok(blaze_core::wait::Waited::Ready(()) | blaze_core::wait::Waited::Deadline) => {}
        Err(error) => {
            crate::error::ignored(error, RtIgnore::ReaperWait);
        }
    }
}

#[cfg(target_os = "linux")]
struct ReaperPoolState {
    reaper: LockFreeReaper<(crate::io::Io, crate::fs::Dir<crate::fs::ReadOnly>)>,
}

#[cfg(target_os = "linux")]
fn reaper_pool_state() -> &'static ReaperPoolState {
    use self::std::sync::OnceLock;
    static STATE: OnceLock<ReaperPoolState> = OnceLock::new();
    STATE.get_or_init(|| ReaperPoolState {
        // AMBIENT, the one left here: a process-wide pool in a `static` has no maker to hand it a
        // heap. It goes when the pool moves into the world, as the lock runtime did
        // (`NativeRootDir::locks`), made from the world's heap.
        reaper: LockFreeReaper::new(MAX_REAPERS, MAX_REAPER_PENDING, blaze_own::SharedAlloc::global()),
    })
}

/// Atomically reserves a slot in the stalled-reader reaper backlog when admitting a new
/// [`RootReader`] and pre-spawns a parked standby `bstd-io-reaper` worker if needed so
/// [`retire_stalled_io`] never needs `thread::spawn` and has reserved capacity.
#[cfg(target_os = "linux")]
pub(crate) fn try_reserve_reaper_slot() -> Result<(), ReaperReserveError> {
    use crate::procs::hermetic::StandbyWorkerStep;

    let state = reaper_pool_state();
    let need_spawn = match state.reaper.begin_reserve() {
        Ok(need) => need,
        Err(()) => return Err(ReaperReserveError::BacklogFull),
    };
    if need_spawn {
        let spawned = self::std::thread::Builder::new()
            .name(self::std::string::String::from("bstd-io-reaper"))
            .spawn(move || {
                let state = reaper_pool_state();
                state.reaper.on_worker_started();
                loop {
                    let seq = state.reaper.wake_seq().load(core::sync::atomic::Ordering::SeqCst);
                    match state.reaper.worker_poll() {
                        StandbyWorkerStep::Work((retired_io, retired_root)) => {
                            drop(retired_root);
                            drop(retired_io);
                            state.reaper.worker_idle(false);
                        }
                        StandbyWorkerStep::Exit => break,
                        StandbyWorkerStep::Wait => {
                            park_on_wake_seq(state.reaper.wake_seq(), seq);
                        }
                    }
                }
            });
        if spawned.is_err() {
            state.reaper.abort_spawn_failed();
            blaze_core::wait::wake_shared(state.reaper.wake_seq());
            return Err(ReaperReserveError::SpawnFailed);
        }
    }
    Ok(())
}

/// Releases a previously reserved slot when a [`RootReader`] closes cleanly without stalling,
/// waking any surplus parked standby worker so it exits immediately.
#[cfg(target_os = "linux")]
pub(crate) fn release_reaper_slot() {
    let state = reaper_pool_state();
    if state.reaper.release_reservation() {
        blaze_core::wait::wake_shared(state.reaper.wake_seq());
    }
}

/// Retires an abandoned native `Io` (whose worker thread is still blocked in an uninterruptible
/// kernel read after cancellation/deadline) into the pre-spawned standby reaper pool:
/// 1. Caller stack-drop NEVER drops synchronously and NEVER calls `thread::spawn` (a standby
///    worker was already spawned at admission or all `MAX_REAPERS` workers are active and will
///    drain `pending` directly upon finishing),
/// 2. Up to `MAX_REAPERS = 64` independent reaper threads run concurrently so one permanently
///    wedged mount never blocks cleanup of later retired drivers, and
/// 3. Total live + wedged backlog is atomically bounded at admission by `try_reserve_reaper_slot()`
///    (`MAX_REAPERS + MAX_REAPER_PENDING`).
#[cfg(target_os = "linux")]
pub(crate) fn retire_stalled_io(io: crate::io::Io, root: crate::fs::Dir<crate::fs::ReadOnly>) {
    let state = reaper_pool_state();
    state.reaper.retire_reserved((io, root));
    blaze_core::wait::wake_shared(state.reaper.wake_seq());
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
struct OpenedRootDir {
    fd: blaze_sys::posix::io::OwnedFd,
    dev: u64,
    ino: u64,
}

/// Opened kernel directory descriptor (`O_DIRECTORY | O_CLOEXEC`) plus its `(dev, ino)` identity
/// and original path cached when a native Unix world opens (or lazily on first lock if the root
/// folder did not yet exist when the world was constructed, matching `blaze-core` lazy folder
/// creation on fresh `$HOME` setups). Once pinned, off-thread advisory locks and locked I/O
/// resolve strictly beneath the opened descriptor without traversing symbolic links AND verify the
/// driver's root pathname still resolves to the exact same directory inode.
///
/// It also owns the world's lock runtime (the bounded lock, unlock and reaper workers) and the
/// allocator the shared state of its locks is made in: the heap its world was handed (D120),
/// never one reached for.
#[cfg(any(target_os = "linux", target_os = "macos"))]
pub(crate) struct NativeRootDir {
    /// The root's path and its NUL, in place (`ROOT_PATH_MAX`): no allocation.
    cpath: [u8; ROOT_PATH_MAX],
    /// The bytes of `cpath` in use, the NUL included.
    cpath_len: usize,
    /// Set once, by the first open (at the world's start, or the first lock over a root made
    /// later); never replaced, so a reference to it lives as long as `self`.
    opened: self::std::sync::OnceLock<OpenedRootDir>,
    /// What every lock's shared state (its workers' slots and signals) is made in.
    alloc: blaze_own::SharedAlloc<'static>,
    /// The world's lock workers and lock-handle reaper ([`LockRuntime`]).
    locks: LockRuntime<blaze_sys::posix::io::OwnedFd>,
    /// The backend a dropped lock's handle is retired through.
    retire: blaze_own::Arc<RealRetireBackend, blaze_own::SharedAlloc<'static>>,
}

/// The longest root path a native world pins, its NUL included: Linux's `PATH_MAX` (macOS's is
/// 1024). A longer one no system call opens; it is refused as `ENAMETOOLONG`.
#[cfg(any(target_os = "linux", target_os = "macos"))]
const ROOT_PATH_MAX: usize = 4096;

/// Match the filesystem driver's bound on consecutive interruptions. Only for
/// restartable calls. Never replay close, timed waits or partial transfers.
#[cfg(any(target_os = "linux", target_os = "macos"))]
pub(crate) fn retry_intr<T>(mut call: impl FnMut() -> Result<T, blaze_sys::Errno>) -> Result<T, blaze_sys::Errno> {
    for _ in 0..64 {
        match call() {
            Err(blaze_sys::Errno::Intr) => {}
            result => return result,
        }
    }
    call()
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
fn fd_dev_ino(fd: blaze_sys::Fd) -> Result<(u64, u64), blaze_sys::Errno> {
    let st = retry_intr(|| blaze_sys::posix::proc::stat_fd(fd))?;
    #[cfg(target_os = "linux")]
    let dev = st.st_dev;
    #[cfg(target_os = "macos")]
    let dev = u64::try_from(st.st_dev).map_err(|_| blaze_sys::Errno::Overflow)?;
    Ok((dev, st.st_ino))
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
impl NativeRootDir {
    fn open_root(cstr: &core::ffi::CStr) -> Result<blaze_sys::posix::io::OwnedFd, blaze_sys::Errno> {
        use blaze_sys::posix::io::{CWD, OpenFlags, openat};
        let flags = OpenFlags::DIRECTORY | OpenFlags::CLOSE_ON_EXEC;
        retry_intr(|| openat(CWD, blaze_sys::Path::new(cstr), flags, 0))
    }

    /// Pins `root` (if it exists yet) for the world being made; `alloc` is that world's heap
    /// (its shared handle), what every lock's shared state over this root is made in.
    pub(crate) fn open(root: &RootPath, alloc: blaze_own::SharedAlloc<'static>) -> Result<Self, blaze_sys::Errno> {
        use self::std::os::unix::ffi::OsStrExt as _;
        let raw = root.as_os_str().as_bytes();
        if raw.is_empty() || raw.contains(&0) {
            return Err(blaze_sys::Errno::Inval);
        }
        if raw.len() >= ROOT_PATH_MAX {
            return Err(blaze_sys::Errno::NameTooLong);
        }
        let mut cpath = [0u8; ROOT_PATH_MAX];
        let cpath_len = raw.len() + 1;
        cpath.get_mut(..raw.len()).ok_or(blaze_sys::Errno::NameTooLong)?.copy_from_slice(raw);
        let cstr = core::ffi::CStr::from_bytes_with_nul(cpath.get(..cpath_len).ok_or(blaze_sys::Errno::NameTooLong)?)
            .map_err(|_| blaze_sys::Errno::Inval)?;
        let opened = self::std::sync::OnceLock::new();
        match Self::open_root(cstr) {
            Ok(fd) => {
                let (dev, ino) = fd_dev_ino(fd.fd())?;
                // A fresh cell: the set cannot find it set.
                let _ = opened.set(OpenedRootDir { fd, dev, ino });
            }
            // Match `blaze_core::native_in`: a native world may be opened over a not-yet-created
            // directory (e.g. `~/.blaze/proc-macro/expansions` on a fresh `$HOME`) and lazily
            // created on first write; pin the directory descriptor on first lock instead.
            Err(blaze_sys::Errno::NoEnt) => {}
            Err(errno) => return Err(errno),
        }
        let locks = LockRuntime::new(LockRuntimeOpts {
            max_workers: MAX_LOCK_WORKERS,
            max_pending: MAX_LOCK_REAPER_PENDING,
            plant: LockPlant::None,
            alloc,
        });
        let retire = blaze_own::Arc::new_in(RealRetireBackend, alloc);
        Ok(Self { cpath, cpath_len, opened, alloc, locks, retire })
    }

    /// The root's path as the system calls take it.
    fn cpath(&self) -> Result<&core::ffi::CStr, LockFault> {
        let bytes = self.cpath.get(..self.cpath_len).ok_or(LockFault::RootPathInvalid)?;
        core::ffi::CStr::from_bytes_with_nul(bytes).map_err(|_| LockFault::RootPathInvalid)
    }

    fn require_opened(&self) -> Result<&OpenedRootDir, LockFault> {
        self.opened.get().ok_or(LockFault::RootNotOpened)
    }

    /// Returns the already-pinned root directory descriptor when the root existed at world open.
    #[cfg(any(target_os = "linux", target_os = "macos"))]
    pub(crate) fn opened_fd(&self) -> Option<blaze_sys::Fd> {
        self.opened.get().map(|opened| opened.fd.fd())
    }

    fn verify_unchanged_against(&self, expected: &OpenedRootDir) -> Result<(), LockFault> {
        let cstr = self.cpath()?;
        let cur = Self::open_root(cstr)
            .map_err(|e| lock_err_errno(LockStep::VerifyRootOpen, e))?;
        let (cur_dev, cur_ino) = fd_dev_ino(cur.fd()).map_err(|e| lock_err_errno(LockStep::VerifyRootStat, e))?;
        if cur_dev != expected.dev || cur_ino != expected.ino {
            return Err(LockFault::RootReplaced);
        }
        Ok(())
    }

    /// Returns the pinned [`OpenedRootDir`] (opening and pinning `self.cpath` once if it did not
    /// exist when the world was constructed) and verifies `self.cpath` still resolves to that
    /// exact directory inode `(dev, ino)`.
    fn opened_and_verified(&self) -> Result<&OpenedRootDir, LockFault> {
        if let Some(opened) = self.opened.get() {
            self.verify_unchanged_against(opened)?;
            return Ok(opened);
        }
        let cstr = self.cpath()?;
        let fd = Self::open_root(cstr)
            .map_err(|e| lock_err_errno(LockStep::OpenRoot, e))?;
        let (dev, ino) = fd_dev_ino(fd.fd()).map_err(|e| lock_err_errno(LockStep::StatRoot, e))?;
        // Another lock may have pinned it between the `get` and here: its pin stands, ours
        // (closed with the refused value) is compared with it.
        let _ = self.opened.set(OpenedRootDir { fd, dev, ino });
        let winner = self.opened.get().ok_or(LockFault::RootNotOpened)?;
        if winner.dev != dev || winner.ino != ino {
            return Err(LockFault::RootReplaced);
        }
        Ok(winner)
    }
}

/// Planted bugs for deterministic interleaving DSTs of [`LockRuntime`].
#[cfg(any(target_os = "linux", target_os = "macos"))]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum LockPlant {
    None,
    /// Control 1: on unlock worker-cap / spawn failure, drops the handle synchronously on the
    /// caller thread instead of retiring through the bounded reaper pool.
    SyncDropOnUnlockCap,
    /// Control 2: on caller-abandon race, skips unlocking the acquired handle before closing it.
    SkipAbandonUnlock,
}

/// Completion notification signal used by [`LockRuntime`] and [`LockBackend::wait_signal`]:
/// in production uses a lock-free [`crate::sync::Flag`] fast path paired with a lock-free
/// [`blaze_core::wait::Parker`]; in deterministic simulation lets the single-threaded scheduler
/// step queued workers without OS threads or `thread::sleep`.
#[cfg(any(target_os = "linux", target_os = "macos"))]
pub struct AttemptSignal {
    done: crate::sync::Flag,
    parker: blaze_core::wait::Parker,
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
impl AttemptSignal {
    pub fn new() -> Self {
        Self {
            done: crate::sync::Flag::new(),
            parker: blaze_core::wait::Parker::new(),
        }
    }

    fn notify(&self) {
        self.done.set();
        self.parker.unpark();
    }

    pub fn is_notified(&self) -> bool {
        self.done.is_set()
    }

    pub fn wait_timeout(&self, timeout: core::time::Duration) {
        use blaze_core::wait::Clock as _;
        if self.done.is_set() {
            return;
        }
        let clock = monotonic_clock();
        let deadline = blaze_core::wait::Deadline::after(clock.now(), timeout);
        match self.parker.park("bstd.rt.attempt_signal", Some(deadline), &clock) {
            Ok(blaze_core::wait::Waited::Ready(()) | blaze_core::wait::Waited::Deadline) => {}
            Err(error) => {
                crate::error::ignored(error, RtIgnore::AttemptSignalPark);
            }
        }
    }
}

/// Platform seam driven by [`LockRuntime`] in both production (`RealOpBackend`) and
/// 100% single-threaded deterministic discrete-event simulation (`SimLockBackend`).
#[cfg(any(target_os = "linux", target_os = "macos"))]
pub trait LockBackend<H: Send + 'static>: Send + Sync + 'static {
    fn open_and_try_lock(&self) -> Result<Option<H>, LockFault>;
    fn unlock_and_close(&self, handle: H) -> Result<(), LockFault>;
    fn spawn_worker<F: FnOnce() + Send + 'static>(&self, name: &str, f: F) -> Result<(), ()>;
    fn wait_signal(&self, signal: &AttemptSignal);

    /// Parks a standby reaper worker waiting for retired handles or surplus exit. Real OS backends
    /// block on `wake_seq` until it moves from `expected_seq` and return `true`; single-threaded
    /// DST backends record a parked worker and return `false` to yield back to the deterministic
    /// scheduler.
    fn park_reaper(&self, wake_seq: &core::sync::atomic::AtomicU64, expected_seq: u64) -> bool {
        park_on_wake_seq(wake_seq, expected_seq);
        true
    }

    /// Wakes one (`all == false`) or all (`all == true`) parked standby reaper workers.
    fn notify_reaper(&self, wake_seq: &core::sync::atomic::AtomicU64, _all: bool) {
        blaze_core::wait::wake_shared(wake_seq);
    }
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
struct RuntimeSlotGuard<'a, H: Send + 'static, B: LockBackend<H>> {
    rt: &'a LockRuntime<H>,
    backend: &'a B,
    held: bool,
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
impl<H: Send + 'static, B: LockBackend<H>> Drop for RuntimeSlotGuard<'_, H, B> {
    fn drop(&mut self) {
        if self.held {
            self.rt.release_slot(self.backend);
        }
    }
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
struct LockRuntimeInner<H: Send + 'static> {
    reaper: LockFreeReaper<H>,
    active_workers: core::sync::atomic::AtomicUsize,
    max_workers: usize,
    plant: LockPlant,
    /// What each attempt's shared slots and signals are made in (the runtime's maker's heap).
    alloc: blaze_own::SharedAlloc<'static>,
}

/// How a [`LockRuntime`] is made (rule 83): its bounds, its plant and the allocator its shared
/// state is made in, handed by its maker (a world's heap, or a test's root).
#[cfg(any(target_os = "linux", target_os = "macos"))]
#[derive(Clone, Copy, Debug)]
pub struct LockRuntimeOpts {
    /// The most lock, unlock and reaper workers at once (at least one).
    pub max_workers: usize,
    /// The most retired handles waiting for a reaper (at least one).
    pub max_pending: usize,
    pub plant: LockPlant,
    pub alloc: blaze_own::SharedAlloc<'static>,
}

/// Production off-thread advisory lock + pre-spawned standby reaper coordinator, generic over
/// handle `H` and [`LockBackend`] so deterministic interleaving DSTs execute the exact production
/// abandon handshake, `active_workers` cap, and lock-free standby worker pool.
#[cfg(any(target_os = "linux", target_os = "macos"))]
pub struct LockRuntime<H: Send + 'static> {
    inner: blaze_own::Arc<LockRuntimeInner<H>, blaze_own::SharedAlloc<'static>>,
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
impl<H: Send + 'static> Clone for LockRuntime<H> {
    fn clone(&self) -> Self {
        Self { inner: blaze_own::Share::share(&self.inner) }
    }
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
impl<H: Send + 'static> blaze_own::Share for LockRuntime<H> {}

#[cfg(any(target_os = "linux", target_os = "macos"))]
impl<H: Send + 'static> LockRuntime<H> {
    pub fn new(opts: LockRuntimeOpts) -> Self {
        let LockRuntimeOpts { max_workers, max_pending, plant, alloc } = opts;
        Self {
            inner: blaze_own::Arc::new_in(
                LockRuntimeInner {
                    reaper: LockFreeReaper::new(max_workers, max_pending, alloc),
                    active_workers: core::sync::atomic::AtomicUsize::new(0),
                    max_workers: max_workers.max(1),
                    plant,
                    alloc,
                },
                alloc,
            ),
        }
    }

    pub fn active_workers(&self) -> usize {
        self.inner.active_workers.load(core::sync::atomic::Ordering::Acquire)
    }

    pub fn reaper_active(&self) -> usize {
        self.inner.reaper.counts().active
    }

    pub fn reaper_idle(&self) -> usize {
        self.inner.reaper.counts().idle
    }

    pub fn reaper_spawning(&self) -> usize {
        self.inner.reaper.counts().spawning
    }

    pub fn reaper_pending(&self) -> usize {
        self.inner.reaper.counts().pending
    }

    pub fn reaper_reserved(&self) -> usize {
        self.inner.reaper.counts().reserved
    }

    /// Runs the standby lock-reaper loop for one already-started worker until it exits (or yields
    /// back to a single-threaded DST scheduler via [`LockBackend::park_reaper`]).
    pub fn run_standby_reaper_loop<B: LockBackend<H>>(&self, backend: &B) {
        use crate::procs::hermetic::StandbyWorkerStep;
        loop {
            let seq = self.inner.reaper.wake_seq().load(core::sync::atomic::Ordering::SeqCst);
            match self.inner.reaper.worker_poll() {
                StandbyWorkerStep::Work(retired) => {
                    match backend.unlock_and_close(retired) {
                        Ok(()) => {}
                        Err(fault) => {
                            crate::error::ignored(fault, RtIgnore::ReaperUnlock);
                        }
                    }
                    self.inner.reaper.worker_idle(false);
                }
                StandbyWorkerStep::Exit => break,
                StandbyWorkerStep::Wait => {
                    if !backend.park_reaper(self.inner.reaper.wake_seq(), seq) {
                        return;
                    }
                }
            }
        }
    }

    fn reserve_slot<B: LockBackend<H>>(
        &self,
        backend: &blaze_own::Arc<B, blaze_own::SharedAlloc<'static>>,
    ) -> Result<(), NativeLockErr> {
        let need_spawn = match self.inner.reaper.begin_reserve() {
            Ok(need) => need,
            Err(()) => return Err(lock_err_static(LockFault::ReaperBacklogFull)),
        };
        if need_spawn {
            let rt_w = blaze_own::Share::share(self);
            let backend_w = blaze_own::Share::share(backend);
            let spawned = backend.spawn_worker("bstd-lock-reaper", move || {
                rt_w.inner.reaper.on_worker_started();
                rt_w.run_standby_reaper_loop(&*backend_w);
            });
            if spawned.is_err() {
                self.inner.reaper.abort_spawn_failed();
                backend.notify_reaper(self.inner.reaper.wake_seq(), true);
                return Err(lock_err_static(LockFault::ReaperSpawnFailed));
            }
        }
        Ok(())
    }

    fn release_slot<B: LockBackend<H>>(&self, backend: &B) {
        if self.inner.reaper.release_reservation() {
            backend.notify_reaper(self.inner.reaper.wake_seq(), false);
        }
    }

    /// Retires an owned lock handle into the pre-spawned standby reaper pool: NEVER unlocks or
    /// closes `handle` synchronously on the caller thread and NEVER calls `spawn_worker`.
    pub fn retire_handle<B: LockBackend<H>>(
        &self,
        handle: H,
        backend: &blaze_own::Arc<B, blaze_own::SharedAlloc<'static>>,
    ) {
        self.inner.reaper.retire_reserved(handle);
        // Publishing a stalled head may make several following items ready at once.
        backend.notify_reaper(self.inner.reaper.wake_seq(), true);
    }

    pub fn lock_exclusive<B: LockBackend<H>>(
        &self,
        backend: &blaze_own::Arc<B, blaze_own::SharedAlloc<'static>>,
        is_stopped: &mut dyn FnMut() -> Option<crate::Stopped>,
        sleep_backoff: &mut dyn FnMut() -> Result<(), crate::Stopped>,
    ) -> Result<H, NativeLockErr> {
        use core::sync::atomic::Ordering;

        type LockMsg<H> = Result<Option<H>, LockFault>;

        self.reserve_slot(backend)?;
        let mut slot_guard = RuntimeSlotGuard { rt: self, backend: &**backend, held: true };
        loop {
            if let Some(stopped) = is_stopped() {
                return Err(NativeLockErr::Stopped(stopped));
            }
            let prev = self.inner.active_workers.fetch_add(1, Ordering::AcqRel);
            if prev >= self.inner.max_workers {
                self.inner.active_workers.fetch_sub(1, Ordering::AcqRel);
                return Err(lock_err_static(LockFault::LockWorkersFull));
            }
            // Single lock-free `AttemptCell<LockMsg<H>>` publishes `Done(res)` atomically in the
            // exact same CAS as the state transition — impossible for cancellation to block on
            // separate channel delivery after the worker marks completion.
            let attempt = blaze_own::Arc::new_in(AttemptCell::<LockMsg<H>>::new(), self.inner.alloc);
            let signal = blaze_own::Arc::new_in(AttemptSignal::new(), self.inner.alloc);
            let attempt_w = blaze_own::Share::share(&attempt);
            let signal_w = blaze_own::Share::share(&signal);
            let rt_w = blaze_own::Share::share(self);
            let backend_w = blaze_own::Share::share(backend);
            let plant = self.inner.plant;
            let spawned = backend.spawn_worker("bstd-lock-op", move || {
                let res: LockMsg<H> = backend_w.open_and_try_lock();
                if let Some(abandoned_res) = attempt_w.worker_finish(res, || {}) {
                    if let Ok(Some(h)) = abandoned_res {
                        if plant != LockPlant::SkipAbandonUnlock {
                            match backend_w.unlock_and_close(h) {
                                Ok(()) => {}
                                Err(fault) => {
                                    crate::error::ignored(fault, RtIgnore::ReaperUnlock);
                                }
                            }
                        } else {
                            drop(h);
                        }
                    }
                    rt_w.release_slot(&*backend_w);
                } else {
                    signal_w.notify();
                }
                rt_w.inner.active_workers.fetch_sub(1, Ordering::AcqRel);
            });
            if spawned.is_err() {
                self.inner.active_workers.fetch_sub(1, Ordering::AcqRel);
                return Err(lock_err_static(LockFault::LockSpawnFailed));
            }
            loop {
                backend.wait_signal(&signal);
                let stopped = is_stopped();
                match attempt.caller_poll(stopped.is_some()) {
                    AttemptPoll::Done(res) => {
                        if let Some(stopped) = stopped {
                            if let Ok(Some(h)) = res {
                                slot_guard.held = false;
                                self.retire_handle(h, backend);
                            }
                            return Err(NativeLockErr::Stopped(stopped));
                        }
                        match res {
                            Ok(Some(h)) => {
                                slot_guard.held = false;
                                return Ok(h);
                            }
                            Ok(None) => break, // Contended: backoff and retry.
                            Err(fault) => return Err(lock_err_static(fault)),
                        }
                    }
                    AttemptPoll::Abandoned => {
                        slot_guard.held = false;
                        if let Some(stopped) = stopped {
                            return Err(NativeLockErr::Stopped(stopped));
                        }
                    }
                    AttemptPoll::StillRunning => {
                        if let Some(stopped) = stopped {
                            return Err(NativeLockErr::Stopped(stopped));
                        }
                    }
                }
            }
            sleep_backoff().map_err(NativeLockErr::Stopped)?;
        }
    }

    pub fn unlock<B: LockBackend<H>>(
        &self,
        handle: H,
        backend: &blaze_own::Arc<B, blaze_own::SharedAlloc<'static>>,
        is_stopped: &mut dyn FnMut() -> Option<crate::Stopped>,
    ) -> Result<(), NativeLockErr> {
        use core::sync::atomic::Ordering;

        type UnlockMsg = Result<(), LockFault>;

        let prev = self.inner.active_workers.fetch_add(1, Ordering::AcqRel);
        if prev >= self.inner.max_workers {
            self.inner.active_workers.fetch_sub(1, Ordering::AcqRel);
            if self.inner.plant == LockPlant::SyncDropOnUnlockCap {
                drop(handle);
                self.release_slot(&**backend);
            } else {
                self.retire_handle(handle, backend);
            }
            return Err(lock_err_static(LockFault::UnlockWorkersFull));
        }
        let result_slot = blaze_own::Arc::new_in(AtomicSlot::<UnlockMsg>::empty(), self.inner.alloc);
        let signal = blaze_own::Arc::new_in(AttemptSignal::new(), self.inner.alloc);
        let fd_slot = blaze_own::Arc::new_in(AtomicSlot::full(handle), self.inner.alloc);
        let result_w = blaze_own::Share::share(&result_slot);
        let signal_w = blaze_own::Share::share(&signal);
        let worker_slot = blaze_own::Share::share(&fd_slot);
        let rt_w = blaze_own::Share::share(self);
        let backend_w = blaze_own::Share::share(backend);
        let spawned = backend.spawn_worker("bstd-unlock-op", move || {
            let owned = worker_slot.take();
            let res = match owned {
                Some(h) => backend_w.unlock_and_close(h),
                None => Ok(()),
            };
            rt_w.release_slot(&*backend_w);
            rt_w.inner.active_workers.fetch_sub(1, Ordering::AcqRel);
            result_w.put(res);
            signal_w.notify();
        });
        if spawned.is_err() {
            self.inner.active_workers.fetch_sub(1, Ordering::AcqRel);
            let recovered = fd_slot.take();
            if let Some(h) = recovered {
                if self.inner.plant == LockPlant::SyncDropOnUnlockCap {
                    drop(h);
                    self.release_slot(&**backend);
                } else {
                    self.retire_handle(h, backend);
                }
            } else {
                self.release_slot(&**backend);
            }
            return Err(lock_err_static(LockFault::UnlockSpawnFailed));
        }
        loop {
            backend.wait_signal(&signal);
            if let Some(res) = result_slot.take() {
                return res.map_err(lock_err_static);
            }
            if let Some(stopped) = is_stopped() {
                return Err(NativeLockErr::Stopped(stopped));
            }
        }
    }
}

/// Exclusive advisory file lock acquired off the driver's polling thread on native Unix hosts so
/// stalled FUSE/NFS `openat2`/`flock` calls never freeze driver polling, always honor
/// `Cx::cancelled()` and `Cx::deadline()`, and NEVER close/drop a lock fd synchronously on the
/// caller thread even under worker-cap overflow or `thread::spawn` failure.
#[cfg(any(target_os = "linux", target_os = "macos"))]
struct LockedFd {
    fd: AtomicSlot<blaze_sys::posix::io::OwnedFd>,
    in_flight: blaze_own::Arc<core::sync::atomic::AtomicUsize, blaze_own::SharedAlloc<'static>>,
    /// The root directory the lock was taken beneath: its runtime retires the handle on drop.
    root_dir: blaze_own::Arc<NativeRootDir, blaze_own::SharedAlloc<'static>>,
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
impl Drop for LockedFd {
    fn drop(&mut self) {
        let fd = self.fd.take();
        if let Some(fd) = fd {
            self.root_dir.locks.retire_handle(fd, &self.root_dir.retire);
        }
    }
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
pub(crate) struct NativeLock {
    fd: Option<blaze_own::Arc<LockedFd, blaze_own::SharedAlloc<'static>>>,
    root_dir: blaze_own::Arc<NativeRootDir, blaze_own::SharedAlloc<'static>>,
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
const MAX_LOCK_WORKERS: usize = 64;
#[cfg(any(target_os = "linux", target_os = "macos"))]
const MAX_LOCK_REAPER_PENDING: usize = 64;

#[cfg(any(target_os = "linux", target_os = "macos"))]
struct RealRetireBackend;

#[cfg(any(target_os = "linux", target_os = "macos"))]
impl LockBackend<blaze_sys::posix::io::OwnedFd> for RealRetireBackend {
    fn open_and_try_lock(&self) -> Result<Option<blaze_sys::posix::io::OwnedFd>, LockFault> {
        Ok(None)
    }

    fn unlock_and_close(&self, fd: blaze_sys::posix::io::OwnedFd) -> Result<(), LockFault> {
        let res = retry_intr(|| blaze_sys::posix::io::flock(fd.fd(), blaze_sys::posix::io::LockOp::UNLOCK))
            .map_err(|e| lock_err_errno(LockStep::Unlock, e));
        drop(fd);
        res
    }

    fn spawn_worker<F: FnOnce() + Send + 'static>(&self, name: &str, f: F) -> Result<(), ()> {
        self::std::thread::Builder::new()
            .name(self::std::string::String::from(name))
            .spawn(f)
            .map(|_| ())
            .map_err(|_| ())
    }

    fn wait_signal(&self, signal: &AttemptSignal) {
        signal.wait_timeout(core::time::Duration::from_millis(10));
    }
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
impl Drop for NativeLock {
    fn drop(&mut self) {
        let _ = self.fd.take();
    }
}

/// Error returned by [`lock_exclusive_off_thread`] / [`unlock_off_thread`] and the locked I/O.
#[cfg(any(target_os = "linux", target_os = "macos"))]
#[derive(Debug)]
pub enum NativeLockErr {
    Stopped(crate::Stopped),
    Driver(LockIoError),
}

/// The system call of a native lock or locked I/O step (C4: what failed, named, no text made).
#[cfg(any(target_os = "linux", target_os = "macos"))]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LockStep {
    /// Re-opening the world's root path to check it is still the pinned directory.
    VerifyRootOpen,
    /// `fstat` of that re-opened root.
    VerifyRootStat,
    /// Opening the world's root directory to pin it, on the first lock.
    OpenRoot,
    /// `fstat` of the root being pinned.
    StatRoot,
    /// `mkdirat` of a directory on a lock's path.
    MakeParent,
    /// Opening a directory on a lock's (or a publish's) path.
    OpenParent,
    /// Opening (creating) the lock file itself.
    OpenLockFile,
    /// `flock(LOCK_UN)`.
    Unlock,
    /// `flock(LOCK_EX | LOCK_NB)`.
    LockExclusive,
    /// Opening a directory on a locked read's path.
    OpenReadParent,
    /// Opening the file a locked read reads.
    OpenReadFile,
    /// `fstat` of the file a locked read reads.
    StatRead,
    /// `pread` of a locked read.
    ReadAt,
    /// The file sync of a locked publish (`fsync`, `F_FULLFSYNC` on macOS).
    SyncFile,
    /// The parent directory's sync of a locked publish.
    SyncDir,
    /// Creating a locked publish's temporary file.
    OpenTemp,
    /// Removing a locked publish's temporary file after a failure.
    UnlinkTemp,
    /// `write` of a locked publish's temporary file.
    WriteTemp,
    /// `renameat` of the temporary file over the published name.
    Rename,
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
impl LockStep {
    /// The call and what it was for, as the error says it.
    fn said(self) -> &'static str {
        let linux = cfg!(target_os = "linux");
        match self {
            LockStep::VerifyRootOpen => "openat (verify native root unchanged)",
            LockStep::VerifyRootStat => "fstat (verify native root unchanged)",
            LockStep::OpenRoot => "openat (open native root dir)",
            LockStep::StatRoot => "fstat (open native root dir)",
            LockStep::MakeParent => "mkdirat (lock parent)",
            LockStep::OpenParent if linux => "openat2 (lock parent)",
            LockStep::OpenParent => "openat (lock parent)",
            LockStep::OpenLockFile if linux => "openat2 (lock file)",
            LockStep::OpenLockFile => "openat (lock file)",
            LockStep::Unlock => "flock (unlock)",
            LockStep::LockExclusive => "flock (exclusive)",
            LockStep::OpenReadParent if linux => "openat2 (read parent)",
            LockStep::OpenReadParent => "openat (read parent)",
            LockStep::OpenReadFile if linux => "openat2 (locked read)",
            LockStep::OpenReadFile => "openat (locked read)",
            LockStep::StatRead => "fstat (locked read)",
            LockStep::ReadAt => "pread (locked read)",
            LockStep::SyncFile if linux => "fsync (locked publish)",
            LockStep::SyncFile => "F_FULLFSYNC (locked publish)",
            LockStep::SyncDir if linux => "fsync dir (locked publish)",
            LockStep::SyncDir => "F_FULLFSYNC dir (locked publish)",
            LockStep::OpenTemp if linux => "openat2 (locked publish temp)",
            LockStep::OpenTemp => "openat (locked publish temp)",
            LockStep::UnlinkTemp => "unlinkat (locked publish temp)",
            LockStep::WriteTemp => "write (locked publish)",
            LockStep::Rename => "renameat (locked publish)",
        }
    }
}

/// Which locked operation an error is of.
#[cfg(any(target_os = "linux", target_os = "macos"))]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LockedOp {
    Lock,
    Read,
    Publish,
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
impl LockedOp {
    fn said(self) -> &'static str {
        match self {
            LockedOp::Lock => "lock",
            LockedOp::Read => "locked read",
            LockedOp::Publish => "locked publish",
        }
    }
}

/// Why a native lock, unlock, locked read or locked publish failed, without allocating (C4).
#[cfg(any(target_os = "linux", target_os = "macos"))]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LockFault {
    /// A system call refused, with its errno.
    Os { step: LockStep, errno: blaze_sys::Errno },
    /// A locked read or publish ran before any lock pinned the world's root directory.
    RootNotOpened,
    /// The world's root path holds a NUL or is longer than [`ROOT_PATH_MAX`].
    RootPathInvalid,
    /// The world's root path now names another directory than the one pinned: a lock there
    /// would not exclude a holder of the pinned one.
    RootReplaced,
    /// A path component is empty, `.`, `..`, or holds a NUL or `/`.
    BadComponent,
    /// A path component is longer than `NAME_MAX` (255 bytes).
    ComponentTooLong,
    /// The operation's path has no last component.
    EmptyPath(LockedOp),
    /// The caller stopped (cancelled or past its deadline) while the operation ran.
    Cancelled(LockedOp),
    /// The caller stopped after a publish's bytes were written, before its rename.
    CancelledBeforeRename,
    /// The lock-handle reaper's backlog is full.
    ReaperBacklogFull,
    /// The lock-handle reaper's worker thread could not be started.
    ReaperSpawnFailed,
    /// Every lock worker is busy (a stalled filesystem's backlog).
    LockWorkersFull,
    /// The lock worker thread could not be started.
    LockSpawnFailed,
    /// Every lock worker is busy at an unlock; the handle was retired off-thread.
    UnlockWorkersFull,
    /// The unlock worker thread could not be started; the handle was retired off-thread.
    UnlockSpawnFailed,
    /// Locked I/O on a lock already released.
    AlreadyUnlocked,
    /// Every locked-I/O worker is busy (a stalled filesystem's backlog).
    LockedIoWorkersFull,
    /// The locked-I/O worker thread could not be started.
    LockedIoSpawnFailed,
    /// An unlock while a stopped locked-I/O worker is still in the kernel: the release waits for it.
    InFlightAfterStop,
    /// A lock attempt over a backend that holds no root directory.
    MissingRootDir,
    /// A locked read's file is longer than this machine's `usize`.
    ReadTooLong,
    /// Sixty-four temporary names were taken.
    TempNamesTaken,
    /// A write of a publish's temporary file wrote nothing.
    ZeroByteWrite,
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
impl core::fmt::Display for LockFault {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            LockFault::Os { step, errno } => write!(f, "{} failed (errno {})", step.said(), errno.raw()),
            LockFault::RootNotOpened => f.write_str("native root directory has not been opened"),
            LockFault::RootPathInvalid => f.write_str("invalid native root path"),
            LockFault::RootReplaced => {
                f.write_str("native world root directory was replaced since opening; refusing split-brain lock")
            }
            LockFault::BadComponent => f.write_str("invalid lock path component"),
            LockFault::ComponentTooLong => f.write_str("lock path component longer than 255 bytes"),
            LockFault::EmptyPath(op) => write!(f, "empty {} path", op.said()),
            LockFault::Cancelled(op) => write!(f, "{} cancelled", op.said()),
            LockFault::CancelledBeforeRename => f.write_str("locked publish cancelled before rename"),
            LockFault::ReaperBacklogFull => f.write_str("file-lock reaper backlog full"),
            LockFault::ReaperSpawnFailed => f.write_str("file-lock reaper worker spawn failed"),
            LockFault::LockWorkersFull => f.write_str("file-lock worker cap reached (stalled filesystem backlog full)"),
            LockFault::LockSpawnFailed => f.write_str("failed to spawn off-thread file-lock worker"),
            LockFault::UnlockWorkersFull => f.write_str("file-unlock worker cap reached (retired off-thread)"),
            LockFault::UnlockSpawnFailed => {
                f.write_str("failed to spawn off-thread file-unlock worker (retired off-thread)")
            }
            LockFault::AlreadyUnlocked => f.write_str("cannot perform locked I/O on an already-unlocked FileLock"),
            LockFault::LockedIoWorkersFull => {
                f.write_str("locked-I/O worker cap reached (stalled filesystem backlog full)")
            }
            LockFault::LockedIoSpawnFailed => f.write_str("locked-I/O worker spawn failed"),
            LockFault::InFlightAfterStop => f.write_str(
                "locked I/O worker still in flight after stop; lock release deferred until worker exits",
            ),
            LockFault::MissingRootDir => f.write_str("missing native root dir"),
            LockFault::ReadTooLong => f.write_str("locked read length overflow"),
            LockFault::TempNamesTaken => f.write_str("failed to allocate unique temp file for locked publish"),
            LockFault::ZeroByteWrite => f.write_str("zero-byte write during locked publish"),
        }
    }
}

/// A [`LockFault`], and the fault of the temporary file's cleanup that followed it, if that
/// failed too (a locked publish).
#[cfg(any(target_os = "linux", target_os = "macos"))]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LockIoError {
    pub fault: LockFault,
    pub cleanup: Option<LockFault>,
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
impl From<LockFault> for LockIoError {
    fn from(fault: LockFault) -> LockIoError {
        LockIoError { fault, cleanup: None }
    }
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
impl core::fmt::Display for LockIoError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self.cleanup {
            None => write!(f, "{}", self.fault),
            Some(cleanup) => write!(f, "{}; temp-file cleanup also failed: {cleanup}", self.fault),
        }
    }
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
fn lock_err_static(fault: LockFault) -> NativeLockErr {
    NativeLockErr::Driver(LockIoError::from(fault))
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
fn lock_err_errno(step: LockStep, errno: blaze_sys::Errno) -> LockFault {
    LockFault::Os { step, errno }
}

/// The longest path component a lock, read or publish opens: the systems' `NAME_MAX` (255) and
/// its NUL.
#[cfg(any(target_os = "linux", target_os = "macos"))]
const COMPONENT_MAX: usize = 256;

#[cfg(any(target_os = "linux", target_os = "macos"))]
fn with_component_cstr<R>(
    part: &str,
    f: impl FnOnce(blaze_sys::Path<'_>) -> Result<R, LockFault>,
) -> Result<R, LockFault> {
    let bytes = part.as_bytes();
    if bytes.is_empty() || bytes == b"." || bytes == b".." || bytes.contains(&0) || bytes.contains(&b'/') {
        return Err(LockFault::BadComponent);
    }
    // A component past `NAME_MAX` no system opens (`ENAMETOOLONG`): refused here, never copied
    // to the heap.
    if bytes.len() >= COMPONENT_MAX {
        return Err(LockFault::ComponentTooLong);
    }
    let mut stack = [0u8; COMPONENT_MAX];
    let Some(dst) = stack.get_mut(..bytes.len()) else {
        return Err(LockFault::ComponentTooLong);
    };
    dst.copy_from_slice(bytes);
    let cstr = core::ffi::CStr::from_bytes_with_nul(stack.get(..=bytes.len()).ok_or(LockFault::ComponentTooLong)?)
        .map_err(|_| LockFault::BadComponent)?;
    f(blaze_sys::Path::new(cstr))
}

#[cfg(target_os = "linux")]
fn open_dir_beneath_no_symlink(
    parent: blaze_sys::Fd,
    part: &str,
) -> Result<blaze_sys::posix::io::OwnedFd, LockFault> {
    use blaze_sys::linux::{OpenFlags, OpenHow, Resolve, mkdirat, openat2};
    let resolve = Resolve::BENEATH.with(Resolve::NO_SYMLINKS).with(Resolve::NO_MAGICLINKS);
    let how = OpenHow::new(OpenFlags::DIRECTORY | OpenFlags::CLOSE_ON_EXEC, 0, resolve);
    with_component_cstr(part, |cpath| match retry_intr(|| openat2(parent, cpath, &how)) {
        Ok(fd) => Ok(fd),
        Err(blaze_sys::Errno::NoEnt) => {
            match retry_intr(|| mkdirat(parent, cpath, 0o755)) {
                Ok(()) | Err(blaze_sys::Errno::Exist) => {}
                Err(errno) => return Err(lock_err_errno(LockStep::MakeParent, errno)),
            }
            retry_intr(|| openat2(parent, cpath, &how)).map_err(|e| lock_err_errno(LockStep::OpenParent, e))
        }
        Err(errno) => Err(lock_err_errno(LockStep::OpenParent,errno)),
    })
}

/// Darwin rejects O_NOFOLLOW | O_NOFOLLOW_ANY with EINVAL. O_NOFOLLOW_ANY
/// alone rejects symlinks in every component, including the final one.
#[cfg(target_os = "macos")]
fn locked_open_flags() -> blaze_sys::posix::io::OpenFlags {
    use blaze_sys::posix::io::OpenFlags;
    OpenFlags::NO_FOLLOW_ANY | OpenFlags::CLOSE_ON_EXEC
}

#[cfg(target_os = "macos")]
fn open_dir_beneath_no_symlink(
    parent: blaze_sys::Fd,
    part: &str,
) -> Result<blaze_sys::posix::io::OwnedFd, LockFault> {
    use blaze_sys::posix::io::{OpenFlags, mkdirat, openat};
    let flags = locked_open_flags() | OpenFlags::DIRECTORY;
    with_component_cstr(part, |cpath| match retry_intr(|| openat(parent, cpath, flags, 0)) {
        Ok(fd) => Ok(fd),
        Err(blaze_sys::Errno::NoEnt) => {
            match retry_intr(|| mkdirat(parent, cpath, 0o755)) {
                Ok(()) | Err(blaze_sys::Errno::Exist) => {}
                Err(errno) => return Err(lock_err_errno(LockStep::MakeParent, errno)),
            }
            retry_intr(|| openat(parent, cpath, flags, 0)).map_err(|e| lock_err_errno(LockStep::OpenParent, e))
        }
        Err(errno) => Err(lock_err_errno(LockStep::OpenParent,errno)),
    })
}

#[cfg(target_os = "linux")]
fn open_leaf_beneath_no_symlink(
    parent: blaze_sys::Fd,
    leaf: &str,
) -> Result<blaze_sys::posix::io::OwnedFd, LockFault> {
    use blaze_sys::linux::{OpenFlags, OpenHow, Resolve, openat2};
    let flags = OpenFlags::READ_WRITE | OpenFlags::CREATE | OpenFlags::CLOSE_ON_EXEC | OpenFlags::NONBLOCK;
    let resolve = Resolve::BENEATH.with(Resolve::NO_SYMLINKS).with(Resolve::NO_MAGICLINKS);
    let how = OpenHow::new(flags, 0o600, resolve);
    with_component_cstr(leaf, |cpath| {
        retry_intr(|| openat2(parent, cpath, &how)).map_err(|e| lock_err_errno(LockStep::OpenLockFile, e))
    })
}

#[cfg(target_os = "macos")]
fn open_leaf_beneath_no_symlink(
    parent: blaze_sys::Fd,
    leaf: &str,
) -> Result<blaze_sys::posix::io::OwnedFd, LockFault> {
    use blaze_sys::posix::io::{OpenFlags, openat};
    let flags = locked_open_flags() | OpenFlags::READ_WRITE | OpenFlags::CREATE | OpenFlags::NONBLOCK;
    with_component_cstr(leaf, |cpath| {
        retry_intr(|| openat(parent, cpath, flags, 0o600)).map_err(|e| lock_err_errno(LockStep::OpenLockFile, e))
    })
}

/// Opens `rel` strictly beneath the already-opened `root_dir` without traversing any symbolic link
/// in any intermediate directory or at the final leaf, verifies `root_dir` still matches the
/// driver's root directory inode both before and after acquiring a non-blocking exclusive `flock`,
/// and returns `Ok(None)` on contention (`EAGAIN`/`EWOULDBLOCK`).
#[cfg(any(target_os = "linux", target_os = "macos"))]
fn open_and_try_lock_beneath(
    root_dir: &NativeRootDir,
    rel: &str,
) -> Result<Option<blaze_sys::posix::io::OwnedFd>, LockFault> {
    let opened = root_dir.opened_and_verified()?;
    let root_fd = opened.fd.fd();
    let mut parts = rel.split('/').peekable();
    let mut owned_dir: Option<blaze_sys::posix::io::OwnedFd> = None;
    let mut leaf: Option<&str> = None;
    while let Some(part) = parts.next() {
        if parts.peek().is_none() {
            leaf = Some(part);
            break;
        }
        let cur = owned_dir.as_ref().map_or(root_fd, |d| d.fd());
        let next = open_dir_beneath_no_symlink(cur, part)?;
        owned_dir = Some(next);
    }
    let Some(leaf_name) = leaf else {
        return Err(LockFault::EmptyPath(LockedOp::Lock));
    };
    let cur = owned_dir.as_ref().map_or(root_fd, |d| d.fd());
    let fd = open_leaf_beneath_no_symlink(cur, leaf_name)?;
    use blaze_sys::posix::io::{LockOp, flock};
    match retry_intr(|| flock(fd.fd(), LockOp::EXCLUSIVE | LockOp::NONBLOCK)) {
        Ok(()) => {
            if let Err(err) = root_dir.verify_unchanged_against(opened) {
                let _ = retry_intr(|| flock(fd.fd(), LockOp::UNLOCK));
                drop(fd);
                return Err(err);
            }
            Ok(Some(fd))
        }
        Err(blaze_sys::Errno::Again) => {
            drop(fd);
            Ok(None)
        }
        Err(errno) => {
            drop(fd);
            Err(lock_err_errno(LockStep::LockExclusive, errno))
        }
    }
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
struct RealOpBackend {
    root_dir: Option<blaze_own::Arc<NativeRootDir, blaze_own::SharedAlloc<'static>>>,
    rel: blaze_own::String<blaze_own::SharedAlloc<'static>>,
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
impl LockBackend<blaze_sys::posix::io::OwnedFd> for RealOpBackend {
    fn open_and_try_lock(&self) -> Result<Option<blaze_sys::posix::io::OwnedFd>, LockFault> {
        let Some(root_dir) = &self.root_dir else {
            return Err(LockFault::MissingRootDir);
        };
        open_and_try_lock_beneath(root_dir, self.rel.as_str())
    }

    fn unlock_and_close(&self, fd: blaze_sys::posix::io::OwnedFd) -> Result<(), LockFault> {
        let res = retry_intr(|| blaze_sys::posix::io::flock(fd.fd(), blaze_sys::posix::io::LockOp::UNLOCK))
            .map_err(|e| lock_err_errno(LockStep::Unlock, e));
        drop(fd);
        res
    }

    fn spawn_worker<F: FnOnce() + Send + 'static>(&self, name: &str, f: F) -> Result<(), ()> {
        self::std::thread::Builder::new()
            .name(self::std::string::String::from(name))
            .spawn(f)
            .map(|_| ())
            .map_err(|_| ())
    }

    fn wait_signal(&self, signal: &AttemptSignal) {
        signal.wait_timeout(core::time::Duration::from_millis(10));
    }
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
pub(crate) fn lock_exclusive_off_thread(
    cx: &crate::cx::Cx,
    root_dir: blaze_own::Arc<NativeRootDir, blaze_own::SharedAlloc<'static>>,
    rel: &str,
) -> Result<NativeLock, NativeLockErr> {
    // The world's heap (D120), as every shared value of this lock: an abandoned worker may hold
    // it past this call.
    let alloc = root_dir.alloc;
    let backend = blaze_own::Arc::new_in(
        RealOpBackend {
            root_dir: Some(blaze_own::Share::share(&root_dir)),
            rel: blaze_own::String::from_str_in(rel, alloc),
        },
        alloc,
    );
    let backoff = core::time::Duration::from_millis(2);
    let mut is_stopped = || cx.stopped_by(cx.io().now()).err();
    let mut sleep_backoff = || {
        cx.io()
            .call(cx, |tag| blaze_core::Effect::Timer { after: backoff, tag })
            .map(|_| ())
    };
    let fd = root_dir.locks.lock_exclusive(&backend, &mut is_stopped, &mut sleep_backoff)?;
    let locked = blaze_own::Arc::new_in(
        LockedFd {
            fd: AtomicSlot::full(fd),
            in_flight: blaze_own::Arc::new_in(core::sync::atomic::AtomicUsize::new(0), alloc),
            root_dir: blaze_own::Share::share(&root_dir),
        },
        alloc,
    );
    Ok(NativeLock { fd: Some(locked), root_dir })
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
pub(crate) fn unlock_off_thread(cx: &crate::cx::Cx, lock: &mut NativeLock) -> Result<(), NativeLockErr> {
    use core::sync::atomic::Ordering;
    let Some(locked) = lock.fd.take() else {
        return Ok(());
    };
    // If an abandoned locked-I/O worker is still blocked in the kernel after a deadline/cancel,
    // keep the flock held until that worker drops its `Arc<LockedFd>` (whose `Drop` retires the
    // fd through its root directory's runtime) rather than unlocking while a publish may still be live.
    if locked.in_flight.load(Ordering::Acquire) > 0 {
        drop(locked);
        return Err(lock_err_static(LockFault::InFlightAfterStop));
    }
    let fd = locked.fd.take();
    let Some(fd) = fd else {
        return Ok(());
    };
    let alloc = lock.root_dir.alloc;
    let backend = blaze_own::Arc::new_in(RealOpBackend { root_dir: None, rel: blaze_own::String::new_in(alloc) }, alloc);
    let mut is_stopped = || cx.stopped_by(cx.io().now()).err();
    lock.root_dir.locks.unlock(fd, &backend, &mut is_stopped)
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
pub(crate) enum NativeBoundedRead<'a> {
    Absent,
    Oversized,
    Grew,
    Whole(blaze_own::Vec<u8, blaze_own::Alloc<'a>>),
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
enum SharedBoundedRead {
    Absent,
    Oversized,
    Grew,
    Whole(blaze_own::Vec<u8, blaze_own::SharedAlloc<'static>>),
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
fn fd_len_u64(fd: blaze_sys::Fd) -> Result<u64, blaze_sys::Errno> {
    let st = retry_intr(|| blaze_sys::posix::proc::stat_fd(fd))?;
    u64::try_from(st.st_size).map_err(|_| blaze_sys::Errno::Overflow)
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
fn combine_io_and_cleanup(primary: LockFault, cleanup: Result<(), LockFault>) -> LockIoError {
    LockIoError { fault: primary, cleanup: cleanup.err() }
}

#[cfg(target_os = "linux")]
fn open_existing_dir_beneath_no_symlink(
    parent: blaze_sys::Fd,
    part: &str,
) -> Result<Option<blaze_sys::posix::io::OwnedFd>, LockFault> {
    use blaze_sys::linux::{OpenFlags, OpenHow, Resolve, openat2};
    let flags = OpenFlags::DIRECTORY | OpenFlags::CLOSE_ON_EXEC;
    let resolve = Resolve::BENEATH.with(Resolve::NO_SYMLINKS).with(Resolve::NO_MAGICLINKS);
    let how = OpenHow::new(flags, 0, resolve);
    with_component_cstr(part, |cpath| match retry_intr(|| openat2(parent, cpath, &how)) {
        Ok(fd) => Ok(Some(fd)),
        Err(blaze_sys::Errno::NoEnt) => Ok(None),
        Err(errno) => Err(lock_err_errno(LockStep::OpenReadParent, errno)),
    })
}

#[cfg(target_os = "macos")]
fn open_existing_dir_beneath_no_symlink(
    parent: blaze_sys::Fd,
    part: &str,
) -> Result<Option<blaze_sys::posix::io::OwnedFd>, LockFault> {
    use blaze_sys::posix::io::{OpenFlags, openat};
    let flags = locked_open_flags() | OpenFlags::DIRECTORY;
    with_component_cstr(part, |cpath| match retry_intr(|| openat(parent, cpath, flags, 0)) {
        Ok(fd) => Ok(Some(fd)),
        Err(blaze_sys::Errno::NoEnt) => Ok(None),
        Err(errno) => Err(lock_err_errno(LockStep::OpenReadParent, errno)),
    })
}

#[cfg(target_os = "linux")]
fn open_existing_file_beneath_no_symlink(
    parent: blaze_sys::Fd,
    leaf: &str,
) -> Result<Option<blaze_sys::posix::io::OwnedFd>, LockFault> {
    use blaze_sys::linux::{OpenFlags, OpenHow, Resolve, openat2};
    let flags = OpenFlags::READ | OpenFlags::CLOSE_ON_EXEC | OpenFlags::NONBLOCK;
    let resolve = Resolve::BENEATH.with(Resolve::NO_SYMLINKS).with(Resolve::NO_MAGICLINKS);
    let how = OpenHow::new(flags, 0, resolve);
    with_component_cstr(leaf, |cpath| match retry_intr(|| openat2(parent, cpath, &how)) {
        Ok(fd) => Ok(Some(fd)),
        Err(blaze_sys::Errno::NoEnt) => Ok(None),
        Err(errno) => Err(lock_err_errno(LockStep::OpenReadFile, errno)),
    })
}

#[cfg(target_os = "macos")]
fn open_existing_file_beneath_no_symlink(
    parent: blaze_sys::Fd,
    leaf: &str,
) -> Result<Option<blaze_sys::posix::io::OwnedFd>, LockFault> {
    use blaze_sys::posix::io::{OpenFlags, openat};
    let flags = locked_open_flags() | OpenFlags::READ | OpenFlags::NONBLOCK;
    with_component_cstr(leaf, |cpath| match retry_intr(|| openat(parent, cpath, flags, 0)) {
        Ok(fd) => Ok(Some(fd)),
        Err(blaze_sys::Errno::NoEnt) => Ok(None),
        Err(errno) => Err(lock_err_errno(LockStep::OpenReadFile, errno)),
    })
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
fn create_exclusive_file_beneath_no_symlink(
    parent: blaze_sys::Fd,
    leaf: &str,
) -> Result<Option<blaze_sys::posix::io::OwnedFd>, LockFault> {
    with_component_cstr(leaf, |path| {
        #[cfg(target_os = "linux")]
        let opened = {
            use blaze_sys::linux::{OpenFlags, OpenHow, Resolve, openat2};
            let flags = OpenFlags::WRITE | OpenFlags::CREATE | OpenFlags::EXCLUSIVE | OpenFlags::CLOSE_ON_EXEC;
            let resolve = Resolve::BENEATH.with(Resolve::NO_SYMLINKS).with(Resolve::NO_MAGICLINKS);
            let how = OpenHow::new(flags, 0o600, resolve);
            retry_intr(|| openat2(parent, path, &how))
        };
        #[cfg(target_os = "macos")]
        let opened = {
            use blaze_sys::posix::io::{OpenFlags, openat};
            let flags = locked_open_flags() | OpenFlags::WRITE | OpenFlags::CREATE | OpenFlags::EXCLUSIVE;
            retry_intr(|| openat(parent, path, flags, 0o600))
        };
        match opened {
            Ok(fd) => Ok(Some(fd)),
            // A single leaf beneath an open parent can only encounter a
            // symlink at the candidate itself. Leave that name untouched.
            Err(blaze_sys::Errno::Exist | blaze_sys::Errno::Loop) => Ok(None),
            Err(errno) => Err(lock_err_errno(LockStep::OpenTemp, errno)),
        }
    })
}

/// Planted bug for deterministic interleaving tests of [`LockedIoHandshake`].
#[cfg(any(target_os = "linux", target_os = "macos"))]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum LockedIoPlant {
    None,
    /// Control: publishes `Some(res)` before decrementing `in_flight`, letting a fast caller call
    /// `FileLock::unlock` while `in_flight > 0` and spuriously deferring lock release.
    PublishBeforeDecrement,
}

/// Completion/counter handshake shared between [`run_locked_io_off_thread`] and its deterministic
/// interleaving test: guarantees `in_flight` and `active_workers` are decremented and any held
/// lock reference is released BEFORE publishing `Some(res)` to the caller.
#[cfg(any(target_os = "linux", target_os = "macos"))]
pub struct LockedIoHandshake<R: Send + 'static> {
    in_flight: blaze_own::Arc<core::sync::atomic::AtomicUsize, blaze_own::SharedAlloc<'static>>,
    active_workers: &'static core::sync::atomic::AtomicUsize,
    slot: blaze_own::Arc<AtomicSlot<R>, blaze_own::SharedAlloc<'static>>,
    signal: blaze_own::Arc<AttemptSignal, blaze_own::SharedAlloc<'static>>,
    plant: LockedIoPlant,
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
impl<R: Send + 'static> LockedIoHandshake<R> {
    pub fn empty_slot(
        alloc: blaze_own::SharedAlloc<'static>,
    ) -> blaze_own::Arc<AtomicSlot<R>, blaze_own::SharedAlloc<'static>> {
        blaze_own::Arc::new_in(AtomicSlot::empty(), alloc)
    }

    pub fn new(
        in_flight: blaze_own::Arc<core::sync::atomic::AtomicUsize, blaze_own::SharedAlloc<'static>>,
        active_workers: &'static core::sync::atomic::AtomicUsize,
        slot: blaze_own::Arc<AtomicSlot<R>, blaze_own::SharedAlloc<'static>>,
        signal: blaze_own::Arc<AttemptSignal, blaze_own::SharedAlloc<'static>>,
        plant: LockedIoPlant,
    ) -> Self {
        Self { in_flight, active_workers, slot, signal, plant }
    }

    /// Runs the completion handshake: under [`LockedIoPlant::None`], decrements `in_flight` and
    /// `active_workers` BEFORE storing `Some(res)` and waking `signal` (and invokes `between` right
    /// after publishing, before any deferred teardown, so a deterministic test can model a fast
    /// caller racing `unlock` against worker teardown).
    pub fn complete_with_hook<F: FnOnce()>(&self, res: R, between: F) {
        use core::sync::atomic::Ordering;
        match self.plant {
            LockedIoPlant::None => {
                self.in_flight.fetch_sub(1, Ordering::AcqRel);
                self.active_workers.fetch_sub(1, Ordering::AcqRel);
                self.slot.put(res);
                self.signal.notify();
                between();
            }
            LockedIoPlant::PublishBeforeDecrement => {
                self.slot.put(res);
                self.signal.notify();
                between();
                self.in_flight.fetch_sub(1, Ordering::AcqRel);
                self.active_workers.fetch_sub(1, Ordering::AcqRel);
            }
        }
    }
}

/// A locked operation must keep its lock alive until completion. A standalone
/// publish only needs the pinned root and the same bounded worker pool.
#[cfg(any(target_os = "linux", target_os = "macos"))]
#[derive(Clone, Copy)]
pub(crate) enum IoRoot<'a> {
    Locked(&'a NativeLock),
    Pinned(&'a blaze_own::Arc<NativeRootDir, blaze_own::SharedAlloc<'static>>),
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
impl<'a> IoRoot<'a> {
    fn directory(self) -> &'a blaze_own::Arc<NativeRootDir, blaze_own::SharedAlloc<'static>> {
        match self {
            Self::Locked(lock) => &lock.root_dir,
            Self::Pinned(root) => root,
        }
    }
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
fn run_locked_io_off_thread<R, F>(
    cx: &crate::cx::Cx,
    root: IoRoot<'_>,
    op: F,
) -> Result<R, NativeLockErr>
where
    R: Send + 'static,
    F: FnOnce(&NativeRootDir, &core::sync::atomic::AtomicBool) -> Result<R, LockIoError>
        + Send
        + 'static,
{
    use core::sync::atomic::{AtomicBool, AtomicUsize, Ordering};

    static ACTIVE_LOCKED_IO: AtomicUsize = AtomicUsize::new(0);

    if let Err(stopped) = cx.stopped_by(cx.io().now()) {
        return Err(NativeLockErr::Stopped(stopped));
    }
    let locked_fd = match root {
        IoRoot::Locked(lock) => Some(lock.fd.as_ref().ok_or_else(|| lock_err_static(LockFault::AlreadyUnlocked))?),
        IoRoot::Pinned(_) => None,
    };
    let prev = ACTIVE_LOCKED_IO.fetch_add(1, Ordering::AcqRel);
    if prev >= MAX_LOCK_WORKERS {
        ACTIVE_LOCKED_IO.fetch_sub(1, Ordering::AcqRel);
        return Err(lock_err_static(LockFault::LockedIoWorkersFull));
    }
    if let Some(fd) = locked_fd {
        fd.in_flight.fetch_add(1, Ordering::AcqRel);
    }

    // Panic-only safety net: on normal completion `disarm_for_handshake()` drops `locked` and
    // transfers counter decrement + completion publication to `LockedIoHandshake::complete_with_hook`.
    struct WorkerGuards {
        locked: Option<blaze_own::Arc<LockedFd, blaze_own::SharedAlloc<'static>>>,
        signal: blaze_own::Arc<AttemptSignal, blaze_own::SharedAlloc<'static>>,
        armed: bool,
    }
    impl WorkerGuards {
        fn disarm_for_handshake(&mut self) {
            self.armed = false;
            let _ = self.locked.take();
        }
    }
    impl Drop for WorkerGuards {
        fn drop(&mut self) {
            use core::sync::atomic::Ordering;
            if self.armed {
                self.armed = false;
                if let Some(locked) = self.locked.take() {
                    locked.in_flight.fetch_sub(1, Ordering::AcqRel);
                    drop(locked);
                }
                ACTIVE_LOCKED_IO.fetch_sub(1, Ordering::AcqRel);
                self.signal.notify();
            }
        }
    }

    // The world's heap (D120): the worker may outlive this call holding them.
    let alloc = root.directory().alloc;
    let signal = blaze_own::Arc::new_in(AttemptSignal::new(), alloc);
    let cancelled = blaze_own::Arc::new_in(AtomicBool::new(false), alloc);
    let slot: blaze_own::Arc<AtomicSlot<std::thread::Result<Result<R, LockIoError>>>, blaze_own::SharedAlloc<'static>> =
        blaze_own::Arc::new_in(AtomicSlot::empty(), alloc);

    let root_w = blaze_own::Share::share(root.directory());
    let locked_w = locked_fd.map(blaze_own::Share::share);
    let in_flight_w = locked_fd.map(|fd| blaze_own::Share::share(&fd.in_flight));
    let signal_w = blaze_own::Share::share(&signal);
    let cancelled_w = blaze_own::Share::share(&cancelled);
    let slot_w = blaze_own::Share::share(&slot);

    let spawned = self::std::thread::Builder::new()
        .name(self::std::string::String::from("bstd-locked-io"))
        .spawn(move || {
            let mut guards = WorkerGuards { locked: locked_w, signal: blaze_own::Share::share(&signal_w), armed: true };
            // Publish an unwind through the same handshake. Waking an empty
            // slot alone would strand a caller with no deadline.
            let res = catch_unwind(core::panic::AssertUnwindSafe(|| op(&root_w, &cancelled_w)));
            guards.disarm_for_handshake();
            let Some(in_flight_w) = in_flight_w else {
                ACTIVE_LOCKED_IO.fetch_sub(1, Ordering::AcqRel);
                slot_w.put(res);
                signal_w.notify();
                return;
            };
            let handshake = LockedIoHandshake::new(
                in_flight_w,
                &ACTIVE_LOCKED_IO,
                slot_w,
                signal_w,
                LockedIoPlant::None,
            );
            handshake.complete_with_hook(res, || {});
        });
    if spawned.is_err() {
        if let Some(fd) = locked_fd {
            fd.in_flight.fetch_sub(1, Ordering::AcqRel);
        }
        ACTIVE_LOCKED_IO.fetch_sub(1, Ordering::AcqRel);
        return Err(lock_err_static(LockFault::LockedIoSpawnFailed));
    }

    loop {
        if let Some(res) = slot.take() {
            return match res {
                Ok(result) => result.map_err(NativeLockErr::Driver),
                Err(payload) => resume_unwind(payload),
            };
        }
        if let Err(stopped) = cx.stopped_by(cx.io().now()) {
            cancelled.store(true, Ordering::Release);
            return Err(NativeLockErr::Stopped(stopped));
        }
        signal.wait_timeout(core::time::Duration::from_millis(10));
    }
}

/// Reads `rel` (bounded at `max_bytes` before allocating) strictly beneath `lock.root_dir.fd()`
/// on a bounded off-thread worker that honors `cx` deadline/cancellation without traversing
/// symlinks, sharing the exact opened directory inode holding the flock.
#[cfg(any(target_os = "linux", target_os = "macos"))]
pub(crate) fn read_bounded_under_lock_off_thread<'a>(
    cx: &crate::cx::Cx,
    lock: &NativeLock,
    rel: &str,
    max_bytes: u64,
    single_read_plant: bool,
    alloc: blaze_own::Alloc<'a>,
) -> Result<NativeBoundedRead<'a>, NativeLockErr> {
    // In the world's heap: the worker that reads it may outlive this call.
    let rel_owned = blaze_own::String::from_str_in(rel, lock.root_dir.alloc);
    let shared = run_locked_io_off_thread(cx, IoRoot::Locked(lock), move |root_dir, cancelled| {
        read_bounded_under_lock_sync(root_dir, rel_owned.as_str(), max_bytes, single_read_plant, cancelled)
            .map_err(LockIoError::from)
    })?;
    match shared {
        SharedBoundedRead::Absent => Ok(NativeBoundedRead::Absent),
        SharedBoundedRead::Oversized => Ok(NativeBoundedRead::Oversized),
        SharedBoundedRead::Grew => Ok(NativeBoundedRead::Grew),
        SharedBoundedRead::Whole(shared_bytes) => {
            let mut out = blaze_own::Vec::with_capacity_in(shared_bytes.len(), alloc);
            out.extend_from_slice(shared_bytes.as_slice());
            Ok(NativeBoundedRead::Whole(out))
        }
    }
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
fn read_bounded_under_lock_sync(
    root_dir: &NativeRootDir,
    rel: &str,
    max_bytes: u64,
    single_read_plant: bool,
    cancelled: &core::sync::atomic::AtomicBool,
) -> Result<SharedBoundedRead, LockFault> {
    use core::sync::atomic::Ordering;

    if cancelled.load(Ordering::Acquire) {
        return Err(LockFault::Cancelled(LockedOp::Read));
    }
    let opened = root_dir.require_opened()?;
    let root_fd = opened.fd.fd();
    let mut parts = rel.split('/').peekable();
    let mut owned_dir: Option<blaze_sys::posix::io::OwnedFd> = None;
    let mut leaf: Option<&str> = None;
    while let Some(part) = parts.next() {
        if parts.peek().is_none() {
            leaf = Some(part);
            break;
        }
        let cur = owned_dir.as_ref().map_or(root_fd, |d| d.fd());
        let Some(next) = open_existing_dir_beneath_no_symlink(cur, part)? else {
            return Ok(SharedBoundedRead::Absent);
        };
        owned_dir = Some(next);
    }
    let Some(leaf_name) = leaf else {
        return Err(LockFault::EmptyPath(LockedOp::Read));
    };
    let cur = owned_dir.as_ref().map_or(root_fd, |d| d.fd());
    let Some(file) = open_existing_file_beneath_no_symlink(cur, leaf_name)? else {
        return Ok(SharedBoundedRead::Absent);
    };
    let len_u64 = fd_len_u64(file.fd()).map_err(|e| lock_err_errno(LockStep::StatRead, e))?;
    if len_u64 > max_bytes {
        return Ok(SharedBoundedRead::Oversized);
    }
    let len = usize::try_from(len_u64).map_err(|_| LockFault::ReadTooLong)?;
    let cap = len.checked_add(1).ok_or(LockFault::ReadTooLong)?;
    // The world's heap: the bytes cross back from the worker's thread to the caller's.
    let mut bytes = blaze_own::Vec::with_capacity_in(cap, root_dir.alloc);
    bytes.resize(cap, 0u8);
    let mut filled = 0usize;
    while filled < cap {
        if cancelled.load(Ordering::Acquire) {
            return Err(LockFault::Cancelled(LockedOp::Read));
        }
        let step_off = u64::try_from(filled).map_err(|_| LockFault::ReadTooLong)?;
        let Some(dst) = bytes.as_mut_slice().get_mut(filled..) else {
            break;
        };
        let n = match blaze_sys::posix::io::pread(file.fd(), dst, step_off) {
            Ok(n) => n,
            Err(blaze_sys::Errno::Intr) => continue,
            Err(errno) => return Err(lock_err_errno(LockStep::ReadAt, errno)),
        };
        if n == 0 {
            break;
        }
        filled += n;
        if single_read_plant {
            break;
        }
    }
    if filled > len {
        return Ok(SharedBoundedRead::Grew);
    }
    bytes.truncate(filled);
    Ok(SharedBoundedRead::Whole(bytes))
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
fn sync_file_for_publish(
    fd: blaze_sys::Fd,
    synced: bool,
) -> Result<(), LockFault> {
    if !synced {
        return Ok(());
    }
    #[cfg(target_os = "linux")]
    {
        retry_intr(|| blaze_sys::posix::io::fsync(fd)).map_err(|e| lock_err_errno(LockStep::SyncFile, e))
    }
    #[cfg(target_os = "macos")]
    {
        retry_intr(|| blaze_sys::posix::io::full_fsync(fd)).map_err(|e| lock_err_errno(LockStep::SyncFile, e))
    }
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
fn sync_dir_for_publish(
    parent_fd: blaze_sys::Fd,
    synced: bool,
) -> Result<(), LockFault> {
    if !synced {
        return Ok(());
    }
    #[cfg(target_os = "linux")]
    {
        retry_intr(|| blaze_sys::posix::io::fsync(parent_fd)).map_err(|e| lock_err_errno(LockStep::SyncDir, e))
    }
    #[cfg(target_os = "macos")]
    {
        retry_intr(|| blaze_sys::posix::io::full_fsync(parent_fd))
            .map_err(|e| lock_err_errno(LockStep::SyncDir, e))
    }
}

/// Atomically publishes `whole` beneath the pinned root on a bounded worker
/// honoring `cx` cancellation. Synced writes flush the file before rename
/// and the parent directory afterwards.
#[cfg(any(target_os = "linux", target_os = "macos"))]
pub(crate) fn publish_off_thread(
    cx: &crate::cx::Cx,
    root: IoRoot<'_>,
    rel: &str,
    whole: &[u8],
    synced: bool,
) -> Result<(), NativeLockErr> {
    // In the world's heap: the worker that writes them may outlive this call.
    let alloc = root.directory().alloc;
    let rel_owned = blaze_own::String::from_str_in(rel, alloc);
    let mut whole_owned = blaze_own::Vec::with_capacity_in(whole.len(), alloc);
    whole_owned.extend_from_slice(whole);
    let verify_root = matches!(root, IoRoot::Pinned(_));
    run_locked_io_off_thread(cx, root, move |root_dir, cancelled| {
        if verify_root {
            root_dir.opened_and_verified()?;
        }
        publish_under_lock_sync(root_dir, rel_owned.as_str(), whole_owned.as_slice(), synced, cancelled)
    })
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
fn publish_under_lock_sync(
    root_dir: &NativeRootDir,
    rel: &str,
    whole: &[u8],
    synced: bool,
    cancelled: &core::sync::atomic::AtomicBool,
) -> Result<(), LockIoError> {
    use core::sync::atomic::{AtomicU64, Ordering};
    static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

    if cancelled.load(Ordering::Acquire) {
        return Err(LockFault::Cancelled(LockedOp::Publish).into());
    }
    let opened = root_dir.require_opened()?;
    let root_fd = opened.fd.fd();
    let mut parts = rel.split('/').peekable();
    let mut owned_dir: Option<blaze_sys::posix::io::OwnedFd> = None;
    let mut leaf: Option<&str> = None;
    while let Some(part) = parts.next() {
        if parts.peek().is_none() {
            leaf = Some(part);
            break;
        }
        let cur = owned_dir.as_ref().map_or(root_fd, |d| d.fd());
        let next = open_dir_beneath_no_symlink(cur, part)?;
        // A child may have just been created here or by a concurrent
        // writer. Sync its name before releasing the parent descriptor.
        sync_dir_for_publish(cur, synced)?;
        owned_dir = Some(next);
    }
    let Some(leaf_name) = leaf else {
        return Err(LockFault::EmptyPath(LockedOp::Publish).into());
    };
    let parent_fd = owned_dir.as_ref().map_or(root_fd, |d| d.fd());
    let pid = self::std::process::id();
    // `.tmp.<u32>.<u64>` is at most 36 bytes: the name is made in place, never on a heap.
    let mut tmp_buf = [0u8; 64];
    for _ in 0..64u32 {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let name = machine::fmt_into(&mut tmp_buf, format_args!(".tmp.{pid}.{seq}"));
        // A caller may itself be publishing a temporary-looking name.
        if name.eq_ignore_ascii_case(leaf_name) {
            continue;
        }
        let Some(fd) = create_exclusive_file_beneath_no_symlink(parent_fd, name)? else { continue };
        let mut guard = TempFileGuard { parent: parent_fd, name: Some(name) };
        let publish = || -> Result<(), LockFault> {
            let mut remaining = whole;
            while !remaining.is_empty() {
                if cancelled.load(Ordering::Acquire) {
                    return Err(LockFault::Cancelled(LockedOp::Publish));
                }
                let n = retry_intr(|| blaze_sys::posix::io::write(fd.fd(), remaining))
                    .map_err(|errno| lock_err_errno(LockStep::WriteTemp, errno))?;
                if n == 0 {
                    return Err(LockFault::ZeroByteWrite);
                }
                remaining = remaining.get(n..)
                    .ok_or_else(|| lock_err_errno(LockStep::WriteTemp, blaze_sys::Errno::Overflow))?;
            }
            sync_file_for_publish(fd.fd(), synced)?;
            drop(fd);
            if cancelled.load(Ordering::Acquire) {
                return Err(LockFault::CancelledBeforeRename);
            }
            with_component_cstr(name, |from| {
                with_component_cstr(leaf_name, |to| {
                    retry_intr(|| blaze_sys::posix::proc::rename_at(parent_fd, from, parent_fd, to))
                        .map_err(|e| lock_err_errno(LockStep::Rename, e))
                })
            })
        };
        if let Err(error) = publish() {
            return Err(combine_io_and_cleanup(error, guard.cleanup()));
        }
        guard.defuse();
        return sync_dir_for_publish(parent_fd, synced).map_err(LockIoError::from);
    }
    Err(LockFault::TempNamesTaken.into())
}

/// Armed only after an exclusive open. Normal failures report any unlink
/// error alongside the original failure. Unwinding still attempts the unlink.
#[cfg(any(target_os = "linux", target_os = "macos"))]
struct TempFileGuard<'a> {
    parent: blaze_sys::Fd,
    name: Option<&'a str>,
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
impl TempFileGuard<'_> {
    fn defuse(&mut self) {
        self.name = None;
    }

    fn cleanup(&mut self) -> Result<(), LockFault> {
        let Some(name) = self.name.take() else { return Ok(()) };
        with_component_cstr(name, |path| {
            retry_intr(|| blaze_sys::posix::proc::unlink_at(self.parent, path, blaze_sys::posix::proc::Unlink::File))
                .map_err(|e| lock_err_errno(LockStep::UnlinkTemp, e))
        })
    }
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
impl Drop for TempFileGuard<'_> {
    fn drop(&mut self) {
        if let Err(error) = self.cleanup() {
            crate::error::ignored(error, RtIgnore::UnwindUnlink);
        }
    }
}

// How the containers only Rust's `std` has hold their type arguments, for `bstd::own`'s walk
// (`own.rs` states core's and alloc's, with the rule): the maps behind a pointer they alone
// own, the locks and the once-cells in place, changeable through a shared reference.
#[expect(
    clippy::disallowed_types,
    reason = "how each of std's containers holds its contents is stated once, for the names \
              bstd replaces too: code that still holds one is walked the same way"
)]
#[expect(unsafe_code, reason = "the trusted `Owns` assertions for std's own containers, with their SAFETY")]
mod owns {
    // `super::std`: bstd is `#![no_std]`, so `std` is a name only where `rt` declares it.
    use super::std::{
        collections::{HashMap, HashSet},
        sync::{LazyLock, Mutex, OnceLock, RwLock},
    };

    use crate::own::{Mutably, Owns, Solely};

    // As `own.rs` says of the others: each keeps a value of each type argument alive the way
    // its impl says, and keeps alive nothing else that owns.

    // SAFETY: a `HashMap` keeps each key and value in a table behind a pointer it alone
    // owns, and its hasher `S` in place (walked as solely owned too, which only refuses more).
    unsafe impl<K, V, S> Owns<Solely> for HashMap<K, V, S> {}
    // SAFETY: a `HashSet` is a `HashMap<T, (), S>`: its values behind a pointer it alone owns.
    unsafe impl<T, S> Owns<Solely> for HashSet<T, S> {}
    // SAFETY: a `Mutex` holds its value in place in an `UnsafeCell`; `lock` through a shared
    // reference gives `&mut T`, so the value is changeable after it exists.
    unsafe impl<T: ?Sized> Owns<Mutably> for Mutex<T> {}
    // SAFETY: as `Mutex`: the value in place in an `UnsafeCell`, `write` through a shared
    // reference gives `&mut T`.
    unsafe impl<T: ?Sized> Owns<Mutably> for RwLock<T> {}
    // SAFETY: a `OnceLock` holds its value in place and `set` writes it through a shared
    // reference, once, after the cell exists.
    unsafe impl<T> Owns<Mutably> for OnceLock<T> {}
    // SAFETY: a `LazyLock` holds its initializer `F` and then its value `T` in place, the
    // one replaced by the other through a shared reference on first use.
    unsafe impl<T, F> Owns<Mutably> for LazyLock<T, F> {}
}

#[cfg(all(test, target_os = "macos"))]
mod darwin_open_tests;

#[cfg(test)]
mod tests {
    #[cfg(any(target_os = "linux", target_os = "macos"))]
    #[test]
    fn temporary_cleanup_only_removes_a_name_we_created() {
        use super::{NativeRootDir, TempFileGuard, create_exclusive_file_beneath_no_symlink, std};

        let disk = blaze_core::temp::TempDir::for_test("bstd-exclusive-");
        let root = NativeRootDir::open(disk.path(), blaze_own::testing::heap().shared()).expect("pin root");
        let parent = root.opened_fd().expect("root exists");
        std::fs::write(disk.join("existing"), b"keep").expect("existing file");
        std::os::unix::fs::symlink("existing", disk.join("link")).expect("plant symlink");
        for taken in ["existing", "link"] {
            assert!(create_exclusive_file_beneath_no_symlink(parent, taken).expect("collision").is_none());
        }
        assert_eq!(std::fs::read(disk.join("link")).expect("unchanged link").as_slice(), b"keep");
        {
            let fd = create_exclusive_file_beneath_no_symlink(parent, "owned").expect("create").expect("fresh");
            let _guard = TempFileGuard { parent, name: Some("owned") };
            drop(fd);
            assert!(disk.join("owned").is_file());
        }
        assert_eq!(std::fs::read_dir(disk.path()).expect("list root").count(), 2);
    }

    #[cfg(any(target_os = "linux", target_os = "macos"))]
    #[test]
    fn stalled_lock_publication_allows_cancellation_and_worker_cleanup() {
        use super::{AtomicSlot, AttemptCell, AttemptPoll};
        use core::sync::atomic::Ordering;

        let result = AtomicSlot::<u8>::empty();
        result.state.store(AtomicSlot::<u8>::WRITING, Ordering::Relaxed);
        assert_eq!(result.take(), None);

        let attempt = AttemptCell::new();
        let recovered = attempt.worker_finish(42, || {
            assert!(matches!(attempt.caller_poll(false), AttemptPoll::StillRunning));
            assert!(matches!(attempt.caller_poll(true), AttemptPoll::Abandoned));
        });
        assert_eq!(recovered, Some(42));
        let completed = AttemptCell::new();
        assert_eq!(completed.worker_finish(7, || {}), None);
        assert!(matches!(completed.caller_poll(true), AttemptPoll::Done(7)));
    }

    #[cfg(any(target_os = "linux", target_os = "macos"))]
    #[test]
    fn reaper_restores_pending_credit_until_the_head_is_published() {
        use super::LockFreeReaper;
        use crate::procs::hermetic::StandbyWorkerStep;
        use core::sync::atomic::Ordering;

        let pool = LockFreeReaper::new(2, 1, blaze_own::testing::heap().shared());
        for _ in 0..2 {
            assert_eq!(pool.begin_reserve(), Ok(true));
            pool.on_worker_started();
        }
        // Hide the first producer's initialized value until the second has published.
        assert_eq!(pool.ring.try_push(1), Ok(()));
        let head = &pool.ring.slots[0].seq;
        head.store(0, Ordering::Relaxed);
        pool.retire_reserved(2);
        assert!(matches!(pool.worker_poll(), StandbyWorkerStep::Wait));
        let c = pool.counts();
        assert_eq!((c.pending, c.reserved, c.idle, c.active), (1, 1, 2, 0));
        assert_eq!(pool.wake_seq().load(Ordering::SeqCst), 1);
        head.store(1, Ordering::Release);
        pool.published();
        assert_eq!(pool.wake_seq().load(Ordering::SeqCst), 2);
        assert!(matches!(pool.worker_poll(), StandbyWorkerStep::Work(1)));
        assert!(matches!(pool.worker_poll(), StandbyWorkerStep::Work(2)));
        pool.worker_idle(false);
        pool.worker_idle(false);
        let c = pool.counts();
        assert_eq!((c.pending, c.reserved, c.idle, c.active), (0, 0, 2, 0));

        // At wrap, the consumer of slot zero has advanced the head but has yet
        // to release its sequence. The producer must retain the rejected item.
        head.store(1, Ordering::Relaxed);
        assert_eq!(pool.ring.try_push(3), Ok(()));
        assert_eq!(pool.ring.try_push(4), Ok(()));
        assert_eq!(pool.ring.try_push(5), Err(5));
        head.store(4, Ordering::Release);
        assert_eq!(pool.ring.try_push(5), Ok(()));
    }

    #[cfg(any(target_os = "linux", target_os = "macos", windows))]
    #[test]
    fn open_native_with_telemetry_configures_workers_in_one_shot() {
        use super::{ArgList, TelemetryOpts, Vars, open_native_with_telemetry, start_dir};

        let bare = open_native_with_telemetry(
            blaze_core::testing::os(),
            ArgList::given(alloc::vec::Vec::new()),
            Vars::given(alloc::vec::Vec::new()),
            start_dir(),
            0,
            None,
            crate::mem::Heap::of(blaze_own::testing::heap()),
        )
        .expect("bare native world");
        let bare_lease = bare.workers().lease().expect("bare caller cell");
        let mut bare_held = bare.workers().hold(bare_lease.id()).expect("hold bare cell");
        assert!(bare_held.worker().telemetry().is_none(), "bare native world has no telemetry cell");
        drop((bare_held, bare_lease));

        let with_tel = open_native_with_telemetry(
            blaze_core::testing::os(),
            ArgList::given(alloc::vec::Vec::new()),
            Vars::given(alloc::vec::Vec::new()),
            start_dir(),
            0,
            Some(TelemetryOpts {
                level: crate::telemetry::Level::Spans,
                alloc: blaze_own::testing::heap().shared(),
            }),
            crate::mem::Heap::of(blaze_own::testing::heap()),
        )
        .expect("telemetry native world");
        let tel_lease = with_tel.workers().lease().expect("telemetry caller cell");
        let mut tel_held = with_tel.workers().hold(tel_lease.id()).expect("hold telemetry cell");
        assert!(tel_held.worker().telemetry().is_some(), "single-shot native world keeps telemetry cell");
        drop((tel_held, tel_lease));
    }
}
