//! The thin driver of a suite's zygote and of each test child (docs/plan/design/test.md,
//! "End state", piece 9): the system calls `blaze_run::zygote::Pool` and `blaze_run::child::Child`
//! ask for, and nothing else. The logic (what to fork, when to kill, how a run ended, what a
//! report is, what an operation means) is all in those sans-IO machines, simulated in blaze-run.
//!
//! In the zygote, [`run`]: the test rows are given to the pool; each [`Effect::Fork`] checks the
//! one-thread gate with the thread count read just before ([`threads`]), forks, and in the child
//! runs [`Child`]'s steps and the row; [`Effect::Stacks`] is `SIGQUIT` to the child,
//! [`Effect::Kill`] is `SIGKILL` to its process group. One `poll` waits on every child's two
//! pipes and a self-pipe its `SIGCHLD` handler writes, with the pool's next deadline as its
//! timeout; every wake observes owned exits with `waitid(WNOWAIT | WNOHANG | WEXITED)` and
//! reaps with `waitpid` after dispatching group kills. Each result goes to
//! `sink` as it is decided, in the order the runs ended, with its row.
//!
//! In a child, the panic path calls [`panicked`] and the launcher's recording wrappers call
//! [`observe`]. Only the thread calling the test can borrow its machine and allocator.
//! A nested or foreign-thread callback fails the child without touching either.
//!
//! Platform facts this rests on, each to verify by a test (fork_smoke runs them on the host):
//! Seatbelt with flags 0 compiles a profile's text and applies it to this process, after
//! a fork and while it is one thread (`blaze_sys::seatbelt`).
//! `proc_pidinfo(PROC_PIDTASKINFO)`'s `pti_threadnum` counts this
//! process's threads; `PROC_PIDLISTFDS` lists its descriptors; a frame-pointer walk from a
//! signal handler crosses `_sigtramp`'s frame into the interrupted code; a Rust program built
//! with std loads no system framework. Linux confines each test with namespaces, Landlock
//! and seccomp. A denied kernel stack read ends the walk with the frames collected so far.

use core::ffi::{c_char, c_int};
use core::fmt::{self, Write as _};
use core::sync::atomic::{AtomicBool, AtomicI32, AtomicPtr, AtomicU32, AtomicUsize, Ordering};

use blaze_own::{Alloc, cap};
use blaze_run::child::{Child, ChildError, Ending, SETUP, Spec, Step};
use blaze_run::oscall::{Allowed, Observe, Op};
use blaze_run::postings::FnName;
use blaze_run::result::Place;
use blaze_run::wire::{self, FRAMES_CAP, STACKS_CAP};
use blaze_run::zygote::{ChildId, Effect, Finished, ForkError, Gate, OneThread, Pool, PoolError, Status, Stream};
use blaze_run::{Nanos, TestId};
use blaze_sys::posix::{io, proc, signal, thread, types::pid_t};
use blaze_sys::{Errno, Fd, Path, Timespec};

use crate::guarded::{Covariant, Guarded, guard};
use crate::{sample, sys};

/// The suite the zygote serves: the launcher with the suite's code placed.
pub trait Suite {
    /// Row `row`'s child: its temporary folder, environment and control socket.
    fn spec(&self, row: u32) -> Spec<'_>;
    /// Runs row `row`'s function on this thread. Returns when it returned; a panic goes to
    /// [`panicked`], which does not return.
    fn call(&self, row: u32);
    /// The functions this process entered, from the launcher's marks (any order).
    fn entered(&self, out: &mut cap::Vec<FnName>) using alloc: Alloc<'_>;
    /// Starts the launcher's control thread in this child; the errno when it cannot.
    fn control(&self, socket: &str) -> Result<(), i32>;
}

/// The driver's clock (rule 75: passed in). A refusal is the errno the driver stops with.
pub trait Clock {
    fn now(&self) -> Result<Nanos, i32>;
}

/// `CLOCK_MONOTONIC`.
pub struct Monotonic;

impl Clock for Monotonic {
    fn now(&self) -> Result<Nanos, i32> {
        match io::clock_gettime(io::ClockId::Monotonic) {
            Ok(at) => {
                let sec = u64::try_from(at.sec).map_err(|_| i32::from(Errno::Inval.raw()))?;
                let nsec = u64::try_from(at.nsec).map_err(|_| i32::from(Errno::Inval.raw()))?;
                Ok(Nanos(sec.saturating_mul(1_000_000_000).saturating_add(nsec)))
            }
            Err(err) => Err(i32::from(err.raw())),
        }
    }
}

fn read_clock<'s>(clock: &dyn Clock) -> Result<Nanos, DriverError<'s>> {
    clock.now().map_err(|errno| DriverError::Call { call: "clock_gettime(CLOCK_MONOTONIC)", errno, row: None })
}

/// Where the driver's waits are told (rule 15): the launcher's waits table.
pub trait Waits {
    fn waiting(&mut self, on: &'static str, until: Option<Nanos>);
    fn woke(&mut self);
}

/// One test row to run.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Asked {
    pub row: u32,
    pub test: TestId,
    /// Its deadline, from its fork.
    pub budget: Nanos,
}

/// Why the zygote stopped. Each names the call and the row where there is one.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum DriverError<'s> {
    Pool(PoolError),
    Fork(ForkError),
    Spec { row: u32, error: ChildError<'s> },
    Call { call: &'static str, errno: i32, row: Option<u32> },
    /// A system framework is loaded: its state does not survive a fork (zygote.rs, "macOS").
    Framework { image: String },
    /// No test sandbox is built for this platform.
    NoSandbox { platform: &'static str },
}

impl fmt::Display for DriverError<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            DriverError::Pool(error) => write!(f, "{error}"),
            DriverError::Fork(error) => write!(f, "{error}"),
            DriverError::Spec { row, error } => write!(f, "test row {row}: {error}"),
            DriverError::Call { call, errno, row: Some(row) } => write!(f, "test row {row}: `{call}` failed: errno {errno}"),
            DriverError::Call { call, errno, row: None } => write!(f, "the test zygote's `{call}` failed: errno {errno}"),
            DriverError::Framework { image } => write!(
                f,
                "the test program loads a framework from {image}; a system framework's threads and Mach ports do not survive a fork, \
                 so its tests cannot run one process each from a zygote"
            ),
            DriverError::NoSandbox { platform } => write!(f, "no test sandbox is built for {platform}: blaze does not run tests unsandboxed"),
        }
    }
}

impl core::error::Error for DriverError<'_> {}

#[cfg(target_os = "macos")]
use crate::sys::errno;

#[cfg(target_os = "macos")]
fn call<'s>(name: &'static str, row: Option<u32>) -> DriverError<'s> {
    DriverError::Call { call: name, errno: errno(), row }
}

fn sys_err<'s>(name: &'static str, err: Errno, row: Option<u32>) -> DriverError<'s> {
    DriverError::Call { call: name, errno: i32::from(err.raw()), row }
}

/// The write end of the zygote's self-pipe, for its `SIGCHLD` handler.
static WAKE: AtomicI32 = AtomicI32::new(-1);
static WAKE_WRITERS: AtomicUsize = AtomicUsize::new(0);

extern "C" fn on_child(_: c_int) {
    // A driver callback may start a thread between forks. Pin before
    // reading the descriptor so Wake::drop cannot close it under write.
    WAKE_WRITERS.fetch_add(1, Ordering::SeqCst);
    let fd = WAKE.load(Ordering::SeqCst);
    if fd >= 0 {
        // Retry EINTR. A full pipe already holds a wake.
        preserving_errno(|| write_all(fd, &[1]));
    }
    WAKE_WRITERS.fetch_sub(1, Ordering::SeqCst);
}

fn preserving_errno(f: impl FnOnce()) {
    // Cover the Darwin stack walk as well as write. Save the entire interrupted C int,
    // even when it holds a value outside Errno's range. Linux uses raw syscalls.
    #[cfg(target_os = "macos")]
    let cell = signal::errno_ptr();
    #[cfg(target_os = "macos")]
    // SAFETY: this is the interrupted thread's live, aligned errno cell.
    let saved = unsafe { cell.read() };
    f();
    #[cfg(target_os = "macos")]
    // SAFETY: still the same thread and live cell as above.
    unsafe { cell.write(saved) };
}

#[cfg(all(test, target_os = "macos"))]
#[test]
fn full_wake_pipe_preserves_interrupted_errno() {
    let [_read, write] = pipe(None).unwrap();
    parent_end(write.fd(), None).unwrap();
    let block = [1; 4096];
    while matches!(io::write(write.fd(), &block), Ok(n) if n > 0) {}
    while let Ok(1) = io::write(write.fd(), &[1]) {}
    assert_eq!(io::write(write.fd(), &[1]), Err(Errno::Again));
    let cell = signal::errno_ptr();
    // SAFETY: only this thread accesses its own live errno cell.
    let observed = unsafe {
        let old = cell.replace(-12345);
        preserving_errno(|| write_all(write.fd().raw(), &[1]));
        cell.replace(old)
    };
    assert_eq!(observed, -12345);
}

/// The process's thread count now.
pub fn threads<'s>() -> Result<u32, DriverError<'s>> {
    #[cfg(target_os = "macos")]
    {
        let info = thread::proc_task_info(thread::getpid())
            .map_err(|err| sys_err("proc_pidinfo(PROC_PIDTASKINFO)", err, None))?;
        return u32::try_from(info.pti_threadnum)
            .map_err(|_| sys_err("proc_pidinfo: negative thread count", Errno::Inval, None));
    }
    #[cfg(target_os = "linux")]
    {
        // Field 20 of /proc/self/stat: after the command's closing parenthesis, the 18th field.
        let mut buf = [0u8; 4096];
        let fd = io::open(Path::new(c"/proc/self/stat"), io::OpenFlags::READ | io::OpenFlags::CLOSE_ON_EXEC, 0)
            .map_err(|err| sys_err("open(/proc/self/stat)", err, None))?;
        let len = io::read(fd.fd(), &mut buf).map_err(|err| sys_err("read(/proc/self/stat)", err, None))?;
        drop(fd);
        if len == 0 {
            return Err(DriverError::Call { call: "read(/proc/self/stat)", errno: 0, row: None });
        }
        let text = buf.get(..len).ok_or_else(|| sys_err("read(/proc/self/stat)", Errno::Overflow, None))?;
        let Some(fields) = text.iter().rposition(|byte| *byte == b')').and_then(|at| text.get(at + 1..)) else {
            return Err(DriverError::Call { call: "parse /proc/self/stat", errno: 0, row: None });
        };
        let Some(field) = fields.split(|byte| *byte == b' ').filter(|part| !part.is_empty()).nth(17) else {
            return Err(DriverError::Call { call: "parse /proc/self/stat", errno: 0, row: None });
        };
        let mut count = 0u32;
        for digit in field {
            if !digit.is_ascii_digit() {
                return Err(DriverError::Call { call: "parse /proc/self/stat", errno: 0, row: None });
            }
            count = count.checked_mul(10)
                .and_then(|n| n.checked_add(u32::from(digit - b'0')))
                .ok_or_else(|| sys_err("parse /proc/self/stat thread count", Errno::Overflow, None))?;
        }
        return Ok(count);
    }
}

/// Refuses a test program that loaded a system framework (macOS).
fn no_frameworks<'s>() -> Result<(), DriverError<'s>> {
    #[cfg(target_os = "macos")]
    {
        let count = thread::_dyld_image_count();
        for index in 0..count {
            // SAFETY: both run and fork_one check for one thread immediately before this scan,
            // with no callbacks or loader changes between count and lookup.
            let name = unsafe { thread::_dyld_get_image_name(index) };
            if name.is_null() {
                return Err(sys_err("_dyld_get_image_name", Errno::Inval, None));
            }
            // SAFETY: dyld owns this non-null C string until unload. Only
            // inspect it here, before any more loader or user calls.
            let name = unsafe { core::ffi::CStr::from_ptr(name) };
            let bytes = name.to_bytes();
            for directory in ["/System/Library/Frameworks/", "/System/Library/PrivateFrameworks/"] {
                if bytes.windows(directory.len()).any(|window| window == directory.as_bytes()) {
                    return Err(DriverError::Framework { image: name.to_string_lossy().into_owned() });
                }
            }
        }
    }
    Ok(())
}

fn pipe<'s>(row: Option<u32>) -> Result<[io::OwnedFd; 2], DriverError<'s>> {
    #[cfg(target_os = "linux")]
    let (read, write) = io::pipe2(io::PipeFlags::CLOSE_ON_EXEC).map_err(|err| sys_err("pipe2", err, row))?;
    #[cfg(target_os = "macos")]
    let (read, write) = io::pipe().map_err(|err| sys_err("pipe", err, row))?;
    // Darwin has no pipe2. Create and mark both ends inside the one-thread gate.
    #[cfg(target_os = "macos")]
    for fd in [read.fd(), write.fd()] {
        io::set_close_on_exec(fd, true).map_err(|err| sys_err("fcntl(FD_CLOEXEC)", err, row))?;
    }
    parent_end(read.fd(), row)?;
    Ok([read, write])
}

fn parent_end<'s>(fd: Fd, row: Option<u32>) -> Result<(), DriverError<'s>> {
    io::set_nonblocking(fd, true)
        .map_err(|err| sys_err("fcntl(O_NONBLOCK)", err, row))
}

/// Forks. Takes the one-thread proof by value: no fork without a count of one just before.
fn fork<'s>(proof: OneThread, row: u32) -> Result<pid_t, DriverError<'s>> {
    let _ = proof;
    #[cfg(target_os = "macos")]
    {
        // SAFETY: the process is one thread (the proof above), so the child holds no lock another
        // thread held, and may call the allocator and the C library.
        let pid = unsafe { proc::fork() };
        if pid < 0 {
            return Err(call("fork", Some(row)));
        }
        Ok(pid)
    }
    #[cfg(target_os = "linux")]
    {
        // SAFETY: the process is one thread (the proof above), so no other thread holds locks.
        match unsafe { proc::fork() }.map_err(|err| sys_err("fork", err, Some(row)))? {
            blaze_sys::linux::Cloned::Child => Ok(0),
            blaze_sys::linux::Cloned::Parent(pid) => Ok(pid),
        }
    }
}

// A child may outlive both its pipes and its result. Only a terminal
// consuming wait (or ECHILD) releases the pid.
struct Unreaped(Option<pid_t>);

impl Unreaped {
    fn exited(&mut self) -> Result<Option<proc::Waited>, Errno> {
        let Some(pid) = self.0 else { return Err(Errno::Child) };
        let flags = proc::WaitFlags::EXITED | proc::WaitFlags::NO_HANG | proc::WaitFlags::NO_WAIT;
        loop {
            match proc::wait_id(pid, flags) {
                Err(Errno::Intr) => continue,
                Err(Errno::Child) => {
                    self.0 = None;
                    return Err(Errno::Child);
                }
                Ok(exited) => return Ok(exited),
                Err(err) => return Err(err),
            }
        }
    }

    fn reap(&mut self) -> Result<(), Errno> {
        let Some(pid) = self.0 else { return Err(Errno::Child) };
        loop {
            match proc::wait_pid(pid, proc::WaitFlags::NONE) {
                Err(Errno::Intr) => continue,
                Err(Errno::Child) => {
                    self.0 = None;
                    return Err(Errno::Child);
                }
                Ok(Some((_, status))) => {
                    if status.exit_code().is_some() || status.signal().is_some() {
                        self.0 = None;
                        return Ok(());
                    }
                }
                Ok(None) => return Err(Errno::Inval),
                Err(err) => return Err(err),
            }
        }
    }
}

fn kill_group(pid: pid_t) -> Result<(), Errno> {
    #[cfg(target_os = "linux")]
    let killed = blaze_sys::linux::kill_group(pid, 9);
    #[cfg(target_os = "macos")]
    let killed = blaze_sys::seatbelt::kill_group(pid, 9);
    match killed {
        Ok(()) | Err(Errno::Srch) => Ok(()),
        Err(err) => Err(err),
    }
}

impl Drop for Unreaped {
    fn drop(&mut self) {
        let Some(pid) = self.0 else { return };
        // Even setpgid may have failed. Target the child directly as well
        // while its unreaped pid is still reserved by the kernel.
        let report = |call: &str, err: Errno| {
            Line::say(format_args!("blaze: cleanup of child {pid}: {call} failed: errno {}\n", err.raw()));
        };
        if let Err(err) = kill_group(pid) {
            report("kill_group", err);
        }
        match signal::kill(pid, signal::SIGKILL) {
            Ok(()) | Err(Errno::Srch) => {}
            Err(err) => report("kill", err),
        }
        if let Err(err) = self.reap() {
            if err != Errno::Child {
                report("waitpid", err);
            }
        }
    }
}

struct Pipes {
    row: u32,
    child: ChildId,
    report: Option<io::OwnedFd>,
    output: Option<io::OwnedFd>,
}

impl Pipes {
    // The pool can decide a row at the grace deadline without either EOF.
    // Retire its descriptors before polling again, even if a descendant
    // still holds a writer. The driver queues each row exactly once.
    fn retire(pipes: &mut cap::Vec<Pipes>, row: u32) {
        if let Some(at) = pipes.iter().position(|one| one.row == row) {
            drop(pipes.remove_swap(at));
        }
    }

    fn streams(&self) -> impl Iterator<Item = (Stream, Fd)> + '_ {
        [(Stream::Report, &self.report), (Stream::Output, &self.output)]
            .into_iter()
            .filter_map(|(stream, end)| end.as_ref().map(|end| (stream, end.fd())))
    }

    // Drain buffered data and EOF before reaping, but return to deadlines
    // even if a child continually refills its output. Empty bytes mean EOF.
    fn read_ready<'s>(
        &mut self,
        stream: Stream,
        buf: &mut [u8],
        mut consume: impl FnMut(&[u8]) -> Result<(), PoolError>,
    ) -> Result<(), DriverError<'s>> {
        let row = self.row;
        let slot = match stream {
            Stream::Report => &mut self.report,
            Stream::Output => &mut self.output,
        };
        let fd = slot.as_ref().ok_or_else(|| {
            sys_err("poll returned a closed test pipe", Errno::BadF, Some(row))
        })?.fd();
        for _ in 0..16 {
            match io::read(fd, buf) {
                Ok(0) => {
                    *slot = None;
                    return consume(&[]).map_err(DriverError::Pool);
                }
                Ok(n) => {
                    let bytes = buf.get(..n).ok_or_else(|| {
                        sys_err("read(test child's pipe)", Errno::Overflow, Some(row))
                    })?;
                    consume(bytes).map_err(DriverError::Pool)?;
                }
                Err(Errno::Intr) => continue,
                Err(Errno::Again) => break,
                Err(err) => return Err(sys_err("read(test child's pipe)", err, None)),
            }
        }
        Ok(())
    }
}

#[cfg(test)]
#[test]
fn poll_sources_skip_closed_streams_and_drop_remaining_descriptors_on_error() {
    let [report, report_write] = pipe(Some(1)).unwrap();
    let [output, output_write] = pipe(Some(1)).unwrap();
    let mut pipes = Pipes { row: 1, child: ChildId(1), report: Some(report), output: Some(output) };
    let mut buf = [0; 1];
    pipes.read_ready(Stream::Output, &mut buf, |_| panic!("empty live pipe")).unwrap();
    drop(report_write);
    pipes.read_ready(Stream::Report, &mut buf, |bytes| {
        assert!(bytes.is_empty());
        Ok(())
    }).unwrap();
    assert!(pipes.streams().map(|(stream, _)| stream).eq([Stream::Output]));
    assert_eq!(io::write(output_write.fd(), &[1; 17]), Ok(17));
    let mut read = 0;
    pipes.read_ready(Stream::Output, &mut buf, |bytes| {
        read += bytes.len();
        Ok(())
    }).unwrap();
    assert_eq!(read, 16, "yield to deadlines with bytes still queued");
    // Observe drop from the read side. Darwin need not register a write
    // filter for a poll slot with an empty interest mask.
    let [probe, writer] = pipe(None).unwrap();
    pipes.report = Some(writer);
    assert_eq!(io::read(probe.fd(), &mut buf), Err(Errno::Again));
    drop(pipes);
    assert_eq!(io::read(probe.fd(), &mut buf), Ok(0));
}

#[cfg(test)]
#[test]
fn grace_decision_retires_a_pipe_even_without_eof() {
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        let mut pool = Pool::new(2, alloc).unwrap();
        let mut effects = guard(cap::Vec::<Effect>::new(), alloc);
        let mut pipes = guard(cap::Vec::<Pipes>::new(), alloc);
        for row in [4, 5] {
            pool.ask(row, TestId([0; 32]), Nanos(1_000_000_000)).unwrap();
        }
        pool.pump(&mut effects);
        let [output, _writer] = pipe(Some(4)).unwrap();
        let [other, _other_writer] = pipe(Some(5)).unwrap();
        for (row, child, fd) in [(4, ChildId(24), output), (5, ChildId(25), other)] {
            pool.forked(row, child, Nanos(0)).unwrap();
            pool.closed(child, Stream::Report, Nanos(1)).unwrap();
            pipes.get_mut().0.push(Pipes { row, child, report: None, output: Some(fd) });
        }
        pool.exited(ChildId(24), Status::Exited { code: 0 }, Nanos(2), &mut effects).unwrap();
        pool.tick(Nanos(2).after(blaze_run::zygote::GRACE), &mut effects);
        let finished = pool.next_finished().unwrap();
        Pipes::retire(&mut pipes.get_mut().0, finished.row);
        assert_eq!(pipes.as_slice().len(), 1);
        assert_eq!(pipes.as_slice()[0].child, ChildId(25));
        assert_eq!(pipes.as_slice()[0].streams().count(), 1);
    }
}

/// The self-pipe and the `SIGCHLD` handler that writes it, for one [`run`]; dropping it puts
/// the previous disposition back and closes both ends.
struct Wake {
    ends: [io::OwnedFd; 2],
    previous: signal::sigaction,
    previous_mask: Option<signal::sigset_t>,
}

impl Wake {
    fn new<'s>() -> Result<Wake, DriverError<'s>> {
        let ends = pipe(None)?;
        let [_, write] = &ends;
        parent_end(write.fd(), None)?;
        WAKE.compare_exchange(-1, write.fd().raw(), Ordering::SeqCst, Ordering::SeqCst)
            .map_err(|_| sys_err("claim SIGCHLD pipe", Errno::Busy, None))?;
        let mut action = signal::sigaction::DEFAULT;
        let handler: extern "C" fn(c_int) = on_child;
        // SAFETY: handler is typed as a thin C function pointer.
        action.sa_sigaction = usize::from_ne_bytes(unsafe { crate::fn_address(handler) }.to_ne_bytes());
        action.sa_flags = signal::SA_RESTART | signal::SA_NOCLDSTOP;
        // SAFETY: on_child is a permanent one-argument C handler. It uses
        // only lock-free atomics and an errno-preserving nonblocking write.
        match unsafe { signal::set_action(signal::SIGCHLD, &action) } {
            Ok(previous) => {
                // EOF can precede exit. A blocked SIGCHLD would leave poll
                // asleep until the deadline and turn a pass into a timeout.
                let mut wake = Wake { ends, previous, previous_mask: None };
                let mut set = signal::SIGSET_EMPTY;
                signal::add_to_set(&mut set, signal::SIGCHLD)
                    .map_err(|err| sys_err("sigaddset(SIGCHLD)", err, None))?;
                let mask = signal::set_mask(signal::SIG_UNBLOCK, &set)
                    .map_err(|err| sys_err("unblock SIGCHLD", err, None))?;
                wake.previous_mask = Some(mask);
                Ok(wake)
            }
            Err(err) => {
                WAKE.store(-1, Ordering::SeqCst);
                Err(sys_err("sigaction(SIGCHLD)", err, None))
            }
        }
    }
}

impl Drop for Wake {
    fn drop(&mut self) {
        // Keep the slot claimed but disable writes even if reset fails.
        // In the sequentially consistent order each handler either sees
        // the disabled slot or has already incremented the count.
        WAKE.store(-2, Ordering::SeqCst);
        if let Some(mask) = self.previous_mask {
            if let Err(err) = signal::set_mask(signal::SIG_SETMASK, &mask) {
                Line::say(format_args!("blaze: could not restore signal mask: errno {}\n", err.raw()));
            }
        }
        // SAFETY: restore the process's own action returned by installation,
        // including its handler signature, mask and flags.
        let restored = unsafe { signal::set_action(signal::SIGCHLD, &self.previous) };
        while WAKE_WRITERS.load(Ordering::SeqCst) != 0 {
            core::hint::spin_loop();
        }
        if let Err(err) = restored {
            // The handler may still be installed. Leave its slot disabled.
            Line::say(format_args!("blaze: could not restore SIGCHLD action: errno {}\n", err.raw()));
            return;
        }
        WAKE.store(-1, Ordering::SeqCst);
    }
}

/// Runs `asked` in children of this process, `width` at once, handing each result to `sink` in
/// the order the runs ended.
pub fn run<'s, S: Suite>(
    suite: &'s S,
    asked: &[Asked],
    width: u32,
    clock: &dyn Clock,
    waits: &mut dyn Waits,
    alloc: Alloc<'_>,
    sink: &mut dyn FnMut(&Finished<'_>),
) -> Result<(), DriverError<'s>> {
    // Inspect dyld and install the process-wide handler only in a zygote.
    // fork_one independently rechecks after user callbacks.
    Gate::new().check(threads()?).map_err(DriverError::Fork)?;
    no_frameworks()?;
    with alloc = alloc {
    let mut pool = Pool::new(width, alloc).map_err(DriverError::Pool)?;
    for one in asked {
        pool.ask(one.row, one.test, one.budget).map_err(DriverError::Pool)?;
    }
    let wake_guard = Wake::new()?;
    let [read, _] = &wake_guard.ends;
    let wake = read.fd();

    let child_pid = |child: ChildId| {
        pid_t::try_from(child.0).map_err(|_| sys_err("child pid", Errno::Overflow, None))
    };
    let mut gate = Gate::new();
    let mut effects = guard(cap::Vec::<Effect>::new(), alloc);
    let mut pipes = guard(cap::Vec::<Pipes>::new(), alloc);
    let mut children = guard(cap::Vec::<Unreaped>::new(), alloc);
    let mut polled = guard(cap::Vec::new(), alloc);
    let mut sources = guard(cap::Vec::new(), alloc);
    let mut buf = [0u8; 64 * 1024];
    loop {
        let now = read_clock(clock)?;
        pool.tick(now, &mut effects);
        pool.pump(&mut effects);
        for &effect in effects.as_slice().iter() {
            match effect {
                Effect::Fork { row } => {
                    let (made, child) = fork_one(suite, row, &mut gate, alloc)?;
                    // The pool routes bytes by pid, even while draining a
                    // reaped child's remaining pipes during its grace period.
                    if pipes.as_slice().iter().any(|old| old.child == made.child) {
                        return Err(sys_err("fork reused a draining child's pid", Errno::Busy, Some(row)));
                    }
                    children.get_mut().0.push(child);
                    pool.forked(row, made.child, read_clock(clock)?).map_err(DriverError::Pool)?;
                    pipes.get_mut().0.push(made);
                }
                Effect::Stacks { child } => {
                    // Signal to a child of ours; ESRCH (already gone) changes nothing.
                    match signal::kill(child_pid(child)?, signal::SIGQUIT) {
                        Ok(()) | Err(Errno::Srch) => {}
                        Err(err) => return Err(sys_err("kill(SIGQUIT)", err, None)),
                    }
                }
                Effect::Kill { child } => {
                    // Our child's process group (its pid, set by both sides before any test code
                    // ran), through blaze-sys's one group kill (D177). A group already gone
                    // (ESRCH) is the end the kill asks for; any other answer is named.
                    kill_group(child_pid(child)?).map_err(|err| sys_err("kill_group", err, None))?;
                }
            }
        }
        effects.get_mut().0.clear();
        while let Some(finished) = pool.next_finished() {
            Pipes::retire(&mut pipes.get_mut().0, finished.row);
            sink(&finished);
        }
        if pool.idle() {
            return Ok(());
        }

        polled.get_mut().0.clear();
        sources.get_mut().0.clear();
        polled.get_mut().0.push(io::PollFd::new(wake, io::PollEvents::IN));
        sources.get_mut().0.push(None);
        // Pipe indices stay valid until compaction after this poll batch.
        for (index, one) in pipes.as_slice().iter().enumerate() {
            for (stream, fd) in one.streams() {
                polled.get_mut().0.push(io::PollFd::new(fd, io::PollEvents::IN));
                sources.get_mut().0.push(Some((index, stream)));
            }
        }
        let until = pool.next_wake();
        // Forking the batch and delivering results can consume the whole budget.
        let now = read_clock(clock)?;
        let timeout_ms = match until {
            Some(until) => until.0.saturating_sub(now.0).div_ceil(1_000_000).min(60_000),
            // Only children decided at a kill and not yet reaped: the reap's SIGCHLD wakes us;
            // the bound keeps the wait finite (rule 18).
            None => 1_000,
        };
        let timeout = Timespec::from_duration(core::time::Duration::from_millis(timeout_ms));
        waits.waiting("a test child's report, output or end", until);
        let polled_result = io::poll(polled.as_mut_slice(), Some(timeout));
        waits.woke();
        match polled_result {
            Ok(_) => {}
            // Interrupted polls provide no valid readiness batch. Rebuild
            // the slots and deadline before draining pipes and reaping.
            Err(Errno::Intr) => continue,
            Err(err) => return Err(sys_err("poll", err, None)),
        }
        let now = read_clock(clock)?;
        for (slot, &source) in polled.as_slice().iter().zip(sources.as_slice().iter()) {
            if slot.found() == io::PollEvents::NONE {
                continue;
            }
            let Some((index, stream)) = source else {
                // Drains the non-blocking self-pipe into `buf`.
                while matches!(io::read(wake, &mut buf), Ok(n) if n > 0) {}
                continue;
            };
            let one = pipes.as_mut_slice().get_mut(index)
                .ok_or_else(|| sys_err("poll returned an unknown test pipe", Errno::Inval, None))?;
            let child = one.child;
            one.read_ready(stream, &mut buf, |bytes| {
                if bytes.is_empty() {
                    pool.closed(child, stream, now)
                } else {
                    pool.bytes(child, stream, bytes, now, &mut effects)
                }
            })?;
        }
        pipes.get_mut().0.retain_mut(|pipe| pipe.report.is_some() || pipe.output.is_some());
        // bytes and exited can both request group kills. Dispatch those
        // before waitpid releases the leader's pid for reuse by another
        // process group, even if the clock or another callback fails.
        let flush_kills = |pending: &mut cap::Vec<Effect>| {
            for &effect in pending.iter() {
                match effect {
                    Effect::Kill { child } => {
                        kill_group(child_pid(child)?).map_err(|err| sys_err("kill_group", err, None))?;
                    }
                    Effect::Stacks { .. } | Effect::Fork { .. } => {
                        return Err(sys_err("unexpected effect while draining pipes", Errno::Inval, None));
                    }
                }
            }
            pending.clear();
            Ok(())
        };
        flush_kills(&mut effects.get_mut().0)?;
        // A callback's unrelated child belongs to its own waiter.
        let mut at = 0;
        while let Some(child) = children.as_mut_slice().get_mut(at) {
            let exited = match child.exited() {
                Ok(Some(exited)) => exited,
                Ok(None) => {
                    at += 1;
                    continue;
                }
                Err(err) => return Err(sys_err("waitid", err, None)),
            };
            let status = match exited.ended {
                proc::Ended::Exited(code) => Status::Exited { code },
                proc::Ended::Signaled(number) => Status::Signaled { number },
                proc::Ended::Other(code, _) => {
                    return Err(DriverError::Call { call: "waitid: unexpected si_code", errno: code, row: None });
                }
            };
            // A child can exit during the pipe drain, after both the poll
            // timestamp and its deadline. Give the pool the observation time.
            let pid = u32::try_from(exited.pid).map_err(|_| sys_err("waitid pid", Errno::Overflow, None))?;
            pool.exited(ChildId(pid), status, read_clock(clock)?, &mut effects).map_err(DriverError::Pool)?;
            flush_kills(&mut effects.get_mut().0)?;
            child.reap().map_err(|err| sys_err("waitpid", err, None))?;
            drop(children.get_mut().0.remove_swap(at));
        }
    }
    }
}

/// One fork: the child never returns from here.
fn fork_one<'s, S: Suite>(
    suite: &'s S,
    row: u32,
    gate: &mut Gate,
    alloc: Alloc<'_>,
) -> Result<(Pipes, Unreaped), DriverError<'s>> {
    let mut child = Child::new(suite.spec(row), alloc).map_err(|error| DriverError::Spec { row, error })?;
    let proof = gate.check(threads()?).map_err(DriverError::Fork)?;
    // User callbacks, including suite.spec above, may have loaded an image.
    no_frameworks()?;
    let [report, report_write] = pipe(Some(row))?;
    let [output, output_write] = pipe(Some(row))?;
    let pid = fork(proof, row)?;
    if pid == 0 {
        // The child. The zygote's descriptors (its self-pipe, the other children's pipes, the
        // read ends here) are closed by the descriptors step: every one above 3.
        child_main(suite, row, &mut child, report_write.fd().raw(), output_write.fd().raw(), alloc);
    }
    let unreaped = Unreaped(Some(pid));
    // The write ends are the child's now; close the zygote's copies so EOF arrives when the child's do.
    drop((report_write, output_write));
    // The child sets its own group first; this closes the window before it does. ESRCH: it has
    // already ended; EACCES: it already ran `exec` (a test that replaced itself) after its own
    // `setpgid`. Both leave the group as it must be.
    if let Err(err) = thread::set_process_group(pid, pid) {
        if !matches!(err, Errno::Srch | Errno::Acces) {
            return Err(sys_err("setpgid", err, Some(row)));
        }
    }
    let pid = u32::try_from(pid).map_err(|_| sys_err("fork pid", Errno::Overflow, Some(row)))?;
    Ok((Pipes { row, child: ChildId(pid), report: Some(report), output: Some(output) }, unreaped))
}

// In a child.

/// What the panic path and the wrappers reach during the test's call.
struct Running<'c, 's, 'a> {
    child: &'c mut Child<'s, 'a>,
    suite: &'c dyn Suite,
    alloc: Alloc<'a>,
}

/// Owns the NUL-terminated strings and pointer table installed in POSIX `environ`.
struct Environment<'a> {
    _lines: Covariant<'a, cap::Vec<Guarded<'a, cap::Vec<u8>>>>,
    texts: Guarded<'a, cap::Vec<*mut c_char>>,
}

#[cfg(target_os = "linux")]
// SAFETY: POSIX declares environ as a writable char ** in the C runtime.
unsafe extern "C" {
    static mut environ: *mut *mut c_char;
}

// The process marker distinguishes a zygote from a child on a non-owner thread.
// Only the owner has a pointer, and only while no callback is using it.
static IN_TEST: AtomicBool = AtomicBool::new(false);
#[thread_local]
static RUNNING: AtomicPtr<()> = AtomicPtr::new(core::ptr::null_mut());
static ROW: AtomicU32 = AtomicU32::new(0);
static STACK_LOW: AtomicUsize = AtomicUsize::new(0);
static STACK_HIGH: AtomicUsize = AtomicUsize::new(0);

impl Drop for Running<'_, '_, '_> {
    fn drop(&mut self) {
        // A suite can unwind instead of reaching _exit. Never leave its stack
        // pointer installed. The process is still a child, so fail closed.
        RUNNING.store(core::ptr::null_mut(), Ordering::Release);
    }
}

fn with_running<R>(f: impl FnOnce(&mut Running<'_, '_, '_>) -> R) -> Option<R> {
    let ptr = RUNNING.swap(core::ptr::null_mut(), Ordering::AcqRel);
    if ptr.is_null() {
        return None;
    }
    // SAFETY: child_main publishes its live local only to this thread, and
    // Drop clears it on unwind. Removing the pointer prevents reentrant
    // access until the callback's unique borrow ends.
    let result = f(unsafe { &mut *ptr.cast::<Running<'_, '_, '_>>() });
    RUNNING.store(ptr, Ordering::Release);
    Some(result)
}

fn unavailable() -> ! {
    write_all(2, b"blaze: test callback outside the test call, on another thread, or reentered\n");
    signal::exit_now(SETUP + 7)
}

#[cfg(test)]
#[test]
fn child_callbacks_require_an_exclusive_owner_thread_borrow() {
    struct TestSuite;
    impl Suite for TestSuite {
        fn spec(&self, row: u32) -> Spec<'_> {
            Spec { row, temp: "/tmp/child", env: &[], control: None }
        }
        fn call(&self, _: u32) {
            unreachable!("only the child callback state is exercised")
        }
        fn entered(&self, _: &mut cap::Vec<FnName>) using alloc: Alloc<'_> {
            let _ = alloc;
            unreachable!("no report is written")
        }
        fn control(&self, _: &str) -> Result<(), i32> {
            unreachable!("no control thread")
        }
    }

    let alloc = blaze_own::testing::heap().alloc();
    let suite = TestSuite;
    let mut child = Child::new(suite.spec(7), alloc).unwrap();
    // Drive the setup machine to the same state as child_main before publishing.
    while child.next().is_some() {}
    assert!(child.running());
    {
        let mut running = Running { child: &mut child, suite: &suite, alloc };
        RUNNING.store(core::ptr::from_mut(&mut running).cast::<()>(), Ordering::Release);
        let foreign = std::thread::spawn(|| with_running(|_| ())).join().unwrap();
        assert_eq!(foreign, None);
        assert_eq!(with_running(|_| with_running(|_| ())), Some(None));
        assert_eq!(with_running(|r| r.child.saw(Op::Random)), Some(Allowed::Go));
    }
    assert_eq!(with_running(|_| ()), None);
}

/// A fixed buffer `fmt::Write` writes into, for messages written with no allocation.
struct Line {
    bytes: [u8; 256],
    len: usize,
}

impl Line {
    fn say(args: fmt::Arguments<'_>) {
        let mut line = Self { bytes: [0; 256], len: 0 };
        if line.write_fmt(args).is_err() {
            write_all(2, b"blaze: incomplete diagnostic: ");
        }
        if let Some(bytes) = line.bytes.get(..line.len) {
            write_all(2, bytes);
        }
    }
}

impl fmt::Write for Line {
    fn write_str(&mut self, text: &str) -> fmt::Result {
        let rest = self.bytes.get_mut(self.len..).ok_or(fmt::Error)?;
        let truncated = text.len() > rest.len();
        for (dst, byte) in rest.iter_mut().zip(text.bytes()) {
            *dst = byte;
            self.len += 1;
        }
        if truncated { Err(fmt::Error) } else { Ok(()) }
    }
}

fn write_all(fd: c_int, mut bytes: &[u8]) {
    let fd = Fd::new(fd);
    while !bytes.is_empty() {
        match io::write(fd, bytes) {
            Ok(wrote) if wrote > 0 => {
                let Some(rest) = bytes.get(wrote..) else { return };
                bytes = rest;
            }
            Err(Errno::Intr) => continue,
            Ok(_) | Err(_) => {
                // The pipe's reader is gone (the zygote ended): nothing can hear this child.
                return;
            }
        }
    }
}

/// A step failed: says which on descriptor 2 and ends with `SETUP + step`.
fn setup_failed(row: u32, step: &Step<'_>, errno: i32) -> ! {
    Line::say(format_args!("blaze: test row {row}: could not make {}: errno {errno}\n", step.name()));
    // Ends this child at once: no atexit handler of the zygote's runs here.
    signal::exit_now(SETUP + step.index())
}

fn child_main<'a>(suite: &dyn Suite, row: u32, child: &mut Child<'_, 'a>, report: c_int, output: c_int, alloc: Alloc<'a>) -> ! {
    with alloc = alloc {
    // Never unwind into the copied zygote stack. The child takes over its
    // inherited descriptors and publishes pointers into env_keep. Drop
    // this guard before env_keep or any copied descriptor owner can run.
    struct ExitOnUnwind;
    impl Drop for ExitOnUnwind {
        fn drop(&mut self) {
            signal::exit_now(SETUP + 7)
        }
    }
    ROW.store(row, Ordering::Relaxed);
    // Kept on `child_main`'s stack until `_exit` so POSIX `environ` points at live memory
    // without leaking.
    let mut env_keep: Option<Environment<'a>> = None;
    let _exit_on_unwind = ExitOnUnwind;
    let mut temp_path = guard(cap::Vec::new(), alloc);
    loop {
        let Some(step) = child.next() else { break };
        let failed = match step {
            Step::OwnGroup => thread::set_process_group(0, 0).err().map(|err| i32::from(err.raw())),
            Step::Signals => signals(),
            Step::Descriptors => descriptors(report, output, alloc),
            Step::TempFolder { path } => {
                let Some(text) = c_text(path) else {
                    setup_failed(row, &step, i32::from(Errno::Overflow.raw()));
                };
                temp_path = guard(text, alloc);
                folder(temp_path.as_slice())
            }
            Step::Environment { vars, temp } => environment(vars, temp, alloc, &mut env_keep),
            Step::Sandbox { profile } => sandbox(profile, temp_path.as_slice(), alloc),
            Step::Control { socket } => suite.control(socket).err(),
            // The spec's row, the one forked for.
            Step::Call { .. } => break,
        };
        if let Some(errno) = failed {
            setup_failed(row, &step, errno);
        }
    }
    let mut running = Running { child, suite, alloc };
    RUNNING.store(core::ptr::from_mut(&mut running).cast::<()>(), Ordering::Release);
    IN_TEST.store(true, Ordering::Release);
    suite.call(row);
    end(Ending::Returned)
    }
}

/// The test's panic: its message and place, reported once; the child ends. Called by the
/// program's panic path in a test child.
pub fn panicked(message: &str, at: Option<Place>) -> ! {
    end(Ending::Panicked { message, at })
}

/// What a recording wrapper calls before each operation it wraps, in a test child. A refusal
/// ends the test at once, as refused; so only [`Allowed::Go`] returns. In the zygote (no test
/// running) nothing is a test's and every call goes.
pub fn observe(op: Op<'_>) -> Allowed {
    if !IN_TEST.load(Ordering::Acquire) {
        return Allowed::Go;
    }
    match with_running(|running| running.child.saw(op)) {
        Some(Allowed::Go) => Allowed::Go,
        Some(Allowed::Stop) => end(Ending::Returned),
        None => unavailable(),
    }
}

fn end(ending: Ending<'_>) -> ! {
    // Exit inside the borrow so a terminal report never republishes the
    // pointer. Only an unavailable borrow can return to this function.
    let _: Option<()> = with_running(|running| signal::exit_now(write_report(running, ending)));
    unavailable()
}

fn write_report(running: &mut Running<'_, '_, '_>, ending: Ending<'_>) -> i32 {
    // exit_now skips destructors, so finish the scratch scope before either exit.
    let report = with alloc = running.alloc {
        let mut entered = guard(cap::Vec::new(), running.alloc);
        running.suite.entered(&mut entered.get_mut().0);
        running.child.report(ending, entered.as_mut_slice(), running.alloc)
    };
    match report {
        Ok(bytes) => {
            write_all(3, bytes.as_slice());
            0
        }
        Err(error) => {
            Line::say(format_args!("blaze: test row {}: no report: {error}\n", ROW.load(Ordering::Relaxed)));
            SETUP + 7
        }
    }
}

/// `SIGQUIT`: this thread's return addresses, as one `Stacks` message on descriptor 3.
extern "C" fn on_stacks(_: c_int) {
    preserving_errno(write_stacks);
}

fn write_stacks() {
    let (low, high) = (STACK_LOW.load(Ordering::Relaxed), STACK_HIGH.load(Ordering::Relaxed));
    let mut frames = [0u64; FRAMES_CAP];
    let mut count = 0;
    let bounds = sample::Bounds { low: crate::wide(low), high: crate::wide(high) };
    let mut fp = crate::wide(sys::frame_pointer());
    for frame in &mut frames {
        if sample::frame_ret_address(fp, bounds).is_none() {
            break;
        }
        // A plausible frame pointer can still name unmapped or uninitialized
        // storage. Only consume a whole record copied by the kernel.
        let Some(record) = sample::read_word::<16>(fp) else { break };
        let [next, back] = record.as_chunks::<8>().0 else { break };
        let next = u64::from_ne_bytes(*next);
        let back = u64::from_ne_bytes(*back);
        if back == 0 {
            break;
        }
        *frame = back;
        count += 1;
        if next <= fp {
            break;
        }
        fp = next;
    }
    let mut message = [0u8; STACKS_CAP];
    let Some(stack) = frames.get(..count) else { return };
    if let Ok(len) = wire::encode_stacks_into(ROW.load(Ordering::Relaxed), stack, &mut message) {
        if let Some(bytes) = message.get(..len) {
            write_all(3, bytes);
        }
    }
}

fn signals() -> Option<i32> {
    for number in 1..32 {
        if number == signal::SIGKILL || number == signal::SIGSTOP {
            continue;
        }
        if let Err(err) = signal::reset_default(number) {
            return Some(i32::from(err.raw()));
        }
    }
    if let Err(err) = signal::set_mask(signal::SIG_SETMASK, &signal::SIGSET_EMPTY) {
        return Some(i32::from(err.raw()));
    }
    let (low, high) = match sys::stack() {
        Ok(bounds) => bounds,
        Err(err) => return Some(err.errno),
    };
    STACK_LOW.store(low, Ordering::Relaxed);
    STACK_HIGH.store(high, Ordering::Relaxed);
    None
}

fn descriptors(report: c_int, output: c_int, alloc: Alloc<'_>) -> Option<i32> {
    // Move report/output above 3 first so no target fd (0..=3) is clobbered before it is copied.
    // `into_raw` transfers ownership to `close_above_three` below (so opening `/dev/null` at fd 0
    // is never dropped closed).
    let report = match io::dup_at_least(Fd::new(report), 4, true) {
        Ok(fd) => fd.into_raw(),
        Err(err) => return Some(i32::from(err.raw())),
    };
    let output = match io::dup_at_least(Fd::new(output), 4, true) {
        Ok(fd) => fd.into_raw(),
        Err(err) => return Some(i32::from(err.raw())),
    };
    let null = match io::open(Path::new(c"/dev/null"), io::OpenFlags::READ | io::OpenFlags::CLOSE_ON_EXEC, 0) {
        Ok(fd) => fd.into_raw(),
        Err(err) => return Some(i32::from(err.raw())),
    };
    for (from, to) in [(null, 0), (output, 1), (output, 2), (report, 3)] {
        if let Err(err) = io::dup2(Fd::new(from), Fd::new(to)) {
            return Some(i32::from(err.raw()));
        }
        // dup2 clears CLOEXEC except on a self-copy. Only stdin/stdout/stderr
        // survive exec: a subprocess must not keep the report writer alive.
        if to == 3 || from == to {
            if let Err(err) = io::set_close_on_exec(Fd::new(to), to == 3) {
                return Some(i32::from(err.raw()));
            }
        }
    }
    // Only now is fd 3 the report pipe. An earlier SIGQUIT must never
    // write a stack packet to an unrelated inherited descriptor.
    let mut action = signal::sigaction::DEFAULT;
    let handler: extern "C" fn(c_int) = on_stacks;
    // SAFETY: handler is typed as a thin C function pointer.
    action.sa_sigaction = usize::from_ne_bytes(unsafe { crate::fn_address(handler) }.to_ne_bytes());
    action.sa_flags = signal::SA_RESTART;
    // SAFETY: permanent single-argument C handler with no SA_SIGINFO.
    // It uses atomics, kernel copies, fixed stack storage and write.
    if let Err(err) = unsafe { signal::set_action(signal::SIGQUIT, &action) } {
        return Some(i32::from(err.raw()));
    }
    close_above_three(alloc)
}

/// Closes every descriptor above 3: the zygote's ends of its other children's pipes, its
/// self-pipe, its socket.
fn close_above_three(alloc: Alloc<'_>) -> Option<i32> {
    #[cfg(target_os = "linux")]
    {
        let _ = alloc;
        return blaze_sys::linux::slot::CloseRange::Call
            .close_from(4, &mut [])
            .err()
            .map(|err| i32::from(err.raw()));
    }
    #[cfg(target_os = "macos")]
    {
        with alloc = alloc {
        let pid = thread::getpid();
        // proc_fd_list_capacity already includes slack and fits the
        // signed byte count accepted by proc_list_fds.
        let room = match thread::proc_fd_list_capacity(pid) {
            Ok(n) => n,
            Err(err) => return Some(i32::from(err.raw())),
        };
        let mut list = guard(cap::Vec::with_capacity(room), alloc);
        for _ in 0..room {
            list.get_mut().0.push(thread::proc_fdinfo { proc_fd: -1, proc_fdtype: 0 });
        }
        let got = match thread::proc_list_fds(pid, list.as_mut_slice()) {
            Ok(n) => n,
            Err(err) => return Some(i32::from(err.raw())),
        };
        if got >= room {
            return Some(i32::from(Errno::Overflow.raw()));
        }
        for one in list.as_slice().iter().take(got) {
            if one.proc_fd > 3 {
                // SAFETY: the single-threaded child owns each listed fd
                // once. Signals have been reset, and ExitOnUnwind prevents
                // copied parent guards from ever closing the same numbers.
                let fd = unsafe { io::OwnedFd::from_raw(one.proc_fd) };
                if let Err(err) = io::close(fd) {
                    return Some(i32::from(err.raw()));
                }
            }
        }
        return None;
        }
    }
}

/// A NUL-terminated copy of `text` in `alloc`.
fn c_text(text: &str) -> Option<cap::Vec<u8>> using alloc: Alloc<'_> {
    let size = text.len().checked_add(1).filter(|n| *n <= isize::MAX.cast_unsigned())?;
    let mut out = cap::Vec::with_capacity(size);
    out.extend_from_slice(text.as_bytes());
    out.push(0);
    Some(out)
}

fn folder(path: &[u8]) -> Option<i32> {
    let Ok(cstr) = core::ffi::CStr::from_bytes_with_nul(path) else {
        return Some(i32::from(Errno::Inval.raw()));
    };
    proc::make_dir_mode(Path::new(cstr), 0o700).err().map(|err| i32::from(err.raw()))
}

fn environment<'a>(
    vars: &[(&str, &str)],
    temp: &str,
    alloc: Alloc<'a>,
    keep: &mut Option<Environment<'a>>,
) -> Option<i32> {
    with alloc = alloc {
    // TMPDIR adds one line and the C pointer table has a trailing null.
    let Some(slots) = vars.len().checked_add(2) else {
        return Some(i32::from(Errno::Overflow.raw()));
    };
    if core::alloc::Layout::array::<Guarded<'a, cap::Vec<u8>>>(slots - 1).is_err()
        || core::alloc::Layout::array::<*mut c_char>(slots).is_err()
    {
        return Some(i32::from(Errno::Overflow.raw()));
    }
    let mut lines = Covariant::new(cap::Vec::with_capacity(slots - 1), alloc);
    let mut texts = guard(cap::Vec::with_capacity(slots), alloc);
    for (name, value) in vars.iter().copied().chain([("TMPDIR", temp)]) {
        let size = name.len().checked_add(value.len()).and_then(|n| n.checked_add(2));
        let Some(size) = size.filter(|n| *n <= isize::MAX.cast_unsigned()) else {
            return Some(i32::from(Errno::Overflow.raw()));
        };
        let mut line = guard(cap::Vec::with_capacity(size), alloc);
        line.get_mut().0.extend_from_slice(name.as_bytes());
        line.get_mut().0.push(b'=');
        line.get_mut().0.extend_from_slice(value.as_bytes());
        line.get_mut().0.push(0);
        texts.get_mut().0.push(line.get_mut().0.as_mut_ptr().cast::<c_char>());
        lines.get_mut().0.push(line);
    }
    texts.get_mut().0.push(core::ptr::null_mut());
    let kept = keep.insert(Environment { _lines: lines, texts });
    let table = kept.texts.get_mut().0.as_mut_ptr();
    #[cfg(target_os = "macos")]
    // SAFETY: _NSGetEnviron supplies the writable process slot. Only
    // this thread exists. ExitOnUnwind keeps the null-terminated table
    // and NUL-terminated strings alive through process exit.
    unsafe {
        *proc::_NSGetEnviron() = table;
    }
    #[cfg(target_os = "linux")]
    {
        // SAFETY: single-threaded setup owns environ. The null-terminated
        // table and strings survive through _exit, including on unwind.
        unsafe { environ = table };
    }
    None
    }
}

fn sandbox(profile: &str, temp: &[u8], alloc: Alloc<'_>) -> Option<i32> {
    #[cfg(target_os = "macos")]
    {
        with alloc = alloc {
        let _ = temp;
        let Some(text) = c_text(profile) else {
            return Some(i32::from(Errno::Overflow.raw()));
        };
        let text = guard(text, alloc);
        let Ok(c_profile) = core::ffi::CStr::from_bytes_with_nul(text.as_slice()) else {
            return Some(i32::from(Errno::Inval.raw()));
        };
        let mut why = [0; 4096];
        // SAFETY: this single-threaded fork child requests confinement
        // for its entire remaining lifetime, before starting control.
        if let Err(refused) = unsafe { blaze_sys::seatbelt::apply_to_self(c_profile, &mut why) } {
            // Seatbelt supplies a diagnostic, not a POSIX errno.
            Line::say(format_args!("blaze: test row {}: Seatbelt refused the sandbox profile", ROW.load(Ordering::Relaxed)));
            if !refused.said.is_empty() {
                write_all(2, b": ");
                write_all(2, refused.said);
            }
            write_all(2, b"\n");
            signal::exit_now(SETUP + Step::Sandbox { profile }.index())
        }
        return None;
        }
    }
    #[cfg(target_os = "linux")]
    {
        let _ = (profile, alloc);
        let Ok(temp_c) = core::ffi::CStr::from_bytes_with_nul(temp) else {
            return Some(i32::from(Errno::Inval.raw()));
        };
        match blaze_sys::linux::confine::enter_test_sandbox(temp_c, &[], None, None) {
            Ok(_) => None,
            Err(blaze_sys::linux::confine::TestConfineError::AbiTooOld { .. }) => Some(i32::from(Errno::NoSys.raw())),
            Err(err) => Some(i32::from(err.raw_errno())),
        }
    }
}
