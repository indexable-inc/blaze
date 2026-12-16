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
//! timeout; every wake reaps with `waitpid(WNOHANG)` until none is left. Each result goes to
//! `sink` as it is decided, in the order the runs ended, with its row.
//!
//! In a child, the panic path calls [`panicked`] and the launcher's recording wrappers call
//! [`observe`]. Only the thread calling the test can borrow its machine and allocator.
//! A nested or foreign-thread callback fails the child without touching either.
//!
//! Platform facts this rests on, each to verify by a test (fork_smoke runs them on the host):
//! `sandbox_init` with flags 0 compiles a profile's text and applies it to this process, after
//! a fork and while it is one thread (libsystem_sandbox; public but deprecated; Nix's macOS
//! sandbox calls it so); `proc_pidinfo(PROC_PIDTASKINFO)`'s `pti_threadnum` counts this
//! process's threads; `PROC_PIDLISTFDS` lists its descriptors; a frame-pointer walk from a
//! signal handler crosses `_sigtramp`'s frame into the interrupted code; a Rust program built
//! with std loads no system framework. Linux: the test sandbox (namespaces, Landlock, seccomp as
//! blaze-proc-macro native_sandbox.rs makes them) is not built here, so [`run`] stops on Linux
//! with [`DriverError::NoSandbox`] (rule 9: where no sandbox can be made, blaze stops).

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
use crate::sys;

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
            Ok(at) => Ok(Nanos((at.sec as u64).saturating_mul(1_000_000_000).saturating_add(at.nsec as u64))),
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
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum DriverError<'s> {
    Pool(PoolError),
    Fork(ForkError),
    Spec { row: u32, error: ChildError<'s> },
    Call { call: &'static str, errno: i32, row: Option<u32> },
    /// A system framework is loaded: its state does not survive a fork (zygote.rs, "macOS").
    Framework { image: &'static str },
    /// No test sandbox is built for this platform.
    NoSandbox { platform: &'static str },
}

impl fmt::Display for DriverError<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            DriverError::Pool(error) => write!(f, "{error}"),
            DriverError::Fork(error) => write!(f, "{error}"),
            DriverError::Spec { row, error } => write!(f, "test row {row}: {error}"),
            DriverError::Call { call, errno, row: Some(row) } => write!(f, "test row {row}: `{call}` failed: errno {errno}"),
            DriverError::Call { call, errno, row: None } => write!(f, "the test zygote's `{call}` failed: errno {errno}"),
            DriverError::Framework { image } => write!(
                f,
                "the test program loads {image}; a system framework's threads and Mach ports do not survive a fork, \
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

extern "C" fn on_child(_: c_int) {
    // Retry EINTR. A full pipe already holds a wake, so EAGAIN loses nothing.
    signal_write(WAKE.load(Ordering::Relaxed), &[1]);
}

fn signal_write(fd: c_int, bytes: &[u8]) {
    // Darwin's write goes through libc. Save the entire interrupted C int,
    // even when it holds a value outside Errno's range. Linux uses raw syscalls.
    #[cfg(target_os = "macos")]
    let cell = signal::errno_ptr();
    #[cfg(target_os = "macos")]
    // SAFETY: this is the interrupted thread's live, aligned errno cell.
    let saved = unsafe { cell.read() };
    write_all(fd, bytes);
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
        signal_write(write.fd().raw(), &[1]);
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
        return Ok(info.pti_threadnum.max(0) as u32);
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
        let text = &buf[..len];
        let Some(close) = text.iter().rposition(|byte| *byte == b')') else {
            return Err(DriverError::Call { call: "parse /proc/self/stat", errno: 0, row: None });
        };
        let Some(field) = text[close + 1..].split(|byte| *byte == b' ').filter(|part| !part.is_empty()).nth(17) else {
            return Err(DriverError::Call { call: "parse /proc/self/stat", errno: 0, row: None });
        };
        let mut count = 0u32;
        for digit in field {
            if !digit.is_ascii_digit() {
                return Err(DriverError::Call { call: "parse /proc/self/stat", errno: 0, row: None });
            }
            count = count.saturating_mul(10).saturating_add(u32::from(digit - b'0'));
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
            // SAFETY: `index` is below the count read above (images are only added); dyld keeps
            // each returned name NUL-terminated for the process's life.
            let name = unsafe { thread::_dyld_get_image_name(index) };
            if name.is_null() {
                continue;
            }
            // SAFETY: non-null, NUL-terminated, kept for the process's life (above).
            let name: &'static core::ffi::CStr = unsafe { core::ffi::CStr::from_ptr(name) };
            let bytes = name.to_bytes();
            let framework = |marker: &[u8]| bytes.windows(marker.len()).any(|window| window == marker);
            if framework(b"/System/Library/Frameworks/") || framework(b"/System/Library/PrivateFrameworks/") {
                let image = core::str::from_utf8(bytes).unwrap_or("a system framework");
                return Err(DriverError::Framework { image });
            }
        }
    }
    Ok(())
}

fn pipe<'s>(row: Option<u32>) -> Result<[io::OwnedFd; 2], DriverError<'s>> {
    let (read, write) = io::pipe().map_err(|err| sys_err("pipe", err, row))?;
    parent_end(read.fd(), row)?;
    Ok([read, write])
}

fn parent_end<'s>(fd: Fd, row: Option<u32>) -> Result<(), DriverError<'s>> {
    io::set_close_on_exec(fd, true)
        .and_then(|()| io::set_nonblocking(fd, true))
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
        let slot = match stream {
            Stream::Report => &mut self.report,
            Stream::Output => &mut self.output,
        };
        let fd = slot.as_ref().expect("each open stream is polled once").fd();
        for _ in 0..16 {
            match io::read(fd, buf) {
                Ok(0) => {
                    *slot = None;
                    return consume(&[]).map_err(DriverError::Pool);
                }
                Ok(n) => consume(&buf[..n]).map_err(DriverError::Pool)?,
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
            pipes.push(Pipes { row, child, report: None, output: Some(fd) });
        }
        pool.exited(ChildId(24), Status::Exited { code: 0 }, Nanos(2), &mut effects).unwrap();
        pool.tick(Nanos(2).after(blaze_run::zygote::GRACE), &mut effects);
        let finished = pool.next_finished().unwrap();
        Pipes::retire(&mut pipes, finished.row);
        assert_eq!(pipes.len(), 1);
        assert_eq!(pipes[0].child, ChildId(25));
        assert_eq!(pipes[0].streams().count(), 1);
    }
}

/// The self-pipe and the `SIGCHLD` handler that writes it, for one [`run`]; dropping it puts
/// the default disposition back and closes both ends.
struct Wake {
    ends: [io::OwnedFd; 2],
}

impl Wake {
    fn new<'s>() -> Result<Wake, DriverError<'s>> {
        let ends = pipe(None)?;
        parent_end(ends[1].fd(), None)?;
        let wake = Wake { ends };
        WAKE.store(wake.ends[1].fd().raw(), Ordering::Relaxed);
        let mut action = signal::sigaction::DEFAULT;
        action.sa_sigaction = on_child as extern "C" fn(c_int) as usize;
        action.sa_flags = signal::SA_RESTART | signal::SA_NOCLDSTOP;
        // SAFETY: the handler only writes one byte to a non-blocking pipe (async-signal-safe).
        unsafe { signal::set_action(signal::SIGCHLD, &action) }
            .map_err(|err| sys_err("sigaction(SIGCHLD)", err, None))?;
        Ok(wake)
    }
}

impl Drop for Wake {
    fn drop(&mut self) {
        // SAFETY: restore default disposition first, so no handler writes a closed descriptor.
        let _ = unsafe { signal::set_handler(signal::SIGCHLD, signal::SIG_DFL) };
        WAKE.store(-1, Ordering::Relaxed);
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
    no_frameworks()?;
    with alloc = alloc {
    let mut pool = Pool::new(width, alloc).map_err(DriverError::Pool)?;
    for one in asked {
        pool.ask(one.row, one.test, one.budget).map_err(DriverError::Pool)?;
    }
    let wake_guard = Wake::new()?;
    let wake = wake_guard.ends[0].fd();

    let mut gate = Gate::new();
    let mut effects = guard(cap::Vec::<Effect>::new(), alloc);
    let mut pipes = guard(cap::Vec::new(), alloc);
    let mut polled = guard(cap::Vec::new(), alloc);
    let mut sources = guard(cap::Vec::new(), alloc);
    let mut buf = [0u8; 64 * 1024];
    loop {
        let now = read_clock(clock)?;
        pool.tick(now, &mut effects);
        pool.pump(&mut effects);
        let mut at = 0;
        while at < effects.len() {
            match effects[at] {
                Effect::Fork { row } => {
                    let made = fork_one(suite, row, &mut gate, alloc)?;
                    pool.forked(row, made.child, read_clock(clock)?).map_err(DriverError::Pool)?;
                    pipes.push(made);
                }
                Effect::Stacks { child } => {
                    // Signal to a child of ours; ESRCH (already gone) changes nothing.
                    let _ = signal::kill(child.0 as pid_t, signal::SIGQUIT);
                }
                Effect::Kill { child } => {
                    // Our child's process group (its pid, set by both sides before any test code
                    // ran), through blaze-sys's one group kill (D177). A group already gone
                    // (ESRCH) is the end the kill asks for; any other answer is named.
                    #[cfg(target_os = "linux")]
                    let killed = blaze_sys::linux::kill_group(child.0 as i32, 9);
                    #[cfg(target_os = "macos")]
                    let killed = blaze_sys::seatbelt::kill_group(child.0 as i32, 9);
                    match killed {
                        Ok(()) | Err(Errno::Srch) => {}
                        Err(errno) => return Err(DriverError::Call { call: "kill_group", errno: i32::from(errno.raw()), row: None }),
                    }
                }
            }
            at += 1;
        }
        effects.clear();
        while let Some(finished) = pool.next_finished() {
            Pipes::retire(&mut pipes, finished.row);
            sink(&finished);
        }
        if pool.idle() {
            return Ok(());
        }

        polled.clear();
        sources.clear();
        polled.push(io::PollFd::new(wake, io::PollEvents::IN));
        sources.push(None);
        // Pipe indices stay valid until compaction after this poll batch.
        for (index, one) in pipes.iter().enumerate() {
            for (stream, fd) in one.streams() {
                polled.push(io::PollFd::new(fd, io::PollEvents::IN));
                sources.push(Some((index, stream)));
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
        for (slot, &source) in polled.iter().zip(sources.iter()) {
            if slot.found() == io::PollEvents::NONE {
                continue;
            }
            let Some((index, stream)) = source else {
                // Drains the non-blocking self-pipe into `buf`.
                while matches!(io::read(wake, &mut buf), Ok(n) if n > 0) {}
                continue;
            };
            let one = &mut pipes[index];
            let child = one.child;
            one.read_ready(stream, &mut buf, |bytes| {
                if bytes.is_empty() {
                    pool.closed(child, stream, now)
                } else {
                    pool.bytes(child, stream, bytes, now, &mut effects)
                }
            })?;
        }
        let mut kept = 0;
        for at in 0..pipes.len() {
            if pipes[at].report.is_some() || pipes[at].output.is_some() {
                pipes.swap(kept, at);
                kept += 1;
            }
        }
        pipes.truncate(kept);
        loop {
            let reaped = match proc::wait_pid(-1, proc::WaitFlags::NO_HANG) {
                Ok(Some(reaped)) => reaped,
                Ok(None) | Err(Errno::Child) => break,
                Err(err) => return Err(sys_err("waitpid", err, None)),
            };
            let (pid, raw_status) = reaped;
            let status = if let Some(code) = raw_status.exit_code() {
                Status::Exited { code }
            } else if let Some(number) = raw_status.signal() {
                Status::Signaled { number }
            } else {
                return Err(DriverError::Call { call: "waitpid: a status neither exited nor signaled", errno: raw_status.0, row: None });
            };
            // A child can exit during the pipe drain, after both the poll
            // timestamp and its deadline. Give the pool the actual reap time.
            pool.exited(ChildId(pid as u32), status, read_clock(clock)?, &mut effects).map_err(DriverError::Pool)?;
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
) -> Result<Pipes, DriverError<'s>> {
    let mut child = Child::new(suite.spec(row), alloc).map_err(|error| DriverError::Spec { row, error })?;
    let [report, report_write] = pipe(Some(row))?;
    let [output, output_write] = pipe(Some(row))?;
    let proof = gate.check(threads()?).map_err(DriverError::Fork)?;
    let pid = fork(proof, row)?;
    if pid == 0 {
        // The child. The zygote's descriptors (its self-pipe, the other children's pipes, the
        // read ends here) are closed by the descriptors step: every one above 3.
        child_main(suite, row, &mut child, report_write.fd().raw(), output_write.fd().raw(), alloc);
    }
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
    Ok(Pipes { row, child: ChildId(pid as u32), report: Some(report), output: Some(output) })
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
        RUNNING.store((&mut running as *mut Running<'_, '_, '_>).cast::<()>(), Ordering::Release);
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

impl fmt::Write for Line {
    fn write_str(&mut self, text: &str) -> fmt::Result {
        let take = text.len().min(self.bytes.len() - self.len);
        self.bytes[self.len..self.len + take].copy_from_slice(&text.as_bytes()[..take]);
        self.len += take;
        Ok(())
    }
}

fn write_all(fd: c_int, mut bytes: &[u8]) {
    let fd = Fd::new(fd);
    while !bytes.is_empty() {
        match io::write(fd, bytes) {
            Ok(wrote) if wrote > 0 => bytes = &bytes[wrote..],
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
    let mut line = Line { bytes: [0; 256], len: 0 };
    let _ = writeln!(line, "blaze: test row {row}: could not make {}: errno {errno}", step.name());
    write_all(2, &line.bytes[..line.len]);
    // Ends this child at once: no atexit handler of the zygote's runs here.
    signal::exit_now(SETUP + step.index())
}

fn child_main<'a>(suite: &dyn Suite, row: u32, child: &mut Child<'_, 'a>, report: c_int, output: c_int, alloc: Alloc<'a>) -> ! {
    with alloc = alloc {
    ROW.store(row, Ordering::Relaxed);
    // Kept on `child_main`'s stack until `_exit` so POSIX `environ` points at live memory
    // without leaking.
    let mut env_keep: Option<Environment<'a>> = None;
    let mut temp_path = guard(cap::Vec::new(), alloc);
    loop {
        let Some(step) = child.next() else { break };
        let failed = match step {
            Step::OwnGroup => thread::set_process_group(0, 0).err().map(|err| i32::from(err.raw())),
            Step::Signals => signals(),
            Step::Descriptors => descriptors(report, output, alloc),
            Step::TempFolder { path } => {
                temp_path = guard(c_text(path), alloc);
                folder(path, alloc)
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
    RUNNING.store((&mut running as *mut Running<'_, '_, '_>).cast::<()>(), Ordering::Release);
    IN_TEST.store(true, Ordering::Release);
    suite.call(row);
    let _ = &env_keep;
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
        running.suite.entered(&mut entered);
        running.child.report(ending, entered.as_mut_slice(), running.alloc)
    };
    match report {
        Ok(bytes) => {
            write_all(3, bytes.as_slice());
            0
        }
        Err(error) => {
            let mut line = Line { bytes: [0; 256], len: 0 };
            let _ = writeln!(line, "blaze: test row {}: no report: {error}", ROW.load(Ordering::Relaxed));
            write_all(2, &line.bytes[..line.len]);
            SETUP + 7
        }
    }
}

/// `SIGQUIT`: this thread's return addresses, as one `Stacks` message on descriptor 3.
extern "C" fn on_stacks(_: c_int) {
    let (low, high) = (STACK_LOW.load(Ordering::Relaxed), STACK_HIGH.load(Ordering::Relaxed));
    let mut frames = [0u64; FRAMES_CAP];
    let mut count = 0;
    let mut fp = sys::frame_pointer();
    while count < FRAMES_CAP && fp >= low && fp.saturating_add(16) <= high && fp % 8 == 0 {
        // SAFETY: `fp` is 8-aligned and its two words lie inside the test thread's stack,
        // whose bounds were read before the test started; a frame record is the caller's frame
        // pointer and then the return address. A signal that lands on another thread fails
        // the bounds check and gives no frames.
        let (next, back) = unsafe { (*(fp as *const usize), *((fp + 8) as *const usize)) };
        if back == 0 {
            break;
        }
        frames[count] = back as u64;
        count += 1;
        if next <= fp {
            break;
        }
        fp = next;
    }
    let mut message = [0u8; STACKS_CAP];
    if let Ok(len) = wire::encode_stacks_into(ROW.load(Ordering::Relaxed), &frames[..count], &mut message) {
        signal_write(3, &message[..len]);
    }
}

fn signals() -> Option<i32> {
    for number in 1..32 {
        if number == signal::SIGKILL || number == signal::SIGSTOP {
            continue;
        }
        // SAFETY: a default disposition for a valid signal number.
        if let Err(err) = unsafe { signal::set_handler(number, signal::SIG_DFL) } {
            return Some(i32::from(err.raw()));
        }
    }
    if let Err(err) = signal::set_mask(signal::SIG_SETMASK, &signal::SIGSET_EMPTY) {
        return Some(i32::from(err.raw()));
    }
    let Ok((low, high)) = sys::stack() else { return Some(0) };
    STACK_LOW.store(low, Ordering::Relaxed);
    STACK_HIGH.store(high, Ordering::Relaxed);
    let mut action = signal::sigaction::DEFAULT;
    action.sa_sigaction = on_stacks as extern "C" fn(c_int) as usize;
    action.sa_flags = signal::SA_RESTART;
    // SAFETY: `on_stacks` allocates nothing and takes no lock (async-signal-safe).
    if let Err(err) = unsafe { signal::set_action(signal::SIGQUIT, &action) } {
        return Some(i32::from(err.raw()));
    }
    None
}

fn descriptors(report: c_int, output: c_int, alloc: Alloc<'_>) -> Option<i32> {
    // Move report/output above 3 first so no target fd (0..=3) is clobbered before it is copied.
    // `into_raw` transfers ownership to `close_above_three` below (so opening `/dev/null` at fd 0
    // is never dropped closed).
    let report = match io::dup_at_least(Fd::new(report), 4, false) {
        Ok(fd) => fd.into_raw(),
        Err(err) => return Some(i32::from(err.raw())),
    };
    let output = match io::dup_at_least(Fd::new(output), 4, false) {
        Ok(fd) => fd.into_raw(),
        Err(err) => return Some(i32::from(err.raw())),
    };
    let null = match io::open(Path::new(c"/dev/null"), io::OpenFlags::READ, 0) {
        Ok(fd) => fd.into_raw(),
        Err(err) => return Some(i32::from(err.raw())),
    };
    for (from, to) in [(null, 0), (output, 1), (output, 2), (report, 3)] {
        if let Err(err) = io::dup2(Fd::new(from), Fd::new(to)) {
            return Some(i32::from(err.raw()));
        }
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
        let need = match thread::proc_fd_list_capacity(pid) {
            Ok(n) => n,
            Err(err) => return Some(i32::from(err.raw())),
        };
        let room = need.saturating_add(16);
        let mut list = guard(cap::Vec::with_capacity(room), alloc);
        for _ in 0..room {
            list.push(thread::proc_fdinfo { proc_fd: -1, proc_fdtype: 0 });
        }
        let got = match thread::proc_list_fds(pid, list.as_mut_slice()) {
            Ok(n) => n,
            Err(err) => return Some(i32::from(err.raw())),
        };
        for one in &list[..got] {
            if one.proc_fd > 3 {
                // SAFETY: a descriptor the kernel's list says this process holds above 3.
                let _ = io::close(unsafe { io::OwnedFd::from_raw(one.proc_fd) });
            }
        }
        return None;
        }
    }
}

/// A NUL-terminated copy of `text` in `alloc`.
fn c_text(text: &str) -> cap::Vec<u8> using alloc: Alloc<'_> {
    let mut out = cap::Vec::with_capacity(text.len() + 1);
    out.extend_from_slice(text.as_bytes());
    out.push(0);
    out
}

fn folder(path: &str, alloc: Alloc<'_>) -> Option<i32> {
    with alloc = alloc {
    let path = guard(c_text(path), alloc);
    let Ok(cstr) = core::ffi::CStr::from_bytes_with_nul(path.as_slice()) else {
        return Some(i32::from(Errno::Inval.raw()));
    };
    proc::make_dir_mode(Path::new(cstr), 0o700).err().map(|err| i32::from(err.raw()))
    }
}

fn environment<'a>(
    vars: &[(&str, &str)],
    temp: &str,
    alloc: Alloc<'a>,
    keep: &mut Option<Environment<'a>>,
) -> Option<i32> {
    with alloc = alloc {
    let mut lines = Covariant::new(cap::Vec::with_capacity(vars.len() + 1), alloc);
    let mut texts = guard(cap::Vec::with_capacity(vars.len() + 2), alloc);
    for (name, value) in vars.iter().copied().chain([("TMPDIR", temp)]) {
        let mut line = guard(cap::Vec::with_capacity(name.len() + value.len() + 2), alloc);
        line.extend_from_slice(name.as_bytes());
        line.push(b'=');
        line.extend_from_slice(value.as_bytes());
        line.push(0);
        texts.push(line.as_mut_ptr().cast::<c_char>());
        lines.get_mut().0.push(line);
    }
    texts.push(core::ptr::null_mut());
    let kept = keep.insert(Environment { _lines: lines, texts });
    let table = kept.texts.get_mut().0.as_mut_ptr();
    // SAFETY: the process is one thread; `table` and every entry live in `keep` on `child_main`'s
    // diverging stack frame until `_exit`.
    #[cfg(target_os = "macos")]
    unsafe {
        *proc::_NSGetEnviron() = table;
    }
    #[cfg(target_os = "linux")]
    {
        // SAFETY: as above.
        unsafe { environ = table };
    }
    None
    }
}

#[cfg(target_os = "macos")]
unsafe extern "C" {
    /// libsystem_sandbox: applies a Seatbelt profile's text (flags 0) to this process; public,
    /// deprecated, and what Nix's macOS sandbox calls between fork and exec. Its symbol is
    /// checked by fork_smoke's run.
    fn sandbox_init(profile: *const c_char, flags: u64, errorbuf: *mut *mut c_char) -> c_int;
}

fn sandbox(profile: &str, temp: &[u8], alloc: Alloc<'_>) -> Option<i32> {
    #[cfg(target_os = "macos")]
    {
        with alloc = alloc {
        let _ = temp;
        let text = guard(c_text(profile), alloc);
        let mut error: *mut c_char = core::ptr::null_mut();
        // SAFETY: a NUL-terminated profile in a live buffer; the process is one thread.
        let refused = unsafe { sandbox_init(text.as_ptr().cast::<c_char>(), 0, &mut error) };
        if refused != 0 {
            if !error.is_null() {
                // SAFETY: Seatbelt's NUL-terminated message.
                let said = unsafe { core::ffi::CStr::from_ptr(error) };
                write_all(2, b"blaze: the test sandbox's profile was refused: ");
                write_all(2, said.to_bytes());
                write_all(2, b"\n");
            }
            return Some(refused);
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
