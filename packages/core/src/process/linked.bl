//! A process started linked to its parent: given descriptors of the parent's (a socket on its
//! descriptor 3, as the test zygote and the run parent hand their child), leading a process
//! group of its own, waited for by a deadline and ended with all it started by one signal to
//! the group. On Linux and macOS the native spawn path starts it and lists it among
//! the children not reaped ([`super::unreaped`]) from its start to its reap.
//!
//! What it does not do is refused by name ([`LinkOp`]): a sandbox (`Sandbox::On`: the
//! sandbox's helper joins this surface later, never by starting the program outside it), a
//! memory limit, and input written to its standard input. Its standard input is `/dev/null`;
//! its standard output and error are pipes given to the caller once, with the child
//! ([`Piped`]), to read: unread, a pipe fills and the child blocks on its next write.
//!
//! Its end is a fact of its type: a wait gives [`Waited::Ended`] with its [`Exit`] (the child
//! taken, reaped) or [`Waited::Running`] with the child back; a kill takes the child and gives
//! its [`Exit`]. No value says "ended" of a child still running.
//!
//! Waits: on Linux [`crate::wait::exited`] (the thread's wait ring, or a pidfd), on macOS a
//! kqueue holding `EVFILT_PROC`/`NOTE_EXIT` for the pid, waited on through
//! [`crate::wait::until`]; both by the deadline asked, never forever, and both leave the child
//! unreaped until [`super::reap`], so its pid (and its group's id) is no one else's until then.

#[cfg(all(test, any(target_os = "linux", target_os = "macos")))]
mod tests;

/// The parent's end of a socket pair given to the child as descriptor 3, read and written by
/// deadline in whole length-prefixed messages.
pub mod channel;
/// The start every linked child goes through: streams, argv[0], the kill at the parent's death.
#[cfg(any(target_os = "linux", target_os = "macos"))]
pub mod run;

// TODO: Migrate blaze-core's borrowed and owned descriptors together to blaze_sys::{Fd, OwnedFd}.
pub use std::os::fd::BorrowedFd;
use std::{
    io,
    os::fd::{AsRawFd as _, FromRawFd as _, OwnedFd, RawFd},
    path::PathBuf,
};

use blaze_sys::{
    Errno, Fd,
    posix::{
        proc::{WEXITSTATUS, WIFEXITED, WIFSIGNALED, WTERMSIG},
        signal::{self, SIGKILL},
        types::pid_t,
    },
};

use crate::{
    Command,
    wait::{Clock, Deadline, Monotonic},
};

/// The most descriptors a linked child is given beyond its standard three: a socket and a few
/// more; past it the start is refused by name ([`LinkOp::TooManyDescriptors`]), so the copies
/// sit in an array on the stack.
pub const MOST_INHERITED: usize = 8;

/// How a linked child is started: each `(descriptor, target)` of `inherit` is the child's
/// descriptor `target` (3 and up, each once), a copy of the parent's; with `own_group` it leads
/// a process group of its own, which [`LinkedChild::kill_group`] ends.
pub struct Link<'a> {
    pub inherit: &'a [(BorrowedFd<'a>, u32)],
    pub own_group: bool,
}

pub use crate::linked_types::{Exit, LinkError, LinkOp, OsError, Waited};

/// A linked child just started and the read ends of its piped streams, each given once.
pub struct Started {
    pub child: LinkedChild,
    pub stdout: Option<OwnedFd>,
    pub stderr: Option<OwnedFd>,
}

/// A child [`start_linked`] started: both its output and its error are pipes.
pub struct Piped {
    pub child: LinkedChild,
    pub stdout: OwnedFd,
    pub stderr: OwnedFd,
}

/// Which bug a test plants in [`LinkedChild::kill_group`]: [`LinkPlant::None`] but in the
/// test's control.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum LinkPlant {
    None,
    /// The signal goes to the leader's pid, not its group: what the leader started lives on.
    KillLeaderOnly,
}

/// A child [`start_linked`] started, running and unreaped while this value lives: a wait that
/// sees its end and a kill both take it (`self`), reap it and give its [`Exit`], so a child is
/// never signalled or waited for after its reap (its pid may be another's by then). Dropped
/// unreaped, its group (or, without one, itself) is killed and reaped; where that reap fails
/// it stays listed as abandoned ([`super::Waiter::Abandoned`]).
pub struct LinkedChild {
    pid: pid_t,
    program: PathBuf,
    own_group: bool,
    /// The clock of [`LinkedChild::wait_until`]'s deadline: zero at its start.
    clock: Monotonic,
    /// Set by the reap just before the value is dropped, so the drop kills nothing.
    reaped: bool,
    /// Kept so the pid it names stays this process's for the driver's own waits.
    #[cfg(target_os = "linux")]
    _pidfd: OwnedFd,
    /// A kqueue holding `EVFILT_PROC`/`NOTE_EXIT` of `pid`: readable once it exits.
    #[cfg(target_os = "macos")]
    watch: OwnedFd,
    listed: super::Listed,
    /// Auto-registered PGID slot (`-pid`) in [`crate::interrupt`] when `own_group` is true;
    /// cleared before `reap()` so a reused PID is never signalled.
    interrupt_pgid: Option<crate::interrupt::ChildPgidGuard>,
}

/// `command` started linked as `link` says: its descriptors given, its group its own where
/// asked, listed until reaped; no input, its output and error piped to the caller (given once,
/// in [`Piped`]). [`run::start_run`] with [`run::Streams::PIPED`]: its refusals are that
/// function's.
#[cfg(any(target_os = "linux", target_os = "macos"))]
pub fn start_linked(command: &Command, link: &Link<'_>) -> Result<Piped, LinkError> {
    let run = run::RunLink {
        inherit: link.inherit,
        own_group: link.own_group,
        streams: run::Streams::PIPED,
        arg0: None,
        parent_death: run::ParentDeath::DropOnly,
        confine: None,
    };
    let Started { child, stdout, stderr } = run::start_run(command, &run)?;
    match (stdout, stderr) {
        (Some(stdout), Some(stderr)) => Ok(Piped { child, stdout, stderr }),
        // `child` drops here: killed and reaped.
        (None, _) | (Some(_), None) => Err(child.error(LinkOp::NoPipe, 0)),
    }
}

/// Linked spawning is unavailable on this system.
#[cfg(not(any(target_os = "linux", target_os = "macos")))]
pub fn start_linked(command: &Command, _link: &Link<'_>) -> Result<Piped, LinkError> {
    Err(LinkError {
        // clone: an error path, the program's path.
        program: command.program.clone(),
        op: LinkOp::Spawn,
        os: i32::from(Errno::NoSys.raw()),
    })
}

impl LinkedChild {
    /// Its process id; also its group's id where it leads one.
    pub fn pid(&self) -> u32 {
        u32::from_ne_bytes(self.pid.to_ne_bytes())
    }

    /// The clock [`LinkedChild::wait_until`] reads: zero at its start.
    pub fn clock(&self) -> &Monotonic {
        &self.clock
    }

    /// Waits until it ends or `deadline` passes on [`LinkedChild::clock`]: how it ended (then it
    /// is reaped and gone), or the child back, still running and unreaped.
    pub fn wait_until(self, deadline: Deadline) -> Result<Waited<LinkedChild>, LinkError> {
        let clock = self.clock;
        self.wait_until_on(deadline, &clock)
    }

    /// As [`LinkedChild::wait_until`], `deadline` on `clock` (a driver's own, so a task's
    /// deadline and this wait agree).
    pub fn wait_until_on(mut self, deadline: Deadline, clock: &impl Clock) -> Result<Waited<LinkedChild>, LinkError> {
        match self.exited_by(deadline, clock)? {
            true => {
                if self.own_group {
                    // `self.pid` is unreaped, so its process group id (`self.pid`) cannot be
                    // reused. Terminate any surviving helpers spawned inside the child's process
                    // group before reaping the leader so helpers never outlive a finished test
                    // or command. Report failures here while the pid is still pinned.
                    match signal::kill(-self.pid, SIGKILL) {
                        Ok(()) | Err(Errno::Srch) => {}
                        // macOS can report EPERM for a group whose members all exited.
                        #[cfg(target_os = "macos")]
                        Err(Errno::Perm) => {}
                        Err(errno) => return Err(self.error(LinkOp::KillGroup, i32::from(errno.raw()))),
                    }
                }
                self.reap_now().map(Waited::Ended)
            }
            false => Ok(Waited::Running(self)),
        }
    }

    /// `SIGKILL` to its whole group, then its reap: nothing it started is left, and how the
    /// leader ended (an end that came before the kill is the one read). Refused for a child
    /// started without a group of its own ([`LinkOp::NotOwnGroup`]; the refused child is
    /// dropped, which kills and reaps it alone).
    pub fn kill_group(self) -> Result<Exit, LinkError> {
        self.kill_with(LinkPlant::None)
    }

    pub(crate) fn kill_with(mut self, plant: LinkPlant) -> Result<Exit, LinkError> {
        if !self.own_group {
            return Err(self.error(LinkOp::NotOwnGroup, 0));
        }
        let target = match plant {
            LinkPlant::None => -self.pid,
            LinkPlant::KillLeaderOnly => self.pid,
        };
        // The group's id is the leader's pid, which is unreaped (so no one else's) while this
        // value lives (`reap_now` takes it); members it started keep the id the group's (POSIX:
        // a group's id is not reused within the group's lifetime), and with no member left the
        // kill finds none (ESRCH).
        match signal::kill(target, SIGKILL) {
            // No member left: what was asked holds.
            Ok(()) | Err(Errno::Srch) => {}
            Err(errno) => return Err(self.error(LinkOp::KillGroup, i32::from(errno.raw()))),
        }
        self.reap_now()
    }

    fn error(&self, op: LinkOp, os: i32) -> LinkError {
        // clone: an error path, the program's path.
        LinkError { program: self.program.clone(), op, os }
    }

    /// Whether it exited by `deadline` on `clock`, leaving it unreaped.
    #[cfg(target_os = "linux")]
    fn exited_by(&self, deadline: Deadline, clock: &impl Clock) -> Result<bool, LinkError> {
        // wakes: the kernel, at the child's exit (`waitid`), or the deadline.
        match crate::wait::exited("a linked child's exit", self.pid, deadline.finite(), clock) {
            Ok(crate::wait::Waited::Ready(())) => Ok(true),
            Ok(crate::wait::Waited::Deadline) => Ok(false),
            Err(error) => Err(self.error(LinkOp::Wait, wait_os(&error))),
        }
    }

    /// Whether it exited by `deadline` on `clock`, leaving it unreaped: one look at whether it
    /// exited already (the watch may have been made on a zombie), then `kevent` on the watch.
    #[cfg(target_os = "macos")]
    fn exited_by(&self, deadline: Deadline, clock: &impl Clock) -> Result<bool, LinkError> {
        match crate::raw::has_exited(self.pid) {
            Ok(true) => return Ok(true),
            Ok(false) => {}
            Err(error) => return Err(self.error(LinkOp::Wait, os_of(&error))),
        }
        use blaze_sys::posix::io::{Kevent, kevent};
        let kq = Fd::new(self.watch.as_raw_fd());
        // wakes: the kernel, at the child's exit (`NOTE_EXIT` on the watch), or the deadline.
        let waited = crate::wait::until("a linked child's exit", clock, deadline.finite(), |left| {
            let timeout = left.map(blaze_sys::Timespec::from_duration);
            let mut event = [Kevent {
                ident: 0,
                filter: blaze_sys::posix::io::Filter(0),
                flags: blaze_sys::posix::io::KeventFlags::NONE,
                fflags: blaze_sys::posix::io::NoteFlags::NONE,
                data: 0,
                udata: 0,
            }];
            // The watch's kqueue; no changes; one event to write.
            match kevent(kq, &[], &mut event, timeout) {
                Ok(0) => Ok(crate::wait::Once::TimedOut),
                Ok(_) => Ok(crate::wait::Once::Ready(())),
                Err(Errno::Intr) => Ok(crate::wait::Once::Interrupted),
                Err(errno) => Err(io::Error::from_raw_os_error(i32::from(errno.raw()))),
            }
        });
        match waited {
            Ok(crate::wait::Waited::Ready(())) => Ok(true),
            Ok(crate::wait::Waited::Deadline) => Ok(false),
            Err(error) => Err(self.error(LinkOp::Wait, wait_os(&error))),
        }
    }

    /// No wait for a child's exit by a deadline on this system.
    #[cfg(not(any(target_os = "linux", target_os = "macos")))]
    fn exited_by(&self, _deadline: Deadline, _clock: &impl Clock) -> Result<bool, LinkError> {
        Err(self.error(LinkOp::Wait, i32::from(Errno::NoSys.raw())))
    }

    /// Reaps it, which has exited or was killed: how it ended. Takes the child: once reaped its
    /// pid may be another's, so nothing may signal or wait for it after this.
    fn reap_now(mut self) -> Result<Exit, LinkError> {
        // Clear interrupt PGID registration BEFORE reaping so a reused PID is never signalled.
        drop(self.interrupt_pgid.take());
        let (status, _used) = super::reap(self.pid).map_err(|error| self.error(LinkOp::Reap, os_of(&error)))?;
        // Reaped: the drop below kills nothing.
        self.reaped = true;
        if WIFEXITED(status) {
            Ok(Exit::Exited(WEXITSTATUS(status)))
        } else if WIFSIGNALED(status) {
            Ok(Exit::Signaled(WTERMSIG(status)))
        } else {
            // A reap without WUNTRACED reports only an exit or a signal's end.
            Err(self.error(LinkOp::Reap, 0))
        }
    }
}

impl Drop for LinkedChild {
    /// Never left running: killed (its group where it has one) and reaped. Drop cannot return
    /// an error: a reap that fails leaves it listed, abandoned, for a stall report to name.
    fn drop(&mut self) {
        if self.reaped {
            drop(self.interrupt_pgid.take());
            return;
        }
        let target = if self.own_group { -self.pid } else { self.pid };
        // The pid is unreaped (`reaped` is false), so it and its group are this process's
        // child's. Drop cannot return the kill's error; the reap below says whether it ended.
        _ = signal::kill(target, SIGKILL);
        drop(self.interrupt_pgid.take());
        if super::reap(self.pid).is_ok() {
            self.reaped = true;
        }
        // `listed` drops after this: unreaped, it marks the child abandoned.
        let _ = &self.listed;
    }
}

/// `fd` copied to the lowest free descriptor at `lowest` or above, closed on exec.
#[expect(unsafe_code, reason = "take ownership of the new descriptor returned by dup_at_least")]
fn copy_past(fd: BorrowedFd<'_>, lowest: RawFd) -> io::Result<OwnedFd> {
    // An open descriptor (borrowed for this call); the copy is a descriptor of its own.
    let copied = crate::raw::retry_intr(|| blaze_sys::posix::io::dup_at_least(Fd::new(fd.as_raw_fd()), lowest, true))
        .map_err(|errno| io::Error::from_raw_os_error(i32::from(errno.raw())))?;
    // SAFETY: `into_raw` hands over the call's new descriptor, owned once from here.
    Ok(unsafe { OwnedFd::from_raw_fd(copied.into_raw()) })
}

/// A kqueue holding `EVFILT_PROC`/`NOTE_EXIT` of `pid`. A pid that has exited already (a
/// zombie) may be refused with `ESRCH`: then the watch is empty, and [`LinkedChild::exited_by`]
/// sees the exit by its first look (TO VERIFY BY A TEST: which of the two macOS does for a
/// zombie; both are handled).
#[cfg(target_os = "macos")]
#[expect(unsafe_code, reason = "take ownership of the new kqueue descriptor")]
fn watch_exit(pid: pid_t) -> io::Result<OwnedFd> {
    use blaze_sys::posix::io::{Filter, Kevent, KeventFlags, NoteFlags, kevent, kqueue};
    let made = crate::raw::retry_intr(kqueue).map_err(|errno| io::Error::from_raw_os_error(i32::from(errno.raw())))?;
    // SAFETY: `into_raw` hands over the new kqueue, owned once from here.
    let kq = unsafe { OwnedFd::from_raw_fd(made.into_raw()) };
    crate::net::set_cloexec(kq.as_raw_fd())?;
    let change = Kevent {
        ident: usize::try_from(pid).map_err(|err| io::Error::new(io::ErrorKind::InvalidInput, err))?,
        filter: Filter::PROC,
        flags: KeventFlags::ADD | KeventFlags::ONESHOT,
        fflags: NoteFlags::EXIT,
        data: 0,
        udata: 0,
    };
    // The kqueue made above; one change; no events asked.
    match crate::raw::retry_intr(|| kevent(Fd::new(kq.as_raw_fd()), &[change], &mut [], None)) {
        Ok(_) | Err(Errno::Srch) => {}
        Err(errno) => return Err(io::Error::from_raw_os_error(i32::from(errno.raw()))),
    }
    Ok(kq)
}

fn os_of(error: &io::Error) -> i32 {
    error.raw_os_error().unwrap_or(0)
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
fn wait_os(error: &crate::wait::WaitError) -> i32 {
    error.io_error().and_then(io::Error::raw_os_error).unwrap_or(0)
}
