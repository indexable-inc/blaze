//! Platform-independent linked-child and channel value/error types shared across Unix and
//! non-Unix targets (one home, rule 30).

use core::fmt;
use std::{io, path::PathBuf};

/// How a linked child ended: an exit or a signal, nothing else. A child still running when a
/// deadline came is no end: a wait gives it back ([`Waited::Running`]), and a kill, which
/// reaps, always has one (states.md 16).
///
/// ```compile_fail
/// // "Still running" is not an end: the variant the old `Ended` had is gone.
/// let _ = blaze_core::linked::Exit::Deadline;
/// ```
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Exit {
    /// It exited with this status.
    Exited(i32),
    /// A signal of this number ended it.
    Signaled(i32),
}

/// What a wait by a deadline found: the child's end (it is reaped, and the child is gone), or
/// the child given back, still running, when the deadline came first. `E` is what an end
/// carries ([`Exit`] here; bstd's served run adds its channel's end).
#[must_use = "a running child given back is the caller's to wait for or kill"]
#[derive(Debug)]
pub enum Waited<C, E = Exit> {
    Ended(E),
    Running(C),
}

/// What a step on a linked child was, for its error.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum LinkOp {
    /// The command asks for a sandbox, and this surface does not join one: nothing runs
    /// outside the sandbox it asks for.
    SandboxNotJoined,
    /// The command asks for a memory limit, which this surface does not hold.
    MemoryNotHeld,
    /// The command has input for its standard input, which this surface does not write.
    InputNotWritten,
    /// A target descriptor below 3 (a standard one) or named twice.
    Target,
    /// More than `MOST_INHERITED` descriptors to give.
    TooManyDescriptors,
    /// Copying an inherited descriptor past every target (`F_DUPFD_CLOEXEC`).
    Copy,
    /// Starting it.
    Spawn,
    /// Making the watch of its exit (macOS: the kqueue and its `EVFILT_PROC`).
    Watch,
    /// Waiting for its exit.
    Wait,
    /// Reaping it, or reading its status.
    Reap,
    /// Signalling its group.
    KillGroup,
    /// Sending it SIGTERM (`LinkedChild::terminate`: the run parent forwarding the SIGTERM it
    /// was sent, D103).
    Terminate,
    /// A group was asked to be killed of a child started without one of its own.
    NotOwnGroup,
    /// The kernel's kill at the parent's death (`run::ParentDeath::Kernel`) is asked, and this
    /// system has none (macOS).
    NoParentDeathSignal,
    /// A stream asked as a pipe came back without one (`start_linked` asks both).
    NoPipe,
    /// Linux: the child's confinement (`run::RunLink::confine`, D177) was refused by the
    /// kernel at this step, in the child before its program ran; the program never ran.
    #[cfg(target_os = "linux")]
    Confine(blaze_sys::linux::confine::Step),
}

impl LinkOp {
    /// What the step is, in words.
    pub fn what(self) -> &'static str {
        match self {
            LinkOp::SandboxNotJoined => {
                "a sandbox is asked for, and a linked start joins none (Sandbox::On is refused, never run outside it)"
            }
            LinkOp::MemoryNotHeld => "a memory limit is asked for, and a linked start holds none",
            LinkOp::InputNotWritten => {
                "input for its standard input is given, and a linked start writes none (its input is /dev/null)"
            }
            LinkOp::Target => "an inherited descriptor's target is below 3 or named twice",
            LinkOp::TooManyDescriptors => "more inherited descriptors than MOST_INHERITED",
            LinkOp::Copy => "copying an inherited descriptor past every target",
            LinkOp::Spawn => "starting it",
            LinkOp::Watch => "watching for its exit",
            LinkOp::Wait => "waiting for its exit",
            LinkOp::Reap => "reaping it",
            LinkOp::KillGroup => "killing its process group",
            LinkOp::Terminate => "sending it SIGTERM (the run parent forwards the SIGTERM it was sent, D103)",
            LinkOp::NotOwnGroup => "killing its group, when it was started without a group of its own",
            LinkOp::NoParentDeathSignal => {
                "the kernel's kill at the parent's death is asked, and this system has none (Linux's PR_SET_PDEATHSIG)"
            }
            LinkOp::NoPipe => "a stream asked as a pipe came back from the start without one",
            #[cfg(target_os = "linux")]
            LinkOp::Confine(step) => {
                use blaze_sys::linux::confine::Step;
                match step {
                    Step::NoNewPrivs => "confining it before its program ran: prctl(PR_SET_NO_NEW_PRIVS) (D177)",
                    Step::Limit(_) => "confining it before its program ran: prlimit64 of a resource limit (D177)",
                    Step::Landlock => "confining it before its program ran: landlock_restrict_self (D177)",
                    Step::Seccomp => "confining it before its program ran: seccomp(SET_MODE_FILTER) (D177)",
                }
            }
        }
    }
}

/// Formats a raw OS error number as `std::io::Error::from_raw_os_error` displays it, for
/// `#![no_std]` callers (`bstd::procs`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct OsError(pub i32);

impl fmt::Display for OsError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", io::Error::from_raw_os_error(self.0))
    }
}

/// A step on a linked child that failed: the program, the step, and the system's error number
/// (0 where the refusal is blaze's own).
#[derive(Clone, PartialEq, Eq, Debug)] // clone: an error
pub struct LinkError {
    pub program: PathBuf,
    pub op: LinkOp,
    pub os: i32,
}

impl fmt::Display for LinkError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: linked child: {}", self.program.display(), self.op.what())?;
        match self.os {
            0 => Ok(()),
            os => write!(f, ": {}", OsError(os)),
        }
    }
}

impl core::error::Error for LinkError {}

/// What a channel step was, for its error.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ChannelOp {
    /// `socketpair`.
    Pair,
    /// Setting close-on-exec, non-blocking or `SO_NOSIGPIPE` on an end.
    Flags,
    /// Setting an end's `SO_SNDBUF` or `SO_RCVBUF` to `SOCKET_BUF`.
    Buffers,
    /// Waiting for an end to be readable or writable (`poll`).
    Wait,
    Read,
    Write,
}

/// Why a channel step failed.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ChannelError {
    /// The system refused `op` with this error number.
    Os { op: ChannelOp, os: i32 },
    /// The peer closed its end inside a message: `have` of its `want` bytes came.
    Torn { have: usize, want: usize },
    /// A message's length is past the `most` its reader takes.
    TooLong { len: u32, most: u32 },
    /// The peer's end is closed: what was being written cannot arrive.
    Hangup,
    /// The deadline passed with `sent` of `of` bytes written: the peer reads a torn stream from
    /// here on, so the caller ends the child.
    WriteDeadline { sent: usize, of: usize },
    /// Bytes given to `Channel::send` that are not whole messages: `at` is where the last
    /// whole one ends.
    NotWhole { at: usize, of: usize },
}

impl fmt::Display for ChannelError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            ChannelError::Os { op, os } => write!(f, "the channel's {op:?}: {}", io::Error::from_raw_os_error(os)),
            ChannelError::Torn { have, want } => {
                write!(f, "the child closed its channel inside a message ({have} of {want} bytes)")
            }
            ChannelError::TooLong { len, most } => {
                write!(f, "a channel message of {len} bytes, past the {most} its reader takes")
            }
            ChannelError::Hangup => f.write_str("the child's end of the channel is closed"),
            ChannelError::WriteDeadline { sent, of } => {
                write!(f, "the deadline passed with {sent} of {of} bytes written to the child's channel")
            }
            ChannelError::NotWhole { at, of } => {
                write!(f, "{of} bytes to send are not whole channel messages (the last whole one ends at {at})")
            }
        }
    }
}

impl core::error::Error for ChannelError {}
