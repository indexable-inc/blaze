//! Platform-independent linked-child and channel value/error types shared across Unix and
//! non-Unix targets (one home, rule 30).

use core::fmt;
pub(crate) use std::{
    ffi::{OsStr, OsString},
    io, os,
    path::{Path, PathBuf},
};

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
    /// Operation is not yet supported on this target OS (loud refusal, never a silent stub).
    Unsupported { op: ChannelOp, what: &'static str },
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
            ChannelError::Unsupported { op: _, what } => f.write_str(what),
        }
    }
}

impl core::error::Error for ChannelError {}

/// The descriptor the child's end is given as.
pub const CHILD_FD: u32 = 3;

/// The length prefix of a message: its body's length, big-endian.
pub const PREFIX: usize = 4;

/// How a read by deadline went.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Read {
    /// This many bytes came.
    Bytes(usize),
    /// The writer's end is closed and nothing is left.
    Closed,
    /// The deadline passed with nothing to read.
    Deadline,
}

/// How an incremental non-blocking/bounded write went.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Write {
    /// This many bytes were written into the channel.
    Bytes(usize),
    /// The deadline passed with the channel's send buffer still full (0 bytes written).
    Deadline,
}

/// Which directions of a channel became ready in `wait_ready`.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct ChannelReady {
    pub readable: bool,
    pub writable: bool,
}

/// How `recv_message` went.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Message {
    /// The inbox starts with a whole message of `len` bytes, its prefix counted (more bytes may
    /// follow it: a read takes what is there).
    Whole { len: usize },
    /// The deadline passed first; what came is in the inbox.
    Deadline,
    /// The child's end is closed at a message boundary, with nothing left.
    Closed,
}

/// Readiness outcome across the channel, an optional wake pipe, and an optional extra readable
/// descriptor (e.g. a child PTY master fd).
#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
pub struct PollReady {
    pub channel: ChannelReady,
    pub woken: bool,
    pub extra_readable: bool,
}

/// Where the last whole message at the front of `bytes` ends (a work list over the prefixes).
pub fn whole_messages(bytes: &[u8]) -> usize {
    let mut at = 0;
    while let Some(prefix) = bytes[at..].first_chunk::<PREFIX>() {
        let Ok(body_len) = usize::try_from(u32::from_be_bytes(*prefix)) else {
            break;
        };
        let Some(end) = at.checked_add(PREFIX).and_then(|v| v.checked_add(body_len)) else {
            break;
        };
        if end > bytes.len() {
            break;
        }
        at = end;
    }
    at
}

/// Where a linked child's standard input comes from.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Input {
    /// A copy of this process's descriptor 0: the command's own input (`blaze run`).
    Inherit,
    /// `/dev/null`: a read sees the end at once.
    Null,
    /// A copy of an explicit open descriptor (e.g. a PTY slave allocated via `blaze_sys::tty::openpty`).
    Fd(blaze_sys::Fd),
}

/// Where one of a linked child's standard output and error goes.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Output {
    /// A copy of this process's own descriptor (1 for output, 2 for error).
    Inherit,
    /// A pipe; its read end is the caller's, given once. Unread, it fills and the child blocks on
    /// its next write.
    Pipe,
    /// `/dev/null`: what it writes is dropped.
    Null,
    /// A copy of an explicit open descriptor (e.g. a PTY slave allocated via `blaze_sys::tty::openpty`).
    Fd(blaze_sys::Fd),
}

/// The three standard streams of a linked child.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Streams {
    pub stdin: Input,
    pub stdout: Output,
    pub stderr: Output,
}

impl Streams {
    /// `blaze run`'s program: the command's own input, output and error.
    pub const INHERIT: Streams = Streams { stdin: Input::Inherit, stdout: Output::Inherit, stderr: Output::Inherit };
    /// A child whose output the caller reads (`blaze test`, the test zygote): no input, both
    /// outputs piped.
    pub const PIPED: Streams = Streams { stdin: Input::Null, stdout: Output::Pipe, stderr: Output::Pipe };
    /// Attaches all three standard streams to a PTY slave descriptor.
    pub const fn pty(slave: blaze_sys::Fd) -> Streams {
        Streams { stdin: Input::Fd(slave), stdout: Output::Fd(slave), stderr: Output::Fd(slave) }
    }
    /// Inherits stdin (preserving piped stdin or host TTY job control) while routing stdout and
    /// stderr through a PTY slave descriptor for split-pane rendering.
    pub const fn pty_outputs(slave: blaze_sys::Fd) -> Streams {
        Streams { stdin: Input::Inherit, stdout: Output::Fd(slave), stderr: Output::Fd(slave) }
    }
}

/// What ends a linked child when its parent dies without running the child's drop (killed by
/// `SIGKILL`, or ended by a signal whose default is to end it).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ParentDeath {
    /// The kernel kills it with `SIGKILL` (Linux: `prctl(PR_SET_PDEATHSIG, SIGKILL)`).
    Kernel,
    /// The child ends itself when its channel hangs up.
    Channel,
    /// Only the drop's kill: a parent killed by `SIGKILL` leaves the child running.
    DropOnly,
}

impl ParentDeath {
    /// The strongest this system gives: [`ParentDeath::Kernel`] on Linux (`PR_SET_PDEATHSIG`)
    /// and Windows (`JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE`), [`ParentDeath::Channel`] elsewhere.
    #[cfg(any(target_os = "linux", target_os = "windows"))]
    pub const STRONGEST: ParentDeath = ParentDeath::Kernel;
    /// The strongest this system gives: [`ParentDeath::Kernel`] on Linux and Windows,
    /// [`ParentDeath::Channel`] elsewhere.
    #[cfg(not(any(target_os = "linux", target_os = "windows")))]
    pub const STRONGEST: ParentDeath = ParentDeath::Channel;
}

/// Coalesced cross-thread wake pipe handle on non-Unix targets: unconstructible until IOCP wake
/// integration lands (`#1389`), refusing construction loudly with [`ChannelError::Unsupported`].
#[cfg(not(unix))]
pub struct WakePipe {
    never: core::convert::Infallible,
}

#[cfg(not(unix))]
impl WakePipe {
    /// Refuses loudly on non-Unix targets until IOCP wake integration is implemented (`#1389`).
    pub fn new() -> Result<WakePipe, ChannelError> {
        Err(ChannelError::Unsupported {
            op: ChannelOp::Pair,
            what: "the channel's Pair is unsupported on this OS: WakePipe requires Unix pipe/poll or Windows IOCP wake integration (issue #1389)",
        })
    }

    /// Unreachable because [`WakePipe::new`] never constructs a value on non-Unix targets.
    #[inline]
    pub fn notify(&self) {
        match self.never {}
    }

    /// Unreachable because [`WakePipe::new`] never constructs a value on non-Unix targets.
    #[inline]
    pub fn clear_if_armed(&self) -> bool {
        match self.never {}
    }
}
