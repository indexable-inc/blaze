//! A child run as a program of its own under a parent that serves it ([`Spawner::start_served`]):
//! `blaze run`'s program under the run parent, and `blaze test`'s. Over blaze-core's one
//! linked start ([`blaze_core::linked::run::start_run`]) and its channel
//! ([`blaze_core::linked::channel`]).
//!
//! - **Streams** are the caller's typed choice ([`Streams`]): [`Streams::INHERIT`] for a run (the
//!   command's own terminal), pipes the caller reads by deadline ([`Pipes`], given once with the
//!   child at its start, [`OutPipe::read`]) for a test, or `/dev/null`. Never a default inside.
//! - **The channel** is a start of its own, not a flag: [`Spawner::start`] gives a [`Run`] with
//!   none, [`Spawner::start_served`] a [`Served`]. The child inherits a socket at [`CHILD_FD`] on
//!   Unix or two private pipes on Windows ARM64. The parent reads and writes whole length-prefixed
//!   messages by deadline ([`RunChild::recv_message`], [`RunChild::send`]). A channel step on a
//!   run without one does not compile (the run-time `NoChannel` refusal is gone).
//! - **Its end** is a fact of the type: [`RunChild::wait`] by a deadline takes the child and gives
//!   back either its end ([`Waited::Ended`], a [`Reaped`]: the [`Exit`] and what is left of it) or
//!   the child, still running ([`Waited::Running`]); [`RunChild::kill`] takes it and gives its end.
//!   Nothing is done to a child after its end; nothing says "ended" of a child still running.
//! - **Never outliving the parent**: [`RunSpec::parent_death`] ([`ParentDeath::STRONGEST`]:
//!   the kernel's kill on Linux, a job on Windows, the channel's hang-up on macOS); on every return or unwind the
//!   drop kills and reaps it.
//!
//! [`RunChild`] is the seam a driver loop is written against: [`Served`] is the native one, a
//! `&mut` [`super::sim_child::SimChild`] the simulation's (a scripted child on a virtual clock).
//! Every wait is capped by the task's deadline, which, passing first, is
//! [`RunFault::Stopped`].

#[cfg(any(unix, windows))]
use alloc::{string::String, vec::Vec};
use core::alloc::Allocator;
use core::{fmt, time::Duration};

pub use blaze_core::linked::{
    channel::{CHILD_FD, ChannelError, ChannelReady, Message, PREFIX, PollReady, Read, WakePipe, Write, whole_messages},
    run::{Input, Output, ParentDeath, Streams},
};
#[cfg(unix)]
use blaze_core::linked::channel::{self, Channel, DeadlineFd};
#[cfg(windows)]
use blaze_core::linked::channel::DeadlinePipe;
#[cfg(all(windows, target_arch = "aarch64"))]
use blaze_core::linked::channel::Channel;
#[cfg(any(unix, windows))]
use blaze_core::{
    Command, Sandbox,
    linked::{
        LinkError, LinkedChild,
        run::{RunLink, start_run},
    },
};
use blaze_core::wait::Deadline;

#[cfg(any(unix, windows))]
use super::DriverClock;
use super::{Exit, Spawner, Waited};
#[cfg(any(unix, windows))]
use crate::{Stopped, io::Io};
use crate::{cx::Cx, procs::ProcId};

/// The span a run child's waits are named by in a [`Stopped::Deadline`].
#[cfg(any(unix, windows))]
const RUN_SPAN: &str = "bstd::procs run child";

/// What to start: the program (a path, or a name found on `env`'s `PATH`), its `argv[0]`
/// where it is not the program's path, its arguments, its whole environment (nothing of this
/// process's is inherited), its directory, its streams, whether it leads a process group of
/// its own, and what ends it at this process's death. Whether it is given a channel is which
/// start is called ([`Spawner::start`] or [`Spawner::start_served`]).
pub struct RunSpec<'a> {
    pub program: &'a str,
    pub arg0: Option<&'a str>,
    pub args: &'a [&'a str],
    pub env: &'a [(&'a str, &'a str)],
    pub dir: &'a str,
    pub streams: Streams,
    pub own_group: bool,
    pub parent_death: ParentDeath,
}

/// Descriptor inherited by `blaze-launcher` on Linux for the launcher-owned unwind channel
/// (never exposed as a filesystem path; set `FD_CLOEXEC` by the launcher before guest code runs).
#[cfg(target_os = "linux")]
pub const UNWOUND_FD: u32 = 4;

/// The Linux test sandbox configuration ([`Spawner::start_served_test`]; test.md, piece 9):
/// the test's own `$TMPDIR` (the sole writable subtree beside `/dev/null`) and whether to attach
/// a launcher-owned unwind channel on [`UNWOUND_FD`] (for harnessed tests).
#[cfg(target_os = "linux")]
pub struct TestSandbox<'a> {
    pub temp: &'a str,
    pub unwound_channel: bool,
}

/// Parent end of the launcher-owned unwind channel (`UNWOUND_FD`), checked after a harnessed
/// test exits with status 101 to distinguish an uncaught Rust panic unwind from `exit(101)`.
#[cfg(target_os = "linux")]
pub struct UnwoundChannel {
    channel: Channel,
}

#[cfg(target_os = "linux")]
impl UnwoundChannel {
    /// Returns `true` iff the launcher wrote the unwind sentinel (`b"1"`) before exiting.
    pub fn did_unwind<A: Allocator>(&mut self, alloc: A) -> bool {
        struct ZeroClock;
        impl blaze_core::wait::Clock for ZeroClock {
            fn now(&self) -> Duration {
                Duration::ZERO
            }
        }
        let mut buf: blaze_own::Vec<u8, A> = blaze_own::Vec::new_in(alloc);
        matches!(
            self.channel.recv_message(&mut buf, 16, Deadline::PASSED, &ZeroClock),
            Ok(Message::Whole { .. }) if buf.get(PREFIX..) == Some(b"1")
        )
    }
}

/// What to start detached in a new session ([`Spawner::start_detached`]): the program, its
/// arguments, its whole environment (nothing of this process's is inherited), and its directory.
/// Standard streams are `/dev/null` and every other descriptor is closed on exec, so the parent
/// never blocks on it and the child outlives the parent.
pub struct DetachedSpec<'a> {
    pub program: &'a str,
    pub args: &'a [&'a str],
    pub env: &'a [(&'a str, &'a str)],
    pub dir: &'a str,
}

pub use crate::procs::{RunError, RunFault, RunStep};

/// A child's end: how it ended, and what is left of it ([`RunChild::Left`]: a served child's
/// channel end, still read for what it wrote before its end; nothing for a simulation's).
#[derive(Debug)]
pub struct Reaped<L> {
    pub exit: Exit,
    pub left: L,
}

/// What [`RunChild::wait`] gives: the child's end, or the child back, still running.
pub type RunWaited<C> = Waited<C, Reaped<<C as RunChild>::Left>>;

/// A child a driver loop serves: the native [`Served`] or the simulation's (a `&mut`
/// [`super::sim_child::SimChild`] or [`super::sim_term::TermChild`]). Deadlines are on
/// [`RunChild::now`]'s clock. A wait and a kill take the child: after its end there is no child
/// to step, only what it left ([`Reaped::left`]).
pub trait RunChild: Sized {
    /// What is left once it has ended (see [`Reaped`]).
    type Left;

    /// The clock every deadline here is on.
    fn now(&self) -> Duration;

    /// Reads into the end of `into` until it starts with a whole message ([`Message::Whole`]),
    /// `deadline` passes ([`Message::Deadline`], what came kept in `into`) or the child's end
    /// closes at a message boundary ([`Message::Closed`]); a close inside a message is
    /// [`ChannelError::Torn`], a body past `most` [`ChannelError::TooLong`].
    fn recv_message<A: Allocator>(
        &mut self,
        into: &mut blaze_own::Vec<u8, A>,
        most: u32,
        deadline: Deadline,
    ) -> Result<Message, RunError>;

    /// `bytes`, whole messages, all written by `deadline`.
    fn send(&mut self, bytes: &[u8], deadline: Deadline) -> Result<(), RunError>;

    /// Writes as many bytes from `bytes` (already whole-message framed by the caller) as fit
    /// before `deadline` without blocking past the first partial write; returns [`Write::Deadline`]
    /// if the channel stayed full. Default delegates to [`RunChild::send`] for simulated children.
    fn send_some(&mut self, bytes: &[u8], deadline: Deadline) -> Result<Write, RunError> {
        if bytes.is_empty() {
            return Ok(Write::Bytes(0));
        }
        self.send(bytes, deadline).map(|()| Write::Bytes(bytes.len()))
    }

    /// Waits up to `deadline` for the channel to become readable and/or writable. Default reports
    /// requested directions ready immediately for simulated children.
    fn wait_ready(&mut self, want_read: bool, want_write: bool, _deadline: Deadline) -> Result<ChannelReady, RunError> {
        Ok(ChannelReady { readable: want_read, writable: want_write })
    }

    /// Waits up to `deadline` multiplexed over this child's channel and an optional [`WakePipe`].
    /// Default delegates to [`RunChild::wait_ready`] for simulated children.
    fn wait_ready_or_wake(
        &mut self,
        want_read: bool,
        want_write: bool,
        _wake: Option<&WakePipe>,
        deadline: Deadline,
    ) -> Result<(ChannelReady, bool), RunError> {
        self.wait_ready(want_read, want_write, deadline).map(|r| (r, false))
    }

    /// Waits up to `deadline` multiplexed over this child's channel, an optional [`WakePipe`],
    /// and an optional extra readable descriptor (e.g. a child PTY master fd). Default delegates
    /// to [`RunChild::wait_ready_or_wake`] for simulated children.
    fn wait_ready_or_wake_fd(
        &mut self,
        want_read: bool,
        want_write: bool,
        wake: Option<&WakePipe>,
        _extra_read: Option<blaze_sys::Fd>,
        deadline: Deadline,
    ) -> Result<PollReady, RunError> {
        let (channel, woken) = self.wait_ready_or_wake(want_read, want_write, wake, deadline)?;
        Ok(PollReady { channel, woken, extra_readable: false })
    }

    /// How it ended, by `deadline` (it is reaped, and only what it left is given), or the child
    /// back, still running. A wait that fails drops the child (native: killed and reaped).
    fn wait(self, deadline: Deadline) -> Result<RunWaited<Self>, RunError>;

    /// Ended now by `SIGKILL` (its group where it leads one) and reaped: how it ended (an end
    /// that came first is the one read) and what it left.
    fn kill(self) -> Result<Reaped<Self::Left>, RunError>;

    /// `SIGTERM` sent to it (its group where it leads one): asked to end, which it may handle
    /// or ignore. Nothing is waited for: its end is [`RunChild::wait`]'s, by the caller's
    /// deadline (the run parent's grace, decision D103).
    fn terminate(&mut self) -> Result<(), RunError>;
}

/// A started run child with no channel, running while this value lives. Dropped before its
/// end, it is killed and reaped (blaze-core's `LinkedChild`).
#[cfg(any(unix, windows))]
pub struct Run {
    child: LinkedChild,
    own_group: bool,
    rest: Rest,
}

/// Unconstructible run child on targets without native linked-process spawning.
#[cfg(not(any(unix, windows)))]
pub struct Run {
    never: core::convert::Infallible,
}

/// What of a run outlives its end: its id, the driver's clock and the starting task's deadline
/// (every wait is capped by it).
#[cfg(any(unix, windows))]
struct Rest {
    proc: ProcId,
    io: Io,
    task: Deadline,
}

/// A run started with its channel ([`Spawner::start_served`]): the only child the channel steps
/// are offered on.
#[cfg(any(unix, all(windows, target_arch = "aarch64")))]
pub struct Served {
    run: Run,
    channel: Channel,
}

/// Unconstructible served child on targets without native served-process channels.
#[cfg(not(any(unix, all(windows, target_arch = "aarch64"))))]
pub struct Served {
    never: core::convert::Infallible,
}

/// What a served child leaves at its end: its channel's parent end, still read for what the
/// child wrote before it ended (then [`Message::Closed`]), and the clock.
#[cfg(any(unix, all(windows, target_arch = "aarch64")))]
pub struct ServedEnd {
    channel: Channel,
    rest: Rest,
}

/// Unconstructible served-child end on targets without native served-process channels.
#[cfg(not(any(unix, all(windows, target_arch = "aarch64"))))]
pub struct ServedEnd {
    never: core::convert::Infallible,
}

/// The read end of a piped standard output or error ([`Output::Pipe`]), read by deadline.
#[cfg(unix)]
pub struct OutPipe {
    fd: DeadlineFd,
    proc: ProcId,
    io: Io,
    task: Deadline,
}

/// The read end of a piped standard output or error ([`Output::Pipe`]) on Windows, read by
/// deadline over a non-inheritable anonymous pipe handle.
#[cfg(windows)]
pub struct OutPipe {
    fd: DeadlinePipe,
    proc: ProcId,
    io: Io,
    task: Deadline,
}

/// Unconstructible output pipe on targets without native piped child streams.
#[cfg(not(any(unix, windows)))]
pub struct OutPipe {
    never: core::convert::Infallible,
}

/// The read ends of a run's streams asked as [`Output::Pipe`], given once, with the child.
pub struct Pipes {
    pub stdout: Option<OutPipe>,
    pub stderr: Option<OutPipe>,
}

/// A child just started, and its pipes.
pub struct Started<C> {
    pub child: C,
    pub pipes: Pipes,
}

#[cfg(any(unix, windows))]
fn make_command(program: &str, args: &[&str], env: &[(&str, &str)], dir: &str) -> Command {
    // blaze-core's `Command` holds std's path and string types, made here from text through
    // `From<String>`: the allocator is the global one its fields name.
    Command {
        program: String::from(program).into(),
        args: args.iter().map(|it| String::from(*it).into()).collect(),
        env: env.iter().map(|(name, value)| (String::from(*name).into(), String::from(*value).into())).collect(),
        dir: String::from(dir).into(),
        stdin: Vec::new(),
        sandbox: Sandbox::Off,
        memory: None,
    }
}

#[cfg(any(unix, windows))]
impl Spawner {
    /// `spec` started detached in a new session (`setsid` on Linux, `POSIX_SPAWN_SETSID` on macOS,
    /// `DETACHED_PROCESS | CREATE_NEW_PROCESS_GROUP` on Windows) with null stdio and no inherited
    /// parent handles. Returns the started process's [`ProcId`]; the child is not linked to this
    /// process and outlives it.
    pub fn start_detached(&self, cx: &Cx, spec: &DetachedSpec<'_>) -> Result<ProcId, RunError> {
        let refuse = |fault| RunError { step: RunStep::Start, proc: None, fault };
        let task = cx.deadline();
        if task.passed(self.io.now()) {
            return Err(refuse(RunFault::Stopped(Stopped::Deadline { span: RUN_SPAN, at: task.get() })));
        }
        let command = make_command(spec.program, spec.args, spec.env, spec.dir);
        let pid = blaze_core::linked::run::start_detached(&command).map_err(|error: LinkError| refuse(RunFault::Host { what: error.op.what(), os: error.os }))?;
        Ok(ProcId(pid))
    }
}

#[cfg(windows)]
impl Spawner {
    /// `spec` started natively on Windows via `CreateProcessW` + `CreatePipe` +
    /// `JobObject(KILL_ON_JOB_CLOSE)`: its streams as named, its group its own where asked.
    pub fn start(&self, cx: &Cx, spec: &RunSpec<'_>) -> Result<Started<Run>, RunError> {
        let (started, ()) = self.start_windows(cx, spec, |command, link| {
            start_run(&command, link).map(|child| (child, ()))
        })?;
        Ok(started)
    }

    fn start_windows<T>(
        &self,
        cx: &Cx,
        spec: &RunSpec<'_>,
        spawn: impl FnOnce(Command, &RunLink<'_>) -> Result<(blaze_core::linked::Started, T), LinkError>,
    ) -> Result<(Started<Run>, T), RunError> {
        use blaze_own::Share as _;
        let refuse = |fault| RunError { step: RunStep::Start, proc: None, fault };
        let task = cx.deadline();
        if task.passed(self.io.now()) {
            return Err(refuse(RunFault::Stopped(Stopped::Deadline { span: RUN_SPAN, at: task.get() })));
        }
        let command = make_command(spec.program, spec.args, spec.env, spec.dir);
        let link = RunLink {
            own_group: spec.own_group,
            streams: spec.streams,
            arg0: spec.arg0.map(|it| it.as_ref()),
            parent_death: spec.parent_death,
        };
        let (started, extra) = spawn(command, &link)
            .map_err(|error: LinkError| refuse(RunFault::Host { what: error.op.what(), os: error.os }))?;
        let proc = ProcId(started.child.pid());
        let stdout = started.stdout.map(|fd| OutPipe { fd, proc, io: self.io.share(), task });
        let stderr = started.stderr.map(|fd| OutPipe { fd, proc, io: self.io.share(), task });
        let rest = Rest { proc, io: self.io.share(), task };
        Ok((Started {
            child: Run { child: started.child, own_group: spec.own_group, rest },
            pipes: Pipes { stdout, stderr },
        }, extra))
    }

    /// Start a child with a private duplex channel independent of its standard streams.
    #[cfg(target_arch = "aarch64")]
    pub fn start_served(&self, cx: &Cx, spec: &RunSpec<'_>) -> Result<Started<Served>, RunError> {
        let (Started { child: run, pipes }, channel) =
            self.start_windows(cx, spec, blaze_core::linked::run::start_served)?;
        Ok(Started { child: Served { run, channel }, pipes })
    }

    /// Run one self-contained test in a fresh less privileged AppContainer without capabilities.
    /// The caller provides a drive-absolute launcher and private working directory, a minimal
    /// explicit environment and [`Streams::PIPED`]. No filesystem grants are added. A one-process
    /// job bounds commit to 1 GiB and restricts UI. Failure to confine is a start error.
    #[cfg(target_arch = "aarch64")]
    pub fn start_served_test(&self, cx: &Cx, spec: &RunSpec<'_>) -> Result<Started<Served>, RunError> {
        let (Started { child: run, pipes }, channel) =
            self.start_windows(cx, spec, blaze_core::linked::run::start_served_test)?;
        Ok(Started { child: Served { run, channel }, pipes })
    }

    /// Refuse where the native served channel is unavailable.
    #[cfg(not(target_arch = "aarch64"))]
    pub fn start_served(&self, _cx: &Cx, _spec: &RunSpec<'_>) -> Result<Started<Served>, RunError> {
        Err(RunError {
            step: RunStep::Start,
            proc: None,
            fault: RunFault::Channel(ChannelError::Unsupported {
                op: blaze_core::linked::channel::ChannelOp::Pair,
                what: "bstd::procs::Spawner::start_served is unavailable on this Windows architecture",
            }),
        })
    }
}

#[cfg(unix)]
impl Spawner {
    /// `spec` started with no channel: its streams as named, its group its own where asked.
    /// Refused before it starts when the task's deadline has passed; what blaze-core refuses by
    /// name ([`blaze_core::linked::LinkOp`]) is [`RunFault::Host`].
    pub fn start(&self, cx: &Cx, spec: &RunSpec<'_>) -> Result<Started<Run>, RunError> {
        self.start_with(cx, spec, &[], None)
    }

    /// `spec` started confined: the child enters `confine` last before its program runs (D177;
    /// blaze-core's linked start runs it as data in the child). Only the hermetic run
    /// ([`super::super::hermetic`]) calls it: a confinement is made from its plan, never by
    /// hand. A refused step is [`RunFault::Host`] naming it; the program never ran.
    #[cfg(target_os = "linux")]
    pub(crate) fn start_confined(
        &self,
        cx: &Cx,
        spec: &RunSpec<'_>,
        confine: &blaze_core::linked::run::ChildConfine<'_>,
    ) -> Result<Started<Run>, RunError> {
        self.start_with(cx, spec, &[], Some(confine))
    }

    /// `spec` started with its channel as [`CHILD_FD`]: as [`Spawner::start`] otherwise.
    pub fn start_served(&self, cx: &Cx, spec: &RunSpec<'_>) -> Result<Started<Served>, RunError> {
        let refuse = |fault| RunError { step: RunStep::Start, proc: None, fault };
        let (parent, child_end) = channel::pair().map_err(|error| refuse(RunFault::Channel(error)))?;
        let given = [(child_end.fd(), CHILD_FD)];
        let Started { child: run, pipes } = self.start_with(cx, spec, &given, None)?;
        // The child's end is dropped here: from now on the child holds the only copy, so its
        // exit closes the channel for this end's reads.
        drop(child_end);
        Ok(Started { child: Served { run, channel: parent }, pipes })
    }

    /// `spec` started with its channel as [`CHILD_FD`] for a Linux sandboxed test.
    ///
    /// When `sandbox.unwound_channel` is true, also inherits a launcher-owned unwind channel on
    /// [`UNWOUND_FD`] and returns its parent end. The launcher itself enters the Linux test
    /// sandbox (`blaze_sys::linux::confine::enter_test_sandbox`: user/net/ipc/mount namespaces,
    /// read-only root with writable `$TMPDIR`, capability drop, `RLIMIT_CORE=0`, Landlock ABI >= 6,
    /// and seccomp) while single-threaded before starting its control thread or loading guest code
    /// (`test.md`, piece 9). Refused steps fail closed; the test never runs unsandboxed (rule 9).
    #[cfg(target_os = "linux")]
    pub fn start_served_test(
        &self,
        cx: &Cx,
        spec: &RunSpec<'_>,
        sandbox: &TestSandbox<'_>,
    ) -> Result<(Started<Served>, Option<UnwoundChannel>), RunError> {
        let _ = sandbox.temp;
        let refuse = |fault| RunError { step: RunStep::Start, proc: None, fault };
        let (parent, child_end) = channel::pair().map_err(|error| refuse(RunFault::Channel(error)))?;
        let unwound_pair = if sandbox.unwound_channel {
            Some(channel::pair().map_err(|error| refuse(RunFault::Channel(error)))?)
        } else {
            None
        };
        let Started { child: run, pipes } = match &unwound_pair {
            Some((_, unwound_child)) => {
                let given = [(child_end.fd(), CHILD_FD), (unwound_child.fd(), UNWOUND_FD)];
                self.start_with(cx, spec, &given, None)?
            }
            None => {
                let given = [(child_end.fd(), CHILD_FD)];
                self.start_with(cx, spec, &given, None)?
            }
        };
        drop(child_end);
        let unwound = unwound_pair.map(|(u_parent, u_child)| {
            drop(u_child);
            UnwoundChannel { channel: u_parent }
        });
        Ok((Started { child: Served { run, channel: parent }, pipes }, unwound))
    }

    fn start_with(
        &self,
        cx: &Cx,
        spec: &RunSpec<'_>,
        inherit: &[(super::BorrowedFd<'_>, u32)],
        confine: Option<&blaze_core::linked::run::ChildConfine<'_>>,
    ) -> Result<Started<Run>, RunError> {
        let refuse = |fault| RunError { step: RunStep::Start, proc: None, fault };
        let task = cx.deadline();
        if task.passed(self.io.now()) {
            return Err(refuse(RunFault::Stopped(Stopped::Deadline { span: RUN_SPAN, at: task.get() })));
        }
        let command = make_command(spec.program, spec.args, spec.env, spec.dir);
        let link = RunLink {
            inherit,
            own_group: spec.own_group,
            streams: spec.streams,
            arg0: spec.arg0.map(|it| it.as_ref()),
            parent_death: spec.parent_death,
            confine,
        };
        let started = start_run(&command, &link).map_err(|error: LinkError| refuse(RunFault::Host { what: error.op.what(), os: error.os }))?;
        let proc = ProcId(started.child.pid());
        let pipe = |fd, what| match DeadlineFd::new(fd, what) {
            Ok(fd) => Ok(OutPipe { fd, proc, io: self.io.clone(), task }),
            Err(error) => Err(RunError {
                step: RunStep::ReadOutput,
                proc: Some(proc),
                fault: RunFault::Host {
                    what: "making the pipe non-blocking (fcntl O_NONBLOCK)",
                    os: error.raw_os_error().unwrap_or(0),
                },
            }),
        };
        // A pipe refused here drops the child: killed and reaped.
        let stdout = started.stdout.map(|fd| pipe(fd, "a run child's standard output")).transpose()?;
        let stderr = started.stderr.map(|fd| pipe(fd, "a run child's standard error")).transpose()?;
        let rest = Rest { proc, io: self.io.clone(), task };
        Ok(Started { child: Run { child: started.child, own_group: spec.own_group, rest }, pipes: Pipes { stdout, stderr } })
    }
}

#[cfg(any(unix, windows))]
fn channel_fault(error: ChannelError) -> RunFault {
    #[cfg(unix)]
    if let ChannelError::Os { op: channel::ChannelOp::Wait, os } = error {
        if os == i32::from(blaze_sys::Errno::Canceled.raw()) {
            return RunFault::Stopped(Stopped::Cancelled { span: RUN_SPAN });
        }
    }
    RunFault::Channel(error)
}

#[cfg(any(unix, windows))]
impl Rest {
    fn error(&self, step: RunStep, fault: RunFault) -> RunError {
        RunError { step, proc: Some(self.proc), fault }
    }

    /// The earlier of `deadline` and the task's, and whether the task's is the one.
    fn capped(&self, deadline: Deadline) -> (Deadline, bool) {
        let until = deadline.min(self.task);
        (until, until < deadline)
    }

    fn stopped(&self, step: RunStep, at: Deadline) -> RunError {
        self.error(step, RunFault::Stopped(Stopped::Deadline { span: RUN_SPAN, at: at.get() }))
    }

    /// A read of `channel` by `deadline` (capped by the task's).
    #[cfg(any(unix, all(windows, target_arch = "aarch64")))]
    fn recv<A: Allocator>(&self, channel: &mut Channel, into: &mut blaze_own::Vec<u8, A>, most: u32, deadline: Deadline) -> Result<Message, RunError> {
        let (until, task_first) = self.capped(deadline);
        match channel.recv_message(into, most, until, &DriverClock(&self.io)) {
            Ok(Message::Deadline) if task_first && until.passed(self.io.now()) => Err(self.stopped(RunStep::Recv, until)),
            Ok(message) => Ok(message),
            Err(error) => Err(self.error(RunStep::Recv, channel_fault(error))),
        }
    }
}

#[cfg(any(unix, windows))]
impl Run {
    /// Its process id; also its group's where it leads one.
    pub fn id(&self) -> ProcId {
        self.rest.proc
    }

    /// The driver's clock, which every deadline here is on.
    pub fn now(&self) -> Duration {
        self.rest.io.now()
    }

    /// How it ended by `deadline` (capped by the task's), or the run back, still running.
    pub fn wait(self, deadline: Deadline) -> Result<Waited<Run>, RunError> {
        self.wait_rest(deadline).map(|waited| match waited {
            Waited::Running(run) => Waited::Running(run),
            Waited::Ended((exit, _rest)) => Waited::Ended(exit),
        })
    }

    /// Ended by `SIGKILL` (its group where it leads one) and reaped: how it ended.
    pub fn kill(self) -> Result<Exit, RunError> {
        self.kill_rest().map(|(exit, _rest)| exit)
    }

    /// `SIGTERM` to it (its group where it leads one). See [`RunChild::terminate`].
    pub fn terminate(&mut self) -> Result<(), RunError> {
        self.child.terminate().map_err(|error| self.rest.error(RunStep::Terminate, RunFault::Host { what: error.op.what(), os: error.os }))
    }

    fn wait_rest(self, deadline: Deadline) -> Result<Waited<Run, (Exit, Rest)>, RunError> {
        let (until, task_first) = self.rest.capped(deadline);
        let Run { child, own_group, rest } = self;
        match child.wait_until_on(until, &DriverClock(&rest.io)) {
            // The child drops with the error: killed and reaped.
            Ok(Waited::Running(_)) if task_first => Err(rest.stopped(RunStep::Wait, until)),
            Ok(Waited::Running(child)) => Ok(Waited::Running(Run { child, own_group, rest })),
            Ok(Waited::Ended(exit)) => Ok(Waited::Ended((exit, rest))),
            Err(error) => Err(rest.error(RunStep::Wait, RunFault::Host { what: error.op.what(), os: error.os })),
        }
    }

    fn kill_rest(self) -> Result<(Exit, Rest), RunError> {
        let Run { child, own_group, rest } = self;
        let killed = match own_group {
            true => child.kill_group(),
            false => child.kill_now(),
        };
        match killed {
            Ok(exit) => Ok((exit, rest)),
            Err(error) => Err(rest.error(RunStep::Kill, RunFault::Host { what: error.op.what(), os: error.os })),
        }
    }
}

#[cfg(any(unix, all(windows, target_arch = "aarch64")))]
impl Served {
    /// Its process id; also its group's where it leads one.
    pub fn id(&self) -> ProcId {
        self.run.id()
    }
}

#[cfg(any(unix, all(windows, target_arch = "aarch64")))]
impl RunChild for Served {
    type Left = ServedEnd;

    fn now(&self) -> Duration {
        self.run.now()
    }

    fn recv_message<A: Allocator>(
        &mut self,
        into: &mut blaze_own::Vec<u8, A>,
        most: u32,
        deadline: Deadline,
    ) -> Result<Message, RunError> {
        self.run.rest.recv(&mut self.channel, into, most, deadline)
    }

    fn send(&mut self, bytes: &[u8], deadline: Deadline) -> Result<(), RunError> {
        let rest = &self.run.rest;
        let (until, task_first) = rest.capped(deadline);
        match self.channel.send(bytes, until, &DriverClock(&rest.io)) {
            Ok(()) => Ok(()),
            Err(ChannelError::WriteDeadline { .. }) if task_first && until.passed(rest.io.now()) => {
                Err(rest.stopped(RunStep::Send, until))
            }
            Err(error) => Err(rest.error(RunStep::Send, channel_fault(error))),
        }
    }

    fn send_some(&mut self, bytes: &[u8], deadline: Deadline) -> Result<Write, RunError> {
        let rest = &self.run.rest;
        let (until, task_first) = rest.capped(deadline);
        match self.channel.send_some(bytes, until, &DriverClock(&rest.io)) {
            Ok(Write::Deadline) if task_first && until.passed(rest.io.now()) => Err(rest.stopped(RunStep::Send, until)),
            Ok(write) => Ok(write),
            Err(error) => Err(rest.error(RunStep::Send, channel_fault(error))),
        }
    }

    fn wait_ready(&mut self, want_read: bool, want_write: bool, deadline: Deadline) -> Result<ChannelReady, RunError> {
        let rest = &self.run.rest;
        let (until, task_first) = rest.capped(deadline);
        let ready = self.channel.wait_ready(want_read, want_write, until, &DriverClock(&rest.io))
            .map_err(|error| rest.error(RunStep::Recv, channel_fault(error)))?;
        if !ready.readable && !ready.writable && task_first && until.passed(rest.io.now()) {
            return Err(rest.stopped(RunStep::Recv, until));
        }
        Ok(ready)
    }

    fn wait_ready_or_wake(
        &mut self,
        want_read: bool,
        want_write: bool,
        wake: Option<&WakePipe>,
        deadline: Deadline,
    ) -> Result<(ChannelReady, bool), RunError> {
        let res = self.wait_ready_or_wake_fd(want_read, want_write, wake, None, deadline)?;
        Ok((res.channel, res.woken))
    }

    fn wait_ready_or_wake_fd(
        &mut self,
        want_read: bool,
        want_write: bool,
        wake: Option<&WakePipe>,
        extra_read: Option<blaze_sys::Fd>,
        deadline: Deadline,
    ) -> Result<PollReady, RunError> {
        let rest = &self.run.rest;
        let (until, task_first) = rest.capped(deadline);
        match self.channel.wait_ready_or_wake_fd(want_read, want_write, wake, extra_read, until, &DriverClock(&rest.io)) {
            Ok(res) if !res.channel.readable && !res.channel.writable && !res.woken && !res.extra_readable && task_first && until.passed(rest.io.now()) => {
                Err(rest.stopped(RunStep::Recv, until))
            }
            Ok(res) => Ok(res),
            Err(error) => Err(rest.error(RunStep::Recv, channel_fault(error))),
        }
    }

    fn wait(self, deadline: Deadline) -> Result<RunWaited<Served>, RunError> {
        let Served { run, channel } = self;
        Ok(match run.wait_rest(deadline)? {
            Waited::Running(run) => Waited::Running(Served { run, channel }),
            Waited::Ended((exit, rest)) => Waited::Ended(Reaped { exit, left: ServedEnd { channel, rest } }),
        })
    }

    fn kill(self) -> Result<Reaped<ServedEnd>, RunError> {
        let Served { run, channel } = self;
        let (exit, rest) = run.kill_rest()?;
        Ok(Reaped { exit, left: ServedEnd { channel, rest } })
    }

    fn terminate(&mut self) -> Result<(), RunError> {
        self.run.terminate()
    }
}

#[cfg(any(unix, all(windows, target_arch = "aarch64")))]
impl ServedEnd {
    /// The ended child's id (its pid is reaped: nothing is sent to it).
    pub fn id(&self) -> ProcId {
        self.rest.proc
    }

    /// The driver's clock, which every deadline here is on.
    pub fn now(&self) -> Duration {
        self.rest.io.now()
    }

    /// What the child wrote before its end, as [`RunChild::recv_message`] reads it; then
    /// [`Message::Closed`] (its end closed the channel).
    pub fn recv_message<A: Allocator>(&mut self, into: &mut blaze_own::Vec<u8, A>, most: u32, deadline: Deadline) -> Result<Message, RunError> {
        self.rest.recv(&mut self.channel, into, most, deadline)
    }
}

#[cfg(any(unix, windows))]
impl OutPipe {
    /// Up to `into.len()` bytes by `deadline` (capped by the starting task's): [`Read::Closed`]
    /// once the child and all it started have closed the pipe.
    pub fn read(&self, into: &mut [u8], deadline: Deadline) -> Result<Read, RunError> {
        let until = deadline.min(self.task);
        let error = |fault| RunError { step: RunStep::ReadOutput, proc: Some(self.proc), fault };
        match self.fd.read_some(into, until, &DriverClock(&self.io)) {
            Ok(Read::Deadline) if until < deadline && until.passed(self.io.now()) => {
                Err(error(RunFault::Stopped(Stopped::Deadline { span: RUN_SPAN, at: until.get() })))
            }
            Ok(Read::Bytes(len)) if len > into.len() => {
                Err(error(RunFault::Host { what: "pipe read exceeded the supplied buffer", os: 0 }))
            }
            Ok(read) => Ok(read),
            Err(fault) => Err(error(channel_fault(fault))),
        }
    }
}

impl fmt::Debug for Run {
    fn fmt(&self, #[cfg_attr(not(any(unix, windows)), expect(unused_variables, reason = "Run is unconstructible on unsupported targets"))] f: &mut fmt::Formatter<'_>) -> fmt::Result {
        #[cfg(any(unix, windows))]
        {
            write!(f, "Run({})", self.rest.proc)
        }
        #[cfg(not(any(unix, windows)))]
        match self.never {}
    }
}

impl fmt::Debug for Served {
    fn fmt(&self, #[cfg_attr(not(any(unix, all(windows, target_arch = "aarch64"))), expect(unused_variables, reason = "Served is unconstructible on unsupported targets"))] f: &mut fmt::Formatter<'_>) -> fmt::Result {
        #[cfg(any(unix, all(windows, target_arch = "aarch64")))]
        {
            write!(f, "Served({})", self.run.rest.proc)
        }
        #[cfg(not(any(unix, all(windows, target_arch = "aarch64"))))]
        match self.never {}
    }
}

impl fmt::Debug for ServedEnd {
    fn fmt(&self, #[cfg_attr(not(any(unix, all(windows, target_arch = "aarch64"))), expect(unused_variables, reason = "ServedEnd is unconstructible on unsupported targets"))] f: &mut fmt::Formatter<'_>) -> fmt::Result {
        #[cfg(any(unix, all(windows, target_arch = "aarch64")))]
        {
            write!(f, "ServedEnd({})", self.rest.proc)
        }
        #[cfg(not(any(unix, all(windows, target_arch = "aarch64"))))]
        match self.never {}
    }
}

#[cfg(not(any(unix, windows)))]
impl Spawner {
    /// Refuses loudly on targets without native linked-child spawning.
    pub fn start(&self, _cx: &Cx, _spec: &RunSpec<'_>) -> Result<Started<Run>, RunError> {
        Err(RunError {
            step: RunStep::Start,
            proc: None,
            fault: RunFault::Host {
                what: "bstd::procs::Spawner::start is not implemented on this OS",
                os: 0,
            },
        })
    }

    /// Refuses loudly on targets without native detached-child spawning.
    pub fn start_detached(&self, _cx: &Cx, _spec: &DetachedSpec<'_>) -> Result<ProcId, RunError> {
        Err(RunError {
            step: RunStep::Start,
            proc: None,
            fault: RunFault::Host {
                what: "bstd::procs::Spawner::start_detached is not implemented on this OS",
                os: 0,
            },
        })
    }

    /// Refuses loudly on targets without native served-child channels.
    pub fn start_served(&self, _cx: &Cx, _spec: &RunSpec<'_>) -> Result<Started<Served>, RunError> {
        Err(RunError {
            step: RunStep::Start,
            proc: None,
            fault: RunFault::Channel(ChannelError::Unsupported {
                op: blaze_core::linked::channel::ChannelOp::Pair,
                what: "bstd::procs::Spawner::start_served is not implemented on this OS",
            }),
        })
    }
}

#[cfg(not(any(unix, windows)))]
impl Run {
    pub fn id(&self) -> ProcId {
        match self.never {}
    }

    pub fn now(&self) -> Duration {
        match self.never {}
    }

    pub fn wait(self, _deadline: Deadline) -> Result<Waited<Run>, RunError> {
        match self.never {}
    }

    pub fn kill(self) -> Result<Exit, RunError> {
        match self.never {}
    }

    pub fn terminate(&mut self) -> Result<(), RunError> {
        match self.never {}
    }
}

#[cfg(not(any(unix, all(windows, target_arch = "aarch64"))))]
impl Served {
    pub fn id(&self) -> ProcId {
        match self.never {}
    }
}

#[cfg(not(any(unix, all(windows, target_arch = "aarch64"))))]
impl RunChild for Served {
    type Left = ServedEnd;

    fn now(&self) -> Duration {
        match self.never {}
    }

    fn recv_message<A: Allocator>(
        &mut self,
        _into: &mut blaze_own::Vec<u8, A>,
        _most: u32,
        _deadline: Deadline,
    ) -> Result<Message, RunError> {
        match self.never {}
    }

    fn send(&mut self, _bytes: &[u8], _deadline: Deadline) -> Result<(), RunError> {
        match self.never {}
    }

    fn send_some(&mut self, _bytes: &[u8], _deadline: Deadline) -> Result<Write, RunError> {
        match self.never {}
    }

    fn wait_ready(&mut self, _want_read: bool, _want_write: bool, _deadline: Deadline) -> Result<ChannelReady, RunError> {
        match self.never {}
    }

    fn wait_ready_or_wake(
        &mut self,
        _want_read: bool,
        _want_write: bool,
        _wake: Option<&WakePipe>,
        _deadline: Deadline,
    ) -> Result<(ChannelReady, bool), RunError> {
        match self.never {}
    }

    fn wait_ready_or_wake_fd(
        &mut self,
        _want_read: bool,
        _want_write: bool,
        _wake: Option<&WakePipe>,
        _extra_read: Option<blaze_sys::Fd>,
        _deadline: Deadline,
    ) -> Result<PollReady, RunError> {
        match self.never {}
    }

    fn wait(self, _deadline: Deadline) -> Result<RunWaited<Served>, RunError> {
        match self.never {}
    }

    fn kill(self) -> Result<Reaped<ServedEnd>, RunError> {
        match self.never {}
    }

    fn terminate(&mut self) -> Result<(), RunError> {
        match self.never {}
    }
}

#[cfg(not(any(unix, all(windows, target_arch = "aarch64"))))]
impl ServedEnd {
    pub fn id(&self) -> ProcId {
        match self.never {}
    }

    pub fn now(&self) -> Duration {
        match self.never {}
    }

    pub fn recv_message<A: Allocator>(
        &mut self,
        _into: &mut blaze_own::Vec<u8, A>,
        _most: u32,
        _deadline: Deadline,
    ) -> Result<Message, RunError> {
        match self.never {}
    }
}

#[cfg(not(any(unix, windows)))]
impl OutPipe {
    pub fn read(&self, _into: &mut [u8], _deadline: Deadline) -> Result<Read, RunError> {
        match self.never {}
    }
}

#[cfg(all(test, target_os = "windows"))]
mod windows_tests {
    use super::*;

    #[test]
    fn windows_host_spawner_runs_cmd_pipes_exit_codes_and_served() {
        let io = crate::test::native(crate::rt::start_dir()).expect("native Windows world");
        let spawner = io.need_host().and_then(|host| host.spawner()).expect("Host::spawner on Windows");
        let cx = io.cx(Duration::from_secs(30), crate::mem::TASK_FRAME).expect("task cx");
        let bound = Deadline::after(io.now(), Duration::from_secs(20));

        // 1. stdout pipe + Exit::Exited(0)
        let hello_spec = RunSpec {
            program: "cmd.exe",
            arg0: None,
            args: &["/C", "echo", "hello"],
            env: &[],
            dir: ".",
            streams: Streams::PIPED,
            own_group: true,
            parent_death: ParentDeath::STRONGEST,
        };
        let Started { child, pipes } = spawner.start(&cx, &hello_spec).expect("Spawner::start hello");
        let stdout = pipes.stdout.expect("stdout OutPipe");
        let mut buf = [0u8; 256];
        let mut used = 0;
        loop {
            assert!(used < buf.len(), "unexpectedly long output from echo hello");
            match stdout.read(&mut buf[used..], bound).expect("OutPipe::read") {
                Read::Bytes(n) => used += n,
                Read::Closed => break,
                Read::Deadline => panic!("OutPipe::read hit deadline before child closed pipe"),
            }
        }
        let Waited::Ended(exit) = child.wait(bound).expect("Run::wait") else {
            panic!("cmd.exe still running");
        };
        assert_eq!(exit, Exit::Exited(0));
        assert_eq!(core::str::from_utf8(&buf[..used]).expect("utf8").trim(), "hello");

        // 2. Exit::Exited(7)
        let exit7_spec = RunSpec {
            program: "cmd.exe",
            arg0: None,
            args: &["/C", "exit", "/B", "7"],
            env: &[],
            dir: ".",
            streams: Streams::PIPED,
            own_group: true,
            parent_death: ParentDeath::STRONGEST,
        };
        let Started { child, .. } = spawner.start(&cx, &exit7_spec).expect("Spawner::start exit 7");
        let Waited::Ended(exit) = child.wait(bound).expect("Run::wait exit 7") else {
            panic!("cmd.exe exit 7 still running");
        };
        assert_eq!(exit, Exit::Exited(7));

        // 3. start_detached returns a valid PID
        let detached = DetachedSpec {
            program: "cmd.exe",
            args: &["/C", "exit", "/B", "0"],
            env: &[],
            dir: ".",
        };
        let pid = spawner.start_detached(&cx, &detached).expect("Spawner::start_detached");
        assert!(pid.0 > 0, "expected positive detached PID, got {pid}");

        #[cfg(target_arch = "aarch64")]
        {
            let Started { child, pipes } = spawner.start_served(&cx, &hello_spec).expect("start_served");
            let got = drain(&pipes.stdout.expect("stdout"), bound);
            assert_eq!(core::str::from_utf8(&got).expect("utf8").trim(), "hello");
            let Waited::Ended(reaped) = child.wait(bound).expect("served wait") else {
                panic!("served cmd.exe still running");
            };
            assert_eq!(reaped.exit, Exit::Exited(0));
        }
        #[cfg(not(target_arch = "aarch64"))]
        {
            let error = spawner.start_served(&cx, &hello_spec).err().expect("unsupported channel");
            assert!(matches!(error.fault, RunFault::Channel(ChannelError::Unsupported { .. })));
        }
    }

    #[test]
    fn windows_spawner_kill_on_job_close_cleans_up_dropped_run() {
        let io = crate::test::native(crate::rt::start_dir()).expect("native Windows world");
        let spawner = io.need_host().and_then(|host| host.spawner()).expect("Host::spawner on Windows");
        let cx = io.cx(Duration::from_secs(30), crate::mem::TASK_FRAME).expect("task cx");
        let spec = RunSpec {
            program: "cmd.exe",
            arg0: None,
            args: &["/C", "ping -n 30 127.0.0.1 > NUL"],
            env: &[],
            dir: ".",
            streams: Streams { stdin: Input::Null, stdout: Output::Null, stderr: Output::Null },
            own_group: true,
            parent_death: ParentDeath::STRONGEST,
        };
        let Started { child, .. } = spawner.start(&cx, &spec).expect("Spawner::start sleeper");
        let pid = child.id().0;
        let soon = Deadline::after(child.now(), Duration::from_millis(50));
        let Waited::Running(child) = child.wait(soon).expect("short wait") else {
            panic!("sleeper exited unexpectedly early");
        };
        assert_eq!(blaze_sys::windows::threading::is_process_alive(pid), Ok(true));

        drop(child);

        let clock = blaze_core::wait::Monotonic::new();
        let limit = Deadline::after(blaze_core::wait::Clock::now(&clock), Duration::from_secs(5));
        let mut dead = false;
        while !limit.passed(blaze_core::wait::Clock::now(&clock)) {
            if blaze_sys::windows::threading::is_process_alive(pid) == Ok(false) {
                dead = true;
                break;
            }
            let _ = blaze_core::wait::sleep_until(
                "poll dropped Run exit",
                Deadline::after(blaze_core::wait::Clock::now(&clock), Duration::from_millis(20)),
                &clock,
            );
        }
        assert!(dead, "dropped Run pid {pid} survived KILL_ON_JOB_CLOSE");
    }
}
