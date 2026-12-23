//! Other processes (packages/runtime/std.md, "The rest of the set", `Procs`): list them,
//! signal one, inspect one. Separate from one's own pid and exit, which are [`Host`]'s; made
//! from it ([`Host::procs`]) and narrowed to one process by [`Procs::only`], which never
//! widens.
//!
//! **Provider.** The simulation only ([`crate::hosted::SimHost::procs`]): blaze-core's one
//! signal effect is `Kill` of a child it spawned, and it has none that lists or signals
//! another process.
//!
//! [`Host`]: crate::host::Host
//! [`Host::procs`]: crate::host::Host::procs

use core::fmt;

use blaze_mem::Frame;
use blaze_own::Vec;

use crate::{
    Stopped,
    cx::Cx,
    hosted::{self, Refused},
    io::Io,
    narrow::Allowed,
};

/// A process's id.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub struct ProcId(pub u32);

impl fmt::Display for ProcId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.0)
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Signal {
    Interrupt,
    Terminate,
    Kill,
    Stop,
    Continue,
}

/// What a process is.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ProcInfo {
    pub id: ProcId,
    pub parent: ProcId,
    pub alive: bool,
}

/// A process of the simulated host. A `Terminate` or a `Kill` sent to it ends it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct SimProc {
    pub id: ProcId,
    pub parent: ProcId,
    pub alive: bool,
}

/// What a call on other processes was.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ProcsOp {
    List,
    Signal,
    Inspect,
    /// Starting a linked child ([`Spawner::start_linked`]).
    StartLinked,
    /// Waiting for a linked child ([`Linked::wait_until`]).
    WaitLinked,
    /// Killing a linked child's group ([`Linked::kill_group`]).
    KillGroup,
}

/// A call on other processes that failed: the call, the process (none for a list) and how.
#[derive(Clone, PartialEq, Eq, Debug)] // clone: an error
pub struct ProcsError {
    pub op: ProcsOp,
    pub proc: Option<ProcId>,
    pub kind: Refused,
}

impl fmt::Display for ProcsError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.proc {
            Some(proc) => write!(f, "blaze_runtime::procs {:?} of process {proc}: {}", self.op, self.kind),
            None => write!(f, "blaze_runtime::procs {:?} of the host's processes: {}", self.op, self.kind),
        }
    }
}

impl core::error::Error for ProcsError {}

/// Other processes: from [`crate::host::Host::procs`].
#[derive(Clone)]
pub struct Procs {
    io: Io,
    allowed: Allowed<ProcId>,
}

impl Procs {
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub(crate) fn new(io: Io) -> Procs {
        Procs { io, allowed: Allowed::Any }
    }

    /// Only the process `proc`, if this reaches it already.
    pub fn only(&self, proc: ProcId) -> Procs {
        Procs { io: self.io.clone(), allowed: self.allowed.one(&proc, self.io.plant()) }
    }

    /// Each process this reaches, in the host's order, in `frame`.
    pub fn list<'a>(&self, cx: &Cx, frame: &'a Frame) -> Result<Vec<ProcInfo, &'a Frame>, ProcsError> {
        let mut found = Vec::new_in(frame);
        let listed = hosted::call(&self.io, cx, |host| {
            for it in host.procs.iter().filter(|it| self.allowed.allows(&it.id)) {
                found
                    .try_reserve(1)
                    .map_err(|_| Stopped::OutOfMemory { arena: "blaze_runtime::procs list", asked: size_of::<ProcInfo>() })?;
                found.push(ProcInfo { id: it.id, parent: it.parent, alive: it.alive });
            }
            Ok(())
        });
        match listed {
            Ok(()) => Ok(found),
            Err(kind) => Err(ProcsError { op: ProcsOp::List, proc: None, kind }),
        }
    }

    /// `f` on the process `proc`, if this reaches it and the host has it.
    fn with_proc<R>(
        &self,
        cx: &Cx,
        op: ProcsOp,
        proc: ProcId,
        f: impl FnOnce(&mut SimProc) -> R,
    ) -> Result<R, ProcsError> {
        let refuse = |kind| ProcsError { op, proc: Some(proc), kind };
        if !self.allowed.allows(&proc) {
            return Err(refuse(Refused::NotAllowed));
        }
        hosted::call(&self.io, cx, |host| match host.procs.iter_mut().find(|it| it.id == proc) {
            Some(found) => Ok(f(found)),
            None => Err(Refused::NotFound),
        })
        .map_err(refuse)
    }

    /// What the process `proc` is.
    pub fn inspect(&self, cx: &Cx, proc: ProcId) -> Result<ProcInfo, ProcsError> {
        self.with_proc(cx, ProcsOp::Inspect, proc, |it| ProcInfo { id: it.id, parent: it.parent, alive: it.alive })
    }

    /// `signal` sent to the process `proc`.
    pub fn signal(&self, cx: &Cx, proc: ProcId, signal: Signal) -> Result<(), ProcsError> {
        self.with_proc(cx, ProcsOp::Signal, proc, |it| {
            if matches!(signal, Signal::Terminate | Signal::Kill) {
                it.alive = false;
            }
        })?;
        let _ = self.io.script(|host| host.signals.push((proc, signal)));
        Ok(())
    }
}

impl fmt::Debug for Procs {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Procs({:?})", self.allowed)
    }
}

/// D177: one way to run a program hermetically.
pub mod hermetic;
/// Zero-alloc typed linear process requests (`SpawnReq`, `WaitExitReq`, `KillReq`) and inert
/// generational [`req::ChildHandle`].
pub mod req;

pub use blaze_core::linked::{Exit, Waited, channel::ChannelError};

/// The authority to start child processes: from [`crate::host::Host::spawner`].
#[derive(Clone)]
pub struct Spawner {
    #[cfg_attr(not(any(unix, windows)), expect(dead_code, reason = "only Unix and Windows spawners read io"))]
    pub(in crate::procs) io: Io,
}

impl Spawner {
    /// The native world's spawner on Unix and Windows; the simulation and other targets refuse it by name.
    pub(crate) fn of(io: &Io) -> Result<Spawner, crate::io::Missing> {
        #[cfg(any(unix, windows))]
        {
            match io.is_sim() {
                true => Err(crate::io::Missing { capability: "spawner" }),
                false => Ok(Spawner { io: io.clone() }),
            }
        }
        #[cfg(not(any(unix, windows)))]
        {
            let _ = io;
            Err(crate::io::Missing { capability: "spawner" })
        }
    }
}

impl fmt::Debug for Spawner {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("Spawner")
    }
}

/// What a step on a run child was.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum RunStep {
    Start,
    Recv,
    Send,
    Wait,
    Kill,
    /// SIGTERM sent to it (`RunChild::terminate`).
    Terminate,
    ReadOutput,
}

/// How a step on a run child failed.
#[derive(Clone, PartialEq, Eq, Debug)] // clone: an error
pub enum RunFault {
    /// blaze-core refused or failed it, saying `what`, with raw OS errno `os` (0 when none).
    Host { what: &'static str, os: i32 },
    /// The channel: torn, too long, hung up, a write past its deadline, a system error.
    Channel(ChannelError),
    /// The task's deadline passed first, or the task was cancelled.
    Stopped(Stopped),
}

/// A step on a run child that failed: the step, the child (none before it started) and how.
#[derive(Clone, PartialEq, Eq, Debug)] // clone: an error
pub struct RunError {
    pub step: RunStep,
    pub proc: Option<ProcId>,
    pub fault: RunFault,
}

impl fmt::Display for RunError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.proc {
            Some(proc) => write!(f, "blaze_runtime::procs run child {proc}, {:?}: ", self.step)?,
            None => write!(f, "blaze_runtime::procs run child, {:?}: ", self.step)?,
        }
        match &self.fault {
            RunFault::Host { what, os: 0 } => write!(f, "the host refused: {what}"),
            RunFault::Host { what, os } => write!(f, "the host refused: {what}: {}", blaze_core::linked::OsError(*os)),
            RunFault::Channel(error) => write!(f, "{error}"),
            RunFault::Stopped(stopped) => write!(f, "{stopped}"),
        }
    }
}

impl core::error::Error for RunError {}

// Children started linked to this process (test zygote, run parent): platform-independent
// value types and traits are shared across all targets; native spawning is Unix-only until
// Windows linked/served process support lands (issue #1389).
mod linked;
#[cfg(target_os = "linux")]
pub use self::linked::run::{TestSandbox, UNWOUND_FD, UnwoundChannel};
pub use self::linked::run::{
    CHILD_FD, ChannelReady, DetachedSpec, Input, Message, OutPipe, Output, PREFIX, ParentDeath, Pipes, PollReady,
    Read, Reaped, Run, RunChild, RunSpec, RunWaited, Served, ServedEnd, Started, Streams, WakePipe, Write,
    whole_messages,
};
#[cfg(any(unix, windows))]
pub use self::linked::output::{
    Collect, CollectPlant, Collected, Collector, Got, OutStream, OutputError, OutputFault, OutputOpts, OutputSpec, Part, PartFault,
    SLICE as OUTPUT_SLICE, Step as CollectStep,
};
#[cfg(unix)]
pub use self::linked::{
    BorrowedFd, Linked, LinkedSpec,
    sim_child::{Act, MOST_DELAY, SimChild},
    sim_term::{OnTerminate, SIGTERM, TermChild},
};
/// The run parent's own signals while its program runs (decision D103): SIGINT and SIGQUIT
/// ignored, SIGTERM forwarded and then the program's end waited for a bounded grace.
pub use blaze_core::run_signals::{Arrived, GRACE, ParentSignals, Relay, RelayAct, Scripted, SignalError};
/// A command's own stop and status requests while it works (`blaze engine-check`).
pub use blaze_core::run_signals::{By, Requests};
#[cfg(unix)]
pub use blaze_core::run_signals::{Asked, Held};
/// Unified DRY command interrupt & cancellation handle across all `blaze` commands (Rule 30).
pub use blaze_core::interrupt::{
    CancelToken, ChildPgidGuard, CommandInterrupt, CommandInterruptOpts, EMERGENCY_TTY_RESTORE,
    FaultReport, ForegroundGuard, InterruptCore, MAX_CHILD_PGIDS, SignalDecision, SignalEvent,
    SignalMode,
};
