//! Thin IO driver over `bstd::procs::RunChild` / `Spawner` for the confined, reusable
//! `blaze-opt` child helper (mirrors `crates/blaze-cc/src/driver.rs`).
//!
//! Decides nothing: every protocol check, limit, confinement check, and deadline belongs to
//! [`SessionState`](crate::job::SessionState). [`Session`] keeps one helper child alive across
//! many compile requests (`compile_one`), guaranteeing a fresh `llvm::LLVMContext` per job.

use core::cell::RefCell;
use core::time::Duration;

use blaze_own::{AVec, Alloc, Vec};
use bstd::{
    Deadline,
    cx::Cx,
    procs::{Exit, Input, Message, Output, ParentDeath, RunChild, RunError, RunSpec, Served, Spawner, Streams, Waited},
};

use crate::{
    job::{Effect, Ended, Event, Phase, SessionError, SessionOpts, SessionState, StepError},
    wire::{CompileRequest, CompileResponse, Confinement, PREFIX},
};

/// Maximum bytes in a single channel message from `blaze-opt` (4 MiB; chunks are <= 1 MiB).
pub const MOST_MESSAGE: u32 = 4 << 20;

/// Why the driver stopped (protocol/helper errors live in `SessionError`).
#[derive(Debug)]
pub enum DriverError {
    Run(RunError),
    Session(SessionError),
    Step(StepError),
    NoChild,
    NoResponse,
    Busy,
}

/// Seam implemented by a reusable `blaze-opt` worker (native [`Session<Served>`] or scripted
/// `Session<SimChild>` / in-memory test double).
pub trait Worker {
    fn compile<'a>(
        &self,
        req: &CompileRequest<'_>,
        deadline_ns: u64,
        alloc: Alloc<'a>,
    ) -> Result<CompileResponse<'a>, DriverError>;
}

/// Reusable confined `blaze-opt` worker over any `bstd::procs::RunChild`.
pub struct Session<'a, C: RunChild> {
    child: Option<C>,
    state: SessionState<'a>,
    inbox: AVec<'a, u8>,
    next_job_id: u32,
}

impl<'a, C: RunChild> Session<'a, C> {
    /// Spawns the child via `start` and completes the `Hello` confinement + LLVM version handshake.
    pub fn start(
        start: impl FnOnce() -> Result<C, RunError>,
        opts: SessionOpts<'a>,
    ) -> Result<Session<'a, C>, DriverError> {
        let alloc = opts.alloc;
        let mut session = Session {
            child: None,
            state: SessionState::new(opts),
            inbox: Vec::new_in(alloc),
            next_job_id: 1,
        };
        let mut starter = Some(start);
        session.drive_until(|phase| phase == Phase::Idle, &mut starter)?;
        Ok(session)
    }

    /// Runs one compile request against the live helper process and returns its assembled response.
    pub fn compile_one(&mut self, req: &CompileRequest<'_>, deadline_ns: u64) -> Result<CompileResponse<'a>, DriverError> {
        self.state.start_compile(req, deadline_ns).map_err(DriverError::Step)?;
        let mut none_start: Option<fn() -> Result<C, RunError>> = None;
        self.drive_until(|phase| phase == Phase::Idle, &mut none_start)?;
        self.state.take_response().ok_or(DriverError::NoResponse)
    }

    /// Allocates the next monotonic `job_id` for this session.
    pub fn next_job_id(&mut self) -> u32 {
        let id = self.next_job_id;
        self.next_job_id = self.next_job_id.wrapping_add(1).max(1);
        id
    }

    /// Sends `Shutdown` (`0x82`) and waits for the helper to exit cleanly with status 0.
    pub fn shutdown(mut self, deadline_ns: u64) -> Result<(), DriverError> {
        self.state.start_shutdown(deadline_ns).map_err(DriverError::Step)?;
        let mut none_start: Option<fn() -> Result<C, RunError>> = None;
        self.drive_until(|phase| phase == Phase::Done, &mut none_start)?;
        Ok(())
    }

    fn drive_until<F: FnOnce() -> Result<C, RunError>>(
        &mut self,
        done: impl Fn(Phase) -> bool,
        starter: &mut Option<F>,
    ) -> Result<(), DriverError> {
        loop {
            while let Some(effect) = self.state.next_effect() {
                match effect {
                    Effect::Spawn => {
                        let begin = starter.take().ok_or(DriverError::NoChild)?;
                        let started = begin().map_err(DriverError::Run)?;
                        let now = nanos(started.now());
                        self.child = Some(started);
                        self.state.step(now, Event::Spawned).map_err(DriverError::Step)?;
                    }
                    Effect::Send(bytes) => {
                        let c = self.child.as_mut().ok_or(DriverError::NoChild)?;
                        c.send(bytes.as_slice(), deadline_of(&self.state)).map_err(DriverError::Run)?;
                    }
                    Effect::Kill => {
                        if let Some(c) = self.child.take() {
                            c.kill().map_err(DriverError::Run)?;
                        }
                    }
                }
            }

            let phase = self.state.phase();
            if phase == Phase::Failed {
                return Err(DriverError::Session(
                    self.state.error().unwrap_or(SessionError::OutOfStep { phase }),
                ));
            }
            if done(phase) {
                return Ok(());
            }

            let until = deadline_of(&self.state);
            let c = self.child.take().ok_or(DriverError::NoChild)?;
            if phase == Phase::ShuttingDown {
                self.child = wait_child(c, until, &mut self.state)?;
                continue;
            }
            let mut c = c;
            match c.recv_message(&mut self.inbox, MOST_MESSAGE, until).map_err(DriverError::Run)? {
                Message::Whole { len } => {
                    self.state
                        .step(nanos(c.now()), Event::Message(&self.inbox[PREFIX..len]))
                        .map_err(DriverError::Step)?;
                    let left = self.inbox.len() - len;
                    self.inbox.copy_within(len.., 0);
                    self.inbox.truncate(left);
                    self.child = Some(c);
                }
                Message::Deadline => {
                    self.state.step(nanos(c.now()), Event::Waited).map_err(DriverError::Step)?;
                    self.child = Some(c);
                }
                Message::Closed => {
                    self.state.step(nanos(c.now()), Event::Closed).map_err(DriverError::Step)?;
                    self.child = wait_child(c, until, &mut self.state)?;
                }
            }
        }
    }
}

/// Single-threaded interior-mutable wrapper around [`Session`] implementing [`Worker`] so
/// [`crate::LlvmTier`] can satisfy `blaze_tier::Tier::emit(&self, ...)`.
pub struct CellWorker<'a, C: RunChild> {
    inner: RefCell<Session<'a, C>>,
}

impl<'a, C: RunChild> CellWorker<'a, C> {
    pub fn new(session: Session<'a, C>) -> CellWorker<'a, C> {
        CellWorker { inner: RefCell::new(session) }
    }

    pub fn into_inner(self) -> Session<'a, C> {
        self.inner.into_inner()
    }
}

impl<C: RunChild> Worker for CellWorker<'_, C> {
    fn compile<'a>(
        &self,
        req: &CompileRequest<'_>,
        deadline_ns: u64,
        alloc: Alloc<'a>,
    ) -> Result<CompileResponse<'a>, DriverError> {
        let mut guard = self.inner.try_borrow_mut().map_err(|_| DriverError::Busy)?;
        let mut owned_req = *req;
        if owned_req.job_id == 0 {
            owned_req.job_id = guard.next_job_id();
        }
        let resp = guard.compile_one(&owned_req, deadline_ns)?;
        // Copy into caller's `alloc` so response lifetime is decoupled from session lifetime.
        Ok(CompileResponse {
            job_id: resp.job_id,
            status: resp.status,
            object: Vec::from_slice_in(resp.object.as_slice(), alloc),
            remarks: Vec::from_slice_in(resp.remarks.as_slice(), alloc),
            bitcode: Vec::from_slice_in(resp.bitcode.as_slice(), alloc),
            assembly: Vec::from_slice_in(resp.assembly.as_slice(), alloc),
            error: blaze_own::String::from_str_in(resp.error.as_str(), alloc),
        })
    }
}

/// Starts a native confined `blaze-opt` child process using `bstd::procs::Spawner`:
/// empty environment, cwd `/`, stdin/stdout/stderr `/dev/null`, own process group,
/// killed on parent death (`ParentDeath::STRONGEST`).
pub fn start_native<'a>(
    cx: &Cx,
    spawner: &Spawner,
    helper: &str,
    opts: SessionOpts<'a>,
) -> Result<Session<'a, Served>, DriverError> {
    let spec = RunSpec {
        program: helper,
        arg0: None,
        args: &["--serve"],
        env: &[],
        dir: "/",
        streams: Streams { stdin: Input::Null, stdout: Output::Null, stderr: Output::Null },
        own_group: true,
        parent_death: ParentDeath::STRONGEST,
    };
    Session::start(|| spawner.start_served(cx, &spec).map(|started| started.child), opts)
}

/// Convenience one-shot helper: starts `blaze-opt`, runs one compile request, shuts it down cleanly.
pub fn run_native_once<'a>(
    cx: &Cx,
    spawner: &Spawner,
    helper: &str,
    confinement: Confinement,
    req: &CompileRequest<'_>,
    deadline_ns: u64,
    alloc: Alloc<'a>,
) -> Result<CompileResponse<'a>, DriverError> {
    let opts = SessionOpts::pinned(alloc, confinement, deadline_ns);
    let mut session = start_native(cx, spawner, helper, opts)?;
    let resp = session.compile_one(req, deadline_ns)?;
    let _ = session.shutdown(deadline_ns);
    Ok(resp)
}

/// Platform default confinement expected from `blaze-opt`.
pub const fn host_confinement() -> Confinement {
    #[cfg(target_os = "macos")]
    {
        Confinement::Seatbelt
    }
    #[cfg(target_os = "linux")]
    {
        Confinement::Seccomp
    }
    #[cfg(not(any(target_os = "macos", target_os = "linux")))]
    {
        Confinement::None
    }
}

fn wait_child<C: RunChild>(
    c: C,
    until: Deadline,
    state: &mut SessionState<'_>,
) -> Result<Option<C>, DriverError> {
    let before = nanos(c.now());
    match c.wait(until).map_err(DriverError::Run)? {
        Waited::Ended(reaped) => {
            let ended = match reaped.exit {
                Exit::Exited(code) => Ended::Exited(code),
                Exit::Signaled(sig) => Ended::Signaled(sig),
            };
            state.step(before, Event::Exited(ended)).map_err(DriverError::Step)?;
            Ok(None)
        }
        Waited::Running(c) => {
            state.step(nanos(c.now()), Event::Waited).map_err(DriverError::Step)?;
            Ok(Some(c))
        }
    }
}

fn deadline_of(state: &SessionState<'_>) -> Deadline {
    match state.next_deadline() {
        Some(at) => Deadline::at(Duration::from_nanos(at)),
        None => Deadline::PASSED,
    }
}

fn nanos(d: Duration) -> u64 {
    u64::try_from(d.as_nanos()).unwrap_or(u64::MAX)
}
