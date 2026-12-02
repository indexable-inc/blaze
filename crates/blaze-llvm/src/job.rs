//! Sans-IO state machine for one confined, reusable `blaze-opt` helper session.
//!
//! Lifecycle:
//! - `Start` -> `Effect::Spawn` -> `Event::Spawned` -> `Greeting`
//! - `Greeting` -> `Event::Message(Hello)` (checks `MAGIC`, `VERSION`, `Confinement`,
//!   pinned LLVM version) -> `Idle`
//! - `Idle` -> `start_compile(req)` -> `Effect::Send(Compile)` -> `Compiling { job_id }`
//! - `Compiling` -> 0..N `Event::Message(Out)` + `Event::Message(Done)` -> `Idle` (ready for
//!   the next job, with a fresh `LLVMContext` in the helper!)
//! - `Idle` -> `shutdown()` -> `Effect::Send(Shutdown)` -> `ShuttingDown` -> `Exited(0)` -> `Done`
//!
//! Every limit and deadline is checked here (Rule 18); the thin driver (`driver.rs`) decides
//! nothing and only translates [`Effect`]s into `RunChild` calls.

#![blaze::sans_io]

use blaze_own::{ADeque, AVec, Alloc, String, Vec, VecDeque};

use crate::{
    PINNED_LLVM_VERSION,
    wire::{
        self, CompileRequest, CompileResponse, Confinement, DoneStatus, EncodeFault, FromHelper, OutKind, WireFault,
    },
};

/// Resource limits enforced on one `blaze-opt` helper session (Rule 18).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct JobLimits {
    /// Maximum `.ll` IR bytes accepted for one compile request.
    pub max_ir_bytes: u64,
    /// Maximum native object bytes accepted back for one compile job.
    pub max_obj_bytes: u64,
    /// Maximum YAML remarks bytes accepted back for one compile job.
    pub max_remarks_bytes: u64,
    /// Maximum emitted bitcode bytes accepted back for one compile job.
    pub max_bitcode_bytes: u64,
    /// Maximum error message bytes accepted in `Done`.
    pub max_error_bytes: u32,
    /// Maximum bytes in a single channel message (matches `MOST_MESSAGE`).
    pub max_message_bytes: u32,
}

impl JobLimits {
    /// Production defaults for single-function LLVM optimization jobs.
    pub const STANDARD: JobLimits = JobLimits {
        max_ir_bytes: 64 << 20,
        max_obj_bytes: 64 << 20,
        max_remarks_bytes: 16 << 20,
        max_bitcode_bytes: 64 << 20,
        max_error_bytes: 1 << 20,
        max_message_bytes: 4 << 20,
    };
}

/// Configuration for [`SessionState::new`].
#[derive(Clone, Copy, Debug)]
pub struct SessionOpts<'a> {
    pub alloc: Alloc<'a>,
    pub limits: JobLimits,
    /// Minimum OS confinement the helper must report in `Hello`.
    pub confinement: Confinement,
    /// Expected LLVM `(major, minor, patch)` version (defaults to [`PINNED_LLVM_VERSION`]).
    pub llvm_version: (u16, u16, u16),
    /// Handshake deadline on the driver's clock, in nanoseconds.
    pub hello_deadline: u64,
}

impl<'a> SessionOpts<'a> {
    pub fn pinned(alloc: Alloc<'a>, confinement: Confinement, hello_deadline: u64) -> SessionOpts<'a> {
        SessionOpts {
            alloc,
            limits: JobLimits::STANDARD,
            confinement,
            llvm_version: PINNED_LLVM_VERSION,
            hello_deadline,
        }
    }
}

/// How the helper process exited.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Ended {
    Exited(i32),
    Signaled(i32),
}

/// Current phase of the helper session.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Phase {
    Start,
    Greeting,
    Idle,
    Compiling { job_id: u32 },
    ShuttingDown,
    Done,
    Failed,
}

/// Event delivered by the driver to [`SessionState::step`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Event<'e> {
    Spawned,
    Message(&'e [u8]),
    Closed,
    Exited(Ended),
    Waited,
}

/// Effect requested by [`SessionState`] for the driver to perform.
#[derive(Debug)]
pub enum Effect<'a> {
    Spawn,
    Send(AVec<'a, u8>),
    Kill,
}

/// Why a helper session failed permanently.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SessionError {
    Wire(WireFault),
    Encode(EncodeFault),
    Version { got: u16 },
    LlvmVersion { want: (u16, u16, u16), got: (u16, u16, u16) },
    Unconfined { want: Confinement, got: Confinement },
    JobIdMismatch { want: u32, got: u32 },
    IrOver { len: u64, most: u64 },
    OutputOver { kind: OutKind, most: u64 },
    ErrorOver { most: u32 },
    NoObject,
    OutOfStep { phase: Phase },
    Crashed { ended: Ended, phase: Phase },
    Deadline { at: u64 },
}

/// Misuse of [`SessionState`] by the driver.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum StepError {
    AfterEnd { phase: Phase },
    Unexpected { phase: Phase },
    NotIdle { phase: Phase },
}

struct ActiveJob<'a> {
    job_id: u32,
    deadline: u64,
    object: AVec<'a, u8>,
    remarks: AVec<'a, u8>,
    bitcode: AVec<'a, u8>,
    assembly: AVec<'a, u8>,
}

enum State<'a> {
    Start { hello_deadline: u64 },
    Greeting { deadline: u64 },
    Idle,
    Compiling(ActiveJob<'a>),
    ShuttingDown { deadline: u64 },
    Done,
    Failed(SessionError),
}

/// Reusable sans-IO state machine for one confined `blaze-opt` child process.
pub struct SessionState<'a> {
    state: State<'a>,
    alloc: Alloc<'a>,
    limits: JobLimits,
    confinement: Confinement,
    llvm_version: (u16, u16, u16),
    effects: ADeque<'a, Effect<'a>>,
    completed: Option<CompileResponse<'a>>,
}

impl<'a> SessionState<'a> {
    pub fn new(opts: SessionOpts<'a>) -> SessionState<'a> {
        let mut effects = VecDeque::new_in(opts.alloc);
        effects.push_back(Effect::Spawn);
        SessionState {
            state: State::Start { hello_deadline: opts.hello_deadline },
            alloc: opts.alloc,
            limits: opts.limits,
            confinement: opts.confinement,
            llvm_version: opts.llvm_version,
            effects,
            completed: None,
        }
    }

    pub fn phase(&self) -> Phase {
        match &self.state {
            State::Start { .. } => Phase::Start,
            State::Greeting { .. } => Phase::Greeting,
            State::Idle => Phase::Idle,
            State::Compiling(job) => Phase::Compiling { job_id: job.job_id },
            State::ShuttingDown { .. } => Phase::ShuttingDown,
            State::Done => Phase::Done,
            State::Failed(_) => Phase::Failed,
        }
    }

    pub fn next_effect(&mut self) -> Option<Effect<'a>> {
        self.effects.pop_front()
    }

    pub fn next_deadline(&self) -> Option<u64> {
        match &self.state {
            State::Start { hello_deadline } => Some(*hello_deadline),
            State::Greeting { deadline } | State::ShuttingDown { deadline } => Some(*deadline),
            State::Compiling(job) => Some(job.deadline),
            State::Idle | State::Done | State::Failed(_) => None,
        }
    }

    pub fn error(&self) -> Option<SessionError> {
        match self.state {
            State::Failed(err) => Some(err),
            _ => None,
        }
    }

    /// Takes the completed [`CompileResponse`] produced by the most recent `Done` message.
    pub fn take_response(&mut self) -> Option<CompileResponse<'a>> {
        self.completed.take()
    }

    /// Submits a compile request while the session is [`Phase::Idle`].
    pub fn start_compile(&mut self, req: &CompileRequest<'_>, deadline: u64) -> Result<(), StepError> {
        let phase = self.phase();
        if phase != Phase::Idle {
            return Err(StepError::NotIdle { phase });
        }
        let ir_len = req.ir_bytes.len() as u64;
        if ir_len > self.limits.max_ir_bytes {
            self.fail(SessionError::IrOver { len: ir_len, most: self.limits.max_ir_bytes });
            return Ok(());
        }
        let mut frame = Vec::new_in(self.alloc);
        match wire::encode_compile(&mut frame, req) {
            Ok(()) => {
                self.effects.push_back(Effect::Send(frame));
                self.state = State::Compiling(ActiveJob {
                    job_id: req.job_id,
                    deadline,
                    object: Vec::new_in(self.alloc),
                    remarks: Vec::new_in(self.alloc),
                    bitcode: Vec::new_in(self.alloc),
                    assembly: Vec::new_in(self.alloc),
                });
            }
            Err(fault) => self.fail(SessionError::Encode(fault)),
        }
        Ok(())
    }

    /// Requests graceful shutdown while [`Phase::Idle`].
    pub fn start_shutdown(&mut self, deadline: u64) -> Result<(), StepError> {
        let phase = self.phase();
        if phase != Phase::Idle {
            return Err(StepError::NotIdle { phase });
        }
        let mut frame = Vec::new_in(self.alloc);
        match wire::encode_shutdown(&mut frame) {
            Ok(()) => {
                self.effects.push_back(Effect::Send(frame));
                self.state = State::ShuttingDown { deadline };
            }
            Err(fault) => self.fail(SessionError::Encode(fault)),
        }
        Ok(())
    }

    /// Advances the state machine by one driver [`Event`].
    pub fn step(&mut self, now: u64, event: Event<'_>) -> Result<(), StepError> {
        let phase = self.phase();
        if matches!(phase, Phase::Done | Phase::Failed) {
            return Err(StepError::AfterEnd { phase });
        }
        if let Some(deadline) = self.next_deadline() {
            if now >= deadline {
                self.fail(SessionError::Deadline { at: deadline });
                return Ok(());
            }
        }
        match (phase, event) {
            (_, Event::Waited) => Ok(()),
            (Phase::Start, Event::Spawned) => {
                if let State::Start { hello_deadline } = self.state {
                    self.state = State::Greeting { deadline: hello_deadline };
                }
                Ok(())
            }
            (Phase::Start, _) | (_, Event::Spawned) => Err(StepError::Unexpected { phase }),
            (Phase::Greeting | Phase::Compiling { .. }, Event::Message(body)) => {
                match wire::decode_from_helper(body) {
                    Ok(msg) => self.on_message(phase, msg),
                    Err(fault) => self.fail(SessionError::Wire(fault)),
                }
                Ok(())
            }
            (Phase::Idle | Phase::ShuttingDown, Event::Message(_)) => {
                self.fail(SessionError::OutOfStep { phase });
                Ok(())
            }
            (_, Event::Closed) => Ok(()),
            (Phase::ShuttingDown, Event::Exited(Ended::Exited(0))) => {
                self.state = State::Done;
                Ok(())
            }
            (_, Event::Exited(ended)) => {
                // Process already gone: no `Effect::Kill` needed.
                self.state = State::Failed(SessionError::Crashed { ended, phase });
                self.effects.clear();
                Ok(())
            }
            (Phase::Done | Phase::Failed, _) => Err(StepError::AfterEnd { phase }),
        }
    }

    fn fail(&mut self, err: SessionError) {
        let spawned = !matches!(self.state, State::Start { .. });
        self.state = State::Failed(err);
        self.effects.clear();
        if spawned {
            self.effects.push_back(Effect::Kill);
        }
    }

    fn on_message(&mut self, phase: Phase, msg: FromHelper<'_>) {
        match (phase, msg) {
            (
                Phase::Greeting,
                FromHelper::Hello { version, confinement, llvm_major, llvm_minor, llvm_patch },
            ) => {
                if version != wire::VERSION {
                    return self.fail(SessionError::Version { got: version });
                }
                if !confinement.covers(self.confinement) {
                    return self.fail(SessionError::Unconfined { want: self.confinement, got: confinement });
                }
                let got_llvm = (llvm_major, llvm_minor, llvm_patch);
                if got_llvm != self.llvm_version {
                    return self.fail(SessionError::LlvmVersion { want: self.llvm_version, got: got_llvm });
                }
                self.state = State::Idle;
            }
            (Phase::Compiling { job_id: want }, FromHelper::Out { job_id, kind, bytes }) => {
                if job_id != want {
                    return self.fail(SessionError::JobIdMismatch { want, got: job_id });
                }
                let State::Compiling(ref mut active) = self.state else {
                    return self.fail(SessionError::OutOfStep { phase });
                };
                let (buf, limit) = match kind {
                    OutKind::Object => (&mut active.object, self.limits.max_obj_bytes),
                    OutKind::Remarks => (&mut active.remarks, self.limits.max_remarks_bytes),
                    OutKind::Bitcode => (&mut active.bitcode, self.limits.max_bitcode_bytes),
                    OutKind::Assembly => (&mut active.assembly, self.limits.max_obj_bytes),
                };
                let next_len = (buf.len() as u64).saturating_add(bytes.len() as u64);
                if next_len > limit {
                    return self.fail(SessionError::OutputOver { kind, most: limit });
                }
                buf.extend_from_slice(bytes);
            }
            (Phase::Compiling { job_id: want }, FromHelper::Done { job_id, status, message }) => {
                if job_id != want {
                    return self.fail(SessionError::JobIdMismatch { want, got: job_id });
                }
                if u32::try_from(message.len()).map_or(true, |n| n > self.limits.max_error_bytes) {
                    return self.fail(SessionError::ErrorOver { most: self.limits.max_error_bytes });
                }
                let prev = core::mem::replace(&mut self.state, State::Idle);
                let State::Compiling(active) = prev else {
                    return self.fail(SessionError::OutOfStep { phase });
                };
                if status == DoneStatus::Ok && active.object.is_empty() && active.assembly.is_empty() {
                    return self.fail(SessionError::NoObject);
                }
                let error = String::from_str_in(message, self.alloc);
                self.completed = Some(CompileResponse {
                    job_id,
                    status,
                    object: active.object,
                    remarks: active.remarks,
                    bitcode: active.bitcode,
                    assembly: active.assembly,
                    error,
                });
            }
            (phase, _) => self.fail(SessionError::OutOfStep { phase }),
        }
    }
}

