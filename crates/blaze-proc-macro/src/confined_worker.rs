#![blaze::host_glue]
//! Pooled OS-confined proc-macro worker child host + worker entry over an FD-4 Unix `socketpair`
//! (Rules 3, 9, 18, 20, 21).
//!
//! Any proc-macro module that contains `unsafe` (`MemUnsafeOnly` or `NativeFfi`, e.g.
//! `thiserror-impl`, `serde_derive`, `syn`, `proc-macro2`, `displaydoc`) or lacks an explicit
//! `verified-safe` closure proof executes inside a **pooled per-module OS-confined worker child
//! process** instead of `dlopen`ing directly into the `blaze` compiler process:
//!
//! - **macOS:** Seatbelt SBPL via [`blaze_roots::seatbelt::render_sbpl`] + `/usr/bin/sandbox-exec`
//!   (`(deny default)`, zero ambient filesystem writes, zero network, read+map-exec strictly on the
//!   verified macro `.dylib`, exec on the worker binary, read-only on `MACOS_SYSTEM`, `/dev/null`).
//! - **Linux:** Landlock ABI >= 3 + seccomp `Filter { processes: false }` + `Rlimit`s via
//!   [`blaze_sys::linux::confine`] (zero ambient writes, zero network, zero process spawning).
//! - **IPC:** Every `blaze_proc_macro_expand` invocation and all six [`BlazePmHostCallbacks`]
//!   callbacks (`dispatch`, `reply`, `output`, `env_var`, `current_dir`, `comptime_frame`) are
//!   framed over inherited FD [`PM_WORKER_FD`] (4) into the host's [`CallContext`] (`Server` +
//!   `Sandbox`), preserving exact incremental read-lists (Rule 21) while isolating crashes
//!   (`SIGSEGV`, `SIGABRT`, `SIGSYS`), hangs, and sandbox escape attempts from the `blaze` process
//!   (Rule 9 + Rule 20).
//! - **Fail-closed:** If OS confinement cannot be established, fails loudly with [`SandboxError`]
//!   and NEVER silently falls back to unconfined in-process execution (Rule 3 & Rule 9).

use core::fmt;
#[cfg(unix)]
use std::{
    ffi::{CString, OsString, c_void},
    os::{
        fd::{AsFd as _, AsRawFd as _, FromRawFd as _, OwnedFd},
        unix::ffi::OsStrExt as _,
    },
    panic::{AssertUnwindSafe, catch_unwind},
    path::Path,
    time::Instant,
};
use std::{path::PathBuf, time::Duration};

#[cfg(unix)]
use blaze_core::{
    linked::{
        LinkedChild, Waited,
        run::{ParentDeath, RunLink, Streams, start_run},
    },
    lock::Lock,
    wait::Clock as _,
};
use blaze_own::SharedAlloc;
#[cfg(any(unix, test))]
use blaze_own::Alloc;
#[cfg(any(unix, test))]
use blaze_build_script::guarded::GuardedVec;
#[cfg(unix)]
use blaze_own::Heap;
#[cfg(unix)]
use crate::guarded::{SharedGuarded, shared_guard};

use crate::host::CallContext;
#[cfg(unix)]
use crate::{
    host::{BlazePmHostCallbacks, NativeExpandFn, dispatch_from_host, handle_comptime_frame, output_from_host},
    vfs::Stop,
};

/// Inherited Unix stream socket FD shared with `comptime_script::COMPTIME_FD` (4).
pub const PM_WORKER_FD: u32 = 4;

/// Sentinel CLI flag marking an internal confined proc-macro worker invocation:
/// `<worker_exe> --blaze-proc-macro-worker <canonical_dylib_path> <decls_symbol>`.
pub const PM_WORKER_FLAG: &str = "--blaze-proc-macro-worker";

/// Maximum frame body bytes (tag plus payload) in either direction (64 MiB).
pub const MAX_FRAME_BYTES: usize = 64 << 20;
/// Reserve one byte for the tag even on the direct ABI so both tiers admit the same payloads.
pub(crate) const MAX_PAYLOAD_BYTES: usize = MAX_FRAME_BYTES - 1;

/// Maximum idle confined worker processes kept warm per proc-macro module (Rule 18).
pub const MAX_POOLED_WORKERS: usize = 8;

/// Deadline waiting for a newly spawned worker to `dlopen` + `dlsym` and send `ReadyOk` (Rule 18).
pub const WORKER_INIT_DEADLINE: Duration = Duration::from_secs(30);

/// Default per-expansion wall-clock deadline for one confined worker call (Rule 18).
pub const WORKER_EXPAND_DEADLINE: Duration = Duration::from_secs(120);

/// Bounded poll slice on the host socketpair FD so deadlines stay responsive (Rule 18).
#[cfg(unix)]
const POLL_SLICE: Duration = Duration::from_millis(10);

/// Grace period waiting for an exited/crashed child's real `Exit` status before `SIGKILL` (Rule 18).
#[cfg(unix)]
const CRASH_REAP_GRACE: Duration = Duration::from_millis(500);

/// Grace period waiting for a gracefully-shutdown pooled child before `SIGKILL` (Rule 18).
#[cfg(unix)]
const SHUTDOWN_GRACE: Duration = Duration::from_millis(200);

/// Maximum raw stderr bytes retained per expansion for crash/sandbox diagnostics (Rule 18).
#[cfg(unix)]
const STDERR_CAP: usize = 32 << 10;

/// Maximum non-blocking read iterations per poll tick on raw stdout/stderr pipes (Rule 18).
#[cfg(unix)]
const MOST_PIPE_READS: usize = 32;

/// Why OS confinement for a proc-macro worker could not be established (Rules 3 & 9).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SandboxError {
    /// Platform lacks supported OS confinement (only macOS Seatbelt and Linux Landlock + seccomp).
    UnsupportedPlatform { os: &'static str },
    /// macOS Seatbelt SBPL profile generation or `/usr/bin/sandbox-exec` availability failed.
    Seatbelt { module: String, why: String },
    /// Linux Landlock ABI < 3, ruleset setup, or seccomp/rlimit confinement failed.
    Landlock { module: String, why: String },
    /// Worker executable path could not be resolved or canonicalized.
    WorkerExe { module: String, why: String },
    /// Module shared library path could not be canonicalized for OS confinement rules.
    ModulePath { module: String, why: String },
    /// IPC `socketpair` creation or FD configuration failed.
    Socket { module: String, op: &'static str, errno: i32 },
    /// Spawning the confined worker child process failed.
    Spawn { module: String, why: String },
    /// The confined worker failed to load the module (`dlopen`/`dlsym`/handshake) before serving.
    Init { module: String, why: String },
}

impl fmt::Display for SandboxError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            SandboxError::UnsupportedPlatform { os } => write!(
                f,
                "OS proc-macro confinement is not supported on `{os}` (macOS Seatbelt or Linux Landlock+seccomp required; refusing unconfined execution)"
            ),
            SandboxError::Seatbelt { module, why } => {
                write!(f, "macOS Seatbelt confinement for proc-macro `{module}` failed: {why}")
            }
            SandboxError::Landlock { module, why } => {
                write!(f, "Linux Landlock/seccomp confinement for proc-macro `{module}` failed: {why}")
            }
            SandboxError::WorkerExe { module, why } => {
                write!(f, "confined proc-macro worker executable for `{module}` could not be resolved: {why}")
            }
            SandboxError::ModulePath { module, why } => {
                write!(f, "proc-macro module path for `{module}` could not be canonicalized for confinement: {why}")
            }
            SandboxError::Socket { module, op, errno } => {
                write!(f, "confined proc-macro worker socketpair `{op}` for `{module}` failed (errno {errno})")
            }
            SandboxError::Spawn { module, why } => {
                write!(f, "failed to spawn confined proc-macro worker for `{module}`: {why}")
            }
            SandboxError::Init { module, why } => {
                write!(f, "confined proc-macro worker for `{module}` failed to initialize: {why}")
            }
        }
    }
}

impl core::error::Error for SandboxError {}

// Wire frame tags sent from host to confined worker over FD 4.
#[cfg(any(unix, test))]
#[repr(u8)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum HostTag {
    Expand = 0x01,
    DispatchReply,
    OutputAck,
    EnvVarReply,
    CurrentDirReply,
    ComptimeFrameReply,
    Abort,
    Shutdown,
}

#[cfg(any(unix, test))]
impl HostTag {
    pub(crate) fn byte(self) -> u8 {
        match self {
            Self::Expand => 0x01,
            Self::DispatchReply => 0x02,
            Self::OutputAck => 0x03,
            Self::EnvVarReply => 0x04,
            Self::CurrentDirReply => 0x05,
            Self::ComptimeFrameReply => 0x06,
            Self::Abort => 0x07,
            Self::Shutdown => 0x08,
        }
    }

    pub(crate) fn from_byte(b: u8) -> Option<Self> {
        let tags = [
            Self::Expand,
            Self::DispatchReply,
            Self::OutputAck,
            Self::EnvVarReply,
            Self::CurrentDirReply,
            Self::ComptimeFrameReply,
            Self::Abort,
            Self::Shutdown,
        ];
        let offset = b.checked_sub(Self::Expand.byte())?;
        tags.get(usize::from(offset)).copied()
    }
}

// Wire frame tags sent from confined worker to host over FD 4.
#[cfg(unix)]
#[repr(u8)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum WorkerTag {
    ReadyOk = 0x81,
    ReadyErr,
    Dispatch,
    Output,
    EnvVar,
    CurrentDir,
    ComptimeFrame,
    ExpandDoneOk,
    ExpandDonePanic,
}

#[cfg(unix)]
impl WorkerTag {
    pub(crate) fn byte(self) -> u8 {
        match self {
            Self::ReadyOk => 0x81,
            Self::ReadyErr => 0x82,
            Self::Dispatch => 0x83,
            Self::Output => 0x84,
            Self::EnvVar => 0x85,
            Self::CurrentDir => 0x86,
            Self::ComptimeFrame => 0x87,
            Self::ExpandDoneOk => 0x88,
            Self::ExpandDonePanic => 0x89,
        }
    }

    pub(crate) fn from_byte(b: u8) -> Option<Self> {
        let tags = [
            Self::ReadyOk,
            Self::ReadyErr,
            Self::Dispatch,
            Self::Output,
            Self::EnvVar,
            Self::CurrentDir,
            Self::ComptimeFrame,
            Self::ExpandDoneOk,
            Self::ExpandDonePanic,
        ];
        let offset = b.checked_sub(Self::ReadyOk.byte())?;
        tags.get(usize::from(offset)).copied()
    }
}

/// Encodes one framed message `[body_len: u32 LE][tag: u8][payload...]` where `body_len = 1 + payload.len()`.
#[cfg(any(unix, test))]
fn encode_frame<'a>(tag: u8, payload: &[u8], alloc: Alloc<'a>) -> Result<GuardedVec<'a, u8>, String> {
    let body_len = payload
        .len()
        .checked_add(1)
        .filter(|&n| n <= MAX_FRAME_BYTES)
        .ok_or_else(|| format!("IPC frame payload of {} bytes exceeds limit {MAX_FRAME_BYTES}", payload.len()))?;
    let body_len_u32 = u32::try_from(body_len).map_err(|e| format!("IPC frame length {body_len} exceeds u32: {e}"))?;
    let mut out = GuardedVec::with_capacity_in(4 + body_len, alloc);
    out.extend_from_slice(&body_len_u32.to_le_bytes());
    out.push(tag);
    out.extend_from_slice(payload);
    Ok(out)
}

/// Tries to split one complete `[body_len: u32 LE][tag: u8][payload...]` frame from `buf`.
///
/// Returns `Ok(None)` when more bytes are needed, `Ok(Some((tag, payload, consumed)))` on a
/// complete frame, or `Err(why)` on a malformed or oversized frame header.
#[cfg(any(unix, test))]
pub(crate) fn try_split_frame(buf: &[u8]) -> Result<Option<(u8, &[u8], usize)>, String> {
    let [a, b, c, d, body @ ..] = buf else { return Ok(None) };
    let body_len = crate::wide(u32::from_le_bytes([*a, *b, *c, *d]));
    if body_len == 0 || body_len > MAX_FRAME_BYTES {
        return Err(format!("invalid IPC frame length {body_len} (must be in 1..={MAX_FRAME_BYTES})"));
    }
    let total = 4usize.checked_add(body_len).ok_or_else(|| "IPC frame length overflow".to_owned())?;
    let Some((&tag, payload)) = body.get(..body_len).and_then(|frame| frame.split_first()) else {
        return Ok(None);
    };
    Ok(Some((tag, payload, total)))
}

/// Checks upfront that OS confinement is available on this host before admitting a
/// [`crate::module::ProcMacroExecTier::ConfinedWorker`] module (Rule 3 & Rule 9: fail loudly,
/// never fall back to unconfined execution).
pub fn check_platform_confinement(module: &str) -> Result<(), SandboxError> {
    #[cfg(target_os = "macos")]
    {
        if !Path::new("/usr/bin/sandbox-exec").is_file() {
            return Err(SandboxError::Seatbelt {
                module: module.to_owned(),
                why: "/usr/bin/sandbox-exec is missing on this macOS host".to_owned(),
            });
        }
        Ok(())
    }
    #[cfg(target_os = "linux")]
    {
        let least_abi = bstd::procs::hermetic::LANDLOCK_LEAST_ABI;
        let abi = blaze_sys::linux::landlock_abi().map_err(|e| SandboxError::Landlock {
            module: module.to_owned(),
            why: format!("landlock_abi syscall failed (errno {})", e.raw()),
        })?;
        if abi < least_abi {
            return Err(SandboxError::Landlock {
                module: module.to_owned(),
                why: format!("Landlock ABI {abi} is below required minimum {least_abi}"),
            });
        }
        Ok(())
    }
    #[cfg(not(any(target_os = "macos", target_os = "linux")))]
    {
        let _ = module;
        Err(SandboxError::UnsupportedPlatform { os: std::env::consts::OS })
    }
}

#[cfg(unix)]
#[derive(Clone, Copy, PartialEq, Eq)]
enum WorkerEnd { Failed, AbortSent, Completed }

/// One live OS-confined worker process serving expansions for a single compiled proc-macro module.
#[cfg(unix)]
struct ConfinedWorker {
    host_fd: OwnedFd,
    child: Option<LinkedChild>,
    raw_stdout: Option<OwnedFd>,
    raw_stderr: Option<OwnedFd>,
    incoming: SharedGuarded<'static, blaze_own::cap::Vec<u8>>,
}

#[cfg(unix)]
impl ConfinedWorker {
    /// Spawns a new OS-confined worker child process, waits for `dlopen`/`dlsym` + `ReadyOk`
    /// within [`WORKER_INIT_DEADLINE`], and fails loudly with [`SandboxError`] on any failure.
    fn spawn(
        module: &str,
        worker_exe: &str,
        dylib_path: &str,
        decls_sym: &str,
        shared: SharedAlloc<'static>,
    ) -> Result<Self, SandboxError> {
        check_platform_confinement(module)?;
        let alloc = shared.local();

        let [host_fd, child_fd] = ipc_pair().map_err(|(op, errno)| SandboxError::Socket {
            module: module.to_owned(),
            op,
            errno: i32::from(errno.raw()),
        })?;

        let started = spawn_confined_worker_process(module, worker_exe, dylib_path, decls_sym, &child_fd, alloc)?;
        // Close the child's end in the parent so abrupt child exit delivers EOF immediately.
        drop(child_fd);

        let raw_stdout = started.stdout;
        let raw_stderr = started.stderr;
        for (op, pipe) in [("nonblock(stdout)", &raw_stdout), ("nonblock(stderr)", &raw_stderr)] {
            if let Some(fd) = pipe {
                blaze_sys::posix::io::set_nonblocking(blaze_sys::Fd::new(fd.as_raw_fd()), true)
                    .map_err(|errno| SandboxError::Socket {
                        module: module.to_owned(),
                        op,
                        errno: i32::from(errno.raw()),
                    })?;
            }
        }

        let mut worker = ConfinedWorker {
            host_fd,
            child: Some(started.child),
            raw_stdout,
            raw_stderr,
            incoming: shared_guard(blaze_own::cap::Vec::new(), shared),
        };

        let mut stderr_tail = GuardedVec::new_in(alloc);
        let started_at = Instant::now();
        match worker.read_frame(started_at, WORKER_INIT_DEADLINE, &mut stderr_tail) {
            Ok((tag, payload)) => match WorkerTag::from_byte(tag) {
                Some(WorkerTag::ReadyOk) if payload.is_empty() && worker.incoming.0.is_empty() => Ok(worker),
                Some(WorkerTag::ReadyErr) => {
                    let msg = core::str::from_utf8(&payload).map(str::to_owned).unwrap_or_else(|error| {
                        format!("invalid UTF-8 in worker ReadyErr: {}", error)
                    });
                    let status = worker.reap_after_failure(&mut stderr_tail, WorkerEnd::Failed);
                    Err(SandboxError::Init {
                        module: module.to_owned(),
                        why: format_failure(&msg, status.as_deref(), &stderr_tail),
                    })
                }
                None | Some(WorkerTag::ReadyOk | WorkerTag::Dispatch | WorkerTag::Output
                    | WorkerTag::EnvVar | WorkerTag::CurrentDir | WorkerTag::ComptimeFrame
                    | WorkerTag::ExpandDoneOk | WorkerTag::ExpandDonePanic) => {
                    let status = worker.reap_after_failure(&mut stderr_tail, WorkerEnd::Failed);
                    Err(SandboxError::Init {
                        module: module.to_owned(),
                        why: format_failure(&format!("unexpected handshake tag 0x{tag:02x}"), status.as_deref(), &stderr_tail),
                    })
                }
            },
            Err(why) => {
                let status = worker.reap_after_failure(&mut stderr_tail, WorkerEnd::Failed);
                Err(SandboxError::Init {
                    module: module.to_owned(),
                    why: format_failure(&why, status.as_deref(), &stderr_tail),
                })
            }
        }
    }

    /// Returns `true` when this pooled worker's socket has not received hangup/EOF.
    fn is_alive(&self) -> bool {
        if !self.incoming.0.is_empty() {
            return false;
        }
        let fd = blaze_sys::Fd::new(self.host_fd.as_raw_fd());
        let mut pfd = [blaze_sys::posix::io::PollFd::new(fd, blaze_sys::posix::io::PollEvents::IN)];
        match blaze_sys::posix::io::poll(&mut pfd, Some(blaze_sys::Timespec::from_duration(Duration::ZERO))) {
            Ok(0) => true,
            Ok(_) => {
                let [descriptor] = pfd;
                let revents = descriptor.found();
                !revents.contains(blaze_sys::posix::io::PollEvents::HUP)
                    && !revents.contains(blaze_sys::posix::io::PollEvents::ERR)
                    && !revents.contains(blaze_sys::posix::io::PollEvents::NVAL)
                    && !revents.contains(blaze_sys::posix::io::PollEvents::IN)
            }
            Err(_) => false,
        }
    }

    fn drain_pipes(&self, stderr_tail: &mut GuardedVec<'_, u8>) {
        if let Some(ref fd) = self.raw_stdout {
            drain_raw_pipe(fd, &mut |_| {});
        }
        if let Some(ref fd) = self.raw_stderr {
            drain_raw_pipe(fd, &mut |chunk| push_tail(stderr_tail, chunk, STDERR_CAP));
        }
    }

    fn send_frame(&self, tag: HostTag, payload: &[u8], started_at: Instant, deadline: Duration) -> Result<(), String> {
        let frame = encode_frame(tag.byte(), payload, self.incoming.1.local())?;
        let fd = blaze_sys::Fd::new(self.host_fd.as_raw_fd());
        write_all_nonblocking(fd, &frame, started_at, deadline)
    }

    fn read_frame(
        &mut self,
        started_at: Instant,
        deadline: Duration,
        stderr_tail: &mut GuardedVec<'_, u8>,
    ) -> Result<(u8, GuardedVec<'static, u8>), String> {
        let fd = blaze_sys::Fd::new(self.host_fd.as_raw_fd());
        let mut read_buf = [0u8; 16 * 1024];
        loop {
            self.drain_pipes(stderr_tail);
            if let Some((tag, payload, consumed)) = try_split_frame(&self.incoming.0)? {
                let owned = GuardedVec::from_slice_in(payload, self.incoming.1.local());
                let keep = self.incoming.0.len() - consumed;
                self.incoming.0.copy_within(consumed.., 0);
                self.incoming.0.truncate(keep);
                return Ok((tag, owned));
            }
            if started_at.elapsed() >= deadline {
                return Err(format!("timed out after {:?}", deadline));
            }
            let mut fds = [blaze_sys::posix::io::PollFd::new(fd, blaze_sys::posix::io::PollEvents::IN)];
            match blaze_sys::posix::io::poll(&mut fds, Some(blaze_sys::Timespec::from_duration(POLL_SLICE))) {
                Ok(0) => continue,
                Ok(_) => {}
                Err(blaze_sys::Errno::Intr) => continue,
                Err(errno) => return Err(format!("poll failed (errno {})", errno.raw())),
            }
            // Decode before the next read can observe EOF. A chunk may also
            // include bytes of a following frame, outside this frame's limit.
            match blaze_sys::posix::io::read(fd, &mut read_buf) {
                Ok(0) => return Err("worker closed IPC socket unexpectedly (EOF)".to_owned()),
                Ok(n) => with alloc = self.incoming.1.local() {
                    let chunk = read_buf.get(..n).ok_or("invalid IPC read count")?;
                    self.incoming.0.try_extend_from_slice(chunk).map_err(|error| format!("buffering IPC frame: {error}"))?;
                },
                Err(blaze_sys::Errno::Intr | blaze_sys::Errno::Again) => continue,
                Err(errno) => return Err(format!("read failed (errno {})", errno.raw())),
            }
        }
    }

    /// Reaps a failed/crashed child, waiting briefly first so a crashing signal (`SIGSEGV`,
    /// `SIGABRT`, `SIGSYS`, etc.) is captured before force-killing its process group.
    fn reap_after_failure(&mut self, stderr_tail: &mut GuardedVec<'_, u8>, end: WorkerEnd) -> Option<String> {
        let child = self.child.take()?;
        let grace = blaze_core::wait::Deadline::after(child.clock().now(), CRASH_REAP_GRACE);
        let exit = match child.wait_until(grace) {
            // A worker acknowledges Abort by exiting successfully.
            Ok(Waited::Ended(blaze_core::linked::Exit::Exited(0))) if end == WorkerEnd::AbortSent => None,
            Ok(Waited::Ended(exit)) => Some(describe_exit(&exit)),
            Ok(Waited::Running(still)) => match still.kill_group() {
                Ok(exit) => Some(describe_exit(&exit)),
                Err(err) => Some(format!("worker termination failed: {err:?}")),
            },
            Err(err) => Some(format!("worker wait failed: {err:?}")),
        };
        self.drain_pipes(stderr_tail);
        exit
    }

    /// Cleanly terminates a pooled worker on pool drop or overflow.
    fn shutdown_and_reap(&mut self) {
        if let Some(child) = self.child.take() {
            let grace = blaze_core::wait::Deadline::after(child.clock().now(), SHUTDOWN_GRACE);
            if let Err(error) = self.send_frame(HostTag::Shutdown, &[], Instant::now(), SHUTDOWN_GRACE) {
                worker_diagnostic(format_args!("sending shutdown: {error}"));
                if let Err(error) = child.kill_group() {
                    worker_diagnostic(format_args!("worker termination after shutdown send failed: {error:?}"));
                }
                return;
            }
            match child.wait_until(grace) {
                Ok(Waited::Ended(_)) => {}
                Ok(Waited::Running(still)) => {
                    if let Err(error) = still.kill_group() {
                        worker_diagnostic(format_args!("worker termination failed: {error:?}"));
                    }
                }
                Err(error) => worker_diagnostic(format_args!("worker wait failed: {error:?}")),
            }
        }
    }
}

#[cfg(unix)]
impl Drop for ConfinedWorker {
    fn drop(&mut self) {
        self.shutdown_and_reap();
    }
}

/// Per-module pool of warm OS-confined proc-macro worker children (Rule 12: `blaze_core::lock::Lock`,
/// never held across I/O or spawns).
pub(crate) struct ConfinedWorkerPool {
    #[cfg(unix)]
    crate_name: String,
    #[cfg(unix)]
    worker_exe: String,
    #[cfg(unix)]
    dylib_path: String,
    #[cfg(unix)]
    decls_sym: String,
    #[cfg(unix)]
    idle: Lock<[Option<ConfinedWorker>; MAX_POOLED_WORKERS]>,
}

impl ConfinedWorkerPool {
    pub(crate) fn new(
        crate_name: String,
        worker_exe: PathBuf,
        dylib_path: PathBuf,
        decls_sym: String,
    ) -> Result<Self, SandboxError> {
        #[cfg(not(unix))]
        {
            let _ = (crate_name, worker_exe, dylib_path, decls_sym);
            return Err(SandboxError::UnsupportedPlatform { os: std::env::consts::OS });
        }
        #[cfg(unix)]
        {
            check_platform_confinement(&crate_name)?;
            let real_exe = std::fs::canonicalize(&worker_exe).map_err(|e| SandboxError::WorkerExe {
                module: crate_name.clone(),
                why: format!("{}: {e}", worker_exe.display()),
            })?;
            let exe_str = real_exe
                .to_str()
                .ok_or_else(|| SandboxError::WorkerExe {
                    module: crate_name.clone(),
                    why: format!("{}: path is not valid UTF-8", real_exe.display()),
                })?
                .to_owned();
            let real_dylib = std::fs::canonicalize(&dylib_path).map_err(|e| SandboxError::ModulePath {
                module: crate_name.clone(),
                why: format!("{}: {e}", dylib_path.display()),
            })?;
            let dylib_str = real_dylib
                .to_str()
                .ok_or_else(|| SandboxError::ModulePath {
                    module: crate_name.clone(),
                    why: format!("{}: path is not valid UTF-8", real_dylib.display()),
                })?
                .to_owned();
            Ok(Self {
                crate_name,
                worker_exe: exe_str,
                dylib_path: dylib_str,
                decls_sym,
                idle: Lock::new("proc_macro.confined_worker_pool", core::array::from_fn(|_| None)),
            })
        }
    }

    #[cfg(unix)]
    fn checkout(&self, alloc: SharedAlloc<'static>) -> Result<ConfinedWorker, SandboxError> {
        loop {
            let candidate = {
                let mut guard = self.idle.lock();
                guard.iter_mut().rev().find_map(Option::take)
            };
            match candidate {
                Some(worker) if worker.is_alive() => return Ok(worker),
                Some(dead) => drop(dead),
                None => {
                    return ConfinedWorker::spawn(
                        &self.crate_name,
                        &self.worker_exe,
                        &self.dylib_path,
                        &self.decls_sym,
                        alloc,
                    );
                }
            }
        }
    }

    #[cfg(unix)]
    fn checkin(&self, worker: ConfinedWorker) {
        let overflow = {
            let mut guard = self.idle.lock();
            if let Some(slot) = guard.iter_mut().find(|slot| slot.is_none()) {
                *slot = Some(worker);
                None
            } else {
                Some(worker)
            }
        };
        drop(overflow);
    }

    /// Runs one proc-macro expansion inside a pooled OS-confined worker child process, driving
    /// `call_ctx` (`Server` + `Sandbox`) synchronously over FD 4.
    pub(crate) fn expand(
        &self,
        call_ctx: &mut CallContext,
        index: u32,
        run_input: &[u8],
        deadline: Duration,
        shared: SharedAlloc<'static>,
    ) -> Result<Result<u32, Box<dyn std::any::Any + Send>>, SandboxError> {
        #[cfg(not(unix))]
        {
            let _ = (call_ctx, index, run_input, deadline, shared);
            return Err(SandboxError::UnsupportedPlatform { os: std::env::consts::OS });
        }
        #[cfg(unix)]
        {
        // One tag byte and the four-byte macro index precede the bridge input.
        if run_input.len() > MAX_PAYLOAD_BYTES - 4 {
            call_ctx.stop = Some(Stop(format!("confined worker input of {} bytes exceeds frame limit", run_input.len())));
            return Ok(Ok(0));
        }
        let mut worker = self.checkout(shared)?;
        let alloc = shared.local();
        let started_at = Instant::now();
        let mut stderr_tail = GuardedVec::new_in(alloc);

        let mut payload = GuardedVec::with_capacity_in(4 + run_input.len(), alloc);
        payload.extend_from_slice(&index.to_le_bytes());
        payload.extend_from_slice(run_input);

        if let Err(why) = worker.send_frame(HostTag::Expand, &payload, started_at, deadline) {
            let status = worker.reap_after_failure(&mut stderr_tail, WorkerEnd::Failed);
            call_ctx.stop.get_or_insert_with(|| {
                Stop(format!("confined proc-macro worker send failed: {}", format_failure(&why, status.as_deref(), &stderr_tail)))
            });
            return Ok(Ok(0));
        }

        let reply_failed = |stop: &mut Option<Stop>, what: &str, why: String| {
            let message = format!("confined worker {what} failed: {why}");
            if let Some(primary) = stop {
                primary.0.push_str("; ");
                primary.0.push_str(&message);
            } else {
                *stop = Some(Stop(message));
            }
        };
        let mut end = WorkerEnd::Failed;
        let mut call_result: Result<u32, Box<dyn std::any::Any + Send>> = Ok(0);

        loop {
            let (tag_byte, req) = match worker.read_frame(started_at, deadline, &mut stderr_tail) {
                Ok(frame) => frame,
                Err(why) => {
                    call_ctx.stop.get_or_insert_with(|| Stop(format!("confined proc-macro worker {why}")));
                    break;
                }
            };
            let Some(tag) = WorkerTag::from_byte(tag_byte) else {
                call_ctx.stop.get_or_insert_with(|| {
                    Stop(format!("confined proc-macro worker sent unknown frame tag 0x{tag_byte:02x}"))
                });
                break;
            };

            match tag {
                WorkerTag::Dispatch => {
                    dispatch_from_host(call_ctx, &req);
                    let send_res = if call_ctx.stop.is_some() {
                        worker.send_frame(HostTag::Abort, &[], started_at, deadline)
                    } else {
                        worker.send_frame(HostTag::DispatchReply, &call_ctx.reply, started_at, deadline)
                    };
                    call_ctx.reply.clear();
                    if let Err(why) = send_res {
                        reply_failed(&mut call_ctx.stop, "dispatch reply", why);
                        break;
                    }
                    if call_ctx.stop.is_some() {
                        end = WorkerEnd::AbortSent;
                        break;
                    }
                }
                WorkerTag::Output => {
                    output_from_host(call_ctx, &req);
                    let send_res = if call_ctx.stop.is_some() {
                        worker.send_frame(HostTag::Abort, &[], started_at, deadline)
                    } else {
                        worker.send_frame(HostTag::OutputAck, &[], started_at, deadline)
                    };
                    if let Err(why) = send_res {
                        reply_failed(&mut call_ctx.stop, "output ack", why);
                        break;
                    }
                    if call_ctx.stop.is_some() {
                        end = WorkerEnd::AbortSent;
                        break;
                    }
                }
                WorkerTag::EnvVar => {
                    let mut reply = GuardedVec::new_in(alloc);
                    if req.len() > crate::wide(blaze_comptime::WireLimits::SHIPPED.most_name) {
                        call_ctx.stop = Some(Stop(format!("environment variable name of {} bytes exceeds wire limit", req.len())));
                    }
                    if call_ctx.stop.is_none() {
                        match core::str::from_utf8(&req) {
                            Ok(name_str) => match call_ctx.sandbox.var(name_str) {
                                Ok(Some(val)) if val.len() > MAX_FRAME_BYTES - 2 => {
                                    call_ctx.stop = Some(Stop("environment variable value exceeds IPC frame limit".to_owned()));
                                }
                                Ok(Some(val)) => {
                                    reply.push(1u8);
                                    reply.extend_from_slice(val.as_bytes());
                                }
                                Ok(None) => reply.push(0u8),
                                Err(refused) => {
                                    call_ctx.stop = Some(Stop(refused.to_string()));
                                }
                            },
                            Err(error) => {
                                call_ctx.stop = Some(Stop(format!(
                                    "read the variable {:?}, whose name is not UTF-8: {error}",
                                    String::from_utf8_lossy(&req)
                                )));
                            }
                        }
                    }
                    let send_res = if call_ctx.stop.is_some() {
                        worker.send_frame(HostTag::Abort, &[], started_at, deadline)
                    } else {
                        worker.send_frame(HostTag::EnvVarReply, &reply, started_at, deadline)
                    };
                    if let Err(why) = send_res {
                        reply_failed(&mut call_ctx.stop, "env reply", why);
                        break;
                    }
                    if call_ctx.stop.is_some() {
                        end = WorkerEnd::AbortSent;
                        break;
                    }
                }
                WorkerTag::CurrentDir => {
                    if !req.is_empty() {
                        call_ctx.stop = Some(Stop("unexpected payload in CurrentDir request".to_owned()));
                        break;
                    }
                    let dir = call_ctx.sandbox.track_cwd();
                    if dir.len() > MAX_FRAME_BYTES - 2 {
                        call_ctx.stop = Some(Stop("current directory exceeds IPC frame limit".to_owned()));
                        break;
                    }
                    let mut reply = GuardedVec::with_capacity_in(1 + dir.len(), alloc);
                    reply.push(1u8);
                    reply.extend_from_slice(dir.as_bytes());
                    let send_res = if call_ctx.stop.is_some() {
                        worker.send_frame(HostTag::Abort, &[], started_at, deadline)
                    } else {
                        worker.send_frame(HostTag::CurrentDirReply, &reply, started_at, deadline)
                    };
                    if let Err(why) = send_res {
                        reply_failed(&mut call_ctx.stop, "cwd reply", why);
                        break;
                    }
                    if call_ctx.stop.is_some() {
                        end = WorkerEnd::AbortSent;
                        break;
                    }
                }
                WorkerTag::ComptimeFrame => {
                    let rc = handle_comptime_frame(call_ctx, &req);
                    let mut reply = GuardedVec::new_in(alloc);
                    if rc == 0 && call_ctx.comptime_reply.0.len() > MAX_FRAME_BYTES - 2 {
                        call_ctx.stop = Some(Stop("comptime reply exceeds IPC frame limit".to_owned()));
                    } else if rc == 0 {
                        reply.push(1u8);
                        reply.extend_from_slice(call_ctx.comptime_reply.0.as_slice());
                    } else {
                        reply.push(0u8);
                    }
                    let fatal = call_ctx.stop.is_some()
                        || call_ctx.sandbox.env_refused.is_some()
                        || call_ctx.sandbox.refused.is_some();
                    let send_res = if fatal {
                        worker.send_frame(HostTag::Abort, &[], started_at, deadline)
                    } else {
                        worker.send_frame(HostTag::ComptimeFrameReply, &reply, started_at, deadline)
                    };
                    if let Err(why) = send_res {
                        reply_failed(&mut call_ctx.stop, "comptime reply", why);
                        break;
                    }
                    if fatal {
                        end = WorkerEnd::AbortSent;
                        break;
                    }
                }
                WorkerTag::ExpandDoneOk => {
                    let Ok(status) = <[u8; 4]>::try_from(req.as_slice()) else {
                        call_ctx.stop.get_or_insert_with(|| {
                            Stop(format!("confined worker sent malformed ExpandDoneOk ({} bytes)", req.len()))
                        });
                        break;
                    };
                    call_result = Ok(u32::from_le_bytes(status));
                    end = WorkerEnd::Completed;
                    break;
                }
                WorkerTag::ExpandDonePanic => {
                    let msg = match core::str::from_utf8(&req) {
                        Ok(msg) => msg.to_owned(),
                        Err(error) => {
                            call_ctx.stop.get_or_insert_with(|| {
                                Stop(format!("invalid UTF-8 in worker ExpandDonePanic: {}", error))
                            });
                            break;
                        }
                    };
                    call_result = Err(Box::new(msg));
                    end = WorkerEnd::Completed;
                    break;
                }
                WorkerTag::ReadyOk | WorkerTag::ReadyErr => {
                    call_ctx.stop.get_or_insert_with(|| {
                        Stop("confined proc-macro worker sent duplicate Ready frame".to_owned())
                    });
                    break;
                }
            }
        }

        if end == WorkerEnd::Completed && !worker.incoming.0.is_empty() {
            call_ctx.stop.get_or_insert_with(|| Stop("unexpected bytes after expansion result".to_owned()));
            end = WorkerEnd::Failed;
        }
        if end != WorkerEnd::Completed {
            let status = worker.reap_after_failure(&mut stderr_tail, end);
            if let Some(stop) = &mut call_ctx.stop {
                stop.0 = format_failure(&stop.0, status.as_deref(), &stderr_tail);
            } else if !stderr_tail.is_empty() || status.is_some() {
                // The sandbox owns the typed refusal. Keep the worker diagnostic secondary.
                worker_diagnostic(format_args!("{}", format_failure("after refusal", status.as_deref(), &stderr_tail)));
            }
        }
        // A complete panic or nonzero status frame still leaves guest state uncertain.
        if end == WorkerEnd::Completed
            && matches!(&call_result, Ok(0))
            && call_ctx.stop.is_none()
            && call_ctx.sandbox.env_refused.is_none()
            && call_ctx.sandbox.refused.is_none()
            && call_ctx.server_error.is_none()
        {
            self.checkin(worker);
        } else {
            drop(worker);
        }
        Ok(call_result)
        }
    }
}

#[cfg(unix)]
fn describe_exit(exit: &blaze_core::linked::Exit) -> String {
    match *exit {
        blaze_core::linked::Exit::Signaled(sig) => {
            let name = match sig {
                4 => "SIGILL",
                5 => "SIGTRAP",
                6 => "SIGABRT",
                7 => "SIGBUS",
                8 => "SIGFPE",
                9 => "SIGKILL",
                10 => "SIGBUS",
                11 => "SIGSEGV",
                12 => "SIGSYS",
                13 => "SIGPIPE",
                15 => "SIGTERM",
                24 => "SIGXCPU",
                31 => "SIGSYS",
                _ => "signal",
            };
            format!("terminated by {name} (signal {sig})")
        }
        blaze_core::linked::Exit::Exited(code) => format!("exited with status {code}"),
    }
}

#[cfg(unix)]
fn format_failure(why: &str, exit: Option<&str>, stderr_tail: &[u8]) -> String {
    let mut out = why.to_owned();
    if let Some(status) = exit {
        out.push_str("; ");
        out.push_str(status);
    }
    let stderr_str = String::from_utf8_lossy(stderr_tail);
    let trimmed = stderr_str.trim();
    if !trimmed.is_empty() {
        out.push_str("; stderr: ");
        out.push_str(trimmed);
    }
    out
}

#[cfg(unix)]
fn write_all_nonblocking(fd: blaze_sys::Fd, mut bytes: &[u8], started_at: Instant, deadline: Duration) -> Result<(), String> {
    while !bytes.is_empty() {
        if started_at.elapsed() >= deadline {
            return Err(format!("timed out after {:?} writing IPC frame", deadline));
        }
        match blaze_sys::posix::io::write(fd, bytes) {
            Ok(0) => return Err("IPC socket closed on write (EOF)".to_owned()),
            Ok(n) => bytes = bytes.get(n..).ok_or("invalid IPC write count")?,
            Err(blaze_sys::Errno::Intr) => continue,
            Err(blaze_sys::Errno::Again) => {
                let mut fds = [blaze_sys::posix::io::PollFd::new(fd, blaze_sys::posix::io::PollEvents::OUT)];
                match blaze_sys::posix::io::poll(&mut fds, Some(blaze_sys::Timespec::from_duration(POLL_SLICE))) {
                    Ok(_) | Err(blaze_sys::Errno::Intr) => {}
                    Err(errno) => return Err(format!("IPC write poll failed (errno {})", errno.raw())),
                }
            }
            Err(errno) => return Err(format!("IPC write failed (errno {})", errno.raw())),
        }
    }
    Ok(())
}

/// Both ends belong to the caller. Only the explicit RunLink mapping survives exec.
#[cfg(unix)]
pub(crate) fn ipc_pair() -> Result<[OwnedFd; 2], (&'static str, blaze_sys::Errno)> {
    use blaze_sys::posix::net::{AF_UNIX, SOCK_STREAM, socketpair};

    #[cfg(target_os = "linux")]
    let kind = SOCK_STREAM | blaze_sys::posix::net::SOCK_CLOEXEC;
    #[cfg(not(target_os = "linux"))]
    let kind = SOCK_STREAM;
    let [host, child] = socketpair(AF_UNIX, kind, 0).map_err(|e| ("create", e))?;
    // SAFETY: socketpair returned two distinct, newly owned descriptors. Adopt
    // both before any fallible operation so either setup error closes both.
    let pair = unsafe { [OwnedFd::from_raw_fd(host.raw()), OwnedFd::from_raw_fd(child.raw())] };
    #[cfg(not(target_os = "linux"))]
    {
        blaze_sys::posix::io::set_close_on_exec(host, true).map_err(|e| ("cloexec(host)", e))?;
        blaze_sys::posix::io::set_close_on_exec(child, true).map_err(|e| ("cloexec(child)", e))?;
    }
    blaze_sys::posix::io::set_nonblocking(host, true).map_err(|e| ("nonblock(host)", e))?;
    Ok(pair)
}

#[cfg(unix)]
pub(crate) fn drain_raw_pipe(fd: &OwnedFd, take: &mut dyn FnMut(&[u8])) {
    let mut buf = [0u8; 4096];
    let raw = blaze_sys::Fd::new(fd.as_raw_fd());
    for _ in 0..MOST_PIPE_READS {
        match blaze_sys::posix::io::read(raw, &mut buf) {
            Ok(0) => break,
            Ok(n) => {
                if let Some(chunk) = buf.get(..n) {
                    take(chunk);
                }
            }
            Err(blaze_sys::Errno::Intr) => {}
            Err(_) => break,
        }
    }
}

#[cfg(unix)]
pub(crate) fn push_tail(tail: &mut GuardedVec<'_, u8>, chunk: &[u8], cap: usize) {
    tail.extend_from_slice(chunk);
    if tail.len() > cap {
        let drop_len = tail.len() - cap;
        tail.copy_within(drop_len.., 0);
        tail.truncate(cap);
    }
}

/// Spawns `worker_exe --blaze-proc-macro-worker <dylib_path> <decls_sym>` on macOS under a
/// `(deny default)` Seatbelt SBPL profile granting zero ambient filesystem writes, zero network,
/// `Exec` on `worker_exe`, `MapExec` (`file-read*` + `file-map-executable`) strictly on
/// `dylib_path`, `Read` on `MACOS_SYSTEM`, and `/dev/null`, with `child_fd` inherited as FD 4.
#[cfg(target_os = "macos")]
fn spawn_confined_worker_process(
    module: &str,
    worker_exe: &str,
    dylib_path: &str,
    decls_sym: &str,
    child_fd: &OwnedFd,
    alloc: Alloc<'_>,
) -> Result<blaze_core::linked::Started, SandboxError> {
    use blaze_roots::seatbelt::{MACOS_SYSTEM, SbplAccess, SbplRule, render_sbpl};

    let [usr_lib, system, cryptex] = MACOS_SYSTEM;
    let rules = [
        SbplRule { path: worker_exe, subtree: false, access: SbplAccess::Exec },
        SbplRule { path: dylib_path, subtree: false, access: SbplAccess::MapExec },
        SbplRule { path: usr_lib, subtree: true, access: SbplAccess::Read },
        SbplRule { path: system, subtree: true, access: SbplAccess::Read },
        SbplRule { path: cryptex, subtree: true, access: SbplAccess::Read },
        SbplRule { path: "/dev/null", subtree: false, access: SbplAccess::Write },
    ];
    let profile = render_sbpl(rules.into_iter(), alloc).map_err(|e| SandboxError::Seatbelt {
        module: module.to_owned(),
        why: format!("Seatbelt SBPL profile failed: {e:?}"),
    })?;
    let profile_bytes = profile.strip_suffix(&[0]).ok_or_else(|| SandboxError::Seatbelt {
        module: module.to_owned(),
        why: "Seatbelt SBPL profile lacks a NUL terminator".to_owned(),
    })?;
    let profile_text = core::str::from_utf8(profile_bytes).map_err(|e| {
        SandboxError::Seatbelt {
            module: module.to_owned(),
            why: format!("Seatbelt SBPL profile is not UTF-8: {e}"),
        }
    })?;

    let command = blaze_core::Command {
        program: PathBuf::from("/usr/bin/sandbox-exec"),
        args: vec![
            OsString::from("-p"),
            OsString::from(profile_text),
            OsString::from(worker_exe),
            OsString::from(PM_WORKER_FLAG),
            OsString::from(dylib_path),
            OsString::from(decls_sym),
        ],
        env: Vec::new(),
        dir: PathBuf::from("/"),
        stdin: Vec::new(),
        sandbox: blaze_core::Sandbox::Off,
        memory: None,
    };
    let inherit = [(child_fd.as_fd(), PM_WORKER_FD)];
    let link = RunLink {
        inherit: &inherit,
        own_group: true,
        streams: Streams::PIPED,
        arg0: None,
        parent_death: ParentDeath::STRONGEST,
        confine: None,
    };
    start_run(&command, &link).map_err(|e| SandboxError::Spawn {
        module: module.to_owned(),
        why: e.to_string(),
    })
}

/// Spawns `worker_exe --blaze-proc-macro-worker <dylib_path> <decls_sym>` on Linux under
/// Landlock ABI >= 3 + seccomp `Filter { processes: false }` + `Rlimit`s with zero ambient
/// filesystem roots and `child_fd` inherited as FD 4.
#[cfg(target_os = "linux")]
fn spawn_confined_worker_process(
    module: &str,
    worker_exe: &str,
    dylib_path: &str,
    decls_sym: &str,
    child_fd: &OwnedFd,
    alloc: Alloc<'_>,
) -> Result<blaze_core::linked::Started, SandboxError> {
    use blaze_sys::linux::{
        AccessFs, AccessNet, CWD, OpenFlags, PathBeneath, RulesetAttr, SockFilter,
        confine::{self, ChildConfine, Filter, MOST_FILTER, Resource, Rlimit},
        landlock_abi, landlock_add_rule_path, landlock_create_ruleset, openat,
    };
    use bstd::procs::hermetic::{
        ElfClosureTarget, LANDLOCK_LEAST_ABI, LANDLOCK_SYSTEM, grant_elf_closure_rules,
    };

    const SCOPES: u64 = 0b11;

    let confine_err = |why: String| SandboxError::Landlock { module: module.to_owned(), why };
    let abi = landlock_abi().map_err(|e| confine_err(format!("landlock_abi failed (errno {})", e.raw())))?;
    if abi < LANDLOCK_LEAST_ABI {
        return Err(confine_err(format!("Landlock ABI {abi} is below required minimum {LANDLOCK_LEAST_ABI}")));
    }
    let handled = AccessFs::ALL_ABI1.with(AccessFs::REFER).with(AccessFs::TRUNCATE);
    let attr = RulesetAttr {
        handled_access_fs: handled.bits(),
        handled_access_net: if abi >= 4 { AccessNet::BIND_TCP.with(AccessNet::CONNECT_TCP).bits() } else { 0 },
        scoped: if abi >= 6 { SCOPES } else { 0 },
    };
    let ruleset = landlock_create_ruleset(&attr)
        .map_err(|e| confine_err(format!("landlock_create_ruleset failed (errno {})", e.raw())))?;

    let file_rights = AccessFs::EXECUTE
        .with(AccessFs::WRITE_FILE)
        .with(AccessFs::READ_FILE)
        .with(AccessFs::TRUNCATE)
        .bits();
    let add_path = |path_str: &str, access: u64, optional: bool| -> Result<(), SandboxError> {
        let c_path = CString::new(path_str)
            .map_err(|e| confine_err(format!("path `{path_str}` contains interior NUL: {e}")))?;
        let flags = OpenFlags::PATH.with(OpenFlags::CLOSE_ON_EXEC);
        let (fd, is_dir) = match openat(CWD, blaze_sys::Path::new(&c_path), flags.with(OpenFlags::DIRECTORY), 0) {
            Ok(fd) => (fd, true),
            Err(blaze_sys::Errno::NotDir) => match openat(CWD, blaze_sys::Path::new(&c_path), flags, 0) {
                Ok(fd) => (fd, false),
                Err(blaze_sys::Errno::NoEnt) if optional => return Ok(()),
                Err(e) => return Err(confine_err(format!("openat({path_str}) failed (errno {})", e.raw()))),
            },
            Err(blaze_sys::Errno::NoEnt) if optional => return Ok(()),
            Err(e) => return Err(confine_err(format!("openat({path_str}) failed (errno {})", e.raw()))),
        };
        let allowed_access = if is_dir { access } else { access & file_rights };
        let pb = PathBeneath { allowed_access, parent_fd: fd.fd().raw() };
        landlock_add_rule_path(ruleset.fd(), &pb)
            .map_err(|e| confine_err(format!("landlock_add_rule({path_str}) failed (errno {})", e.raw())))
    };

    let file_exec = AccessFs::EXECUTE.with(AccessFs::READ_FILE).bits();
    add_path(worker_exe, file_exec, false)?;
    add_path(dylib_path, file_exec, false)?;
    let sys_access = AccessFs::EXECUTE.with(AccessFs::READ_FILE).with(AccessFs::READ_DIR).bits();
    for &sys in &LANDLOCK_SYSTEM {
        add_path(sys, sys_access, true)?;
    }
    let null_access = AccessFs::READ_FILE.with(AccessFs::WRITE_FILE).with(AccessFs::TRUNCATE).bits();
    add_path("/dev/null", null_access, false)?;
    // Admit the exact transitive ELF64 runtime closure of `worker_exe` and `dylib_path`
    // (single-file `READ_FILE | EXECUTE` on NixOS `PT_INTERP` loader + single-file `READ_FILE`
    // on resolved `DT_NEEDED` shared libraries — never granting `/nix/store` as a directory).
    grant_elf_closure_rules(
        ruleset.fd(),
        ElfClosureTarget { program: worker_exe, extra_dsos: &[dylib_path] },
        alloc,
    )
    .map_err(|fault| confine_err(format!("ELF runtime closure confinement failed: {fault:?}")))?;

    let mut filter = [SockFilter { code: 0, jt: 0, jf: 0, k: 0 }; MOST_FILTER];
    let filter = confine::build(Filter { processes: false }, &mut filter);
    if filter.is_empty() {
        return Err(confine_err("empty seccomp filter".to_owned()));
    }
    // Pooled worker CPU budget (300s) + per-expansion host wall-clock deadline + 4 GiB VA cap.
    let limits = [
        (Resource::Cpu, Rlimit { soft: 300, hard: 301 }),
        (Resource::AddressSpace, Rlimit { soft: 4 << 30, hard: 4 << 30 }),
        (Resource::Core, Rlimit { soft: 0, hard: 0 }),
    ];
    let confine = ChildConfine {
        ruleset: ruleset.fd(),
        filter,
        limits: &limits,
        exec_fd: None,
    };

    let command = blaze_core::Command {
        program: PathBuf::from(worker_exe),
        args: vec![
            OsString::from(PM_WORKER_FLAG),
            OsString::from(dylib_path),
            OsString::from(decls_sym),
        ],
        env: Vec::new(),
        dir: PathBuf::from("/"),
        stdin: Vec::new(),
        sandbox: blaze_core::Sandbox::Off,
        memory: None,
    };
    let inherit = [(child_fd.as_fd(), PM_WORKER_FD)];
    let link = RunLink {
        inherit: &inherit,
        own_group: true,
        streams: Streams::PIPED,
        arg0: None,
        parent_death: ParentDeath::STRONGEST,
        confine: Some(&confine),
    };
    start_run(&command, &link).map_err(|e| SandboxError::Spawn {
        module: module.to_owned(),
        why: e.to_string(),
    })
}

#[cfg(all(unix, not(any(target_os = "macos", target_os = "linux"))))]
fn spawn_confined_worker_process(
    _module: &str,
    _worker_exe: &str,
    _dylib_path: &str,
    _decls_sym: &str,
    _child_fd: &OwnedFd,
    _alloc: Alloc<'_>,
) -> Result<blaze_core::linked::Started, SandboxError> {
    Err(SandboxError::UnsupportedPlatform { os: std::env::consts::OS })
}

// ============================================================================
// Worker child process side (runs INSIDE the OS Seatbelt / Landlock+seccomp jail)
// ============================================================================

/// Returns `true` when this process was started as an internal confined proc-macro worker
/// (`argv[1] == "--blaze-proc-macro-worker"`).
pub fn is_worker_invocation() -> bool {
    std::env::args_os().nth(1).map_or(false, |arg| arg == PM_WORKER_FLAG)
}

/// If this process was invoked as an internal confined proc-macro worker, executes the worker
/// loop on FD 4 and terminates the process immediately without returning.
pub fn maybe_run_worker_and_exit() {
    if is_worker_invocation() {
        std::process::exit(run_worker_main());
    }
}

#[cfg(unix)]
fn worker_diagnostic(error: fmt::Arguments<'_>) {
    use std::io::Write as _;
    if writeln!(std::io::stderr(), "confined proc-macro worker: {error}").is_err() {
        // The IPC channel and stderr may both be closed during teardown.
        return;
    }
}

#[cfg(unix)]
fn worker_write_all(fd: blaze_sys::Fd, mut bytes: &[u8]) -> Result<(), String> {
    while !bytes.is_empty() {
        match blaze_sys::posix::io::write(fd, bytes) {
            Ok(0) => return Err("worker IPC write made no progress".to_owned()),
            Ok(n) => bytes = bytes.get(n..).ok_or("invalid worker IPC write length")?,
            Err(blaze_sys::Errno::Intr) => continue,
            Err(errno) => return Err(format!("worker IPC write failed (errno {})", errno.raw())),
        }
    }
    Ok(())
}

#[cfg(unix)]
fn worker_send_frame(fd: blaze_sys::Fd, tag: WorkerTag, payload: &[u8], alloc: Alloc<'_>) -> Result<(), String> {
    encode_frame(tag.byte(), payload, alloc).and_then(|frame| worker_write_all(fd, &frame)).map_err(|error| {
        worker_diagnostic(format_args!("sending frame 0x{:02x}: {error}", tag.byte()));
        error
    })
}

#[cfg(unix)]
fn worker_read_exact(fd: blaze_sys::Fd, buf: &mut [u8]) -> Result<bool, ()> {
    let mut read_total = 0usize;
    while read_total < buf.len() {
        match blaze_sys::posix::io::read(fd, buf.get_mut(read_total..).ok_or(())?) {
            Ok(0) => {
                return if read_total == 0 { Ok(false) } else { Err(()) };
            }
            Ok(n) if n <= buf.len() - read_total => read_total += n,
            Ok(_) => return Err(()),
            Err(blaze_sys::Errno::Intr) => continue,
            Err(_) => return Err(()),
        }
    }
    Ok(true)
}

#[cfg(unix)]
fn worker_read_frame(fd: blaze_sys::Fd, alloc: Alloc<'static>) -> Result<Option<(HostTag, GuardedVec<'static, u8>)>, ()> {
    let mut hdr = [0u8; 4];
    if !worker_read_exact(fd, &mut hdr)? {
        return Ok(None);
    }
    let body_len = crate::wide(u32::from_le_bytes(hdr));
    if body_len == 0 || body_len > MAX_FRAME_BYTES {
        return Err(());
    }
    let mut tag = [0u8; 1];
    if !worker_read_exact(fd, &mut tag)? {
        return Err(());
    }
    let [byte] = tag;
    let tag = HostTag::from_byte(byte).ok_or(())?;
    let len = body_len - 1;
    let valid = match tag {
        // Export index, three global spans and one or two stream handles, all u32.
        HostTag::Expand => matches!(len, 20 | 24),
        HostTag::Shutdown | HostTag::Abort | HostTag::OutputAck => len == 0,
        HostTag::DispatchReply | HostTag::EnvVarReply | HostTag::CurrentDirReply
        | HostTag::ComptimeFrameReply => len != 0,
    };
    if !valid {
        return Err(());
    }
    let mut payload = GuardedVec::new_in(alloc);
    payload.resize(len, 0u8);
    if !worker_read_exact(fd, &mut payload)? {
        return Err(());
    }
    Ok(Some((tag, payload)))
}

#[cfg(unix)]
struct WorkerCallCtx {
    alloc: Alloc<'static>,
    fd: blaze_sys::Fd,
    reply_buf: GuardedVec<'static, u8>,
    comptime_reply: GuardedVec<'static, u8>,
    /// Single-entry probe-then-fill cache for the shim's 2-call `answer()` pattern on `env_var`.
    cached_env: Option<(GuardedVec<'static, u8>, GuardedVec<'static, u8>)>,
    /// Single-entry probe-then-fill cache for `current_dir`.
    cached_cwd: Option<GuardedVec<'static, u8>>,
    aborted: bool,
}

#[cfg(unix)]
impl WorkerCallCtx {
    /// Only a frame of the expected kind can complete a synchronous callback.
    fn request(&mut self, tag: WorkerTag, bytes: &[u8], expected: HostTag) -> Option<GuardedVec<'static, u8>> {
        if worker_send_frame(self.fd, tag, bytes, self.alloc).is_ok() {
            if let Ok(Some((reply, payload))) = worker_read_frame(self.fd, self.alloc) {
                if reply == expected {
                    return Some(payload);
                }
            }
        }
        self.aborted = true;
        None
    }

    fn value(&mut self, tag: WorkerTag, bytes: &[u8], expected: HostTag) -> Option<GuardedVec<'static, u8>> {
        let payload = self.request(tag, bytes, expected)?;
        match payload.as_slice() {
            [1, value @ ..] => Some(GuardedVec::from_slice_in(value, self.alloc)),
            [0] => None,
            _ => {
                self.aborted = true;
                None
            }
        }
    }
}

#[cfg(unix)]
unsafe extern "C" fn worker_cb_dispatch(ctx_ptr: *mut u8, request: *const u8, len: usize) -> usize {
    if ctx_ptr.is_null() {
        return 0;
    }
    // SAFETY: The serial callback has exclusive access to the live WorkerCallCtx in run_worker_main.
    let ctx = unsafe { &mut *ctx_ptr.cast::<WorkerCallCtx>() };
    if ctx.aborted {
        ctx.reply_buf.clear();
        return 0;
    }
    // SAFETY: The guest keeps the request buffer immutable and live for this callback.
    let Some(req) = (unsafe { crate::host::callback_bytes(request, len) }) else {
        ctx.aborted = true;
        ctx.reply_buf.clear();
        return 0;
    };
    let Some(bytes) = ctx.request(WorkerTag::Dispatch, req, HostTag::DispatchReply) else {
        ctx.reply_buf.clear();
        return 0;
    };
    ctx.reply_buf = bytes;
    ctx.reply_buf.len()
}

#[cfg(unix)]
unsafe extern "C" fn worker_cb_reply(ctx_ptr: *mut u8, into: *mut u8) {
    if ctx_ptr.is_null() {
        return;
    }
    // SAFETY: The serial callback has exclusive access to the live WorkerCallCtx in run_worker_main.
    let ctx = unsafe { &mut *ctx_ptr.cast::<WorkerCallCtx>() };
    if !ctx.reply_buf.is_empty() {
        if into.is_null() || into.addr().checked_add(ctx.reply_buf.len()).is_none() {
            ctx.aborted = true;
        } else {
            // SAFETY: The guest provides disjoint storage of the size returned by dispatch.
            // Its bytes may be uninitialized until this copy.
            unsafe { core::ptr::copy_nonoverlapping(ctx.reply_buf.as_ptr(), into, ctx.reply_buf.len()) };
        }
    }
    ctx.reply_buf.clear();
}

#[cfg(unix)]
unsafe extern "C" fn worker_cb_output(ctx_ptr: *mut u8, bytes: *const u8, len: usize) {
    if ctx_ptr.is_null() {
        return;
    }
    // SAFETY: The serial callback has exclusive access to the live WorkerCallCtx in run_worker_main.
    let ctx = unsafe { &mut *ctx_ptr.cast::<WorkerCallCtx>() };
    if ctx.aborted {
        return;
    }
    // SAFETY: The guest keeps the output buffer immutable and live for this callback.
    let Some(slice) = (unsafe { crate::host::callback_bytes(bytes, len) }) else {
        ctx.aborted = true;
        return;
    };
    let _ = ctx.request(WorkerTag::Output, slice, HostTag::OutputAck);
}

#[cfg(unix)]
unsafe extern "C" fn worker_cb_env_var(
    ctx_ptr: *mut u8,
    name: *const u8,
    len: usize,
    into: *mut u8,
    capacity: usize,
) -> isize {
    if ctx_ptr.is_null() {
        return -1;
    }
    // SAFETY: The serial callback has exclusive access to the live WorkerCallCtx in run_worker_main.
    let ctx = unsafe { &mut *ctx_ptr.cast::<WorkerCallCtx>() };
    if ctx.aborted {
        return -1;
    }
    if len > crate::wide(blaze_comptime::WireLimits::SHIPPED.most_name) {
        ctx.aborted = true;
        return -1;
    }
    // SAFETY: The guest keeps the name buffer immutable and live for this callback.
    let Some(name_bytes) = (unsafe { crate::host::callback_bytes(name, len) }) else {
        ctx.aborted = true;
        return -1;
    };

    let cached = ctx.cached_env.take().filter(|(key, _)| key.as_slice() == name_bytes);
    let (key, val) = match cached {
        Some(pair) => pair,
        None => {
            let Some(val) = ctx.value(WorkerTag::EnvVar, name_bytes, HostTag::EnvVarReply) else {
                return -1;
            };
            // Only keep an owned name if the caller still needs a second call.
            let key = GuardedVec::from_slice_in(if val.len() > capacity { name_bytes } else { &[] }, ctx.alloc);
            (key, val)
        }
    };
    // SAFETY: Guest guarantees a writable buffer of capacity bytes.
    let n = unsafe { crate::host::write_sized_reply(None, into, capacity, &val) };
    if n < 0 {
        ctx.aborted = true;
    } else if val.len() > capacity {
        ctx.cached_env = Some((key, val));
    }
    n
}

#[cfg(unix)]
unsafe extern "C" fn worker_cb_current_dir(ctx_ptr: *mut u8, into: *mut u8, capacity: usize) -> isize {
    if ctx_ptr.is_null() {
        return -1;
    }
    // SAFETY: The serial callback has exclusive access to the live WorkerCallCtx in run_worker_main.
    let ctx = unsafe { &mut *ctx_ptr.cast::<WorkerCallCtx>() };
    if ctx.aborted {
        return -1;
    }
    let Some(val) = ctx.cached_cwd.take().or_else(|| ctx.value(WorkerTag::CurrentDir, &[], HostTag::CurrentDirReply)) else {
        ctx.aborted = true;
        return -1;
    };
    // SAFETY: Guest guarantees a writable buffer of capacity bytes.
    let n = unsafe { crate::host::write_sized_reply(None, into, capacity, &val) };
    if n < 0 {
        ctx.aborted = true;
    } else if val.len() > capacity {
        ctx.cached_cwd = Some(val);
    }
    n
}

#[cfg(unix)]
unsafe extern "C" fn worker_cb_comptime_frame(
    ctx_ptr: *mut u8,
    req_ptr: *const u8,
    req_len: usize,
    reply_ptr_out: *mut *const u8,
    reply_len_out: *mut usize,
) -> core::ffi::c_int {
    if ctx_ptr.is_null() || reply_ptr_out.is_null() || reply_len_out.is_null() {
        return -1;
    }
    // SAFETY: Checked non-null above; caller passes writable out-pointers.
    unsafe {
        *reply_ptr_out = core::ptr::null();
        *reply_len_out = 0;
    }
    // SAFETY: The serial callback has exclusive access to the live WorkerCallCtx in run_worker_main.
    let ctx = unsafe { &mut *ctx_ptr.cast::<WorkerCallCtx>() };
    if ctx.aborted {
        return -1;
    }
    // SAFETY: The guest keeps the request immutable and live through the frame exchange.
    let req = unsafe { crate::host::callback_bytes(req_ptr, req_len) };
    let Some(req) = req.filter(|bytes| !bytes.is_empty()) else {
        ctx.aborted = true;
        return -1;
    };
    let Some(value) = ctx.value(WorkerTag::ComptimeFrame, req, HostTag::ComptimeFrameReply) else {
        ctx.aborted = true;
        ctx.comptime_reply.clear();
        return -1;
    };
    ctx.comptime_reply = value;
    // SAFETY: Out-pointers verified non-null; the reply stays live until the next call.
    unsafe {
        *reply_ptr_out = ctx.comptime_reply.as_ptr();
        *reply_len_out = ctx.comptime_reply.len();
    }
    0
}

/// Entry point of the OS-confined proc-macro worker child process.
///
/// Expects argv: `[<exe>, "--blaze-proc-macro-worker", <dylib_path>, <decls_sym>]` and an open
/// Unix stream socket on FD [`PM_WORKER_FD`] (4). Returns process exit code.
#[cfg(unix)]
pub fn run_worker_main() -> i32 {
    if !cfg!(any(target_os = "linux", target_os = "macos")) {
        return 1;
    }
    let Ok(raw_fd) = i32::try_from(PM_WORKER_FD) else { return 1 };
    let fd = blaze_sys::Fd::new(raw_fd);
    let mut args = std::env::args_os();
    let _exe = args.next();
    let Some(flag) = args.next() else {
        return 2;
    };
    if flag.as_bytes() != PM_WORKER_FLAG.as_bytes() {
        return 2;
    }
    let alloc = Heap::process().alloc();
    let send_err = |msg: &str| {
        if worker_send_frame(fd, WorkerTag::ReadyErr, msg.as_bytes(), alloc).is_err() {
            worker_diagnostic(format_args!("initialization failed: {msg}"));
        }
    };
    let Some(dylib_os) = args.next() else {
        send_err("missing dylib path argument");
        return 1;
    };
    let Some(decls_os) = args.next() else {
        send_err("missing decls symbol argument");
        return 1;
    };

    if args.next().is_some() || !Path::new(&dylib_os).is_absolute() || decls_os.is_empty() {
        send_err("expected an absolute module path and a nonempty decls symbol");
        return 1;
    }
    let Ok(c_decls) = CString::new(decls_os.as_bytes()) else {
        send_err("decls symbol contains interior NUL");
        return 1;
    };
    let dylib_path = Path::new(&dylib_os);
    let decls_name = decls_os.to_string_lossy();
    // RunLink made this descriptor inheritable for the worker exec only.
    if let Err(errno) = blaze_sys::posix::io::set_close_on_exec(fd, true) {
        send_err(&format!("cloexec(worker IPC) failed (errno {})", errno.raw()));
        return 1;
    }
    // SAFETY: The host starts this worker with the verified module path. Its initializers
    // run in this confined child, which keeps the handle live through all callbacks.
    let Ok(_lib) = (unsafe { crate::host::NativeLib::open(dylib_path, send_err) }) else {
        return 1;
    };
    let Ok(expand_name) = core::ffi::CStr::from_bytes_with_nul(b"blaze_proc_macro_expand\0") else {
        send_err("invalid proc-macro expansion symbol");
        return 1;
    };
    let Ok(expand_sym) = _lib.require(dylib_path, "blaze_proc_macro_expand", expand_name, send_err) else {
        return 1;
    };
    let Ok(decls_sym) = _lib.require(dylib_path, &decls_name, &c_decls, send_err) else {
        return 1;
    };

    // SAFETY: Symbol resolved from the verified proc-macro shared library compiled to `NativeExpandFn`.
    let expand_fn: NativeExpandFn = unsafe { core::mem::transmute::<*mut c_void, NativeExpandFn>(expand_sym) };
    let decls_ptr: *const c_void = decls_sym.cast_const();

    if worker_send_frame(fd, WorkerTag::ReadyOk, &[], alloc).is_err() {
        return 1;
    }

    // Serve pooled expansion requests until `HostTag::Shutdown` or EOF.
    loop {
        let frame = match worker_read_frame(fd, alloc) {
            Ok(Some(frame)) => frame,
            Ok(None) => return 0,
            Err(()) => return 1,
        };
        match frame {
            (HostTag::Shutdown, _) | (HostTag::Abort, _) => return 0,
            (HostTag::Expand, payload) => {
                let mut reader = crate::wire::Reader::new(&payload);
                let Ok(index) = reader.u32() else { return 1 };
                let Some(input) = payload.get(4..) else { return 1 };
                while !reader.is_empty() {
                    if reader.handle().is_err() {
                        return 1;
                    }
                }
                let mut call_ctx = WorkerCallCtx {
                    alloc,
                    fd,
                    reply_buf: GuardedVec::new_in(alloc),
                    comptime_reply: GuardedVec::new_in(alloc),
                    cached_env: None,
                    cached_cwd: None,
                    aborted: false,
                };
                let callbacks = BlazePmHostCallbacks {
                    ctx: core::ptr::addr_of_mut!(call_ctx).cast::<u8>(),
                    dispatch: worker_cb_dispatch,
                    reply: worker_cb_reply,
                    output: worker_cb_output,
                    env_var: worker_cb_env_var,
                    current_dir: worker_cb_current_dir,
                    comptime_frame: Some(worker_cb_comptime_frame),
                };
                let result = catch_unwind(AssertUnwindSafe(|| {
                    // SAFETY: `expand_fn` and `decls_ptr` stay valid for `_lib`'s lifetime,
                    // `callbacks` and `call_ctx` stay live on this stack frame, and `input` is valid.
                    unsafe { expand_fn(&callbacks, decls_ptr, index, input.as_ptr(), input.len()) }
                }));
                if call_ctx.aborted {
                    return 0;
                }
                match result {
                    Ok(status) => {
                        if worker_send_frame(fd, WorkerTag::ExpandDoneOk, &status.to_le_bytes(), alloc).is_err() {
                            return 1;
                        }
                    }
                    Err(payload) => {
                        let msg = crate::host::panic_payload_message(&*payload);
                        if worker_send_frame(fd, WorkerTag::ExpandDonePanic, msg.as_bytes(), alloc).is_err() {
                            return 1;
                        }
                    }
                }
            }
            (HostTag::DispatchReply | HostTag::OutputAck | HostTag::EnvVarReply
                | HostTag::CurrentDirReply | HostTag::ComptimeFrameReply, _) => return 1,
        }
    }
}

/// Refuses confined proc-macro worker execution loudly on non-Unix OSes lacking Seatbelt or
/// Landlock+seccomp confinement (Rule 3 & Rule 9).
#[cfg(not(unix))]
pub fn run_worker_main() -> i32 {
    1
}

#[cfg(test)]
mod tests {
    use super::{HostTag, MAX_FRAME_BYTES, MAX_PAYLOAD_BYTES, encode_frame, try_split_frame};
    #[cfg(unix)]
    use super::{
        ConfinedWorker, GuardedVec, Instant, PM_WORKER_FD, WORKER_INIT_DEADLINE, WorkerCallCtx,
        WorkerTag, shared_guard, worker_cb_dispatch, worker_cb_reply, worker_read_frame,
    };
    #[cfg(not(any(target_os = "macos", target_os = "linux")))]
    use super::{SandboxError, check_platform_confinement, run_worker_main};
    use crate::TestValue as _;

    #[cfg(not(any(target_os = "macos", target_os = "linux")))]
    #[test]
    fn unsupported_platform_refuses_both_worker_admission_and_entry() {
        assert!(matches!(check_platform_confinement("test"), Err(SandboxError::UnsupportedPlatform { .. })));
        assert_ne!(run_worker_main(), 0);
    }

    #[test]
    fn callback_buffers_accept_empty_probes_and_reject_impossible_lengths() {
        use crate::host::{callback_bytes, write_sized_reply};
        let value = b"abc";
        let mut dst = [0u8; 4];
        // SAFETY: Null and oversized inputs are rejected before dereference. The only
        // nonempty read is from value. The separate dst covers the entire write.
        unsafe {
            assert_eq!(callback_bytes(core::ptr::null(), 0), Some(&value[..0]));
            assert_eq!(callback_bytes(core::ptr::null(), 1), None);
            assert_eq!(callback_bytes(value.as_ptr(), usize::MAX), None);
            assert_eq!(callback_bytes(value.as_ptr(), MAX_PAYLOAD_BYTES + 1), None);
            assert_eq!(callback_bytes(value.as_ptr(), value.len()), Some(&value[..]));
            assert_eq!(write_sized_reply(None, core::ptr::null_mut(), 0, value), 3);
            assert_eq!(write_sized_reply(None, dst.as_mut_ptr(), 3, value), 3);
        }
        assert_eq!(&dst, b"abc\0");
    }

    #[cfg(unix)]
    #[test]
    fn failed_dispatch_cannot_copy_a_stale_reply() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut ctx = WorkerCallCtx {
            alloc,
            fd: blaze_sys::Fd::new(i32::try_from(PM_WORKER_FD).required("worker FD fits i32")),
            reply_buf: GuardedVec::from_slice_in(&[1, 2], alloc),
            comptime_reply: GuardedVec::new_in(alloc),
            cached_env: None,
            cached_cwd: None,
            aborted: false,
        };
        let ptr = core::ptr::addr_of_mut!(ctx).cast::<u8>();
        let mut dst = [0u8; 2];
        // SAFETY: The context is exclusive and live. A null request is rejected before
        // dereference or IPC. dst can hold even the stale reply if the guard regresses.
        unsafe {
            assert_eq!(worker_cb_dispatch(ptr, core::ptr::null(), 1), 0);
            worker_cb_reply(ptr, dst.as_mut_ptr());
        }
        assert!(ctx.aborted);
        assert_eq!(dst, [0, 0]);
    }

    #[cfg(unix)]
    #[test]
    fn worker_checks_payload_lengths_before_dispatch() {
        use std::{io::Write as _, os::fd::AsRawFd as _, os::unix::net::UnixStream};
        let alloc = blaze_own::testing::heap().alloc();
        let accepts = |tag: HostTag, payload: &[u8]| {
            let (reader, mut writer) = UnixStream::pair().required("socket pair");
            writer.write_all(&encode_frame(tag.byte(), payload, alloc).required("encode frame")).required("write frame");
            drop(writer);
            matches!(worker_read_frame(blaze_sys::Fd::new(reader.as_raw_fd()), alloc), Ok(Some(_)))
        };
        for tag in [HostTag::Shutdown, HostTag::Abort, HostTag::OutputAck] {
            assert!(accepts(tag, &[]));
            assert!(!accepts(tag, &[0]));
        }
        assert!(!accepts(HostTag::DispatchReply, &[]));
        assert!(accepts(HostTag::DispatchReply, &[0]));
        let binary = [1u8; 25];
        for len in 0..=25 {
            assert_eq!(accepts(HostTag::Expand, &binary[..len]), matches!(len, 20 | 24));
        }
    }

    #[cfg(unix)]
    #[test]
    fn complete_frames_precede_eof_even_when_the_worker_has_already_exited() {
        use std::{io::Write as _, os::unix::net::UnixStream};
        let shared = blaze_own::testing::heap().shared();
        let alloc = shared.local();
        let (reader, mut writer) = UnixStream::pair().required("socket pair");
        reader.set_nonblocking(true).required("nonblocking reader");
        let mut worker = ConfinedWorker {
            host_fd: reader.into(),
            child: None,
            raw_stdout: None,
            raw_stderr: None,
            incoming: shared_guard(blaze_own::cap::Vec::new(), shared),
        };
        let tag = WorkerTag::ReadyErr.byte();
        writer.write_all(&encode_frame(tag, b"first", alloc).required("encode frame")).required("write frame");
        writer.write_all(&encode_frame(tag, b"last", alloc).required("encode frame")).required("write frame");
        drop(writer);
        let mut tail = GuardedVec::new_in(alloc);
        for expected in [b"first".as_slice(), b"last".as_slice()] {
            let (actual, bytes) = worker.read_frame(Instant::now(), WORKER_INIT_DEADLINE, &mut tail).required("read frame");
            assert_eq!((actual, bytes.as_slice()), (tag, expected));
        }
        assert!(worker.read_frame(Instant::now(), WORKER_INIT_DEADLINE, &mut tail).is_err());
    }

    #[test]
    fn frame_tags_cover_only_the_assigned_ranges() {
        for byte in u8::MIN..=u8::MAX {
            assert_eq!(HostTag::from_byte(byte).map(HostTag::byte), (0x01..=0x08).contains(&byte).then_some(byte));
            #[cfg(unix)]
            assert_eq!(WorkerTag::from_byte(byte).map(WorkerTag::byte), (0x81..=0x89).contains(&byte).then_some(byte));
        }
    }

    #[test]
    fn frame_codec_round_trips_and_rejects_oversized_or_zero_frames() {
        let encoded = encode_frame(HostTag::Expand.byte(), b"hello", blaze_own::testing::heap().alloc()).required("encodes");
        assert_eq!(try_split_frame(&encoded[..3]).required("partial hdr"), None);
        assert_eq!(try_split_frame(&encoded[..6]).required("partial body"), None);
        let (tag, payload, consumed) = try_split_frame(&encoded).required("valid").required("complete");
        assert_eq!(tag, HostTag::Expand.byte());
        assert_eq!(payload, b"hello");
        assert_eq!(consumed, encoded.len());

        // Zero-length body must be rejected.
        let zero = 0u32.to_le_bytes();
        assert!(try_split_frame(&zero).is_err());

        let full = u32::try_from(MAX_FRAME_BYTES).required("frame length fits u32").to_le_bytes();
        assert_eq!(try_split_frame(&full).required("valid header, missing body"), None);
        // Oversized body (> MAX_FRAME_BYTES) must be rejected.
        let huge = u32::try_from(MAX_FRAME_BYTES + 1).required("frame length fits u32").to_le_bytes();
        assert!(try_split_frame(&huge).is_err());
    }

    #[test]
    fn safety_marker_classification_fails_closed_to_confined_worker() {
        use crate::module::{ProcMacroExecTier, classify_safety_marker};
        let hex = "ab".repeat(32);
        assert_eq!(
            classify_safety_marker(&format!("verified-safe {hex}\n")),
            ProcMacroExecTier::InProcVerifiedSafe
        );
        assert_eq!(
            classify_safety_marker("verified-safe\n"),
            ProcMacroExecTier::InProcVerifiedSafe
        );
        assert_eq!(
            classify_safety_marker(&format!("sfi-verified {hex}\n")),
            ProcMacroExecTier::InProcSfiVerified
        );
        assert_eq!(
            classify_safety_marker("mem-unsafe-only\n"),
            ProcMacroExecTier::ConfinedWorker
        );
        assert_eq!(
            classify_safety_marker("native-ffi\n"),
            ProcMacroExecTier::ConfinedWorker
        );
        assert_eq!(
            classify_safety_marker("allowlisted-unsafe\n"),
            ProcMacroExecTier::ConfinedWorker
        );
        assert_eq!(
            classify_safety_marker(""),
            ProcMacroExecTier::ConfinedWorker
        );
        assert_eq!(
            classify_safety_marker("verified-safe not-64-hex\n"),
            ProcMacroExecTier::ConfinedWorker
        );
    }
}
