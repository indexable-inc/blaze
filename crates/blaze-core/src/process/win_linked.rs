//! Native Windows linked and detached child processes: `CreateProcessW` + `CreatePipe` (with
//! `SetHandleInformation` non-inheritable parent ends) + `JobObject` (`KILL_ON_JOB_CLOSE`) +
//! `WaitForSingleObject` / `GetExitCodeProcess` / `TerminateProcess`.
//!
//! Zero `unsafe` here: every Win32 `raw-dylib` call and handle lifecycle lives in
//! `blaze_sys::windows`.

use core::time::Duration;

use blaze_mem::{Frame, Tag as MemTag};
use blaze_own::{Alloc, DropWith, Erased, LinearGuard, cap};
use blaze_sys::windows::{
    Handle, OwnedHandle, WinError,
    confine::{JobLimits, JobObject},
    console::{self, StdStream},
    foundation::{
        ERROR_ACCESS_DENIED, ERROR_BROKEN_PIPE, ERROR_HANDLE_EOF, ERROR_INVALID_PARAMETER,
        ERROR_NOT_ENOUGH_MEMORY, duplicate_inheritable,
    },
    fs::{FILE_ATTRIBUTE_DIRECTORY, WideCStr, get_file_attributes, open_null_device, read_file_sync},
    io::{create_pipe_pair, peek_pipe_available},
    threading::{
        CREATE_NEW_PROCESS_GROUP, CREATE_NO_WINDOW, CREATE_SUSPENDED, DETACHED_PROCESS, SpawnStdio,
        STILL_ACTIVE, Wait, process_exit_code, resume_thread, spawn_with_stdio, terminate_process,
        wait_for_single_object,
    },
    u32_to_usize,
};

use crate::{
    Command, Sandbox,
    linked_types::{
        ChannelError, ChannelOp, Exit, Input, LinkError, LinkOp, OsStr, OsString, Output,
        ParentDeath, Path, PathBuf, Read, Streams, Waited, io,
        os::windows::ffi::{OsStrExt as _, OsStringExt as _},
    },
    wait::{self, Clock, Deadline, Once},
};

/// Pipe buffer size for child stdout/stderr pipes (64 KiB, matching IOCP).
const PIPE_BUF: u32 = 64 << 10;

/// Exit code used when forcibly ending a child or its Job Object (`taskkill /f` convention).
const KILL_EXIT_CODE: u32 = 1;

/// Bounded wait in milliseconds after `TerminateProcess` / `TerminateJobObject`.
const KILL_WAIT_MS: u32 = 5_000;

/// Bump arena capacity reserved for one spawn's UTF-16 path and `PATH` lookup buffers.
const SPAWN_FRAME_BYTES: usize = 256 << 10;

fn wide_buf<'a>(alloc: Alloc<'a>) -> LinearGuard<cap::Vec<u16>, impl FnOnce(cap::Vec<u16>) + 'a> {
    LinearGuard::new(cap::Vec::new(), move |v| v.drop_with(alloc))
}

/// How a Windows linked child is started.
pub struct RunLink<'a> {
    pub own_group: bool,
    pub streams: Streams,
    pub arg0: Option<&'a OsStr>,
    pub parent_death: ParentDeath,
}

/// The parent's non-inheritable read end of a child's piped stdout or stderr, read by deadline.
pub struct DeadlinePipe {
    handle: OwnedHandle,
    what: &'static str,
}

impl DeadlinePipe {
    #[cfg(target_arch = "aarch64")]
    pub(crate) fn ready(&self) -> Result<bool, ChannelError> {
        match peek_pipe_available(self.handle.handle()) {
            Ok(n) => Ok(n != 0),
            Err(err) if matches!(err.code(), ERROR_BROKEN_PIPE | ERROR_HANDLE_EOF) => Ok(true),
            Err(err) => Err(ChannelError::Os { op: ChannelOp::Wait, os: i32::from_ne_bytes(err.code().to_ne_bytes()) }),
        }
    }

    /// Wraps an owned non-inheritable read-end pipe handle.
    pub fn new(handle: OwnedHandle, what: &'static str) -> DeadlinePipe {
        DeadlinePipe { handle, what }
    }

    /// Reads up to `into.len()` bytes before `deadline` on `clock` without ever blocking past the
    /// deadline: uses `PeekNamedPipe` before `ReadFile` so `ReadFile` only reads bytes already
    /// buffered in the pipe.
    pub fn read_some(
        &self,
        into: &mut [u8],
        deadline: Deadline,
        clock: &impl Clock,
    ) -> Result<Read, ChannelError> {
        if into.is_empty() {
            return Ok(Read::Bytes(0));
        }
        let waited = wait::until(self.what, clock, deadline.finite(), |left| {
            match peek_pipe_available(self.handle.handle()) {
                Ok(avail) if avail > 0 => {
                    let want = into.len().min(u32_to_usize(avail));
                    let Some(dst) = into.get_mut(..want) else {
                        return Ok(Once::Ready(Read::Bytes(0)));
                    };
                    match read_file_sync(self.handle.handle(), dst) {
                        Ok(0) => Ok(Once::Ready(Read::Closed)),
                        Ok(n) => Ok(Once::Ready(Read::Bytes(n))),
                        Err(err)
                            if err.code() == ERROR_BROKEN_PIPE
                                || err.code() == ERROR_HANDLE_EOF =>
                        {
                            Ok(Once::Ready(Read::Closed))
                        }
                        Err(err) => Err(io::Error::from_raw_os_error(i32::from_ne_bytes(err.code().to_ne_bytes()))),
                    }
                }
                Ok(_) => {
                    if left == Some(Duration::ZERO) {
                        return Ok(Once::TimedOut);
                    }
                    let step = match left {
                        Some(rem) => rem.min(Duration::from_millis(1)),
                        None => Duration::from_millis(1),
                    };
                    wait::sleep_until(self.what, Deadline::after(clock.now(), step), clock)
                        .map_err(io::Error::from)?;
                    Ok(Once::TimedOut)
                }
                Err(err)
                    if err.code() == ERROR_BROKEN_PIPE || err.code() == ERROR_HANDLE_EOF =>
                {
                    Ok(Once::Ready(Read::Closed))
                }
                Err(err) => Err(io::Error::from_raw_os_error(i32::from_ne_bytes(err.code().to_ne_bytes()))),
            }
        });
        match waited {
            Ok(wait::Waited::Ready(read)) => Ok(read),
            Ok(wait::Waited::Deadline) => Ok(Read::Deadline),
            Err(err) => Err(ChannelError::Os { op: ChannelOp::Read, os: wait_os(&err) }),
        }
    }
}

/// A Windows linked child just started: the child handle (bound to a `KILL_ON_JOB_CLOSE` Job
/// Object) and the parent read ends of any [`Output::Pipe`] streams.
pub struct Started {
    pub child: LinkedChild,
    pub stdout: Option<DeadlinePipe>,
    pub stderr: Option<DeadlinePipe>,
}

/// A running Windows child process owned by a `JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE` Job Object.
///
/// Dropping this handle before the child is waited/killed terminates the Job Object and closes
/// all handles, ensuring no child or grandchild outlives it.
pub struct LinkedChild {
    pid: u32,
    program: PathBuf,
    own_group: bool,
    process: OwnedHandle,
    job: JobObject,
    reaped: bool,
}

impl LinkedChild {
    /// The child's Win32 process ID.
    pub fn pid(&self) -> u32 {
        self.pid
    }

    /// Waits until the child ends or `deadline` passes on `clock`.
    pub fn wait_until_on(
        mut self,
        deadline: Deadline,
        clock: &impl Clock,
    ) -> Result<Waited<LinkedChild>, LinkError> {
        match wait::signaled(
            "a linked child's exit",
            self.process.handle(),
            deadline.finite(),
            clock,
        ) {
            Ok(wait::Waited::Ready(())) => {
                let exit = self.signaled_exit()?;
                if self.own_group {
                    // Clean up any surviving grandchildren inside the job after reading the
                    // leader's exit code.
                    self.terminate_job(LinkOp::KillGroup)?;
                }
                self.reaped = true;
                Ok(Waited::Ended(exit))
            }
            Ok(wait::Waited::Deadline) => Ok(Waited::Running(self)),
            Err(err) => Err(self.error(LinkOp::Wait, wait_os(&err))),
        }
    }

    /// Terminates every process in the child's Job Object and returns its exit status.
    /// Refused with [`LinkOp::NotOwnGroup`] when started with `own_group: false`.
    pub fn kill_group(self) -> Result<Exit, LinkError> {
        if !self.own_group {
            return Err(self.error(LinkOp::NotOwnGroup, 0));
        }
        self.terminate_job(LinkOp::KillGroup)?;
        self.wait_and_read_after_kill(LinkOp::KillGroup)
    }

    /// Forcibly terminates the child process (and closes its Job Object) and returns its exit.
    pub fn kill_now(self) -> Result<Exit, LinkError> {
        self.terminate_leader(LinkOp::KillGroup)?;
        self.wait_and_read_after_kill(LinkOp::KillGroup)
    }

    /// Asks the child (and its job when `own_group` is set) to terminate.
    pub fn terminate(&self) -> Result<(), LinkError> {
        if self.own_group {
            self.terminate_job(LinkOp::Terminate)
        } else {
            self.terminate_leader(LinkOp::Terminate)
        }
    }

    fn terminate_job(&self, op: LinkOp) -> Result<(), LinkError> {
        // A signaled leader says nothing about descendants still in the job.
        self.job.terminate(KILL_EXIT_CODE)
            .map_err(|err| self.error(op, i32::from_ne_bytes(err.code().to_ne_bytes())))
    }

    fn terminate_leader(&self, op: LinkOp) -> Result<(), LinkError> {
        match terminate_process(self.process.handle(), KILL_EXIT_CODE) {
            Ok(()) => Ok(()),
            Err(err) if err.code() == ERROR_ACCESS_DENIED => {
                // TerminateProcess also reports ACCESS_DENIED for an already exited process.
                match wait_for_single_object(self.process.handle(), 0) {
                    Ok(Wait::Signaled) => Ok(()),
                    Ok(Wait::TimedOut | Wait::Abandoned) => Err(self.error(op, i32::from_ne_bytes(err.code().to_ne_bytes()))),
                    Err(wait) => Err(self.error(LinkOp::Wait, i32::from_ne_bytes(wait.code().to_ne_bytes()))),
                }
            }
            Err(err) => Err(self.error(op, i32::from_ne_bytes(err.code().to_ne_bytes()))),
        }
    }

    fn wait_and_read_after_kill(mut self, op: LinkOp) -> Result<Exit, LinkError> {
        match wait_for_single_object(self.process.handle(), KILL_WAIT_MS) {
            Ok(Wait::Signaled) => {
                let exit = self.signaled_exit()?;
                self.reaped = true;
                Ok(exit)
            }
            Ok(Wait::TimedOut | Wait::Abandoned) => Err(self.error(op, 0)),
            Err(err) => Err(self.error(op, i32::from_ne_bytes(err.code().to_ne_bytes()))),
        }
    }

    fn signaled_exit(&self) -> Result<Exit, LinkError> {
        // Only called after a successful wait. The process has exited, so the
        // sentinel that process_exit_code maps to None is the actual code 259.
        let code = process_exit_code(self.process.handle())
            .map_err(|err| self.error(LinkOp::Reap, i32::from_ne_bytes(err.code().to_ne_bytes())))?
            .unwrap_or(STILL_ACTIVE);
        Ok(Exit::Exited(i32::from_ne_bytes(code.to_ne_bytes())))
    }

    /// Only after the process handle signaled. At that point GetExitCodeProcess
    /// returns the child's final DWORD, including 259. The polling wrapper
    /// represents exactly that value as None while a process may still be live.
    fn final_exit_code(&self) -> Result<u32, WinError> {
        process_exit_code(self.process.handle()).map(|code| code.unwrap_or(STILL_ACTIVE))
    }

    fn read_exit_code(&self) -> Result<Exit, LinkError> {
        self.final_exit_code()
            .map(|code| Exit::Exited(i32::from_ne_bytes(code.to_ne_bytes())))
            .map_err(|err| self.error(LinkOp::Reap, i32::from_ne_bytes(err.code().to_ne_bytes())))
    }

    fn error(&self, op: LinkOp, os: i32) -> LinkError {
        LinkError { program: PathBuf::from(self.program.as_os_str()), op, os }
    }
}

impl Drop for LinkedChild {
    fn drop(&mut self) {
        if !self.reaped {
            // `JobObject` enforces `JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE` on handle close,
            // and calling `terminate` explicitly kills every process in the job immediately.
            if let Err(err) = self.job.terminate(KILL_EXIT_CODE) {
                let _ = err;
            }
        }
    }
}

fn refuse_command(command: &Command, op: LinkOp, os: i32) -> LinkError {
    LinkError { program: PathBuf::from(command.program.as_os_str()), op, os }
}

fn encoding_error(command: &Command, error: io::Error) -> LinkError {
    let code = match error.raw_os_error() {
        Some(os) => os,
        None if error.kind() == io::ErrorKind::OutOfMemory => {
            i32::from_ne_bytes(ERROR_NOT_ENOUGH_MEMORY.to_ne_bytes())
        }
        None => i32::from_ne_bytes(ERROR_INVALID_PARAMETER.to_ne_bytes()),
    };
    refuse_command(command, LinkOp::Spawn, code)
}

/// Encodes `os` as a NUL-terminated UTF-16 sequence into `out`, refusing embedded NULs.
fn encode_wide_nul_into(os: &OsStr, out: &mut cap::Vec<u16>) -> Result<(), WinError>
using alloc: Alloc<'_>
{
    out.clear();
    out.try_reserve(os.len() + 1).map_err(|_| WinError(ERROR_NOT_ENOUGH_MEMORY))?;
    for unit in os.encode_wide() {
        if unit == 0 {
            return Err(WinError(ERROR_INVALID_PARAMETER));
        }
        out.try_push(unit).map_err(|_| WinError(ERROR_NOT_ENOUGH_MEMORY))?;
    }
    out.try_push(0).map_err(|_| WinError(ERROR_NOT_ENOUGH_MEMORY))
}

/// Returns `true` iff `path` names an existing non-directory file on Windows.
fn is_existing_file(path: &Path, scratch: &mut cap::Vec<u16>) -> Result<bool, WinError>
using alloc: Alloc<'_>
{
    encode_wide_nul_into(path.as_os_str(), scratch)?;
    let cstr = WideCStr::new(scratch.as_slice()).ok_or(WinError(ERROR_INVALID_PARAMETER))?;
    Ok(get_file_attributes(cstr).is_ok_and(|attrs| (attrs & FILE_ATTRIBUTE_DIRECTORY) == 0))
}

/// Resolves `program` against `dir` and `env`'s `PATH` (case-insensitive) into `out`.
/// Returns `Ok(true)` when `out` holds a NUL-terminated resolved path, or `Ok(false)` for a bare
/// name not found in `env`'s `PATH` so `CreateProcessW` uses Windows' standard System32 search.
fn resolve_program_into(
    program: &Path,
    env: &[(OsString, OsString)],
    dir: &Path,
    out: &mut cap::Vec<u16>,
) -> Result<bool, WinError>
using alloc: Alloc<'_>
{
    let mut has_sep = false;
    for unit in program.as_os_str().encode_wide() {
        if unit == 0 {
            return Err(WinError(ERROR_INVALID_PARAMETER));
        }
        if unit == u16::from(b'\\') || unit == u16::from(b'/') || unit == u16::from(b':') {
            has_sep = true;
        }
    }
    if has_sep {
        if program.is_absolute() || dir.as_os_str().is_empty() {
            encode_wide_nul_into(program.as_os_str(), out)?;
        } else {
            let joined = dir.join(program);
            encode_wide_nul_into(joined.as_os_str(), out)?;
        }
        return Ok(true);
    }

    let path_val = env
        .iter()
        .rev()
        .find(|(k, _)| k.to_str().is_some_and(|s| s.eq_ignore_ascii_case("PATH")))
        .map(|(_, v)| v.as_os_str());
    let Some(path_val) = path_val else {
        return Ok(false);
    };

    let mut path_units = wide_buf(alloc);
    path_units.try_extend_from_iter(path_val.encode_wide()).map_err(|_| WinError(ERROR_NOT_ENOUGH_MEMORY))?;
    let mut probe_scratch = wide_buf(alloc);
    let has_ext = program.extension().is_some();
    for part in path_units.as_slice().split(|&u| u == u16::from(b';')) {
        if part.is_empty() {
            continue;
        }
        let entry_os = OsString::from_wide(part);
        let entry_path = Path::new(&entry_os);
        let base = if entry_path.is_absolute() || dir.as_os_str().is_empty() {
            entry_path.join(program)
        } else {
            dir.join(entry_path).join(program)
        };
        if is_existing_file(&base, &mut probe_scratch)? {
            encode_wide_nul_into(base.as_os_str(), out)?;
            return Ok(true);
        }
        if !has_ext {
            let mut with_exe = base.into_os_string();
            with_exe.push(".exe");
            let candidate = PathBuf::from(with_exe);
            if is_existing_file(&candidate, &mut probe_scratch)? {
                encode_wide_nul_into(candidate.as_os_str(), out)?;
                return Ok(true);
            }
        }
    }
    Ok(false)
}

/// Prepared standard stream handles for `CreateProcessW`: child ends are inheritable, parent ends
/// are non-inheritable (`SetHandleInformation(HANDLE_FLAG_INHERIT, 0)`).
struct PreparedStreams {
    child_in: OwnedHandle,
    child_out: OwnedHandle,
    child_err: OwnedHandle,
    parent_stdout: Option<DeadlinePipe>,
    parent_stderr: Option<DeadlinePipe>,
    inherits_console: bool,
}

fn inherit_or_null(stream: StdStream, writable: bool) -> Result<OwnedHandle, WinError> {
    match console::std_handle(stream)? {
        Some(raw) => duplicate_inheritable(raw),
        None => open_null_device(writable, true),
    }
}

fn prepare_streams(command: &Command, streams: Streams) -> Result<PreparedStreams, LinkError> {
    let map_win = |err: WinError| refuse_command(command, LinkOp::Spawn, i32::from_ne_bytes(err.code().to_ne_bytes()));
    let mut inherits_console = false;

    let child_in = match streams.stdin {
        Input::Null => open_null_device(false, true).map_err(map_win)?,
        Input::Inherit => {
            inherits_console = true;
            inherit_or_null(StdStream::Input, false).map_err(map_win)?
        }
        Input::Fd(_) => return Err(refuse_command(command, LinkOp::Target, 0)),
    };

    let (child_out, parent_stdout) = match streams.stdout {
        Output::Null => (open_null_device(true, true).map_err(map_win)?, None),
        Output::Inherit => {
            inherits_console = true;
            (inherit_or_null(StdStream::Output, true).map_err(map_win)?, None)
        }
        Output::Pipe => {
            let (read_end, write_end) = create_pipe_pair(PIPE_BUF, false, true).map_err(map_win)?;
            (write_end, Some(DeadlinePipe::new(read_end, "a run child's standard output")))
        }
        Output::Fd(_) => return Err(refuse_command(command, LinkOp::Target, 0)),
    };

    let (child_err, parent_stderr) = match streams.stderr {
        Output::Null => (open_null_device(true, true).map_err(map_win)?, None),
        Output::Inherit => {
            inherits_console = true;
            (inherit_or_null(StdStream::Error, true).map_err(map_win)?, None)
        }
        Output::Pipe => {
            let (read_end, write_end) = create_pipe_pair(PIPE_BUF, false, true).map_err(map_win)?;
            (write_end, Some(DeadlinePipe::new(read_end, "a run child's standard error")))
        }
        Output::Fd(_) => return Err(refuse_command(command, LinkOp::Target, 0)),
    };

    Ok(PreparedStreams {
        child_in,
        child_out,
        child_err,
        parent_stdout,
        parent_stderr,
        inherits_console,
    })
}

fn validate_command(command: &Command) -> Result<(), LinkError> {
    if !matches!(command.sandbox, Sandbox::Off) {
        return Err(refuse_command(command, LinkOp::SandboxNotJoined, 0));
    }
    if command.memory.is_some() {
        return Err(refuse_command(command, LinkOp::MemoryNotHeld, 0));
    }
    if !command.stdin.is_empty() {
        return Err(refuse_command(command, LinkOp::InputNotWritten, 0));
    }
    Ok(())
}

/// Starts `command` as a linked Windows child bound to a `JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE`
/// Job Object with explicit standard streams and zero leaked parent handles.
pub fn start_run(command: &Command, link: &RunLink<'_>) -> Result<Started, LinkError> {
    start_with(command, link, None, Launch::Ordinary)
}

enum Launch {
    Ordinary,
    #[cfg(target_arch = "aarch64")]
    ConfinedTest,
}

/// Start with a private duplex channel independent of the three standard streams.
/// The caller cannot supply, override or duplicate our handle token.
#[cfg(target_arch = "aarch64")]
pub fn start_served(command: Command, link: &RunLink<'_>) -> Result<(Started, crate::win_channel::Channel), LinkError> {
    served(command, link, Launch::Ordinary)
}

/// One self-contained test, with no inherited console, PATH search, filesystem grants or
/// AppContainer capabilities. The caller supplies only the test's own environment and a fresh
/// private working directory. Nothing grants the guest permission to write there.
#[cfg(target_arch = "aarch64")]
pub fn start_served_test(
    mut command: Command,
    link: &RunLink<'_>,
) -> Result<(Started, crate::win_channel::Channel), LinkError> {
    use std::path::{Component, Prefix};
    let local = |path: &Path| {
        path.is_absolute() && matches!(path.components().next(),
            Some(Component::Prefix(p)) if matches!(p.kind(), Prefix::Disk(_) | Prefix::VerbatimDisk(_)))
    };
    if !local(&command.program)
        || !local(&command.dir)
        || link.streams != Streams::PIPED
        || command.env.iter().any(|(name, _)| {
            name.to_str().is_none_or(|s| matches!(s.to_uppercase().as_str(), "LOCALAPPDATA" | "TEMP" | "TMP"))
        })
    {
        return Err(refuse_command(&command, LinkOp::Spawn, i32::from_ne_bytes(ERROR_INVALID_PARAMETER.to_ne_bytes())));
    }
    // CreateProcessW requires LOCALAPPDATA in the explicit environment to construct the
    // package-local LOCALAPPDATA, TEMP and TMP. Never copy the parent's environment here.
    command.env.push((OsString::from("LOCALAPPDATA"), OsString::from(command.dir.as_os_str())));
    served(command, link, Launch::ConfinedTest)
}

#[cfg(target_arch = "aarch64")]
fn served(
    mut command: Command,
    link: &RunLink<'_>,
    launch: Launch,
) -> Result<(Started, crate::win_channel::Channel), LinkError> {
    use crate::win_channel::{WINDOWS_CHANNEL_VAR, pair};
    validate_command(&command)?;
    for (name, _) in &command.env {
        if name.to_str().is_none_or(|s| s.to_uppercase() == WINDOWS_CHANNEL_VAR) {
            return Err(refuse_command(&command, LinkOp::Spawn, i32::from_ne_bytes(ERROR_INVALID_PARAMETER.to_ne_bytes())));
        }
    }
    let (parent, ends, token) = pair(PIPE_BUF)
        .map_err(|why| refuse_command(&command, LinkOp::NoPipe, i32::from_ne_bytes(why.code().to_ne_bytes())))?;
    command.env.push((OsString::from(WINDOWS_CHANNEL_VAR), token));
    let started = start_with(&command, link, Some(ends), launch)?;
    Ok((started, parent))
}

/// Windows requires a registered package SID even for a single LPAC launch. Use a fresh
/// 128-bit random name, never join an existing profile, and delete it before guest code runs.
#[cfg(target_arch = "aarch64")]
fn spawn_test(
    spec: SpawnStdio<'_>,
    job: &JobObject,
) -> Result<blaze_sys::windows::SpawnedProcess, WinError> {
    use blaze_sys::windows::{confine::AppContainerSid, security::process_prng, threading::spawn_with_lpac};
    let mut random = [0u8; 32];
    process_prng(&mut random)?;
    let mut units = [0u16; 39];
    for (unit, &byte) in units.iter_mut().zip(b"blaze.") {
        *unit = u16::from(byte);
    }
    for (unit, &byte) in units.iter_mut().skip(6).zip(&random) {
        *unit = u16::from(b'a' + (byte & 15));
    }
    let name = WideCStr::new(&units).ok_or(WinError(ERROR_INVALID_PARAMETER))?;
    let sid = AppContainerSid::create_profile(name, name, name, &[])?;
    let spawned = spawn_with_lpac(spec, &sid, job);
    // Delete even on creation failure. userenv specifies repeating a failed deletion to
    // finish partial cleanup. If that fails, return without resuming: closing our sole job
    // handle kills the suspended process already assigned by JOB_LIST.
    AppContainerSid::delete_profile(name).or_else(|_| AppContainerSid::delete_profile(name))?;
    spawned
}

fn start_with(
    command: &Command,
    link: &RunLink<'_>,
    channel: Option<[OwnedHandle; 2]>,
    launch: Launch,
) -> Result<Started, LinkError> {
    validate_command(command)?;
    // On Windows the Job Object with `KILL_ON_JOB_CLOSE` enforces kernel-level parent-death
    // cleanup for all `ParentDeath` modes.
    let _ = link.parent_death;

    let map_win = |err: WinError| refuse_command(command, LinkOp::Spawn, i32::from_ne_bytes(err.code().to_ne_bytes()));
    let map_io = |err| encoding_error(command, err);

    let frame = Frame::with_reserve(SPAWN_FRAME_BYTES, MemTag::Frames)
        .map_err(|_| map_win(WinError(ERROR_NOT_ENOUGH_MEMORY)))?;
    let erased = Erased::new(&frame);
    let alloc = erased.handle();
    let mut app_wide = wide_buf(alloc);
    let has_app = with alloc = alloc {
        resolve_program_into(&command.program, &command.env, &command.dir, &mut app_wide)
    }.map_err(map_win)?;
    let argv0 = match link.arg0 {
        Some(arg0) => Path::new(arg0),
        None => command.program.as_path(),
    };
    // The environment can exceed the PATH scratch frame's bound.
    let encoded = Frame::new(MemTag::Frames).map_err(|_| map_win(WinError(ERROR_NOT_ENOUGH_MEMORY)))?;
    let (mut cmd_line, env_block) = with alloc = Alloc::of(&encoded) {
        (
            crate::create_process::command_line(argv0, &command.args).map_err(map_io)?,
            crate::create_process::environment(&command.env).map_err(map_io)?,
        )
    };
    let mut dir_wide = wide_buf(alloc);
    let has_dir = !command.dir.as_os_str().is_empty();
    if has_dir {
        with alloc = alloc { encode_wide_nul_into(command.dir.as_os_str(), &mut dir_wide) }.map_err(map_win)?;
    }

    let streams = prepare_streams(command, link.streams)?;

    let limits = match launch {
        Launch::Ordinary => JobLimits {
            kill_on_close: true,
            die_on_unhandled_exception: true,
            active_process_limit: None,
            job_memory_limit: None,
            process_memory_limit: None,
            job_time_limit_100ns: None,
            restrict_ui: false,
        },
        #[cfg(target_arch = "aarch64")]
        Launch::ConfinedTest => JobLimits::confined(1, 1 << 30),
    };
    let job = JobObject::create_with_limits(limits).map_err(map_win)?;

    let mut flags = CREATE_SUSPENDED;
    if link.own_group {
        flags |= CREATE_NEW_PROCESS_GROUP;
    }
    if !streams.inherits_console {
        flags |= CREATE_NO_WINDOW;
    }

    let std_handles: [Handle; 3] = [
        streams.child_in.handle(),
        streams.child_out.handle(),
        streams.child_err.handle(),
    ];
    let application = if has_app {
        Some(
            WideCStr::new(app_wide.as_slice())
                .ok_or_else(|| map_win(WinError(ERROR_INVALID_PARAMETER)))?,
        )
    } else {
        None
    };
    let current_dir = if has_dir {
        Some(
            WideCStr::new(dir_wide.as_slice())
                .ok_or_else(|| map_win(WinError(ERROR_INVALID_PARAMETER)))?,
        )
    } else {
        None
    };

    let all_handles;
    let inherit_handles = if let Some([read, write]) = &channel {
        all_handles = [std_handles[0], std_handles[1], std_handles[2], read.handle(), write.handle()];
        all_handles.as_slice()
    } else {
        std_handles.as_slice()
    };
    let spec = SpawnStdio {
        application,
        command_line: cmd_line.as_mut_slice(),
        environment: Some(env_block.as_slice()),
        current_dir,
        flags,
        std_handles: Some(std_handles),
        inherit_handles,
    };
    let spawned = match launch {
        Launch::Ordinary => spawn_with_stdio(spec),
        #[cfg(target_arch = "aarch64")]
        Launch::ConfinedTest => spawn_test(spec, &job),
    }.map_err(map_win)?;

    // Close our child-end copies before resuming the process, including
    // on all the job assignment and thread resumption failure paths.
    drop(channel);
    // Drop the parent's copies of child stdio handles immediately so the child holds the sole
    // write ends of stdout/stderr pipes.
    drop(streams.child_in);
    drop(streams.child_out);
    drop(streams.child_err);

    if matches!(launch, Launch::Ordinary)
        && let Err(err) = job.assign_process(spawned.process.handle())
    {
        if let Err(term_err) = terminate_process(spawned.process.handle(), KILL_EXIT_CODE) {
            let _ = term_err;
        }
        return Err(map_win(err));
    }
    if let Err(err) = resume_thread(spawned.thread.handle()) {
        if let Err(term_err) = job.terminate(KILL_EXIT_CODE) {
            let _ = term_err;
        }
        return Err(map_win(err));
    }
    drop(spawned.thread);

    let child = LinkedChild {
        pid: spawned.pid,
        program: PathBuf::from(command.program.as_os_str()),
        own_group: link.own_group,
        process: spawned.process,
        job,
        reaped: false,
    };
    Ok(Started {
        child,
        stdout: streams.parent_stdout,
        stderr: streams.parent_stderr,
    })
}

/// Starts `command` detached (`DETACHED_PROCESS | CREATE_NEW_PROCESS_GROUP | CREATE_NO_WINDOW`)
/// with `NUL` stdio and no Job Object so the child outlives the parent.
pub fn start_detached(command: &Command) -> Result<u32, LinkError> {
    validate_command(command)?;
    let map_win = |err: WinError| refuse_command(command, LinkOp::Spawn, i32::from_ne_bytes(err.code().to_ne_bytes()));
    let map_io = |err| encoding_error(command, err);

    let frame = Frame::with_reserve(SPAWN_FRAME_BYTES, MemTag::Frames)
        .map_err(|_| map_win(WinError(ERROR_NOT_ENOUGH_MEMORY)))?;
    let erased = Erased::new(&frame);
    let alloc = erased.handle();
    let mut app_wide = wide_buf(alloc);
    let has_app = with alloc = alloc {
        resolve_program_into(&command.program, &command.env, &command.dir, &mut app_wide)
    }.map_err(map_win)?;
    let encoded = Frame::new(MemTag::Frames).map_err(|_| map_win(WinError(ERROR_NOT_ENOUGH_MEMORY)))?;
    let (mut cmd_line, env_block) = with alloc = Alloc::of(&encoded) {
        (
            crate::create_process::command_line(&command.program, &command.args).map_err(map_io)?,
            crate::create_process::environment(&command.env).map_err(map_io)?,
        )
    };
    let mut dir_wide = wide_buf(alloc);
    let has_dir = !command.dir.as_os_str().is_empty();
    if has_dir {
        with alloc = alloc { encode_wide_nul_into(command.dir.as_os_str(), &mut dir_wide) }.map_err(map_win)?;
    }

    let null_in = open_null_device(false, true).map_err(map_win)?;
    let null_out = open_null_device(true, true).map_err(map_win)?;
    let null_err = open_null_device(true, true).map_err(map_win)?;
    let std_handles: [Handle; 3] = [null_in.handle(), null_out.handle(), null_err.handle()];

    let application = if has_app {
        Some(
            WideCStr::new(app_wide.as_slice())
                .ok_or_else(|| map_win(WinError(ERROR_INVALID_PARAMETER)))?,
        )
    } else {
        None
    };
    let current_dir = if has_dir {
        Some(
            WideCStr::new(dir_wide.as_slice())
                .ok_or_else(|| map_win(WinError(ERROR_INVALID_PARAMETER)))?,
        )
    } else {
        None
    };

    let spawned = spawn_with_stdio(SpawnStdio {
        application,
        command_line: cmd_line.as_mut_slice(),
        environment: Some(env_block.as_slice()),
        current_dir,
        flags: DETACHED_PROCESS | CREATE_NEW_PROCESS_GROUP | CREATE_NO_WINDOW,
        std_handles: Some(std_handles),
        inherit_handles: &std_handles,
    })
    .map_err(map_win)?;

    let pid = spawned.pid;
    drop(spawned);
    Ok(pid)
}

fn wait_os(error: &wait::WaitError) -> i32 {
    error.io_error().and_then(io::Error::raw_os_error).unwrap_or(0)
}

#[cfg(test)]
mod tests {
    use super::{
        Clock as _, Command, Deadline, DeadlinePipe, DropWith, Duration, Exit, Input, LinearGuard,
        OsString, Output, ParentDeath, PathBuf, Read, RunLink, Sandbox, Streams, Waited, cap,
        start_detached, start_run, wait,
    };
    use crate::wait::Monotonic;

    fn cmd(args: &[&str]) -> Command {
        Command {
            program: PathBuf::from("cmd.exe"),
            args: args.iter().map(OsString::from).collect(),
            env: Default::default(),
            dir: PathBuf::from("."),
            stdin: Default::default(),
            sandbox: Sandbox::Off,
            memory: None,
        }
    }

    fn drain_pipe(
        pipe: &DeadlinePipe,
        bound: Deadline,
        clock: &Monotonic,
    ) -> LinearGuard<cap::Vec<u8>, impl FnOnce(cap::Vec<u8>)> {
        let alloc = blaze_own::testing::heap().alloc();
        let mut out = LinearGuard::new(cap::Vec::<u8>::new(), move |v| v.drop_with(alloc));
        let mut buf = [0u8; 256];
        loop {
            match crate::ok(pipe.read_some(&mut buf, bound, clock)) {
                Read::Bytes(n) => with alloc = alloc { out.extend_from_slice(&buf[..n]) },
                Read::Closed => break,
                Read::Deadline => panic!("pipe read hit deadline before closing"),
            }
        }
        out
    }

    #[test]
    fn windows_linked_spawn_reads_stdout_stderr_and_exit_codes() {
        let clock = Monotonic::new();
        let bound = Deadline::after(clock.now(), Duration::from_secs(20));

        // 1. stdout capture + exit 0
        let link = RunLink {
            own_group: true,
            streams: Streams::PIPED,
            arg0: None,
            parent_death: ParentDeath::Kernel,
        };
        let started = crate::ok(start_run(&cmd(&["/C", "echo", "hello"]), &link));
        let stdout = crate::some(started.stdout);
        let bytes = drain_pipe(&stdout, bound, &clock);
        let Waited::Ended(exit) = crate::ok(started.child.wait_until_on(bound, &clock)) else {
            panic!("cmd.exe still running");
        };
        assert_eq!(exit, Exit::Exited(0));
        let text = crate::ok(core::str::from_utf8(bytes.as_slice()));
        assert!(text.trim() == "hello", "expected 'hello', got {text:?}");

        // 2. stderr capture + exit 0
        let started =
            crate::ok(start_run(&cmd(&["/C", "echo errline 1>&2"]), &link));
        let stderr = crate::some(started.stderr);
        let err_bytes = drain_pipe(&stderr, bound, &clock);
        let Waited::Ended(exit) = crate::ok(started.child.wait_until_on(bound, &clock)) else {
            panic!("cmd.exe still running");
        };
        assert_eq!(exit, Exit::Exited(0));
        let err_text = crate::ok(core::str::from_utf8(err_bytes.as_slice()));
        assert!(err_text.trim() == "errline", "expected 'errline', got {err_text:?}");

        // 3. non-zero exit code 7
        let started = crate::ok(start_run(&cmd(&["/C", "exit", "/B", "7"]), &link));
        let Waited::Ended(exit) = crate::ok(started.child.wait_until_on(bound, &clock)) else {
            panic!("cmd.exe still running");
        };
        assert_eq!(exit, Exit::Exited(7));

        // A signaled process may have returned the numeric value of STILL_ACTIVE.
        let started = crate::ok(start_run(&cmd(&["/C", "exit", "/B", "259"]), &link));
        let Waited::Ended(exit) = crate::ok(started.child.wait_until_on(bound, &clock)) else {
            panic!("cmd.exe still running");
        };
        assert_eq!(exit, Exit::Exited(259));
    }

    #[test]
    fn windows_linked_wait_preserves_the_full_exit_code() {
        let clock = Monotonic::new();
        let link = RunLink {
            own_group: false,
            streams: Streams { stdin: Input::Null, stdout: Output::Null, stderr: Output::Null },
            arg0: None,
            parent_death: ParentDeath::Kernel,
        };
        let system = PathBuf::from(std::env::var_os("SystemRoot").expect("Windows system root"));
        for (text, expected) in [("0", 0), ("256", 256), ("259", 259)] {
            let mut command = cmd(&["/D", "/C", "exit", "/B", text]);
            command.program = system.join("System32").join("cmd.exe");
            let child = start_run(&command, &link).expect("cmd.exe starts").child;
            let bound = Deadline::after(clock.now(), Duration::from_secs(10));
            let Waited::Ended(exit) = child.wait_until_on(bound, &clock).expect("wait") else {
                panic!("cmd.exe still running");
            };
            assert_eq!(exit, Exit::Exited(expected));
        }
    }

    #[test]
    fn windows_linked_terminate_keeps_a_completed_259() {
        let mut command = cmd(&["/D", "/C", "exit", "/B", "259"]);
        command.program = PathBuf::from(std::env::var_os("SystemRoot").expect("Windows system root"))
            .join("System32").join("cmd.exe");
        for own_group in [false, true] {
            let link = RunLink {
                own_group,
                streams: Streams { stdin: Input::Null, stdout: Output::Null, stderr: Output::Null },
                arg0: None,
                parent_death: ParentDeath::Kernel,
            };
            let child = start_run(&command, &link).expect("cmd.exe starts").child;
            assert!(matches!(wait_for_single_object(child.process.handle(), 10_000), Ok(Wait::Signaled)));
            child.terminate().expect("already ended");
            let exit = if own_group { child.kill_group() } else { child.kill_now() };
            assert_eq!(exit.expect("already ended"), Exit::Exited(259));
        }
    }

    #[test]
    fn windows_kill_on_job_close_terminates_dropped_child() {
        let clock = Monotonic::new();
        let link = RunLink {
            own_group: true,
            streams: Streams { stdin: Input::Null, stdout: Output::Null, stderr: Output::Null },
            arg0: None,
            parent_death: ParentDeath::Kernel,
        };
        // Pure `cmd.exe` built-in loop (zero external exe / `PATH` / Winsock dependencies); stays
        // alive until `drop(child)` tears down the `KILL_ON_JOB_CLOSE` Job Object.
        let started = crate::ok(start_run(&cmd(&["/C", "for", "/L", "%i", "in", "(1,0,2)", "do", "@rem"]), &link));
        let pid = started.child.pid();
        let soon = Deadline::after(clock.now(), Duration::from_millis(50));
        let child = match crate::ok(started.child.wait_until_on(soon, &clock)) {
            Waited::Running(child) => child,
            Waited::Ended(exit) => {
                panic!("expected long-running child to still be alive after 50ms, ended with {exit:?}");
            }
        };
        assert_eq!(
            blaze_sys::windows::threading::is_process_alive(pid),
            Ok(true),
            "child pid {pid} should be alive before drop"
        );

        // Dropping `LinkedChild` closes the `KILL_ON_JOB_CLOSE` Job Object and terminates it.
        drop(child);

        let limit = Deadline::after(clock.now(), Duration::from_secs(5));
        let mut dead = false;
        while !limit.passed(clock.now()) {
            if blaze_sys::windows::threading::is_process_alive(pid) == Ok(false) {
                dead = true;
                break;
            }
            if let Err(err) = wait::sleep_until(
                "poll dropped child exit",
                Deadline::after(clock.now(), Duration::from_millis(20)),
                &clock,
            ) {
                let _ = err;
            }
        }
        assert!(dead, "child pid {pid} was not terminated by KILL_ON_JOB_CLOSE after drop");
    }

    #[test]
    fn windows_start_detached_returns_valid_pid() {
        let pid = crate::ok(start_detached(&cmd(&["/C", "exit", "/B", "0"])));
        assert!(pid > 0, "expected positive Windows PID, got {pid}");
    }
}
