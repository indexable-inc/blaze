//! Starting the process of an [`crate::Effect::Spawn`] on Windows and making its [`Exit`].
//!
//! Each process is made suspended in a job object of its own, which kills whatever is left of
//! it when the job closes and, where a limit is asked for, holds its memory (the commit of the
//! whole job, `JOB_OBJECT_LIMIT_JOB_MEMORY`: Windows' hard backstop). Then it runs. Its pipes
//! are named pipes whose ends of the driver's are overlapped, read and written through the
//! port; the child inherits its three ends and nothing else (`PROC_THREAD_ATTRIBUTE_HANDLE_LIST`).
//!
//! Its end is heard from a wait of the thread pool's on the process, which posts to the port:
//! the job's messages are, as Windows documents them, not sure to arrive, so they say only
//! that the job went past its memory, which kills it.
//!
//! The process is made suspended and runs only once the driver follows it ([`follow`], then
//! [`resume`]): its job's messages and its end come to the port with its spawn's handle, which
//! names it only once it is in the driver's slab.
//!
//! A run handed to the warm launcher ([`super::warm`]) has its job and pipes made here as a
//! started one's are, and no process of the driver's.

use std::{
    ffi::{OsString, c_void},
    io,
    os::windows::io::OwnedHandle,
    path::{Path, PathBuf},
    sync::{
        Arc,
        atomic::{AtomicU64, Ordering},
    },
};

use blaze_own::LenIdx as _;
use blaze_sys::windows::{
    Bool, Handle,
    foundation::{GENERIC_READ, GENERIC_WRITE, STATUS_COMMITMENT_LIMIT},
    fs::{
        CreateFileW, FILE_FLAG_FIRST_PIPE_INSTANCE, FILE_FLAG_OVERLAPPED, FILE_SHARE_READ,
        FILE_SHARE_WRITE, FILE_WRITE_ATTRIBUTES, OPEN_EXISTING, PIPE_ACCESS_INBOUND,
        PIPE_ACCESS_OUTBOUND,
    },
    io::{
        CreateNamedPipeW, PIPE_READMODE_BYTE, PIPE_REJECT_REMOTE_CLIENTS, PIPE_TYPE_BYTE,
        PIPE_WAIT,
    },
    security::SECURITY_ATTRIBUTES,
    threading::{
        AssignProcessToJobObject, CREATE_NO_WINDOW, CREATE_SUSPENDED, CREATE_UNICODE_ENVIRONMENT,
        CreateJobObjectW, CreateProcessW, DeleteProcThreadAttributeList,
        EXTENDED_STARTUPINFO_PRESENT, GetExitCodeProcess, INFINITE,
        InitializeProcThreadAttributeList, JOB_OBJECT_LIMIT_ACTIVE_PROCESS,
        JOB_OBJECT_LIMIT_DIE_ON_UNHANDLED_EXCEPTION, JOB_OBJECT_LIMIT_JOB_MEMORY,
        JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE, JOBOBJECT_ASSOCIATE_COMPLETION_PORT,
        JOBOBJECT_EXTENDED_LIMIT_INFORMATION, JobObjectAssociateCompletionPortInformation,
        JobObjectExtendedLimitInformation, LPPROC_THREAD_ATTRIBUTE_LIST,
        PROC_THREAD_ATTRIBUTE_HANDLE_LIST, PROCESS_CREATION_FLAGS, PROCESS_INFORMATION,
        QueryInformationJobObject, RegisterWaitForSingleObject, ResumeThread,
        STARTF_USESTDHANDLES, STARTUPINFOEXW, STARTUPINFOW, SetInformationJobObject,
        TerminateJobObject, TerminateProcess, UnregisterWaitEx, UpdateProcThreadAttribute,
        WT_EXECUTEONLYONCE,
    },
};

use super::{
    rundirs::RunDirs,
    sys::{self, KEY_JOB, Port, WideName, handle_of},
};
use crate::{Command, Confine, Exit, Sandbox};

/// What a pipe holds before its writer waits.
const PIPE: u32 = 64 << 10;

/// The exit code of a process [`crate::Effect::Kill`] ended (`TerminateJobObject`): Windows
/// has no signals, so a kill is told by its code, the one `taskkill /f` gives.
pub(super) const KILLED: u32 = 1;
/// The exit code of a process killed for going past its memory: the status Windows refuses
/// the commit with.
pub(super) const OUT_OF_MEMORY: u32 = u32::from_ne_bytes(STATUS_COMMITMENT_LIMIT.to_ne_bytes());

static RUNS: AtomicU64 = AtomicU64::new(0);

/// The serial of a spawn, which its pipes' and run directory's names carry.
pub(super) fn serial() -> u64 {
    RUNS.fetch_add(1, Ordering::Relaxed)
}

/// A process made, suspended until [`resume`], its pipes the driver's.
pub(super) struct Started {
    pub(super) process: OwnedHandle,
    /// Its first thread, suspended.
    pub(super) thread: OwnedHandle,
    pub(super) job: OwnedHandle,
    /// Where its input goes, of a command with input: closing it is the end of the input.
    pub(super) stdin: Option<OwnedHandle>,
    pub(super) stdout: OwnedHandle,
    pub(super) stderr: OwnedHandle,
    pub(super) finish: Finish,
}

/// What is needed to say how the process ended, once it has.
pub(super) struct Finish {
    pub(super) command: Box<Command>,
    // dyn: the caller's sandbox maker, asked once per sandboxed process.
    pub(super) confine: Option<Arc<dyn Confine>>,
    /// The run directory of a sandboxed process ([`RunDirs`]): the driver removes it once the
    /// process has ended and its sandbox has been asked what it read.
    pub(super) scratch: Option<PathBuf>,
}

/// `command` made in its sandbox, made by `confine`, unless the sandbox is off; in a job of its
/// own, suspended until the driver follows it.
// dyn: as above.
pub(super) fn start(
    dirs: &mut RunDirs,
    command: Box<Command>,
    confine: Option<&Arc<dyn Confine>>,
) -> io::Result<Started> {
    let n = serial();
    let (confined, scratch, confine) = match &command.sandbox {
        Sandbox::Off => (None, None, None),
        Sandbox::On { .. } => {
            let Some(confine) = confine else {
                return Err(io::Error::new(
                    io::ErrorKind::Unsupported,
                    // alloc: an error path.
                    format!(
                        "{}: a sandbox is asked for and this driver was given nothing to make \
                         one (no Confine); nothing runs outside one",
                        command.program.display()
                    ),
                ));
            };
            let scratch = dirs.make(n)?;
            match confine.confine(&command, &scratch) {
                // clone: one reference count, the sandbox's to ask what the process read.
                Ok(confined) => (Some(confined), Some(scratch), Some(confine.clone())),
                Err(why) => {
                    dirs.remove(scratch);
                    // alloc: an error path.
                    return Err(io::Error::other(format!(
                        "{}: no sandbox can be made here: {why}",
                        command.program.display()
                    )));
                }
            }
        }
    };
    let launch = match &confined {
        Some(confined) => Launch {
            program: &confined.program,
            args: confined.args.as_slice(),
            env: confined.env.as_slice(),
            dir: &confined.dir,
        },
        None => Launch {
            program: &command.program,
            args: &command.args,
            env: &command.env,
            dir: &command.dir,
        },
    };
    let made = run(&launch, &command, n);
    let started = match made {
        Ok(started) => started,
        Err(error) => {
            if let Some(scratch) = scratch {
                dirs.remove(scratch);
            }
            // alloc: an error path.
            return Err(io::Error::new(
                error.kind(),
                format!("starting {}: {error}", launch.program.display()),
            ));
        }
    };
    let (process, thread, job, stdin, stdout, stderr) = started;
    Ok(Started {
        process,
        thread,
        job,
        stdin,
        stdout,
        stderr,
        finish: Finish { command, confine, scratch },
    })
}

/// What a process is started as: its command's own, what its sandbox made of it, or the warm
/// launcher.
pub(super) struct Launch<'a> {
    pub(super) program: &'a Path,
    pub(super) args: &'a [OsString],
    pub(super) env: &'a [(OsString, OsString)],
    pub(super) dir: &'a Path,
}

type Handles =
    (OwnedHandle, OwnedHandle, OwnedHandle, Option<OwnedHandle>, OwnedHandle, OwnedHandle);

/// A run's standard handles, as a started process and a handed run have them: the driver's ends
/// (overlapped, kept from children) and the child's (inheritable), its input's the null device
/// where it is given none.
pub(super) struct Standard {
    pub(super) stdin: Option<OwnedHandle>,
    pub(super) stdout: OwnedHandle,
    pub(super) stderr: OwnedHandle,
    /// The child's input, output and error.
    pub(super) theirs: [OwnedHandle; 3],
}

pub(super) fn standard(command: &Command, n: u64) -> io::Result<Standard> {
    let (stdout, child_stdout) = pipe(true, n, "out")?;
    let (stderr, child_stderr) = pipe(true, n, "err")?;
    let (stdin, child_stdin) = match command.stdin.is_empty() {
        true => (None, nothing()?),
        false => {
            let (ours, theirs) = pipe(false, n, "in")?;
            (Some(ours), theirs)
        }
    };
    Ok(Standard { stdin, stdout, stderr, theirs: [child_stdin, child_stdout, child_stderr] })
}

fn run(launch: &Launch<'_>, command: &Command, n: u64) -> io::Result<Handles> {
    let job = job(command.memory)?;
    let Standard { stdin, stdout, stderr, theirs } = standard(command, n)?;
    let inherited = {
        let [input, output, error] = &theirs;
        [handle_of(input), handle_of(output), handle_of(error)]
    };
    let flags = CREATE_UNICODE_ENVIRONMENT
        | EXTENDED_STARTUPINFO_PRESENT
        | CREATE_SUSPENDED
        | CREATE_NO_WINDOW;
    let (process, thread) = create(launch, inherited, &inherited, flags)?;
    // SAFETY: the job and the process just made, which has not run.
    if let Err(error) = sys::check(unsafe {
        AssignProcessToJobObject(handle_of(&job), handle_of(&process))
    }) {
        // SAFETY: the process just made.
        unsafe { TerminateProcess(handle_of(&process), KILLED) };
        // alloc: an error path.
        return Err(io::Error::new(error.kind(), format!("into its job: {error}")));
    }
    // Its ends are its own now: the pipes end when it and what it starts close them.
    drop(theirs);
    Ok((process, thread, job, stdin, stdout, stderr))
}

/// The process `launch` says, made with `flags`: its standard handles `standard` (null for
/// none), inheriting `inherited` and nothing else (each inheritable, and open until the call
/// returns). Its process and first thread.
pub(super) fn create(
    launch: &Launch<'_>,
    standard: [Handle; 3],
    inherited: &[Handle],
    flags: PROCESS_CREATION_FLAGS,
) -> io::Result<(OwnedHandle, OwnedHandle)> {
    // alloc: what the process is started with, made once as it starts.
    let program = sys::wide(launch.program.as_os_str())?;
    let encoded = blaze_mem::Frame::new(blaze_mem::Tag::Frames).map_err(io::Error::other)?;
    let (mut line, env) = with alloc = blaze_own::Alloc::of(&encoded) {
        (
            crate::create_process::command_line(launch.program, launch.args)?,
            crate::create_process::environment(launch.env)?,
        )
    };
    let dir = sys::wide(launch.dir.as_os_str())?;
    let mut attributes = Attributes::new(inherited)?;
    // SAFETY: all zeros is a valid `STARTUPINFOEXW` before its fields are set.
    let mut startup: STARTUPINFOEXW = unsafe { core::mem::zeroed() };
    startup.StartupInfo.cb = u32::try_from(size_of::<STARTUPINFOEXW>()).map_err(io::Error::other)?;
    startup.StartupInfo.dwFlags = STARTF_USESTDHANDLES;
    let [input, output, error] = standard;
    startup.StartupInfo.hStdInput = input;
    startup.StartupInfo.hStdOutput = output;
    startup.StartupInfo.hStdError = error;
    startup.lpAttributeList = attributes.list();
    // SAFETY: all zeros is a valid `PROCESS_INFORMATION` for the call to fill.
    let mut info: PROCESS_INFORMATION = unsafe { core::mem::zeroed() };
    // SAFETY: NUL-terminated strings, a writable command line, a Unicode environment block
    // ending in two NULs, and the attribute list and the handles it names, all of which
    // outlive the call (the handles are the caller's, open until it returns).
    sys::check(unsafe {
        CreateProcessW(
            program.as_ptr(),
            line.as_mut_ptr(),
            core::ptr::null(),
            core::ptr::null(),
            Bool::TRUE,
            flags,
            env.as_ptr().cast(),
            dir.as_ptr(),
            (&raw const startup).cast::<STARTUPINFOW>(),
            &mut info,
        )
    })?;
    drop(attributes);
    let process = sys::owned(info.hProcess)?;
    let thread = sys::owned(info.hThread)?;
    Ok((process, thread))
}

/// The process of `thread`, made suspended in `job`, run; or, refused, its job ended.
pub(super) fn resume(thread: OwnedHandle, job: &OwnedHandle) -> io::Result<()> {
    // SAFETY: the process's thread, suspended once at its making.
    if unsafe { ResumeThread(handle_of(&thread)) } == u32::MAX {
        let error = io::Error::last_os_error();
        terminate(job, KILLED);
        return Err(error);
    }
    Ok(())
}

/// The job's messages posted to `port` with `key` (at least [`KEY_JOB`]).
pub(super) fn follow(job: &OwnedHandle, port: &Port, key: u64) -> io::Result<()> {
    let key = usize::try_from(key).map_err(io::Error::other)?;
    debug_assert!(key >= KEY_JOB);
    let associate = JOBOBJECT_ASSOCIATE_COMPLETION_PORT {
        CompletionKey: core::ptr::without_provenance_mut(key),
        CompletionPort: port.raw(),
    };
    // SAFETY: an open job, and information of the class named, of its size; the key is a
    // number, handed back with each message.
    sys::check(unsafe {
        SetInformationJobObject(
            handle_of(job),
            JobObjectAssociateCompletionPortInformation,
            (&raw const associate).cast(),
            u32::try_from(size_of::<JOBOBJECT_ASSOCIATE_COMPLETION_PORT>()).map_err(io::Error::other)?,
        )
    })
}

/// A job that kills what is left in it when it closes and holds the memory of everything in
/// it to `memory`.
pub(super) fn job(memory: Option<u64>) -> io::Result<OwnedHandle> {
    // SAFETY: no security attributes or name.
    let job = sys::owned(unsafe { CreateJobObjectW(core::ptr::null(), core::ptr::null()) })?;
    // SAFETY: all zeros is a valid limit of nothing.
    let mut limits: JOBOBJECT_EXTENDED_LIMIT_INFORMATION = unsafe { core::mem::zeroed() };
    limits.BasicLimitInformation.LimitFlags =
        JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE | JOB_OBJECT_LIMIT_DIE_ON_UNHANDLED_EXCEPTION;
    if let Some(bytes) = memory {
        limits.BasicLimitInformation.LimitFlags |= JOB_OBJECT_LIMIT_JOB_MEMORY;
        limits.JobMemoryLimit = usize::try_from(bytes).unwrap_or(usize::MAX);
    }
    // SAFETY: the job, and information of the class named, of its size.
    sys::check(unsafe {
        SetInformationJobObject(
            handle_of(&job),
            JobObjectExtendedLimitInformation,
            (&raw const limits).cast(),
            u32::try_from(size_of::<JOBOBJECT_EXTENDED_LIMIT_INFORMATION>()).map_err(io::Error::other)?,
        )
    })?;
    Ok(job)
}

/// The job, and with it everything in it, ended with `code`.
pub(super) fn terminate(job: &OwnedHandle, code: u32) {
    // SAFETY: an open job.
    unsafe { TerminateJobObject(handle_of(job), code) };
}

/// No process may join `job` from here (`JOB_OBJECT_LIMIT_ACTIVE_PROCESS` of 0), its other
/// limits and its memory kept: so a run handed to the warm launcher and killed before its
/// program started can't start it after.
pub(super) fn seal(job: &OwnedHandle) -> io::Result<()> {
    let mut limits = job_limits(job)?;
    limits.BasicLimitInformation.LimitFlags |= JOB_OBJECT_LIMIT_ACTIVE_PROCESS;
    limits.BasicLimitInformation.ActiveProcessLimit = 0;
    // SAFETY: the job, and information of the class named, of its size.
    sys::check(unsafe {
        SetInformationJobObject(
            handle_of(job),
            JobObjectExtendedLimitInformation,
            (&raw const limits).cast(),
            u32::try_from(size_of::<JOBOBJECT_EXTENDED_LIMIT_INFORMATION>()).map_err(io::Error::other)?,
        )
    })
}

/// The code `process`, which has ended, ended with.
pub(super) fn code(process: &OwnedHandle) -> io::Result<i32> {
    let mut code = 0u32;
    // SAFETY: an open process and a code to write.
    sys::check(unsafe { GetExitCodeProcess(handle_of(process), &mut code) })?;
    Ok(i32::from_ne_bytes(code.to_ne_bytes()))
}

static PIPES: AtomicU64 = AtomicU64::new(0);

/// A pipe: the driver's end (overlapped, kept from children) and the child's (inheritable).
/// `inbound` is a pipe the child writes. Its name is made on the stack.
pub(super) fn pipe(inbound: bool, n: u64, which: &str) -> io::Result<(OwnedHandle, OwnedHandle)> {
    let mut wide = WideName::<128>::new();
    wide.text(r"\\.\pipe\blaze-")
        .number(u64::from(std::process::id()))
        .text("-")
        .number(n)
        .text("-")
        .text(which)
        .text("-")
        .number(PIPES.fetch_add(1, Ordering::Relaxed));
    wide.validate()?;
    let access = match inbound {
        true => PIPE_ACCESS_INBOUND,
        false => PIPE_ACCESS_OUTBOUND,
    };
    // SAFETY: a NUL-terminated name; no security attributes, so it is not inherited.
    let ours = unsafe {
        CreateNamedPipeW(
            wide.as_ptr(),
            access | FILE_FLAG_OVERLAPPED | FILE_FLAG_FIRST_PIPE_INSTANCE,
            PIPE_TYPE_BYTE | PIPE_READMODE_BYTE | PIPE_WAIT | PIPE_REJECT_REMOTE_CLIENTS,
            1,
            PIPE,
            PIPE,
            0,
            core::ptr::null(),
        )
    };
    let ours = sys::owned(ours)?;
    let inherit = SECURITY_ATTRIBUTES {
        nLength: u32::try_from(size_of::<SECURITY_ATTRIBUTES>()).map_err(io::Error::other)?,
        lpSecurityDescriptor: core::ptr::null_mut(),
        bInheritHandle: Bool::TRUE,
    };
    // The child's reading end may set its own pipe's state, as a console program does.
    let rights = match inbound {
        true => GENERIC_WRITE,
        false => GENERIC_READ | FILE_WRITE_ATTRIBUTES,
    };
    // SAFETY: the name just made and attributes that outlive the call.
    let theirs = unsafe {
        CreateFileW(wide.as_ptr(), rights, 0, &inherit, OPEN_EXISTING, 0, Handle::NULL)
    };
    Ok((ours, sys::owned(theirs)?))
}

/// The child's input where it is given none: the null device, as on Unix.
fn nothing() -> io::Result<OwnedHandle> {
    let nul = (*b"NUL\0").map(u16::from);
    let inherit = SECURITY_ATTRIBUTES {
        nLength: u32::try_from(size_of::<SECURITY_ATTRIBUTES>()).map_err(io::Error::other)?,
        lpSecurityDescriptor: core::ptr::null_mut(),
        bInheritHandle: Bool::TRUE,
    };
    // SAFETY: a NUL-terminated name and attributes that outlive the call.
    let handle = unsafe {
        CreateFileW(
            nul.as_ptr(),
            GENERIC_READ,
            FILE_SHARE_READ | FILE_SHARE_WRITE,
            &inherit,
            OPEN_EXISTING,
            0,
            Handle::NULL,
        )
    };
    sys::owned(handle)
}

/// A list of one attribute: the handles the child inherits, which outlive it.
struct Attributes {
    memory: Vec<usize>,
}

impl Attributes {
    fn new(handles: &[Handle]) -> io::Result<Attributes> {
        let mut size = 0;
        // SAFETY: a query of the size, writing nothing but `size`; it fails, as it must.
        unsafe { InitializeProcThreadAttributeList(core::ptr::null_mut(), 1, 0, &mut size) };
        if size == 0 {
            return Err(io::Error::last_os_error());
        }
        // alloc: per process, made once as it starts (CreateProcessW costs a thousand times more).
        let words = crate::chunks_for(size, size_of::<usize>());
        let mut memory = Vec::new();
        memory.try_reserve_exact(words).map_err(io::Error::other)?;
        memory.resize(words, 0usize);
        let list: LPPROC_THREAD_ATTRIBUTE_LIST = memory.as_mut_ptr().cast();
        // SAFETY: memory of the size asked for, aligned for the pointers it holds.
        sys::check(unsafe { InitializeProcThreadAttributeList(list, 1, 0, &mut size) })?;
        let mut attributes = Attributes { memory };
        // SAFETY: the list just made; the handles live in the caller's array for as long as
        // the list is used.
        sys::check(unsafe {
            UpdateProcThreadAttribute(
                attributes.list(),
                0,
                PROC_THREAD_ATTRIBUTE_HANDLE_LIST.to_usize(),
                handles.as_ptr().cast(),
                size_of_val(handles),
                core::ptr::null_mut(),
                core::ptr::null(),
            )
        })?;
        Ok(attributes)
    }

    fn list(&mut self) -> LPPROC_THREAD_ATTRIBUTE_LIST {
        self.memory.as_mut_ptr().cast()
    }
}
impl Drop for Attributes {
    fn drop(&mut self) {
        // SAFETY: the list `new` made.
        unsafe { DeleteProcThreadAttributeList(self.list()) };
    }
}

/// Own both handles independently of the driver's slab. A failed unregister can
/// leave the thread pool using the process handle or posting to the port.
struct Posted {
    process: OwnedHandle,
    port: Arc<Port>,
    key: usize,
    id: usize,
}

/// The process wait and the callback's immutable context.
pub(super) struct Waiting {
    wait: Handle,
    posted: Arc<Posted>,
}

/// # Safety
/// `context` points to a live [`Posted`] until this callback returns.
unsafe extern "system" fn ended(context: *mut c_void, _timed_out: bool) {
    // SAFETY: Waiting keeps this Arc allocation alive and immutable through unregister.
    let posted = unsafe { &*context.cast::<Posted>() };
    _ = posted.port.post(posted.key, 0, posted.id);
}

impl Waiting {
    pub(super) fn new(
        process: &OwnedHandle,
        port: &Arc<Port>,
        key: usize,
        id: u64,
    ) -> io::Result<Waiting> {
        // alloc: one stable callback context per started process, none per handed run.
        let posted = Arc::new(Posted {
            process: process.try_clone()?,
            port: Arc::clone(port),
            key,
            id: usize::try_from(id).map_err(io::Error::other)?,
        });
        let mut wait = Handle::NULL;
        // SAFETY: the Arc owns the open process and the callback context. On success
        // Waiting takes that Arc even if the callback has already started.
        let ok = unsafe {
            RegisterWaitForSingleObject(
                &mut wait,
                handle_of(&posted.process),
                Some(ended),
                Arc::as_ptr(&posted).cast(),
                INFINITE,
                WT_EXECUTEONLYONCE,
            )
        };
        match ok.is_true() {
            false => Err(io::Error::last_os_error()),
            true => Ok(Waiting { wait, posted }),
        }
    }
}

impl Drop for Waiting {
    fn drop(&mut self) {
        // SAFETY: this is the registered wait. INVALID_HANDLE_VALUE requests synchronous
        // teardown, so success proves the callback can no longer access the context.
        if !unsafe { UnregisterWaitEx(self.wait, Handle::INVALID) }.is_true() {
            // Failure gives no such guarantee. Retain the context and both handles
            // permanently, even if the driver drops or reuses this spawn's slab slot.
            core::mem::forget(Arc::clone(&self.posted));
        }
    }
}

impl Finish {
    pub(super) fn program(&self) -> &Path {
        &self.command.program
    }

    /// How the run ended: `code` (its process's, or its warm launcher's answer), the most
    /// memory its job held, what its sandbox says it read. The caller removes its run
    /// directory after.
    pub(super) fn exited(
        &self,
        code: io::Result<i32>,
        job: &OwnedHandle,
        stdout: Vec<u8>,
        stderr: Vec<u8>,
    ) -> io::Result<Exit> {
        let code = code?;
        let peak_memory = peak(job)?;
        let traced = match (&self.command.sandbox, &self.confine, &self.scratch) {
            (Sandbox::On { trace: true, .. }, Some(confine), Some(scratch)) => {
                Some(confine.traced(&self.command, scratch).map_err(|why| {
                    // alloc: an error path.
                    io::Error::other(format!(
                        "{}: its sandbox's record of what it read: {why}",
                        self.command.program.display()
                    ))
                }))
            }
            (Sandbox::Off | Sandbox::On { trace: false, .. }, _, _)
            | (Sandbox::On { trace: true, .. }, None, _)
            | (Sandbox::On { trace: true, .. }, Some(_), None) => None,
        };
        let traced = traced.transpose()?;
        Ok(Exit { code: Some(code), signal: None, stdout, stderr, traced, peak_memory })
    }
}

/// The most memory (commit) everything in the job held at once.
fn peak(job: &OwnedHandle) -> io::Result<u64> {
    Ok(crate::wide_len(job_limits(job)?.PeakJobMemoryUsed))
}

fn job_limits(job: &OwnedHandle) -> io::Result<JOBOBJECT_EXTENDED_LIMIT_INFORMATION> {
    // SAFETY: all zeros is a valid buffer for the call to fill.
    let mut limits: JOBOBJECT_EXTENDED_LIMIT_INFORMATION = unsafe { core::mem::zeroed() };
    // SAFETY: an open job and a buffer of the class named, of its size.
    sys::check(unsafe {
        QueryInformationJobObject(
            handle_of(job),
            JobObjectExtendedLimitInformation,
            (&raw mut limits).cast(),
            u32::try_from(size_of::<JOBOBJECT_EXTENDED_LIMIT_INFORMATION>()).map_err(io::Error::other)?,
            core::ptr::null_mut(),
        )
    })?;
    Ok(limits)
}
