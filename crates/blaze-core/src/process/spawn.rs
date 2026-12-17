//! Starting a process from what the parent prepared in full, so nothing in the child allocates
//! or locks. On Linux a `clone` that shares the parent's memory and stops the calling thread
//! until the child runs its program (`CLONE_VM | CLONE_VFORK`, as `posix_spawn` does), so a
//! spawn costs the same however large the warm daemon is, where a `fork` copies its page
//! tables; the child joins its cgroup before its program runs, and the pidfd comes back with
//! the pid. On macOS `posix_spawn`, so no code of blaze's runs in the child. Elsewhere std's
//! spawn. What the Linux child may call, and why each is safe there, is on `run`.
//!
//! Why unsafe: nothing safe makes a `clone` whose child runs code, and std's `Command` forks
//! (or `posix_spawn`s with no cgroup join and no pidfd from the same call): a page-table copy
//! per spawn of a large daemon, or a second step that races the child.
//!
//! A spawn whose exec meets `ETXTBSY` is made again, from the parent, of the same program
//! ([`while_busy`], waiting as [`crate::busy`] says). Past its bound the spawn fails, naming the
//! error; never another path, never a copy of the file.

use std::{ffi::OsString, io, os::fd::OwnedFd, path::Path};
#[cfg(any(target_os = "linux", target_os = "macos"))]
use std::{
    ffi::{CStr, OsStr},
    os::{
        fd::{AsRawFd as _, FromRawFd as _, RawFd},
        unix::{ffi::OsStrExt as _, fs::PermissionsExt as _},
    },
    ptr,
};

use crate::busy::while_busy;

// A linked child's spawn: its streams as chosen, its argv[0], its kill at the parent's death.
#[cfg(any(target_os = "linux", target_os = "macos"))]
pub(super) mod streams;

#[cfg(test)]
mod tests;

/// What to start, borrowed: a command's own program, arguments, environment and directory, or
/// those its sandbox made, so a spawn copies none of them.
pub(super) struct Program<'a> {
    pub(super) program: &'a Path,
    pub(super) args: &'a [OsString],
    pub(super) env: &'a [(OsString, OsString)],
    pub(super) dir: &'a Path,
}

/// How a linked start failed: a system call of the parent's or the child's
/// ([`io::Error`], naming the step), or the child's confinement refused at a step (Linux, D177).
#[cfg(any(target_os = "linux", target_os = "macos"))]
pub(in crate::process) enum StartError {
    Io(io::Error),
    #[cfg(target_os = "linux")]
    Confine { step: blaze_sys::linux::confine::Step, errno: blaze_sys::Errno },
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
impl From<io::Error> for StartError {
    fn from(error: io::Error) -> StartError {
        StartError::Io(error)
    }
}

/// What the child of a `clone` is asked besides its program and streams.
#[cfg(target_os = "linux")]
pub(super) struct ChildAsk<'a> {
    /// `cgroup.procs` of its cgroup, or -1.
    pub(super) procs: RawFd,
    pub(super) extra: &'a [(RawFd, RawFd)],
    pub(super) group: bool,
    /// Whether it leads a new session (`setsid()` before exec), detached from the parent's group
    /// and controlling terminal.
    pub(super) session: bool,
    /// This process's pid where the child arms `PR_SET_PDEATHSIG(SIGKILL)`; 0: not armed.
    pub(super) parent: blaze_sys::posix::types::pid_t,
    pub(super) confine: Option<&'a blaze_sys::linux::confine::ChildConfine<'a>>,
}

/// A `clone` that made a child: started, or refused by its confinement before its program ran
/// (the child has exited and is reaped).
#[cfg(target_os = "linux")]
pub(super) enum Cloned {
    Started { pid: blaze_sys::posix::types::pid_t, pidfd: OwnedFd },
    ConfineRefused { step: blaze_sys::linux::confine::Step, errno: blaze_sys::Errno },
}

pub(super) struct Spawned {
    pub(super) pid: blaze_sys::posix::types::pid_t,
    #[cfg(target_os = "linux")]
    pub(super) pidfd: OwnedFd,
    pub(super) stdin: Option<OwnedFd>,
    pub(super) stdout: OwnedFd,
    pub(super) stderr: OwnedFd,
}

/// `program` started with its output piped, its input piped where it has `input` (else
/// `/dev/null`), joining the cgroup whose `cgroup.procs` is `procs` before its program runs.
#[cfg(any(target_os = "linux", target_os = "macos"))]
pub(super) fn spawn(
    program: &Program<'_>,
    input: bool,
    procs: Option<&CStr>,
) -> io::Result<Spawned> {
    spawn_with(program, input, procs, &[], false)
}

/// As [`spawn`], and besides: each `(source, target)` of `extra` is the child's descriptor
/// `target`, a copy of the parent's `source` (`dup2` in the child, after its standard ones),
/// and with `group` the child leads a process group of its own (`setpgid(0, 0)` before its
/// program runs), whose id is its pid, so that one signal reaches it and all it starts.
///
/// The caller ([`super::linked`]) makes every `source` distinct from every `target` and past
/// all of them and 2, and every `target` past 2 and distinct: then no copy lands on a
/// descriptor a later copy still reads, and none on a standard one. Both are true when this
/// returns: the group is made before the program runs (Linux: in the child, which the parent
/// waits for, CLONE_VFORK; macOS: by `posix_spawn` itself, `POSIX_SPAWN_SETPGROUP`).
#[cfg(any(target_os = "linux", target_os = "macos"))]
pub(super) fn spawn_with(
    program: &Program<'_>,
    input: bool,
    procs: Option<&CStr>,
    extra: &[(RawFd, RawFd)],
    group: bool,
) -> io::Result<Spawned> {
    let plan = Plan::new(program)?;
    let (stdin_child, stdin) = match input {
        true => {
            let (read, write) = pipe()?;
            (read, Some(write))
        }
        false => (open(c"/dev/null", blaze_sys::posix::io::OpenFlags::READ)?, None),
    };
    let (stdout, stdout_child) = pipe()?;
    let (stderr, stderr_child) = pipe()?;
    let fds = [stdin_child.as_raw_fd(), stdout_child.as_raw_fd(), stderr_child.as_raw_fd()];
    // The child's ends close when this returns: by then the child has its own copies.
    #[cfg(target_os = "linux")]
    {
        let procs = procs.map(|path| open(path, blaze_sys::posix::io::OpenFlags::WRITE)).transpose()?;
        let joins = procs.as_ref().map_or(-1, |it| it.as_raw_fd());
        let child = ChildAsk { procs: joins, extra, group, session: false, parent: 0, confine: None };
        match while_busy(|| clone(&plan, fds, &child))? {
            Cloned::Started { pid, pidfd } => Ok(Spawned { pid, pidfd, stdin, stdout, stderr }),
            // No confinement was asked of this start (`confine: None` above), so none refused.
            Cloned::ConfineRefused { .. } => {
                Err(io::Error::other("spawn_with: a confinement refused, and none was asked (a bug of spawn.rs)"))
            }
        }
    }
    #[cfg(target_os = "macos")]
    {
        debug_assert!(procs.is_none(), "no cgroups on macOS");
        let pid = posix_spawn(&plan, fds, extra, group, false)?;
        Ok(Spawned { pid, stdin, stdout, stderr })
    }
}

/// The program, its arguments, environment and directory as the system calls take them.
#[cfg(any(target_os = "linux", target_os = "macos"))]
struct Plan {
    program: *const core::ffi::c_char,
    argv: Vec<*const core::ffi::c_char>,
    envp: Vec<*const core::ffi::c_char>,
    dir: *const core::ffi::c_char,
    /// What every pointer above points into: each string NUL-terminated, one after another,
    /// in the thread's byte buffer. A `Vec`'s bytes stay put when it moves, and nothing writes
    /// them once the plan is made.
    _bytes: blaze_mem::scratch::Lent<Vec<u8>>,
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
impl Plan {
    /// [`Plan::named`] with `argv[0]` the program as named.
    fn new(program: &Program<'_>) -> io::Result<Plan> {
        Plan::named(program, None)
    }

    /// As std's spawn makes them: `argv[0]` `arg0` where given, else the program as named; the
    /// environment with a later value of a name replacing an earlier one, in order of name. Its
    /// strings go in the thread's byte buffer, so only the two arrays of pointers are made per
    /// spawn.
    fn named(program: &Program<'_>, arg0: Option<&OsStr>) -> io::Result<Plan> {
        let nul = |what: &str| {
            io::Error::new(
                io::ErrorKind::InvalidInput,
                // alloc: an error path.
                format!("{}: {what} has a NUL byte", program.program.display()),
            )
        };
        let mut bytes = blaze_mem::scratch::lend_bytes();
        let push = |bytes: &mut Vec<u8>, parts: &[&[u8]], what: &str| -> io::Result<usize> {
            if parts.iter().any(|it| it.contains(&0)) {
                return Err(nul(what));
            }
            let at = bytes.len();
            for part in parts {
                bytes.extend_from_slice(part);
            }
            bytes.push(0);
            Ok(at)
        };
        let resolved = bytes.len();
        resolve(program.program, program.env, program.dir, &mut bytes)?;
        if bytes[resolved..].contains(&0) {
            return Err(nul("its path"));
        }
        bytes.push(0);
        // Offsets into `bytes` until it is whole, then pointers.
        let offset = ptr::without_provenance::<core::ffi::c_char>;
        // alloc: once per spawn, the arguments as the system takes them.
        let mut argv = Vec::with_capacity(program.args.len() + 2);
        let name = arg0.unwrap_or(program.program.as_os_str());
        argv.push(offset(push(&mut bytes, &[name.as_bytes()], "its name")?));
        for arg in program.args {
            argv.push(offset(push(&mut bytes, &[arg.as_bytes()], "an argument")?));
        }
        let env = program.env;
        let count = u32::try_from(env.len())
            .map_err(|_| io::Error::new(io::ErrorKind::InvalidInput, "too many environment entries"))?;
        // alloc: once per spawn, the environment as the system takes it.
        let mut envp = Vec::with_capacity(env.len() + 1);
        let name = |at: u32| env[at as usize].0.as_bytes();
        blaze_mem::scratch::with_u32s(|order| {
            order.extend(0..count);
            order.sort_unstable_by(|&a, &b| name(a).cmp(name(b)).then(a.cmp(&b)));
            let mut at = 0;
            while at < order.len() {
                let mut last = at;
                while last + 1 < order.len() && name(order[last + 1]) == name(order[at]) {
                    last += 1;
                }
                let (key, value) = &env[order[last] as usize];
                let pair = [key.as_bytes(), b"=", value.as_bytes()];
                envp.push(offset(push(&mut bytes, &pair, "its environment")?));
                at = last + 1;
            }
            Ok::<(), io::Error>(())
        })?;
        let dir = push(&mut bytes, &[program.dir.as_os_str().as_bytes()], "its directory")?;
        let base = bytes.as_ptr().cast::<core::ffi::c_char>();
        for pointer in argv.iter_mut().chain(envp.iter_mut()) {
            *pointer = base.wrapping_add(pointer.addr());
        }
        argv.push(ptr::null());
        envp.push(ptr::null());
        Ok(Plan {
            program: base.wrapping_add(resolved),
            argv,
            envp,
            dir: base.wrapping_add(dir),
            _bytes: bytes,
        })
    }
}

/// Writes to `into` the file `program` names: itself where it has a `/`, else the first
/// executable file of that name on the command's `PATH`. Relative and empty entries are
/// relative to the command's directory, where the child will run, never the daemon's.
#[cfg(any(target_os = "linux", target_os = "macos"))]
fn resolve(
    program: &Path,
    env: &[(OsString, OsString)],
    dir: &Path,
    into: &mut Vec<u8>,
) -> io::Result<()> {
    let named = program.as_os_str().as_bytes();
    if named.contains(&b'/') {
        into.extend_from_slice(named);
        return Ok(());
    }
    let path = env.iter().rev().find(|(name, _)| name == "PATH").map(|(_, value)| value.as_os_str()).ok_or_else(|| {
        io::Error::new(
            io::ErrorKind::NotFound,
            // alloc: an error path.
            format!("{}: PATH is not set in the command's environment; set PATH or name the program by path", program.display()),
        )
    })?;
    // A relative working directory is relative to the parent once; exec runs after chdir.
    let absolute;
    let dir = if dir.is_absolute() {
        dir
    } else {
        // alloc: a spawn whose working directory is relative.
        absolute = std::env::current_dir()?.join(dir);
        &absolute
    };
    let found = blaze_mem::scratch::with_path(|candidate| {
        for entry in path.as_bytes().split(|&it| it == b':') {
            candidate.as_mut_os_string().clear();
            candidate.push(dir);
            candidate.push(OsStr::from_bytes(entry));
            candidate.push(program);
            let runs = std::fs::metadata(&*candidate)
                .is_ok_and(|it| it.is_file() && it.permissions().mode() & 0o111 != 0);
            if runs {
                into.extend_from_slice(candidate.as_os_str().as_bytes());
                return true;
            }
        }
        false
    });
    match found {
        true => Ok(()),
        false => Err(io::Error::new(
            io::ErrorKind::NotFound,
            // alloc: an error path.
            format!("{} is in no directory of its PATH", program.display()),
        )),
    }
}

/// A pipe, its read end first, both closed on exec and numbered past 2.
#[cfg(any(target_os = "linux", target_os = "macos"))]
fn pipe() -> io::Result<(OwnedFd, OwnedFd)> {
    #[cfg(target_os = "linux")]
    let made = blaze_sys::posix::io::pipe2(blaze_sys::posix::io::PipeFlags::CLOSE_ON_EXEC);
    // macOS has no `pipe2`: `above_stdio` sets close-on-exec, and its spawns close what they
    // are not given.
    #[cfg(target_os = "macos")]
    let made = blaze_sys::posix::io::pipe();
    let (read, write) = made.map_err(os_error)?;
    // SAFETY: the call made both; each is owned once from here, handed from blaze-sys's owner.
    let read = unsafe { OwnedFd::from_raw_fd(read.into_raw()) };
    // SAFETY: as above.
    let write = unsafe { OwnedFd::from_raw_fd(write.into_raw()) };
    Ok((above_stdio(read)?, above_stdio(write)?))
}

/// A blaze-sys refusal as the `io::Error` of its number.
#[cfg(any(target_os = "linux", target_os = "macos"))]
fn os_error(errno: blaze_sys::Errno) -> io::Error {
    io::Error::from_raw_os_error(i32::from(errno.raw()))
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
fn open(path: &CStr, flags: blaze_sys::posix::io::OpenFlags) -> io::Result<OwnedFd> {
    use blaze_sys::{Errno, Path, posix::io::OpenFlags};
    let fd = loop {
        match blaze_sys::posix::io::open(Path::new(path), flags | OpenFlags::CLOSE_ON_EXEC, 0) {
            Ok(fd) => break fd,
            Err(Errno::Intr) => continue,
            Err(errno) => return Err(os_error(errno)),
        }
    };
    // SAFETY: the call returned a descriptor of its own, handed from blaze-sys's owner.
    above_stdio(unsafe { OwnedFd::from_raw_fd(fd.into_raw()) })
}

/// `fd` closed on exec and numbered past 2, so the child's `dup2`s onto 0, 1 and 2 never land
/// on a descriptor another of them still needs (a daemon started with its standard ones closed).
#[cfg(any(target_os = "linux", target_os = "macos"))]
fn above_stdio(fd: OwnedFd) -> io::Result<OwnedFd> {
    if fd.as_raw_fd() > 2 {
        #[cfg(target_os = "macos")]
        crate::net::set_cloexec(fd.as_raw_fd())?;
        return Ok(fd);
    }
    let moved = blaze_sys::posix::io::dup_at_least(blaze_sys::Fd::new(fd.as_raw_fd()), 3, true).map_err(os_error)?;
    // SAFETY: the copy is a descriptor of its own, handed from blaze-sys's owner.
    Ok(unsafe { OwnedFd::from_raw_fd(moved.into_raw()) })
}

/// The child's stack: what `run` and the calls it makes need, with room to spare.
#[cfg(target_os = "linux")]
const STACK: usize = 64 << 10;

/// What the child reads, and where it says what failed.
#[cfg(target_os = "linux")]
struct Child<'a> {
    plan: &'a Plan,
    fds: [RawFd; 3],
    /// `cgroup.procs` of its cgroup, or -1.
    procs: RawFd,
    /// Each `(source, target)`: the parent's `source` copied onto the child's `target`
    /// ([`spawn_with`] says why no copy overwrites a later one's source).
    extra: &'a [(RawFd, RawFd)],
    /// Whether it leads a process group of its own.
    group: bool,
    /// Whether it leads a new session (`setsid()` before exec).
    session: bool,
    /// This process's pid where the child arms `PR_SET_PDEATHSIG(SIGKILL)`; 0: not armed.
    parent: blaze_sys::posix::types::pid_t,
    /// The confinement it enters last before `execve` (D177): data the parent made, which the
    /// child only reads.
    confine: Option<&'a blaze_sys::linux::confine::ChildConfine<'a>>,
    /// Typed `argv`/`envp` for `blaze_sys::linux::execveat` when `confine.exec_fd` is `Some`.
    exec_args: Option<(blaze_sys::linux::Args<'a>, blaze_sys::linux::Args<'a>)>,
    /// The error slot, the one memory of the parent's the child writes, read by the parent only
    /// after the child has exec'd or exited: the step that failed (0: none) and its errno, and
    /// for a refused confinement ([`CONFINE_STEP`]) which of its steps.
    step: u8,
    failed: core::ffi::c_int,
    refused: Option<(blaze_sys::linux::confine::Step, blaze_sys::Errno)>,
}

/// The child's step "entering its confinement" (D177), in [`Child::step`].
#[cfg(target_os = "linux")]
const CONFINE_STEP: u8 = 9;

#[cfg(target_os = "linux")]
#[derive(Clone, Copy, Debug)]
enum StartFormError {
    Probe(blaze_sys::linux::probe::ProbeError),
    Refused(blaze_sys::linux::slot::Refused),
}

#[cfg(target_os = "linux")]
impl core::fmt::Display for StartFormError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            StartFormError::Probe(e) => write!(f, "{e}"),
            StartFormError::Refused(e) => write!(f, "{e}"),
        }
    }
}

#[cfg(target_os = "linux")]
impl core::error::Error for StartFormError {}

#[cfg(target_os = "linux")]
fn start_form() -> io::Result<blaze_sys::linux::slot::StartProcess> {
    static FORM: std::sync::OnceLock<Result<blaze_sys::linux::slot::StartProcess, StartFormError>> =
        std::sync::OnceLock::new();
    let form = *FORM.get_or_init(|| {
        let facts = blaze_sys::linux::probe::KernelFacts::probe().map_err(StartFormError::Probe)?;
        blaze_sys::linux::slot::StartProcess::choose(&facts).map_err(StartFormError::Refused)
    });
    // alloc: an error path.
    form.map_err(io::Error::other)
}

#[cfg(target_os = "linux")]
fn clone(plan: &Plan, fds: [RawFd; 3], ask: &ChildAsk<'_>) -> io::Result<Cloned> {
    blaze_mem::scratch::with_bytes(|stack| {
        // alloc: once per thread that spawns, kept: the child's stack, its room unwritten.
        stack.clear();
        stack.reserve(STACK);
        clone_on(&mut stack.spare_capacity_mut()[..STACK], plan, fds, ask)
    })
}

/// As [`clone`], the child on `stack`.
#[cfg(target_os = "linux")]
fn clone_on(
    stack: &mut [core::mem::MaybeUninit<u8>],
    plan: &Plan,
    fds: [RawFd; 3],
    ask: &ChildAsk<'_>,
) -> io::Result<Cloned> {
    let form = start_form()?;
    let mut argv_vec = blaze_own::Vec::new_in(blaze_own::SharedAlloc::global());
    let mut envp_vec = blaze_own::Vec::new_in(blaze_own::SharedAlloc::global());
    let exec_args = if ask.confine.and_then(|c| c.exec_fd).is_some() {
        argv_vec.reserve(plan.argv.len());
        for &p in &plan.argv {
            let arg = if p.is_null() {
                blaze_sys::linux::Arg::END
            } else {
                // SAFETY: `Plan` keeps every NUL-terminated argument string live until `clone_on` returns.
                blaze_sys::linux::Arg::new(unsafe { CStr::from_ptr(p) })
            };
            argv_vec.push(arg);
        }
        envp_vec.reserve(plan.envp.len());
        for &p in &plan.envp {
            let arg = if p.is_null() {
                blaze_sys::linux::Arg::END
            } else {
                // SAFETY: `Plan` keeps every NUL-terminated env string live until `clone_on` returns.
                blaze_sys::linux::Arg::new(unsafe { CStr::from_ptr(p) })
            };
            envp_vec.push(arg);
        }
        let argv = blaze_sys::linux::Args::new(argv_vec.as_slice())
            .map_err(|_| io::Error::new(io::ErrorKind::InvalidInput, "invalid execveat argv"))?;
        let envp = blaze_sys::linux::Args::new(envp_vec.as_slice())
            .map_err(|_| io::Error::new(io::ErrorKind::InvalidInput, "invalid execveat envp"))?;
        Some((argv, envp))
    } else {
        None
    };
    let mut child = Child {
        plan,
        fds,
        procs: ask.procs,
        extra: ask.extra,
        group: ask.group,
        session: ask.session,
        parent: ask.parent,
        confine: ask.confine,
        exec_args,
        step: 0,
        failed: 0,
        refused: None,
    };
    // SAFETY: `run` keeps `start_on_stack`'s vfork contract: raw `blaze-sys` syscalls only,
    // plain loads/stores to `child` and its own stack frames (far under `STACK`), no allocation,
    // lock, or panic. `start_on_stack` blocks every signal before the call and restores the mask
    // after, and `CLONE_VFORK` suspends this thread until `run` execs or exits.
    let launched = match unsafe { blaze_sys::linux::vfork::start_on_stack(form, stack, run, &mut child) } {
        Ok(launched) => launched,
        Err(blaze_sys::linux::vfork::StartFailed::Mask(errno))
        | Err(blaze_sys::linux::vfork::StartFailed::Clone(errno)) => {
            return Err(io::Error::from_raw_os_error(i32::from(errno.raw())));
        }
        Err(err @ blaze_sys::linux::vfork::StartFailed::StackTooSmall { .. }) => {
            // alloc: an error path.
            return Err(io::Error::other(err.to_string()));
        }
        Err(err @ blaze_sys::linux::vfork::StartFailed::NoPidfd { pid }) => {
            _ = super::reap(pid);
            // alloc: an error path.
            return Err(io::Error::other(err.to_string()));
        }
        Err(blaze_sys::linux::vfork::StartFailed::MaskNotRestored { errno, launched }) => {
            _ = super::reap(launched.pid);
            return Err(io::Error::from_raw_os_error(i32::from(errno.raw())));
        }
    };
    let pid = launched.pid;
    // SAFETY: `start_on_stack` opened `pidfd` for this call alone; transfer sole ownership.
    let pidfd = unsafe { OwnedFd::from_raw_fd(launched.pidfd.into_raw()) };
    // SAFETY: written by the child, which has run its program or exited; volatile because the
    // compiler cannot see a write made through the pointer given to `start_on_stack`.
    let step = unsafe { ptr::read_volatile(&raw const child.step) };
    // SAFETY: as above.
    let failed = unsafe { ptr::read_volatile(&raw const child.failed) };
    // SAFETY: as above.
    let refused = unsafe { ptr::read_volatile(&raw const child.refused) };
    if step == 0 {
        return Ok(Cloned::Started { pid, pidfd });
    }
    _ = super::reap(pid);
    if let (CONFINE_STEP, Some((step, errno))) = (step, refused) {
        return Ok(Cloned::ConfineRefused { step, errno });
    }
    if step == 4 && failed != 0 {
        // Preserve `raw_os_error()` (e.g. ENOENT, ETXTBSY) for `while_busy` and `LinkError.os`,
        // matching macOS `posix_spawn`.
        return Err(io::Error::from_raw_os_error(failed));
    }
    let what = match step {
        1 => "giving it its input and output",
        2 => "putting it in its cgroup",
        3 => "changing to its directory",
        5 => "making it the leader of a process group of its own",
        6 => "giving it its inherited descriptors",
        7 => "arming its kill at its parent's death (PR_SET_PDEATHSIG)",
        8 => "finding its parent alive after arming its kill at the parent's death",
        CONFINE_STEP => "entering its confinement (D177)",
        10 => "making it the leader of a session of its own (setsid)",
        _ => "running its program",
    };
    let error = io::Error::from_raw_os_error(failed);
    // alloc: an error path.
    Err(io::Error::new(error.kind(), format!("{what}: {error}")))
}

/// The child, between `clone`/`clone3` and its program: raw `blaze-sys` syscalls alone, nothing
/// that allocates, locks, touches TLS `errno`, or could panic. It writes only `Child`, through
/// which the parent hears what failed.
///
/// Its stack is the `STACK` bytes `start_on_stack` lends, with no guard page below them: its
/// deepest frame is this one plus inline `blaze-sys` syscall wrappers, far under `STACK`, and
/// nothing in it recurses or grows the stack by a length it is given.
#[cfg(target_os = "linux")]
fn run(child: &mut Child<'_>) -> i32 {
    use blaze_sys::{
        Errno, Fd, Path as SysPath,
        linux::{self, Disposition, MaskHow, Prctl, SigSet, fdctl, host, signal as lsig, task},
        posix::signal,
    };

    let fail = |child: &mut Child<'_>, step: u8, errno: Errno| -> ! {
        child.failed = core::ffi::c_int::from(errno.raw());
        child.step = step;
        linux::exit_group(crate::exit::Exit::ExecFailed.code())
    };
    for sig in 1..65u32 {
        let Ok(old) = lsig::get_action(sig) else {
            continue;
        };
        // Ignored stays ignored across exec, but SIGPIPE, which std ignores in the daemon and
        // gives back to its children.
        if old.sa_sigaction == signal::SIG_IGN && sig != signal::SIGPIPE.cast_unsigned() {
            continue;
        }
        // Signals stay blocked (the parent's mask, inherited from `start_on_stack`) until every
        // handler of the daemon's is reset.
        _ = linux::rt_sigaction(sig, Disposition::Default);
    }
    _ = linux::rt_sigprocmask(MaskHow::Set, SigSet::EMPTY);
    // Killed when the thread that started it ends (prctl(2), PR_SET_PDEATHSIG: "the 'parent'
    // in this case is considered to be the thread that created this process"). A parent killed
    // before the arming has reparented the child, which `getppid` shows: then it ends now.
    if child.parent != 0 {
        if let Err(errno) = linux::prctl(Prctl::ParentDeathSignal(signal::SIGKILL.cast_unsigned())) {
            fail(child, 7, errno);
        }
        if host::getppid() != child.parent {
            fail(child, 8, Errno::Srch);
        }
    }
    // A new session of its own (`setsid`, detached from parent's group and controlling terminal),
    // or a process group of its own (`setpgid(0, 0)`), made before its program runs.
    if child.session {
        if let Err(errno) = host::setsid() {
            fail(child, 10, errno);
        }
    } else if child.group {
        if let Err(errno) = host::setpgid(0, 0) {
            fail(child, 5, errno);
        }
    }
    for (target, fd) in (0..).zip(child.fds) {
        if let Err(errno) = fdctl::dup2(Fd::new(fd), Fd::new(target)) {
            fail(child, 1, errno);
        }
    }
    // After the standard three, so none of these lands on a descriptor they still read; each
    // source is past every target (`spawn_with`), so none lands on a later one's source.
    for &(source, target) in child.extra {
        if let Err(errno) = fdctl::dup2(Fd::new(source), Fd::new(target)) {
            fail(child, 6, errno);
        }
    }
    if child.procs >= 0 {
        match linux::write(Fd::new(child.procs), b"0") {
            Ok(1) => {}
            Ok(_) => fail(child, 2, Errno::Io),
            Err(errno) => fail(child, 2, errno),
        }
    }
    // SAFETY: `child.plan.dir` is a live NUL-terminated path kept by the parent until `clone_on` returns.
    let dir = unsafe { CStr::from_ptr(child.plan.dir) };
    if let Err(errno) = task::chdir(SysPath::new(dir)) {
        fail(child, 3, errno);
    }
    // The confinement, last before `execve`, so every step above ran unconfined and the
    // seccomp filter (its last step) sees only `execve`/`execveat` and, on a refusal,
    // `exit_group` (both allowed by every filter blaze-sys builds).
    if let Some(confine) = child.confine {
        if let Err((step, errno)) = linux::confine::enter(confine) {
            child.refused = Some((step, errno));
            child.step = CONFINE_STEP;
            child.failed = core::ffi::c_int::from(errno.raw());
            linux::exit_group(crate::exit::Exit::ExecFailed.code());
        }
    }
    let errno = if let (Some(exec_fd), Some((argv, envp))) =
        (child.confine.and_then(|c| c.exec_fd), child.exec_args)
    {
        linux::execveat(exec_fd, SysPath::EMPTY, argv, envp, linux::AtFlags::EMPTY_PATH)
    } else {
        // SAFETY: `plan.program` is a live NUL-terminated path and `plan.argv`/`plan.envp` are
        // NULL-terminated arrays of live NUL-terminated strings kept by the parent until `execve`
        // replaces the child's address space.
        unsafe { task::execve_raw(child.plan.program, child.plan.argv.as_ptr(), child.plan.envp.as_ptr()) }
    };
    fail(child, 4, errno)
}

/// `extra`, `group` and `session` as [`spawn_with`] says: one `posix_spawn_file_actions_adddup2`
/// per extra, after the standard three (under `CLOEXEC_DEFAULT` a descriptor a file action gives
/// is the one kept open), `POSIX_SPAWN_SETSID` when `session` is set, else `POSIX_SPAWN_SETPGROUP`
/// with group 0, the child's own pid.
#[cfg(target_os = "macos")]
fn posix_spawn(
    plan: &Plan,
    fds: [RawFd; 3],
    extra: &[(RawFd, RawFd)],
    group: bool,
    session: bool,
) -> io::Result<blaze_sys::posix::types::pid_t> {
    use blaze_sys::posix::{proc, signal};
    unsafe extern "C" {
        fn posix_spawn_file_actions_addchdir_np(
            actions: *mut proc::posix_spawn_file_actions_t,
            path: *const core::ffi::c_char,
        ) -> core::ffi::c_int;
        // Declared here: POSIX's symbol in libSystem (spawn.h).
        fn posix_spawnattr_setpgroup(
            attr: *mut proc::posix_spawnattr_t,
            pgroup: blaze_sys::posix::types::pid_t,
        ) -> core::ffi::c_int;
    }
    /// Every descriptor not given by a file action is closed in the child (Apple's).
    const CLOEXEC_DEFAULT: i16 = 0x4000;
    /// The group of `posix_spawnattr_setpgroup` is set before the program runs (spawn.h).
    const SETPGROUP: i16 = 0x0002;
    /// The child starts a new session (`setsid`) before the program runs (Apple `<sys/spawn.h>`).
    const SETSID: i16 = 0x0400;
    let check = |code: core::ffi::c_int| match code {
        0 => Ok(()),
        _ => Err(io::Error::from_raw_os_error(code)),
    };
    let mut actions: proc::posix_spawn_file_actions_t = ptr::null_mut();
    // SAFETY: a `posix_spawn_file_actions_t` to make.
    check(unsafe { proc::posix_spawn_file_actions_init(&mut actions) })?;
    let mut attr: proc::posix_spawnattr_t = ptr::null_mut();
    // SAFETY: a `posix_spawnattr_t` to make.
    if let Err(error) = check(unsafe { proc::posix_spawnattr_init(&mut attr) }) {
        // SAFETY: made above.
        unsafe { proc::posix_spawn_file_actions_destroy(&mut actions) };
        return Err(error);
    }
    let spawned = (|| {
        for (target, fd) in (0..).zip(fds) {
            // SAFETY: made above; an open descriptor onto one of 0, 1 and 2.
            check(unsafe { proc::posix_spawn_file_actions_adddup2(&mut actions, fd, target) })?;
        }
        for &(source, target) in extra {
            // SAFETY: made above; an open descriptor onto a target past 2 that no later action
            // reads (`spawn_with`).
            check(unsafe { proc::posix_spawn_file_actions_adddup2(&mut actions, source, target) })?;
        }
        if group && !session {
            // SAFETY: made above; group 0 is the child's own pid.
            check(unsafe { posix_spawnattr_setpgroup(&mut attr, 0) })?;
        }
        // SAFETY: made above; a NUL-terminated path kept until the spawn.
        check(unsafe { posix_spawn_file_actions_addchdir_np(&mut actions, plan.dir) })?;
        // SIGPIPE, which std ignores in the daemon, back to its default in the child, and the
        // child's mask empty, as std's spawn makes them. On macOS `sigset_t` is an integer.
        let mut defaults: signal::sigset_t = 0;
        signal::add_to_set(&mut defaults, signal::SIGPIPE).map_err(os_error)?;
        // SAFETY: made above; a `sigset_t` to read.
        check(unsafe { proc::posix_spawnattr_setsigdefault(&mut attr, &defaults) })?;
        let none: signal::sigset_t = 0;
        // SAFETY: as above.
        check(unsafe { proc::posix_spawnattr_setsigmask(&mut attr, &none) })?;
        let flags = CLOEXEC_DEFAULT
            | proc::POSIX_SPAWN_SETSIGDEF as core::ffi::c_short
            | proc::POSIX_SPAWN_SETSIGMASK as core::ffi::c_short
            | if session {
                SETSID
            } else if group {
                SETPGROUP
            } else {
                0
            };
        // SAFETY: made above.
        check(unsafe { proc::posix_spawnattr_setflags(&mut attr, flags) })?;
        let mut pid = 0;
        while_busy(|| {
            loop {
                // SAFETY: a NUL-terminated path, the actions and attributes made above, and two
                // NULL-terminated arrays of NUL-terminated strings kept by `plan`.
                let result = check(unsafe {
                    proc::posix_spawn(
                        &mut pid,
                        plan.program,
                        &actions,
                        &attr,
                        plan.argv.as_ptr().cast(),
                        plan.envp.as_ptr().cast(),
                    )
                });
                if result.as_ref().is_err_and(|e| e.kind() == io::ErrorKind::Interrupted) {
                    continue;
                }
                return result;
            }
        })?;
        Ok(pid)
    })();
    // SAFETY: made above, destroyed once.
    unsafe { proc::posix_spawnattr_destroy(&mut attr) };
    // SAFETY: as above.
    unsafe { proc::posix_spawn_file_actions_destroy(&mut actions) };
    spawned
}
