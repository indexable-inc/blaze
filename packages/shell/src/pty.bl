//! Pseudo-terminal child process management on macOS: `/dev/ptmx`, non-blocking reads, writes,
//! window resize (`TIOCSWINSZ`), non-blocking `waitpid` exit status, and clean FD teardown.
//! Calls `libSystem` directly with zero `libc` dependency.

use std::collections::VecDeque;
use std::ffi::{CStr, CString, OsStr, c_char, c_int};
use std::fs::{File, OpenOptions};
use std::io::{self, Read as _, Write as _};
use std::os::fd::{AsRawFd, FromRawFd};
use std::os::unix::ffi::{OsStrExt, OsStringExt};
use std::os::unix::fs::OpenOptionsExt;
use std::sync::{Mutex, mpsc};

#[repr(C)]
struct Winsize {
    ws_row: u16,
    ws_col: u16,
    ws_xpixel: u16,
    ws_ypixel: u16,
}

impl Winsize {
    fn new(cols: u16, rows: u16, px: (u16, u16)) -> Self {
        Self { ws_row: rows, ws_col: cols, ws_xpixel: px.0, ws_ypixel: px.1 }
    }
}

#[repr(C)]
struct Passwd {
    pw_name: *mut c_char,
    pw_passwd: *mut c_char,
    pw_uid: u32,
    pw_gid: u32,
    pw_change: i64,
    pw_class: *mut c_char,
    pw_gecos: *mut c_char,
    pw_dir: *mut c_char,
    pw_shell: *mut c_char,
    pw_expire: i64,
}

// SAFETY: Darwin libSystem signatures. Winsize and Passwd follow util.h and pwd.h.
unsafe extern "C" {
    fn fork() -> c_int;
    fn setsid() -> c_int;
    fn dup2(fd: c_int, target: c_int) -> c_int;
    fn execve(file: *const c_char, argv: *const *const c_char, envp: *const *const c_char) -> c_int;
    fn chdir(path: *const c_char) -> c_int;
    fn _exit(code: c_int) -> !;
    fn waitpid(pid: c_int, status: *mut c_int, options: c_int) -> c_int;
    fn kill(pid: c_int, sig: c_int) -> c_int;
    fn fcntl(fd: c_int, cmd: c_int, ...) -> c_int;
    fn ioctl(fd: c_int, req: u64, ...) -> c_int;
    fn __error() -> *mut c_int;
    fn getpwuid_r(
        uid: u32,
        record: *mut Passwd,
        buf: *mut c_char,
        len: usize,
        result: *mut *mut Passwd,
    ) -> c_int;
    fn getuid() -> u32;
}

const F_DUPFD_CLOEXEC: c_int = 67;
const O_CLOEXEC: c_int = 0x0100_0000;
const O_NOCTTY: c_int = 0x0002_0000;
const O_NONBLOCK: c_int = 4;
const TIOCPTYGRANT: u64 = 0x2000_7454;
const TIOCPTYUNLK: u64 = 0x2000_7452;
const TIOCPTYGNAME: u64 = 0x4080_7453;
const TIOCSCTTY: u64 = 0x2000_7461;
const TIOCSWINSZ: u64 = 0x8008_7467;
const MAX_EXEC_BYTES: usize = 1024 * 1024;
const ERANGE: c_int = 34;
const ENOENT: c_int = 2;
const ENOEXEC: c_int = 8;
const ECHILD: c_int = 10;
const EACCES: c_int = 13;
const ENOTDIR: c_int = 20;
const ENAMETOOLONG: c_int = 63;
const WNOHANG: c_int = 1;
const SIGHUP: c_int = 1;

/// The account's login shell from `passwd` (as Terminal.app and ghostty read it).
pub fn login_shell() -> Option<String> {
    let mut record = core::mem::MaybeUninit::<Passwd>::uninit();
    let mut buffer = vec![0u8; 1024];
    loop {
        let mut pw = core::ptr::null_mut();
        // SAFETY: record and result are writable, and buffer holds len writable bytes.
        let rc = unsafe {
            getpwuid_r(
                getuid(),
                record.as_mut_ptr(),
                buffer.as_mut_ptr().cast(),
                buffer.len(),
                &mut pw,
            )
        };
        if rc == ERANGE {
            let len = buffer.len().checked_mul(2)?;
            if len > 1024 * 1024 || buffer.try_reserve_exact(buffer.len()).is_err() {
                return None;
            }
            buffer.resize(len, 0);
            continue;
        }
        if rc != 0 || pw.is_null() {
            return None;
        }
        // SAFETY: a non-null result on success points to our initialized record.
        let shell = unsafe { (*pw).pw_shell };
        if shell.is_null() {
            return None;
        }
        // SAFETY: the NUL-terminated field is in our still-live, private buffer.
        return unsafe { core::ffi::CStr::from_ptr(shell) }.to_str().ok().map(str::to_owned);
    }
}

/// Why [`Pty::spawn`] started nothing.
#[derive(Debug)]
pub enum PtyError {
    /// No program was named.
    EmptyArgv,
    /// Argument `index` holds a NUL byte, which no C string can carry.
    NulInArgument { index: usize, offset: usize },
    /// The working directory's path holds a NUL byte.
    NulInDir { offset: usize },
    InvalidEnvironmentKey { index: usize },
    NulInEnvironment { index: usize, offset: usize },
    LaunchLimit { field: &'static str },
    PathBuffer(std::collections::TryReserveError),
    Reaper(io::Error),
    Open(io::Error),
    Fork(io::Error),
}

impl blaze_text::Show for PtyError {
    fn show<P: blaze_text::Put + ?Sized>(&self, out: &mut P) {
        use blaze_text::Writes;
        match *self {
            PtyError::EmptyArgv => _ = out.str("missing or empty PTY program name"),
            PtyError::NulInArgument { index, offset } => _ = out.str("argument ").int(index).str(" holds a NUL at byte ").int(offset),
            PtyError::NulInDir { offset } => _ = out.str("working directory holds a NUL at byte ").int(offset),
            PtyError::InvalidEnvironmentKey { index } => _ = out.str("invalid key in PTY environment entry ").int(index),
            PtyError::NulInEnvironment { index, offset } => _ = out.str("PTY environment entry ").int(index).str(" holds a NUL at byte ").int(offset),
            PtyError::LaunchLimit { field } => _ = out.str("PTY ").str(field).str(" exceeds launch budget"),
            PtyError::PathBuffer(ref error) => _ = out.str("PTY search buffer: ").str(&error.to_string()),
            PtyError::Reaper(ref error) => _ = out.str("PTY reaper: ").str(&error.to_string()),
            PtyError::Open(ref error) => _ = out.str("opening PTY: ").str(&error.to_string()),
            PtyError::Fork(ref error) => _ = out.str("forking PTY: ").str(&error.to_string()),
        }
    }
}

/// The bridge `{}` callers need: the text is `Show`'s.
impl core::fmt::Display for PtyError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&blaze_text::Shown(self), f)
    }
}

/// Non-blocking PTY read result.
pub enum Read {
    Bytes(usize),
    Nothing,
    Closed,
}

/// Owning handle to a child process running on a macOS pseudo-terminal.
pub struct Pty {
    master: File,
    pid: c_int,
    reaper: mpsc::SyncSender<c_int>,
    exit: Mutex<Option<i32>>,
    pending: Mutex<VecDeque<u8>>,
}

fn wait_child(pid: c_int, options: c_int) -> Option<i32> {
    loop {
        let mut status = 0;
        // SAFETY: status is writable and pid is the owned PTY child.
        let rc = unsafe { waitpid(pid, &mut status, options) };
        if rc == 0 {
            return None;
        }
        if rc == pid {
            let sig = status & 0x7f;
            // Darwin reports both stops and continuations with _WSTOPPED.
            if sig == 0x7f {
                continue;
            }
            return Some(if sig == 0 { (status >> 8) & 0xff } else { 128 + sig });
        }
        let error = io::Error::last_os_error();
        if error.kind() == io::ErrorKind::Interrupted {
            continue;
        }
        let _ = writeln!(io::stderr(), "blaze-shell: waitpid({pid}) failed: {error}");
        if error.raw_os_error() == Some(ECHILD) {
            return Some(125);
        }
        // An unexpected error does not prove the child was reaped.
        return None;
    }
}

// Reserve the worker before fork. The only message transfers wait ownership
// when a live PTY is dropped. Fork failure or an observed exit closes the
// channel without sending anything.
fn pty_reaper() -> io::Result<mpsc::SyncSender<c_int>> {
    let (sender, receiver) = mpsc::sync_channel(1);
    std::thread::Builder::new().name("pty-wait".to_owned()).spawn(move || {
        if let Ok(pid) = receiver.recv() {
            let Ok(group @ 1..) = u32::try_from(pid) else {
                let _ = writeln!(io::stderr(), "blaze-shell: invalid PTY child PID {pid}");
                return;
            };
            // Closing the master hangs up the terminal. A child that ignores
            // SIGHUP must not keep the reaper blocked forever.
            for _ in 0..20 {
                if wait_child(pid, WNOHANG).is_some() {
                    return;
                }
                std::thread::sleep(std::time::Duration::from_millis(100));
            }
            if let Err(error) = crate::signal_group(group, blaze_sys::posix::signal::SIGKILL) {
                let _ = writeln!(io::stderr(), "blaze-shell: stopping PTY group {pid}: {error:?}");
            }
            // SAFETY: the worker exclusively owns this unreaped child. It may
            // not yet have entered its own process group via setsid.
            if unsafe { kill(pid, blaze_sys::posix::signal::SIGKILL) } < 0 {
                let error = io::Error::last_os_error();
                let _ = writeln!(io::stderr(), "blaze-shell: stopping PTY child {pid}: {error}");
            }
            let _ = wait_child(pid, 0);
        }
    })?;
    Ok(sender)
}

// A paste can fill the kernel queue while its echo waits for the same UI thread to read.
// Keep the unwritten suffix in order and resume on the next poll, including idle polls.
const MAX_PENDING: usize = 8 * 1024 * 1024;

fn pump_input(
    pending: &mut VecDeque<u8>,
    bytes: &[u8],
    mut send: impl FnMut(&[u8]) -> io::Result<usize>,
) -> io::Result<()> {
    if bytes.len() > MAX_PENDING.saturating_sub(pending.len()) {
        return Err(io::Error::new(io::ErrorKind::WouldBlock, "PTY input queue full"));
    }
    pending.extend(bytes.iter().copied());
    while !pending.is_empty() {
        let chunk = pending.as_slices().0;
        match send(chunk) {
            Ok(0) => return Err(io::Error::from(io::ErrorKind::WriteZero)),
            Ok(n) if n <= chunk.len() => drop(pending.drain(..n)),
            Ok(_) => return Err(io::Error::new(io::ErrorKind::InvalidData, "PTY write exceeded input")),
            Err(e) if e.kind() == io::ErrorKind::Interrupted => {}
            Err(e) if e.kind() == io::ErrorKind::WouldBlock => break,
            Err(e) => return Err(e),
        }
    }
    Ok(())
}

impl Pty {
    /// Start the first argument (looked up on `PATH`) in `dir` on a new PTY of `cols` x `rows`.
    pub fn spawn(
        argv: &[&str],
        dir: &str,
        cols: u16,
        rows: u16,
        px: (u16, u16),
    ) -> Result<Pty, PtyError> {
        if !matches!(argv.first(), Some(program) if !program.is_empty()) {
            return Err(PtyError::EmptyArgv);
        }
        // execvp may consult locked process state after fork. Snapshot raw Unix
        // environment bytes here so both spawn paths can use execve exclusively.
        let mut remaining = MAX_EXEC_BYTES;
        let mut entries = Vec::new();
        for (index, (key, value)) in std::env::vars_os().enumerate() {
            remaining = remaining.checked_sub(key.len())
                .and_then(|n| n.checked_sub(value.len()))
                .and_then(|n| n.checked_sub(2))
                .ok_or(PtyError::LaunchLimit { field: "environment" })?;
            let mut entry = key.into_vec();
            entry.push(b'=');
            entry.extend(value.into_vec());
            entries.push(CString::new(entry).map_err(|error| PtyError::NulInEnvironment {
                index, offset: error.nul_position(),
            })?);
        }
        let path = entries.iter()
            .find_map(|entry| entry.as_bytes().strip_prefix(b"PATH="))
            .unwrap_or(crate::host::DEFAULT_EXEC_PATH.as_bytes());
        Self::spawn_inner(argv, dir, path, &entries, Winsize::new(cols, rows, px))
    }

    /// Run with the pane's environment. Build all C strings before forking.
    /// Relative PATH entries resolve after the child's chdir, including empty entries.
    pub fn spawn_with_env(
        argv: &[&str],
        dir: &str,
        env: &[(String, String)],
        cols: u16,
        rows: u16,
        px: (u16, u16),
    ) -> Result<Pty, PtyError> {
        if !matches!(argv.first(), Some(program) if !program.is_empty()) {
            return Err(PtyError::EmptyArgv);
        }
        let mut remaining = MAX_EXEC_BYTES.checked_sub(dir.len())
            .ok_or(PtyError::LaunchLimit { field: "working directory" })?;
        let mut entries = Vec::with_capacity(env.len().min(1024));
        let mut path = None;
        for (index, (key, value)) in env.iter().enumerate() {
            if key.is_empty() || key.contains('=') {
                return Err(PtyError::InvalidEnvironmentKey { index });
            }
            if key == "PATH" {
                path = Some(value.as_str());
            }
            if key != "PWD" {
                remaining = remaining.checked_sub(key.len())
                    .and_then(|n| n.checked_sub(value.len()))
                    .and_then(|n| n.checked_sub(2))
                    .ok_or(PtyError::LaunchLimit { field: "environment" })?;
                entries.push(CString::new(format!("{key}={value}")).map_err(|error|
                    PtyError::NulInEnvironment { index, offset: error.nul_position() }
                )?);
            }
        }
        entries.push(CString::new(format!("PWD={dir}")).map_err(|error| PtyError::NulInDir {
            offset: error.nul_position().saturating_sub("PWD=".len()),
        })?);
        let path = if let Some(path) = path {
            path
        } else {
            let default = crate::host::DEFAULT_EXEC_PATH;
            entries.push(CString::new(format!("PATH={default}"))
                .map_err(|error| PtyError::NulInEnvironment {
                    index: entries.len(), offset: error.nul_position(),
                })?);
            default
        };
        Self::spawn_inner(argv, dir, path.as_bytes(), &entries, Winsize::new(cols, rows, px))
    }

    fn spawn_inner(
        argv: &[&str],
        dir: &str,
        path: &[u8],
        entries: &[CString],
        ws: Winsize,
    ) -> Result<Pty, PtyError> {
        let room = MAX_EXEC_BYTES.checked_sub(dir.len())
            .ok_or(PtyError::LaunchLimit { field: "working directory" })?;
        argv.iter().try_fold(room, |left, arg| {
            left.checked_sub(arg.len())?.checked_sub(1)
        }).ok_or(PtyError::LaunchLimit { field: "arguments" })?;
        let args: Vec<CString> = argv
            .iter()
            .enumerate()
            .map(|(index, a)| CString::new(*a).map_err(|error| PtyError::NulInArgument {
                index, offset: error.nul_position(),
            }))
            .collect::<Result<_, _>>()?;
        let mut ptrs: Vec<*const c_char> = args.iter().map(|a| a.as_ptr()).collect();
        ptrs.push(core::ptr::null());
        let dir = CString::new(dir).map_err(|error| PtyError::NulInDir { offset: error.nul_position() })?;
        let mut envp: Vec<*const c_char> = Vec::new();
        let mut shell_argv: Vec<*const c_char> = Vec::new();
        let program = args.first().ok_or(PtyError::EmptyArgv)?.as_bytes_with_nul();
        // A slash bypasses PATH. One empty prefix executes the exact name.
        let search: &[u8] = if program.contains(&b'/') { &[] } else { path };
        // Reuse one path buffer. Even an enormous PATH of empty components
        // must never multiply the storage for a long program name.
        let start = search.len().checked_add(1).ok_or(PtyError::LaunchLimit { field: "search path" })?;
        let len = start.checked_add(program.len()).ok_or(PtyError::LaunchLimit { field: "program path" })?;
        let mut file = Vec::new();
        file.try_reserve_exact(len).map_err(PtyError::PathBuffer)?;
        file.resize(search.len(), 0u8);
        file.push(b'/');
        file.extend_from_slice(program);
        envp.extend(entries.iter().map(|entry| entry.as_ptr()));
        envp.push(core::ptr::null());
        // execvp's text-file fallback. Reserve the candidate slot and copy
        // the trailing arguments including their terminator before fork.
        let shell = b"/bin/sh\0".as_ptr().cast();
        shell_argv.push(shell);
        shell_argv.push(b"--\0".as_ptr().cast());
        shell_argv.push(core::ptr::null());
        shell_argv.extend(ptrs.iter().skip(1).copied());
        let file_ptr = file.as_mut_ptr();
        let shell_ptr = shell_argv.as_mut_ptr();
        let prefixes = search.split(|&byte| byte == b':');
        let reaper = pty_reaper().map_err(PtyError::Reaper)?;
        let (master, slave) = open_pty(&ws).map_err(PtyError::Open)?;
        let slave_fd = slave.as_raw_fd();
        // SAFETY: both descriptors are already close-on-exec. Only the parent
        // unwinds this stack; the child reaches execve or _exit below.
        let pid = unsafe { fork() };
        if pid < 0 {
            return Err(PtyError::Fork(io::Error::last_os_error()));
        }
        if pid == 0 {
            // SAFETY: TIOCSCTTY is a direct Darwin tty syscall with no data
            // argument. slave_fd is above stderr, so dup2 always clears CLOEXEC
            // on the three intended stdio descriptors. Both originals close on
            // exec or _exit. All string and pointer storage was prepared above.
            unsafe {
                if setsid() < 0
                    || ioctl(slave_fd, TIOCSCTTY, 0usize) < 0
                    || dup2(slave_fd, 0) < 0
                    || dup2(slave_fd, 1) < 0
                    || dup2(slave_fd, 2) < 0
                    || chdir(dir.as_ptr()) != 0
                {
                    _exit(126);
                }
                for prefix in prefixes {
                    // Every prefix is a subslice of search and fits immediately
                    // before the slash. file and search are disjoint allocations.
                    let candidate: *const c_char = if prefix.is_empty() {
                        file_ptr.add(start).cast()
                    } else {
                        let dest = file_ptr.add(search.len()).sub(prefix.len());
                        core::ptr::copy_nonoverlapping(prefix.as_ptr(), dest, prefix.len());
                        dest.cast()
                    };
                    execve(candidate, ptrs.as_ptr(), envp.as_ptr());
                    match *__error() {
                        ENOEXEC => {
                            // Slot two was reserved for the script name.
                            shell_ptr.add(2).write(candidate);
                            execve(shell, shell_ptr, envp.as_ptr());
                            _exit(126);
                        }
                        ENOENT | ENOTDIR | EACCES | ENAMETOOLONG => {}
                        _ => _exit(127),
                    }
                }
                _exit(127);
            }
        }
        drop(slave);
        Ok(Pty { master, pid, reaper, exit: Mutex::new(None), pending: Mutex::new(VecDeque::new()) })
    }

    /// OS process ID of the spawned child process.
    #[inline]
    pub fn pid(&self) -> u32 {
        u32::try_from(self.pid).unwrap_or(0)
    }

    pub fn read(&self, buf: &mut [u8]) -> Read {
        self.write_all(&[]);
        if buf.is_empty() {
            return Read::Nothing;
        }
        match (&self.master).read(buf) {
            Ok(0) => Read::Closed,
            Ok(n) => Read::Bytes(n),
            Err(e) if matches!(e.kind(), io::ErrorKind::WouldBlock | io::ErrorKind::Interrupted) => {
                Read::Nothing
            }
            Err(_) => Read::Closed,
        }
    }

    pub fn write_all(&self, bytes: &[u8]) {
        let mut pending = self.pending.lock().unwrap_or_else(|e| e.into_inner());
        if let Err(error) = pump_input(&mut pending, bytes, |chunk| (&self.master).write(chunk)) {
            if error.kind() != io::ErrorKind::WouldBlock {
                pending.clear();
            }
            let _ = writeln!(io::stderr(), "blaze-shell: PTY input for {} failed: {error}", self.pid);
        }
    }

    pub fn resize(&self, cols: u16, rows: u16, px: (u16, u16)) {
        let ws = Winsize::new(cols, rows, px);
        // SAFETY: `TIOCSWINSZ` reads one `Winsize` struct from `&ws`.
        unsafe { ioctl(self.master.as_raw_fd(), TIOCSWINSZ, core::ptr::from_ref(&ws)) };
    }

    /// Non-blocking check for whether the child process has exited, returning its exit code.
    pub fn try_wait(&self) -> Option<i32> {
        let mut exit = self.exit.lock().unwrap_or_else(|e| e.into_inner());
        if exit.is_none() {
            *exit = wait_child(self.pid, WNOHANG);
        }
        *exit
    }

    /// Send `SIGHUP` to the child process (used when closing the window with a live PTY).
    pub fn hangup(&self) {
        let exit = self.exit.lock().unwrap_or_else(|e| e.into_inner());
        if self.pid > 0 && exit.is_none() {
            // SAFETY: `self.pid` is an unreaped child PID under the exit lock.
            unsafe {
                kill(self.pid, SIGHUP);
            }
        }
    }
}

impl Drop for Pty {
    fn drop(&mut self) {
        // The master closes automatically after this nonblocking reaping setup.
        if self.try_wait().is_none() {
            let pid = self.pid;
            if let Err(error) = self.reaper.send(pid) {
                let _ = writeln!(io::stderr(), "blaze-shell: PTY reaper lost child {pid}: {error}");
            }
        }
    }
}

fn open_pty_end(path: &OsStr, flags: c_int) -> io::Result<File> {
    let file = OpenOptions::new().read(true).write(true)
        .custom_flags(O_CLOEXEC | O_NOCTTY | flags)
        .open(path)?;
    if file.as_raw_fd() > 2 {
        return Ok(file);
    }
    // SAFETY: request a new, independently owned fd above all stdio slots.
    let dup = unsafe { fcntl(file.as_raw_fd(), F_DUPFD_CLOEXEC, 3) };
    if dup < 0 {
        return Err(io::Error::last_os_error());
    }
    // SAFETY: fcntl transferred exactly one new descriptor. The original
    // file drops here, restoring the previously closed stdio slot.
    Ok(unsafe { File::from_raw_fd(dup) })
}

fn open_pty(ws: &Winsize) -> io::Result<(File, File)> {
    let master = open_pty_end(OsStr::new("/dev/ptmx"), O_NONBLOCK)?;
    let fd = master.as_raw_fd();
    let mut name = [0u8; 128];
    // SAFETY: fd is an owned ptmx descriptor. Only TIOCPTYGNAME writes
    // through its argument, into the 128-byte buffer from sys/ttycom.h.
    unsafe {
        if ioctl(fd, TIOCPTYGRANT, 0usize) < 0
            || ioctl(fd, TIOCPTYUNLK, 0usize) < 0
            || ioctl(fd, TIOCPTYGNAME, name.as_mut_ptr()) < 0
        {
            return Err(io::Error::last_os_error());
        }
    }
    let path = CStr::from_bytes_until_nul(&name)
        .map_err(|error| io::Error::new(io::ErrorKind::InvalidData, error))?;
    let slave = open_pty_end(OsStr::from_bytes(path.to_bytes()), 0)?;
    // SAFETY: ws points to the Darwin winsize layout for the live slave.
    if unsafe { ioctl(slave.as_raw_fd(), TIOCSWINSZ, core::ptr::from_ref(ws)) } < 0 {
        return Err(io::Error::last_os_error());
    }
    Ok((master, slave))
}

#[cfg(test)]
mod tests {
    use super::{
        AsRawFd, O_NONBLOCK, Pty, PtyError, VecDeque, Winsize, c_int, fcntl, io, open_pty,
        pump_input,
    };

    #[test]
    fn pane_environment_and_relative_path_reach_the_pty_child() {
        let env = [
            ("PATH".to_owned(), "bin".to_owned()),
            ("PWD".to_owned(), "/stale".to_owned()),
            ("PANE_VALUE".to_owned(), "two words=é".to_owned()),
        ];
        let script = r#"[ "$PANE_VALUE" = 'two words=é' ] && [ "$PWD" = / ] && [ "$PATH" = bin ]"#;
        let Ok(pty) = Pty::spawn_with_env(&["sh", "-c", script], "/", &env, 80, 24, (0, 0))
        else { panic!("spawn with pane environment") };
        assert_success(&pty);
    }

    #[test]
    fn executable_text_without_shebang_keeps_candidate_arguments_and_environment() {
        use std::fs;
        use std::os::unix::fs::PermissionsExt;

        let Ok(elapsed) = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH)
        else { panic!("clock before Unix epoch") };
        let nanos = elapsed.as_nanos();
        let root = std::path::Path::new("/tmp")
            .join(format!("blaze-pty-script-{}-{nanos}", std::process::id()));
        if let Err(error) = fs::create_dir(&root) {
            panic!("create test directory: {error}");
        }
        if let Err(error) = fs::create_dir(root.join("bin")) {
            panic!("create bin directory: {error}");
        }
        let script = root.join("bin/plain");
        if let Err(error) = fs::write(&script, r#"[ "$0" = bin/plain ] && [ "$#" = 2 ] &&
            [ "$1" = 'two words' ] && [ "$2" = '-x' ] &&
            [ "$PANE_VALUE" = 'from pane' ] && [ "$PATH" = missing:bin ]
"#) {
            panic!("write script: {error}");
        }
        if let Err(error) = fs::set_permissions(&script, fs::Permissions::from_mode(0o700)) {
            panic!("make script executable: {error}");
        }
        let env = [
            ("PATH".to_owned(), "missing:bin".to_owned()),
            ("PANE_VALUE".to_owned(), "from pane".to_owned()),
        ];
        let Some(cwd) = root.to_str() else { panic!("non-UTF-8 test path") };
        let Ok(pty) = Pty::spawn_with_env(
            &["plain", "two words", "-x"], cwd, &env, 80, 24, (0, 0),
        ) else { panic!("spawn executable text file") };
        assert_success(&pty);
        if let Err(error) = fs::remove_dir_all(root) {
            panic!("remove test directory: {error}");
        }
    }

    fn assert_success(pty: &Pty) {
        let deadline = std::time::Instant::now() + std::time::Duration::from_secs(2);
        loop {
            if let Some(status) = pty.try_wait() {
                assert_eq!(status, 0);
                break;
            }
            assert!(std::time::Instant::now() < deadline, "PTY child did not exit");
            std::thread::yield_now();
        }
    }

    #[test]
    fn empty_program_is_rejected_before_fork() {
        assert!(matches!(Pty::spawn(&["", "arg"], "/", 80, 24, (0, 0)), Err(PtyError::EmptyArgv)));
        assert!(matches!(
            Pty::spawn_with_env(&[""], "/", &[], 80, 24, (0, 0)),
            Err(PtyError::EmptyArgv)
        ));
    }

    #[test]
    fn malformed_environment_is_rejected_before_fork() {
        for (name, value) in [("", "value"), ("K=Y", "value"), ("K", "bad\0value")] {
            let env = [(name.to_owned(), value.to_owned())];
            let result = Pty::spawn_with_env(&["sh"], "/", &env, 80, 24, (0, 0));
            assert!(matches!(result, Err(PtyError::InvalidEnvironmentKey { index: 0 })
                | Err(PtyError::NulInEnvironment { index: 0, offset: 5 })));
        }
    }

    #[test]
    fn failed_chdir_reaps_once_and_retains_failure() {
        // /dev/null is never a directory. The command itself would report success.
        let pty = Pty::spawn(&["/bin/true"], "/dev/null", 80, 24, (0, 0))
            .unwrap_or_else(|e| panic!("spawn: {e}"));
        let status = loop {
            if let Some(code) = pty.try_wait() {
                break code;
            }
            std::thread::yield_now();
        };
        assert_eq!(status, 126);
        assert_eq!(pty.try_wait(), Some(126));
    }

    #[test]
    fn both_ends_close_on_exec_and_master_is_nonblocking() {
        const F_GETFD: c_int = 1;
        const FD_CLOEXEC: c_int = 1;
        const F_GETFL: c_int = 3;
        let Ok((master, slave)) = open_pty(&Winsize::new(80, 24, (0, 0))) else {
            panic!("open PTY pair");
        };
        for file in [&master, &slave] {
            // SAFETY: F_GETFD reads the flags of a live descriptor.
            let flags = unsafe { fcntl(file.as_raw_fd(), F_GETFD) };
            assert!(flags >= 0 && flags & FD_CLOEXEC != 0);
        }
        // SAFETY: F_GETFL reads the status of the live master.
        let flags = unsafe { fcntl(master.as_raw_fd(), F_GETFL) };
        assert!(flags >= 0 && flags & O_NONBLOCK != 0);
    }

    #[test]
    fn partial_paste_resumes_before_later_input() {
        let mut queue = VecDeque::new();
        let mut sent = Vec::new();
        if let Err(error) = pump_input(&mut queue, b"abc", |chunk| {
            if sent.is_empty() {
                sent.push(chunk[0]);
                return Ok(1);
            }
            Err(io::Error::from(io::ErrorKind::WouldBlock))
        }) {
            panic!("pump input: {error}");
        }
        assert_eq!(queue.len(), 2);
        if let Err(error) = pump_input(&mut queue, b"d", |_| Err(io::Error::from(io::ErrorKind::WouldBlock))) {
            panic!("queue blocked input: {error}");
        }
        if let Err(error) = pump_input(&mut queue, &[], |chunk| {
            sent.extend_from_slice(chunk);
            Ok(chunk.len())
        }) {
            panic!("pump input: {error}");
        }
        assert_eq!(sent.as_slice(), b"abcd");
        assert!(queue.is_empty());
    }
}
