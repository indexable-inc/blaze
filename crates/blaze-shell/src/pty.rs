//! Pseudo-terminal child process management on macOS: `forkpty`, non-blocking reads, writes,
//! window resize (`TIOCSWINSZ`), non-blocking `waitpid` exit status, and clean FD teardown.
//! Calls `libSystem` directly with zero `libc` dependency.

use std::collections::VecDeque;
use std::ffi::{CString, c_char, c_int, c_void};
use std::fs::File;
use std::io::{self, Read as _, Write as _};
use std::os::fd::{AsRawFd, FromRawFd};
use std::os::unix::ffi::OsStringExt;
use std::sync::Mutex;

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
    fn forkpty(
        master: *mut c_int,
        name: *mut c_char,
        termp: *const c_void,
        winp: *const Winsize,
    ) -> c_int;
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

const F_SETFD: c_int = 2;
const FD_CLOEXEC: c_int = 1;
const F_GETFL: c_int = 3;
const F_SETFL: c_int = 4;
const O_NONBLOCK: c_int = 4;
const TIOCSWINSZ: u64 = 0x8008_7467;
const MAX_EXEC_BYTES: usize = 1024 * 1024;
const E2BIG: c_int = 7;
const ERANGE: c_int = 34;
const EINVAL: c_int = 22;
const ENOENT: c_int = 2;
const ENOEXEC: c_int = 8;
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
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum PtyError {
    /// No program was named.
    EmptyArgv,
    /// Argument `index` holds a NUL byte, which no C string can carry.
    NulInArgument { index: usize },
    /// The working directory's path holds a NUL byte.
    NulInDir,
    /// `forkpty` or master setup failed with `errno`.
    Forkpty { errno: i32 },
}

impl blaze_text::Show for PtyError {
    fn show<P: blaze_text::Put + ?Sized>(&self, out: &mut P) {
        use blaze_text::Writes;
        match *self {
            PtyError::EmptyArgv => _ = out.str("empty argv"),
            PtyError::NulInArgument { index } => _ = out.str("argument ").int(index).str(" holds a NUL byte"),
            PtyError::NulInDir => _ = out.str("the working directory holds a NUL byte"),
            PtyError::Forkpty { errno } => _ = out.str("PTY setup failed (errno ").int(errno).str(")"),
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
    exit: Mutex<Option<i32>>,
    pending: Mutex<VecDeque<u8>>,
}

fn wait_child(pid: c_int, options: c_int) -> Option<i32> {
    loop {
        let mut status = 0;
        // SAFETY: status is writable and pid is the owned forkpty child.
        let rc = unsafe { waitpid(pid, &mut status, options) };
        if rc == 0 {
            return None;
        }
        if rc == pid {
            let sig = status & 0x7f;
            return Some(if sig == 0 { (status >> 8) & 0xff } else { 128 + sig });
        }
        let error = io::Error::last_os_error();
        if error.kind() != io::ErrorKind::Interrupted {
            let _ = writeln!(io::stderr(), "blaze-shell: waitpid({pid}) failed: {error}");
            return Some(125);
        }
    }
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
            Ok(n) => drop(pending.drain(..n)),
            Err(e) if e.kind() == io::ErrorKind::Interrupted => {}
            Err(e) if e.kind() == io::ErrorKind::WouldBlock => break,
            Err(e) => return Err(e),
        }
    }
    Ok(())
}

impl Pty {
    /// Start `argv[0]` (looked up on `PATH`) in `dir` on a new PTY of `cols` x `rows`.
    pub fn spawn(
        argv: &[&str],
        dir: &str,
        cols: u16,
        rows: u16,
        px: (u16, u16),
    ) -> Result<Pty, PtyError> {
        if argv.is_empty() {
            return Err(PtyError::EmptyArgv);
        }
        // execvp may consult locked process state after fork. Snapshot raw Unix
        // environment bytes here so both spawn paths can use execve exclusively.
        let mut remaining = MAX_EXEC_BYTES;
        let mut entries = Vec::new();
        for (key, value) in std::env::vars_os() {
            remaining = remaining.checked_sub(key.len())
                .and_then(|n| n.checked_sub(value.len()))
                .and_then(|n| n.checked_sub(2))
                .ok_or(PtyError::Forkpty { errno: E2BIG })?;
            let mut entry = key.into_vec();
            entry.push(b'=');
            entry.extend(value.into_vec());
            entries.push(CString::new(entry).map_err(|_| PtyError::Forkpty { errno: EINVAL })?);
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
    ) -> Result<Pty, String> {
        if argv.is_empty() {
            return Err(PtyError::EmptyArgv.to_string());
        }
        let mut remaining = MAX_EXEC_BYTES.checked_sub(dir.len())
            .ok_or("PTY working directory exceeds launch budget")?;
        let mut entries = Vec::with_capacity(env.len().min(1024));
        let mut path = None;
        for (index, (key, value)) in env.iter().enumerate() {
            if key.is_empty() || key.contains('=') {
                return Err(format!("invalid PTY environment entry {index}"));
            }
            if key == "PATH" {
                path = Some(value.as_str());
            }
            if key != "PWD" {
                remaining = remaining.checked_sub(key.len())
                    .and_then(|n| n.checked_sub(value.len()))
                    .and_then(|n| n.checked_sub(2))
                    .ok_or("PTY environment exceeds launch budget")?;
                entries.push(CString::new(format!("{key}={value}")).map_err(|_| {
                    format!("invalid PTY environment entry {index}")
                })?);
            }
        }
        entries.push(CString::new(format!("PWD={dir}")).map_err(|_| PtyError::NulInDir.to_string())?);
        let path = if let Some(path) = path {
            path
        } else {
            let default = crate::host::DEFAULT_EXEC_PATH;
            entries.push(CString::new(format!("PATH={default}"))
                .map_err(|_| "invalid default PTY search path".to_owned())?);
            default
        };
        Self::spawn_inner(argv, dir, path.as_bytes(), &entries, Winsize::new(cols, rows, px))
            .map_err(|error| error.to_string())
    }

    fn spawn_inner(
        argv: &[&str],
        dir: &str,
        path: &[u8],
        entries: &[CString],
        ws: Winsize,
    ) -> Result<Pty, PtyError> {
        if argv.is_empty() {
            return Err(PtyError::EmptyArgv);
        }
        let too_large = PtyError::Forkpty { errno: E2BIG };
        argv.iter().try_fold(MAX_EXEC_BYTES.checked_sub(dir.len()).ok_or(too_large)?, |left, arg| {
            left.checked_sub(arg.len())?.checked_sub(1)
        }).ok_or(too_large)?;
        let args: Vec<CString> = argv
            .iter()
            .enumerate()
            .map(|(index, a)| CString::new(*a).map_err(|_| PtyError::NulInArgument { index }))
            .collect::<Result<_, _>>()?;
        let mut ptrs: Vec<*const c_char> = args.iter().map(|a| a.as_ptr()).collect();
        ptrs.push(core::ptr::null());
        let dir = CString::new(dir).map_err(|_| PtyError::NulInDir)?;
        let mut envp: Vec<*const c_char> = Vec::new();
        let mut shell_argv: Vec<*const c_char> = Vec::new();
        let program = args[0].as_bytes_with_nul();
        // A slash bypasses PATH. One empty prefix executes the exact name.
        let search: &[u8] = if program.contains(&b'/') { &[] } else { path };
        // Reuse one path buffer. Even an enormous PATH of empty components
        // must never multiply the storage for a long program name.
        let start = search.len().checked_add(1).ok_or(too_large)?;
        let len = start.checked_add(program.len()).ok_or(too_large)?;
        let mut file = vec![0u8; len];
        file[start..].copy_from_slice(program);
        envp.extend(entries.iter().map(|entry| entry.as_ptr()));
        envp.push(core::ptr::null());
        // execvp's text-file fallback. Reserve the candidate slot and copy
        // the trailing arguments including their terminator before fork.
        shell_argv.push(b"/bin/sh\0".as_ptr().cast());
        shell_argv.push(b"--\0".as_ptr().cast());
        shell_argv.push(core::ptr::null());
        shell_argv.extend_from_slice(&ptrs[1..]);
        // forkpty lacks an atomic CLOEXEC option. Keep concurrent PTY children
        // from inheriting this master before configure_master sets the flag.
        static FORK_LOCK: Mutex<()> = Mutex::new(());
        let _fork_guard = FORK_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        let mut fd: c_int = -1;
        // SAFETY: `fd` and `ws` outlive `forkpty`; in the child branch only async-signal-safe
        // calls touch buffers prepared before the fork.
        let pid = unsafe { forkpty(&mut fd, core::ptr::null_mut(), core::ptr::null(), &ws) };
        if pid < 0 {
            // SAFETY: `__error` returns this thread's `errno`, set by the failed `forkpty`.
            return Err(PtyError::Forkpty { errno: unsafe { *__error() } });
        }
        if pid == 0 {
            // SAFETY: the parent prepared every C string and all null-terminated
            // pointer arrays. No allocation, locking or environment mutation after fork.
            unsafe {
                if chdir(dir.as_ptr()) != 0 {
                    _exit(126);
                }
                for prefix in search.split(|&byte| byte == b':') {
                    // Every prefix fits before the slash at search.len().
                    let offset = if prefix.is_empty() {
                        start
                    } else {
                        let offset = search.len() - prefix.len();
                        file[offset..search.len()].copy_from_slice(prefix);
                        file[search.len()] = b'/';
                        offset
                    };
                    let candidate = file[offset..].as_ptr().cast();
                    execve(candidate, ptrs.as_ptr(), envp.as_ptr());
                    match *__error() {
                        ENOEXEC => {
                            shell_argv[2] = candidate;
                            execve(shell_argv[0], shell_argv.as_ptr(), envp.as_ptr());
                            _exit(126);
                        }
                        ENOENT | ENOTDIR | EACCES | ENAMETOOLONG => {}
                        _ => _exit(127),
                    }
                }
                _exit(127);
            }
        }
        // SAFETY: successful forkpty transfers one open master descriptor to the parent.
        let master = unsafe { File::from_raw_fd(fd) };
        let pty = Pty { master, pid, exit: Mutex::new(None), pending: Mutex::new(VecDeque::new()) };
        if let Err(error) = configure_master(|cmd, flags| {
            // SAFETY: fd is the live master; GETFL ignores the integer argument.
            let result = unsafe { fcntl(fd, cmd, flags) };
            if result < 0 {
                // SAFETY: errno belongs to this thread and fcntl just failed.
                Err(PtyError::Forkpty { errno: unsafe { *__error() } })
            } else {
                Ok(result)
            }
        }) {
            pty.hangup();
            return Err(error);
        }
        Ok(pty)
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
        unsafe { ioctl(self.master.as_raw_fd(), TIOCSWINSZ, &ws as *const Winsize) };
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
            // SAFETY: `self.pid` is a child PID spawned by `forkpty`.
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
            if let Err(error) = std::thread::Builder::new()
                .name(format!("pty-wait-{pid}"))
                .spawn(move || wait_child(pid, 0))
            {
                let _ = writeln!(io::stderr(), "blaze-shell: failed to start PTY reaper for {pid}: {error}");
            }
        }
    }
}

fn configure_master(mut control: impl FnMut(c_int, c_int) -> Result<c_int, PtyError>) -> Result<(), PtyError> {
    // Later shells must not keep earlier PTYs alive across exec.
    control(F_SETFD, FD_CLOEXEC)?;
    let flags = control(F_GETFL, 0)?;
    control(F_SETFL, flags | O_NONBLOCK)?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn pane_environment_and_relative_path_reach_the_pty_child() {
        let env = [
            ("PATH".to_owned(), "bin".to_owned()),
            ("PWD".to_owned(), "/stale".to_owned()),
            ("PANE_VALUE".to_owned(), "two words=é".to_owned()),
        ];
        let script = r#"[ "$PANE_VALUE" = 'two words=é' ] && [ "$PWD" = / ] && [ "$PATH" = bin ]"#;
        let pty = Pty::spawn_with_env(&["sh", "-c", script], "/", &env, 80, 24, (0, 0))
            .expect("spawn with pane environment");
        assert_success(&pty);
    }

    #[test]
    fn executable_text_without_shebang_keeps_candidate_arguments_and_environment() {
        use std::fs;
        use std::os::unix::fs::PermissionsExt;

        let nanos = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos();
        let root = std::path::Path::new("/tmp")
            .join(format!("blaze-pty-script-{}-{nanos}", std::process::id()));
        fs::create_dir(&root).unwrap();
        fs::create_dir(root.join("bin")).unwrap();
        let script = root.join("bin/plain");
        fs::write(&script, r#"[ "$0" = bin/plain ] && [ "$#" = 2 ] &&
            [ "$1" = 'two words' ] && [ "$2" = '-x' ] &&
            [ "$PANE_VALUE" = 'from pane' ] && [ "$PATH" = missing:bin ]
"#).unwrap();
        fs::set_permissions(&script, fs::Permissions::from_mode(0o700)).unwrap();
        let env = [
            ("PATH".to_owned(), "missing:bin".to_owned()),
            ("PANE_VALUE".to_owned(), "from pane".to_owned()),
        ];
        let pty = Pty::spawn_with_env(
            &["plain", "two words", "-x"], root.to_str().unwrap(), &env, 80, 24, (0, 0),
        ).expect("spawn executable text file");
        assert_success(&pty);
        fs::remove_dir_all(root).unwrap();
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
    fn malformed_environment_is_rejected_before_fork() {
        for (name, value) in [("", "value"), ("K=Y", "value"), ("K", "bad\0value")] {
            let env = [(name.to_owned(), value.to_owned())];
            let result = Pty::spawn_with_env(&["sh"], "/", &env, 80, 24, (0, 0));
            assert!(matches!(result, Err(message) if message.contains("environment entry 0")));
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
    fn master_must_be_nonblocking() {
        let failure = PtyError::Forkpty { errno: 9 };
        assert!(configure_master(|_, _| Err(failure)) == Err(failure));
        let result = configure_master(|cmd, flags| {
            if cmd == F_SETFD {
                assert_eq!(flags, FD_CLOEXEC);
                return Ok(0);
            }
            if cmd == F_GETFL {
                return Ok(2);
            }
            assert_eq!((cmd, flags), (F_SETFL, 2 | O_NONBLOCK));
            Err(failure)
        });
        assert!(result == Err(failure));
    }

    #[test]
    fn partial_paste_resumes_before_later_input() {
        let mut queue = VecDeque::new();
        let mut sent = Vec::new();
        pump_input(&mut queue, b"abc", |chunk| {
            if sent.is_empty() {
                sent.push(chunk[0]);
                return Ok(1);
            }
            Err(io::Error::from(io::ErrorKind::WouldBlock))
        }).unwrap();
        assert_eq!(queue.len(), 2);
        pump_input(&mut queue, b"d", |_| Err(io::Error::from(io::ErrorKind::WouldBlock))).unwrap();
        pump_input(&mut queue, &[], |chunk| {
            sent.extend_from_slice(chunk);
            Ok(chunk.len())
        }).unwrap();
        assert_eq!(sent.as_slice(), b"abcd");
        assert!(queue.is_empty());
    }
}
