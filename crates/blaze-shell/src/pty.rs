//! Pseudo-terminal child process management on macOS: `forkpty`, non-blocking reads, writes,
//! window resize (`TIOCSWINSZ`), non-blocking `waitpid` exit status, and clean FD teardown.
//! Calls `libSystem` directly with zero `libc` dependency.

use std::collections::VecDeque;
use std::ffi::{CString, c_char, c_int, c_void};
use std::io;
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

unsafe extern "C" {
    fn forkpty(
        master: *mut c_int,
        name: *mut c_char,
        termp: *const c_void,
        winp: *const Winsize,
    ) -> c_int;
    fn execvp(file: *const c_char, argv: *const *const c_char) -> c_int;
    fn chdir(path: *const c_char) -> c_int;
    fn _exit(code: c_int) -> !;
    fn read(fd: c_int, buf: *mut c_void, n: usize) -> isize;
    fn write(fd: c_int, buf: *const c_void, n: usize) -> isize;
    fn close(fd: c_int) -> c_int;
    fn waitpid(pid: c_int, status: *mut c_int, options: c_int) -> c_int;
    fn kill(pid: c_int, sig: c_int) -> c_int;
    fn fcntl(fd: c_int, cmd: c_int, ...) -> c_int;
    fn ioctl(fd: c_int, req: u64, ...) -> c_int;
    fn __error() -> *mut c_int;
    fn getpwuid(uid: u32) -> *const Passwd;
    fn getuid() -> u32;
}

const F_SETFD: c_int = 2;
const FD_CLOEXEC: c_int = 1;
const F_GETFL: c_int = 3;
const F_SETFL: c_int = 4;
const O_NONBLOCK: c_int = 4;
const TIOCSWINSZ: u64 = 0x8008_7467;
const EAGAIN: c_int = 35;
const EINTR: c_int = 4;
const WNOHANG: c_int = 1;
const SIGHUP: c_int = 1;

/// The account's login shell from `passwd` (as Terminal.app and ghostty read it).
pub fn login_shell() -> Option<String> {
    // SAFETY: `getpwuid` returns a pointer to static storage or null; copied out immediately.
    unsafe {
        let pw = getpwuid(getuid());
        if pw.is_null() || (*pw).pw_shell.is_null() {
            return None;
        }
        core::ffi::CStr::from_ptr((*pw).pw_shell)
            .to_str()
            .ok()
            .map(str::to_owned)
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
    fd: c_int,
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
            eprintln!("blaze-shell: waitpid({pid}) failed: {error}");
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
    if bytes.len() > MAX_PENDING - pending.len() {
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
        let args: Vec<CString> = argv
            .iter()
            .enumerate()
            .map(|(index, a)| CString::new(*a).map_err(|_| PtyError::NulInArgument { index }))
            .collect::<Result<_, _>>()?;
        let mut ptrs: Vec<*const c_char> = args.iter().map(|a| a.as_ptr()).collect();
        ptrs.push(core::ptr::null());
        let dir = CString::new(dir).map_err(|_| PtyError::NulInDir)?;
        let ws = Winsize::new(cols, rows, px);
        let mut fd: c_int = -1;
        // SAFETY: `fd` and `ws` outlive `forkpty`; in the child branch only async-signal-safe
        // calls (`chdir`, `execvp`, `_exit`) touch buffers prepared before the fork.
        let pid = unsafe { forkpty(&mut fd, core::ptr::null_mut(), core::ptr::null(), &ws) };
        if pid < 0 {
            // SAFETY: `__error` returns this thread's `errno`, set by the failed `forkpty`.
            return Err(PtyError::Forkpty { errno: unsafe { *__error() } });
        }
        if pid == 0 {
            // SAFETY: child process; `dir` and `ptrs` are NUL-terminated arrays prepared above.
            unsafe {
                if chdir(dir.as_ptr()) != 0 {
                    _exit(126);
                }
                execvp(ptrs[0], ptrs.as_ptr());
                _exit(127);
            }
        }
        let pty = Pty { fd, pid, exit: Mutex::new(None), pending: Mutex::new(VecDeque::new()) };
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
        self.pid.max(0) as u32
    }

    pub fn read(&self, buf: &mut [u8]) -> Read {
        self.write_all(&[]);
        if buf.is_empty() {
            return Read::Nothing;
        }
        // SAFETY: `buf` is writable for `buf.len()` bytes and `self.fd` is an open PTY fd.
        let n = unsafe { read(self.fd, buf.as_mut_ptr().cast(), buf.len()) };
        if n > 0 {
            return Read::Bytes(n as usize);
        }
        if n == 0 {
            return Read::Closed;
        }
        // SAFETY: `__error` returns a thread-local pointer to `errno`.
        let e = unsafe { *__error() };
        if e == EAGAIN || e == EINTR { Read::Nothing } else { Read::Closed }
    }

    pub fn write_all(&self, bytes: &[u8]) {
        let mut pending = self.pending.lock().expect("PTY input lock poisoned");
        if let Err(error) = pump_input(&mut pending, bytes, |chunk| {
            // SAFETY: the chunk stays readable for this call and the master is open.
            let n = unsafe { write(self.fd, chunk.as_ptr().cast(), chunk.len()) };
            if n < 0 { Err(io::Error::last_os_error()) } else { Ok(n as usize) }
        }) {
            if error.kind() != io::ErrorKind::WouldBlock {
                pending.clear();
            }
            eprintln!("blaze-shell: PTY input for {} failed: {error}", self.pid);
        }
    }

    pub fn resize(&self, cols: u16, rows: u16, px: (u16, u16)) {
        let ws = Winsize::new(cols, rows, px);
        // SAFETY: `TIOCSWINSZ` reads one `Winsize` struct from `&ws`.
        unsafe { ioctl(self.fd, TIOCSWINSZ, &ws as *const Winsize) };
    }

    /// Non-blocking check for whether the child process has exited, returning its exit code.
    pub fn try_wait(&self) -> Option<i32> {
        let mut exit = self.exit.lock().expect("PTY exit lock poisoned");
        if exit.is_none() {
            *exit = wait_child(self.pid, WNOHANG);
        }
        *exit
    }

    /// Send `SIGHUP` to the child process (used when closing the window with a live PTY).
    pub fn hangup(&self) {
        let exit = self.exit.lock().expect("PTY exit lock poisoned");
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
        if self.fd >= 0 {
            // SAFETY: `self.fd` is exclusively owned by this `Pty` and closed once on drop.
            unsafe {
                close(self.fd);
            }
            self.fd = -1;
        }
        if self.try_wait().is_none() {
            let pid = self.pid;
            if let Err(error) = std::thread::Builder::new()
                .name(format!("pty-wait-{pid}"))
                .spawn(move || wait_child(pid, 0))
            {
                eprintln!("blaze-shell: failed to start PTY reaper for {pid}: {error}");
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
