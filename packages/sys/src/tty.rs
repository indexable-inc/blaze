//! Pseudo-terminal (`openpty`), terminal window-size (`TIOCGWINSZ`/`TIOCSWINSZ`), and
//! `termios` raw-mode guard primitives (Rule 87: all OS syscalls and kernel struct layouts live
//! in `blaze-sys`).
//!
//! - **macOS:** `/dev/ptmx` + `TIOCPTYGRANT`/`TIOCPTYUNLK`/`TIOCPTYGNAME`, `TIOCGWINSZ`/
//!   `TIOCSWINSZ`, and `TIOCGETA`/`TIOCSETA` through `libSystem`'s existing `openat`/`ioctl`/
//!   `fcntl` imports (zero new `libSystem` imports).
//! - **Linux (`aarch64`/`x86_64`):** `/dev/ptmx` + `TIOCSPTLCK` + `TIOCGPTPEER`, `TIOCGWINSZ`/
//!   `TIOCSWINSZ`, and `TCGETS`/`TCSETS` via raw `syscall` (zero libc).
//! - **Other targets:** honest typed [`TtyError::Unsupported`] naming the operation and target
//!   (Rule 3: no fallback).

use core::fmt;

use crate::{Errno, Fd, Unbuilt, WindowSize};

#[cfg(unix)]
use crate::posix::io::OwnedFd;

/// Why a PTY or terminal control operation failed (Rule 3, Rule 19).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum TtyError {
    /// An OS system call failed with `errno`.
    Os { op: &'static str, errno: Errno },
    /// This target does not implement the operation yet.
    Unsupported(Unbuilt),
}

impl fmt::Display for TtyError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            TtyError::Os { op, errno } => {
                write!(f, "blaze-sys::tty `{op}` failed: {} ({})", errno.name(), errno.what())
            }
            TtyError::Unsupported(unbuilt) => write!(f, "{unbuilt}"),
        }
    }
}

impl core::error::Error for TtyError {}

/// An allocated pseudo-terminal master/slave pair.
///
/// Both descriptors are opened with `O_RDWR | O_NOCTTY | O_CLOEXEC`. The `master` descriptor is
/// additionally configured non-blocking (`O_NONBLOCK`) so event loops can drain child output
/// without stalling.
#[cfg(unix)]
#[derive(Debug)]
pub struct PtyPair {
    pub master: OwnedFd,
    pub slave: OwnedFd,
}

/// Uninhabited placeholder on non-Unix targets (`openpty` always returns [`TtyError::Unsupported`]).
#[cfg(not(unix))]
#[derive(Debug)]
pub struct PtyPair {
    _never: core::convert::Infallible,
}

/// How [`TermiosGuard::enter_raw`] handles terminal-generated signals (`Ctrl-C` / `Ctrl-\`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum RawMode {
    /// Disables `ICANON | ECHO | ECHONL | IEXTEN | ISIG` so `Ctrl-C` (`0x03`) arrives as a raw
    /// byte on stdin and can be forwarded straight into a child PTY master (which then delivers
    /// `SIGINT` to the child's foreground process group). Output post-processing (`c_oflag`) is
    /// preserved so host stderr/stdout newlines continue to translate normally.
    PassThrough,
    /// Disables `ICANON | ECHO | ECHONL | IEXTEN` while keeping `ISIG` enabled so the host
    /// terminal still delivers `SIGINT`/`SIGQUIT` directly to the process group.
    KeepSignals,
}

/// Saved kernel `struct termios` snapshot for a terminal descriptor.
#[cfg(target_os = "macos")]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(C)]
pub struct Termios {
    pub c_iflag: u64,
    pub c_oflag: u64,
    pub c_cflag: u64,
    pub c_lflag: u64,
    pub c_cc: [u8; 20],
    _pad: [u8; 4],
    pub c_ispeed: u64,
    pub c_ospeed: u64,
}

/// Saved kernel `struct termios` snapshot (`asm-generic/termbits.h`, `TCGETS`/`TCSETS` ABI).
#[cfg(all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64")))]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(C)]
pub struct Termios {
    pub c_iflag: u32,
    pub c_oflag: u32,
    pub c_cflag: u32,
    pub c_lflag: u32,
    pub c_line: u8,
    pub c_cc: [u8; 19],
}

/// Saved console mode snapshot on Windows (`GetConsoleMode`/`SetConsoleMode`), or placeholder on
/// other unsupported targets.
#[cfg(not(any(
    target_os = "macos",
    all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64"))
)))]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Termios {
    #[cfg(target_os = "windows")]
    pub mode: u32,
    #[cfg(not(target_os = "windows"))]
    _unused: (),
}

#[cfg(target_os = "macos")]
const _: () = assert!(core::mem::size_of::<Termios>() == 72);

#[cfg(all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64")))]
const _: () = assert!(core::mem::size_of::<Termios>() == 36);

impl Termios {
    #[cfg(target_os = "macos")]
    const ZEROED: Termios = Termios {
        c_iflag: 0,
        c_oflag: 0,
        c_cflag: 0,
        c_lflag: 0,
        c_cc: [0; 20],
        _pad: [0; 4],
        c_ispeed: 0,
        c_ospeed: 0,
    };

    #[cfg(all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64")))]
    const ZEROED: Termios = Termios {
        c_iflag: 0,
        c_oflag: 0,
        c_cflag: 0,
        c_lflag: 0,
        c_line: 0,
        c_cc: [0; 19],
    };

    /// Produces a raw-input copy of `self` according to `mode`, preserving `c_oflag` so host
    /// output newlines and escape rendering remain intact.
    #[cfg(any(
        target_os = "macos",
        target_os = "windows",
        all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64"))
    ))]
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub fn to_raw(self, mode: RawMode) -> Termios {
        #[cfg(target_os = "windows")]
        {
            const ENABLE_PROCESSED_INPUT: u32 = 0x0001;
            const ENABLE_LINE_INPUT: u32 = 0x0002;
            const ENABLE_ECHO_INPUT: u32 = 0x0004;
            const ENABLE_VIRTUAL_TERMINAL_INPUT: u32 = 0x0200;

            let clear = match mode {
                RawMode::PassThrough => {
                    ENABLE_PROCESSED_INPUT | ENABLE_LINE_INPUT | ENABLE_ECHO_INPUT
                }
                RawMode::KeepSignals => ENABLE_LINE_INPUT | ENABLE_ECHO_INPUT,
            };
            Termios { mode: (self.mode & !clear) | ENABLE_VIRTUAL_TERMINAL_INPUT }
        }
        #[cfg(target_os = "macos")]
        {
            const BRKINT: u64 = 0x0002;
            const PARMRK: u64 = 0x0008;
            const ISTRIP: u64 = 0x0020;
            const INLCR: u64 = 0x0040;
            const IGNCR: u64 = 0x0080;
            const ICRNL: u64 = 0x0100;
            const IXON: u64 = 0x0200;

            const ECHO: u64 = 0x0008;
            const ECHONL: u64 = 0x0010;
            const ISIG: u64 = 0x0080;
            const ICANON: u64 = 0x0100;
            const IEXTEN: u64 = 0x0400;

            const VMIN: usize = 16;
            const VTIME: usize = 17;

            let mut out = self;
            out.c_iflag &= !(BRKINT | PARMRK | ISTRIP | INLCR | IGNCR | ICRNL | IXON);
            let lmask = match mode {
                RawMode::PassThrough => ECHO | ECHONL | ICANON | IEXTEN | ISIG,
                RawMode::KeepSignals => ECHO | ECHONL | ICANON | IEXTEN,
            };
            out.c_lflag &= !lmask;
            if let Some(slot) = out.c_cc.get_mut(VMIN) {
                *slot = 1;
            }
            if let Some(slot) = out.c_cc.get_mut(VTIME) {
                *slot = 0;
            }
            out
        }
        #[cfg(all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64")))]
        {
            const BRKINT: u32 = 0o000_002;
            const PARMRK: u32 = 0o000_010;
            const ISTRIP: u32 = 0o000_040;
            const INLCR: u32 = 0o000_100;
            const IGNCR: u32 = 0o000_200;
            const ICRNL: u32 = 0o000_400;
            const IXON: u32 = 0o002_000;

            const ISIG: u32 = 0o000_001;
            const ICANON: u32 = 0o000_002;
            const ECHO: u32 = 0o000_010;
            const ECHONL: u32 = 0o000_100;
            const IEXTEN: u32 = 0o100_000;

            const VTIME: usize = 5;
            const VMIN: usize = 6;

            let mut out = self;
            out.c_iflag &= !(BRKINT | PARMRK | ISTRIP | INLCR | IGNCR | ICRNL | IXON);
            let lmask = match mode {
                RawMode::PassThrough => ECHO | ECHONL | ICANON | IEXTEN | ISIG,
                RawMode::KeepSignals => ECHO | ECHONL | ICANON | IEXTEN,
            };
            out.c_lflag &= !lmask;
            if let Some(slot) = out.c_cc.get_mut(VMIN) {
                *slot = 1;
            }
            if let Some(slot) = out.c_cc.get_mut(VTIME) {
                *slot = 0;
            }
            out
        }
    }
}

/// RAII guard that switches a TTY descriptor into raw input mode and restores its original
/// [`Termios`] settings on [`TermiosGuard::restore`] or [`Drop`].
#[derive(Debug)]
pub struct TermiosGuard {
    fd: Fd,
    saved: Termios,
    restored: bool,
}

impl TermiosGuard {
    /// Saves `fd`'s current `termios` and applies raw mode (`mode`). Fails loudly if `fd` is not
    /// a TTY or the kernel refuses the ioctl.
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub fn enter_raw(fd: Fd, mode: RawMode) -> Result<TermiosGuard, TtyError> {
        let saved = get_termios(fd)?;
        #[cfg(any(
            target_os = "macos",
            target_os = "windows",
            all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64"))
        ))]
        {
            let raw = saved.to_raw(mode);
            set_termios(fd, &raw)?;
            Ok(TermiosGuard { fd, saved, restored: false })
        }
        #[cfg(not(any(
            target_os = "macos",
            target_os = "windows",
            all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64"))
        )))]
        {
            let _ = (saved, mode);
            Err(unsupported("enter_raw"))
        }
    }

    /// The descriptor guarded by this handle.
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub const fn fd(&self) -> Fd {
        self.fd
    }

    /// The saved original `termios` snapshot (for emergency / signal-handler restore paths).
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub const fn saved(&self) -> &Termios {
        &self.saved
    }

    /// Restores the saved settings immediately, retrying one interrupted ioctl.
    /// Subsequent calls and Drop are no-ops.
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub fn restore(&mut self) -> Result<(), TtyError> {
        if self.restored {
            return Ok(());
        }
        self.restored = true;
        match set_termios(self.fd, &self.saved) {
            Err(TtyError::Os { errno: Errno::Intr, .. }) => set_termios(self.fd, &self.saved),
            result => result,
        }
    }
}

impl Drop for TermiosGuard {
    fn drop(&mut self) {
        if let Err(_error) = self.restore() {
            // restore already retries EINTR. Only explicit restore can report a failure.
        }
    }
}

#[cfg(not(any(
    target_os = "macos",
    all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64"))
)))]
#[blaze::noalloc]
#[blaze::nopanic]
const fn unsupported(operation: &'static str) -> TtyError {
    TtyError::Unsupported(Unbuilt { operation, target: "non-unix" })
}

#[cfg(target_os = "windows")]
#[blaze::noalloc]
#[blaze::nopanic]
fn win_std_handle(fd: Fd) -> Result<crate::windows::Handle, TtyError> {
    let stream = match fd.raw() {
        0 => crate::windows::console::StdStream::Input,
        1 => crate::windows::console::StdStream::Output,
        2 => crate::windows::console::StdStream::Error,
        _ => return Err(TtyError::Os { op: "GetStdHandle", errno: Errno::BadF }),
    };
    match crate::windows::console::std_handle(stream) {
        Ok(Some(h)) => Ok(h),
        Ok(None) => Err(TtyError::Os { op: "GetStdHandle", errno: Errno::NoTty }),
        Err(err) => Err(TtyError::Os { op: "GetStdHandle", errno: err.to_errno() }),
    }
}

/// Reads the terminal window size of `fd` (`ioctl(TIOCGWINSZ)` on Unix,
/// `GetConsoleScreenBufferInfo` on Windows).
#[blaze::noalloc]
#[blaze::nopanic]
pub fn get_winsize(fd: Fd) -> Result<WindowSize, TtyError> {
    #[cfg(target_os = "macos")]
    {
        crate::macos::window_size(fd).map_err(|errno| TtyError::Os { op: "TIOCGWINSZ", errno })
    }
    #[cfg(all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64")))]
    {
        crate::linux::window_size(fd).map_err(|errno| TtyError::Os { op: "TIOCGWINSZ", errno })
    }
    #[cfg(target_os = "windows")]
    {
        let stream = match fd.raw() {
            0 => crate::windows::console::StdStream::Input,
            1 => crate::windows::console::StdStream::Output,
            2 => crate::windows::console::StdStream::Error,
            _ => return Err(TtyError::Os { op: "GetConsoleScreenBufferInfo", errno: Errno::BadF }),
        };
        match crate::windows::console::window_size(stream) {
            Ok(Some(size)) => Ok(size),
            Ok(None) => Err(TtyError::Os { op: "GetConsoleScreenBufferInfo", errno: Errno::NoTty }),
            Err(err) => Err(TtyError::Os { op: "GetConsoleScreenBufferInfo", errno: err.to_errno() }),
        }
    }
    #[cfg(not(any(
        target_os = "macos",
        target_os = "windows",
        all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64"))
    )))]
    {
        let _ = fd;
        Err(unsupported("get_winsize"))
    }
}

/// Updates the terminal / PTY window size of `fd` (`ioctl(TIOCSWINSZ)`), causing the kernel to
/// deliver `SIGWINCH` to the PTY's foreground process group when dimensions change.
#[blaze::noalloc]
#[blaze::nopanic]
pub fn set_winsize(fd: Fd, size: WindowSize) -> Result<(), TtyError> {
    #[cfg(target_os = "macos")]
    {
        /// `TIOCSWINSZ` (sys/ttycom.h): `_IOW('t', 103, struct winsize)`.
        const TIOCSWINSZ: core::ffi::c_ulong = 0x8008_7467;
        let mut ws = crate::types::Winsize {
            rows: size.rows,
            cols: size.cols,
            x_pixels: 0,
            y_pixels: 0,
        };
        // SAFETY: `TIOCSWINSZ` reads one live `struct winsize` and retains no pointer.
        let said = unsafe { crate::macos::cold::ioctl_ptr(fd.raw(), TIOCSWINSZ, core::ptr::addr_of_mut!(ws).cast()) };
        if said != 0 {
            return Err(TtyError::Os { op: "TIOCSWINSZ", errno: crate::posix::signal::errno() });
        }
        Ok(())
    }
    #[cfg(all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64")))]
    {
        /// `TIOCSWINSZ` (asm-generic/ioctls.h).
        const TIOCSWINSZ: core::ffi::c_ulong = 0x5414;
        let mut ws = crate::types::Winsize {
            rows: size.rows,
            cols: size.cols,
            x_pixels: 0,
            y_pixels: 0,
        };
        // SAFETY: `TIOCSWINSZ` reads one live `struct winsize` and retains no pointer.
        unsafe { crate::linux::fdctl::ioctl(fd, TIOCSWINSZ, core::ptr::addr_of_mut!(ws).cast()) }
            .map(|_| ())
            .map_err(|errno| TtyError::Os { op: "TIOCSWINSZ", errno })
    }
    #[cfg(not(any(
        target_os = "macos",
        all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64"))
    )))]
    {
        let _ = (fd, size);
        Err(unsupported("set_winsize"))
    }
}

/// Reads the current `termios` state of `fd`.
#[blaze::noalloc]
#[blaze::nopanic]
pub fn get_termios(fd: Fd) -> Result<Termios, TtyError> {
    #[cfg(target_os = "macos")]
    {
        /// `TIOCGETA` (sys/ttycom.h): `_IOR('t', 19, struct termios)`.
        const TIOCGETA: core::ffi::c_ulong = 0x4048_7413;
        let mut t = Termios::ZEROED;
        // SAFETY: `TIOCGETA` writes one 72-byte Darwin `struct termios` into `t`.
        let said = unsafe { crate::macos::cold::ioctl_ptr(fd.raw(), TIOCGETA, core::ptr::addr_of_mut!(t).cast()) };
        if said != 0 {
            return Err(TtyError::Os { op: "TIOCGETA", errno: crate::posix::signal::errno() });
        }
        Ok(t)
    }
    #[cfg(all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64")))]
    {
        /// `TCGETS` (asm-generic/ioctls.h).
        const TCGETS: core::ffi::c_ulong = 0x5401;
        let mut t = Termios::ZEROED;
        // SAFETY: `TCGETS` writes one 36-byte Linux kernel `struct termios` into `t`.
        unsafe { crate::linux::fdctl::ioctl(fd, TCGETS, core::ptr::addr_of_mut!(t).cast()) }
            .map(|_| t)
            .map_err(|errno| TtyError::Os { op: "TCGETS", errno })
    }
    #[cfg(target_os = "windows")]
    {
        let handle = win_std_handle(fd)?;
        let mut mode: crate::windows::console::CONSOLE_MODE = 0;
        // SAFETY: `mode` is a live `u32` written by `GetConsoleMode`.
        if !unsafe { crate::windows::console::GetConsoleMode(handle, core::ptr::addr_of_mut!(mode)) }.is_true() {
            let err = crate::windows::WinError::last();
            let code = err.code();
            let errno = if code == crate::windows::foundation::ERROR_INVALID_HANDLE
                || code == crate::windows::foundation::ERROR_INVALID_FUNCTION
            {
                Errno::NoTty
            } else {
                err.to_errno()
            };
            return Err(TtyError::Os { op: "GetConsoleMode", errno });
        }
        Ok(Termios { mode })
    }
    #[cfg(not(any(
        target_os = "macos",
        target_os = "windows",
        all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64"))
    )))]
    {
        let _ = fd;
        Err(unsupported("get_termios"))
    }
}

/// Applies `termios` immediately to `fd` (`TCSANOW` on Unix, `SetConsoleMode` on Windows).
/// On macOS, warm `crate::macos::cold::ioctl()` before using this in a signal handler.
#[blaze::noalloc]
#[blaze::nopanic]
pub fn set_termios(fd: Fd, termios: &Termios) -> Result<(), TtyError> {
    #[cfg(target_os = "macos")]
    {
        /// `TIOCSETA` (sys/ttycom.h): `_IOW('t', 20, struct termios)` (`TCSANOW`).
        const TIOCSETA: core::ffi::c_ulong = 0x8048_7414;
        let mut copy = *termios;
        // SAFETY: `TIOCSETA` reads one 72-byte Darwin `struct termios` and retains no pointer.
        let said = unsafe { crate::macos::cold::ioctl_ptr(fd.raw(), TIOCSETA, core::ptr::addr_of_mut!(copy).cast()) };
        if said != 0 {
            return Err(TtyError::Os { op: "TIOCSETA", errno: crate::posix::signal::errno() });
        }
        Ok(())
    }
    #[cfg(all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64")))]
    {
        /// `TCSETS` (asm-generic/ioctls.h, `TCSANOW`).
        const TCSETS: core::ffi::c_ulong = 0x5402;
        let mut copy = *termios;
        // SAFETY: `TCSETS` reads one 36-byte Linux kernel `struct termios` and retains no pointer.
        unsafe { crate::linux::fdctl::ioctl(fd, TCSETS, core::ptr::addr_of_mut!(copy).cast()) }
            .map(|_| ())
            .map_err(|errno| TtyError::Os { op: "TCSETS", errno })
    }
    #[cfg(target_os = "windows")]
    {
        let handle = win_std_handle(fd)?;
        // SAFETY: `handle` is a standard handle and `termios.mode` is a plain `CONSOLE_MODE` mask.
        if !unsafe { crate::windows::console::SetConsoleMode(handle, termios.mode) }.is_true() {
            return Err(TtyError::Os {
                op: "SetConsoleMode",
                errno: crate::windows::WinError::last().to_errno(),
            });
        }
        Ok(())
    }
    #[cfg(not(any(
        target_os = "macos",
        target_os = "windows",
        all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64"))
    )))]
    {
        let _ = (fd, termios);
        Err(unsupported("set_termios"))
    }
}

/// Allocates a new master/slave pseudo-terminal pair with `O_CLOEXEC` on both ends,
/// `O_NONBLOCK` on `master`, and `initial` window dimensions set via `TIOCSWINSZ`.
#[blaze::noalloc]
#[blaze::nopanic]
pub fn openpty(initial: WindowSize) -> Result<PtyPair, TtyError> {
    #[cfg(target_os = "macos")]
    {
        use crate::posix::io::{CWD, OpenFlags, openat, set_nonblocking};
        /// `TIOCPTYUNLK` (sys/ttycom.h): `_IO('t', 82)`.
        const TIOCPTYUNLK: core::ffi::c_ulong = 0x2000_7452;
        /// `TIOCPTYGNAME` (sys/ttycom.h): `_IOC(IOC_OUT, 't', 83, 128)`.
        const TIOCPTYGNAME: core::ffi::c_ulong = 0x4080_7453;
        /// `TIOCPTYGRANT` (sys/ttycom.h): `_IO('t', 84)`.
        const TIOCPTYGRANT: core::ffi::c_ulong = 0x2000_7454;

        let open_flags = OpenFlags::READ_WRITE
            .with(OpenFlags::NO_CONTROLLING_TTY)
            .with(OpenFlags::CLOSE_ON_EXEC);
        let master = openat(CWD, crate::Path::new(const { crate::cstr_from_nul(b"/dev/ptmx\0") }), open_flags, 0)
            .map_err(|errno| TtyError::Os { op: "open(/dev/ptmx)", errno })?;

        // SAFETY: `TIOCPTYGRANT` takes no argument pointer on a valid ptmx master fd.
        if unsafe { crate::macos::cold::ioctl_ptr(master.fd().raw(), TIOCPTYGRANT, core::ptr::null_mut()) } != 0 {
            return Err(TtyError::Os { op: "TIOCPTYGRANT", errno: crate::posix::signal::errno() });
        }
        // SAFETY: `TIOCPTYUNLK` takes no argument pointer on a valid ptmx master fd.
        if unsafe { crate::macos::cold::ioctl_ptr(master.fd().raw(), TIOCPTYUNLK, core::ptr::null_mut()) } != 0 {
            return Err(TtyError::Os { op: "TIOCPTYUNLK", errno: crate::posix::signal::errno() });
        }
        let mut raw_name = [0u8; 128];
        // SAFETY: `TIOCPTYGNAME` writes at most 128 bytes (NUL-terminated slave path) into `raw_name`.
        if unsafe { crate::macos::cold::ioctl_ptr(master.fd().raw(), TIOCPTYGNAME, raw_name.as_mut_ptr().cast()) } != 0 {
            return Err(TtyError::Os { op: "TIOCPTYGNAME", errno: crate::posix::signal::errno() });
        }
        let mut nul_at = 0usize;
        while let Some(&b) = raw_name.get(nul_at) {
            if b == 0 {
                break;
            }
            nul_at = nul_at.wrapping_add(1);
        }
        let Some(name_bytes) = raw_name.get(..nul_at) else {
            return Err(TtyError::Os { op: "TIOCPTYGNAME", errno: Errno::Inval });
        };
        if name_bytes.is_empty() || nul_at >= raw_name.len() {
            return Err(TtyError::Os { op: "TIOCPTYGNAME", errno: Errno::Inval });
        }
        let mut path_buf = [0u8; 128];
        let slave_path = crate::Path::in_buffer(name_bytes, &mut path_buf)
            .map_err(|errno| TtyError::Os { op: "pty-slave-path", errno })?;
        let slave = openat(CWD, slave_path, open_flags, 0)
            .map_err(|errno| TtyError::Os { op: "open(pty-slave)", errno })?;

        set_winsize(master.fd(), initial)?;
        set_nonblocking(master.fd(), true)
            .map_err(|errno| TtyError::Os { op: "set_nonblocking(pty-master)", errno })?;
        Ok(PtyPair { master, slave })
    }
    #[cfg(all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64")))]
    {
        use crate::linux::{CWD, OpenFlags, fdctl, openat};
        /// `TIOCSPTLCK` (asm-generic/ioctls.h): `_IOW('T', 0x31, int)`.
        const TIOCSPTLCK: core::ffi::c_ulong = 0x4004_5431;
        /// `TIOCGPTPEER` (asm-generic/ioctls.h, Linux >= 4.13): `_IO('T', 0x41)`.
        const TIOCGPTPEER: core::ffi::c_ulong = 0x5441;

        let open_flags = OpenFlags::READ_WRITE
            .with(OpenFlags::NO_CONTROLLING_TTY)
            .with(OpenFlags::CLOSE_ON_EXEC);
        let master = openat(CWD, crate::Path::new(const { crate::cstr_from_nul(b"/dev/ptmx\0") }), open_flags, 0)
            .map_err(|errno| TtyError::Os { op: "open(/dev/ptmx)", errno })?;

        let mut unlock: core::ffi::c_int = 0;
        // SAFETY: `TIOCSPTLCK` reads one live `c_int` (`0` = unlock slave) and retains no pointer.
        unsafe { fdctl::ioctl(master.fd(), TIOCSPTLCK, core::ptr::addr_of_mut!(unlock).cast()) }
            .map_err(|errno| TtyError::Os { op: "TIOCSPTLCK", errno })?;

        // SAFETY: `TIOCGPTPEER` interprets its third argument as `open(2)` flags (an integer,
        // not a pointer) and returns a newly opened slave file descriptor.
        let slave_raw = unsafe {
            let flags = crate::u32_to_usize(open_flags.bits());
            fdctl::ioctl(master.fd(), TIOCGPTPEER, core::ptr::without_provenance_mut::<core::ffi::c_void>(flags))
        }
        .map_err(|errno| TtyError::Os { op: "TIOCGPTPEER", errno })?;
        // SAFETY: `TIOCGPTPEER` returned a newly opened owned descriptor.
        let slave = unsafe { OwnedFd::from_raw(slave_raw) };

        set_winsize(master.fd(), initial)?;
        fdctl::set_nonblocking(master.fd(), true)
            .map_err(|errno| TtyError::Os { op: "set_nonblocking(pty-master)", errno })?;
        Ok(PtyPair { master, slave })
    }
    #[cfg(not(any(
        target_os = "macos",
        all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64"))
    )))]
    {
        let _ = initial;
        Err(unsupported("openpty"))
    }
}

#[cfg(all(test, target_os = "macos"))]
mod tests {
    use super::Termios;

    #[test]
    fn darwin_termios_layout_and_ioctls_match_libc() {
        assert_eq!(core::mem::size_of::<Termios>(), core::mem::size_of::<libc::termios>());
        assert_eq!(0x8008_7467u64, u64::from(libc::TIOCSWINSZ));
        assert_eq!(0x4048_7413u64, u64::from(libc::TIOCGETA));
        assert_eq!(0x8048_7414u64, u64::from(libc::TIOCSETA));
        assert_eq!(0x2000_7452u64, u64::from(libc::TIOCPTYUNLK));
        assert_eq!(0x4080_7453u64, u64::from(libc::TIOCPTYGNAME));
        assert_eq!(0x2000_7454u64, u64::from(libc::TIOCPTYGRANT));
    }

    /// Real OS PTY allocation (`/dev/ptmx`) requires device access outside the default Seatbelt
    /// test profile; using the canonical `blaze_sim::Kind::Process` leaf (`kind_process`) runs
    /// this OS-level round-trip test without widening the sandbox for normal unit tests (Rule 9).
    mod openpty_and_set_winsize_round_trip {
        use super::super::{
            Errno, RawMode, TermiosGuard, WindowSize, get_termios, get_winsize, openpty, set_winsize,
        };
        use crate::posix::io::{OpenFlags, close_on_exec, read, status_flags, write};
        use crate::test_support::ok;

        #[test]
        fn kind_process() {
            let initial = WindowSize { cols: 112, rows: 34 };
            let pty = ok(openpty(initial));

            assert!(crate::macos::is_terminal(pty.master.fd()));
            assert!(crate::macos::is_terminal(pty.slave.fd()));
            assert!(ok(close_on_exec(pty.master.fd())));
            assert!(ok(close_on_exec(pty.slave.fd())));
            let master_flags = ok(status_flags(pty.master.fd()));
            assert_ne!(master_flags.bits() & OpenFlags::NONBLOCK.bits(), 0, "master PTY must be non-blocking");

            assert_eq!(ok(get_winsize(pty.master.fd())), initial);
            assert_eq!(ok(get_winsize(pty.slave.fd())), initial);

            let resized = WindowSize { cols: 88, rows: 20 };
            ok(set_winsize(pty.master.fd(), resized));
            assert_eq!(ok(get_winsize(pty.slave.fd())), resized);

            // Verify slave -> master non-blocking byte transport works cleanly.
            let payload = b"hello split-pane\n";
            let wrote = ok(write(pty.slave.fd(), payload));
            assert_eq!(wrote, payload.len());
            let mut buf = [0u8; 64];
            let mut got = std::vec::Vec::new();
            for _ in 0..16 {
                match read(pty.master.fd(), &mut buf) {
                    Ok(n) if n > 0 => got.extend_from_slice(&buf[..n]),
                    Ok(_) | Err(Errno::Again) => break,
                    Err(e) => panic!("unexpected PTY read error: {e:?}"),
                }
            }
            // Slave OPOST|ONLCR translates `\n` to `\r\n` by default.
            assert_eq!(got.as_slice(), b"hello split-pane\r\n");

            // Verify TermiosGuard enters raw mode and restores original termios on drop.
            let orig = ok(get_termios(pty.slave.fd()));
            {
                let guard = ok(TermiosGuard::enter_raw(pty.slave.fd(), RawMode::PassThrough));
                let cur = ok(get_termios(pty.slave.fd()));
                assert_eq!(cur.c_lflag & 0x0100, 0, "ICANON must be cleared in raw mode");
                assert_eq!(cur.c_lflag & 0x0008, 0, "ECHO must be cleared in raw mode");
                assert_eq!(cur.c_lflag & 0x0080, 0, "ISIG must be cleared in PassThrough");
                assert_eq!(cur.c_oflag, orig.c_oflag, "c_oflag must be preserved");
                assert_eq!(*guard.saved(), orig);
            }
            let after = ok(get_termios(pty.slave.fd()));
            // XNU sets transient `PENDIN` (`0x2000_0000`) when transitioning `ICANON` back on.
            const DARWIN_PENDIN: u64 = 0x2000_0000;
            assert_eq!(after.c_iflag, orig.c_iflag);
            assert_eq!(after.c_oflag, orig.c_oflag);
            assert_eq!(after.c_cflag, orig.c_cflag);
            assert_eq!(after.c_lflag & !DARWIN_PENDIN, orig.c_lflag & !DARWIN_PENDIN);
            assert_eq!(after.c_cc, orig.c_cc);
            assert_eq!(after.c_ispeed, orig.c_ispeed);
            assert_eq!(after.c_ospeed, orig.c_ospeed);
        }
    }
}

/// Prepare in the parent. Resolving ioctl here keeps dyld out of the forked child.
#[cfg(target_os = "macos")]
pub struct TerminalSession {
    capacity: usize,
}

#[cfg(target_os = "macos")]
impl TerminalSession {
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub fn prepare() -> Result<Self, Errno> {
        use crate::posix::thread::{getpid, proc_fd_list_capacity};
        let _ = crate::macos::cold::ioctl();
        Ok(Self { capacity: proc_fd_list_capacity(getpid())? })
    }

    /// Number of proc_fdinfo records needed, with libproc's slack for concurrent opens.
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub const fn capacity(&self) -> usize {
        self.capacity
    }

    /// After fork with the slave on 0, 1 and 2. Keep the exec-error pipe usable
    /// until exec succeeds. List the child's own descriptors so opens by other
    /// threads between prepare and fork cannot slip through.
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub fn enter(&self, scratch: &mut [crate::posix::thread::proc_fdinfo]) -> Result<(), Errno> {
        use crate::posix::{io, signal, thread};
        let pid = thread::new_session()?;
        // Darwin sys/ttycom.h, _IO('t', 97).
        const TIOCSCTTY: core::ffi::c_ulong = 0x2000_7461;
        // SAFETY: TIOCSCTTY ignores the argument, and ioctl was resolved in prepare.
        if unsafe { crate::macos::cold::ioctl_ptr(0, TIOCSCTTY, core::ptr::null_mut()) } != 0 {
            return Err(signal::errno());
        }
        let count = thread::proc_list_fds(pid, scratch)?;
        if count < 3 || count >= scratch.len() {
            return Err(Errno::Overflow);
        }
        let mut entries = scratch.get(..count).ok_or(Errno::Overflow)?;
        while let Some((entry, rest)) = entries.split_first() {
            entries = rest;
            if entry.proc_fd > 2 {
                io::set_close_on_exec(Fd::new(entry.proc_fd), true)?;
            }
        }
        // Darwin signal.h: 1 through NSIG - 1, except the two immutable actions.
        let mut number = 1_i32;
        while number < 32 {
            if number != signal::SIGKILL && number != signal::SIGSTOP {
                signal::reset_default(number)?;
            }
            number = number.wrapping_add(1);
        }
        signal::set_mask(signal::SIG_SETMASK, &signal::SIGSET_EMPTY)?;
        Ok(())
    }
}
