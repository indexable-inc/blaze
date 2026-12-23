//! Raw keyboard input and an alternate screen on macOS and Linux.
use std::fs::{File, OpenOptions};
use std::io::{self, IsTerminal, Read, Write};
use std::mem::MaybeUninit;
use std::os::fd::AsRawFd;
use std::os::unix::fs::OpenOptionsExt;

#[cfg(target_os = "macos")]
const O_NONBLOCK: i32 = 4;
#[cfg(target_os = "linux")]
const O_NONBLOCK: i32 = 0x800;
const TCSANOW: i32 = 0;

// Darwin and Linux termios fit in 256 bytes with at most u64 alignment.
// Keep padding opaque. Only libc ever reads fields.
type Settings = MaybeUninit<[u64; 32]>;

unsafe extern "C" {
    fn tcgetattr(fd: i32, settings: *mut Settings) -> i32;
    fn cfmakeraw(settings: *mut Settings);
    fn tcsetattr(fd: i32, action: i32, settings: *const Settings) -> i32;
}

pub struct Terminal {
    keyboard: File,
    saved: Settings,
}

impl Terminal {
    pub fn enter() -> io::Result<Self> {
        if !io::stdout().is_terminal() {
            return Err(io::Error::other("use --frames N for redirected output"));
        }
        // A separate open leaves the shell's file status flags alone.
        let keyboard = OpenOptions::new()
            .read(true)
            .custom_flags(O_NONBLOCK)
            .open("/dev/tty")?;
        let fd = keyboard.as_raw_fd();
        let mut saved = Settings::uninit();
        // SAFETY: saved is writable termios storage and keyboard owns fd.
        if unsafe(ffi) { tcgetattr(fd, &mut saved) } != 0 {
            return Err(io::Error::last_os_error());
        }
        let mut raw = saved;
        let guard = Self { keyboard, saved };
        // SAFETY: tcgetattr initialized the settings copied into raw.
        unsafe(ffi) {
            cfmakeraw(&mut raw);
            if tcsetattr(fd, TCSANOW, &raw) != 0 {
                return Err(io::Error::last_os_error());
            }
        }
        screen(b"\x1b[?1049h\x1b[?25l\x1b[2J")?;
        Ok(guard)
    }

    pub fn read(self, bytes: &mut [u8]) -> io::Result<usize> {
        let result = (&self.keyboard).read(mut bytes);
        match move result {
            Err(e) if matches!(e.kind(), io::ErrorKind::WouldBlock | io::ErrorKind::Interrupted) => {
                Ok(0)
            }
            Ok(0) => Err(io::ErrorKind::UnexpectedEof.into()),
            Ok(n) => Ok(n),
            Err(e) => Err(e),
        }
    }
}

fn screen(sequence: &[u8]) -> io::Result<()> {
    let mut out = io::stdout().lock();
    out.write_all(sequence)?;
    out.flush()
}

impl Drop for Terminal {
    fn drop(mut self) {
        // SAFETY: saved came from this still-open terminal. Restore input
        // first, even when stdout failed. Never panic during unwinding.
        while unsafe(ffi) { tcsetattr(self.keyboard.as_raw_fd(), TCSANOW, &self.saved) } != 0 {
            if io::Error::last_os_error().kind() != io::ErrorKind::Interrupted {
                break;
            }
        }
        let _ = screen(b"\x1b[?25h\x1b[?1049l");
    }
}
