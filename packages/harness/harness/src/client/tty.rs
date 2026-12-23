//! The stream attached to a daemon session carries PTY bytes in both directions.
use blaze_sys::{Fd, Path, posix::io, tty::{self, RawMode, Termios, TtyError}};

use crate::err::Result;

/// Keep the controlling terminal open through restoration when stdin is a pipe.
pub fn controlling_terminal() -> Result<Option<io::OwnedFd>> {
    if blaze_sys::macos::is_terminal(Fd::new(0)) {
        return Ok(None);
    }
    let flags = io::OpenFlags::READ_WRITE.with(io::OpenFlags::CLOSE_ON_EXEC);
    Ok(Some(io::open(Path::new(c"/dev/tty"), flags, 0)?))
}

/// Darwin cfmakeraw also disables output translation, parity and local editing
/// flags that the raw input mode deliberately preserves.
fn passthrough(saved: Termios) -> Termios {
    const IGNPAR: u64 = 4;
    const INPCK: u64 = 0x10;
    const IXOFF: u64 = 0x400;
    const IMAXBEL: u64 = 0x2000;
    const IGNBRK: u64 = 1;
    const OPOST: u64 = 1;
    const ECHOE: u64 = 2;
    const ECHOK: u64 = 4;
    const TOSTOP: u64 = 0x0040_0000;
    const PENDIN: u64 = 0x2000_0000;
    const NOFLSH: u64 = 0x8000_0000;
    const PARENB: u64 = 0x1000;
    const CS8: u64 = 0x300;
    const CREAD: u64 = 0x800;

    let mut mode = saved.to_raw(RawMode::PassThrough);
    mode.c_iflag &= !(IGNPAR | INPCK | IXOFF | IMAXBEL);
    mode.c_iflag |= IGNBRK;
    mode.c_oflag &= !OPOST;
    mode.c_lflag &= !(ECHOE | ECHOK | TOSTOP | PENDIN | NOFLSH);
    mode.c_cflag = (mode.c_cflag & !PARENB) | CS8 | CREAD;
    mode
}

pub fn enter(fd: Fd) -> Result<Termios, TtyError> {
    let saved = tty::get_termios(fd)?;
    tty::set_termios(fd, &passthrough(saved))?;
    Ok(saved)
}

#[cfg(test)]
#[test]
fn raw_pty_preserves_bytes_and_restores_settings() -> Result<()> {
    let pty = tty::openpty(blaze_sys::WindowSize { cols: 80, rows: 24 })?;
    let fd = pty.slave.fd();
    let original = tty::get_termios(fd)?;
    let saved = enter(fd)?;
    let raw = tty::get_termios(fd)?;
    tty::set_termios(fd, &saved)?;
    assert_eq!(tty::get_termios(fd)?, original);
    assert_eq!(raw.c_oflag & 1, 0); // no LF → CRLF
    assert_eq!(raw.c_lflag & 0x188, 0); // no echo, signals or line buffering
    assert_eq!(raw.c_iflag & 0x300, 0); // no CR → LF or software flow control
    Ok(())
}

#[cfg(test)]
#[test]
fn switch_to_alternate_screen_and_back() -> Result<()> {
    let mut bytes = [0u8; 16];
    let mut out = bytes.as_mut_slice();
    super::switch_screen(&mut out, super::ENTER)?;
    super::switch_screen(&mut out, super::LEAVE)?;
    assert_eq!(&bytes, b"\x1b[?1049h\x1b[?1049l");
    Ok(())
}
