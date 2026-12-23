//! macOS adapter between an existing std Command and Blaze's PTY descriptors.
//! All work that can allocate, including descriptor scratch, precedes fork.
#![cfg(target_os = "macos")]

use blaze_sys::{Errno, Fd, WindowSize, posix, tty};
use std::fs::File;
use std::io::{self, Write};
use std::os::fd::{AsRawFd, FromRawFd};
use std::os::unix::process::CommandExt;
use std::process::{Child, Command};

fn os(error: Errno) -> io::Error {
    io::Error::from_raw_os_error(i32::from(error.raw()))
}

fn file(fd: posix::io::OwnedFd) -> File {
    // SAFETY: into_raw transfers the descriptor's only owner to File.
    unsafe { File::from_raw_fd(fd.into_raw()) }
}

pub struct Master(File);

impl Master {
    pub fn resize(&self, size: WindowSize) -> Result<(), tty::TtyError> {
        tty::set_winsize(Fd::new(self.0.as_raw_fd()), size)
    }

    /// A PTY has no half-close. Terminate a partial line and then send the
    /// current VEOF character, unless disabled (_POSIX_VDISABLE on Darwin).
    pub fn send_eof(&mut self) -> io::Result<()> {
        let mode = tty::get_termios(Fd::new(self.0.as_raw_fd())).map_err(io::Error::other)?;
        let eof = mode.c_cc[0];
        if eof != 0xff {
            self.0.write_all(&[b'\n', eof])?;
        }
        Ok(())
    }
}

pub struct Session {
    pub child: Child,
    pub master: Master,
    pub reader: File,
    pub writer: File,
}

/// Start in a fresh session with a controlling terminal on all standard
/// streams, default signals and no other descriptors surviving exec.
/// Consume the command so neither the slave nor the hook survives this call.
pub fn spawn(mut command: Command, size: WindowSize) -> io::Result<Session> {
    let pair = tty::openpty(size).map_err(io::Error::other)?;
    posix::io::set_nonblocking(pair.master.fd(), false).map_err(os)?;
    let master = Master(file(pair.master));
    let reader = master.0.try_clone()?;
    let writer = master.0.try_clone()?;
    let slave = file(pair.slave);
    command.stdin(slave.try_clone()?).stdout(slave.try_clone()?).stderr(slave);
    let session = tty::TerminalSession::prepare().map_err(os)?;
    let mut scratch = Vec::new();
    scratch.try_reserve_exact(session.capacity()).map_err(io::Error::other)?;
    scratch.resize(session.capacity(), posix::thread::proc_fdinfo::default());
    // SAFETY: enter uses only pre-resolved system calls and the child's own
    // preallocated scratch. from_raw_os_error stores a number without formatting.
    unsafe {
        command.pre_exec(move || session.enter(&mut scratch).map_err(os));
    }
    let child = command.spawn()?;
    Ok(Session { child, master, reader, writer })
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::io::Read;
    use std::os::unix::process::ExitStatusExt;

    #[test]
    fn isolated_terminal_and_signal_status() -> io::Result<()> {
        let extra = File::open("/dev/null")?;
        let fd = Fd::new(extra.as_raw_fd());
        let mut command = Command::new("/bin/sh");
        // Clear CLOEXEC only in the child, before the terminal setup runs.
        // SAFETY: fcntl on a live descriptor without allocation or locks.
        unsafe {
            command.pre_exec(move || posix::io::set_close_on_exec(fd, false).map_err(os));
        }
        command.arg("-c").arg(format!(
            "test -t 0 && test -t 1 && test -t 2 && test ! -e /dev/fd/{} && echo ready >/dev/tty && kill -PIPE $$",
            fd.raw()
        ));
        let mut session = spawn(command, WindowSize { cols: 80, rows: 24 })?;
        assert_eq!(session.child.wait()?.signal(), Some(posix::signal::SIGPIPE));
        let mut reply = [0; 5];
        session.reader.read_exact(&mut reply)?;
        assert_eq!(&reply, b"ready");
        Ok(())
    }

    #[test]
    fn exec_failure_reaches_parent() {
        let result = spawn(Command::new("/dev/null/missing"), WindowSize { cols: 80, rows: 24 });
        assert_eq!(result.err().and_then(|e| e.raw_os_error()), Some(i32::from(Errno::NotDir.raw())));
    }
}
