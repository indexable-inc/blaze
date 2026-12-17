//! The host lives only as long as its daemon: a kqueue `EVFILT_PROC` / `NOTE_EXIT` on `HARNESS_DAEMON_PID`, waited on by
//! one named thread, which asks the UI thread to quit when it fires.
//!
//! A thin driver over libc's kqueue: bstd has no process watch (the gap in the report).
use std::os::fd::{AsRawFd, FromRawFd, OwnedFd};

use blaze_text::{Put, PutDisplay, Show, Writes};

use crate::host::{Al, Cmd, Poster};

/// What the watch refused, naming the pid.
pub enum WatchError {
    InvalidPid { pid: i32 },
    PidWidth { pid: i32, error: core::num::TryFromIntError },
    Kqueue { pid: i32, error: std::io::Error },
    CloseOnExec { pid: i32, error: std::io::Error },
    Register { pid: i32, error: std::io::Error },
    Spawn { pid: i32, error: std::io::Error },
}

impl Show for WatchError {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match self {
            Self::InvalidPid { pid } => out.str("HARNESS_DAEMON_PID must be positive, got ").int(*pid),
            Self::PidWidth { pid, error } => out.str("daemon pid ").int(*pid).str(" cannot fit kevent.ident: ").put_display(error),
            Self::Kqueue { pid, error } => out.str("kqueue() for watching the daemon (pid ").int(*pid).str("): ").put_display(error),
            Self::CloseOnExec { pid, error } => out.str("fcntl(FD_CLOEXEC) on daemon watch (pid ").int(*pid).str("): ").put_display(error),
            Self::Register { pid, error } => out
                .str("watching the daemon HARNESS_DAEMON_PID=")
                .int(*pid)
                .str(" (kevent EVFILT_PROC NOTE_EXIT): ")
                .put_display(error)
                .str(" (ESRCH: that process is gone)"),
            Self::Spawn { pid, error } => out.str("spawning the thread that watches the daemon (pid ").int(*pid).str("): ").put_display(error),
        };
    }
}

/// All watch operations return a negative value on error. Keep the last errno on a signal storm.
fn retry_interrupted(mut call: impl FnMut() -> i32) -> std::io::Result<i32> {
    let mut remaining = 10_000;
    loop {
        let n = call();
        if n >= 0 {
            return Ok(n);
        }
        let error = std::io::Error::last_os_error();
        remaining -= 1;
        if error.kind() != std::io::ErrorKind::Interrupted || remaining == 0 {
            return Err(error);
        }
    }
}

/// Register the watch now (so a pid already gone is a startup error, not a silent host that never exits) and start the
/// thread that waits on it; its quit goes to `poster`.
///
/// # Errors
/// Invalid pid, descriptor setup or registration failed, or the thread could not be spawned.
pub fn watch(pid: i32, poster: Poster, alloc: Al) -> Result<(), WatchError> {
    if pid <= 0 {
        return Err(WatchError::InvalidPid { pid });
    }
    // SAFETY: kqueue takes no arguments and returns a new descriptor on success.
    let kq = retry_interrupted(|| unsafe { libc::kqueue() }).map_err(|error| WatchError::Kqueue { pid, error })?;
    // SAFETY: kqueue returned a fresh nonnegative fd. Transfer sole ownership to the watch thread on spawn.
    let kq = unsafe { OwnedFd::from_raw_fd(kq) };
    // SAFETY: kq owns the fresh descriptor and F_SETFD takes an int flag argument.
    retry_interrupted(|| unsafe { libc::fcntl(kq.as_raw_fd(), libc::F_SETFD, libc::FD_CLOEXEC) })
        .map_err(|error| WatchError::CloseOnExec { pid, error })?;
    let change = libc::kevent {
        ident: libc::uintptr_t::try_from(pid).map_err(|error| WatchError::PidWidth { pid, error })?,
        filter: libc::EVFILT_PROC,
        flags: libc::EV_ADD | libc::EV_ONESHOT,
        fflags: libc::NOTE_EXIT,
        data: 0,
        udata: core::ptr::null_mut(),
    };
    // SAFETY: one live change, no events out, no timeout. Repeating EV_ADD updates the same watch.
    retry_interrupted(|| unsafe { libc::kevent(kq.as_raw_fd(), &change, 1, core::ptr::null_mut(), 0, core::ptr::null()) })
        .map_err(|error| WatchError::Register { pid, error })?;
    std::thread::Builder::new()
        .name("harness-browser.parent-watch".into())
        .spawn(move || {
            // Waits for: the daemon (pid) to exit. Ends when it does, or when kevent fails (which also quits: a host
            // that cannot tell when its daemon is gone must not outlive it). EINTR passes are bounded.
            let mut out = libc::kevent { ident: 0, filter: 0, flags: 0, fflags: 0, data: 0, udata: core::ptr::null_mut() };
            // SAFETY: the thread owns kq, with no changes and one exclusive event output for each wait.
            let event = retry_interrupted(|| unsafe { libc::kevent(kq.as_raw_fd(), core::ptr::null(), 0, &mut out, 1, core::ptr::null()) });
            let why = blaze_text::text_in(alloc, |o| match event {
                Ok(1) if out.flags & libc::EV_ERROR != 0 => {
                    let error = i32::try_from(out.data)
                        .map(std::io::Error::from_raw_os_error)
                        .unwrap_or_else(|_| std::io::ErrorKind::InvalidData.into());
                    o.str("daemon watch (pid ").int(pid).str(") reported EV_ERROR: ").put_display(&error)
                }
                Ok(1) => o.str("the daemon (pid ").int(pid).str(") exited"),
                Ok(n) => o.str("waiting on the daemon (pid ").int(pid).str(") returned an unexpected event count: ").int(n),
                Err(error) => o.str("waiting on the daemon (pid ").int(pid).str(") failed: ").put_display(&error),
            });
            eprintln!("harness-browser: quitting: {}", why.as_str());
            poster.post(Cmd::Quit { why });
        })
        .map(drop)
        .map_err(|error| WatchError::Spawn { pid, error })
}
