//! The host lives only as long as its daemon: a kqueue `EVFILT_PROC` / `NOTE_EXIT` on `HARNESS_DAEMON_PID`, waited on by
//! one named thread, which asks the UI thread to quit when it fires.
//!
//! A thin driver over libc's kqueue: bstd has no process watch (the gap in the report).
use std::os::fd::{AsRawFd, FromRawFd, OwnedFd};

use blaze_text::{Put, PutDisplay, Show, Writes};

use crate::host::{Al, Cmd, Poster};

/// What the watch refused, naming the pid.
pub enum WatchError {
    Kqueue { pid: i32, error: std::io::Error },
    Register { pid: i32, error: std::io::Error },
    Spawn { pid: i32, error: std::io::Error },
}

impl Show for WatchError {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match self {
            Self::Kqueue { pid, error } => out.str("kqueue() for watching the daemon (pid ").int(*pid).str("): ").put_display(error),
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

/// Register the watch now (so a pid already gone is a startup error, not a silent host that never exits) and start the
/// thread that waits on it; its quit goes to `poster`.
///
/// # Errors
/// kqueue or kevent refused, or the thread could not be spawned, naming the pid.
pub fn watch(pid: i32, poster: Poster, alloc: Al) -> Result<(), WatchError> {
    // SAFETY: kqueue takes no arguments and returns a new descriptor on success.
    let kq = unsafe { libc::kqueue() };
    if kq < 0 {
        return Err(WatchError::Kqueue { pid, error: std::io::Error::last_os_error() });
    }
    // SAFETY: kqueue returned a fresh nonnegative fd. Transfer sole ownership to the watch thread on spawn.
    let kq = unsafe { OwnedFd::from_raw_fd(kq) };
    let change = libc::kevent {
        ident: pid as libc::uintptr_t,
        filter: libc::EVFILT_PROC,
        flags: libc::EV_ADD | libc::EV_ONESHOT,
        fflags: libc::NOTE_EXIT,
        data: 0,
        udata: core::ptr::null_mut(),
    };
    // SAFETY: one change, no events out, no timeout (registration does not wait).
    let r = unsafe { libc::kevent(kq.as_raw_fd(), &change, 1, core::ptr::null_mut(), 0, core::ptr::null()) };
    if r < 0 {
        let error = std::io::Error::last_os_error();
        return Err(WatchError::Register { pid, error });
    }
    std::thread::Builder::new()
        .name("harness-browser.parent-watch".into())
        .spawn(move || {
            // Waits for: the daemon (pid) to exit. Ends when it does, or when kevent fails (which also quits: a host
            // that cannot tell when its daemon is gone must not outlive it). EINTR passes are bounded.
            const MAX_INTERRUPTS: u32 = 10_000;
            let mut out = libc::kevent { ident: 0, filter: 0, flags: 0, fflags: 0, data: 0, udata: core::ptr::null_mut() };
            let why = 'wait: {
                for _ in 0..MAX_INTERRUPTS {
                    // SAFETY: one event out into a local, no timeout.
                    let n = unsafe { libc::kevent(kq.as_raw_fd(), core::ptr::null(), 0, &mut out, 1, core::ptr::null()) };
                    if n == 1 {
                        break 'wait blaze_text::text_in(alloc, |o| o.str("the daemon (pid ").int(pid).str(") exited"));
                    }
                    let e = std::io::Error::last_os_error();
                    if n < 0 && e.kind() == std::io::ErrorKind::Interrupted {
                        continue;
                    }
                    break 'wait blaze_text::text_in(alloc, |o| {
                        o.str("waiting on the daemon (pid ").int(pid).str(") failed: kevent returned ").int(n).str(": ").put_display(&e)
                    });
                }
                blaze_text::text_in(alloc, |o| o.str("waiting on the daemon (pid ").int(pid).str(") was interrupted ").int(MAX_INTERRUPTS).str(" times"))
            };
            eprintln!("harness-browser: quitting: {}", why.as_str());
            poster.post(Cmd::Quit { why });
        })
        .map(drop)
        .map_err(|error| WatchError::Spawn { pid, error })
}
