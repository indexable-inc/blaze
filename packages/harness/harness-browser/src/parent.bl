//! The host lives only as long as its daemon: a kqueue `EVFILT_PROC` / `NOTE_EXIT` on `HARNESS_DAEMON_PID`, waited on by
//! one named thread, which asks the UI thread to quit when it fires.
use blaze_sys::posix::io::{self, Filter, Kevent, KeventFlags, NoteFlags};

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

/// Keep the last errno on a signal storm.
fn retry_interrupted<T>(mut call: impl FnMut() -> Result<T, blaze_sys::Errno>) -> std::io::Result<T> {
    let mut remaining = 10_000;
    loop {
        remaining -= 1;
        match call() {
            Ok(value) => return Ok(value),
            Err(blaze_sys::Errno::Intr) if remaining > 0 => continue,
            Err(error) => return Err(std::io::Error::from_raw_os_error(i32::from(error.raw()))),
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
    let kq = retry_interrupted(io::kqueue).map_err(|error| WatchError::Kqueue { pid, error })?;
    retry_interrupted(|| io::set_close_on_exec(kq.fd(), true))
        .map_err(|error| WatchError::CloseOnExec { pid, error })?;
    let change = Kevent {
        ident: usize::try_from(pid).map_err(|error| WatchError::PidWidth { pid, error })?,
        filter: Filter::PROC,
        flags: KeventFlags::ADD.with(KeventFlags::ONESHOT),
        fflags: NoteFlags::EXIT,
        data: 0,
        udata: 0,
    };
    // Repeating EV_ADD updates the same watch.
    retry_interrupted(|| io::kevent(kq.fd(), &[change], &mut [], None))
        .map_err(|error| WatchError::Register { pid, error })?;
    std::thread::Builder::new()
        .name("harness-browser.parent-watch".into())
        .spawn(move || {
            // Waits for: the daemon (pid) to exit. Ends when it does, or when kevent fails (which also quits: a host
            // that cannot tell when its daemon is gone must not outlive it). EINTR passes are bounded.
            let mut out = [change];
            let event = retry_interrupted(|| io::kevent(kq.fd(), &[], &mut out, None));
            let [out] = out;
            let why = blaze_text::text_in(alloc, |o| match event {
                Ok(1) if out.flags.contains(KeventFlags::ERROR) => {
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

#[test]
fn daemon_watch_retries_only_interruptions_and_stops_at_the_limit() {
    let mut calls = 0;
    let result = retry_interrupted(|| {
        calls += 1;
        if calls < 3 { Err(blaze_sys::Errno::Intr) } else { Ok(7) }
    });
    assert_eq!(result.ok(), Some(7));
    assert_eq!(calls, 3);

    for (error, limit) in [(blaze_sys::Errno::Intr, 10_000), (blaze_sys::Errno::Io, 1)] {
        calls = 0;
        let result = retry_interrupted::<()>(|| {
            calls += 1;
            Err(error)
        });
        assert_eq!(calls, limit);
        assert_eq!(result.err().and_then(|e| e.raw_os_error()), Some(i32::from(error.raw())));
    }
}
