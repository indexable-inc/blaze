//! ONE unified, DRY, async-signal-safe command interrupt & cancellation home for every `blaze`
//! command (Rules 14, 15, 18, 30, 87).
//!
//! Replaces conflicting ad-hoc per-command `SIGINT`/`SIGTERM` setups (`Asked` vs `Held`):
//!
//! - **Sans-IO core ([`InterruptCore`])**: deterministic state transitions for 1st `SIGINT`,
//!   2nd `SIGINT`, `SIGTERM`, `SIGQUIT`, `SIGUSR1`/`SIGINFO`, and [`SignalMode::Command`] vs
//!   [`SignalMode::ForegroundChild`], unit-tested without OS signals (Rule 14).
//! - **[`CommandInterrupt`]**: installed ONCE at command entry in `blaze-cli`'s `main.rs`,
//!   holding the process-wide signal-holder lock shared with [`crate::run_signals`], a
//!   non-blocking close-on-exec self-pipe (`wake_fd`), and a bounded lock-free child PGID
//!   registry ([`MAX_CHILD_PGIDS`], Rule 18). Restores all prior signal dispositions on drop.
//! - **1st `SIGINT` / `SIGTERM` in [`SignalMode::Command`]**:
//!   - Records the stop signal into [`Requests`] (first stop wins).
//!   - Issues a 1-byte non-blocking write to the self-pipe `wake_fd` so every `poll()`
//!     (`Channel::wait_ready_or_wake`, `DeadlineFd::poll_events`, `test_drive`, `own_process`,
//!     `code_pool`) wakes in `< 1 ms`.
//!   - Sends `SIGTERM` to every registered child target (`-pgid` for `own_group` children,
//!     `+pid` for single-pid children) — 100% async-signal-safe.
//! - **2nd `SIGINT` in [`SignalMode::Command`]**:
//!   - If stderr TTY restore is armed, writes [`EMERGENCY_TTY_RESTORE`] directly to stderr (fd 2).
//!   - Sends `SIGKILL` to every registered child target (`-pgid` / `+pid`).
//!   - Restores `SIGINT` to `SIG_DFL`, unblocks `SIGINT` in the thread signal mask, and re-raises
//!     `SIGINT` so `blaze` NEVER hangs on double Ctrl-C.
//! - **[`ForegroundGuard`]**: RAII guard for `blaze run` while an interactive foreground child
//!   (`own_group: false`) executes (D103). Switches the active [`CommandInterrupt`] to
//!   [`SignalMode::ForegroundChild`] (the child receives Ctrl-C / Ctrl-\ directly in the
//!   foreground group; `SIGTERM` to the parent sets the foreground terminate flag and rings
//!   `wake_fd` so `own_process` / `run_loop` wakes in `< 1 ms` and runs [`crate::run_signals::Relay`]),
//!   and restores [`SignalMode::Command`] on drop. Because [`CommandInterrupt`] installs caught
//!   handlers (never `SIG_IGN`), POSIX `execve(2)` automatically resets `SIGINT`/`SIGQUIT` to
//!   `SIG_DFL` in the child — zero race window before or after spawn!
//! - **[`CancelToken`]**: cheap `Copy + Send + Sync` handle (`is_cancelled()`, `reason()`,
//!   `exit_code()`, `wake_fd()`, `requests()`, `register_child_pgid()`, `cancel()`).

use core::fmt;
use core::sync::atomic::{AtomicBool, AtomicI32, AtomicU8, AtomicU32, Ordering};
use core::time::Duration;

#[cfg(unix)]
use std::os::fd::{AsRawFd as _, OwnedFd, RawFd};

use crate::run_signals::{By, ParentSignals, Requests, SignalError};

/// Bounded lock-free table of active child process groups / PIDs tracked for signal propagation
/// and double-Ctrl-C `SIGKILL` cleanup (Rule 18).
pub const MAX_CHILD_PGIDS: usize = 256;

/// Async-signal-safe terminal restore sequence written directly to fd 2 on 2nd `SIGINT` when
/// stderr is a terminal (or explicitly enabled via [`CommandInterruptOpts::tty_restore`]):
/// leaves alt-screen (`\x1b[?1049l`), resets scroll region (`\x1b[r`), clears OSC 9;4 progress
/// (`\x1b]9;4;0\x07`), shows cursor (`\x1b[?25h`), and moves to a fresh line (`\r\n`).
pub const EMERGENCY_TTY_RESTORE: &[u8] = b"\x1b[?1049l\x1b[r\x1b]9;4;0\x07\x1b[?25h\r\n";

/// Signal handling mode for the active [`CommandInterrupt`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u8)]
pub enum SignalMode {
    /// Normal command execution (`check`, `build`, `test`, `warm-toolchain`, `gc`, `store`,
    /// `ci`, `prof`, `codemod`, and `run` before its interactive child starts):
    /// 1st `SIGINT` cancels immediately + signals children; 2nd `SIGINT` force-aborts.
    Command = 0,
    /// `blaze run` while its interactive foreground child (`own_group: false`) is executing
    /// (D103): `SIGINT` and `SIGQUIT` belong to the foreground child; `SIGTERM` to the parent
    /// wakes the run loop so [`crate::run_signals::Relay`] forwards `SIGTERM` with bounded grace.
    ForegroundChild = 1,
}

impl SignalMode {
    const fn from_u8(raw: u8) -> SignalMode {
        match raw & 1 {
            1 => SignalMode::ForegroundChild,
            _ => SignalMode::Command,
        }
    }
}

/// Sans-IO signal input for [`InterruptCore::on_signal`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SignalEvent {
    Interrupt,
    Terminate,
    Quit,
    User1,
    Info,
}

/// Sans-IO decision returned by [`InterruptCore::on_signal`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SignalDecision {
    /// Nothing to do in the parent (e.g. `SIGINT`/`SIGQUIT` while foreground child owns terminal).
    Ignore,
    /// Record a non-fatal status request (`SIGUSR1` / `SIGINFO`).
    Status(By),
    /// Set foreground-child `SIGTERM` relay flag and ring `wake_fd`.
    ForegroundTerminate,
    /// 1st stop signal in command mode: cancel command, ring `wake_fd`, send `SIGTERM` to tracked
    /// child PGIDs.
    CancelGraceful { by: By },
    /// 2nd (or subsequent) `SIGINT` in command mode: async-signal-safe terminal restore, `SIGKILL`
    /// tracked child PGIDs, restore `SIG_DFL`, unblock and re-raise `SIGINT`.
    ForceAbort,
}

/// Pure sans-IO state machine governing [`CommandInterrupt`] signal decisions (Rule 14).
#[derive(Clone, Copy, Debug)]
pub struct InterruptCore {
    mode: SignalMode,
    sigint_count: u32,
    stop: Option<By>,
}

impl InterruptCore {
    pub const fn new() -> InterruptCore {
        InterruptCore { mode: SignalMode::Command, sigint_count: 0, stop: None }
    }

    pub const fn mode(&self) -> SignalMode {
        self.mode
    }

    pub const fn stop(&self) -> Option<By> {
        self.stop
    }

    pub const fn sigint_count(&self) -> u32 {
        self.sigint_count
    }

    pub fn set_mode(&mut self, mode: SignalMode) {
        self.mode = mode;
    }

    pub fn on_signal(&mut self, event: SignalEvent) -> SignalDecision {
        match event {
            SignalEvent::User1 => SignalDecision::Status(By::User1),
            SignalEvent::Info => SignalDecision::Status(By::Info),
            SignalEvent::Quit => SignalDecision::Ignore,
            SignalEvent::Terminate => match self.mode {
                SignalMode::ForegroundChild => SignalDecision::ForegroundTerminate,
                SignalMode::Command => {
                    if self.stop.is_none() {
                        self.stop = Some(By::Terminate);
                    }
                    SignalDecision::CancelGraceful { by: By::Terminate }
                }
            },
            SignalEvent::Interrupt => match self.mode {
                SignalMode::ForegroundChild => SignalDecision::Ignore,
                SignalMode::Command => {
                    self.sigint_count = self.sigint_count.saturating_add(1);
                    if self.sigint_count == 1 {
                        if self.stop.is_none() {
                            self.stop = Some(By::Interrupt);
                        }
                        SignalDecision::CancelGraceful { by: By::Interrupt }
                    } else {
                        SignalDecision::ForceAbort
                    }
                }
            },
        }
    }
}

impl Default for InterruptCore {
    fn default() -> Self {
        Self::new()
    }
}

/// Options for [`CommandInterrupt::install_with`].
#[derive(Clone, Copy, Debug)]
pub struct CommandInterruptOpts {
    /// Override emergency stderr TTY restore on 2nd `SIGINT`.
    /// `None` detects `is_terminal(stderr)` once at install time; `Some(true/false)` forces it
    /// (used by subprocess tests to verify [`EMERGENCY_TTY_RESTORE`] on a pipe).
    pub tty_restore: Option<bool>,
}

impl CommandInterruptOpts {
    pub const DEFAULT: CommandInterruptOpts = CommandInterruptOpts { tty_restore: None };
}

/// Readers enter before loading an fd or child target, then leave after the
/// syscall. The owner unpublishes the number before checking the count. With
/// SeqCst on both words a reader that saw the old number must have entered
/// before that check. Only ordinary teardown code waits, never a handler.
struct Readers(AtomicU32);

impl Readers {
    #[cfg(unix)]
    #[inline]
    fn enter(&self) -> Reading<'_> {
        self.0.fetch_add(1, Ordering::SeqCst);
        Reading(&self.0)
    }

    fn wait(&self) {
        while self.0.load(Ordering::SeqCst) != 0 {
            core::hint::spin_loop();
        }
    }
}

#[cfg(unix)]
struct Reading<'a>(&'a AtomicU32);

#[cfg(unix)]
impl Drop for Reading<'_> {
    #[inline]
    fn drop(&mut self) {
        self.0.fetch_sub(1, Ordering::SeqCst);
    }
}

/// Process-wide async-signal-safe interrupt state. POSIX signal handlers take only `(c_int)` with
/// no user pointer, so the single active command's flags, self-pipe fd, and bounded child PGID
/// table live in one static struct.
struct InterruptGlobal {
    installed: AtomicBool,
    // Bit zero owns foreground mode. Returning to command clears both requests atomically.
    mode: AtomicU8,
    sigint_count: AtomicU32,
    stderr_tty_restore: AtomicBool,
    wake_read_fd: AtomicI32,
    wake_write_fd: AtomicI32,
    #[cfg(unix)]
    wake_users: Readers,
    broadcasts: Readers,
    requests: Requests,
    /// Each non-zero slot holds a POSIX `kill(target, sig)` target: `-pgid` for an `own_group`
    /// child, `+pid` for a single child PID. Cleared atomically before reaping.
    child_targets: [AtomicI32; MAX_CHILD_PGIDS],
}

impl InterruptGlobal {
    const fn new() -> InterruptGlobal {
        InterruptGlobal {
            installed: AtomicBool::new(false),
            mode: AtomicU8::new(SignalMode::Command as u8),
            sigint_count: AtomicU32::new(0),
            stderr_tty_restore: AtomicBool::new(false),
            wake_read_fd: AtomicI32::new(-1),
            wake_write_fd: AtomicI32::new(-1),
            #[cfg(unix)]
            wake_users: Readers(AtomicU32::new(0)),
            broadcasts: Readers(AtomicU32::new(0)),
            requests: Requests::new(),
            child_targets: [const { AtomicI32::new(0) }; MAX_CHILD_PGIDS],
        }
    }

    fn reset_state(&self, tty_restore: bool) {
        self.mode.store(SignalMode::Command as u8, Ordering::Release);
        self.sigint_count.store(0, Ordering::Release);
        self.stderr_tty_restore.store(tty_restore, Ordering::Release);
        self.requests.clear();
    }

    const TERMINATE: u8 = 2;
    #[cfg(unix)]
    const WINCH: u8 = 4;

    fn take_foreground(&self, bit: u8) -> bool {
        self.mode.fetch_and(!bit, Ordering::AcqRel) & bit != 0
    }

    // Publish only while foreground mode is active, including during setup rollback.
    #[cfg(unix)]
    fn request_foreground(&self, bit: u8) -> bool {
        let mut mode = self.mode.load(Ordering::Acquire);
        while SignalMode::from_u8(mode) == SignalMode::ForegroundChild {
            match self.mode.compare_exchange(mode, mode | bit, Ordering::AcqRel, Ordering::Acquire) {
                Ok(_) => return true,
                Err(current) => mode = current,
            }
        }
        false
    }

    /// The nonblocking pipe itself holds the wake. A separate armed flag
    /// could suppress a wake between the last read and clearing that flag.
    #[cfg(unix)]
    #[inline]
    fn ring_wake(&self) {
        let _reading = self.wake_users.enter();
        let fd = self.wake_write_fd.load(Ordering::SeqCst);
        if fd >= 0 {
            let byte = [1u8; 1];
            // Bounded retry on EINTR only; pipe is O_NONBLOCK so EAGAIN/EPIPE returns immediately.
            for _ in 0..8 {
                match blaze_sys::posix::io::write(blaze_sys::Fd::new(fd), &byte) {
                    Ok(_) | Err(blaze_sys::Errno::Again | blaze_sys::Errno::Pipe) => break,
                    Err(blaze_sys::Errno::Intr) => continue,
                    Err(_) => break,
                }
            }
        }
    }

    /// Drain a bounded batch. Any excess still makes the pipe readable.
    #[cfg(unix)]
    fn drain_wake(&self) {
        let _reading = self.wake_users.enter();
        let fd = self.wake_read_fd.load(Ordering::SeqCst);
        if fd < 0 {
            return;
        }
        let mut buf = [0u8; 64];
        for _ in 0..64 {
            match blaze_sys::posix::io::read(blaze_sys::Fd::new(fd), &mut buf) {
                Ok(0) | Err(blaze_sys::Errno::Again) => break,
                Ok(_) | Err(blaze_sys::Errno::Intr) => continue,
                Err(_) => break,
            }
        }
        // Taking one foreground request may have drained the other's byte.
        if self.mode.load(Ordering::Acquire) & (Self::TERMINATE | Self::WINCH) != 0 {
            self.ring_wake();
        }
    }

    /// Async-signal-safe broadcast of `signal` to all non-zero registered child targets.
    #[cfg(unix)]
    fn signal_all_children(&self, signal: core::ffi::c_int) {
        let _reading = self.broadcasts.enter();
        for slot in self.child_targets.iter() {
            let target = slot.load(Ordering::SeqCst);
            if target != 0 {
                let _ = blaze_sys::posix::signal::kill(target, signal);
            }
        }
    }

    fn register_target(&self, target: i32) -> ChildPgidGuard {
        // Neither the caller's group (0) nor all signalable processes (-1)
        // can designate one child. MIN has no representable positive PGID.
        if matches!(target, 0 | -1 | i32::MIN) {
            return ChildPgidGuard { slot: None, target: 0 };
        }
        for (idx, slot) in self.child_targets.iter().enumerate() {
            if slot.compare_exchange(0, target, Ordering::AcqRel, Ordering::Acquire).is_ok() {
                return ChildPgidGuard { slot: Some(idx), target };
            }
        }
        ChildPgidGuard { slot: None, target: 0 }
    }
}

#[expect(
    blaze::process_static,
    reason = "single process-wide async-signal-safe interrupt state; POSIX signal handlers take no user pointer"
)]
static INTERRUPT: InterruptGlobal = InterruptGlobal::new();

/// RAII registration of a child process group (`-pgid`) or process (`+pid`) in
/// [`CommandInterrupt`]'s bounded child table. Automatically unregisters on [`Drop`] (before the
/// child is reaped so a reused PID is never signalled).
#[derive(Debug)]
pub struct ChildPgidGuard {
    slot: Option<usize>,
    target: i32,
}

impl ChildPgidGuard {
    /// Inert guard holding no table slot.
    pub const NONE: ChildPgidGuard = ChildPgidGuard { slot: None, target: 0 };

    /// Explicitly removes the entry before reaping (idempotent).
    pub fn unregister(&mut self) {
        if let Some(idx) = self.slot.take() {
            if let Some(slot) = INTERRUPT.child_targets.get(idx) {
                if slot.compare_exchange(self.target, 0, Ordering::SeqCst, Ordering::SeqCst).is_ok() {
                    INTERRUPT.broadcasts.wait();
                }
            }
            self.target = 0;
        }
    }
}

impl Drop for ChildPgidGuard {
    fn drop(&mut self) {
        self.unregister();
    }
}

/// Cheap `Copy + Send + Sync` cancellation token handed to commands, loops, and worker pools.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct CancelToken {
    active: bool,
}

impl CancelToken {
    /// Inert token that is never cancelled (for pure sans-IO tests without signal installation).
    pub const NONE: CancelToken = CancelToken { active: false };

    /// Returns a token wired to the process's active [`CommandInterrupt`], or [`CancelToken::NONE`]
    /// if no [`CommandInterrupt`] is installed.
    #[inline]
    pub fn active() -> CancelToken {
        CancelToken { active: INTERRUPT.installed.load(Ordering::Acquire) }
    }

    /// Returns a token bound to the process-wide interrupt state regardless of installation state.
    #[inline]
    pub const fn global() -> CancelToken {
        CancelToken { active: true }
    }

    /// Whether a stop signal (`SIGINT` or `SIGTERM`) has cancelled this command.
    #[inline]
    pub fn is_cancelled(self) -> bool {
        self.active && INTERRUPT.requests.stop().is_some()
    }

    /// The first stop signal that cancelled this command, if any.
    #[inline]
    pub fn reason(self) -> Option<By> {
        if self.active { INTERRUPT.requests.stop() } else { None }
    }

    /// POSIX shell exit status `128 + signum` (`130` for `SIGINT`, `143` for `SIGTERM`) when
    /// cancelled, or `None` while running.
    #[inline]
    pub fn exit_code(self) -> Option<u8> {
        self.reason().map(|by| 128 + by.number())
    }

    /// The process-wide [`Requests`] board shared with `engine_status::Board` (zero duplication).
    #[inline]
    pub fn requests(self) -> Option<&'static Requests> {
        if self.active { Some(&INTERRUPT.requests) } else { None }
    }

    /// The read end of the async-signal-safe self-pipe woken immediately on `SIGINT`/`SIGTERM`,
    /// suitable for multiplexing into `poll()` / `kevent()`. The installing
    /// `CommandInterrupt` must stay alive throughout use of this raw descriptor.
    #[cfg(unix)]
    #[inline]
    pub fn wake_fd(self) -> Option<RawFd> {
        if !self.active {
            return None;
        }
        let fd = INTERRUPT.wake_read_fd.load(Ordering::Acquire);
        (fd >= 0).then_some(fd)
    }

    /// Drains any pending bytes from the self-pipe after observing wakeup.
    #[cfg(unix)]
    #[inline]
    pub fn drain_wake(self) {
        if self.active {
            INTERRUPT.drain_wake();
        }
    }

    /// Programmatically triggers cancellation (for tests or cooperative shutdown) and rings
    /// `wake_fd`.
    pub fn cancel(self, by: By) {
        if !self.active {
            return;
        }
        INTERRUPT.requests.ask_stop(by);
        #[cfg(unix)]
        INTERRUPT.ring_wake();
    }

    /// Registers a child process group (`pgid > 1`, signalled as `-pgid`) so 1st `SIGINT`/`SIGTERM`
    /// sends `SIGTERM` and 2nd `SIGINT` sends `SIGKILL` to the entire group.
    pub fn register_child_pgid(self, pgid: i32) -> ChildPgidGuard {
        if !self.active || pgid <= 0 {
            return ChildPgidGuard::NONE;
        }
        INTERRUPT.register_target(-pgid)
    }

    /// Registers a single child PID (`pid > 0`) for signal propagation and 2nd-`SIGINT` cleanup.
    pub fn register_child_pid(self, pid: i32) -> ChildPgidGuard {
        if !self.active || pid <= 0 {
            return ChildPgidGuard::NONE;
        }
        INTERRUPT.register_target(pid)
    }
}

impl fmt::Debug for CancelToken {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "CancelToken(active: {}, reason: {:?})", self.active, self.reason())
    }
}

/// Fast crate-internal hook for `blaze_core::linked::channel` to multiplex the active command's
/// interrupt self-pipe into every `poll()` without changing `RunChild` signatures.
#[cfg(unix)]
#[inline]
pub(crate) fn active_wake_fd() -> Option<RawFd> {
    if !INTERRUPT.installed.load(Ordering::Acquire) {
        return None;
    }
    let fd = INTERRUPT.wake_read_fd.load(Ordering::Acquire);
    (fd >= 0).then_some(fd)
}

/// Fast crate-internal hook for `blaze_core::linked::LinkedChild` to auto-register `own_group`
/// children so every sandboxed test, build script, and probe is cleaned up on Ctrl-C.
#[cfg(unix)]
#[inline]
pub(crate) fn register_child_target(target: i32) -> ChildPgidGuard {
    INTERRUPT.register_target(target)
}

#[cfg(unix)]
mod native {
    use core::ffi::c_int;
    use core::sync::atomic::Ordering;
    use core::time::Duration;
    use std::os::fd::{AsRawFd as _, OwnedFd, RawFd};

    use blaze_sys::{
        Errno, Fd,
        posix::{signal as sig, types::sighandler_t},
    };

    use super::{
        CancelToken, CommandInterruptOpts, EMERGENCY_TTY_RESTORE, INTERRUPT, SignalMode,
    };
    use crate::run_signals::{self, By, Held, ParentSignals, Requests, SignalError};

    type Action = sig::sigaction;

    fn stderr_is_tty() -> bool {
        #[cfg(target_os = "macos")]
        {
            blaze_sys::macos::is_terminal(Fd::new(2))
        }
        #[cfg(target_os = "linux")]
        {
            blaze_sys::linux::is_terminal(Fd::new(2))
        }
        #[cfg(not(any(target_os = "macos", target_os = "linux")))]
        {
            false
        }
    }

    fn sigaction(signal: c_int, new: Option<&Action>) -> Result<Action, SignalError> {
        match new {
            None => sig::get_action(signal),
            // SAFETY: installs our static async-signal-safe handler, SIG_IGN, SIG_DFL, or the
            // original action read for this signal.
            Some(action) => unsafe { sig::set_action(signal, action) },
        }
        .map_err(|error| SignalError::Sigaction { signal, os: i32::from(error.raw()) })
    }

    fn disposition(handler: sighandler_t) -> Action {
        let mut action = Action::DEFAULT;
        action.sa_sigaction = handler;
        action.sa_flags = sig::SA_RESTART;
        action
    }

    fn put_back(signal: c_int, old: &Action) {
        if let Err(error) = sigaction(signal, Some(old)) {
            panic!("{error}: putting back a disposition this process read for it");
        }
    }

    fn catch(
        signal: c_int,
        handler: extern "C" fn(c_int),
        keep_ignored: bool,
    ) -> Result<Option<Action>, SignalError> {
        let before = sigaction(signal, None)?;
        if keep_ignored && before.sa_sigaction == sig::SIG_IGN {
            return Ok(None);
        }
        let caught = disposition(handler as sighandler_t);
        sigaction(signal, Some(&caught)).map(Some)
    }

    /// Async-signal-safe write of all `bytes` to `fd` (bounded retries on `EINTR` / partial write).
    pub(super) fn write_all_async_safe(fd: Fd, bytes: &[u8]) {
        let mut at = 0usize;
        for _ in 0..32 {
            let Some(rest) = bytes.get(at..) else { break };
            if rest.is_empty() {
                break;
            }
            match blaze_sys::posix::io::write(fd, rest) {
                Ok(0) => break,
                Ok(n) => at += n,
                Err(Errno::Intr) => continue,
                Err(_) => break,
            }
        }
    }

    /// Unified async-signal-safe handler for `SIGINT`, `SIGTERM`, `SIGQUIT`, `SIGUSR1`, `SIGINFO`.
    extern "C" fn on_signal(signal: c_int) {
        match signal {
            sig::SIGUSR1 => {
                INTERRUPT.requests.ask_status(By::User1);
            }
            #[cfg(target_os = "macos")]
            sig::SIGINFO => {
                INTERRUPT.requests.ask_status(By::Info);
            }
            sig::SIGQUIT => {
                // Caught only while `ForegroundGuard` is active: the foreground child receives
                // SIGQUIT directly from the terminal; the parent ignores it until child exits.
            }
            sig::SIGWINCH => {
                // Caught only while `ForegroundGuard` is active so split-pane `blaze run` resizes
                // promptly when the terminal window changes size.
                if INTERRUPT.request_foreground(super::InterruptGlobal::WINCH) {
                    INTERRUPT.ring_wake();
                }
            }
            sig::SIGTERM => {
                if INTERRUPT.request_foreground(super::InterruptGlobal::TERMINATE) {
                    INTERRUPT.ring_wake();
                } else {
                    INTERRUPT.requests.ask_stop(By::Terminate);
                    INTERRUPT.ring_wake();
                    INTERRUPT.signal_all_children(sig::SIGTERM);
                }
            }
            sig::SIGINT => {
                let mode = SignalMode::from_u8(INTERRUPT.mode.load(Ordering::Acquire));
                match mode {
                    SignalMode::ForegroundChild => {
                        // Interactive child in the foreground group handles Ctrl-C directly (D103).
                    }
                    SignalMode::Command => {
                        let count = INTERRUPT.sigint_count.fetch_add(1, Ordering::AcqRel).saturating_add(1);
                        if count == 1 {
                            INTERRUPT.requests.ask_stop(By::Interrupt);
                            INTERRUPT.ring_wake();
                            INTERRUPT.signal_all_children(sig::SIGTERM);
                        } else {
                            // 2nd Ctrl-C: async-signal-safe emergency abort so blaze NEVER hangs!
                            if INTERRUPT.stderr_tty_restore.load(Ordering::Acquire) {
                                write_all_async_safe(Fd::new(2), EMERGENCY_TTY_RESTORE);
                            }
                            INTERRUPT.signal_all_children(sig::SIGKILL);
                            let default_action = Action::DEFAULT;
                            // SAFETY: restoring SIG_DFL is always valid for SIGINT.
                            let _ = unsafe { sig::set_action(sig::SIGINT, &default_action) };
                            let mut set = sig::SIGSET_EMPTY;
                            if sig::add_to_set(&mut set, sig::SIGINT).is_ok() {
                                let _ = sig::set_mask(sig::SIG_UNBLOCK, &set);
                            }
                            let _ = sig::raise_signal(sig::SIGINT);
                            sig::exit_now(130);
                        }
                    }
                }
            }
            _ => {}
        }
    }

    /// Process-wide RAII signal guard installed ONCE at command entry. Restores all prior signal
    /// dispositions and closes its self-pipe on drop (return, error, or unwind).
    pub struct CommandInterrupt {
        interrupt: Option<Action>,
        terminate: Option<Action>,
        user1: Option<Action>,
        info: Option<Action>,
        wake_read: Option<OwnedFd>,
        wake_write: Option<OwnedFd>,
    }

    impl CommandInterrupt {
        /// Installs the unified command interrupt handler with automatic stderr TTY detection.
        pub fn install() -> Result<CommandInterrupt, SignalError> {
            Self::install_with(CommandInterruptOpts::DEFAULT)
        }

        /// Installs the unified command interrupt handler with explicit [`CommandInterruptOpts`].
        pub fn install_with(opts: CommandInterruptOpts) -> Result<CommandInterrupt, SignalError> {
            if !run_signals::try_acquire_holder() {
                return Err(SignalError::AlreadyHeld);
            }
            // On macOS, `blaze_sys::posix::signal::kill` resolves via `cold::kill` (`dlsym` on
            // first call). Warm it up ONCE here so every `kill` in `on_signal` is 100%
            // async-signal-safe!
            #[cfg(target_os = "macos")]
            {
                let _ = sig::kill(blaze_sys::posix::thread::getpid(), 0);
            }
            let (read_fd, write_fd) = match crate::raw::pipe() {
                Ok(pair) => pair,
                Err(err) => {
                    run_signals::release_holder();
                    return Err(SignalError::Sigaction {
                        signal: sig::SIGINT,
                        os: err.raw_os_error().unwrap_or(0),
                    });
                }
            };
            if let Err(errno) = blaze_sys::posix::io::set_nonblocking(Fd::new(read_fd.as_raw_fd()), true)
                .and_then(|()| blaze_sys::posix::io::set_nonblocking(Fd::new(write_fd.as_raw_fd()), true))
            {
                run_signals::release_holder();
                return Err(SignalError::Sigaction {
                    signal: sig::SIGINT,
                    os: i32::from(errno.raw()),
                });
            }

            let tty_restore = opts.tty_restore.unwrap_or_else(stderr_is_tty);
            INTERRUPT.reset_state(tty_restore);
            INTERRUPT.wake_read_fd.store(read_fd.as_raw_fd(), Ordering::Release);
            INTERRUPT.wake_write_fd.store(write_fd.as_raw_fd(), Ordering::Release);
            INTERRUPT.installed.store(true, Ordering::Release);

            // Construct the guard BEFORE installing handlers so any partial failure restores
            // already-changed dispositions via `Drop`.
            let mut guard = CommandInterrupt {
                interrupt: None,
                terminate: None,
                user1: None,
                info: None,
                wake_read: Some(read_fd),
                wake_write: Some(write_fd),
            };
            guard.interrupt = catch(sig::SIGINT, on_signal, true)?;
            guard.terminate = catch(sig::SIGTERM, on_signal, true)?;
            guard.user1 = catch(sig::SIGUSR1, on_signal, false)?;
            #[cfg(target_os = "macos")]
            {
                guard.info = catch(sig::SIGINFO, on_signal, false)?;
            }
            Ok(guard)
        }

        /// Returns a cheap `Copy + Send + Sync` [`CancelToken`] bound to this guard.
        #[inline]
        pub fn token(&self) -> CancelToken {
            CancelToken { active: true }
        }

        /// Returns the unified [`Requests`] board read by `engine_status::Board`.
        #[inline]
        pub fn requests(&self) -> &'static Requests {
            &INTERRUPT.requests
        }

        /// Returns the read end of the self-pipe woken on `SIGINT`/`SIGTERM`.
        #[inline]
        pub fn wake_fd(&self) -> RawFd {
            self.wake_read.as_ref().map_or(-1, |fd| fd.as_raw_fd())
        }
    }

    impl Drop for CommandInterrupt {
        fn drop(&mut self) {
            // Restore dispositions. A handler may still be running on another thread.
            if let Some(old) = &self.info {
                #[cfg(target_os = "macos")]
                put_back(sig::SIGINFO, old);
                #[cfg(not(target_os = "macos"))]
                let _never_set = old;
            }
            if let Some(old) = &self.user1 {
                put_back(sig::SIGUSR1, old);
            }
            if let Some(old) = &self.terminate {
                put_back(sig::SIGTERM, old);
            }
            if let Some(old) = &self.interrupt {
                put_back(sig::SIGINT, old);
            }
            // 2. Publish uninstalled + invalid fds BEFORE dropping `OwnedFd`s.
            INTERRUPT.installed.store(false, Ordering::Release);
            INTERRUPT.wake_write_fd.store(-1, Ordering::SeqCst);
            INTERRUPT.wake_read_fd.store(-1, Ordering::SeqCst);
            INTERRUPT.wake_users.wait();
            INTERRUPT.reset_state(false);
            drop(self.wake_write.take());
            drop(self.wake_read.take());
            run_signals::release_holder();
        }
    }

    impl core::fmt::Debug for CommandInterrupt {
        fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
            write!(
                f,
                "CommandInterrupt(interrupt: {}, terminate: {})",
                self.interrupt.is_some(),
                self.terminate.is_some()
            )
        }
    }

    /// Scoped RAII guard for `blaze run` while an interactive foreground child (`own_group: false`)
    /// is running (D103). Implements [`ParentSignals`]:
    /// - When a [`CommandInterrupt`] is installed (normal CLI execution), switches it to
    ///   [`SignalMode::ForegroundChild`] and installs a caught no-op `SIGQUIT` handler (reset to
    ///   `SIG_DFL` on `execve`), restoring `SIGQUIT` and [`SignalMode::Command`] on drop.
    /// - When no [`CommandInterrupt`] is installed (standalone unit tests), falls back to
    ///   [`Held::hold`].
    pub struct ForegroundGuard {
        kind: ForegroundKind,
    }

    enum ForegroundKind {
        Unified {
            saved_quit: Option<Action>,
            saved_winch: Option<Action>,
        },
        Standalone(Held),
    }

    impl ForegroundGuard {
        pub fn enter() -> Result<ForegroundGuard, SignalError> {
            if INTERRUPT.installed.load(Ordering::Acquire) {
                let prev = INTERRUPT.mode.compare_exchange(
                    SignalMode::Command as u8,
                    SignalMode::ForegroundChild as u8,
                    Ordering::AcqRel,
                    Ordering::Acquire,
                );
                if prev.is_err() {
                    return Err(SignalError::AlreadyHeld);
                }
                // Install and foreground teardown clear the flags. Once the mode
                // changes a handler may already have set one for this child.
                let saved_quit = match catch(sig::SIGQUIT, on_signal, true) {
                    Ok(saved) => saved,
                    Err(err) => {
                        INTERRUPT.mode.store(SignalMode::Command as u8, Ordering::Release);
                        return Err(err);
                    }
                };
                let saved_winch = match catch(sig::SIGWINCH, on_signal, false) {
                    Ok(saved) => saved,
                    Err(err) => {
                        if let Some(old) = saved_quit {
                            put_back(sig::SIGQUIT, &old);
                        }
                        INTERRUPT.mode.store(SignalMode::Command as u8, Ordering::Release);
                        return Err(err);
                    }
                };
                Ok(ForegroundGuard { kind: ForegroundKind::Unified { saved_quit, saved_winch } })
            } else {
                Held::hold().map(|held| ForegroundGuard { kind: ForegroundKind::Standalone(held) })
            }
        }
    }

    impl ParentSignals for ForegroundGuard {
        fn take_terminate(&mut self, now: Duration) -> bool {
            match &mut self.kind {
                ForegroundKind::Unified { .. } => {
                    let hit = INTERRUPT.take_foreground(super::InterruptGlobal::TERMINATE);
                    if hit {
                        INTERRUPT.drain_wake();
                    }
                    hit
                }
                ForegroundKind::Standalone(held) => held.take_terminate(now),
            }
        }

        fn take_winch(&mut self) -> bool {
            match &mut self.kind {
                ForegroundKind::Unified { .. } => {
                    let hit = INTERRUPT.take_foreground(super::InterruptGlobal::WINCH);
                    if hit {
                        INTERRUPT.drain_wake();
                    }
                    hit
                }
                ForegroundKind::Standalone(held) => held.take_winch(),
            }
        }
    }

    impl Drop for ForegroundGuard {
        fn drop(&mut self) {
            if let ForegroundKind::Unified { saved_quit, saved_winch } = &mut self.kind {
                if let Some(old) = saved_winch.take() {
                    put_back(sig::SIGWINCH, &old);
                }
                if let Some(old) = saved_quit.take() {
                    put_back(sig::SIGQUIT, &old);
                }
                INTERRUPT.mode.store(SignalMode::Command as u8, Ordering::Release);
            }
        }
    }

    impl core::fmt::Debug for ForegroundGuard {
        fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
            match &self.kind {
                ForegroundKind::Unified { .. } => f.write_str("ForegroundGuard(Unified)"),
                ForegroundKind::Standalone(held) => write!(f, "ForegroundGuard({held:?})"),
            }
        }
    }
}

#[cfg(unix)]
pub use self::native::{CommandInterrupt, ForegroundGuard};

#[cfg(not(unix))]
mod fallback {
    use core::sync::atomic::Ordering;
    use core::time::Duration;

    use super::{CancelToken, CommandInterruptOpts, INTERRUPT, SignalMode};
    use crate::run_signals::{ParentSignals, Requests, SignalError};

    pub struct CommandInterrupt;

    impl CommandInterrupt {
        pub fn install() -> Result<CommandInterrupt, SignalError> {
            Self::install_with(CommandInterruptOpts::DEFAULT)
        }

        pub fn install_with(_opts: CommandInterruptOpts) -> Result<CommandInterrupt, SignalError> {
            if INTERRUPT.installed.compare_exchange(false, true, Ordering::AcqRel, Ordering::Acquire).is_err() {
                return Err(SignalError::AlreadyHeld);
            }
            INTERRUPT.reset_state(false);
            Ok(CommandInterrupt)
        }

        pub fn token(&self) -> CancelToken {
            CancelToken { active: true }
        }

        pub fn requests(&self) -> &'static Requests {
            &INTERRUPT.requests
        }
    }

    impl Drop for CommandInterrupt {
        fn drop(&mut self) {
            INTERRUPT.installed.store(false, Ordering::Release);
            INTERRUPT.reset_state(false);
        }
    }

    pub struct ForegroundGuard;

    impl ForegroundGuard {
        pub fn enter() -> Result<ForegroundGuard, SignalError> {
            INTERRUPT.mode.store(SignalMode::ForegroundChild as u8, Ordering::Release);
            Ok(ForegroundGuard)
        }
    }

    impl ParentSignals for ForegroundGuard {
        fn take_terminate(&mut self, _now: Duration) -> bool {
            INTERRUPT.take_foreground(super::InterruptGlobal::TERMINATE)
        }
    }

    impl Drop for ForegroundGuard {
        fn drop(&mut self) {
            INTERRUPT.mode.store(SignalMode::Command as u8, Ordering::Release);
        }
    }
}

#[cfg(not(unix))]
pub use self::fallback::{CommandInterrupt, ForegroundGuard};

mod fault;
pub use self::fault::{
    DecodedTrap, FaultContext, FaultLine, FaultReport, MAX_FAULT_FRAMES, TRAP_ABORT,
    TRAP_ASYNC_RESUMED, TRAP_BAD_ROW, TRAP_DIV_OVERFLOW, TRAP_DIV_ZERO, TRAP_KEY_CREATE_FAILED,
    TRAP_NO_MEMORY, TRAP_NO_STATE, TRAP_SET_FAILED, TRAP_UNREACHABLE, X86Trap, decode_aarch64_brk,
    decode_x86_trap, format_fault_line, trap_reason_name, walk_fault_frames,
};

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn child_targets_exclude_posix_broadcasts() {
        let state = InterruptGlobal::new();
        for target in [0, -1, i32::MIN] {
            assert!(state.register_target(target).slot.is_none());
        }
    }

    #[cfg(unix)]
    #[test]
    fn draining_one_request_preserves_a_pending_foreground_wake() {
        use std::os::fd::AsRawFd as _;
        use blaze_sys::{Fd, posix::io};
        let state = InterruptGlobal::new();
        let (read, write) = crate::raw::pipe().unwrap();
        let reader = Fd::new(read.as_raw_fd());
        io::set_nonblocking(reader, true).unwrap();
        io::set_nonblocking(Fd::new(write.as_raw_fd()), true).unwrap();
        state.wake_read_fd.store(read.as_raw_fd(), Ordering::Release);
        state.wake_write_fd.store(write.as_raw_fd(), Ordering::Release);
        assert!(!state.request_foreground(InterruptGlobal::TERMINATE));
        state.mode.store(SignalMode::ForegroundChild as u8, Ordering::Release);
        assert!(state.request_foreground(InterruptGlobal::TERMINATE));
        state.ring_wake();
        state.drain_wake();
        assert_eq!(io::read(reader, &mut [0u8; 1]), Ok(1));
        assert_eq!(state.wake_users.0.load(Ordering::SeqCst), 0);
        state.mode.store(SignalMode::Command as u8, Ordering::Release);
        assert!(!state.take_foreground(InterruptGlobal::TERMINATE));
    }

    #[cfg(unix)]
    #[test]
    fn nested_signal_readers_keep_the_outer_registration_pinned() {
        let readers = Readers(AtomicU32::new(0));
        let outer = readers.enter();
        let inner = readers.enter();
        assert_eq!(readers.0.load(Ordering::SeqCst), 2);
        drop(inner);
        assert_eq!(readers.0.load(Ordering::SeqCst), 1);
        drop(outer);
        assert_eq!(readers.0.load(Ordering::SeqCst), 0);
    }

    #[test]
    fn sans_io_core_handles_first_second_sigint_sigterm_and_foreground_mode() {
        let mut core = InterruptCore::new();
        assert_eq!(core.mode(), SignalMode::Command);
        assert_eq!(core.stop(), None);

        // Status signals never cancel.
        assert_eq!(core.on_signal(SignalEvent::User1), SignalDecision::Status(By::User1));
        assert_eq!(core.on_signal(SignalEvent::Info), SignalDecision::Status(By::Info));
        assert_eq!(core.stop(), None);

        // Foreground child mode ignores SIGINT/SIGQUIT and relays SIGTERM.
        core.set_mode(SignalMode::ForegroundChild);
        assert_eq!(core.on_signal(SignalEvent::Interrupt), SignalDecision::Ignore);
        assert_eq!(core.on_signal(SignalEvent::Quit), SignalDecision::Ignore);
        assert_eq!(core.sigint_count(), 0, "foreground SIGINT must not bump command abort count");
        assert_eq!(core.on_signal(SignalEvent::Terminate), SignalDecision::ForegroundTerminate);
        assert_eq!(core.stop(), None);

        // Back to Command mode: 1st SIGINT cancels gracefully, 2nd SIGINT force-aborts.
        core.set_mode(SignalMode::Command);
        assert_eq!(
            core.on_signal(SignalEvent::Interrupt),
            SignalDecision::CancelGraceful { by: By::Interrupt }
        );
        assert_eq!(core.stop(), Some(By::Interrupt));
        assert_eq!(core.sigint_count(), 1);
        assert_eq!(core.on_signal(SignalEvent::Interrupt), SignalDecision::ForceAbort);
        assert_eq!(core.sigint_count(), 2);

        // First stop wins if SIGTERM arrived first, then SIGINT still force-aborts on 2nd SIGINT.
        let mut term_first = InterruptCore::new();
        assert_eq!(
            term_first.on_signal(SignalEvent::Terminate),
            SignalDecision::CancelGraceful { by: By::Terminate }
        );
        assert_eq!(term_first.stop(), Some(By::Terminate));
        assert_eq!(
            term_first.on_signal(SignalEvent::Interrupt),
            SignalDecision::CancelGraceful { by: By::Interrupt }
        );
        assert_eq!(term_first.stop(), Some(By::Terminate), "first stop reason is preserved");
        assert_eq!(term_first.on_signal(SignalEvent::Interrupt), SignalDecision::ForceAbort);
    }

    #[cfg(unix)]
    #[test]
    fn real_os_sigint_first_wake_child_cleanup_foreground_and_double_sigint_force_abort() {
        use std::ffi::OsString;
        use std::os::fd::AsRawFd as _;
        use std::path::PathBuf;
        use std::time::{Duration, Instant};

        use blaze_sys::Fd;
        use blaze_sys::posix::io::{PollEvents, PollFd};
        use blaze_sys::posix::signal as sig;

        use crate::linked::run::{Input, Output, ParentDeath, RunLink, Streams, start_run};
        use crate::linked::{Exit, Waited};
        use crate::wait::{Clock as _, Deadline, Monotonic};
        use crate::{Command, Sandbox};

        // Ensure SIGINT starts as default in this test process.
        // SAFETY: SIG_DFL is always valid for SIGINT.
        let _ = unsafe { sig::set_action(sig::SIGINT, &sig::sigaction::DEFAULT) };

        // -----------------------------------------------------------------
        // 1. 1st SIGINT: wakes poll() via wake_fd in < 50 ms, sets exit_code 130,
        //    and sends SIGTERM to registered own_group child PGID.
        // -----------------------------------------------------------------
        {
            let guard = CommandInterrupt::install_with(CommandInterruptOpts { tty_restore: Some(false) })
                .expect("install CommandInterrupt");
            assert_eq!(
                CommandInterrupt::install().map(drop),
                Err(SignalError::AlreadyHeld),
                "single holder per process"
            );
            let token = guard.token();
            assert!(!token.is_cancelled());
            let wake_fd = token.wake_fd().expect("self-pipe wake_fd");

            // Start a real child in its own process group (`own_group: true`, auto-registered!).
            let sh = Command {
                program: PathBuf::from("/bin/sh"),
                args: vec![OsString::from("-c"), OsString::from("exec sleep 30")],
                env: vec![(OsString::from("PATH"), OsString::from("/bin:/usr/bin"))],
                dir: PathBuf::from("/"),
                stdin: Vec::new(),
                sandbox: Sandbox::Off,
                memory: None,
            };
            let started = start_run(
                &sh,
                &RunLink {
                    inherit: &[],
                    own_group: true,
                    streams: Streams { stdin: Input::Null, stdout: Output::Null, stderr: Output::Null },
                    arg0: None,
                    parent_death: ParentDeath::DropOnly,
                    confine: None,
                },
            )
            .expect("spawn child");

            let clock = Monotonic::new();
            // Warm up `wait::readable` (Ready path), `on_signal`, `Requests::ask_stop`,
            // `ring_wake`, and `signal_all_children(0)` so slot-based JIT first-call compilation
            // is excluded from the OS signal -> wake_fd latency measurement.
            INTERRUPT.ring_wake();
            let mut warm_poll = [PollFd::new(Fd::new(wake_fd), PollEvents::IN)];
            let _ = crate::wait::readable("interrupt wake_fd warmup", &mut warm_poll, Some(Deadline::PASSED), &clock);
            INTERRUPT.drain_wake();
            let _ = sig::raise_signal(sig::SIGUSR1);
            let _ = guard.requests().take_status();
            Requests::new().ask_stop(By::Interrupt);
            INTERRUPT.signal_all_children(0);

            let sent_ns = std::sync::Arc::new(core::sync::atomic::AtomicU64::new(0));
            let sent_ns_sender = std::sync::Arc::clone(&sent_ns);
            let sender = std::thread::spawn(move || {
                std::thread::sleep(Duration::from_millis(10));
                let self_pid = blaze_sys::posix::thread::getpid();
                let at = u64::try_from(clock.now().as_nanos()).unwrap_or(u64::MAX);
                sent_ns_sender.store(at, Ordering::Release);
                let _ = sig::kill(self_pid, sig::SIGINT);
            });

            let mut poll = [PollFd::new(Fd::new(wake_fd), PollEvents::IN)];
            let waited = crate::wait::readable(
                "interrupt wake_fd test",
                &mut poll,
                Deadline::after(clock.now(), Duration::from_secs(2)).finite(),
                &clock,
            )
            .expect("poll wake_fd");
            let woke_ns = u64::try_from(clock.now().as_nanos()).unwrap_or(u64::MAX);
            sender.join().expect("sender join");
            let sent_at = sent_ns.load(Ordering::Acquire);
            let wake_latency = Duration::from_nanos(woke_ns.saturating_sub(sent_at));

            assert!(matches!(waited, crate::wait::Waited::Ready(_)), "poll must wake on wake_fd");
            assert!(poll[0].found().contains(PollEvents::IN), "wake_fd must report POLLIN");
            assert!(
                wake_latency < Duration::from_millis(500),
                "1st SIGINT must wake poll() promptly even with first-call JIT (took {wake_latency:?})"
            );
            assert!(token.is_cancelled());
            assert_eq!(token.reason(), Some(By::Interrupt));
            assert_eq!(token.exit_code(), Some(130));
            token.drain_wake();

            // Child PGID must have received SIGTERM from the 1st SIGINT handler and exited!
            let child_exit = started
                .child
                .wait_until(Deadline::after(clock.now(), Duration::from_secs(2)))
                .expect("wait child");
            match child_exit {
                Waited::Ended(Exit::Signaled(s)) => assert_eq!(s, sig::SIGTERM, "child must end via SIGTERM"),
                Waited::Ended(exit) => panic!("expected child PGID terminated by SIGTERM, got {exit:?}"),
                Waited::Running(_) => panic!("expected child PGID terminated by SIGTERM, still running"),
            }
        }

        // 1b. Warm 1st SIGINT wake latency measurement (after JIT stubs are compiled):
        //     must be strictly < 50 ms (typically < 1 ms)!
        {
            let guard = CommandInterrupt::install_with(CommandInterruptOpts { tty_restore: Some(false) })
                .expect("install warm CommandInterrupt");
            let token = guard.token();
            let wake_fd = token.wake_fd().expect("self-pipe wake_fd");
            let clock = Monotonic::new();
            let sent_ns = std::sync::Arc::new(core::sync::atomic::AtomicU64::new(0));
            let sent_ns_sender = std::sync::Arc::clone(&sent_ns);
            let sender = std::thread::spawn(move || {
                std::thread::sleep(Duration::from_millis(10));
                let self_pid = blaze_sys::posix::thread::getpid();
                let at = u64::try_from(clock.now().as_nanos()).unwrap_or(u64::MAX);
                sent_ns_sender.store(at, Ordering::Release);
                let _ = sig::kill(self_pid, sig::SIGINT);
            });
            let mut poll = [PollFd::new(Fd::new(wake_fd), PollEvents::IN)];
            let waited = crate::wait::readable(
                "interrupt warm wake_fd test",
                &mut poll,
                Deadline::after(clock.now(), Duration::from_secs(2)).finite(),
                &clock,
            )
            .expect("poll warm wake_fd");
            let woke_ns = u64::try_from(clock.now().as_nanos()).unwrap_or(u64::MAX);
            sender.join().expect("warm sender join");
            let wake_latency = Duration::from_nanos(woke_ns.saturating_sub(sent_ns.load(Ordering::Acquire)));
            assert!(matches!(waited, crate::wait::Waited::Ready(_)));
            assert!(poll[0].found().contains(PollEvents::IN));
            assert!(
                wake_latency < Duration::from_millis(50),
                "warm 1st SIGINT must wake poll() in < 50 ms (took {wake_latency:?})"
            );
            assert!(token.is_cancelled());
            assert_eq!(token.reason(), Some(By::Interrupt));
            assert_eq!(token.exit_code(), Some(130));
        }

        // -----------------------------------------------------------------
        // 2. ForegroundGuard preserves Ctrl-C forwarding for interactive `blaze run`
        //    children while waking poll() on SIGTERM and restoring Command mode on drop.
        // -----------------------------------------------------------------
        {
            let guard = CommandInterrupt::install_with(CommandInterruptOpts { tty_restore: Some(false) })
                .expect("reinstall CommandInterrupt");
            let token = guard.token();
            let wake_fd = token.wake_fd().expect("wake_fd");
            {
                let mut fg = ForegroundGuard::enter().expect("enter foreground mode");
                assert_eq!(sig::raise_signal(sig::SIGINT), Ok(()));
                assert_eq!(sig::raise_signal(sig::SIGQUIT), Ok(()));
                assert!(!token.is_cancelled(), "SIGINT in foreground mode must not cancel parent");
                assert!(!fg.take_terminate(Duration::ZERO));

                assert_eq!(sig::raise_signal(sig::SIGTERM), Ok(()));
                let clock = Monotonic::new();
                let mut poll = [PollFd::new(Fd::new(wake_fd), PollEvents::IN)];
                let waited = crate::wait::readable(
                    "foreground SIGTERM wake_fd",
                    &mut poll,
                    Deadline::after(clock.now(), Duration::from_millis(100)).finite(),
                    &clock,
                )
                .expect("poll");
                assert!(matches!(waited, crate::wait::Waited::Ready(_)), "SIGTERM in foreground mode must ring wake_fd");
                assert!(fg.take_terminate(Duration::ZERO), "foreground SIGTERM taken");
                assert!(!fg.take_terminate(Duration::ZERO), "foreground SIGTERM cleared");
            }
            // After ForegroundGuard drops, Command mode is back: 1st SIGINT cancels immediately!
            assert_eq!(sig::raise_signal(sig::SIGINT), Ok(()));
            assert!(token.is_cancelled());
            assert_eq!(token.reason(), Some(By::Interrupt));
        }

        // -----------------------------------------------------------------
        // 3. 2nd SIGINT force-aborts a stuck loop via SIG_DFL + re-raise, writes
        //    EMERGENCY_TTY_RESTORE to stderr, and SIGKILLs tracked child PGIDs!
        // -----------------------------------------------------------------
        {
            let (ready_r, ready_w) = crate::raw::pipe().expect("ready pipe");
            let (err_r, err_w) = crate::raw::pipe().expect("stderr pipe");

            // Spawn a grandchild BEFORE fork that traps SIGTERM so ONLY SIGKILL kills it!
            let trapped_sh = Command {
                program: PathBuf::from("/bin/sh"),
                args: vec![OsString::from("-c"), OsString::from("trap '' TERM; while true; do sleep 1; done")],
                env: vec![(OsString::from("PATH"), OsString::from("/bin:/usr/bin"))],
                dir: PathBuf::from("/"),
                stdin: Vec::new(),
                sandbox: Sandbox::Off,
                memory: None,
            };
            let grandchild = start_run(
                &trapped_sh,
                &RunLink {
                    inherit: &[],
                    own_group: true,
                    streams: Streams { stdin: Input::Null, stdout: Output::Null, stderr: Output::Null },
                    arg0: None,
                    parent_death: ParentDeath::DropOnly,
                    confine: None,
                },
            )
            .expect("spawn trapped grandchild")
            .child;
            let grandchild_pgid = grandchild.pid() as i32;

            // Warm up every helper the forked child and its 2nd-SIGINT handler call so zero
            // first-call JIT compilation is needed after `fork()` (blaze-launcher does not serve
            // a forked child).
            let (warm_r, warm_w) = crate::raw::pipe().expect("warm pipe");
            let _ = blaze_sys::posix::io::dup2(Fd::new(warm_w.as_raw_fd()), Fd::new(warm_w.as_raw_fd()));
            native::write_all_async_safe(Fd::new(warm_w.as_raw_fd()), b"W");
            let mut wb = [0u8; 1];
            let _ = blaze_sys::posix::io::read(Fd::new(warm_r.as_raw_fd()), &mut wb);
            drop(warm_w);
            drop(warm_r);
            let mut empty_set = sig::SIGSET_EMPTY;
            if sig::add_to_set(&mut empty_set, sig::SIGINT).is_ok() {
                let _ = sig::set_mask(sig::SIG_UNBLOCK, &empty_set);
            }
            let child_poll_timeout = blaze_sys::Timespec::from_duration(Duration::from_millis(5));
            let mut warm_p = [PollFd::new(Fd::new(ready_r.as_raw_fd()), PollEvents::IN)];
            let _ = blaze_sys::posix::io::poll(&mut warm_p, Some(blaze_sys::Timespec::from_duration(Duration::ZERO)));

            // Install `CommandInterrupt` (with `tty_restore: Some(true)`) and register the
            // SIGTERM-trapping grandchild PGID BEFORE `fork()`, so the forked child inherits the
            // installed handlers and table with zero post-fork setup; parent drops its own guard
            // immediately after `fork()`.
            let pre_fork_guard = CommandInterrupt::install_with(CommandInterruptOpts { tty_restore: Some(true) })
                .expect("install pre-fork CommandInterrupt");
            let pre_fork_pgid = pre_fork_guard.token().register_child_pgid(grandchild_pgid);
            INTERRUPT.signal_all_children(0);

            // SAFETY: single-threaded test section; forked child calls only pre-warmed
            // async-signal-safe syscalls (zero heap allocation, zero first-call JIT).
            let forked_pid: i32 = unsafe {
                #[cfg(target_os = "macos")]
                {
                    blaze_sys::posix::proc::fork()
                }
                #[cfg(target_os = "linux")]
                {
                    match blaze_sys::linux::task::fork() {
                        Ok(blaze_sys::linux::Cloned::Child) => 0,
                        Ok(blaze_sys::linux::Cloned::Parent(pid)) => pid,
                        Err(_) => -1,
                    }
                }
            };
            assert!(forked_pid >= 0, "fork failed");

            if forked_pid == 0 {
                // Child process: redirect stderr -> err_w, tell parent ready, then spin ignoring
                // 1st SIGINT cancellation to prove 2nd SIGINT force-aborts!
                let _ = blaze_sys::posix::io::dup2(Fd::new(err_w.as_raw_fd()), Fd::new(2));
                let ready_byte = [b'R'; 1];
                let _ = blaze_sys::posix::io::write(Fd::new(ready_w.as_raw_fd()), &ready_byte);
                loop {
                    let mut p = [PollFd::new(Fd::new(ready_r.as_raw_fd()), PollEvents::IN)];
                    let _ = blaze_sys::posix::io::poll(&mut p, Some(child_poll_timeout));
                }
            }

            // Parent process: immediately drop parent's copy of pre-fork guard and child pipe ends.
            drop(pre_fork_pgid);
            drop(pre_fork_guard);
            drop(ready_w);
            drop(err_w);
            let mut rb = [0u8; 1];
            let got = blaze_sys::posix::io::read(Fd::new(ready_r.as_raw_fd()), &mut rb).expect("read ready");
            assert_eq!(got, 1);
            assert_eq!(rb[0], b'R');

            // 1st SIGINT: child is in a stuck loop, so it must still be alive briefly.
            sig::kill(forked_pid, sig::SIGINT).expect("1st SIGINT");
            std::thread::sleep(Duration::from_millis(20));

            // 2nd SIGINT: must immediately force-abort child via SIGINT, restore TTY, and SIGKILL
            // the SIGTERM-trapping grandchild!
            let t_abort = Instant::now();
            sig::kill(forked_pid, sig::SIGINT).expect("2nd SIGINT");

            let (_, status) = blaze_sys::posix::proc::wait_pid(forked_pid, blaze_sys::posix::proc::WaitFlags::NONE)
                .expect("waitpid forked child")
                .expect("child exited");
            let abort_elapsed = t_abort.elapsed();
            assert!(
                abort_elapsed < Duration::from_secs(2),
                "2nd SIGINT force-abort took too long: {abort_elapsed:?}"
            );
            // Read stderr pipe BEFORE asserting so any child diagnostic is visible on failure.
            let mut err_buf = [0u8; 512];
            let n = blaze_sys::posix::io::read(Fd::new(err_r.as_raw_fd()), &mut err_buf).unwrap_or(0);
            let err_bytes = &err_buf[..n];
            assert_eq!(
                status.signal(),
                Some(sig::SIGINT),
                "2nd SIGINT must terminate child via SIGINT (exit_code={:?}, stderr={:?})",
                status.exit_code(),
                core::str::from_utf8(err_bytes)
            );
            assert!(
                err_bytes.windows(EMERGENCY_TTY_RESTORE.len()).any(|w| w == EMERGENCY_TTY_RESTORE),
                "2nd SIGINT must write EMERGENCY_TTY_RESTORE to stderr, got {err_bytes:?}"
            );

            // Verify SIGTERM-trapping grandchild was SIGKILLed by the 2nd SIGINT handler!
            let gc_clock = Monotonic::new();
            let gc_exit = grandchild
                .wait_until(Deadline::after(gc_clock.now(), Duration::from_secs(2)))
                .expect("reap grandchild");
            match gc_exit {
                Waited::Ended(Exit::Signaled(s)) => assert_eq!(s, sig::SIGKILL, "grandchild must die from SIGKILL"),
                Waited::Ended(exit) => panic!("expected grandchild SIGKILLed on 2nd SIGINT, got {exit:?}"),
                Waited::Running(_) => panic!("expected grandchild SIGKILLed on 2nd SIGINT, still running"),
            }
        }
    }
}
