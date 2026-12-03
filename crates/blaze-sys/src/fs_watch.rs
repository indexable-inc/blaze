//! `#![no_std]` zero-alloc OS file watcher and `#![blaze::sans_io]` debounce core.
//!
//! Built strictly on [`crate::posix::io`]'s existing typed kernel bindings (Rule 30, Rule 87):
//! - **macOS:** `kqueue` + `EVFILT_VNODE` (`O_EVTONLY | O_CLOEXEC`, `NOTE_WRITE | NOTE_RENAME |
//!   NOTE_ATTRIB | NOTE_EXTEND | NOTE_DELETE | NOTE_REVOKE`), bounded descriptor table
//!   ([`MAX_WATCHED_FDS`]), clean `Drop` closing every watched descriptor, and timeout-bounded
//!   `kevent` waits (Rule 18).
//! - **Linux:** `inotify_init1(IN_NONBLOCK | IN_CLOEXEC)` + `inotify_add_watch`
//!   (`IN_MODIFY | IN_CLOSE_WRITE | IN_MOVED_TO | IN_CREATE | IN_DELETE_SELF | IN_MOVE_SELF |
//!   IN_ATTRIB`) + timeout-bounded `poll`, bounded watch table, and clean `Drop`.
//! - **Debounce core ([`debounce::WatchDebouncer`]):** `#![blaze::sans_io]` state machine that
//!   collapses editor save bursts (write + atomic rename + chmod) within a configurable quiet
//!   window (default 40 ms, capped at 250 ms) into one deterministic sorted batch of changed
//!   tokens.

use core::fmt;

#[cfg(any(target_os = "macos", target_os = "linux"))]
use crate::posix::io;
use crate::{Errno, Fd, Path, Timespec};

/// Hard cap on simultaneously watched descriptors/watches in one [`FsWatcher`] (Rule 18).
pub const MAX_WATCHED_FDS: usize = 256;

/// Default quiet window before flushing a coalesced edit burst: 40 ms.
pub const DEFAULT_QUIET_WINDOW_NS: u64 = 40_000_000;

/// Default upper bound on debounce latency under continuous writes: 250 ms (Rule 18).
pub const DEFAULT_MAX_LATENCY_NS: u64 = 250_000_000;

/// Hard cap on pending distinct tokens tracked by [`debounce::WatchDebouncer`] (Rule 18).
pub const MAX_DEBOUNCE_TOKENS: usize = MAX_WATCHED_FDS;

/// Caller-assigned stable identifier for a watched path.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[repr(transparent)]
pub struct WatchToken(pub u32);

flag_set! {
    /// OS-independent file change flags delivered by [`FsWatcher::wait`].
    WatchEventKind: u32 {
        /// File data was written or modified (or directory entry added/removed).
        WRITE = 0x01;
        /// File was renamed or moved (often part of an editor's atomic save).
        RENAME = 0x02;
        /// File metadata/attributes changed (`chmod`, `utimes`, etc.).
        ATTRIB = 0x04;
        /// File size extended.
        EXTEND = 0x08;
        /// File was unlinked or removed.
        DELETE = 0x10;
        /// New entry created inside a watched directory.
        CREATE = 0x20;
        /// Access to the watched vnode was revoked / unmounted or watch invalidated.
        REVOKE = 0x40;
    }
}

/// One raw file-change event delivered by [`FsWatcher::wait`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct WatchEvent {
    pub token: WatchToken,
    pub kind: WatchEventKind,
    /// `true` when the watched inode was replaced/renamed/deleted and the caller should re-arm
    /// the path via [`FsWatcher::watch_path`] to keep receiving edits to the new file at that path.
    pub needs_rearm: bool,
}

impl WatchEvent {
    pub const EMPTY: WatchEvent = WatchEvent {
        token: WatchToken(0),
        kind: WatchEventKind::NONE,
        needs_rearm: false,
    };
}

/// Typed failure from [`FsWatcher`] naming the exact operation and cause (Rule 19).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum WatchError {
    /// The watcher already holds [`MAX_WATCHED_FDS`] active watches.
    TableFull { capacity: usize },
    /// An OS system call failed.
    Sys { op: &'static str, errno: Errno },
    /// File watching is not implemented on this target OS.
    Unsupported,
}

impl fmt::Display for WatchError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            WatchError::TableFull { capacity } => {
                write!(f, "fs_watch: watched descriptor table full (cap {capacity})")
            }
            WatchError::Sys { op, errno } => {
                write!(f, "fs_watch: `{op}` failed with errno {}", errno.raw())
            }
            WatchError::Unsupported => {
                f.write_str("fs_watch: OS file watcher is not built for this target")
            }
        }
    }
}

impl core::error::Error for WatchError {}

/// Pure `#![blaze::sans_io]` debounce and coalescing core for OS file-change events.
///
/// Zero allocations, zero ambient clock reads: callers pass monotonic `now_ns` explicitly
/// (Rule 14, Rule 75). Collapses editor save bursts (atomic temp-file write + rename + chmod)
/// within `quiet_window_ns` into one deterministic sorted batch, bounded by `max_latency_ns`
/// so continuous writes never starve reloads (Rule 18).
pub mod debounce {
    #![blaze::sans_io]
    #![deny(blaze::sans_io_core)]

    use super::{
        DEFAULT_MAX_LATENCY_NS, DEFAULT_QUIET_WINDOW_NS, MAX_DEBOUNCE_TOKENS, WatchEvent,
        WatchEventKind, WatchToken,
    };

    /// Configuration for [`WatchDebouncer::new`].
    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    pub struct DebounceOpts {
        /// How long after the most recent event for a burst to flush (default: 40 ms).
        pub quiet_window_ns: u64,
        /// Maximum time from the first un-flushed event before forcing a flush (default: 250 ms).
        pub max_latency_ns: u64,
    }

    impl DebounceOpts {
        pub const DEFAULT: DebounceOpts = DebounceOpts {
            quiet_window_ns: DEFAULT_QUIET_WINDOW_NS,
            max_latency_ns: DEFAULT_MAX_LATENCY_NS,
        };
    }

    /// One coalesced token emitted when a debounce window closes.
    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    pub struct ChangedToken {
        pub token: WatchToken,
        pub kind: WatchEventKind,
        pub needs_rearm: bool,
        pub coalesced_events: u32,
    }

    impl ChangedToken {
        pub const EMPTY: ChangedToken = ChangedToken {
            token: WatchToken(0),
            kind: WatchEventKind::NONE,
            needs_rearm: false,
            coalesced_events: 0,
        };
    }

    /// Bounded, deterministic, `#![no_std]` event debouncer.
    #[derive(Clone, Copy, Debug)]
    pub struct WatchDebouncer {
        quiet_window_ns: u64,
        max_latency_ns: u64,
        entries: [ChangedToken; MAX_DEBOUNCE_TOKENS],
        len: usize,
        first_event_ns: Option<u64>,
        last_event_ns: Option<u64>,
        overflowed: bool,
    }

    impl WatchDebouncer {
        /// Creates an empty debouncer with explicit timing bounds.
        #[blaze::noalloc]
        #[blaze::nopanic]
        pub const fn new(opts: DebounceOpts) -> WatchDebouncer {
            WatchDebouncer {
                quiet_window_ns: opts.quiet_window_ns,
                max_latency_ns: opts.max_latency_ns,
                entries: [ChangedToken::EMPTY; MAX_DEBOUNCE_TOKENS],
                len: 0,
                first_event_ns: None,
                last_event_ns: None,
                overflowed: false,
            }
        }

        /// Number of distinct tokens currently pending in the active burst.
        #[blaze::noalloc]
        #[blaze::nopanic]
        pub const fn pending_len(&self) -> usize {
            self.len
        }

        /// Whether the pending table hit [`MAX_DEBOUNCE_TOKENS`] during the current burst.
        #[blaze::noalloc]
        #[blaze::nopanic]
        pub const fn overflowed(&self) -> bool {
            self.overflowed
        }

        /// Records one raw [`WatchEvent`] observed at monotonic timestamp `now_ns`.
        ///
        /// Returns `true` if accepted/coalesced, or `false` if the bounded token table is full
        /// (in which case [`Self::overflowed`] becomes `true` so callers can trigger a full scan).
        #[blaze::noalloc]
        #[blaze::nopanic]
        pub fn record(&mut self, event: WatchEvent, now_ns: u64) -> bool {
            if self.first_event_ns.is_none() {
                self.first_event_ns = Some(now_ns);
            }
            self.last_event_ns = Some(match self.last_event_ns {
                Some(prev) if prev > now_ns => prev,
                _ => now_ns,
            });
            let mut idx = 0usize;
            while idx < self.len {
                if let Some(slot) = self.entries.get_mut(idx)
                    && slot.token == event.token
                {
                    slot.kind = slot.kind.with(event.kind);
                    slot.needs_rearm |= event.needs_rearm;
                    slot.coalesced_events = slot.coalesced_events.saturating_add(1);
                    return true;
                }
                idx = idx.saturating_add(1);
            }
            let Some(dst) = self.entries.get_mut(self.len) else {
                self.overflowed = true;
                return false;
            };
            *dst = ChangedToken {
                token: event.token,
                kind: event.kind,
                needs_rearm: event.needs_rearm,
                coalesced_events: 1,
            };
            self.len = self.len.saturating_add(1);
            true
        }

        /// Next monotonic deadline (`now_ns`) at which [`Self::drain_ready`] will emit a batch,
        /// or `None` when idle.
        #[blaze::noalloc]
        #[blaze::nopanic]
        pub const fn next_deadline_ns(&self) -> Option<u64> {
            let (Some(first), Some(last)) = (self.first_event_ns, self.last_event_ns) else {
                return None;
            };
            let quiet = last.saturating_add(self.quiet_window_ns);
            let max = first.saturating_add(self.max_latency_ns);
            Some(if quiet < max { quiet } else { max })
        }

        /// Returns `true` when a pending burst has satisfied either `quiet_window_ns` or
        /// `max_latency_ns` at `now_ns`.
        #[blaze::noalloc]
        #[blaze::nopanic]
        pub const fn is_ready(&self, now_ns: u64) -> bool {
            match self.next_deadline_ns() {
                Some(dl) => now_ns >= dl,
                None => false,
            }
        }

        /// If the debounce window has closed at `now_ns`, drains the coalesced batch in
        /// deterministic ascending [`WatchToken`] order into `out` and returns `(written, overflowed)`.
        /// Returns `(0, false)` when idle or still inside the quiet window.
        #[blaze::noalloc]
        #[blaze::nopanic]
        pub fn drain_ready(&mut self, now_ns: u64, out: &mut [ChangedToken]) -> (usize, bool) {
            if !self.is_ready(now_ns) {
                return (0, false);
            }
            self.flush_now(out)
        }

        /// Forces immediate deterministic drain of all pending tokens (sorted by [`WatchToken`]).
        #[blaze::noalloc]
        #[blaze::nopanic]
        pub fn flush_now(&mut self, out: &mut [ChangedToken]) -> (usize, bool) {
            let n = self.len;
            if n == 0 {
                let overflowed = self.overflowed;
                self.overflowed = false;
                self.first_event_ns = None;
                self.last_event_ns = None;
                return (0, overflowed);
            }
            // Insertion sort over `entries[..n]`: bounded by `MAX_DEBOUNCE_TOKENS = 256`,
            // zero-alloc, stable, and O(n) on already-sorted bursts (Rule 25 deterministic order).
            let mut i = 1usize;
            while i < n {
                let Some(&key) = self.entries.get(i) else {
                    break;
                };
                let mut j = i;
                while j > 0 {
                    let prev_idx = j.saturating_sub(1);
                    let Some(&prev) = self.entries.get(prev_idx) else {
                        break;
                    };
                    if prev.token.0 <= key.token.0 {
                        break;
                    }
                    if let Some(dst) = self.entries.get_mut(j) {
                        *dst = prev;
                    }
                    j = prev_idx;
                }
                if let Some(dst) = self.entries.get_mut(j) {
                    *dst = key;
                }
                i = i.saturating_add(1);
            }
            let take = if n < out.len() { n } else { out.len() };
            let mut k = 0usize;
            while k < take {
                if let (Some(&src), Some(dst)) = (self.entries.get(k), out.get_mut(k)) {
                    *dst = src;
                }
                k = k.saturating_add(1);
            }
            let overflowed = self.overflowed || n > out.len();
            self.len = 0;
            self.first_event_ns = None;
            self.last_event_ns = None;
            self.overflowed = false;
            (take, overflowed)
        }
    }
}

pub use debounce::{ChangedToken, DebounceOpts, WatchDebouncer};

#[cfg(target_os = "macos")]
mod imp {
    use core::mem::MaybeUninit;

    use super::{
        Errno, Fd, MAX_WATCHED_FDS, Path, Timespec, WatchError, WatchEvent, WatchEventKind,
        WatchToken, io,
    };

    struct WatchedEntry {
        fd: io::OwnedFd,
        token: WatchToken,
    }

    /// macOS `kqueue` + `EVFILT_VNODE` file watcher with bounded descriptor table and clean `Drop`.
    pub struct FsWatcher {
        kq: io::OwnedFd,
        entries: [Option<WatchedEntry>; MAX_WATCHED_FDS],
        len: usize,
    }

    const VNODE_NOTES: io::NoteFlags = io::NoteFlags::WRITE
        .with(io::NoteFlags::RENAME)
        .with(io::NoteFlags::ATTRIB)
        .with(io::NoteFlags::EXTEND)
        .with(io::NoteFlags::DELETE)
        .with(io::NoteFlags::REVOKE);

    const REARM_NOTES: io::NoteFlags = io::NoteFlags::RENAME
        .with(io::NoteFlags::DELETE)
        .with(io::NoteFlags::REVOKE);

    impl FsWatcher {
        /// Opens a new `kqueue` instance for file watching.
        #[blaze::noalloc]
        #[blaze::nopanic]
        pub fn new() -> Result<FsWatcher, WatchError> {
            let kq = io::kqueue().map_err(|errno| WatchError::Sys { op: "kqueue", errno })?;
            Ok(FsWatcher {
                kq,
                entries: [const { None }; MAX_WATCHED_FDS],
                len: 0,
            })
        }

        /// Underlying `kqueue` descriptor, ready for `POLLIN` whenever a vnode event is queued.
        #[blaze::noalloc]
        #[blaze::nopanic]
        pub fn poll_fd(&self) -> Fd {
            self.kq.fd()
        }

        /// Number of currently watched paths.
        #[blaze::noalloc]
        #[blaze::nopanic]
        pub const fn len(&self) -> usize {
            self.len
        }

        /// Whether no paths are currently watched.
        #[blaze::noalloc]
        #[blaze::nopanic]
        pub const fn is_empty(&self) -> bool {
            self.len == 0
        }

        /// Registers or re-arms `path` under `token` using `O_EVTONLY | O_CLOEXEC` and `EVFILT_VNODE`.
        #[blaze::noalloc]
        #[blaze::nopanic]
        pub fn watch_path(&mut self, path: Path<'_>, token: WatchToken) -> Result<(), WatchError> {
            let mut existing: Option<usize> = None;
            let mut free: Option<usize> = None;
            let mut idx = 0usize;
            while idx < MAX_WATCHED_FDS {
                match self.entries.get(idx) {
                    Some(Some(entry)) if entry.token == token => {
                        existing = Some(idx);
                        break;
                    }
                    Some(Some(_)) => {}
                    Some(None) if free.is_none() => free = Some(idx),
                    Some(None) | None => {}
                }
                idx = idx.saturating_add(1);
            }
            let slot = match existing {
                Some(i) => i,
                None => match free {
                    Some(i) => i,
                    None => return Err(WatchError::TableFull { capacity: MAX_WATCHED_FDS }),
                },
            };

            let fd = io::open(
                path,
                io::OpenFlags::EVTONLY.with(io::OpenFlags::CLOSE_ON_EXEC),
                0,
            )
            .map_err(|errno| WatchError::Sys { op: "open(O_EVTONLY)", errno })?;

            let change = io::Kevent {
                ident: fd.fd().raw() as usize,
                filter: io::Filter::VNODE,
                flags: io::KeventFlags::ADD
                    .with(io::KeventFlags::CLEAR)
                    .with(io::KeventFlags::ENABLE)
                    .with(io::KeventFlags::RECEIPT),
                fflags: VNODE_NOTES,
                data: 0,
                udata: token.0 as usize,
            };
            let mut receipt = [MaybeUninit::<io::Kevent>::uninit(); 1];
            let got = io::kevent_uninit(self.kq.fd(), &[change], &mut receipt, Some(Timespec::ZERO))
                .map_err(|errno| WatchError::Sys { op: "kevent(EV_ADD)", errno })?;
            if let Some(ev) = got.first() {
                let flags = ev.flags;
                let data = ev.data;
                if flags.contains(io::KeventFlags::ERROR) && data != 0 {
                    return Err(WatchError::Sys {
                        op: "kevent(EVFILT_VNODE)",
                        errno: Errno::from_raw(data as u16),
                    });
                }
            }

            if let Some(entry_slot) = self.entries.get_mut(slot) {
                let was_empty = entry_slot.is_none();
                // Replacing `Some(old)` drops the old `OwnedFd`, automatically removing its old
                // `EVFILT_VNODE` filter from `self.kq`.
                *entry_slot = Some(WatchedEntry { fd, token });
                if was_empty {
                    self.len = self.len.saturating_add(1);
                }
            }
            Ok(())
        }

        /// Removes `token` from the watch table and closes its descriptor.
        #[blaze::noalloc]
        #[blaze::nopanic]
        pub fn unwatch(&mut self, token: WatchToken) -> bool {
            let mut idx = 0usize;
            while idx < MAX_WATCHED_FDS {
                if let Some(entry_slot) = self.entries.get_mut(idx)
                    && entry_slot.as_ref().is_some_and(|e| e.token == token)
                {
                    *entry_slot = None;
                    self.len = self.len.saturating_sub(1);
                    return true;
                }
                idx = idx.saturating_add(1);
            }
            false
        }

        /// Waits up to `timeout` for OS file-change events, writing up to `out.len()` events.
        ///
        /// Bounded by `timeout` (Rule 18). Returns `Ok(0)` on timeout or `EINTR`.
        #[blaze::noalloc]
        #[blaze::nopanic]
        pub fn wait(
            &mut self,
            timeout: Timespec,
            out: &mut [WatchEvent],
        ) -> Result<usize, WatchError> {
            if out.is_empty() {
                return Ok(0);
            }
            const BATCH: usize = 64;
            let mut raw = [const { MaybeUninit::<io::Kevent>::uninit() }; BATCH];
            let cap = if out.len() < BATCH { out.len() } else { BATCH };
            let Some(raw_slice) = raw.get_mut(..cap) else {
                return Ok(0);
            };
            let events = match io::kevent_uninit(self.kq.fd(), &[], raw_slice, Some(timeout)) {
                Ok(ev) => ev,
                Err(Errno::Intr) => return Ok(0),
                Err(errno) => return Err(WatchError::Sys { op: "kevent(wait)", errno }),
            };
            let mut written = 0usize;
            for ev in events.iter() {
                let filter = ev.filter;
                if filter != io::Filter::VNODE {
                    continue;
                }
                let fflags = ev.fflags;
                let udata = ev.udata;
                let mut kind = WatchEventKind::NONE;
                if fflags.contains(io::NoteFlags::WRITE) {
                    kind = kind.with(WatchEventKind::WRITE);
                }
                if fflags.contains(io::NoteFlags::RENAME) {
                    kind = kind.with(WatchEventKind::RENAME);
                }
                if fflags.contains(io::NoteFlags::ATTRIB) {
                    kind = kind.with(WatchEventKind::ATTRIB);
                }
                if fflags.contains(io::NoteFlags::EXTEND) {
                    kind = kind.with(WatchEventKind::EXTEND);
                }
                if fflags.contains(io::NoteFlags::DELETE) {
                    kind = kind.with(WatchEventKind::DELETE);
                }
                if fflags.contains(io::NoteFlags::REVOKE) {
                    kind = kind.with(WatchEventKind::REVOKE);
                }
                let needs_rearm = (fflags.bits() & REARM_NOTES.bits()) != 0;
                if let Some(dst) = out.get_mut(written) {
                    *dst = WatchEvent {
                        token: WatchToken(udata as u32),
                        kind,
                        needs_rearm,
                    };
                    written = written.saturating_add(1);
                }
            }
            Ok(written)
        }
    }
}

#[cfg(target_os = "linux")]
mod imp {
    use super::{
        Errno, Fd, MAX_WATCHED_FDS, Path, Timespec, WatchError, WatchEvent, WatchEventKind,
        WatchToken, io,
    };

    #[derive(Clone, Copy)]
    struct WatchedEntry {
        wd: io::Watch,
        token: WatchToken,
    }

    /// Linux `inotify` + `poll` file watcher with bounded watch table and clean `Drop`.
    pub struct FsWatcher {
        inotify: io::OwnedFd,
        entries: [Option<WatchedEntry>; MAX_WATCHED_FDS],
        len: usize,
    }

    const INOTIFY_MASK: io::InotifyMask = io::InotifyMask::MODIFY
        .with(io::InotifyMask::CLOSE_WRITE)
        .with(io::InotifyMask::MOVED_TO)
        .with(io::InotifyMask::CREATE)
        .with(io::InotifyMask::DELETE_SELF)
        .with(io::InotifyMask::MOVE_SELF)
        .with(io::InotifyMask::ATTRIB);

    const LINUX_WRITE_MASK: io::InotifyMask =
        io::InotifyMask::MODIFY.with(io::InotifyMask::CLOSE_WRITE);
    const LINUX_RENAME_MASK: io::InotifyMask =
        io::InotifyMask::MOVED_TO.with(io::InotifyMask::MOVE_SELF);
    const LINUX_REARM_MASK: io::InotifyMask = io::InotifyMask::DELETE_SELF
        .with(io::InotifyMask::MOVE_SELF)
        .with(io::InotifyMask::IGNORED);

    impl FsWatcher {
        /// Opens a non-blocking, close-on-exec `inotify` instance.
        #[blaze::noalloc]
        #[blaze::nopanic]
        pub fn new() -> Result<FsWatcher, WatchError> {
            let inotify = io::inotify_init1(
                io::InotifyFlags::NONBLOCK.with(io::InotifyFlags::CLOSE_ON_EXEC),
            )
            .map_err(|errno| WatchError::Sys { op: "inotify_init1", errno })?;
            Ok(FsWatcher {
                inotify,
                entries: [None; MAX_WATCHED_FDS],
                len: 0,
            })
        }

        /// Underlying `inotify` descriptor, ready for `POLLIN` whenever events are queued.
        #[blaze::noalloc]
        #[blaze::nopanic]
        pub fn poll_fd(&self) -> Fd {
            self.inotify.fd()
        }

        /// Number of currently watched paths.
        #[blaze::noalloc]
        #[blaze::nopanic]
        pub const fn len(&self) -> usize {
            self.len
        }

        /// Whether no paths are currently watched.
        #[blaze::noalloc]
        #[blaze::nopanic]
        pub const fn is_empty(&self) -> bool {
            self.len == 0
        }

        /// Registers or re-arms `path` under `token`.
        #[blaze::noalloc]
        #[blaze::nopanic]
        pub fn watch_path(&mut self, path: Path<'_>, token: WatchToken) -> Result<(), WatchError> {
            let mut existing: Option<usize> = None;
            let mut free: Option<usize> = None;
            let mut idx = 0usize;
            while idx < MAX_WATCHED_FDS {
                match self.entries.get(idx).copied().flatten() {
                    Some(entry) if entry.token == token => {
                        existing = Some(idx);
                        break;
                    }
                    Some(_) => {}
                    None if free.is_none() => free = Some(idx),
                    None => {}
                }
                idx = idx.saturating_add(1);
            }
            let slot = match existing {
                Some(i) => i,
                None => match free {
                    Some(i) => i,
                    None => return Err(WatchError::TableFull { capacity: MAX_WATCHED_FDS }),
                },
            };

            let wd = io::inotify_add_watch(self.inotify.fd(), path, INOTIFY_MASK)
                .map_err(|errno| WatchError::Sys { op: "inotify_add_watch", errno })?;

            if let Some(entry_slot) = self.entries.get_mut(slot) {
                if let Some(old) = *entry_slot
                    && old.wd != wd
                {
                    let _ = io::inotify_rm_watch(self.inotify.fd(), old.wd);
                }
                let was_empty = entry_slot.is_none();
                *entry_slot = Some(WatchedEntry { wd, token });
                if was_empty {
                    self.len = self.len.saturating_add(1);
                }
            }
            Ok(())
        }

        /// Removes `token` from the inotify watch set.
        #[blaze::noalloc]
        #[blaze::nopanic]
        pub fn unwatch(&mut self, token: WatchToken) -> bool {
            let mut idx = 0usize;
            while idx < MAX_WATCHED_FDS {
                if let Some(entry_slot) = self.entries.get_mut(idx)
                    && let Some(entry) = *entry_slot
                    && entry.token == token
                {
                    let _ = io::inotify_rm_watch(self.inotify.fd(), entry.wd);
                    *entry_slot = None;
                    self.len = self.len.saturating_sub(1);
                    return true;
                }
                idx = idx.saturating_add(1);
            }
            false
        }

        #[blaze::noalloc]
        #[blaze::nopanic]
        fn token_of(&self, wd: io::Watch) -> Option<WatchToken> {
            let mut idx = 0usize;
            while idx < MAX_WATCHED_FDS {
                if let Some(Some(entry)) = self.entries.get(idx)
                    && entry.wd == wd
                {
                    return Some(entry.token);
                }
                idx = idx.saturating_add(1);
            }
            None
        }

        /// Waits up to `timeout` via `poll` and drains queued inotify events into `out`.
        #[blaze::noalloc]
        #[blaze::nopanic]
        pub fn wait(
            &mut self,
            timeout: Timespec,
            out: &mut [WatchEvent],
        ) -> Result<usize, WatchError> {
            if out.is_empty() {
                return Ok(0);
            }
            let mut pfd = [io::PollFd::new(self.inotify.fd(), io::PollEvents::IN)];
            match io::poll(&mut pfd, Some(timeout)) {
                Ok(0) => return Ok(0),
                Err(Errno::Intr) => return Ok(0),
                Err(errno) => return Err(WatchError::Sys { op: "poll(inotify)", errno }),
                Ok(_) => {}
            }
            let mut buf = [0u8; 4096];
            let n = match io::read(self.inotify.fd(), &mut buf) {
                Ok(n) => n,
                Err(Errno::Again | Errno::Intr) => return Ok(0),
                Err(errno) => return Err(WatchError::Sys { op: "read(inotify)", errno }),
            };
            let Some(read_bytes) = buf.get(..n) else {
                return Ok(0);
            };
            let mut written = 0usize;
            for ev in io::InotifyEvents::new(read_bytes) {
                let Some(token) = self.token_of(ev.watch) else {
                    continue;
                };
                let mask = ev.mask;
                let mut kind = WatchEventKind::NONE;
                if (mask.bits() & LINUX_WRITE_MASK.bits()) != 0 {
                    kind = kind.with(WatchEventKind::WRITE);
                }
                if (mask.bits() & LINUX_RENAME_MASK.bits()) != 0 {
                    kind = kind.with(WatchEventKind::RENAME);
                }
                if mask.contains(io::InotifyMask::ATTRIB) {
                    kind = kind.with(WatchEventKind::ATTRIB);
                }
                if mask.contains(io::InotifyMask::CREATE) {
                    kind = kind.with(WatchEventKind::CREATE);
                }
                if mask.contains(io::InotifyMask::DELETE_SELF) {
                    kind = kind.with(WatchEventKind::DELETE);
                }
                if mask.contains(io::InotifyMask::IGNORED) {
                    kind = kind.with(WatchEventKind::REVOKE);
                }
                let needs_rearm = (mask.bits() & LINUX_REARM_MASK.bits()) != 0;
                if let Some(dst) = out.get_mut(written) {
                    *dst = WatchEvent { token, kind, needs_rearm };
                    written = written.saturating_add(1);
                }
            }
            Ok(written)
        }
    }

    impl Drop for FsWatcher {
        fn drop(&mut self) {
            let mut idx = 0usize;
            while idx < MAX_WATCHED_FDS {
                if let Some(entry_slot) = self.entries.get_mut(idx)
                    && let Some(entry) = entry_slot.take()
                {
                    let _ = io::inotify_rm_watch(self.inotify.fd(), entry.wd);
                }
                idx = idx.saturating_add(1);
            }
        }
    }
}

#[cfg(target_os = "windows")]
mod imp {
    use super::{
        Errno, Fd, MAX_WATCHED_FDS, Path, Timespec, WatchError, WatchEvent, WatchToken,
    };
    use crate::win_pure::parse_windows_notify_buffer;
    use crate::windows::{
        Bool, Handle, OwnedHandle, WinError,
        foundation::{ERROR_IO_PENDING, WAIT_TIMEOUT},
        fs::{
            CreateFileW, FILE_FLAG_BACKUP_SEMANTICS, FILE_FLAG_OVERLAPPED, FILE_LIST_DIRECTORY,
            FILE_NOTIFY_CHANGE_ATTRIBUTES, FILE_NOTIFY_CHANGE_CREATION,
            FILE_NOTIFY_CHANGE_DIR_NAME, FILE_NOTIFY_CHANGE_FILE_NAME,
            FILE_NOTIFY_CHANGE_LAST_WRITE, FILE_NOTIFY_CHANGE_SIZE, FILE_SHARE_DELETE,
            FILE_SHARE_READ, FILE_SHARE_WRITE, OPEN_EXISTING, ReadDirectoryChangesW,
        },
        io::{
            CancelIoEx, GetOverlappedResult, OVERLAPPED, OVERLAPPED_ENTRY,
            associate_completion_port, create_completion_port, get_completions,
        },
    };

    const NOTIFY_FILTER: u32 = FILE_NOTIFY_CHANGE_FILE_NAME
        | FILE_NOTIFY_CHANGE_DIR_NAME
        | FILE_NOTIFY_CHANGE_ATTRIBUTES
        | FILE_NOTIFY_CHANGE_SIZE
        | FILE_NOTIFY_CHANGE_LAST_WRITE
        | FILE_NOTIFY_CHANGE_CREATION;

    struct WatchedEntry {
        dir: OwnedHandle,
        token: WatchToken,
    }

    /// Windows `ReadDirectoryChangesW` + IOCP file watcher with bounded handle table and clean `Drop`.
    pub struct FsWatcher {
        port: OwnedHandle,
        entries: [Option<WatchedEntry>; MAX_WATCHED_FDS],
        len: usize,
    }

    #[blaze::noalloc]
    #[blaze::nopanic]
    fn utf8_to_wide_nul(bytes: &[u8], out: &mut [u16]) -> Result<usize, WatchError> {
        let Ok(text) = core::str::from_utf8(bytes) else {
            return Err(WatchError::Sys { op: "utf8_to_wide", errno: Errno::Inval });
        };
        let mut len: usize = 0;
        let mut pair = [0u16; 2];
        for ch in text.chars() {
            let encoded = ch.encode_utf16(&mut pair);
            for &unit in encoded.iter() {
                let Some(slot) = out.get_mut(len) else {
                    return Err(WatchError::Sys { op: "utf8_to_wide", errno: Errno::NameTooLong });
                };
                *slot = unit;
                len = len.wrapping_add(1);
            }
        }
        let Some(nul) = out.get_mut(len) else {
            return Err(WatchError::Sys { op: "utf8_to_wide", errno: Errno::NameTooLong });
        };
        *nul = 0;
        Ok(len)
    }

    #[blaze::noalloc]
    #[blaze::nopanic]
    fn timeout_to_ms(timeout: Timespec) -> u32 {
        if timeout.sec < 0 || (timeout.sec == 0 && timeout.nsec <= 0) {
            return 0;
        }
        let nsec = if timeout.nsec < 0 { 0u64 } else { timeout.nsec.cast_unsigned() };
        let ms = timeout
            .sec
            .cast_unsigned()
            .saturating_mul(1_000)
            .saturating_add(nsec.saturating_add(999_999) / 1_000_000);
        let max_ms = u64::from(u32::MAX.wrapping_sub(1));
        let clamped = if ms > max_ms { max_ms } else { ms };
        let [b0, b1, b2, b3, ..] = clamped.to_le_bytes();
        u32::from_le_bytes([b0, b1, b2, b3])
    }

    #[blaze::noalloc]
    #[blaze::nopanic]
    const fn u32_to_usize(v: u32) -> usize {
        let [b0, b1, b2, b3] = v.to_le_bytes();
        #[cfg(target_pointer_width = "64")]
        {
            usize::from_le_bytes([b0, b1, b2, b3, 0, 0, 0, 0])
        }
        #[cfg(target_pointer_width = "32")]
        {
            usize::from_le_bytes([b0, b1, b2, b3])
        }
    }

    impl FsWatcher {
        /// Creates an IOCP port backing `ReadDirectoryChangesW` directory watches.
        #[blaze::noalloc]
        #[blaze::nopanic]
        pub fn new() -> Result<FsWatcher, WatchError> {
            let raw = create_completion_port(1).map_err(|err| WatchError::Sys {
                op: "CreateIoCompletionPort",
                errno: err.to_errno(),
            })?;
            // SAFETY: `create_completion_port` returned a fresh handle owned by this watcher.
            let port = unsafe { OwnedHandle::from_raw(raw) };
            Ok(FsWatcher {
                port,
                entries: [const { None }; MAX_WATCHED_FDS],
                len: 0,
            })
        }

        /// Windows uses IOCP handles rather than POSIX file descriptors; returns sentinel `-1`.
        #[blaze::noalloc]
        #[blaze::nopanic]
        pub fn poll_fd(&self) -> Fd {
            Fd::new(-1)
        }

        /// Number of currently watched paths.
        #[blaze::noalloc]
        #[blaze::nopanic]
        pub const fn len(&self) -> usize {
            self.len
        }

        /// Whether no paths are currently watched.
        #[blaze::noalloc]
        #[blaze::nopanic]
        pub const fn is_empty(&self) -> bool {
            self.len == 0
        }

        /// Opens directory `path` for overlapped `ReadDirectoryChangesW` monitoring under `token`.
        #[blaze::noalloc]
        #[blaze::nopanic]
        pub fn watch_path(&mut self, path: Path<'_>, token: WatchToken) -> Result<(), WatchError> {
            let mut existing: Option<usize> = None;
            let mut free: Option<usize> = None;
            let mut idx = 0usize;
            while idx < MAX_WATCHED_FDS {
                match self.entries.get(idx) {
                    Some(Some(entry)) if entry.token == token => {
                        existing = Some(idx);
                        break;
                    }
                    Some(Some(_)) => {}
                    Some(None) if free.is_none() => free = Some(idx),
                    Some(None) | None => {}
                }
                idx = idx.saturating_add(1);
            }
            let slot = match existing {
                Some(i) => i,
                None => match free {
                    Some(i) => i,
                    None => return Err(WatchError::TableFull { capacity: MAX_WATCHED_FDS }),
                },
            };

            let mut wide = [0u16; 1024];
            let _written = utf8_to_wide_nul(path.bytes(), &mut wide)?;
            // SAFETY: `wide` is NUL-terminated UTF-16 written by `utf8_to_wide_nul`.
            let raw = unsafe {
                CreateFileW(
                    wide.as_ptr(),
                    FILE_LIST_DIRECTORY,
                    FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE,
                    core::ptr::null(),
                    OPEN_EXISTING,
                    FILE_FLAG_BACKUP_SEMANTICS | FILE_FLAG_OVERLAPPED,
                    Handle::NULL,
                )
            };
            if raw.is_invalid() {
                return Err(WatchError::Sys {
                    op: "CreateFileW(dir)",
                    errno: WinError::last().to_errno(),
                });
            }
            // SAFETY: `CreateFileW` returned a fresh handle owned by this entry.
            let dir = unsafe { OwnedHandle::from_raw(raw) };
            associate_completion_port(dir.handle(), self.port.handle(), slot).map_err(|err| {
                WatchError::Sys {
                    op: "CreateIoCompletionPort(bind)",
                    errno: err.to_errno(),
                }
            })?;

            if let Some(entry_slot) = self.entries.get_mut(slot) {
                let was_empty = entry_slot.is_none();
                *entry_slot = Some(WatchedEntry { dir, token });
                if was_empty {
                    self.len = self.len.saturating_add(1);
                }
            }
            Ok(())
        }

        /// Removes `token` from the watch table and closes its directory handle.
        #[blaze::noalloc]
        #[blaze::nopanic]
        pub fn unwatch(&mut self, token: WatchToken) -> bool {
            let mut idx = 0usize;
            while idx < MAX_WATCHED_FDS {
                if let Some(entry_slot) = self.entries.get_mut(idx)
                    && entry_slot.as_ref().is_some_and(|e| e.token == token)
                {
                    *entry_slot = None;
                    self.len = self.len.saturating_sub(1);
                    return true;
                }
                idx = idx.saturating_add(1);
            }
            false
        }

        /// Issues bounded `ReadDirectoryChangesW` reads across watched directories, waits up to
        /// `timeout` on the IOCP port, cancels & drains every remaining overlapped request before
        /// returning, and decodes completed `FILE_NOTIFY_INFORMATION` records into `out`.
        #[blaze::noalloc]
        #[blaze::nopanic]
        pub fn wait(
            &mut self,
            timeout: Timespec,
            out: &mut [WatchEvent],
        ) -> Result<usize, WatchError> {
            if out.is_empty() || self.len == 0 {
                return Ok(0);
            }

            const BATCH_SLOTS: usize = 16;
            const BUF_BYTES: usize = 512;

            /// `ReadDirectoryChangesW` requires a DWORD-aligned (4-byte aligned) output buffer.
            #[repr(C, align(4))]
            #[derive(Clone, Copy)]
            struct AlignedNotifyBuf([u8; BUF_BYTES]);

            let mut slot_indices = [0usize; BATCH_SLOTS];
            let mut active = 0usize;
            let mut idx = 0usize;
            while idx < MAX_WATCHED_FDS && active < BATCH_SLOTS {
                if let Some(Some(_)) = self.entries.get(idx) {
                    if let Some(dst) = slot_indices.get_mut(active) {
                        *dst = idx;
                        active = active.wrapping_add(1);
                    }
                }
                idx = idx.wrapping_add(1);
            }
            if active == 0 {
                return Ok(0);
            }

            let mut overlapped = [OVERLAPPED::default(); BATCH_SLOTS];
            let mut bufs = [AlignedNotifyBuf([0u8; BUF_BYTES]); BATCH_SLOTS];
            let mut armed = [false; BATCH_SLOTS];
            const BUF_LEN_U32: u32 = 512;

            let mut k = 0usize;
            while k < active {
                let slot = match slot_indices.get(k) {
                    Some(&s) => s,
                    None => break,
                };
                if let (Some(Some(entry)), Some(ov), Some(buf), Some(flag)) = (
                    self.entries.get(slot),
                    overlapped.get_mut(k),
                    bufs.get_mut(k),
                    armed.get_mut(k),
                ) {
                    // SAFETY: `ov` and `buf` (4-byte aligned) stay alive and unmoved until every
                    // armed operation either completes on the port or is cancelled and drained
                    // below before return.
                    let ok = unsafe {
                        ReadDirectoryChangesW(
                            entry.dir.handle(),
                            buf.0.as_mut_ptr().cast(),
                            BUF_LEN_U32,
                            Bool::FALSE,
                            NOTIFY_FILTER,
                            core::ptr::null_mut(),
                            core::ptr::from_mut(ov),
                            None,
                        )
                    };
                    if ok.is_true() {
                        *flag = true;
                    } else {
                        let err = WinError::last();
                        if err.code() == ERROR_IO_PENDING {
                            *flag = true;
                        }
                    }
                }
                k = k.wrapping_add(1);
            }

            let mut completions = [OVERLAPPED_ENTRY::default(); BATCH_SLOTS];
            let got = match get_completions(self.port.handle(), &mut completions, timeout_to_ms(timeout)) {
                Ok(n) => n,
                Err(err) if err.code() == WAIT_TIMEOUT => 0,
                Err(err) => {
                    // Cancel & drain every armed overlapped op before propagating the error.
                    let mut c = 0usize;
                    while c < active {
                        if let (Some(&slot), Some(ov), Some(&true)) =
                            (slot_indices.get(c), overlapped.get(c), armed.get(c))
                            && let Some(Some(entry)) = self.entries.get(slot)
                        {
                            // SAFETY: `ov` is still live on our stack frame.
                            unsafe { CancelIoEx(entry.dir.handle(), core::ptr::from_ref(ov)) };
                            let mut ignored_bytes = 0u32;
                            // SAFETY: wait until kernel releases `ov` and `bufs[c]`.
                            unsafe {
                                GetOverlappedResult(
                                    entry.dir.handle(),
                                    core::ptr::from_ref(ov),
                                    &raw mut ignored_bytes,
                                    Bool::TRUE,
                                )
                            };
                        }
                        c = c.wrapping_add(1);
                    }
                    return Err(WatchError::Sys {
                        op: "GetQueuedCompletionStatusEx",
                        errno: err.to_errno(),
                    });
                }
            };

            let mut completed_flag = [false; BATCH_SLOTS];
            let mut written = 0usize;

            let mut c = 0usize;
            while c < got {
                let Some(entry_ev) = completions.get(c) else {
                    break;
                };
                let slot = entry_ev.lpCompletionKey;
                let mut m = 0usize;
                while m < active {
                    if let (Some(&s), Some(ov)) = (slot_indices.get(m), overlapped.get(m))
                        && s == slot
                        && core::ptr::eq(entry_ev.lpOverlapped, core::ptr::from_ref(ov))
                    {
                        if let Some(done) = completed_flag.get_mut(m) {
                            *done = true;
                        }
                        let bytes = u32_to_usize(entry_ev.dwNumberOfBytesTransferred).min(BUF_BYTES);
                        if let (Some(Some(watched)), Some(buf), Some(dst)) = (
                            self.entries.get(slot),
                            bufs.get(m),
                            out.get_mut(written..),
                        ) && let Some(slice) = buf.0.get(..bytes)
                        {
                            let parsed = parse_windows_notify_buffer(slice, watched.token, dst);
                            written = written.saturating_add(parsed);
                        }
                        break;
                    }
                    m = m.wrapping_add(1);
                }
                c = c.wrapping_add(1);
            }

            // Cancel and synchronously drain any still-armed overlapped operations before popping
            // the stack frame so the kernel never writes into freed stack buffers.
            let mut d = 0usize;
            while d < active {
                if let (Some(&slot), Some(ov), Some(&true), Some(&false)) = (
                    slot_indices.get(d),
                    overlapped.get(d),
                    armed.get(d),
                    completed_flag.get(d),
                ) && let Some(Some(entry)) = self.entries.get(slot)
                {
                    // SAFETY: `ov` is live on this stack frame.
                    unsafe { CancelIoEx(entry.dir.handle(), core::ptr::from_ref(ov)) };
                    let mut ignored_bytes = 0u32;
                    // SAFETY: blocks until the cancelled op has released `ov` and `bufs[d]`.
                    unsafe {
                        GetOverlappedResult(
                            entry.dir.handle(),
                            core::ptr::from_ref(ov),
                            &raw mut ignored_bytes,
                            Bool::TRUE,
                        )
                    };
                }
                d = d.wrapping_add(1);
            }

            // Drain any queued cancellation completion packets without blocking so the port stays
            // clean for the next `wait`.
            let mut drain_buf = [OVERLAPPED_ENTRY::default(); BATCH_SLOTS];
            let mut drained = 0u32;
            const DRAIN_CAP: u32 = 16;
            // SAFETY: `drain_buf` holds `DRAIN_CAP` writable entries and `drained` is a live `u32`.
            unsafe {
                crate::windows::io::GetQueuedCompletionStatusEx(
                    self.port.handle(),
                    drain_buf.as_mut_ptr(),
                    DRAIN_CAP,
                    &raw mut drained,
                    0,
                    Bool::FALSE,
                )
            };

            Ok(written)
        }
    }
}

#[cfg(not(any(target_os = "macos", target_os = "linux", target_os = "windows")))]
mod imp {
    use super::{Fd, Path, Timespec, WatchError, WatchEvent, WatchToken};

    /// Stub refusal on unsupported platforms (Rule 3: typed error, never a silent fallback).
    pub struct FsWatcher;

    impl FsWatcher {
        pub fn new() -> Result<FsWatcher, WatchError> {
            Err(WatchError::Unsupported)
        }

        pub fn poll_fd(&self) -> Fd {
            Fd::new(-1)
        }

        pub const fn len(&self) -> usize {
            0
        }

        pub const fn is_empty(&self) -> bool {
            true
        }

        pub fn watch_path(&mut self, _path: Path<'_>, _token: WatchToken) -> Result<(), WatchError> {
            Err(WatchError::Unsupported)
        }

        pub fn unwatch(&mut self, _token: WatchToken) -> bool {
            false
        }

        pub fn wait(
            &mut self,
            _timeout: Timespec,
            _out: &mut [WatchEvent],
        ) -> Result<usize, WatchError> {
            Err(WatchError::Unsupported)
        }
    }
}

pub use imp::FsWatcher;

#[cfg(test)]
mod tests {
    use super::*;

    /// Deterministic sans-IO test: collapses editor save bursts (write + atomic rename + chmod)
    /// within the 40 ms quiet window into one deterministic sorted batch.
    #[test]
    fn debouncer_coalesces_save_burst_deterministically() {
        let mut deb = WatchDebouncer::new(DebounceOpts::DEFAULT);
        assert_eq!(deb.next_deadline_ns(), None);

        // Editor save burst for token 7 (write at t=10ms, rename at t=20ms, attrib at t=30ms)
        // interleaved with token 2 (write at t=15ms).
        let ms = |n: u64| n * 1_000_000;
        assert!(deb.record(
            WatchEvent { token: WatchToken(7), kind: WatchEventKind::WRITE, needs_rearm: false },
            ms(10),
        ));
        assert!(deb.record(
            WatchEvent { token: WatchToken(2), kind: WatchEventKind::WRITE, needs_rearm: false },
            ms(15),
        ));
        assert!(deb.record(
            WatchEvent { token: WatchToken(7), kind: WatchEventKind::RENAME, needs_rearm: true },
            ms(20),
        ));
        assert!(deb.record(
            WatchEvent { token: WatchToken(7), kind: WatchEventKind::ATTRIB, needs_rearm: false },
            ms(30),
        ));

        // Quiet deadline is last_event(30ms) + 40ms = 70ms (< first(10ms) + 250ms = 260ms).
        assert_eq!(deb.next_deadline_ns(), Some(ms(70)));
        assert!(!deb.is_ready(ms(69)));
        let mut batch = [ChangedToken::EMPTY; 8];
        assert_eq!(deb.drain_ready(ms(69), &mut batch), (0, false));

        // At t=70ms the coalesced batch flushes in ascending WatchToken order (2 before 7).
        assert!(deb.is_ready(ms(70)));
        let (n, overflow) = deb.drain_ready(ms(70), &mut batch);
        assert!(!overflow);
        assert_eq!(n, 2);
        assert_eq!(batch[0].token, WatchToken(2));
        assert_eq!(batch[0].coalesced_events, 1);
        assert!(!batch[0].needs_rearm);

        assert_eq!(batch[1].token, WatchToken(7));
        assert_eq!(batch[1].coalesced_events, 3);
        assert!(batch[1].needs_rearm);
        assert!(batch[1].kind.contains(WatchEventKind::WRITE));
        assert!(batch[1].kind.contains(WatchEventKind::RENAME));
        assert!(batch[1].kind.contains(WatchEventKind::ATTRIB));
        assert_eq!(deb.pending_len(), 0);
        assert_eq!(deb.next_deadline_ns(), None);
    }

    /// Bounded max-latency test (Rule 18): continuous writes every 10 ms cannot starve flush
    /// past `max_latency_ns`.
    #[test]
    fn debouncer_respects_max_latency_under_continuous_writes() {
        let ms = |n: u64| n * 1_000_000;
        let mut deb = WatchDebouncer::new(DebounceOpts {
            quiet_window_ns: ms(40),
            max_latency_ns: ms(100),
        });
        let mut t = ms(0);
        while t < ms(100) {
            assert!(deb.record(
                WatchEvent { token: WatchToken(1), kind: WatchEventKind::WRITE, needs_rearm: false },
                t,
            ));
            let mut out = [ChangedToken::EMPTY; 4];
            assert_eq!(deb.drain_ready(t, &mut out), (0, false));
            t += ms(10);
        }
        assert_eq!(deb.next_deadline_ns(), Some(ms(100)));
        let mut out = [ChangedToken::EMPTY; 4];
        let (n, overflow) = deb.drain_ready(ms(100), &mut out);
        assert!(!overflow);
        assert_eq!(n, 1);
        assert_eq!(out[0].coalesced_events, 10);
    }

    /// Real OS test: verifies `FsWatcher` detects both an in-place file write AND an atomic
    /// temp-file rename-over-target within a bounded timeout, and re-arms cleanly.
    #[cfg(any(target_os = "macos", target_os = "linux"))]
    #[test]
    fn fs_watch_detects_write_and_atomic_rename() {
        use std::ffi::CString;
        use std::fs;
        use std::io::Write;
        use std::time::Duration;

        let pid = std::process::id();
        let dir = std::env::temp_dir().join(format!("blaze-sys-fs-watch-test-{pid}"));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).expect("create temp test dir");
        let file = dir.join("app.rs");
        fs::write(&file, b"fn tick() -> i32 { 1 }\n").expect("write initial file");

        let c_file = CString::new(file.to_str().expect("utf8 path")).expect("cstr path");
        let c_dir = CString::new(dir.to_str().expect("utf8 dir")).expect("cstr dir");
        let file_path = Path::new(&c_file);
        let dir_path = Path::new(&c_dir);

        let mut watcher = FsWatcher::new().expect("FsWatcher::new");
        watcher.watch_path(file_path, WatchToken(10)).expect("watch file");
        watcher.watch_path(dir_path, WatchToken(20)).expect("watch dir");
        assert_eq!(watcher.len(), 2);

        // 1. In-place write must be observed within bounded 500ms timeout.
        {
            let mut f = fs::OpenOptions::new().write(true).truncate(true).open(&file).expect("open");
            f.write_all(b"fn tick() -> i32 { 2 }\n").expect("write v2");
            f.flush().expect("flush");
        }
        let mut events = [WatchEvent::EMPTY; 16];
        let n = watcher
            .wait(Timespec::from_duration(Duration::from_millis(500)), &mut events)
            .expect("wait for write");
        assert!(n > 0, "expected OS event after in-place write");
        assert!(
            events[..n].iter().any(|e| {
                e.token == WatchToken(10)
                    && (e.kind.bits() & WatchEventKind::WRITE.with(WatchEventKind::EXTEND).bits())
                        != 0
            }),
            "expected WRITE/EXTEND event for token 10, got {:?}",
            &events[..n]
        );

        // 2. Atomic rename-over-target (standard editor save): write tmp + rename over `app.rs`.
        let tmp = dir.join("app.rs.tmp");
        fs::write(&tmp, b"fn tick() -> i32 { 3 }\n").expect("write tmp");
        fs::rename(&tmp, &file).expect("atomic rename");

        let mut saw_rename_or_dir = false;
        let mut needs_rearm = false;
        for _ in 0..4 {
            let got = watcher
                .wait(Timespec::from_duration(Duration::from_millis(250)), &mut events)
                .expect("wait for atomic rename");
            for ev in &events[..got] {
                if ev.token == WatchToken(10) && ev.needs_rearm {
                    needs_rearm = true;
                    saw_rename_or_dir = true;
                }
                if ev.token == WatchToken(20) {
                    saw_rename_or_dir = true;
                }
            }
            if saw_rename_or_dir {
                break;
            }
        }
        assert!(saw_rename_or_dir, "expected event for atomic rename-over-target");

        // Re-arming the replaced path works and detects a subsequent write to the new inode.
        if needs_rearm {
            watcher.watch_path(file_path, WatchToken(10)).expect("re-arm replaced file");
        }
        fs::write(&file, b"fn tick() -> i32 { 4 }\n").expect("write v4");
        let got = watcher
            .wait(Timespec::from_duration(Duration::from_millis(500)), &mut events)
            .expect("wait after re-arm");
        assert!(
            got > 0 && events[..got].iter().any(|e| e.token == WatchToken(10)),
            "expected event after re-arming replaced file, got {:?}",
            &events[..got]
        );

        assert!(watcher.unwatch(WatchToken(10)));
        assert_eq!(watcher.len(), 1);
        drop(watcher);
        let _ = fs::remove_dir_all(&dir);
    }
}
