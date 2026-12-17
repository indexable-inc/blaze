//! `#![no_std]` zero-alloc OS file watcher and `#![blaze::sans_io]` debounce core.
//!
//! Built on this crate's typed kernel bindings (Rule 30, Rule 87):
//! - **macOS:** `kqueue` + `EVFILT_VNODE` (`O_EVTONLY | O_CLOEXEC`, `NOTE_WRITE | NOTE_RENAME |
//!   NOTE_ATTRIB | NOTE_EXTEND | NOTE_DELETE | NOTE_REVOKE`), bounded descriptor table
//!   ([`MAX_WATCHED_FDS`]), clean `Drop` closing every watched descriptor, and timeout-bounded
//!   `kevent` waits (Rule 18).
//! - **Linux:** `inotify_init1(IN_NONBLOCK | IN_CLOEXEC)` + `inotify_add_watch`
//!   (`IN_MODIFY | IN_CLOSE_WRITE | IN_MOVED_FROM | IN_MOVED_TO | IN_CREATE | IN_DELETE | IN_DELETE_SELF | IN_MOVE_SELF |
//!   IN_ATTRIB`) + timeout-bounded `poll`, bounded watch table, and clean `Drop`.
//! - **Windows:** overlapped `ReadDirectoryChangesW` with one manual-reset event per directory.
//! - **Debounce core ([`debounce::WatchDebouncer`]):** `#![blaze::sans_io]` state machine that
//!   collapses editor save bursts (write + atomic rename + chmod) within a configurable quiet
//!   window (default 40 ms, capped at 250 ms) into one deterministic sorted batch of changed
//!   tokens.

use core::fmt;

#[cfg(any(target_os = "macos", all(target_os = "linux", any(target_arch = "x86_64", target_arch = "aarch64"))))]
use crate::posix::io;
use crate::{Errno, Fd, Path, Timespec};

/// Hard cap on simultaneously watched descriptors/watches in one [`FsWatcher`] (Rule 18).
pub const MAX_WATCHED_FDS: usize = if cfg!(windows) { 16 } else { 256 };

/// Default quiet window before flushing a coalesced edit burst: 40 ms.
pub const DEFAULT_QUIET_WINDOW_NS: u64 = 40_000_000;

/// Default upper bound on debounce latency under continuous writes: 250 ms (Rule 18).
pub const DEFAULT_MAX_LATENCY_NS: u64 = 250_000_000;

/// Hard cap on pending distinct tokens tracked by [`debounce::WatchDebouncer`] (Rule 18).
pub const MAX_DEBOUNCE_TOKENS: usize = 256;

/// Caller-assigned stable identifier for a watched path.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[repr(transparent)]
pub struct WatchToken(pub u32);

#[doc(hidden)]
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum WatchEventKindDomain {}

impl crate::flags::Domain for WatchEventKindDomain {
    const NAME: &'static str = "WatchEventKind";
}

/// OS-independent file change flags delivered by [`FsWatcher::wait`].
pub type WatchEventKind = crate::flags::Flags<u32, WatchEventKindDomain>;

impl WatchEventKind {
    /// File data was written or modified (or directory entry added/removed).
    pub const WRITE: Self = Self::from_bits(0x01);
    /// File was renamed or moved (often part of an editor's atomic save).
    pub const RENAME: Self = Self::from_bits(0x02);
    /// File metadata/attributes changed (`chmod`, `utimes`, etc.).
    pub const ATTRIB: Self = Self::from_bits(0x04);
    /// File size extended.
    pub const EXTEND: Self = Self::from_bits(0x08);
    /// File was unlinked or removed.
    pub const DELETE: Self = Self::from_bits(0x10);
    /// New entry created inside a watched directory.
    pub const CREATE: Self = Self::from_bits(0x20);
    /// Access to the watched vnode was revoked / unmounted or watch invalidated.
    pub const REVOKE: Self = Self::from_bits(0x40);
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
    /// The watcher already holds the platform's active watch limit.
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
                Some(_) | None => now_ns,
            });
            let mut idx = 0usize;
            while idx < self.len {
                let Some(slot) = self.entries.get_mut(idx) else {
                    self.overflowed = true;
                    return false;
                };
                if slot.token == event.token {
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

// All three native watchers use the same bounded token table. Keep the
// platform entry types local so their descriptors retain native ownership.
#[cfg(any(target_os = "macos", all(target_os = "linux", any(target_arch = "x86_64", target_arch = "aarch64")), windows))]
impl imp::FsWatcher {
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

    // A rearm keeps its slot even if a lower index has become vacant.
    #[blaze::noalloc]
    #[blaze::nopanic]
    fn watch_slot(&self, token: WatchToken) -> Result<usize, WatchError> {
        let mut free = None;
        let mut idx = 0usize;
        while let Some(slot) = self.entries.get(idx) {
            match slot {
                Some(entry) if entry.token == token => return Ok(idx),
                None if free.is_none() => free = Some(idx),
                Some(_) | None => {}
            }
            idx = idx.wrapping_add(1);
        }
        free.ok_or(WatchError::TableFull { capacity: self.entries.len() })
    }

    // Replacing an owned descriptor closes it (also removing EVFILT_VNODE).
    // inotify IDs need explicit removal, unless rearming reused the same ID.
    #[blaze::noalloc]
    #[blaze::nopanic]
    fn install_watch(&mut self, index: usize, entry: imp::WatchedEntry) -> Result<(), WatchError> {
        let slot = self.entries.get_mut(index)
            .ok_or(WatchError::Sys { op: "watch slot", errno: Errno::Inval })?;
        #[cfg(target_os = "linux")]
        if let Some(old) = slot.as_ref() {
            if old.wd != entry.wd {
                if let Err(errno) = imp::remove_watch(self.inotify.fd(), old.wd) {
                    // Keep the old registration on failure and roll back the new ID.
                    imp::remove_watch(self.inotify.fd(), entry.wd)
                        .map_err(|errno| WatchError::Sys { op: "inotify_rm_watch(rollback)", errno })?;
                    return Err(WatchError::Sys { op: "inotify_rm_watch(rearm)", errno });
                }
            }
        }
        if slot.is_none() {
            self.len = self.len.saturating_add(1);
        }
        *slot = Some(entry);
        Ok(())
    }

    /// Removes the watch for `token` and releases its native resources.
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub fn unwatch(&mut self, token: WatchToken) -> bool {
        let mut idx = 0usize;
        while let Some(slot) = self.entries.get_mut(idx) {
            idx = idx.wrapping_add(1);
            let Some(entry) = slot.as_ref() else { continue };
            if entry.token == token {
                #[cfg(target_os = "linux")]
                if imp::remove_watch(self.inotify.fd(), entry.wd).is_err() {
                    return false;
                }
                *slot = None;
                self.len = self.len.saturating_sub(1);
                return true;
            }
        }
        false
    }
}

#[cfg(target_os = "macos")]
mod imp {
    use core::mem::MaybeUninit;

    use super::{
        Errno, Fd, MAX_WATCHED_FDS, Path, Timespec, WatchError, WatchEvent, WatchEventKind,
        WatchToken, io,
    };

    pub(super) struct WatchedEntry {
        // Keeping the descriptor open keeps the EVFILT_VNODE registration alive.
        _fd: io::OwnedFd,
        pub(super) token: WatchToken,
    }

    /// macOS `kqueue` + `EVFILT_VNODE` file watcher with bounded descriptor table and clean `Drop`.
    pub struct FsWatcher {
        kq: io::OwnedFd,
        pub(super) entries: [Option<WatchedEntry>; MAX_WATCHED_FDS],
        pub(super) len: usize,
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

        /// Registers or re-arms `path` under `token` using `O_EVTONLY | O_CLOEXEC` and `EVFILT_VNODE`.
        #[blaze::noalloc]
        #[blaze::nopanic]
        pub fn watch_path(&mut self, path: Path<'_>, token: WatchToken) -> Result<(), WatchError> {
            let slot = self.watch_slot(token)?;

            let fd = io::open(
                path,
                io::OpenFlags::EVTONLY.with(io::OpenFlags::CLOSE_ON_EXEC),
                0,
            )
            .map_err(|errno| WatchError::Sys { op: "open(O_EVTONLY)", errno })?;

            let change = io::Kevent {
                ident: usize::try_from(fd.fd().raw())
                    .map_err(|cause| WatchError::Sys { op: "kevent(descriptor)", errno: crate::overflow(cause) })?,
                filter: io::Filter::VNODE,
                flags: io::KeventFlags::ADD
                    .with(io::KeventFlags::CLEAR)
                    .with(io::KeventFlags::ENABLE)
                    .with(io::KeventFlags::RECEIPT),
                fflags: VNODE_NOTES,
                data: 0,
                udata: crate::u32_to_usize(token.0),
            };
            let mut receipt = [MaybeUninit::<io::Kevent>::uninit(); 1];
            let got = io::kevent_uninit(self.kq.fd(), &[change], &mut receipt, Some(Timespec::ZERO))
                .map_err(|errno| WatchError::Sys { op: "kevent(EV_ADD)", errno })?;
            let Some(ev) = got.first() else {
                return Err(WatchError::Sys { op: "kevent(missing receipt)", errno: Errno::Io });
            };
            let flags = ev.flags;
            let data = ev.data;
            if !flags.contains(io::KeventFlags::ERROR) {
                return Err(WatchError::Sys { op: "kevent(invalid receipt)", errno: Errno::Io });
            }
            if data != 0 {
                let code = u16::try_from(data)
                    .map_err(|cause| WatchError::Sys { op: "kevent(receipt errno)", errno: crate::overflow(cause) })?;
                return Err(WatchError::Sys {
                    op: "kevent(EVFILT_VNODE)",
                    errno: Errno::from_raw(code),
                });
            }

            self.install_watch(slot, WatchedEntry { _fd: fd, token })
        }

        /// Waits up to `timeout` for OS file-change events, writing up to `out.len()` events.
        ///
        /// Bounded by `timeout` (Rule 18). Returns `Ok(0)` on timeout. An interrupted poll cannot certify a clean queue.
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
            let raw_slice = raw.get_mut(..cap)
                .ok_or(WatchError::Sys { op: "kevent(capacity)", errno: Errno::Overflow })?;
            let events = match io::kevent_uninit(self.kq.fd(), &[], raw_slice, Some(timeout)) {
                Ok(ev) => ev,
                Err(errno) => return Err(WatchError::Sys { op: "kevent(wait)", errno }),
            };
            let mut written = 0usize;
            let mut idx = 0usize;
            while let Some(ev) = events.get(idx) {
                idx = idx.wrapping_add(1);
                let filter = ev.filter;
                let flags = ev.flags;
                if filter != io::Filter::VNODE || flags.contains(io::KeventFlags::ERROR) {
                    return Err(WatchError::Sys { op: "kevent(invalid vnode event)", errno: Errno::Io });
                }
                let fflags = ev.fflags;
                let token = u32::try_from(ev.udata)
                    .map_err(|cause| WatchError::Sys { op: "kevent(watch token)", errno: crate::overflow(cause) })?;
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
                if flags.contains(io::KeventFlags::EOF) {
                    kind = kind.with(WatchEventKind::REVOKE);
                }
                let needs_rearm = (fflags.bits() & REARM_NOTES.bits()) != 0 || flags.contains(io::KeventFlags::EOF);
                let dst = out.get_mut(written)
                    .ok_or(WatchError::Sys { op: "kevent(output full)", errno: Errno::Overflow })?;
                *dst = WatchEvent { token: WatchToken(token), kind, needs_rearm };
                written = written.saturating_add(1);
            }
            Ok(written)
        }
    }
}

#[cfg(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "aarch64")))]
mod imp {
    use super::{
        Errno, Fd, MAX_WATCHED_FDS, Path, Timespec, WatchError, WatchEvent, WatchEventKind,
        WatchToken, io,
    };

    #[derive(Clone, Copy)]
    pub(super) struct WatchedEntry {
        pub(super) wd: io::Watch,
        pub(super) token: WatchToken,
    }

    /// Linux `inotify` + `poll`. Closing the owned descriptor drops every watch.
    pub struct FsWatcher {
        pub(super) inotify: io::OwnedFd,
        pub(super) entries: [Option<WatchedEntry>; MAX_WATCHED_FDS],
        pub(super) len: usize,
    }

    const INOTIFY_MASK: io::InotifyMask = io::InotifyMask::MODIFY
        .with(io::InotifyMask::CLOSE_WRITE)
        .with(io::InotifyMask::MOVED_FROM)
        .with(io::InotifyMask::MOVED_TO)
        .with(io::InotifyMask::DELETE)
        .with(io::InotifyMask::CREATE)
        .with(io::InotifyMask::DELETE_SELF)
        .with(io::InotifyMask::MOVE_SELF)
        .with(io::InotifyMask::ATTRIB);

    const LINUX_WRITE_MASK: io::InotifyMask =
        io::InotifyMask::MODIFY.with(io::InotifyMask::CLOSE_WRITE);
    const LINUX_RENAME_MASK: io::InotifyMask =
        io::InotifyMask::MOVED_TO.with(io::InotifyMask::MOVED_FROM).with(io::InotifyMask::MOVE_SELF);
    const LINUX_REARM_MASK: io::InotifyMask = io::InotifyMask::DELETE_SELF
        .with(io::InotifyMask::MOVE_SELF)
        .with(io::InotifyMask::UNMOUNT)
        .with(io::InotifyMask::IGNORED);

    #[blaze::noalloc]
    #[blaze::nopanic]
    pub(super) fn remove_watch(fd: Fd, wd: io::Watch) -> Result<(), Errno> {
        // The kernel may have already removed the old inode after DELETE_SELF.
        match io::inotify_rm_watch(fd, wd) {
            Ok(()) | Err(Errno::Inval) => Ok(()),
            Err(errno) => Err(errno),
        }
    }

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

        /// Registers or re-arms `path` under `token`.
        #[blaze::noalloc]
        #[blaze::nopanic]
        pub fn watch_path(&mut self, path: Path<'_>, token: WatchToken) -> Result<(), WatchError> {
            let slot = self.watch_slot(token)?;

            let wd = io::inotify_add_watch(self.inotify.fd(), path, INOTIFY_MASK)
                .map_err(|errno| WatchError::Sys { op: "inotify_add_watch", errno })?;

            // Hard links can share a watch ID. A second owner would lose its events
            // and unwatching either token would silently disarm the other.
            if let Some(owner) = self.token_of(wd) {
                if owner != token {
                    return Err(WatchError::Sys { op: "inotify_add_watch(alias)", errno: Errno::Exist });
                }
            }
            self.install_watch(slot, WatchedEntry { wd, token })
        }

        #[blaze::noalloc]
        #[blaze::nopanic]
        fn token_of(&self, wd: io::Watch) -> Option<WatchToken> {
            let mut idx = 0usize;
            while let Some(slot) = self.entries.get(idx) {
                if let Some(entry) = slot {
                    if entry.wd == wd {
                        return Some(entry.token);
                    }
                }
                idx = idx.wrapping_add(1);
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
                Err(errno) => return Err(WatchError::Sys { op: "poll(inotify)", errno }),
                Ok(_) => {}
            }
            let [ready] = pfd;
            if ready.found() != io::PollEvents::IN {
                return Err(WatchError::Sys { op: "poll(inotify readiness)", errno: Errno::Io });
            }
            // An entire read may refer to retired IDs. Do not report an empty
            // queue if an active watch's event can still be pending behind them.
            let mut remaining = MAX_WATCHED_FDS;
            while remaining > 0 {
                remaining = remaining.wrapping_sub(1);
                match self.read_batch(out) {
                    Ok(Some(0)) => continue,
                    Ok(Some(count)) => return Ok(count),
                    Ok(None) => return Ok(0),
                    Err(error) => return Err(error),
                }
            }
            Err(WatchError::Sys { op: "inotify(retired backlog)", errno: Errno::Overflow })
        }

        #[blaze::noalloc]
        #[blaze::nopanic]
        fn read_batch(&self, out: &mut [WatchEvent]) -> Result<Option<usize>, WatchError> {
            let mut buf = [0u8; 4096];
            let n = match io::read(self.inotify.fd(), &mut buf) {
                Ok(0) => return Err(WatchError::Sys { op: "read(inotify EOF)", errno: Errno::Io }),
                Ok(n) => n,
                Err(Errno::Again) => return Ok(None),
                Err(errno) => return Err(WatchError::Sys { op: "read(inotify)", errno }),
            };
            let Some(read_bytes) = buf.get(..n) else {
                return Err(WatchError::Sys { op: "read(inotify size)", errno: Errno::Overflow });
            };
            let mut written = 0usize;
            for ev in io::InotifyEvents::new(read_bytes) {
                // IN_Q_OVERFLOW has wd = -1, so handle it before looking up the token.
                if ev.mask.contains(io::InotifyMask::OVERFLOW) {
                    return Err(WatchError::Sys { op: "inotify(queue overflow)", errno: Errno::Overflow });
                }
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
                if mask.contains(io::InotifyMask::DELETE_SELF) || mask.contains(io::InotifyMask::DELETE) {
                    kind = kind.with(WatchEventKind::DELETE);
                }
                if mask.contains(io::InotifyMask::IGNORED) || mask.contains(io::InotifyMask::UNMOUNT) {
                    kind = kind.with(WatchEventKind::REVOKE);
                }
                let needs_rearm = (mask.bits() & LINUX_REARM_MASK.bits()) != 0;
                let Some(dst) = out.get_mut(written) else {
                    return Err(WatchError::Sys { op: "inotify(output full)", errno: Errno::Overflow });
                };
                *dst = WatchEvent { token, kind, needs_rearm };
                written = written.saturating_add(1);
            }
            Ok(Some(written))
        }
    }
}

#[cfg(windows)]
mod imp {
    use super::{
        Errno, Fd, MAX_WATCHED_FDS, Path, Timespec, WatchError, WatchEvent, WatchToken,
    };
    use crate::win_pure::parse_windows_notify_buffer;
    use crate::windows::{
        Bool, Handle, OwnedHandle, WinError, u32_to_usize,
        foundation::{ERROR_IO_PENDING, ERROR_OPERATION_ABORTED, WAIT_FAILED, WAIT_TIMEOUT},
        fs::{
            create_file, WideCStr, FILE_FLAG_BACKUP_SEMANTICS, FILE_FLAG_OVERLAPPED, FILE_LIST_DIRECTORY,
            FILE_NOTIFY_CHANGE_ATTRIBUTES, FILE_NOTIFY_CHANGE_CREATION,
            FILE_NOTIFY_CHANGE_DIR_NAME, FILE_NOTIFY_CHANGE_FILE_NAME,
            FILE_NOTIFY_CHANGE_LAST_WRITE, FILE_NOTIFY_CHANGE_SIZE, FILE_SHARE_DELETE,
            FILE_SHARE_READ, FILE_SHARE_WRITE, OPEN_EXISTING, ReadDirectoryChangesW,
        },
        io::{CancelIoEx, GetOverlappedResult, OVERLAPPED},
        threading::{CreateEventW, WaitForMultipleObjects},
    };

    const NOTIFY_FILTER: u32 = FILE_NOTIFY_CHANGE_FILE_NAME
        | FILE_NOTIFY_CHANGE_DIR_NAME
        | FILE_NOTIFY_CHANGE_ATTRIBUTES
        | FILE_NOTIFY_CHANGE_SIZE
        | FILE_NOTIFY_CHANGE_LAST_WRITE
        | FILE_NOTIFY_CHANGE_CREATION;

    pub(super) struct WatchedEntry {
        dir: OwnedHandle,
        event: OwnedHandle,
        pub(super) token: WatchToken,
    }

    /// One manual-reset event per directory. No completion packets can outlive a wait.
    pub struct FsWatcher {
        pub(super) entries: [Option<WatchedEntry>; MAX_WATCHED_FDS],
        pub(super) len: usize,
    }

    #[blaze::noalloc]
    #[blaze::nopanic(trusted = "str::encode_utf16 on validated UTF-8 yields complete units; every destination access is checked")]
    fn wide_path<'a>(bytes: &[u8], out: &'a mut [u16]) -> Result<WideCStr<'a>, WatchError> {
        let invalid = WatchError::Sys { op: "utf8_to_wide", errno: Errno::Inval };
        let too_long = WatchError::Sys { op: "utf8_to_wide", errno: Errno::NameTooLong };
        let text = core::str::from_utf8(bytes).map_err(|cause| {
            let op = if cause.error_len().is_some() { "utf8_to_wide(invalid sequence)" } else { "utf8_to_wide(truncated)" };
            WatchError::Sys { op, errno: Errno::Inval }
        })?;
        let mut len = 0usize;
        for unit in text.encode_utf16() {
            *out.get_mut(len).ok_or(too_long)? = unit;
            len = len.wrapping_add(1);
        }
        *out.get_mut(len).ok_or(too_long)? = 0;
        WideCStr::new(out.get(..=len).ok_or(too_long)?).ok_or(invalid)
    }

    #[blaze::noalloc]
    #[blaze::nopanic]
    fn timeout_to_ms(timeout: Timespec) -> u32 {
        if timeout.sec < 0 || (timeout.sec == 0 && timeout.nsec <= 0) {
            return 0;
        }
        let nsec = u64::from_ne_bytes(timeout.nsec.max(0).to_ne_bytes());
        let ms = u64::from_ne_bytes(timeout.sec.to_ne_bytes())
            .saturating_mul(1_000)
            .saturating_add(nsec.saturating_add(999_999) / 1_000_000);
        let max_ms = u64::from(u32::MAX.wrapping_sub(1));
        let clamped = if ms > max_ms { max_ms } else { ms };
        let [b0, b1, b2, b3, ..] = clamped.to_le_bytes();
        u32::from_le_bytes([b0, b1, b2, b3])
    }

    /// # Safety
    ///
    /// `dir` must support overlapped reads. Keep the DWORD-aligned `len`-byte buffer and
    /// the initialized `overlapped` with its private event stationary and live until completion.
    #[blaze::noalloc(trusted = "Win32 uses caller storage and an event without a completion callback")]
    #[blaze::nopanic(trusted = "Win32 reports failure by BOOL and runs no completion callback")]
    unsafe fn read_changes_with_event(
        dir: Handle,
        buffer: *mut core::ffi::c_void,
        len: u32,
        overlapped: *mut OVERLAPPED,
    ) -> Bool {
        // SAFETY: the caller keeps the buffer and OVERLAPPED valid through completion.
        unsafe {
            ReadDirectoryChangesW(
                dir, buffer, len, Bool::FALSE, NOTIFY_FILTER, core::ptr::null_mut(), overlapped, None,
            )
        }
    }

    impl FsWatcher {
        /// Creates an empty table of `ReadDirectoryChangesW` directory watches.
        #[blaze::noalloc]
        #[blaze::nopanic]
        pub fn new() -> Result<FsWatcher, WatchError> {
            Ok(FsWatcher {
                entries: [const { None }; MAX_WATCHED_FDS],
                len: 0,
            })
        }

        /// Windows uses events rather than POSIX file descriptors. Returns sentinel `-1`.
        #[blaze::noalloc]
        #[blaze::nopanic]
        pub fn poll_fd(&self) -> Fd {
            Fd::new(-1)
        }

        /// Opens directory `path` for overlapped `ReadDirectoryChangesW` monitoring under `token`.
        #[blaze::noalloc]
        #[blaze::nopanic]
        pub fn watch_path(&mut self, path: Path<'_>, token: WatchToken) -> Result<(), WatchError> {
            let slot = self.watch_slot(token)?;

            let mut wide = [0u16; 1024];
            let raw = create_file(
                wide_path(path.bytes(), &mut wide)?,
                FILE_LIST_DIRECTORY,
                FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE,
                OPEN_EXISTING,
                FILE_FLAG_BACKUP_SEMANTICS | FILE_FLAG_OVERLAPPED,
            ).map_err(|err| WatchError::Sys { op: "CreateFileW(dir)", errno: err.to_errno() })?;
            // SAFETY: `CreateFileW` returned a fresh handle owned by this entry.
            let dir = unsafe { OwnedHandle::from_raw(raw) };
            // SAFETY: null attributes and name request a private, unnamed manual-reset event.
            let raw = unsafe { CreateEventW(core::ptr::null(), Bool::TRUE, Bool::FALSE, core::ptr::null()) };
            if raw.is_null() {
                return Err(WatchError::Sys { op: "CreateEventW", errno: WinError::last().to_errno() });
            }
            // SAFETY: this call owns the newly created event handle.
            let event = unsafe { OwnedHandle::from_raw(raw) };
            let entry = WatchedEntry { dir, event, token };
            // The kernel starts accumulating changes on the first read, not at
            // CreateFileW. Start it before returning, without draining other watches.
            let first = [Some(entry)];
            let mut initial = [WatchEvent::EMPTY; 1];
            if Self::read_changes(&first, Timespec::ZERO, &mut initial)? != 0 {
                return Err(WatchError::Sys { op: "directory changed during registration", errno: Errno::Again });
            }
            let [entry] = first;
            self.install_watch(slot, entry.ok_or(WatchError::Sys { op: "watch entry", errno: Errno::Io })?)
        }

        /// Issues bounded `ReadDirectoryChangesW` reads across watched directories, waits up to
        /// `timeout` for the first completion, cancels & drains every remaining request before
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
            Self::read_changes(&self.entries, timeout, out)
        }

        #[blaze::noalloc]
        #[blaze::nopanic]
        fn read_changes(
            entries: &[Option<WatchedEntry>],
            timeout: Timespec,
            out: &mut [WatchEvent],
        ) -> Result<usize, WatchError> {
            const BUF_LENGTH: u32 = 512;
            const BUF_BYTES: usize = u32_to_usize(BUF_LENGTH);
            const ERROR_NOT_FOUND: u32 = 1168;
            #[repr(C, align(4))]
            struct AlignedNotifyBuf([u8; BUF_BYTES]);

            // The kernel writes these until completion. Never create a Rust reference to
            // a live operation's contents, even while arming a different directory.
            use core::cell::UnsafeCell;
            let mut overlapped = [OVERLAPPED::default(); MAX_WATCHED_FDS];
            let mut events = [Handle::NULL; MAX_WATCHED_FDS];
            let mut count = 0u32;
            let mut idx = 0usize;
            while let Some(slot) = entries.get(idx) {
                if let Some(entry) = slot {
                    let full = WatchError::TableFull { capacity: MAX_WATCHED_FDS };
                    overlapped.get_mut(idx).ok_or(full)?.hEvent = entry.event.handle();
                    *events.get_mut(u32_to_usize(count)).ok_or(full)? = entry.event.handle();
                    count = count.wrapping_add(1);
                }
                idx = idx.wrapping_add(1);
            }
            let ops = overlapped.as_mut_ptr();
            let bufs = [const { UnsafeCell::new(AlignedNotifyBuf([0; BUF_BYTES])) }; MAX_WATCHED_FDS];
            let mut armed = [false; MAX_WATCHED_FDS];
            let mut failure = None;
            let mut slot = 0usize;
            while let (Some(entry), Some(buf), Some(flag)) = (
                entries.get(slot), bufs.get(slot), armed.get_mut(slot),
            ) {
                if let Some(entry) = entry {
                    // SAFETY: the DWORD-aligned buffer and OVERLAPPED are private to this
                    // slot, remain stationary, and are drained on every path below.
                    let ok = unsafe {
                        read_changes_with_event(entry.dir.handle(), buf.get().cast(), BUF_LENGTH, ops.wrapping_add(slot))
                    };
                    if !ok.is_true() {
                        let err = WinError::last();
                        if err.code() != ERROR_IO_PENDING {
                            failure = Some(WatchError::Sys { op: "ReadDirectoryChangesW", errno: err.to_errno() });
                            break;
                        }
                    }
                    *flag = true;
                }
                slot = slot.wrapping_add(1);
            }

            if failure.is_none() {
                // SAFETY: the first count handles are distinct, live events owned by entries.
                let result = unsafe { WaitForMultipleObjects(count, events.as_ptr(), Bool::FALSE, timeout_to_ms(timeout)) };
                if result == WAIT_FAILED {
                    failure = Some(WatchError::Sys { op: "WaitForMultipleObjects", errno: WinError::last().to_errno() });
                } else if result >= count && result != WAIT_TIMEOUT {
                    failure = Some(WatchError::Sys { op: "WaitForMultipleObjects(status)", errno: Errno::Io });
                }
            }

            // A request can complete successfully while cancellation races it. Collect
            // every final result, including these late writes, before releasing storage.
            let mut written = 0usize;
            let mut idx = 0usize;
            while let (Some(entry), Some(buf), Some(&pending)) = (
                entries.get(idx), bufs.get(idx), armed.get(idx),
            ) {
                let ov = ops.wrapping_add(idx);
                idx = idx.wrapping_add(1);
                let Some(entry) = entry else { continue };
                if !pending {
                    continue;
                }
                let mut bytes = 0u32;
                // SAFETY: this operation's storage is still live. Cancellation
                // can lose a race with completion, so always wait for the result.
                let cancelled = unsafe { CancelIoEx(entry.dir.handle(), ov) };
                if !cancelled.is_true() {
                    let err = WinError::last();
                    // ERROR_NOT_FOUND means the request may already have completed.
                    if err.code() != ERROR_NOT_FOUND {
                        failure.get_or_insert(WatchError::Sys { op: "CancelIoEx", errno: err.to_errno() });
                    }
                }
                // SAFETY: each operation has a private event and both its storage
                // and the byte count remain live until the synchronous wait returns.
                let done = unsafe { GetOverlappedResult(entry.dir.handle(), ov, core::ptr::addr_of_mut!(bytes), Bool::TRUE) };
                if !done.is_true() {
                    let err = WinError::last();
                    if err.code() != ERROR_OPERATION_ABORTED || !cancelled.is_true() {
                        failure.get_or_insert(WatchError::Sys { op: "GetOverlappedResult", errno: err.to_errno() });
                    }
                    continue;
                }
                // SAFETY: GetOverlappedResult succeeded, so this slot is no longer live in the kernel.
                let finished = unsafe { &*buf.get() };
                let Some(slice) = finished.0.get(..u32_to_usize(bytes)) else {
                    failure.get_or_insert(WatchError::Sys { op: "ReadDirectoryChangesW(size)", errno: Errno::Overflow });
                    continue;
                };
                // Zero bytes denotes dropped events. Decode to bounded scratch first so
                // the parser cannot silently truncate a batch to the caller's capacity.
                let mut decoded = [WatchEvent::EMPTY; BUF_BYTES / 12];
                let count = parse_windows_notify_buffer(slice, entry.token, &mut decoded);
                if count == 0 || count > out.len().saturating_sub(written) {
                    failure.get_or_insert(WatchError::Sys { op: "ReadDirectoryChangesW(overflow)", errno: Errno::Overflow });
                    continue;
                }
                let mut pos = 0usize;
                while pos < count {
                    if let (Some(dst), Some(src)) = (out.get_mut(written), decoded.get(pos)) {
                        *dst = *src;
                        written = written.wrapping_add(1);
                    }
                    pos = pos.wrapping_add(1);
                }
            }
            match failure {
                Some(error) => Err(error),
                None => Ok(written),
            }
        }
    }
}

#[cfg(not(any(target_os = "macos", all(target_os = "linux", any(target_arch = "x86_64", target_arch = "aarch64")), windows)))]
mod imp {
    use super::{Fd, Path, Timespec, WatchError, WatchEvent, WatchToken};

    /// Explicit refusal on targets without native watch bindings.
    pub struct FsWatcher;

    impl FsWatcher {
        #[blaze::noalloc]
        #[blaze::nopanic]
        pub fn new() -> Result<FsWatcher, WatchError> {
            Err(WatchError::Unsupported)
        }

        #[blaze::noalloc]
        #[blaze::nopanic]
        pub fn poll_fd(&self) -> Fd {
            Fd::new(-1)
        }

        #[blaze::noalloc]
        #[blaze::nopanic]
        pub const fn len(&self) -> usize {
            0
        }

        #[blaze::noalloc]
        #[blaze::nopanic]
        pub const fn is_empty(&self) -> bool {
            true
        }

        #[blaze::noalloc]
        #[blaze::nopanic]
        pub fn watch_path(&mut self, _path: Path<'_>, _token: WatchToken) -> Result<(), WatchError> {
            Err(WatchError::Unsupported)
        }

        #[blaze::noalloc]
        #[blaze::nopanic]
        pub fn unwatch(&mut self, _token: WatchToken) -> bool {
            false
        }

        #[blaze::noalloc]
        #[blaze::nopanic]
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
    use super::{ChangedToken, DebounceOpts, WatchDebouncer, WatchEvent, WatchEventKind, WatchToken};
    #[cfg(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "aarch64")))]
    use super::{Errno, WatchError};

    #[test]
    fn truncated_batch_reports_lost_tokens_even_after_coalescing() {
        let mut deb = WatchDebouncer::new(DebounceOpts::DEFAULT);
        for token in [WatchToken(4), WatchToken(4), WatchToken(7)] {
            assert!(deb.record(WatchEvent { token, kind: WatchEventKind::WRITE, needs_rearm: false }, 0));
        }
        let mut out = [ChangedToken::EMPTY; 1];
        assert_eq!(deb.flush_now(&mut out), (1, true));
        let [first] = out;
        assert_eq!(first.token, WatchToken(4));
        assert_eq!(first.coalesced_events, 2);
        assert_eq!(deb.flush_now(&mut out), (0, false));
    }

    /// Collapses editor save bursts within the quiet window into one sorted batch.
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

    #[cfg(windows)]
    #[test]
    fn directory_changes_before_first_wait_are_observed() {
        use super::{FsWatcher, Path, Timespec};
        use crate::test_support::{ok, some};
        use std::ffi::CString;
        use std::fs;
        use std::time::Duration;

        let pid = std::process::id();
        let dir = std::env::temp_dir().join(format!("blaze-sys-fs-watch-test-{pid}"));
        ok(fs::create_dir(&dir));
        let name = ok(CString::new(some(dir.to_str())));
        let mut watcher = ok(FsWatcher::new());
        ok(watcher.watch_path(Path::new(&name), WatchToken(7)));
        let mut events = [WatchEvent::EMPTY; 16];
        for name in ["first.rs", "second.rs"] {
            ok(fs::write(dir.join(name), b"fn main() {}"));
            let n = ok(watcher.wait(Timespec::from_duration(Duration::from_millis(500)), &mut events));
            assert!(events[..n].iter().any(|e| e.token == WatchToken(7) && e.kind.contains(WatchEventKind::CREATE)));
        }
        drop(watcher);
        ok(fs::remove_dir_all(&dir));
    }

    /// Real OS test: verifies `FsWatcher` detects both an in-place file write AND an atomic
    /// temp-file rename-over-target within a bounded timeout, and re-arms cleanly.
    #[cfg(any(target_os = "macos", all(target_os = "linux", any(target_arch = "x86_64", target_arch = "aarch64"))))]
    #[test]
    fn fs_watch_detects_write_and_atomic_rename() {
        use super::{FsWatcher, Path, Timespec};
        use crate::test_support::{ok, some};
        use std::ffi::CString;
        use std::fs;
        use std::io::Write;
        use std::time::Duration;

        let pid = std::process::id();
        let dir = std::env::temp_dir().join(format!("blaze-sys-fs-watch-test-{pid}"));
        if let Err(error) = fs::remove_dir_all(&dir) {
            assert_eq!(error.kind(), std::io::ErrorKind::NotFound, "remove stale test directory: {error}");
        }
        ok(fs::create_dir_all(&dir));
        let file = dir.join("app.rs");
        ok(fs::write(&file, b"fn tick() -> i32 { 1 }\n"));

        let c_file = ok(CString::new(some(file.to_str())));
        let c_dir = ok(CString::new(some(dir.to_str())));
        let file_path = Path::new(&c_file);
        let dir_path = Path::new(&c_dir);

        let mut watcher = ok(FsWatcher::new());
        ok(watcher.watch_path(file_path, WatchToken(10)));
        ok(watcher.watch_path(dir_path, WatchToken(20)));
        #[cfg(target_os = "linux")]
        assert!(matches!(
            watcher.watch_path(file_path, WatchToken(30)),
            Err(WatchError::Sys { errno: Errno::Exist, .. })
        ));
        assert_eq!(watcher.len(), 2);

        // 1. In-place write must be observed within bounded 500ms timeout.
        {
            let mut f = ok(fs::OpenOptions::new().write(true).truncate(true).open(&file));
            ok(f.write_all(b"fn tick() -> i32 { 2 }\n"));
            ok(f.flush());
        }
        let mut events = [WatchEvent::EMPTY; 16];
        let n = ok(watcher.wait(Timespec::from_duration(Duration::from_millis(500)), &mut events));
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
        ok(fs::write(&tmp, b"fn tick() -> i32 { 3 }\n"));
        ok(fs::rename(&tmp, &file));

        let mut saw_rename_or_dir = false;
        for _ in 0..4 {
            let got = ok(watcher.wait(Timespec::from_duration(Duration::from_millis(250)), &mut events));
            for ev in &events[..got] {
                if ev.token == WatchToken(10) && ev.needs_rearm {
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
        // The directory event may arrive before the old inode reports its removal.
        ok(watcher.watch_path(file_path, WatchToken(10)));
        ok(fs::write(&file, b"fn tick() -> i32 { 4 }\n"));
        let got = ok(watcher.wait(Timespec::from_duration(Duration::from_millis(500)), &mut events));
        assert!(
            got > 0 && events[..got].iter().any(|e| e.token == WatchToken(10)),
            "expected event after re-arming replaced file, got {:?}",
            &events[..got]
        );

        assert!(watcher.unwatch(WatchToken(10)));
        assert_eq!(watcher.len(), 1);
        drop(watcher);
        ok(fs::remove_dir_all(&dir));
    }
}
