//! Local loopback live telemetry viewer (`blaze-launcher --viewer`, `127.0.0.1:41937`).
//!
//! Serves `https://ix.dev/blaze/explore` (and local `/explore`) over loopback HTTP + RFC 6455
//! WebSocket with zero third-party dependencies:
//! - `GET /api/info` -> `{"version":1,"active_viewers":<n>}` (lets `blaze run` skip opening a
//!   duplicate browser tab whenever an Explore tab is already connected).
//! - `GET /api/runs`, `GET /api/builds` -> the runs and builds now.
//! - `GET /api/resources?pid=<pid>` -> a process's descriptors, IP sockets and open files, asked
//!   of the kernel in this process (`viewer/procfd.rs`: libproc on macOS, `/proc` on Linux; no
//!   `lsof`), or a typed refusal naming the call and its errno.
//! - `GET /ws` -> live stream of `runs`, `builds`, `run_started`, `run_ended` text frames and the
//!   packed binary batches of every shared-memory `*.telem` ring under `<runs_dir>`.
//! - `GET /explore` -> self-contained local fallback UI when offline.
//!
//! One thread, one wait. The thread sleeps in a single `poll` (`blaze_core::wait::readable`,
//! named, with a deadline) over the listener, every connection (its reads, and its writes while
//! bytes are queued for it), and the kernel's word on the runs directory and on each run's
//! process (`viewer/watch.rs`: kqueue `EVFILT_VNODE` and `EVFILT_PROC` on macOS, inotify and
//! pidfds on Linux). What each wake does is the sans-IO core's (`viewer/pump.rs`). Its one
//! timer, the 16 ms drain tick, is armed only while a viewer is connected and a ring may have
//! events; with nobody watching and nothing running the thread does not wake before the idle
//! expiry, when it stops (rule 70).
//!
//! Upheld invariants:
//! - Loopback-only (`127.0.0.1`), CORS + Private Network Access headers restricted to `https://ix.dev`
//!   and loopback origins.
//! - Every header, frame, queue, connection count, listing and ring drain per tick has a bound.
//! - Idle expiry (rule 70): exits cleanly once both `active_viewers == 0` and `active_runs == 0`
//!   continuously for `idle_expiry`.

#![blaze::driver]

mod procfd;
mod pump;
mod resources;
mod watch;

use core::ffi::CStr;
use core::fmt::Write as _;
use core::sync::atomic::{AtomicBool, AtomicU32, Ordering};
use core::time::Duration;
use std::{ffi::OsStr, fs, io::{self, Read, Write}, net::{Shutdown, SocketAddr, TcpListener, TcpStream}, os::{fd::AsRawFd, unix::ffi::OsStrExt}, path::{Path, PathBuf}, thread::{self, JoinHandle}, time::{SystemTime, UNIX_EPOCH}};

use blaze_core::wait::{self, Clock, Deadline, Monotonic, WaitError, Waited};
use blaze_sys::Fd;
use blaze_sys::posix::io::{PollEvents, PollFd};
use blaze_own::{Alloc, Arc, Share, SharedAlloc, cap::{String as CapString, Vec as CapVec}};

use crate::guarded::{Covariant, Guarded, format as format_guarded, guard};
use crate::telemetry::{Event, MappedRing};

use self::pump::{Action, ConnId, Listed, Pump, Ring, RingStats, RunMeta};
use self::watch::{Exit, Seen, Watch, WatchError};

/// Default loopback port matching `site/explore/protocol.ts` and `blaze_run::viewer::DEFAULT_VIEWER_PORT`.
pub const DEFAULT_PORT: u16 = 41937;

/// Hosted Explore page opened by `blaze run --open` when `active_viewers == 0`.
pub const DEFAULT_EXPLORE_URL: &str = "https://ix.dev/blaze/explore";

/// Default idle expiry: 120 seconds with zero active runs and zero connected browser tabs.
pub const DEFAULT_IDLE_EXPIRY: Duration = Duration::from_secs(120);

const MAX_HTTP_HEADER_BYTES: usize = 8192;
const MAX_CLIENTS: usize = 32;
/// The most connections open at once (viewers and requests); one past it is closed unanswered.
const MOST_CONNS: usize = 64;
/// A request's headers arrive within this of its connection, and a closing connection's peer
/// closes within this of its answer; past it the connection is closed.
const REQUEST_WAIT: Duration = Duration::from_secs(2);
/// The most bytes queued for one viewer: one further behind is closed, and reported.
const MOST_QUEUED: usize = 8 << 20;
/// The longest frame a viewer may send (it sends close, ping and pong).
const MOST_CLIENT_FRAME: usize = 64 << 10;
/// A frame's header and mask at most: 2 + 8 + 4 bytes.
const MOST_FRAME_HEADER: usize = 14;
/// The reads of one connection at one wake; the descriptor stays readable for the next.
const READS_A_WAKE: usize = 16;
/// The most runs-directory entries one listing reads (rings and builds).
const MOST_LISTED: usize = 1024;
const MOST_META_BYTES: usize = 64 << 10;
const MOST_BUILD_BYTES: usize = 1 << 20;
/// The rounds of actions one wake takes; what is left is taken at once on the next.
const ROUNDS: usize = 64;
const WS_GUID: &str = "258EAFA5-E914-47DA-95CA-C5AB0DC85B11";
/// The viewer's one wait.
const WAITING_FOR: &str = "the viewer: its listener, its viewers, the runs directory and the runs' processes";

/// Typed error for viewer startup and loopback operations.
#[derive(Debug)]
pub enum ViewerError {
    Bind { addr: SocketAddr, io: io::Error },
    RunsDir { path: PathBuf, io: io::Error },
    Spawn { thread: &'static str, io: io::Error },
    /// The listener refused `call`.
    Listener { call: &'static str, io: io::Error },
    /// The runs directory could not be watched, or its watch refused a read.
    Watch { path: PathBuf, error: WatchError },
    /// The runs directory was deleted or moved while it was watched.
    RunsDirGone { path: PathBuf },
    /// The one wait refused.
    Wait(WaitError),
    /// The viewer's thread panicked.
    Panicked,
}

impl core::fmt::Display for ViewerError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            ViewerError::Bind { addr, io } => write!(f, "blaze viewer: cannot bind {addr}: {io}"),
            ViewerError::RunsDir { path, io } => write!(f, "blaze viewer: runs dir {}: {io}", path.display()),
            ViewerError::Spawn { thread, io } => write!(f, "blaze viewer: spawn {thread}: {io}"),
            ViewerError::Listener { call, io } => write!(f, "blaze viewer: {call}: {io}"),
            ViewerError::Watch { path, error } => write!(f, "blaze viewer: runs dir {}: {error}", path.display()),
            ViewerError::RunsDirGone { path } => {
                write!(f, "blaze viewer: runs dir {} was deleted or moved while watched", path.display())
            }
            ViewerError::Wait(error) => write!(f, "blaze viewer: {error}"),
            ViewerError::Panicked => write!(f, "blaze viewer: its thread panicked"),
        }
    }
}

impl core::error::Error for ViewerError {}

/// Configuration for running the viewer.
#[derive(Clone, Debug)]
pub struct ViewerConfig {
    pub runs_dir: PathBuf,
    pub port: u16,
    pub idle_expiry: Duration,
}

impl ViewerConfig {
    pub fn for_home(home: &Path) -> Self {
        Self {
            runs_dir: home.join(blaze_paths::home::ROOT).join("runs"),
            port: DEFAULT_PORT,
            idle_expiry: DEFAULT_IDLE_EXPIRY,
        }
    }
}

/// What the handle and the viewer's thread share.
struct Shared {
    active_viewers: AtomicU32,
    stop: AtomicBool,
}

/// Running local viewer server handle (for both CLI `--viewer` and tests).
pub struct ViewerHandle {
    addr: SocketAddr,
    shared: Arc<Shared, SharedAlloc<'static>>,
    thread: Option<JoinHandle<Result<(), ViewerError>>>,
}

impl ViewerHandle {
    pub fn addr(&self) -> SocketAddr {
        self.addr
    }

    pub fn active_viewers(&self) -> u32 {
        self.shared.active_viewers.load(Ordering::Acquire)
    }

    /// Stops the viewer and waits for its thread: the error it stopped on, if it did.
    pub fn stop(&mut self) -> Result<(), ViewerError> {
        let Some(thread) = self.thread.take() else {
            return Ok(());
        };
        self.shared.stop.store(true, Ordering::Release);
        // A connection wakes the wait, which then sees the flag. It is refused only when the
        // thread has ended already, which the join reports.
        let _ = TcpStream::connect_timeout(&self.addr, Duration::from_millis(50));
        joined(thread)
    }

    /// Blocks until the viewer stops by itself (its idle expiry, or an error, returned).
    pub fn finish(mut self) -> Result<(), ViewerError> {
        match self.thread.take() {
            Some(thread) => joined(thread),
            None => Ok(()),
        }
    }

    /// Blocks until the viewer stops (e.g. idle expiry); an error it stopped on is written to
    /// standard error.
    pub fn wait(self) {
        if let Err(error) = self.finish() {
            report(format_args!("{error}"));
        }
    }
}

impl Drop for ViewerHandle {
    fn drop(&mut self) {
        if let Err(error) = self.stop() {
            report(format_args!("{error}"));
        }
    }
}

fn joined(thread: JoinHandle<Result<(), ViewerError>>) -> Result<(), ViewerError> {
    thread.join().unwrap_or(Err(ViewerError::Panicked))
}

/// [`start_in`] on the process's heap and the monotonic clock, for blaze-launcher's entry until
/// it hands its own (`start_in(cfg, shared, Monotonic::new())` with the `SharedAlloc` its
/// `main` holds); then this goes.
pub fn start(config: ViewerConfig) -> Result<ViewerHandle, ViewerError> {
    start_in(config, crate::PROCESS_ALLOC.shared(), Monotonic::new())
}

/// Starts the loopback viewer server on `127.0.0.1:<config.port>`, its memory from `alloc` and
fn watch_runs_dir(runs_dir: &Path, local_alloc: Alloc<'_>) -> Result<Watch, Result<io::Error, WatchError>> {
    let mut dir = guard(with alloc = local_alloc { CapVec::from_slice(runs_dir.as_os_str().as_bytes()) }, local_alloc);
    with alloc = local_alloc { dir.get_mut().0.push(0); }
    match CStr::from_bytes_with_nul(dir.as_slice()) {
        Ok(dir) => Watch::new(dir).map_err(Err),
        Err(_) => Err(Ok(io::Error::from(io::ErrorKind::InvalidInput))),
    }
}

/// its time from `clock`.
pub fn start_in<C: Clock + Send + 'static>(
    config: ViewerConfig,
    alloc: SharedAlloc<'static>,
    clock: C,
) -> Result<ViewerHandle, ViewerError> {
    if let Err(io) = fs::create_dir_all(&config.runs_dir) {
        return Err(ViewerError::RunsDir { path: config.runs_dir, io });
    }
    // Hold a shared advisory lock (`LOCK_SH`) on `<runs_dir>/viewer.lock` for the viewer's exact
    // lifetime so `blaze run` and `blaze gc` can probe non-blocking `LOCK_EX` to detect a live
    // viewer without racing a fast-exiting child's `.telem`/`.meta` cleanup.
    let viewer_lock = acquire_viewer_lock(&config.runs_dir, alloc.local())
        .map_err(|io| ViewerError::RunsDir { path: config.runs_dir.join(blaze_launch::telemetry::VIEWER_LOCK_LEAF), io })?;
    let bind_addr = SocketAddr::from(([127, 0, 0, 1], config.port));
    let listener = TcpListener::bind(bind_addr).map_err(|io| ViewerError::Bind { addr: bind_addr, io })?;
    let addr = listener.local_addr().map_err(|io| ViewerError::Bind { addr: bind_addr, io })?;
    listener
        .set_nonblocking(true)
        .map_err(|io| ViewerError::Listener { call: "fcntl(O_NONBLOCK) on the listener", io })?;
    // Made here, so a directory that cannot be watched is this call's error.
    let watch = match watch_runs_dir(&config.runs_dir, alloc.local()) {
        Ok(watch) => watch,
        Err(Ok(io)) => return Err(ViewerError::RunsDir { path: config.runs_dir, io }),
        Err(Err(error)) => return Err(ViewerError::Watch { path: config.runs_dir, error }),
    };
    let shared = Arc::new_in(Shared { active_viewers: AtomicU32::new(0), stop: AtomicBool::new(false) }, alloc);
    let theirs = shared.share();
    let thread = thread::Builder::new()
        .name(String::from("blaze-viewer"))
        .spawn(move || {
            let mut served = Loop::new(&config, listener, watch, viewer_lock, alloc.local(), clock.now());
            let ended = served.run(&theirs, &clock);
            drop(served);
            theirs.active_viewers.store(0, Ordering::Release);
            match ended {
                Ended::Stopped | Ended::Expired => Ok(()),
                Ended::DirGone => Err(ViewerError::RunsDirGone { path: config.runs_dir }),
                Ended::Listing(io) => Err(ViewerError::RunsDir { path: config.runs_dir, io }),
                Ended::Watch(error) => Err(ViewerError::Watch { path: config.runs_dir, error }),
                Ended::Wait(error) => Err(ViewerError::Wait(error)),
                Ended::Accept(io) => Err(ViewerError::Listener { call: "accept() on the listener", io }),
            }
        })
        .map_err(|io| ViewerError::Spawn { thread: "blaze-viewer", io })?;
    Ok(ViewerHandle { addr, shared, thread: Some(thread) })
}

/// Why the loop ended.
enum Ended {
    /// The handle asked.
    Stopped,
    /// The idle expiry passed.
    Expired,
    /// The runs directory was deleted or moved.
    DirGone,
    /// Listing the runs directory refused.
    Listing(io::Error),
    Watch(WatchError),
    Wait(WaitError),
    Accept(io::Error),
}

/// A mapped `.telem` file, as the core reads it.
struct Mapped(MappedRing);

const _: () = assert!(core::mem::size_of::<Event>() == pump::EVENT_BYTES);

/// `event`'s bytes as it lies in memory (`#[repr(C)]`, no padding: the page reads them so),
/// appended to `into`.
fn push_event(into: &mut CapVec<u8>, event: &Event) using alloc: Alloc<'_> {
    into.push(event.kind);
    into.push(event.flags);
    into.extend_from_slice(&event.cpu.to_ne_bytes());
    for word in [event.thread, event.slot_or_op, event._pad2] {
        into.extend_from_slice(&word.to_ne_bytes());
    }
    for word in [event.ts_ns, event.a, event.b, event.c, event.d, event.e] {
        into.extend_from_slice(&word.to_ne_bytes());
    }
}

impl Ring for Mapped {
    fn drain_into(&mut self, most: usize, into: &mut CapVec<u8>) -> usize using alloc: Alloc<'_> {
        self.0.ring().drain(most, |event| with alloc = alloc { push_event(into, &event) })
    }

    fn stats(&self) -> RingStats {
        let stats = self.0.ring().stats();
        RingStats {
            cap: stats.cap,
            pushed: stats.pushed,
            popped: stats.popped,
            dropped: stats.dropped,
            shadow_overflows: stats.shadow_overflows,
            unwound_spans: stats.unwound_spans,
        }
    }
}

/// Where a connection is.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Phase {
    /// Its request's headers are being read.
    Reading,
    /// A viewer: frames go out, close, ping and pong come in.
    Ws,
    /// Its answer goes out; then (`shut`) our side is closed, and it ends at the peer's close.
    Closing { shut: bool },
}

struct Conn<'a> {
    id: ConnId,
    stream: TcpStream,
    phase: Phase,
    inbox: Guarded<'a, CapVec<u8>>,
    outbox: Guarded<'a, CapVec<u8>>,
    /// What of `outbox` is written.
    sent: usize,
    /// Closed past this unless it moves on ([`REQUEST_WAIT`]); none for a viewer.
    deadline: Option<Duration>,
    /// Over: removed, and its viewer left, at the next sweep.
    gone: bool,
}

/// Advisory shared flock on `<runs_dir>/viewer.lock`, released automatically when `OwnedFd` drops.
fn acquire_viewer_lock(runs_dir: &Path, alloc: Alloc<'_>) -> io::Result<blaze_sys::posix::io::OwnedFd> {
    let dir_bytes = runs_dir.as_os_str().as_bytes();
    let leaf = blaze_launch::telemetry::VIEWER_LOCK_LEAF.as_bytes();
    let mut path = guard(with alloc = alloc { CapVec::with_capacity(dir_bytes.len() + 1 + leaf.len() + 1) }, alloc);
    with alloc = alloc {
        path.get_mut().0.extend_from_slice(dir_bytes);
        path.get_mut().0.push(b'/');
        path.get_mut().0.extend_from_slice(leaf);
        path.get_mut().0.push(0);
    }
    let cstr = CStr::from_bytes_with_nul(path.as_slice())
        .map_err(|err| io::Error::new(io::ErrorKind::InvalidInput, err))?;
    let sys_path = blaze_sys::Path::new(cstr);
    let owned = blaze_sys::posix::io::open(
        sys_path,
        blaze_sys::posix::io::OpenFlags::READ_WRITE
            | blaze_sys::posix::io::OpenFlags::CREATE
            | blaze_sys::posix::io::OpenFlags::CLOSE_ON_EXEC,
        0o600,
    )
    .map_err(|errno| io::Error::from_raw_os_error(i32::from(errno.raw())))?;
    blaze_sys::posix::io::flock(
        owned.fd(),
        blaze_sys::posix::io::LockOp::SHARED | blaze_sys::posix::io::LockOp::NONBLOCK,
    )
    .map_err(|errno| io::Error::from_raw_os_error(i32::from(errno.raw())))?;
    Ok(owned)
}

/// The viewer's thread: the core, and what it waits on.
struct Loop<'a> {
    alloc: Alloc<'a>,
    idle_expiry: Duration,
    /// The runs directory's path, as bytes.
    runs_dir: Guarded<'a, CapVec<u8>>,
    listener: TcpListener,
    watch: Watch,
    pump: Pump<'a, Mapped>,
    conns: Covariant<'a, CapVec<Conn<'a>>>,
    next_conn: u64,
    fds: Guarded<'a, CapVec<PollFd>>,
    seen: Guarded<'a, CapVec<Seen>>,
    /// Fields drop in declaration order. Release the lock after the ring mappings and sockets.
    _viewer_lock: blaze_sys::posix::io::OwnedFd,
}

impl<'a> Loop<'a> {
    fn new(config: &ViewerConfig, listener: TcpListener, watch: Watch, viewer_lock: blaze_sys::posix::io::OwnedFd, alloc: Alloc<'a>, now: Duration) -> Loop<'a> {
        Loop {
            alloc,
            idle_expiry: config.idle_expiry,
            runs_dir: with alloc = alloc { guard(CapVec::from_slice(config.runs_dir.as_os_str().as_bytes()), alloc) },
            listener,
            watch,
            _viewer_lock: viewer_lock,
            pump: Pump::new(pump::Config::new(config.idle_expiry), now, alloc),
            conns: Covariant::new(CapVec::new(), alloc),
            next_conn: 0,
            fds: guard(CapVec::new(), alloc),
            seen: guard(CapVec::new(), alloc),
        }
    }

    fn run(&mut self, shared: &Shared, clock: &impl Clock) -> Ended {
        loop {
            if shared.stop.load(Ordering::Acquire) {
                return Ended::Stopped;
            }
            let now = clock.now();
            self.pump.advance(now);
            for conn in self.conns.get_mut().0.iter_mut() {
                if conn.deadline.is_some_and(|at| at <= now) {
                    conn.gone = true;
                }
            }
            if let Some(ended) = self.settle() {
                return ended;
            }
            shared.active_viewers.store(u32::try_from(self.pump.viewers()).unwrap_or(u32::MAX), Ordering::Release);
            if self.pump.stopped() {
                return Ended::Expired;
            }
            let watched = with alloc = self.alloc {
                self.fds.get_mut().0.clear();
                self.fds.get_mut().0.push(watch::pollin(Fd::new(self.listener.as_raw_fd())));
                self.watch.poll_fds(&mut self.fds.get_mut().0);
                let watched = self.fds.as_slice().len();
                for conn in self.conns.get().0.iter() {
                    let events =
                        if conn.sent < conn.outbox.get().0.len() { PollEvents::IN | PollEvents::OUT } else { PollEvents::IN };
                    self.fds.get_mut().0.push(PollFd::new(Fd::new(conn.stream.as_raw_fd()), events));
                }
                watched
            };
            let deadline = if self.pump.has_actions() { Deadline::PASSED } else { Deadline::at(self.next_wake(now)) };
            match wait::readable(WAITING_FOR, self.fds.as_mut_slice(), Some(deadline), clock) {
                Ok(Waited::Ready(_)) => {}
                Ok(Waited::Deadline) => continue,
                Err(error) => return Ended::Wait(error),
            }
            if let Some(ended) = self.take_ready(watched, clock.now()) {
                return ended;
            }
        }
    }

    /// The wait's end: the core's next deadline, a connection's, and at the latest one idle
    /// expiry from now (rule 18's bound: with a viewer and no live ring nothing else is due).
    fn next_wake(&self, now: Duration) -> Duration {
        let mut at = now.saturating_add(self.idle_expiry);
        if let Some(due) = self.pump.next_deadline() {
            at = at.min(due);
        }
        for conn in self.conns.get().0.iter() {
            if let Some(due) = conn.deadline {
                at = at.min(due);
            }
        }
        at
    }

    /// The core's actions taken, queued bytes written, and closed connections swept, until
    /// nothing is left (at most [`ROUNDS`] rounds).
    fn settle(&mut self) -> Option<Ended> {
        for _ in 0..ROUNDS {
            for action in self.pump.take_actions().as_slice().iter() {
                if let Some(ended) = self.act(action) {
                    return Some(ended);
                }
            }
            for conn in self.conns.get_mut().0.iter_mut() {
                if conn.sent < conn.outbox.get().0.len() || conn.phase == (Phase::Closing { shut: false }) {
                    flush(conn);
                }
            }
            let pump = &mut self.pump;
            let conns = &mut self.conns.get_mut().0;
            conns.retain_mut(|conn| {
                if conn.gone && conn.phase == Phase::Ws {
                    pump.viewer_left(conn.id);
                }
                !conn.gone
            });
            if !self.pump.has_actions() {
                break;
            }
        }
        None
    }

    fn act(&mut self, action: &Action<'a>) -> Option<Ended> {
        match action {
            Action::ListDir => {
                if let Err(error) = self.list() {
                    return Some(if error.kind() == io::ErrorKind::NotFound { Ended::DirGone } else { Ended::Listing(error) });
                }
            }
            Action::Attach { stem } => self.attach(stem.as_str()),
            Action::ReadBuild { name, modified } => self.read_build(name.as_str(), *modified),
            Action::WatchExit { pid } => match self.watch.watch_exit(*pid) {
                Ok(Exit::Watched) => {}
                Ok(Exit::Gone) => self.pump.exited(*pid),
                Err(errno) => self.pump.watch_failed(*pid, errno.raw(), errno.name()),
            },
            Action::Remove { stem } => self.remove(stem.as_str()),
            Action::SendText { to, text } => {
                if let Some(conn) = self.conns.get_mut().0.iter_mut().find(|conn| conn.id == *to) {
                    queue_frame(conn, 0x81, text.as_str().as_bytes());
                }
            }
            Action::BroadcastText { text } => {
                for conn in self.conns.get_mut().0.iter_mut() {
                    queue_frame(conn, 0x81, text.as_str().as_bytes());
                }
            }
            Action::BroadcastBinary { bytes } => {
                for conn in self.conns.get_mut().0.iter_mut() {
                    queue_frame(conn, 0x82, bytes.as_slice());
                }
            }
            Action::Report { error } => report(format_args!("{error}")),
            // The core says it is stopped; the loop ends after this round.
            Action::Stop => {}
        }
        None
    }

    /// The runs directory's rings and builds, to the core.
    fn list(&mut self) -> io::Result<()> {
        let entries = fs::read_dir(Path::new(OsStr::from_bytes(self.runs_dir.get().0.as_slice())))?;
        with alloc = self.alloc {
            let mut names = guard(CapVec::new(), self.alloc);
            let mut over = 0usize;
            for entry in entries {
                let entry = entry?;
                let name = entry.file_name();
                // A name that is not UTF-8 is no run's or build's: blaze names them.
                let Some(name) = name.to_str() else {
                    continue;
                };
                let build = name.ends_with(".build.json");
                if !build && !name.ends_with(".telem") {
                    continue;
                }
                if names.as_slice().len() >= MOST_LISTED {
                    over += 1;
                    continue;
                }
                let modified = if build {
                    match entry.metadata() {
                        Ok(meta) => nanos_since_epoch(meta.modified()?),
                        // Deleted since the listing: not there.
                        Err(error) if error.kind() == io::ErrorKind::NotFound => continue,
                        Err(error) => return Err(error),
                    }
                } else {
                    0
                };
                names.get_mut().0.push((guard(CapString::from_str(name), self.alloc), modified));
            }
            if over > 0 {
                report(format_args!("blaze viewer: {over} entries of the runs directory past the bound of {MOST_LISTED}: not read"));
            }
            let mut listed = guard(CapVec::with_capacity(names.as_slice().len()), self.alloc);
            for (name, modified) in names.as_slice().iter() {
                listed.get_mut().0.push(Listed { name: name.get().0.as_str(), modified: *modified });
            }
            self.pump.listed(listed.as_slice());
            Ok(())
        }
    }

    fn attach(&mut self, stem: &str) {
        let telem = file_path(self.runs_dir.get().0.as_slice(), stem, ".telem", self.alloc);
        let Ok(path) = CStr::from_bytes_with_nul(telem.as_slice()) else {
            self.pump.attach_failed(stem, "its path holds a NUL byte");
            return;
        };
        let ring = match MappedRing::attach_file(path) {
            Ok(ring) => ring,
            Err(error) => {
                let why = format_guarded(self.alloc, format_args!("{error}"));
                self.pump.attach_failed(stem, why.as_str());
                return;
            }
        };
        // The run's start where its meta says none: the ring file's modification time (it is
        // made as the run starts), 0 when that cannot be read; never this process's clock.
        let started_ms = fs::metadata(path_of(telem.as_slice()))
            .and_then(|meta| meta.modified())
            .map_or(0, |at| nanos_since_epoch(at) / 1_000_000);
        let meta = file_path(self.runs_dir.get().0.as_slice(), stem, ".meta", self.alloc);
        let bytes = match read_bounded(path_of(meta.as_slice()), MOST_META_BYTES, self.alloc) {
            Ok(bytes) => Some(bytes),
            // No meta: the run is listed by its stem, with no process to watch.
            Err(error) if error.kind() == io::ErrorKind::NotFound => None,
            Err(error) => {
                report(format_args!("blaze viewer: run {stem}: {stem}.meta: {error}"));
                None
            }
        };
        let text = match bytes.as_ref().map(|bytes| core::str::from_utf8(bytes.as_slice())) {
            Some(Ok(text)) => Some(text),
            Some(Err(_)) => {
                report(format_args!("blaze viewer: run {stem}: {stem}.meta is not UTF-8"));
                None
            }
            None => None,
        };
        let meta = RunMeta::parse(text, stem, started_ms, self.alloc);
        self.pump.attached(stem, Mapped(ring), meta);
    }

    fn read_build(&mut self, name: &str, modified: u64) {
        let path = file_path(self.runs_dir.get().0.as_slice(), name, "", self.alloc);
        match read_bounded(path_of(path.as_slice()), MOST_BUILD_BYTES, self.alloc) {
            Ok(bytes) => self.pump.build_read(name, modified, bytes.as_slice()),
            // Deleted since the listing: not there.
            Err(error) if error.kind() == io::ErrorKind::NotFound => {}
            Err(error) => report(format_args!("blaze viewer: build {name}: {error}")),
        }
    }

    fn remove(&mut self, stem: &str) {
        for suffix in [".telem", ".meta"] {
            let path = file_path(self.runs_dir.get().0.as_slice(), stem, suffix, self.alloc);
            match fs::remove_file(path_of(path.as_slice())) {
                Ok(()) => {}
                Err(error) if error.kind() == io::ErrorKind::NotFound => {}
                Err(error) => report(format_args!("blaze viewer: run {stem}: cannot delete {stem}{suffix}: {error}")),
            }
        }
    }

    /// What the wait said is ready: the watch's events to the core, then each connection's
    /// reads and writes, then new connections. `watched` is where the connections' pollfds
    /// start.
    fn take_ready(&mut self, watched: usize, now: Duration) -> Option<Ended> {
        self.pump.woke(now);
        let listener_ready = self.fds.as_slice().first().is_some_and(|fd| fd.found() != PollEvents::NONE);
        if let Some(polled) = self.fds.as_slice().get(1..watched) {
            self.seen.get_mut().0.clear();
            let result = with alloc = self.alloc { self.watch.take(polled, &mut self.seen.get_mut().0) };
            if let Err(error) = result {
                return Some(Ended::Watch(error));
            }
            for &seen in self.seen.as_slice().iter() {
                match seen {
                    Seen::DirChanged => self.pump.dir_changed(),
                    Seen::DirGone => return Some(Ended::DirGone),
                    Seen::Exited(pid) => self.pump.exited(pid),
                }
            }
        }
        let polled = self.fds.as_slice().get(watched..).unwrap_or(&[]);
        for (conn, fd) in self.conns.get_mut().0.iter_mut().zip(polled) {
            let found = fd.found();
            if found == PollEvents::NONE {
                continue;
            }
            if found.contains(PollEvents::NVAL) {
                conn.gone = true;
                continue;
            }
            if found.contains(PollEvents::IN) || found.contains(PollEvents::HUP) || found.contains(PollEvents::ERR) {
                read_conn(conn, &mut self.pump, self.alloc, now);
            }
            if found.contains(PollEvents::OUT) && !conn.gone {
                flush(conn);
            }
        }
        if listener_ready {
            return self.accept(now);
        }
        None
    }

    /// The listener's waiting connections taken, at most [`MOST_CONNS`] a wake.
    fn accept(&mut self, now: Duration) -> Option<Ended> {
        for _ in 0..MOST_CONNS {
            let stream = match self.listener.accept() {
                Ok((stream, _)) => stream,
                Err(error) if error.kind() == io::ErrorKind::WouldBlock => return None,
                // The peer gave up before it was taken, or a signal came: the next one.
                Err(error) if matches!(error.kind(), io::ErrorKind::ConnectionAborted | io::ErrorKind::Interrupted) => continue,
                Err(error) => return Some(Ended::Accept(error)),
            };
            if self.conns.get().0.len() >= MOST_CONNS {
                report(format_args!("blaze viewer: {MOST_CONNS} connections open: one more closed unanswered"));
                continue;
            }
            if let Err(error) = stream.set_nonblocking(true).and_then(|()| stream.set_nodelay(true)) {
                report(format_args!("blaze viewer: a connection refused its options, closed: {error}"));
                continue;
            }
            let id = ConnId(self.next_conn);
            self.next_conn = self.next_conn.wrapping_add(1);
            with alloc = self.alloc {
                self.conns.get_mut().0.push(Conn {
                    id,
                    stream,
                    phase: Phase::Reading,
                    inbox: guard(CapVec::new(), self.alloc),
                    outbox: guard(CapVec::new(), self.alloc),
                    sent: 0,
                    deadline: Some(now.saturating_add(REQUEST_WAIT)),
                    gone: false,
                });
            }
        }
        None
    }
}

/// What `conn` sent, read without waiting, then taken: a request answered, a viewer's frames.
fn read_conn<'a>(conn: &mut Conn<'a>, pump: &mut Pump<'a, Mapped>, alloc: Alloc<'a>, now: Duration) {
    let room = match conn.phase {
        Phase::Reading => MAX_HTTP_HEADER_BYTES,
        Phase::Ws => MOST_CLIENT_FRAME + MOST_FRAME_HEADER,
        Phase::Closing { .. } => usize::MAX,
    };
    let mut chunk = [0u8; 4096];
    for _ in 0..READS_A_WAKE {
        if conn.inbox.get().0.len() >= room {
            break;
        }
        let available = chunk.len().min(room - conn.inbox.get().0.len());
        let Some(buffer) = chunk.get_mut(..available) else {
            conn.gone = true;
            return;
        };
        match conn.stream.read(buffer) {
            Ok(0) => {
                conn.gone = true;
                return;
            }
            Ok(got) => {
                // A closing connection's bytes are read only to see its close.
                if !matches!(conn.phase, Phase::Closing { .. }) {
                    let Some(bytes) = buffer.get(..got) else {
                        conn.gone = true;
                        return;
                    };
                    with alloc = alloc {
                        conn.inbox.get_mut().0.extend_from_slice(bytes);
                    }
                }
            }
            Err(error) if error.kind() == io::ErrorKind::WouldBlock => break,
            Err(error) if error.kind() == io::ErrorKind::Interrupted => {}
            // Reset by the peer: the connection is over.
            Err(_) => {
                conn.gone = true;
                return;
            }
        }
    }
    match conn.phase {
        Phase::Reading => answer(conn, pump, alloc, now),
        Phase::Ws => take_frames(conn, pump, now),
        Phase::Closing { .. } => {}
    }
}

/// `conn`'s request answered once its headers are in: a viewer's upgrade, or one answer and
/// the close.
fn answer<'a>(conn: &mut Conn<'a>, pump: &mut Pump<'a, Mapped>, alloc: Alloc<'a>, now: Duration) {
    let Some(end) = find_header_end(conn.inbox.get().0.as_slice()) else {
        if conn.inbox.get().0.len() >= MAX_HTTP_HEADER_BYTES {
            conn.gone = true;
        }
        return;
    };
    let Some(Ok(head)) = conn.inbox.get().0.get(..end).map(core::str::from_utf8) else {
        conn.gone = true;
        return;
    };
    let mut lines = head.split("\r\n");
    let mut parts = lines.next().unwrap_or("").split_whitespace();
    let method = parts.next().unwrap_or("");
    let target = parts.next().unwrap_or("/");
    let (path, query) = target.split_once('?').unwrap_or((target, ""));

    let mut origin: Option<&str> = None;
    let mut ws_key: Option<&str> = None;
    let mut upgrade_ws = false;
    for line in lines {
        let Some((name, val)) = line.split_once(':') else {
            continue;
        };
        let val = val.trim();
        if name.eq_ignore_ascii_case("origin") {
            origin = Some(val);
        } else if name.eq_ignore_ascii_case("sec-websocket-key") {
            ws_key = Some(val);
        } else if name.eq_ignore_ascii_case("upgrade") && val.eq_ignore_ascii_case("websocket") {
            upgrade_ws = true;
        }
    }
    let cors = allowed_cors_origin(origin);

    if method == "GET" && path == "/ws" && upgrade_ws {
        match ws_key {
            Some(key) if pump.viewers() < MAX_CLIENTS => {
                let Some(accept) = ws_accept_key(key) else {
                    conn.gone = true;
                    return;
                };
                let reply = format_guarded(alloc, format_args!(
                    "HTTP/1.1 101 Switching Protocols\r\nUpgrade: websocket\r\nConnection: Upgrade\r\nSec-WebSocket-Accept: {accept}\r\n\r\n"
                ));
                with alloc = alloc { conn.outbox.get_mut().0.extend_from_slice(reply.as_str().as_bytes()); }
                // What follows the request is the viewer's first frames.
                let rest = with alloc = alloc {
                    guard(CapVec::from_slice(conn.inbox.get().0.get(end..).unwrap_or(&[])), alloc)
                };
                conn.inbox = rest;
                conn.phase = Phase::Ws;
                conn.deadline = None;
                // Its runs and builds are queued after the handshake.
                pump.viewer_joined(conn.id);
                take_frames(conn, pump, now);
                return;
            }
            Some(_) => push_http(&mut conn.outbox.get_mut().0, "503 Service Unavailable", "text/plain", cors, b"viewer client cap reached", alloc),
            None => push_http(&mut conn.outbox.get_mut().0, "400 Bad Request", "text/plain", cors, b"missing Sec-WebSocket-Key", alloc),
        }
    } else {
        route(method, path, query, cors, &mut conn.outbox.get_mut().0, pump, alloc);
    }
    close(conn, now);
}

/// The answer to `method path?query`, queued in `out`.
fn route<'a>(
    method: &str,
    path: &str,
    query: &str,
    cors: &str,
    out: &mut CapVec<u8>,
    pump: &Pump<'a, Mapped>,
    alloc: Alloc<'a>,
) {
    match (method, path) {
        ("OPTIONS", _) => {
            let head = format_guarded(alloc, format_args!(
                "HTTP/1.1 204 No Content\r\nAccess-Control-Allow-Origin: {cors}\r\nAccess-Control-Allow-Methods: GET, POST, OPTIONS\r\nAccess-Control-Allow-Headers: content-type\r\nAccess-Control-Allow-Private-Network: true\r\nContent-Length: 0\r\nConnection: close\r\n\r\n"
            ));
            with alloc = alloc { out.extend_from_slice(head.as_str().as_bytes()); }
        }
        ("GET", "/api/info") => {
            let body = format_guarded(alloc, format_args!(r#"{{"version":1,"active_viewers":{}}}"#, pump.viewers()));
            push_http(out, "200 OK", "application/json", cors, body.as_str().as_bytes(), alloc);
        }
        ("GET", "/api/runs") => push_http(out, "200 OK", "application/json", cors, pump.runs_json().as_str().as_bytes(), alloc),
        ("GET", "/api/builds") => push_http(out, "200 OK", "application/json", cors, pump.builds_json().as_str().as_bytes(), alloc),
        ("GET", "/api/topology") => {
            let mut body = guard(CapString::new(), alloc);
            with alloc = alloc { host_topology_json(&mut body.get_mut().0); }
            push_http(out, "200 OK", "application/json", cors, body.as_str().as_bytes(), alloc);
        }
        ("GET", "/api/source") => match read_source_snippet_json(query, alloc) {
            Some(body) => push_http(out, "200 OK", "application/json", cors, body.as_bytes(), alloc),
            None => push_http(out, "404 Not Found", "application/json", cors, br#"{"error":"source unavailable"}"#, alloc),
        },
        ("GET", "/api/resources") => {
            let mut body = guard(CapString::new(), alloc);
            let status = match resources::query_pid(query).and_then(|pid| procfd::gather(pid, alloc)) {
                Ok(facts) => {
                    with alloc = alloc { facts.write_json(&mut body.get_mut().0); }
                    "200 OK"
                }
                Err(error) => {
                    with alloc = alloc { error.write_json(&mut body.get_mut().0); }
                    error.status()
                }
            };
            push_http(out, status, "application/json", cors, body.as_str().as_bytes(), alloc);
        }
        ("POST", "/api/toggle") => push_http(out, "200 OK", "application/json", cors, br#"{"ok":true}"#, alloc),
        ("GET", "/" | "/explore") => {
            push_http(out, "200 OK", "text/html; charset=utf-8", cors, LOCAL_EXPLORE_HTML.as_bytes(), alloc);
        }
        _ => push_http(out, "404 Not Found", "text/plain", cors, b"not found", alloc),
    }
}

/// One HTTP answer, closing its connection, queued in `out`.
fn push_http(out: &mut CapVec<u8>, status: &str, content_type: &str, cors_origin: &str, body: &[u8], alloc: Alloc<'_>) {
    let head = format_guarded(alloc, format_args!(
        "HTTP/1.1 {status}\r\nContent-Type: {content_type}\r\nAccess-Control-Allow-Origin: {cors_origin}\r\nAccess-Control-Allow-Private-Network: true\r\nCache-Control: no-store\r\nContent-Length: {}\r\nConnection: close\r\n\r\n",
        body.len()
    ));
    with alloc = alloc {
        out.extend_from_slice(head.as_str().as_bytes());
        out.extend_from_slice(body);
    }
}

/// `conn` answered: what is queued goes out, then it closes.
fn close(conn: &mut Conn<'_>, now: Duration) {
    conn.phase = Phase::Closing { shut: false };
    conn.deadline = Some(now.saturating_add(REQUEST_WAIT));
    conn.inbox.get_mut().0.clear();
}

/// A viewer's whole frames taken from the front of its inbox: a close answered and the
/// connection closed, a ping answered with its pong, the rest passed over.
fn take_frames<'a>(conn: &mut Conn<'a>, pump: &mut Pump<'a, Mapped>, now: Duration) {
    let mut at = 0;
    while let Some(rest) = conn.inbox.get().0.get(at..) {
        let (opcode, size, start, len, mask) = match client_frame(rest) {
            ClientFrame::Partial => break,
            ClientFrame::Refused => {
                conn.gone = true;
                return;
            }
            ClientFrame::Whole { opcode, size, start, len, mask } => (opcode, size, start, len, mask),
        };
        match opcode {
            0x8 => {
                queue_frame(conn, 0x88, &[]);
                pump.viewer_left(conn.id);
                close(conn, now);
                return;
            }
            0x9 => {
                let mut pong = [0u8; 125];
                let Some(masked) = rest.get(start..size).filter(|bytes| bytes.len() == len) else {
                    conn.gone = true;
                    return;
                };
                let wrote = unmask(masked, mask, &mut pong);
                let Some(payload) = pong.get(..wrote) else {
                    conn.gone = true;
                    return;
                };
                queue_frame(conn, 0x8a, payload);
                if conn.gone {
                    return;
                }
            }
            _ => {}
        }
        at += size;
    }
    // `at` is at most the inbox's length: each frame taken was whole in it.
    let left = conn.inbox.get().0.len().saturating_sub(at);
    if at > 0 && left > 0 {
        conn.inbox.get_mut().0.copy_within(at.., 0);
    }
    conn.inbox.get_mut().0.truncate(left);
}

/// A client's frame at the front of what it sent (RFC 6455 section 5.2).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum ClientFrame {
    /// More bytes are needed.
    Partial,
    /// Unmasked (a client masks every frame), longer than [`MOST_CLIENT_FRAME`], or a control
    /// frame longer than 125 bytes: the connection is closed.
    Refused,
    /// `size` bytes in all; the payload is `len` bytes from `start`, masked with `mask`.
    Whole { opcode: u8, size: usize, start: usize, len: usize, mask: [u8; 4] },
}

fn client_frame(bytes: &[u8]) -> ClientFrame {
    let (Some(&first), Some(&second)) = (bytes.first(), bytes.get(1)) else {
        return ClientFrame::Partial;
    };
    if second & 0x80 == 0 {
        return ClientFrame::Refused;
    }
    let (len, at) = match second & 0x7f {
        126 => match bytes.get(2..4) {
            Some(&[high, low]) => (u64::from(u16::from_be_bytes([high, low])), 4),
            Some(_) | None => return ClientFrame::Partial,
        },
        127 => match bytes.get(2..10).and_then(|word| <[u8; 8]>::try_from(word).ok()) {
            Some(word) => (u64::from_be_bytes(word), 10),
            None => return ClientFrame::Partial,
        },
        short => (u64::from(short), 2),
    };
    let opcode = first & 0x0f;
    let Ok(len) = usize::try_from(len) else {
        return ClientFrame::Refused;
    };
    if len > MOST_CLIENT_FRAME || (opcode & 0x8 != 0 && len > 125) {
        return ClientFrame::Refused;
    }
    let Some(mask) = bytes.get(at..at + 4).and_then(|mask| <[u8; 4]>::try_from(mask).ok()) else {
        return ClientFrame::Partial;
    };
    let start = at + 4;
    if bytes.len() < start + len {
        return ClientFrame::Partial;
    }
    ClientFrame::Whole { opcode, size: start + len, start, len, mask }
}

/// `masked` unmasked with `mask` into `into`, as much as fits: how many bytes.
fn unmask(masked: &[u8], mask: [u8; 4], into: &mut [u8]) -> usize {
    let wrote = into.len().min(masked.len());
    for ((out, byte), key) in into.iter_mut().zip(masked).zip(mask.iter().cycle()) {
        *out = byte ^ key;
    }
    wrote
}

/// A server-to-client (unmasked) RFC 6455 frame (`0x81` text, `0x82` binary), appended to `out`.
fn push_ws_frame(out: &mut CapVec<u8>, sent: usize, fin_opcode: u8, payload: &[u8]) -> bool using alloc: Alloc<'_> {
    let len = payload.len();
    let header = if len <= 125 { 2 } else if len <= 65535 { 4 } else { 10 };
    let room = MOST_QUEUED.saturating_sub(out.len().saturating_sub(sent));
    if len.saturating_add(header) > room {
        return false;
    }
    out.push(fin_opcode);
    if let Ok(short @ 0..=125) = u8::try_from(len) {
        out.push(short);
    } else if let Ok(medium) = u16::try_from(len) {
        out.push(126);
        out.extend_from_slice(&medium.to_be_bytes());
    } else {
        out.push(127);
        out.extend_from_slice(&u64::try_from(len).unwrap_or(u64::MAX).to_be_bytes());
    }
    out.extend_from_slice(payload);
    true
}

/// A frame queued for viewer `conn`; one that would put it [`MOST_QUEUED`] behind closes it.
fn queue_frame(conn: &mut Conn<'_>, fin_opcode: u8, payload: &[u8]) {
    if conn.phase != Phase::Ws || conn.gone {
        return;
    }
    let queued = conn.outbox.get().0.len().saturating_sub(conn.sent);
    let accepted = with alloc = conn.outbox.get().1 {
        push_ws_frame(&mut conn.outbox.get_mut().0, conn.sent, fin_opcode, payload)
    };
    if !accepted {
        report(format_args!("blaze viewer: viewer {} is {queued} bytes behind: closed", conn.id.0));
        conn.gone = true;
    }
}

/// What is queued for `conn` written without waiting; an answered connection's side closed.
fn flush(conn: &mut Conn<'_>) {
    // Bounded by what is queued: each write takes some of it, or the loop ends.
    while let Some(left) = conn.outbox.get().0.get(conn.sent..).filter(|left| !left.is_empty()) {
        match conn.stream.write(left) {
            Ok(0) => {
                conn.gone = true;
                return;
            }
            Ok(wrote) => conn.sent += wrote,
            Err(error) if error.kind() == io::ErrorKind::WouldBlock => break,
            Err(error) if error.kind() == io::ErrorKind::Interrupted => {}
            // Reset by the peer: the connection is over.
            Err(_) => {
                conn.gone = true;
                return;
            }
        }
    }
    if conn.sent >= conn.outbox.get().0.len() {
        conn.outbox.get_mut().0.clear();
        conn.sent = 0;
    } else if conn.sent > conn.outbox.get().0.len() / 2 {
        let left = conn.outbox.get().0.len() - conn.sent;
        conn.outbox.get_mut().0.copy_within(conn.sent.., 0);
        conn.outbox.get_mut().0.truncate(left);
        conn.sent = 0;
    }
    if conn.phase == (Phase::Closing { shut: false }) && conn.outbox.get().0.is_empty() {
        // All of the answer is out: our side is closed, and the peer's close ends it (closing
        // with its bytes unread could reset the answer away).
        match conn.stream.shutdown(Shutdown::Write) {
            Ok(()) => conn.phase = Phase::Closing { shut: true },
            Err(_) => conn.gone = true,
        }
    }
}

/// A line on standard error: what refused, for whoever reads the viewer's log.
fn report(what: core::fmt::Arguments<'_>) {
    // Standard error is the last place a report can go: a failed write of it has none.
    let _ = writeln!(io::stderr().lock(), "{what}");
}

/// `<dir>/<name><suffix>` and a NUL: a `CStr`, or (without the NUL, [`path_of`]) a `Path`.
fn file_path<'a>(dir: &[u8], name: &str, suffix: &str, alloc: Alloc<'a>) -> Guarded<'a, CapVec<u8>> {
    with alloc = alloc {
        let mut path = guard(CapVec::with_capacity(dir.len() + name.len() + suffix.len() + 2), alloc);
        path.get_mut().0.extend_from_slice(dir);
        path.get_mut().0.push(b'/');
        path.get_mut().0.extend_from_slice(name.as_bytes());
        path.get_mut().0.extend_from_slice(suffix.as_bytes());
        path.get_mut().0.push(0);
        path
    }
}

fn path_of(bytes: &[u8]) -> &Path {
    Path::new(OsStr::from_bytes(bytes.strip_suffix(&[0u8]).unwrap_or(bytes)))
}

fn nanos_since_epoch(at: SystemTime) -> u64 {
    // A time before the epoch is 0.
    at.duration_since(UNIX_EPOCH).map_or(0, |since| u64::try_from(since.as_nanos()).unwrap_or(u64::MAX))
}

/// The file at `path`, refused (`FileTooLarge`) past `most` bytes.
fn read_bounded<'a, P: AsRef<Path> + ?Sized>(path: &P, most: usize, alloc: Alloc<'a>) -> io::Result<Guarded<'a, CapVec<u8>>> {
    use std::os::unix::fs::OpenOptionsExt;

    // The viewer has one event loop. A FIFO must not wait for a writer on open.
    // Check the descriptor we actually read and bound the reads even if it grows.
    let flags = i32::try_from(blaze_sys::posix::io::OpenFlags::NONBLOCK.bits())
        .map_err(|err| io::Error::new(io::ErrorKind::InvalidInput, err))?;
    let mut file = fs::OpenOptions::new().read(true).custom_flags(flags).open(path)?;
    if !file.metadata()?.is_file() {
        return Err(io::Error::from(io::ErrorKind::InvalidInput));
    }
    let mut bytes = guard(CapVec::new(), alloc);
    let mut chunk = [0u8; 8192];
    // Bounded by `most`: each read adds to `bytes` or ends the loop.
    loop {
        let got = match file.read(&mut chunk) {
            Ok(0) => return Ok(bytes),
            Ok(got) => got,
            Err(error) if error.kind() == io::ErrorKind::Interrupted => continue,
            Err(error) => return Err(error),
        };
        if bytes.as_slice().len().saturating_add(got) > most {
            return Err(io::Error::from(io::ErrorKind::FileTooLarge));
        }
        with alloc = alloc { bytes.get_mut().0.extend_from_slice(chunk.get(..got).unwrap_or(&[])); }
    }
}

fn allowed_cors_origin(origin: Option<&str>) -> &str {
    match origin {
        Some(o) if o == "https://ix.dev" || o.starts_with("http://127.0.0.1:") || o.starts_with("http://localhost:") => o,
        Some(_) | None => "https://ix.dev",
    }
}

fn find_header_end(buf: &[u8]) -> Option<usize> {
    buf.windows(4).position(|w| w == b"\r\n\r\n").map(|i| i + 4)
}

fn escape_json(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for ch in s.chars() {
        match ch {
            '"' => out.push_str(r#"\""#),
            '\\' => out.push_str(r"\\"),
            '\n' => out.push_str(r"\n"),
            '\r' => out.push_str(r"\r"),
            '\t' => out.push_str(r"\t"),
            c if u32::from(c) < 0x20 => {
                // Formatting primitive values into String cannot return fmt::Error.
                let _ = write!(out, "\\u{:04x}", u32::from(c));
            }
            c => out.push(c),
        }
    }
    out
}

/// Appends live host CPU, cache, memory and NUMA topology to the response.
pub fn host_topology_json(out: &mut CapString) using alloc: Alloc<'_> {
    #[cfg(target_os = "macos")]
    {
        use blaze_sys::posix::thread::sysctl_bytes;

        fn sysctl_u64(name: &CStr) -> u64 {
            let mut bytes = [0u8; 8];
            match sysctl_bytes(name, &mut bytes) {
                Ok(Some(8)) => return u64::from_ne_bytes(bytes),
                Ok(Some(4)) => {
                    let [a, b, c, d, ..] = bytes;
                    return u64::from(u32::from_ne_bytes([a, b, c, d]));
                }
                Ok(Some(len)) => report(format_args!("blaze viewer: sysctl {name:?} returned {len} bytes, expected 4 or 8")),
                Ok(None) => {}
                Err(error) => report(format_args!("blaze viewer: sysctl {name:?} failed: {error:?}")),
            }
            // The topology response uses zero for unavailable counters.
            0
        }
        fn sysctl_str(name: &CStr) -> String {
            let mut buf = [0u8; 128];
            match sysctl_bytes(name, &mut buf) {
                Ok(Some(len)) => {
                    if let Some(bytes) = buf.get(..len).filter(|bytes| !bytes.is_empty()) {
                        let text = bytes.split(|&b| b == 0).next().unwrap_or(bytes);
                        return String::from_utf8_lossy(text).into_owned();
                    }
                    report(format_args!("blaze viewer: sysctl {name:?} returned invalid length {len}"));
                }
                Ok(None) => {}
                Err(error) => report(format_args!("blaze viewer: sysctl {name:?} failed: {error:?}")),
            }
            String::from("Apple Silicon")
        }
        let brand = sysctl_str(c"machdep.cpu.brand_string");
        let ncpu = sysctl_u64(c"hw.ncpu").max(1);
        let p_cores = sysctl_u64(c"hw.perflevel0.physicalcpu");
        let e_cores = sysctl_u64(c"hw.perflevel1.physicalcpu");
        let l1d = sysctl_u64(c"hw.perflevel0.l1dcachesize").max(sysctl_u64(c"hw.l1dcachesize"));
        let l2 = sysctl_u64(c"hw.perflevel0.l2cachesize").max(sysctl_u64(c"hw.l2cachesize"));
        let mem = sysctl_u64(c"hw.memsize");
        crate::guarded::write_fmt(out, format_args!(
            r#"{{"arch":"aarch64","os":"macos","brand":"{}","ncpu":{ncpu},"p_cores":{p_cores},"e_cores":{e_cores},"numa_nodes":1,"l1d_bytes":{l1d},"l2_bytes":{l2},"mem_bytes":{mem}}}"#,
            escape_json(&brand),
        ));
    }
    #[cfg(not(target_os = "macos"))]
    {
        let ncpu = std::thread::available_parallelism().map(|n| crate::wide(n.get())).unwrap_or(1);
        let numa_nodes = std::fs::read_dir("/sys/devices/system/node")
            .ok()
            .map(|rd| {
                rd.flatten()
                    .filter(|e| e.file_name().to_str().is_some_and(|s| s.starts_with("node")))
                    .count()
                    .max(1)
            })
            .unwrap_or(1);
        crate::guarded::write_fmt(out, format_args!(
            r#"{{"arch":"{}","os":"linux","brand":"Linux Host","ncpu":{ncpu},"p_cores":{ncpu},"e_cores":0,"numa_nodes":{numa_nodes},"l1d_bytes":0,"l2_bytes":0,"mem_bytes":0}}"#,
            std::env::consts::ARCH,
        ));
    }
}

fn percent_decode(input: &str, alloc: Alloc<'_>) -> String {
    let bytes = input.as_bytes();
    with alloc = alloc {
        let mut out = CapVec::with_capacity(bytes.len());
        let mut rest = bytes;
        while let Some((&byte, tail)) = rest.split_first() {
            rest = tail;
            if byte == b'%' {
                if let [hi, lo, after @ ..] = tail {
                    if let (Some(h), Some(l)) = (blaze_hex::nibble(*hi), blaze_hex::nibble(*lo)) {
                        out.push((h << 4) | l);
                        rest = after;
                        continue;
                    }
                }
            }
            out.push(if byte == b'+' { b' ' } else { byte });
        }
        let text = String::from_utf8_lossy(&out).into_owned();
        out.free();
        text
    }
}

/// Reads up to 2500 lines of a regular source file of at most 512 KiB.
fn read_source_snippet_json(query: &str, alloc: Alloc<'_>) -> Option<String> {
    let mut file: Option<String> = None;
    let mut line: usize = 1;
    for pair in query.split('&') {
        let Some((k, v)) = pair.split_once('=') else {
            continue;
        };
        if k == "file" {
            file = Some(percent_decode(v, alloc));
        } else if k == "line" {
            if let Ok(n) = v.parse::<usize>() {
                line = n.max(1);
            }
        }
    }
    let path_str = file?;
    if path_str.contains("..") {
        return None;
    }
    let path = Path::new(&path_str);
    let ext = path.extension().and_then(|s| s.to_str())?;
    if !matches!(ext, "rs" | "ts" | "js" | "c" | "h" | "cpp" | "toml") {
        return None;
    }
    let bytes = read_bounded(path, 512 * 1024, alloc).ok()?;
    let content = core::str::from_utf8(bytes.as_slice()).ok()?;
    let mut out = format!(r#"{{"file":"{}","line":{line},"full":true,"lines":["#, escape_json(&path_str));
    let mut first = true;
    for (idx, text) in content.lines().take(2500).enumerate() {
        let ln = idx + 1;
        if !first {
            out.push(',');
        }
        first = false;
        // Formatting primitive values into String cannot return fmt::Error.
        let _ = write!(out, r#"{{"n":{ln},"text":"{}"}}"#, escape_json(text));
    }
    out.push_str("]}");
    Some(out)
}

/// Probes `http://127.0.0.1:<port>/api/info` with a tight loopback timeout.
/// Returns `Some(active_viewers)` when a live viewer responded.
pub fn probe_active_viewers(port: u16) -> Option<u32> {
    let addr = SocketAddr::from(([127, 0, 0, 1], port));
    let mut stream = TcpStream::connect_timeout(&addr, Duration::from_millis(120)).ok()?;
    let timeout = Some(Duration::from_millis(150));
    if stream.set_read_timeout(timeout).is_err() || stream.set_write_timeout(timeout).is_err() {
        return None;
    }
    stream
        .write_all(b"GET /api/info HTTP/1.1\r\nHost: 127.0.0.1\r\nConnection: close\r\n\r\n")
        .ok()?;
    let mut resp = [0u8; 1024];
    let n = stream.read(&mut resp).ok()?;
    let text = core::str::from_utf8(resp.get(..n)?).ok()?;
    let key = r#""active_viewers":"#;
    let (_, digits) = text.split_once(key)?;
    let digits = digits.get(..digits.bytes().take_while(u8::is_ascii_digit).count())?;
    digits.parse::<u32>().ok()
}

/// Opens `url` in the user's default browser (`open` on macOS, `xdg-open` on Linux).
pub fn open_browser_url(url: &str) -> bool {
    #[cfg(target_os = "macos")]
    let cmd = "open";
    #[cfg(not(target_os = "macos"))]
    let cmd = "xdg-open";
    std::process::Command::new(cmd)
        .arg(url)
        .stdin(std::process::Stdio::null())
        .stdout(std::process::Stdio::null())
        .stderr(std::process::Stdio::null())
        .spawn()
        .is_ok()
}

/// RFC 6455 `Sec-WebSocket-Accept = base64(SHA-1(key || GUID))`.
/// An invalid encoder result refuses the upgrade.
pub fn ws_accept_key(key: &str) -> Option<blaze_own::FixedString<28>> {
    let mut sha1 = blaze_sha1::Sha1::new();
    sha1.update(key.as_bytes());
    sha1.update(WS_GUID.as_bytes());
    // A 20-byte digest is 28 symbols, padded (base64's one home, blaze-base64).
    let mut out = [0u8; 28];
    let encoded = blaze_base64::STANDARD.encode_into(&sha1.finish(), &mut out);
    let Ok(28) = encoded else {
        report(format_args!("blaze viewer: expected a 28-byte WebSocket accept key, got {encoded:?}"));
        return None;
    };
    let mut accept = blaze_own::FixedString::new();
    let Ok(text) = core::str::from_utf8(&out) else { return None };
    if accept.try_push_str(text).is_err() { return None; }
    Some(accept)
}

const LOCAL_EXPLORE_HTML: &str = r#"<!doctype html><html lang="en"><head><meta charset="utf-8"><title>blaze explore (local)</title>
<style>body{background:#0b0c10;color:#e6e8ef;font:13px/1.5 ui-monospace,monospace;margin:0;padding:16px}
.hdr{display:flex;gap:12px;align-items:center;border-bottom:1px solid #232734;padding-bottom:10px;margin-bottom:12px}
.pill{background:#182436;color:#7cc4ff;padding:2px 8px;border-radius:999px;font-size:11px}
pre{background:#12141c;border:1px solid #232734;border-radius:8px;padding:12px;max-height:75vh;overflow:auto}</style></head>
<body><div class="hdr"><strong>blaze explore · local fallback</strong><span id="st" class="pill">connecting…</span>
<a href="https://ix.dev/blaze/explore" style="color:#7cc4ff;margin-left:auto">Open hosted ix.dev/blaze/explore ↗</a></div>
<pre id="log"></pre><script>
const st=document.getElementById('st'),log=document.getElementById('log');
function go(){const ws=new WebSocket(`ws://${location.host}/ws`);
ws.onopen=()=>{st.textContent='live (websocket)';};
ws.onclose=()=>{st.textContent='reconnecting…';setTimeout(go,500);};
ws.onmessage=(e)=>{log.textContent=e.data+'\n'+log.textContent.slice(0,24000);};}go();
</script></body></html>"#;

#[cfg(test)]
mod tests {
    use super::*;
    use blaze_launch::telemetry::{AllocOp, EventKind};
    use std::{env, ffi::CString, process};

    #[test]
    fn rfc6455_accept_key_matches_spec_vector() {
        // RFC 6455 Section 1.3 official test vector.
        assert_eq!(ws_accept_key("dGhlIHNhbXBsZSBub25jZQ==").expect("valid handshake").as_str(), "s3pPLMBiTxaQ9kYGzzhZRbK+xOo=");
    }

    #[test]
    fn a_client_frame_is_taken_whole_and_unmasked() {
        let mask = [0x11, 0x22, 0x33, 0x44];
        let ping = [0x89, 0x82, 0x11, 0x22, 0x33, 0x44, b'h' ^ 0x11, b'i' ^ 0x22];
        assert_eq!(client_frame(&ping), ClientFrame::Whole { opcode: 0x9, size: 8, start: 6, len: 2, mask });
        for cut in 0..ping.len() {
            assert_eq!(client_frame(&ping[..cut]), ClientFrame::Partial, "{cut} bytes of a ping");
        }
        let mut payload = [0u8; 125];
        let wrote = unmask(&ping[6..], mask, &mut payload);
        assert_eq!(&payload[..wrote], b"hi");
        // A client's frame is masked; a control frame is at most 125 bytes; a frame at most
        // MOST_CLIENT_FRAME.
        assert_eq!(client_frame(&[0x81, 0x02, b'h', b'i']), ClientFrame::Refused);
        assert_eq!(client_frame(&[0x89, 0x80 | 126, 0x00, 126]), ClientFrame::Refused);
        assert_eq!(client_frame(&[0x82, 0x80 | 127, 0, 0, 0, 0, 0, 0x10, 0, 0]), ClientFrame::Refused);
        // Each length form of a server's frame.
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            for (len, header) in [(0usize, 2usize), (125, 2), (126, 4), (65535, 4), (65536, 10)] {
                let mut out = guard(CapVec::new(), alloc);
                let payload = guard(CapVec::from_elem(7u8, len), alloc);
                assert!(push_ws_frame(&mut out.get_mut().0, 0, 0x82, payload.as_slice()));
                assert_eq!(out.as_slice().len(), header + len, "a frame of {len} bytes");
            }
        }
    }

    #[test]
    fn viewer_bounds_the_open_file_and_rejects_nonregular_input() {
        let alloc = blaze_own::testing::heap().alloc();
        let dir = env::temp_dir();
        assert!(matches!(read_bounded(&dir, 10, alloc), Err(error) if error.kind() == io::ErrorKind::InvalidInput));
        let path = dir.join(format!("blaze-viewer-source-{}.rs", process::id()));
        fs::write(&path, b"abcd").expect("write source");
        assert_eq!(read_bounded(&path, 4, alloc).expect("source at limit").as_slice(), b"abcd");
        assert!(matches!(read_bounded(&path, 3, alloc), Err(error) if error.kind() == io::ErrorKind::FileTooLarge));
        fs::remove_file(path).expect("remove source");
    }

    #[test]
    fn a_close_already_buffered_with_the_upgrade_needs_no_second_wake() {
        let alloc = blaze_own::testing::heap().alloc();
        let listener = TcpListener::bind("127.0.0.1:0").expect("bind");
        let _peer = TcpStream::connect(listener.local_addr().expect("address")).expect("connect");
        let (stream, _) = listener.accept().expect("accept");
        let mut pump: Pump<'_, Mapped> = Pump::new(pump::Config::new(DEFAULT_IDLE_EXPIRY), Duration::ZERO, alloc);
        let request = b"GET /ws HTTP/1.1\r\nUpgrade: websocket\r\nSec-WebSocket-Key: dGhlIHNhbXBsZSBub25jZQ==\r\n\r\n\x88\x80abcd";
        let mut conn = Conn {
            id: ConnId(1),
            stream,
            phase: Phase::Reading,
            inbox: guard(with alloc = alloc { CapVec::from_slice(request) }, alloc),
            outbox: guard(CapVec::new(), alloc),
            sent: 0,
            deadline: None,
            gone: false,
        };
        answer(&mut conn, &mut pump, alloc, Duration::ZERO);
        assert_eq!(pump.viewers(), 0);
        assert_eq!(conn.phase, Phase::Closing { shut: false });
        assert!(conn.outbox.as_slice().ends_with(&[0x88, 0]));
    }

    #[test]
    fn control_frames_count_their_headers_against_the_queue_limit() {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            let mut out = guard(CapVec::from_elem(0u8, MOST_QUEUED - 3), alloc);
            assert!(!push_ws_frame(&mut out.get_mut().0, 0, 0x8a, b"hi"));
            assert_eq!(out.as_slice().len(), MOST_QUEUED - 3);
            assert!(push_ws_frame(&mut out.get_mut().0, 1, 0x8a, b"hi"));
            assert!(!push_ws_frame(&mut out.get_mut().0, 1, 0x88, &[]));
        }
    }

    #[test]
    fn viewer_refuses_to_start_without_the_collection_lock() {
        let dir = env::temp_dir().join(format!("blaze-viewer-lock-test-{}", process::id()));
        let lock = dir.join(blaze_launch::telemetry::VIEWER_LOCK_LEAF);
        fs::create_dir_all(&lock).expect("a directory cannot be opened read-write as the lock file");
        let config = ViewerConfig { runs_dir: dir.clone(), port: 0, idle_expiry: DEFAULT_IDLE_EXPIRY };
        let result = start_in(config, blaze_own::testing::heap().shared(), Monotonic::new());
        assert!(matches!(result, Err(ViewerError::RunsDir { path, .. }) if path == lock));
        fs::remove_dir(lock).expect("remove lock directory");
        fs::remove_dir(dir).expect("remove runs directory");
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn directory_notifications_coalesce_and_leave_the_next_batch_pollable() {
        let dir = env::temp_dir().join(format!("blaze-viewer-watch-test-{}", process::id()));
        fs::create_dir(&dir).expect("create runs directory");
        let alloc = blaze_own::testing::heap().alloc();
        let mut watch = watch_runs_dir(&dir, alloc).expect("watch runs directory");
        for i in 0..150 {
            fs::write(dir.join(i.to_string()), b"").expect("create entry");
        }
        with alloc = alloc {
            let mut fds = guard(CapVec::new(), alloc);
            let mut seen = guard(CapVec::new(), alloc);
            watch.poll_fds(&mut fds.get_mut().0);
            for _ in 0..2 {
                assert_eq!(blaze_sys::posix::io::poll(fds.as_mut_slice(), Some(blaze_sys::Timespec::ZERO)), Ok(1));
                watch.take(fds.as_slice(), &mut seen.get_mut().0).expect("read notifications");
                assert_eq!(seen.as_slice(), &[Seen::DirChanged]);
                seen.get_mut().0.clear();
            }
        }
        drop(watch);
        fs::remove_dir_all(dir).expect("remove runs directory");
    }

    #[test]
    fn viewer_tracks_active_viewers_streams_live_ring_events_and_expires_idle() {
        let dir = env::temp_dir().join(format!("blaze-viewer-test-{}", process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).expect("create runs dir");

        let config = ViewerConfig { runs_dir: dir.to_path_buf(), port: 0, idle_expiry: Duration::from_secs(30) };
        let mut handle = start_in(config, blaze_own::testing::heap().shared(), Monotonic::new()).expect("start viewer");
        let port = handle.addr().port();

        // 1. Before any tab connects: active_viewers == 0 -> `blaze run --open` would open browser.
        assert_eq!(probe_active_viewers(port), Some(0));

        // 2. Connect a real RFC 6455 WebSocket client.
        let mut ws = TcpStream::connect(handle.addr()).expect("connect ws");
        ws.set_read_timeout(Some(Duration::from_secs(3))).expect("timeout");
        ws.write_all(
            b"GET /ws HTTP/1.1\r\nHost: 127.0.0.1\r\nUpgrade: websocket\r\nConnection: Upgrade\r\nSec-WebSocket-Key: dGhlIHNhbXBsZSBub25jZQ==\r\nSec-WebSocket-Version: 13\r\nOrigin: https://ix.dev\r\n\r\n",
        )
        .expect("send upgrade");

        let mut head = [0u8; 512];
        let mut n = 0;
        let hdr_end = loop {
            let got = ws.read(&mut head[n..]).expect("read handshake");
            assert_ne!(got, 0, "incomplete http response header");
            n += got;
            if let Some(end) = find_header_end(&head[..n]) {
                break end;
            }
        };
        let text = core::str::from_utf8(&head[..hdr_end]).expect("utf8 handshake");
        assert!(text.starts_with("HTTP/1.1 101 Switching Protocols"), "unexpected response: {text}");
        assert!(text.contains("Sec-WebSocket-Accept: s3pPLMBiTxaQ9kYGzzhZRbK+xOo="), "bad accept: {text}");

        // 3. While the tab is connected: active_viewers == 1 -> blaze run skips opening duplicate tab!
        assert_eq!(probe_active_viewers(port), Some(1));

        // 4. Create a shared-memory telemetry ring + build snapshot in `runs_dir` and push live Span + Alloc events.
        let telem_path = dir.join("run-live-test.telem");
        let meta_path = dir.join("run-live-test.meta");
        let build_path = dir.join("run-live-test.build.json");
        fs::write(&meta_path, format!("pid={}\npackage=demo-app\nstarted_ms=12345\n", process::id())).expect("write meta");
        fs::write(
            &build_path,
            r#"{"id":"run-live-test","package":"demo-app","command":"blaze run","status":"running","exit_code":null,"errors":0,"warnings":1,"reached":40,"found":36,"made":4,"placed":36,"resolved":4,"frontend_built":"no","recompile_reason":"Certificate changed","phases":[]}"#,
        )
        .expect("write build json");
        // Publish the ring only once both events are present. Otherwise a tick
        // between pushes can legitimately split this test's expected batch.
        let staged = dir.join("run-live-test.pending");
        let telem_cpath = CString::new(staged.as_os_str().as_encoded_bytes()).expect("cpath");
        let ring = MappedRing::create(&telem_cpath, 64).expect("create ring");
        assert!(ring.ring().try_push(Event::span_enter(
            1,
            blaze_launch::Slot(7),
            1000,
            0x4444,
            blaze_launch::telemetry::SpanId(99),
            blaze_launch::telemetry::SpanId(0),
        )));
        assert!(ring.ring().try_push(Event::alloc(
            1,
            AllocOp::Malloc,
            1050,
            0xdeadbeef,
            512,
            [0x1000, 0x2000, 0x3000],
        )));

        fs::rename(&staged, &telem_path).expect("publish ring");

        // 5. Read WebSocket frames until we see both the live build snapshot and the packed
        //    binary event batch frame (`0x82`, magic `'B'`, version `1`, 2 x 64B Events). Each
        //    read waits at most the stream's 3 s timeout, and at most 256 are made.
        let stream_alloc = blaze_own::testing::heap().alloc();
        with alloc = stream_alloc {
            let mut raw_stream = guard(CapVec::new(), stream_alloc);
            let mut buf = [0u8; 4096];
            let mut saw_binary_events = false;
            let mut saw_builds = false;
            for _ in 0..256 {
                if saw_binary_events && saw_builds {
                    break;
                }
                let k = match ws.read(&mut buf) {
                    Ok(0) | Err(_) => break,
                    Ok(k) => k,
                };
                raw_stream.get_mut().0.extend_from_slice(&buf[..k]);
                if !saw_builds && raw_stream.as_slice().windows(19).any(|w| w == br#"Certificate changed"#) {
                    saw_builds = true;
                }
                // Locate binary batch header: [b'B', 1, 13, 0, b"run-live-test"...]
                if saw_binary_events {
                    continue;
                }
                if let Some(pos) = raw_stream.as_slice().windows(17).position(|w| {
                    w[0] == pump::BIN_EVENT_MAGIC && w[1] == pump::BIN_EVENT_VERSION && &w[4..17] == b"run-live-test"
                }) {
                    let hdr_len = (4 + 13 + 7) & !7; // 24 bytes
                    if raw_stream.as_slice().len() >= pos + hdr_len + 128 {
                        let ev_bytes = &raw_stream.as_slice()[pos + hdr_len..pos + hdr_len + 128];
                        assert_eq!(EventKind::from_raw(ev_bytes[0]), Some(EventKind::SpanEnter), "first binary event must be SpanEnter");
                        assert_eq!(EventKind::from_raw(ev_bytes[64]), Some(EventKind::Alloc), "second binary event must be Alloc");
                        let alloc_size = u64::from_le_bytes(ev_bytes[64 + 32..64 + 40].try_into().expect("8 bytes"));
                        assert_eq!(alloc_size, 512, "binary Alloc event size must match 512");
                        saw_binary_events = true;
                    }
                }
            }
            assert!(saw_binary_events, "did not receive packed binary event batch in ws stream");
            assert!(saw_builds, "did not receive live build.json snapshot in ws stream");
        }

        // 6. Close client -> active_viewers drops back to 0. Each probe is one round trip
        //    through the viewer's loop, which takes the close before or with it.
        drop(ws);
        let mut active = probe_active_viewers(port);
        for _ in 0..64 {
            if active == Some(0) {
                break;
            }
            active = probe_active_viewers(port);
        }
        assert_eq!(active, Some(0));
        assert_eq!(handle.active_viewers(), 0);

        handle.stop().expect("the viewer stops on its handle's word");
        let _ = fs::remove_dir_all(&dir);
    }
}
