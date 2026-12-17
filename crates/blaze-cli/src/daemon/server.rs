//! Single-owner resident driver. A lifetime lock serializes stale recovery,
//! bind and unlink. Never remove the lock file (waiters share its inode).

use core::fmt;
use std::fs::{self, File, OpenOptions, TryLockError};
use std::io::{self, IsTerminal, Read, Write};
use std::os::fd::{AsRawFd, OwnedFd};
use std::os::unix::fs::{FileTypeExt, MetadataExt, OpenOptionsExt, PermissionsExt};
use std::os::unix::net::{UnixListener, UnixStream};
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

use blaze_sys::posix::io::{OpenFlags, PollEvents, PollFd, poll};
use blaze_sys::{Errno, Fd, Timespec};
use bstd::cx::{CancelSource, CancelToken};
use bstd::out::{Out, OutSink, Stream};
use bstd::term::{Size, Tty};

use super::protocol::{ClientMsg, DaemonStatus, Frame, OutputStream, ProtocolError, ServerMsg, bytes as wire_bytes, handshake, text};
use super::watch::{Coverage, DirtyWatchSet, OsWatcher};
use super::{
    Endpoint, REFUSED, Request, Route, Target, client, invalid, owned, receive, route, secure_socket, send, verify_dir, verify_peer,
};

const TIMEOUT: Duration = Duration::from_millis(500);

/// Only a failure before entering the command authorizes replay.
#[derive(Debug)]
pub(super) struct Refused;

impl fmt::Display for Refused {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(REFUSED)
    }
}

impl core::error::Error for Refused {}

struct Bound<'a> {
    path: &'a Path,
    identity: (u64, u64),
    listener: UnixListener,
    lock: File,
    released: bool,
}

pub(super) fn identity(meta: &fs::Metadata) -> (u64, u64) {
    (meta.dev(), meta.ino())
}

impl<'a> Bound<'a> {
    fn bind(endpoint: &'a Endpoint) -> io::Result<Self> {
        let path = &endpoint.socket;
        verify_dir(path.parent().ok_or_else(|| io::Error::other("missing socket directory"))?)?;
        let lock_path = path.with_extension("lock");
        let flags = OpenFlags::NO_FOLLOW.with(OpenFlags::NONBLOCK);
        let lock = OpenOptions::new().read(true).write(true).create(true).truncate(false)
            .custom_flags(i32::try_from(flags.bits()).map_err(io::Error::other)?)
            .mode(0o600).open(&lock_path)?;
        let meta = lock.metadata()?;
        owned(&meta)?;
        if !meta.is_file() || meta.nlink() != 1 {
            return Err(io::Error::other("expected a private blazed lock file"));
        }
        lock.try_lock().map_err(|e| match e {
            TryLockError::WouldBlock => io::ErrorKind::AddrInUse.into(),
            TryLockError::Error(error) => error,
        })?;
        if identity(&meta) != identity(&lock_path.symlink_metadata()?) {
            return Err(io::ErrorKind::AddrInUse.into());
        }
        secure_socket(path)?;
        if path.try_exists()? {
            let before = path.symlink_metadata()?;
            owned(&before)?;
            if !before.file_type().is_socket() {
                return Err(io::Error::other("refusing to replace a non-socket"));
            }
            if !client::stale(endpoint)? || identity(&before) != identity(&path.symlink_metadata()?) {
                return Err(io::ErrorKind::AddrInUse.into());
            }
            fs::remove_file(path)?;
        }
        let listener = UnixListener::bind(path)?;
        let bound = Self { path, identity: identity(&path.symlink_metadata()?), listener, lock, released: false };
        fs::set_permissions(path, fs::Permissions::from_mode(0o600))?;
        bound.listener.set_nonblocking(true)?;
        Ok(bound)
    }
}

impl Bound<'_> {
    fn unlink(&mut self) -> io::Result<()> {
        if self.released {
            return Ok(());
        }
        self.released = true;
        if identity(&self.lock.metadata()?) != identity(&self.path.with_extension("lock").symlink_metadata()?) {
            return Err(io::Error::other("blazed lock was replaced"));
        }
        match self.path.symlink_metadata() {
            Ok(meta) if identity(&meta) == self.identity && meta.file_type().is_socket() => fs::remove_file(self.path),
            Ok(_) => Ok(()),
            Err(e) if e.kind() == io::ErrorKind::NotFound => Ok(()),
            Err(e) => Err(e),
        }
    }
}

#[derive(Clone, Copy)]
pub(super) struct DiagnosticFailed;

impl bstd::error::Why for DiagnosticFailed {
    fn id(self) -> &'static str {
        "blazed: stderr closed while reporting a transport failure, preserve the command status"
    }
}

impl Drop for Bound<'_> {
    fn drop(&mut self) {
        if let Err(e) = self.unlink() {
            // Last-resort diagnostic on unwind, when returning an error is impossible.
            if let Err(log) = writeln!(io::stderr().lock(), "blazed: unlink {}: {e}", self.path.display()) {
                bstd::error::ignored(log, DiagnosticFailed);
            }
        }
    }
}

/// A pinned store directory and disposable watch coverage. The command owns
/// its CAS snapshot and GC lease. Neither borrowed UnitGraph views nor
/// unchecked filesystem answers may escape that lifetime.
struct DaemonWarmState {
    store: File,
    coverage: Arc<Mutex<Coverage>>,
    started: Instant,
    requests: u64,
    idle: Duration,
    command_error: Option<io::Error>,
}

impl DaemonWarmState {
    fn new(os: &'static bstd::entry::Os, endpoint: &Endpoint, idle: Duration) -> io::Result<Self> {
        let flags = OpenFlags::DIRECTORY.with(OpenFlags::NO_FOLLOW);
        let store = OpenOptions::new().read(true)
            .custom_flags(i32::try_from(flags.bits()).map_err(io::Error::other)?)
            .open(&endpoint.store)?;
        Ok(Self {
            store,
            coverage: Arc::new(Mutex::new(Coverage { dirty: DirtyWatchSet::default(), watcher: OsWatcher::new(os) })),
            started: Instant::now(), requests: 0, idle, command_error: None,
        })
    }

    fn prepare(&self, endpoint: &Endpoint, cwd: &Path, argv: &[String]) -> io::Result<(PathBuf, Route)> {
        let words = argv.get(1..).ok_or_else(|| io::Error::other(Refused))?;
        let selected = route(words)?.ok_or_else(|| io::Error::other(Refused))?;
        if argv.iter().any(|arg| arg.contains('\0')) || !cwd.is_absolute()
            || identity(&self.store.metadata()?) != identity(&endpoint.store.symlink_metadata()?)
        {
            return Err(io::Error::other(Refused));
        }
        let cwd = cwd.canonicalize()?;
        if !cwd.metadata()?.is_dir() {
            return Err(io::Error::other(Refused));
        }
        Ok((cwd, selected))
    }

    fn status(&self, endpoint: &Endpoint) -> io::Result<DaemonStatus> {
        // Status reports the last known counters. Journal waits belong to
        // command entry and can exceed the client's control-frame deadline.
        let coverage = self.coverage.lock().map_err(|_| io::Error::other("blazed watch poisoned"))?;
        let (watched_roots, dirty_paths, full_rescan_roots) = coverage.dirty.counts();
        let millis = |d: Duration| u64::try_from(d.as_millis()).unwrap_or(u64::MAX);
        Ok(DaemonStatus {
            pid: std::process::id(),
            build_id: text(&endpoint.build_id)?,
            store_id: text(&endpoint.store_id)?,
            uptime_ms: millis(self.started.elapsed()),
            requests_served: self.requests,
            watched_roots, dirty_paths, full_rescan_roots,
            idle_timeout_ms: millis(self.idle),
        })
    }
}

// The two bstd sinks may be used on different compiler threads. Serialize a
// whole frame, including partial writes, and latch failure for both sinks.
#[derive(Clone)]
pub(super) struct Output {
    socket: Arc<Mutex<Option<UnixStream>>>,
    cancel: CancelSource,
}

impl Output {
    pub(super) fn token(&self) -> CancelToken {
        self.cancel.token()
    }

    // After the rights marker stdin travels on its own descriptor. EOF
    // (including an explicit half-close) cancels, and any further payload
    // is a protocol violation. Never contend for the writer's frame lock.
    fn probe(&self, mut peer: &UnixStream) -> io::Result<bool> {
        if self.cancel.is_cancelled() {
            self.cancel.cancel();
            return Ok(true);
        }
        let result = match peer.read(&mut [0]) {
            Ok(0) => Ok(true),
            Ok(_) => Err(invalid(ProtocolError::UnexpectedMessage)),
            Err(e) if matches!(e.kind(), io::ErrorKind::WouldBlock | io::ErrorKind::Interrupted) => return Ok(false),
            Err(e) => Err(e),
        };
        self.cancel.cancel();
        result
    }

    pub(super) fn during(
        socket: &UnixStream,
        process: bstd::procs::CancelToken,
        run: impl FnOnce(&Output) -> io::Result<ServerMsg>,
    ) -> io::Result<()> {
        use std::sync::atomic::{AtomicBool, Ordering};
        socket.set_nonblocking(true)?;
        let output = Self {
            socket: Arc::new(Mutex::new(Some(socket.try_clone()?))),
            cancel: CancelSource::new(),
        };
        if process.is_cancelled() || output.probe(socket)? {
            return Err(io::ErrorKind::ConnectionAborted.into());
        }
        let running = AtomicBool::new(true);
        super::monitored(|| {
            if process.is_cancelled() {
                output.cancel.cancel();
                return Ok(true);
            }
            let result = output.probe(socket);
            if output.cancel.is_cancelled() && running.load(Ordering::Acquire)
                && process != bstd::procs::CancelToken::NONE
            {
                // Some compiler loops observe only CommandInterrupt. The serial
                // daemon retires this generation after cancellation. Relay TERM
                // through its installed handler for foreground guests as well.
                process.cancel(bstd::procs::By::Terminate);
                use blaze_sys::posix::signal;
                signal::raise_signal(signal::SIGTERM).map_err(io::Error::other)?;
            }
            result
        }, || {
            let reply = run(&output);
            running.store(false, Ordering::Release);
            // Seal both sinks before the last frame. A failed chunk leaves
            // no socket here, so a partial frame can never acquire a suffix.
            let mut writer = output.socket.lock().map_err(|_| io::Error::other("blazed output poisoned"))?
                .take().ok_or(io::ErrorKind::BrokenPipe)?;
            output.send_frame(&mut writer, &Frame::Server(reply?), None)
        })
    }

    fn send_frame(&self, socket: &mut UnixStream, frame: &Frame, cx: Option<&bstd::Cx>) -> io::Result<()> {
        let bytes = super::encode_frame(frame).map_err(invalid)?;
        let mut left = bytes.as_slice();
        let mut ready = [PollFd::new(Fd::new(socket.as_raw_fd()), PollEvents::OUT)];
        while !left.is_empty() {
            if self.cancel.is_cancelled() || cx.map_or(false, |cx| cx.cancelled()) {
                return Err(io::ErrorKind::ConnectionAborted.into());
            }
            match socket.write(left) {
                Ok(0) => return Err(io::ErrorKind::WriteZero.into()),
                Ok(n) => left = left.get(n..).ok_or(io::ErrorKind::InvalidData)?,
                Err(e) if e.kind() == io::ErrorKind::Interrupted => {}
                Err(e) if e.kind() == io::ErrorKind::WouldBlock => {
                    // Wake periodically for cancellation even if a half-closed
                    // peer is still holding its read end open without draining.
                    match poll(&mut ready, Some(Timespec::from_duration(Duration::from_millis(20)))) {
                        Ok(_) | Err(Errno::Intr) => {}
                        Err(e) => return Err(io::Error::other(e)),
                    }
                }
                Err(e) => return Err(e),
            }
        }
        Ok(())
    }

    pub(super) fn write(&self, stream: OutputStream, bytes: &[u8], cx: Option<&bstd::Cx>) -> io::Result<()> {
        let mut guard = self.socket.lock().map_err(|_| io::Error::other("blazed output poisoned"))?;
        let socket = guard.as_mut().ok_or(io::ErrorKind::BrokenPipe)?;
        for chunk in bytes.chunks(32 * 1024) {
            let sent = wire_bytes(chunk).and_then(|data| {
                let frame = Frame::Server(ServerMsg::StreamChunk { stream, data });
                self.send_frame(socket, &frame, cx)
            });
            if let Err(e) = sent {
                self.cancel.cancel();
                *guard = None;
                return Err(e);
            }
        }
        Ok(())
    }

    pub(super) fn sinks(&self, request: &Request, heap: bstd::mem::Heap) -> (Out, Out) {
        let tty = if request.color {
            Tty::Terminal(request.tty_cols.map(|cols| Size { cols, rows: 24 }))
        } else {
            Tty::NotTerminal
        };
        let sink = |stream, channel, terminal| {
            let mode = if terminal { tty } else { Tty::NotTerminal };
            Out::with_sink_in(stream, mode, Sink(self.clone(), channel), heap.shared())
        };
        (
            sink(Stream::Out, OutputStream::Stdout, io::stdout().is_terminal()),
            sink(Stream::Err, OutputStream::Stderr, io::stderr().is_terminal()),
        )
    }
}

struct Sink(Output, OutputStream);

impl OutSink for Sink {
    fn write_chunk(&self, cx: &bstd::Cx, bytes: &[u8]) -> Result<(), &'static str> {
        self.0.write(self.1, bytes, Some(cx)).map_err(|_| "blazed client output failed")
    }
}

fn request(socket: &mut UnixStream) -> io::Result<ClientMsg> {
    match receive(socket, TIMEOUT)? {
        Frame::Client(msg) => Ok(msg),
        Frame::Server(_) => Err(invalid(ProtocolError::UnexpectedMessage)),
    }
}

fn handle(
    cancel: bstd::procs::CancelToken,
    socket: &mut UnixStream,
    endpoint: &Endpoint,
    state: &mut DaemonWarmState,
    run: &mut impl FnMut(Request, &Output, [OwnedFd; 3]) -> io::Result<i32>,
) -> io::Result<bool> {
    verify_peer(socket)?;
    let reply = handshake(&request(socket)?, &endpoint.build_id, &endpoint.store_id, std::process::id()).map_err(invalid)?;
    let accepted = matches!(reply, ServerMsg::HelloAck { .. });
    send(socket, &Frame::Server(reply))?;
    let msg = request(socket)?;
    // A client can retire an incompatible instance. A rejection
    // never grants permission to run a command or inspect its state.
    if !accepted && !matches!(msg, ClientMsg::Shutdown) {
        return Err(invalid(ProtocolError::HandshakeMismatch));
    }
    let reply = match msg {
        ClientMsg::Shutdown => return Ok(true),
        ClientMsg::Status => ServerMsg::StatusReply(state.status(endpoint)?),
        ClientMsg::RunRequest { cwd, argv, env_subset, tty_cols, color } => {
            // Drain the commit marker even on refusal. Closing with unread
            // rights can reset the stream before the client sees REFUSED.
            socket.set_read_timeout(Some(TIMEOUT))?;
            let descriptors = super::protocol::receive_stdio(socket)?;
            Output::during(socket, cancel, |output| {
                let argv: Vec<String> = argv.into_iter().map(|arg| arg.as_str().to_owned()).collect();
                let result = state.prepare(endpoint, Path::new(cwd.as_str()), &argv)
                    .map_err(|_| io::Error::other(Refused))
                    .and_then(|(cwd, selected)| {
                        let coverage = match &selected.target {
                            Target::Workspace => Some(state.coverage.clone()),
                            Target::Remote => None,
                        };
                        let env_subset = env_subset.into_iter()
                            .map(|(k, v)| (k.as_str().to_owned(), v.as_str().to_owned()))
                            .collect();
                        let request = Request { route: selected, cwd, argv, env_subset, tty_cols, color, coverage };
                        run(request, output, descriptors)
                    });
                Ok(match result {
                    Ok(code) => {
                        state.requests = state.requests.saturating_add(1);
                        ServerMsg::Exit { code }
                    }
                    Err(e) if e.get_ref().map_or(false, |source| source.is::<Refused>()) =>
                        ServerMsg::Error { message: text(REFUSED)? },
                    Err(e) => {
                        // A failed command may have left process-wide cwd or stdio attached.
                        // Retire this generation even if sending the reply also fails.
                        let message = format!("blazed command failed: {e}");
                        state.command_error = Some(e);
                        ServerMsg::Error { message: text(&message)? }
                    }
                })
            })?;
            return Ok(false);
        }
        ClientMsg::Hello { .. } | ClientMsg::StdinChunk { .. } | ClientMsg::StdinEof =>
            return Err(invalid(ProtocolError::UnexpectedMessage)),
    };
    send(socket, &Frame::Server(reply))?;
    Ok(false)
}

pub(super) fn serve(
    os: &'static bstd::entry::Os,
    cancel: bstd::procs::CancelToken,
    endpoint: &Endpoint,
    idle: Duration,
    mut run: impl FnMut(Request, &Output, [OwnedFd; 3]) -> io::Result<i32>,
) -> io::Result<()> {
    let mut state = DaemonWarmState::new(os, endpoint, idle)?;
    let mut bound = Bound::bind(endpoint)?;
    let mut last = Instant::now();
    while !cancel.is_cancelled() && last.elapsed() < idle {
        match bound.listener.accept() {
            Ok((mut socket, _)) => {
                socket.set_nonblocking(false)?;
                // No mutable state crosses an unwind: discard the whole
                // resident generation and let Bound release the endpoint.
                let handled = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                    handle(cancel, &mut socket, endpoint, &mut state, &mut run)
                })).map_err(|_| io::Error::other("blazed request panicked, discarding warm state"))?;
                if let Some(error) = state.command_error.take() {
                    return Err(error);
                }
                match handled {
                    Ok(true) => {
                        // An acknowledged stop permits immediate restart.
                        bound.unlink()?;
                        drop(bound);
                        return send(&mut socket, &Frame::Server(ServerMsg::ShutdownAck));
                    }
                    Ok(false) => last = Instant::now(),
                    Err(e) => {
                        // Transport errors can leave a partial frame. Close
                        // the connection without sending a second response.
                        writeln!(io::stderr().lock(), "blazed: connection failed: {e}")?;
                    }
                }
            }
            Err(e) if e.kind() == io::ErrorKind::WouldBlock => {
                std::thread::sleep(Duration::from_millis(10).min(idle.saturating_sub(last.elapsed())));
            }
            Err(e) if e.kind() == io::ErrorKind::Interrupted => continue,
            Err(e) => return Err(e),
        }
    }
    bound.unlink()
}
