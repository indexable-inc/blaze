//! The kernel's socket, `$HARNESS_HOME/browser/host.sock` (0600): harness frames carrying deterministic-CBOR
//! [`KernelUp`] / [`KernelDown`]. One accept thread; per connection a reader thread (blocking reads: the hello, then
//! every message, posted to the UI thread) and a writer thread (draining a channel the UI thread fills, so nothing on
//! the UI thread ever blocks on a socket). The UI thread owns every view and answers there (host.rs).
//!
//! A thin driver: framing is harness-proto's sans-IO `frame::split` over a buffer this file fills, decoding its
//! `cbor::decode`. The socket, the threads and the channel are std's: bstd has no Unix socket and no detached thread
//! (the gaps in the report).
use core::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::io::{Read, Write};
use std::os::unix::ffi::OsStrExt;
use std::os::unix::fs::{FileTypeExt, PermissionsExt};
use std::os::unix::net::{UnixListener, UnixStream};
use std::sync::mpsc::{Sender, channel};

use blaze_own::{AllocFailure, Arc, Vec as OwnVec};
use blaze_text::{Put, PutDisplay, Show, Writes};
use harness_proto::browser::{KernelDown, KernelUp, SOCK};
use harness_proto::frame::FrameError;
use harness_proto::{SCHEMA, cbor, frame};

use crate::cdp_ids::ClientId;
use crate::extensions::Lossy;
use crate::host::{Al, Cmd, Poster, Text};

/// The bytes one read asks the socket for.
const READ_CHUNK: usize = 64 << 10;

/// Preserve the request number or restored DevTools id when a reply exceeds the wire limit.
pub fn frame(msg: &KernelDown<Al>, id: Option<ClientId>, alloc: Al) -> Result<frame::Bytes<Al>, FrameError> {
    // Avoid cloning a DevTools payload already too large even without its CBOR envelope.
    let cdp_len = if let KernelDown::Cdp { message, .. } = msg { message.len() } else { 0 };
    let error = if cdp_len > frame::MAX_FRAME {
        blaze_text::text_in(alloc, |out| out.str("DevTools response refused: ").show(&FrameError::TooLong { len: cdp_len }))
    } else {
        let payload = cbor::encode(msg, alloc);
        match frame::frame(frame::T_CBOR, payload.as_slice(), alloc) {
            Ok(bytes) => return Ok(bytes),
            Err(error @ FrameError::Allocation(_)) => return Err(error),
            Err(error) => blaze_text::text_in(alloc, |out| out.str("browser response refused: ").show(&error)),
        }
    };
    // Only bounded numeric fields and the diagnostic above reach the replacement frame.
    let refusal = match msg {
        KernelDown::Opened { req, .. } | KernelDown::Views { req, .. } | KernelDown::Extensions { req, .. }
        | KernelDown::Location { req, .. } | KernelDown::Places { req, .. } | KernelDown::Done { req } => KernelDown::Error { req: Some(*req), error },
        KernelDown::Error { req, .. } => KernelDown::Error { req: *req, error },
        KernelDown::Closed { view, .. } => KernelDown::Closed { view: *view, why: error },
        KernelDown::Cdp { view, .. } => match id {
            Some(id) => KernelDown::Cdp { view: *view, message: crate::host::cdp_error(id, error.as_str(), alloc) },
            None => KernelDown::Error { req: None, error },
        },
        KernelDown::Hello { .. } => KernelDown::Error { req: None, error },
    };
    frame::frame(frame::T_CBOR, cbor::encode(&refusal, alloc).as_slice(), alloc)
}

/// What the socket refused, naming the path or connection.
pub enum KernelError {
    AtCapacity { conn: u64, active: usize },
    Live { path: std::path::PathBuf },
    Lock { path: std::path::PathBuf, error: std::io::Error },
    Probe { path: std::path::PathBuf, error: std::io::Error },
    RemoveStale { path: std::path::PathBuf, error: std::io::Error },
    Bind { path: std::path::PathBuf, error: std::io::Error },
    Chmod { path: std::path::PathBuf, error: std::io::Error },
    Spawn { what: &'static str, conn: u64, error: std::io::Error },
    Clone { conn: u64, error: std::io::Error },
    Read { conn: u64, error: std::io::Error },
    MidFrame { conn: u64, have: usize },
    Frame { conn: u64, error: FrameError },
    Type { conn: u64, t: u8 },
    Decode { conn: u64, error: cbor::Error<Al> },
}

fn path_text<'a, P: Put + ?Sized>(out: &'a mut P, path: &std::path::Path) -> &'a mut P {
    out.show(&Lossy(path.as_os_str().as_bytes()))
}

impl Show for KernelError {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match self {
            Self::Lock { path, error } => path_text(out.str("locking the kernel socket "), path).str(": ").put_display(error),
            Self::Live { path } => path_text(out.str("another harness browser host answers at "), path).str(" (one host per HARNESS_HOME)"),
            Self::Probe { path, error } => path_text(out.str("probing the kernel socket "), path).str(": ").put_display(error),
            Self::RemoveStale { path, error } => path_text(out.str("removing the stale socket "), path).str(": ").put_display(error),
            Self::Bind { path, error } => path_text(out.str("binding the kernel socket "), path).str(": ").put_display(error),
            Self::Chmod { path, error } => path_text(out.str("chmod 0600 "), path).str(": ").put_display(error),
            Self::AtCapacity { conn, active } => out.str("refusing connection ").int(*conn).str(": already serving ").int(*active).str(" connections"),
            Self::Spawn { what, conn, error } => out.str("connection ").int(*conn).str(": spawning ").str(what).str(": ").put_display(error),
            Self::Clone { conn, error } => out.str("connection ").int(*conn).str(": cloning the socket for its writer: ").put_display(error),
            Self::Read { conn, error } => out.str("reading connection ").int(*conn).str(": ").put_display(error),
            Self::MidFrame { conn, have } => out.str("connection ").int(*conn).str(" closed in the middle of a frame (").int(*have).str(" bytes of it)"),
            Self::Frame { conn, error } => out.str("reading connection ").int(*conn).str(": ").show(error),
            Self::Type { conn, t } => out
                .str("connection ")
                .int(*conn)
                .str(" sent a frame of type ")
                .int(*t)
                .str("; the browser socket takes only CBOR frames (type ")
                .int(frame::T_CBOR)
                .str(")"),
            Self::Decode { conn, error } => out.str("connection ").int(*conn).str(" sent a message that is no KernelUp: ").show(error),
        };
    }
}

/// Keep the same lock inode across restarts. Unlink the socket before releasing the lock.
pub struct SocketGuard {
    path: std::path::PathBuf,
    _lock: std::fs::File,
}

impl Drop for SocketGuard {
    fn drop(&mut self) {
        if let Err(error) = std::fs::remove_file(&self.path) {
            if error.kind() != std::io::ErrorKind::NotFound {
                eprintln!("harness-browser: removing {}: {error}", self.path.display());
            }
        }
    }
}

/// Bind `dir/host.sock`. Only a socket that refuses connections is a stale candidate.
///
/// # Errors
/// Another host answers there, or the socket cannot be made or set to 0600, naming the path.
pub fn bind(dir: &[u8]) -> Result<(UnixListener, SocketGuard), KernelError> {
    let path = std::path::Path::new(std::ffi::OsStr::from_bytes(dir)).join(SOCK);
    let lock = std::fs::OpenOptions::new().create(true).truncate(false).write(true)
        .open(path.with_extension("sock.lock"))
        .map_err(|error| KernelError::Lock { path: path.clone(), error })?;
    match lock.try_lock() {
        Ok(()) => {}
        Err(std::fs::TryLockError::WouldBlock) => return Err(KernelError::Live { path }),
        Err(std::fs::TryLockError::Error(error)) => return Err(KernelError::Lock { path, error }),
    }
    match std::fs::symlink_metadata(&path) {
        Ok(meta) if meta.file_type().is_socket() => match UnixStream::connect(&path) {
            Ok(_) => return Err(KernelError::Live { path }),
            Err(error) if error.kind() == std::io::ErrorKind::ConnectionRefused => {
                if let Err(error) = std::fs::remove_file(&path) {
                    return Err(KernelError::RemoveStale { path, error });
                }
            }
            Err(error) => return Err(KernelError::Probe { path, error }),
        },
        Ok(_) => return Err(KernelError::Bind { path, error: std::io::ErrorKind::AlreadyExists.into() }),
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => {}
        Err(error) => return Err(KernelError::Probe { path, error }),
    }
    let l = match UnixListener::bind(&path) {
        Ok(l) => l,
        Err(error) => return Err(KernelError::Bind { path, error }),
    };
    let guard = SocketGuard { path, _lock: lock };
    if let Err(error) = std::fs::set_permissions(&guard.path, std::fs::Permissions::from_mode(0o600)) {
        return Err(KernelError::Chmod { path: guard.path.clone(), error });
    }
    Ok((l, guard))
}

/// Start the accept thread; every connection's commands go to `poster`, its frames are made in `alloc`.
///
/// # Errors
/// The thread cannot be spawned.
pub fn serve(listener: UnixListener, poster: Poster, alloc: Al) -> Result<(), KernelError> {
    std::thread::Builder::new()
        .name("harness-browser.accept".into())
        .spawn(move || accept_loop(&listener, &poster, alloc))
        .map(drop)
        .map_err(|error| KernelError::Spawn { what: "the kernel socket's accept thread", conn: 0, error })
}

fn accept_loop(listener: &UnixListener, poster: &Poster, alloc: Al) {
    const MAX_ERRORS_IN_A_ROW: u32 = 100;
    let mut next: u64 = 1;
    let mut errors = 0;
    // Waits for: the next connection on host.sock (accept). Ends after MAX_ERRORS_IN_A_ROW failed accepts in a row,
    // which quits the host: no socket, no host.
    loop {
        match listener.accept() {
            Ok((stream, _)) => {
                errors = 0;
                let conn = next;
                next = next.wrapping_add(1);
                if let Err(e) = start(conn, stream, poster, alloc) {
                    eprintln!("harness-browser: {}", blaze_text::Shown(&e));
                }
            }
            Err(e) => {
                errors += 1;
                // Retry isolated signals quietly, but count them toward the same
                // bound so a signal storm cannot keep the host in accept forever.
                if e.kind() != std::io::ErrorKind::Interrupted || errors >= MAX_ERRORS_IN_A_ROW {
                    eprintln!("harness-browser: accept on host.sock failed ({errors} in a row): {e}");
                }
                if errors >= MAX_ERRORS_IN_A_ROW {
                    let why = blaze_text::text_in(alloc, |out| {
                        out.str("accept on host.sock failed ").int(MAX_ERRORS_IN_A_ROW).str(" times in a row, last: ").put_display(&e)
                    });
                    poster.post(Cmd::Quit { why });
                    return;
                }
            }
        }
    }
}

// Room for a maximum-size write in progress and a second one waiting. Charge small
// messages a minimum too, so channel nodes and allocation overhead stay bounded.
const WRITE_BUDGET: usize = 2 * (frame::HEAD + frame::MAX_FRAME);

// Count before hello: even an idle client takes two threads and can fill a frame buffer.
const MAX_CONNECTIONS: usize = 32;
static CONNECTIONS: AtomicUsize = AtomicUsize::new(0);

struct ConnectionPermit;

impl ConnectionPermit {
    fn acquire(conn: u64) -> Result<Self, KernelError> {
        CONNECTIONS
            .fetch_update(Ordering::Relaxed, Ordering::Relaxed, |n| (n < MAX_CONNECTIONS).then_some(n + 1))
            .map(|_| Self)
            .map_err(|active| KernelError::AtCapacity { conn, active })
    }
}

impl Drop for ConnectionPermit {
    fn drop(&mut self) {
        CONNECTIONS.fetch_sub(1, Ordering::Relaxed);
    }
}

#[cfg(test)]
#[test]
fn connection_limit_recovers_exactly_one_slot_on_drop() -> Result<(), blaze_text::Shown<KernelError>> {
    let mut slots: [Option<ConnectionPermit>; MAX_CONNECTIONS] = core::array::from_fn(|_| None);
    for (conn, slot) in (1_u64..).zip(&mut slots) {
        *slot = Some(ConnectionPermit::acquire(conn).map_err(blaze_text::Shown)?);
    }
    assert!(matches!(ConnectionPermit::acquire(100), Err(KernelError::AtCapacity { conn: 100, active: MAX_CONNECTIONS })));
    drop(slots[0].take());
    let _replacement = ConnectionPermit::acquire(101).map_err(blaze_text::Shown)?;
    assert!(matches!(ConnectionPermit::acquire(102), Err(KernelError::AtCapacity { conn: 102, active: MAX_CONNECTIONS })));
    Ok(())
}

struct Peer {
    conn: u64,
    socket: UnixStream,
    queued: AtomicUsize,
    closed: AtomicBool,
    // Remain charged while either worker still owns the socket, including on partial startup.
    _permit: ConnectionPermit,
}

impl Peer {
    fn close(&self) {
        if !self.closed.swap(true, Ordering::Relaxed) {
            if let Err(error) = self.socket.shutdown(std::net::Shutdown::Both) {
                if error.kind() != std::io::ErrorKind::NotConnected {
                    eprintln!("harness-browser: shutting down connection {}: {error}", self.conn);
                }
            }
        }
    }
}

pub struct Replies {
    peer: Arc<Peer, Al>,
    tx: Sender<(frame::Bytes<Al>, usize)>,
}

impl Replies {
    /// The UI thread must never wait for socket space. Disconnect a stalled client
    /// instead of dropping individual replies and leaving requests unresolved.
    pub fn send(&self, frame: Result<frame::Bytes<Al>, FrameError>) {
        let peer = &self.peer;
        if peer.closed.load(Ordering::Relaxed) {
            return;
        }
        let bytes = match frame {
            Ok(bytes) => bytes,
            Err(why) => {
                eprintln!("harness-browser: framing reply for connection {}: {}", peer.conn, blaze_text::Shown(&why));
                peer.close();
                return;
            }
        };
        let charge = bytes.len().max(256);
        let reserved = peer.queued.fetch_update(Ordering::Relaxed, Ordering::Relaxed, |n| {
            n.checked_add(charge).filter(|total| *total <= WRITE_BUDGET)
        });
        if reserved.is_err() {
            eprintln!("harness-browser: disconnecting connection {} exceeding {WRITE_BUDGET} bytes of queued replies", peer.conn);
            peer.close();
        } else if self.tx.send((bytes, charge)).is_err() {
            peer.queued.fetch_sub(charge, Ordering::Relaxed);
            peer.close();
        }
    }
}

fn start(conn: u64, stream: UnixStream, poster: &Poster, alloc: Al) -> Result<(), KernelError> {
    let permit = ConnectionPermit::acquire(conn)?;
    let (tx, rx) = channel();
    let socket = stream.try_clone().map_err(|error| KernelError::Clone { conn, error })?;
    let peer = Arc::new_in(Peer { conn, socket, queued: AtomicUsize::new(0), closed: AtomicBool::new(false), _permit: permit }, alloc);
    let tx = Arc::new_in(Replies { peer: peer.clone(), tx }, alloc);
    std::thread::Builder::new()
        .name(format!("harness-browser.conn-{conn}.write"))
        .spawn(move || {
            // Waits for: the next frame the UI thread queued for connection `conn`. Ends when every sender is gone
            // (the connection dropped) or a write fails (the peer went away), and then shuts the socket so the reader
            // ends too.
            let mut w = &peer.socket;
            for (f, charge) in rx {
                if peer.closed.load(Ordering::Relaxed) {
                    break;
                }
                let result = w.write_all(f.as_slice()).and_then(|()| w.flush());
                drop(f);
                peer.queued.fetch_sub(charge, Ordering::Relaxed);
                if let Err(error) = result {
                    eprintln!("harness-browser: writing connection {conn}: {error}");
                    break;
                }
            }
            peer.close();
        })
        .map_err(|error| KernelError::Spawn { what: "its writer thread", conn, error })?;
    let poster = poster.clone();
    std::thread::Builder::new()
        .name(format!("harness-browser.conn-{conn}.read"))
        .spawn(move || read_loop(conn, Frames { stream, buf: OwnVec::new_in(alloc), start: 0 }, &tx, &poster, alloc))
        .map(drop)
        .map_err(|error| KernelError::Spawn { what: "its reader thread", conn, error })
}

/// A connection's bytes read so far, split into frames by harness-proto.
struct Frames {
    stream: UnixStream,
    /// Bytes read and not yet taken as a frame; bounded by `frame::MAX_FRAME` plus one chunk (`split` refuses a longer
    /// header).
    buf: OwnVec<u8, Al>,
    start: usize,
}

/// Validate a frame header as soon as `frame::HEAD` bytes arrive, rejecting non-CBOR types and oversized
/// lengths before buffering up to `frame::MAX_FRAME` bytes.
fn peek_cbor_frame(buf: &[u8], conn: u64) -> Result<Option<(&[u8], usize)>, KernelError> {
    let Some(header) = buf.get(..frame::HEAD) else { return Ok(None) };
    let mut h = [0u8; frame::HEAD];
    h.copy_from_slice(header);
    let (t, len) = frame::check(&h).map_err(|error| KernelError::Frame { conn, error })?;
    if t != frame::T_CBOR {
        return Err(KernelError::Type { conn, t });
    }
    let total = frame::HEAD.checked_add(len).ok_or(KernelError::Frame { conn, error: FrameError::TooLong { len } })?;
    Ok(buf.get(frame::HEAD..total).map(|payload| (payload, total)))
}

/// Compact consumed prefix bytes, releasing oversized backing buffers even when small pipelined
/// residual bytes remain so a single large frame cannot pin a 64 MiB allocation forever.
fn compact_buf<A: core::alloc::Allocator>(buf: &mut OwnVec<u8, A>, start: &mut usize, alloc: A) -> Result<(), AllocFailure> {
    if *start == 0 {
        return Ok(());
    }
    let remaining = buf.len().saturating_sub(*start);
    if buf.capacity() > READ_CHUNK * 4 && remaining <= READ_CHUNK {
        let fresh = if remaining == 0 {
            OwnVec::new_in(alloc)
        } else {
            let mut v = OwnVec::try_with_capacity_in(remaining, alloc)?;
            if let Some(tail) = buf.as_slice().get(*start..) {
                v.try_extend_from_slice(tail)?;
            }
            v
        };
        *buf = fresh;
    } else {
        buf.as_mut_slice().copy_within(*start.., 0);
        buf.truncate(remaining);
    }
    *start = 0;
    Ok(())
}

impl Frames {
    /// The next message, or `None` when the connection closed between frames.
    fn next(&mut self, conn: u64, alloc: Al) -> Result<Option<KernelUp<Al>>, KernelError> {
        let mut chunk = [0u8; READ_CHUNK];
        // Bounded: each pass reads at least one byte or ends, and `peek_cbor_frame` refuses non-CBOR or oversized headers immediately.
        loop {
            let rest = self.buf.as_slice().get(self.start..).ok_or(KernelError::MidFrame { conn, have: self.buf.len() })?;
            if let Some((payload, used)) = peek_cbor_frame(rest, conn)? {
                let msg = cbor::decode::<KernelUp<Al>, Al>(payload, alloc).map_err(|error| KernelError::Decode { conn, error });
                self.start = self.start.checked_add(used).ok_or(KernelError::MidFrame { conn, have: self.buf.len() })?;
                return msg.map(Some);
            }
            // Compact once per read, and release oversized backing buffers when residual bytes fit a chunk.
            compact_buf(&mut self.buf, &mut self.start, alloc).map_err(|error| KernelError::Frame {
                conn,
                error: FrameError::Allocation(error),
            })?;
            // Waits for: the peer's next bytes.
            let n = match self.stream.read(&mut chunk) {
                Ok(n) => n,
                Err(e) if e.kind() == std::io::ErrorKind::Interrupted => continue,
                Err(error) => return Err(KernelError::Read { conn, error }),
            };
            if n == 0 {
                return if self.buf.is_empty() { Ok(None) } else { Err(KernelError::MidFrame { conn, have: self.buf.len() }) };
            }
            let bytes = chunk.get(..n).ok_or(KernelError::Read { conn, error: std::io::ErrorKind::InvalidData.into() })?;
            self.buf.try_extend_from_slice(bytes).map_err(|error| KernelError::Frame {
                conn,
                error: FrameError::Allocation(error),
            })?;
        }
    }
}

#[cfg(test)]
#[test]
fn peek_cbor_frame_rejects_wrong_type_and_oversized_on_header_alone() {
    // T_DATA and T_EVENT with a 64 MiB length prefix must be rejected from the 5-byte header alone,
    // without waiting to buffer 64 MiB.
    let data_64m = frame::head(frame::T_DATA, frame::MAX_FRAME);
    assert!(matches!(peek_cbor_frame(&data_64m, 7), Err(KernelError::Type { conn: 7, t: frame::T_DATA })));
    let event_64m = frame::head(frame::T_EVENT, frame::MAX_FRAME);
    assert!(matches!(peek_cbor_frame(&event_64m, 7), Err(KernelError::Type { conn: 7, t: frame::T_EVENT })));

    // Oversized T_CBOR rejected on 5 bytes.
    let too_big = frame::head(frame::T_CBOR, frame::MAX_FRAME + 1);
    assert!(matches!(peek_cbor_frame(&too_big, 7), Err(KernelError::Frame { conn: 7, error: FrameError::TooLong { .. } })));

    // Partial header or partial valid CBOR waits for more bytes.
    let partial_cbor = frame::head(frame::T_CBOR, 10);
    let [pt, pa, pb, pc, _] = partial_cbor;
    assert!(matches!(peek_cbor_frame(&[pt, pa, pb, pc], 7), Ok(None)));
    assert!(matches!(peek_cbor_frame(&partial_cbor, 7), Ok(None)));

    // Complete valid CBOR frame splits cleanly.
    let [ft, fa, fb, fc, fd] = frame::head(frame::T_CBOR, 3);
    let full = [ft, fa, fb, fc, fd, b'a', b'b', b'c'];
    assert!(matches!(peek_cbor_frame(&full, 7), Ok(Some((b"abc", 8)))));
}

#[cfg(test)]
#[test]
fn compact_buf_releases_oversized_buffer_with_pipelined_residual() -> Result<(), AllocFailure> {
    use blaze_own::testing::TestHeap;
    let fill = [b'x'; 4096];
    let fill_len = READ_CHUNK * 5;
    let mut buf = OwnVec::try_with_capacity_in(READ_CHUNK * 8, TestHeap)?;
    for _ in 0..(fill_len / fill.len()) {
        buf.try_extend_from_slice(&fill)?;
    }
    let residual = b"next-frame";
    buf.try_extend_from_slice(residual)?;
    assert!(buf.capacity() > READ_CHUNK * 4);
    let mut start = fill_len;
    compact_buf(&mut buf, &mut start, TestHeap)?;
    assert_eq!(start, 0);
    assert_eq!(buf.as_slice(), residual);
    assert!(buf.capacity() <= READ_CHUNK);

    // Also releases completely drained oversized buffer to capacity 0.
    let mut drained = OwnVec::try_with_capacity_in(READ_CHUNK * 8, TestHeap)?;
    for _ in 0..(fill_len / fill.len()) {
        drained.try_extend_from_slice(&fill)?;
    }
    let mut drained_start = fill_len;
    compact_buf(&mut drained, &mut drained_start, TestHeap)?;
    assert_eq!(drained_start, 0);
    assert!(drained.is_empty());
    assert_eq!(drained.capacity(), 0);
    Ok(())
}

fn kind(msg: &KernelUp<Al>) -> &'static str {
    match msg {
        KernelUp::Hello { .. } => "hello",
        KernelUp::Open { .. } => "open",
        KernelUp::Attach { .. } => "attach",
        KernelUp::Cdp { .. } => "cdp",
        KernelUp::Close { .. } => "close",
        KernelUp::Views { .. } => "views",
        KernelUp::Extensions { .. } => "extensions",
        KernelUp::Manage { .. } => "manage",
        KernelUp::Location { .. } => "location",
        KernelUp::Places { .. } => "places",
    }
}

fn read_loop(conn: u64, mut frames: Frames, tx: &Arc<Replies, Al>, poster: &Poster, alloc: Al) {
    let refuse = |error: Text| {
        // The writer may have ended (the peer went away): the refusal then has nobody to reach.
        tx.send(frame(&KernelDown::Error { req: None, error }, None, alloc));
    };
    let shown = |e: &KernelError| blaze_text::text_in(alloc, |out| out.show(e));
    // Waits for: connection `conn`'s hello.
    match frames.next(conn, alloc) {
        Ok(Some(KernelUp::Hello { schema })) if schema == SCHEMA => {
            tx.send(frame(&KernelDown::Hello { schema: SCHEMA, pid: std::process::id() }, None, alloc));
        }
        Ok(Some(KernelUp::Hello { schema })) => {
            return refuse(blaze_text::text_in(alloc, |out| {
                out.str("connection ")
                    .int(conn)
                    .str(" speaks harness schema ")
                    .int(schema)
                    .str("; this browser host speaks schema ")
                    .int(SCHEMA)
                    .str(": update the older side")
            }));
        }
        Ok(Some(other)) => {
            return refuse(blaze_text::text_in(alloc, |out| {
                out.str("connection ").int(conn).str("'s first message must be hello (schema ").int(SCHEMA).str("), not ").str(kind(&other))
            }));
        }
        Ok(None) => return,
        Err(e) => return refuse(shown(&e)),
    }
    if !poster.post(Cmd::Connected { conn, tx: tx.clone() }) {
        return;
    }
    // Waits for: connection `conn`'s next message. Ends when it closes or sends what is not a frame.
    let why = loop {
        if tx.peer.closed.load(Ordering::Relaxed) {
            break Text::from_str_in("its writer closed", alloc);
        }
        match frames.next(conn, alloc) {
            Ok(Some(msg)) => {
                // One outstanding dispatch per reader. Only the queued command owns
                // this sender, so dropping the CEF task also releases the reader.
                let (done, dispatched) = channel();
                if !poster.post(Cmd::Kernel { conn, msg, done }) || dispatched.recv().is_err() {
                    break blaze_own::String::from_str_in("the host is stopping", alloc);
                }
            }
            Ok(None) => break blaze_own::String::from_str_in("it closed", alloc),
            Err(e) => {
                refuse(shown(&e));
                break shown(&e);
            }
        }
    };
    poster.post(Cmd::Dropped { conn, why });
}
