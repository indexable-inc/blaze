//! The kernel's socket, `$HARNESS_HOME/browser/host.sock` (0600): harness frames carrying deterministic-CBOR
//! [`KernelUp`] / [`KernelDown`]. One accept thread; per connection a reader thread (blocking reads: the hello, then
//! every message, posted to the UI thread) and a writer thread (draining a channel the UI thread fills, so nothing on
//! the UI thread ever blocks on a socket). The UI thread owns every view and answers there (host.rs).
//!
//! A thin driver: framing is harness-proto's sans-IO `frame::split` over a buffer this file fills, decoding its
//! `cbor::decode`. The socket, the threads and the channel are std's: bstd has no Unix socket and no detached thread
//! (the gaps in the report).
use std::io::{Read, Write};
use std::os::unix::ffi::OsStrExt;
use std::os::unix::fs::PermissionsExt;
use std::os::unix::net::{UnixListener, UnixStream};
use std::sync::mpsc::{Sender, channel};

use blaze_own::Vec;
use blaze_text::{Put, PutDisplay, Show, Writes};
use harness_proto::browser::{KernelDown, KernelUp, SOCK};
use harness_proto::frame::FrameError;
use harness_proto::{SCHEMA, cbor, frame};

use crate::extensions::Lossy;
use crate::host::{Al, Cmd, Poster, Text};

/// The bytes one read asks the socket for.
const READ_CHUNK: usize = 64 << 10;

/// One message as the frame the writer thread sends.
#[must_use]
pub fn frame(msg: &KernelDown<Al>, alloc: Al) -> Vec<u8, Al> {
    frame::frame(frame::T_CBOR, &cbor::encode(msg, alloc), alloc)
}

/// What the socket refused, naming the path or connection.
pub enum KernelError {
    Live { path: std::path::PathBuf },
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

fn path_text<P: Put + ?Sized>(out: &mut P, path: &std::path::Path) -> &mut P {
    out.show(&Lossy(path.as_os_str().as_bytes()))
}

impl Show for KernelError {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match self {
            Self::Live { path } => path_text(out.str("another harness browser host answers at "), path).str(" (one host per HARNESS_HOME)"),
            Self::RemoveStale { path, error } => path_text(out.str("removing the stale socket "), path).str(": ").put_display(error),
            Self::Bind { path, error } => path_text(out.str("binding the kernel socket "), path).str(": ").put_display(error),
            Self::Chmod { path, error } => path_text(out.str("chmod 0600 "), path).str(": ").put_display(error),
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

/// Bind `dir/host.sock`. A file already there is removed only when nothing answers a connect to it (a host that died);
/// a live one is an error.
///
/// # Errors
/// Another host answers there, or the socket cannot be made or set to 0600, naming the path.
pub fn bind(dir: &[u8]) -> Result<UnixListener, KernelError> {
    let path = std::path::Path::new(std::ffi::OsStr::from_bytes(dir)).join(SOCK);
    if std::fs::symlink_metadata(&path).is_ok() {
        match UnixStream::connect(&path) {
            Ok(_) => return Err(KernelError::Live { path }),
            Err(_) => {
                if let Err(error) = std::fs::remove_file(&path) {
                    return Err(KernelError::RemoveStale { path, error });
                }
            }
        }
    }
    let l = match UnixListener::bind(&path) {
        Ok(l) => l,
        Err(error) => return Err(KernelError::Bind { path, error }),
    };
    if let Err(error) = std::fs::set_permissions(&path, std::fs::Permissions::from_mode(0o600)) {
        return Err(KernelError::Chmod { path, error });
    }
    Ok(l)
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
                next += 1;
                if let Err(e) = start(conn, stream, poster, alloc) {
                    eprintln!("harness-browser: {}", blaze_text::Shown(&e));
                }
            }
            Err(e) => {
                errors += 1;
                eprintln!("harness-browser: accept on host.sock failed ({errors} in a row): {e}");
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

fn start(conn: u64, stream: UnixStream, poster: &Poster, alloc: Al) -> Result<(), KernelError> {
    let (tx, rx) = channel::<Vec<u8, Al>>();
    let mut w = stream.try_clone().map_err(|error| KernelError::Clone { conn, error })?;
    std::thread::Builder::new()
        .name(format!("harness-browser.conn-{conn}.write"))
        .spawn(move || {
            // Waits for: the next frame the UI thread queued for connection `conn`. Ends when every sender is gone
            // (the connection dropped) or a write fails (the peer went away), and then shuts the socket so the reader
            // ends too.
            for f in rx {
                if w.write_all(&f).and_then(|()| w.flush()).is_err() {
                    break;
                }
            }
            // The socket may be closed already: the reader's end is what follows either way.
            let _ = w.shutdown(std::net::Shutdown::Both);
        })
        .map_err(|error| KernelError::Spawn { what: "its writer thread", conn, error })?;
    let poster = poster.clone();
    std::thread::Builder::new()
        .name(format!("harness-browser.conn-{conn}.read"))
        .spawn(move || read_loop(conn, Frames { stream, buf: Vec::new_in(alloc) }, &tx, &poster, alloc))
        .map(drop)
        .map_err(|error| KernelError::Spawn { what: "its reader thread", conn, error })
}

/// A connection's bytes read so far, split into frames by harness-proto.
struct Frames {
    stream: UnixStream,
    /// Bytes read and not yet taken as a frame; bounded by `frame::MAX_FRAME` plus one chunk (`split` refuses a longer
    /// header).
    buf: Vec<u8, Al>,
}

impl Frames {
    /// The next message, or `None` when the connection closed between frames.
    fn next(&mut self, conn: u64, alloc: Al) -> Result<Option<KernelUp<Al>>, KernelError> {
        let mut chunk = [0u8; READ_CHUNK];
        // Bounded: each pass reads at least one byte or ends, and `split` refuses a frame past MAX_FRAME.
        loop {
            if let Some((t, payload, used)) = frame::split(&self.buf).map_err(|error| KernelError::Frame { conn, error })? {
                if t != frame::T_CBOR {
                    return Err(KernelError::Type { conn, t });
                }
                let msg = cbor::decode::<KernelUp<Al>, Al>(payload, alloc).map_err(|error| KernelError::Decode { conn, error });
                self.buf.drain(..used);
                return msg.map(Some);
            }
            // Waits for: the peer's next bytes.
            let n = match self.stream.read(&mut chunk) {
                Ok(n) => n,
                Err(e) if e.kind() == std::io::ErrorKind::Interrupted => continue,
                Err(error) => return Err(KernelError::Read { conn, error }),
            };
            if n == 0 {
                return if self.buf.is_empty() { Ok(None) } else { Err(KernelError::MidFrame { conn, have: self.buf.len() }) };
            }
            self.buf.extend_from_slice(&chunk[..n]);
        }
    }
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

fn read_loop(conn: u64, mut frames: Frames, tx: &Sender<Vec<u8, Al>>, poster: &Poster, alloc: Al) {
    let refuse = |error: Text| {
        // The writer may have ended (the peer went away): the refusal then has nobody to reach.
        let _ = tx.send(frame(&KernelDown::Error { req: None, error }, alloc));
    };
    let shown = |e: &KernelError| blaze_text::text_in(alloc, |out| out.show(e));
    // Waits for: connection `conn`'s hello.
    match frames.next(conn, alloc) {
        Ok(Some(KernelUp::Hello { schema })) if schema == SCHEMA => {
            let _ = tx.send(frame(&KernelDown::Hello { schema: SCHEMA, pid: std::process::id() }, alloc));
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
        match frames.next(conn, alloc) {
            Ok(Some(msg)) => {
                if !poster.post(Cmd::Kernel { conn, msg }) {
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
