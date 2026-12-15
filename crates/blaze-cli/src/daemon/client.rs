//! Only failures before submission may retry locally. Losing a reply does
//! not prove that the compiler did not already commit its answer.

use std::env;
use std::io::{self, ErrorKind, IsTerminal, Write};
use std::os::fd::AsRawFd;
use std::os::unix::fs::{FileTypeExt, MetadataExt};
use std::os::unix::{net::UnixStream, process::CommandExt};
use std::process::{Command, Stdio};
use std::sync::mpsc;
use std::thread;
use std::time::{Duration, Instant};

use blaze_sys::posix::io::{PollEvents, PollFd, poll};
use blaze_sys::{Errno, Fd, Timespec};
use bstd::args::Args;

use super::protocol::{
    ClientMsg, DaemonStatus, Frame, MAX_ARGS, MAX_FRAME_BYTES, MAX_STR_LEN, OutputStream, PROTOCOL_VERSION,
    ProtocolError, ServerMsg,
};
use super::{
    ClientDispatch, DAEMONIZED_MARKER_VALUE, Endpoint, REFUSED, RESIDENT, eligible, environment, invalid, owned, receive, send,
    verify_dir, verify_peer, verify_socket,
};

const ATTACH: Duration = Duration::from_millis(200);
const REPLY: Duration = Duration::from_secs(2);
const TICK: Duration = Duration::from_millis(10);
const USAGE: &str = "usage: blaze daemon {start [--background]|serve} [--idle-secs N] | {status|stop}";

fn timeout() -> io::Error {
    io::Error::new(ErrorKind::TimedOut, "blazed connection or handshake timed out")
}

// std has no UnixStream::connect_timeout. A saturated listen queue may block
// connect itself. The helper can only send Hello, never submit work or stop
// the server. Resolution, optional launch, retries and Hello share a deadline.
fn attach<T: Send + 'static>(
    work: impl FnOnce(Instant) -> io::Result<T> + Send + 'static,
) -> io::Result<T> {
    let began = Instant::now();
    let (tx, rx) = mpsc::sync_channel(1);
    let connector = thread::Builder::new().name("blazed-connect".into()).spawn(move || {
        // On deadline expiry the receiver is gone. Drop any late descriptor.
        drop(tx.send(work(began)));
    })?;
    drop(connector);
    let result = rx.recv_timeout(ATTACH.saturating_sub(began.elapsed())).map_err(|e| match e {
        mpsc::RecvTimeoutError::Timeout => timeout(),
        mpsc::RecvTimeoutError::Disconnected => io::Error::other("blazed connector exited"),
    })?;
    if began.elapsed() >= ATTACH {
        return Err(timeout());
    }
    result
}

enum Handshake {
    Accepted(UnixStream),
    Rejected(UnixStream),
}

fn exchange(endpoint: &Endpoint) -> io::Result<Handshake> {
    verify_socket(&endpoint.socket)?;
    let mut stream = UnixStream::connect(&endpoint.socket)?;
    verify_peer(&stream)?;
    send(&mut stream, &Frame::Client(ClientMsg::Hello {
        protocol_version: PROTOCOL_VERSION,
        build_id: endpoint.build_id.clone(),
        store_id: endpoint.store_id.clone(),
    }))?;
    let Frame::Server(reply) = receive(&mut stream, ATTACH)? else {
        return Err(invalid(ProtocolError::UnexpectedMessage));
    };
    match reply {
        ServerMsg::HelloAck { protocol_version, build_id, .. }
            if protocol_version == PROTOCOL_VERSION && build_id == endpoint.build_id => Ok(Handshake::Accepted(stream)),
        ServerMsg::HelloAck { .. } => Err(invalid(ProtocolError::HandshakeMismatch)),
        ServerMsg::HelloReject { .. } => Ok(Handshake::Rejected(stream)),
        ServerMsg::Error { message } => Err(io::Error::other(message)),
        ServerMsg::StatusReply(_) | ServerMsg::ShutdownAck | ServerMsg::Exit { .. } | ServerMsg::StreamChunk { .. } =>
            Err(invalid(ProtocolError::UnexpectedMessage)),
    }
}

pub(super) fn connect(endpoint: &Endpoint) -> io::Result<UnixStream> {
    let endpoint = endpoint.clone();
    attach(move |_| accepted(&endpoint))
}

// Only ECONNREFUSED from connect itself proves that the socket is stale.
// Once connected, even a listener which never replies owns the name.
pub(super) fn stale(endpoint: &Endpoint) -> io::Result<bool> {
    let path = endpoint.socket.clone();
    attach(move |_| {
        verify_socket(&path)?;
        match UnixStream::connect(path) {
            Ok(_) => Ok(false),
            Err(e) if e.kind() == ErrorKind::ConnectionRefused => Ok(true),
            Err(e) => Err(e),
        }
    })
}

fn accepted(endpoint: &Endpoint) -> io::Result<UnixStream> {
    match exchange(endpoint)? {
        Handshake::Accepted(stream) => Ok(stream),
        Handshake::Rejected(_) => Err(invalid(ProtocolError::HandshakeMismatch)),
    }
}

fn daemon_status(stream: &mut UnixStream) -> io::Result<DaemonStatus> {
    send(stream, &Frame::Client(ClientMsg::Status))?;
    let Frame::Server(ServerMsg::StatusReply(reply)) = receive(stream, REPLY)? else {
        return Err(invalid(ProtocolError::UnexpectedMessage));
    };
    Ok(reply)
}

fn daemon_stop(stream: &mut UnixStream) -> io::Result<()> {
    send(stream, &Frame::Client(ClientMsg::Shutdown))?;
    if receive(stream, REPLY)? != Frame::Server(ServerMsg::ShutdownAck) {
        return Err(invalid(ProtocolError::UnexpectedMessage));
    }
    Ok(())
}

fn recoverable(endpoint: &Endpoint, error: &io::Error) -> bool {
    if error.kind() != ErrorKind::PermissionDenied {
        return matches!(error.kind(), ErrorKind::NotFound | ErrorKind::ConnectionRefused);
    }
    // A crash after bind can leave an owned socket with the initial umask.
    // Only the server holding the endpoint lock may repair its permissions.
    endpoint.socket.parent().is_some_and(|dir| verify_dir(dir).is_ok())
        && endpoint.socket.symlink_metadata().is_ok_and(|meta| {
            meta.file_type().is_socket() && owned(&meta).is_ok() && meta.mode() & 0o7777 != 0o600
        })
}

fn launch(endpoint: &Endpoint, idle: Duration, began: Instant) -> io::Result<UnixStream> {
    if began.elapsed() >= ATTACH {
        return Err(timeout());
    }
    let mut child = Command::new(env::current_exe()?)
        .args(["daemon", "serve", "--idle-secs"])
        .arg(idle.as_secs().to_string())
        .env("BLAZE_DAEMON", "0")
        .env(RESIDENT, DAEMONIZED_MARKER_VALUE)
        .process_group(0)
        .stdin(Stdio::null())
        .stdout(Stdio::null())
        // Never hold the invoking shell's pipeline open after it exits.
        .stderr(if io::stderr().is_terminal() { Stdio::inherit() } else { Stdio::null() })
        .spawn()?;
    loop {
        if began.elapsed() >= ATTACH {
            return Err(timeout());
        }
        match accepted(endpoint) {
            Err(e) if recoverable(endpoint, &e) => {
                if let Some(exit) = child.try_wait()? {
                    return Err(io::Error::other(format!("blazed startup failed ({exit}), try blaze daemon serve")));
                }
                thread::sleep(TICK.min(ATTACH.saturating_sub(began.elapsed())));
            }
            result => return result,
        }
    }
}

fn daemon_start(endpoint: &Endpoint, idle: Duration) -> io::Result<UnixStream> {
    let probe = endpoint.clone();
    let handshake = attach(move |began| match exchange(&probe) {
        Err(e) if recoverable(&probe, &e) => launch(&probe, idle, began).map(Handshake::Accepted),
        result => result,
    })?;
    match handshake {
        Handshake::Accepted(stream) => return Ok(stream),
        // Only explicit start may retire a rejected instance.
        Handshake::Rejected(mut stream) => daemon_stop(&mut stream)?,
    }
    let start = Instant::now();
    while endpoint.socket.try_exists()? {
        if start.elapsed() >= REPLY {
            return Err(io::Error::new(ErrorKind::TimedOut, "old blazed socket still present"));
        }
        thread::sleep(TICK);
    }
    let endpoint = endpoint.clone();
    attach(move |began| launch(&endpoint, idle, began))
}

fn idle_timeout(value: Option<&str>) -> io::Result<Duration> {
    let seconds = match value {
        Some(raw) => raw.parse::<u64>().map_err(|e| io::Error::new(ErrorKind::InvalidInput, e))?,
        None => match env::var("BLAZE_DAEMON_IDLE_SECS") {
            Ok(raw) => return idle_timeout(Some(&raw)),
            Err(env::VarError::NotPresent) => 600,
            Err(e) => return Err(io::Error::new(ErrorKind::InvalidInput, e)),
        },
    };
    if seconds == 0 || seconds > u64::MAX / 1000 {
        return Err(io::Error::new(ErrorKind::InvalidInput, "invalid blazed idle seconds"));
    }
    Ok(Duration::from_secs(seconds))
}

pub(super) fn control(
    args: &Args,
    version: &str,
    serve: impl FnOnce(&Endpoint, Duration) -> io::Result<()>,
) -> io::Result<()> {
    let usage = || io::Error::new(ErrorKind::InvalidInput, USAGE);
    let mut words = args.each().skip(2);
    let action = words.next().ok_or_else(usage)?;
    if action != "serve" && env::var_os(RESIDENT).is_some() {
        return Err(io::Error::other("recursive blazed control request"));
    }
    let start = matches!(action, "start" | "serve");
    let mut background = false;
    let mut seconds = None;
    while let Some(word) = words.next() {
        match word {
            "--background" if action == "start" && !background => background = true,
            "--idle-secs" if start && seconds.is_none() => seconds = Some(words.next().ok_or_else(usage)?),
            invalid_word => return Err(io::Error::new(ErrorKind::InvalidInput, format!("{invalid_word}: {USAGE}"))),
        }
    }
    if !start && !matches!(action, "stop" | "status") {
        return Err(usage());
    }
    let endpoint = Endpoint::resolve(version, start)?;
    let mut stream = match action {
        "serve" => return serve(&endpoint, idle_timeout(seconds)?),
        "start" => daemon_start(&endpoint, idle_timeout(seconds)?)?,
        "stop" => return daemon_stop(&mut connect(&endpoint)?),
        "status" => connect(&endpoint)?,
        unknown => return Err(io::Error::new(ErrorKind::InvalidInput, format!("{unknown}: {USAGE}"))),
    };
    let s = daemon_status(&mut stream)?;
    writeln!(
        io::stdout().lock(),
        "pid={} build_id={} store_id={} uptime_ms={} requests_served={} watched_roots={} dirty_paths={} full_rescan_roots={} idle_timeout_ms={}",
        s.pid, s.build_id, s.store_id, s.uptime_ms, s.requests_served, s.watched_roots, s.dirty_paths,
        s.full_rescan_roots, s.idle_timeout_ms,
    )
}

fn submit(argv: Vec<String>, version: &str, auto: bool) -> io::Result<UnixStream> {
    let cwd = env::current_dir()?.into_os_string().into_string().map_err(|_| invalid(ProtocolError::InvalidUtf8))?;
    let color = io::stdout().is_terminal();
    let tty_cols = if color {
        Some(blaze_sys::tty::get_winsize(Fd::new(io::stdout().as_raw_fd())).map_err(io::Error::other)?.cols)
    } else {
        None
    };
    let env_subset = environment(env::vars_os())?.wire;
    let frame = Frame::Client(ClientMsg::RunRequest { cwd, argv, env_subset, tty_cols, color });
    let version = version.to_owned();
    let mut stream = attach(move |began| {
        let endpoint = Endpoint::resolve(&version, auto)?;
        match accepted(&endpoint) {
            Err(e) if auto && recoverable(&endpoint, &e) => launch(&endpoint, idle_timeout(None)?, began),
            result => result,
        }
    })?;
    // send succeeds immediately upon writing the last byte. Until then the
    // server cannot decode the complete frame and cannot begin execution.
    send(&mut stream, &frame)?;
    Ok(stream)
}

pub(super) fn try_run_via_daemon(args: &Args, version: &str) -> io::Result<ClientDispatch> {
    if env::var_os(RESIDENT).is_some() || args.get(1) == Some("daemon") || args.len() > MAX_ARGS + 1 {
        return Ok(ClientDispatch::Direct);
    }
    let mode = env::var("BLAZE_DAEMON");
    if matches!(mode.as_deref(), Ok("0" | "false" | "off")) {
        return Ok(ClientDispatch::Direct);
    }
    let mut bytes = 0usize;
    let mut argv = Vec::new();
    for word in args.each().skip(1) {
        bytes = bytes.saturating_add(word.len());
        if word.len() > MAX_STR_LEN || bytes > MAX_FRAME_BYTES {
            return Ok(ClientDispatch::Direct);
        }
        argv.push(word.to_owned());
    }
    if !eligible(&argv) {
        return Ok(ClientDispatch::Direct);
    }
    let auto = match mode {
        Ok(s) if matches!(s.as_str(), "1" | "true" | "on") => true,
        Err(env::VarError::NotPresent) => false,
        Ok(_) | Err(env::VarError::NotUnicode(_)) => return Err(io::Error::new(ErrorKind::InvalidInput, "invalid BLAZE_DAEMON")),
    };
    if io::stdout().is_terminal() != io::stderr().is_terminal() {
        return Ok(ClientDispatch::Direct);
    }
    let verbose = auto || argv.iter().any(|arg| matches!(arg.as_str(), "--verbose" | "-v"));
    let mut stream = match submit(argv, version, auto) {
        Ok(stream) => stream,
        Err(e) => {
            if verbose {
                writeln!(io::stderr().lock(), "blazed: {e}; running locally")?;
            }
            return Ok(ClientDispatch::Direct);
        }
    };
    let cancel = bstd::procs::CancelToken::active();
    let mut fd = [PollFd::new(Fd::new(stream.as_raw_fd()), PollEvents::IN)];
    let mut started = false;
    loop {
        if let Some(code) = cancel.exit_code() {
            return Ok(ClientDispatch::Exit(i32::from(code)));
        }
        // Silent compilation may take arbitrarily long. Bound partial frames
        // separately and wake for cancellation even with no output.
        match poll(&mut fd, Some(Timespec::from_duration(Duration::from_millis(100)))) {
            Ok(0) | Err(Errno::Intr) => continue,
            Err(e) => return Err(io::Error::other(e)),
            Ok(_) => {}
        }
        let Frame::Server(message) = receive(&mut stream, REPLY)? else {
            return Err(invalid(ProtocolError::UnexpectedMessage));
        };
        match message {
            ServerMsg::StreamChunk { stream: channel, data } => {
                started = true;
                match channel {
                    OutputStream::Stdout => forward(&mut io::stdout().lock(), &data)?,
                    OutputStream::Stderr => forward(&mut io::stderr().lock(), &data)?,
                }
            }
            ServerMsg::Exit { code } => return Ok(ClientDispatch::Exit(code)),
            ServerMsg::Error { message } if !started && message == REFUSED => {
                if verbose {
                    writeln!(io::stderr().lock(), "blazed: {message}; running locally")?;
                }
                return Ok(ClientDispatch::Direct);
            }
            ServerMsg::Error { message } => return Err(io::Error::other(message)),
            ServerMsg::HelloAck { .. } | ServerMsg::HelloReject { .. } | ServerMsg::ShutdownAck | ServerMsg::StatusReply(_) =>
                return Err(invalid(ProtocolError::UnexpectedMessage)),
        }
    }
}

fn forward(sink: &mut impl Write, bytes: &[u8]) -> io::Result<()> {
    sink.write_all(bytes)?;
    sink.flush()
}
