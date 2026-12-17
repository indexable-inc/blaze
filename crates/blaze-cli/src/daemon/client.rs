//! Only failures before submission may retry locally. Losing a reply does
//! not prove that the compiler did not already commit its answer.

use std::env;
use std::io::{self, ErrorKind, IsTerminal, Write};
use std::net::Shutdown;
use std::os::fd::AsRawFd;
use std::os::unix::fs::{FileTypeExt, MetadataExt};
use std::os::unix::net::UnixStream;
use std::sync::mpsc;
use std::thread;
use std::time::{Duration, Instant};

use blaze_sys::posix::io::{PollEvents, PollFd, poll};
use blaze_sys::posix::proc::{WaitFlags, wait_pid};
use blaze_sys::{Errno, Fd, Timespec};
use bstd::args::Args;

use super::protocol::{
    ClientMsg, DaemonStatus, Frame, MAX_ARGS, MAX_FRAME_BYTES, MAX_STR_LEN, OutputStream, PROTOCOL_VERSION,
    ProtocolError, ServerMsg, run_request, text,
};
use super::{
    ClientDispatch, DAEMONIZED_MARKER_VALUE, Endpoint, EnvKind, REFUSED, RESIDENT, invalid, owned, receive, route, send,
    verify_dir, verify_peer, verify_socket,
};

const ATTACH: Duration = Duration::from_millis(500);
const REPLY: Duration = Duration::from_secs(2);
const TICK: Duration = Duration::from_millis(10);
const USAGE: &str = "usage: blaze daemon {start [--background]|serve} [--idle-secs N] | {status|stop}";

fn timeout() -> io::Error {
    io::Error::new(ErrorKind::TimedOut, "blazed connection or handshake timed out")
}

// std has no UnixStream::connect_timeout. A saturated listen queue may block
// connect itself. The helper can only send Hello, never submit work or stop
// the server. Optional launch, retries and Hello share a deadline.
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
        build_id: text(&endpoint.build_id)?,
        store_id: text(&endpoint.store_id)?,
    }))?;
    let Frame::Server(reply) = receive(&mut stream, ATTACH)? else {
        return Err(invalid(ProtocolError::UnexpectedMessage));
    };
    match reply {
        ServerMsg::HelloAck { protocol_version, build_id, store_id, .. }
            if protocol_version == PROTOCOL_VERSION && build_id.as_str() == endpoint.build_id.as_str()
                && store_id.as_str() == endpoint.store_id.as_str() =>
                Ok(Handshake::Accepted(stream)),
        ServerMsg::HelloAck { .. } => Ok(Handshake::Rejected(stream)),
        ServerMsg::HelloReject { .. } => Ok(Handshake::Rejected(stream)),
        ServerMsg::Error { message } => Err(io::Error::other(message.as_str().to_owned())),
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

pub(super) fn daemon_status(stream: &mut UnixStream) -> io::Result<DaemonStatus> {
    send(stream, &Frame::Client(ClientMsg::Status))?;
    let Frame::Server(ServerMsg::StatusReply(reply)) = receive(stream, REPLY)? else {
        return Err(invalid(ProtocolError::UnexpectedMessage));
    };
    Ok(reply)
}

fn daemon_stop(stream: &mut UnixStream) -> io::Result<()> {
    send(stream, &Frame::Client(ClientMsg::Shutdown))?;
    if !matches!(receive(stream, REPLY)?, Frame::Server(ServerMsg::ShutdownAck)) {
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
    endpoint.socket.parent().map_or(false, |dir| verify_dir(dir).is_ok())
        && endpoint.socket.symlink_metadata().is_ok_and(|meta| {
            meta.file_type().is_socket() && owned(&meta).is_ok() && meta.mode() & 0o7777 != 0o600
        })
}

fn launch(endpoint: &Endpoint, idle: Duration, began: Instant) -> io::Result<UnixStream> {
    if began.elapsed() >= ATTACH {
        return Err(timeout());
    }
    // Use the same launcher as journal-helper. It starts a new session
    // before exec and connects all three standard streams to /dev/null.
    let mut vars: Vec<_> = env::vars_os().filter(|(key, _)| key != RESIDENT && key != "BLAZE_DAEMON").collect();
    vars.push((RESIDENT.into(), DAEMONIZED_MARKER_VALUE.into()));
    vars.push(("BLAZE_DAEMON".into(), "0".into()));
    let command = blaze_core::Command {
        program: env::current_exe()?,
        args: vec!["daemon".into(), "serve".into(), "--idle-secs".into(), idle.as_secs().to_string().into()],
        env: vars,
        dir: "/".into(),
        stdin: Vec::new(),
        sandbox: blaze_core::Sandbox::Off,
        memory: None,
    };
    let pid = blaze_core::linked::run::start_detached(&command).map_err(io::Error::other)?;
    let pid = i32::try_from(pid).map_err(io::Error::other)?;
    if pid == 0 {
        return Err(io::Error::other("blazed launcher returned no pid"));
    }
    loop {
        if began.elapsed() >= ATTACH {
            return Err(timeout());
        }
        match accepted(endpoint) {
            Err(e) if recoverable(endpoint, &e) => {
                if let Some((_, exit)) = wait_pid(pid, WaitFlags::NO_HANG).map_err(io::Error::other)? {
                    return Err(io::Error::other(format!("blazed startup failed ({exit:?}), try blaze daemon serve")));
                }
                thread::sleep(TICK.min(ATTACH.saturating_sub(began.elapsed())));
            }
            result => return result,
        }
    }
}

fn daemon_start(endpoint: &Endpoint, idle: Duration) -> io::Result<UnixStream> {
    daemon_start_with(endpoint, idle, launch)
}

pub(super) fn daemon_start_with(
    endpoint: &Endpoint,
    idle: Duration,
    launch: impl Fn(&Endpoint, Duration, Instant) -> io::Result<UnixStream> + Send + Sync + 'static,
) -> io::Result<UnixStream> {
    let launch = std::sync::Arc::new(launch);
    let first = launch.clone();
    let probe = endpoint.clone();
    let handshake = attach(move |began| match exchange(&probe) {
        Err(e) if recoverable(&probe, &e) => first(&probe, idle, began).map(Handshake::Accepted),
        result => result,
    })?;
    match handshake {
        Handshake::Accepted(stream) => return Ok(stream),
        // A rejected peer may receive only Shutdown. Reconnect and verify the replacement.
        Handshake::Rejected(mut stream) => daemon_stop(&mut stream)?,
    }
    // ShutdownAck is sent after unlink and lock release. A competing client
    // may have started the replacement by the time we reconnect.
    let endpoint = endpoint.clone();
    attach(move |began| match accepted(&endpoint) {
        Err(e) if recoverable(&endpoint, &e) => launch(&endpoint, idle, began),
        result => result,
    })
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

fn submit(argv: Vec<String>, env_kind: EnvKind, version: &str) -> io::Result<UnixStream> {
    // A missing standard descriptor could otherwise be reused by connect
    // and passed back to the daemon as one of the command's streams.
    for raw in 0..=2 {
        blaze_sys::posix::io::close_on_exec(Fd::new(raw)).map_err(io::Error::other)?;
    }
    let cwd = env::current_dir()?.into_os_string().into_string().map_err(|_| invalid(ProtocolError::InvalidUtf8))?;
    let color = io::stdout().is_terminal() || io::stderr().is_terminal();
    let tty_cols = if color {
        let fd = if io::stdout().is_terminal() { io::stdout().as_raw_fd() } else { io::stderr().as_raw_fd() };
        Some(blaze_sys::tty::get_winsize(Fd::new(fd)).map_err(io::Error::other)?.cols)
    } else {
        None
    };
    let env_subset = super::env::wire(env_kind, env::vars_os())?;
    let frame = Frame::Client(run_request(&cwd, &argv, &env_subset, tty_cols, color)?);
    let endpoint = Endpoint::resolve(version, true)?;
    let mut stream = daemon_start(&endpoint, idle_timeout(None)?)?;
    // The command cannot execute until the final rights marker arrives.
    send(&mut stream, &frame)?;
    if bstd::procs::CancelToken::active().is_cancelled() {
        return Err(ErrorKind::Interrupted.into());
    }
    super::protocol::send_stdio(&stream)?;
    Ok(stream)
}

pub(super) fn enabled(resident: bool, no_daemon: Option<&str>, mode: Option<&str>) -> bool {
    !resident && !matches!(no_daemon, Some("1" | "true" | "on"))
        && !matches!(mode, Some("0" | "false" | "off"))
}

fn local(reason: &dyn std::fmt::Display) -> io::Result<ClientDispatch> {
    if let Some(code) = bstd::procs::CancelToken::active().exit_code() {
        return Ok(ClientDispatch::Exit(i32::from(code)));
    }
    if let Err(error) = writeln!(io::stderr().lock(), "level=warn event=blazed_fallback transport=local reason={:?}", reason.to_string()) {
        bstd::error::ignored(error, super::server::DiagnosticFailed);
    }
    Ok(ClientDispatch::Direct)
}

pub(super) fn try_run_via_daemon(args: &Args, version: &str) -> io::Result<ClientDispatch> {
    let mode = env::var_os("BLAZE_DAEMON");
    let no_daemon = env::var_os("BLAZE_NO_DAEMON");
    let text = std::ffi::OsStr::to_str;
    if !enabled(env::var_os(RESIDENT).is_some(), no_daemon.as_deref().and_then(text), mode.as_deref().and_then(text))
        || !matches!(args.get(1), Some("check" | "build" | "run" | "test"))
    {
        return Ok(ClientDispatch::Direct);
    }
    if args.len() > MAX_ARGS {
        return local(&ProtocolError::TooManyItems);
    }
    let mut bytes = 0usize;
    let mut argv = Vec::new();
    for word in args.each() {
        bytes = bytes.saturating_add(word.len());
        if word.len() > MAX_STR_LEN || bytes > MAX_FRAME_BYTES {
            return local(&ProtocolError::OversizedFrame);
        }
        argv.push(word.to_owned());
    }
    let Some((_, words)) = argv.split_first() else { return Ok(ClientDispatch::Direct) };
    let selected = match route(words) {
        Ok(Some(selected)) => selected,
        Ok(None) => return Ok(ClientDispatch::Direct),
        Err(error) => return local(&error),
    };
    if mode.as_deref().map_or(false, |value| !matches!(value.to_str(), Some("1" | "true" | "on"))) {
        return local(&"invalid BLAZE_DAEMON");
    }
    let cancel = bstd::procs::CancelToken::active();
    if let Some(code) = cancel.exit_code() {
        return Ok(ClientDispatch::Exit(i32::from(code)));
    }
    let stream = match submit(argv, selected.env_kind, version) {
        Ok(stream) => stream,
        Err(error) => return local(&error),
    };
    await_reply(&stream, || cancel.exit_code())
}

fn await_reply(stream: &UnixStream, exit_code: impl Fn() -> Option<u8> + Sync) -> io::Result<ClientDispatch> {
    // After the rights marker the client sends no more data. EOF is the
    // cancellation signal, even while the caller is blocked forwarding a
    // chunk to stdout. Shutdown also wakes a read halfway through a frame.
    let result = super::monitored(
        || {
            if exit_code().is_none() {
                return Ok(false);
            }
            match stream.shutdown(Shutdown::Both) {
                Ok(()) => Ok(true),
                Err(error) if error.kind() == ErrorKind::NotConnected => Ok(true),
                Err(error) => Err(error),
            }
        },
        || read_reply(stream, &exit_code),
    );
    // An interrupt wins over the transport error caused by our own shutdown.
    match exit_code() {
        Some(code) => Ok(ClientDispatch::Exit(i32::from(code))),
        None => result,
    }
}

fn read_reply(stream: &UnixStream, exit_code: impl Fn() -> Option<u8>) -> io::Result<ClientDispatch> {
    let mut fd = [PollFd::new(Fd::new(stream.as_raw_fd()), PollEvents::IN)];
    let mut started = false;
    loop {
        // Silent compilation may take arbitrarily long. Bound partial frames
        // separately and wake for cancellation even with no output.
        match poll(&mut fd, Some(Timespec::from_duration(Duration::from_millis(100)))) {
            Ok(0) | Err(Errno::Intr) => {
                if let Some(code) = exit_code() {
                    return Ok(ClientDispatch::Exit(i32::from(code)));
                }
                continue;
            }
            Err(e) => return Err(io::Error::other(e)),
            Ok(_) => {}
        }
        let Frame::Server(message) = receive(stream, REPLY)? else {
            return Err(invalid(ProtocolError::UnexpectedMessage));
        };
        if let Some(code) = exit_code() {
            return Ok(ClientDispatch::Exit(i32::from(code)));
        }
        match message {
            ServerMsg::StreamChunk { stream: channel, data } => {
                started = true;
                match channel {
                    OutputStream::Stdout => forward(&mut io::stdout().lock(), &data, &exit_code)?,
                    OutputStream::Stderr => forward(&mut io::stderr().lock(), &data, &exit_code)?,
                }
            }
            ServerMsg::Exit { code } => return Ok(ClientDispatch::Exit(code)),
            ServerMsg::Error { message } if !started && message == REFUSED => {
                return local(&message);
            }
            ServerMsg::Error { message } => return Err(io::Error::other(message.as_str().to_owned())),
            ServerMsg::HelloAck { .. } | ServerMsg::HelloReject { .. } | ServerMsg::ShutdownAck | ServerMsg::StatusReply(_) =>
                return Err(invalid(ProtocolError::UnexpectedMessage)),
        }
    }
}

fn forward(sink: &mut (impl Write + AsRawFd), bytes: &[u8], exit_code: impl Fn() -> Option<u8>) -> io::Result<()> {
    // Socket shutdown cannot wake a client blocked writing to a full pipe.
    // Keep writes within POSIX's minimum PIPE_BUF and leave shared fd flags alone.
    let mut ready = [PollFd::new(Fd::new(sink.as_raw_fd()), PollEvents::OUT)];
    for chunk in bytes.chunks(512) {
        loop {
            if exit_code().is_some() {
                return Err(ErrorKind::Interrupted.into());
            }
            match poll(&mut ready, Some(Timespec::from_duration(TICK))) {
                Ok(0) | Err(Errno::Intr) => continue,
                Ok(_) => break,
                Err(error) => return Err(io::Error::other(error)),
            }
        }
        sink.write_all(chunk)?;
        sink.flush()?;
    }
    Ok(())
}

#[test]
fn interrupt_closes_request_during_partial_reply() -> io::Result<()> {
    use std::io::Read;

    let (client, mut peer) = UnixStream::pair()?;
    peer.set_read_timeout(Some(REPLY))?;
    peer.write_all(&[1])?;
    assert!(matches!(await_reply(&client, || Some(130))?, ClientDispatch::Exit(130)));
    // Still holding the client socket, so only explicit shutdown can yield EOF.
    assert_eq!(peer.read(&mut [0])?, 0);
    Ok(())
}
