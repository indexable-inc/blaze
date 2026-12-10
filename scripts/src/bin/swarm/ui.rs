use std::{
    io::{self, Read as _, Write as _},
    net::{Ipv4Addr, SocketAddr, TcpListener, TcpStream},
    process::{Command, Stdio},
    sync::{
        Arc,
        atomic::{AtomicBool, Ordering},
        mpsc::RecvTimeoutError,
    },
    thread::{self, JoinHandle},
    time::{Duration, Instant},
};

use blaze_script::json::{self, Value};

use super::exec::RuntimeHandle;

pub(super) const DEFAULT_PORT: u16 = 8787;
const HEADER_LIMIT: usize = 16 * 1024;
const BODY_LIMIT: usize = 262_144;
const PROBE_CONNECT_TIMEOUT: Duration = Duration::from_millis(500);
const PROBE_IO_TIMEOUT: Duration = Duration::from_secs(5);
const PROBE_BODY_LIMIT: usize = 16 * 1024;
const CLIENT_LIMIT: usize = 64;
const REQUEST_TIMEOUT: Duration = Duration::from_secs(15);
const ACCEPT_INTERVAL: Duration = Duration::from_millis(25);
const HEARTBEAT: Duration = Duration::from_secs(1);
const JSON: &str = "application/json; charset=utf-8";
const SECURITY_HEADERS: &str = "Cache-Control: no-store\r\nX-Content-Type-Options: nosniff\r\nReferrer-Policy: no-referrer\r\nContent-Security-Policy: default-src 'none'; script-src 'unsafe-inline'; style-src 'unsafe-inline'; connect-src 'self'; base-uri 'none'; frame-ancestors 'none'; form-action 'none'\r\nConnection: close\r\n";

pub(super) fn serve(
    handle: RuntimeHandle,
    port: u16,
    shutdown: Arc<AtomicBool>,
) -> io::Result<(SocketAddr, JoinHandle<()>)> {
    let listener = TcpListener::bind((Ipv4Addr::LOCALHOST, port))?;
    let address = listener.local_addr()?;
    listener.set_nonblocking(true)?;
    let server = thread::Builder::new().name(String::from("swarm-http")).spawn(move || {
        let host = if address.port() == 80 {
            Ipv4Addr::LOCALHOST.to_string()
        } else {
            address.to_string()
        };
        let origin = format!("http://{host}");
        let mut workers: Vec<JoinHandle<()>> = Vec::new();
        while !shutdown.load(Ordering::Acquire) {
            let mut index = 0;
            while index < workers.len() {
                if workers[index].is_finished() {
                    drop(workers.swap_remove(index).join());
                } else {
                    index += 1;
                }
            }
            match listener.accept() {
                Ok((socket, _)) if workers.len() < CLIENT_LIMIT => {
                    let runtime = handle.clone();
                    let shutdown = Arc::clone(&shutdown);
                    let host = host.clone();
                    let origin = origin.clone();
                    if let Ok(worker) = thread::Builder::new().spawn(move || {
                        drop(connection(socket, &runtime, &shutdown, &host, &origin));
                    }) {
                        workers.push(worker);
                    }
                }
                Ok((socket, _)) => drop(socket),
                Err(error) if error.kind() == io::ErrorKind::WouldBlock => {
                    thread::sleep(ACCEPT_INTERVAL);
                }
                Err(_) => break,
            }
        }
        for worker in workers {
            drop(worker.join());
        }
    })?;
    Ok((address, server))
}

struct Request<'a> {
    method: &'a str,
    target: &'a str,
    json: bool,
    length: Option<usize>,
}

fn request_header<'a>(
    header: &'a [u8],
    host: &str,
    origin: &str,
) -> Result<Request<'a>, &'static str> {
    let text = std::str::from_utf8(header).map_err(|_| "Invalid HTTP headers")?;
    let mut lines = text.split("\r\n");
    let mut request_line = lines.next().ok_or("Missing request line")?.split(' ');
    let method = request_line.next().ok_or("Missing request method")?;
    let target = request_line.next().ok_or("Missing request target")?;
    if request_line.next() != Some("HTTP/1.1") || request_line.next().is_some() {
        return Err("Expected HTTP/1.1");
    }

    let mut header_host = None;
    let mut header_origin = None;
    let mut content_type = None;
    let mut length = None;
    for line in lines {
        let (key, value) = line.split_once(':').ok_or("Malformed HTTP header")?;
        if key.is_empty() || !key.bytes().all(|byte| byte.is_ascii_alphanumeric() || byte == b'-') {
            return Err("Malformed HTTP header name");
        }
        let value = value.trim_matches([' ', '\t']);
        if value.bytes().any(|byte| byte.is_ascii_control() && byte != b'\t') {
            return Err("Malformed HTTP header value");
        }
        let field = match key.to_ascii_lowercase().as_str() {
            "host" => &mut header_host,
            "origin" => &mut header_origin,
            "content-type" => &mut content_type,
            "content-length" => &mut length,
            "transfer-encoding" => return Err("Transfer-Encoding is unsupported"),
            "sec-fetch-site" if value != "same-origin" && value != "none" => {
                return Err("Cross-origin requests are forbidden");
            }
            _ => continue,
        };
        if field.replace(value).is_some() {
            return Err("Duplicate HTTP header");
        }
    }
    let localhost = host.replacen("127.0.0.1", "localhost", 1);
    let local_origin = origin.replacen("127.0.0.1", "localhost", 1);
    if header_host != Some(host)
        && header_host != Some(localhost.as_str())
        && !(host == "127.0.0.1"
            && matches!(header_host, Some("127.0.0.1:80" | "localhost:80")))
    {
        return Err("Use the loopback address shown by swarm");
    }
    if header_origin.is_some_and(|value| value != origin && value != local_origin.as_str()) {
        return Err("Cross-origin requests are forbidden");
    }
    let length = length
        .map(|value| {
            if value.is_empty() || !value.bytes().all(|byte| byte.is_ascii_digit()) {
                return Err("Invalid Content-Length");
            }
            value.parse::<usize>().map_err(|_| "Invalid Content-Length")
        })
        .transpose()?;
    if length.is_some_and(|value| value > BODY_LIMIT) {
        return Err("Request body exceeds 256 KiB");
    }
    let json = content_type.is_some_and(|value| {
        let media = value.split_once(';').map_or(value, |(media, _)| media);
        media.trim().eq_ignore_ascii_case("application/json")
    });
    Ok(Request { method, target, json, length })
}

fn read_chunk(
    socket: &mut TcpStream,
    buffer: &mut [u8],
    shutdown: &AtomicBool,
    deadline: Instant,
) -> io::Result<usize> {
    let remaining = deadline.saturating_duration_since(Instant::now());
    if shutdown.load(Ordering::Acquire) || remaining.is_zero() {
        return Err(io::Error::new(io::ErrorKind::TimedOut, "HTTP request deadline"));
    }
    socket.set_read_timeout(Some(remaining))?;
    let count = socket.read(buffer)?;
    if count == 0 {
        return Err(io::Error::new(io::ErrorKind::UnexpectedEof, "Incomplete HTTP request"));
    }
    Ok(count)
}

fn connection(
    mut socket: TcpStream,
    runtime: &RuntimeHandle,
    shutdown: &AtomicBool,
    host: &str,
    origin: &str,
) -> io::Result<()> {
    socket.set_nonblocking(false)?;
    socket.set_write_timeout(Some(REQUEST_TIMEOUT))?;
    let deadline = Instant::now() + REQUEST_TIMEOUT;
    let mut buffer = [0; 4096];
    let mut header = Vec::new();
    let end = loop {
        let count = read_chunk(&mut socket, &mut buffer, shutdown, deadline)?;
        let scan_start = header.len().saturating_sub(3);
        header.extend_from_slice(&buffer[..count]);
        if let Some(offset) = header[scan_start..].windows(4).position(|part| part == b"\r\n\r\n") {
            break scan_start + offset;
        }
        if header.len() >= HEADER_LIMIT {
            return error_response(
                &mut socket,
                "431 Request Header Fields Too Large",
                "Headers exceed 16 KiB",
            );
        }
    };
    if end >= HEADER_LIMIT {
        return error_response(
            &mut socket,
            "431 Request Header Fields Too Large",
            "Headers exceed 16 KiB",
        );
    }
    let request = match request_header(&header[..end], host, origin) {
        Ok(request) => request,
        Err(message) => return error_response(&mut socket, "400 Bad Request", message),
    };
    let initial_body = &header[end + 4..];
    if initial_body.len() > request.length.unwrap_or_default() {
        return error_response(&mut socket, "400 Bad Request", "Unexpected bytes after request");
    }
    if request.method == "GET" && request.length.is_some_and(|length| length != 0) {
        return error_response(&mut socket, "400 Bad Request", "GET requests cannot have a body");
    }
    match (request.method, request.target) {
        ("GET", "/") => response(&mut socket, "200 OK", "text/html; charset=utf-8", HTML),
        ("GET", "/api/health") => json_response(
            &mut socket,
            "200 OK",
            &json::object([
                ("orc", Value::Bool(true)),
                ("server_pid", json::of(&std::process::id())),
            ]),
        ),
        ("GET", "/api/state") => json_response(&mut socket, "200 OK", &runtime.state()),
        ("GET", "/events") => stream_events(&mut socket, runtime, shutdown),
        ("POST", target) if action_path(target) => {
            let Some(length) = request.length else {
                return error_response(
                    &mut socket,
                    "411 Length Required",
                    "Content-Length is required",
                );
            };
            if !request.json {
                return error_response(
                    &mut socket,
                    "415 Unsupported Media Type",
                    "Send application/json",
                );
            }
            let mut body = Vec::with_capacity(length);
            body.extend_from_slice(initial_body);
            while body.len() < length {
                let available = (length - body.len()).min(buffer.len());
                let count = read_chunk(&mut socket, &mut buffer[..available], shutdown, deadline)?;
                body.extend_from_slice(&buffer[..count]);
            }
            match json::parse_bytes(&body) {
                Ok(value) => match runtime.action(target, &value) {
                    Ok(result) => json_response(&mut socket, "200 OK", &result),
                    Err(message) => error_response(&mut socket, "400 Bad Request", &message),
                },
                Err(error) => error_response(&mut socket, "400 Bad Request", &error.to_string()),
            }
        }
        (_, "/" | "/api/health" | "/api/state" | "/events") => {
            error_response(&mut socket, "405 Method Not Allowed", "Expected GET")
        }
        (_, target) if action_path(target) => {
            error_response(&mut socket, "405 Method Not Allowed", "Expected POST")
        }
        _ => error_response(&mut socket, "404 Not Found", "Unknown route"),
    }
}

fn action_path(path: &str) -> bool {
    matches!(
        path,
        "/api/steer"
            | "/api/escalate"
            | "/api/pivot"
            | "/api/kill"
            | "/api/forbid"
            | "/api/validate"
            | "/api/plan"
            | "/api/run"
            | "/api/restart"
    )
}

fn stream_events(
    socket: &mut TcpStream,
    runtime: &RuntimeHandle,
    shutdown: &AtomicBool,
) -> io::Result<()> {
    let subscriber = runtime.subscribe();
    write!(socket, "HTTP/1.1 200 OK\r\nContent-Type: text/event-stream\r\n{SECURITY_HEADERS}\r\n")?;
    while !shutdown.load(Ordering::Acquire) {
        match subscriber.recv_timeout(HEARTBEAT) {
            Ok(snapshot) => write!(socket, "data: {snapshot}\n\n")?,
            Err(RecvTimeoutError::Timeout) => socket.write_all(b": heartbeat\n\n")?,
            Err(RecvTimeoutError::Disconnected) => break,
        }
    }
    Ok(())
}

fn response(
    socket: &mut TcpStream,
    status: &str,
    content_type: &str,
    body: &str,
) -> io::Result<()> {
    write!(
        socket,
        "HTTP/1.1 {status}\r\nContent-Type: {content_type}\r\nContent-Length: {}\r\n{SECURITY_HEADERS}\r\n",
        body.len()
    )?;
    socket.write_all(body.as_bytes())
}

fn json_response(socket: &mut TcpStream, status: &str, body: &json::Value) -> io::Result<()> {
    response(socket, status, JSON, &json::to_string(body))
}

fn error_response(socket: &mut TcpStream, status: &str, message: &str) -> io::Result<()> {
    json_response(socket, status, &json::object([("error", json::text(message))]))
}

const HTML: &str = include_str!("control_plane.html");

pub(super) fn dashboard_html() -> &'static str {
    HTML
}

pub(super) fn dashboard_url(port: u16) -> String {
    format!("http://127.0.0.1:{port}/")
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum HostOs {
    MacOs,
    Linux,
    Windows,
}

impl HostOs {
    pub(super) const fn current() -> Self {
        #[cfg(target_os = "macos")]
        {
            Self::MacOs
        }
        #[cfg(target_os = "windows")]
        {
            Self::Windows
        }
        #[cfg(not(any(target_os = "macos", target_os = "windows")))]
        {
            Self::Linux
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct BrowserCommand {
    pub(super) program: &'static str,
    pub(super) args: Vec<String>,
}

/// Pure OS-to-browser command selector (sans-IO, never spawns a process).
pub(super) fn browser_open_command(os: HostOs, url: &str) -> BrowserCommand {
    match os {
        HostOs::MacOs => BrowserCommand { program: "open", args: vec![url.to_owned()] },
        HostOs::Linux => BrowserCommand { program: "xdg-open", args: vec![url.to_owned()] },
        HostOs::Windows => BrowserCommand {
            program: "cmd",
            args: vec![
                String::from("/c"),
                String::from("start"),
                String::new(),
                url.to_owned(),
            ],
        },
    }
}

pub(super) fn open_in_browser(url: &str) -> Result<(), String> {
    let spec = browser_open_command(HostOs::current(), url);
    Command::new(spec.program)
        .args(&spec.args)
        .stdin(Stdio::null())
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .spawn()
        .map(|_| ())
        .map_err(|err| format!("launch browser ({}): {err}", spec.program))
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum DashboardProbe {
    OrcRunning { url: String, port: u16, pid: Option<u32> },
    NotListening,
    OccupiedByOther(String),
}

/// Probes `127.0.0.1:<port>/api/health` with bounded timeouts and read size to distinguish
/// a live `.orc` dashboard server from a free port or an unrelated listener.
pub(super) fn probe_dashboard(port: u16) -> DashboardProbe {
    if port == 0 {
        return DashboardProbe::NotListening;
    }
    let addr = SocketAddr::from((Ipv4Addr::LOCALHOST, port));
    let mut stream = match TcpStream::connect_timeout(&addr, PROBE_CONNECT_TIMEOUT) {
        Ok(stream) => stream,
        Err(_) => return DashboardProbe::NotListening,
    };
    if stream.set_read_timeout(Some(PROBE_IO_TIMEOUT)).is_err()
        || stream.set_write_timeout(Some(PROBE_IO_TIMEOUT)).is_err()
    {
        return DashboardProbe::OccupiedByOther(format!(
            "failed to configure probe socket for 127.0.0.1:{port}"
        ));
    }
    if write!(
        stream,
        "GET /api/health HTTP/1.1\r\nHost: 127.0.0.1:{port}\r\nConnection: close\r\n\r\n"
    )
    .is_err()
    {
        return DashboardProbe::OccupiedByOther(format!(
            "port 127.0.0.1:{port} closed before accepting HTTP probe"
        ));
    }
    let mut bytes = Vec::new();
    if stream.take(PROBE_BODY_LIMIT as u64).read_to_end(&mut bytes).is_err() {
        return DashboardProbe::OccupiedByOther(format!(
            "port 127.0.0.1:{port} did not return a valid .orc dashboard response"
        ));
    }
    let Ok(text) = std::str::from_utf8(&bytes) else {
        return DashboardProbe::OccupiedByOther(format!(
            "port 127.0.0.1:{port} returned non-UTF-8 data"
        ));
    };
    let Some((headers, body)) = text.split_once("\r\n\r\n") else {
        return DashboardProbe::OccupiedByOther(format!(
            "port 127.0.0.1:{port} did not speak HTTP/1.1"
        ));
    };
    if !headers.starts_with("HTTP/1.1 200") {
        return DashboardProbe::OccupiedByOther(format!(
            "port 127.0.0.1:{port} returned {}",
            headers.lines().next().unwrap_or("non-200 status")
        ));
    }
    let Ok(value) = json::parse(body) else {
        return DashboardProbe::OccupiedByOther(format!(
            "port 127.0.0.1:{port} returned non-JSON on /api/health"
        ));
    };
    if value.get("orc").and_then(Value::as_bool) != Some(true) {
        return DashboardProbe::OccupiedByOther(format!(
            "port 127.0.0.1:{port} is serving another HTTP app on /api/health"
        ));
    }
    let pid = value
        .get("server_pid")
        .and_then(Value::as_u64)
        .and_then(|v| u32::try_from(v).ok());
    DashboardProbe::OrcRunning { url: dashboard_url(port), port, pid }
}
