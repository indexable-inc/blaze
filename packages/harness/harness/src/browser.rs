//! The harness browser's host (packages/harness/harness-browser/README.md): the embedded Chromium this daemon owns. The
//! first `browser` request starts it, every request answers where it listens ([`Reply::Browser`]), a request after it
//! died starts it again, and the daemon kills it on shutdown. There is no stand-in: when the host cannot start, the
//! request's error says why (the bundle missing, CEF failing), naming the log and the host's own words.
//!
//! One start at a time: a request that comes while another starts the host waits behind it and shares its outcome (the
//! host it started, or the error it got), instead of starting a second one.
use crate::daemon::WatchedChild;
use crate::err::{Context, Error, Result};
use crate::paths;
use crate::proto::{H, Reply, Str};
use crate::sync::Mutex;
use blaze_own::HostPath;
use std::ffi::OsStr;
use std::io::{BufRead, BufReader, Read, Seek, SeekFrom};
use std::os::unix::ffi::OsStrExt;
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Stdio};
use std::sync::mpsc::{RecvTimeoutError, sync_channel};
use std::time::{Duration, Instant};

/// How long the host has to print its ready line after it is started.
const READY_WAIT: Duration = Duration::from_secs(20);
/// The bundle's name, and its executable inside it.
const APP: &str = "Harness Browser.app";
const EXE: &str = "Contents/MacOS/Harness Browser";
/// How the bundle is made (packages/harness/scripts/cef.py).
const BUNDLE: &str = r#"uv run --frozen packages/harness/scripts/cef.py '{"op": "bundle", "profile": "release"}'"#;
/// What the host prints on stdout once it serves its socket and Mach service, or when it cannot start.
const READY: &str = "harness-browser ready pid=";
const FAILED: &str = "harness-browser failed: ";
/// How much of the host's stderr an error quotes.
const TAIL_BYTES: u64 = 4096;

/// The running host.
struct Host {
    child: WatchedChild<Child>,
    /// The pid its ready line said.
    pid: u32,
}

struct State {
    host: Option<Host>,
    /// Starts begun so far, and the last one's error while no host runs: a request that waited behind a start that
    /// failed answers that error.
    starts: u64,
    failed: Option<(u64, String)>,
}

static STATE: Mutex<State> = Mutex::new(State { host: None, starts: 0, failed: None });
/// Held for one start (up to [`READY_WAIT`]); [`STATE`] is held only for its field updates.
static STARTING: Mutex<()> = Mutex::new(());

/// `browser`: this daemon's host, started if it is not running, and where it listens.
///
/// # Errors
/// Why the host is not running: its bundle is missing, it failed or printed no ready line in time (with its words, its
/// stderr's tail and where its log is), or a start this request waited behind failed so. The reply is in `a`.
pub fn request(a: H) -> Result<Reply> {
    let seen = STATE.lock().starts;
    let _one = STARTING.lock();
    let start = {
        let mut st = STATE.lock();
        if let Some(h) = st.host.as_mut() {
            match h.child.0.try_wait() {
                Ok(None) => return reply(h.pid, a),
                Ok(Some(status)) => {
                    eprintln!("harness browser: the host (pid {}) {status} since it last answered; starting it again", h.pid);
                    st.host = None;
                }
                Err(e) => return Err(Error::msg(format!("harness browser: checking whether the host (pid {}) still runs: {e}", h.pid))),
            }
        }
        if let Some((n, error)) = &st.failed {
            if *n > seen {
                return Err(Error::msg(format!("{error}")));
            }
        }
        st.starts += 1;
        st.starts
    };
    match start_host(a) {
        Ok(host) => {
            let pid = host.pid;
            {
                let mut st = STATE.lock();
                st.host = Some(host);
                st.failed = None;
            }
            reply(pid, a)
        }
        Err(e) => {
            STATE.lock().failed = Some((start, format!("{e:#}")));
            Err(e)
        }
    }
}

/// Kill the host, if one runs (the daemon is shutting down). The host also exits by itself when this daemon's pid does.
pub fn stop() {
    let Some(mut h) = STATE.lock().host.take() else { return };
    if let Err(e) = h.child.0.kill() {
        eprintln!("harness browser: killing the host (pid {}): {e}", h.pid);
    }
    if let Err(e) = h.child.0.wait() {
        eprintln!("harness browser: waiting for the host (pid {}): {e}", h.pid);
    }
}

/// `path` as the host spells it, for harness-proto's sans-IO path functions.
fn host_path(path: &Path) -> &HostPath {
    HostPath::from_bytes(path.as_os_str().as_bytes())
}

/// The browser's state directory for the daemon at `home` (harness_proto::browser::dir), its bytes in `a`.
fn browser_dir(home: &Path, a: H) -> PathBuf {
    PathBuf::from(OsStr::from_bytes(harness_proto::browser::dir(host_path(home), a).as_slice()))
}

/// Where the host of this daemon listens, in `a`. A `HARNESS_HOME` that is not UTF-8 cannot be said in a reply (its text
/// is UTF-8), so it is refused, naming the path.
fn reply(pid: u32, a: H) -> Result<Reply> {
    let home = paths::home();
    let dir = harness_proto::browser::dir(host_path(&home), a);
    let dir = core::str::from_utf8(dir.as_slice()).map_err(|e| {
        Error::msg(format!("harness browser: the state directory under HARNESS_HOME {} is not UTF-8 ({e}), so a reply cannot name its socket", home.display()))
    })?;
    let mut sock = Str::try_with_capacity_in(dir.len() + 1 + harness_proto::browser::SOCK.len(), a)?;
    sock.try_push_str(dir)?;
    sock.try_push('/')?;
    sock.try_push_str(harness_proto::browser::SOCK)?;
    Ok(Reply::Browser { pid, sock, service: harness_proto::browser::service_name(host_path(&home), a) })
}

/// The bundle: `$HARNESS_BROWSER_APP`, else `Harness Browser.app` beside this executable (`target/<profile>/`, where
/// cef.py's bundle puts it; one level up for a binary in `target/<profile>/deps`).
fn find_app() -> Result<PathBuf> {
    if let Some(p) = std::env::var_os("HARNESS_BROWSER_APP").map(PathBuf::from) {
        if p.join(EXE).is_file() {
            return Ok(p);
        }
        return Err(Error::msg(format!(
            "harness browser (embedded Chromium): HARNESS_BROWSER_APP is {}, which has no {EXE}; point it at a bundle {BUNDLE} made, or unset it to use the one beside the daemon",
            p.display()
        )));
    }
    let exe = std::env::current_exe()
        .and_then(|e| e.canonicalize())
        .context("harness browser (embedded Chromium): the daemon's own path, to find Harness Browser.app beside it")?;
    let dir = exe.parent().ok_or_else(|| Error::msg(format!("harness browser: the daemon's path {} has no directory", exe.display())))?;
    let mut looked = vec![dir.join(APP)];
    if matches!(dir.file_name().and_then(|n| n.to_str()), Some("deps" | "examples")) {
        if let Some(up) = dir.parent() {
            looked.push(up.join(APP));
        }
    }
    if let Some(found) = looked.iter().find(|p| p.join(EXE).is_file()) {
        return Ok(found.clone());
    }
    let said: Vec<String> = looked.iter().map(|p| p.display().to_string()).collect();
    Err(Error::msg(format!(
        "harness browser (embedded Chromium) is not built: HARNESS_BROWSER_APP is unset and there is no {APP} at {}; build harness-browser \
         (from the repository root: cargo build --release -p harness-browser) and bundle it with {BUNDLE}",
        said.join(" or ")
    )))
}

/// The browser's state directory, 0700 (README: Processes).
fn state_dir(home: &Path, a: H) -> Result<PathBuf> {
    use std::os::unix::fs::PermissionsExt;
    let dir = browser_dir(home, a);
    std::fs::create_dir_all(&dir).with_context(|| format!("harness browser: creating {}", dir.display()))?;
    std::fs::set_permissions(&dir, std::fs::Permissions::from_mode(0o700))
        .with_context(|| format!("harness browser: making {} private (0700)", dir.display()))?;
    Ok(dir)
}

/// Start the host and wait (at most [`READY_WAIT`]) for its ready line.
fn start_host(a: H) -> Result<Host> {
    let home = paths::home();
    let app = find_app()?;
    let exe = app.join(EXE);
    let dir = state_dir(&home, a)?;
    let log = dir.join("cef.log");
    let err_path = dir.join("host.stderr");
    let err_file = std::fs::OpenOptions::new()
        .create(true)
        .append(true)
        .open(&err_path)
        .with_context(|| format!("harness browser: opening {}", err_path.display()))?;
    let err_from = err_file.metadata().map(|m| m.len()).unwrap_or(0);
    let exec = crate::daemon::PTY_EXEC.lock();
    let child = Command::new(&exe)
        .env("HARNESS_HOME", &home)
        .env("HARNESS_DAEMON_PID", std::process::id().to_string())
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(err_file)
        .spawn()
        .with_context(|| format!("harness browser: starting {}", exe.display()))?;
    drop(exec);
    let mut child = WatchedChild(Box::new(child));
    let stdout = child.0.stdout.take().ok_or_else(|| Error::msg(format!("harness browser: {} has no stdout pipe", exe.display())))?;
    let (tx, rx) = sync_channel(1);
    let child_pid = child.0.id();
    std::thread::Builder::new().name("browser-stdout".into()).spawn(move || {
        let mut lines = BufReader::new(stdout).lines();
        while let Some(Ok(line)) = lines.next() {
            // Once the start is over (nobody receives), the host's words go to the daemon's log.
            if let Err(e) = tx.send(line) {
                eprintln!("harness-browser[{child_pid}]: {}", e.0);
            }
        }
    })?;
    let why = |what: String| -> Error {
        Error::msg(format!(
            "harness browser (embedded Chromium) {} {what}; its log is {}{}",
            exe.display(),
            log.display(),
            tail(&err_path, err_from).map(|t| format!(", and its stderr ended:\n{t}")).unwrap_or_default()
        ))
    };
    let deadline = Instant::now() + READY_WAIT;
    loop {
        // A queued diagnostic can satisfy even a zero-duration receive.
        let next = match deadline.checked_duration_since(Instant::now()) {
            Some(left) => rx.recv_timeout(left),
            None => Err(RecvTimeoutError::Timeout),
        };
        match next {
            Ok(line) => {
                if let Some(pid) = line.strip_prefix(READY) {
                    let pid = pid.trim().parse::<u32>().map_err(|e| why(format!("printed a ready line whose pid is not a number ({line:?}: {e})")))?;
                    eprintln!("harness browser: host pid {pid} ready ({})", app.display());
                    return Ok(Host { child, pid });
                }
                if let Some(failed) = line.strip_prefix(FAILED) {
                    drop(child);
                    return Err(why(format!("failed to start: {failed}")));
                }
                eprintln!("harness-browser[{child_pid}]: {line}");
            }
            Err(RecvTimeoutError::Disconnected) => {
                // Closing stdout does not imply exit. Never block waiting for a still-live host here.
                let status = match child.0.try_wait() {
                    Ok(Some(status)) => format!("exited ({status})"),
                    Ok(None) => "closed stdout".to_owned(),
                    Err(e) => format!("could not be waited for ({e})"),
                };
                drop(child);
                return Err(why(format!("{status} before printing `{READY}<n>`")));
            }
            Err(RecvTimeoutError::Timeout) => {
                drop(child);
                return Err(why(format!("printed no `{READY}<n>` line within {} s, so it was killed", READY_WAIT.as_secs())));
            }
        }
    }
}

/// The last [`TAIL_BYTES`] the host wrote to its stderr file after byte `from` (this start's), or None when it wrote none.
fn tail(path: &Path, from: u64) -> Option<String> {
    let mut f = std::fs::File::open(path).ok()?;
    let len = f.metadata().ok()?.len();
    if len <= from {
        return None;
    }
    let start = from.max(len.saturating_sub(TAIL_BYTES));
    f.seek(SeekFrom::Start(start)).ok()?;
    let mut buf = Vec::new();
    // The host can keep appending after metadata() returns.
    f.take(len - start).read_to_end(&mut buf).ok()?;
    let text = String::from_utf8_lossy(&buf).trim().to_owned();
    (!text.is_empty()).then_some(text)
}
