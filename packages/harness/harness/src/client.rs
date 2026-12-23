//! `harness` client: talks to harnessd (starting it if needed), shows the session tree, and
//! attaches to a session with raw passthrough. Ctrl-] inside a session returns to the tree.
use crate::err::{Context, Error, Result};
use crate::frame_io;
use crate::paths;
use crate::proto::{self, Down, H, Reply, Request, SessionInfo, Up};
use harness_proto::frame::{T_CBOR, T_DATA};
use std::io::Write;
use core::time::Duration;
use blaze_tasks::{Turn, Winner::{First, Second}};
use blaze_tasks::net::UnixStream;
use blaze_tasks::sync::mpsc;

pub const DETACH: u8 = 0x1d; // Ctrl-]

mod tty;

/// Request/response connection to the daemon. Its messages are held in `a`.
pub struct Ctl {
    stream: UnixStream,
    a: H,
}

impl Ctl {
    pub async fn connect(a: H) -> Result<Self> {
        let mut stream = ensure_daemon().await?;
        hello(&mut stream, a).await?;
        Ok(Self { stream, a })
    }

    /// One request and its reply (a refusal as the error it names).
    pub async fn req(&mut self, r: Request) -> Result<Reply> {
        let a = self.a;
        send(&mut self.stream, &Up::Req(r), a).await?;
        match recv(&mut self.stream, a).await? {
            Down::Reply(reply) => Ok(reply),
            Down::Error { error } => Err(Error::msg(proto::owned(&error))),
            m @ (Down::Hello { .. } | Down::Exit { .. } | Down::Changed { .. } | Down::Ui { .. }) => {
                Err(Error::msg(format!("harnessd answered a request with {}", proto::describe(&m, a))))
            }
        }
    }

    /// `list`'s sessions.
    pub async fn list(&mut self, all: bool, chats: bool) -> Result<proto::List<SessionInfo>> {
        let reply = self.req(Request::List { all, chats }).await?;
        let Reply::Sessions { sessions, .. } = reply else {
            return Err(Error::msg(format!("harnessd answered list with {}", proto::describe(&reply, self.a))))
        };
        Ok(sessions)
    }

    /// A request whose reply is an open record (runs, objects), in `self.a`.
    pub async fn record(&mut self, r: Request) -> Result<proto::Value> {
        match self.req(r).await? {
            Reply::Record(m) => Ok(proto::Value::Map(m)),
            Reply::Ok => Ok(blaze_data::value!(in self.a; {"ok": true})),
            r @ (Reply::Spawned { .. } | Reply::Sessions { .. } | Reply::Daemon { .. } | Reply::Last { .. }
                | Reply::Screen { .. } | Reply::Attached { .. } | Reply::Watching | Reply::Listening
                | Reply::Browser { .. } | Reply::Github { .. } | Reply::GithubChecks { .. } | Reply::Page { .. }
                | Reply::Aside { .. }) => Err(Error::msg(format!("harnessd answered with {} where a record belongs", proto::describe(&r, self.a)))),
        }
    }
}

/// One message to the daemon, its bytes in `a`.
pub async fn send<W: blaze_tasks::io::AsyncWrite + Unpin>(w: &mut W, m: &Up, a: H) -> Result<()> {
    frame_io::write(w, T_CBOR, proto::encode(m, a).as_slice(), a).await?;
    Ok(())
}

/// The daemon's next message (a T_CBOR frame), read into `a`.
pub async fn recv<R: blaze_tasks::io::AsyncRead + Unpin>(r: &mut R, a: H) -> Result<Down> {
    let (t, payload) = frame_io::read(r, a).await?.ok_or_else(|| Error::msg("harnessd closed the connection"))?;
    if t != T_CBOR {
        return Err(Error::msg(format!("harnessd sent a frame of type {t} where a message (type {T_CBOR}) belongs")));
    }
    decode_down(payload.as_slice(), a)
}

fn decode_down(payload: &[u8], a: H) -> Result<Down> {
    proto::decode::<Down>(payload, a).context("harnessd sent a message")
}

/// How long a daemon has to answer the hello.
pub const HELLO_WAIT: Duration = Duration::from_secs(3);

/// A daemon that took the connection but did not answer the hello in [`HELLO_WAIT`]: most likely an older one that
/// predates the CBOR hello. Named by its pid (the socket's peer credentials) and socket.
#[derive(Debug)]
pub struct NoHello {
    pub pid: Option<i32>,
    pub sock: std::path::PathBuf,
}

impl core::fmt::Display for NoHello {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        let pid = self.pid.map_or("unknown".to_owned(), |p| p.to_string());
        write!(
            f,
            "harnessd (pid {pid}, socket {}) did not answer the hello within {}s: it is likely an older daemon that does not speak harness schema {}; run `harness stop` and try again",
            self.sock.display(),
            HELLO_WAIT.as_secs(),
            harness_proto::SCHEMA
        )
    }
}

impl core::error::Error for NoHello {}

/// Open a connection: this client's hello, and the daemon's (an error naming both schemas when they differ), within
/// [`HELLO_WAIT`] ([`NoHello`] past it). The messages are held in `a`.
pub async fn hello(s: &mut UnixStream, a: H) -> Result<()> {
    send(s, &Up::Hello { schema: harness_proto::SCHEMA }, a).await?;
    let answer = match blaze_tasks::time::timeout(HELLO_WAIT, recv(s, a)).await {
        Ok(answer) => answer?,
        Err(_) => return Err(NoHello { pid: Some(s.peer_pid().context("read daemon peer credentials")?), sock: paths::sock() }.into()),
    };
    match answer {
        Down::Hello { schema, .. } if schema == harness_proto::SCHEMA => Ok(()),
        Down::Hello { schema, .. } => Err(Error::msg(format!("harnessd speaks harness schema {schema}, this client {}", harness_proto::SCHEMA))),
        Down::Error { error } => Err(Error::msg(format!("harnessd refused the connection: {error}"))),
        m @ (Down::Reply(_) | Down::Exit { .. } | Down::Changed { .. } | Down::Ui { .. }) => {
            Err(Error::msg(format!("harnessd answered the hello with {}", proto::describe(&m, a))))
        }
    }
}

/// Only a missing or stale socket means the daemon can be treated as absent.
async fn connect_daemon(sock: &std::path::Path) -> Result<Option<UnixStream>> {
    use std::io::ErrorKind;
    loop {
        match UnixStream::connect(sock).await {
            Ok(stream) => return Ok(Some(stream)),
            Err(e) if e.kind() == ErrorKind::Interrupted => continue,
            Err(e) if matches!(e.kind(), ErrorKind::NotFound | ErrorKind::ConnectionRefused) => return Ok(None),
            Err(e) => return Err(Error::msg(format!("connect {}: {e}", sock.display()))),
        }
    }
}

/// Stop the daemon: `shutdown` (it kills every session first). A daemon this client cannot speak to (no hello in
/// [`HELLO_WAIT`], or another schema's) is sent SIGTERM, by the pid its socket's peer credentials name, and waited for
/// a few seconds. The messages are held in `a`.
pub async fn stop(a: H) -> Result<()> {
    let sock = paths::sock();
    let Some(mut s) = connect_daemon(&sock).await? else {
        println!("harnessd is not running (nothing listens at {})", sock.display());
        return Ok(());
    };
    let refused = match hello(&mut s, a).await {
        Ok(()) => {
            // Shutdown exits without a reply. Only a clean frame boundary counts as EOF.
            send(&mut s, &Up::Req(Request::Shutdown), a).await?;
            return match frame_io::read(&mut s, a).await? {
                None => Ok(()),
                Some((T_CBOR, payload)) => match decode_down(payload.as_slice(), a)? {
                    Down::Error { error } => Err(Error::msg(format!("shutting down harnessd: {error}"))),
                    m @ (Down::Reply(_) | Down::Hello { .. } | Down::Exit { .. } | Down::Changed { .. } | Down::Ui { .. }) => {
                        Err(Error::msg(format!("unexpected shutdown response: {}", proto::describe(&m, a))))
                    }
                },
                Some((tag, _)) => Err(Error::msg(format!("unexpected shutdown frame {tag}"))),
            };
        }
        Err(e) => e,
    };
    let pid = s.peer_pid().context("read daemon peer credentials")?;
    let peer = crate::daemon::SignalTarget::Process(u32::try_from(pid).context("invalid daemon pid")?);
    if let Err(e) = peer.send(blaze_sys::posix::signal::SIGTERM) {
        return Err(refused.context(format!("stopping harnessd pid {pid} ({}): SIGTERM failed: {e}", sock.display())));
    }
    for _ in 0..60 {
        if let Err(e) = peer.send(0) {
            if e.raw_os_error() != Some(i32::from(blaze_sys::Errno::Srch.raw())) {
                return Err(refused.context(format!("checking harnessd pid {pid}: {e}")));
            }
            println!("stopped harnessd pid {pid} with SIGTERM ({refused:#})");
            return Ok(());
        }
        blaze_tasks::time::sleep(Duration::from_millis(50)).await;
    }
    Err(Error::msg(format!("harnessd pid {pid} ({}) is still running 3s after SIGTERM; kill it with `kill -9 {pid}`", sock.display())))
}

/// Connect to harnessd, starting it detached (own session, log file) if nothing is listening.
pub async fn ensure_daemon() -> Result<UnixStream> {
    let sock = paths::sock();
    if let Some(s) = connect_daemon(&sock).await? {
        return Ok(s);
    }
    std::fs::create_dir_all(paths::home())?;
    let log = std::fs::OpenOptions::new().create(true).append(true).open(paths::log())?;
    let mut cmd = std::process::Command::new(std::env::current_exe()?);
    cmd.arg("daemon").stdin(std::process::Stdio::null()).stdout(log.try_clone()?).stderr(log);
    // SAFETY: the child hook captures nothing and calls only async-signal-safe
    // setsid (no pointer arguments). On failure it copies errno directly into
    // an OS error without formatting, allocation, locking or unwinding.
    unsafe {
        use std::os::unix::process::CommandExt;
        cmd.pre_exec(|| {
            blaze_sys::posix::thread::new_session()
                .map(|_| ())
                .map_err(|error| std::io::Error::from_raw_os_error(i32::from(error.raw())))
        });
    }
    let mut child = cmd.spawn().context("start harnessd")?;
    blaze_tasks::task::try_spawn_blocking(move || {
        if let Err(e) = child.wait() {
            eprintln!("waiting for harnessd: {e}");
        }
    })?;
    for _ in 0..100 {
        blaze_tasks::time::sleep(Duration::from_millis(50)).await;
        if let Some(s) = connect_daemon(&sock).await? {
            return Ok(s);
        }
    }
    Err(Error::msg(format!("harnessd did not start; see {}", paths::log().display())))
}

pub fn terminal_size() -> Result<(u16, u16)> {
    tty::size()
}

fn term_size() -> (u16, u16) {
    terminal_size().unwrap_or((120, 40))
}

fn switch_screen(mut out: impl Write, command: &[u8]) -> Result<()> {
    out.write_all(command)?;
    out.flush()?;
    Ok(())
}

const ENTER: &[u8] = b"\x1b[?1049h";
const LEAVE: &[u8] = b"\x1b[?1049l";

/// Terminal modes a session may have switched on; undone when we leave it.
const RESET_MODES: &[u8] = b"\x1b[0m\x1b[?25h\x1b[?1000l\x1b[?1002l\x1b[?1003l\x1b[?1006l\x1b[?2004l\x1b[?1004l\x1b[<u\x1b[>4;0m";

enum AttachEnd {
    Detached,
    Exited(i32),
}

struct Ui {
    ctl: Ctl,
    keys: mpsc::Receiver<Vec<u8>>,
    terminal: blaze_sys::Fd,
    cwd: String,
}

/// The terminal UI; every message is held in `a`.
pub async fn run(spawn: Option<(String, Vec<String>)>, a: H) -> Result<()> {
    let mut ctl = Ctl::connect(a).await?;
    let cwd = std::env::current_dir()?.display().to_string();
    let mut target = match &spawn {
        Some((kind, args)) => {
            let (cols, rows) = term_size();
            let r = ctl.req(spawn_req(kind, args, &cwd, cols, rows, a)).await?;
            let Reply::Spawned { id } = r else { return Err(Error::msg(format!("harnessd answered spawn with {}", proto::describe(&r, a)))) };
            Some(id)
        }
        None => {
            let reply = ctl.req(Request::Last).await?;
            let Reply::Last { id } = reply else { return Err(Error::msg(format!("harnessd answered last with {}", proto::describe(&reply, a)))) };
            id
        },
    };

    // One reader owns stdin for the whole run; tree mode and attach mode both consume its bytes.
    // At most 64 KiB queued while the UI waits on the daemon.
    let (ktx, keys) = mpsc::channel(16);
    std::thread::spawn(move || {
        use std::io::Read;
        let mut stdin = std::io::stdin();
        let mut buf = [0u8; 4096];
        loop {
            let n = match stdin.read(&mut buf) {
                Ok(0) => break,
                Ok(n) => n,
                Err(e) if e.kind() == std::io::ErrorKind::Interrupted => continue,
                Err(e) => {
                    eprintln!("reading terminal input: {e}");
                    break;
                }
            };
            let Some(input) = buf.get(..n) else {
                eprintln!("reading terminal input: invalid byte count {n}");
                break;
            };
            if ktx.blocking_send(input.to_vec()).is_err() {
                break;
            }
        }
    });
    let terminal = tty::controlling_terminal()?;
    let fd = terminal.as_ref().map_or(blaze_sys::Fd::new(0), |tty| tty.fd());
    let saved = tty::enter(fd)?;
    let mut ui = Ui { ctl, keys, terminal: fd, cwd };
    let mut result = async {
        switch_screen(std::io::stdout(), ENTER)?;
        let mut status = String::new();
        loop {
            if let Some(id) = target.take() {
                match attach(&mut ui, id).await {
                    Ok(AttachEnd::Detached) => status = format!("detached from #{id}"),
                    Ok(AttachEnd::Exited(code)) => status = format!("#{id} exited ({code})"),
                    Err(e) => status = format!("attach #{id}: {e:#}"),
                }
                let mut out = std::io::stdout();
                out.write_all(RESET_MODES)?;
                switch_screen(out, ENTER)?;
            }
            match tree(&mut ui, &mut status).await? {
                Some(id) => target = Some(id),
                None => return Ok::<_, Error>(()),
            }
        }
    }
    .await;
    let mut out = std::io::stdout();
    // Attempt every restoration even if entering the alternate screen failed.
    for (action, restored) in [
        ("reset terminal modes", out.write_all(RESET_MODES).map_err(Error::from)),
        ("leave alternate screen", switch_screen(out, LEAVE)),
        ("disable raw mode", blaze_sys::tty::set_termios(fd, &saved).map_err(Error::from)),
    ] {
        if let Err(e) = restored {
            result = Err(match result {
                Ok(()) => Error::msg(format!("{action}: {e}")),
                Err(prior) => Error::msg(format!("{prior}; {action}: {e}")),
            });
        }
    }
    result
}

async fn attach(ui: &mut Ui, id: u64) -> Result<AttachEnd> {
    let a = ui.ctl.a;
    let mut stream = UnixStream::connect(paths::sock()).await?;
    hello(&mut stream, a).await?;
    let (cols, rows) = term_size();
    send(&mut stream, &Up::Req(Request::Attach { id, cols: Some(cols), rows: Some(rows), events: false }), a).await?;
    match recv(&mut stream, a).await? {
        Down::Reply(reply) => {
            if !matches!(reply, Reply::Attached { .. }) {
                return Err(Error::msg(format!("harnessd answered attach with {}", proto::describe(&Down::Reply(reply), a))))
            }
        }
        Down::Error { error } => return Err(Error::msg(proto::owned(&error))),
        m @ (Down::Hello { .. } | Down::Exit { .. } | Down::Changed { .. } | Down::Ui { .. }) => {
            return Err(Error::msg(format!("harnessd answered attach with {}", proto::describe(&m, a))))
        }
    }
    let (mut r, mut w) = stream.into_split();
    let mut stdout = std::io::stdout();
    stdout.write_all(b"\x1b[0m\x1b[H\x1b[2J")?;
    // Frames arrive through a channel so the selection below stays cancel-safe.
    // A frame can be MAX_FRAME bytes. Backpressure the socket behind slow stdout.
    let (tx, mut frames) = mpsc::channel(1);
    let pump = blaze_tasks::spawn(async move {
        while let Ok(slot) = tx.reserve().await {
            match frame_io::read(&mut r, a).await {
                Ok(Some(f)) => slot.send(Ok(f)),
                Ok(None) => break,
                Err(e) => {
                    slot.send(Err(e));
                    break;
                }
            }
        }
    });
    let _abort = AbortOnDrop(pump);
    let mut size = (cols, rows);
    let mut resize = blaze_tasks::time::interval(Duration::from_millis(50));
    let mut input = Turn::default();
    let mut output = Turn::default();
    loop {
        match output.select(frames.recv(), input.select(ui.keys.recv(), resize.tick())).await {
            First(f) => match f.transpose()? {
                Some((T_DATA, b)) => { stdout.write_all(b.as_slice())?; stdout.flush()?; }
                Some((T_CBOR, b)) => {
                    let message = decode_down(b.as_slice(), a)?;
                    let Down::Exit { code } = message else {
                        return Err(Error::msg(format!("harnessd sent {} on an attach stream", proto::describe(&message, a))))
                    };
                    return Ok(AttachEnd::Exited(code));
                },
                Some((t, _)) => return Err(Error::msg(format!("harnessd sent a frame of type {t} on a terminal attach stream"))),
                None => return Err(Error::msg("daemon closed the attach stream")),
            },
            Second(First(k)) => {
                let k = k.ok_or_else(|| Error::msg("stdin closed"))?;
                if let Some(pos) = k.iter().position(|&b| b == DETACH) {
                    if pos > 0 {
                        let input = k.get(..pos).ok_or_else(|| Error::msg(format!("invalid terminal detach position {pos}")))?;
                        frame_io::write(&mut w, T_DATA, input, a).await?;
                    }
                    send(&mut w, &Up::Detach, a).await?;
                    return Ok(AttachEnd::Detached);
                }
                frame_io::write(&mut w, T_DATA, &k, a).await?;
            }
            Second(Second(_)) => {
                let blaze_sys::WindowSize { cols, rows } = blaze_sys::tty::get_winsize(ui.terminal)?;
                if size == (cols, rows) {
                    continue;
                }
                size = (cols, rows);
                send(&mut w, &Up::Resize { cols, rows }, a).await?;
            }
        }
    }
}

/// A `spawn` of `kind` in its terminal UI, in `a`.
fn spawn_req(kind: &str, args: &[String], cwd: &str, cols: u16, rows: u16, a: H) -> Request {
    Request::Spawn {
        kind: proto::text(kind, a),
        args: proto::texts(args, a),
        parent: None,
        cwd: Some(proto::text(cwd, a)),
        prompt: None,
        name: None,
        cols: Some(cols),
        rows: Some(rows),
        mode: Some(proto::text("tui", a)),
        model: None,
        effort: None,
    }
}

/// Sessions in tree order: (session, depth).
fn ordered(list: &[SessionInfo]) -> Vec<(&SessionInfo, usize)> {
    let ids: std::collections::HashSet<u64> = list.iter().map(|s| s.id).collect();
    let parent = |s: &SessionInfo| s.parent.filter(|p| ids.contains(p));
    fn walk<'a>(
        list: &'a [SessionInfo], p: Option<u64>, depth: usize, parent: &dyn Fn(&SessionInfo) -> Option<u64>,
        out: &mut Vec<(&'a SessionInfo, usize)>,
    ) {
        for s in list.iter().filter(|s| parent(s) == p) {
            out.push((s, depth));
            walk(list, Some(s.id), depth + 1, parent, out);
        }
    }
    let mut out = Vec::new();
    walk(list, None, 0, &parent, &mut out);
    out
}

fn age(ms: u64) -> String {
    let now = crate::runs::now_ms();
    let s = now.saturating_sub(ms) / 1000;
    match s {
        0..60 => format!("{s}s"),
        60..3600 => format!("{}m", s / 60),
        3600..86400 => format!("{}h", s / 3600),
        _ => format!("{}d", s / 86400),
    }
}

pub fn tree_lines(list: &[SessionInfo]) -> Vec<(u64, String, bool)> {
    ordered(list)
        .into_iter()
        .map(|(s, depth)| {
            let indent = if depth == 0 { String::new() } else { format!("{}└ ", "  ".repeat(depth - 1)) };
            let lost = s.status.as_deref() == Some("lost");
            let state = match s.exit {
                Some(c) => format!("exit {c}"),
                None if lost => "lost".into(), // the daemon stopped while it ran
                None if s.attached > 0 => "attached".into(),
                None => "running".into(),
            };
            (
                s.id,
                // What the person renamed it to, else its automatic title.
                format!(
                    "{indent}#{} {:<6} {:<9} {:>4}  {}",
                    s.id,
                    s.kind.as_str(),
                    state,
                    age(s.created_ms.unwrap_or(0)),
                    s.label.as_deref().unwrap_or(s.title.as_str())
                ),
                s.exit.is_some() || lost,
            )
        })
        .collect()
}

/// Tree view. Returns the session to attach to, or None to quit.
async fn tree(ui: &mut Ui, status: &mut String) -> Result<Option<u64>> {
    let result = tree_loop(ui, status).await;
    switch_screen(std::io::stdout(), b"\x1b[?25h")?;
    result
}

async fn tree_loop(ui: &mut Ui, status: &mut String) -> Result<Option<u64>> {
    use blaze_terminal_list::{Item, Motion, Screen, Style, View};
    let a = ui.ctl.a;
    let mut state = View::default();
    state.navigate(Motion::First);
    let mut old_size = None;
    let mut previous = proto::Str::new_in(a);
    let mut frame = proto::Str::new_in(a);
    let mut changes = proto::Str::new_in(a);
    let mut tick = blaze_tasks::time::interval(Duration::from_millis(1000));
    let mut resize = blaze_tasks::time::interval(Duration::from_millis(50));
    let mut refresh = Turn::default();
    let mut input = Turn::default();
    loop {
        let list = ui.ctl.list(false, false).await?;
        let rows = tree_lines(list.as_slice());
        let (cols, height) = terminal_size()?;
        let count = blaze_own::text::format(a, format_args!("  {} sessions", rows.len()));
        let screen = Screen {
            cols,
            rows: height,
            header: &[&[
                Item { label: "harness", style: Style::Bold },
                Item { label: count.as_str(), style: Style::Dim },
            ], &[]],
            footer: &[
                &[Item { label: status.as_str(), style: Style::Yellow }],
                &[Item { label: "enter attach · c claude · x codex · u cursor · s shell · d kill · D remove · q quit (sessions keep running)", style: Style::Dim }],
                &[Item { label: "inside a session: ctrl-] back to this tree", style: Style::Dim }],
            ],
            empty: Item { label: "no sessions yet: press c for claude, x for codex, u for cursor, s for a shell", style: Style::Dim },
        };
        frame.truncate(0);
        screen.render(&mut frame, &mut state, &rows, |(_, label, dead)| Item {
            label: label.as_str(),
            style: if *dead { Style::Dim } else { Style::Plain },
        })?;
        let same_size = old_size == Some((cols, height));
        changes.truncate(0);
        blaze_terminal_list::update(&mut changes, same_size.then_some(previous.as_str()), frame.as_str())?;
        switch_screen(std::io::stdout(), changes.as_bytes())?;
        core::mem::swap(&mut frame, &mut previous);
        old_size = Some((cols, height));
        let key = loop {
            match input.select(ui.keys.recv(), refresh.select(tick.tick(), resize.tick())).await {
                First(k) => break Some(k.ok_or_else(|| Error::msg("stdin closed"))?),
                Second(First(_)) => break None,
                Second(Second(_)) => {
                    let size = blaze_sys::tty::get_winsize(ui.terminal)?;
                    if (size.cols, size.rows) != (cols, height) {
                        break None;
                    }
                }
            }
        };
        let Some(key) = key else { continue };
        let sel_id = state.selected().and_then(|i| rows.get(i)).map(|r| r.0);
        let spawn = |kind: &str| spawn_req(kind, &[], &ui.cwd, term_size().0, term_size().1, a);
        match key.as_slice() {
            b"q" | b"\x03" => return Ok(None),
            b"j" | b"\x1b[B" | b"\x1bOB" => state.navigate(Motion::Next),
            b"k" | b"\x1b[A" | b"\x1bOA" => state.navigate(Motion::Previous),
            b"g" => state.navigate(Motion::First),
            b"G" => state.navigate(Motion::Last),
            b"\r" | b"\n" => {
                if let Some(id) = sel_id {
                    return Ok(Some(id));
                }
            }
            b"c" | b"x" | b"u" | b"s" => {
                let kind = match key.as_slice() { b"c" => "claude", b"x" => "codex", b"u" => "cursor", _ => "shell" };
                match ui.ctl.req(spawn(kind)).await {
                    Ok(reply) => {
                        if let Reply::Spawned { id } = reply {
                            return Ok(Some(id));
                        }
                        *status = format!("spawn {kind}: harnessd answered {}", proto::describe(&reply, a));
                    }
                    Err(e) => *status = format!("spawn {kind}: {e:#}"),
                }
            }
            b"d" => {
                if let Some(id) = sel_id {
                    ui.ctl.req(Request::Kill { id }).await?;
                    *status = format!("killed #{id}");
                }
            }
            b"D" => {
                if let Some(id) = sel_id {
                    ui.ctl.req(Request::Forget { id }).await?;
                    *status = format!("removed #{id}");
                }
            }
            _ => {}
        }
    }
}

struct AbortOnDrop(blaze_tasks::task::JoinHandle<()>);
impl Drop for AbortOnDrop {
    fn drop(&mut self) {
        self.0.abort();
    }
}
