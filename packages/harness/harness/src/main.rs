//! The harness daemon and CLI (packages/harness/README.md). macOS only: every item is gated on it, and off macOS the
//! binary is the stub `main` below, so blaze's workspace check and tests on Linux pass over it (harness-vt, which the
//! daemon's sessions run on, is Apple only).
#![feature(register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#[cfg(target_os = "macos")]
mod archive;
#[cfg(target_os = "macos")]
mod browser;
#[cfg(target_os = "macos")]
mod chat;
#[cfg(target_os = "macos")]
mod client;
#[cfg(target_os = "macos")]
mod db;
#[cfg(target_os = "macos")]
mod err;
#[cfg(target_os = "macos")]
mod json;
#[cfg(target_os = "macos")]
mod messages;
#[cfg(target_os = "macos")]
mod object;
#[cfg(target_os = "macos")]
mod daemon;
#[cfg(target_os = "macos")]
mod frame_io;
#[cfg(target_os = "macos")]
mod github;
#[cfg(target_os = "macos")]
mod inject;
#[cfg(target_os = "macos")]
mod page;
#[cfg(target_os = "macos")]
mod paths;
#[cfg(target_os = "macos")]
mod profiles;
#[cfg(target_os = "macos")]
mod proto;
#[cfg(target_os = "macos")]
mod queries;
#[cfg(target_os = "macos")]
mod runs;
#[cfg(target_os = "macos")]
mod instructions;
#[cfg(target_os = "macos")]
mod skills;
#[cfg(target_os = "macos")]
mod sync;
#[cfg(target_os = "macos")]
mod ui_feed;

#[cfg(target_os = "macos")]
use err::{Error, Result};
#[cfg(target_os = "macos")]
use json::J;
#[cfg(target_os = "macos")]
use proto::{H, Reply, Request, RunReq};

#[cfg(not(target_os = "macos"))]
fn main() {
    eprintln!("harness: the harness daemon runs on macOS only (packages/harness/README.md)");
    std::process::exit(1)
}

#[cfg(target_os = "macos")]
const USAGE: &str = "\
harness                       start the daemon if needed, open the native app, return
harness claude|codex|cursor|shell [args...]
                              start a locked-down agent in this directory, open it in the native app
harness tui [claude|codex|cursor|shell [args...]]
                              terminal UI instead of the native app (ctrl-] returns to the tree)
harness ls [--all]            print the session tree (--all: past sessions too, from the index)
harness send <id> <text...>   type a message into a session and press Enter
harness set-model <id> [--model <m>] [--effort <e>]
                              switch a chat's model and/or reasoning effort for its turns from here on
                              (one its agent lists: `harness log <id>` shows its `models` event)
harness rename <id> [title...]
                              name a session (what the app shows for it); no title: its automatic name again
harness screen <id>           print a session's current screen
harness log <id>              print a chat's log, one event per line (JSON; bad records on stderr)
harness kill <id>             kill a session's process
harness run '<cmd>'           run a shell command through the daemon (every pipeline stage's output is
                              stored), stream its output, exit with its exit code
harness runs [N]              list the N (default 20) most recent runs of every agent
harness out <run> [stage] [--err]
                              print a run's stored output: the caller-visible stdout, or one stage's
harness app                   open the native app
harness daemon                run the daemon in the foreground (normally started automatically)
harness stop                  stop the daemon and every session";

#[cfg(target_os = "macos")]
fn main() -> Result<()> {
    blaze_tasks::runtime::Runtime::new()?.block_on(cli())
}

#[cfg(target_os = "macos")]
async fn cli() -> Result<()> {
    // The program's entry: the one place that names the process heap. The client's messages are held in its shared
    // handle; the daemon takes the heap itself.
    let a: H = blaze_own::Heap::process().shared();
    let args: Vec<String> = std::env::args().skip(1).collect();
    let arg = |i: usize| args.get(i).cloned().unwrap_or_default();
    let tail = |i: usize| args.get(i..).unwrap_or_default();
    match args.first().map(String::as_str) {
        None => open_app(None),
        Some(kind @ ("claude" | "codex" | "cursor" | "shell")) => {
            let (cols, rows) = client::terminal_size().unwrap_or((140, 45));
            let cwd = std::env::current_dir()?.display().to_string();
            let r = client::Ctl::connect(a)
                .await?
                .req(Request::Spawn {
                    kind: proto::text(kind, a),
                    args: proto::texts(tail(1), a),
                    parent: None,
                    cwd: Some(proto::text(&cwd, a)),
                    prompt: None,
                    name: None,
                    cols: Some(cols),
                    rows: Some(rows),
                    mode: None,
                    model: None,
                    effort: None,
                })
                .await?;
            let Reply::Spawned { id } = r else { return Err(Error::msg(format!("harnessd answered spawn with {}", proto::describe(&r, a)))) };
            open_app(Some(id))
        }
        Some("tui") => match args.get(1).map(String::as_str) {
            Some(kind @ ("claude" | "codex" | "cursor" | "shell")) => client::run(Some((kind.to_string(), tail(2).to_vec())), a).await,
            Some(_) | None => client::run(None, a).await,
        },
        Some("daemon") => daemon::run(blaze_own::Heap::process()).await,
        Some("ls") => {
            let all = args.get(1).is_some_and(|a| a == "--all" || a == "-a");
            let sessions = client::Ctl::connect(a).await?.list(all, false).await?;
            for (_, line, _) in client::tree_lines(sessions.as_slice()) {
                println!("{line}");
            }
            Ok(())
        }
        Some("send") => {
            let id: u64 = arg(1).parse()?;
            let text = proto::text(&tail(2).join(" "), a);
            client::Ctl::connect(a).await?.req(Request::Send { id, text, raw: false, submit: None, images: proto::List::new_in(a) }).await?;
            Ok(())
        }
        Some("set-model") => {
            let id: u64 = arg(1).parse().map_err(|e| Error::msg(format!("harness set-model: {:?} is not a session id: {e}", arg(1))))?;
            let (mut model, mut effort): (Option<&str>, Option<&str>) = (None, None);
            let mut rest = args.iter().skip(2);
            while let Some(flag) = rest.next() {
                let slot = match flag.as_str() {
                    "--model" => &mut model,
                    "--effort" => &mut effort,
                    other => return Err(Error::msg(format!("harness set-model: unknown argument {other:?} (expected --model <m> or --effort <e>)"))),
                };
                *slot = Some(rest.next().ok_or_else(|| Error::msg(format!("harness set-model: {flag} needs a value")))?.as_str());
            }
            let (model, effort) = (proto::opt_text(model, a), proto::opt_text(effort, a));
            client::Ctl::connect(a).await?.req(Request::SetModel { id, model, effort }).await?;
            Ok(())
        }
        Some("rename") => {
            let id: u64 = arg(1).parse().map_err(|e| Error::msg(format!("harness rename: {:?} is not a session id: {e}", arg(1))))?;
            let title = proto::text(&tail(2).join(" "), a);
            client::Ctl::connect(a).await?.req(Request::Rename { id, title }).await?;
            Ok(())
        }
        Some("screen") => {
            let r = client::Ctl::connect(a).await?.req(Request::Screen { id: arg(1).parse::<u64>()? }).await?;
            let Reply::Screen { text, .. } = r else { return Err(Error::msg(format!("harnessd answered screen with {}", proto::describe(&r, a)))) };
            print!("{text}");
            Ok(())
        }
        Some("log") => print_log(&arg(1), a),
        Some("kill") => {
            client::Ctl::connect(a).await?.req(Request::Kill { id: arg(1).parse::<u64>()? }).await?;
            Ok(())
        }
        Some("app") => {
            open_app(None)
        }
        Some("stop") => client::stop(a).await,
        Some("tee") => runs::tee(&arg(1)),
        Some("run") => {
            if args.len() < 2 {
                return Err(Error::msg("usage: harness run '<cmd>'"));
            }
            std::process::exit(run_cmd(tail(1).join(" "), a).await?)
        }
        Some("runs") => {
            let limit: usize = args.get(1).map(|a| a.parse()).transpose()?.unwrap_or(20);
            let v = client::Ctl::connect(a)
                .await?
                .record(Request::Runs(RunReq::Runs { session: None, limit: Some(limit), before: None, q: None }))
                .await?;
            for r in J::of(&v).k("runs").items().rev() {
                let exit = r.k("exit_code").i64().map(|c| c.to_string()).or_else(|| r.k("signal").str().map(String::from)).unwrap_or("-".into());
                let session = r.k("session").u64().map(|s| s.to_string()).unwrap_or("-".into());
                let n = r.k("stages").list().len();
                let cmd: String = r.k("cmd").str().unwrap_or("").replace('\n', " ").chars().take(90).collect();
                println!("{:>6}  s{:<4} {:<8} {:>4}  {}st  {}", r.k("id").str().unwrap_or(""), session, r.k("status").str().unwrap_or(""), exit, n, cmd);
            }
            Ok(())
        }
        Some("out") => {
            let stage = args.get(2).filter(|a| !a.starts_with("--")).map(|a| a.parse::<usize>()).transpose()?;
            let stream = if args.iter().any(|a| a == "--err") { "err" } else { "out" };
            let mut ctl = client::Ctl::connect(a).await?;
            let mut offset = 0u64;
            loop {
                let v = ctl
                    .record(Request::Runs(RunReq::RunRead {
                        id: proto::text(&arg(1), a),
                        stage,
                        stream: proto::text(stream, a),
                        offset,
                        max_bytes: None,
                        wait_ms: 0,
                    }))
                    .await?;
                let jv = J::of(&v);
                print!("{}", jv.k("data").str().unwrap_or(""));
                offset = jv.k("next_offset").u64().unwrap_or(offset);
                if jv.k("eof").bool() != Some(false) {
                    break;
                }
            }
            Ok(())
        }
        Some("-h" | "--help" | "help") => {
            println!("{USAGE}");
            Ok(())
        }
        Some(other) => return Err(Error::msg(format!("unknown command {other:?}\n\n{USAGE}"))),
    }
}

/// Open the native app (harness-native, built next to this binary), selecting a session if given. It connects to the
/// daemon itself; this returns at once.
#[cfg(target_os = "macos")]
fn open_app(session: Option<u64>) -> Result<()> {
    if std::env::var_os("HARNESS_NO_OPEN").is_some() {
        return Ok(());
    }
    let app = std::env::current_exe()?.with_file_name("harness-native");
    if !app.exists() {
        return Err(Error::msg(format!("{} is not built: cargo build --release -p harness-native", app.display())));
    }
    let mut cmd = std::process::Command::new(&app);
    if let Some(id) = session {
        cmd.env("HARNESS_NATIVE_SELECT", format!("s{id}"));
    }
    cmd.stdin(std::process::Stdio::null()).stdout(std::process::Stdio::null()).stderr(std::process::Stdio::null());
    std::os::unix::process::CommandExt::process_group(&mut cmd, 0);
    cmd.spawn()?;
    Ok(())
}

/// `harness run`: start the command in the daemon, stream its caller-visible stdout/stderr, return its exit code. The
/// messages are held in `a`.
#[cfg(target_os = "macos")]
async fn run_cmd(cmd: String, a: H) -> Result<i32> {
    use std::io::{IsTerminal, Write};
    let cwd = std::env::current_dir()?.display().to_string();
    let mut env = blaze_own::BTreeMap::new_in(a);
    for (k, v) in std::env::vars() {
        env.insert(proto::text(&k, a), proto::text(&v, a));
    }
    let session = std::env::var("HARNESS_SESSION").ok().and_then(|s| s.parse::<u64>().ok());
    let v = client::Ctl::connect(a)
        .await?
        .record(Request::Runs(RunReq::Run {
            cmd: proto::text(&cmd, a),
            cwd: Some(proto::text(&cwd, a)),
            env,
            clear_env: true,
            session,
            parent: proto::opt_text(std::env::var("HARNESS_RUN").ok().as_deref(), a),
            stdin: None,
            repl: None,
        }))
        .await?;
    let id = J::of(&v).k("id").str().unwrap_or_default().to_string();
    let pump = |stream: &'static str| {
        let id = id.clone();
        async move {
            let mut ctl = client::Ctl::connect(a).await?;
            let mut offset = 0u64;
            loop {
                let v = ctl
                    .record(Request::Runs(RunReq::RunRead {
                        id: proto::text(&id, a),
                        stage: None,
                        stream: proto::text(stream, a),
                        offset,
                        max_bytes: None,
                        wait_ms: 1000,
                    }))
                    .await?;
                let jv = J::of(&v);
                let data = jv.k("data").str().unwrap_or("");
                if !data.is_empty() {
                    if stream == "out" {
                        let mut o = std::io::stdout().lock();
                        o.write_all(data.as_bytes())?;
                        o.flush()?;
                    } else {
                        let mut e = std::io::stderr().lock();
                        e.write_all(data.as_bytes())?;
                    }
                }
                offset = jv.k("next_offset").u64().unwrap_or(offset);
                if jv.k("done").bool() == Some(true) && jv.k("eof").bool() == Some(true) {
                    return Ok::<_, Error>(());
                }
            }
        }
    };
    blaze_tasks::try_join(pump("out"), pump("err")).await?;
    let m = client::Ctl::connect(a).await?.record(Request::Runs(RunReq::RunStatus { id: proto::text(&id, a) })).await?;
    let jm = J::of(&m);
    let code = match (jm.k("exit_code").i64(), jm.k("signal").str()) {
        (Some(c), Some(_) | None) => i32::try_from(c).map_err(|e| Error::msg(format!("{id}: invalid exit code {c}: {e}")))?,
        (None, Some(_)) => 128 + 15,
        (None, None) => 1,
    };
    if std::io::stderr().is_terminal() {
        eprintln!("\x1b[2m[{id} exit {code}; stages: harness out {id} <n>]\x1b[0m");
    }
    Ok(code)
}

/// `harness log <id>`: chat `s<id>`'s log (or the log at a path), one event per line as JSON on stdout, in the order it
/// was recorded; a record that is not an event and a torn tail are reported on stderr, naming where. The events are
/// read into `a`.
#[cfg(target_os = "macos")]
fn print_log(what: &str, a: H) -> Result<()> {
    use std::io::Write;
    if what.is_empty() {
        return Err(Error::msg("usage: harness log <id>  (a chat session's number, s<n>, or a log's path)"));
    }
    let path = if what.contains('/') {
        std::path::PathBuf::from(what)
    } else {
        let n = what.strip_prefix('s').unwrap_or(what);
        n.parse::<u64>().map_err(|e| Error::msg(format!("{what:?} is not a session number (s7 or 7) or a path: {e}")))?;
        db::object_dir(&format!("s{n}")).join("chat")
    };
    let bytes = std::fs::read(&path).map_err(|e| Error::msg(format!("{}: {e}", path.display())))?;
    let log = harness_proto::log::read(&bytes, a).map_err(|e| Error::msg(format!("{}: {e}", path.display())))?;
    let mut out = std::io::stdout().lock();
    for r in log.records.iter() {
        match &r.event {
            Ok(ev) => {
                let line = blaze_json::to_string_of_in(ev, blaze_json::WriteOptions::COMPACT, a)
                    .map_err(|e| Error::msg(format!("{}: record {} cannot be written as JSON: {e}", path.display(), r.n)))?;
                writeln!(out, "{line}")?;
            }
            Err(e) => eprintln!("{}: record {} ({} bytes) is not an event: {e}", path.display(), r.n, r.frame.len()),
        }
    }
    if let Some((at, len)) = log.torn {
        eprintln!("{}: the last {len} bytes (from byte {at}) are a torn frame", path.display());
    }
    Ok(())
}
