//! Shell runs: every command an agent runs goes through here and every pipeline stage's full
//! stdout and stderr is kept, so any agent can read any stage later (`r12` stage 0).
//!
//! The command is split at top-level `;` `&&` `||` newlines and `|` (quotes, escapes, `$(..)`,
//! backticks, parens and braces respected; anything we can't split safely is one stage). It then
//! runs as ONE bash script so shell state (`cd`, `export`, functions) carries across `&&`/`;` as
//! usual. Each stage is wrapped in a brace group that records its pid and exit code; its stderr goes
//! through `harness tee` (stored in sN.err and passed on to the caller's stderr), its stdout either
//! into the next stage through `harness tee` (stored in sN.out; when the reader quits early, tee
//! keeps draining upstream into the file instead of breaking the pipe) or, for the last stage of a
//! pipeline, straight into sN.out. Pipeline exit status and `&&`/`||` semantics are bash's own.
//!
//! Store: paths::home()/runs/<id>/ meta.json, sN.out, sN.err, sN.idx, sN.pid, sN.rc, final.err.
//! sN.idx is the stage's chunk index: one fixed 24-byte little-endian record per write `harness tee` made,
//! `ts_ms u64, offset u64, len u32, stream u8 (0 out, 1 err), 3 pad`, so stdout and stderr replay in the order they
//! were written (`run_read` with stream "ordered"). Runs from before the index have no .idx and read as before.
//! The caller-visible stdout ("final") is the last stage of each executed pipeline, in order;
//! the caller-visible stderr is final.err (every stage's stderr, as it arrived).
use crate::err::{Context, Error, Result};
use crate::json::{self, J};
use crate::proto::{self, H, Map, RunReq, Value};
use crate::sync::Mutex;
use crate::{archive, db, paths};
use blaze_data::{ToValue, value};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::sync::{Arc, OnceLock};
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};
use blaze_tasks::sync::watch;

struct Live {
    // Signalling and polling wait share the lock. Only the unreaped leader pins the group ID.
    pid: Mutex<Option<u32>>,
    done: watch::Receiver<bool>,
    /// Unique among running objects (get-or-create spawn finds the run by it).
    name: Option<String>,
    /// The write end of a live stdin pipe, kept open until `close` or exit.
    stdin: Mutex<Option<RunInput>>,
}

// A cancelled waiter must retire the process group before WatchedChild
// can reap the shell and let the kernel reuse its pid.
struct RunGuard {
    id: String,
    live: Arc<Live>,
    child: crate::daemon::WatchedChild,
}

impl Drop for RunGuard {
    fn drop(&mut self) {
        *self.live.pid.lock() = None;
        store().live.lock().remove(&self.id);
    }
}

struct RunInput {
    pipe: std::io::PipeWriter,
    initial: Option<String>,
}

impl RunInput {
    // Either the background sender or a racing first request drains this prefix.
    // Both hold the same lock so later writes and EOF cannot overtake it.
    fn send_initial(&mut self, pid: &Mutex<Option<u32>>) -> std::io::Result<()> {
        if let Some(text) = self.initial.take() {
            self.send(text.as_bytes(), pid)?;
        }
        Ok(())
    }

    // A descendant may inherit the read end and never consume the buffer.
    fn send(&mut self, mut bytes: &[u8], pid: &Mutex<Option<u32>>) -> std::io::Result<()> {
        use std::io::{Error, ErrorKind, Write};
        while !bytes.is_empty() {
            if pid.lock().is_none() {
                return Err(Error::new(ErrorKind::BrokenPipe, "run exited while writing stdin"));
            }
            match self.pipe.write(bytes) {
                Ok(0) => return Err(ErrorKind::WriteZero.into()),
                Ok(n) => bytes = bytes.get(n..).ok_or_else(|| Error::other("stdin write exceeded buffer"))?,
                Err(e) if e.kind() == ErrorKind::Interrupted => continue,
                Err(e) if e.kind() == ErrorKind::WouldBlock => wait_pipe(&self.pipe, blaze_sys::posix::io::PollEvents::OUT)?,
                Err(e) => return Err(e),
            }
        }
        self.pipe.flush()
    }
}

struct Store {
    last: Mutex<Option<u64>>,
    live: Mutex<BTreeMap<String, Arc<Live>>>,
}

fn dir() -> PathBuf { paths::home().join("runs") }

/// Whether any run is still going (the daemon's sweep then tells `watch` clients its stages may have moved).
pub fn any_live() -> bool { !store().live.lock().is_empty() }

fn store() -> &'static Store {
    static S: OnceLock<Store> = OnceLock::new();
    S.get_or_init(|| Store { last: Mutex::new(None), live: Mutex::new(BTreeMap::new()) })
}

fn visit_run_ids(root: &Path, mut visit: impl FnMut(u64)) -> Result<()> {
    let entries = match std::fs::read_dir(root) {
        Ok(entries) => entries,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(()),
        Err(e) => return Err(Error::msg(format!("list runs in {}: {e}", root.display()))),
    };
    for entry in entries {
        let name = entry.with_context(|| format!("read entry in {}", root.display()))?.file_name();
        let Some(digits) = name.to_str().and_then(|s| s.strip_prefix('r')) else { continue };
        if digits.starts_with('0') || digits.starts_with('+') {
            continue;
        }
        if let Ok(n) = digits.parse::<u64>() {
            visit(n);
        }
    }
    Ok(())
}

fn create_run_dir(st: &Store) -> Result<(String, PathBuf)> {
    let root = dir();
    std::fs::create_dir_all(&root).with_context(|| format!("create {}", root.display()))?;
    let mut last = st.last.lock();
    let mut n = match *last {
        Some(n) => n,
        None => {
            let mut max = 0u64;
            visit_run_ids(&root, |id| max = max.max(id))?;
            max
        }
    };
    loop {
        n = n.checked_add(1).context("run IDs exhausted")?;
        let id = format!("r{n}");
        let d = root.join(&id);
        match std::fs::create_dir(&d) {
            Ok(()) => {
                *last = Some(n);
                return Ok((id, d));
            }
            Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
            Err(e) => return Err(Error::msg(format!("create {}: {e}", d.display()))),
        }
    }
}

pub fn now_ms() -> u64 {
    u64::try_from(SystemTime::now().duration_since(UNIX_EPOCH).unwrap_or_default().as_millis()).unwrap_or(u64::MAX)
}

fn run_dir(id: &str) -> Result<PathBuf> {
    if !id.strip_prefix('r').is_some_and(|n| !n.is_empty() && n.bytes().all(|b| b.is_ascii_digit())) {
        return Err(Error::msg(format!("bad run id {id:?} (want r<N>)")));
    }
    let d = dir().join(id);
    let path = d.join("meta.json");
    if !path.try_exists().with_context(|| format!("inspect {}", path.display()))? {
        return Err(Error::msg(format!("no run {id}")));
    }
    Ok(d)
}

// ---------------------------------------------------------------- parsing

#[derive(Clone, Copy, Debug, PartialEq)]
enum Op {
    Seq,
    And,
    Or,
}

impl Op {
    fn text(self) -> &'static str {
        match self {
            Op::Seq => ";",
            Op::And => "&&",
            Op::Or => "||",
        }
    }
}

/// `[(op joining it to the previous pipeline, stages)]`, or None when the command can't be split safely.
fn split(cmd: &str) -> Option<Vec<(Op, Vec<String>)>> {
    #[derive(PartialEq)]
    enum Ctx {
        Paren,
        Brace,
        Dq,
        Bt,
    }
    let b = cmd.as_bytes();
    let mut stack: Vec<Ctx> = vec![];
    let mut out: Vec<(Op, Vec<String>)> = vec![];
    let mut stages: Vec<String> = vec![];
    let mut op = Op::Seq;
    let mut start = 0;
    let mut i = 0;
    let push_stage = |stages: &mut Vec<String>, s: &str| -> Option<()> {
        let t = s.trim();
        if t.is_empty() {
            return None;
        }
        stages.push(t.to_string());
        Some(())
    };
    while let Some(&c) = b.get(i) {
        let next = b.get(i + 1).copied();
        match stack.last() {
            Some(Ctx::Dq) => {
                match (c, next) {
                    (b'\\', Some(_) | None) => i += 1,
                    (b'"', Some(_) | None) => {
                        stack.pop();
                    }
                    (b'$', Some(b'(')) => {
                        stack.push(Ctx::Paren);
                        i += 1;
                    }
                    (b'$', Some(b'{')) => {
                        stack.push(Ctx::Brace);
                        i += 1;
                    }
                    (b'`', Some(_) | None) => stack.push(Ctx::Bt),
                    (_, Some(_) | None) => {}
                }
                i += 1;
                continue;
            }
            Some(Ctx::Bt) => {
                match c {
                    b'\\' => i += 1,
                    b'`' => {
                        stack.pop();
                    }
                    _ => {}
                }
                i += 1;
                continue;
            }
            Some(Ctx::Paren | Ctx::Brace) | None => {}
        }
        let word_start = i == 0 || matches!(*b.get(i - 1)?, b' ' | b'\t' | b'\n' | b';' | b'&' | b'|' | b'(' | b')');
        match c {
            b'\\' => {
                i += 2;
                continue;
            }
            b'\'' => {
                i = i + 1 + cmd.get(i + 1..)?.find('\'')?;
            }
            b'"' => stack.push(Ctx::Dq),
            b'`' => stack.push(Ctx::Bt),
            b'(' => stack.push(Ctx::Paren),
            b'{' => stack.push(Ctx::Brace),
            b')' => {
                if stack.pop()? != Ctx::Paren {
                    return None;
                }
            }
            b'}' => {
                if stack.pop()? != Ctx::Brace {
                    return None;
                }
            }
            b'#' if word_start && stack.is_empty() => return None,
            b'<' if stack.is_empty() && next == Some(b'<') && b.get(i + 2) != Some(&b'<') => return None, // heredoc
            b'<' if stack.is_empty() && next == Some(b'<') => i += 2,                                       // here-string
            b'|' | b'&' | b';' | b'\n' if stack.is_empty() => {
                let (kind, len) = match (c, next) {
                    (b'|', Some(b'|')) => (Some(Op::Or), 2),
                    (b'|', Some(b'&')) => return None,
                    (b'|', Some(_) | None) => (None, 1),
                    (b'&', Some(b'&')) => (Some(Op::And), 2),
                    (b'&', Some(b'>')) => {
                        i += 1;
                        continue;
                    }
                    (b'&', Some(_) | None) if i > 0 && matches!(*b.get(i - 1)?, b'>' | b'<') => {
                        i += 1;
                        continue;
                    }
                    (b'&', Some(_) | None) => return None, // background job
                    (b';', Some(b';' | b'&')) => return None, // case
                    (_, Some(_) | None) => (Some(Op::Seq), 1),
                };
                let text = cmd.get(start..i)?;
                if c == b'\n' && text.trim().is_empty() {
                    // newline right after `|`, `&&`, `||` or another separator continues the command
                    i += 1;
                    start = i;
                    continue;
                }
                match kind {
                    None => push_stage(&mut stages, text)?,
                    Some(k) => {
                        if text.trim().is_empty() && stages.is_empty() {
                            // blank line or leading separator: only allowed for `;`/newline
                            if k != Op::Seq {
                                return None;
                            }
                        } else {
                            push_stage(&mut stages, text)?;
                            out.push((op, core::mem::take(&mut stages)));
                            op = k;
                        }
                    }
                }
                i += len;
                start = i;
                continue;
            }
            _ => {}
        }
        i += 1;
    }
    if !stack.is_empty() {
        return None;
    }
    let rest = cmd.get(start..)?;
    if rest.trim().is_empty() {
        if !stages.is_empty() || op != Op::Seq {
            return None; // dangling `|`, `&&` or `||`
        }
    } else {
        push_stage(&mut stages, rest)?;
        out.push((op, stages));
    }
    if out.is_empty() {
        return None;
    }
    // Compound commands span separators; leave those to bash whole.
    const RESERVED: &[&str] = &[
        "if", "then", "elif", "else", "fi", "for", "while", "until", "do", "done", "case", "esac", "select", "function",
        "time", "coproc", "!", "[[", "]]",
    ];
    for (_, st) in &out {
        for s in st {
            let first = s.split_whitespace().next().unwrap_or("");
            if RESERVED.contains(&first) {
                return None;
            }
        }
    }
    Some(out)
}

fn shq(s: &str) -> String { format!("'{}'", s.replace('\'', r"'\''")) }

/// The bash script for a split command; stage indices are global across pipelines.
fn script(parts: &[(Op, Vec<String>)], dir: &Path, exe: &Path) -> String {
    let mut s = format!(
        "__HD={}; __H={}\n__hrs(){{ echo \"${{BASHPID:-$$}}\" >\"$__HD/s$1.pid\"; }}\n__hrc(){{ echo \"$1\" >\"$__HD/s$2.rc\"; return \"$1\"; }}\n",
        shq(&dir.display().to_string()),
        shq(&exe.display().to_string())
    );
    let mut k = 0;
    for (pi, (op, stages)) in parts.iter().enumerate() {
        if pi > 0 {
            s.push(' ');
            s.push_str(op.text());
            s.push('\n');
        }
        for (si, text) in stages.iter().enumerate() {
            s.push_str(&format!("{{ __hrs {k}\n{text}\n__hrc $? {k}\n}} 2> >(\"$__H\" tee \"$__HD/s{k}.err\" >&2)"));
            if si + 1 < stages.len() {
                s.push_str(&format!(" | \"$__H\" tee \"$__HD/s{k}.out\" | "));
            } else {
                // Through tee too (for the chunk index); a process substitution keeps the stage's exit status.
                s.push_str(&format!(" > >(\"$__H\" tee \"$__HD/s{k}.out\" >/dev/null)"));
            }
            k += 1;
        }
    }
    s.push('\n');
    s
}

// ---------------------------------------------------------------- running

/// Start a run as an object (object.rs): optional unique `name`, and with `live_stdin` a pipe the
/// caller writes through `run_stdin` (else `stdin` text, or /dev/null). Call inside the runtime.
pub fn spawn(
    cmd: String, cwd: Option<String>, env: BTreeMap<String, String>, clear_env: bool, session: Option<u64>,
    parent: Option<String>, stdin: Option<String>, name: Option<String>, live_stdin: bool, a: H,
) -> Result<Value> {
    blaze_tasks::runtime::Handle::try_current().context("run spawn requires a task runtime")?;
    start(cmd, cwd, env, clear_env, session, parent, stdin, name, live_stdin, a)
}

/// The live run holding `name`, if any.
pub fn live_named(name: &str) -> Option<String> {
    store().live.lock().iter().find(|(_, l)| l.name.as_deref() == Some(name)).map(|(id, _)| id.clone())
}

/// Write `data` to a live run's stdin (also appended to its `stdin` stream), then close it if asked.
fn write_stdin(id: &str, data: Option<&str>, close: bool, a: H) -> Result<Value> {
    use std::io::Write;
    let d = run_dir(id)?;
    let l = store().live.lock().get(id).cloned().ok_or_else(|| Error::msg(format!("run {id} is not running")))?;
    let mut w = l.stdin.lock();
    if let Some(input) = w.as_mut() {
        if let Err(e) = input.send_initial(&l.pid) {
            *w = None;
            return Err(Error::msg(format!("write initial stdin of {id}: {e}")));
        }
    }
    if let Some(data) = data.filter(|s| !s.is_empty()) {
        let input = w.as_mut().ok_or_else(|| Error::msg(format!("run {id} has no open stdin (spawn it with live stdin; closed already?)")))?;
        input.send(data.as_bytes(), &l.pid).with_context(|| format!("write stdin of {id}"))?;
        let mut f = std::fs::OpenOptions::new().create(true).append(true).open(d.join("stdin"))?;
        f.write_all(data.as_bytes())?;
    }
    if close {
        *w = None;
    }
    Ok(value!(in a; { "ok": true, "open": w.is_some() }))
}

// The group can exit before the daemon removes its live entry.
fn signal_group(live: &Live, sig: i32) -> std::io::Result<bool> {
    let pid = live.pid.lock();
    let Some(group) = *pid else { return Ok(false) };
    match crate::daemon::SignalTarget::Group(group).send(sig) {
        Ok(()) => Ok(true),
        Err(e) if e.raw_os_error() == Some(i32::from(blaze_sys::Errno::Srch.raw())) => Ok(false),
        Err(e) => Err(e),
    }
}

/// Send a signal to a live run's process group.
pub fn signal(id: &str, sig: i32, a: H) -> Result<Value> {
    run_dir(id)?;
    let Some(l) = store().live.lock().get(id).cloned() else { return Ok(value!(in a; { "ok": true, "running": false })) };
    let running = signal_group(&l, sig).with_context(|| format!("signal run {id}"))?;
    Ok(value!(in a; { "ok": true, "running": running }))
}

fn nonblocking(pipe: &impl std::os::fd::AsRawFd) -> std::io::Result<()> {
    blaze_sys::posix::io::set_nonblocking(blaze_sys::Fd::new(pipe.as_raw_fd()), true)
        .map_err(|e| std::io::Error::from_raw_os_error(i32::from(e.raw())))
}

fn wait_pipe(pipe: &impl std::os::fd::AsRawFd, event: blaze_sys::posix::io::PollEvents) -> std::io::Result<()> {
    use blaze_sys::posix::io::{PollFd, poll};
    let mut events = [PollFd::new(blaze_sys::Fd::new(pipe.as_raw_fd()), event)];
    match poll(&mut events, Some(blaze_sys::Timespec { sec: 0, nsec: 50_000_000 })) {
        Ok(_) | Err(blaze_sys::Errno::Intr) => Ok(()),
        Err(e) => Err(std::io::Error::from_raw_os_error(i32::from(e.raw()))),
    }
}

// The run owns the last strong reference. Check it even on a continuously
// readable pipe, and finish any accepted write before publishing completion.
fn drain_stderr(
    mut pipe: std::io::PipeReader, mut file: impl std::io::Write, active: std::sync::Weak<()>,
) -> std::io::Result<()> {
    use std::io::{Error, ErrorKind, Read};
    let mut buf = [0; 64 * 1024];
    while active.strong_count() != 0 {
        match pipe.read(&mut buf) {
            Ok(0) => break,
            Ok(n) => file.write_all(buf.get(..n).ok_or_else(|| Error::other("stderr read exceeded buffer"))?)?,
            Err(e) if e.kind() == ErrorKind::Interrupted => continue,
            Err(e) if e.kind() == ErrorKind::WouldBlock => wait_pipe(&pipe, blaze_sys::posix::io::PollEvents::IN)?,
            Err(e) => return Err(e),
        }
    }
    file.flush()
}

fn start(
    cmd: String, cwd: Option<String>, env: BTreeMap<String, String>, clear_env: bool, session: Option<u64>,
    parent: Option<String>, stdin: Option<String>, name: Option<String>, live_stdin: bool, a: H,
) -> Result<Value> {
    let st = store();
    let (id, d) = create_run_dir(st)?;
    let cwd = cwd.unwrap_or_else(|| std::env::var("HOME").unwrap_or_else(|_| "/".into()));
    let parts = split(&cmd).unwrap_or_else(|| vec![(Op::Seq, vec![cmd.clone()])]);
    let mut stages = vec![];
    let mut pipelines = vec![];
    for (pi, (op, st)) in parts.iter().enumerate() {
        let first = stages.len();
        for t in st {
            stages.push(value!(in a; { "text": t, "pipeline": pi }));
        }
        let op_val = if pi == 0 { Value::Null } else { op.text().to_value(a) };
        let stage_ids: Vec<usize> = (first..stages.len()).collect();
        pipelines.push(value!(in a; { "op": op_val, "stages": stage_ids }));
    }
    let exe = std::env::current_exe()?;
    let body = script(&parts, &d, &exe);
    std::fs::write(d.join("script.sh"), &body)?;
    let mut stdin_pipe = None;
    let stdin_file = match &stdin {
        _ if live_stdin => {
            std::fs::write(d.join("stdin"), stdin.as_deref().unwrap_or(""))?;
            let (r, w) = std::io::pipe()?;
            nonblocking(&w)?;
            stdin_pipe = Some(w);
            std::process::Stdio::from(r)
        }
        Some(s) => {
            std::fs::write(d.join("stdin"), s)?;
            std::process::Stdio::from(std::fs::File::open(d.join("stdin"))?)
        }
        None => std::process::Stdio::null(),
    };
    let bash = ["/run/current-system/sw/bin/bash", "/opt/homebrew/bin/bash", "/usr/local/bin/bash", "/usr/bin/bash", "/bin/bash"]
        .into_iter()
        .find(|p| Path::new(p).exists())
        .unwrap_or("bash");
    use std::os::unix::process::CommandExt;
    let (err, writer) = std::io::pipe()?;
    nonblocking(&err)?;
    let mut c = std::process::Command::new(bash);
    c.arg(d.join("script.sh")).current_dir(&cwd).stdin(stdin_file).stdout(std::process::Stdio::null()).stderr(writer);
    if clear_env {
        c.env_clear();
    }
    c.envs(&env).env("HARNESS_RUN", &id);
    if let Some(s) = session {
        c.env("HARNESS_SESSION", s.to_string());
    }
    c.process_group(0);
    // A failed capture setup must not leave an unwatched child in the live registry.
    let stderr_path = d.join("final.err");
    let stderr_file = std::fs::File::create(&stderr_path).with_context(|| format!("create {}", stderr_path.display()))?;
    // Drain stderr before sending input: a child may fill its output pipe before reading stdin.
    let draining = Arc::new(());
    let active = Arc::downgrade(&draining);
    let mut capture = blaze_tasks::task::try_spawn_blocking(move || {
        if let Err(e) = drain_stderr(err, stderr_file, active) {
            eprintln!("capture {}: {e}", stderr_path.display());
        }
    }).context("start stderr capture")?;
    let child = {
        let _exec = crate::daemon::PTY_EXEC.lock();
        crate::daemon::WatchedChild(Box::new(c.spawn().with_context(|| format!("spawn {bash}"))?))
    };
    // Command retains its configured Stdio. Close our read end before writing to the pipe.
    drop(c);
    let pid = child.0.id();
    let split_flag = parts.len() > 1 || parts.first().is_some_and(|(_, stages)| stages.len() > 1);
    let meta = value!(in a; {
        "id": id, "cmd": cmd, "name": name, "cwd": cwd, "session": session, "parent": parent, "repl": env.get("HARNESS_REPL"), "pid": pid, "start_ms": now_ms(),
        "end_ms": null, "exit_code": null, "signal": null, "split": split_flag,
        "pipelines": pipelines, "stages": stages,
    });
    if let Err(e) = write_meta(&d, &meta, a) {
        if let Err(kill) = crate::daemon::SignalTarget::Group(pid).send(blaze_sys::posix::signal::SIGKILL) {
            eprintln!("stop unregistered run {id}: {kill}");
        }
        return Err(e);
    }
    let send_initial = stdin_pipe.is_some() && stdin.as_ref().is_some_and(|text| !text.is_empty());
    let input = stdin_pipe.map(|pipe| RunInput { pipe, initial: stdin });
    let (tx, rx) = watch::channel(false);
    let live = Arc::new(Live { pid: Mutex::new(Some(pid)), done: rx, name, stdin: Mutex::new(input) });
    let mut guard = RunGuard { id: id.clone(), live: live.clone(), child };
    st.live.lock().insert(id.clone(), live.clone());
    if send_initial {
        let run = live.clone();
        let key = id.clone();
        if let Err(e) = blaze_tasks::task::try_spawn_blocking(move || {
            let mut w = run.stdin.lock();
            if let Some(input) = w.as_mut() {
                if let Err(e) = input.send_initial(&run.pid) {
                    eprintln!("write initial stdin of {key}: {e}");
                    *w = None;
                }
            }
        }) {
            eprintln!("start initial stdin writer for {id}: {e}");
            *live.stdin.lock() = None;
        }
    }
    index(&id, a);
    crate::daemon::changed();
    let id2 = id.clone();
    blaze_tasks::spawn(async move {
        let status = loop {
            {
                let mut group = guard.live.pid.lock();
                match guard.child.0.try_wait() {
                    Ok(None) => {}
                    Err(e) if e.kind() == std::io::ErrorKind::Interrupted => continue,
                    Ok(Some(status)) => {
                        *group = None;
                        break Ok(status);
                    }
                    Err(e) => {
                        *group = None;
                        break Err(e);
                    }
                }
            }
            blaze_tasks::time::sleep(Duration::from_millis(20)).await;
        };
        // Stage tees finish when their stage does; a stray background process holding stderr
        // shouldn't keep the run open forever.
        match blaze_tasks::time::timeout(Duration::from_secs(2), &mut capture).await {
            Ok(Ok(())) => {}
            Ok(Err(e)) => eprintln!("capture run {id2} stderr: {e}"),
            Err(_) => {
                drop(draining);
                if let Err(e) = capture.await {
                    eprintln!("capture run {id2} stderr during cancellation: {e}");
                }
            }
        }
        use std::os::unix::process::ExitStatusExt;
        let (code, sig) = match status {
            Ok(s) => (s.code(), s.signal()),
            Err(e) => {
                eprintln!("wait for run {id2}: {e}");
                (None, None)
            }
        };
        let finalized = read_meta(&d, a).and_then(|m| {
            let mut m = m.context("missing meta.json")?;
            json::set(&mut m, "end_ms", &now_ms(), a);
            json::set(&mut m, "exit_code", &code, a);
            json::set(&mut m, "signal", &sig.map(sig_name), a);
            overlay(&d, &mut m, false, a);
            write_meta(&d, &m, a)
        });
        if let Err(e) = finalized {
            eprintln!("finalize run {id2}: {e:#}");
        }
        drop(guard);
        let id3 = id2.clone();
        if let Err(e) = blaze_tasks::task::spawn_blocking(move || {
            index(&id3, a);
            archive::compact_bg(id3, a);
        })
        .await
        {
            eprintln!("index and compact run {id2}: {e}");
        }
        crate::daemon::changed();
        tx.send_replace(true);
    });
    Ok(value!(in a; { "id": id, "pid": pid }))
}

fn sig_name(n: i32) -> String {
    match n {
        1 => "SIGHUP".into(),
        2 => "SIGINT".into(),
        9 => "SIGKILL".into(),
        13 => "SIGPIPE".into(),
        15 => "SIGTERM".into(),
        n => format!("SIG{n}"),
    }
}

fn write_meta(d: &Path, m: &Value, a: H) -> Result<()> {
    let tmp = d.join("meta.json.tmp");
    let text = blaze_json::to_string_in(m, blaze_json::WriteOptions::PRETTY, a)?;
    std::fs::write(&tmp, text.as_str().as_bytes())?;
    std::fs::rename(tmp, d.join("meta.json"))?;
    Ok(())
}

fn read_meta(d: &Path, a: H) -> Result<Option<Value>> {
    let path = d.join("meta.json");
    let bytes = match std::fs::read(&path) {
        Ok(bytes) => bytes,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(None),
        Err(e) => return Err(Error::msg(format!("read {}: {e}", path.display()))),
    };
    Ok(Some(json::read_bytes(&bytes, a).with_context(|| format!("decode {}", path.display()))?))
}

fn mtime_ms(p: &Path) -> Option<u64> {
    let age = std::fs::metadata(p).ok()?.modified().ok()?.duration_since(UNIX_EPOCH).ok()?;
    u64::try_from(age.as_millis()).ok()
}

fn size(p: &Path) -> u64 { std::fs::metadata(p).map(|m| m.len()).unwrap_or(0) }

/// Fill per-stage pid/exit/bytes/times from the stage files and the run's status.
fn overlay(d: &Path, m: &mut Value, live: bool, a: H) {
    let ended = !live;
    let status_str = if live {
        "running"
    } else if J::of(m).k("end_ms").is_null() {
        "lost" // the daemon stopped while it ran
    } else if !J::of(m).k("signal").is_null() {
        "killed"
    } else {
        "exited"
    };
    json::set(m, "status", status_str, a);
    if let Some(stages) = m.get_mut("stages").and_then(Value::as_list_mut) {
        for (k, s) in stages.iter_mut().enumerate() {
            let pidf = d.join(format!("s{k}.pid"));
            let rcf = d.join(format!("s{k}.rc"));
            let pid = std::fs::read_to_string(&pidf).ok().and_then(|t| t.trim().parse::<u64>().ok());
            let rc = std::fs::read_to_string(&rcf).ok().and_then(|t| t.trim().parse::<i32>().ok());
            json::set(s, "pid", &pid, a);
            json::set(s, "exit_code", &rc, a);
            // bash reports a signal death as 128+N
            json::set(s, "signal", &rc.filter(|c| (129..160).contains(c)).map(|c| sig_name(c - 128)), a);
            json::set(s, "start_ms", &mtime_ms(&pidf), a);
            json::set(s, "end_ms", &mtime_ms(&rcf), a);
            let st_str = match (pid.is_some(), rc.is_some(), ended) {
                (_, true, _) => "done",
                (true, false, false) => "running",
                (true, false, true) => "unknown",
                (false, _, false) => "pending",
                (false, _, true) => "skipped",
            };
            json::set(s, "status", st_str, a);
            json::set(s, "stdout_bytes", &size(&d.join(format!("s{k}.out"))), a);
            json::set(s, "stderr_bytes", &size(&d.join(format!("s{k}.err"))), a);
        }
    }
}

/// Write the run's current state into the object index.
fn index(id: &str, a: H) {
    match (run_dir(id), status(id, false, a)) {
        (Ok(d), Ok(m)) => db::upsert_run(&m, &d, a),
        (Ok(_) | Err(_), Err(e)) | (Err(e), Ok(_)) => eprintln!("index {id}: {e:#}"),
    }
}

/// Startup: index every run on disk that isn't compacted yet (older runs, runs the last daemon
/// lost mid-flight), so the index covers runs from before it existed.
pub fn backfill(a: H) {
    let ids: Vec<String> = std::fs::read_dir(dir())
        .into_iter()
        .flatten()
        .flatten()
        .filter_map(|e| e.file_name().to_str().filter(|n| n.starts_with('r')).map(str::to_string))
        .collect();
    for id in ids {
        if run_dir(&id).is_ok() && !db::is_compacted(&id) && !store().live.lock().contains_key(&id) {
            index(&id, a);
        }
    }
}

fn status(id: &str, with_procs: bool, a: H) -> Result<Value> {
    status_at(id, &run_dir(id)?, with_procs, a)?.with_context(|| format!("no run {id}"))
}

fn status_at(id: &str, d: &Path, with_procs: bool, a: H) -> Result<Option<Value>> {
    let Some(mut m) = read_meta(d, a)? else { return Ok(None) };
    let live = store().live.lock().get(id).cloned();
    overlay(d, &mut m, live.is_some(), a);
    let final_out = terminal_files(&m, d).iter().map(|p| size(p)).fold(0u64, u64::saturating_add);
    json::set(&mut m, "final_out_bytes", &final_out, a);
    json::set(&mut m, "final_err_bytes", &size(&d.join("final.err")), a);
    if let (Some(l), true) = (live, with_procs) {
        let pid = *l.pid.lock();
        json::set(&mut m, "procs", &pid.map(|p| descendants(p, a)).unwrap_or_default(), a);
    }
    Ok(Some(m))
}

/// Serialize only the spawn with PTY setup. A slow command must not block new sessions.
pub(crate) fn capture(program: &str, args: &[&str]) -> std::io::Result<std::process::Output> {
    let child = {
        let _exec = crate::daemon::PTY_EXEC.lock();
        std::process::Command::new(program).args(args)
            .stdin(std::process::Stdio::null()).stdout(std::process::Stdio::piped()).stderr(std::process::Stdio::piped()).spawn()
    };
    child.and_then(std::process::Child::wait_with_output)
}

/// Live processes under `root` (inclusive), from ps.
fn descendants(root: u32, a: H) -> Vec<Value> {
    let Ok(o) = capture("ps", &["-axo", "pid=,ppid=,stat=,etime=,command="]) else { return vec![] };
    let text = String::from_utf8_lossy(&o.stdout);
    let mut rows = vec![];
    for line in text.lines() {
        let mut it = line.split_whitespace();
        let (Some(pid), Some(ppid), Some(stat), Some(etime)) = (it.next(), it.next(), it.next(), it.next()) else { continue };
        let (Ok(pid), Ok(ppid)) = (pid.parse::<u32>(), ppid.parse::<u32>()) else { continue };
        let command: Vec<&str> = it.collect();
        rows.push((pid, ppid, stat.to_string(), etime.to_string(), command.join(" ")));
    }
    let mut out = vec![];
    let mut walk = vec![(root, 0usize)];
    while let Some((p, depth)) = walk.pop() {
        if let Some(r) = rows.iter().find(|r| r.0 == p) {
            out.push(value!(in a; { "pid": r.0, "ppid": r.1, "depth": depth, "stat": r.2, "etime": r.3, "command": r.4 }));
        }
        for r in rows.iter().filter(|r| r.1 == p) {
            walk.push((r.0, depth + 1));
        }
    }
    out
}

/// Each run's meta as `status` gives it; a REPL's run (no session) also gets `owner`, the session its REPL's cells
/// were posted under, when the index knows one.
fn list(session: Option<u64>, limit: usize, before: Option<u64>, q: Option<&str>, a: H) -> Result<Value> {
    let q = q.map(str::trim).filter(|q| !q.is_empty()).map(str::to_lowercase);
    let root = dir();
    let mut out: Vec<Value> = vec![];
    let mut ids = vec![];
    visit_run_ids(&root, |n| {
        if before.map_or(true, |b| n < b) {
            ids.push(n);
        }
    })?;
    ids.sort_unstable_by(|a, b| b.cmp(a));
    let mut owners: BTreeMap<String, Option<u64>> = BTreeMap::new();
    for n in ids {
        if out.len() >= limit {
            break;
        }
        let id = format!("r{n}");
        // A run may be awaiting its first metadata write or have been removed since the scan.
        let Some(mut m) = status_at(&id, &root.join(&id), false, a)? else { continue };
        if session.is_some() && J::of(&m).k("session").u64() != session {
            continue;
        }
        if let Some(q) = &q {
            if id != *q && !J::of(&m).k("cmd").str().is_some_and(|c| c.to_lowercase().contains(q.as_str())) {
                continue;
            }
        }
        let repl = J::of(&m)
            .k("session")
            .is_null()
            .then(|| J::of(&m).k("repl").str().map(str::to_owned))
            .flatten();
        if let Some(repl) = repl {
            let owner = *owners.entry(repl.clone()).or_insert_with(|| crate::db::repl_owner(&repl));
            json::set(&mut m, "owner", &owner, a);
        }
        out.push(m);
    }
    Ok(value!(in a; { "runs": out }))
}

/// Files making up the caller-visible stdout: the last stage of each pipeline, in order.
fn terminal_files(m: &Value, d: &Path) -> Vec<PathBuf> {
    J::of(m)
        .k("pipelines")
        .items()
        .filter_map(|p| p.k("stages").list().last()?.as_u64())
        .map(|k| d.join(format!("s{k}.out")))
        .collect()
}

/// Read up to `max` bytes at `offset` of the concatenation of `files`.
fn read_concat(files: &[PathBuf], mut offset: u64, max: usize) -> Result<(Vec<u8>, u64)> {
    use std::io::{Read, Seek, SeekFrom};
    let mut data = vec![];
    let mut total = 0u64;
    for f in files {
        let len = size(f);
        total = total.checked_add(len).context("run output length overflow")?;
        if data.len() >= max {
            continue;
        }
        if offset >= len {
            offset -= len;
            continue;
        }
        let mut fh = std::fs::File::open(f)?;
        fh.seek(SeekFrom::Start(offset))?;
        let want = (max - data.len()).min(usize::try_from(len - offset).unwrap_or(usize::MAX));
        let start = data.len();
        data.try_reserve(want).context("reserve run output buffer")?;
        // want is bounded by max - start, and read returns at most want.
        data.resize(start + want, 0);
        let n = loop {
            match fh.read(data.get_mut(start..).context("invalid run output buffer offset")?) {
                Err(e) if e.kind() == std::io::ErrorKind::Interrupted => continue,
                result => break result?,
            }
        };
        data.truncate(start + n);
        offset = 0;
    }
    Ok((data, total))
}

/// One write of a stage's tee: when, where in which stream file, how long.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Chunk {
    pub ts_ms: u64,
    pub offset: u64,
    pub len: u32,
    pub err: bool,
}

const IDX_REC: usize = 24;

/// The chunk index file of a stage stream file (`sN.out` / `sN.err` -> `sN.idx`) and the stream's tag there.
fn idx_of(path: &Path) -> Option<(PathBuf, u8)> {
    let stream = match path.extension()?.to_str()? {
        "out" => 0,
        "err" => 1,
        _ => return None,
    };
    let stem = path.file_stem()?.to_str()?;
    stem.strip_prefix('s')?.parse::<usize>().ok()?;
    Some((path.with_extension("idx"), stream))
}

/// A stage's chunk index, in write order; None when it has none (a run from before the index).
pub fn chunks(idx: &Path) -> Option<Vec<Chunk>> {
    let b = std::fs::read(idx).ok()?;
    b.chunks_exact(IDX_REC)
        .map(|r| {
            Some(Chunk {
                ts_ms: u64::from_le_bytes(r.get(..8)?.try_into().ok()?),
                offset: u64::from_le_bytes(r.get(8..16)?.try_into().ok()?),
                len: u32::from_le_bytes(r.get(16..20)?.try_into().ok()?),
                err: *r.get(20)? == 1,
            })
        })
        .collect()
}

/// For a stage stream file: (offset, ts_ms) of each of its chunks, by offset (the archive's line timestamps).
pub fn chunk_times(path: &Path) -> Option<Vec<(u64, u64)>> {
    let (idx, stream) = idx_of(path)?;
    let mut v: Vec<(u64, u64)> = chunks(&idx)?.into_iter().filter(|c| u8::from(c.err) == stream).map(|c| (c.offset, c.ts_ms)).collect();
    v.sort_unstable();
    Some(v)
}

/// stdout and stderr together in the order they were written: the stage's (or, for None, every terminal stage's
/// stdout and every stage's stderr), as `chunks` of `{err, data}`; `offset` counts bytes of that merged sequence.
fn read_ordered(id: &str, stage: Option<usize>, offset: u64, max: usize, wait_ms: u64, a: H) -> Result<Value> {
    let d = run_dir(id)?;
    let m = read_meta(&d, a)?.with_context(|| format!("no run {id}"))?;
    let jm = J::of(&m);
    let n = jm.k("stages").list().len();
    let terminal: Vec<usize> = match stage {
        Some(k) if k >= n => return Err(Error::msg(format!("run {id} has {n} stages (0..{})", n.saturating_sub(1)))),
        Some(k) => vec![k],
        None => jm.k("pipelines").items().filter_map(|p| p.k("stages").list().last()?.as_u64())
            .map(usize::try_from).collect::<Result<Vec<_>, _>>()?,
    };
    let stages: Vec<usize> = stage.map_or_else(|| (0..n).collect(), |k| vec![k]);
    if !stages.iter().any(|k| d.join(format!("s{k}.idx")).exists()) && jm.k("end_ms").u64().is_some() {
        return Err(Error::msg(format!("run {id} has no chunk index (it ran before the index existed): read out and err")));
    }
    let deadline = Instant::now() + Duration::from_millis(wait_ms);
    loop {
        let done = !store().live.lock().contains_key(id);
        // (ts, stage, seq) orders the segments; within one stage the index is already in write order.
        let mut segs: Vec<(u64, usize, usize, Chunk)> = vec![];
        for &k in &stages {
            let Some(cs) = chunks(&d.join(format!("s{k}.idx"))) else { continue };
            for (i, c) in cs.into_iter().enumerate() {
                if c.err || terminal.contains(&k) {
                    segs.push((c.ts_ms, k, i, c));
                }
            }
        }
        segs.sort_unstable_by_key(|s| (s.0, s.1, s.2));
        let total = segs.iter().try_fold(0u64, |sum, s| sum.checked_add(u64::from(s.3.len)))
            .context("merged run output length overflow")?;
        let mut out: Vec<(bool, Vec<u8>)> = vec![];
        let (mut pos, mut taken) = (0u64, 0usize);
        for (_, k, _, c) in &segs {
            let len = u64::from(c.len);
            if pos + len <= offset {
                pos += len;
                continue;
            }
            if taken >= max {
                break;
            }
            let skip = offset.saturating_sub(pos);
            let want = usize::try_from(len - skip).unwrap_or(usize::MAX).min(max - taken);
            let path = d.join(format!("s{k}.{}", if c.err { "err" } else { "out" }));
            let start = c.offset.checked_add(skip).context("run chunk offset overflow")?;
            let (bytes, _) = read_concat(&[path], start, want)?;
            let count = u64::try_from(bytes.len())?;
            let short = count < len - skip;
            taken += bytes.len();
            pos += skip + count;
            match out.last_mut() {
                Some((e, b)) if *e == c.err => b.extend_from_slice(&bytes),
                Some(_) | None => out.push((c.err, bytes)),
            }
            if short {
                break; // the file is shorter than its index says (still being written): read the rest next time
            }
        }
        let next = offset.checked_add(u64::try_from(taken)?).context("merged output offset overflow")?;
        let eof = next >= total;
        if taken > 0 || done || Instant::now() >= deadline {
            let chunks: Vec<Value> = out
                .iter()
                .map(|(e, b)| {
                    let s: &str = &String::from_utf8_lossy(b);
                    value!(in a; { "err": e, "data": s })
                })
                .collect();
            return Ok(value!(in a; { "chunks": chunks, "offset": offset, "next_offset": next, "size": total, "eof": eof, "done": done }));
        }
        std::thread::sleep(Duration::from_millis(50));
    }
}

fn read(id: &str, stage: Option<usize>, stream: &str, offset: u64, max: usize, wait_ms: u64, a: H) -> Result<Value> {
    if stream == "ordered" {
        return read_ordered(id, stage, offset, max, wait_ms, a);
    }
    let d = run_dir(id)?;
    let m = read_meta(&d, a)?.with_context(|| format!("no run {id}"))?;
    let files = match (stage, stream) {
        (Some(k), "out" | "stdout") => vec![d.join(format!("s{k}.out"))],
        (Some(k), "err" | "stderr") => vec![d.join(format!("s{k}.err"))],
        (None, "out" | "stdout" | "final") => terminal_files(&m, &d),
        (None, "err" | "stderr") => vec![d.join("final.err")],
        (Some(_) | None, s) => return Err(Error::msg(format!("bad stream {s:?} (out | err | final)"))),
    };
    if let Some(k) = stage {
        let n = J::of(&m).k("stages").list().len();
        if k >= n {
            return Err(Error::msg(format!("run {id} has {n} stages (0..{})", n.saturating_sub(1))));
        }
    }
    let deadline = Instant::now() + Duration::from_millis(wait_ms);
    loop {
        // Check liveness before reading, so `done` with `eof` means nothing more can arrive.
        let done = !store().live.lock().contains_key(id);
        let (mut data, total) = read_concat(&files, offset, max)?;
        // Don't split a UTF-8 character across reads.
        let end = offset.checked_add(u64::try_from(data.len())?).context("run output offset overflow")?;
        let keep = match core::str::from_utf8(&data) {
            Ok(_) => data.len(),
            Err(e) if e.error_len().is_none() && !(done && end >= total) => e.valid_up_to(),
            Err(_) => data.len(),
        };
        data.truncate(keep);
        let next = offset.checked_add(u64::try_from(keep)?).context("run output offset overflow")?;
        let eof = next >= total;
        if !data.is_empty() || done || Instant::now() >= deadline {
            let text: &str = &String::from_utf8_lossy(&data);
            return Ok(value!(in a; {
                "data": text, "offset": offset, "next_offset": next, "size": total,
                "eof": eof, "done": done,
            }));
        }
        std::thread::sleep(Duration::from_millis(50));
    }
}

fn kill(id: &str, a: H) -> Result<Value> {
    run_dir(id)?;
    let Some(l) = store().live.lock().get(id).cloned() else { return Ok(value!(in a; { "ok": true, "running": false })) };
    if !signal_group(&l, blaze_sys::posix::signal::SIGTERM).with_context(|| format!("terminate run {id}"))? {
        return Ok(value!(in a; { "ok": true, "running": false }));
    }
    let mut done = l.done.clone();
    let live = Arc::downgrade(&l);
    blaze_tasks::spawn(async move {
        if blaze_tasks::time::timeout(Duration::from_secs(3), done.wait_for(|d| *d)).await.is_err() {
            let Some(l) = live.upgrade() else { return };
            if let Err(e) = signal_group(&l, blaze_sys::posix::signal::SIGKILL) {
                eprintln!("kill run group: {e}");
            }
        }
    });
    Ok(value!(in a; { "ok": true, "running": true }))
}

async fn wait(id: &str, timeout_ms: Option<u64>, a: H) -> Result<Value> {
    run_dir(id)?;
    let live = store().live.lock().get(id).cloned();
    if let Some(l) = live {
        let mut done = l.done.clone();
        let fut = done.wait_for(|d| *d);
        let completed = match timeout_ms {
            Some(t) => match blaze_tasks::time::timeout(Duration::from_millis(t), fut).await {
                Ok(completed) => completed,
                Err(_) => return status(id, false, a),
            },
            None => fut.await,
        };
        drop(completed.with_context(|| format!("waiting for run {id} to finish"))?);
    }
    status(id, false, a)
}

/// Called from the daemon's blocking request handler (inside the task runtime's blocking pool): the answer as the
/// record a `Reply::Record` carries, in `a`.
pub fn handle(req: RunReq, a: H) -> Result<Map> {
    let v = handle_value(req, a)?;
    proto::record(v, a)
}

/// [`handle`]'s answer as the JSON object the run's internals build.
fn handle_value(req: RunReq, a: H) -> Result<Value> {
    match req {
        RunReq::Run { cmd, cwd, env, clear_env, session, parent, stdin, repl } => {
            let mut env: BTreeMap<String, String> = env.iter().map(|(k, v)| (proto::owned(k), proto::owned(v))).collect();
            if let Some(r) = repl {
                env.insert("HARNESS_REPL".into(), proto::owned(&r));
            }
            spawn(
                proto::owned(&cmd),
                cwd.as_ref().map(proto::owned),
                env,
                clear_env,
                session,
                parent.as_ref().map(proto::owned),
                stdin.as_ref().map(proto::owned),
                None,
                false,
                a,
            )
        }
        RunReq::RunStdin { id, data, close } => run_stdin(&id, data.as_deref(), close, a),
        RunReq::RunStatus { id } => run_status(&id, a),
        RunReq::Runs { session, limit, before, q } => list(session, limit.unwrap_or(50), before, q.as_deref(), a),
        RunReq::RunRead { id, stage, stream, offset, max_bytes, wait_ms } => {
            run_read(&id, stage, stream.as_str(), offset, max_bytes, wait_ms, a)
        }
        RunReq::RunKill { id } => run_kill(&id, a),
        RunReq::RunWait { id, timeout_ms } => run_wait(&id, timeout_ms, a),
    }
}

/// `run_status`: the run's meta with its live processes (object.rs's `info` reads it too).
pub fn run_status(id: &str, a: H) -> Result<Value> { status(id, true, a) }

/// `run_stdin`: write to a live run's stdin, then close it if asked.
pub fn run_stdin(id: &str, data: Option<&str>, close: bool, a: H) -> Result<Value> { write_stdin(id, data, close, a) }

/// `run_kill`: TERM the run's process group, KILL it 3 s later if it still runs. Call inside the runtime's blocking pool.
pub fn run_kill(id: &str, a: H) -> Result<Value> {
    blaze_tasks::runtime::Handle::try_current().context("run kill requires a task runtime")?;
    kill(id, a)
}

/// `run_wait`: block until the run ends (or `timeout_ms` passes), then its status. Call inside the runtime's blocking
/// pool.
pub fn run_wait(id: &str, timeout_ms: Option<u64>, a: H) -> Result<Value> {
    blaze_tasks::runtime::Handle::try_current().context("run wait requires a task runtime")?.block_on(wait(id, timeout_ms, a))
}

/// `run_read`: up to `max_bytes` (1 MiB when None, at most 16 MiB) of a stream at `offset`, waiting up to `wait_ms`
/// (at most a minute) for data.
pub fn run_read(id: &str, stage: Option<usize>, stream: &str, offset: u64, max_bytes: Option<usize>, wait_ms: u64, a: H) -> Result<Value> {
    read(id, stage, stream, offset, max_bytes.unwrap_or(1 << 20).min(16 << 20), wait_ms.min(60_000), a)
}

/// `harness tee FILE`: copy stdin to FILE and stdout. When stdout's reader goes away (EPIPE),
/// keep copying into FILE until stdin ends, so the upstream stage runs to completion.
pub fn tee(path: &str) -> Result<()> {
    use std::io::{Read, Write};
    let mut f = std::fs::File::create(path).with_context(|| format!("create {path}"))?;
    // A stage stream file gets its chunk index records (shared by the stage's out and err tees; O_APPEND keeps each
    // 24-byte record whole).
    let mut idx = idx_of(Path::new(path)).and_then(|(p, s)| Some((std::fs::OpenOptions::new().create(true).append(true).open(p).ok()?, s)));
    let mut at = 0u64;
    let mut stdin = std::io::stdin().lock();
    let mut stdout = std::io::stdout().lock();
    let mut pass = true;
    let mut buf = vec![0u8; 64 * 1024];
    loop {
        let n = match stdin.read(&mut buf) {
            Ok(0) => break,
            Ok(n) => n,
            Err(e) if e.kind() == std::io::ErrorKind::Interrupted => continue,
            Err(e) => return Err(e.into()),
        };
        let chunk = buf.get(..n).context("tee read exceeded buffer")?;
        f.write_all(chunk)?;
        if let Some((ix, stream)) = idx.as_mut() {
            let mut rec = [0u8; IDX_REC];
            let mut record = rec.as_mut_slice();
            record.write_all(&now_ms().to_le_bytes())?;
            record.write_all(&at.to_le_bytes())?;
            record.write_all(&u32::try_from(n)?.to_le_bytes())?;
            record.write_all(&[*stream])?;
            ix.write_all(&rec)?;
        }
        at = at.checked_add(u64::try_from(n)?).context("tee offset overflow")?;
        if pass && (stdout.write_all(chunk).is_err() || stdout.flush().is_err()) {
            pass = false;
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn capture_drains_to_eof_and_stops_with_inherited_writer() -> std::io::Result<()> {
        use std::io::Write;
        let (reader, mut writer) = std::io::pipe()?;
        nonblocking(&reader)?;
        let active = Arc::new(());
        writer.write_all(b"before exit")?;
        drop(writer);
        let mut out = Vec::new();
        drain_stderr(reader, &mut out, Arc::downgrade(&active))?;
        assert_eq!(out, b"before exit");

        let (reader, mut writer) = std::io::pipe()?;
        nonblocking(&reader)?;
        writer.write_all(b"after cutoff")?;
        let stopped = Arc::downgrade(&active);
        drop(active);
        drain_stderr(reader, &mut out, stopped)?;
        assert_eq!(out, b"before exit");
        drop(writer);
        Ok(())
    }

    fn sp(s: &str) -> Option<Vec<(String, Vec<String>)>> {
        split(s).map(|v| v.into_iter().map(|(o, st)| (o.text().to_string(), st)).collect())
    }

    #[test]
    fn stdin_stops_when_leader_exits_even_if_reader_survives() -> std::io::Result<()> {
        let (_reader, pipe) = std::io::pipe()?;
        nonblocking(&pipe)?;
        let mut input = RunInput { pipe, initial: Some("prefix".into()) };
        let error = input.send_initial(&Mutex::new(None)).unwrap_err();
        assert_eq!(error.kind(), std::io::ErrorKind::BrokenPipe);
        Ok(())
    }

    #[test]
    fn splits() {
        assert_eq!(sp("seq 1 9 | head -n3"), Some(vec![(";".into(), vec!["seq 1 9".into(), "head -n3".into()])]));
        assert_eq!(sp("false && echo no || echo yes").map(|stages| stages.len()), Some(3));
        assert_eq!(sp("echo 'a|b' \"$(x | y)\" | wc 2>&1").as_deref().and_then(|v| v.first()).map(|s| s.1.len()), Some(2));
        assert_eq!(sp("cd x && { a; b; } | c").and_then(|v| v.into_iter().nth(1)).map(|s| s.1), Some(vec!["{ a; b; }".to_string(), "c".into()]));
        assert!(sp("sleep 1 &").is_none());
        assert!(sp("for i in 1 2; do echo $i; done").is_none());
        assert!(sp("cat <<EOF\nx\nEOF").is_none());
        assert!(sp("a |").is_none());
        assert_eq!(sp("a &> f; b").map(|stages| stages.len()), Some(2));
    }
}
