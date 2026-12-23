//! The object API, Durable-Object style: every agent PTY (`s7`, kind claude|codex|cursor|shell), run
//! (`r12`, kind proc) and run stage (`r12.0`) is an object with an id, an optional name (unique among
//! running objects), a parent, append-only streams (indexed in db.rs) and RPC methods.
//!
//! Socket ops (daemon.rs routes them here):
//!   spawn_object {kind, name?, model?, effort?, prompt?, cmd?, cwd?, env?, args?, parent?: "s5"|"r9"|5, session?, stdin?, live_stdin?, cols?, rows?, mode?: "chat"|"tui"}
//!       -> {id, kind, name, existing}. Get-or-create: a live object holding `name` is returned instead
//!       (error if it is another kind). Atomic: one lock covers the lookup and the start.
//!       Procs get a live stdin pipe unless live_stdin: false.
//!   object {id}  (id or a name) -> {id, kind, name, parent, status, exit_code, signal, cwd, ...}
//!   rpc {id, method, args} -> per kind:
//!     sessions: prompt {text, submit?=true} (the daemon's per-kind injection: `send`), input {data},
//!               interrupt {key?} (Esc for agents, Ctrl-C for shell), resize {cols, rows}, kill,
//!               signal {sig}, screen, info, sync (bring a terminal agent's messages stream up to date now), forget
//!     runs:     stdin {data?, close?}, close_stdin, kill (TERM then KILL), signal {sig}, interrupt (INT),
//!               info, wait {timeout_ms?}, read {stage?, stream?, offset?, max_bytes?, wait_ms?}
//!     stages:   info, read {stream?, offset?, ...}
//! The old ops (send, screen, resize, kill, run_kill, run_read, ...) stay as aliases.
use blaze_sys::posix::signal;
use crate::daemon::Daemon;
use crate::err::{Context, Error, Result};
use crate::json::{self, J};
use crate::proto::{self, H, List, Map, Reply, Request as Req, Value};
use crate::sync::Mutex;
use crate::{db, messages, runs};
use blaze_data::value;
use std::collections::BTreeMap;
use std::sync::Arc;

static SPAWN: Mutex<()> = Mutex::new(());

pub enum Target {
    Session(u64),
    Run(String),
    Stage(String, usize),
}

pub fn parse(id: &str) -> Option<Target> {
    if let Some(n) = id.strip_prefix('s').and_then(|n| n.parse().ok()) {
        return Some(Target::Session(n));
    }
    let rest = id.strip_prefix('r')?;
    match rest.split_once('.') {
        Some((r, k)) if r.bytes().all(|b| b.is_ascii_digit()) => Some(Target::Stage(format!("r{r}"), k.parse().ok()?)),
        None if !rest.is_empty() && rest.bytes().all(|b| b.is_ascii_digit()) => Some(Target::Run(id.to_string())),
        Some(_) | None => None,
    }
}

/// The live object holding `name`.
fn live_named(d: &Daemon, name: &str) -> Option<String> {
    let s = d.sessions.lock().values().find(|s| s.name.as_deref() == Some(name) && s.exit.lock().is_none()).map(|s| s.id);
    s.map(|n| format!("s{n}")).or_else(|| runs::live_named(name))
}

/// An object id from an id or a name (live holder first, then the most recent object with that name).
pub fn resolve(d: &Daemon, id_or_name: &str) -> Result<String> {
    if parse(id_or_name).is_some() {
        return Ok(id_or_name.to_string());
    }
    if let Some(id) = live_named(d, id_or_name) {
        return Ok(id);
    }
    let past = db::object_by_name(id_or_name);
    past.ok_or_else(|| Error::msg(format!("no object {id_or_name:?} (want s7, r12, r12.0 or a name)")))
}

fn kind_of(d: &Daemon, id: &str, a: H) -> String {
    match parse(id) {
        Some(Target::Session(n)) => d.get(n).map(|s| s.kind.clone()).ok().or_else(|| db::object_kind_meta(id, a).map(|k| k.0)).unwrap_or_default(),
        Some(Target::Run(_)) => "proc".into(),
        Some(Target::Stage(..)) => "stage".into(),
        None => String::new(),
    }
}

fn session_num(v: Option<&Value>, a: H) -> Result<Option<u64>> {
    Ok(match v {
        None | Some(Value::Null) => None,
        Some(Value::Int(n)) => n.as_u64(),
        Some(Value::Float(_)) => None,
        Some(Value::Text(s)) => match parse(s.as_str()) {
            Some(Target::Session(n)) => Some(n),
            Some(Target::Run(_) | Target::Stage(_, _)) | None => return Err(Error::msg(format!("parent {:?} of an agent must be a session (s7)", s.as_str()))),
        },
        Some(other) => return Err(Error::msg(format!("bad parent {}", json::line(other, a)))),
    })
}

/// `spawn_object`: get-or-create the object `opts` describes; its `{id, kind, name, existing}` record in `a`.
pub fn spawn(d: &Arc<Daemon>, opts: &Map, a: H) -> Result<Map> {
    proto::record(spawn_value(d, Value::Map(opts.copy_in(a)), a)?, a)
}

fn spawn_value(d: &Arc<Daemon>, mut v: Value, a: H) -> Result<Value> {
    let kind = J::of(&v).k("kind").str().context("spawn_object needs kind")?.to_owned();
    let kind = if kind == "run" { "proc" } else { kind.as_str() };
    let name = J::of(&v).k("name").str().map(str::to_string);
    let _g = SPAWN.lock();
    if let Some(n) = &name {
        if let Some(id) = live_named(d, n) {
            let k = kind_of(d, &id, a);
            if k != kind {
                return Err(Error::msg(format!("name {n:?} is held by running {k} object {id}, not a {kind}")));
            }
            return Ok(value!(in a; { "id": id, "kind": k, "name": n, "existing": true }));
        }
    }
    // A parent may be given by name.
    let parent_str = J::of(&v).k("parent").str().map(str::to_owned);
    if let Some(p) = parent_str {
        let resolved = resolve(d, &p)?;
        json::set(&mut v, "parent", &resolved, a);
    }
    let jv = J::of(&v);
    let cwd = jv.k("cwd").str().map(str::to_string);
    let env: BTreeMap<String, String> = v
        .get("env")
        .and_then(Value::as_map)
        .and_then(|m| m.iter().map(|(k, v)| Some((k.to_owned(), v.as_str()?.to_owned()))).collect())
        .unwrap_or_default();
    let id = if kind == "proc" {
        let cmd = jv.k("cmd").str().context("spawn_object proc needs cmd")?.to_string();
        let (mut session, mut parent) = (jv.k("session").u64(), None);
        match v.get("parent") {
            None | Some(Value::Null) => {}
            Some(Value::Int(n)) => session = n.as_u64(),
            Some(Value::Float(_)) => session = None,
            Some(Value::Text(p)) => match parse(p.as_str()) {
                Some(Target::Session(n)) => session = Some(n),
                Some(Target::Run(r)) => parent = Some(r),
                Some(Target::Stage(_, _)) | None => return Err(Error::msg(format!("parent {:?} must be a session (s7) or a run (r12)", p.as_str()))),
            },
            Some(other) => return Err(Error::msg(format!("bad parent {}", json::line(other, a)))),
        }
        let r = runs::spawn(
            cmd, cwd, env, jv.k("clear_env").bool().unwrap_or(false), session, parent, jv.k("stdin").str().map(str::to_string),
            name.clone(), jv.k("live_stdin").bool().unwrap_or(true), a,
        )?;
        J::of(&r).k("id").str().unwrap_or_default().to_string()
    } else {
        let mut args: Vec<String> = v
            .get("args")
            .and_then(Value::as_list)
            .and_then(|l| l.iter().map(|x| x.as_str().map(str::to_owned)).collect())
            .unwrap_or_default();
        let parent = session_num(v.get("parent"), a)?;
        let model = jv.k("model").str().map(str::to_string);
        let effort = jv.k("effort").str().map(str::to_string);
        if parent.is_some() {
            explicit_sub_agent(kind, name.as_deref(), model.as_deref(), effort.as_deref(), &args)?;
        }
        // Claude and Codex are chat sessions unless asked for their terminal UI (`mode: "tui"`, or `--tui` in args).
        let choice = crate::daemon::launch_choice(kind, &mut args, model, effort, jv.k("mode").is("tui"))?;
        let cols = u16::try_from(jv.k("cols").u64().unwrap_or(140)).context("cols out of range")?;
        let rows = u16::try_from(jv.k("rows").u64().unwrap_or(45)).context("rows out of range")?;
        let n = d.spawn_full(kind, &args, parent, cwd, jv.k("prompt").str(), name.clone(), &env, cols, rows, choice)?;
        format!("s{n}")
    };
    Ok(value!(in a; { "id": id, "kind": kind, "name": name, "existing": false }))
}

/// One object's current record, live state first, else the index, in `a`.
pub fn info(d: &Daemon, id: &str, a: H) -> Result<Map> {
    proto::record(info_value(d, id, a)?, a)
}

/// [`info`] as a [`Value`]. `a` holds the live session's row while it is read.
fn info_value(d: &Daemon, id: &str, a: H) -> Result<Value> {
    let id = resolve(d, id)?;
    Ok(match parse(&id) {
        Some(Target::Session(n)) => match d.get(n) {
            Ok(s) => {
                let i = s.info(a);
                let exit = *s.exit.lock();
                let parent = s.parent.map(|p| format!("s{p}"));
                value!(in a; {
                    "id": id, "kind": s.kind, "name": s.name, "parent": parent, "cwd": s.cwd,
                    "status": i.status.as_deref(), "exit_code": exit, "signal": null,
                    "created_ms": s.created_ms, "title": i.title.as_str(), "pid": s.pid(), "cols": i.cols, "rows": i.rows,
                })
            }
            Err(_) => known(&id, a)?,
        },
        Some(Target::Run(r)) => {
            let m = runs::run_status(&r, a)?;
            let jm = J::of(&m);
            let parent = jm.k("parent").str().map(str::to_string).or(jm.k("session").u64().map(|s| format!("s{s}")));
            let stages = jm.k("stages").list().len();
            value!(in a; {
                "id": r, "kind": "proc", "name": jm.k("name").get(), "parent": parent, "cwd": jm.k("cwd").get(), "cmd": jm.k("cmd").get(),
                "status": jm.k("status").get(), "exit_code": jm.k("exit_code").get(), "signal": jm.k("signal").get(), "created_ms": jm.k("start_ms").get(),
                "ended_ms": jm.k("end_ms").get(), "pid": jm.k("pid").get(),
                "stages": stages,
            })
        }
        Some(Target::Stage(r, k)) => {
            let m = runs::run_status(&r, a)?;
            let jm = J::of(&m);
            let s = jm.k("stages").i(k).get().ok_or_else(|| Error::msg(format!("run {r} has no stage {k}")))?;
            let js = J::of(s);
            value!(in a; {
                "id": id, "kind": "stage", "name": null, "parent": r, "cwd": jm.k("cwd").get(), "cmd": js.k("text").get(), "status": js.k("status").get(),
                "exit_code": js.k("exit_code").get(), "signal": js.k("signal").get(), "created_ms": js.k("start_ms").get(), "ended_ms": js.k("end_ms").get(), "pid": js.k("pid").get(),
            })
        }
        None => return Err(Error::msg(format!("bad object id {id:?}"))),
    })
}

fn known(id: &str, a: H) -> Result<Value> {
    let v = db::object(id, a);
    if v.is_null() {
        return Err(Error::msg(format!("no object {id}")));
    }
    Ok(v)
}

fn sig_num(v: Option<&Value>) -> Result<i32> {
    if let Some(n) = v.and_then(Value::as_i64) {
        return i32::try_from(n).map_err(|e| Error::msg(format!("invalid signal {n}: {e}")));
    }
    let s = v.and_then(Value::as_str).unwrap_or("TERM").to_ascii_uppercase();
    Ok(match s.trim_start_matches("SIG") {
        "HUP" => signal::SIGHUP,
        "INT" => signal::SIGINT,
        "QUIT" => signal::SIGQUIT,
        "KILL" => signal::SIGKILL,
        "USR1" => signal::SIGUSR1,
        "USR2" => signal::SIGUSR2,
        "TERM" => signal::SIGTERM,
        "STOP" => signal::SIGSTOP,
        "CONT" => signal::SIGCONT,
        "WINCH" => signal::SIGWINCH,
        other => other.parse().with_context(|| format!("unknown signal {s:?}"))?,
    })
}

/// Dispatch one RPC. `handle` runs an old-style socket request (so `prompt` goes through the same
/// per-kind `send` path as every other client).
/// `args` is the call's open record as the client sent it; the answer's texts are in `a`.
pub fn rpc(d: &Daemon, id: &str, method: &str, args: &Value, handle: impl Fn(Req) -> Result<Reply>, a: H) -> Result<Reply> {
    let ja = J::of(args);
    let id = resolve(d, id)?;
    let arg = |k: &str| ja.k(k).str().map(str::to_string);
    let arg_text = |k: &str| ja.k(k).str().map(|s| proto::text(s, a));
    match parse(&id) {
        Some(Target::Session(n)) => match method {
            "prompt" | "send" => {
                let mut images = List::new_in(a);
                for s in ja.k("images").list().iter().filter_map(Value::as_str) {
                    let image = proto::Str::try_from_str_in(s, a)?;
                    images.try_push(image).map_err(|refused| refused.why)?;
                }
                handle(Req::Send {
                    id: n,
                    text: arg_text("text").context("prompt needs args.text")?,
                    raw: false,
                    submit: ja.k("submit").bool(),
                    images,
                })
            }
            "input" => handle(Req::Send {
                id: n,
                text: arg_text("data").context("input needs args.data")?,
                raw: true,
                submit: None,
                images: List::new_in(a),
            }),
            "interrupt" => {
                let s = d.get(n)?;
                if s.chat.is_some() && arg("key").is_none() {
                    s.chat_interrupt()?;
                    return Ok(Reply::Ok);
                }
                let key = arg("key").unwrap_or_else(|| if s.kind == "shell" { "\x03".into() } else { "\x1b".into() });
                s.write(key.as_bytes())?;
                Ok(Reply::Ok)
            }
            "resize" => handle(Req::Resize {
                id: n,
                cols: u16::try_from(ja.k("cols").u64().context("resize needs cols")?).context("cols out of range")?,
                rows: u16::try_from(ja.k("rows").u64().context("resize needs rows")?).context("rows out of range")?,
            }),
            "kill" => handle(Req::Kill { id: n }),
            "forget" => handle(Req::Forget { id: n }),
            "rename" => handle(Req::Rename { id: n, title: arg_text("title").context("rename needs args.title (\"\": its name taken away)")? }),
            "signal" => {
                d.get(n)?.signal(sig_num(args.get("sig"))?)?;
                Ok(Reply::Ok)
            }
            "screen" => handle(Req::Screen { id: n }),
            "info" | "status" => info(d, &id, a).map(Reply::Record),
            "sync" => {
                messages::sync_object(&id, a)?;
                Ok(Reply::Ok)
            }
            m => return Err(Error::msg(format!("{id} ({}) has no method {m:?} (prompt input interrupt resize kill signal screen info sync forget rename)", kind_of(d, &id, a)))),
        },
        Some(Target::Run(r)) => {
            let rec = |v: Value| proto::record(v, a).map(Reply::Record);
            match method {
                "stdin" => rec(runs::run_stdin(&r, ja.k("data").str(), ja.k("close").bool().unwrap_or(false), a)?),
                "close_stdin" => rec(runs::run_stdin(&r, None, true, a)?),
                "kill" => rec(runs::run_kill(&r, a)?),
                "interrupt" => rec(runs::signal(&r, signal::SIGINT, a)?),
                "signal" => {
                    let sig = sig_num(args.get("sig"))?;
                    if sig == signal::SIGTERM && ja.k("sig").is_null() { rec(runs::run_kill(&r, a)?) } else { rec(runs::signal(&r, sig, a)?) }
                }
                "info" | "status" => info(d, &id, a).map(Reply::Record),
                "wait" => {
                    runs::run_wait(&r, ja.k("timeout_ms").u64(), a)?;
                    info(d, &r, a).map(Reply::Record)
                }
                "read" => rec(read(&r, ja.k("stage").u64().map(usize::try_from).transpose()?, args, a)?),
                m => return Err(Error::msg(format!("{id} (proc) has no method {m:?} (stdin close_stdin kill signal interrupt info wait read)"))),
            }
        }
        Some(Target::Stage(r, k)) => match method {
            "info" | "status" => info(d, &id, a).map(Reply::Record),
            "read" => proto::record(read(&r, Some(k), args, a)?, a).map(Reply::Record),
            m => return Err(Error::msg(format!("{id} (stage) has no method {m:?} (info read)"))),
        },
        None => return Err(Error::msg(format!("bad object id {id:?}"))),
    }
}

fn read(id: &str, stage: Option<usize>, args: &Value, a: H) -> Result<Value> {
    let ja = J::of(args);
    runs::run_read(
        id,
        stage,
        ja.k("stream").str().unwrap_or(harness_proto::msg::DEFAULT_STREAM),
        ja.k("offset").u64().unwrap_or(0),
        ja.k("max_bytes").u64().map(usize::try_from).transpose()?,
        ja.k("wait_ms").u64().unwrap_or(0),
        a,
    )
}

/// An agent another agent starts says what it is: a name (its row in the tree, and how it is found again), the model
/// and, when the model's listed entry takes one, the reasoning effort. A default picked silently is how a lane ran at the wrong
/// effort (2026-11-09), so none is picked here. `--model`/`--effort` in `args` are refused for the same reason: the
/// fields are the one place they are said.
///
/// # Errors
/// Naming each missing or doubled field.
fn explicit_sub_agent(kind: &str, name: Option<&str>, model: Option<&str>, effort: Option<&str>, args: &[String]) -> Result<()> {
    if !matches!(kind, "claude" | "codex" | "cursor") {
        return Ok(());
    }
    let mut missing = Vec::new();
    if name.map_or(true, str::is_empty) {
        missing.push("name");
    }
    if model.map_or(true, str::is_empty) {
        missing.push("model");
    }
    // The effort is required exactly when the model's listed entry takes efforts: a kind that has listed none yet
    // (codex before its first start) or a model without efforts (cursor) cannot be given one (models::check).
    let takes_effort = model.is_some_and(|m| {
        crate::chat::models::snapshot().get(kind).and_then(|l| l.iter().find(|c| c.is(m))).is_some_and(|c| !c.efforts.is_empty())
    });
    if takes_effort && effort.map_or(true, str::is_empty) {
        missing.push("effort");
    }
    if !missing.is_empty() {
        return Err(Error::msg(format!("a {kind} sub agent needs an explicit {}: spawn('{kind}', {{ name, model, effort, prompt }})", missing.join(", "))));
    }
    if let Some(flag) = args.iter().find(|a| ["--model", "--effort"].iter().any(|f| a == f || a.starts_with(&format!("{f}=")))) {
        return Err(Error::msg(format!("{flag} in args: say the model and effort as spawn's own model and effort fields")));
    }
    Ok(())
}
