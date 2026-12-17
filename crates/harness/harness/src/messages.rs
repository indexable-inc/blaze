//! The `messages` stream of an agent object: its conversation, normalized from the agent's own
//! transcript into JSON lines {object, role, kind: text|thinking|tool_call|tool_result|turn_end, tool, text, ts_ms}.
//! `turn_end` (role system) marks the agent going idle after a turn: Claude's `turn_duration` entry,
//! Codex's `task_complete` event (text = its last agent message). `Obj.reply()` waits on it.
//!
//! Claude: started with `--session-id <uuid>` (meta.claude_session), so its transcript is
//! ~/.claude/projects/<cwd slug>/<uuid>.jsonl (the profile keeps HOME, so it's the user's ~/.claude).
//! Codex: CODEX_HOME is ~/.harness/codex-home, rollouts at sessions/YYYY/MM/DD/rollout-*.jsonl; a
//! session claims the first unclaimed rollout whose session_meta cwd matches, started after it.
//!
//! The daemon polls running agents every 2s and appends new turns; on its first pass after a start it
//! rebuilds each messages file from the whole transcript, so the stream is a pure function of it.
use crate::err::{Context, Error, Result};
use crate::json::{self, J};
use crate::proto::{H, Value};
use crate::sync::Mutex;
use crate::{db, paths};
use blaze_data::value;
use std::collections::HashMap;
use std::io::{BufRead, Read, Seek, SeekFrom, Write};
use std::path::{Path, PathBuf};

struct Cursor {
    src: PathBuf,
    offset: u64,
    tools: HashMap<String, String>, // tool call id -> tool name
}

static CURSORS: Mutex<Option<HashMap<String, Cursor>>> = Mutex::new(None);

fn home() -> PathBuf { PathBuf::from(std::env::var_os("HOME").unwrap_or_default()) }

/// "2026-11-04T00:23:15.838Z" -> unix ms.
fn iso_ms(s: &str) -> Option<i64> {
    let b = s.as_bytes();
    let num = |r: core::ops::Range<usize>| s.get(r)?.parse::<i64>().ok();
    let (y, mo, d, h, mi, sec) = (num(0..4)?, num(5..7)?, num(8..10)?, num(11..13)?, num(14..16)?, num(17..19)?);
    let mut ms = 0;
    if b.get(19) == Some(&b'.') {
        let mut digits = s.get(20..)?.bytes().take_while(u8::is_ascii_digit);
        for _ in 0..3 {
            ms = ms * 10 + i64::from(digits.next().unwrap_or(b'0') - b'0');
        }
    }
    // days from civil (Howard Hinnant)
    let y2 = if mo <= 2 { y - 1 } else { y };
    let era = y2.div_euclid(400);
    let yoe = y2 - era * 400;
    let doy = (153 * (mo + if mo > 2 { -3 } else { 9 }) + 2) / 5 + d - 1;
    let doe = yoe * 365 + yoe / 4 - yoe / 100 + doy;
    let days = era * 146097 + doe - 719468;
    Some(((days * 24 + h) * 60 + mi) * 60_000 + sec * 1000 + ms)
}

fn as_text(v: &Value, a: H) -> String {
    match v {
        Value::Text(s) => s.as_str().to_owned(),
        Value::List(items) => items
            .iter()
            .map(|x| J::of(x).k("text").str().map(str::to_string).unwrap_or_else(|| as_text(x, a)))
            .collect::<Vec<_>>()
            .join("\n"),
        Value::Null => String::new(),
        Value::Bool(_) | Value::Int(_) | Value::Float(_) | Value::Bytes(_) | Value::Map(_) => json::line(v, a),
    }
}

fn claude_rows(o: &Value, tools: &mut HashMap<String, String>, a: H) -> Vec<Value> {
    let jo = J::of(o);
    let ty = jo.k("type").str().unwrap_or("");
    if ty == "system" && jo.k("subtype").is("turn_duration") {
        let ts = jo.k("timestamp").str().and_then(iso_ms);
        return vec![value!(in a; { "role": "system", "kind": "turn_end", "tool": null, "text": "", "ts_ms": ts })];
    }
    if ty != "user" && ty != "assistant" {
        return vec![];
    }
    let ts = jo.k("timestamp").str().and_then(iso_ms);
    let role = jo.k("message").k("role").str().unwrap_or(ty);
    let row = |kind: &str, tool: Option<&str>, text: String| value!(in a; { "role": role, "kind": kind, "tool": tool, "text": text, "ts_ms": ts });
    match jo.k("message").k("content").get() {
        Some(Value::Text(s)) => vec![row("text", None, s.as_str().to_owned())],
        Some(Value::List(blocks)) => blocks
            .iter()
            .filter_map(|b| {
                let jb = J::of(b);
                match jb.k("type").str()? {
                    "text" => Some(row("text", None, jb.k("text").str()?.to_string())),
                    "thinking" => Some(row("thinking", None, jb.k("thinking").str().unwrap_or("").to_string())),
                    "tool_use" => {
                        let name = jb.k("name").str().unwrap_or("");
                        if let Some(id) = jb.k("id").str() {
                            tools.insert(id.into(), name.into());
                        }
                        Some(row("tool_call", Some(name), jb.k("input").text(a)))
                    }
                    "tool_result" => {
                        let name = jb.k("tool_use_id").str().and_then(|i| tools.get(i)).cloned();
                        Some(row("tool_result", name.as_deref(), as_text(b.get("content").unwrap_or(&Value::Null), a)))
                    }
                    _ => None,
                }
            })
            .collect(),
        Some(Value::Null | Value::Bool(_) | Value::Int(_) | Value::Float(_) | Value::Bytes(_) | Value::Map(_)) | None => vec![],
    }
}

fn codex_rows(o: &Value, tools: &mut HashMap<String, String>, a: H) -> Vec<Value> {
    let jo = J::of(o);
    if jo.k("type").is("event_msg") && jo.k("payload").k("type").is("task_complete") {
        let ts = jo.k("timestamp").str().and_then(iso_ms);
        let text = jo.k("payload").k("last_agent_message").str().unwrap_or("");
        return vec![value!(in a; { "role": "system", "kind": "turn_end", "tool": null, "text": text, "ts_ms": ts })];
    }
    if !jo.k("type").is("response_item") {
        return vec![];
    }
    let Some(p) = o.get("payload") else {
        return vec![];
    };
    let jp = J::of(p);
    let ts = jo.k("timestamp").str().and_then(iso_ms);
    let row = |role: &str, kind: &str, tool: Option<&str>, text: String| value!(in a; { "role": role, "kind": kind, "tool": tool, "text": text, "ts_ms": ts });
    match jp.k("type").str().unwrap_or("") {
        "message" => vec![row(jp.k("role").str().unwrap_or(""), "text", None, as_text(p.get("content").unwrap_or(&Value::Null), a))],
        "reasoning" => vec![row("assistant", "thinking", None, as_text(p.get("summary").unwrap_or(&Value::Null), a))],
        "function_call" | "custom_tool_call" => {
            let name = jp.k("name").str().unwrap_or("");
            if let Some(id) = jp.k("call_id").str() {
                tools.insert(id.into(), name.into());
            }
            let args = p.get("arguments").or(p.get("input")).map(|v| as_text(v, a)).unwrap_or_default();
            vec![row("assistant", "tool_call", Some(name), args)]
        }
        "function_call_output" | "custom_tool_call_output" => {
            let name = jp.k("call_id").str().and_then(|i| tools.get(i)).cloned();
            vec![row("tool", "tool_result", name.as_deref(), as_text(p.get("output").unwrap_or(&Value::Null), a))]
        }
        _ => vec![],
    }
}

fn claude_transcript(meta: &Value) -> Option<PathBuf> {
    let jm = J::of(meta);
    let uuid = jm.k("claude_session").str()?;
    let projects = home().join(".claude/projects");
    let cwd = jm.k("cwd").str().unwrap_or("");
    let slug: String = cwd.chars().map(|c| if c.is_ascii_alphanumeric() { c } else { '-' }).collect();
    let direct = projects.join(slug).join(format!("{uuid}.jsonl"));
    if direct.exists() {
        return Some(direct);
    }
    std::fs::read_dir(&projects).ok()?.flatten().map(|e| e.path().join(format!("{uuid}.jsonl"))).find(|p| p.exists())
}

fn walk(dir: &Path, out: &mut Vec<PathBuf>) {
    for e in std::fs::read_dir(dir).into_iter().flatten().flatten() {
        let p = e.path();
        if p.is_dir() {
            walk(&p, out);
        } else if p.file_name().and_then(|n| n.to_str()).is_some_and(|n| n.starts_with("rollout-") && n.ends_with(".jsonl")) {
            out.push(p);
        }
    }
}

fn codex_transcript(oid: &str, meta: &Value, claimed: &[PathBuf], a: H) -> Option<PathBuf> {
    let jm = J::of(meta);
    if let Some(p) = jm.k("transcript").str() {
        return Some(PathBuf::from(p));
    }
    let canon = |p: &str| std::fs::canonicalize(p).unwrap_or_else(|_| PathBuf::from(p));
    let cwd = canon(jm.k("cwd").str()?);
    let created = jm.k("created_ms").i64()?;
    let mut files = vec![];
    walk(&paths::home().join("codex-home/sessions"), &mut files);
    files.sort();
    let limit = harness_proto::frame::MAX_FRAME;
    let read_limit = match u64::try_from(limit) {
        Ok(bytes) => bytes + 1,
        Err(e) => {
            eprintln!("invalid transcript header limit {limit}: {e}");
            return None;
        }
    };
    let found = files.into_iter().filter(|f| !claimed.contains(f)).find(|f| {
        let fh = match std::fs::File::open(f) {
            Ok(fh) => fh,
            Err(e) => {
                eprintln!("opening transcript {}: {e}", f.display());
                return false;
            }
        };
        let mut first = String::new();
        match std::io::BufReader::new(fh).take(read_limit).read_line(&mut first) {
            Ok(n) if n > limit => {
                eprintln!("{}: transcript header exceeds {limit} bytes", f.display());
                return false;
            }
            Ok(_) => {}
            Err(e) => {
                eprintln!("reading transcript {}: {e}", f.display());
                return false;
            }
        }
        let Ok(v) = json::read(&first, a) else { return false };
        let jv = J::of(&v);
        let p = jv.k("payload");
        jv.k("type").is("session_meta")
            && p.k("cwd").str().is_some_and(|c| canon(c) == cwd)
            && p.k("timestamp").str().and_then(iso_ms).is_some_and(|t| t >= created.saturating_sub(2000))
    })?;
    db::set_meta(oid, "transcript", &value!(in a; found), a);
    Some(found)
}

/// Bring every (or every running) agent's messages stream up to date with its transcript.
pub fn sync(only_running: bool, a: H) {
    let agents = db::agent_sessions(only_running, a);
    let claimed: Vec<PathBuf> =
        db::agent_sessions(false, a).iter().filter_map(|(_, _, m)| J::of(m).k("transcript").str().map(PathBuf::from)).collect();
    for (oid, kind, meta) in agents {
        if let Err(e) = sync_one(&oid, &kind, &meta, &claimed, a) {
            eprintln!("messages {oid}: {e:#}");
        }
    }
}

/// Bring one agent's messages stream up to date now (instead of at the next 2s poll).
pub fn sync_object(oid: &str, a: H) -> Result<()> {
    let Some((kind, meta)) = db::object_kind_meta(oid, a) else { return Err(Error::msg(format!("no object {oid}"))) };
    if kind != "claude" && kind != "codex" {
        return Ok(());
    }
    let claimed: Vec<PathBuf> =
        db::agent_sessions(false, a).iter().filter_map(|(_, _, m)| J::of(m).k("transcript").str().map(PathBuf::from)).collect();
    sync_one(oid, &kind, &meta, &claimed, a)
}

fn sync_one(oid: &str, kind: &str, meta: &Value, claimed: &[PathBuf], a: H) -> Result<()> {
    // A chat session writes its own messages stream from its events (chat/mod.rs).
    if J::of(meta).k("mode").is("chat") {
        return Ok(());
    }
    let mut guard = CURSORS.lock();
    let cursors = guard.get_or_insert_with(HashMap::new);
    let src = match cursors.get(oid) {
        Some(c) => c.src.clone(),
        None => {
            let Some(src) = (if kind == "claude" { claude_transcript(meta) } else { codex_transcript(oid, meta, claimed, a) }) else {
                return Ok(()); // not written yet
            };
            src
        }
    };
    let dir = db::object_dir(oid);
    let out = dir.join("messages");
    let len = std::fs::metadata(&src)?.len();
    if cursors.get(oid).is_some_and(|c| len == c.offset) {
        return Ok(());
    }
    // Publish the cursor only after flushing. A partial write forces a rebuild on retry.
    let previous = cursors.remove(oid).filter(|c| c.offset < len);
    let fresh = previous.is_none();
    let mut c = previous.unwrap_or_else(|| Cursor { src: src.clone(), offset: 0, tools: HashMap::new() });
    std::fs::create_dir_all(dir)?;
    let mut f = std::fs::File::open(&src)?;
    f.seek(SeekFrom::Start(c.offset))?;
    let mut r = std::io::BufReader::new(f);
    let dest = if fresh { out.with_extension("tmp") } else { out.clone() };
    let file = std::fs::OpenOptions::new().create(fresh).append(!fresh).write(true).truncate(fresh).open(&dest)?;
    let mut w = std::io::BufWriter::new(file);
    let mut line = Vec::new();
    loop {
        line.clear();
        let limit = harness_proto::frame::MAX_FRAME;
        let n = (&mut r).take(u64::try_from(limit)? + 1).read_until(b'\n', &mut line)?;
        if n > limit {
            return Err(Error::msg(format!("{} at byte {}: transcript line exceeds {limit} bytes", src.display(), c.offset)));
        }
        if n == 0 || line.last() != Some(&b'\n') {
            break; // a partial line waits for the next pass
        }
        let start = c.offset;
        c.offset = start.checked_add(u64::try_from(n)?).context("transcript offset overflow")?;
        let o = match json::read_bytes(&line, a) {
            Ok(o) => o,
            Err(e) => {
                eprintln!("{} at byte {start}: malformed transcript record: {e}", src.display());
                continue;
            }
        };
        let rows = if kind == "claude" { claude_rows(&o, &mut c.tools, a) } else { codex_rows(&o, &mut c.tools, a) };
        for mut row in rows {
            json::set(&mut row, "object", oid, a);
            let encoded = blaze_json::to_string_in(&row, blaze_json::WriteOptions::COMPACT, a)?;
            w.write_all(encoded.as_str().as_bytes())?;
            w.write_all(b"\n")?;
        }
    }
    w.flush()?;
    if fresh {
        std::fs::rename(&dest, &out)?;
    }
    cursors.insert(oid.to_string(), c);
    db::index_stream(oid, "messages", &out);
    Ok(())
}

/// Poll running agents' transcripts forever (daemon background thread).
pub fn poll(a: H) {
    sync(false, a);
    loop {
        std::thread::sleep(core::time::Duration::from_secs(2));
        sync(true, a);
    }
}

#[cfg(test)]
mod tests {
    #[test]
    fn iso() {
        assert_eq!(super::iso_ms("1970-01-01T00:00:00Z"), Some(0));
        assert_eq!(super::iso_ms("2026-11-04T00:23:15.838Z"), Some(1793751795838));
    }
}
