//! Private `~/.blaze/orc` run store, stateful turn-by-turn Bash subscriptions,
//! committed baseline priors (`tools/orc/priors.tab`), and empirical `history.tab` persistence.

use std::{
    env,
    fs::{self, File, OpenOptions},
    io::{self, BufRead as _, BufReader, Write as _},
    path::{Path, PathBuf},
    process::{Command, Stdio},
    sync::atomic::{AtomicU64, Ordering},
    thread,
    time::{Duration, SystemTime, UNIX_EPOCH},
};

#[cfg(unix)]
use std::os::unix::fs::{OpenOptionsExt as _, PermissionsExt as _};

use blaze_paths::{env_vars, home};
use blaze_script::json::{self, Value};

use super::{
    causal::{AbCausalReport, BocpdReport, KpiConfounders, KpiSample, StratifiedEffect},
    decision::{
        BaselinePrior, CalibrationSummary, DEFAULT_AMDAHL_P_PAR, HistoryRecord, HistoryStore,
        MachineSpec, finite_or,
    },
};

pub(super) const DEFAULT_PRIORS_REL: &str = "tools/orc/priors.tab";
pub(super) const DEFAULT_KPIS_REL: &str = "tools/orc/kpis.tab";
pub(super) const DEFAULT_MACHINES_REL: &str = "tools/orc/machines.tab";
const HISTORY_FILE: &str = "history.tab";
const KPIS_FILE: &str = "kpis.tab";
const FLEET_STATE_FILE: &str = "fleet.state";
const ORC_SUBDIR: &str = "orc";

static TMP_COUNTER: AtomicU64 = AtomicU64::new(0);

#[derive(Clone, Debug, PartialEq)]
pub(super) struct RunEvent {
    pub(super) seq: u64,
    pub(super) ts_ms: u64,
    pub(super) job: String,
    pub(super) event: String,
    pub(super) elapsed_s: f64,
    pub(super) progress: u8,
    pub(super) p_hang_post: f64,
    pub(super) e_rem_s: f64,
    pub(super) action: String,
    pub(super) detail: String,
}

impl RunEvent {
    pub(super) fn to_json(&self) -> Value {
        json::object([
            ("seq", json::of(&self.seq)),
            ("ts_ms", json::of(&self.ts_ms)),
            ("job", json::text(&self.job)),
            ("event", json::text(&self.event)),
            ("elapsed_s", json::of(&finite_or(self.elapsed_s, 0.0))),
            ("progress", json::of(&self.progress)),
            ("p_hang_post", json::of(&finite_or(self.p_hang_post, 0.0))),
            ("e_rem_s", json::of(&finite_or(self.e_rem_s, 0.0))),
            ("action", json::text(&self.action)),
            ("detail", json::text(&self.detail)),
        ])
    }

    pub(super) fn from_json(value: &Value) -> Option<Self> {
        Some(Self {
            seq: value.get("seq").and_then(Value::as_u64)?,
            ts_ms: value.get("ts_ms").and_then(Value::as_u64).unwrap_or(0),
            job: value.get("job").and_then(Value::as_str).unwrap_or("-").to_owned(),
            event: value.get("event").and_then(Value::as_str).unwrap_or("event").to_owned(),
            elapsed_s: value.get("elapsed_s").and_then(Value::as_f64).unwrap_or(0.0),
            progress: value
                .get("progress")
                .and_then(Value::as_u64)
                .and_then(|v| u8::try_from(v).ok())
                .unwrap_or(0),
            p_hang_post: value.get("p_hang_post").and_then(Value::as_f64).unwrap_or(0.0),
            e_rem_s: value.get("e_rem_s").and_then(Value::as_f64).unwrap_or(0.0),
            action: value.get("action").and_then(Value::as_str).unwrap_or("-").to_owned(),
            detail: value.get("detail").and_then(Value::as_str).unwrap_or("").to_owned(),
        })
    }
}

pub(super) struct UpdatesBatch {
    pub(super) run_id: String,
    pub(super) sub_id: String,
    pub(super) prev_cursor: u64,
    pub(super) cursor: u64,
    pub(super) events: Vec<RunEvent>,
    pub(super) state: Option<Value>,
}

pub(super) struct RunStore {
    base_dir: PathBuf,
    run_id: String,
    next_seq: u64,
}

impl RunStore {
    pub(super) fn create(base_dir: PathBuf, run_id: &str) -> Result<Self, String> {
        let run_id = validate_safe_id("run_id", run_id)?;
        ensure_private_dir(&base_dir)
            .map_err(|err| format!("create {}: {err}", base_dir.display()))?;
        let mut store = Self { base_dir, run_id: run_id.to_owned(), next_seq: 1 };
        let events_path = store.events_path();
        if events_path.exists() {
            let existing = read_events(&events_path)?;
            if let Some(last) = existing.last() {
                store.next_seq = last.seq.saturating_add(1);
            }
        } else {
            drop(
                open_private_append(&events_path)
                    .map_err(|err| format!("create {}: {err}", events_path.display()))?,
            );
        }
        Ok(store)
    }

    pub(super) fn run_id(&self) -> &str {
        &self.run_id
    }

    pub(super) fn events_path(&self) -> PathBuf {
        events_path(&self.base_dir, &self.run_id)
    }

    pub(super) fn state_path(&self) -> PathBuf {
        state_path(&self.base_dir, &self.run_id)
    }

    pub(super) fn pid_path(&self) -> PathBuf {
        pid_path(&self.base_dir, &self.run_id)
    }

    pub(super) fn append_event(&mut self, mut event: RunEvent) -> Result<u64, String> {
        let seq = self.next_seq;
        self.next_seq = self.next_seq.saturating_add(1);
        event.seq = seq;
        let path = self.events_path();
        let mut file = open_private_append(&path)
            .map_err(|err| format!("open {}: {err}", path.display()))?;
        writeln!(file, "{}", json::to_string(&event.to_json()))
            .map_err(|err| format!("append {}: {err}", path.display()))?;
        file.flush().map_err(|err| format!("flush {}: {err}", path.display()))?;
        Ok(seq)
    }

    pub(super) fn write_state(&self, state: &Value) -> Result<(), String> {
        let path = self.state_path();
        let bytes = json::to_string(state);
        write_private_atomic(&path, bytes.as_bytes())
            .map_err(|err| format!("write {}: {err}", path.display()))
    }

    pub(super) fn write_pid(&self, pid: u32) -> Result<(), String> {
        let path = self.pid_path();
        write_private_atomic(&path, format!("{pid}\n").as_bytes())
            .map_err(|err| format!("write {}: {err}", path.display()))
    }
}

/// Resolves `~/.blaze/orc` using `BLAZE_ORC_DIR` (explicit/test override), `$BLAZE_HOME/orc`,
/// or `$HOME/.blaze/orc` via `blaze_paths::home::ROOT`.
pub(super) fn orc_dir() -> Result<PathBuf, String> {
    if let Ok(explicit) = env::var("BLAZE_ORC_DIR")
        && !explicit.trim().is_empty()
    {
        return Ok(PathBuf::from(explicit));
    }
    if let Ok(blaze_home) = env::var(env_vars::BLAZE_HOME)
        && !blaze_home.trim().is_empty()
    {
        return Ok(PathBuf::from(blaze_home).join(ORC_SUBDIR));
    }
    if let Ok(user_home) = env::var(env_vars::HOME)
        && !user_home.trim().is_empty()
    {
        return Ok(PathBuf::from(user_home).join(home::ROOT).join(ORC_SUBDIR));
    }
    Err(String::from("cannot locate orc state directory (set HOME, BLAZE_HOME, or BLAZE_ORC_DIR)"))
}

fn resolve_repo_rel_path(rel: &str) -> PathBuf {
    if let Ok(cwd) = env::current_dir()
        && let Some(root) = blaze_script::repo_root_from(&cwd)
    {
        let candidate = root.join(rel);
        if candidate.is_file() {
            return candidate;
        }
    }
    let cwd_candidate = PathBuf::from(rel);
    if cwd_candidate.is_file() {
        return cwd_candidate;
    }
    blaze_script::repo_root().join(rel)
}

pub(super) fn default_repo_priors_path() -> PathBuf {
    resolve_repo_rel_path(DEFAULT_PRIORS_REL)
}

pub(super) fn default_repo_kpis_path() -> PathBuf {
    resolve_repo_rel_path(DEFAULT_KPIS_REL)
}

pub(super) fn default_repo_machines_path() -> PathBuf {
    resolve_repo_rel_path(DEFAULT_MACHINES_REL)
}

pub(super) fn validate_safe_id<'a>(label: &str, id: &'a str) -> Result<&'a str, String> {
    if id.is_empty()
        || id.len() > 64
        || !id.bytes().all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'-'))
    {
        return Err(format!(
            "invalid {label} {id:?}: must be 1..=64 ASCII [A-Za-z0-9_-] characters"
        ));
    }
    Ok(id)
}

pub(super) fn generate_run_id(plan_name: &str) -> String {
    let clean: String = plan_name
        .chars()
        .map(|c| if c.is_ascii_alphanumeric() || matches!(c, '_' | '-') { c } else { '-' })
        .take(28)
        .collect();
    let prefix = if clean.is_empty() { String::from("orc") } else { clean };
    let epoch_s = now_epoch_s();
    let pid = std::process::id();
    format!("{prefix}-{epoch_s}-{pid}")
}

pub(super) fn now_epoch_s() -> u64 {
    SystemTime::now().duration_since(UNIX_EPOCH).map_or(0, |d| d.as_secs())
}

pub(super) fn events_path(base_dir: &Path, run_id: &str) -> PathBuf {
    base_dir.join(format!("{run_id}.events"))
}

pub(super) fn state_path(base_dir: &Path, run_id: &str) -> PathBuf {
    base_dir.join(format!("{run_id}.state"))
}

pub(super) fn pid_path(base_dir: &Path, run_id: &str) -> PathBuf {
    base_dir.join(format!("{run_id}.pid"))
}

pub(super) fn sub_cursor_path(base_dir: &Path, run_id: &str, sub_id: &str) -> PathBuf {
    base_dir.join(format!("{run_id}.sub.{sub_id}"))
}

pub(super) fn ensure_private_dir(dir: &Path) -> io::Result<()> {
    fs::create_dir_all(dir)?;
    #[cfg(unix)]
    fs::set_permissions(dir, fs::Permissions::from_mode(0o700))?;
    Ok(())
}

fn open_private_append(path: &Path) -> io::Result<File> {
    let mut opts = OpenOptions::new();
    opts.create(true).append(true);
    #[cfg(unix)]
    opts.mode(0o600);
    let file = opts.open(path)?;
    #[cfg(unix)]
    fs::set_permissions(path, fs::Permissions::from_mode(0o600))?;
    Ok(file)
}

fn write_private_atomic(path: &Path, bytes: &[u8]) -> io::Result<()> {
    let parent = path.parent().unwrap_or_else(|| Path::new("."));
    ensure_private_dir(parent)?;
    let serial = TMP_COUNTER.fetch_add(1, Ordering::Relaxed);
    let file_name = path.file_name().and_then(|n| n.to_str()).unwrap_or("orc");
    let tmp = parent.join(format!(".{file_name}.tmp.{}.{serial}", std::process::id()));
    let mut opts = OpenOptions::new();
    opts.create(true).write(true).truncate(true);
    #[cfg(unix)]
    opts.mode(0o600);
    {
        let mut file = opts.open(&tmp)?;
        #[cfg(unix)]
        fs::set_permissions(&tmp, fs::Permissions::from_mode(0o600))?;
        file.write_all(bytes)?;
        file.sync_all()?;
    }
    fs::rename(&tmp, path)?;
    Ok(())
}

fn read_events(path: &Path) -> Result<Vec<RunEvent>, String> {
    let file = File::open(path).map_err(|err| format!("open {}: {err}", path.display()))?;
    let mut events = Vec::new();
    for line in BufReader::new(file).lines() {
        let line = line.map_err(|err| format!("read {}: {err}", path.display()))?;
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        if let Ok(value) = json::parse(trimmed)
            && let Some(event) = RunEvent::from_json(&value)
        {
            events.push(event);
        }
    }
    Ok(events)
}

pub(super) fn read_state(base_dir: &Path, run_id: &str) -> Result<Option<Value>, String> {
    let run_id = validate_safe_id("run_id", run_id)?;
    let path = state_path(base_dir, run_id);
    match fs::read_to_string(&path) {
        Ok(text) => {
            let value = json::parse(&text)
                .map_err(|err| format!("parse {}: {err}", path.display()))?;
            Ok(Some(value))
        }
        Err(err) if err.kind() == io::ErrorKind::NotFound => Ok(None),
        Err(err) => Err(format!("read {}: {err}", path.display())),
    }
}

pub(super) fn read_pid(base_dir: &Path, run_id: &str) -> Result<Option<u32>, String> {
    let run_id = validate_safe_id("run_id", run_id)?;
    let path = pid_path(base_dir, run_id);
    match fs::read_to_string(&path) {
        Ok(text) => {
            let pid = text
                .trim()
                .parse::<u32>()
                .map_err(|_| format!("invalid pid in {}", path.display()))?;
            Ok(Some(pid))
        }
        Err(err) if err.kind() == io::ErrorKind::NotFound => Ok(None),
        Err(err) => Err(format!("read {}: {err}", path.display())),
    }
}

pub(super) fn pid_alive(pid: u32) -> bool {
    Command::new("/bin/kill")
        .args(["-0", &pid.to_string()])
        .stdin(Stdio::null())
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .status()
        .is_ok_and(|s| s.success())
}

pub(super) fn abort_run(base_dir: &Path, run_id: &str) -> Result<String, String> {
    let run_id = validate_safe_id("run_id", run_id)?;
    let existing_state = read_state(base_dir, run_id)?;
    let pid = read_pid(base_dir, run_id)?;
    let mut killed = false;
    let kill_pgid = |target_pid: u32| -> bool {
        let group = format!("-{target_pid}");
        let signal = |kind: &str| {
            Command::new("/bin/kill")
                .args([kind, "--", &group])
                .stdin(Stdio::null())
                .stdout(Stdio::null())
                .stderr(Stdio::null())
                .status()
        };
        if signal("-TERM").is_ok_and(|s| s.success()) {
            for _ in 0..10 {
                if !signal("-0").is_ok_and(|s| s.success()) {
                    break;
                }
                thread::sleep(Duration::from_millis(25));
            }
            if signal("-0").is_ok_and(|s| s.success()) {
                drop(signal("-KILL"));
            }
            true
        } else if pid_alive(target_pid) {
            Command::new("/bin/kill")
                .args(["-TERM", &target_pid.to_string()])
                .stdin(Stdio::null())
                .stdout(Stdio::null())
                .stderr(Stdio::null())
                .status()
                .is_ok_and(|s| s.success())
        } else {
            false
        }
    };

    // Terminate recorded worker process groups first so no child workers outlive the daemon.
    if let Some(worker_pids) = existing_state
        .as_ref()
        .and_then(|s| s.get("worker_pids"))
        .and_then(Value::as_list)
    {
        for item in worker_pids.iter() {
            if let Some(wpid) = item.as_u64().and_then(|v| u32::try_from(v).ok()) {
                killed |= kill_pgid(wpid);
            }
        }
    }
    if let Some(pid) = pid {
        killed |= kill_pgid(pid);
    }

    let mut store = RunStore::create(base_dir.to_path_buf(), run_id)?;
    let seq = store.append_event(RunEvent {
        seq: 0,
        ts_ms: 0,
        job: String::from("swarm"),
        event: String::from("aborted"),
        elapsed_s: 0.0,
        progress: 0,
        p_hang_post: 0.0,
        e_rem_s: 0.0,
        action: String::from("abort"),
        detail: if killed {
            String::from("terminated background daemon and worker process groups")
        } else {
            String::from("marked aborted (process already exited)")
        },
    })?;

    // Mark terminal state so `subscribe` and `status` exit cleanly after abort.
    let mut terminal_state = existing_state.unwrap_or_else(|| json::object([("run_id", json::text(run_id))]));
    if let Some(fields) = terminal_state.as_map_mut() {
        use blaze_script::json::Put as _;
        drop(fields.put("finished", Value::Bool(true)));
        drop(fields.put("active", Value::Bool(false)));
        drop(fields.put("aborted", Value::Bool(true)));
        drop(fields.put("worker_pids", json::list(std::iter::empty())));
    }
    store.write_state(&terminal_state)?;
    drop(update_fleet_lease(base_dir, run_id, "local-mac", 0));

    Ok(format!(
        "{{run_id: {} aborted: true pid: {} killed: {} seq: {}}}",
        tab_atom(run_id),
        pid.map_or_else(|| String::from("null"), |p| p.to_string()),
        killed,
        seq
    ))
}

/// Reads all unread events for `(run_id, sub_id)` since the subscriber's persisted cursor
/// (or `since_override`) in <1 ms and atomically advances the subscriber cursor monotonically.
pub(super) fn read_updates(
    base_dir: &Path,
    run_id: &str,
    sub_id: &str,
    since_override: Option<u64>,
) -> Result<UpdatesBatch, String> {
    let run_id = validate_safe_id("run_id", run_id)?;
    let sub_id = validate_safe_id("sub_id", sub_id)?;
    let ev_path = events_path(base_dir, run_id);
    if !ev_path.exists() {
        return Err(format!("unknown run_id {run_id:?} (missing {})", ev_path.display()));
    }
    let cursor_path = sub_cursor_path(base_dir, run_id, sub_id);
    let stored_cursor = match fs::read_to_string(&cursor_path) {
        Ok(text) => text.trim().parse::<u64>().unwrap_or(0),
        Err(err) if err.kind() == io::ErrorKind::NotFound => 0,
        Err(err) => return Err(format!("read {}: {err}", cursor_path.display())),
    };
    let prev_cursor = since_override.unwrap_or(stored_cursor);
    let all = read_events(&ev_path)?;
    let state = read_state(base_dir, run_id)?;
    let events: Vec<RunEvent> = all.into_iter().filter(|ev| ev.seq > prev_cursor).collect();
    let cursor = events.last().map_or(prev_cursor, |ev| ev.seq);
    // Never regress persisted cursor and commit only after state + events succeeded.
    let commit_cursor = cursor.max(stored_cursor);
    write_private_atomic(&cursor_path, format!("{commit_cursor}\n").as_bytes())
        .map_err(|err| format!("write {}: {err}", cursor_path.display()))?;
    Ok(UpdatesBatch {
        run_id: run_id.to_owned(),
        sub_id: sub_id.to_owned(),
        prev_cursor,
        cursor,
        events,
        state,
    })
}

pub(super) fn format_handle_tab(run_id: &str, pid: u32, ui_url: Option<&str>, cursor: u64) -> String {
    let url = ui_url.map_or_else(|| String::from("null"), tab_atom);
    format!("{{run_id: {} pid: {pid} ui_url: {url} cursor: {cursor}}}", tab_atom(run_id))
}

pub(super) fn format_updates_json(batch: &UpdatesBatch) -> Value {
    let events = batch.events.iter().map(RunEvent::to_json);
    json::object([
        ("run_id", json::text(&batch.run_id)),
        ("sub", json::text(&batch.sub_id)),
        ("prev_cursor", json::of(&batch.prev_cursor)),
        ("cursor", json::of(&batch.cursor)),
        ("unread", json::of(&batch.events.len())),
        ("events", json::list(events)),
        ("state", batch.state.clone().unwrap_or(Value::Null)),
    ])
}

pub(super) fn format_updates_tab(batch: &UpdatesBatch) -> String {
    let finished = batch
        .state
        .as_ref()
        .and_then(|s| s.get("finished"))
        .and_then(Value::as_bool)
        .unwrap_or(false);
    let mut out = format!(
        "{{run_id: {} sub: {} prev_cursor: {} cursor: {} unread: {} finished: {finished}}}\n",
        tab_atom(&batch.run_id),
        tab_atom(&batch.sub_id),
        batch.prev_cursor,
        batch.cursor,
        batch.events.len(),
    );
    out.push_str("events: [[seq ts job event elapsed_s progress p_hang_post e_rem_s action];");
    if batch.events.is_empty() {
        out.push_str("]\n");
    } else {
        for ev in &batch.events {
            out.push_str(&format!(
                "\n  [{} {} {} {} {:.1} {} {:.3} {:.1} {}]",
                ev.seq,
                ev.ts_ms,
                tab_atom(&ev.job),
                tab_atom(&ev.event),
                finite_or(ev.elapsed_s, 0.0),
                ev.progress,
                finite_or(ev.p_hang_post, 0.0),
                finite_or(ev.e_rem_s, 0.0),
                tab_atom(&ev.action),
            ));
        }
        out.push_str("]\n");
    }
    if let Some(state) = &batch.state {
        out.push_str(&format_active_jobs_tab(state));
        if let Some(alerts) = state.get("speedup_alerts").and_then(Value::as_list)
            && !alerts.is_empty()
        {
            out.push_str(
                "speedup_alerts: [[job current_cores target_machine target_cores ratio recommendation];",
            );
            for alert in alerts.iter() {
                let job = alert.get("job").and_then(Value::as_str).unwrap_or("-");
                let cur = alert.get("current_cores").and_then(Value::as_u64).unwrap_or(1);
                let target = alert.get("target_machine").and_then(Value::as_str).unwrap_or("-");
                let tc = alert.get("target_cores").and_then(Value::as_u64).unwrap_or(1);
                let ratio = alert.get("speedup_ratio").and_then(Value::as_f64).unwrap_or(1.0);
                let rec = alert.get("recommendation").and_then(Value::as_str).unwrap_or("");
                out.push_str(&format!(
                    "\n  [{} {} {} {} {:.2} {}]",
                    tab_atom(job),
                    cur,
                    tab_atom(target),
                    tc,
                    finite_or(ratio, 1.0),
                    tab_quoted(rec),
                ));
            }
            out.push_str("]\n");
        }
    }
    out
}

pub(super) fn format_status_tab(
    run_id: &str,
    pid: Option<u32>,
    alive: bool,
    state: Option<&Value>,
    cal: &CalibrationSummary,
) -> String {
    let finished = state.and_then(|s| s.get("finished")).and_then(Value::as_bool).unwrap_or(false);
    let ui_url = state
        .and_then(|s| s.get("ui_url"))
        .and_then(Value::as_str)
        .map_or_else(|| String::from("null"), tab_atom);
    let mut out = format!(
        "{{run_id: {} pid: {} alive: {alive} finished: {finished} ui_url: {ui_url} brier: {:.3} bias_factor: {:.2}}}\n",
        tab_atom(run_id),
        pid.map_or_else(|| String::from("null"), |p| p.to_string()),
        finite_or(cal.brier_score, 0.0),
        finite_or(cal.bias_factor, 1.0),
    );
    if let Some(state) = state {
        out.push_str(&format_active_jobs_tab(state));
    }
    out
}

fn format_active_jobs_tab(state: &Value) -> String {
    let mut out = String::from(
        "active_jobs: [[job status elapsed_s progress p_hang_post e_rem_s sprt slack_s action];",
    );
    let Some(nodes) = state.get("nodes").and_then(Value::as_list) else {
        out.push_str("]\n");
        return out;
    };
    let now_ms = state.get("now_ms").and_then(Value::as_u64).unwrap_or(0);
    if nodes.is_empty() {
        out.push_str("]\n");
        return out;
    }
    for node in nodes.iter() {
        let id = node.get("id").and_then(Value::as_str).unwrap_or("-");
        let status = node.get("status").and_then(Value::as_str).unwrap_or("-");
        let started_ms = node.get("started_ms").and_then(Value::as_u64);
        let ended_ms = node.get("ended_ms").and_then(Value::as_u64);
        let elapsed_s = started_ms.map_or(0.0, |s| ended_ms.unwrap_or(now_ms).saturating_sub(s) as f64 / 1000.0);
        let progress = node.get("progress_pct").and_then(Value::as_u64).unwrap_or(0);
        let p_hang = node.get("p_hang_post").and_then(Value::as_f64).unwrap_or(0.0);
        let e_rem = node.get("e_rem_s").and_then(Value::as_f64).unwrap_or(0.0);
        let sprt = node.get("sprt_state").and_then(Value::as_str).unwrap_or("continue");
        let slack_s = node.get("slack_ms").and_then(Value::as_u64).unwrap_or(0) as f64 / 1000.0;
        let action = node
            .get("stop_reason")
            .and_then(Value::as_str)
            .unwrap_or(status);
        out.push_str(&format!(
            "\n  [{} {} {:.1} {} {:.3} {:.1} {} {:.1} {}]",
            tab_atom(id),
            tab_atom(status),
            elapsed_s,
            progress,
            finite_or(p_hang, 0.0),
            finite_or(e_rem, 0.0),
            tab_atom(sprt),
            slack_s,
            tab_atom(action),
        ));
    }
    out.push_str("]\n");
    out
}

/// Loads layered empirical history: committed `tools/orc/priors.tab` underneath local
/// `~/.blaze/orc/history.tab`.
pub(super) fn load_history(base_dir: &Path, repo_priors_path: Option<&Path>) -> HistoryStore {
    let mut store = HistoryStore::new();
    if let Some(priors_path) = repo_priors_path
        && let Ok(text) = fs::read_to_string(priors_path)
        && let Ok(baselines) = parse_priors_tab(&text)
    {
        for prior in baselines {
            store.add_baseline(prior);
        }
    }
    let local_path = base_dir.join(HISTORY_FILE);
    if let Ok(text) = fs::read_to_string(&local_path) {
        parse_history_tab_into(&text, &mut store);
    }
    store
}

pub(super) fn append_history_record(base_dir: &Path, record: &HistoryRecord) -> Result<(), String> {
    ensure_private_dir(base_dir).map_err(|err| format!("create {}: {err}", base_dir.display()))?;
    let path = base_dir.join(HISTORY_FILE);
    let needs_header = !path.exists() || fs::metadata(&path).is_ok_and(|m| m.len() == 0);
    let mut file =
        open_private_append(&path).map_err(|err| format!("open {}: {err}", path.display()))?;
    if needs_header {
        writeln!(
            file,
            "# Local empirical history for .orc calibration (Brier score, bias factor, bandit arms)\n# kind\tjob_key\ttool\tmode\tpredicted_s\tactual_s\tpredicted_p_pass\tpassed\tstalled\tts_epoch_s"
        )
        .map_err(|err| format!("write {}: {err}", path.display()))?;
    }
    writeln!(
        file,
        "run\t{}\t{}\t{}\t{:.3}\t{:.3}\t{:.4}\t{}\t{}\t{}",
        sanitize_tsv(&record.job_key),
        sanitize_tsv(&record.tool),
        sanitize_tsv(&record.mode),
        finite_or(record.predicted_s, 0.0),
        finite_or(record.actual_s, 0.0),
        finite_or(record.predicted_p_pass, 0.5),
        record.passed,
        record.stalled,
        record.ts_epoch_s,
    )
    .map_err(|err| format!("append {}: {err}", path.display()))?;
    file.flush().map_err(|err| format!("flush {}: {err}", path.display()))
}

pub(super) fn append_history_forbid(
    base_dir: &Path,
    tool: &str,
    mode: &str,
    reason: &str,
) -> Result<(), String> {
    ensure_private_dir(base_dir).map_err(|err| format!("create {}: {err}", base_dir.display()))?;
    let path = base_dir.join(HISTORY_FILE);
    let mut file =
        open_private_append(&path).map_err(|err| format!("open {}: {err}", path.display()))?;
    writeln!(
        file,
        "forbid\t{}\t{}\t{}\t{}",
        sanitize_tsv(tool),
        sanitize_tsv(mode),
        sanitize_tsv(reason),
        now_epoch_s(),
    )
    .map_err(|err| format!("append {}: {err}", path.display()))?;
    file.flush().map_err(|err| format!("flush {}: {err}", path.display()))
}

pub(super) fn parse_history_tab_into(text: &str, store: &mut HistoryStore) {
    for raw in text.lines() {
        let line = raw.trim();
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        let cols: Vec<&str> = line.split('\t').collect();
        match cols.first().copied() {
            Some("run") if cols.len() >= 10 => {
                if let (Ok(predicted_s), Ok(actual_s), Ok(predicted_p_pass), Ok(passed), Ok(stalled), Ok(ts_epoch_s)) = (
                    cols[4].parse::<f64>(),
                    cols[5].parse::<f64>(),
                    cols[6].parse::<f64>(),
                    cols[7].parse::<bool>(),
                    cols[8].parse::<bool>(),
                    cols[9].parse::<u64>(),
                ) {
                    store.record(HistoryRecord {
                        job_key: cols[1].to_owned(),
                        tool: cols[2].to_owned(),
                        mode: cols[3].to_owned(),
                        predicted_s,
                        actual_s,
                        predicted_p_pass,
                        passed,
                        stalled,
                        ts_epoch_s,
                    });
                }
            }
            Some("forbid") if cols.len() >= 4 => {
                store.add_forbid(cols[1].to_owned(), cols[2].to_owned(), cols[3].to_owned());
            }
            _ => {}
        }
    }
}

pub(super) fn parse_priors_tab(text: &str) -> Result<Vec<BaselinePrior>, String> {
    let mut priors = Vec::new();
    for (idx, raw) in text.lines().enumerate() {
        let line = raw.trim();
        if line.is_empty() || line.starts_with('#') || line.starts_with("[[") {
            continue;
        }
        let trimmed = line.trim_end_matches(']');
        let Some(inner) = trimmed.strip_prefix('[') else {
            continue;
        };
        let tokens = tokenize_tab_row(inner)
            .map_err(|err| format!("priors.tab line {}: {err}", idx + 1))?;
        if tokens.len() < 7 {
            return Err(format!(
                "priors.tab line {}: expected 7-8 columns, got {}",
                idx + 1,
                tokens.len()
            ));
        }
        let expected_s = tokens[1]
            .parse::<f64>()
            .map_err(|_| format!("priors.tab line {}: invalid expected_s", idx + 1))?;
        let sigma = tokens[2]
            .parse::<f64>()
            .map_err(|_| format!("priors.tab line {}: invalid sigma", idx + 1))?;
        let p_hang = tokens[3]
            .parse::<f64>()
            .map_err(|_| format!("priors.tab line {}: invalid p_hang", idx + 1))?;
        let p_par = tokens[4]
            .parse::<f64>()
            .unwrap_or(DEFAULT_AMDAHL_P_PAR)
            .clamp(0.0, 1.0);
        let samples = tokens[5]
            .parse::<u64>()
            .map_err(|_| format!("priors.tab line {}: invalid samples", idx + 1))?;
        let pass_rate = tokens[6]
            .parse::<f64>()
            .map_err(|_| format!("priors.tab line {}: invalid pass_rate", idx + 1))?;
        let note = tokens.get(7).cloned().unwrap_or_default();
        priors.push(BaselinePrior {
            job_key: tokens[0].clone(),
            expected_s,
            sigma,
            p_hang,
            p_par,
            samples,
            pass_rate,
            note,
        });
    }
    Ok(priors)
}

pub(super) fn format_baselines_tab(baselines: &[BaselinePrior]) -> String {
    let mut out = String::from(
        "# Committed repo baseline priors for `.orc` jobs (`from_history(\"<job_key>\")`).\n\
         # Layered underneath local `~/.blaze/orc/history.tab` so fresh checkouts start empirically calibrated.\n\
         # Includes empirical Amdahl parallel fraction `p_par` in [0, 1] for moldable core allocation.\n\
         # Regenerate from local empirical runs via:\n\
         #   blaze run -q -p scripts --bin swarm -- calibrate --export tools/orc/priors.tab\n\
         [[job_key expected_s sigma p_hang p_par samples pass_rate note];",
    );
    for row in baselines {
        out.push_str(&format!(
            "\n  [{} {:.2} {:.2} {:.3} {:.2} {} {:.3} {}]",
            tab_atom(&row.job_key),
            finite_or(row.expected_s, 1.0),
            finite_or(row.sigma, 0.3),
            finite_or(row.p_hang, 0.05),
            finite_or(row.p_par, DEFAULT_AMDAHL_P_PAR).clamp(0.0, 1.0),
            row.samples,
            finite_or(row.pass_rate, 0.9),
            tab_quoted(&row.note),
        ));
    }
    out.push_str("]\n");
    out
}

pub(super) fn export_baselines_tab(path: &Path, baselines: &[BaselinePrior]) -> Result<(), String> {
    let body = format_baselines_tab(baselines);
    if let Some(parent) = path.parent()
        && !parent.as_os_str().is_empty()
    {
        fs::create_dir_all(parent)
            .map_err(|err| format!("create {}: {err}", parent.display()))?;
    }
    fs::write(path, body).map_err(|err| format!("write {}: {err}", path.display()))
}

pub(super) fn format_calibration_tab(store: &HistoryStore) -> String {
    let cal = store.calibration();
    let baselines = store.calibrated_baselines();
    let arms = store.bandit_arms();
    let mut out = format!(
        "{{samples: {} brier_score: {:.4} bias_factor: {:.3} overconfident: {}}}\n",
        cal.samples,
        finite_or(cal.brier_score, 0.0),
        finite_or(cal.bias_factor, 1.0),
        cal.overconfident
    );
    out.push_str("priors: [[job_key expected_s sigma p_hang p_par samples pass_rate];");
    for row in &baselines {
        out.push_str(&format!(
            "\n  [{} {:.2} {:.2} {:.3} {:.2} {} {:.3}]",
            tab_atom(&row.job_key),
            row.expected_s,
            row.sigma,
            row.p_hang,
            row.p_par,
            row.samples,
            row.pass_rate
        ));
    }
    out.push_str("]\n");
    out.push_str("bandit_arms: [[tool mode successes failures mean_s auto_forbidden];");
    for arm in &arms {
        out.push_str(&format!(
            "\n  [{} {} {} {} {:.2} {}]",
            tab_atom(&arm.tool),
            tab_atom(&arm.mode),
            arm.successes,
            arm.failures,
            arm.mean_s,
            arm.auto_forbidden
        ));
    }
    out.push_str("]\n");
    out
}

pub(super) fn format_calibration_json(store: &HistoryStore) -> Value {
    let cal = store.calibration();
    let priors = store.calibrated_baselines().into_iter().map(|b| {
        json::object([
            ("job_key", json::text(&b.job_key)),
            ("expected_s", json::of(&finite_or(b.expected_s, 0.0))),
            ("sigma", json::of(&finite_or(b.sigma, 0.3))),
            ("p_hang", json::of(&finite_or(b.p_hang, 0.05))),
            ("p_par", json::of(&finite_or(b.p_par, DEFAULT_AMDAHL_P_PAR))),
            ("samples", json::of(&b.samples)),
            ("pass_rate", json::of(&finite_or(b.pass_rate, 0.5))),
            ("note", json::text(&b.note)),
        ])
    });
    let arms = store.bandit_arms().into_iter().map(|arm| {
        json::object([
            ("tool", json::text(&arm.tool)),
            ("mode", json::text(&arm.mode)),
            ("successes", json::of(&arm.successes)),
            ("failures", json::of(&arm.failures)),
            ("mean_s", json::of(&finite_or(arm.mean_s, 0.0))),
            ("auto_forbidden", json::of(&arm.auto_forbidden)),
        ])
    });
    json::object([
        ("calibration", cal.snapshot()),
        ("priors", json::list(priors)),
        ("bandit_arms", json::list(arms)),
    ])
}

fn tokenize_tab_row(input: &str) -> Result<Vec<String>, String> {
    let mut tokens = Vec::new();
    let mut chars = input.chars().peekable();
    while let Some(&ch) = chars.peek() {
        if ch.is_whitespace() || ch == ',' {
            chars.next();
            continue;
        }
        if ch == '"' {
            chars.next();
            let mut text = String::new();
            let mut closed = false;
            while let Some(c) = chars.next() {
                if c == '\\' {
                    match chars.next() {
                        Some('n') => text.push('\n'),
                        Some('r') => text.push('\r'),
                        Some('t') => text.push('\t'),
                        Some('"') => text.push('"'),
                        Some('\\') => text.push('\\'),
                        Some(other) => text.push(other),
                        None => return Err(String::from("unterminated escape in quoted token")),
                    }
                } else if c == '"' {
                    closed = true;
                    break;
                } else {
                    text.push(c);
                }
            }
            if !closed {
                return Err(String::from("unterminated quoted string"));
            }
            tokens.push(text);
        } else {
            let mut atom = String::new();
            while let Some(&c) = chars.peek() {
                if c.is_whitespace() || matches!(c, ',' | ']') {
                    break;
                }
                atom.push(c);
                chars.next();
            }
            tokens.push(atom);
        }
    }
    Ok(tokens)
}

fn tab_atom(value: &str) -> String {
    let safe = !value.is_empty()
        && !matches!(value, "null" | "true" | "false" | "inf" | "nan" | "_")
        && !value.starts_with("0x[")
        && value.as_bytes()[0].is_ascii_alphabetic()
        && value
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'.' | b'/' | b':' | b'-'));
    if safe { value.to_owned() } else { tab_quoted(value) }
}

fn tab_quoted(value: &str) -> String {
    let mut out = String::with_capacity(value.len() + 2);
    out.push('"');
    for ch in value.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            other => out.push(other),
        }
    }
    out.push('"');
    out
}

fn sanitize_tsv(value: &str) -> String {
    value.replace(['\t', '\n', '\r'], " ")
}

/// Loads layered KPI ledger: committed `tools/orc/kpis.tab` underneath local `~/.blaze/orc/kpis.tab`.
pub(super) fn load_kpis(base_dir: &Path, repo_kpis_path: Option<&Path>) -> Vec<KpiSample> {
    let mut samples = Vec::new();
    if let Some(path) = repo_kpis_path
        && let Ok(text) = fs::read_to_string(path)
        && let Ok(rows) = parse_kpis_tab(&text)
    {
        samples.extend(rows);
    }
    let local_path = base_dir.join(KPIS_FILE);
    if let Ok(text) = fs::read_to_string(&local_path)
        && let Ok(rows) = parse_kpis_tab(&text)
    {
        samples.extend(rows);
    }
    samples
}

pub(super) fn append_kpi_sample(base_dir: &Path, sample: &KpiSample) -> Result<(), String> {
    ensure_private_dir(base_dir).map_err(|err| format!("create {}: {err}", base_dir.display()))?;
    let path = base_dir.join(KPIS_FILE);
    let mut existing = match fs::read_to_string(&path) {
        Ok(text) => parse_kpis_tab(&text).unwrap_or_default(),
        Err(err) if err.kind() == io::ErrorKind::NotFound => Vec::new(),
        Err(err) => return Err(format!("read {}: {err}", path.display())),
    };
    existing.push(sample.clone());
    let body = format_kpis_file(&existing);
    write_private_atomic(&path, body.as_bytes())
        .map_err(|err| format!("write {}: {err}", path.display()))
}

pub(super) fn parse_kpis_tab(text: &str) -> Result<Vec<KpiSample>, String> {
    let mut out = Vec::new();
    for (idx, raw) in text.lines().enumerate() {
        let line = raw.trim();
        if line.is_empty() || line.starts_with('#') || line.starts_with("[[") {
            continue;
        }
        let trimmed = line.trim_end_matches(']');
        let Some(inner) = trimmed.strip_prefix('[') else {
            continue;
        };
        let t = tokenize_tab_row(inner)
            .map_err(|err| format!("kpis.tab line {}: {err}", idx + 1))?;
        if t.len() < 16 {
            return Err(format!("kpis.tab line {}: expected 16 columns, got {}", idx + 1, t.len()));
        }
        let parse_f = |i: usize, name: &str| {
            t[i].parse::<f64>().map_err(|_| format!("kpis.tab line {}: invalid {name}", idx + 1))
        };
        let parse_u64 = |i: usize, name: &str| {
            t[i].parse::<u64>().map_err(|_| format!("kpis.tab line {}: invalid {name}", idx + 1))
        };
        let parse_u32 = |i: usize, name: &str| {
            t[i].parse::<u32>().map_err(|_| format!("kpis.tab line {}: invalid {name}", idx + 1))
        };
        out.push(KpiSample {
            revision_id: t[0].clone(),
            crate_name: t[1].clone(),
            cold_ms: parse_f(2, "cold_ms")?,
            warm_ms: parse_f(3, "warm_ms")?,
            inc_ms: parse_f(4, "inc_ms")?,
            rss_mb: parse_f(5, "rss_mb")?,
            binary_bytes: parse_u64(6, "binary_bytes")?,
            fsyncs: parse_u64(7, "fsyncs")?,
            inlines: parse_u64(8, "inlines")?,
            parallelism: parse_f(9, "parallelism")?,
            brier_score: parse_f(10, "brier_score")?,
            confounders: KpiConfounders {
                cores: parse_u32(11, "cores")?,
                cpu_load_milli: parse_u32(12, "cpu_load_milli")?,
                warm_vs_cold: t[13].clone(),
                thermal: t[14].clone(),
            },
            ts_epoch_s: parse_u64(15, "ts_epoch_s")?,
        });
    }
    Ok(out)
}

fn format_kpis_file(samples: &[KpiSample]) -> String {
    let mut out = String::from(
        "# Local empirical KPI ledger (`~/.blaze/orc/kpis.tab`).\n\
         [[revision_id crate cold_ms warm_ms inc_ms rss_mb binary_bytes fsyncs inlines parallelism brier_score cores cpu_load_milli warm_vs_cold thermal ts_epoch_s];",
    );
    for s in samples {
        out.push_str(&format!(
            "\n  [{} {} {:.2} {:.2} {:.2} {:.2} {} {} {} {:.2} {:.4} {} {} {} {} {}]",
            tab_atom(&s.revision_id),
            tab_atom(&s.crate_name),
            finite_or(s.cold_ms, 0.0),
            finite_or(s.warm_ms, 0.0),
            finite_or(s.inc_ms, 0.0),
            finite_or(s.rss_mb, 0.0),
            s.binary_bytes,
            s.fsyncs,
            s.inlines,
            finite_or(s.parallelism, 0.0),
            finite_or(s.brier_score, 0.0),
            s.confounders.cores,
            s.confounders.cpu_load_milli,
            tab_atom(&s.confounders.warm_vs_cold),
            tab_atom(&s.confounders.thermal),
            s.ts_epoch_s,
        ));
    }
    out.push_str("]\n");
    out
}

pub(super) fn format_kpi_report_tab(
    samples: &[KpiSample],
    bocpd: &BocpdReport,
    stratified: Option<&StratifiedEffect>,
) -> String {
    let mut out = format!(
        "{{samples: {} metric: {} changepoints: {}}}\n",
        samples.len(),
        bocpd.metric.as_str(),
        bocpd.changepoints.len(),
    );
    out.push_str(
        "kpis: [[rev crate cold_ms warm_ms inc_ms rss_mb fsyncs inlines par brier cores load mode];",
    );
    for s in samples {
        out.push_str(&format!(
            "\n  [{} {} {:.1} {:.2} {:.2} {:.1} {} {} {:.2} {:.3} {} {} {}]",
            tab_atom(&s.revision_id),
            tab_atom(&s.crate_name),
            finite_or(s.cold_ms, 0.0),
            finite_or(s.warm_ms, 0.0),
            finite_or(s.inc_ms, 0.0),
            finite_or(s.rss_mb, 0.0),
            s.fsyncs,
            s.inlines,
            finite_or(s.parallelism, 0.0),
            finite_or(s.brier_score, 0.0),
            s.confounders.cores,
            s.confounders.cpu_load_milli,
            tab_atom(&s.confounders.warm_vs_cold),
        ));
    }
    out.push_str("]\n");
    out.push_str("bocpd: [[index rev value map_rl p_changepoint alert];");
    for p in &bocpd.points {
        out.push_str(&format!(
            "\n  [{} {} {:.2} {} {:.3} {}]",
            p.index,
            tab_atom(&p.revision_id),
            p.value,
            p.map_run_length,
            p.p_changepoint,
            p.alert
        ));
    }
    out.push_str("]\n");
    if let Some(effect) = stratified {
        out.push_str(&format!(
            "stratified: {{rev_a: {} rev_b: {} raw_diff: {:.2} adjusted_diff: {:.2} confounded: {} explanation: {}}}\n",
            tab_atom(&effect.rev_a),
            tab_atom(&effect.rev_b),
            effect.raw_diff,
            effect.adjusted_diff,
            effect.confounded,
            tab_quoted(&effect.explanation),
        ));
    }
    out
}

pub(super) fn format_ab_tab(report: &AbCausalReport) -> String {
    let mut out = format!(
        "{{rev_a: {} rev_b: {} pairs: {} mean_a_ms: {:.2} mean_b_ms: {:.2} shift_ms: {:.2} hl_ms: {:.2} ci95: [{:.2} {:.2}] bf10: {:.3} verdict: {}}}\n",
        tab_atom(&report.rev_a),
        tab_atom(&report.rev_b),
        report.pairs,
        report.mean_a_ms,
        report.mean_b_ms,
        report.mean_shift_ms,
        report.hodges_lehmann_ms,
        report.ci95_low_ms,
        report.ci95_high_ms,
        report.bayes_factor_10,
        report.verdict.as_str(),
    );
    out.push_str("attribution: [[metric mean_delta corr share];");
    for a in &report.attributions {
        out.push_str(&format!(
            "\n  [{} {:.2} {:.3} {:.3}]",
            tab_atom(a.metric),
            a.mean_delta,
            a.correlation_with_wall,
            a.share_score,
        ));
    }
    out.push_str("]\n");
    out
}

pub(super) fn load_machines(path: Option<&Path>) -> Vec<MachineSpec> {
    if let Some(path) = path
        && let Ok(text) = fs::read_to_string(path)
        && let Ok(machines) = parse_machines_tab(&text)
        && !machines.is_empty()
    {
        return machines;
    }
    vec![MachineSpec {
        machine_id: String::from("local-mac"),
        host: String::from("localhost"),
        cores: 16,
        ram_gb: 64,
        arch: String::from("aarch64"),
        speed_factor: 1.0,
        role: String::from("primary"),
    }]
}

pub(super) fn parse_machines_tab(text: &str) -> Result<Vec<MachineSpec>, String> {
    let mut out = Vec::new();
    for (idx, raw) in text.lines().enumerate() {
        let line = raw.trim();
        if line.is_empty() || line.starts_with('#') || line.starts_with("[[") {
            continue;
        }
        let trimmed = line.trim_end_matches(']');
        let Some(inner) = trimmed.strip_prefix('[') else {
            continue;
        };
        let t = tokenize_tab_row(inner)
            .map_err(|err| format!("machines.tab line {}: {err}", idx + 1))?;
        if t.len() < 7 {
            return Err(format!("machines.tab line {}: expected 7 columns, got {}", idx + 1, t.len()));
        }
        let cores = t[2]
            .parse::<usize>()
            .map_err(|_| format!("machines.tab line {}: invalid cores", idx + 1))?;
        let ram_gb = t[3]
            .parse::<u32>()
            .map_err(|_| format!("machines.tab line {}: invalid ram_gb", idx + 1))?;
        let speed_factor = t[5]
            .parse::<f64>()
            .map_err(|_| format!("machines.tab line {}: invalid speed_factor", idx + 1))?;
        out.push(MachineSpec {
            machine_id: t[0].clone(),
            host: t[1].clone(),
            cores: cores.max(1),
            ram_gb,
            arch: t[4].clone(),
            speed_factor: speed_factor.max(0.1),
            role: t[6].clone(),
        });
    }
    Ok(out)
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct FleetLease {
    pub(super) run_id: String,
    pub(super) machine_id: String,
    pub(super) cores: usize,
    pub(super) updated_epoch_s: u64,
}

/// Reads active shared core leases from `~/.blaze/orc/fleet.state` (`0600`).
pub(super) fn read_fleet_leases(base_dir: &Path) -> Vec<FleetLease> {
    let path = base_dir.join(FLEET_STATE_FILE);
    let Ok(text) = fs::read_to_string(&path) else {
        return Vec::new();
    };
    let Ok(value) = json::parse(&text) else {
        return Vec::new();
    };
    let Some(list) = value.get("leases").and_then(Value::as_list) else {
        return Vec::new();
    };
    list.iter()
        .filter_map(|item| {
            Some(FleetLease {
                run_id: item.get("run_id").and_then(Value::as_str)?.to_owned(),
                machine_id: item.get("machine_id").and_then(Value::as_str)?.to_owned(),
                cores: usize::try_from(item.get("cores").and_then(Value::as_u64)?).ok()?,
                updated_epoch_s: item.get("updated_epoch_s").and_then(Value::as_u64).unwrap_or(0),
            })
        })
        .collect()
}

/// Atomically updates or clears a run's core lease in `~/.blaze/orc/fleet.state` (`0600`)
/// so multiple concurrent `.orc` runs share finite local cores without stomping each other.
pub(super) fn update_fleet_lease(
    base_dir: &Path,
    run_id: &str,
    machine_id: &str,
    cores: usize,
) -> Result<(), String> {
    let run_id = validate_safe_id("run_id", run_id)?;
    let mut leases = read_fleet_leases(base_dir);
    leases.retain(|l| l.run_id != run_id);
    if cores > 0 {
        leases.push(FleetLease {
            run_id: run_id.to_owned(),
            machine_id: machine_id.to_owned(),
            cores,
            updated_epoch_s: now_epoch_s(),
        });
    }
    let items = leases.iter().map(|l| {
        json::object([
            ("run_id", json::text(&l.run_id)),
            ("machine_id", json::text(&l.machine_id)),
            ("cores", json::of(&l.cores)),
            ("updated_epoch_s", json::of(&l.updated_epoch_s)),
        ])
    });
    let payload = json::object([("leases", json::list(items))]);
    let path = base_dir.join(FLEET_STATE_FILE);
    write_private_atomic(&path, json::to_string(&payload).as_bytes())
        .map_err(|err| format!("write {}: {err}", path.display()))
}

impl FleetLease {
    pub(super) fn snapshot(&self) -> Value {
        json::object([
            ("run_id", json::text(&self.run_id)),
            ("machine_id", json::text(&self.machine_id)),
            ("cores", json::of(&self.cores)),
            ("updated_epoch_s", json::of(&self.updated_epoch_s)),
        ])
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct RunSummary {
    pub(super) run_id: String,
    pub(super) name: String,
    pub(super) pid: Option<u32>,
    pub(super) alive: bool,
    pub(super) active: bool,
    pub(super) finished: bool,
    pub(super) aborted: bool,
    pub(super) running_nodes: u64,
    pub(super) total_nodes: usize,
    pub(super) elapsed_ms: u64,
    pub(super) ui_url: Option<String>,
    pub(super) updated_epoch_s: u64,
}

impl RunSummary {
    pub(super) fn snapshot(&self) -> Value {
        json::object([
            ("run_id", json::text(&self.run_id)),
            ("name", json::text(&self.name)),
            ("pid", json::of(&self.pid)),
            ("alive", json::of(&self.alive)),
            ("active", json::of(&self.active)),
            ("finished", json::of(&self.finished)),
            ("aborted", json::of(&self.aborted)),
            ("running_nodes", json::of(&self.running_nodes)),
            ("total_nodes", json::of(&self.total_nodes)),
            ("elapsed_ms", json::of(&self.elapsed_ms)),
            ("ui_url", json::of(&self.ui_url)),
            ("updated_epoch_s", json::of(&self.updated_epoch_s)),
        ])
    }
}

const RECENT_RUNS_LIMIT: usize = 24;

/// Lists active and recent persisted `.orc` runs stored under `base_dir` (`~/.blaze/orc`),
/// sorted newest first and capped to `RECENT_RUNS_LIMIT`.
pub(super) fn list_runs(base_dir: &Path) -> Vec<RunSummary> {
    let Ok(entries) = fs::read_dir(base_dir) else {
        return Vec::new();
    };
    let mut runs = Vec::new();
    for entry in entries.flatten() {
        let path = entry.path();
        let Some(file_name) = path.file_name().and_then(|n| n.to_str()) else {
            continue;
        };
        let Some(run_id) = file_name.strip_suffix(".state") else {
            continue;
        };
        if run_id == "fleet" || validate_safe_id("run_id", run_id).is_err() {
            continue;
        }
        let Ok(Some(state)) = read_state(base_dir, run_id) else {
            continue;
        };
        let pid = read_pid(base_dir, run_id).ok().flatten();
        let alive = pid.is_some_and(pid_alive);
        let updated_epoch_s = entry
            .metadata()
            .ok()
            .and_then(|m| m.modified().ok())
            .and_then(|t| t.duration_since(UNIX_EPOCH).ok())
            .map_or(0, |d| d.as_secs());
        let name = state
            .get("name")
            .and_then(Value::as_str)
            .unwrap_or(run_id)
            .to_owned();
        let active = state.get("active").and_then(Value::as_bool).unwrap_or(false) && alive;
        let finished = state.get("finished").and_then(Value::as_bool).unwrap_or(false);
        let aborted = state.get("aborted").and_then(Value::as_bool).unwrap_or(false);
        let running_nodes = state.get("running").and_then(Value::as_u64).unwrap_or(0);
        let total_nodes = state
            .get("nodes")
            .and_then(Value::as_list)
            .map_or(0, |nodes| nodes.len());
        let elapsed_ms = state.get("elapsed_ms").and_then(Value::as_u64).unwrap_or(0);
        let ui_url = state
            .get("ui_url")
            .and_then(Value::as_str)
            .map(ToOwned::to_owned);
        runs.push(RunSummary {
            run_id: run_id.to_owned(),
            name,
            pid,
            alive,
            active,
            finished,
            aborted,
            running_nodes,
            total_nodes,
            elapsed_ms,
            ui_url,
            updated_epoch_s,
        });
    }
    runs.sort_by(|a, b| {
        b.active
            .cmp(&a.active)
            .then_with(|| b.updated_epoch_s.cmp(&a.updated_epoch_s))
            .then_with(|| a.run_id.cmp(&b.run_id))
    });
    runs.truncate(RECENT_RUNS_LIMIT);
    runs
}

pub(super) fn dashboard_ready_path(base_dir: &Path) -> PathBuf {
    let serial = TMP_COUNTER.fetch_add(1, Ordering::Relaxed);
    base_dir.join(format!("dashboard-ready-{}-{serial}.json", std::process::id()))
}

pub(super) fn write_ready_file(path: &Path, payload: &Value) -> Result<(), String> {
    write_private_atomic(path, json::to_string(payload).as_bytes())
        .map_err(|err| format!("write {}: {err}", path.display()))
}

pub(super) fn write_dashboard_pid(base_dir: &Path, port: u16, pid: u32) -> Result<(), String> {
    let path = base_dir.join(format!("dashboard.{port}.pid"));
    write_private_atomic(&path, format!("{pid}\n").as_bytes())
        .map_err(|err| format!("write {}: {err}", path.display()))
}

pub(super) fn format_open_tab(
    status: &str,
    url: &str,
    port: u16,
    pid: Option<u32>,
    browser: &str,
) -> String {
    let pid_text = pid.map_or_else(|| String::from("null"), |p| p.to_string());
    format!(
        "{{status: {} url: {} port: {port} pid: {pid_text} browser: {}}}",
        tab_atom(status),
        tab_quoted(url),
        tab_atom(browser),
    )
}

pub(super) fn format_open_json(
    status: &str,
    url: &str,
    port: u16,
    pid: Option<u32>,
    browser: &str,
) -> Value {
    json::object([
        ("status", json::text(status)),
        ("url", json::text(url)),
        ("port", json::of(&port)),
        ("pid", json::of(&pid)),
        ("browser", json::text(browser)),
    ])
}
