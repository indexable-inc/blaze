//! Daemon status and build reports read from the client's JSON output.

use std::{collections::BTreeMap, path::Path};

use super::{Ended, Env, Fault, Ran, STATUS_FORMAT, Unran, WORK_COUNTS, failed, os_error_name, process::run_to_end};
use crate::{
    json::{self, Map, Value},
    pyfmt::{repr, repr_str},
    pystr,
};

/// What one or more builds did, as the engine says it. None where the engine does not say.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct Work {
    pub compiled: Option<u64>,
    pub reran: Option<u64>,
    pub found: Option<u64>,
    pub link: Option<String>,
    pub said: String,
    pub green: Option<u64>,
    /// The reports of steps recomputed (`blaze-report` lines, one a root cause).
    pub reports: Option<u64>,
    pub causes: Vec<String>,
}

/// One of the daemon's long-lived tables: how many elements and the bytes of all its columns.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Table {
    pub elements: u64,
    pub bytes: u64,
}

/// Where an engine's logs were at a moment: [`super::Engine::work_since`] reads what came after it.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct Mark {
    pub sizes: BTreeMap<String, usize>,
}

/// The daemon's half of `blaze status --json`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DaemonStatus {
    pub pid: i64,
    pub build: String,
    pub exe: String,
    pub uptime_ms: i64,
    pub memory_bytes: i64,
    pub budget_bytes: i64,
    pub bugs: i64,
    pub requests: Vec<i64>,
    pub views: i64,
    pub history: Option<String>,
    pub settings: Vec<(String, Option<String>)>,
}

/// `blaze status --json`: this blaze, where it keeps its state, and its daemon.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BlazeStatus {
    pub version: String,
    pub api_schema: i64,
    pub home: String,
    pub state: String,
    pub socket: String,
    pub daemon: Option<DaemonStatus>,
}

// Keep status payloads out of diagnostics. Settings can include private environment values.
fn int_of(message: &Map, field: &str, where_: &str) -> Result<i64, Fault> {
    message.get(field).and_then(Value::as_i64)
        .ok_or_else(|| Fault::Failed(format!("{where_}'s `{field}` must be a signed 64-bit integer")))
}

fn str_of(message: &Map, field: &str, where_: &str) -> Result<String, Fault> {
    message.get(field).and_then(Value::as_str).map(str::to_owned)
        .ok_or_else(|| Fault::Failed(format!("{where_}'s `{field}` must be a string")))
}

fn only(where_: &str, value: &Map, names: &[&str]) -> Result<(), Fault> {
    let mut unknown: Vec<&str> = value.iter().map(|(k, _)| k).filter(|k| !names.contains(k)).collect();
    unknown.sort_unstable();
    if !unknown.is_empty() {
        return failed(format!("{where_} has fields this harness does not know: {}", unknown.join(", ")));
    }
    Ok(())
}

/// What `blaze status --json` printed, read (storelib's `blaze_status_of`).
pub fn blaze_status_of(text: &str) -> Result<BlazeStatus, Fault> {
    let where_ = "`blaze status --json`";
    let parsed: Value = match json::parse(text) {
        Ok(it) => it,
        Err(e) => {
            return failed(format!("{where_} is not JSON ({e})"));
        }
    };
    let Value::Map(value) = &parsed else {
        return failed(format!("{where_} is not a JSON object"));
    };
    only(where_, value, &["format", "version", "api_schema", "home", "state", "socket", "daemon"])?;
    let form = int_of(value, "format", where_)?;
    if form != STATUS_FORMAT {
        return failed(format!("{where_} is of format {form}, this harness reads {STATUS_FORMAT}"));
    }
    let mut daemon = None;
    if let Some(raw) = value.get("daemon").filter(|it| !it.is_null()) {
        let inner = format!("{where_}'s `daemon`");
        let Value::Map(it) = raw else {
            return failed(format!("{inner} is not a JSON object"));
        };
        only(
            &inner,
            it,
            &["pid", "build", "exe", "uptime_ms", "memory_bytes", "budget_bytes", "bugs", "requests", "views", "history", "settings"],
        )?;
        let (Some(Value::List(requests_raw)), Some(Value::Map(settings_raw))) = (it.get("requests"), it.get("settings"))
        else {
            return failed(format!("{inner}'s `requests` must be a list and `settings` an object"));
        };
        let mut requests = Vec::with_capacity(requests_raw.len());
        for (index, request) in requests_raw.iter().enumerate() {
            let Some(number) = request.as_i64() else {
                return failed(format!("{inner}'s `requests[{index}]` must be a signed 64-bit integer"));
            };
            requests.push(number);
        }
        let mut settings = Vec::with_capacity(settings_raw.len());
        for (key, setting) in settings_raw.sorted() {
            let value = match setting {
                Value::Null => None,
                Value::Text(s) => Some(s.as_str().to_owned()),
                Value::Int(_) | Value::Float(_) | Value::Bool(_) | Value::List(_) | Value::Map(_) | Value::Bytes(_) => {
                    return failed(format!("{inner}'s settings must contain only strings or null"));
                }
            };
            settings.push((key.to_owned(), value));
        }
        let history = match it.get("history") {
            None | Some(Value::Null) => None,
            Some(_) => Some(str_of(it, "history", &inner)?),
        };
        daemon = Some(DaemonStatus {
            pid: int_of(it, "pid", &inner)?,
            build: str_of(it, "build", &inner)?,
            exe: str_of(it, "exe", &inner)?,
            uptime_ms: int_of(it, "uptime_ms", &inner)?,
            memory_bytes: int_of(it, "memory_bytes", &inner)?,
            budget_bytes: int_of(it, "budget_bytes", &inner)?,
            bugs: int_of(it, "bugs", &inner)?,
            requests,
            views: int_of(it, "views", &inner)?,
            history,
            settings,
        });
    }
    Ok(BlazeStatus {
        version: str_of(value, "version", where_)?,
        api_schema: int_of(value, "api_schema", where_)?,
        home: str_of(value, "home", where_)?,
        state: str_of(value, "state", where_)?,
        socket: str_of(value, "socket", where_)?,
        daemon,
    })
}

/// `blaze status --json` asked of the daemon `env`'s home names; it starts none. A failed answer
/// is `Failed` naming its exit code; the `Err` says what Python raised, as
/// `(type name, message)`.
pub fn blaze_status(blaze: &str, env: &Env, cwd: &Path, timeout: f64) -> Result<BlazeStatus, (&'static str, String)> {
    let words = vec![blaze.to_owned(), "status".to_owned(), "--json".to_owned()];
    match run_to_end(&words, cwd, env, timeout) {
        Err(Unran::Start(e)) => Err((os_error_name(&e), crate::os_error(&e, blaze))),
        Err(Unran::After { what, error }) => Err(("Failed", format!("`{blaze} status --json`: {what} failed: {error}"))),
        Ok(Ended::TimedOut { .. }) => {
            let listed: Vec<String> = words.iter().map(|it| repr_str(it)).collect();
            // The timeout as the caller wrote it: every caller gives a whole number of seconds.
            let secs = if timeout.fract() == 0.0 { format!("{timeout:.0}") } else { crate::pyfmt::float_repr(timeout) };
            Err(("TimeoutExpired", format!("Command '[{}]' timed out after {secs} seconds", listed.join(", "))))
        }
        Ok(Ended::Exited { status, stdout, .. }) => {
            if status != 0 {
                return Err(("Failed", format!("`{blaze} status --json` exited {status}")));
            }
            let status_text = std::str::from_utf8(&stdout)
                .map_err(|e| ("Failed", format!("`{blaze} status --json` returned invalid UTF-8: {e}")))?;
            blaze_status_of(status_text).map_err(|f| ("Failed", f.said().to_owned()))
        }
    }
}

/// The JSON a command printed, after checking it exited 0.
pub fn json_answer(step: &str, ran: Ran) -> Result<Value, Fault> {
    let ran = ran.checked(step)?;
    json::parse(&ran.stdout)
        .or_else(|e| failed(format!("{step}: `{}` printed no JSON ({e}):\n{}", ran.argv.join(" "), ran.said(3000))))
}

/// The `blaze-work` lines of a command's `--message-format=json` output.
pub fn worked_lines(stdout: &str) -> Vec<Map> {
    pystr::splitlines(stdout)
        .into_iter()
        .filter(|text| text.starts_with('{') && text.contains("\"blaze-work\""))
        .filter_map(|text| json::parse(text).ok().and_then(Value::into_map))
        .filter(|line| line.get("reason").and_then(Value::as_str) == Some("blaze-work"))
        .collect()
}

/// The `blaze-report` lines of a command's output that say why its build recomputed steps (a
/// report whose rule is one of `why:...`), each as printed.
pub fn report_lines(stdout: &str) -> Vec<String> {
    pystr::splitlines(stdout)
        .into_iter()
        .filter(|text| text.starts_with('{') && text.contains("\"blaze-report\"") && text.contains("\"why:"))
        .filter(|text| {
            matches!(json::parse(text),
                Ok(Value::Map(ref line)) if line.get("reason").and_then(Value::as_str) == Some("blaze-report"))
        })
        .map(str::to_owned)
        .collect()
}

/// `line`, checked whole; a request without one is a `Failed` naming it.
pub fn required<'a>(label: &str, line: Option<&'a Map>) -> Result<&'a Map, Fault> {
    let Some(line) = line else {
        return failed(format!(
            "{label}: no `blaze-work` line, so what it did is not known (it is printed only under `--message-format=json`, and every build, test and run that runs reports it)"
        ));
    };
    for field in WORK_COUNTS {
        work_count(label, line, field)?;
    }
    let link = line.get("link");
    if !matches!(link, Some(Value::Text(it)) if it == "patched" || it == "placed") {
        return failed(format!(
            "{label}: `blaze-work` has link {}, not \"patched\" or \"placed\": {}",
            repr(link.unwrap_or(&Value::Null)),
            repr(&Value::Map(line.clone()))
        ));
    }
    Ok(line)
}

/// The count `field` of a `blaze-work` line: an int, not a bool, not below 0.
pub fn work_count(label: &str, line: &Map, field: &str) -> Result<u64, Fault> {
    match line.get(field) {
        Some(Value::Int(n)) if n.as_u64().is_some() => Ok(n.as_u64().unwrap_or(0)),
        value => failed(format!(
            "{label}: `blaze-work` has {field} {}, not a count: {}",
            repr(value.unwrap_or(&Value::Null)),
            repr(&Value::Map(line.clone()))
        )),
    }
}
