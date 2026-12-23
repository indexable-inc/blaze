//! Claude's adapter: `claude -p` over stream-json (`--input-format stream-json --output-format stream-json --verbose
//! --include-partial-messages`) read into the event model of `chat/mod.rs`. The only place Claude's shapes are known.
//!
//! What Claude writes, per turn: `system/init` (model, session_id: what `--resume` takes), then for each assistant message `stream_event`s
//! (`message_start` with its id; per content block `content_block_start` at an index, `content_block_delta`s of
//! `text_delta` / `thinking_delta` / `input_json_delta`, `content_block_stop`), and one whole `assistant` line per block
//! in index order (it may come before its block's stop); `user` lines carry tool results; `result` ends the turn
//! (`subtype` success or error_*, `duration_ms`, `total_cost_usd` (since the process started), `usage`, `result`, `terminal_reason`). An interrupt
//! (`control_request` subtype interrupt) is answered by a `control_response`, the partial block whole, a `user` line
//! "[Request interrupted by user]" and a `result` with terminal_reason `aborted_streaming`.
//!
//! The model and effort change live, between turns, over the same control requests (claude 2.1's stream-json; den's
//! den-claude does the same): `list_models` as the process starts (its models, each with `supportedEffortLevels`: the
//! `models` event), `set_model` (answered with the model it resolved to), and `apply_flag_settings` with `effortLevel`
//! (answered with success even for a level it ignores, so it is followed by `get_settings` and the effort its effective
//! settings read is what the `session` event says, an `error` when it is not the one asked for).
//!
//! Around each call to the model Claude says how much of the person's plan is used: a `rate_limit_event` whose
//! `rate_limit_info` carries `unifiedWindows` (`five_hour`, `seven_day`, ...: each a `utilization` 0 to 1, `resetsAt` in
//! unix seconds, a `status` of `allowed`, `allowed_warning` or `rejected`, and a `surpassedThreshold` once warned),
//! read as the `plan` event.
use super::{ContextUse, PlanWindow, context, error, note};
use crate::json::{self, J};
use crate::proto::{self, Body, H, List, ModelChoice, Value};
use blaze_data::value;
use harness_proto::event::{ContextCall, Kind};
use std::collections::{HashMap, HashSet};

/// The content block that gives Claude the picture at `path`: its bytes, base64, under the media type its header names,
/// in `a`. A picture that cannot be read by now (the daemon checked it as the message came) is a text block saying so,
/// naming it.
fn image_block(path: &str, remaining: &mut u64, a: H) -> Value {
    use std::io::Read;
    let image = super::open_picture(path, remaining).map_err(|e| format!("{e:#}")).and_then(|(file, len)| {
        let mut bytes = Vec::new();
        let read = file.take(len).read_to_end(&mut bytes).map_err(|e| e.to_string())?;
        if u64::try_from(read).map_err(|e| format!("invalid picture length: {e}"))? != len {
            return Err(format!("picture shortened while reading ({read} of {len} bytes)"));
        }
        let media = super::picture_type(&bytes).ok_or_else(|| "not a PNG, JPEG, GIF or WebP picture".to_owned())?;
        base64(&bytes).map(|data| (media, data))
    });
    match image {
        Ok((media, data)) => value!(in a; {"type": "image", "source": {"type": "base64", "media_type": media, "data": data}}),
        Err(e) => value!(in a; {"type": "text", "text": format!("[the picture at {path} could not be sent: {e}]")}),
    }
}

/// `bytes` in standard padded base64, what an image block's `data` is.
fn base64(bytes: &[u8]) -> Result<String, String> {
    let engine = blaze_base64::STANDARD;
    let len = engine.encoded_len(bytes.len()).ok_or("base64 length overflow")?;
    let mut text = Vec::new();
    text.try_reserve_exact(len).map_err(|e| format!("allocating the base64 buffer: {e}"))?;
    text.resize(len, 0);
    let n = engine.encode_into(bytes, &mut text).map_err(|e| format!("encoding base64: {e}"))?;
    text.truncate(n);
    String::from_utf8(text).map_err(|e| format!("invalid base64 text: {e}"))
}

/// What `claude` needs, before the profile's flags, to speak stream-json on stdin and stdout.
pub const ARGS: &[&str] =
    &["-p", "--input-format", "stream-json", "--output-format", "stream-json", "--verbose", "--include-partial-messages"];

pub struct Claude {
    /// What the lines it writes are built in.
    a: H,
    /// The assistant message streaming now (its id), and how many of its blocks came whole.
    message: String,
    whole: HashMap<String, usize>,
    /// The block id of each content index of the streaming message (a tool call's is its call id).
    at: HashMap<u64, String>,
    /// Blocks that came whole: later partials of theirs are dropped.
    done: HashSet<String>,
    /// The turn's last assistant words, for its `turn_end` when Claude gives none.
    last_text: String,
    interrupted: bool,
    requests: u64,
    /// What this process had cost by the last turn's end: Claude's `total_cost_usd` counts from the process's start, a
    /// `turn_end`'s `cost_usd` is the turn's own.
    cost_before: f64,
    /// The effort its launch passed as `--effort` (profiles.rs), then as `get_settings` confirmed each change: Claude's
    /// init does not say it, so its `session` event carries this.
    effort: Option<String>,
    /// The model it runs as: what `list_models` resolves its launch's `--model` to (claude's `default` without one), then
    /// its init's, then each `set_model` answer's.
    model: String,
    /// The `--model` its launch passed, if any.
    launched: Option<String>,
    /// The context the last main-loop assistant message of the turn filled (its usage's input, cache and output tokens),
    /// and that usage's split.
    filled: Option<(u64, ContextCall)>,
    /// Control requests of ours not answered yet, by request id.
    asked: HashMap<String, Asked>,
    /// Lines to write back ([`super::Adapter::replies`]).
    out: Vec<String>,
}

/// What a control request of ours was, so its `control_response` can be read.
enum Asked {
    Interrupt,
    ListModels,
    SetModel(String),
    /// `apply_flag_settings` of this effort; `get_settings` follows it.
    Effort(String),
    /// `get_settings` after asking for this effort.
    ReadEffort(String),
    /// `get_context_usage` after a turn that filled `used` of `window`, its last call `last`: the `context` event waits
    /// for its parts.
    ContextUsage { used: u64, window: u64, last: ContextCall },
}

impl Claude {
    /// An adapter for claude launched with `launch` (its `--effort`, [`crate::profiles::Launch::effort`], and its
    /// `--model`, if any), its lines built in `a`.
    #[must_use]
    pub fn new(launch: &crate::profiles::Launch, a: H) -> Self {
        let mut it = launch.args.iter();
        let mut launched = None;
        while let Some(arg) = it.next() {
            if let Some(m) = arg.strip_prefix("--model=") {
                launched = Some(m.to_owned());
            } else if arg == "--model" {
                launched = it.next().cloned();
            }
        }
        Self { effort: launch.effort.clone(), launched, ..Self::blank(a) }
    }

    /// An adapter that knows nothing yet: no effort or model from a launch.
    #[must_use]
    pub fn blank(a: H) -> Self {
        Self {
            a,
            message: String::new(),
            whole: HashMap::new(),
            at: HashMap::new(),
            done: HashSet::new(),
            last_text: String::new(),
            interrupted: false,
            requests: 0,
            cost_before: 0.0,
            effort: None,
            model: String::new(),
            launched: None,
            filled: None,
            asked: HashMap::new(),
            out: Vec::new(),
        }
    }

    /// A control request's line, noted so its answer is read as `what`.
    fn ask(&mut self, request: Value, what: Asked) -> String {
        self.requests += 1;
        let id = format!("harness-{}", self.requests);
        self.asked.insert(id.clone(), what);
        json::line(&value!(in self.a; {"type": "control_request", "request_id": id, "request": request}), self.a)
    }

    /// The `session` event that says what it runs with now, in `a`.
    fn session(&self, a: H) -> Body {
        Body::Session {
            agent: proto::text("claude", a),
            model: proto::text(&self.model, a),
            session_id: None,
            effort: proto::opt_text(self.effort.as_deref(), a),
        }
    }

    /// The answer to a control request of ours, as events in `a`.
    fn answered(&mut self, r: J<'_>, a: H) -> Vec<Body> {
        let Some(what) = r.k("request_id").str().and_then(|id| self.asked.remove(id)) else { return vec![] };
        let refused = (!r.k("subtype").is("success")).then(|| r.k("error").str().map_or_else(|| r.text(a), str::to_owned));
        let resp = r.k("response");
        match (what, refused) {
            (Asked::Interrupt, None) => vec![],
            (Asked::Interrupt, Some(e)) => vec![error(&format!("claude refused the interrupt: {e}"), a)],
            (Asked::ListModels, Some(e)) => {
                vec![error(&format!("claude refused list_models, so its picker offers the models the last claude listed: {e}"), a)]
            }
            (Asked::ListModels, None) => {
                let mut out = vec![Body::Models { models: models(resp, a) }];
                // Claude says the model it runs only in its init, which waits for the first message: until then it is
                // what its own list resolves the launch's model to.
                let wanted = self.launched.clone().unwrap_or_else(|| "default".to_owned());
                let resolved = resp.k("models").items().find(|m| m.k("value").is(&wanted) || m.k("resolvedModel").is(&wanted));
                if self.model.is_empty() {
                    if let Some(r) = resolved.and_then(|m| m.k("resolvedModel").str()).filter(|r| !r.is_empty()) {
                        self.model = r.to_owned();
                        out.push(self.session(a));
                    }
                }
                out
            }
            (Asked::SetModel(m), Some(e)) => vec![error(&format!("claude refused set_model {m}: {e}"), a)],
            (Asked::SetModel(m), None) => {
                self.model = resp.k("model").str().filter(|r| !r.is_empty()).unwrap_or(&m).to_owned();
                vec![self.session(a)]
            }
            (Asked::Effort(l), Some(e)) => vec![error(&format!("claude refused effort {l} (apply_flag_settings): {e}"), a)],
            (Asked::Effort(l), None) => {
                let line = self.ask(value!(in a; {"subtype": "get_settings"}), Asked::ReadEffort(l));
                self.out.push(line);
                vec![]
            }
            (Asked::ReadEffort(l), Some(e)) => {
                vec![error(&format!("claude took effort {l} but refused get_settings, so it is not known to run with it: {e}"), a)]
            }
            (Asked::ReadEffort(l), None) => match resp.k("effective").k("effortLevel").str() {
                Some(now) if now == l => {
                    self.effort = Some(l);
                    vec![self.session(a)]
                }
                now => {
                    let now = now.unwrap_or("none");
                    vec![error(&format!("claude took effort {l} (apply_flag_settings) but its settings say it runs with {now}"), a)]
                }
            },
            (Asked::ContextUsage { used, window, last }, None) => {
                vec![Body::Context(ContextUse { used, window, last: Some(last), parts: context::claude_parts(resp, a) })]
            }
            // The meter still has the turn's exact figures; only the popover's parts are missing, and the error says so.
            (Asked::ContextUsage { used, window, last }, Some(e)) => vec![
                error(&format!("claude refused get_context_usage, so this turn's context has no parts: {e}"), a),
                Body::Context(ContextUse { used, window, last: Some(last), parts: List::new_in(a) }),
            ],
        }
    }

    fn partial(&mut self, e: J<'_>, a: H) -> Vec<Body> {
        match e.k("type").str().unwrap_or("") {
            "message_start" => {
                self.message = e.k("message").k("id").str().unwrap_or("").to_owned();
                self.at.clear();
                vec![]
            }
            "content_block_start" => {
                let i = e.k("index").u64().unwrap_or(0);
                let b = e.k("content_block");
                match b.k("type").str().unwrap_or("") {
                    k @ ("text" | "thinking") => {
                        let block = format!("{}:{i}", self.message);
                        let ev = Body::BlockStart { block: proto::text(&block, a), kind: kind(k) };
                        self.at.insert(i, block);
                        vec![ev]
                    }
                    "tool_use" => {
                        let block = b.k("id").str().unwrap_or("").to_owned();
                        let ev = Body::ToolStart { block: proto::text(&block, a), name: tool_name(b.k("name").str().unwrap_or(""), a) };
                        self.at.insert(i, block);
                        vec![ev]
                    }
                    _ => vec![],
                }
            }
            "content_block_delta" => {
                let Some(block) = e.k("index").u64().and_then(|i| self.at.get(&i)).cloned() else { return vec![] };
                if self.done.contains(&block) {
                    return vec![];
                }
                let d = e.k("delta");
                let s = |k: &str| proto::text(d.k(k).str().unwrap_or(""), a);
                let block = proto::text(&block, a);
                match d.k("type").str().unwrap_or("") {
                    "text_delta" => vec![Body::Delta { block, text: s("text") }],
                    "thinking_delta" => vec![Body::Delta { block, text: s("thinking") }],
                    "input_json_delta" => vec![Body::ToolDelta { block, json: s("partial_json") }],
                    _ => vec![],
                }
            }
            _ => vec![],
        }
    }

    fn assistant(&mut self, v: J<'_>, a: H) -> Vec<Body> {
        let id = v.k("message").k("id").str().unwrap_or("").to_owned();
        let u = v.k("message").k("usage");
        if v.k("parent_tool_use_id").is_null() && u.is_map() {
            let c = context::claude_call(u, None);
            let used = c.input.saturating_add(c.cache_read).saturating_add(c.cache_write).saturating_add(c.output);
            self.filled = Some((used, c));
        }
        let mut out = Vec::new();
        for b in v.k("message").k("content").items() {
            let n = self.whole.entry(id.clone()).or_default();
            let index = *n;
            *n += 1;
            match b.k("type").str().unwrap_or("") {
                k @ ("text" | "thinking") => {
                    let block = format!("{id}:{index}");
                    let text = b.k(k).str().unwrap_or("");
                    if k == "text" && !text.trim().is_empty() {
                        text.clone_into(&mut self.last_text);
                    }
                    out.push(Body::Block { block: proto::text(&block, a), kind: kind(k), text: proto::text(text, a) });
                    self.done.insert(block);
                }
                "tool_use" => {
                    let block = b.k("id").str().unwrap_or("").to_owned();
                    out.push(Body::ToolCall {
                        block: proto::text(&block, a),
                        name: tool_name(b.k("name").str().unwrap_or(""), a),
                        input: b.k("input").owned(a),
                    });
                    self.done.insert(block);
                }
                _ => {}
            }
        }
        out
    }

    fn from_user(&mut self, v: J<'_>, a: H) -> Vec<Body> {
        // What claude replays of its session as it resumes (`isReplay`, such as a `set_model`'s "Set model to ..." note) is
        // history: the chat's log has it already, a model switch as its `session` event.
        if v.k("isReplay").is_bool(true) {
            return vec![];
        }
        let mut out = Vec::new();
        let content = v.k("message").k("content");
        if let Some(s) = content.str() {
            return vec![note(s, a)];
        }
        for b in content.items() {
            match b.k("type").str().unwrap_or("") {
                "tool_result" => out.push(Body::ToolResult {
                    block: proto::text(b.k("tool_use_id").str().unwrap_or(""), a),
                    text: proto::text(&result_text(b.k("content"), a), a),
                    error: b.k("is_error").bool().unwrap_or(false),
                }),
                "text" => {
                    let t = b.k("text").str().unwrap_or("");
                    if t.starts_with("[Request interrupted") {
                        self.interrupted = true;
                        out.push(note("Interrupted", a));
                    } else {
                        out.push(note(t, a));
                    }
                }
                _ => {}
            }
        }
        out
    }

    fn result(&mut self, v: J<'_>, a: H) -> Vec<Body> {
        let ok = v.k("subtype").is("success") && !v.k("is_error").bool().unwrap_or(false);
        let stop = if self.interrupted || v.k("terminal_reason").is("aborted_streaming") {
            "interrupted".to_owned()
        } else if ok {
            v.k("stop_reason").str().unwrap_or("end_turn").to_owned()
        } else {
            "error".to_owned()
        };
        let text = v.k("result").str().map_or_else(|| core::mem::take(&mut self.last_text), str::to_owned);
        let cost_usd = v.k("total_cost_usd").f64().map(|total| {
            let turn = ((total - self.cost_before) * 1e9).round() / 1e9;
            self.cost_before = total;
            turn
        });
        let mut out = Vec::new();
        if stop == "error" {
            let why = v.k("errors").i(0).str().unwrap_or("the turn failed");
            out.push(error(why, a));
        }
        // The `context` event comes with claude's answer to get_context_usage (its parts), a moment after the turn's end.
        if let Some((used, last)) = self.filled.take() {
            let last = ContextCall { thinking: v.k("usage").k("output_tokens_details").k("thinking_tokens").u64(), ..last };
            let ask = value!(in a; {"subtype": "get_context_usage", "detail": "full"});
            let line = self.ask(ask, Asked::ContextUsage { used, window: window(v, &self.model), last });
            self.out.push(line);
        }
        out.push(Body::TurnEnd {
            ok,
            stop: proto::text(&stop, a),
            duration_ms: v.k("duration_ms").u64(),
            cost_usd,
            usage: v.k("usage").owned(a),
            text: proto::text(&text, a),
        });
        out.push(Body::Busy { busy: false });
        self.last_text.clear();
        self.interrupted = false;
        self.done.clear();
        self.whole.clear();
        out
    }
}

/// `list_models`' answer as the models event's list: each model's alias (`value`), what it resolves to, its name and
/// line, and its effort levels (none when `supportsEffort` is false). `default` is left out when another entry runs as the
/// same model: it is claude's alias for that one, and two rows for one model would tick both. In `a`.
fn models(answer: J<'_>, a: H) -> List<ModelChoice> {
    let s = |m: J<'_>, k: &str| proto::text(m.k(k).str().unwrap_or(""), a);
    let all: Vec<ModelChoice> = answer
        .k("models")
        .items()
        .map(|m| ModelChoice {
            id: s(m, "value"),
            model: s(m, "resolvedModel"),
            name: s(m, "displayName"),
            about: s(m, "description"),
            efforts: if m.k("supportsEffort").bool().unwrap_or(false) {
                let levels: Vec<&str> = m.k("supportedEffortLevels").items().filter_map(J::str).collect();
                proto::texts(&levels, a)
            } else {
                List::new_in(a)
            },
            effort: None,
        })
        .filter(|m| !m.id.is_empty())
        .collect();
    let aliased = |m: &ModelChoice| m.id == "default" && all.iter().any(|o| o.id != "default" && !m.model.is_empty() && o.model == m.model);
    let mut kept = List::with_capacity_in(all.len().min(256) + OFFERED.len(), a);
    kept.extend(all.iter().filter(|m| !aliased(m)).cloned());
    for &(model, name, about) in OFFERED {
        if !kept.iter().any(|m| m.model == model || m.id == model) {
            kept.push(ModelChoice {
                id: proto::text(model, a),
                model: proto::text(model, a),
                name: proto::text(name, a),
                about: proto::text(about, a),
                efforts: proto::texts(&["low", "medium", "high", "xhigh", "max"], a),
                effort: None,
            });
        }
    }
    kept
}

/// Models the picker and `spawn` offer for claude whether or not this Claude Code lists them yet (model id, name, line):
/// a model released after the installed Claude Code, which `set_model` and `--model` take by its full id all the same.
/// Once Claude Code lists one itself, its own entry is the one kept; drop it from here then.
const OFFERED: &[(&str, &str, &str)] =
    &[("claude-fable-5-2", "Fable 5.2", "The most capable; the default")];

/// The context window a turn's `result` says its model has (den-claude's reading): `modelUsage[model].contextWindow`,
/// else the widest window it names; 0 when it names none. What the turn filled is its last main-loop assistant message's
/// usage (`Claude::filled`): a result's own `usage` sums every call of the turn.
fn window(v: J<'_>, model: &str) -> u64 {
    let usage = v.k("modelUsage");
    usage
        .k(model)
        .k("contextWindow")
        .u64()
        .or_else(|| usage.entries().filter_map(|(_, m)| m.k("contextWindow").u64()).max())
        .unwrap_or(0)
}

/// A `rate_limit_event`'s `rate_limit_info` as the `plan` event: a window each of its `unifiedWindows`, shortest first
/// (with none, the one window it is about, `rateLimitType` with its own `utilization`). A window warns once its status
/// is `allowed_warning` or it is past its `surpassedThreshold` (else [`PlanWindow::WARN`]), and is limited once
/// `rejected` or used up. None when it names no window with a utilization (an `allowed` line before any use). In `a`.
fn plan(info: J<'_>, a: H) -> Option<Body> {
    let window = |key: &str, w: J<'_>| {
        let used = w.k("utilization").f64()?;
        let status = w.k("status").str().unwrap_or("");
        let threshold = w.k("surpassedThreshold").f64().unwrap_or(PlanWindow::WARN);
        Some(PlanWindow {
            name: proto::text(&window_name(key), a),
            used,
            resets_at: w.k("resetsAt").u64(),
            warn: status == "allowed_warning" || used >= threshold,
            limited: status == "rejected" || used >= 1.0,
        })
    };
    let mut keyed: Vec<(&str, PlanWindow)> =
        info.k("unifiedWindows").entries().filter_map(|(k, w)| Some((k, window(k, w)?))).collect();
    if keyed.is_empty() {
        if let Some(k) = info.k("rateLimitType").str() {
            keyed.extend(window(k, info).map(|w| (k, w)));
        }
    }
    keyed.sort_by_key(|&(k, _)| (window_rank(k), k));
    let mut windows = List::with_capacity_in(keyed.len().min(64), a);
    for (_, w) in keyed {
        windows.push(w);
    }
    (!windows.is_empty()).then_some(Body::Plan { windows })
}

/// Where Claude's window `key` sorts among a plan's: the five-hour one, then the weekly ones, then any other.
fn window_rank(key: &str) -> u8 {
    match key {
        "five_hour" => 0,
        "seven_day" => 1,
        k if k.starts_with("seven_day") => 2,
        _ => 3,
    }
}

/// Claude's window `key` as the status bar names it: `five_hour` is `5h`, `seven_day` `week`, a model's weekly
/// window (`seven_day_opus`) `Opus week`, any other its key in words.
fn window_name(key: &str) -> String {
    match key {
        "five_hour" => "5h".to_owned(),
        "seven_day" => "week".to_owned(),
        k => match k.strip_prefix("seven_day_") {
            Some(m) => {
                let mut c = m.chars();
                let model: String = c.next().map(|f| f.to_uppercase().chain(c).collect()).unwrap_or_default();
                format!("{} week", model.replace('_', " "))
            }
            None => k.replace('_', " "),
        },
    }
}

/// The tool's name as a person reads it, in `a`: the harness REPL's MCP name is just `ts`.
fn tool_name(n: &str, a: H) -> proto::Str {
    proto::text(n.strip_prefix("mcp__harness__").or_else(|| n.strip_prefix("mcp__")).unwrap_or(n), a)
}

/// A content block's kind: `thinking`, else text.
fn kind(k: &str) -> Kind {
    if k == "thinking" { Kind::Thinking } else { Kind::Text }
}

fn result_text(v: J<'_>, a: H) -> String {
    match v.get() {
        Some(Value::Text(s)) => s.as_str().to_owned(),
        Some(Value::List(l)) => l.iter().filter_map(|b| J::of(b).k("text").str()).collect::<Vec<_>>().join("\n"),
        None | Some(Value::Null) => String::new(),
        Some(v) => json::line(v, a),
    }
}

impl super::Adapter for Claude {
    fn events(&mut self, line: &str, a: H) -> Vec<Body> {
        let Ok(v) = json::read(line, a) else {
            return vec![error(&format!("claude wrote a line that is not JSON: {line}"), a)];
        };
        let v = J::of(&v);
        match v.k("type").str().unwrap_or("") {
            "system" if v.k("subtype").is("init") => {
                self.model = v.k("model").str().unwrap_or("").to_owned();
                vec![Body::Session {
                    agent: proto::text("claude", a),
                    model: proto::text(&self.model, a),
                    session_id: proto::opt_text(v.k("session_id").str().filter(|i| !i.is_empty()), a),
                    effort: proto::opt_text(self.effort.as_deref(), a),
                }]
            }
            "control_response" => self.answered(v.k("response"), a),
            "stream_event" => self.partial(v.k("event"), a),
            "assistant" => self.assistant(v, a),
            "user" => self.from_user(v, a),
            "result" => self.result(v, a),
            "rate_limit_event" => plan(v.k("rate_limit_info"), a).into_iter().collect(),
            _ => vec![],
        }
    }

    fn start(&mut self) -> Vec<String> {
        vec![self.ask(value!(in self.a; {"subtype": "list_models"}), Asked::ListModels)]
    }

    fn replies(&mut self) -> Vec<String> {
        core::mem::take(&mut self.out)
    }

    fn user(&mut self, text: &str, images: &[String]) -> Vec<String> {
        let a = self.a;
        // Each picture before the words, as Claude Code's own paste puts them: an image block of its bytes.
        let mut content = blaze_own::Vec::with_capacity_in(images.len().min(super::MAX_PICTURES) + 1, a);
        let mut remaining = super::PICTURE_BYTES;
        for path in images {
            content.push(image_block(path, &mut remaining, a));
        }
        if !text.is_empty() || content.is_empty() {
            content.push(value!(in a; {"type": "text", "text": text}));
        }
        let content = Value::List(content);
        vec![json::line(&value!(in a; {"type": "user", "message": {"role": "user", "content": content}}), a)]
    }

    fn interrupt(&mut self) -> Vec<String> {
        vec![self.ask(value!(in self.a; {"subtype": "interrupt"}), Asked::Interrupt)]
    }

    fn agent(&self) -> &'static str {
        "claude"
    }

    fn choose(&mut self, model: Option<&str>, effort: Option<&str>) -> Result<Vec<String>, String> {
        let (mut lines, a) = (Vec::new(), self.a);
        if let Some(m) = model {
            lines.push(self.ask(value!(in a; {"subtype": "set_model", "model": m}), Asked::SetModel(m.to_owned())));
        }
        if let Some(e) = effort {
            lines.push(self.ask(value!(in a; {"subtype": "apply_flag_settings", "settings": {"effortLevel": e}}), Asked::Effort(e.to_owned())));
        }
        Ok(lines)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::chat::Adapter;

    fn h() -> H {
        blaze_own::testing::heap().shared()
    }

    /// Claude's `rate_limit_event` lines (as a real session wrote them) are `plan` events: both windows, five-hour first,
    /// the weekly one warned past its threshold; a line that names no window's use is none; a rejected window is limited.
    #[test]
    fn rate_limit_events_are_the_plan() -> Result<(), &'static str> {
        let warned = r#"{"type":"rate_limit_event","rate_limit_info":{"status":"allowed_warning","resetsAt":1794470400,"rateLimitType":"seven_day","utilization":0.78,"overageStatus":"rejected","overageDisabledReason":"org_level_disabled","isUsingOverage":false,"surpassedThreshold":0.75,"unifiedWindows":{"seven_day":{"utilization":0.78,"resetsAt":1794470400,"status":"allowed_warning","surpassedThreshold":0.75},"five_hour":{"utilization":0.05,"resetsAt":1794253800,"status":"allowed"}},"overageEnabled":false},"uuid":"2b7f270b-d730-4f58-9f26-5aa2a2df9756","session_id":"f088ac1a-54ed-4adf-bd6d-ca98cd560259"}"#;
        let out = Claude::blank(h()).events(warned, h());
        let [Body::Plan { windows }] = out.as_slice() else { return Err("not one plan event") };
        assert_eq!(
            windows.iter().map(|w| (w.name.as_str(), w.used, w.resets_at, w.warn, w.limited)).collect::<Vec<_>>(),
            [("5h", 0.05, Some(1_794_253_800), false, false), ("week", 0.78, Some(1_794_470_400), true, false)]
        );
        // An `allowed` line: no top-level utilization, its windows' own (an integer 0 among them).
        let allowed = r#"{"type":"rate_limit_event","rate_limit_info":{"status":"allowed","resetsAt":1793884800,"rateLimitType":"five_hour","overageStatus":"rejected","overageDisabledReason":"org_level_disabled","isUsingOverage":false,"unifiedWindows":{"five_hour":{"utilization":0.01,"resetsAt":1793884800,"status":"allowed"},"seven_day":{"utilization":0,"resetsAt":1794470400,"status":"allowed"}}},"uuid":"fc0a6cc1-c225-4c68-935e-0271756090f5","session_id":"fe41695e-d6e4-4b78-ab47-6e966dfd33f6"}"#;
        let out = Claude::blank(h()).events(allowed, h());
        let [Body::Plan { windows }] = out.as_slice() else { return Err("not one plan event") };
        assert_eq!(windows.iter().map(|w| (w.name.as_str(), w.used, w.warn)).collect::<Vec<_>>(), [("5h", 0.01, false), ("week", 0.0, false)]);
        // Without windows, the one it is about; with no use named, nothing.
        let one = r#"{"type":"rate_limit_event","rate_limit_info":{"status":"rejected","resetsAt":1794253800,"rateLimitType":"five_hour","utilization":1.0}}"#;
        let out = Claude::blank(h()).events(one, h());
        let [Body::Plan { windows }] = out.as_slice() else { return Err("not one plan event") };
        let [window] = windows.as_slice() else { return Err("not one plan window") };
        assert_eq!((window.name.as_str(), window.limited, window.warn), ("5h", true, true));
        assert!(Claude::blank(h()).events(r#"{"type":"rate_limit_event","rate_limit_info":{"status":"allowed"}}"#, h()).is_empty());
        assert_eq!(window_name("seven_day_opus"), "Opus week");
        Ok(())
    }

    /// A message with a picture is one user line whose content is the picture's bytes as an image block, then the words.
    #[test]
    fn a_picture_rides_as_an_image_block() -> crate::err::Result<()> {
        let dir = std::env::temp_dir().join(format!("harness-claude-image-{}", std::process::id()));
        std::fs::create_dir_all(&dir)?;
        let png = dir.join("shot.png");
        let bytes = b"\x89PNG\r\n\x1a\nrest of the picture";
        std::fs::write(&png, bytes)?;
        let path = png.to_string_lossy().into_owned();
        let lines = Claude::blank(h()).user("what is this?", core::slice::from_ref(&path));
        let v = json::read(lines.first().ok_or_else(|| crate::err::Error::msg("missing image line"))?, h())?;
        let content = J::of(&v).k("message").k("content");
        assert!(content.i(0).k("type").is("image"));
        assert!(content.i(0).k("source").k("media_type").is("image/png"));
        assert!(content.i(0).k("source").k("data").is("iVBORw0KGgpyZXN0IG9mIHRoZSBwaWN0dXJl"));
        assert_eq!(content.i(1).text(h()), r#"{"text":"what is this?","type":"text"}"#);
        // A picture gone by the time it is sent says so, naming it, rather than vanishing from the message.
        std::fs::remove_file(&png)?;
        let lines = Claude::blank(h()).user("", core::slice::from_ref(&path));
        let gone = json::read(lines.first().ok_or_else(|| crate::err::Error::msg("missing error line"))?, h())?;
        let gone = J::of(&gone).k("message").k("content");
        assert!(gone.i(0).k("text").str().is_some_and(|s| s.contains(&path)));
        assert_eq!(gone.list().len(), 1);
        std::fs::remove_dir_all(&dir)?;
        Ok(())
    }
}
