//! Byte-oriented provider normalization; no filesystem, clock or environment access. Records arrive as bytes (a whole
//! snapshot, or one record at a time from the driver) and leave as a [`Parsed`] in the caller's allocator.
#![blaze::sans_io]
#![deny(blaze::sans_io_core)]

use core::alloc::Allocator;

use blaze_data::Value;
use blaze_json::{Limits, Duplicates, WriteError, WriteOptions};
use blaze_own::{AllocFailure, String};
use harness_proto::OwnedVec;
use blaze_text::{Put, PutDisplay, Show, Writes, text_in};
use bstd::time::{DateTime, TimeError};
use harness_proto::event::{Body, Event, Kind};
use harness_proto::frame::{FrameError, HEAD, T_EVENT};

use super::{MAGIC, MAX_RECORD, MAX_SNAPSHOT, Parsed, Place, Provider, Session, Source, file_stem};

/// How a record's JSON is read: serde_json's reading, so the providers' logs read as before. A later duplicate key
/// replaces an earlier one (serde_json's `Value` kept the last); depth 128 is serde_json's recursion limit.
const JSON: Limits = Limits { duplicates: Duplicates::LastWins, ..Limits::SHIPPED };

/// A record that is not what its provider writes: the source, where in it, and why.
pub struct ParseError<A: Allocator> {
    pub path: String<A>,
    pub at: Place,
    pub why: ParseWhy<A>,
}

/// Why a record is refused.
pub enum ParseWhy<A: Allocator> {
    /// The list of normalized events could not grow.
    Events(AllocFailure),
    /// A snapshot past the in-memory limit (the streaming reader takes it).
    SnapshotTooLarge { len: u64, most: u64 },
    /// One JSONL record past the record limit.
    RecordTooLarge { len: u64, most: u64 },
    /// A complete line that is no JSON.
    Json(blaze_json::Error),
    /// A JSON record that is not an object.
    NotObject,
    /// A `timestamp` that is text but no RFC 3339 time.
    Timestamp(TimeError),
    /// A `timestamp` that is neither milliseconds nor RFC 3339 text.
    TimestampNotTime,
    /// A valid RFC 3339 date outside the representable event timeline.
    TimestampRange { millis: i128, error: core::num::TryFromIntError },
    /// A harness log without its `harness-chat/1` header.
    NoHeader,
    Frame(FrameError),
    /// A frame of a type a chat log does not hold.
    NotEvent { ty: u8 },
    /// An event frame whose payload is no event.
    Cbor(harness_proto::cbor::Error<A>),
    /// A tool call's input that JSON cannot say (a NaN in a harness event), so its search text cannot be written.
    Unwritable(WriteError<A>),
    /// Nothing in the source, its name included, gives the conversation an id.
    NoConversationId,
}

impl<A: Allocator> Show for ParseError<A> {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        self.why.show_at(&self.path, self.at, out);
    }
}

impl<A: Allocator> ParseWhy<A> {
    pub(super) fn show_at<P: Put + ?Sized>(&self, path: &str, at: Place, out: &mut P) {
        out.str("chat source ").str(path);
        match self {
            ParseWhy::Events(error) => _ = out.show(&at).str(": growing event list: ").put_display(error),
            ParseWhy::SnapshotTooLarge { most, .. } => {
                _ = out.str(" exceeds the ").int(*most).str("-byte in-memory snapshot limit; use its streaming source reader");
            }
            ParseWhy::RecordTooLarge { len, most } => {
                _ = out.show(&at).str(" exceeds the ").int(*most).str("-byte record limit (").int(*len).str(" bytes)");
            }
            ParseWhy::Json(e) => _ = out.show(&at).str(": ").put_display(e),
            ParseWhy::NotObject => _ = out.show(&at).str(": record is not an object"),
            ParseWhy::Timestamp(e) => _ = out.show(&at).str(": timestamp: ").put_display(e),
            ParseWhy::TimestampNotTime => {
                _ = out.show(&at).str(": timestamp is neither milliseconds since 1970 nor an RFC 3339 time after it");
            }
            ParseWhy::TimestampRange { millis, error } => {
                _ = out.show(&at).str(": timestamp in milliseconds ").int(*millis).str(": ").put_display(error);
            }
            ParseWhy::NoHeader => _ = out.str(" has no harness-chat/1 header"),
            ParseWhy::Frame(e) => _ = out.show(&at).str(": ").show(e),
            ParseWhy::NotEvent { ty } => _ = out.show(&at).str(": expected an event frame, got type ").int(*ty),
            ParseWhy::Cbor(e) => _ = out.show(&at).str(": ").show(e),
            ParseWhy::Unwritable(e) => _ = out.show(&at).str(": a tool call's input as JSON: ").put_display(e),
            ParseWhy::NoConversationId => _ = out.str(" contains no conversation id"),
        }
    }
}

/// The bridge `{}` and `core::error::Error` need; the text is [`Show`]'s.
impl<A: Allocator> core::fmt::Display for ParseError<A> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&blaze_text::Shown(self), f)
    }
}

/// For `unwrap` in tests: the same text.
impl<A: Allocator> core::fmt::Debug for ParseError<A> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&blaze_text::Shown(self), f)
    }
}

impl<A: Allocator> core::error::Error for ParseError<A> {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        if let ParseWhy::Events(error) = &self.why {
            return Some(error);
        }
        None
    }
}

/// Parse a snapshot. A torn final record is expected while another process appends; malformed complete records fail.
///
/// # Errors
/// A snapshot past the in-memory limit, or a malformed complete record (named by line or byte).
pub fn parse<A: Allocator + Copy>(source: &Source<A>, bytes: &[u8], alloc: A) -> Result<Parsed<A>, ParseError<A>> {
    let mut state = State::new(source, alloc);
    let len = u64::try_from(bytes.len()).unwrap_or(u64::MAX);
    if len > MAX_SNAPSHOT {
        return Err(state.fail(ParseWhy::SnapshotTooLarge { len, most: MAX_SNAPSHOT }));
    }
    match source.provider {
        Provider::Harness => state.harness(bytes)?,
        Provider::Claude | Provider::Codex => {
            for (i, line) in bytes.split_inclusive(|b| *b == b'\n').enumerate() {
                if !state.json_line(line, i)? {
                    break;
                }
            }
        }
    }
    state.finish()
}

/// The text at `key` of a map.
fn text<'v, A: Allocator>(v: &'v Value<A>, key: &str) -> Option<&'v str> {
    v.get(key).and_then(Value::as_str)
}

/// `dst` holds `s`, reusing its room.
fn set<A: Allocator>(dst: &mut String<A>, s: &str) {
    dst.clear();
    dst.push_str(s);
}

/// Whether a JSON error at the end of a line with no `\n` is the record being cut short (an append in flight): the
/// text ended where more was wanted, or ended inside a UTF-8 character.
fn torn(line: &[u8], e: &blaze_json::Error) -> bool {
    matches!(e.what, blaze_json::What::End { .. })
        || (matches!(e.what, blaze_json::What::Utf8) && core::str::from_utf8(line).err().is_some_and(|u| u.error_len().is_none()))
}

pub(super) struct State<'s, A: Allocator> {
    source: &'s Source<A>,
    alloc: A,
    session: Session<A>,
    events: OwnedVec<Event<A>, A>,
    text: String<A>,
    title_priority: u8,
    subagent: String<A>,
    /// The record being read, for errors.
    at: Place,
}

impl<'s, A: Allocator + Copy> State<'s, A> {
    pub(super) fn new(source: &'s Source<A>, alloc: A) -> Self {
        let empty = || String::new_in(alloc);
        Self {
            source,
            alloc,
            session: Session {
                key: empty(),
                agent: String::from_str_in(source.provider.name(), alloc),
                chat_id: empty(),
                title: empty(),
                cwd: empty(),
                model: empty(),
                effort: empty(),
                updated_ms: source.modified_ms,
                path: String::from_str_in(&source.path, alloc),
                harness_id: source.harness_id,
            },
            events: OwnedVec::new_in(alloc),  // the selected source's normalized events
            text: String::new_in(alloc), // the full searchable conversation, owned by this one source parse
            title_priority: 0,
            subagent: empty(),
            at: Place::Whole,
        }
    }

    fn fail(&self, why: ParseWhy<A>) -> ParseError<A> {
        ParseError { path: String::from_str_in(&self.source.path, self.alloc), at: self.at, why }
    }

    // The parse stops here. Move the path out so reporting exhaustion needs no allocation.
    fn events_failed(&mut self, error: AllocFailure) -> ParseError<A> {
        let path = core::mem::replace(&mut self.session.path, String::new_in(self.alloc));
        ParseError { path, at: self.at, why: ParseWhy::Events(error) }
    }

    fn s(&self, text: &str) -> String<A> {
        String::from_str_in(text, self.alloc)
    }

    /// One complete line, or the final non-newline-terminated record at EOF. False means a torn final append.
    pub(super) fn json_line(&mut self, line: &[u8], n: usize) -> Result<bool, ParseError<A>> {
        self.at = Place::Line(n + 1);
        let len = u64::try_from(line.len()).unwrap_or(u64::MAX);
        if len > MAX_RECORD {
            return Err(self.fail(ParseWhy::RecordTooLarge { len, most: MAX_RECORD }));
        }
        if line.iter().all(u8::is_ascii_whitespace) {
            return Ok(true);
        }
        match blaze_json::read_in(line, JSON, self.alloc) {
            Ok(row) if row.as_map().is_some() => {
                match self.source.provider {
                    Provider::Claude => self.claude(&row, n)?,
                    Provider::Codex | Provider::Harness => self.codex(&row, n)?,
                }
                Ok(true)
            }
            Ok(_) => Err(self.fail(ParseWhy::NotObject)),
            Err(e) if !line.ends_with(b"\n") && torn(line, &e) => Ok(false),
            Err(e) => Err(self.fail(ParseWhy::Json(e))),
        }
    }

    fn title(&mut self, title: &str, priority: u8) {
        if (priority > self.title_priority || (priority == self.title_priority && priority >= 3)) && !title.trim().is_empty() {
            let t = &mut self.session.title;
            t.clear();
            // Bound the copy even when a single word spans the entire record.
            let mut left = 200usize;
            for (i, word) in title.split_whitespace().take(24).enumerate() {
                if i > 0 {
                    if left <= 1 {
                        break;
                    }
                    t.push(' ');
                    left = left.saturating_sub(1);
                }
                for ch in word.chars().take(left) {
                    t.push(ch);
                    left = left.saturating_sub(1);
                }
                if left == 0 {
                    break;
                }
            }
            self.title_priority = priority;
        }
    }

    fn push(&mut self, ts: u64, body: Body<A>) -> Result<(), ParseError<A>> {
        match &body {
            Body::User { text, .. }
            | Body::Block { text, .. }
            | Body::ToolResult { text, .. }
            | Body::Note { text }
            | Body::Error { text }
            | Body::TurnEnd { text, .. } => {
                self.text.push_str(text);
                self.text.push('\n');
            }
            Body::ToolCall { name, input, .. } => {
                self.text.push_str(name);
                self.text.push(' ');
                if let Err(e) = blaze_json::write_into(input, &mut self.text, WriteOptions::COMPACT) {
                    return Err(self.fail(ParseWhy::Unwritable(e)));
                }
                self.text.push('\n');
            }
            Body::Session { .. } | Body::Models { .. } | Body::Choice { .. } | Body::Context(_) | Body::Plan { .. }
            | Body::Busy { .. } | Body::BlockStart { .. } | Body::Delta { .. } | Body::ToolStart { .. }
            | Body::ToolDelta { .. } | Body::ToolDetail(_) => {}
        }
        self.events.try_push(Event { ts, body }).map_err(|refused| self.events_failed(refused.why))
    }

    /// A record's time: its `timestamp` (milliseconds, or RFC 3339 text), else the file's modification time.
    fn timestamp(&self, row: &Value<A>) -> Result<u64, ParseError<A>> {
        let at = match row.get("timestamp") {
            None | Some(Value::Null) => return Ok(self.source.modified_ms),
            Some(at) => at,
        };
        if let Some(ms) = at.as_u64() {
            return Ok(ms);
        }
        let Some(text) = at.as_str() else { return Err(self.fail(ParseWhy::TimestampNotTime)) };
        let time = DateTime::parse_rfc3339(text).map_err(|e| self.fail(ParseWhy::Timestamp(e)))?;
        let millis = time.to_unix_nanos().div_euclid(1_000_000);
        u64::try_from(millis).map_err(|error| self.fail(ParseWhy::TimestampRange { millis, error }))
    }

    fn claude(&mut self, row: &Value<A>, n: usize) -> Result<(), ParseError<A>> {
        let ts = self.timestamp(row)?;
        if let Some(id) = text(row, "sessionId") {
            set(&mut self.session.chat_id, id);
        }
        if let Some(cwd) = text(row, "cwd") {
            set(&mut self.session.cwd, cwd);
        }
        let sidechain = row.get("isSidechain").is_some_and(|v| *v == true);
        if sidechain || file_stem(&self.source.path).starts_with("agent-") {
            if let Some(id) = text(row, "agentId") {
                set(&mut self.subagent, id);
            }
        }
        let ty = text(row, "type").unwrap_or("");
        match ty {
            "custom-title" => {
                if let Some(title) = text(row, "customTitle").or_else(|| text(row, "title")) {
                    self.title(title, 4);
                }
            }
            "summary" => {
                if let Some(title) = text(row, "summary") {
                    self.title(title, 3);
                }
            }
            "assistant" | "user" => {
                let message = row.get("message");
                let content = message.and_then(|m| m.get("content"));
                if let Some(model) = message.and_then(|m| text(m, "model")) {
                    set(&mut self.session.model, model);
                }
                if let Some(effort) = text(row, "perTurnEffort").or_else(|| text(row, "effort")) {
                    set(&mut self.session.effort, effort);
                }
                let id = match text(row, "uuid") {
                    Some(id) => self.s(id),
                    None => text_in(self.alloc, |o| o.str("claude-line-").int(n)),
                };
                if let Some(said) = content.and_then(Value::as_str) {
                    if ty == "user" {
                        self.title(said, 1);
                        self.push(ts, Body::User { text: self.s(said), images: OwnedVec::new_in(self.alloc) })?;
                    } else {
                        self.push(ts, Body::Block { block: id, kind: Kind::Text, text: self.s(said) })?;
                    }
                } else if let Some(blocks) = content.and_then(Value::as_list) {
                    for (i, b) in blocks.iter().enumerate() {
                        let block = text_in(self.alloc, |o| o.str(&id).byte(b'-').int(i));
                        match text(b, "type").unwrap_or("") {
                            "text" => {
                                if let Some(said) = text(b, "text") {
                                    if ty == "user" {
                                        self.title(said, 1);
                                        self.push(ts, Body::User { text: self.s(said), images: OwnedVec::new_in(self.alloc) })?;
                                    } else {
                                        self.push(ts, Body::Block { block, kind: Kind::Text, text: self.s(said) })?;
                                    }
                                }
                            }
                            "thinking" => {
                                if let Some(said) = text(b, "thinking") {
                                    self.push(ts, Body::Block { block, kind: Kind::Thinking, text: self.s(said) })?;
                                }
                            }
                            "tool_use" => {
                                let call = Body::ToolCall {
                                    block: text(b, "id").map_or(block, |id| self.s(id)),
                                    name: self.s(text(b, "name").unwrap_or("tool")),
                                    input: b.get("input").map_or(Value::Null, |v| v.copy_in(self.alloc)),
                                };
                                self.push(ts, call)?;
                            }
                            "tool_result" => {
                                let result = Body::ToolResult {
                                    block: text(b, "tool_use_id").map_or(block, |id| self.s(id)),
                                    text: content_text(b.get("content"), self.alloc),
                                    error: b.get("is_error").and_then(Value::as_bool).unwrap_or(false),
                                };
                                self.push(ts, result)?;
                            }
                            _ => {}
                        }
                    }
                }
                if let Some(stop) = message.and_then(|m| text(m, "stop_reason")).filter(|s| matches!(*s, "end_turn" | "stop_sequence")) {
                    self.end(ts, true, stop, None, String::new_in(self.alloc))?;
                }
            }
            "system" if row.get("subtype").is_some_and(|v| *v == "turn_duration") => {
                let ms = row.get("durationMs").and_then(Value::as_u64);
                self.end(ts, true, "end_turn", ms, String::new_in(self.alloc))?;
            }
            // Progress, API snapshots, filesystem snapshots and attachments are structural records, not conversation messages.
            _ => {}
        }
        Ok(())
    }

    fn codex(&mut self, row: &Value<A>, n: usize) -> Result<(), ParseError<A>> {
        let ts = self.timestamp(row)?;
        let null = Value::Null;
        let p = row.get("payload").unwrap_or(&null);
        match text(row, "type").unwrap_or("") {
            "session_meta" => {
                if let Some(id) = text(p, "id").or_else(|| text(p, "session_id")) {
                    set(&mut self.session.chat_id, id);
                }
                if let Some(cwd) = text(p, "cwd") {
                    set(&mut self.session.cwd, cwd);
                }
                if let Some(title) = text(p, "title").or_else(|| text(p, "name")) {
                    self.title(title, 4);
                }
            }
            "turn_context" => {
                if let Some(model) = text(p, "model") {
                    set(&mut self.session.model, model);
                }
                if let Some(effort) = text(p, "effort").or_else(|| text(p, "model_reasoning_effort")) {
                    set(&mut self.session.effort, effort);
                }
                if let Some(cwd) = text(p, "cwd") {
                    set(&mut self.session.cwd, cwd);
                }
            }
            "response_item" => {
                let block = match text(p, "id") {
                    Some(id) => self.s(id),
                    None => text_in(self.alloc, |o| o.str("codex-line-").int(n)),
                };
                let role = text(p, "role");
                match text(p, "type").unwrap_or("") {
                    "message" if role == Some("user") => {
                        let said = content_text(p.get("content"), self.alloc);
                        if !said.is_empty() {
                            self.title(&said, 1);
                            self.push(ts, Body::User { text: said, images: OwnedVec::new_in(self.alloc) })?;
                        }
                    }
                    "message" if role == Some("assistant") => {
                        let said = content_text(p.get("content"), self.alloc);
                        if !said.is_empty() {
                            self.push(ts, Body::Block { block, kind: Kind::Text, text: said })?;
                        }
                    }
                    "reasoning" => {
                        let said = content_text(p.get("summary"), self.alloc);
                        if !said.is_empty() {
                            self.push(ts, Body::Block { block, kind: Kind::Thinking, text: said })?;
                        }
                    }
                    "function_call" | "custom_tool_call" | "mcp_tool_call" => {
                        let input = match p.get("arguments").or_else(|| p.get("input")) {
                            // A function call's arguments are JSON text; a custom tool's input is free text, kept as
                            // that text. Both shapes are the provider's, so neither is an error.
                            Some(Value::Text(s)) => match blaze_json::read_in(s.as_bytes(), JSON, self.alloc) {
                                Ok(v) => v,
                                Err(_) => Value::Text(self.s(s)),
                            },
                            Some(v) => v.copy_in(self.alloc),
                            None => Value::Null,
                        };
                        let call = Body::ToolCall {
                            block: text(p, "call_id").map_or(block, |id| self.s(id)),
                            name: self.s(text(p, "name").unwrap_or("tool")),
                            input,
                        };
                        self.push(ts, call)?;
                    }
                    "function_call_output" | "custom_tool_call_output" | "mcp_tool_call_output" => {
                        let result = Body::ToolResult {
                            block: text(p, "call_id").map_or(block, |id| self.s(id)),
                            text: content_text(p.get("output"), self.alloc),
                            error: false,
                        };
                        self.push(ts, result)?;
                    }
                    "agent_message" => {
                        let said = content_text(p.get("content"), self.alloc);
                        if !said.is_empty() {
                            self.push(ts, Body::Note { text: said })?;
                        }
                    }
                    _ => {}
                }
            }
            "event_msg" => match text(p, "type").unwrap_or("") {
                "task_started" => self.push(ts, Body::Busy { busy: true })?,
                "task_complete" => {
                    let last = self.s(text(p, "last_agent_message").unwrap_or(""));
                    self.end(ts, true, "end_turn", p.get("duration_ms").and_then(Value::as_u64), last)?;
                    self.push(ts, Body::Busy { busy: false })?;
                }
                "turn_aborted" => {
                    self.end(ts, false, "interrupted", None, String::new_in(self.alloc))?;
                    self.push(ts, Body::Busy { busy: false })?;
                }
                "thread_name_updated" => {
                    if let Some(title) = text(p, "name").or_else(|| text(p, "title")) {
                        self.title(title, 4);
                    }
                }
                _ => {}
            },
            _ => {}
        }
        Ok(())
    }

    fn end(&mut self, ts: u64, ok: bool, stop: &str, duration_ms: Option<u64>, text: String<A>) -> Result<(), ParseError<A>> {
        let stop = self.s(stop);
        self.push(ts, Body::TurnEnd { ok, stop, duration_ms, cost_usd: None, usage: Value::Null, text })
    }

    fn harness(&mut self, bytes: &[u8]) -> Result<(), ParseError<A>> {
        self.harness_header(bytes.get(..MAGIC.len()).unwrap_or(&[]))?;
        let mut at = MAGIC.len();
        while let Some(rest) = bytes.get(at..).filter(|s| !s.is_empty()) {
            let offset = u64::try_from(at).unwrap_or(u64::MAX);
            self.at = Place::Byte(offset);
            let frame = harness_proto::frame::split(rest).map_err(|e| self.fail(ParseWhy::Frame(e)))?;
            let Some((ty, payload, used)) = frame else { break };
            self.harness_event(ty, payload, offset)?;
            at += used;
        }
        Ok(())
    }

    /// A harness log's first bytes, which must be its header.
    pub(super) fn harness_header(&mut self, first: &[u8]) -> Result<(), ParseError<A>> {
        self.at = Place::Whole;
        if first != MAGIC {
            return Err(self.fail(ParseWhy::NoHeader));
        }
        Ok(())
    }

    /// A frame's header at byte `at`: its type and payload length.
    pub(super) fn harness_head(&mut self, head: &[u8; HEAD], at: u64) -> Result<(u8, usize), ParseError<A>> {
        self.at = Place::Byte(at);
        harness_proto::frame::check(head).map_err(|e| self.fail(ParseWhy::Frame(e)))
    }

    pub(super) fn harness_event(&mut self, ty: u8, payload: &[u8], at: u64) -> Result<(), ParseError<A>> {
        self.at = Place::Byte(at);
        if ty != T_EVENT {
            return Err(self.fail(ParseWhy::NotEvent { ty }));
        }
        let event: Event<A> = harness_proto::cbor::decode(payload, self.alloc).map_err(|e| self.fail(ParseWhy::Cbor(e)))?;
        match &event.body {
            Body::Session { agent, model, session_id, effort } => {
                set(&mut self.session.agent, agent);
                set(&mut self.session.model, model);
                if let Some(id) = session_id.as_ref().filter(|id| !id.is_empty()) {
                    set(&mut self.session.chat_id, id);
                }
                set(&mut self.session.effort, effort.as_deref().unwrap_or(""));
            }
            Body::Choice { model, effort } => {
                if let Some(model) = model {
                    set(&mut self.session.model, model);
                }
                if let Some(effort) = effort {
                    set(&mut self.session.effort, effort);
                }
            }
            Body::User { text, .. } => self.title(text, 1),
            Body::Models { .. } | Body::Context(_) | Body::Plan { .. } | Body::Busy { .. } | Body::BlockStart { .. }
            | Body::Delta { .. } | Body::Block { .. } | Body::ToolStart { .. } | Body::ToolDelta { .. } | Body::ToolCall { .. }
            | Body::ToolResult { .. } | Body::ToolDetail(_) | Body::Note { .. } | Body::Error { .. } | Body::TurnEnd { .. } => {}
        }
        self.push(event.ts, event.body)
    }

    pub(super) fn finish(mut self) -> Result<Parsed<A>, ParseError<A>> {
        self.at = Place::Whole;
        let a = self.alloc;
        if self.session.chat_id.is_empty() {
            if let Some(id) = self.source.harness_id {
                self.session.chat_id = text_in(a, |o| o.byte(b's').int(id));
            } else {
                let stem = file_stem(&self.source.path);
                let id = if self.source.provider == Provider::Codex {
                    let start = stem.char_indices().rev().nth(35).map_or(0, |(i, _)| i);
                    stem.get(start..).unwrap_or(stem)
                } else {
                    stem
                };
                if id.is_empty() {
                    return Err(self.fail(ParseWhy::NoConversationId));
                }
                set(&mut self.session.chat_id, id);
            }
        }
        if !self.subagent.is_empty() {
            self.session.chat_id.push_str("/agent:");
            self.session.chat_id.push_str(&self.subagent);
        }
        let s = &self.session;
        let key = match s.harness_id {
            Some(id) => text_in(a, |o| o.str("harness:s").int(id)),
            None => text_in(a, |o| o.str(&s.agent).byte(b':').str(&s.chat_id)),
        };
        self.session.key = key;
        if self.session.title.is_empty() {
            let s = &self.session;
            let title = text_in(a, |o| o.str(&s.agent).str(" chat ").str(&s.chat_id));
            self.session.title = title;
        }
        if self.source.provider != Provider::Harness {
            let s = &self.session;
            let body = Body::Session {
                agent: String::from_str_in(&s.agent, a),
                model: String::from_str_in(&s.model, a),
                session_id: Some(String::from_str_in(&s.chat_id, a)),
                effort: (!s.effort.is_empty()).then(|| String::from_str_in(&s.effort, a)),
            };
            let ts = self.events.first().map_or(self.source.modified_ms, |e| e.ts);
            self.events.try_push_front(Event { ts, body }).map_err(|refused| self.events_failed(refused.why))?;
        }
        Ok(Parsed { session: self.session, events: self.events, text: self.text })
    }
}

/// Deepest nested content container walked (matches JSON's shipped depth limit).
const MAX_CONTENT_DEPTH: usize = 128;

/// The text of a message's content: a string; a list's items' texts, the empty ones left out, joined by newlines; a
/// map's `text` (else its `content`); nothing for anything else.
fn content_text<A: Allocator + Copy>(v: Option<&Value<A>>, alloc: A) -> String<A> {
    let mut out = String::new_in(alloc);
    if let Some(v) = v {
        content_into(v, &mut out, MAX_CONTENT_DEPTH);
    }
    out
}

fn content_into<A: Allocator>(v: &Value<A>, out: &mut String<A>, left: usize) {
    match v {
        Value::Text(s) => out.push_str(s),
        Value::List(items) if left > 0 => {
            let mut wrote = false;
            for item in items.iter() {
                let mark = out.len();
                if wrote {
                    out.push('\n');
                }
                let start = out.len();
                content_into(item, out, left - 1);
                if out.len() == start {
                    out.truncate(mark);
                } else {
                    wrote = true;
                }
            }
        }
        Value::Map(m) if left > 0 => {
            if let Some(inner) = m.get("text").or_else(|| m.get("content")) {
                content_into(inner, out, left - 1);
            }
        }
        Value::List(_) | Value::Map(_) | Value::Null | Value::Bool(_) | Value::Int(_) | Value::Float(_) | Value::Bytes(_) => {}
    }
}
