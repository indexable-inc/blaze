//! Thin zero-dependency `#![no_std]` sans-IO MCP JSON-RPC 2.0 connector (`blaze-mcp`).
//!
//! Request IDs and eval code use compact capability-owned buffers bounded by the input frame.
//! Replies and summaries use full-width strings because their output length is independent.
//!
//! Exposes **exactly two tools** over blaze's canonical typed core (zero custom tool sprawl,
//! zero schema drift):
//! 1. **`blaze_eval`**: persistent JIT-compiled Rust/bstd REPL session (`blaze-repl`) with live
//!    in-memory variables across turns and typed `blaze-api` access.
//! 2. **`blaze_rpc`**: strict typed [`blaze_api::Request`] execution (`check`, `build`, `run`,
//!    `test`, `why`) decoded directly through [`blaze_data::FromValue`].
//!
//! Framing is strictly bounded (`MAX_MESSAGE_BYTES = 4 MiB`, Rule 18). All responses are emitted
//! as single-line deterministic compact JSON with sorted keys ([`blaze_json::WriteOptions::COMPACT`]).

#![no_std]
#![feature(register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![blaze::sans_io]
#![deny(blaze::sans_io_core)]
#![deny(blaze::std_use)]
#![deny(blaze::implicit_allocator)]
#![deny(blaze::process_static)]
#![forbid(unsafe_code)]

use core::alloc::Allocator;
use core::fmt;

use blaze_api::{DiagnosticSeverity, Request, Response};
use blaze_data::{Cursor, Int, Map, ShapeError, ToValue, Value};
use blaze_json::{
    Limits as JsonLimits, WriteOptions as JsonWriteOptions, read_in, to_string_in, write_into,
};
use blaze_own::cap::{CompactString, CompactVec, String};
use blaze_own::{Alloc, DropWith, FixedString, String as DataString, Vec as DataVec};
use blaze_repl::{EvalDiagnostic, EvalResponse, ReplEdition};

#[cfg(test)]
mod tests;

/// Maximum single newline-delimited JSON-RPC frame size (4 MiB, Rule 18).
pub const MAX_MESSAGE_BYTES: usize = 4 * 1024 * 1024;

/// Supported Model Context Protocol revision.
pub const PROTOCOL_VERSION: &str = "2025-03-26";

/// Canonical MCP server name reported in `initialize`.
pub const SERVER_NAME: &str = "blaze";

/// Default server version reported in `initialize`.
pub const DEFAULT_SERVER_VERSION: &str = env!("CARGO_PKG_VERSION");

/// Standard JSON-RPC 2.0 error codes.
pub const ERR_PARSE: i64 = -32700;
pub const ERR_INVALID_REQUEST: i64 = -32600;
pub const ERR_METHOD_NOT_FOUND: i64 = -32601;
pub const ERR_INVALID_PARAMS: i64 = -32602;
pub const ERR_INTERNAL: i64 = -32603;

/// JSON-RPC 2.0 request identifier (`integer | string | null`, zero stored allocator).
#[blaze::linear]
pub enum RequestId {
    Int(Int),
    Text(CompactString),
    Null,
}

impl RequestId {
    /// Consume and free any owned string buffer in `alloc`.
    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        if let Self::Text(s) = self {
            s.free();
        }
    }
}

impl DropWith<Alloc<'_>> for RequestId {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'_>) {
        with alloc = cx { self.free() }
    }
}

impl PartialEq for RequestId {
    fn eq(&self, other: &RequestId) -> bool {
        match (self, other) {
            (Self::Int(a), RequestId::Int(b)) => a == b,
            (Self::Text(a), RequestId::Text(b)) => a.as_str() == b.as_str(),
            (Self::Null, RequestId::Null) => true,
            (Self::Int(_), Self::Text(_) | Self::Null)
            | (Self::Text(_), Self::Int(_) | Self::Null)
            | (Self::Null, Self::Int(_) | Self::Text(_)) => false,
        }
    }
}

impl Eq for RequestId {}

impl fmt::Debug for RequestId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Int(n) => f.debug_tuple("Int").field(n).finish(),
            Self::Text(s) => f.debug_tuple("Text").field(&s.as_str()).finish(),
            Self::Null => f.write_str("Null"),
        }
    }
}

impl<B: Allocator + Clone> ToValue<B> for RequestId {
    fn to_value(&self, alloc: B) -> Value<B> {
        match self {
            Self::Int(n) => Value::Int(*n),
            Self::Text(s) => Value::Text(DataString::from_str_in(s.as_str(), alloc)),
            Self::Null => Value::Null,
        }
    }
}

#[cfg(target_pointer_width = "64")]
const _: () = assert!(core::mem::size_of::<RequestId>() == 24);

/// Action returned by [`McpCore::step`] for the thin stdio driver.
#[blaze::linear]
pub enum Step<'a> {
    /// Notification handled silently; emit nothing on stdout.
    NoReply,
    /// Complete single-line JSON-RPC 2.0 reply ready to write to stdout + `\n`.
    Reply(String),
    /// Execute a `blaze_eval` REPL turn on the persistent session, then reply with
    /// [`encode_tool_result_in`].
    CallEval {
        id: RequestId,
        code: CompactString,
        reset: bool,
        edition: Option<ReplEdition>,
    },
    /// Execute a strictly validated [`blaze_api::Request`], then reply with
    /// [`encode_tool_result_in`].
    CallRpc {
        id: RequestId,
        request: Request<Alloc<'a>>,
    },
}

impl Step<'_> {
    /// Consume and free all owned buffers in `alloc`.
    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        match self {
            Self::NoReply => {}
            Self::Reply(s) => s.free(),
            Self::CallEval { id, code, .. } => {
                id.free();
                code.free();
            }
            Self::CallRpc { id, request } => {
                id.free();
                drop(request);
            }
        }
    }
}

impl DropWith<Alloc<'_>> for Step<'_> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'_>) {
        with alloc = cx { self.free() }
    }
}

impl fmt::Debug for Step<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::NoReply => f.write_str("NoReply"),
            Self::Reply(s) => f.debug_tuple("Reply").field(&s.as_str()).finish(),
            Self::CallEval { id, code, reset, edition } => f
                .debug_struct("CallEval")
                .field("id", id)
                .field("code", &code.as_str())
                .field("reset", reset)
                .field("edition", edition)
                .finish(),
            Self::CallRpc { id, request } => {
                f.debug_struct("CallRpc").field("id", id).field("request", request).finish()
            }
        }
    }
}

// Initialization and the first valid eval may arrive in either order.
const INITIALIZED: u8 = 1;
const EVAL_STARTED: u8 = 2;

/// Sans-IO MCP JSON-RPC 2.0 protocol state machine (zero stored allocator).
pub struct McpCore {
    server_version: &'static str,
    flags: u8,
}

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<McpCore>() == 24);

impl Default for McpCore {
    fn default() -> Self {
        Self::new()
    }
}

impl McpCore {
    /// Create a new MCP protocol core using the crate's version.
    pub const fn new() -> Self {
        Self::with_version(DEFAULT_SERVER_VERSION)
    }

    /// Create a new MCP protocol core reporting a custom `server_version`.
    pub const fn with_version(server_version: &'static str) -> Self {
        Self { server_version, flags: 0 }
    }

    /// Whether the client has completed MCP initialization (`initialize` or `notifications/initialized`).
    pub const fn is_initialized(&self) -> bool {
        self.flags & INITIALIZED != 0
    }

    /// Process one newline-delimited JSON-RPC 2.0 frame (optional LF or CRLF).
    pub fn step<'a>(&mut self, line: &[u8]) -> Step<'a> using alloc: Alloc<'a> {
        let frame = strip_line_ending(line);

        if frame.len() > MAX_MESSAGE_BYTES {
            let msg = blaze_own::text::format(
                alloc,
                core::format_args!(
                    "frame exceeds MAX_MESSAGE_BYTES ({} > {MAX_MESSAGE_BYTES})",
                    frame.len()
                ),
            );
            return Step::Reply(encode_error_message(None, ERR_INVALID_REQUEST, msg));
        }

        if frame.contains(&b'\n') || frame.contains(&b'\r') {
            return Step::Reply(encode_null_error_in(ERR_PARSE, "unexpected line break in frame"));
        }

        let limits = JsonLimits { most_bytes: MAX_MESSAGE_BYTES, ..JsonLimits::SHIPPED };
        let value = match read_in(frame, limits, alloc) {
            Ok(v) => v,
            Err(err) => {
                let msg = blaze_own::text::format(alloc, core::format_args!("parse error: {err}"));
                return Step::Reply(encode_error_message(None, ERR_PARSE, msg));
            }
        };

        let Value::Map(ref map) = value else {
            return Step::Reply(encode_null_error_in(
                ERR_INVALID_REQUEST,
                "invalid request: JSON-RPC envelope must be an object",
            ));
        };

        // Extract optional `id` first so subsequent request errors preserve it when valid.
        let id: Option<RequestId> = match map.get("id") {
            None => None,
            Some(Value::Int(n)) => Some(RequestId::Int(*n)),
            Some(Value::Text(s)) => {
                if s.as_str().contains('\0') {
                    return Step::Reply(encode_null_error_in(
                        ERR_INVALID_REQUEST,
                        "invalid request: `id` contains NUL",
                    ));
                }
                Some(RequestId::Text(CompactString::from_str(s.as_str())))
            }
            Some(Value::Null) => Some(RequestId::Null),
            Some(Value::Bool(_) | Value::Float(_) | Value::Bytes(_) | Value::List(_) | Value::Map(_)) => {
                return Step::Reply(encode_null_error_in(
                    ERR_INVALID_REQUEST,
                    "invalid request: `id` must be an integer, string, or null",
                ));
            }
        };

        // Reject unknown top-level envelope keys strictly.
        for (k, _) in map.iter() {
            if !matches!(k, "jsonrpc" | "id" | "method" | "params") {
                let msg = blaze_own::text::format(
                    alloc,
                    core::format_args!("invalid request: unexpected envelope field `{k}`"),
                );
                let reply = encode_error_message(id.as_ref(), ERR_INVALID_REQUEST, msg);
                id.drop_with(alloc);
                return Step::Reply(reply);
            }
        }

        // Validate `"jsonrpc": "2.0"`.
        if map.get("jsonrpc").and_then(Value::as_str) != Some("2.0") {
            let reply = encode_error_message(
                id.as_ref(),
                ERR_INVALID_REQUEST,
                DataString::from_str_in("invalid request: `jsonrpc` must be \"2.0\"", alloc),
            );
            id.drop_with(alloc);
            return Step::Reply(reply);
        }

        // Validate `"method": <string>`.
        let Some(method) = map.get("method").and_then(Value::as_str) else {
            let reply = encode_error_message(
                id.as_ref(),
                ERR_INVALID_REQUEST,
                DataString::from_str_in("invalid request: missing string `method`", alloc),
            );
            id.drop_with(alloc);
            return Step::Reply(reply);
        };

        let params = map.get("params");
        let protocol_string = |value: &Value<Alloc<'a>>| {
            value.as_str().is_some_and(|s| !s.chars().any(char::is_control))
        };
        let valid_meta = match params.and_then(Value::as_map).and_then(|p| p.get("_meta")) {
            None => true,
            Some(meta) => meta.as_map().is_some_and(|fields| match fields.get("progressToken") {
                None | Some(Value::Int(_) | Value::Float(_)) => true,
                Some(token) => protocol_string(token),
            }),
        };

        let only_meta = || match params {
            None => true,
            Some(p) => p.as_map().is_some_and(|m| m.iter().all(|(k, _)| k == "_meta")),
        };

        // Notifications have no `id` and MUST NEVER receive a reply per JSON-RPC 2.0.
        let Some(req_id) = id else {
            if method == "notifications/initialized" && only_meta() && valid_meta {
                self.flags |= INITIALIZED;
            }
            return Step::NoReply;
        };

        if method.chars().any(char::is_control) {
            let reply = encode_error_in(
                &req_id,
                ERR_INVALID_REQUEST,
                "invalid request: `method` contains a control character",
            );
            req_id.free();
            return Step::Reply(reply);
        }

        // MCP metadata belongs to the request, never to the tool's argument schema.
        if !valid_meta && matches!(method, "initialize" | "ping" | "tools/list" | "tools/call") {
            let reply = encode_error_in(
                &req_id,
                ERR_INVALID_PARAMS,
                "invalid params: `_meta` requires an object with optional number or control-free string progressToken",
            );
            req_id.free();
            return Step::Reply(reply);
        }

        match method {
            "initialize" => {
                if let Some(p) = params {
                    let valid = p.as_map().is_some_and(|fields| {
                        fields.iter().all(|(key, value)| match key {
                            "protocolVersion" => protocol_string(value),
                            "capabilities" => value.as_map().is_some(),
                            "clientInfo" => value.as_map().is_some_and(|info| {
                                info.get("name").map_or(true, protocol_string)
                                    && info.get("version").map_or(true, protocol_string)
                            }),
                            "_meta" => valid_meta,
                            _ => false,
                        })
                    });
                    if !valid {
                        let reply = encode_error_in(
                            &req_id,
                            ERR_INVALID_PARAMS,
                            "invalid params: initialize accepts only protocolVersion, capabilities, clientInfo and _meta with valid types",
                        );
                        req_id.free();
                        return Step::Reply(reply);
                    }
                }
                self.flags |= INITIALIZED;
                let res = build_initialize_result(self.server_version, alloc);
                let reply = encode_result_in(&req_id, &res);
                req_id.free();
                Step::Reply(reply)
            }
            "ping" => {
                if !only_meta() {
                    let reply = encode_error_in(
                        &req_id,
                        ERR_INVALID_PARAMS,
                        "invalid params: `ping` params must be an object containing only optional _meta",
                    );
                    req_id.free();
                    return Step::Reply(reply);
                }
                let empty = Value::Map(Map::new_in(alloc));
                let reply = encode_result_in(&req_id, &empty);
                req_id.free();
                Step::Reply(reply)
            }
            "tools/list" => {
                if let Some(p) = params {
                    if let Value::Map(pm) = p {
                        for (k, value) in pm.iter() {
                            if !matches!(k, "cursor" | "_meta") {
                                let msg = blaze_own::text::format(
                                    alloc,
                                    core::format_args!("invalid params: unexpected field `{k}` in tools/list"),
                                );
                                let reply =
                                    encode_error_message(Some(&req_id), ERR_INVALID_PARAMS, msg);
                                req_id.free();
                                return Step::Reply(reply);
                            }
                            if k == "cursor" && !protocol_string(value) {
                                let reply = encode_error_in(
                                    &req_id,
                                    ERR_INVALID_PARAMS,
                                    "invalid params: `tools/list` cursor must be a string without control characters",
                                );
                                req_id.free();
                                return Step::Reply(reply);
                            }
                        }
                    } else {
                        let reply = encode_error_in(
                            &req_id,
                            ERR_INVALID_PARAMS,
                            "invalid params: `tools/list` params must be an object",
                        );
                        req_id.free();
                        return Step::Reply(reply);
                    }
                }
                let res = build_tools_list_result(alloc);
                let reply = encode_result_in(&req_id, &res);
                req_id.free();
                Step::Reply(reply)
            }
            "tools/call" => self.handle_tools_call(req_id, params),
            other => {
                let msg = blaze_own::text::format(alloc, core::format_args!("method not found: `{other}`"));
                let reply = encode_error_message(Some(&req_id), ERR_METHOD_NOT_FOUND, msg);
                req_id.free();
                Step::Reply(reply)
            }
        }
    }

    fn handle_tools_call<'a>(
        &mut self,
        id: RequestId,
        params: Option<&Value<Alloc<'a>>>,
    ) -> Step<'a> using alloc: Alloc<'a> {
        let Some(Value::Map(pm)) = params else {
            let reply = encode_error_in(
                &id,
                ERR_INVALID_PARAMS,
                "invalid params: `tools/call` requires a params object",
            );
            id.free();
            return Step::Reply(reply);
        };

        for (k, _) in pm.iter() {
            if !matches!(k, "name" | "arguments" | "_meta") {
                let msg = blaze_own::text::format(
                    alloc,
                    core::format_args!("invalid params: unexpected field `{k}` in tools/call"),
                );
                let reply = encode_error_message(Some(&id), ERR_INVALID_PARAMS, msg);
                id.free();
                return Step::Reply(reply);
            }
        }

        let Some(tool_name) = pm.get("name").and_then(Value::as_str) else {
            let reply = encode_error_in(
                &id,
                ERR_INVALID_PARAMS,
                "invalid params: `tools/call` requires string field `name`",
            );
            id.free();
            return Step::Reply(reply);
        };

        let Some(args_val) = pm.get("arguments") else {
            let reply = encode_error_in(
                &id,
                ERR_INVALID_PARAMS,
                "invalid params: `tools/call` requires object field `arguments`",
            );
            id.free();
            return Step::Reply(reply);
        };

        match tool_name {
            "blaze_eval" => decode_eval_tool_call(id, args_val, &mut self.flags),
            "blaze_rpc" => decode_rpc_tool_call(id, args_val),
            other => {
                let msg = blaze_own::text::format(
                    alloc,
                    core::format_args!("unknown tool `{other}` (expected `blaze_eval` or `blaze_rpc`)"),
                );
                let reply = encode_error_message(Some(&id), ERR_INVALID_PARAMS, msg);
                id.free();
                Step::Reply(reply)
            }
        }
    }
}

fn decode_eval_tool_call<'a>(
    id: RequestId,
    args_val: &Value<Alloc<'a>>,
    flags: &mut u8,
) -> Step<'a> using alloc: Alloc<'a> {
    let cursor = Cursor::root(args_val, alloc);
    let parsed = cursor.fields(|f| {
        let code = f.cursor("code")?.text()?;
        let reset = match f.cursor_opt("reset")? {
            Some(c) => c.bool()?,
            None => false,
        };
        let edition = match f.cursor_opt("edition")? {
            Some(c) => Some(c.get::<ReplEdition>()?),
            None => None,
        };
        Ok::<_, ShapeError<Alloc<'a>>>((code, reset, edition))
    });

    match parsed {
        Ok((code, reset, edition)) => {
            if let Err(reason) = blaze_repl::validate_session_code(code) {
                let reply = encode_error_in(&id, ERR_INVALID_PARAMS, reason);
                id.free();
                return Step::Reply(reply);
            }
            // After the first valid eval the driver owns the edition, including :edition changes.
            let first = *flags & EVAL_STARTED == 0;
            *flags |= EVAL_STARTED;
            let edition = edition.or(first.then_some(ReplEdition::Blaze2026_11));
            Step::CallEval { id, code: CompactString::from_str(code), reset, edition }
        }
        Err(err) => {
            let msg = blaze_own::text::format(alloc, core::format_args!("invalid `blaze_eval` arguments: {err}"));
            let reply = encode_error_message(Some(&id), ERR_INVALID_PARAMS, msg);
            id.free();
            Step::Reply(reply)
        }
    }
}

fn decode_rpc_tool_call<'a>(
    id: RequestId,
    args_val: &Value<Alloc<'a>>,
) -> Step<'a> using alloc: Alloc<'a> {
    let Value::Map(args_map) = args_val else {
        let reply = encode_error_in(
            &id,
            ERR_INVALID_PARAMS,
            "invalid `blaze_rpc` arguments: expected object with `request` field",
        );
        id.free();
        return Step::Reply(reply);
    };

    for (k, _) in args_map.iter() {
        if k != "request" {
            let msg = blaze_own::text::format(
                alloc,
                core::format_args!("invalid `blaze_rpc` arguments: unexpected field `{k}` (only `request` is allowed)"),
            );
            let reply = encode_error_message(Some(&id), ERR_INVALID_PARAMS, msg);
            id.free();
            return Step::Reply(reply);
        }
    }

    let Some(req_val) = args_map.get("request") else {
        let reply = encode_error_in(
            &id,
            ERR_INVALID_PARAMS,
            "invalid `blaze_rpc` arguments: missing required field `request`",
        );
        id.free();
        return Step::Reply(reply);
    };

    match Cursor::root(req_val, alloc).get::<Request<Alloc<'a>>>() {
        Ok(request) => Step::CallRpc { id, request },
        Err(err) => {
            let msg = blaze_own::text::format(alloc, core::format_args!("invalid `blaze_rpc` request: {err}"));
            let reply = encode_error_message(Some(&id), ERR_INVALID_PARAMS, msg);
            id.free();
            Step::Reply(reply)
        }
    }
}

// ---------------------------------------------------------------------------
// Deterministic JSON-RPC 2.0 response encoders
// ---------------------------------------------------------------------------

/// Encode a generic JSON-RPC 2.0 success response (`{"id":...,"jsonrpc":"2.0","result":...}`).
pub fn encode_result_in<A: Allocator>(
    id: &RequestId,
    result: &Value<A>,
) -> String using alloc: Alloc<'_> {
    encode_result_body(id, result, None)
}

/// Encode an MCP `tools/call` result envelope containing both human-readable `content` text and
/// machine-readable `structuredContent` (e.g., `EvalResponse::to_value` or `Response::to_value`).
pub fn encode_tool_result_in<A: Allocator>(
    id: &RequestId,
    text: &str,
    structured: &Value<A>,
    is_error: bool,
) -> String using alloc: Alloc<'_> {
    encode_result_body(id, structured, Some((text, is_error)))
}

// Write borrowed values with blaze-json's iterative walker. Never recursively clone a
// caller's tree, and discard the entire partial envelope if a leaf has no JSON form.
fn encode_result_body<A: Allocator>(
    id: &RequestId,
    body: &Value<A>,
    tool: Option<(&str, bool)>,
) -> String using alloc: Alloc<'_> {
    let mut out = DataString::from_str_in(r#"{"id":"#, alloc);
    if let Err(err) = write_into(&id.to_value(alloc), &mut out, JsonWriteOptions::COMPACT) {
        let msg = blaze_own::text::format(alloc, core::format_args!("cannot encode request ID: {err}"));
        return encode_error_message(None, ERR_INTERNAL, msg);
    }
    out.push_str(r#","jsonrpc":"2.0","result":"#);
    if let Some((text, is_error)) = tool {
        out.push_str(r#"{"content":[{"text":"#);
        let message = Value::Text(DataString::from_str_in(text, alloc));
        if let Err(err) = write_into(&message, &mut out, JsonWriteOptions::COMPACT) {
            let msg = blaze_own::text::format(alloc, core::format_args!("cannot encode tool text: {err}"));
            return encode_error_message(Some(id), ERR_INTERNAL, msg);
        }
        out.push_str(r#","type":"text"}],"isError":"#);
        out.push_str(if is_error { "true" } else { "false" });
        out.push_str(r#","structuredContent":"#);
    }
    if let Err(err) = write_into(body, &mut out, JsonWriteOptions::COMPACT) {
        let msg = blaze_own::text::format(alloc, core::format_args!("cannot encode result: {err}"));
        return encode_error_message(Some(id), ERR_INTERNAL, msg);
    }
    if tool.is_some() {
        out.push('}');
    }
    out.push('}');
    String::from_str(out.as_str())
}

/// Encode a JSON-RPC 2.0 error response with `id: null` (linear-safe helper avoiding an
/// unconsumed temporary [`RequestId::Null`]).
pub fn encode_null_error_in(code: i64, message: &str) -> String using alloc: Alloc<'_> {
    encode_error_message(None, code, DataString::from_str_in(message, alloc))
}

/// Encode a JSON-RPC 2.0 error response (`{"error":{"code":...,"message":...},"id":...,"jsonrpc":"2.0"}`).
pub fn encode_error_in(
    id: &RequestId,
    code: i64,
    message: &str,
) -> String using alloc: Alloc<'_> {
    encode_error_message(Some(id), code, DataString::from_str_in(message, alloc))
}

fn encode_error_message<'a>(
    id: Option<&RequestId>,
    code: i64,
    message: DataString<Alloc<'a>>,
) -> String using alloc: Alloc<'a> {
    let mut err_obj = Map::new_in(alloc);
    err_obj.insert(DataString::from_str_in("code", alloc), Value::Int(Int::from_i64(code)));
    err_obj.insert(DataString::from_str_in("message", alloc), Value::Text(message));

    let mut env = Map::new_in(alloc);
    insert_str(&mut env, "jsonrpc", "2.0", &alloc);
    let id = id.map_or(Value::Null, |id| id.to_value(alloc));
    env.insert(DataString::from_str_in("id", alloc), id);
    env.insert(DataString::from_str_in("error", alloc), Value::Map(err_obj));

    encode_map_compact(env)
}

// ---------------------------------------------------------------------------
// Protocol payload builders (`initialize`, `tools/list`)
// ---------------------------------------------------------------------------

fn build_initialize_result<A: Allocator + Clone>(server_version: &str, alloc: A) -> Value<A> {
    let tools_cap = Map::new_in(alloc.clone());

    let mut caps = Map::new_in(alloc.clone());
    caps.insert(DataString::from_str_in("tools", alloc.clone()), Value::Map(tools_cap));

    let mut info = Map::new_in(alloc.clone());
    insert_str(&mut info, "name", SERVER_NAME, &alloc);
    insert_str(&mut info, "version", server_version, &alloc);

    let mut res = Map::new_in(alloc.clone());
    insert_str(&mut res, "protocolVersion", PROTOCOL_VERSION, &alloc);
    res.insert(DataString::from_str_in("capabilities", alloc.clone()), Value::Map(caps));
    res.insert(DataString::from_str_in("serverInfo", alloc), Value::Map(info));
    Value::Map(res)
}

fn build_tools_list_result<A: Allocator + Clone>(alloc: A) -> Value<A> {
    let mut tools = DataVec::with_capacity_in(2, alloc.clone());
    tools.push(build_blaze_eval_tool(alloc.clone()));
    tools.push(build_blaze_rpc_tool(alloc.clone()));

    let mut res = Map::new_in(alloc.clone());
    res.insert(DataString::from_str_in("tools", alloc), Value::List(tools));
    Value::Map(res)
}

fn build_blaze_eval_tool<A: Allocator + Clone>(alloc: A) -> Value<A> {
    let mut code_prop = Map::new_in(alloc.clone());
    insert_str(&mut code_prop, "type", "string", &alloc);
    insert_str(
        &mut code_prop,
        "description",
        "Typed relational pipeline over workspace `crates` (e.g. `crates.rdeps(\"blaze-flow\").where(|c| !c.is_proc_macro).build(.{ emit: Precompiled, profile: Release }).test(.{ filter: \"dst\" })`, `fixpoint`, `reachable_from`, `sccs`, `.inspect()`), Rust/bstd snippet, or REPL meta-command.",
        &alloc,
    );

    let mut reset_prop = Map::new_in(alloc.clone());
    insert_str(&mut reset_prop, "type", "boolean", &alloc);
    insert_str(
        &mut reset_prop,
        "description",
        "Reset persistent items and live variables before evaluating.",
        &alloc,
    );

    let mut ed_enum = DataVec::with_capacity_in(2, alloc.clone());
    ed_enum.push(Value::Text(DataString::from_str_in(ReplEdition::Blaze2026_11.as_str(), alloc.clone())));
    ed_enum.push(Value::Text(DataString::from_str_in(ReplEdition::Rust2024.as_str(), alloc.clone())));
    let mut edition_prop = Map::new_in(alloc.clone());
    insert_str(&mut edition_prop, "type", "string", &alloc);
    edition_prop.insert(DataString::from_str_in("enum", alloc.clone()), Value::List(ed_enum));
    insert_str(
        &mut edition_prop,
        "description",
        "New sessions default to blaze-2026.11. Omit to keep the current edition or select 2024 for standard Rust.",
        &alloc,
    );

    let mut props = Map::new_in(alloc.clone());
    props.insert(DataString::from_str_in("code", alloc.clone()), Value::Map(code_prop));
    props.insert(DataString::from_str_in("reset", alloc.clone()), Value::Map(reset_prop));
    props.insert(DataString::from_str_in("edition", alloc.clone()), Value::Map(edition_prop));

    let mut req = DataVec::with_capacity_in(1, alloc.clone());
    req.push(Value::Text(DataString::from_str_in("code", alloc.clone())));

    let mut schema = Map::new_in(alloc.clone());
    insert_str(&mut schema, "type", "object", &alloc);
    schema.insert(DataString::from_str_in("required", alloc.clone()), Value::List(req));
    schema.insert(DataString::from_str_in("additionalProperties", alloc.clone()), Value::Bool(false));
    schema.insert(DataString::from_str_in("properties", alloc.clone()), Value::Map(props));

    let mut tool = Map::new_in(alloc.clone());
    insert_str(&mut tool, "name", "blaze_eval", &alloc);
    insert_str(
        &mut tool,
        "description",
        "Evaluate persistent Rust/bstd snippets or workspace `crates` pipelines (`rdeps`, `deps`, `changed`, `fixpoint`, `reachable_from`, `sccs`, `inspect`) with `BuildSpec` actions. The default blaze-2026.11 edition supports pipes (`x |> f(_, 2)`) and postfix matching (`x.match { Some(v) => v, None => 0 }`). Returns `blaze-tab` tables or typed values and diagnostics.",
        &alloc,
    );
    tool.insert(DataString::from_str_in("inputSchema", alloc), Value::Map(schema));
    Value::Map(tool)
}

fn build_blaze_rpc_tool<A: Allocator + Clone>(alloc: A) -> Value<A> {
    let mut req_prop = Map::new_in(alloc.clone());
    insert_str(&mut req_prop, "type", "object", &alloc);
    insert_str(
        &mut req_prop,
        "description",
        "Canonical blaze_api::Request JSON object (cmd: check|build|run|test|why), validated with the canonical Request decoder.",
        &alloc,
    );

    let mut props = Map::new_in(alloc.clone());
    props.insert(DataString::from_str_in("request", alloc.clone()), Value::Map(req_prop));

    let mut req = DataVec::with_capacity_in(1, alloc.clone());
    req.push(Value::Text(DataString::from_str_in("request", alloc.clone())));

    let mut schema = Map::new_in(alloc.clone());
    insert_str(&mut schema, "type", "object", &alloc);
    schema.insert(DataString::from_str_in("required", alloc.clone()), Value::List(req));
    schema.insert(DataString::from_str_in("additionalProperties", alloc.clone()), Value::Bool(false));
    schema.insert(DataString::from_str_in("properties", alloc.clone()), Value::Map(props));

    let mut tool = Map::new_in(alloc.clone());
    insert_str(&mut tool, "name", "blaze_rpc", &alloc);
    insert_str(
        &mut tool,
        "description",
        "Execute a single canonical typed blaze-api Request (check, build, run, test, why) and return a structured blaze-api Response. Prefer `blaze_eval` for multi-step relational pipelines and persistent sessions.",
        &alloc,
    );
    tool.insert(DataString::from_str_in("inputSchema", alloc), Value::Map(schema));
    Value::Map(tool)
}

// ---------------------------------------------------------------------------
// Internal helpers
// ---------------------------------------------------------------------------

fn strip_line_ending(bytes: &[u8]) -> &[u8] {
    // A capped reader can return a truncated prefix ending in CR. Only LF proves a terminator.
    if let Some(rest) = bytes.strip_suffix(b"\n") {
        return rest.strip_suffix(b"\r").unwrap_or(rest);
    }
    bytes
}

fn insert_str<A: Allocator + Clone>(map: &mut Map<A>, key: &str, value: &str, alloc: &A) {
    map.insert(
        DataString::from_str_in(key, alloc.clone()),
        Value::Text(DataString::from_str_in(value, alloc.clone())),
    );
}

fn encode_map_compact(map: Map<Alloc<'_>>) -> String using alloc: Alloc<'_> {
    let val = Value::Map(map);
    match to_string_in(&val, JsonWriteOptions::COMPACT, alloc) {
        Ok(text) => String::from_str(text.as_str()),
        // The error envelope itself failed to encode. Do not re-enter the writer.
        Err(error) => {
            let reason = match error.what {
                blaze_json::Unwritable::Bytes => "raw bytes",
                blaze_json::Unwritable::NonFinite(_) => "non-finite float",
            };
            let mut reply = String::from_str(r#"{"error":{"code":-32603,"message":"cannot encode error response: "#);
            reply.push_str(reason);
            reply.push_str(r#""},"id":null,"jsonrpc":"2.0"}"#);
            reply
        }
    }
}

// ---------------------------------------------------------------------------
// Sans-IO helpers shared with the thin stdio driver (`src/bin/blaze-mcp.rs`)
// ---------------------------------------------------------------------------

/// Resolve the `HOME` directory passed to spawned `blaze` subprocesses from a `BLAZE_HOME` value.
///
/// `blaze` locates its store at `$HOME/.blaze`, so if `BLAZE_HOME` ends with `/.blaze` (or
/// `/.blaze/`), this returns its parent directory; otherwise it returns `blaze_home` trimmed of
/// trailing slashes so `<blaze_home>/.blaze` becomes the isolated store root.
pub fn resolve_blaze_home_dir(blaze_home: &str) -> &str {
    let trimmed = blaze_home.trim_end_matches('/');
    if let Some(parent) = trimmed.strip_suffix("/.blaze") {
        if !parent.is_empty() {
            return parent;
        }
    }
    trimmed
}

/// Parse compiler/runtime diagnostic lines emitted by `blaze` (e.g. `src/cell_1.rs:10:5: error[E0308]: ...`
/// or `error: ...`) into [`EvalDiagnostic`] records. Keep complete lines from at most
/// [`MAX_MESSAGE_BYTES`] of output and report truncation as a final warning.
pub fn parse_blaze_diagnostics(text: &str) -> CompactVec<EvalDiagnostic> using alloc: Alloc<'_> {
    // Match blaze-repl's MAX_SESSION_DIAGNOSTICS, including the truncation warning.
    const MAX_DIAGNOSTICS: usize = 16_384;
    let mut out = CompactVec::new();
    let mut truncated = text.len() > MAX_MESSAGE_BYTES;
    let complete = if truncated {
        // ASCII LF always starts a UTF-8 character, even if the byte limit splits one.
        text.as_bytes()
            .get(..MAX_MESSAGE_BYTES)
            .and_then(|bytes| bytes.iter().rposition(|&byte| byte == b'\n'))
            .and_then(|end| text.get(..end))
            .unwrap_or_default()
    } else {
        text
    };
    for raw_line in complete.lines() {
        let line = raw_line.trim();
        if line.is_empty() {
            continue;
        }
        if let Some(diag) = parse_single_diag_line(line) {
            if out.len() == MAX_DIAGNOSTICS {
                diag.free();
                truncated = true;
                break;
            }
            out.push(diag);
        }
    }
    if truncated {
        if out.len() == MAX_DIAGNOSTICS {
            out.pop().drop_with(alloc);
        }
        out.push(EvalDiagnostic {
            severity: DiagnosticSeverity::Warning,
            code: None,
            message: CompactString::from_str("diagnostic output truncated at byte or record limit"),
            file: None,
            line: None,
            column: None,
        });
    }
    out
}

fn parse_single_diag_line(line: &str) -> Option<EvalDiagnostic> using alloc: Alloc<'_> {
    // Form 0: Blaze native format `<id>  <severity>[<code>]  <file>:<line>:<col>  <message>`
    // (or `<id>  <severity>[<code>]  <message>` when no source span is attached).
    if let Some(diag) = parse_blaze_native_diag_line(line) {
        return Some(diag);
    }
    // A bare diagnostic may quote a location after a space. With no space,
    // the severity word itself may be part of a filename.
    let bare = parse_severity_prefix(line);
    let spaced = bare.is_some()
        && line.split_once(':').is_some_and(|(_, rest)| rest.starts_with(char::is_whitespace));
    if !spaced {
        for (end, _) in line.match_indices(':').skip(2) {
            if let Some((file, row, column)) = parse_file_line_col_token(line.get(..end)?) {
                let rest = line.get(end..)?.strip_prefix(':')?.trim_start();
                if let Some((severity, code, msg)) = parse_severity_prefix(rest) {
                    return Some(EvalDiagnostic {
                        severity,
                        code: code.map(|c| CompactString::from_str(c)),
                        message: CompactString::from_str(msg),
                        file: Some(CompactString::from_str(file)),
                        line: Some(row),
                        column: Some(column),
                    });
                }
            }
        }
    }
    if let Some((severity, code, msg)) = bare {
        return Some(EvalDiagnostic {
            severity,
            code: code.map(|c| CompactString::from_str(c)),
            message: CompactString::from_str(msg),
            file: None,
            line: None,
            column: None,
        });
    }
    None
}

fn parse_blaze_native_diag_line(line: &str) -> Option<EvalDiagnostic> using alloc: Alloc<'_> {
    // Blaze emits: `<short-id>  <severity>[<kind>]  <file>:<line>:<col>  <message>`
    let (id_tok, after_id) = line.split_once("  ")?;
    if id_tok.is_empty() || id_tok.contains(' ') || id_tok.contains(':') {
        return None;
    }
    let after_id = after_id.trim_start();
    let (sev_tok, after_sev) = after_id.split_once("  ")?;
    let (severity, code) = parse_severity_token(sev_tok)?;
    let rest = after_sev.trim_start();
    // Coordinates cannot contain spaces. Check each field once, keeping the
    // full path prefix even when earlier double spaces were part of the name.
    let mut start = 0;
    for (end, _) in rest.match_indices("  ") {
        let field = rest.get(start..end)?;
        start = end.strict_add(2);
        if field.matches(':').count() < 2 {
            continue;
        }
        if let Some((file, line_no, col_no)) = parse_file_line_col_token(rest.get(..end)?) {
            let msg = rest.get(start..)?;
            return Some(EvalDiagnostic {
                severity,
                code: code.map(|c| CompactString::from_str(c)),
                message: CompactString::from_str(msg.trim()),
                file: Some(CompactString::from_str(file)),
                line: Some(line_no),
                column: Some(col_no),
            });
        }
    }
    if rest.is_empty() {
        return None;
    }
    Some(EvalDiagnostic {
        severity,
        code: code.map(|c| CompactString::from_str(c)),
        message: CompactString::from_str(rest),
        file: None,
        line: None,
        column: None,
    })
}

fn parse_severity_token(tok: &str) -> Option<(DiagnosticSeverity, Option<&str>)> {
    let (severity, after) = if let Some(r) = tok.strip_prefix("error") {
        (DiagnosticSeverity::Error, r)
    } else if let Some(r) = tok.strip_prefix("warning") {
        (DiagnosticSeverity::Warning, r)
    } else if let Some(r) = tok.strip_prefix("note") {
        (DiagnosticSeverity::Note, r)
    } else if let Some(r) = tok.strip_prefix("help") {
        (DiagnosticSeverity::Help, r)
    } else {
        return None;
    };
    if after.is_empty() {
        return Some((severity, None));
    }
    let code = after.strip_prefix('[')?.strip_suffix(']')?;
    Some((severity, (!code.is_empty()).then_some(code)))
}

fn parse_file_line_col_token(tok: &str) -> Option<(&str, u32, u32)> {
    // Split from the coordinates so a Windows drive or a space stays in the path.
    let mut parts = tok.rsplitn(3, ':');
    let col_str = parts.next()?;
    let line_str = parts.next()?;
    let file = parts.next()?;
    if file.is_empty() {
        return None;
    }
    let Ok(row) = line_str.parse::<u32>() else { return None };
    let Ok(col) = col_str.parse::<u32>() else { return None };
    Some((file, row, col))
}

fn parse_severity_prefix(s: &str) -> Option<(DiagnosticSeverity, Option<&str>, &str)> {
    let (severity, after_sev) = if let Some(r) = s.strip_prefix("error") {
        (DiagnosticSeverity::Error, r)
    } else if let Some(r) = s.strip_prefix("warning") {
        (DiagnosticSeverity::Warning, r)
    } else if let Some(r) = s.strip_prefix("note") {
        (DiagnosticSeverity::Note, r)
    } else if let Some(r) = s.strip_prefix("help") {
        (DiagnosticSeverity::Help, r)
    } else {
        return None;
    };

    if let Some(after_bracket) = after_sev.strip_prefix('[') {
        let (code, after_code) = after_bracket.split_once(']')?;
        let rest = after_code.strip_prefix(':')?.trim();
        return Some((severity, (!code.is_empty()).then_some(code), rest));
    }
    if let Some(rest) = after_sev.strip_prefix(':') {
        return Some((severity, None, rest.trim()));
    }
    None
}

fn append_diagnostic(
    out: &mut String,
    severity: DiagnosticSeverity,
    code: Option<&str>,
    message: &str,
) using alloc: Alloc<'_> {
    if !out.is_empty() && !out.as_str().ends_with('\n') {
        out.push('\n');
    }
    out.push_str(severity.as_str());
    if let Some(code) = code {
        out.push('[');
        out.push_str(code);
        out.push(']');
    }
    out.push_str(": ");
    out.push_str(message);
}

/// Format concise human-readable MCP `content[0].text` for an [`EvalResponse`].
pub fn format_eval_summary_in(resp: &EvalResponse) -> String using alloc: Alloc<'_> {
    let mut out = String::new();
    if !resp.stdout.is_empty() {
        out.push_str(resp.stdout.as_str());
        if !out.as_str().ends_with('\n') {
            out.push('\n');
        }
    }
    if !resp.ok {
        let mut reported = "".lines();
        if !resp.diagnostics.iter().any(|d| d.severity == DiagnosticSeverity::Error) {
            let reason = resp.stderr.as_str().trim();
            out.push_str(if reason.is_empty() { "evaluation failed" } else { reason });
            // The driver also parses stderr into diagnostics in source order.
            // Walk the lines once, even for a frame full of warnings.
            reported = reason.lines();
        }
        for d in resp.diagnostics.iter() {
            let code = d.code.as_ref().map(|s| s.as_str());
            let message = d.message.as_str();
            let already_shown = reported.any(|line| {
                let Some(parsed) = parse_single_diag_line(line.trim()) else {
                    return false;
                };
                let same = &parsed == d;
                parsed.free();
                same
            });
            if !already_shown {
                append_diagnostic(&mut out, d.severity, code, message);
            }
        }
    } else if let Some(val) = &resp.value {
        out.push_str(val.as_str());
    } else if out.is_empty() {
        out.push_str("()");
    }
    out
}

/// Format concise human-readable MCP `content[0].text` for a [`blaze_api::Response`].
pub fn format_rpc_summary_in<A: Allocator>(resp: &Response<A>) -> String using alloc: Alloc<'_> {
    let mut out = String::new();
    let diagnostics = match resp {
        Response::Ok { exit_code, diagnostics, artifact, stdout, stderr, tab, .. } => {
            // A completed RPC can still be a failed tool invocation. Match the
            // driver's isError decision even when the child also printed stdout.
            if *exit_code != 0 {
                let mut status = FixedString::<{ "failed (exit_code=-2147483648)".len() }>::new();
                blaze_own::text::format_into(&mut status, core::format_args!("failed (exit_code={exit_code})"));
                out.push_str(status.as_str());
                if !diagnostics.iter().any(|d| d.severity == DiagnosticSeverity::Error) {
                    for field in [stderr, tab, stdout] {
                        if let Some(text) = field {
                            if !text.is_empty() {
                                out.push('\n');
                                out.push_str(text.as_str());
                            }
                        }
                    }
                }
            } else if let Some(t) = tab {
                out.push_str(t.as_str());
            } else if let Some(s) = stdout {
                out.push_str(s.as_str());
            } else if let Some(art) = artifact {
                out.push_str("built artifact: ");
                out.push_str(art.as_str());
            } else if diagnostics.is_empty() {
                if let Some(e) = stderr {
                    out.push_str(e.as_str().trim());
                } else {
                    out.push_str("ok (exit_code=0)");
                }
            }
            if *exit_code == 0 && !out.is_empty() {
                return out;
            }
            diagnostics
        }
        Response::Err { error, diagnostics } => {
            out.push_str(error.code.as_str());
            out.push_str(": ");
            out.push_str(error.message.as_str());
            diagnostics
        }
    };
    for d in diagnostics.iter() {
        append_diagnostic(
            &mut out, d.severity, d.code.as_ref().map(|s| s.as_str()), d.message.as_str(),
        );
    }
    out
}
