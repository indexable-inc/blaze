//! Thin zero-dependency `#![no_std]` sans-IO MCP JSON-RPC 2.0 connector (`blaze-mcp`).
//!
//! Uses Blaze's hardware-floor branded unmanaged containers (`UnmanagedString<'id>`,
//! `BrandedAlloc<'id, A>`, `DropWith`) with **zero stored allocators** on all MCP-owned types
//! (`RequestId`, `McpCore`, `Step::Reply`, `Step::CallEval`).
//!
//! Exposes **exactly two tools** over blaze's canonical typed core (zero custom tool sprawl,
//! zero schema drift):
//! 1. **`blaze_eval`**: persistent JIT-compiled Rust/bstd REPL session (`blaze-repl`) with live
//!    in-memory variables across turns and typed `blaze-api` access.
//! 2. **`blaze_rpc`**: strict typed [`blaze_api::Request`] execution (`check`, `build`, `run`,
//!    `test`, `why`) decoded directly through [`blaze_api::decode_request_json`].
//!
//! Framing is strictly bounded (`MAX_MESSAGE_BYTES = 4 MiB`, Rule 18). All responses are emitted
//! as single-line deterministic compact JSON with sorted keys ([`WriteOptions::COMPACT`]).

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
use core::mem;

use blaze_api::{DiagnosticSeverity, Request, Response, decode_request_json};
use blaze_data::{Cursor, Int, Map, ShapeError, ToValue, Value};
use blaze_json::{
    Limits as JsonLimits, WriteOptions as JsonWriteOptions, read_in, to_string_in,
};
use blaze_own::{
    BrandedAlloc, DropWith, String, UnmanagedString, UnmanagedVec, Vec, format_in,
};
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
pub enum RequestId<'id> {
    Int(Int),
    Text(UnmanagedString<'id>),
    Null,
}

impl<'id> RequestId<'id> {
    /// Clone this identifier into `alloc`.
    pub fn clone_in<A: Allocator>(&self, alloc: &BrandedAlloc<'id, A>) -> Self {
        match self {
            Self::Int(n) => Self::Int(*n),
            Self::Text(s) => Self::Text(s.clone_in(alloc)),
            Self::Null => Self::Null,
        }
    }

    /// Consume and free any owned string buffer in `alloc`.
    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        if let Self::Text(s) = self {
            s.free(alloc);
        }
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for RequestId<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

impl PartialEq<RequestId<'_>> for RequestId<'_> {
    fn eq(&self, other: &RequestId<'_>) -> bool {
        match (self, other) {
            (Self::Int(a), RequestId::Int(b)) => a == b,
            (Self::Text(a), RequestId::Text(b)) => a.as_str() == b.as_str(),
            (Self::Null, RequestId::Null) => true,
            _ => false,
        }
    }
}

impl Eq for RequestId<'_> {}

impl fmt::Debug for RequestId<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Int(n) => f.debug_tuple("Int").field(n).finish(),
            Self::Text(s) => f.debug_tuple("Text").field(&s.as_str()).finish(),
            Self::Null => f.write_str("Null"),
        }
    }
}

impl<B: Allocator + Clone> ToValue<B> for RequestId<'_> {
    fn to_value(&self, alloc: B) -> Value<B> {
        match self {
            Self::Int(n) => Value::Int(*n),
            Self::Text(s) => Value::Text(String::from_str_in(s.as_str(), alloc)),
            Self::Null => Value::Null,
        }
    }
}

#[cfg(target_pointer_width = "64")]
const _: () = {
    assert!(mem::size_of::<RequestId<'_>>() == 24);
};

/// Action returned by [`McpCore::step`] for the thin stdio driver.
#[blaze::linear]
pub enum Step<'id, A: Allocator> {
    /// Notification handled silently; emit nothing on stdout.
    NoReply,
    /// Complete single-line JSON-RPC 2.0 reply ready to write to stdout + `\n`.
    Reply(UnmanagedString<'id>),
    /// Execute a `blaze_eval` REPL turn on the persistent session, then reply with
    /// [`encode_tool_result_in`].
    CallEval {
        id: RequestId<'id>,
        code: UnmanagedString<'id>,
        reset: bool,
        edition: Option<ReplEdition>,
    },
    /// Execute a strictly validated [`blaze_api::Request`], then reply with
    /// [`encode_tool_result_in`].
    CallRpc {
        id: RequestId<'id>,
        request: Request<A>,
    },
}

impl<'id, A: Allocator> Step<'id, A> {
    /// Consume and free all branded unmanaged buffers in `alloc`.
    #[blaze::consumes]
    pub fn free(self, alloc: &BrandedAlloc<'id, A>) {
        match self {
            Self::NoReply => {}
            Self::Reply(s) => s.free(alloc),
            Self::CallEval { id, code, .. } => {
                id.free(alloc);
                code.free(alloc);
            }
            Self::CallRpc { id, request } => {
                id.free(alloc);
                drop(request);
            }
        }
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for Step<'id, A> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

impl<A: Allocator> fmt::Debug for Step<'_, A> {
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

/// Sans-IO MCP JSON-RPC 2.0 protocol state machine (zero stored allocator).
pub struct McpCore {
    server_version: &'static str,
    initialized: bool,
}

impl Default for McpCore {
    fn default() -> Self {
        Self::new()
    }
}

impl McpCore {
    /// Create a new MCP protocol core using the crate's version.
    pub const fn new() -> Self {
        Self { server_version: DEFAULT_SERVER_VERSION, initialized: false }
    }

    /// Create a new MCP protocol core reporting a custom `server_version`.
    pub const fn with_version(server_version: &'static str) -> Self {
        Self { server_version, initialized: false }
    }

    /// Whether the client has completed MCP initialization (`initialize` or `notifications/initialized`).
    pub const fn is_initialized(&self) -> bool {
        self.initialized
    }

    /// Process one newline-delimited JSON-RPC 2.0 frame (trailing `\r`/`\n` stripped).
    pub fn step<'id, A: Allocator + Clone>(
        &mut self,
        line: &[u8],
        alloc: &BrandedAlloc<'id, A>,
    ) -> Step<'id, A> {
        let raw_alloc = alloc.alloc().clone();
        let frame = strip_line_ending(line);

        if frame.len() > MAX_MESSAGE_BYTES {
            let msg = format_in!(
                raw_alloc,
                "frame exceeds MAX_MESSAGE_BYTES ({} > {MAX_MESSAGE_BYTES})",
                frame.len()
            );
            return Step::Reply(encode_null_error_in(ERR_INVALID_REQUEST, msg.as_str(), alloc));
        }

        let limits = JsonLimits { most_bytes: MAX_MESSAGE_BYTES, ..JsonLimits::SHIPPED };
        let value = match read_in(frame, limits, raw_alloc.clone()) {
            Ok(v) => v,
            Err(err) => {
                let msg = format_in!(raw_alloc, "parse error: {err}");
                return Step::Reply(encode_null_error_in(ERR_PARSE, msg.as_str(), alloc));
            }
        };

        let Value::Map(ref map) = value else {
            return Step::Reply(encode_null_error_in(
                ERR_INVALID_REQUEST,
                "invalid request: JSON-RPC envelope must be an object",
                alloc,
            ));
        };

        // Extract optional `id` first so subsequent request errors preserve it when valid.
        let id: Option<RequestId<'id>> = match map.get("id") {
            None => None,
            Some(Value::Int(n)) => Some(RequestId::Int(*n)),
            Some(Value::Text(s)) => Some(RequestId::Text(UnmanagedString::from_str_in(alloc, s.as_str()))),
            Some(Value::Null) => Some(RequestId::Null),
            Some(_) => {
                return Step::Reply(encode_null_error_in(
                    ERR_INVALID_REQUEST,
                    "invalid request: `id` must be an integer, string, or null",
                    alloc,
                ));
            }
        };

        // Reject unknown top-level envelope keys strictly.
        for (k, _) in map.iter() {
            if !matches!(k, "jsonrpc" | "id" | "method" | "params") {
                let msg = format_in!(
                    raw_alloc,
                    "invalid request: unexpected envelope field `{k}`"
                );
                let reply = match &id {
                    Some(req_id) => encode_error_in(req_id, ERR_INVALID_REQUEST, msg.as_str(), alloc),
                    None => encode_null_error_in(ERR_INVALID_REQUEST, msg.as_str(), alloc),
                };
                id.drop_with(alloc);
                return Step::Reply(reply);
            }
        }

        // Validate `"jsonrpc": "2.0"`.
        match map.get("jsonrpc") {
            Some(Value::Text(v)) if v.as_str() == "2.0" => {}
            _ => {
                let reply = match &id {
                    Some(req_id) => encode_error_in(
                        req_id,
                        ERR_INVALID_REQUEST,
                        "invalid request: `jsonrpc` must be \"2.0\"",
                        alloc,
                    ),
                    None => encode_null_error_in(
                        ERR_INVALID_REQUEST,
                        "invalid request: `jsonrpc` must be \"2.0\"",
                        alloc,
                    ),
                };
                id.drop_with(alloc);
                return Step::Reply(reply);
            }
        }

        // Validate `"method": <string>`.
        let method = match map.get("method") {
            Some(Value::Text(m)) => m.as_str(),
            _ => {
                let reply = match &id {
                    Some(req_id) => encode_error_in(
                        req_id,
                        ERR_INVALID_REQUEST,
                        "invalid request: missing string `method`",
                        alloc,
                    ),
                    None => encode_null_error_in(
                        ERR_INVALID_REQUEST,
                        "invalid request: missing string `method`",
                        alloc,
                    ),
                };
                id.drop_with(alloc);
                return Step::Reply(reply);
            }
        };

        let params = map.get("params");

        // Notifications have no `id` and MUST NEVER receive a reply per JSON-RPC 2.0.
        let Some(req_id) = id else {
            if method == "notifications/initialized" || method == "initialize" {
                self.initialized = true;
            }
            return Step::NoReply;
        };

        match method {
            "initialize" => {
                if let Some(p) = params {
                    if !matches!(p, Value::Map(_)) {
                        let reply = encode_error_in(
                            &req_id,
                            ERR_INVALID_PARAMS,
                            "invalid params: `initialize` params must be an object",
                            alloc,
                        );
                        req_id.free(alloc);
                        return Step::Reply(reply);
                    }
                }
                self.initialized = true;
                let res = build_initialize_result(self.server_version, raw_alloc);
                let reply = encode_result_in(&req_id, &res, alloc);
                req_id.free(alloc);
                Step::Reply(reply)
            }
            "notifications/initialized" => {
                self.initialized = true;
                req_id.free(alloc);
                Step::NoReply
            }
            "ping" => {
                if let Some(p) = params {
                    if !matches!(p, Value::Map(_)) {
                        let reply = encode_error_in(
                            &req_id,
                            ERR_INVALID_PARAMS,
                            "invalid params: `ping` params must be an object",
                            alloc,
                        );
                        req_id.free(alloc);
                        return Step::Reply(reply);
                    }
                }
                let empty = Value::Map(Map::new_in(raw_alloc));
                let reply = encode_result_in(&req_id, &empty, alloc);
                req_id.free(alloc);
                Step::Reply(reply)
            }
            "tools/list" => {
                if let Some(p) = params {
                    if let Value::Map(pm) = p {
                        for (k, _) in pm.iter() {
                            if k != "cursor" {
                                let msg = format_in!(
                                    raw_alloc,
                                    "invalid params: unexpected field `{k}` in tools/list"
                                );
                                let reply =
                                    encode_error_in(&req_id, ERR_INVALID_PARAMS, msg.as_str(), alloc);
                                req_id.free(alloc);
                                return Step::Reply(reply);
                            }
                        }
                    } else {
                        let reply = encode_error_in(
                            &req_id,
                            ERR_INVALID_PARAMS,
                            "invalid params: `tools/list` params must be an object",
                            alloc,
                        );
                        req_id.free(alloc);
                        return Step::Reply(reply);
                    }
                }
                let res = build_tools_list_result(raw_alloc);
                let reply = encode_result_in(&req_id, &res, alloc);
                req_id.free(alloc);
                Step::Reply(reply)
            }
            "tools/call" => self.handle_tools_call(req_id, params, alloc),
            other => {
                let msg = format_in!(raw_alloc, "method not found: `{other}`");
                let reply = encode_error_in(&req_id, ERR_METHOD_NOT_FOUND, msg.as_str(), alloc);
                req_id.free(alloc);
                Step::Reply(reply)
            }
        }
    }

    fn handle_tools_call<'id, A: Allocator + Clone>(
        &self,
        id: RequestId<'id>,
        params: Option<&Value<A>>,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Step<'id, A> {
        let raw_alloc = alloc.alloc().clone();
        let Some(Value::Map(pm)) = params else {
            let reply = encode_error_in(
                &id,
                ERR_INVALID_PARAMS,
                "invalid params: `tools/call` requires a params object",
                alloc,
            );
            id.free(alloc);
            return Step::Reply(reply);
        };

        for (k, _) in pm.iter() {
            if !matches!(k, "name" | "arguments") {
                let msg = format_in!(
                    raw_alloc,
                    "invalid params: unexpected field `{k}` in tools/call"
                );
                let reply = encode_error_in(&id, ERR_INVALID_PARAMS, msg.as_str(), alloc);
                id.free(alloc);
                return Step::Reply(reply);
            }
        }

        let tool_name = match pm.get("name") {
            Some(Value::Text(s)) => s.as_str(),
            _ => {
                let reply = encode_error_in(
                    &id,
                    ERR_INVALID_PARAMS,
                    "invalid params: `tools/call` requires string field `name`",
                    alloc,
                );
                id.free(alloc);
                return Step::Reply(reply);
            }
        };

        let Some(args_val) = pm.get("arguments") else {
            let reply = encode_error_in(
                &id,
                ERR_INVALID_PARAMS,
                "invalid params: `tools/call` requires object field `arguments`",
                alloc,
            );
            id.free(alloc);
            return Step::Reply(reply);
        };

        match tool_name {
            "blaze_eval" => decode_eval_tool_call(id, args_val, alloc),
            "blaze_rpc" => decode_rpc_tool_call(id, args_val, alloc),
            other => {
                let msg = format_in!(
                    raw_alloc,
                    "unknown tool `{other}` (expected `blaze_eval` or `blaze_rpc`)"
                );
                let reply = encode_error_in(&id, ERR_INVALID_PARAMS, msg.as_str(), alloc);
                id.free(alloc);
                Step::Reply(reply)
            }
        }
    }
}

fn decode_eval_tool_call<'id, A: Allocator + Clone>(
    id: RequestId<'id>,
    args_val: &Value<A>,
    alloc: &BrandedAlloc<'id, A>,
) -> Step<'id, A> {
    let raw_alloc = alloc.alloc().clone();
    let cursor = Cursor::root(args_val, raw_alloc.clone());
    let parsed: Result<(String<A>, bool, Option<ReplEdition>), _> = cursor.fields(|f| {
        let code: String<A> = f.take("code")?;
        let reset = match f.cursor_opt("reset")? {
            Some(c) => c.bool()?,
            None => false,
        };
        let edition = match f.cursor_opt("edition")? {
            Some(c) => Some(c.get::<ReplEdition>()?),
            None => None,
        };
        Ok::<_, ShapeError<A>>((code, reset, edition))
    });

    match parsed {
        Ok((code, reset, edition)) => Step::CallEval {
            id,
            code: UnmanagedString::from_str_in(alloc, code.as_str()),
            reset,
            edition,
        },
        Err(err) => {
            let msg = format_in!(raw_alloc, "invalid `blaze_eval` arguments: {err}");
            let reply = encode_error_in(&id, ERR_INVALID_PARAMS, msg.as_str(), alloc);
            id.free(alloc);
            Step::Reply(reply)
        }
    }
}

fn decode_rpc_tool_call<'id, A: Allocator + Clone>(
    id: RequestId<'id>,
    args_val: &Value<A>,
    alloc: &BrandedAlloc<'id, A>,
) -> Step<'id, A> {
    let raw_alloc = alloc.alloc().clone();
    let Value::Map(args_map) = args_val else {
        let reply = encode_error_in(
            &id,
            ERR_INVALID_PARAMS,
            "invalid `blaze_rpc` arguments: expected object with `request` field",
            alloc,
        );
        id.free(alloc);
        return Step::Reply(reply);
    };

    for (k, _) in args_map.iter() {
        if k != "request" {
            let msg = format_in!(
                raw_alloc,
                "invalid `blaze_rpc` arguments: unexpected field `{k}` (only `request` is allowed)"
            );
            let reply = encode_error_in(&id, ERR_INVALID_PARAMS, msg.as_str(), alloc);
            id.free(alloc);
            return Step::Reply(reply);
        }
    }

    let Some(req_val) = args_map.get("request") else {
        let reply = encode_error_in(
            &id,
            ERR_INVALID_PARAMS,
            "invalid `blaze_rpc` arguments: missing required field `request`",
            alloc,
        );
        id.free(alloc);
        return Step::Reply(reply);
    };

    let req_json = match to_string_in(req_val, JsonWriteOptions::COMPACT, raw_alloc.clone()) {
        Ok(s) => s,
        Err(err) => {
            let msg = format_in!(raw_alloc, "invalid `blaze_rpc` request value: {err}");
            let reply = encode_error_in(&id, ERR_INVALID_PARAMS, msg.as_str(), alloc);
            id.free(alloc);
            return Step::Reply(reply);
        }
    };

    match decode_request_json(req_json.as_str(), raw_alloc.clone()) {
        Ok(request) => Step::CallRpc { id, request },
        Err(err) => {
            let msg = format_in!(raw_alloc, "invalid `blaze_rpc` request: {err}");
            let reply = encode_error_in(&id, ERR_INVALID_PARAMS, msg.as_str(), alloc);
            id.free(alloc);
            Step::Reply(reply)
        }
    }
}

// ---------------------------------------------------------------------------
// Deterministic JSON-RPC 2.0 response encoders
// ---------------------------------------------------------------------------

/// Encode a generic JSON-RPC 2.0 success response (`{"id":...,"jsonrpc":"2.0","result":...}`).
pub fn encode_result_in<'id, A: Allocator + Clone>(
    id: &RequestId<'_>,
    result: &Value<A>,
    alloc: &BrandedAlloc<'id, A>,
) -> UnmanagedString<'id> {
    let raw_alloc = alloc.alloc().clone();
    let mut env = Map::new_in(raw_alloc.clone());
    insert_str(&mut env, "jsonrpc", "2.0", &raw_alloc);
    env.insert(String::from_str_in("id", raw_alloc.clone()), id.to_value(raw_alloc.clone()));
    env.insert(
        String::from_str_in("result", raw_alloc.clone()),
        clone_value_in(result, raw_alloc.clone()),
    );
    encode_map_compact(&env, alloc)
}

/// Encode an MCP `tools/call` result envelope containing both human-readable `content` text and
/// machine-readable `structuredContent` (e.g., `EvalResponse::to_value` or `Response::to_value`).
pub fn encode_tool_result_in<'id, A: Allocator + Clone>(
    id: &RequestId<'_>,
    text: &str,
    structured: &Value<A>,
    is_error: bool,
    alloc: &BrandedAlloc<'id, A>,
) -> UnmanagedString<'id> {
    let raw_alloc = alloc.alloc().clone();
    let mut item = Map::new_in(raw_alloc.clone());
    insert_str(&mut item, "type", "text", &raw_alloc);
    insert_str(&mut item, "text", text, &raw_alloc);

    let mut content = Vec::with_capacity_in(1, raw_alloc.clone());
    content.push(Value::Map(item));

    let mut result = Map::new_in(raw_alloc.clone());
    result.insert(String::from_str_in("content", raw_alloc.clone()), Value::List(content));
    result.insert(String::from_str_in("isError", raw_alloc.clone()), Value::Bool(is_error));
    result.insert(
        String::from_str_in("structuredContent", raw_alloc.clone()),
        clone_value_in(structured, raw_alloc),
    );

    encode_result_in(id, &Value::Map(result), alloc)
}

/// Encode a JSON-RPC 2.0 error response with `id: null` (linear-safe helper avoiding an
/// unconsumed temporary [`RequestId::Null`]).
pub fn encode_null_error_in<'id, A: Allocator + Clone>(
    code: i64,
    message: &str,
    alloc: &BrandedAlloc<'id, A>,
) -> UnmanagedString<'id> {
    let null_id = RequestId::Null;
    let out = encode_error_in(&null_id, code, message, alloc);
    null_id.free(alloc);
    out
}

/// Encode a JSON-RPC 2.0 error response (`{"error":{"code":...,"message":...},"id":...,"jsonrpc":"2.0"}`).
pub fn encode_error_in<'id, A: Allocator + Clone>(
    id: &RequestId<'_>,
    code: i64,
    message: &str,
    alloc: &BrandedAlloc<'id, A>,
) -> UnmanagedString<'id> {
    let raw_alloc = alloc.alloc().clone();
    let mut err_obj = Map::new_in(raw_alloc.clone());
    err_obj.insert(String::from_str_in("code", raw_alloc.clone()), Value::Int(Int::from_i64(code)));
    insert_str(&mut err_obj, "message", message, &raw_alloc);

    let mut env = Map::new_in(raw_alloc.clone());
    insert_str(&mut env, "jsonrpc", "2.0", &raw_alloc);
    env.insert(String::from_str_in("id", raw_alloc.clone()), id.to_value(raw_alloc.clone()));
    env.insert(String::from_str_in("error", raw_alloc), Value::Map(err_obj));

    encode_map_compact(&env, alloc)
}

// ---------------------------------------------------------------------------
// Protocol payload builders (`initialize`, `tools/list`)
// ---------------------------------------------------------------------------

fn build_initialize_result<A: Allocator + Clone>(server_version: &str, alloc: A) -> Value<A> {
    let tools_cap = Map::new_in(alloc.clone());

    let mut caps = Map::new_in(alloc.clone());
    caps.insert(String::from_str_in("tools", alloc.clone()), Value::Map(tools_cap));

    let mut info = Map::new_in(alloc.clone());
    insert_str(&mut info, "name", SERVER_NAME, &alloc);
    insert_str(&mut info, "version", server_version, &alloc);

    let mut res = Map::new_in(alloc.clone());
    insert_str(&mut res, "protocolVersion", PROTOCOL_VERSION, &alloc);
    res.insert(String::from_str_in("capabilities", alloc.clone()), Value::Map(caps));
    res.insert(String::from_str_in("serverInfo", alloc), Value::Map(info));
    Value::Map(res)
}

fn build_tools_list_result<A: Allocator + Clone>(alloc: A) -> Value<A> {
    let mut tools = Vec::with_capacity_in(2, alloc.clone());
    tools.push(build_blaze_eval_tool(alloc.clone()));
    tools.push(build_blaze_rpc_tool(alloc.clone()));

    let mut res = Map::new_in(alloc.clone());
    res.insert(String::from_str_in("tools", alloc), Value::List(tools));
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

    let mut ed_enum = Vec::with_capacity_in(2, alloc.clone());
    ed_enum.push(Value::Text(String::from_str_in(ReplEdition::Blaze2026_11.as_str(), alloc.clone())));
    ed_enum.push(Value::Text(String::from_str_in(ReplEdition::Rust2024.as_str(), alloc.clone())));
    let mut edition_prop = Map::new_in(alloc.clone());
    insert_str(&mut edition_prop, "type", "string", &alloc);
    edition_prop.insert(String::from_str_in("enum", alloc.clone()), Value::List(ed_enum));
    insert_str(&mut edition_prop, "description", "Optional REPL edition override.", &alloc);

    let mut props = Map::new_in(alloc.clone());
    props.insert(String::from_str_in("code", alloc.clone()), Value::Map(code_prop));
    props.insert(String::from_str_in("reset", alloc.clone()), Value::Map(reset_prop));
    props.insert(String::from_str_in("edition", alloc.clone()), Value::Map(edition_prop));

    let mut req = Vec::with_capacity_in(1, alloc.clone());
    req.push(Value::Text(String::from_str_in("code", alloc.clone())));

    let mut schema = Map::new_in(alloc.clone());
    insert_str(&mut schema, "type", "object", &alloc);
    schema.insert(String::from_str_in("required", alloc.clone()), Value::List(req));
    schema.insert(String::from_str_in("additionalProperties", alloc.clone()), Value::Bool(false));
    schema.insert(String::from_str_in("properties", alloc.clone()), Value::Map(props));

    let mut tool = Map::new_in(alloc.clone());
    insert_str(&mut tool, "name", "blaze_eval", &alloc);
    insert_str(
        &mut tool,
        "description",
        "Primary typed Blaze workflow interface: evaluate relational pipelines over workspace `crates` (`rdeps`/`deps`/`changed`/`fixpoint`/`reachable_from`/`sccs`/`inspect`) with single-batch `BuildSpec` actions (`jit|precompiled|bundle|standalone`) and persistent JIT Rust/bstd variables, returning compact `blaze-tab` output for relational tables and typed values/diagnostics for Rust expressions.",
        &alloc,
    );
    tool.insert(String::from_str_in("inputSchema", alloc), Value::Map(schema));
    Value::Map(tool)
}

fn build_blaze_rpc_tool<A: Allocator + Clone>(alloc: A) -> Value<A> {
    let mut req_prop = Map::new_in(alloc.clone());
    insert_str(&mut req_prop, "type", "object", &alloc);
    insert_str(
        &mut req_prop,
        "description",
        "Canonical blaze_api::Request JSON object (cmd: check|build|run|test|why), validated directly by blaze_api::decode_request_json.",
        &alloc,
    );

    let mut props = Map::new_in(alloc.clone());
    props.insert(String::from_str_in("request", alloc.clone()), Value::Map(req_prop));

    let mut req = Vec::with_capacity_in(1, alloc.clone());
    req.push(Value::Text(String::from_str_in("request", alloc.clone())));

    let mut schema = Map::new_in(alloc.clone());
    insert_str(&mut schema, "type", "object", &alloc);
    schema.insert(String::from_str_in("required", alloc.clone()), Value::List(req));
    schema.insert(String::from_str_in("additionalProperties", alloc.clone()), Value::Bool(false));
    schema.insert(String::from_str_in("properties", alloc.clone()), Value::Map(props));

    let mut tool = Map::new_in(alloc.clone());
    insert_str(&mut tool, "name", "blaze_rpc", &alloc);
    insert_str(
        &mut tool,
        "description",
        "Execute a single canonical typed blaze-api Request (check, build, run, test, why) and return a structured blaze-api Response. Prefer `blaze_eval` for multi-step relational pipelines and persistent sessions.",
        &alloc,
    );
    tool.insert(String::from_str_in("inputSchema", alloc), Value::Map(schema));
    Value::Map(tool)
}

// ---------------------------------------------------------------------------
// Internal helpers
// ---------------------------------------------------------------------------

fn strip_line_ending(mut bytes: &[u8]) -> &[u8] {
    if let Some(rest) = bytes.strip_suffix(b"\n") {
        bytes = rest;
    }
    if let Some(rest) = bytes.strip_suffix(b"\r") {
        bytes = rest;
    }
    bytes
}

fn insert_str<A: Allocator + Clone>(map: &mut Map<A>, key: &str, value: &str, alloc: &A) {
    map.insert(
        String::from_str_in(key, alloc.clone()),
        Value::Text(String::from_str_in(value, alloc.clone())),
    );
}

fn encode_map_compact<'id, A: Allocator + Clone>(
    map: &Map<A>,
    alloc: &BrandedAlloc<'id, A>,
) -> UnmanagedString<'id> {
    let raw_alloc = alloc.alloc().clone();
    let val = Value::Map(clone_map_in(map, raw_alloc.clone()));
    match to_string_in(&val, JsonWriteOptions::COMPACT, raw_alloc) {
        Ok(text) => UnmanagedString::from_str_in(alloc, text.as_str()),
        Err(_) => unreachable!("JSON-RPC response contains no Value::Bytes or non-finite floats"),
    }
}

fn clone_map_in<A: Allocator, B: Allocator + Clone>(map: &Map<A>, alloc: B) -> Map<B> {
    let mut out = Map::with_capacity_in(map.len(), alloc.clone());
    for (k, v) in map.iter() {
        out.insert(String::from_str_in(k, alloc.clone()), clone_value_in(v, alloc.clone()));
    }
    out
}

fn clone_value_in<A: Allocator, B: Allocator + Clone>(val: &Value<A>, alloc: B) -> Value<B> {
    match val {
        Value::Null => Value::Null,
        Value::Bool(b) => Value::Bool(*b),
        Value::Int(n) => Value::Int(*n),
        Value::Float(f) => Value::Float(*f),
        Value::Text(s) => Value::Text(String::from_str_in(s.as_str(), alloc)),
        Value::Bytes(bytes) => {
            let mut out = Vec::with_capacity_in(bytes.len(), alloc);
            for &b in bytes.as_slice() {
                out.push(b);
            }
            Value::Bytes(out)
        }
        Value::List(items) => {
            let mut out = Vec::with_capacity_in(items.len(), alloc.clone());
            for item in items.iter() {
                out.push(clone_value_in(item, alloc.clone()));
            }
            Value::List(out)
        }
        Value::Map(map) => Value::Map(clone_map_in(map, alloc)),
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
/// or `error: ...`) into branded [`EvalDiagnostic`] records.
pub fn parse_blaze_diagnostics<'id, A: Allocator>(
    text: &str,
    alloc: &BrandedAlloc<'id, A>,
) -> UnmanagedVec<'id, EvalDiagnostic<'id>> {
    let mut out = UnmanagedVec::new();
    for raw_line in text.lines() {
        let line = raw_line.trim();
        if line.is_empty() {
            continue;
        }
        if let Some(diag) = parse_single_diag_line(line, alloc) {
            out.push(alloc, diag);
        }
    }
    out
}

fn parse_single_diag_line<'id, A: Allocator>(
    line: &str,
    alloc: &BrandedAlloc<'id, A>,
) -> Option<EvalDiagnostic<'id>> {
    // Form 0: Blaze native format `<id>  <severity>[<code>]  <file>:<line>:<col>  <message>`
    // (or `<id>  <severity>[<code>]  <message>` when no source span is attached).
    if let Some(diag) = parse_blaze_native_diag_line(line, alloc) {
        return Some(diag);
    }
    // Form 1: `<file>:<line>:<col>: <severity>[<code>]: <message>`
    if let Some((loc, rest)) = split_file_line_col_prefix(line) {
        if let Some((severity, code, msg)) = parse_severity_prefix(rest) {
            return Some(EvalDiagnostic {
                severity,
                code: code.map(|c| UnmanagedString::from_str_in(alloc, c)),
                message: UnmanagedString::from_str_in(alloc, msg),
                file: Some(UnmanagedString::from_str_in(alloc, loc.0)),
                line: Some(loc.1),
                column: Some(loc.2),
            });
        }
    }
    // Form 2: `<severity>[<code>]: <message>`
    if let Some((severity, code, msg)) = parse_severity_prefix(line) {
        return Some(EvalDiagnostic {
            severity,
            code: code.map(|c| UnmanagedString::from_str_in(alloc, c)),
            message: UnmanagedString::from_str_in(alloc, msg),
            file: None,
            line: None,
            column: None,
        });
    }
    None
}

fn parse_blaze_native_diag_line<'id, A: Allocator>(
    line: &str,
    alloc: &BrandedAlloc<'id, A>,
) -> Option<EvalDiagnostic<'id>> {
    // Blaze emits: `<short-id>  <severity>[<kind>]  <file>:<line>:<col>  <message>`
    let (id_tok, after_id) = line.split_once("  ")?;
    if id_tok.is_empty() || id_tok.contains(' ') || id_tok.contains(':') {
        return None;
    }
    let after_id = after_id.trim_start();
    let (sev_tok, after_sev) = after_id.split_once("  ")?;
    let (severity, code) = parse_severity_token(sev_tok)?;
    let rest = after_sev.trim_start();
    if let Some((loc_tok, msg)) = rest.split_once("  ") {
        if let Some((file, line_no, col_no)) = parse_file_line_col_token(loc_tok) {
            return Some(EvalDiagnostic {
                severity,
                code: code.map(|c| UnmanagedString::from_str_in(alloc, c)),
                message: UnmanagedString::from_str_in(alloc, msg.trim()),
                file: Some(UnmanagedString::from_str_in(alloc, file)),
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
        code: code.map(|c| UnmanagedString::from_str_in(alloc, c)),
        message: UnmanagedString::from_str_in(alloc, rest),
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
    let mut parts = tok.splitn(3, ':');
    let file = parts.next()?;
    let line_str = parts.next()?;
    let col_str = parts.next()?;
    if file.is_empty() || file.contains(' ') {
        return None;
    }
    let line_no = line_str.parse::<u32>().ok()?;
    let col_no = col_str.parse::<u32>().ok()?;
    Some((file, line_no, col_no))
}

fn split_file_line_col_prefix(line: &str) -> Option<((&str, u32, u32), &str)> {
    let mut parts = line.splitn(4, ':');
    let file = parts.next()?;
    let line_str = parts.next()?;
    let col_str = parts.next()?;
    let rest = parts.next()?.trim_start();
    if file.is_empty() || file.contains(' ') {
        return None;
    }
    let line_no = line_str.parse::<u32>().ok()?;
    let col_no = col_str.parse::<u32>().ok()?;
    Some(((file, line_no, col_no), rest))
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
        let close = after_bracket.find(']')?;
        let code = &after_bracket[..close];
        let rest = after_bracket[close + 1..].strip_prefix(':')?.trim();
        return Some((severity, (!code.is_empty()).then_some(code), rest));
    }
    if let Some(rest) = after_sev.strip_prefix(':') {
        return Some((severity, None, rest.trim()));
    }
    None
}

/// Format concise human-readable MCP `content[0].text` for an [`EvalResponse`].
pub fn format_eval_summary_in<'id, A: Allocator>(
    resp: &EvalResponse<'_>,
    alloc: &BrandedAlloc<'id, A>,
) -> UnmanagedString<'id> {
    let mut out = UnmanagedString::new();
    if !resp.stdout.is_empty() {
        out.push_str(alloc, resp.stdout.as_str());
        if !out.as_str().ends_with('\n') {
            out.push(alloc, '\n');
        }
    }
    if let Some(val) = &resp.value {
        out.push_str(alloc, val.as_str());
    } else if !resp.ok {
        if !resp.diagnostics.is_empty() {
            for (idx, d) in resp.diagnostics.iter().enumerate() {
                if idx > 0 {
                    out.push(alloc, '\n');
                }
                out.push_str(alloc, d.severity.as_str());
                if let Some(code) = &d.code {
                    out.push(alloc, '[');
                    out.push_str(alloc, code.as_str());
                    out.push(alloc, ']');
                }
                out.push_str(alloc, ": ");
                out.push_str(alloc, d.message.as_str());
            }
        } else if !resp.stderr.is_empty() {
            out.push_str(alloc, resp.stderr.as_str().trim());
        } else {
            out.push_str(alloc, "evaluation failed");
        }
    } else if out.is_empty() {
        out.push_str(alloc, "()");
    }
    out
}

/// Format concise human-readable MCP `content[0].text` for a [`blaze_api::Response`].
pub fn format_rpc_summary_in<'id, A: Allocator>(
    resp: &Response<A>,
    alloc: &BrandedAlloc<'id, A>,
) -> UnmanagedString<'id> {
    let mut out = UnmanagedString::new();
    match resp {
        Response::Ok { exit_code, diagnostics, artifact, stdout, stderr, tab, .. } => {
            if let Some(t) = tab {
                out.push_str(alloc, t.as_str());
            } else if let Some(s) = stdout {
                out.push_str(alloc, s.as_str());
            } else if let Some(art) = artifact {
                out.push_str(alloc, "built artifact: ");
                out.push_str(alloc, art.as_str());
            } else if !diagnostics.is_empty() {
                for (idx, d) in diagnostics.iter().enumerate() {
                    if idx > 0 {
                        out.push(alloc, '\n');
                    }
                    out.push_str(alloc, d.severity.as_str());
                    out.push_str(alloc, ": ");
                    out.push_str(alloc, d.message.as_str());
                }
            } else if let Some(e) = stderr {
                out.push_str(alloc, e.as_str().trim());
            } else {
                out.push_str(alloc, "ok (exit_code=");
                push_i32(&mut out, alloc, *exit_code);
                out.push(alloc, ')');
            }
        }
        Response::Err { error, diagnostics } => {
            out.push_str(alloc, error.code.as_str());
            out.push_str(alloc, ": ");
            out.push_str(alloc, error.message.as_str());
            for d in diagnostics.iter() {
                out.push(alloc, '\n');
                out.push_str(alloc, d.severity.as_str());
                out.push_str(alloc, ": ");
                out.push_str(alloc, d.message.as_str());
            }
        }
    }
    out
}

fn push_i32<'id, A: Allocator>(out: &mut UnmanagedString<'id>, alloc: &BrandedAlloc<'id, A>, val: i32) {
    if val < 0 {
        out.push(alloc, '-');
    }
    let mut n = val.unsigned_abs();
    let mut buf = [0u8; 12];
    let mut i = buf.len();
    loop {
        i -= 1;
        buf[i] = b'0' + (n % 10).to_le_bytes()[0];
        n /= 10;
        if n == 0 {
            break;
        }
    }
    if let Ok(s) = core::str::from_utf8(&buf[i..]) {
        out.push_str(alloc, s);
    }
}
