//! Sans-IO session naming, path validation, and framed IPC wire codec for stateful `blaze eval`
//! / `blaze repl --session <name>` workers.
//!
//! File-backed first (Rule 51 `outputs-are-records`):
//! - Persistent state lives at `~/.blaze/repl/<12-hex-ws>-<name>.blzrepl` (`0600` in `0700` dir).
//! - Optional warm-process accelerator socket lives at `~/.blaze/repl/<12-hex-ws>-<name>.sock`
//!   (`0600` in `0700` dir) with a 30-minute idle auto-exit timeout ([`SESSION_IDLE_TIMEOUT_SECS`]).
//! - Strictly rejects invalid session names (path traversal, slashes, whitespace, >32 chars) and
//!   frames exceeding [`MAX_SESSION_FRAME_BYTES`] (4 MiB, Rule 18).

#![blaze::sans_io]

use core::alloc::Allocator;
use core::fmt;

use blaze_data::{Cursor, Int, Map, ShapeError, ToValue, Value};
use blaze_json::{
    Limits as JsonLimits, WriteOptions as JsonWriteOptions, read_in, to_string_in,
};
use blaze_own::{BrandedAlloc, DropWith, String, UnmanagedString, replace_linear};

use crate::{EvalResponse, OutputFormat, ReplEdition, decode_eval_response_json};

/// Folder beneath `<HOME>/.blaze` holding `.blzrepl` snapshots and private `0600` `.sock` files.
pub const REPL_SESSION_FOLDER: &str = "repl";

/// Maximum single session IPC frame size (4 MiB, Rule 18).
pub const MAX_SESSION_FRAME_BYTES: usize = 4 * 1024 * 1024;

/// Maximum length of a user-provided session name (keeps Unix `sun_path` well below 104 bytes).
pub const MAX_SESSION_NAME_LEN: usize = 32;

/// Idle expiry for optional warm-process background workers (30 minutes, Rule 70).
pub const SESSION_IDLE_TIMEOUT_SECS: u64 = 30 * 60;

/// Length of the workspace-root BLAKE3 hex prefix used in session filenames (`12` hex chars = 48 bits).
pub const WORKSPACE_HASH_HEX_LEN: usize = 12;

/// Validate a session name strictly: 1..=32 ASCII `[A-Za-z0-9_-]` characters only (no `/`, `..`,
/// spaces, or control characters).
pub fn validate_session_name(name: &str) -> Result<(), &'static str> {
    if name.is_empty() {
        return Err("session name cannot be empty");
    }
    if name.len() > MAX_SESSION_NAME_LEN {
        return Err("session name exceeds 32 characters");
    }
    if !name
        .bytes()
        .all(|b| b.is_ascii_alphanumeric() || b == b'-' || b == b'_')
    {
        return Err(
            "session name may only contain ASCII letters, digits, `-`, and `_` (no paths or spaces)",
        );
    }
    Ok(())
}

/// Deterministic 12-hex-char workspace key from a canonical workspace root path.
pub fn workspace_hash_hex(workspace_root: &str) -> [u8; WORKSPACE_HASH_HEX_LEN] {
    let mut hasher = blaze_blake3::Hasher::new();
    hasher.update(b"blaze-repl-session-ws-v1\n");
    hasher.update(workspace_root.as_bytes());
    let digest = hasher.finalize();
    let full_hex = blaze_hex::encode_array::<32, 64>(&digest);
    let mut out = [0u8; WORKSPACE_HASH_HEX_LEN];
    out.copy_from_slice(&full_hex[..WORKSPACE_HASH_HEX_LEN]);
    out
}

fn validate_workspace_hash_hex(ws_hex: &[u8; WORKSPACE_HASH_HEX_LEN]) -> Result<&str, &'static str> {
    if !ws_hex.iter().all(|b| b.is_ascii_digit() || matches!(b, b'a'..=b'f')) {
        return Err("workspace hash must be 12 lowercase ASCII hex characters");
    }
    core::str::from_utf8(ws_hex).map_err(|_| "workspace hash must be valid ASCII")
}

/// Relative path beneath `~/.blaze/` for the file-backed `.blzrepl` snapshot:
/// `repl/<12-hex-ws>-<name>.blzrepl`.
pub fn session_snapshot_rel<'id, A: Allocator>(
    ws_hex: &[u8; WORKSPACE_HASH_HEX_LEN],
    name: &str,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<UnmanagedString<'id>, &'static str> {
    let ws = validate_workspace_hash_hex(ws_hex)?;
    validate_session_name(name)?;
    let mut out = UnmanagedString::from_str_in(alloc, REPL_SESSION_FOLDER);
    out.push(alloc, '/');
    out.push_str(alloc, ws);
    out.push(alloc, '-');
    out.push_str(alloc, name);
    out.push_str(alloc, ".blzrepl");
    Ok(out)
}

/// Relative path beneath `~/.blaze/` for the optional private `0600` Unix socket:
/// `repl/<12-hex-ws>-<name>.sock`.
pub fn session_socket_rel<'id, A: Allocator>(
    ws_hex: &[u8; WORKSPACE_HASH_HEX_LEN],
    name: &str,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<UnmanagedString<'id>, &'static str> {
    let ws = validate_workspace_hash_hex(ws_hex)?;
    validate_session_name(name)?;
    let mut out = UnmanagedString::from_str_in(alloc, REPL_SESSION_FOLDER);
    out.push(alloc, '/');
    out.push_str(alloc, ws);
    out.push(alloc, '-');
    out.push_str(alloc, name);
    out.push_str(alloc, ".sock");
    Ok(out)
}

/// Client-to-worker request over the private `0600` Unix domain socket.
#[blaze::linear]
pub enum SessionRequest<'id> {
    Eval {
        code: UnmanagedString<'id>,
        reset: bool,
        edition: Option<ReplEdition>,
        format: OutputFormat,
    },
    Reset,
    Close,
    Ping,
}

impl<'id> SessionRequest<'id> {
    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        if let Self::Eval { code, .. } = self {
            code.free(alloc);
        }
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for SessionRequest<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

impl fmt::Debug for SessionRequest<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Eval { code, reset, edition, format } => f
                .debug_struct("Eval")
                .field("code", &code.as_str())
                .field("reset", reset)
                .field("edition", edition)
                .field("format", format)
                .finish(),
            Self::Reset => f.write_str("Reset"),
            Self::Close => f.write_str("Close"),
            Self::Ping => f.write_str("Ping"),
        }
    }
}

/// Worker-to-client reply over the private `0600` Unix domain socket.
#[blaze::linear]
pub enum SessionReply<'id> {
    Eval(EvalResponse<'id>),
    Pong {
        turn: u64,
        bindings: u64,
        items: u64,
        idle_secs: u64,
    },
    Closed,
    Error(UnmanagedString<'id>),
}

impl<'id> SessionReply<'id> {
    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        match self {
            Self::Eval(resp) => resp.free(alloc),
            Self::Pong { .. } | Self::Closed => {}
            Self::Error(msg) => msg.free(alloc),
        }
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for SessionReply<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

/// Encode a [`SessionRequest`] as one single-line deterministic compact JSON frame, enforcing
/// [`MAX_SESSION_FRAME_BYTES`].
pub fn encode_session_request<'id, A: Allocator + Clone>(
    req: &SessionRequest<'_>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<UnmanagedString<'id>, UnmanagedString<'id>> {
    let raw = alloc.alloc().clone();
    let mut map = Map::new_in(raw.clone());
    match req {
        SessionRequest::Eval { code, reset, edition, format } => {
            put_str(&mut map, "op", "eval", &raw);
            put_str(&mut map, "code", code.as_str(), &raw);
            map.insert(String::from_str_in("reset", raw.clone()), Value::Bool(*reset));
            if let Some(ed) = edition {
                put_str(&mut map, "edition", ed.as_str(), &raw);
            }
            put_str(&mut map, "format", format.as_str(), &raw);
        }
        SessionRequest::Reset => put_str(&mut map, "op", "reset", &raw),
        SessionRequest::Close => put_str(&mut map, "op", "close", &raw),
        SessionRequest::Ping => put_str(&mut map, "op", "ping", &raw),
    }
    match to_string_in(&Value::Map(map), JsonWriteOptions::COMPACT, raw) {
        Ok(s) => {
            if s.as_str().len() > MAX_SESSION_FRAME_BYTES {
                return Err(UnmanagedString::from_str_in(
                    alloc,
                    "encoded session request exceeds MAX_SESSION_FRAME_BYTES",
                ));
            }
            Ok(UnmanagedString::from_str_in(alloc, s.as_str()))
        }
        Err(_) => unreachable!("SessionRequest contains only JSON-safe values"),
    }
}

/// Strictly decode one [`SessionRequest`] JSON frame (refusing oversized frames & unknown fields).
pub fn decode_session_request<'id, A: Allocator + Clone>(
    frame: &[u8],
    alloc: &BrandedAlloc<'id, A>,
) -> Result<SessionRequest<'id>, UnmanagedString<'id>> {
    if frame.len() > MAX_SESSION_FRAME_BYTES {
        return Err(UnmanagedString::from_str_in(alloc, "session frame exceeds MAX_SESSION_FRAME_BYTES"));
    }
    let raw = alloc.alloc().clone();
    let val = read_in(frame, JsonLimits { most_bytes: MAX_SESSION_FRAME_BYTES, ..JsonLimits::SHIPPED }, raw.clone())
        .map_err(|_| UnmanagedString::from_str_in(alloc, "invalid JSON in session request"))?;
    let cursor = Cursor::root(&val, raw.clone());
    let mut built: Option<SessionRequest<'id>> = None;
    let parsed: Result<(), ShapeError<A>> = cursor.fields(|f| {
        let req = match f.cursor("op")?.one_of(&["eval", "reset", "close", "ping"])? {
            0 => {
                let code: String<A> = f.take("code")?;
                let reset = match f.cursor_opt("reset")? {
                    Some(c) => c.bool()?,
                    None => false,
                };
                let edition = match f.cursor_opt("edition")? {
                    Some(c) => Some(c.get::<ReplEdition>()?),
                    None => None,
                };
                let format = match f.cursor_opt("format")? {
                    Some(c) => match c.one_of(&["tab", "tty"])? {
                        0 => OutputFormat::Tab,
                        1 => OutputFormat::Tty,
                        _ => unreachable!(),
                    },
                    None => OutputFormat::Tab,
                };
                SessionRequest::Eval {
                    code: UnmanagedString::from_str_in(alloc, code.as_str()),
                    reset,
                    edition,
                    format,
                }
            }
            1 => SessionRequest::Reset,
            2 => SessionRequest::Close,
            3 => SessionRequest::Ping,
            _ => unreachable!(),
        };
        if let Some(old) = replace_linear(&mut built, Some(req)) {
            old.free(alloc);
        }
        Ok(())
    });
    match parsed {
        Ok(()) => Ok(built.expect("fields callback populated SessionRequest")),
        Err(err) => {
            if let Some(req) = built {
                req.free(alloc);
            }
            let rendered = blaze_own::format_in!(raw, "{err}");
            Err(UnmanagedString::from_str_in(alloc, rendered.as_str()))
        }
    }
}

/// Encode a [`SessionReply`] as one single-line deterministic compact JSON frame, enforcing
/// [`MAX_SESSION_FRAME_BYTES`].
pub fn encode_session_reply<'id, A: Allocator + Clone>(
    reply: &SessionReply<'_>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<UnmanagedString<'id>, UnmanagedString<'id>> {
    let raw = alloc.alloc().clone();
    let mut map = Map::new_in(raw.clone());
    match reply {
        SessionReply::Eval(resp) => {
            put_str(&mut map, "kind", "eval", &raw);
            map.insert(String::from_str_in("response", raw.clone()), resp.to_value(raw.clone()));
        }
        SessionReply::Pong { turn, bindings, items, idle_secs } => {
            put_str(&mut map, "kind", "pong", &raw);
            map.insert(String::from_str_in("turn", raw.clone()), Value::Int(Int::from_u64(*turn)));
            map.insert(
                String::from_str_in("bindings", raw.clone()),
                Value::Int(Int::from_u64(*bindings)),
            );
            map.insert(String::from_str_in("items", raw.clone()), Value::Int(Int::from_u64(*items)));
            map.insert(
                String::from_str_in("idle_secs", raw.clone()),
                Value::Int(Int::from_u64(*idle_secs)),
            );
        }
        SessionReply::Closed => put_str(&mut map, "kind", "closed", &raw),
        SessionReply::Error(msg) => {
            put_str(&mut map, "kind", "error", &raw);
            put_str(&mut map, "message", msg.as_str(), &raw);
        }
    }
    match to_string_in(&Value::Map(map), JsonWriteOptions::COMPACT, raw) {
        Ok(s) => {
            if s.as_str().len() > MAX_SESSION_FRAME_BYTES {
                return Err(UnmanagedString::from_str_in(
                    alloc,
                    "encoded session reply exceeds MAX_SESSION_FRAME_BYTES",
                ));
            }
            Ok(UnmanagedString::from_str_in(alloc, s.as_str()))
        }
        Err(_) => unreachable!("SessionReply contains only JSON-safe values"),
    }
}

/// Strictly decode one [`SessionReply`] JSON frame.
pub fn decode_session_reply<'id, A: Allocator + Clone>(
    frame: &[u8],
    alloc: &BrandedAlloc<'id, A>,
) -> Result<SessionReply<'id>, UnmanagedString<'id>> {
    if frame.len() > MAX_SESSION_FRAME_BYTES {
        return Err(UnmanagedString::from_str_in(alloc, "session reply exceeds MAX_SESSION_FRAME_BYTES"));
    }
    let raw = alloc.alloc().clone();
    let val = read_in(frame, JsonLimits { most_bytes: MAX_SESSION_FRAME_BYTES, ..JsonLimits::SHIPPED }, raw.clone())
        .map_err(|_| UnmanagedString::from_str_in(alloc, "invalid JSON in session reply"))?;
    let cursor = Cursor::root(&val, raw.clone());
    let mut built: Option<SessionReply<'id>> = None;
    let parsed: Result<(), ShapeError<A>> = cursor.fields(|f| {
        let reply = match f.cursor("kind")?.one_of(&["eval", "pong", "closed", "error"])? {
            0 => {
                let rc = f.cursor("response")?;
                let resp_json = to_string_in(rc.value(), JsonWriteOptions::COMPACT, raw.clone())
                    .map_err(|_| rc.invalid("response", &"cannot re-encode response"))?;
                let resp = decode_eval_response_json(resp_json.as_str(), alloc)
                    .map_err(|_| rc.invalid("response", &"invalid EvalResponse payload"))?;
                SessionReply::Eval(resp)
            }
            1 => SessionReply::Pong {
                turn: f.take("turn")?,
                bindings: f.take("bindings")?,
                items: f.take("items")?,
                idle_secs: f.take("idle_secs")?,
            },
            2 => SessionReply::Closed,
            3 => {
                let msg: String<A> = f.take("message")?;
                SessionReply::Error(UnmanagedString::from_str_in(alloc, msg.as_str()))
            }
            _ => unreachable!(),
        };
        if let Some(old) = replace_linear(&mut built, Some(reply)) {
            old.free(alloc);
        }
        Ok(())
    });
    match parsed {
        Ok(()) => Ok(built.expect("fields callback populated SessionReply")),
        Err(err) => {
            if let Some(reply) = built {
                reply.free(alloc);
            }
            let rendered = blaze_own::format_in!(raw, "{err}");
            Err(UnmanagedString::from_str_in(alloc, rendered.as_str()))
        }
    }
}

fn put_str<B: Allocator + Clone>(map: &mut Map<B>, key: &str, val: &str, alloc: &B) {
    map.insert(
        String::from_str_in(key, alloc.clone()),
        Value::Text(String::from_str_in(val, alloc.clone())),
    );
}
