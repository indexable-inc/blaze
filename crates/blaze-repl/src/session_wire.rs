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
    Event, FromJsonError, Limits as JsonLimits, Reader, WriteOptions as JsonWriteOptions, read_in,
    to_string_in,
};
use blaze_own::cap::CompactString;
use blaze_own::{Alloc, DropWith, String as WireString, replace_linear};

use crate::pipeline::charge_text;
use crate::{EvalResponse, OutputFormat, ReplEdition, decode_eval_response};

/// Folder beneath `<HOME>/.blaze` holding `.blzrepl` snapshots and private `0600` `.sock` files.
pub const REPL_SESSION_FOLDER: &str = "repl";

/// Maximum single session IPC frame size (4 MiB, Rule 18).
pub const MAX_SESSION_FRAME_BYTES: usize = 4 * 1024 * 1024;

pub(crate) const MAX_SESSION_DIAGNOSTICS: usize = 16_384;

// Only diagnostics can repeat. Bound container widths before allocating a Value tree,
// including for unknown fields that the strict cursor would otherwise reject too late.
pub(crate) fn read_frame<'a>(
    frame: &[u8],
    most_depth: usize,
) -> Result<Value<Alloc<'a>>, FromJsonError<Alloc<'a>>> using alloc: Alloc<'a> {
    let limits = JsonLimits { most_bytes: MAX_SESSION_FRAME_BYTES, most_depth, ..JsonLimits::SHIPPED };
    let invalid = |reason: &str| {
        FromJsonError::Shape(Cursor::root(&Value::Null, alloc).invalid("session frame", &reason))
    };
    // The diagnostics list is one level above its objects, both for a bare
    // EvalResponse (depth 3) and a SessionReply wrapping it (depth 4).
    let mut reader = Reader::new_in(frame, limits, alloc)?;
    let mut keys = [0usize; 5];
    let mut diagnostics = 0;
    while let Some(item) = reader.next()? {
        let depth = reader.depth();
        let fields = keys.get_mut(depth)
            .ok_or_else(|| invalid("session frame nesting too deep"))?;
        match item.event {
            Event::StartMap => {
                if most_depth >= 3 && depth == most_depth {
                    diagnostics += 1;
                    if diagnostics > MAX_SESSION_DIAGNOSTICS {
                        return Err(invalid("too many session diagnostics"));
                    }
                }
                *fields = 0;
            }
            Event::Key(_) => {
                *fields += 1;
                if *fields > 7 {
                    return Err(invalid("too many session fields"));
                }
            }
            Event::StartList => {
                if most_depth < 3 || depth + 1 != most_depth {
                    return Err(invalid("unexpected session list"));
                }
            }
            Event::Null | Event::Bool(_) | Event::Int(_) | Event::Float(_) | Event::Text(_) => {
                if most_depth >= 3 && depth + 1 == most_depth {
                    return Err(invalid("expected session diagnostic object"));
                }
            }
            Event::EndList | Event::EndMap => {}
        }
    }
    Ok(read_in(frame, limits, alloc)?)
}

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
    for (dst, src) in out.iter_mut().zip(full_hex.iter()) {
        *dst = *src;
    }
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
pub fn session_snapshot_rel(
    ws_hex: &[u8; WORKSPACE_HASH_HEX_LEN],
    name: &str,
) -> Result<CompactString, &'static str> using alloc: Alloc<'_> {
    let ws = validate_workspace_hash_hex(ws_hex)?;
    validate_session_name(name)?;
    let mut out = CompactString::from_str(REPL_SESSION_FOLDER);
    out.push('/');
    out.push_str(ws);
    out.push('-');
    out.push_str(name);
    out.push_str(".blzrepl");
    Ok(out)
}

/// Relative path beneath `~/.blaze/` for the optional private `0600` Unix socket:
/// `repl/<12-hex-ws>-<name>.sock`.
pub fn session_socket_rel(
    ws_hex: &[u8; WORKSPACE_HASH_HEX_LEN],
    name: &str,
) -> Result<CompactString, &'static str> using alloc: Alloc<'_> {
    let ws = validate_workspace_hash_hex(ws_hex)?;
    validate_session_name(name)?;
    let mut out = CompactString::from_str(REPL_SESSION_FOLDER);
    out.push('/');
    out.push_str(ws);
    out.push('-');
    out.push_str(name);
    out.push_str(".sock");
    Ok(out)
}

/// Validate decoded source before dispatching an eval that may reset the session.
/// Preserve multiline source and indentation, including CRLF.
pub fn validate_session_code(code: &str) -> Result<(), &'static str> {
    if code.chars().any(|ch| ch.is_control() && !matches!(ch, '\t' | '\r' | '\n')) {
        return Err("session code contains a control character");
    }
    Ok(())
}

fn session_line<'a>(frame: &'a [u8]) -> Result<&'a [u8], CompactString> using alloc: Alloc<'_> {
    // The socket reader strips LF itself. Accept its residual CR, but discount
    // the terminator from the byte budget only when LF proves it is complete.
    let line = frame.strip_suffix(b"\n").unwrap_or(frame);
    let payload = line.strip_suffix(b"\r").unwrap_or(line);
    let charged = if frame.ends_with(b"\n") { payload.len() } else { frame.len() };
    if charged > MAX_SESSION_FRAME_BYTES {
        return Err(CompactString::from_str("session frame exceeds MAX_SESSION_FRAME_BYTES"));
    }
    if payload.contains(&b'\n') || payload.contains(&b'\r') {
        return Err(CompactString::from_str("unexpected line break in session frame"));
    }
    Ok(payload)
}

/// Client-to-worker request over the private `0600` Unix domain socket.
#[blaze::linear]
pub enum SessionRequest {
    Eval {
        code: CompactString,
        reset: bool,
        edition: Option<ReplEdition>,
        format: OutputFormat,
    },
    Reset,
    Close,
    Ping,
}

impl SessionRequest {
    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        if let Self::Eval { code, .. } = self {
            code.free();
        }
    }
}

impl<'a> DropWith<Alloc<'a>> for SessionRequest {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        with alloc = cx { self.free() }
    }
}

impl fmt::Debug for SessionRequest {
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
pub enum SessionReply {
    Eval(EvalResponse),
    Pong {
        turn: u64,
        bindings: u64,
        items: u64,
        idle_secs: u64,
    },
    Closed,
    Error(CompactString),
}

impl SessionReply {
    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        match self {
            Self::Eval(resp) => resp.drop_with(alloc),
            Self::Pong { .. } | Self::Closed => {}
            Self::Error(msg) => msg.free(),
        }
    }
}

impl<'a> DropWith<Alloc<'a>> for SessionReply {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        with alloc = cx { self.free() }
    }
}

/// Encode a [`SessionRequest`] as one single-line deterministic compact JSON frame, enforcing
/// [`MAX_SESSION_FRAME_BYTES`].
pub fn encode_session_request(
    req: &SessionRequest,
) -> Result<CompactString, CompactString> using alloc: Alloc<'_> {
    let mut map = Map::new_in(alloc);
    match req {
        SessionRequest::Eval { code, reset, edition, format } => {
            let mut left = MAX_SESSION_FRAME_BYTES;
            if !charge_text(code.as_str(), &mut left) {
                return Err(CompactString::from_str("session code exceeds MAX_SESSION_FRAME_BYTES"));
            }
            validate_session_code(code.as_str()).map_err(|msg| CompactString::from_str(msg))?;
            put_str(&mut map, "op", "eval", &alloc);
            put_str(&mut map, "code", code.as_str(), &alloc);
            map.insert(WireString::from_str_in("reset", alloc), Value::Bool(*reset));
            if let Some(ed) = edition {
                put_str(&mut map, "edition", ed.as_str(), &alloc);
            }
            put_str(&mut map, "format", format.as_str(), &alloc);
        }
        SessionRequest::Reset => put_str(&mut map, "op", "reset", &alloc),
        SessionRequest::Close => put_str(&mut map, "op", "close", &alloc),
        SessionRequest::Ping => put_str(&mut map, "op", "ping", &alloc),
    }
    match to_string_in(&Value::Map(map), JsonWriteOptions::COMPACT, alloc) {
        Ok(s) => {
            if s.as_str().len() > MAX_SESSION_FRAME_BYTES {
                return Err(CompactString::from_str(
                    "encoded session request exceeds MAX_SESSION_FRAME_BYTES",
                ));
            }
            Ok(CompactString::from_str(s.as_str()))
        }
        Err(err) => Err(CompactString::from_str(
            blaze_own::format_in!(alloc, "cannot encode session request: {err}").as_str(),
        )),
    }
}

/// Strictly decode one [`SessionRequest`] JSON frame (refusing oversized frames & unknown fields).
pub fn decode_session_request(
    frame: &[u8],
) -> Result<SessionRequest, CompactString> using alloc: Alloc<'_> {
    let frame = session_line(frame)?;
    let val = read_frame(frame, 1).map_err(|err| {
        CompactString::from_str(blaze_own::format_in!(alloc, "{err}").as_str())
    })?;
    let cursor = Cursor::root(&val, alloc);
    let mut built: Option<SessionRequest> = None;
    let parsed: Result<(), ShapeError<Alloc<'_>>> = cursor.fields(|f| {
        let req = match f.cursor("op")?.one_of(&["eval", "reset", "close", "ping"])? {
            0 => {
                let source = f.cursor("code")?;
                let code = source.text()?;
                validate_session_code(code).map_err(|msg| source.invalid("code", &msg))?;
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
                        _ => return Err(c.invalid("format", &"unknown output format")),
                    },
                    None => OutputFormat::Tab,
                };
                SessionRequest::Eval {
                    code: CompactString::from_str(code),
                    reset,
                    edition,
                    format,
                }
            }
            1 => SessionRequest::Reset,
            2 => SessionRequest::Close,
            3 => SessionRequest::Ping,
            _ => return Err(cursor.invalid("op", &"unknown session operation")),
        };
        if let Some(old) = replace_linear(&mut built, Some(req)) {
            old.free();
        }
        Ok(())
    });
    match parsed {
        Ok(()) => built.ok_or_else(|| CompactString::from_str("session request was not decoded")),
        Err(err) => {
            if let Some(req) = built {
                req.free();
            }
            let rendered = blaze_own::format_in!(alloc, "{err}");
            Err(CompactString::from_str(rendered.as_str()))
        }
    }
}

/// Encode a [`SessionReply`] as one single-line deterministic compact JSON frame, enforcing
/// [`MAX_SESSION_FRAME_BYTES`].
pub fn encode_session_reply(
    reply: &SessionReply,
) -> Result<CompactString, CompactString> using alloc: Alloc<'_> {
    let mut map = Map::new_in(alloc);
    match reply {
        SessionReply::Eval(resp) => {
            if resp.diagnostics.len() > MAX_SESSION_DIAGNOSTICS {
                return Err(CompactString::from_str("too many session diagnostics"));
            }
            // Budget escaped payloads before serialization. The final check also counts keys.
            let mut left = MAX_SESSION_FRAME_BYTES;
            let mut charge = |s: &CompactString| {
                if !charge_text(s.as_str(), &mut left) {
                    return Err(CompactString::from_str("session response exceeds MAX_SESSION_FRAME_BYTES"));
                }
                Ok::<(), CompactString>(())
            };
            charge(&resp.stdout)?;
            charge(&resp.stderr)?;
            if let Some(value) = &resp.value {
                charge(value)?;
            }
            for diag in resp.diagnostics.iter() {
                charge(&diag.message)?;
                if let Some(code) = &diag.code {
                    charge(code)?;
                }
                if let Some(file) = &diag.file {
                    charge(file)?;
                }
            }
            put_str(&mut map, "kind", "eval", &alloc);
            map.insert(WireString::from_str_in("response", alloc), resp.to_value(alloc));
        }
        SessionReply::Pong { turn, bindings, items, idle_secs } => {
            put_str(&mut map, "kind", "pong", &alloc);
            map.insert(WireString::from_str_in("turn", alloc), Value::Int(Int::from_u64(*turn)));
            map.insert(
                WireString::from_str_in("bindings", alloc),
                Value::Int(Int::from_u64(*bindings)),
            );
            map.insert(WireString::from_str_in("items", alloc), Value::Int(Int::from_u64(*items)));
            map.insert(
                WireString::from_str_in("idle_secs", alloc),
                Value::Int(Int::from_u64(*idle_secs)),
            );
        }
        SessionReply::Closed => put_str(&mut map, "kind", "closed", &alloc),
        SessionReply::Error(msg) => {
            let mut left = MAX_SESSION_FRAME_BYTES;
            if !charge_text(msg.as_str(), &mut left) {
                return Err(CompactString::from_str("session error exceeds MAX_SESSION_FRAME_BYTES"));
            }
            put_str(&mut map, "kind", "error", &alloc);
            put_str(&mut map, "message", msg.as_str(), &alloc);
        }
    }
    match to_string_in(&Value::Map(map), JsonWriteOptions::COMPACT, alloc) {
        Ok(s) => {
            if s.as_str().len() > MAX_SESSION_FRAME_BYTES {
                return Err(CompactString::from_str(
                    "encoded session reply exceeds MAX_SESSION_FRAME_BYTES",
                ));
            }
            Ok(CompactString::from_str(s.as_str()))
        }
        Err(err) => Err(CompactString::from_str(
            blaze_own::format_in!(alloc, "cannot encode session reply: {err}").as_str(),
        )),
    }
}

/// Strictly decode one [`SessionReply`] JSON frame.
pub fn decode_session_reply(
    frame: &[u8],
) -> Result<SessionReply, CompactString> using alloc: Alloc<'_> {
    let frame = session_line(frame)?;
    let val = read_frame(frame, 4).map_err(|err| {
        CompactString::from_str(blaze_own::format_in!(alloc, "{err}").as_str())
    })?;
    let cursor = Cursor::root(&val, alloc);
    let mut built: Option<SessionReply> = None;
    let parsed: Result<(), ShapeError<Alloc<'_>>> = cursor.fields(|f| {
        let reply = match f.cursor("kind")?.one_of(&["eval", "pong", "closed", "error"])? {
            0 => {
                let rc = f.cursor("response")?;
                SessionReply::Eval(decode_eval_response(&rc)?)
            }
            1 => SessionReply::Pong {
                turn: f.take("turn")?,
                bindings: f.take("bindings")?,
                items: f.take("items")?,
                idle_secs: f.take("idle_secs")?,
            },
            2 => SessionReply::Closed,
            3 => {
                let msg = f.cursor("message")?.text()?;
                SessionReply::Error(CompactString::from_str(msg))
            }
            _ => return Err(cursor.invalid("kind", &"unknown session reply kind")),
        };
        if let Some(old) = replace_linear(&mut built, Some(reply)) {
            old.free();
        }
        Ok(())
    });
    match parsed {
        Ok(()) => built.ok_or_else(|| CompactString::from_str("session reply was not decoded")),
        Err(err) => {
            if let Some(reply) = built {
                reply.free();
            }
            let rendered = blaze_own::format_in!(alloc, "{err}");
            Err(CompactString::from_str(rendered.as_str()))
        }
    }
}

fn put_str<B: Allocator + Clone>(map: &mut Map<B>, key: &str, val: &str, alloc: &B) {
    map.insert(
        WireString::from_str_in(key, alloc.clone()),
        Value::Text(WireString::from_str_in(val, alloc.clone())),
    );
}
