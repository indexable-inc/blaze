//! Opt-in client for the organization's ix Code DB (`POST /_codedb/v1/orgs/{org}/exec`).
//!
//! Every Code DB query evaluates a raw Blaze REPL expression through the single `/exec` endpoint,
//! defaulting to compact `blaze-tab` output with `--json` negotiating structured JSON via both
//! `Accept: application/json` and `"format":"json"`.

use core::fmt;

use blaze_cli_spec::blaze_app::BLAZE_APP;
use blaze_own::cap::String as CapString;
use blaze_own::{Alloc, Erased, Heap, SharedAlloc, Vec};
use blaze_report::Severity;
use blaze_report::frame::{self, Caps, Choice, FixBox, FixOption};
use bstd::Cx;
use bstd::args::Args;
use bstd::cli::{ParseOutcome, parse_in};
use bstd::data::Int;
use bstd::entry::Status;
use bstd::env::Env;
use bstd::fs::Fs;
use bstd::json::{Event, Limits, Reader, Str, StreamError, Writer};
use bstd::mem::{Bytes, Frame};
use bstd::out::Out;

use crate::CliError;
use crate::auth_command::{RedactedToken, resolve_opt_in_code_db_auth};
use crate::checkout::{Checkout, checkout};
use crate::guarded::{Guarded, Scratch, format_into, format_scratch, guard};

const MAX_RESPONSE_BYTES: u32 = 8 * 1024 * 1024;
const MAX_ERROR_BODY_BYTES: usize = 64 * 1024;
/// Matches ix `host_core::MAX_EXEC_EXPR_BYTES` (32 KiB).
const MAX_EXEC_EXPR_BYTES: usize = 32 * 1024;
const MAX_EXEC_EXPR_BYTES_U64: u64 = 32 * 1024;
/// Matches ix `host_core::MAX_EXEC_FUEL`.
const MAX_EXEC_FUEL: u64 = 100_000;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ExecOutputFormat {
    BlazeTab,
    Json,
}

impl ExecOutputFormat {
    const fn wire_name(self) -> &'static str {
        match self {
            Self::BlazeTab => "blaze-tab",
            Self::Json => "json",
        }
    }

    #[cfg(any(feature = "fetch", test))]
    const fn accept_header(self) -> &'static str {
        match self {
            Self::BlazeTab => "text/tab-separated-values",
            Self::Json => "application/json",
        }
    }
}

struct ExecRequestSpec<'a> {
    expr: &'a str,
    format: ExecOutputFormat,
    fuel: Option<u64>,
    branch: Option<&'a str>,
    snap_id: Option<&'a str>,
}

fn is_valid_branch_name(branch: &str) -> bool {
    !branch.is_empty()
        && branch.len() <= 128
        && !branch.starts_with('/')
        && !branch.ends_with('/')
        && !branch.contains("..")
        && branch
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'-' | b'_' | b'/' | b'.'))
}

fn is_valid_snap_id(hex: &str) -> bool {
    hex.len() == 64
        && hex.bytes().all(|b| b.is_ascii_hexdigit())
        && !hex.bytes().all(|b| b == b'0')
}

fn encode_exec_body(
    spec: &ExecRequestSpec<'_>,
    mut writer: Writer<'_, Alloc<'_>, Alloc<'_>>,
) -> Result<(), StreamError> {
    // Emit in compact key order, borrowing the request text directly.
    writer.event(&Event::StartMap)?;
    if let Some(branch) = spec.branch {
        writer.event(&Event::Key(Str::plain("branch")))?;
        writer.event(&Event::Text(Str::plain(branch)))?;
    }
    writer.event(&Event::Key(Str::plain("expr")))?;
    writer.event(&Event::Text(Str::plain(spec.expr)))?;
    writer.event(&Event::Key(Str::plain("format")))?;
    writer.event(&Event::Text(Str::plain(spec.format.wire_name())))?;
    if let Some(fuel) = spec.fuel {
        writer.event(&Event::Key(Str::plain("fuel")))?;
        writer.event(&Event::Int(Int::from_u64(fuel)))?;
    }
    if let Some(snap_id) = spec.snap_id {
        writer.event(&Event::Key(Str::plain("snap_id")))?;
        writer.event(&Event::Text(Str::plain(snap_id)))?;
    }
    writer.event(&Event::EndMap)?;
    writer.finish()
}

struct CodeDbQueryRequest<'a> {
    url: &'a str,
    body: &'a str,
    format: ExecOutputFormat,
    token: RedactedToken,
}

#[cfg(any(feature = "fetch", test))]
impl CodeDbQueryRequest<'_> {
    fn url(&self) -> &str {
        self.url
    }

    fn body(&self) -> &str {
        self.body
    }

    fn accept_header(&self) -> &'static str {
        self.format.accept_header()
    }

    #[cfg(feature = "fetch")]
    fn to_http(&self, alloc: SharedAlloc<'static>) -> Result<blaze_http::Request<'static>, QueryTransportError> {
        use blaze_http::{Method, Request};
        use blaze_own::String;

        let failed = QueryTransportError::RequestFailed;
        let authorization = self.token.authorization_header().map_err(|_| failed)?;
        let value = authorization.as_str().strip_prefix("Authorization: ").ok_or(failed)?;
        let mut headers = Vec::with_capacity_in(3, alloc);
        for (name, value) in [
            ("Content-Type", "application/json"),
            ("Accept", self.accept_header()),
            ("Authorization", value),
        ] {
            headers.push((String::from_str_in(name, alloc), String::from_str_in(value, alloc)));
        }
        Ok(Request {
            method: Method::Post,
            url: String::from_str_in(self.url(), alloc),
            range: None,
            headers,
            body: Vec::from_slice_in(self.body().as_bytes(), alloc),
            gzip: false,
            most: u64::from(MAX_RESPONSE_BYTES),
            https_only: true,
        })
    }
}

impl fmt::Display for CodeDbQueryRequest<'_> {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        out.write_str("Code DB request [REDACTED]")
    }
}

impl fmt::Debug for CodeDbQueryRequest<'_> {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, out)
    }
}

#[derive(Clone, Copy, Debug)]
enum QueryTransportError {
    #[cfg(any(feature = "fetch", test))]
    RequestFailed,
    #[cfg(any(feature = "fetch", test))]
    TimedOut,
    #[cfg(not(feature = "fetch"))]
    FetchUnavailable,
}

impl fmt::Display for QueryTransportError {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            #[cfg(any(feature = "fetch", test))]
            Self::RequestFailed => out.write_str("could not complete the Code DB request"),
            #[cfg(any(feature = "fetch", test))]
            Self::TimedOut => out.write_str("Code DB request timed out"),
            #[cfg(not(feature = "fetch"))]
            Self::FetchUnavailable => out.write_str("this Blaze binary was built without HTTP fetch support"),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ResponseWireFormat {
    BlazeTab,
    Json,
    #[cfg(any(feature = "fetch", test))]
    Other,
}

#[cfg(any(feature = "fetch", test))]
fn classify_response_headers<S: AsRef<str>>(headers: &[(S, S)]) -> ResponseWireFormat {
    let mut content_type: Option<&str> = None;
    let mut blaze_format: Option<&str> = None;
    for (name, value) in headers {
        let name = name.as_ref();
        let value = value.as_ref().trim();
        if name.eq_ignore_ascii_case("content-type") {
            content_type = Some(value);
        } else if name.eq_ignore_ascii_case("x-blaze-format") {
            blaze_format = Some(value);
        }
    }
    let media_type = content_type
        .map(|ct| ct.split(';').next().unwrap_or(ct).trim())
        .unwrap_or("");
    if media_type.eq_ignore_ascii_case("text/tab-separated-values")
        && blaze_format.is_some_and(|fmt| fmt.eq_ignore_ascii_case("blaze-tab"))
    {
        ResponseWireFormat::BlazeTab
    } else if media_type.eq_ignore_ascii_case("application/json") {
        ResponseWireFormat::Json
    } else {
        ResponseWireFormat::Other
    }
}

type ResponseBytes = Vec<u8, SharedAlloc<'static>>;

struct CodeDbHttpResponse {
    status: u16,
    wire_format: ResponseWireFormat,
    body: ResponseBytes,
}

trait CodeDbQueryTransport {
    fn post(
        &mut self,
        cx: &Cx,
        request: &CodeDbQueryRequest<'_>,
    ) -> Result<CodeDbHttpResponse, QueryTransportError>;
}

trait QueryStdin {
    fn read(&mut self, out: &mut CapString) -> Result<(), CliError> using alloc: Alloc<'_>;
}

struct HostQueryStdin;

impl QueryStdin for HostQueryStdin {
    fn read(&mut self, out: &mut CapString) -> Result<(), CliError> using alloc: Alloc<'_> {
        use std::io::Read as _;

        let stdin = std::io::stdin();
        let mut locked = stdin.lock().take(MAX_EXEC_EXPR_BYTES_U64 + 1);
        let mut bytes = Scratch::new();
        let mut chunk = [0u8; 4096];
        loop {
            let n = locked.read(&mut chunk).map_err(|_| CliError::Text {
                what: "blaze query: failed reading expression from stdin",
            })?;
            if n == 0 {
                break;
            }
            let Some(slice) = chunk.get(..n) else {
                return Err(CliError::Text {
                    what: "blaze query: failed reading expression from stdin",
                });
            };
            bytes.extend_from_slice(slice);
            if bytes.len() > MAX_EXEC_EXPR_BYTES {
                return Err(CliError::Usage(
                    "blaze query: stdin expression exceeds the 32 KiB Code DB expression limit",
                ));
            }
        }
        let text = core::str::from_utf8(bytes.as_slice()).map_err(|_| CliError::Text {
            what: "blaze query: stdin expression is not valid UTF-8",
        })?;
        out.push_str(text);
        Ok(())
    }
}

struct HttpCodeDbQueryTransport {
    #[cfg(feature = "fetch")]
    heap: &'static Heap,
}

impl CodeDbQueryTransport for HttpCodeDbQueryTransport {
    fn post(
        &mut self,
        cx: &Cx,
        request: &CodeDbQueryRequest<'_>,
    ) -> Result<CodeDbHttpResponse, QueryTransportError> {
        #[cfg(not(feature = "fetch"))]
        {
            let _ = (cx, &request.url, &request.body, request.format);
            Err(QueryTransportError::FetchUnavailable)
        }
        #[cfg(feature = "fetch")]
        {
            use blaze_http::driver::{Fetched, Handle};
            use blaze_http::{Client, Config, ConfigOpts};
            use core::time::Duration;

            const TIMEOUT: Duration = Duration::from_secs(30);
            let failed = QueryTransportError::RequestFailed;
            let bound = cx.bound();
            let timeout = bound.remaining(TIMEOUT).map_err(|_| QueryTransportError::TimedOut)?;
            let shared = self.heap.shared();
            let wire = request.to_http(shared)?;
            let places = blaze_http::roots::Places { cert_file: None, cert_dir: None };
            let tls = blaze_http::roots::system(places, self.heap.alloc()).map_err(|_| failed)?;
            let mut config = Config::new(ConfigOpts { tls, user_agent: "blaze-query", timeout, alloc: shared });
            config.redirects = 0;
            let handle = Handle::spawn(Client::new(config), 1).map_err(|_| failed)?;
            let (tx, rx) = blaze_core::chan::unbounded();
            handle.fetch(wire, timeout, 0, &tx);
            drop(tx);
            let wait = bound.remaining(TIMEOUT).map_err(|_| QueryTransportError::TimedOut)?;
            match blaze_http::mailbox::answer("Code DB query", &rx, wait) {
                Ok(Some((0, Fetched::Answered { status, headers, body, .. }))) => {
                    let wire_format = classify_response_headers(headers.as_slice());
                    Ok(CodeDbHttpResponse { status, wire_format, body })
                }
                Ok(Some((0, Fetched::TimedOut))) | Err(_) => Err(QueryTransportError::TimedOut),
                Ok(_) => Err(failed),
            }
        }
    }
}

fn has_unsafe_control(text: &str) -> bool {
    text.chars().any(|ch| ch.is_control() && !matches!(ch, '\t' | '\r' | '\n'))
}

fn has_unsafe_tab_control(text: &str) -> bool {
    text.chars().any(|ch| ch.is_control() && !matches!(ch, '\t' | '\n'))
}

fn sanitize_single_line<'a>(raw: &str) -> Option<Guarded<'a, CapString>> using alloc: Alloc<'a> {
    if has_unsafe_control(raw) {
        return None;
    }
    let mut out = guard(CapString::with_capacity(raw.len()), alloc);
    let mut prev_ws = false;
    for ch in raw.chars() {
        if matches!(ch, '\r' | '\n' | '\t') {
            if !prev_ws && !out.0.is_empty() {
                out.0.push(' ');
                prev_ws = true;
            }
        } else {
            out.0.push(ch);
            prev_ws = false;
        }
    }
    let len = out.0.as_str().trim_end_matches(' ').len();
    out.0.truncate(len);
    (len != 0).then_some(out)
}

fn validate_ok_response<'a>(
    bytes: &'a [u8],
    format: ExecOutputFormat,
    wire_format: ResponseWireFormat,
    token: &RedactedToken,
    alloc: Alloc<'_>,
) -> Result<&'a str, &'static str> {
    let invalid_tab = "Code DB returned an invalid or unsafe blaze-tab response";
    let invalid_json = "Code DB returned an invalid or unsafe JSON response";
    let most_bytes = usize::try_from(MAX_RESPONSE_BYTES).map_err(|_| match format {
        ExecOutputFormat::BlazeTab => invalid_tab,
        ExecOutputFormat::Json => invalid_json,
    })?;

    match format {
        ExecOutputFormat::BlazeTab => {
            if wire_format != ResponseWireFormat::BlazeTab || bytes.len() > most_bytes {
                return Err(invalid_tab);
            }
            let text = core::str::from_utf8(bytes).map_err(|_| invalid_tab)?;
            if token.appears_in(text) || has_unsafe_tab_control(text) {
                return Err(invalid_tab);
            }
            Ok(text)
        }
        ExecOutputFormat::Json => {
            if wire_format != ResponseWireFormat::Json {
                return Err(invalid_json);
            }
            let limits = Limits { most_bytes, ..Limits::DEFAULT };
            let mut reader = Reader::new_in(bytes, limits, alloc).map_err(|_| invalid_json)?;
            let text = reader.text();
            if token.appears_in(text) || has_unsafe_control(text) {
                return Err(invalid_json);
            }
            let Some(first) = reader.next().map_err(|_| invalid_json)? else {
                return Err(invalid_json);
            };
            if !matches!(first.event, Event::StartMap) {
                return Err(invalid_json);
            }
            let mut depth: usize = 1;
            let mut pending_ok = false;
            let mut saw_ok_true = false;
            // Str::decode_into takes the JSON crate's allocator-backed output buffer.
            let mut decoded = blaze_own::String::new_in(alloc);
            while let Some(item) = reader.next().map_err(|_| invalid_json)? {
                match item.event {
                    Event::StartMap | Event::StartList => {
                        depth = depth.saturating_add(1);
                        pending_ok = false;
                    }
                    Event::EndMap | Event::EndList => {
                        depth = depth.saturating_sub(1);
                        pending_ok = false;
                    }
                    Event::Key(value) => {
                        decoded.clear();
                        value.decode_into(&mut decoded);
                        if token.appears_in(decoded.as_str()) || has_unsafe_control(decoded.as_str()) {
                            return Err(invalid_json);
                        }
                        pending_ok = depth == 1 && decoded.as_str() == "ok";
                    }
                    Event::Text(value) => {
                        if value.has_escapes() {
                            decoded.clear();
                            value.decode_into(&mut decoded);
                            if token.appears_in(decoded.as_str()) || has_unsafe_control(decoded.as_str()) {
                                return Err(invalid_json);
                            }
                        }
                        pending_ok = false;
                    }
                    Event::Bool(flag) => {
                        if depth == 1 && pending_ok {
                            if !flag {
                                return Err(invalid_json);
                            }
                            saw_ok_true = true;
                        }
                        pending_ok = false;
                    }
                    Event::Null | Event::Int(_) | Event::Float(_) => {
                        if depth == 1 && pending_ok {
                            return Err(invalid_json);
                        }
                        pending_ok = false;
                    }
                }
            }
            if !saw_ok_true {
                return Err(invalid_json);
            }
            Ok(text)
        }
    }
}

struct ServerError<'a> {
    code: Option<Guarded<'a, CapString>>,
    detail: Option<Guarded<'a, CapString>>,
}

fn parse_server_error<'a>(
    bytes: &[u8],
    token: &RedactedToken,
) -> ServerError<'a> using alloc: Alloc<'a> {
    let empty = || ServerError { code: None, detail: None };
    let limits = Limits { most_bytes: MAX_ERROR_BODY_BYTES, ..Limits::DEFAULT };
    let Ok(mut reader) = Reader::new_in(bytes, limits, alloc) else {
        return empty();
    };
    if token.appears_in(reader.text()) {
        return empty();
    }
    let Ok(Some(first)) = reader.next() else {
        return empty();
    };
    if !matches!(first.event, Event::StartMap) {
        return empty();
    }

    #[derive(Clone, Copy)]
    enum Field {
        None,
        Error,
        Detail,
    }

    let mut depth: usize = 1;
    let mut pending = Field::None;
    let mut code = None;
    let mut detail = None;
    let mut decoded = blaze_own::String::new_in(alloc);

    loop {
        let item = match reader.next() {
            Ok(Some(item)) => item,
            Ok(None) => break,
            Err(_) => return empty(),
        };
        match item.event {
            Event::StartMap | Event::StartList => {
                depth = depth.saturating_add(1);
                pending = Field::None;
            }
            Event::EndMap | Event::EndList => {
                depth = depth.saturating_sub(1);
                pending = Field::None;
            }
            Event::Key(key) if depth == 1 => {
                decoded.clear();
                key.decode_into(&mut decoded);
                if token.appears_in(decoded.as_str()) {
                    return empty();
                }
                pending = match decoded.as_str() {
                    "error" => Field::Error,
                    "detail" => Field::Detail,
                    _ => Field::None,
                };
            }
            Event::Text(value) if depth == 1 => {
                decoded.clear();
                value.decode_into(&mut decoded);
                if token.appears_in(decoded.as_str()) {
                    return empty();
                }
                if !decoded.is_empty() {
                    match pending {
                        Field::Error
                            if code.is_none()
                                && !decoded.chars().any(char::is_control) =>
                        {
                            code = Some(guard(CapString::from_str(decoded.as_str()), alloc));
                        }
                        Field::Detail if detail.is_none() => {
                            detail = sanitize_single_line(decoded.as_str());
                        }
                        _ => {}
                    }
                }
                pending = Field::None;
            }
            Event::Key(value) | Event::Text(value) => {
                decoded.clear();
                value.decode_into(&mut decoded);
                if token.appears_in(decoded.as_str()) {
                    return empty();
                }
                pending = Field::None;
            }
            Event::Null | Event::Bool(_) | Event::Int(_) | Event::Float(_) => {
                pending = Field::None;
            }
        }
    }
    ServerError { code, detail }
}

fn format_http_error<'a>(
    status: u16,
    body: &[u8],
    org: &str,
    token: &RedactedToken,
) -> Guarded<'a, CapString> using alloc: Alloc<'a> {
    let err = parse_server_error(body, token);
    let code = err.code.as_ref().map(|s| s.0.as_str());
    let detail = err.detail.as_ref().map(|s| s.0.as_str());
    let safe_org = if token.appears_in(org) { "[REDACTED]" } else { org };
    let mut rendered = guard(CapString::new(), alloc);
    let msg = &mut rendered.0;
    match (status, code) {
        (401, _) => {
            msg.push_str("blaze query: authentication failed (HTTP 401");
            if let Some(code) = code {
                format_into(msg, format_args!(" {code}"));
            }
            msg.push(')');
            if let Some(detail) = detail {
                format_into(msg, format_args!(": {detail}"));
            }
            msg.push_str(". Run blaze login --org '<ORG>' --url '<CODE_DB_URL>' --token '<TOKEN>' or refresh BLAZE_TOKEN.");
        }
        (403, Some("InsufficientScope")) => {
            msg.push_str("blaze query: forbidden (HTTP 403 InsufficientScope)");
            if let Some(detail) = detail {
                format_into(msg, format_args!(": {detail}"));
            }
            msg.push_str(". Write operations require a token with Scope::Deploy; re-authenticate with a deploy-scoped token or run a read-only query.");
        }
        (403, Some("CrossTenantAccessDenied")) => {
            format_into(
                msg,
                format_args!("blaze query: forbidden for organization '{safe_org}' (HTTP 403 CrossTenantAccessDenied)"),
            );
            if let Some(detail) = detail {
                format_into(msg, format_args!(": {detail}"));
            }
            msg.push_str(". Your token is not authorized for this organization; verify BLAZE_CODE_DB_URL or run blaze login for the target org.");
        }
        (403, _) => {
            msg.push_str("blaze query: access denied (HTTP 403");
            if let Some(code) = code {
                format_into(msg, format_args!(" {code}"));
            }
            msg.push(')');
            if let Some(detail) = detail {
                format_into(msg, format_args!(": {detail}"));
            }
            msg.push_str(". Verify your organization and token scopes with blaze login.");
        }
        (422, Some("FuelExhausted")) => {
            msg.push_str("blaze query: query exceeded deterministic execution fuel (HTTP 422 FuelExhausted)");
            if let Some(detail) = detail {
                format_into(msg, format_args!(": {detail}"));
            }
            format_into(
                msg,
                format_args!(". Narrow the query with .where(...) or .take(N), or raise --fuel <N> (max {MAX_EXEC_FUEL})."),
            );
        }
        (422, Some("ExecRowLimitExceeded")) => {
            msg.push_str("blaze query: query exceeded maximum result rows (HTTP 422 ExecRowLimitExceeded)");
            if let Some(detail) = detail {
                format_into(msg, format_args!(": {detail}"));
            }
            msg.push_str(". Filter or cap rows with .where(...) or .take(N).");
        }
        (422, _) => {
            msg.push_str("blaze query: query rejected (HTTP 422");
            if let Some(code) = code {
                format_into(msg, format_args!(" {code}"));
            }
            msg.push(')');
            if let Some(detail) = detail {
                format_into(msg, format_args!(": {detail}"));
            }
            format_into(
                msg,
                format_args!(". Narrow the expression or adjust --fuel <N> (max {MAX_EXEC_FUEL})."),
            );
        }
        (status, _) => {
            format_into(msg, format_args!("blaze query: Code DB returned HTTP {status}"));
            if let Some(code) = code {
                format_into(msg, format_args!(" ({code})"));
            }
            if let Some(detail) = detail {
                format_into(msg, format_args!(": {detail}"));
            }
        }
    }
    rendered
}

fn read_script_file(
    cx: &Cx,
    fs: &Fs,
    raw_path: &str,
    token: &RedactedToken,
    frame: &Frame,
    out: &mut CapString,
) -> Result<(), CliError> using alloc: Alloc<'_> {
    if raw_path.chars().any(char::is_control) {
        return Err(CliError::Usage(
            "blaze query: --file path must not contain control characters",
        ));
    }
    if token.appears_in(raw_path) {
        return Err(CliError::Usage("blaze query: invalid --file path"));
    }
    let path = match checkout(Some(raw_path), alloc).map_err(CliError::Path)? {
        Checkout::Under(path) => path,
        Checkout::Here => {
            return Err(CliError::Usage(
                "blaze query: --file must name a script file, not a directory",
            ));
        }
    };
    if token.appears_in(path.as_str()) {
        return Err(CliError::Usage("blaze query: invalid --file path"));
    }
    let mut bytes = Bytes::new_in(frame, "blaze query script");
    let _ = fs
        .root()
        .read_range_confined(cx, &path, 0, MAX_EXEC_EXPR_BYTES + 1, &mut bytes)
        .map_err(CliError::Fs)?;
    if bytes.as_slice().len() > MAX_EXEC_EXPR_BYTES {
        return Err(CliError::Usage(
            "blaze query: script file exceeds the 32 KiB Code DB expression limit",
        ));
    }
    let text = core::str::from_utf8(bytes.as_slice()).map_err(|_| CliError::Text {
        what: "blaze query: script file is not valid UTF-8",
    })?;
    out.push_str(text);
    Ok(())
}

fn login_fix(cx: &Cx, out: &Out, caps: Caps, alloc: Alloc<'_>) -> Result<Status, CliError> {
    let mut rendered = crate::guarded::guard(blaze_own::cap::String::new(), alloc);
    with alloc = alloc {
        frame::message(
            &mut rendered.0,
            Severity::Error,
            "Semantic queries require blaze login to connect to your organization's ix Code DB",
            &[
                "Runs Blaze REPL queries (sigs, callers, search/FM-Index, context, entropy, drift, topology, failed_txs) via /_codedb/v1/orgs/{org}/exec.",
            ],
            caps,
        );
        frame::fix_box(
            &mut rendered.0,
            &FixBox {
                title: "Connect to ix Code DB",
                options: &[
                    FixOption {
                        label: "Save credentials",
                        file_hint: "",
                        command: "blaze login --org '<ORG>' --url '<CODE_DB_URL>' --token '<TOKEN>'",
                        code_lines: &[],
                    },
                    FixOption {
                        label: "Run once",
                        file_hint: "",
                        command: "BLAZE_CODE_DB_URL='<URL>/orgs/<ORG>' BLAZE_TOKEN='<TOKEN>' blaze query 'callers(\"main\")'",
                        code_lines: &[],
                    },
                ],
            },
            caps,
        );
    }
    out.write_all(cx, rendered.as_bytes())?;
    Ok(Status::FAILED)
}

pub(crate) fn command(
    cx: &Cx,
    args: &Args,
    fs: &Fs,
    env: Option<&Env>,
    out: &Out,
    heap: &'static Heap,
) -> Result<Status, CliError> {
    #[cfg(not(feature = "fetch"))]
    let _ = heap;
    let mut transport = HttpCodeDbQueryTransport {
        #[cfg(feature = "fetch")]
        heap,
    };
    let mut stdin = HostQueryStdin;
    command_with_transport_and_stdin(cx, args, fs, env, out, &mut transport, &mut stdin)
}

fn command_with_transport_and_stdin(
    cx: &Cx,
    args: &Args,
    fs: &Fs,
    env: Option<&Env>,
    out: &Out,
    transport: &mut impl CodeDbQueryTransport,
    stdin: &mut impl QueryStdin,
) -> Result<Status, CliError> {
    let frame = cx.frame();
    let erased = Erased::new(frame);
    let alloc = erased.handle();
    let argv = with alloc = alloc {
        let mut argv = Scratch::with_capacity(args.len().saturating_sub(1));
        argv.extend_from_iter(args.each().skip(1));
        argv
    };
    let parsed = match parse_in(&BLAZE_APP, argv.as_slice(), alloc) {
        Ok(ParseOutcome::Matched(matched)) => matched,
        Ok(ParseOutcome::Help { .. } | ParseOutcome::Version { .. }) => return Ok(Status::OK),
        Err(_) => return Err(CliError::Usage("invalid blaze query arguments; see blaze query --help")),
    };
    let Some(resolved) = resolve_opt_in_code_db_auth(cx, fs, env, None, frame)? else {
        return login_fix(cx, out, crate::print::report_caps(env, out, Choice::Auto)?, alloc);
    };
    let (Some(org), Some(token)) = (resolved.endpoint.mode.org_id_str(), resolved.bearer_token) else {
        return login_fix(cx, out, crate::print::report_caps(env, out, Choice::Auto)?, alloc);
    };
    let origin = resolved.endpoint.origin_str();
    if !origin.starts_with("https://") {
        return Err(CliError::Usage("blaze query: the Code DB endpoint must use HTTPS"));
    }

    let inline_expr = parsed.positional(0);
    let file_opt = parsed.opt("file");
    if inline_expr.is_some() && file_opt.is_some() {
        return Err(CliError::Usage(
            "blaze query: pass an inline expression or --file, not both",
        ));
    }

    let mut raw_expr = guard(CapString::new(), alloc);
    let expr = match (inline_expr, file_opt) {
        (Some("-"), None) | (None, Some("-")) | (None, None) => {
            with alloc = alloc { stdin.read(&mut raw_expr.0)?; }
            raw_expr.0.as_str()
        }
        (Some(expr), None) => {
            if expr.len() > MAX_EXEC_EXPR_BYTES {
                return Err(CliError::Usage(
                    "blaze query: expression exceeds the 32 KiB Code DB limit",
                ));
            }
            expr
        }
        (None, Some(path)) => {
            with alloc = alloc { read_script_file(cx, fs, path, &token, frame, &mut raw_expr.0)?; }
            raw_expr.0.as_str()
        }
        (Some(_), Some(_)) => {
            return Err(CliError::Usage(
                "blaze query: pass an inline expression or --file, not both",
            ));
        }
    };
    let expr = expr.trim();
    if expr.is_empty() {
        return Err(CliError::Usage(
            "blaze query: expression must not be empty (pass a Blaze REPL expression, --file <path>, or pipe via stdin)",
        ));
    }
    if expr.len() > MAX_EXEC_EXPR_BYTES {
        return Err(CliError::Usage(
            "blaze query: expression exceeds the 32 KiB Code DB limit",
        ));
    }

    let format = if parsed.flag("json") {
        ExecOutputFormat::Json
    } else {
        ExecOutputFormat::BlazeTab
    };

    let fuel = parsed
        .opt_parse::<u64>("fuel")
        .map_err(|_| CliError::Usage("blaze query: --fuel must be an integer between 1 and 100000"))?;
    if let Some(limit) = fuel
        && (limit == 0 || limit > MAX_EXEC_FUEL)
    {
        return Err(CliError::Usage(
            "blaze query: --fuel must be an integer between 1 and 100000",
        ));
    }

    let branch = parsed.opt("branch");
    if let Some(name) = branch
        && !is_valid_branch_name(name)
    {
        return Err(CliError::Usage("blaze query: invalid --branch name"));
    }

    let snap_id = parsed.opt("snap-id");
    if let Some(hex) = snap_id
        && !is_valid_snap_id(hex)
    {
        return Err(CliError::Usage(
            "blaze query: --snap-id must be a non-zero 64-character hex BLAKE3 digest",
        ));
    }

    let mut body = blaze_own::String::with_capacity_in(expr.len(), alloc);
    encode_exec_body(
        &ExecRequestSpec { expr, format, fuel, branch, snap_id },
        Writer::new_in(&mut body, alloc),
    )
    .map_err(|_| CliError::Text { what: "blaze query: could not encode the request" })?;
    let url = format_scratch(alloc, format_args!("{origin}/_codedb/v1/orgs/{org}/exec"));
    let request = CodeDbQueryRequest { url: url.0.as_str(), body: body.as_str(), format, token };

    let reply = match transport.post(cx, &request) {
        Ok(reply) => reply,
        Err(error) => {
            out.line(cx, format_args!("blaze query: {error}"))?;
            return Ok(Status::FAILED);
        }
    };

    if reply.status != 200 {
        let rendered = with alloc = alloc {
            format_http_error(reply.status, reply.body.as_slice(), org, &request.token)
        };
        out.line(cx, rendered.0.as_str())?;
        return Ok(Status::FAILED);
    }

    match validate_ok_response(
        reply.body.as_slice(),
        format,
        reply.wire_format,
        &request.token,
        alloc,
    ) {
        Ok(text) => {
            out.write_all(cx, text.as_bytes())?;
            if !text.ends_with('\n') {
                out.write_all(cx, b"\n")?;
            }
            Ok(Status::OK)
        }
        Err(error) => {
            out.line(cx, format_args!("blaze query: {error}"))?;
            Ok(Status::FAILED)
        }
    }
}

#[cfg(test)]
#[path = "tests/query_command_tests.rs"]
mod tests;
