//! Opt-in client for the organization's ix Code DB (`POST /_codedb/v1/orgs/{org}/exec`).
//!
//! Every Code DB query evaluates a raw Blaze REPL expression through the single `/exec` endpoint,
//! defaulting to compact `blaze-tab` output with `--json` negotiating structured JSON via both
//! `Accept: application/json` and `"format":"json"`.

use core::fmt;

use blaze_own::cap::String as CapString;
use blaze_own::fixed::FixedString;
use blaze_own::{Alloc, Erased, Heap, SharedAlloc, Vec};
use blaze_report::Severity;
use blaze_report::frame::{self, Caps, Choice, FixBox, FixOption};
use bstd::Cx;
use bstd::args::Args;
use bstd::cli::ParseOutcome;
use bstd::data::Int;
use bstd::entry::Status;
use bstd::env::Env;
use bstd::fs::Fs;
use bstd::json::{Event, Limits, Reader, Str, StreamError, Writer};
use bstd::mem::{Bytes, Frame};
use bstd::out::Out;

use crate::CliError;
use blaze_tool_rt::auth::{AuthError, RedactedToken, resolve_opt_in_code_db_auth};
use blaze_tool_rt::checkout::{Checkout, checkout};
use blaze_tool_rt::cli_util::format_usage_text;
use blaze_tool_rt::guarded::{Guarded, format_into, format_scratch, guard};

const MAX_RESPONSE_BYTES: u32 = 8 * 1024 * 1024;
const MAX_ERROR_BODY_BYTES: usize = 64 * 1024;
/// Matches ix `host_core::MAX_EXEC_EXPR_BYTES` (32 KiB).
const MAX_EXEC_EXPR_BYTES: usize = 32 * 1024;
/// Matches ix `host_core::MAX_EXEC_FUEL`.
const MAX_EXEC_FUEL: u64 = 100_000;
/// Code DB table limit, excluding the blaze-tab header.
const MAX_EXEC_ROWS: usize = 8192;
const MAX_PATH_BYTES: usize = 4096;
const MAX_PATH_COMPONENTS: usize = 128;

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
    branch.len() <= 128
        && branch.split('/').all(|part| !part.is_empty() && part != ".")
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

    fn to_http(&self, alloc: SharedAlloc<'static>) -> Result<blaze_http::Request<'static>, QueryTransportError> {
        use blaze_http::{Method, Request};
        use blaze_own::String;

        let failed = QueryTransportError::RequestFailed;
        let authorization = self.token.authorization_header()
            .map_err(|err| QueryTransportError::detail(AuthError::Endpoint(err)))?;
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
    RequestFailed,
    TimedOut,
    Detail(FixedString<160>),
}

impl QueryTransportError {
    fn detail(err: impl fmt::Display) -> Self {
        Self::Detail(format_usage_text(&err))
    }
}

impl fmt::Display for QueryTransportError {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::RequestFailed => out.write_str("could not complete the Code DB request"),
            Self::TimedOut => out.write_str("Code DB request timed out"),
            Self::Detail(detail) => write!(out, "Code DB request failed: {detail}"),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ResponseWireFormat {
    BlazeTab,
    Json,
    Other,
}

fn classify_response_headers<S: AsRef<str>>(headers: &[(S, S)]) -> ResponseWireFormat {
    let mut content_type: Option<&str> = None;
    let mut blaze_format: Option<&str> = None;
    for (name, value) in headers {
        let name = name.as_ref();
        let value = value.as_ref().trim();
        if name.eq_ignore_ascii_case("content-type") {
            if content_type.replace(value).is_some() {
                return ResponseWireFormat::Other;
            }
        } else if name.eq_ignore_ascii_case("x-blaze-format") {
            if blaze_format.replace(value).is_some() {
                return ResponseWireFormat::Other;
            }
        }
    }
    let media_type = content_type
        .map(|ct| ct.split(';').next().unwrap_or(ct).trim())
        .unwrap_or("");
    if media_type.eq_ignore_ascii_case(ExecOutputFormat::BlazeTab.accept_header())
        && blaze_format.is_some_and(|fmt| fmt.eq_ignore_ascii_case(ExecOutputFormat::BlazeTab.wire_name()))
    {
        ResponseWireFormat::BlazeTab
    } else if media_type.eq_ignore_ascii_case(ExecOutputFormat::Json.accept_header())
        && blaze_format.map_or(true, |fmt| fmt.eq_ignore_ascii_case(ExecOutputFormat::Json.wire_name()))
    {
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

struct HostQueryStdin<'a> {
    cx: &'a Cx,
    input: Option<bstd::input::In>,
}

impl QueryStdin for HostQueryStdin<'_> {
    fn read(&mut self, out: &mut CapString) -> Result<(), CliError> using alloc: Alloc<'_> {
        let input = self.input.as_ref().ok_or(bstd::io::Missing { capability: "input" })?;
        let failed = |err: &dyn fmt::Display| CliError::UsageText(format_usage_text(
            &format_args!("blaze query: failed reading expression from stdin: {err}"),
        ));
        let read = |into: &mut [u8]| {
            // Native Windows and WASI drivers refuse Effect::ReadStdin.
            #[cfg(not(unix))]
            if !self.cx.is_simulated() {
                use std::io::{ErrorKind, Read};
                const MAX_INTERRUPTED_READS: usize = 64;
                let mut stdin = std::io::stdin().lock();
                let mut retries = MAX_INTERRUPTED_READS;
                loop {
                    match stdin.read(into) {
                        Err(err) if err.kind() == ErrorKind::Interrupted && retries > 0 => retries -= 1,
                        result => return result.map_err(|err| failed(&err)),
                    }
                }
            }
            input.read_into(into).wait(self.cx).map_err(|err| failed(&err))
        };
        let mut bytes = Bytes::new_in(self.cx.frame(), "query stdin");
        loop {
            let start = bytes.len();
            let remaining = MAX_EXEC_EXPR_BYTES + 1 - start;
            let slot = bytes.grow_zeroed(remaining.min(4096)).map_err(|err| failed(&err))?;
            let n = read(slot)?;
            bytes.truncate(start + n);
            if n == 0 {
                break;
            }
            if bytes.len() > MAX_EXEC_EXPR_BYTES {
                return Err(CliError::Usage(
                    "blaze query: stdin expression exceeds the 32 KiB Code DB expression limit",
                ));
            }
        }
        let text = core::str::from_utf8(bytes.as_slice()).map_err(|err| CliError::UsageText(format_usage_text(
            &format_args!("blaze query: stdin expression is not valid UTF-8: {err}"),
        )))?;
        out.push_str(text);
        Ok(())
    }
}

struct HttpCodeDbQueryTransport {
    heap: &'static Heap,
}

impl CodeDbQueryTransport for HttpCodeDbQueryTransport {
    fn post(
        &mut self,
        cx: &Cx,
        request: &CodeDbQueryRequest<'_>,
    ) -> Result<CodeDbHttpResponse, QueryTransportError> {
        use blaze_http::driver::{Fetched, Handle};
        use blaze_http::{Client, Config, ConfigOpts};
        use core::time::Duration;

        const TIMEOUT: Duration = Duration::from_secs(30);
        let failed = QueryTransportError::RequestFailed;
        let bound = cx.bound();
        let timeout = bound.remaining(TIMEOUT)
            .map_err(QueryTransportError::detail)?;
        let shared = self.heap.shared();
        let wire = request.to_http(shared)?;
        let places = blaze_http::roots::Places { cert_file: None, cert_dir: None };
        let tls = blaze_http::roots::system(places, self.heap.alloc())
            .map_err(QueryTransportError::detail)?;
        let mut config = Config::new(ConfigOpts { tls, user_agent: "blaze-query", timeout, alloc: shared });
        config.redirects = 0;
        let handle = Handle::spawn(Client::new(config), 1)
            .map_err(QueryTransportError::detail)?;
        let (tx, rx) = blaze_core::chan::unbounded();
        handle.fetch(wire, timeout, 0, &tx);
        drop(tx);
        let wait = bound.remaining(TIMEOUT)
            .map_err(QueryTransportError::detail)?;
        let answer = blaze_http::mailbox::answer("Code DB query", &rx, wait)
            .map_err(QueryTransportError::detail)?;
        let Some((0, fetched)) = answer else {
            return Err(failed);
        };
        match fetched {
            Fetched::Answered { status, headers, body, .. } => {
                let wire_format = classify_response_headers(headers.as_slice());
                Ok(CodeDbHttpResponse { status, wire_format, body })
            }
            Fetched::TimedOut => Err(QueryTransportError::TimedOut),
            // URLs and headers can contain credentials. Report the failure class only.
            Fetched::Failed(error) => Err(QueryTransportError::detail(if error.kind.transient() {
                "transient HTTP failure"
            } else {
                "non-retryable HTTP failure"
            })),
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
    let mut out = guard(CapString::with_capacity(raw.len().min(MAX_ERROR_BODY_BYTES)), alloc);
    let mut prev_ws = false;
    for ch in raw.chars() {
        if matches!(ch, '\r' | '\n' | '\t' | '\u{2028}' | '\u{2029}') {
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
) -> Result<&'a str, FixedString<160>> {
    let invalid_tab = "Code DB returned an invalid or unsafe blaze-tab response";
    let invalid_json = "Code DB returned an invalid or unsafe JSON response";
    // A JSON error can include an untrusted input character. Only expose its offset.
    let malformed_json = |err: bstd::json::Error| {
        format_usage_text(&format_args!("{invalid_json} at byte {}", err.at))
    };
    let most_bytes = usize::try_from(MAX_RESPONSE_BYTES)
        .map_err(|err| format_usage_text(&format_args!("Code DB response limit does not fit usize: {err}")))?;

    match format {
        ExecOutputFormat::BlazeTab => {
            if wire_format != ResponseWireFormat::BlazeTab || bytes.len() > most_bytes {
                return Err(format_usage_text(&invalid_tab));
            }
            let text = core::str::from_utf8(bytes)
                .map_err(|err| format_usage_text(&format_args!("{invalid_tab}: {err}")))?;
            if token.appears_in(text) || has_unsafe_tab_control(text)
                || text.lines().nth(MAX_EXEC_ROWS + 1).is_some()
            {
                return Err(format_usage_text(&invalid_tab));
            }
            Ok(text)
        }
        ExecOutputFormat::Json => {
            if wire_format != ResponseWireFormat::Json {
                return Err(format_usage_text(&invalid_json));
            }
            let limits = Limits { most_bytes, ..Limits::DEFAULT };
            let mut reader = Reader::new_in(bytes, limits, alloc).map_err(malformed_json)?;
            let text = reader.text();
            // JSON permits bare CR as whitespace, but stdout would overwrite the current line.
            if token.appears_in(text)
                || has_unsafe_control(text)
                || text.split('\r').skip(1).any(|tail| !tail.starts_with('\n'))
            {
                return Err(format_usage_text(&invalid_json));
            }
            let Some(first) = reader.next().map_err(malformed_json)? else {
                return Err(format_usage_text(&invalid_json));
            };
            if !matches!(first.event, Event::StartMap) {
                return Err(format_usage_text(&invalid_json));
            }
            enum Field {
                Other,
                Ok,
                RowCount,
            }
            let mut pending = Field::Other;
            let mut declared_rows = None;
            let mut saw_ok_true = false;
            enum Rows {
                Absent,
                Pending,
                Reading,
                Done,
            }
            let mut rows = Rows::Absent;
            let mut actual_rows = 0usize;
            // Str::decode_into takes the JSON crate's allocator-backed output buffer.
            let mut decoded = blaze_own::String::new_in(alloc);
            while let Some(item) = reader.next().map_err(malformed_json)? {
                // Reader validates syntax but does not detect duplicate keys.
                match pending {
                    Field::Other => {}
                    Field::Ok => {
                        if saw_ok_true || !matches!(item.event, Event::Bool(true)) {
                            return Err(format_usage_text(&invalid_json));
                        }
                        saw_ok_true = true;
                    }
                    Field::RowCount => {
                        let Event::Int(count) = item.event else {
                            return Err(format_usage_text(&invalid_json));
                        };
                        let count = usize::try_from(count.as_i128()).map_err(|err| {
                            format_usage_text(&format_args!("{invalid_json}: invalid row_count: {err}"))
                        })?;
                        if count > MAX_EXEC_ROWS || declared_rows.replace(count).is_some() {
                            return Err(format_usage_text(&invalid_json));
                        }
                    }
                }
                pending = Field::Other;
                // Reader reports depth after each event. Count completed direct
                // elements, including the closing event of a composite row.
                match rows {
                    Rows::Pending => {
                        if !matches!(item.event, Event::StartList) {
                            return Err(format_usage_text(&invalid_json));
                        }
                        rows = Rows::Reading;
                    }
                    Rows::Reading if reader.depth() == 1 => rows = Rows::Done,
                    Rows::Reading if reader.depth() == 2 => {
                        if actual_rows == MAX_EXEC_ROWS {
                            return Err(format_usage_text(&invalid_json));
                        }
                        actual_rows += 1;
                    }
                    Rows::Absent | Rows::Reading | Rows::Done => {}
                }
                match item.event {
                    Event::StartMap | Event::StartList | Event::EndMap | Event::EndList => {}
                    Event::Key(value) => {
                        decoded.clear();
                        value.decode_into(&mut decoded);
                        if token.appears_in(decoded.as_str()) || has_unsafe_control(decoded.as_str()) {
                            return Err(format_usage_text(&invalid_json));
                        }
                        if reader.depth() == 1 {
                            match decoded.as_str() {
                                "ok" => pending = Field::Ok,
                                "row_count" => pending = Field::RowCount,
                                "rows" if matches!(rows, Rows::Absent) => rows = Rows::Pending,
                                "rows" => return Err(format_usage_text(&invalid_json)),
                                _ => {}
                            }
                        }
                    }
                    Event::Text(value) => {
                        if value.has_escapes() {
                            decoded.clear();
                            value.decode_into(&mut decoded);
                            if token.appears_in(decoded.as_str()) || has_unsafe_control(decoded.as_str()) {
                                return Err(format_usage_text(&invalid_json));
                            }
                        }
                    }
                    Event::Null | Event::Bool(_) | Event::Int(_) | Event::Float(_) => {}
                }
            }
            if !saw_ok_true || declared_rows.is_some_and(|count| count != actual_rows) {
                return Err(format_usage_text(&invalid_json));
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

    let mut pending = Field::None;
    let mut saw_error = false;
    let mut saw_detail = false;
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
            Event::StartMap | Event::StartList | Event::EndMap | Event::EndList => {
                pending = Field::None;
            }
            Event::Key(key) if reader.depth() == 1 => {
                decoded.clear();
                key.decode_into(&mut decoded);
                if token.appears_in(decoded.as_str()) {
                    return empty();
                }
                pending = match decoded.as_str() {
                    "error" if !saw_error => {
                        saw_error = true;
                        Field::Error
                    }
                    "detail" if !saw_detail => {
                        saw_detail = true;
                        Field::Detail
                    }
                    "error" | "detail" => return empty(),
                    _ => Field::None,
                };
            }
            Event::Text(value) if reader.depth() == 1 => {
                decoded.clear();
                value.decode_into(&mut decoded);
                if token.appears_in(decoded.as_str()) {
                    return empty();
                }
                if !decoded.is_empty() {
                    match pending {
                        Field::Error
                            if !decoded.chars().any(|ch| ch.is_control() || matches!(ch, '\u{2028}' | '\u{2029}')) =>
                        {
                            code = Some(guard(CapString::from_str(decoded.as_str()), alloc));
                        }
                        Field::Detail => {
                            detail = sanitize_single_line(decoded.as_str());
                        }
                        Field::None | Field::Error => {}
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
        (401, Some(_) | None) => {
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
        (403, Some(_) | None) => {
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
        (422, Some(_) | None) => {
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
        (status, Some(_) | None) => {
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
    // Confined reads may materialize a separate path for every directory prefix.
    if raw_path.len() > MAX_PATH_BYTES || raw_path.split('/').nth(MAX_PATH_COMPONENTS).is_some() {
        return Err(CliError::Usage("blaze query: --file exceeds 4096 bytes or 128 path components"));
    }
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
    fs.root()
        .read_range_confined(cx, &path, 0, MAX_EXEC_EXPR_BYTES + 1, &mut bytes)
        .map_err(CliError::Fs)?;
    if bytes.as_slice().len() > MAX_EXEC_EXPR_BYTES {
        return Err(CliError::Usage(
            "blaze query: script file exceeds the 32 KiB Code DB expression limit",
        ));
    }
    let text = core::str::from_utf8(bytes.as_slice()).map_err(|err| CliError::UsageText(format_usage_text(
        &format_args!("blaze query: script file is not valid UTF-8: {err}"),
    )))?;
    out.push_str(text);
    Ok(())
}

fn login_fix(cx: &Cx, out: &Out, caps: Caps, alloc: Alloc<'_>) -> Result<Status, CliError> {
    let mut rendered = blaze_tool_rt::guarded::guard(blaze_own::cap::String::new(), alloc);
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
    input: Option<bstd::input::In>,
    heap: &'static Heap,
) -> Result<Status, CliError> {
    let mut transport = HttpCodeDbQueryTransport { heap };
    let mut stdin = HostQueryStdin { cx, input };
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
    let parsed = match blaze_tool_rt::entry::parse::<crate::AuthError>(args, alloc) {
        Ok(ParseOutcome::Matched(matched)) => matched,
        Ok(ParseOutcome::Help { .. }) => return blaze_tool_rt::entry::print_help(cx, Some("query"), out),
        Ok(ParseOutcome::Version { name, version }) => {
            out.line(cx, format_args!("{name} {version}"))?;
            return Ok(Status::OK);
        }
        Err(_) => return Err(CliError::Usage("invalid blaze query arguments; see blaze query --help")),
    };
    let Some(resolved) = resolve_opt_in_code_db_auth(cx, fs, env, None, frame).map_err(CliError::Tool)? else {
        return login_fix(cx, out, blaze_tool_rt::entry::report_caps(env, out, Choice::Auto)?, alloc);
    };
    let (Some(org), Some(token)) = (resolved.endpoint.mode.org_id_str(), resolved.bearer_token) else {
        return login_fix(cx, out, blaze_tool_rt::entry::report_caps(env, out, Choice::Auto)?, alloc);
    };
    let origin = resolved.endpoint.origin_str();
    if !origin.starts_with("https://") {
        return Err(CliError::Usage("blaze query: the Code DB endpoint must use HTTPS"));
    }

    let inline_expr = parsed.positional(0);
    let file_opt = parsed.opt("file");

    let format = if parsed.flag("json") {
        ExecOutputFormat::Json
    } else {
        ExecOutputFormat::BlazeTab
    };

    // Parse locally so diagnostics preserve the integer error without echoing the argument.
    let fuel = parsed.opt("fuel").map(str::parse::<u64>).transpose()
        .map_err(|err| CliError::UsageText(format_usage_text(&format_args!(
            "blaze query: --fuel must be an integer between 1 and 100000: {err}",
        ))))?;
    if fuel.is_some_and(|limit| limit == 0 || limit > MAX_EXEC_FUEL) {
        return Err(CliError::Usage(
            "blaze query: --fuel must be an integer between 1 and 100000",
        ));
    }

    let branch = parsed.opt("branch");
    if branch.is_some_and(|name| !is_valid_branch_name(name)) {
        return Err(CliError::Usage("blaze query: invalid --branch name"));
    }

    let snap_id = parsed.opt("snap-id");
    if snap_id.is_some_and(|hex| !is_valid_snap_id(hex)) {
        return Err(CliError::Usage(
            "blaze query: --snap-id must be a non-zero 64-character hex BLAKE3 digest",
        ));
    }

    let mut raw_expr = guard(CapString::new(), alloc);
    let expr = match (inline_expr, file_opt) {
        (Some("-"), None) | (None, Some("-")) | (None, None) => {
            with alloc = alloc { stdin.read(&mut raw_expr.0)?; }
            raw_expr.0.as_str()
        }
        (Some(expr), None) => expr,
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
    if expr.len() > MAX_EXEC_EXPR_BYTES {
        return Err(CliError::Usage(
            "blaze query: expression exceeds the 32 KiB Code DB limit",
        ));
    }
    if has_unsafe_control(expr) {
        return Err(CliError::Usage("blaze query: expression contains unsafe control characters"));
    }
    let expr = expr.trim();
    if expr.is_empty() {
        return Err(CliError::Usage(
            "blaze query: expression must not be empty (pass a Blaze REPL expression, --file <path>, or pipe via stdin)",
        ));
    }

    let mut body = blaze_own::String::with_capacity_in(expr.len().min(MAX_EXEC_EXPR_BYTES), alloc);
    encode_exec_body(
        &ExecRequestSpec { expr, format, fuel, branch, snap_id },
        Writer::new_in(&mut body, alloc),
    )
    .map_err(|err| CliError::UsageText(format_usage_text(
        &format_args!("blaze query: could not encode the request: {err:?}"),
    )))?;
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
