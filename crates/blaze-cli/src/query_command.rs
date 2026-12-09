//! Opt-in client for the organization's ix Code DB.

use core::fmt::{self, Write as _};

use blaze_cli_spec::blaze_app::BLAZE_APP;
use blaze_own::{AString, Alloc, Erased, Heap, SharedAlloc, Vec};
use blaze_report::frame::{self, Caps, Choice, FixBox, FixOption, Severity};
use bstd::Cx;
use bstd::args::Args;
use bstd::cli::{ParseOutcome, parse_in};
use bstd::data::{Int, Map, Value};
use bstd::entry::Status;
use bstd::env::Env;
use bstd::fs::Fs;
use bstd::json::{Event, Limits, Reader};
use bstd::out::Out;

use crate::CliError;
use crate::auth_command::{RedactedToken, resolve_opt_in_code_db_auth};

const MAX_RESPONSE_BYTES: u32 = 8 * 1024 * 1024;

enum Query<'a> {
    Sigs(Option<&'a str>),
    Fields(&'a str),
    Item(&'a str),
    Callers(&'a str),
    Search(&'a str),
    Context(&'a str),
    Entropy(Option<&'a str>),
    Drift(Option<&'a str>),
}

impl<'a> Query<'a> {
    fn parse(expression: &'a str, positional: Option<&'a str>) -> Result<Self, CliError> {
        let expression = expression.trim();
        let (verb, target) = match expression.split_once('(') {
            Some((verb, body)) => {
                if positional.is_some() {
                    return Err(CliError::Usage("blaze query: pass the target inside the call or as a separate argument"));
                }
                let target = body.strip_suffix(')').ok_or(CliError::Usage(
                    "blaze query: expected a closing parenthesis",
                ))?;
                (verb.trim_end(), Some(target))
            }
            None => (expression, positional),
        };
        let target = target.map(str::trim).filter(|target| !target.is_empty());
        let required = || target.ok_or(CliError::Usage("blaze query: this verb requires a target"));
        match verb {
            "sigs" => Ok(Self::Sigs(target)),
            "fields" => Ok(Self::Fields(required()?)),
            "item" => Ok(Self::Item(required()?)),
            "callers" => Ok(Self::Callers(required()?)),
            "search" => Ok(Self::Search(required()?)),
            "context" => Ok(Self::Context(required()?)),
            "entropy" => Ok(Self::Entropy(target)),
            "drift" => Ok(Self::Drift(target)),
            _ => Err(CliError::Usage(
                "blaze query: choose sigs, fields, item, callers, search, context, entropy, or drift",
            )),
        }
    }

    fn encode<'f>(
        &self,
        limit: Option<u64>,
        item_kind: Option<&str>,
        alloc: Alloc<'f>,
    ) -> Result<(&'static str, AString<'f>), CliError> {
        let (route, kind, key, target) = match *self {
            // ix's signatures listing has no name filter. Item lookup includes the signature.
            Self::Sigs(Some(item)) => ("query", Some("item"), "item", Some(item)),
            Self::Sigs(None) => ("query", Some("sigs"), "item", None),
            Self::Fields(item) => ("query", Some("fields"), "item", Some(item)),
            Self::Item(item) => ("query", Some("item"), "item", Some(item)),
            Self::Callers(item) => ("query", Some("callers"), "item", Some(item)),
            Self::Search(pattern) => ("query", Some("search"), "pattern", Some(pattern)),
            Self::Context(query) => ("context", None, "query", Some(query)),
            Self::Entropy(target) => ("entropy", None, "target", target),
            Self::Drift(target) => ("drift", None, "target", target),
        };
        let text = |value: &str| Value::Text(AString::from_str_in(value, alloc));
        let mut fields = Map::new_in(alloc);
        let mut insert = |key: &str, value| {
            drop(fields.insert(AString::from_str_in(key, alloc), value));
        };
        if let Some(kind) = kind {
            insert("kind", text(kind));
        }
        if let Some(target) = target {
            insert(key, text(target));
        }
        if let Some(item_kind) = item_kind {
            if !matches!(self, Self::Sigs(None) | Self::Search(_)) {
                return Err(CliError::Usage("blaze query: --item-kind requires a signature listing or search"));
            }
            insert("item_kind", text(item_kind));
        }
        if let Some(limit) = limit {
            if matches!(kind, Some("fields" | "item" | "callers")) {
                return Err(CliError::Usage("blaze query: --limit requires a signature listing, search, context, entropy, or drift"));
            }
            let key = if route == "context" { "max_items" } else { "limit" };
            insert(key, Value::Int(Int::from_u64(limit)));
        }
        let body = bstd::json::to_string_in(
            &Value::Map(fields),
            bstd::json::WriteOptions::COMPACT,
            alloc,
        )
        .map_err(|_| CliError::Text { what: "blaze query: could not encode the request" })?;
        Ok((route, body))
    }
}

struct CodeDbQueryRequest<'a> {
    url: AString<'a>,
    body: AString<'a>,
    token: RedactedToken,
}

#[cfg(any(feature = "fetch", test))]
impl CodeDbQueryRequest<'_> {
    fn url(&self) -> &str {
        self.url.as_str()
    }

    fn body(&self) -> &str {
        self.body.as_str()
    }

    #[cfg(feature = "fetch")]
    fn to_http(&self, alloc: SharedAlloc<'static>) -> Result<blaze_http::Request<'static>, QueryTransportError> {
        use blaze_http::{Method, Request};
        use blaze_own::String;

        let failed = QueryTransportError::RequestFailed;
        let authorization = self.token.authorization_header().map_err(|_| failed)?;
        let value = authorization.as_str().strip_prefix("Authorization: ").ok_or(failed)?;
        let mut headers = Vec::with_capacity_in(2, alloc);
        for (name, value) in [("Content-Type", "application/json"), ("Authorization", value)] {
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
    InvalidResponse,
    #[cfg(feature = "fetch")]
    TimedOut,
    #[cfg(feature = "fetch")]
    HttpStatus(u16),
    #[cfg(not(feature = "fetch"))]
    FetchUnavailable,
}

impl fmt::Display for QueryTransportError {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            #[cfg(any(feature = "fetch", test))]
            Self::RequestFailed => out.write_str("could not complete the Code DB request"),
            Self::InvalidResponse => out.write_str("Code DB returned an invalid or unsafe JSON response"),
            #[cfg(feature = "fetch")]
            Self::TimedOut => out.write_str("Code DB request timed out"),
            #[cfg(feature = "fetch")]
            Self::HttpStatus(status) => write!(out, "Code DB returned HTTP {status}"),
            #[cfg(not(feature = "fetch"))]
            Self::FetchUnavailable => out.write_str("this Blaze binary was built without HTTP fetch support"),
        }
    }
}

type ResponseBytes = Vec<u8, SharedAlloc<'static>>;

trait CodeDbQueryTransport {
    fn post(
        &mut self,
        cx: &Cx,
        request: &CodeDbQueryRequest<'_>,
    ) -> Result<ResponseBytes, QueryTransportError>;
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
    ) -> Result<ResponseBytes, QueryTransportError> {
        #[cfg(not(feature = "fetch"))]
        {
            let _ = (cx, &request.url, &request.body);
            Err(QueryTransportError::FetchUnavailable)
        }
        #[cfg(feature = "fetch")]
        {
            use blaze_http::driver::{Fetched, Handle};
            use blaze_http::{Client, Config, ConfigOpts};
            use core::time::Duration;

            const TIMEOUT: Duration = Duration::from_secs(30);
            let failed = QueryTransportError::RequestFailed;
            let timeout = cx.remaining(TIMEOUT).map_err(|_| QueryTransportError::TimedOut)?;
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
            let wait = cx.remaining(TIMEOUT).map_err(|_| QueryTransportError::TimedOut)?;
            match blaze_http::mailbox::answer("Code DB query", &rx, wait) {
                Ok(Some((0, Fetched::Answered { status: 200, body, .. }))) => Ok(body),
                Ok(Some((0, Fetched::Answered { status, .. }))) => Err(QueryTransportError::HttpStatus(status)),
                Ok(Some((0, Fetched::TimedOut))) | Err(_) => Err(QueryTransportError::TimedOut),
                Ok(_) => Err(failed),
            }
        }
    }
}

fn validate_response<'a>(
    bytes: &'a [u8],
    token: &RedactedToken,
    alloc: Alloc<'_>,
) -> Result<&'a str, QueryTransportError> {
    let invalid = QueryTransportError::InvalidResponse;
    let most_bytes = usize::try_from(MAX_RESPONSE_BYTES).map_err(|_| invalid)?;
    let limits = Limits { most_bytes, ..Limits::DEFAULT };
    let mut reader = Reader::new_in(bytes, limits, alloc).map_err(|_| invalid)?;
    let text = reader.text();
    if token.appears_in(text)
        || text.chars().any(|ch| ch.is_control() && !matches!(ch, '\t' | '\r' | '\n'))
    {
        return Err(invalid);
    }
    let mut decoded = AString::new_in(alloc);
    while let Some(item) = reader.next().map_err(|_| invalid)? {
        if let Event::Key(value) | Event::Text(value) = item.event
            && value.has_escapes()
        {
            decoded.clear();
            value.decode_into(&mut decoded);
            if token.appears_in(decoded.as_str()) {
                return Err(invalid);
            }
        }
    }
    Ok(text)
}

fn login_fix(cx: &Cx, out: &Out, caps: Caps, alloc: Alloc<'_>) -> Result<Status, CliError> {
    let mut rendered = AString::new_in(alloc);
    frame::message(
        &mut rendered,
        Severity::Error,
        "Semantic queries require blaze login to connect to your organization's ix Code DB",
        &["Applies to sigs, fields, item, callers, search (FM-Index), context, entropy, and drift."],
        caps,
    );
    frame::fix_box(
        &mut rendered,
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
                    command: "BLAZE_CODE_DB_URL='<URL>/orgs/<ORG>' BLAZE_TOKEN='<TOKEN>' blaze query callers main",
                    code_lines: &[],
                },
            ],
        },
        caps,
    );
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
    command_with_transport(cx, args, fs, env, out, &mut transport)
}

fn command_with_transport(
    cx: &Cx,
    args: &Args,
    fs: &Fs,
    env: Option<&Env>,
    out: &Out,
    transport: &mut impl CodeDbQueryTransport,
) -> Result<Status, CliError> {
    let frame = cx.frame();
    let mut argv = blaze_own::Vec::with_capacity_in(args.len(), frame);
    argv.extend(args.each());
    let erased = Erased::new(frame);
    let alloc = erased.handle();
    let parsed = match parse_in(&BLAZE_APP, argv.as_slice().get(1..).unwrap_or(&[]), alloc) {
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
    let expression = parsed.positional(0).ok_or(CliError::Usage(
        "blaze query: a verb is required (for example, blaze query callers foo)",
    ))?;
    let query = Query::parse(expression, parsed.positional(1))?;
    let limit = parsed.opt_parse::<u64>("limit")
        .map_err(|_| CliError::Usage("blaze query: --limit must be an unsigned integer"))?;
    let (route, body) = query.encode(limit, parsed.opt("item-kind"), alloc)?;
    let mut url = AString::new_in(alloc);
    write!(url, "{origin}/_codedb/v1/orgs/{org}/{route}")
        .map_err(|_| CliError::Text { what: "blaze query: could not encode the request URL" })?;
    let request = CodeDbQueryRequest { url, body, token };
    let received = transport.post(cx, &request);
    let response = received.as_ref().map_err(|error| *error)
        .and_then(|bytes| validate_response(bytes.as_slice(), &request.token, alloc));
    match response {
        Ok(response) => {
            out.write_all(cx, response.as_bytes())?;
            if !response.ends_with('\n') {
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
