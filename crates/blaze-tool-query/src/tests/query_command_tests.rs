use core::time::Duration;

use blaze_own::cap::Vec;
use blaze_own::testing::heap as test_heap;
use blaze_tool_rt::guarded::{Guarded, Scratch, format_scratch, guard};
use bstd::args::ArgList;
use bstd::fs::{Content, Durable};
use bstd::io::{Io, Limits, SimWorld};
use bstd::mem::TASK_FRAME;
use bstd::out::Out;
use bstd::path::Path;
use bstd::term::Tty;

use super::{
    Alloc, Args, CapString, CliError, CodeDbHttpResponse, CodeDbQueryRequest, CodeDbQueryTransport,
    Cx, ExecOutputFormat, MAX_EXEC_EXPR_BYTES, QueryStdin, QueryTransportError, ResponseBytes,
    ResponseWireFormat, Status, classify_response_headers, command_with_transport_and_stdin,
    resolve_opt_in_code_db_auth,
};
use crate::auth_command::run_login;

const TOKEN: &str = "blz_tok_QUERY_TEST_SECRET";
const ENDPOINT: &str = "https://pkg.ix.dev/orgs/acme";
const EXEC_URL: &str = "https://pkg.ix.dev/_codedb/v1/orgs/acme/exec";
const SAMPLE_SNAP_ID: &str = "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef";

const SAMPLE_TAB_RESPONSE: &[u8] = b"canonical_path\tkind\nrun_order\tfn\n";
const SAMPLE_JSON_RESPONSE: &[u8] = br#"{"ok":true,"org":"acme","format":"json","fuel_used":42,"fuel_limit":25000,"type":"table","columns":["canonical_path","kind"],"row_count":1,"rows":[{"canonical_path":"run_order","kind":"fn"}]}"#;

struct ExpectedRequest {
    body: &'static str,
    format: ExecOutputFormat,
}

#[derive(Default)]
struct RecordingTransport {
    calls: usize,
    expected: Option<ExpectedRequest>,
    transport_err: Option<QueryTransportError>,
    status: u16,
    wire_format: Option<ResponseWireFormat>,
    response: Option<&'static [u8]>,
}

impl CodeDbQueryTransport for RecordingTransport {
    fn post(
        &mut self,
        _cx: &Cx,
        request: &CodeDbQueryRequest<'_>,
    ) -> Result<CodeDbHttpResponse, QueryTransportError> {
        self.calls += 1;
        let expected = self.expected.as_ref().ok_or(QueryTransportError::RequestFailed)?;
        assert_eq!(request.url(), EXEC_URL);
        assert_eq!(request.body(), expected.body);
        assert_eq!(request.accept_header(), expected.format.accept_header());
        let header = request.token.authorization_header()
            .map_err(|err| QueryTransportError::detail(super::AuthError::Endpoint(err)))?;
        let alloc = test_heap().alloc();
        assert_eq!(header.as_str(), format_scratch(alloc, format_args!("Authorization: Bearer {TOKEN}")).as_str());
        assert!(!format_scratch(alloc, format_args!("{request:?}")).as_str().contains(TOKEN));
        assert!(!format_scratch(alloc, format_args!("{request}")).as_str().contains(TOKEN));
        {
            let wire = request.to_http(test_heap().shared())?;
            assert_eq!(wire.method, blaze_http::Method::Post);
            assert!(wire.https_only);
            assert_eq!(wire.url.as_str(), EXEC_URL);
            assert_eq!(wire.body.as_slice(), request.body().as_bytes());
            assert!(wire.headers.iter().any(|(name, value)| {
                name.as_str() == "Content-Type" && value.as_str() == "application/json"
            }));
            assert!(wire.headers.iter().any(|(name, value)| {
                name.as_str() == "Accept" && value.as_str() == expected.format.accept_header()
            }));
            assert!(wire.headers.iter().any(|(name, value)| {
                name.as_str() == "Authorization"
                    && Some(value.as_str()) == header.as_str().strip_prefix("Authorization: ")
            }));
            assert!(!format_scratch(alloc, format_args!("{wire:?}")).as_str().contains(TOKEN));
        }
        if let Some(err) = self.transport_err {
            return Err(err);
        }
        let status = if self.status == 0 { 200 } else { self.status };
        let default_wire_format = if status == 200 {
            match expected.format {
                ExecOutputFormat::BlazeTab => ResponseWireFormat::BlazeTab,
                ExecOutputFormat::Json => ResponseWireFormat::Json,
            }
        } else {
            ResponseWireFormat::Json
        };
        let wire_format = self.wire_format.unwrap_or(default_wire_format);
        let default_body = match expected.format {
            ExecOutputFormat::BlazeTab => SAMPLE_TAB_RESPONSE,
            ExecOutputFormat::Json => SAMPLE_JSON_RESPONSE,
        };
        let bytes = self.response.unwrap_or(default_body);
        Ok(CodeDbHttpResponse {
            status,
            wire_format,
            body: ResponseBytes::from_slice_in(bytes, test_heap().shared()),
        })
    }
}

struct StaticStdin {
    content: &'static str,
    reads: usize,
}

impl StaticStdin {
    fn new(content: &'static str) -> Self {
        Self { content, reads: 0 }
    }
}

impl QueryStdin for StaticStdin {
    fn read(&mut self, out: &mut CapString) -> Result<(), CliError> using alloc: Alloc<'_> {
        self.reads += 1;
        out.push_str(self.content);
        Ok(())
    }
}

fn args(argv: &[&str]) -> Args {
    Args::from_list(ArgList::from_slices_in(argv, test_heap().shared()))
}

fn stdout(cx: &Cx, out: &Out, io: &Io) -> Guarded<'static, CapString> {
    assert!(out.flush(cx).is_ok(), "flush stdout");
    let Some(text) = io.script(|host| {
        let Ok(text) = core::str::from_utf8(&host.out) else { panic!("utf8") };
        let alloc = test_heap().alloc();
        with alloc = alloc { guard(CapString::from_str(text), alloc) }
    }) else { panic!("stdout") };
    text
}

#[test]
fn logged_out_shows_login_without_network_for_each_terminal_mode() {
    for (tty, no_color) in [
        (Tty::NotTerminal, false),
        (Tty::Terminal(None), false),
        (Tty::Terminal(None), true),
    ] {
        for (endpoint, token) in [
            (None, None),
            (Some(ENDPOINT), None),
            (Some("https://pkg.ix.dev"), Some(TOKEN)),
        ] {
            let mut world = SimWorld::new(1, Limits::USUAL);
            world.ttys = [tty, Tty::NotTerminal];
            if no_color {
                world.env.push(("NO_COLOR".into(), "1".into()));
            }
            if let Some(endpoint) = endpoint {
                world.env.push(("BLAZE_CODE_DB_URL".into(), endpoint.into()));
            }
            if let Some(token) = token {
                world.env.push(("BLAZE_TOKEN".into(), token.into()));
            }
            let io = Io::simulated(world);
            let Ok(cx) = io.cx(Duration::from_secs(30), TASK_FRAME) else { panic!("context") };
            let Ok(fs) = io.need_fs() else { panic!("fs") };
            let Ok(out) = io.need_out() else { panic!("output") };
            let env = io.env();
            let mut transport = RecordingTransport::default();
            let mut stdin = StaticStdin::new("");
            for argv in [&["blaze", "query"][..], &["blaze", "query", r#"callers("foo")"#]] {
                let result = command_with_transport_and_stdin(
                    &cx,
                    &args(argv),
                    &fs,
                    env.as_ref(),
                    &out,
                    &mut transport,
                    &mut stdin,
                );
                assert!(matches!(result, Ok(Status::FAILED)), "logged-out query");
            }
            assert_eq!(transport.calls, 0);
            assert_eq!(stdin.reads, 0);
            let printed = stdout(&cx, &out, &io);
            let printed = printed.as_str();
            assert!(printed.contains("Connect to ix Code DB"));
            assert!(printed.contains("blaze login --org '<ORG>' --url '<CODE_DB_URL>' --token '<TOKEN>'"));
            assert!(printed.contains("BLAZE_CODE_DB_URL='<URL>/orgs/<ORG>' BLAZE_TOKEN='<TOKEN>' blaze query"));
            assert!(printed.contains("FM-Index"));
            assert!(printed.contains("/_codedb/v1/orgs/{org}/exec"));
            assert!(!printed.contains(TOKEN));
            if tty != Tty::NotTerminal && !no_color {
                assert!(printed.contains('\u{1b}'));
                assert!(!printed.contains('`'));
            } else {
                assert!(!printed.contains('\u{1b}'));
            }
        }
    }
}

#[test]
fn saved_login_and_environment_route_all_repl_queries_through_single_exec_endpoint() {
    let queries: &[(&[&str], ExecOutputFormat, &str)] = &[
        (
            &[r#"failed_txs.where(|t| t.fail_kind == "BorrowError").take(10)"#],
            ExecOutputFormat::BlazeTab,
            r#"{"expr":"failed_txs.where(|t| t.fail_kind == \"BorrowError\").take(10)","format":"blaze-tab"}"#,
        ),
        (
            &[r#"callers("calc_fee").project("canonical_path", "kind")"#],
            ExecOutputFormat::BlazeTab,
            r#"{"expr":"callers(\"calc_fee\").project(\"canonical_path\", \"kind\")","format":"blaze-tab"}"#,
        ),
        (
            &[r#"sigs().where(|s| s.kind == "struct").take(3)"#, "--json"],
            ExecOutputFormat::Json,
            r#"{"expr":"sigs().where(|s| s.kind == \"struct\").take(3)","format":"json"}"#,
        ),
        (
            &["entropy()", "--fuel", "50000", "--branch", "main"],
            ExecOutputFormat::BlazeTab,
            r#"{"branch":"main","expr":"entropy()","format":"blaze-tab","fuel":50000}"#,
        ),
        (
            &["drift()", "--json", "--snap-id", SAMPLE_SNAP_ID],
            ExecOutputFormat::Json,
            r#"{"expr":"drift()","format":"json","snap_id":"0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef"}"#,
        ),
        (
            // Expressions starting with `{` are wrapped in the JSON envelope so ix never misparses them as an envelope.
            &[r#"{ "a": 1 }"#],
            ExecOutputFormat::BlazeTab,
            r#"{"expr":"{ \"a\": 1 }","format":"blaze-tab"}"#,
        ),
    ];

    for saved in [false, true] {
        let mut world = SimWorld::new(2, Limits::USUAL);
        if saved {
            world.env.push(("HOME".into(), "/home".into()));
        } else {
            world.env.push(("BLAZE_CODE_DB_URL".into(), ENDPOINT.into()));
            world.env.push(("BLAZE_TOKEN".into(), TOKEN.into()));
        }
        let io = Io::simulated(world);
        let Ok(cx) = io.cx(Duration::from_secs(30), TASK_FRAME) else { panic!("context") };
        let Ok(fs) = io.need_fs() else { panic!("fs") };
        let Ok(out) = io.need_out() else { panic!("output") };
        let env = io.env();
        if saved {
            let login = args(&["blaze", "login", "--org", "acme", "--url", ENDPOINT, "--token", TOKEN]);
            let Ok(mut rng) = io.need_rng() else { panic!("rng") };
            let result = run_login(&cx, &login, &fs, env.as_ref(), &mut rng, &out);
            assert!(matches!(result, Ok(Status::OK)), "save auth.json");
        }
        let mut transport = RecordingTransport::default();
        let mut stdin = StaticStdin::new("");
        for &(query, format, body) in queries {
            let argv = with alloc = test_heap().alloc() {
                let mut argv = Scratch::with_capacity(2 + query.len());
                argv.extend_from_slice(&["blaze", "query"]);
                argv.extend_from_slice(query);
                args(argv.as_slice())
            };
            transport.expected = Some(ExpectedRequest { body, format });
            let result = command_with_transport_and_stdin(
                &cx,
                &argv,
                &fs,
                env.as_ref(),
                &out,
                &mut transport,
                &mut stdin,
            );
            assert!(matches!(result, Ok(Status::OK)), "query result");
        }
        assert_eq!(transport.calls, queries.len());
        assert_eq!(stdin.reads, 0);
        let printed = stdout(&cx, &out, &io);
        let printed = printed.as_str();
        assert!(printed.contains("canonical_path\tkind\nrun_order\tfn\n"));
        assert!(printed.contains(r#""format":"json""#));
        assert!(!printed.contains(TOKEN));
        assert!(!printed.contains("QUERY_TEST_SECRET"));
    }
}

#[test]
fn file_and_stdin_inputs_and_option_validation() {
    let mut world = SimWorld::new(5, Limits::USUAL);
    world.env.push(("BLAZE_CODE_DB_URL".into(), ENDPOINT.into()));
    world.env.push(("BLAZE_TOKEN".into(), TOKEN.into()));
    let io = Io::simulated(world);
    let Ok(cx) = io.cx(Duration::from_secs(30), TASK_FRAME) else { panic!("context") };
    let Ok(fs) = io.need_fs() else { panic!("fs") };
    let Ok(out) = io.need_out() else { panic!("output") };
    let env = io.env();

    let script = "  failed_txs.where(|t| t.fail_kind == \"BorrowError\").take(5)\n";
    let publish = |name: &str, bytes: &[u8]| {
        let Ok(path) = Path::new(name) else { panic!("script path: {name}") };
        assert!(fs.root().publish(&cx, &path, Content::bytes(bytes), Durable::No).is_ok(), "write {name}");
    };
    publish("queries/borrow_errors.blz", script.as_bytes());

    let expected_body =
        r#"{"expr":"failed_txs.where(|t| t.fail_kind == \"BorrowError\").take(5)","format":"blaze-tab"}"#;
    let mut transport = RecordingTransport::default();
    let mut refusing_stdin = StaticStdin::new("");

    for argv in [
        &["blaze", "query", "--file", "queries/borrow_errors.blz"][..],
        &["blaze", "query", "-f", "./queries/borrow_errors.blz"][..],
    ] {
        transport.expected = Some(ExpectedRequest {
            body: expected_body,
            format: ExecOutputFormat::BlazeTab,
        });
        let result = command_with_transport_and_stdin(
            &cx,
            &args(argv),
            &fs,
            env.as_ref(),
            &out,
            &mut transport,
            &mut refusing_stdin,
        );
        assert!(matches!(result, Ok(Status::OK)), "file query");
    }
    assert_eq!(transport.calls, 2);

    // Omitted positional, `--file -`, and `-` all read from stdin.
    let mut stdin = StaticStdin::new("  entropy()\n");
    for (argv, format, body) in [
        (
            &["blaze", "query"][..],
            ExecOutputFormat::BlazeTab,
            r#"{"expr":"entropy()","format":"blaze-tab"}"#,
        ),
        (
            &["blaze", "query", "--file", "-", "--json"][..],
            ExecOutputFormat::Json,
            r#"{"expr":"entropy()","format":"json"}"#,
        ),
        (
            &["blaze", "query", "-"][..],
            ExecOutputFormat::BlazeTab,
            r#"{"expr":"entropy()","format":"blaze-tab"}"#,
        ),
    ] {
        transport.expected = Some(ExpectedRequest { body, format });
        let result = command_with_transport_and_stdin(
            &cx,
            &args(argv),
            &fs,
            env.as_ref(),
            &out,
            &mut transport,
            &mut stdin,
        );
        assert!(matches!(result, Ok(Status::OK)), "stdin query");
    }
    assert_eq!(stdin.reads, 3);
    assert_eq!(transport.calls, 5);

    // Exact 32 KiB file succeeds (leading spaces trimmed before send); 32 KiB + 1 byte is refused.
    let alloc = test_heap().alloc();
    with alloc = alloc {
        let mut exact = guard(Vec::from_elem(b' ', MAX_EXEC_EXPR_BYTES - "entropy()".len()), alloc);
        exact.0.extend_from_slice(b"entropy()");
        assert_eq!(exact.0.len(), MAX_EXEC_EXPR_BYTES);
        publish("queries/exact_limit.blz", exact.0.as_slice());
    }
    transport.expected = Some(ExpectedRequest {
        body: r#"{"expr":"entropy()","format":"blaze-tab"}"#,
        format: ExecOutputFormat::BlazeTab,
    });
    let ok_exact = command_with_transport_and_stdin(
        &cx,
        &args(&["blaze", "query", "--file", "queries/exact_limit.blz"]),
        &fs,
        env.as_ref(),
        &out,
        &mut transport,
        &mut refusing_stdin,
    );
    assert!(matches!(ok_exact, Ok(Status::OK)), "exact 32 KiB script");
    assert_eq!(transport.calls, 6);

    with alloc = alloc {
        let over = guard(Vec::from_elem(b'a', MAX_EXEC_EXPR_BYTES + 1), alloc);
        publish("queries/over_limit.blz", over.0.as_slice());
    }

    // Invalid invocations are refused locally with zero extra network calls.
    let calls_before = transport.calls;
    let mut empty_stdin = StaticStdin::new("   \n\t ");
    let mut long_path = guard(CapString::new(), alloc);
    let mut deep_path = guard(CapString::new(), alloc);
    with alloc = alloc {
        for _ in 0..=super::MAX_PATH_BYTES / 2 {
            long_path.0.push('é');
        }
        for _ in 0..super::MAX_PATH_COMPONENTS {
            deep_path.0.push_str("a/");
        }
        deep_path.0.push_str("query.blz");
    }
    let invalid_cases: &[&[&str]] = &[
        &["blaze", "query", "entropy()", "--file", "queries/borrow_errors.blz"],
        &["blaze", "query", "--file", "queries/over_limit.blz"],
        &["blaze", "query", "--file", long_path.as_str()],
        &["blaze", "query", "--file", deep_path.as_str()],
        &["blaze", "query", "--file", "queries/bad\x1bname.blz"],
        &["blaze", "query", "--file", TOKEN],
        &["blaze", "query"],
        &["blaze", "query", "   "],
        &["blaze", "query", "entropy()", "--fuel", "0"],
        &["blaze", "query", "entropy()", "--fuel", "100001"],
        &["blaze", "query", "entropy()", "--fuel", "not-a-number"],
        &["blaze", "query", "entropy()", "--branch", "../escape"],
        &["blaze", "query", "entropy()", "--branch", "/main"],
        &["blaze", "query", "entropy()", "--branch", "main/"],
        &["blaze", "query", "entropy()", "--branch", "feature//main"],
        &["blaze", "query", "entropy()", "--branch", "feature/./main"],
        &["blaze", "query", "entropy()", "--branch", "bad branch"],
        &["blaze", "query", "entropy()", "--snap-id", "deadbeef"],
        &["blaze", "query", "entropy()", "--snap-id", "0000000000000000000000000000000000000000000000000000000000000000"],
        &["blaze", "query", "entropy()", "--snap-id", "zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz"],
    ];
    for argv in invalid_cases {
        let err = command_with_transport_and_stdin(
            &cx,
            &args(argv),
            &fs,
            env.as_ref(),
            &out,
            &mut transport,
            &mut empty_stdin,
        );
        if let Err(ref e) = err {
            assert!(!format_scratch(alloc, format_args!("{e}")).as_str().contains(TOKEN));
        }
        if argv.last() == Some(&"not-a-number") {
            assert!(matches!(err, Err(CliError::UsageText(detail)) if detail.as_str().contains("--fuel")));
        } else {
            assert!(matches!(err, Err(CliError::Usage(_))), "expected usage error for {argv:?}");
        }
    }
    let mut nul_stdin = StaticStdin::new("entropy()\0");
    let result = command_with_transport_and_stdin(
        &cx, &args(&["blaze", "query"]), &fs, env.as_ref(), &out, &mut transport, &mut nul_stdin,
    );
    assert_eq!(nul_stdin.reads, 1);
    assert!(matches!(result, Err(CliError::Usage(_))));
    assert_eq!(transport.calls, calls_before);

    for (flag, value) in [("--fuel", "0"), ("--branch", "/main"), ("--snap-id", "bad")] {
        let result = command_with_transport_and_stdin(
            &cx,
            &args(&["blaze", "query", flag, value]),
            &fs,
            env.as_ref(),
            &out,
            &mut transport,
            &mut refusing_stdin,
        );
        assert!(matches!(result, Err(CliError::Usage(_))));
    }
    assert_eq!(transport.calls, calls_before);
    assert_eq!(refusing_stdin.reads, 0);
}

#[test]
fn http_error_statuses_401_403_422_and_unsafe_responses_map_actionably_without_leaking_token() {
    let mut world = SimWorld::new(6, Limits::USUAL);
    world.env.push(("BLAZE_CODE_DB_URL".into(), ENDPOINT.into()));
    world.env.push(("BLAZE_TOKEN".into(), TOKEN.into()));
    let io = Io::simulated(world);
    let Ok(cx) = io.cx(Duration::from_secs(30), TASK_FRAME) else { panic!("context") };
    let Ok(fs) = io.need_fs() else { panic!("fs") };
    let Ok(out) = io.need_out() else { panic!("output") };
    let env = io.env();

    let tab_query = args(&["blaze", "query", "entropy()"]);
    let json_query = args(&["blaze", "query", "entropy()", "--json"]);
    let tab_body = r#"{"expr":"entropy()","format":"blaze-tab"}"#;
    let json_body = r#"{"expr":"entropy()","format":"json"}"#;

    let mut transport = RecordingTransport::default();
    let mut stdin = StaticStdin::new("");

    let error_cases: &[(u16, &[u8], &[&str])] = &[
        (
            401,
            br#"{"error":"InvalidAuthToken","detail":"bearer token expired","api_index":"/_api/v1"}"#,
            &["HTTP 401", "InvalidAuthToken", "bearer token expired", "blaze login"],
        ),
        (
            403,
            br#"{"ok":false,"error":"InsufficientScope","detail":"operation 'record_failed_tx' requires Scope::Deploy"}"#,
            &["HTTP 403 InsufficientScope", "Scope::Deploy", "record_failed_tx"],
        ),
        (
            403,
            br#"{"error":"CrossTenantAccessDenied"}"#,
            &["HTTP 403 CrossTenantAccessDenied", "acme", "blaze login"],
        ),
        (
            422,
            br#"{"ok":false,"error":"FuelExhausted","fuel_used":25000,"fuel_limit":25000,"detail":"deterministic execution fuel exhausted (25000/25000)"}"#,
            &["HTTP 422 FuelExhausted", "25000/25000", "--fuel", ".take"],
        ),
        (
            422,
            br#"{"ok":false,"error":"ExecRowLimitExceeded","detail":"result table exceeded maximum row limit (8192)"}"#,
            &["HTTP 422 ExecRowLimitExceeded", "8192", ".take"],
        ),
        (
            400,
            br#"{"ok":false,"error":"ExecParseError","detail":"line1\r\nline2\tforged"}"#,
            &["HTTP 400", "ExecParseError", "line1 line2 forged"],
        ),
        (
            400,
            br#"{"error":"bad\u2028code","detail":"line1\u2029line2"}"#,
            &["HTTP 400", "line1 line2"],
        ),
        (
            400,
            br#"{"error":"ambiguous","\u0065rror":"duplicate","detail":"ambiguous"}"#,
            &["HTTP 400"],
        ),
        (
            400,
            br#"{"detail":false,"detail":"ambiguous"}"#,
            &["HTTP 400"],
        ),
        (
            401,
            br#"{"error":"InvalidAuthToken","detail":"reflected \u0062lz_tok_QUERY_TEST_SECRET"}"#,
            &["HTTP 401", "blaze login"],
        ),
    ];

    for &(status, resp_body, needles) in error_cases {
        let before_len = stdout(&cx, &out, &io).as_str().len();
        transport.expected = Some(ExpectedRequest { body: tab_body, format: ExecOutputFormat::BlazeTab });
        transport.status = status;
        transport.wire_format = None;
        transport.response = Some(resp_body);
        transport.transport_err = None;
        let result = command_with_transport_and_stdin(
            &cx,
            &tab_query,
            &fs,
            env.as_ref(),
            &out,
            &mut transport,
            &mut stdin,
        );
        assert!(matches!(result, Ok(Status::FAILED)), "http error status");
        let full = stdout(&cx, &out, &io);
        let Some(delta) = full.as_str().get(before_len..) else { panic!("stdout retained its previous UTF-8 prefix") };
        assert!(!delta.contains("ambiguous"));
        assert!(!delta.contains('\u{2028}'));
        assert!(!delta.contains('\u{2029}'));
        assert!(!delta.contains('\r'), "CR leaked on HTTP {status}:\n{delta:?}");
        assert_eq!(delta.matches('\n').count(), 1, "error diagnostic must be single-line on HTTP {status}:\n{delta:?}");
        for needle in needles {
            assert!(delta.contains(needle), "status {status} output missing `{needle}`:\n{delta}");
        }
        assert!(!delta.contains(TOKEN), "token leaked on HTTP {status}:\n{delta}");
        assert!(!delta.contains("QUERY_TEST_SECRET"), "secret leaked on HTTP {status}:\n{delta}");
    }

    // Header wire-format classification matches ix's Content-Type + X-Blaze-Format contract.
    assert_eq!(
        classify_response_headers(&[
            ("Content-Type", "text/tab-separated-values; charset=utf-8"),
            ("X-Blaze-Format", "blaze-tab"),
        ]),
        ResponseWireFormat::BlazeTab,
    );
    assert_eq!(
        classify_response_headers(&[("Content-Type", "application/json")]),
        ResponseWireFormat::Json,
    );
    assert_eq!(
        classify_response_headers(&[("Content-Type", "application/json"), ("X-Blaze-Format", "json")]),
        ResponseWireFormat::Json,
    );
    assert_eq!(
        classify_response_headers(&[("Content-Type", "text/html; charset=utf-8")]),
        ResponseWireFormat::Other,
    );
    assert_eq!(
        classify_response_headers(&[("Content-Type", "text/tab-separated-values; charset=utf-8")]),
        ResponseWireFormat::Other,
    );

    for headers in [
        &[("Content-Type", "application/json"), ("X-Blaze-Format", "blaze-tab")][..],
        &[("content-type", "text/html"), ("Content-Type", "application/json")][..],
        &[
            ("Content-Type", "text/tab-separated-values"),
            ("X-Blaze-Format", "other"),
            ("x-blaze-format", "blaze-tab"),
        ][..],
    ] {
        assert_eq!(classify_response_headers(headers), ResponseWireFormat::Other);
    }

    // Unsafe or wrong-format 200 blaze-tab responses are refused.
    transport.status = 200;
    for (wire_format, unsafe_tab) in [
        (ResponseWireFormat::BlazeTab, b"col\nblz_tok_QUERY_TEST_SECRET\n".as_slice()),
        (ResponseWireFormat::BlazeTab, b"col\n\x1b[31mred\x1b[0m\n".as_slice()),
        (ResponseWireFormat::BlazeTab, b"col\nval\roverwrite\n".as_slice()),
        (ResponseWireFormat::BlazeTab, &[0xff, 0xfe, b'\n']),
        (ResponseWireFormat::Json, SAMPLE_JSON_RESPONSE),
        (ResponseWireFormat::Other, b"<html>proxy error</html>".as_slice()),
    ] {
        transport.expected = Some(ExpectedRequest { body: tab_body, format: ExecOutputFormat::BlazeTab });
        transport.wire_format = Some(wire_format);
        transport.response = Some(unsafe_tab);
        let result = command_with_transport_and_stdin(
            &cx,
            &tab_query,
            &fs,
            env.as_ref(),
            &out,
            &mut transport,
            &mut stdin,
        );
        assert!(matches!(result, Ok(Status::FAILED)), "unsafe tab refusal");
    }

    // Unsafe, wrong-format, or non-ok 200 JSON responses are refused.
    for (wire_format, unsafe_json) in [
        (ResponseWireFormat::Json, br#"{"ok":true,"token":"blz_tok_QUERY_TEST_SECRET"}"#.as_slice()),
        (ResponseWireFormat::Json, br#"{"ok":true,"token":"\u0062lz_tok_QUERY_TEST_SECRET"}"#.as_slice()),
        (ResponseWireFormat::Json, br#"{"ok":true,"\u0062lz_tok_QUERY_TEST_SECRET":true}"#.as_slice()),
        (ResponseWireFormat::Json, br#"{"ok":true,"ansi":"\u001b[31m"}"#.as_slice()),
        (ResponseWireFormat::Json, b"{\"ok\":true,\r\"overwrite\":1}".as_slice()),
        (ResponseWireFormat::Json, br#"{"nested":{"ok":true}}"#.as_slice()),
        (ResponseWireFormat::Json, br#"{"ok":false,"error":"FuelExhausted"}"#.as_slice()),
        (ResponseWireFormat::Json, br#"{"ok":true,"ok":"false"}"#.as_slice()),
        (ResponseWireFormat::Json, br#"{"ok":[],"ok":true}"#.as_slice()),
        (ResponseWireFormat::Json, br#"{"ok":true,"\u006fk":true}"#.as_slice()),
        (ResponseWireFormat::Json, br#"{"ok":true,"rows":[],"\u0072ows":[]}"#.as_slice()),
        (ResponseWireFormat::Json, br#"{"ok":true,"rows":true}"#.as_slice()),
        (ResponseWireFormat::Json, br#"{"ok":true,"row_count":-1}"#.as_slice()),
        (ResponseWireFormat::Json, br#"{"ok":true,"row_count":1,"rows":[]}"#.as_slice()),
        (ResponseWireFormat::Json, br#"{"ok":true,"row_count":0,"row_count":0}"#.as_slice()),
        (ResponseWireFormat::Json, br#"{"items":[]}"#.as_slice()),
        (ResponseWireFormat::Json, b"not JSON".as_slice()),
        (ResponseWireFormat::BlazeTab, SAMPLE_TAB_RESPONSE),
        (ResponseWireFormat::Other, SAMPLE_JSON_RESPONSE),
    ] {
        transport.expected = Some(ExpectedRequest { body: json_body, format: ExecOutputFormat::Json });
        transport.wire_format = Some(wire_format);
        transport.response = Some(unsafe_json);
        let result = command_with_transport_and_stdin(
            &cx,
            &json_query,
            &fs,
            env.as_ref(),
            &out,
            &mut transport,
            &mut stdin,
        );
        assert!(matches!(result, Ok(Status::FAILED)), "unsafe json refusal");
    }
    transport.wire_format = None;

    // Transport failures map cleanly without leaking credentials.
    for err in [QueryTransportError::RequestFailed, QueryTransportError::TimedOut] {
        transport.expected = Some(ExpectedRequest { body: tab_body, format: ExecOutputFormat::BlazeTab });
        transport.transport_err = Some(err);
        let result = command_with_transport_and_stdin(
            &cx,
            &tab_query,
            &fs,
            env.as_ref(),
            &out,
            &mut transport,
            &mut stdin,
        );
        assert!(matches!(result, Ok(Status::FAILED)), "transport error");
        assert!(!format_scratch(test_heap().alloc(), format_args!("{err} {err:?}")).as_str().contains(TOKEN));
    }

    let printed = stdout(&cx, &out, &io);
    let printed = printed.as_str();
    assert_eq!(stdin.reads, 0);
    assert!(printed.contains("invalid or unsafe blaze-tab response"));
    assert!(printed.contains("invalid or unsafe JSON response"));
    assert!(printed.contains("could not complete the Code DB request"));
    assert!(printed.contains("Code DB request timed out"));
    assert!(!printed.contains(TOKEN));
    assert!(!printed.contains("QUERY_TEST_SECRET"));
}

#[test]
fn response_row_limit_counts_complete_rows_only() {
    let Ok(token) = super::RedactedToken::parse(TOKEN) else { panic!("test credential") };
    let valid = |text: &str, format, wire| {
        super::validate_ok_response(text.as_bytes(), format, wire, &token, test_heap().alloc()).is_ok()
    };
    let alloc = test_heap().alloc();
    with alloc = alloc {
        let mut tab = guard(CapString::from_str("id\n"), alloc);
        let mut json = guard(CapString::from_str(r#"{"ok":true,"rows":["#), alloc);
        for n in 0..super::MAX_EXEC_ROWS {
            tab.0.push_str("1\n");
            if n != 0 {
                json.0.push(',');
            }
            json.0.push_str(r#"{"id":[1,2]}"#);
        }
        let rows_end = json.0.len();
        json.0.push_str("]}");
        assert!(valid(tab.as_str(), ExecOutputFormat::BlazeTab, ResponseWireFormat::BlazeTab));
        assert!(valid(json.as_str(), ExecOutputFormat::Json, ResponseWireFormat::Json));
        tab.0.push('2');
        json.0.truncate(rows_end);
        json.0.push_str(",0]}");
        assert!(!valid(tab.as_str(), ExecOutputFormat::BlazeTab, ResponseWireFormat::BlazeTab));
        assert!(!valid(json.as_str(), ExecOutputFormat::Json, ResponseWireFormat::Json));
    }
}

#[test]
fn manifests_exclude_local_code_db_crates() {
    let manifests = [
        ("workspace", include_str!("../../../../Cargo.toml")),
        ("blaze-cli", include_str!("../../../blaze-cli/Cargo.toml")),
        ("blaze-tool-query", include_str!("../../Cargo.toml")),
        ("blaze-typeck", include_str!("../../../blaze-typeck/Cargo.toml")),
    ];
    for (name, manifest) in manifests {
        for removed in [
            "blaze-code-db",
            "blaze_code_db",
            "blaze-ws-query",
            "blaze_ws_query",
            "blaze-project",
            "blaze_project",
        ] {
            assert!(!manifest.contains(removed), "{name} still references {removed}");
        }
    }
}

#[test]
fn code_db_environment_token_is_scoped_to_its_org_and_origin() {
    let mut world = SimWorld::new(3, Limits::USUAL);
    world.env.push(("BLAZE_CODE_DB_URL".into(), ENDPOINT.into()));
    world.env.push(("BLAZE_TOKEN".into(), TOKEN.into()));
    let io = Io::simulated(world);
    let Ok(cx) = io.cx(Duration::from_secs(30), TASK_FRAME) else { panic!("context") };
    let env = io.env();
    let Ok(fs) = io.need_fs() else { panic!("fs") };
    for (endpoint, has_token) in [
        (ENDPOINT, true),
        ("https://pkg.ix.dev/orgs/another", false),
        ("https://another.example/orgs/acme", false),
        ("https://pkg.ix.dev", false),
    ] {
        let Ok(Some(auth)) = resolve_opt_in_code_db_auth(&cx, &fs, env.as_ref(), Some(endpoint), cx.frame()) else { panic!("explicit endpoint present") };
        assert_eq!(auth.bearer_token.is_some(), has_token);
    }
}

#[test]
fn plaintext_query_endpoint_is_refused_before_transport() {
    let mut world = SimWorld::new(4, Limits::USUAL);
    world.env.push(("BLAZE_CODE_DB_URL".into(), "http://localhost:8080/orgs/acme".into()));
    world.env.push(("BLAZE_TOKEN".into(), TOKEN.into()));
    let io = Io::simulated(world);
    let Ok(cx) = io.cx(Duration::from_secs(30), TASK_FRAME) else { panic!("context") };
    let Ok(fs) = io.need_fs() else { panic!("fs") };
    let env = io.env();
    let Ok(out) = io.need_out() else { panic!("output") };
    let mut transport = RecordingTransport::default();
    let mut stdin = StaticStdin::new("");
    let refused = command_with_transport_and_stdin(
        &cx,
        &args(&["blaze", "query", "entropy()"]),
        &fs,
        env.as_ref(),
        &out,
        &mut transport,
        &mut stdin,
    );
    assert!(matches!(refused, Err(CliError::Usage("blaze query: the Code DB endpoint must use HTTPS"))));
    assert_eq!(stdin.reads, 0);
    assert_eq!(transport.calls, 0);
}
