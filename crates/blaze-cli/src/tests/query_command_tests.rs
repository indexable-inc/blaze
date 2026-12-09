use core::time::Duration;

use blaze_own::testing::heap as test_heap;
use bstd::args::ArgList;
use bstd::io::{Io, Limits, SimWorld};
use bstd::mem::TASK_FRAME;
use bstd::out::Out;
use bstd::term::Tty;

use super::{
    Args, CodeDbQueryRequest, CodeDbQueryTransport, Cx, QueryTransportError, ResponseBytes,
    Status, command_with_transport, resolve_opt_in_code_db_auth,
};
use crate::auth_command::run_login;
use crate::store::remote_cas_client::with_remote_cas_session;

const TOKEN: &str = "blz_tok_QUERY_TEST_SECRET";
const ENDPOINT: &str = "https://pkg.ix.dev/orgs/acme";
const PREFIX: &str = "https://pkg.ix.dev/_codedb/v1/orgs/acme/";

#[derive(Default)]
struct RecordingTransport {
    calls: usize,
    expected: Option<(&'static str, &'static str)>,
    fail: bool,
    response: Option<&'static [u8]>,
}

impl CodeDbQueryTransport for RecordingTransport {
    fn post(
        &mut self,
        _cx: &Cx,
        request: &CodeDbQueryRequest<'_>,
    ) -> Result<ResponseBytes, QueryTransportError> {
        self.calls += 1;
        let (route, body) = self.expected.expect("unexpected network call");
        assert_eq!(request.url(), std::format!("{PREFIX}{route}"));
        assert_eq!(request.body(), body);
        let Ok(header) = request.token.authorization_header() else {
            panic!("could not format authorization header");
        };
        assert!(header.as_str() == std::format!("Authorization: Bearer {TOKEN}"));
        assert!(!std::format!("{request:?}").contains(TOKEN));
        assert!(!std::format!("{request}").contains(TOKEN));
        #[cfg(feature = "fetch")]
        {
            let wire = request.to_http(test_heap().shared()).expect("HTTP request");
            assert_eq!(wire.method, blaze_http::Method::Post);
            assert!(wire.https_only);
            assert_eq!(wire.url.as_str(), request.url());
            assert_eq!(wire.body.as_slice(), request.body().as_bytes());
            assert!(wire.headers.iter().any(|(name, value)| {
                name.as_str() == "Authorization" && Some(value.as_str()) == header.as_str().strip_prefix("Authorization: ")
            }));
            assert!(!std::format!("{wire:?}").contains(TOKEN));
        }
        if self.fail {
            Err(QueryTransportError::RequestFailed)
        } else {
            let bytes = self.response.unwrap_or(br#"{"items":[]}"#);
            Ok(ResponseBytes::from_slice_in(bytes, test_heap().shared()))
        }
    }
}

fn args(argv: &[&str]) -> Args {
    Args::from_list(ArgList::from_slices_in(argv, test_heap().shared()))
}

fn stdout(cx: &Cx, out: &Out, io: &Io) -> std::string::String {
    out.flush(cx).expect("flush stdout");
    std::string::String::from_utf8(io.script(|host| host.out.clone()).expect("stdout")).expect("utf8")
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
            world.ttys[0] = tty;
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
            let cx = io.cx(Duration::from_secs(30), TASK_FRAME).expect("context");
            let fs = io.need_fs().expect("fs");
            let out = io.need_out().expect("output");
            let env = io.env();
            let mut transport = RecordingTransport::default();
            for argv in [&["blaze", "query"][..], &["blaze", "query", "callers", "foo"]] {
                let result = command_with_transport(
                    &cx, &args(argv), &fs, env.as_ref(), &out, &mut transport,
                );
                assert_eq!(result.expect("logged-out query"), Status::FAILED);
            }
            assert_eq!(transport.calls, 0);
            let printed = stdout(&cx, &out, &io);
            assert!(printed.contains("Connect to ix Code DB"));
            assert!(printed.contains("blaze login --org '<ORG>' --url '<CODE_DB_URL>' --token '<TOKEN>'"));
            assert!(printed.contains("BLAZE_CODE_DB_URL='<URL>/orgs/<ORG>' BLAZE_TOKEN='<TOKEN>' blaze query"));
            assert!(printed.contains("FM-Index"));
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
fn saved_login_and_environment_send_all_semantic_verbs_without_leaking_credentials() {
    let queries: &[(&[&str], &str, &str)] = &[
        (&["sigs(Dir)", "--json"], "query", r#"{"item":"Dir","kind":"item"}"#),
        (&["sigs", "--item-kind", "struct", "--limit", "3"], "query", r#"{"item_kind":"struct","kind":"sigs","limit":3}"#),
        (&["fields(Machine)"], "query", r#"{"item":"Machine","kind":"fields"}"#),
        (&["item(main.rs::needle)"], "query", r#"{"item":"main.rs::needle","kind":"item"}"#),
        (&["callers", "foo"], "query", r#"{"item":"foo","kind":"callers"}"#),
        (&["callers(foo)"], "query", r#"{"item":"foo","kind":"callers"}"#),
        (&["search(RedactedToken)"], "query", r#"{"kind":"search","pattern":"RedactedToken"}"#),
        (&["context", "auth flow"], "context", r#"{"query":"auth flow"}"#),
        (&["context(auth)"], "context", r#"{"query":"auth"}"#),
        (&["entropy"], "entropy", "{}"),
        (&["entropy(blaze-cli)", "--limit", "4"], "entropy", r#"{"limit":4,"target":"blaze-cli"}"#),
        (&["drift"], "drift", "{}"),
        (&["drift(main)", "--limit", "5"], "drift", r#"{"limit":5,"target":"main"}"#),
        (
            &["context", "auth \"flow\"", "--limit", "3"],
            "context",
            r#"{"max_items":3,"query":"auth \"flow\""}"#,
        ),
        (
            &["search", "token", "--item-kind", "fn", "--limit", "2"],
            "query",
            r#"{"item_kind":"fn","kind":"search","limit":2,"pattern":"token"}"#,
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
        let cx = io.cx(Duration::from_secs(30), TASK_FRAME).expect("context");
        let fs = io.need_fs().expect("fs");
        let out = io.need_out().expect("output");
        let env = io.env();
        if saved {
            let login = args(&["blaze", "login", "--org", "acme", "--url", ENDPOINT, "--token", TOKEN]);
            let mut rng = io.need_rng().expect("rng");
            let result = run_login(&cx, &login, &fs, env.as_ref(), &mut rng, &out, test_heap());
            assert_eq!(result.expect("save auth.json"), Status::OK);
        }
        with_remote_cas_session(
            &cx, &fs, env.as_ref(), None, false, cx.frame(), test_heap(), |session| {
                assert!(session.is_none(), "query credentials must not opt local builds into remote CAS");
                Ok(())
            },
        )
        .expect("local build cache mode");
        let mut transport = RecordingTransport::default();
        for &(query, route, body) in queries {
            let mut argv = std::vec!["blaze", "query"];
            argv.extend_from_slice(query);
            transport.expected = Some((route, body));
            let result = command_with_transport(
                &cx, &args(&argv), &fs, env.as_ref(), &out, &mut transport,
            );
            assert_eq!(result.expect("query result"), Status::OK);
        }
        assert_eq!(transport.calls, queries.len());
        assert!(stdout(&cx, &out, &io).contains(r#"{"items":[]}"#));
        transport.expected = Some(("drift", r#"{"target":"main"}"#));
        transport.fail = true;
        let query = args(&["blaze", "query", "drift(main)"]);
        let failed = |transport: &mut RecordingTransport| {
            command_with_transport(
                &cx, &query, &fs, env.as_ref(), &out, transport,
            )
        };
        assert_eq!(failed(&mut transport).expect("transport refusal"), Status::FAILED);
        transport.fail = false;
        for unsafe_response in [
            br#"{"token":"blz_tok_QUERY_TEST_SECRET"}"#.as_slice(),
            br#"{"token":"\u0062lz_tok_QUERY_TEST_SECRET"}"#,
            br#"{"\u0062lz_tok_QUERY_TEST_SECRET":true}"#,
            b"not JSON",
        ] {
            transport.response = Some(unsafe_response);
            assert_eq!(failed(&mut transport).expect("unsafe response refusal"), Status::FAILED);
        }
        let error = QueryTransportError::RequestFailed;
        assert!(!std::format!("{error} {error:?}").contains(TOKEN));
        let printed = stdout(&cx, &out, &io);
        assert!(printed.contains("could not complete the Code DB request"));
        assert!(printed.contains("invalid or unsafe JSON response"));
        assert!(!printed.contains(TOKEN));
        assert!(!printed.contains("QUERY_TEST_SECRET"));
    }
}

#[test]
fn manifests_exclude_local_code_db_crates() {
    let manifests = [
        ("workspace", include_str!("../../../../Cargo.toml")),
        ("blaze-cli", include_str!("../../Cargo.toml")),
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
    let cx = io.cx(Duration::from_secs(30), TASK_FRAME).expect("context");
    let env = io.env();
    let fs = io.need_fs().expect("fs");
    for (endpoint, has_token) in [
        (ENDPOINT, true),
        ("https://pkg.ix.dev/orgs/another", false),
        ("https://another.example/orgs/acme", false),
        ("https://pkg.ix.dev", false),
    ] {
        let auth = resolve_opt_in_code_db_auth(&cx, &fs, env.as_ref(), Some(endpoint), cx.frame())
            .expect("resolve explicit endpoint")
            .expect("explicit endpoint present");
        assert_eq!(auth.bearer_token.is_some(), has_token);
    }
}

#[test]
fn plaintext_query_endpoint_is_refused_before_transport() {
    let mut world = SimWorld::new(4, Limits::USUAL);
    world.env.push(("BLAZE_CODE_DB_URL".into(), "http://localhost:8080/orgs/acme".into()));
    world.env.push(("BLAZE_TOKEN".into(), TOKEN.into()));
    let io = Io::simulated(world);
    let cx = io.cx(Duration::from_secs(30), TASK_FRAME).expect("context");
    let fs = io.need_fs().expect("fs");
    let env = io.env();
    let out = io.need_out().expect("output");
    let mut transport = RecordingTransport::default();
    let refused = command_with_transport(
        &cx, &args(&["blaze", "query", "entropy"]), &fs, env.as_ref(), &out, &mut transport,
    );
    assert!(matches!(refused, Err(crate::CliError::Usage("blaze query: the Code DB endpoint must use HTTPS"))));
    assert_eq!(transport.calls, 0);
}
