//! Comprehensive unit tests for `blaze-mcp`:
//! - zero-stored-allocator layout proofs and leak-checked `Counting` + `DropWith`,
//! - `initialize`, `notifications/initialized`, `ping`, `tools/list` (exact 2 tools),
//! - `tools/call` for `blaze_eval` and `blaze_rpc` (zero schema drift via `blaze_api::decode_request_json`),
//! - strict JSON-RPC 2.0 envelope validation & error codes (`-32700`..`-32603`),
//! - oversized frame refusal (`> MAX_MESSAGE_BYTES`),
//! - deterministic `encode_tool_result_in` and `encode_error_in`.

use core::mem::size_of;

use blaze_api::{CompileMode, DiagnosticSeverity, Request, Response, ResponseError, Target};
use blaze_data::{Int, ToValue, Value};
use blaze_json::{Limits as JsonLimits, read_in};
use blaze_own::testing::{Counting, TestHeap};
use blaze_own::{
    BrandedAlloc, DropWith, LinearGuard, String, UnmanagedString, UnmanagedVec, Vec as BlazeVec,
    with_brand,
};
use blaze_repl::{EvalResponse, ReplEdition};

use crate::{
    ERR_INVALID_PARAMS, ERR_INVALID_REQUEST, ERR_METHOD_NOT_FOUND, ERR_PARSE, MAX_MESSAGE_BYTES,
    McpCore, PROTOCOL_VERSION, RequestId, SERVER_NAME, Step, encode_error_in,
    encode_tool_result_in, format_eval_summary_in, format_rpc_summary_in,
    parse_blaze_diagnostics, resolve_blaze_home_dir,
};

#[test]
fn zero_stored_allocator_layout_proof() {
    assert_eq!(size_of::<RequestId<'_>>(), 24);
}

#[test]
fn initialize_notification_and_ping_lifecycle() {
    let counting = Counting::new(TestHeap);
    with_brand(|brand| {
        let alloc = BrandedAlloc::new(&counting, brand);
        let mut core = McpCore::with_version("0.9.0-test");
        assert!(!core.is_initialized());

        let step = core.step(
            br#"{"jsonrpc":"2.0","id":1,"method":"initialize","params":{"clientInfo":{"name":"test"}}}"#,
            &alloc,
        );
        assert!(core.is_initialized());
        let Step::Reply(reply) = step else { panic!("expected Reply, got {step:?}") };
        let val = read_in(reply.as_bytes(), JsonLimits::SHIPPED, &counting).expect("valid JSON");
        reply.free(&alloc);

        let Value::Map(ref env) = val else { panic!("expected object") };
        assert_eq!(env.get("jsonrpc"), Some(&Value::Text(String::from_str_in("2.0", &counting))));
        assert_eq!(env.get("id"), Some(&Value::Int(Int::from_u64(1))));
        let Some(Value::Map(res)) = env.get("result") else { panic!("missing result") };
        assert_eq!(
            res.get("protocolVersion"),
            Some(&Value::Text(String::from_str_in(PROTOCOL_VERSION, &counting)))
        );
        let Some(Value::Map(caps)) = res.get("capabilities") else { panic!("missing capabilities") };
        assert!(matches!(caps.get("tools"), Some(Value::Map(_))));
        let Some(Value::Map(info)) = res.get("serverInfo") else { panic!("missing serverInfo") };
        assert_eq!(info.get("name"), Some(&Value::Text(String::from_str_in(SERVER_NAME, &counting))));
        assert_eq!(
            info.get("version"),
            Some(&Value::Text(String::from_str_in("0.9.0-test", &counting)))
        );

        let step =
            core.step(b"{\"jsonrpc\":\"2.0\",\"method\":\"notifications/initialized\"}\r\n", &alloc);
        assert!(matches!(step, Step::NoReply));
        step.free(&alloc);

        let step = core.step(b"{\"jsonrpc\":\"2.0\",\"id\":\"p-42\",\"method\":\"ping\"}\n", &alloc);
        let Step::Reply(ping_reply) = step else { panic!("expected Reply") };
        assert_eq!(ping_reply.as_str(), r#"{"id":"p-42","jsonrpc":"2.0","result":{}}"#);
        ping_reply.free(&alloc);
    });
    counting.assert_empty();
}

#[test]
fn tools_list_exposes_exactly_two_tools() {
    let counting = Counting::new(TestHeap);
    with_brand(|brand| {
        let alloc = BrandedAlloc::new(&counting, brand);
        let mut core = McpCore::new();

        let step =
            core.step(br#"{"jsonrpc":"2.0","id":2,"method":"tools/list","params":{}}"#, &alloc);
        let Step::Reply(reply) = step else { panic!("expected Reply") };
        let parsed = read_in(reply.as_bytes(), JsonLimits::SHIPPED, &counting).expect("valid JSON");
        let Value::Map(ref env) = parsed else {
            panic!("expected map")
        };
        reply.free(&alloc);

        let Some(Value::Map(res)) = env.get("result") else { panic!("missing result") };
        let Some(Value::List(tools)) = res.get("tools") else { panic!("missing tools list") };

        assert_eq!(tools.len(), 2, "blaze mcp must expose exactly 2 tools (no tool sprawl)");

        let Value::Map(t0) = &tools[0] else { panic!("tool 0 must be object") };
        let Value::Map(t1) = &tools[1] else { panic!("tool 1 must be object") };
        assert_eq!(t0.get("name"), Some(&Value::Text(String::from_str_in("blaze_eval", &counting))));
        assert_eq!(t1.get("name"), Some(&Value::Text(String::from_str_in("blaze_rpc", &counting))));
        let Some(Value::Text(eval_desc)) = t0.get("description") else {
            panic!("missing blaze_eval description")
        };
        assert!(eval_desc.as_str().contains("blaze-tab"), "{}", eval_desc.as_str());
        assert!(eval_desc.as_str().contains("fixpoint"), "{}", eval_desc.as_str());
        assert!(eval_desc.as_str().contains("BuildSpec"), "{}", eval_desc.as_str());

        for tool in [t0, t1] {
            let Some(Value::Map(schema)) = tool.get("inputSchema") else {
                panic!("missing inputSchema")
            };
            assert_eq!(schema.get("additionalProperties"), Some(&Value::Bool(false)));
        }
    });
    counting.assert_empty();
}

#[test]
fn tools_call_blaze_eval_happy_and_error_paths() {
    let counting = Counting::new(TestHeap);
    with_brand(|brand| {
        let alloc = BrandedAlloc::new(&counting, brand);
        let mut core = McpCore::new();

        let step = core.step(
            br#"{"jsonrpc":"2.0","id":10,"method":"tools/call","params":{"name":"blaze_eval","arguments":{"code":"1 + 2"}}}"#,
            &alloc,
        );
        match step {
            Step::CallEval { id, code, reset, edition } => {
                let expected_id = RequestId::Int(Int::from_u64(10));
                assert_eq!(id, expected_id);
                expected_id.free(&alloc);
                assert_eq!(code.as_str(), "1 + 2");
                assert!(!reset);
                assert_eq!(edition, None);
                id.free(&alloc);
                code.free(&alloc);
            }
            other => panic!("expected CallEval, got {other:?}"),
        }

        let step = core.step(
            br#"{"jsonrpc":"2.0","id":"ev-2","method":"tools/call","params":{"name":"blaze_eval","arguments":{"code":"let x = 7;","reset":true,"edition":"2024"}}}"#,
            &alloc,
        );
        match step {
            Step::CallEval { id, code, reset, edition } => {
                let expected = RequestId::Text(UnmanagedString::from_str_in(&alloc, "ev-2"));
                assert_eq!(id, expected);
                expected.free(&alloc);
                assert_eq!(code.as_str(), "let x = 7;");
                assert!(reset);
                assert_eq!(edition, Some(ReplEdition::Rust2024));
                id.free(&alloc);
                code.free(&alloc);
            }
            other => panic!("expected CallEval, got {other:?}"),
        }

        let step = core.step(
            br#"{"jsonrpc":"2.0","id":11,"method":"tools/call","params":{"name":"blaze_eval","arguments":{"code":"1","bogus":true}}}"#,
            &alloc,
        );
        assert_error_code(step, ERR_INVALID_PARAMS, &alloc).free(&alloc);

        let step = core.step(
            br#"{"jsonrpc":"2.0","id":12,"method":"tools/call","params":{"name":"blaze_eval","arguments":{"code":"1","edition":"2015"}}}"#,
            &alloc,
        );
        assert_error_code(step, ERR_INVALID_PARAMS, &alloc).free(&alloc);
    });
    counting.assert_empty();
}

#[test]
fn tools_call_blaze_rpc_delegates_strictly_to_blaze_api() {
    let counting = Counting::new(TestHeap);
    with_brand(|brand| {
        let alloc = BrandedAlloc::new(&counting, brand);
        let mut core = McpCore::new();

        let step = core.step(
            br#"{"jsonrpc":"2.0","id":20,"method":"tools/call","params":{"name":"blaze_rpc","arguments":{"request":{"cmd":"build","target":{"kind":"package","name":"blaze-mcp"},"mode":{"kind":"jit","eager":true}}}}}"#,
            &alloc,
        );
        match step {
            Step::CallRpc { id, request } => {
                let expected_id = RequestId::Int(Int::from_u64(20));
                assert_eq!(id, expected_id);
                expected_id.free(&alloc);
                match request {
                    Request::Build { target, mode, .. } => {
                        assert_eq!(target, Target::package("blaze-mcp", &counting));
                        assert_eq!(mode, CompileMode::Jit { eager: true });
                    }
                    other => panic!("expected Build, got {other:?}"),
                }
                id.free(&alloc);
            }
            other => panic!("expected CallRpc, got {other:?}"),
        }

        let step = core.step(
            br#"{"jsonrpc":"2.0","id":21,"method":"tools/call","params":{"name":"blaze_rpc","arguments":{"request":{"cmd":"build","mode":{"kind":"jit","opt_all":true}}}}}"#,
            &alloc,
        );
        let msg = assert_error_code(step, ERR_INVALID_PARAMS, &alloc);
        assert!(msg.as_str().contains("opt_all"), "expected dotted-path refusal, got: {}", msg.as_str());
        msg.free(&alloc);

        let step = core.step(
            br#"{"jsonrpc":"2.0","id":22,"method":"tools/call","params":{"name":"blaze_rpc","arguments":{"request":{"cmd":"build"}}}}"#,
            &alloc,
        );
        let msg = assert_error_code(step, ERR_INVALID_PARAMS, &alloc);
        assert!(msg.as_str().contains("mode"), "expected missing mode error, got: {}", msg.as_str());
        msg.free(&alloc);
    });
    counting.assert_empty();
}

#[test]
fn invalid_envelopes_unknown_methods_and_oversized_frames() {
    let counting = Counting::new(TestHeap);
    with_brand(|brand| {
        let alloc = BrandedAlloc::new(&counting, brand);
        let mut core = McpCore::new();

        assert_error_code(core.step(b"{not valid json", &alloc), ERR_PARSE, &alloc).free(&alloc);
        assert_error_code(core.step(b"[1, 2, 3]", &alloc), ERR_INVALID_REQUEST, &alloc).free(&alloc);
        assert_error_code(
            core.step(br#"{"jsonrpc":"1.0","id":1,"method":"ping"}"#, &alloc),
            ERR_INVALID_REQUEST,
            &alloc,
        )
        .free(&alloc);
        assert_error_code(
            core.step(br#"{"jsonrpc":"2.0","id":1,"method":"ping","extra":123}"#, &alloc),
            ERR_INVALID_REQUEST,
            &alloc,
        )
        .free(&alloc);
        assert_error_code(
            core.step(br#"{"jsonrpc":"2.0","id":true,"method":"ping"}"#, &alloc),
            ERR_INVALID_REQUEST,
            &alloc,
        )
        .free(&alloc);
        assert_error_code(
            core.step(br#"{"jsonrpc":"2.0","id":99,"method":"resources/list"}"#, &alloc),
            ERR_METHOD_NOT_FOUND,
            &alloc,
        )
        .free(&alloc);

        let notif = core.step(
            br#"{"jsonrpc":"2.0","method":"notifications/cancelled","params":{"requestId":1}}"#,
            &alloc,
        );
        assert!(matches!(notif, Step::NoReply));
        notif.free(&alloc);

        assert_error_code(
            core.step(
                br#"{"jsonrpc":"2.0","id":30,"method":"tools/call","params":{"name":"blaze_unknown","arguments":{}}}"#,
                &alloc,
            ),
            ERR_INVALID_PARAMS,
            &alloc,
        )
        .free(&alloc);

        let mut huge: UnmanagedVec<'_, u8> =
            UnmanagedVec::with_capacity_in(&alloc, MAX_MESSAGE_BYTES + 1);
        huge.resize(&alloc, MAX_MESSAGE_BYTES + 1, b' ');
        let msg = assert_error_code(core.step(huge.as_slice(), &alloc), ERR_INVALID_REQUEST, &alloc);
        assert!(msg.as_str().contains("MAX_MESSAGE_BYTES"));
        msg.free(&alloc);
        huge.free(&alloc);
    });
    counting.assert_empty();
}

#[test]
fn encode_tool_result_and_error_are_deterministic_compact_json() {
    let counting = Counting::new(TestHeap);
    with_brand(|brand| {
        let alloc = BrandedAlloc::new(&counting, brand);
        let id = RequestId::Int(Int::from_u64(7));
        let eval_resp = LinearGuard::new(
            EvalResponse::ok(
                1,
                Some(UnmanagedString::from_str_in(&alloc, "42")),
                UnmanagedString::new(),
                UnmanagedString::new(),
                2,
            ),
            |r| r.drop_with(&alloc),
        );
        let structured = eval_resp.to_value(&counting);
        let encoded = encode_tool_result_in(&id, "42", &structured, false, &alloc);
        assert_eq!(
            encoded.as_str(),
            r#"{"id":7,"jsonrpc":"2.0","result":{"content":[{"text":"42","type":"text"}],"isError":false,"structuredContent":{"diagnostics":[],"ok":true,"stderr":"","stdout":"","turn":1,"value":"42","wall_ms":2}}}"#
        );
        encoded.free(&alloc);
        id.free(&alloc);

        let null_id = RequestId::Null;
        let err_line = encode_error_in(&null_id, ERR_PARSE, "bad json", &alloc);
        null_id.free(&alloc);
        assert_eq!(
            err_line.as_str(),
            r#"{"error":{"code":-32700,"message":"bad json"},"id":null,"jsonrpc":"2.0"}"#
        );
        err_line.free(&alloc);
    });
    counting.assert_empty();
}

fn assert_error_code<'id, A: core::alloc::Allocator + Clone>(
    step: Step<'id, A>,
    expected_code: i64,
    alloc: &BrandedAlloc<'id, A>,
) -> UnmanagedString<'id> {
    let Step::Reply(reply) = step else {
        panic!("expected Reply with error {expected_code}, got {step:?}");
    };
    let parsed =
        read_in(reply.as_bytes(), JsonLimits::SHIPPED, alloc.alloc().clone()).expect("valid JSON");
    let Value::Map(ref env) = parsed else {
        panic!("reply was not a JSON object: {}", reply.as_str());
    };
    let Some(Value::Map(err)) = env.get("error") else {
        panic!("reply missing `error` field: {}", reply.as_str());
    };
    assert_eq!(
        err.get("code"),
        Some(&Value::Int(Int::from_i64(expected_code))),
        "unexpected error code in reply: {}",
        reply.as_str()
    );
    let Some(Value::Text(msg)) = err.get("message") else {
        panic!("error missing `message` field: {}", reply.as_str());
    };
        let out = UnmanagedString::from_str_in(alloc, msg.as_str());
    reply.free(alloc);
    out
}

#[test]
fn driver_helpers_resolve_home_parse_diagnostics_and_format_summaries() {
    assert_eq!(
        resolve_blaze_home_dir("/Users/andrewgazelka/.cache/blaze/mcp-blaze-home"),
        "/Users/andrewgazelka/.cache/blaze/mcp-blaze-home"
    );
    assert_eq!(
        resolve_blaze_home_dir("/Users/andrewgazelka/.cache/blaze/mcp-blaze-home/.blaze"),
        "/Users/andrewgazelka/.cache/blaze/mcp-blaze-home"
    );
    assert_eq!(
        resolve_blaze_home_dir("/Users/andrewgazelka/.cache/blaze/mcp-blaze-home/.blaze/"),
        "/Users/andrewgazelka/.cache/blaze/mcp-blaze-home"
    );

    let counting = Counting::new(TestHeap);
    with_brand(|brand| {
        let alloc = BrandedAlloc::new(&counting, brand);
        let stderr = "xqz9m  error[types]  src/cell_4.rs:7:30  found `&str`, expected `i32` (E0308 Mismatch)\n\
                      src/cell_3.rs:12:9: error[E0308]: mismatched types\n\
                      warning: unused variable\n\
                      error: aborting due to 1 previous error\n";
        let diags = parse_blaze_diagnostics(stderr, &alloc);
        assert_eq!(diags.len(), 4);
        assert_eq!(diags[0].severity, DiagnosticSeverity::Error);
        assert_eq!(diags[0].code.as_ref().map(|s| s.as_str()), Some("types"));
        assert_eq!(diags[0].file.as_ref().map(|s| s.as_str()), Some("src/cell_4.rs"));
        assert_eq!(diags[0].line, Some(7));
        assert_eq!(diags[0].column, Some(30));
        assert_eq!(diags[0].message.as_str(), "found `&str`, expected `i32` (E0308 Mismatch)");
        assert_eq!(diags[1].severity, DiagnosticSeverity::Error);
        assert_eq!(diags[1].code.as_ref().map(|s| s.as_str()), Some("E0308"));
        assert_eq!(diags[1].file.as_ref().map(|s| s.as_str()), Some("src/cell_3.rs"));
        assert_eq!(diags[1].line, Some(12));
        assert_eq!(diags[1].column, Some(9));
        assert_eq!(diags[1].message.as_str(), "mismatched types");
        assert_eq!(diags[2].severity, DiagnosticSeverity::Warning);
        assert_eq!(diags[3].severity, DiagnosticSeverity::Error);

        let err_eval = EvalResponse {
            ok: false,
            turn: 2,
            value: None,
            stdout: UnmanagedString::new(),
            stderr: UnmanagedString::from_str_in(&alloc, stderr),
            diagnostics: diags,
            wall_ms: 9,
        };
        let eval_text = format_eval_summary_in(&err_eval, &alloc);
        assert!(eval_text.as_str().contains("error[E0308]: mismatched types"));
        eval_text.free(&alloc);
        err_eval.free(&alloc);

        let ok_eval = EvalResponse::ok(
            3,
            Some(UnmanagedString::from_str_in(&alloc, "84")),
            UnmanagedString::from_str_in(&alloc, "hi\n"),
            UnmanagedString::new(),
            5,
        );
        let ok_text = format_eval_summary_in(&ok_eval, &alloc);
        assert_eq!(ok_text.as_str(), "hi\n84");
        ok_text.free(&alloc);
        ok_eval.free(&alloc);

        let rpc_err = Response::Err {
            error: ResponseError {
                code: String::from_str_in("check_error", &counting),
                message: String::from_str_in("no Cargo.toml found", &counting),
                path: None,
            },
            diagnostics: BlazeVec::new_in(&counting),
        };
        let rpc_text = format_rpc_summary_in(&rpc_err, &alloc);
        assert_eq!(rpc_text.as_str(), "check_error: no Cargo.toml found");
        rpc_text.free(&alloc);
    });
    counting.assert_empty();
}
