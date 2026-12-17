//! Unit tests for `blaze-api`: canonical round-trip across every variant, strict refusal of
//! missing required fields (`mode` on `build`), unknown keys, illegal field combinations
//! (`opt_all` on `jit`, `eager` on `experimental_aot`, `limit` on `why.target`), invalid tags,
//! dotted error paths, `CompileMode` `--opts` decoding, `Response` round-trips, and `blaze-tab`.

use blaze_data::{Kind, Shape};
use blaze_own::testing::FailAt;
use blaze_own::{Alloc, AllocFailure, DropWith, Erased, LinearGuard, String, Vec, cap};

use crate::{
    ApiDecodeError, ApiEncodeError, BuildSpec, CfgMatrixMode, CheckSpec, CommandStats, CompileMode,
    DEFAULT_WHY_LIMIT, DebugOpts, Diagnostic, DiagnosticSeverity, EmitMode, LinkMode, LtoMode,
    Profile, Request, Response, ResponseError, RunSpec, SafetyPolicy, Target, TestSpec, WhyQuery,
    decode_build_spec_json, decode_build_spec_tab, decode_check_spec_json, decode_check_spec_tab,
    decode_compile_mode_json, decode_emit_mode_json, decode_request_json, decode_request_tab,
    decode_response_json, decode_run_spec_json, decode_test_spec_json, decode_test_spec_tab,
    encode_build_spec_json, encode_build_spec_tab, encode_check_spec_json, encode_check_spec_tab,
    encode_compile_mode_json, encode_emit_mode_json, encode_request_json, encode_request_tab,
    encode_response_json, encode_response_tab, encode_run_spec_json, encode_test_spec_json,
    encode_test_spec_tab,
};

#[cfg(test)]
#[track_caller]
fn must_ok<#[blaze::linear] T, E: core::fmt::Debug>(result: Result<T, E>, msg: &str) -> T {
    match result {
        Ok(value) => value,
        Err(error) => panic!("{msg}: {error:?}"),
    }
}

#[cfg(test)]
#[track_caller]
fn must_err<T: core::fmt::Debug, E>(result: Result<T, E>, msg: &str) -> E {
    match result {
        Err(error) => error,
        Ok(value) => panic!("{msg}: unexpected success {value:?}"),
    }
}

fn heap() -> Alloc<'static> {
    blaze_own::testing::heap().alloc()
}

#[test]
fn request_construction_propagates_allocation_refusals() {
    let spec = must_ok(decode_build_spec_json(r#"{"packages":["a","b"],"out":"app"}"#, heap()), "spec");
    let events = must_ok(
        blaze_own::testing::every_failure(&heap(), |alloc| -> Result<(), blaze_own::AllocFailure> {
            drop(spec.to_request_in(alloc)?);
            drop(Target::package("app", alloc)?);
            drop(Target::bin(Some("app"), "server", alloc)?);
            drop(Target::test(Some("app"), Some("filter"), alloc)?);
            drop(WhyQuery::target("main", alloc)?);
            Ok(())
        }),
        "each refusal must reach the caller and release earlier fields",
    );
    assert!(events > 0);
}

fn encoded<'a, E: core::fmt::Debug>(
    alloc: Alloc<'a>,
    #[blaze::consumes] result: Result<cap::String, E>,
) -> LinearGuard<cap::String, impl FnOnce(cap::String) + 'a> {
    LinearGuard::new(must_ok(result, "encode"), move |text| text.drop_with(alloc))
}

// ToValue builds allocator-bound scratch data infallibly. Measure a successful
// encoding, then refuse only its final copy into cap::String on the replay.
fn refuse_output<'a, E: core::fmt::Debug>(
    allocator: &'a Erased<FailAt<Alloc<'static>>>,
    encode: impl Fn(Alloc<'a>) -> Result<cap::String, ApiEncodeError<E>>,
) {
    let a = allocator.handle();
    let fail = allocator.inner();
    let start = fail.seen();
    must_ok(encode(a), "encode").drop_with(a);
    let events = fail.seen() - start;
    assert!(events > 0);
    fail.fail_at(fail.seen() + events - 1);
    match encode(a) {
        Err(ApiEncodeError::Alloc(AllocFailure::Refused { .. })) => {}
        Err(other) => panic!("wrong encoding error: {other:?}"),
        Ok(text) => {
            text.drop_with(a);
            panic!("output allocation refusal was swallowed");
        }
    }
}

#[test]
fn capability_encoders_propagate_output_refusals() {
    let failing = Erased::new(FailAt::never(heap()));
    let build = BuildSpec::default_in(heap());
    let check = CheckSpec::default_in(heap());
    let test = TestSpec::default_in(heap());
    let run = must_ok(decode_run_spec_json("{}", heap()), "run");
    let request = must_ok(build.to_request_in(heap()), "request");
    let response = must_ok(
        decode_response_json(
            r#"{"status":"error","error":{"code":"eval_error","message":"missing arm","path":"code"},"diagnostics":[]}"#,
            heap(),
        ),
        "response",
    );
    let mode = CompileMode::Jit { eager: true };
    refuse_output(&failing, |a| with alloc = a { encode_compile_mode_json(mode) });
    refuse_output(&failing, |a| with alloc = a { encode_emit_mode_json(EmitMode::Jit) });
    refuse_output(&failing, |a| with alloc = a { encode_request_tab(&request) });
    refuse_output(&failing, |a| with alloc = a { encode_response_tab(&response) });
    refuse_output(&failing, |a| with alloc = a { encode_build_spec_json(&build) });
    refuse_output(&failing, |a| with alloc = a { encode_build_spec_tab(&build) });
    refuse_output(&failing, |a| with alloc = a { encode_check_spec_json(&check) });
    refuse_output(&failing, |a| with alloc = a { encode_check_spec_tab(&check) });
    refuse_output(&failing, |a| with alloc = a { encode_test_spec_json(&test) });
    refuse_output(&failing, |a| with alloc = a { encode_test_spec_tab(&test) });
    refuse_output(&failing, |a| with alloc = a { encode_run_spec_json(&run) });
}

#[test]
fn codec_refusal_preserves_the_writer_error() {
    let a = heap();
    match with alloc = a { crate::encode_json(&f64::INFINITY) } {
        Err(ApiEncodeError::Write(error)) => {
            assert!(matches!(error.what, blaze_json::Unwritable::NonFinite(_)));
        }
        Err(other) => panic!("wrong encoding error: {other:?}"),
        Ok(text) => {
            text.drop_with(a);
            panic!("non-finite number encoded as JSON");
        }
    }
}

fn round_trip_request(req: &Request<Alloc<'static>>) -> String<Alloc<'static>> {
    let a = heap();
    let json = encode_request_json(req, a);
    let back = decode_request_json(json.as_str(), a)
        .unwrap_or_else(|e| panic!("request JSON failed to round-trip: {e}\njson: {}", json.as_str()));
    assert_eq!(&back, req, "JSON round-trip mismatch; json: {}", json.as_str());

    let tab = encoded(a, with alloc = a { encode_request_tab(req) });
    let back_tab = decode_request_tab(tab.as_str(), a)
        .unwrap_or_else(|e| panic!("request TAB failed to round-trip: {e}\ntab: {}", tab.as_str()));
    assert_eq!(&back_tab, req, "TAB round-trip mismatch; tab: {}", tab.as_str());

    json
}

fn expect_schema_err(json: &str) -> (String<Alloc<'static>>, Shape, String<Alloc<'static>>) {
    let a = heap();
    let err = must_err(decode_request_json(json, a), "expected strict schema error, but decode succeeded");
    let rendered = blaze_own::text::format(a, core::format_args!("{err}"));
    match err {
        ApiDecodeError::Schema(shape_err) => (shape_err.path, shape_err.shape, rendered),
        ApiDecodeError::Syntax(syntax_err) => {
            panic!("expected schema error, got syntax error: {syntax_err} for input: {json}")
        }
    }
}

#[test]
fn round_trip_all_request_and_target_variants() {
    let a = heap();

    // 1. Check (Workspace, strict default safety, debug off)
    let check_ws = Request::Check {
        target: Target::workspace(),
        safety: SafetyPolicy::strict_in(a),
        debug: DebugOpts::NONE,
    };
    let json = round_trip_request(&check_ws);
    assert_eq!(
        json.as_str(),
        r#"{"cmd":"check","debug":{"causal_parquet":false,"plain":false,"stats":false},"safety":{"allow_all_unsafe":false},"target":{"kind":"workspace"}}"#
    );

    // 2. Check (Package, custom safety + debug)
    let mut custom_safety = SafetyPolicy::strict_in(a);
    custom_safety.allow_all_unsafe = true;
    let check_pkg = Request::Check {
        target: must_ok(Target::package("blaze-api", a), "wire text"),
        safety: custom_safety,
        debug: DebugOpts { stats: true, causal_parquet: true, plain: false },
    };
    round_trip_request(&check_pkg);

    // 3. Build (JIT lazy, Bin without package, no out)
    let build_jit_lazy = Request::Build {
        target: must_ok(Target::bin(None, "hello", a), "wire text"),
        mode: CompileMode::Jit { eager: false },
        out: None,
        safety: SafetyPolicy::strict_in(a),
        debug: DebugOpts::NONE,
    };
    let json = round_trip_request(&build_jit_lazy);
    assert_eq!(
        json.as_str(),
        r#"{"cmd":"build","debug":{"causal_parquet":false,"plain":false,"stats":false},"mode":{"eager":false,"kind":"jit"},"safety":{"allow_all_unsafe":false},"target":{"kind":"bin","name":"hello"}}"#
    );

    // 4. Build (JIT eager, Bin with package, explicit out)
    let build_jit_eager = Request::Build {
        target: must_ok(Target::bin(Some("app"), "server", a), "wire text"),
        mode: CompileMode::Jit { eager: true },
        out: Some(String::from_str_in("dist/server", a)),
        safety: SafetyPolicy::strict_in(a),
        debug: DebugOpts { stats: true, causal_parquet: false, plain: true },
    };
    round_trip_request(&build_jit_eager);

    // 5. Build (ExperimentalAot opt_all=false and opt_all=true)
    for opt_all in [false, true] {
        let mut safety = SafetyPolicy::strict_in(a);
        safety.allow_all_unsafe = true;
        let build_aot = Request::Build {
            target: must_ok(Target::package("demo", a), "wire text"),
            mode: CompileMode::ExperimentalAot { opt_all },
            out: Some(String::from_str_in("/tmp/demo", a)),
            safety,
            debug: DebugOpts::NONE,
        };
        round_trip_request(&build_aot);
    }

    // 6. Run (with args)
    let mut args = Vec::new_in(a);
    args.push(String::from_str_in("--port", a));
    args.push(String::from_str_in("8080", a));
    let run_req = Request::Run {
        target: must_ok(Target::bin(Some("web"), "webd", a), "wire text"),
        args,
        safety: SafetyPolicy::strict_in(a),
        debug: DebugOpts::NONE,
    };
    round_trip_request(&run_req);

    // 7. Test (Test target with and without package/filter)
    let test_all = Request::Test {
        target: must_ok(Target::test(None, None, a), "wire text"),
        safety: SafetyPolicy::strict_in(a),
        debug: DebugOpts::NONE,
    };
    round_trip_request(&test_all);

    let test_filtered = Request::Test {
        target: must_ok(Target::test(Some("blaze-api"), Some("round_trip"), a), "wire text"),
        safety: SafetyPolicy::strict_in(a),
        debug: DebugOpts { stats: false, causal_parquet: false, plain: true },
    };
    round_trip_request(&test_filtered);

    // 8. Why (all four WhyQuery variants)
    round_trip_request(&Request::Why { query: WhyQuery::Summary { limit: 15 } });
    round_trip_request(&Request::Why { query: WhyQuery::Top { limit: 5 } });
    round_trip_request(&Request::Why { query: WhyQuery::Wasted { limit: 50 } });
    round_trip_request(&Request::Why {
        query: must_ok(WhyQuery::target("src/main.rs::main", a), "wire text"),
    });
}

#[test]
fn minimal_wire_defaults_for_optional_fields() {
    let a = heap();

    // `check` with only `cmd` defaults target -> Workspace, safety -> strict, debug -> NONE.
    let req = must_ok(decode_request_json(r#"{"cmd":"check"}"#, a), "minimal check");
    assert_eq!(
        req,
        Request::Check {
            target: Target::Workspace,
            safety: SafetyPolicy::strict_in(a),
            debug: DebugOpts::NONE,
        }
    );

    // `build` with `mode` (`eager` omitted -> false) defaults target/out/safety/debug.
    let req = must_ok(
        decode_request_json(r#"{"cmd":"build","mode":{"kind":"jit"}}"#, a),
        "minimal jit build",
    );
    assert_eq!(
        req,
        Request::Build {
            target: Target::Workspace,
            mode: CompileMode::Jit { eager: false },
            out: None,
            safety: SafetyPolicy::strict_in(a),
            debug: DebugOpts::NONE,
        }
    );

    // `build` with `experimental_aot` (`opt_all` omitted -> false) and explicit null `out`.
    let req = must_ok(
        decode_request_json(
            r#"{"cmd":"build","mode":{"kind":"experimental_aot"},"out":null}"#,
            a,
        ),
        "minimal aot build",
    );
    assert_eq!(
        req,
        Request::Build {
            target: Target::Workspace,
            mode: CompileMode::ExperimentalAot { opt_all: false },
            out: None,
            safety: SafetyPolicy::strict_in(a),
            debug: DebugOpts::NONE,
        }
    );

    // `why` summary with omitted `limit` defaults to DEFAULT_WHY_LIMIT.
    let req = must_ok(
        decode_request_json(r#"{"cmd":"why","query":{"kind":"summary"}}"#, a),
        "minimal why summary",
    );
    let expected: Request<blaze_own::Alloc<'_>> =
        Request::Why { query: WhyQuery::Summary { limit: DEFAULT_WHY_LIMIT } };
    assert_eq!(req, expected);
}

#[test]
fn build_without_mode_is_refused() {
    let (path, shape, msg) = expect_schema_err(r#"{"cmd":"build"}"#);
    assert_eq!(path.as_str(), "mode");
    assert_eq!(shape, Shape::Missing);
    assert_eq!(msg.as_str(), "mode: missing");

    // Even when target/safety/debug are present, omitting `mode` is refused.
    let (path, shape, _) = expect_schema_err(
        r#"{"cmd":"build","target":{"kind":"workspace"},"debug":{"stats":true}}"#,
    );
    assert_eq!(path.as_str(), "mode");
    assert_eq!(shape, Shape::Missing);

    // Null `mode` is also refused (expected map, found null).
    let (path, shape, _) = expect_schema_err(r#"{"cmd":"build","mode":null}"#);
    assert_eq!(path.as_str(), "mode");
    assert_eq!(shape, Shape::Expected { expected: Kind::Map, found: Kind::Null });
}

#[test]
fn illegal_compile_mode_combinations_are_refused() {
    // `opt_all` on `jit` is strictly refused at path `mode`.
    let (path, shape, msg) =
        expect_schema_err(r#"{"cmd":"build","mode":{"kind":"jit","opt_all":true}}"#);
    assert_eq!(path.as_str(), "mode");
    assert_eq!(shape, Shape::UnknownFields { count: 1 });
    assert!(msg.as_str().contains(r#"unknown field "opt_all""#), "{msg}");
    assert!(msg.as_str().contains(r#"known: "kind", "eager""#), "{msg}");

    // `eager` on `experimental_aot` is strictly refused at path `mode`.
    let (path, shape, msg) =
        expect_schema_err(r#"{"cmd":"build","mode":{"kind":"experimental_aot","eager":true}}"#);
    assert_eq!(path.as_str(), "mode");
    assert_eq!(shape, Shape::UnknownFields { count: 1 });
    assert!(msg.as_str().contains(r#"unknown field "eager""#), "{msg}");
    assert!(msg.as_str().contains(r#"known: "kind", "opt_all""#), "{msg}");

    // Aliases like `"aot"` or `"release"` are strictly refused at path `mode.kind`.
    let (path, shape, msg) = expect_schema_err(r#"{"cmd":"build","mode":{"kind":"aot"}}"#);
    assert_eq!(path.as_str(), "mode.kind");
    assert_eq!(shape, Shape::UnknownVariant);
    assert!(msg.as_str().contains(r#"unknown variant "aot""#), "{msg}");
    assert!(msg.as_str().contains(r#"known: "jit", "experimental_aot""#), "{msg}");
}

#[test]
fn decode_compile_mode_json_for_build_opts() {
    let a = heap();

    let jit_default = must_ok(decode_compile_mode_json(r#"{"kind":"jit"}"#, a), "jit default");
    assert_eq!(jit_default, CompileMode::Jit { eager: false });
    assert_eq!(
        encoded(a, with alloc = a { encode_compile_mode_json(jit_default) }).as_str(),
        r#"{"eager":false,"kind":"jit"}"#
    );

    let jit_eager =
        must_ok(decode_compile_mode_json(r#"{"kind":"jit","eager":true}"#, a), "jit eager");
    assert_eq!(jit_eager, CompileMode::Jit { eager: true });
    let json = encoded(a, with alloc = a { encode_compile_mode_json(jit_eager) });
    assert_eq!(must_ok(decode_compile_mode_json(json.as_str(), a), "mode"), jit_eager);

    let aot_opt = must_ok(
        decode_compile_mode_json(r#"{"kind":"experimental_aot","opt_all":true}"#, a),
        "aot opt_all",
    );
    assert_eq!(aot_opt, CompileMode::ExperimentalAot { opt_all: true });
    assert_eq!(
        encoded(a, with alloc = a { encode_compile_mode_json(aot_opt) }).as_str(),
        r#"{"kind":"experimental_aot","opt_all":true}"#
    );

    // Illegal combo on `--opts`: `opt_all` on `jit` is refused.
    let err = must_err(
        decode_compile_mode_json(r#"{"kind":"jit","opt_all":false}"#, a),
        "opt_all on jit must fail",
    );
    assert_eq!(err.shape(), Some(Shape::UnknownFields { count: 1 }));
    let rendered = blaze_own::text::format(a, core::format_args!("{err}"));
    assert!(rendered.as_str().contains(r#"unknown field "opt_all""#), "{rendered}");
}

#[test]
fn unknown_keys_and_illegal_variant_fields_refused_with_exact_paths() {
    // Unknown top-level key on `check` (e.g., passing `mode` to `check`).
    let (path, shape, msg) = expect_schema_err(r#"{"cmd":"check","mode":{"kind":"jit"}}"#);
    assert_eq!(path.as_str(), "");
    assert_eq!(shape, Shape::UnknownFields { count: 1 });
    assert!(msg.as_str().contains(r#"unknown field "mode""#), "{msg}");

    // Unknown key inside `target` (e.g., `name` on `workspace`).
    let (path, shape, msg) =
        expect_schema_err(r#"{"cmd":"check","target":{"kind":"workspace","name":"foo"}}"#);
    assert_eq!(path.as_str(), "target");
    assert_eq!(shape, Shape::UnknownFields { count: 1 });
    assert!(msg.as_str().contains(r#"unknown field "name""#), "{msg}");

    // Unknown key inside `safety`.
    let (path, shape, msg) =
        expect_schema_err(r#"{"cmd":"test","safety":{"allow_unsafe":true}}"#);
    assert_eq!(path.as_str(), "safety");
    assert_eq!(shape, Shape::UnknownFields { count: 1 });
    assert!(msg.as_str().contains(r#"unknown field "allow_unsafe""#), "{msg}");

    // Unknown key inside `debug`.
    let (path, shape, msg) = expect_schema_err(r#"{"cmd":"run","debug":{"verbose":true}}"#);
    assert_eq!(path.as_str(), "debug");
    assert_eq!(shape, Shape::UnknownFields { count: 1 });
    assert!(msg.as_str().contains(r#"unknown field "verbose""#), "{msg}");

    // `limit` is illegal on `why.target`, and `target` is illegal on `why.top`.
    let (path, shape, _) =
        expect_schema_err(r#"{"cmd":"why","query":{"kind":"target","target":"a.rs","limit":5}}"#);
    assert_eq!(path.as_str(), "query");
    assert_eq!(shape, Shape::UnknownFields { count: 1 });

    let (path, shape, _) =
        expect_schema_err(r#"{"cmd":"why","query":{"kind":"top","target":"a.rs"}}"#);
    assert_eq!(path.as_str(), "query");
    assert_eq!(shape, Shape::UnknownFields { count: 1 });

    // `debug` or `target` on `why` is refused.
    let (path, shape, _) =
        expect_schema_err(r#"{"cmd":"why","query":{"kind":"summary"},"debug":{"stats":true}}"#);
    assert_eq!(path.as_str(), "");
    assert_eq!(shape, Shape::UnknownFields { count: 1 });

    // Invalid command tag with typo hint.
    let (path, shape, msg) = expect_schema_err(r#"{"cmd":"chekc"}"#);
    assert_eq!(path.as_str(), "cmd");
    assert_eq!(shape, Shape::UnknownVariant);
    assert!(msg.as_str().contains(r#"did you mean "check"?"#), "{msg}");

    // Nested element type error reports indexed dotted path.
    let (path, shape, msg) =
        expect_schema_err(r#"{"cmd":"run","args":["ok",42]}"#);
    assert_eq!(path.as_str(), "args[1]");
    assert_eq!(shape, Shape::Expected { expected: Kind::Text, found: Kind::Int });
    assert_eq!(msg.as_str(), "args[1]: expected text, found integer");

    // Negative `limit` is refused as out of range for `u32`.
    let (path, shape, _) =
        expect_schema_err(r#"{"cmd":"why","query":{"kind":"top","limit":-1}}"#);
    assert_eq!(path.as_str(), "query.limit");
    assert_eq!(shape, Shape::OutOfRange { ty: "u32" });
}

#[test]
fn request_byte_limit_includes_whitespace_before_decoding() {
    let a = heap();
    let most = 1024 * 1024;
    with alloc = a {
        let mut text = LinearGuard::new(cap::String::from_str(r#"{"cmd":"check"}"#), |s| s.drop_with(a));
        for _ in text.as_str().len()..most {
            text.push(' ');
        }
        must_ok(decode_request_json(text.as_str(), a), "exactly 1 MiB");
        text.push(' ');
        let input = text.as_str();
        for error in [
            must_err(decode_request_json(input, a), "request"),
            must_err(decode_compile_mode_json(input, a), "compile mode"),
            must_err(decode_emit_mode_json(input, a), "emit mode"),
            must_err(decode_build_spec_json(input, a), "build"),
            must_err(decode_run_spec_json(input, a), "run"),
            must_err(decode_check_spec_json(input, a), "check"),
            must_err(decode_test_spec_json(input, a), "test"),
        ] {
            match error {
                ApiDecodeError::Syntax(e) => {
                    assert_eq!(e.what, blaze_json::What::TooLarge { len: most + 1, most });
                }
                ApiDecodeError::Schema(e) => panic!("parsed oversized JSON: {e}"),
            }
        }
        for error in [
            must_err(decode_request_tab(input, a), "request"),
            must_err(decode_build_spec_tab(input, a), "build"),
            must_err(decode_check_spec_tab(input, a), "check"),
            must_err(decode_test_spec_tab(input, a), "test"),
        ] {
            match error {
                crate::ApiTabDecodeError::Syntax(e) => {
                    assert_eq!(e.what, blaze_tab::What::TooLarge { len: most + 1, most });
                }
                crate::ApiTabDecodeError::Schema(e) => panic!("parsed oversized TAB: {e}"),
            }
        }
    }
}

#[test]
fn escaped_controls_in_request_selectors_and_nul_in_arguments_are_refused() {
    let a = heap();
    for (json, expected) in [
        (r#"{"cmd":"check","target":{"kind":"package","name":"a\u0000b"}}"#, "target.name"),
        (r#"{"cmd":"why","query":{"kind":"target","target":"a\nb"}}"#, "query.target"),
        (r#"{"cmd":"run","args":["ok","a\u0000b"]}"#, "args[1]"),
    ] {
        let (path, shape, _) = expect_schema_err(json);
        assert_eq!(path.as_str(), expected);
        assert!(matches!(shape, Shape::Invalid { .. }));
    }
    let err = must_err(decode_build_spec_json(r#"{"out":"a\rb"}"#, a), "invalid path");
    assert_eq!(err.path(), Some("out"));
    let err = must_err(decode_test_spec_json(r#"{"filter":"a\u007fb"}"#, a), "invalid filter");
    assert_eq!(err.path(), Some("filter"));
    let err = must_err(decode_check_spec_json(r#"{"packages":["a\tb"]}"#, a), "invalid name");
    assert_eq!(err.path(), Some("packages[0]"));
    let err = must_err(decode_run_spec_json(r#"{"args":["\u0000"]}"#, a), "invalid argv");
    assert_eq!(err.path(), Some("args[0]"));
    let spec = must_ok(decode_run_spec_json(r#"{"args":["a\nb"]}"#, a), "multiline argument");
    assert_eq!(spec.args[0].as_str(), "a\nb");
}

#[test]
fn syntax_errors_and_duplicate_keys_are_refused() {
    let a = heap();

    let err = must_err(
        decode_request_json(r#"{"cmd":"check","cmd":"test"}"#, a),
        "duplicate key must fail",
    );
    assert!(err.is_syntax());
    assert_eq!(err.path(), None);

    let err = must_err(decode_request_json(r#"{"cmd":"check"} trailing"#, a), "trailing garbage must fail");
    assert!(err.is_syntax());

    let err = must_err(decode_request_json(r#"{bad json"#, a), "malformed json must fail");
    assert!(err.is_syntax());
}

#[test]
fn response_json_and_tab_round_trip() {
    let a = heap();

    let mut diags = Vec::new_in(a);
    diags.push(Diagnostic {
        severity: DiagnosticSeverity::Warning,
        message: String::from_str_in("unused variable `x`", a),
        code: Some(String::from_str_in("unused_variables", a)),
        file: Some(String::from_str_in("src/lib.rs", a)),
        line: Some(42),
        column: Some(9),
    });
    diags.push(Diagnostic {
        severity: DiagnosticSeverity::Note,
        message: String::from_str_in("JIT warm-up cached", a),
        code: None,
        file: None,
        line: None,
        column: None,
    });

    let ok_resp = Response::Ok {
        exit_code: 0,
        diagnostics: diags,
        artifact: Some(String::from_str_in(".blaze/out/hello", a)),
        stdout: Some(String::from_str_in("hello\n", a)),
        stderr: None,
        tab: Some(String::from_str_in("[[root ms]; [src/lib.rs 3]]", a)),
        stats: Some(CommandStats {
            wall_ms: 14,
            tasks_total: 120,
            tasks_cached: 118,
            tasks_executed: 2,
            peak_rss_bytes: Some(64 * 1024 * 1024),
        }),
    };

    let json = encode_response_json(&ok_resp, a);
    let back = must_ok(decode_response_json(json.as_str(), a), "decode ok response");
    assert_eq!(back, ok_resp);

    let tab = encoded(a, with alloc = a { encode_response_tab(&ok_resp) });
    assert!(tab.as_str().contains("status:ok"), "tab: {}", tab.as_str());
    let decoded: Response<Alloc<'_>> =
        must_ok(
            blaze_tab::read_typed(tab.as_str().as_bytes(), blaze_tab::Limits::SHIPPED, a),
            "decode sparse diagnostics from TAB",
        );
    assert_eq!(decoded, ok_resp);

    let err_resp = Response::Err {
        error: ResponseError {
            code: String::from_str_in("decode_error", a),
            message: String::from_str_in("mode: missing", a),
            path: Some(String::from_str_in("mode", a)),
        },
        diagnostics: Vec::new_in(a),
    };
    let err_json = encode_response_json(&err_resp, a);
    let err_back = must_ok(decode_response_json(err_json.as_str(), a), "decode err response");
    assert_eq!(err_back, err_resp);
    let tab = encoded(a, with alloc = a { encode_response_tab(&err_resp) });
    let decoded: Response<Alloc<'_>> =
        must_ok(
            blaze_tab::read_typed(tab.as_str().as_bytes(), blaze_tab::Limits::SHIPPED, a),
            "decode typed TAB error",
        );
    assert_eq!(decoded, err_resp);
}

#[test]
fn build_spec_and_emit_mode_strict_json_and_tab_round_trip() {
    let a = heap();

    // 1. Default empty BuildSpec -> Dev + Jit.
    let minimal: BuildSpec<_> = must_ok(decode_build_spec_json("{}", a), "minimal BuildSpec");
    assert_eq!(minimal.profile, Profile::Dev);
    assert_eq!(minimal.emit, EmitMode::Jit);
    assert!(minimal.packages.is_empty());

    // 2. All EmitMode variants: jit, precompiled, bundle, standalone (default link by profile).
    let jit = must_ok(decode_build_spec_json(r#"{"emit":"jit"}"#, a), "jit");
    assert_eq!(jit.emit, EmitMode::Jit);

    let pre = must_ok(
        decode_build_spec_json(
            r#"{"packages":["blaze-api","blaze-repl"],"emit":"precompiled","profile":"release","workers":8}"#,
            a,
        ),
        "precompiled release",
    );
    assert_eq!(pre.emit, EmitMode::Precompiled);
    assert_eq!(pre.profile, Profile::Release);
    assert_eq!(pre.workers, Some(8));
    assert_eq!(pre.packages.len(), 2);
    assert_eq!(pre.packages[0].as_str(), "blaze-api");
    assert_eq!(pre.packages[1].as_str(), "blaze-repl");

    // Round-trip JSON + TAB.
    let pre_json = encoded(a, with alloc = a { encode_build_spec_json(&pre) });
    assert_eq!(must_ok(decode_build_spec_json(pre_json.as_str(), a), "rt json"), pre);
    let pre_tab = encoded(a, with alloc = a { encode_build_spec_tab(&pre) });
    assert_eq!(must_ok(decode_build_spec_tab(pre_tab.as_str(), a), "rt tab"), pre);

    // 3. Bundle mode.
    let bundle = must_ok(
        decode_build_spec_json(r#"{"emit":"bundle","pgo_profile":"ci.blzpgo"}"#, a),
        "bundle",
    );
    assert_eq!(bundle.emit, EmitMode::Bundle);
    assert_eq!(bundle.pgo_profile.as_ref().map(|s| s.as_str()), Some("ci.blzpgo"));

    // 4. Standalone defaults link=Incremental on Dev, link=Full on Release, and lto=Thin on both!
    let sa_dev = must_ok(decode_build_spec_json(r#"{"emit":"standalone"}"#, a), "standalone dev");
    assert_eq!(sa_dev.emit, EmitMode::Standalone { link: LinkMode::Incremental, lto: LtoMode::Thin });

    let sa_rel = must_ok(
        decode_build_spec_json(
            r#"{"emit":"standalone","profile":"release"}"#,
            a,
        ),
        "standalone release",
    );
    assert_eq!(sa_rel.emit, EmitMode::Standalone { link: LinkMode::Full, lto: LtoMode::Thin });

    // 5. Explicit standalone link/lto object forms override defaults cleanly.
    let sa_explicit = must_ok(
        decode_build_spec_json(
            r#"{"emit":{"kind":"standalone","link":"incremental"},"profile":"release","opt_all":true}"#,
            a,
        ),
        "standalone explicit incremental",
    );
    assert_eq!(
        sa_explicit.emit,
        EmitMode::Standalone { link: LinkMode::Incremental, lto: LtoMode::Thin }
    );
    assert!(sa_explicit.opt_all);

    let sa_full_lto = must_ok(
        decode_build_spec_json(
            r#"{"emit":{"standalone":{"link":"full","lto":"full"}},"profile":"release"}"#,
            a,
        ),
        "standalone explicit full lto",
    );
    assert_eq!(sa_full_lto.emit, EmitMode::Standalone { link: LinkMode::Full, lto: LtoMode::Full });
    let sa_full_json = encoded(a, with alloc = a { encode_build_spec_json(&sa_full_lto) });
    assert_eq!(
        must_ok(decode_build_spec_json(sa_full_json.as_str(), a), "rt standalone full json"),
        sa_full_lto
    );
    let sa_full_tab = encoded(a, with alloc = a { encode_build_spec_tab(&sa_full_lto) });
    assert_eq!(
        must_ok(decode_build_spec_tab(sa_full_tab.as_str(), a), "rt standalone full tab"),
        sa_full_lto
    );

    let sa_nested_default = must_ok(
        decode_build_spec_json(
            r#"{"emit":{"standalone":{}},"profile":"release"}"#,
            a,
        ),
        "standalone nested default",
    );
    assert_eq!(
        sa_nested_default.emit,
        EmitMode::Standalone { link: LinkMode::Full, lto: LtoMode::Thin }
    );

    // 6. Standalone EmitMode JSON codec and CLI shorthand parser.
    assert_eq!(must_ok(decode_emit_mode_json(r#""precompiled""#, a), "emit pre"), EmitMode::Precompiled);
    assert_eq!(
        encoded(a, with alloc = a {
            encode_emit_mode_json(EmitMode::Standalone { link: LinkMode::Full, lto: LtoMode::Thin })
        }).as_str(),
        r#"{"kind":"standalone","link":"full","lto":"thin"}"#
    );
    assert_eq!(
        encoded(a, with alloc = a {
            encode_emit_mode_json(EmitMode::Standalone { link: LinkMode::Full, lto: LtoMode::Full })
        }).as_str(),
        r#"{"kind":"standalone","link":"full","lto":"full"}"#
    );
    assert_eq!(
        must_ok(EmitMode::parse_cli_shorthand("standalone", Profile::Release), "cli rel"),
        EmitMode::Standalone { link: LinkMode::Full, lto: LtoMode::Thin }
    );
    assert_eq!(
        must_ok(EmitMode::parse_cli_shorthand("standalone", Profile::Dev), "cli dev"),
        EmitMode::Standalone { link: LinkMode::Incremental, lto: LtoMode::Thin }
    );
    assert_eq!(
        must_ok(EmitMode::parse_cli_shorthand("precompiled", Profile::Dev), "cli pre"),
        EmitMode::Precompiled
    );
    assert!(EmitMode::parse_cli_shorthand("lazy", Profile::Dev).is_err());

    // Standalone CLI argv carries canonical `--emit` + `--lto`.
    let sa_argv = sa_full_lto.to_cli_argv_in(a);
    let expected = ["blaze", "build", "--emit", "standalone:full", "--lto", "full", "--release"];
    assert!(sa_argv.iter().map(|s| s.as_str()).eq(expected), "expected {expected:?}, got {sa_argv:?}");

    // 7. Single-invocation batched CLI argv conversion.
    let argv = pre.to_cli_argv_in(a);
    let expected = [
        "blaze", "build", "-p", "blaze-api", "-p", "blaze-repl", "--emit", "precompiled",
        "--release", "--workers", "8",
    ];
    assert!(argv.iter().map(|s| s.as_str()).eq(expected), "expected {expected:?}, got {argv:?}");

    // 8. BuildSpec -> Request uses Target::Packages for multi-crate batches.
    let req = must_ok(pre.to_request_in(a), "build request");
    match &req {
        Request::Build { target, mode, .. } => {
            assert_eq!(
                target,
                &must_ok(Target::packages(["blaze-api", "blaze-repl"].into_iter(), a), "packages"),
            );
            assert_eq!(*mode, CompileMode::Jit { eager: true });
        }
        Request::Check { .. } | Request::Run { .. } | Request::Test { .. } | Request::Why { .. } => {
            panic!("expected Request::Build, got {req:?}")
        }
    }
    round_trip_request(&req);
}

#[test]
fn build_packages_obey_request_wire_invariants_without_reordering() {
    let a = heap();
    for json in [r#"{"packages":["z","a","z"]}"#, r#"{"packages":["z",""]}"#] {
        let err = must_err(decode_build_spec_json(json, a), "invalid build packages");
        assert_eq!(err.path(), Some("packages"));
        assert!(matches!(err.shape(), Some(Shape::Invalid { .. })));
    }
    let (path, shape, _) = expect_schema_err(
        r#"{"cmd":"check","target":{"kind":"packages","names":["z","a","z"]}}"#,
    );
    assert_eq!(path.as_str(), "target.names");
    assert!(matches!(shape, Shape::Invalid { .. }));

    let mut spec = must_ok(decode_build_spec_json(r#"{"packages":["z","a","m"]}"#, a), "unique names");
    let request = must_ok(spec.to_request_in(a), "build request");
    let json = round_trip_request(&request);
    assert!(json.as_str().contains(r#""names":["z","a","m"]"#));
    spec.packages.push(String::from_str_in("z", a));
    assert!(matches!(spec.validate(), Err(("packages", _))));
}

#[test]
fn build_spec_rejects_unknown_keys_and_illegal_combinations() {
    let a = heap();

    let err = must_err(decode_build_spec_json(r#"{"emit":[]}"#, a), "list is not a mode");
    assert_eq!(err.path(), Some("emit"));
    assert_eq!(err.shape(), Some(Shape::Expected { expected: Kind::Text, found: Kind::List }));

    // Unknown top-level field.
    let err = must_err(
        decode_build_spec_json(r#"{"emit":"jit","bogus":true}"#, a),
        "unknown key must be refused",
    );
    assert_eq!(err.shape(), Some(Shape::UnknownFields { count: 1 }));
    let msg = blaze_own::text::format(a, core::format_args!("{err}"));
    assert!(msg.as_str().contains(r#"unknown field "bogus""#), "{msg}");

    // Invalid emit variant string (e.g. "lazy").
    let err = must_err(
        decode_build_spec_json(r#"{"emit":"lazy"}"#, a),
        "invalid emit string must be refused",
    );
    assert_eq!(err.path(), Some("emit"));
    assert_eq!(err.shape(), Some(Shape::UnknownVariant));
    let msg = blaze_own::text::format(a, core::format_args!("{err}"));
    assert!(msg.as_str().contains(r#""jit""#), "{msg}");
    assert!(msg.as_str().contains(r#""precompiled""#), "{msg}");
    assert!(msg.as_str().contains(r#""bundle""#), "{msg}");
    assert!(msg.as_str().contains(r#""standalone""#), "{msg}");

    // Bogus link mode on standalone.
    let err = must_err(
        decode_build_spec_json(r#"{"emit":{"kind":"standalone","link":"turbo"}}"#, a),
        "invalid link mode must be refused",
    );
    assert_eq!(err.path(), Some("emit.link"));
    assert_eq!(err.shape(), Some(Shape::UnknownVariant));
    let msg = blaze_own::text::format(a, core::format_args!("{err}"));
    assert!(msg.as_str().contains(r#""full""#), "{msg}");
    assert!(msg.as_str().contains(r#""incremental""#), "{msg}");

    // Bogus lto mode on standalone (both internally and externally tagged forms) refused strictly.
    let err = must_err(
        decode_build_spec_json(r#"{"emit":{"kind":"standalone","lto":"ultra"}}"#, a),
        "invalid lto mode must be refused",
    );
    assert_eq!(err.path(), Some("emit.lto"));
    assert_eq!(err.shape(), Some(Shape::UnknownVariant));
    let msg = blaze_own::text::format(a, core::format_args!("{err}"));
    assert!(msg.as_str().contains(r#""thin""#), "{msg}");
    assert!(msg.as_str().contains(r#""full""#), "{msg}");

    let err = must_err(
        decode_build_spec_json(
            r#"{"emit":{"standalone":{"link":"full","lto":"fat"}}}"#,
            a,
        ),
        "invalid nested lto mode must be refused",
    );
    assert_eq!(err.path(), Some("emit.standalone.lto"));
    assert_eq!(err.shape(), Some(Shape::UnknownVariant));

    // `link` or `lto` on non-standalone emit mode is refused as unknown field.
    let err = must_err(
        decode_build_spec_json(r#"{"emit":{"kind":"jit","link":"full"}}"#, a),
        "link on jit must be refused",
    );
    assert_eq!(err.path(), Some("emit"));
    assert_eq!(err.shape(), Some(Shape::UnknownFields { count: 1 }));

    let err = must_err(
        decode_build_spec_json(r#"{"emit":{"kind":"jit","lto":"full"}}"#, a),
        "lto on jit must be refused",
    );
    assert_eq!(err.path(), Some("emit"));
    assert_eq!(err.shape(), Some(Shape::UnknownFields { count: 1 }));

    // `opt_all: true` on non-standalone emit mode is refused.
    let err = must_err(
        decode_build_spec_json(r#"{"emit":"precompiled","opt_all":true}"#, a),
        "opt_all on precompiled must be refused",
    );
    assert_eq!(err.path(), Some("opt_all"));
    assert!(matches!(err.shape(), Some(Shape::Invalid { .. })));

    // A second invalid option must not redirect the first diagnostic.
    let err = must_err(
        decode_build_spec_json(
            r#"{"packages":["a","b"],"bin":"app","opt_all":true}"#,
            a,
        ),
        "a bin cannot select multiple packages",
    );
    assert_eq!(err.path(), Some("bin"));
    assert!(blaze_own::text::format(a, core::format_args!("{err}")).as_str().contains("at most one package"));

    // Both `out` and `out_dir` refused.
    let err = must_err(
        decode_build_spec_json(r#"{"out":"./a","out_dir":"./dist"}"#, a),
        "both out and out_dir must be refused",
    );
    assert!(matches!(err.shape(), Some(Shape::Invalid { .. })));

    // `workers: 0` refused.
    let err = must_err(decode_build_spec_json(r#"{"workers":0}"#, a), "workers=0 must be refused");
    assert_eq!(err.path(), Some("workers"));
    assert!(matches!(err.shape(), Some(Shape::Invalid { .. })));

    // Invalid profile value refused.
    let err = must_err(
        decode_build_spec_json(r#"{"profile":"fast"}"#, a),
        "invalid profile must be refused",
    );
    assert_eq!(err.path(), Some("profile"));
    assert_eq!(err.shape(), Some(Shape::UnknownVariant));
}

#[test]
fn tab_decoders_bound_expansion_before_rejecting_unknown_fields() {
    let a = heap();
    with alloc = a {
        let mut tab = LinearGuard::new(cap::String::from_str("{cmd:check extra:[["), |s| s.drop_with(a));
        for _ in 0..1024 {
            tab.push('x');
        }
        tab.push_str("];");
        for _ in 0..65 {
            tab.push_str(" [1]");
        }
        tab.push_str("]}");
        for error in [
            must_err(decode_request_tab(tab.as_str(), a), "request"),
            must_err(decode_build_spec_tab(tab.as_str(), a), "build"),
            must_err(decode_check_spec_tab(tab.as_str(), a), "check"),
            must_err(decode_test_spec_tab(tab.as_str(), a), "test"),
        ] {
            match error {
                crate::ApiTabDecodeError::Syntax(e) => {
                    assert_eq!(e.what, blaze_tab::What::TooLarge { len: 65 * 1024, most: 64 * 1024 });
                }
                crate::ApiTabDecodeError::Schema(e) => panic!("expanded the entire table: {e}"),
            }
        }
    }
}

#[test]
fn package_selections_reject_empty_duplicate_and_separator_names() {
    let a = heap();
    for (json, path) in [
        (r#"{"packages":["a",""]}"#, "packages[1]"),
        (r#"{"packages":["--"]}"#, "packages[0]"),
        (r#"{"packages":["a","b","a"]}"#, "packages"),
    ] {
        for error in [
            must_err(decode_run_spec_json(json, a), "run"),
            must_err(decode_test_spec_json(json, a), "test"),
            must_err(decode_check_spec_json(json, a), "check"),
        ] {
            assert_eq!(error.path(), Some(path));
        }
    }
    for (json, path) in [
        (r#"{"cmd":"check","target":{"kind":"package","name":""}}"#, "target.name"),
        (r#"{"cmd":"run","target":{"kind":"bin","package":"--","name":"a"}}"#, "target.package"),
    ] {
        assert_eq!(must_err(decode_request_json(json, a), "invalid selector").path(), Some(path));
    }
}

#[test]
fn options_cannot_end_parsing_but_program_arguments_can_contain_separators() {
    let a = heap();
    let err = must_err(decode_build_spec_json(r#"{"out_dir":"--"}"#, a), "separator");
    assert_eq!(err.path(), Some("out_dir"));
    let err = must_err(decode_run_spec_json(r#"{"bin":"--"}"#, a), "separator");
    assert_eq!(err.path(), Some("bin"));
    let mut spec = BuildSpec::default_in(a);
    spec.pgo_profile = Some(String::from_str_in("a\0b", a));
    assert!(matches!(spec.validate(), Err(("pgo_profile", _))));
    let run = must_ok(decode_run_spec_json(r#"{"args":["","--"]}"#, a), "literal arguments");
    assert_eq!(run.args.len(), 2);
}

#[test]
fn target_cannot_be_the_passthrough_separator() {
    let a = heap();
    let input = r#"{"targets":["--"]}"#;
    let build = must_err(decode_build_spec_json(input, a), "separator in build targets");
    assert_eq!(build.path(), Some("targets[0]"));
    let check = must_err(decode_check_spec_json(input, a), "separator in check targets");
    assert_eq!(check.path(), Some("targets[0]"));
}

#[test]
fn typed_target_count_survives_cli_expansion() {
    let a = heap();
    let packed = r#"{"targets":["x86_64-unknown-linux-gnu,aarch64-unknown-linux-gnu"]}"#;
    let err = must_err(decode_build_spec_json(packed, a), "two targets in one element");
    assert_eq!(err.path(), Some("targets[0]"));
    let err = must_err(decode_check_spec_json(r#"{"targets":["native","  "]}"#, a), "empty target");
    assert_eq!(err.path(), Some("targets[1]"));

    let mut spec = must_ok(
        decode_build_spec_json(
            r#"{"targets":["native"],"emit":"bundle","out":"app"}"#, a,
        ),
        "one target",
    );
    spec.targets[0] = String::from_str_in("native,aarch64-unknown-linux-gnu", a);
    assert!(matches!(spec.validate(), Err(("targets", _))));
    let tab = encoded(a, with alloc = a { encode_build_spec_tab(&spec) });
    match must_err(decode_build_spec_tab(tab.as_str(), a), "packed targets in TAB") {
        crate::ApiTabDecodeError::Schema(e) => assert_eq!(e.path.as_str(), "targets[0]"),
        crate::ApiTabDecodeError::Syntax(e) => panic!("unexpected TAB syntax error: {e}"),
    }
}

#[test]
fn plain_spec_diagnostics_match_rpc_before_passthrough() {
    let a = heap();
    let json = r#"{"debug":{"stats":true,"plain":true}}"#;
    let run = r#"{"debug":{"stats":true,"plain":true},"args":["--help"]}"#;
    let test = r#"{"debug":{"stats":true,"plain":true},"filter":"suite"}"#;
    for argv in [
        must_ok(decode_build_spec_json(json, a), "build").to_cli_argv_in(a),
        must_ok(decode_check_spec_json(json, a), "check").to_cli_argv_in(a),
        must_ok(decode_run_spec_json(run, a), "run").to_cli_argv_in(a),
        must_ok(decode_test_spec_json(test, a), "test").to_cli_argv_in(a),
    ] {
        let end = argv.iter().position(|s| s.as_str() == "--").unwrap_or(argv.len());
        let expected = ["--stats", "--color", "never", "--view", "agent"];
        assert!(end >= expected.len());
        let flags = &argv.as_slice()[end - expected.len()..end];
        assert!(flags.iter().map(|s| s.as_str()).eq(expected));
    }
}

#[test]
fn test_filter_cannot_change_harness_behavior() {
    let a = heap();
    for json in [r#"{"filter":"--list"}"#, r#"{"filter":"--skip=slow"}"#, r#"{"filter":"-x"}"#] {
        let err = must_err(decode_test_spec_json(json, a), "harness option used as a filter");
        assert_eq!(err.path(), Some("filter"));
        assert!(matches!(err.shape(), Some(Shape::Invalid { .. })));
    }
    let (path, shape, _) = expect_schema_err(
        r#"{"cmd":"test","target":{"kind":"test","filter":"--list"}}"#,
    );
    assert_eq!(path.as_str(), "target.filter");
    assert!(matches!(shape, Shape::Invalid { .. }));

    let mut spec = must_ok(decode_test_spec_json(r#"{"filter":"suite::a-b"}"#, a), "literal filter");
    let argv = spec.to_cli_argv_in(a);
    assert_eq!(argv[2].as_str(), "--");
    assert_eq!(argv[3].as_str(), "suite::a-b");
    spec.filter = Some(String::from_str_in("--ignored", a));
    let tab = encoded(a, with alloc = a { encode_test_spec_tab(&spec) });
    let err = must_err(decode_test_spec_tab(tab.as_str(), a), "TAB harness option");
    match err {
        crate::ApiTabDecodeError::Schema(e) => assert_eq!(e.path.as_str(), "filter"),
        crate::ApiTabDecodeError::Syntax(e) => panic!("unexpected TAB syntax error: {e}"),
    }
}

#[test]
fn test_check_and_run_specs_round_trip_and_validate() {
    let a = heap();

    let test_spec: TestSpec<_> = must_ok(
        decode_test_spec_json(
            r#"{"packages":["blaze-api","blaze-repl"],"filter":"dst","workers":4,"fail_fast":true}"#,
            a,
        ),
        "test spec",
    );
    assert_eq!(test_spec.filter.as_ref().map(|s| s.as_str()), Some("dst"));
    assert_eq!(test_spec.workers, Some(4));
    assert_eq!(test_spec.fail_fast, Some(true));
    let json = encoded(a, with alloc = a { encode_test_spec_json(&test_spec) });
    assert_eq!(must_ok(decode_test_spec_json(json.as_str(), a), "rt test json"), test_spec);
    let tab = encoded(a, with alloc = a { encode_test_spec_tab(&test_spec) });
    assert_eq!(must_ok(decode_test_spec_tab(tab.as_str(), a), "rt test tab"), test_spec);

    let check_spec: CheckSpec<_> = must_ok(
        decode_check_spec_json(
            r#"{"packages":["blaze-api"],"verify":true,"allow_unsafe":false}"#,
            a,
        ),
        "check spec",
    );
    let check_json = encoded(a, with alloc = a { encode_check_spec_json(&check_spec) });
    assert_eq!(must_ok(decode_check_spec_json(check_json.as_str(), a), "rt check"), check_spec);

    let run_spec: RunSpec<_> = must_ok(
        decode_run_spec_json(
            r#"{"packages":["demo"],"bin":"app","args":["--port","8080"]}"#,
            a,
        ),
        "run spec",
    );
    let run_json = encoded(a, with alloc = a { encode_run_spec_json(&run_spec) });
    assert_eq!(must_ok(decode_run_spec_json(run_json.as_str(), a), "rt run"), run_spec);

    // Unknown field on TestSpec refused.
    let err = must_err(
        decode_test_spec_json(r#"{"filter":"dst","emit":"jit"}"#, a),
        "emit on TestSpec must be refused",
    );
    assert_eq!(err.shape(), Some(Shape::UnknownFields { count: 1 }));

    // Invalid Target::Packages lists refused (empty, empty element, duplicate).
    assert!(
        decode_request_json(r#"{"cmd":"check","target":{"kind":"packages","names":[]}}"#, a)
            .is_err()
    );
    assert!(
        decode_request_json(r#"{"cmd":"check","target":{"kind":"packages","names":[""]}}"#, a)
            .is_err()
    );
    assert!(
        decode_request_json(
            r#"{"cmd":"check","target":{"kind":"packages","names":["a","a"]}}"#,
            a
        )
        .is_err()
    );
}

#[test]
fn check_spec_certify_and_cfg_matrix_defaults_codecs_and_argv() {
    let a = heap();

    // Default CheckSpec has certify == false and matrix == CfgMatrixMode::Default (0 ms overhead).
    let def = CheckSpec::default_in(a);
    assert!(!def.certify);
    assert_eq!(def.matrix, CfgMatrixMode::Default);
    let def_argv = def.to_cli_argv_in(a);
    assert!(!def_argv.iter().any(|s| s.as_str() == "--certify"));
    assert!(!def_argv.iter().any(|s| s.as_str() == "--all-cfgs"));

    // Empty JSON decodes to the same zero-overhead defaults.
    let from_empty = must_ok(decode_check_spec_json("{}", a), "empty check spec");
    assert!(!from_empty.certify);
    assert_eq!(from_empty.matrix, CfgMatrixMode::Default);
    assert_eq!(from_empty, def);

    // Explicit opt-in: certify + all_cfgs round-trips via strict JSON & TAB and emits CLI flags.
    let opt_in = must_ok(
        decode_check_spec_json(
            r#"{"packages":["blaze-cert"],"certify":true,"matrix":"all_cfgs"}"#,
            a,
        ),
        "opt-in check spec",
    );
    assert!(opt_in.certify);
    assert_eq!(opt_in.matrix, CfgMatrixMode::AllCfgs);

    let json = encoded(a, with alloc = a { encode_check_spec_json(&opt_in) });
    assert!(json.as_str().contains(r#""certify":true"#));
    assert!(json.as_str().contains(r#""matrix":"all_cfgs""#));
    assert_eq!(must_ok(decode_check_spec_json(json.as_str(), a), "rt json"), opt_in);

    let tab = encoded(a, with alloc = a { encode_check_spec_tab(&opt_in) });
    assert_eq!(must_ok(decode_check_spec_tab(tab.as_str(), a), "rt tab"), opt_in);

    let argv = opt_in.to_cli_argv_in(a);
    assert!(argv.iter().any(|s| s.as_str() == "--certify"));
    assert!(argv.iter().any(|s| s.as_str() == "--all-cfgs"));

    // Invalid matrix variant is strictly refused.
    assert!(decode_check_spec_json(r#"{"matrix":"everything"}"#, a).is_err());
    // Unknown field on CheckSpec is strictly refused.
    let err = must_err(
        decode_check_spec_json(r#"{"certify":true,"unknown_flag":1}"#, a),
        "unknown field must be refused",
    );
    assert_eq!(err.shape(), Some(Shape::UnknownFields { count: 1 }));
}
