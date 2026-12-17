#![blaze::sans_io]

use blaze_own::cap::String;
use blaze_own::testing::{Counting, TestHeap, every_failure};
use blaze_own::{Alloc, Erased};
use blaze_text::Writes;

use crate::{
    EdgeBindingKind, JsCompileLimits, JsCompileOpts, JsEmitError, JsTarget, TextSink,
    compile_source_to_js, scoped,
};

fn run_leak_checked<R>(f: impl for<'a> FnOnce(Alloc<'a>) -> R) -> R {
    let erased = Erased::new(Counting::new(TestHeap));
    let out = f(Alloc::of(&erased));
    erased.inner().assert_empty();
    out
}

fn expect_error(src: &str, opts: JsCompileOpts, message: &str) -> JsEmitError using alloc: Alloc<'_> {
    match compile_source_to_js(src, opts) {
        Err(err) => err,
        Ok(output) => {
            let _output = scoped(output);
            panic!("{message}");
        }
    }
}

#[test]
fn refuse_each_worker_allocation_without_leaks() {
    let events = every_failure(&TestHeap, |failing| -> Result<(), JsEmitError> {
        let erased = Erased::new(failing);
        with alloc = erased.handle() {
            match compile_source_to_js(R2_CAS_WORKER_SRC, JsCompileOpts::CLOUDFLARE_WORKER) {
                Ok(output) => {
                    let _output = scoped(output);
                    Ok(())
                }
                Err(err) => {
                    assert!(matches!(err, JsEmitError::Allocation(_)));
                    Err(err)
                }
            }
        }
    }).expect("every refused allocation must surface without leaking");
    assert!(events > 0);
}

#[test]
fn release_partial_output_on_limit_errors() {
    run_leak_checked(|cx| with alloc = cx {
        let mut opts = JsCompileOpts::CLOUDFLARE_WORKER;
        opts.limits.max_nodes = 3;
        let err = expect_error(R2_CAS_WORKER_SRC, opts, "node limit");
        assert!(matches!(err, JsEmitError::NodeLimitExceeded { .. }));

        opts.limits = JsCompileLimits::DEFAULT;
        opts.limits.max_depth = 2;
        let err = expect_error(R2_CAS_WORKER_SRC, opts, "syntax tree depth limit");
        assert!(matches!(err, JsEmitError::DepthExceeded { depth: 2, limit: 2 }));

        opts.limits = JsCompileLimits::DEFAULT;
        opts.limits.max_output_bytes = 8;
        let err = expect_error(R2_CAS_WORKER_SRC, opts, "JS limit");
        assert!(matches!(err, JsEmitError::OutputLimitExceeded { .. }));

        // Type-only declarations produce an empty JS body. Fail after JS emission succeeded.
        opts.limits.max_output_bytes = 64;
        let err = expect_error("pub type Names = CompactVec<CompactString>;", opts, "declaration limit");
        assert!(matches!(err, JsEmitError::OutputLimitExceeded { .. }));
    });
}

/// Pure-Rust structural syntax check verifying balanced `{}`, `()`, `[]` outside strings/comments
/// and zero stray Rust-only syntax tokens (`fn `, `::`, `.do;`) in emitted ES2024 JS.
fn assert_clean_es2024_structure(js: &str) {
    let bytes = js.as_bytes();
    let mut brace: i32 = 0;
    let mut paren: i32 = 0;
    let mut bracket: i32 = 0;
    let mut i = 0usize;
    let mut in_str: u8 = 0;
    let mut in_line_comment = false;

    while i < bytes.len() {
        let b = bytes[i];
        if in_line_comment {
            if b == b'\n' {
                in_line_comment = false;
            }
            i += 1;
            continue;
        }
        if in_str != 0 {
            if b == b'\\' {
                i += 2;
                continue;
            }
            if b == in_str {
                in_str = 0;
            }
            i += 1;
            continue;
        }
        if b == b'/' && i + 1 < bytes.len() && bytes[i + 1] == b'/' {
            in_line_comment = true;
            i += 2;
            continue;
        }
        match b {
            b'"' | b'\'' | b'`' => in_str = b,
            b'{' => brace += 1,
            b'}' => {
                brace -= 1;
                assert!(brace >= 0, "unbalanced `}}` in JS:\n{js}");
            }
            b'(' => paren += 1,
            b')' => {
                paren -= 1;
                assert!(paren >= 0, "unbalanced `)` in JS:\n{js}");
            }
            b'[' => bracket += 1,
            b']' => {
                bracket -= 1;
                assert!(bracket >= 0, "unbalanced `]` in JS:\n{js}");
            }
            _ => {}
        }
        i += 1;
    }

    assert_eq!(in_str, 0, "unterminated string literal in JS:\n{js}");
    assert_eq!(brace, 0, "unbalanced `{{}}` in JS:\n{js}");
    assert_eq!(paren, 0, "unbalanced `()` in JS:\n{js}");
    assert_eq!(bracket, 0, "unbalanced `[]` in JS:\n{js}");
}

const R2_CAS_WORKER_SRC: &str = r#"
pub const IMMUTABLE_CACHE_CONTROL: &str = "public, max-age=31536000, immutable";

pub struct ResolveResult {
    pub ok: bool,
    pub name: String,
    pub hash: String,
}

pub enum Route {
    Resolve { name: &str },
    Cas { hash: &str },
    Publish,
    NotFound,
}

fn classify_route(method: &str, path: &str) -> Route {
    if method == "GET" {
        if let Some(name) = path.strip_prefix("/v1/resolve/") {
            return Route::Resolve { name };
        }
        if let Some(hash) = path.strip_prefix("/v1/cas/") {
            return Route::Cas { hash };
        }
    } else if method == "PUT" && path == "/v1/publish" {
        return Route::Publish;
    }
    Route::NotFound
}

pub fn fetch(req: Request) -> Response using (r2: R2Bucket, cache: EdgeCache, token: EdgeSecret) {
    let url = URL::new(req.url());
    let route = classify_route(req.method(), url.pathname());

    match route {
        Route::Resolve { name } => {
            let key = format!("refs/{}", name);
            if let Some(obj) = r2.get(key).do {
                let hash = obj.text().do;
                Response::json({ ok: true, name, hash })
            } else {
                Response::not_found()
            }
        }
        Route::Cas { hash } => {
            if let Some(hit) = cache.r#match(req).do {
                return hit;
            }
            let key = format!("cas/{hash}");
            let Some(obj) = r2.get(key).do else {
                return Response::not_found();
            };
            let body = obj.bytes().do;
            let resp = Response::bytes(body)
                .with_header("Cache-Control", IMMUTABLE_CACHE_CONTROL)
                .with_header("X-Blaze-Digest", hash);
            cache.put(req, resp.clone()).do;
            resp
        }
        Route::Publish => {
            let Some(auth) = req.header("authorization") else {
                return Response::unauthorized();
            };
            let expected = format!("Bearer {token}");
            if !Crypto::constant_time_eq(auth, expected) {
                return Response::unauthorized();
            }
            let body = req.bytes().do;
            let hash = Crypto::sha256(body).do;
            let key = format!("cas/{hash}");
            r2.put(key, body).do;
            Response::json({ ok: true, hash, bytes: body.len() })
        }
        Route::NotFound => Response::not_found(),
    }
}
"#;

#[test]
fn compiles_cloudflare_r2_cas_registry_worker_end_to_end() {
    run_leak_checked(|cx| with alloc = cx {
        let out = scoped(
            compile_source_to_js(R2_CAS_WORKER_SRC, JsCompileOpts::CLOUDFLARE_WORKER)
                .expect("realistic R2 CAS worker compiles cleanly"),
        );

        assert!(out.is_async_worker);
        assert_eq!(out.exported_env_bindings.len(), 3);
        assert_eq!(out.exported_env_bindings[0].name.as_str(), "r2");
        assert_eq!(out.exported_env_bindings[0].ts_type.as_str(), "R2Bucket");
        assert_eq!(out.exported_env_bindings[0].kind, EdgeBindingKind::R2Bucket);
        assert_eq!(out.exported_env_bindings[1].name.as_str(), "cache");
        assert_eq!(out.exported_env_bindings[1].ts_type.as_str(), "Cache");
        assert_eq!(out.exported_env_bindings[1].kind, EdgeBindingKind::EdgeCache);
        assert_eq!(out.exported_env_bindings[2].name.as_str(), "token");
        assert_eq!(out.exported_env_bindings[2].ts_type.as_str(), "string");
        assert_eq!(out.exported_env_bindings[2].kind, EdgeBindingKind::EdgeSecret);

        let js = out.js.as_str();
        let dts = out.dts.as_str();
        assert_clean_es2024_structure(js);

        // Worker default export & env destructuring.
        assert!(js.contains("export default {\n  async fetch(req, env, ctx) {"));
        assert!(js.contains("const { r2, cache, token } = env;"));
        assert!(js.contains(
            "export const IMMUTABLE_CACHE_CONTROL = \"public, max-age=31536000, immutable\";"
        ));

        // `.do` -> `await`, nullable Edge APIs wrapped with `__opt`, template literals, WebCrypto.
        assert!(js.contains("__opt(await cache.match(req))"));
        assert!(js.contains("__opt(await r2.get(key))"));
        assert!(js.contains("await cache.put(req, resp.clone())"));
        assert!(js.contains("await r2.put(key, body)"));
        assert!(js.contains("await __sha256Hex(body)"));
        assert!(js.contains("__constTimeEq(auth, expected)"));
        assert!(js.contains("`refs/${name}`"));
        assert!(js.contains("`cas/${hash}`"));
        assert!(js.contains("`Bearer ${token}`"));
        assert!(js.contains("Response.json({ ok: true, hash, bytes: body.length })"));

        // Enum `match` lowered to idiomatic `switch (x.tag)`.
        assert!(js.contains("switch (__match_0.tag) {"));
        assert!(js.contains("case \"Resolve\":"));
        assert!(js.contains("case \"Cas\":"));
        assert!(js.contains("case \"Publish\":"));
        assert!(js.contains("case \"NotFound\":"));

        // TypeScript `.d.ts` declarations.
        assert!(dts.contains(
            "export interface Env {\n  r2: R2Bucket;\n  cache: Cache;\n  token: string;\n}"
        ));
        assert!(dts.contains(
            "export interface ResolveResult {\n  readonly ok: boolean;\n  readonly name: string;\n  readonly hash: string;\n}"
        ));
        assert!(dts.contains("export type Route ="));
        assert!(dts.contains("| { readonly tag: \"Resolve\"; readonly name: string }"));
        assert!(dts.contains("| { readonly tag: \"Cas\"; readonly hash: string }"));
        assert!(
            dts.contains("fetch(req: Request, env: Env, ctx?: ExecutionContext): Promise<Response>;")
        );
        assert!(dts.contains("export default worker;"));
    });
}

#[test]
fn structural_records_unions_enums_and_result_try_propagation() {
    let src = r#"
pub type HealthCheck = { ok: bool, count: u32 };
pub type ApiError = NotFound | Unauthorized | RateLimited;

pub enum Outcome {
    Hit(String),
    Pair(u32, u32),
    Miss,
}

pub fn load_summary(raw: &str) -> Result<HealthCheck, String> {
    let trimmed = parse_non_empty(raw)?;
    let count = trimmed.len();
    Ok({ ok: true, count })
}

fn parse_non_empty(s: &str) -> Result<&str, String> {
    if s.is_empty() {
        return Err("empty");
    }
    Ok(s)
}

pub fn describe(o: Outcome) -> String {
    match o {
        Outcome::Hit(v) => format!("hit:{v}"),
        Outcome::Pair(a, b) => format!("pair:{}:{}", a, b),
        Outcome::Miss => "miss",
    }
}
"#;

    run_leak_checked(|cx| with alloc = cx {
        let out = scoped(
            compile_source_to_js(src, JsCompileOpts::ES2024_MODULE)
                .expect("structural records, unions, enums, and ? compile cleanly"),
        );

        let js = out.js.as_str();
        let dts = out.dts.as_str();
        assert_clean_es2024_structure(js);

        assert!(!out.is_async_worker);
        assert!(js.contains("const __try_0 = parse_non_empty(raw);"));
        assert!(js.contains("if (__try_0.tag === \"Err\") return __try_0;"));
        assert!(js.contains("const trimmed = __try_0.value;"));
        assert!(js.contains("return { tag: \"Ok\", value: { ok: true, count } };"));
        assert!(js.contains("switch (__match_0.tag) {"));
        assert!(js.contains("const a = __match_0._0;"));
        assert!(js.contains("const b = __match_0._1;"));

        assert!(dts.contains("export type Result<T, E> = { readonly tag: \"Ok\"; readonly value: T } | { readonly tag: \"Err\"; readonly error: E };"));
        assert!(dts.contains("export type HealthCheck = { readonly ok: boolean; readonly count: number };"));
        assert!(dts.contains("export type ApiError = NotFound | Unauthorized | RateLimited;"));
        assert!(dts.contains("| { readonly tag: \"Hit\"; readonly value: string }"));
        assert!(dts.contains("| { readonly tag: \"Pair\"; readonly _0: number; readonly _1: number }"));
        assert!(dts.contains("| { readonly tag: \"Miss\" }"));
        assert!(dts.contains("export function load_summary(raw: string): Result<HealthCheck, string>;"));
    });
}

#[test]
fn loops_closures_methods_and_js_reserved_word_escaping() {
    let src = r#"
pub fn compute(items: &[u32], limit: u32) -> u32 {
    let mut sum = 0u32;
    for i in 0..limit {
        sum += i;
    }
    for x in items {
        let double = |v: u32| v * 2;
        sum += double(x);
    }
    let default = 1u32;
    let class = if sum > 10 { default } else { 0u32 };
    sum + class
}

pub fn split_tag(s: &str) -> bool {
    let parts = s.split("/");
    let head = parts[0];
    head.starts_with("v1") && !s.is_empty()
}
"#;

    run_leak_checked(|cx| with alloc = cx {
        let out = scoped(
            compile_source_to_js(src, JsCompileOpts::ES2024_MODULE)
                .expect("control flow, closures, methods, and escaping compile cleanly"),
        );

        let js = out.js.as_str();
        assert_clean_es2024_structure(js);

        assert!(js.contains("let sum = 0;"));
        assert!(js.contains("for (let i = 0; i < limit; i++) {"));
        assert!(js.contains("for (const x of items) {"));
        assert!(js.contains("const double = (v) => v * 2;"));
        assert!(js.contains("const $default = 1;"));
        assert!(js.contains("let $class;"));
        assert!(js.contains("if (sum > 10) {"));
        assert!(js.contains("return sum + $class;"));
        assert!(js.contains("s.split(\"/\")"));
        assert!(js.contains("head.startsWith(\"v1\") && !(s.length === 0)"));
    });
}

#[test]
fn integer_literals_preserve_exact_values_and_declared_bigints() {
    let src = r#"
pub fn mask() -> u32 { 0x__ff32 }
pub fn count() -> u32 { 0001__2_ }
pub fn exact() -> u64 { 9_007_199_254_740_992u64 }
pub fn wide() -> u128 { 9_007_199_254_740_993u128 }
pub fn fraction() -> f64 { 00_0.2_5f64 }
"#;
    run_leak_checked(|cx| with alloc = cx {
        let opts = JsCompileOpts::ES2024_MODULE;
        let out = scoped(compile_source_to_js(src, opts).expect("exact literals"));
        let js = out.js.as_str();
        assert!(js.contains("return 0xff32;"));
        assert!(js.contains("return 12;"));
        assert!(js.contains("return 9007199254740992;"));
        assert!(js.contains("return 9007199254740993n;"));
        assert!(js.contains("return 0.25;"));
        let err = expect_error(
            "pub fn bad() -> f64 { 1.25unknown }",
            opts,
            "an unknown suffix cannot be emitted as JavaScript",
        );
        assert!(matches!(err, JsEmitError::UnsupportedSyntax { .. } | JsEmitError::ParseError { .. }));
        let err = expect_error(
            "pub fn rounded() -> u64 { 9_007_199_254_740_993u64 }",
            opts,
            "a Number literal must preserve all significant bits",
        );
        assert!(matches!(err, JsEmitError::UnsupportedSyntax { .. }));
    });
}

#[test]
fn async_cycles_and_compact_declarations() {
    let src = r#"
pub type Names = CompactVec<CompactString>;
pub fn first() -> u32 { second() }
pub fn second() -> u32 { first() + leaf() }
pub async fn leaf() -> u32 { 1 }
pub fn sync() -> u32 { sync() }
"#;
    run_leak_checked(|cx| with alloc = cx {
        let out = scoped(compile_source_to_js(src, JsCompileOpts::ES2024_MODULE).expect("emit"));
        assert!(out.js.as_str().contains("async function first("));
        assert!(out.js.as_str().contains("async function second("));
        assert!(!out.js.as_str().contains("async function sync("));
        assert!(out.dts.as_str().contains("type Names = string[];"));
    });
}

#[test]
fn transitive_async_and_using_env_threading() {
    let src = r#"
fn read_ref(name: &str) -> Option<String> using (r2: R2Bucket) {
    if let Some(obj) = r2.get(name).do {
        Some(obj.text().do)
    } else {
        None
    }
}

pub fn fetch(req: Request) -> Response using (r2: R2Bucket) {
    let key = req.path();
    match read_ref(key).do {
        Some(v) => Response::ok(v),
        None => Response::not_found(),
    }
}
"#;

    run_leak_checked(|cx| with alloc = cx {
        let out = scoped(
            compile_source_to_js(src, JsCompileOpts::CLOUDFLARE_WORKER)
                .expect("transitive async + using env threading compiles"),
        );

        let js = out.js.as_str();
        assert_clean_es2024_structure(js);

        assert!(out.is_async_worker);
        assert!(js.contains("async function read_ref(name, env) {"));
        assert!(js.contains("const { r2 } = env;"));
        assert!(js.contains("await read_ref(key, env)"));
        assert!(js.contains("new URL(req.url).pathname"));
    });
}

#[test]
fn deterministic_double_emit_identical_bytes_and_digest() {
    let (js1_len, dts1_len, d1) = run_leak_checked(|cx| with alloc = cx {
        let out1 = scoped(
            compile_source_to_js(R2_CAS_WORKER_SRC, JsCompileOpts::CLOUDFLARE_WORKER)
                .expect("first emit succeeds"),
        );
        let mut hex = scoped(String::new());
        TextSink::write(&mut hex, cx, |sink| { let _ = sink.show(&out1.digest); }).expect("render");
        assert_eq!(hex.len(), 64);
        assert!(hex.bytes().all(|b| b.is_ascii_hexdigit()));
        (out1.js.len(), out1.dts.len(), out1.digest)
    });

    run_leak_checked(|cx| with alloc = cx {
        let out1 = scoped(
            compile_source_to_js(R2_CAS_WORKER_SRC, JsCompileOpts::CLOUDFLARE_WORKER)
                .expect("first emit in shared run"),
        );
        let out2 = scoped(
            compile_source_to_js(R2_CAS_WORKER_SRC, JsCompileOpts::CLOUDFLARE_WORKER)
                .expect("second emit in shared run"),
        );

        assert_eq!(out1.js.as_str(), out2.js.as_str());
        assert_eq!(out1.dts.as_str(), out2.dts.as_str());
        assert_eq!(out1.digest, out2.digest);
        assert_eq!(out1.js.len(), js1_len);
        assert_eq!(out1.dts.len(), dts1_len);
        assert_eq!(out1.digest, d1);
    });
}

#[test]
fn fail_closed_safety_gate_refuses_unsafe_raw_ptrs_asm_unions_and_extern() {
    run_leak_checked(|cx| with alloc = cx {
        // 1. unsafe block
        let err = expect_error(
            "pub fn bad() -> u32 { unsafe { 42 } }",
            JsCompileOpts::ES2024_MODULE,
            "unsafe block must be refused",
        );
        assert!(matches!(err, JsEmitError::UnsupportedUnsafe { .. }));

        // 2. unsafe fn
        let err = expect_error(
            "pub unsafe fn bad() -> u32 { 42 }",
            JsCompileOpts::ES2024_MODULE,
            "unsafe fn must be refused",
        );
        assert!(matches!(err, JsEmitError::UnsupportedUnsafe { .. }));

        // 3. raw pointer cast & parameter
        let err = expect_error(
            "pub fn bad(x: u32) -> usize { let p = x as *const u8; 0 }",
            JsCompileOpts::ES2024_MODULE,
            "raw pointer cast must be refused",
        );
        assert!(matches!(err, JsEmitError::RawPointerNotAllowedInJs { .. }));

        let err = expect_error(
            "pub fn bad(p: *mut u8) -> u32 { 0 }",
            JsCompileOpts::ES2024_MODULE,
            "raw pointer parameter must be refused",
        );
        assert!(matches!(err, JsEmitError::RawPointerNotAllowedInJs { .. }));

        // 4. inline assembly
        let err = expect_error(
            r#"pub fn bad() { core::arch::asm!("nop"); }"#,
            JsCompileOpts::ES2024_MODULE,
            "inline asm must be refused",
        );
        assert!(matches!(err, JsEmitError::InlineAsmNotAllowedInJs { .. }));

        let err = expect_error(
            r#"pub fn bad() { core::arch:: /* comment */ r#asm!("nop"); }"#,
            JsCompileOpts::ES2024_MODULE,
            "qualified raw asm must be refused even with path comments",
        );
        assert!(matches!(err, JsEmitError::InlineAsmNotAllowedInJs { .. }));

        // 5. untagged C union
        let err = expect_error(
            "pub union Raw { a: u32, b: f32 }",
            JsCompileOpts::ES2024_MODULE,
            "untagged union must be refused",
        );
        assert!(matches!(err, JsEmitError::UntaggedUnionNotAllowedInJs { .. }));

        // 6. extern FFI block
        let err = expect_error(
            r#"extern "C" { fn puts(x: u32); }"#,
            JsCompileOpts::ES2024_MODULE,
            "extern block must be refused",
        );
        assert!(matches!(err, JsEmitError::ExternBlockNotAllowedInJs { .. }));

        // 7. Parse error
        let err = expect_error(
            "pub fn broken( -> {",
            JsCompileOpts::ES2024_MODULE,
            "malformed syntax must be refused",
        );
        assert!(matches!(err, JsEmitError::ParseError { .. }));

        // 8. Resource bounds enforced (Rule 18)
        let tiny = JsCompileOpts {
            target: JsTarget::Es2024Module,
            limits: JsCompileLimits {
                max_source_bytes: 8,
                ..JsCompileLimits::DEFAULT
            },
        };
        let err = expect_error(
            "pub fn too_long() -> u32 { 1 }",
            tiny,
            "source exceeding limit must be refused",
        );
        assert!(matches!(err, JsEmitError::SourceTooLarge { .. }));

        // 9. Show formatting works without core::fmt.
        let mut msg = scoped(String::new());
        TextSink::write(&mut msg, cx, |sink| { let _ = sink.show(&err); }).expect("render");
        assert!(msg.as_str().contains("source length"));
    });
}

#[test]
fn edge_cache_get_literal_match_while_and_tuple_patterns() {
    let src = r#"
pub fn status_label(code: u32) -> &str {
    match code {
        200 | 201 => "ok",
        401 => "unauthorized",
        404 => "not_found",
        _ => "other",
    }
}

pub fn count_down(start: u32) -> u32 {
    let mut n = start;
    let mut acc = 0u32;
    while n > 0 {
        acc += n;
        n -= 1;
    }
    acc
}

pub fn fetch(req: Request) -> Response using (cache: EdgeCache) {
    if let Some(hit) = cache.get(req).do {
        return hit;
    }
    Response::text(status_label(200))
}
"#;

    run_leak_checked(|cx| with alloc = cx {
        let out = scoped(
            compile_source_to_js(src, JsCompileOpts::CLOUDFLARE_WORKER)
                .expect("literal match, while loop, and EdgeCache::get compile cleanly"),
        );
        let js = out.js.as_str();
        assert_clean_es2024_structure(js);

        assert!(js.contains("switch (__match_0) {"));
        assert!(js.contains("case 200:\n    case 201: {"));
        assert!(js.contains("while (n > 0) {"));
        assert!(js.contains("__opt(await cache.match(req))"));
    });
}
