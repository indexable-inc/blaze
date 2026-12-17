//! Direct in-process native proc-macro host tests (`BlazePmHostCallbacks`, `Server`, `Sandbox`,
//! `Runtime`, `ProcMacros`, and record invalidation).

use std::{
    ffi::c_void,
    path::{Path, PathBuf},
    sync::{
        Arc,
        atomic::{AtomicU64, Ordering},
    },
};

use blaze_expand::{CallPath, Edition, ProcCall, ProcKind, ProcLimit, Produced, Reads, lex};
use blaze_own::Alloc;

use crate::TestValue;
use crate::{
    host::{BlazePmHostCallbacks, CallError, Limits, Runtime, RuntimeError, Settings},
    module::{COMPILED_DIR, Exported, ModuleError, ModuleRecord, NATIVE_MODULE_FILE, sha256_hex},
    package_env::PackageEnv,
    record::{DirStore, RecordError, base_key, table},
    sandbox::{Files, PACKAGE, Package, Sandbox},
};

const EDITION: Edition = Edition::E2021;
const CALL_FILE_SHOWN: &str = "crates/a/src/lib.rs";

fn hook<'r>(runtime: &'r Runtime, records: &'r DirStore, limits: Limits, comptime_patch: crate::hook::ComptimePatch) -> crate::hook::ProcMacros<'r> {
    crate::hook::ProcMacros::new(crate::hook::ProcMacrosOpts { runtime, store: records, limits, comptime_patch })
}

fn keep(store: &DirStore, base: blaze_ids::ContentId, package: &Package, produced: &Produced<'_>) -> Result<(), RecordError> {
    let results = table::open(store, table::crate_name(package), blaze_own::testing::heap().shared())?;
    let verdicts = table::Verdicts::of(&results);
    results.insert(store, base, produced)?;
    let _ = results.keep(store, &[&verdicts])?;
    Ok(())
}

fn find<'a>(store: &DirStore, base: &blaze_ids::ContentId, package: &Package, edition: Edition, alloc: Alloc<'a>) -> Result<Option<Produced<'a>>, RecordError> {
    let results = table::open(store, table::crate_name(package), blaze_own::testing::heap().shared())?;
    let verdicts = table::Verdicts::of(&results);
    results.find(store, base, package, &verdicts, Some(CALL_FILE_SHOWN), edition, alloc)
}

fn records_at(store: &Path) -> DirStore {
    let (io, root) = crate::record::native_world(store).required("test native world");
    DirStore::expansions(io.spawner(), io.boot().ok(), &root)
}

fn folder(name: &str) -> PathBuf {
    static NEXT: AtomicU64 = AtomicU64::new(0);
    let n = NEXT.fetch_add(1, Ordering::Relaxed);
    let path = std::env::temp_dir().join(format!("blaze-proc-macro-{name}-{}-{n}", std::process::id()));
    let _ = std::fs::remove_dir_all(&path);
    std::fs::create_dir_all(&path).required("a temporary folder");
    path
}

fn package(root: &Path, env: &[(&str, &str)]) -> Arc<Package> {
    let vars = env.iter().map(|(k, v)| ((*k).to_owned(), (*v).to_owned())).collect();
    Arc::new(Package::new(Files::Folder(root.to_owned()), PackageEnv::set_only(vars).required("env")).required("package"))
}

fn demo_export() -> Exported {
    Exported { index: 0, kind: ProcKind::FnLike, name: "m0".to_owned(), helpers: Vec::new() }
}

fn proc_def(krate: blaze_id::CrateItemKey, name: &str) -> blaze_expand::MacroDefinition<'static> {
    let at = blaze_expand::DefAt {
        site: blaze_expand::DefSite { krate, module: None },
        edition: EDITION,
        export: blaze_expand::Export::Exported,
        local_inner: blaze_expand::LocalInner::No,
        transparency: None,
    };
    blaze_expand::MacroDefinition::proc_macro(krate, ProcKind::FnLike, name, &[], at, blaze_own::testing::heap().alloc()).required("a definition")
}

/// Mock native proc-macro: writes an empty token stream (`Ok(None)` = `[0, 1]`).
///
/// # Safety
/// Keep the host callback table and its exclusive context live until return.
unsafe extern "C-unwind" fn mock_empty_expand(
    cb: *const BlazePmHostCallbacks,
    _decls: *const c_void,
    _index: u32,
    _input: *const u8,
    _len: usize,
) -> u32 {
    let out = [0u8, 1u8];
    // SAFETY: Host passes a valid `BlazePmHostCallbacks` pointer for the call's duration.
    unsafe { ((*cb).output)((*cb).ctx, out.as_ptr(), out.len()) };
    0
}

/// Mock native proc-macro: sends `Method::TsFromStr("pub const ANSWER: u32 = 42;")` through
/// `dispatch` + `reply`, then emits the resulting handle via `output`.
///
/// # Safety
/// Keep the host callback table and its exclusive context live until return.
unsafe extern "C-unwind" fn mock_ts_from_str_expand(
    cb: *const BlazePmHostCallbacks,
    _decls: *const c_void,
    _index: u32,
    _input: *const u8,
    _len: usize,
) -> u32 {
    let text = b"pub const ANSWER: u32 = 42;";
    let mut req = Vec::with_capacity(1 + 8 + text.len());
    // Tag 8 = `Method::TsFromStr`.
    req.push(8u8);
    req.extend_from_slice(&u64::try_from(text.len()).required("text length").to_le_bytes());
    req.extend_from_slice(text);
    // SAFETY: Host passes a valid `BlazePmHostCallbacks` pointer for the call's duration.
    let reply_len = unsafe { ((*cb).dispatch)((*cb).ctx, req.as_ptr(), req.len()) };
    let mut reply = vec![0u8; reply_len];
    // SAFETY: `reply` has `reply_len` writable bytes matching the preceding `dispatch`.
    unsafe { ((*cb).reply)((*cb).ctx, reply.as_mut_ptr()) };
    // `TsFromStr` replies `[0 (Ok), 0 (Some), handle: u32 LE]`.
    assert_eq!(reply.len(), 6, "unexpected TsFromStr reply length: {reply:?}");
    assert_eq!(reply[0], 0, "TsFromStr returned Err");
    assert_eq!(reply[1], 0, "TsFromStr returned None");
    let mut out = [0u8; 6];
    out[2..].copy_from_slice(&reply[2..6]);
    // SAFETY: `out` is a valid buffer of length 6.
    unsafe { ((*cb).output)((*cb).ctx, out.as_ptr(), out.len()) };
    0
}

/// Mock native proc-macro: reads `FOO` (first querying length with 0 capacity, then filling),
/// reads `UNSET_VAR` (expecting `-1`), reads `current_dir`, then emits `const X: &str = "<val>";`.
///
/// # Safety
/// Keep the host callback table and its exclusive context live until return.
unsafe extern "C-unwind" fn mock_env_and_cwd_expand(
    cb: *const BlazePmHostCallbacks,
    _decls: *const c_void,
    _index: u32,
    _input: *const u8,
    _len: usize,
) -> u32 {
    let foo = b"FOO";
    // SAFETY: Valid host callback table and `foo` slice.
    let need = unsafe { ((*cb).env_var)((*cb).ctx, foo.as_ptr(), foo.len(), core::ptr::null_mut(), 0) };
    assert!(need >= 0, "FOO must be set, got {need}");
    let mut foo_buf = vec![0u8; usize::try_from(need).required("non-negative")];
    // SAFETY: `foo_buf` has exact capacity `need`.
    let got = unsafe { ((*cb).env_var)((*cb).ctx, foo.as_ptr(), foo.len(), foo_buf.as_mut_ptr(), foo_buf.len()) };
    assert_eq!(got, need);

    let unset = b"UNSET_VAR";
    // SAFETY: Valid host callback table and `unset` slice.
    let missing = unsafe { ((*cb).env_var)((*cb).ctx, unset.as_ptr(), unset.len(), core::ptr::null_mut(), 0) };
    assert_eq!(missing, -1, "UNSET_VAR must return -1");

    // SAFETY: The live host accepts a null destination for a zero-capacity query.
    let cwd_need = unsafe { ((*cb).current_dir)((*cb).ctx, core::ptr::null_mut(), 0) };
    assert!(cwd_need > 0);
    let mut cwd_buf = vec![0u8; usize::try_from(cwd_need).required("non-negative")];
    // SAFETY: `cwd_buf` has exact capacity `cwd_need`.
    let cwd_got = unsafe { ((*cb).current_dir)((*cb).ctx, cwd_buf.as_mut_ptr(), cwd_buf.len()) };
    assert_eq!(cwd_got, cwd_need);
    assert_eq!(core::str::from_utf8(&cwd_buf).required("utf8"), PACKAGE);

    let src = format!("const V: &str = {:?};", core::str::from_utf8(&foo_buf).required("utf8"));
    let mut req = Vec::with_capacity(1 + 8 + src.len());
    req.push(8u8); // Method::TsFromStr
    req.extend_from_slice(&u64::try_from(src.len()).required("source length").to_le_bytes());
    req.extend_from_slice(src.as_bytes());
    // SAFETY: Valid host callback table and `req` slice.
    let reply_len = unsafe { ((*cb).dispatch)((*cb).ctx, req.as_ptr(), req.len()) };
    let mut reply = vec![0u8; reply_len];
    // SAFETY: `reply` has `reply_len` writable bytes.
    unsafe { ((*cb).reply)((*cb).ctx, reply.as_mut_ptr()) };
    let mut out = [0u8; 6];
    out[2..].copy_from_slice(&reply[2..6]);
    // SAFETY: Valid `out` slice.
    unsafe { ((*cb).output)((*cb).ctx, out.as_ptr(), out.len()) };
    0
}

/// Mock native proc-macro: reads an unknown environment variable `"SECRET_HOST_VAR"`.
///
/// # Safety
/// Keep the host callback table and its exclusive context live until return.
unsafe extern "C-unwind" fn mock_unknown_env_expand(
    cb: *const BlazePmHostCallbacks,
    _decls: *const c_void,
    _index: u32,
    _input: *const u8,
    _len: usize,
) -> u32 {
    let name = b"SECRET_HOST_VAR";
    // SAFETY: The host accepts null for a zero-capacity query and name is live.
    let _ = unsafe { ((*cb).env_var)((*cb).ctx, name.as_ptr(), name.len(), core::ptr::null_mut(), 0) };
    0
}

/// Mock native proc-macro: calls `output` twice.
///
/// # Safety
/// Keep the host callback table and its exclusive context live until return.
unsafe extern "C-unwind" fn mock_double_output_expand(
    cb: *const BlazePmHostCallbacks,
    _decls: *const c_void,
    _index: u32,
    _input: *const u8,
    _len: usize,
) -> u32 {
    let out = [0u8, 1u8];
    // SAFETY: Both synchronous calls borrow the same live output slice read-only.
    unsafe {
        ((*cb).output)((*cb).ctx, out.as_ptr(), out.len());
        ((*cb).output)((*cb).ctx, out.as_ptr(), out.len());
    }
    0
}

/// Mock native proc-macro: writes an oversized output buffer.
///
/// # Safety
/// Keep the host callback table and its exclusive context live until return.
unsafe extern "C-unwind" fn mock_huge_output_expand(
    cb: *const BlazePmHostCallbacks,
    _decls: *const c_void,
    _index: u32,
    _input: *const u8,
    _len: usize,
) -> u32 {
    let out = [0u8; 64];
    // SAFETY: The live host copies the initialized output slice before returning.
    unsafe { ((*cb).output)((*cb).ctx, out.as_ptr(), out.len()) };
    0
}

/// Mock native proc-macro: emits malformed non-bridge output bytes.
///
/// # Safety
/// Keep the host callback table and its exclusive context live until return.
unsafe extern "C-unwind" fn mock_malformed_output_expand(
    cb: *const BlazePmHostCallbacks,
    _decls: *const c_void,
    _index: u32,
    _input: *const u8,
    _len: usize,
) -> u32 {
    let bad = b"not-bridge";
    // SAFETY: The live host copies the initialized output slice before returning.
    unsafe { ((*cb).output)((*cb).ctx, bad.as_ptr(), bad.len()) };
    0
}

/// Mock native proc-macro: asks `Method::SpanLine` (tag 20, span handle 2 = `call_site`), which
/// blaze refuses because expansions are item-relative (rule 71).
///
/// # Safety
/// Keep the host callback table and its exclusive context live until return.
unsafe extern "C-unwind" fn mock_span_line_expand(
    cb: *const BlazePmHostCallbacks,
    _decls: *const c_void,
    _index: u32,
    _input: *const u8,
    _len: usize,
) -> u32 {
    let mut req = [20u8; 5]; // Method::SpanLine
    req[1..].copy_from_slice(&2u32.to_le_bytes()); // CALL_SITE
    // SAFETY: The live host borrows the initialized request only for this call.
    let _ = unsafe { ((*cb).dispatch)((*cb).ctx, req.as_ptr(), req.len()) };
    0
}

/// Mock native proc-macro: writes a bridge `Panicked` frame.
///
/// # Safety
/// Keep the host callback table and its exclusive context live until return.
unsafe extern "C-unwind" fn mock_panic_frame_expand(
    cb: *const BlazePmHostCallbacks,
    _decls: *const c_void,
    _index: u32,
    _input: *const u8,
    _len: usize,
) -> u32 {
    let msg = b"macro exploded cleanly";
    let mut out = Vec::with_capacity(10 + msg.len());
    out.extend_from_slice(&[1u8, 0u8]);
    out.extend_from_slice(&u64::try_from(msg.len()).required("message length").to_le_bytes());
    out.extend_from_slice(msg);
    // SAFETY: The live host copies the initialized output slice before returning.
    unsafe { ((*cb).output)((*cb).ctx, out.as_ptr(), out.len()) };
    0
}

/// Mock native proc-macro: unwinds directly across the call (caught by `Runtime::expand_with_fn`).
unsafe extern "C-unwind" fn mock_unwind_expand(
    _cb: *const BlazePmHostCallbacks,
    _decls: *const c_void,
    _index: u32,
    _input: *const u8,
    _len: usize,
) -> u32 {
    panic!("direct native unwind");
}

/// Mock native proc-macro returning the caller's status.
///
/// # Safety
/// `decls` must point to a live, aligned `u32` for the duration of the call.
unsafe extern "C-unwind" fn mock_status_expand(
    _cb: *const BlazePmHostCallbacks,
    decls: *const c_void,
    _index: u32,
    _input: *const u8,
    _len: usize,
) -> u32 {
    // SAFETY: The mock caller passes a shared pointer to its live u32 status.
    unsafe { *decls.cast::<u32>() }
}

#[test]
fn native_callbacks_empty_stream_round_trip() {
    let runtime = Runtime::new(blaze_own::testing::heap()).required("runtime");
    let root = folder("native-empty");
    let pkg = package(&root, &[]);
    let alloc = blaze_own::testing::heap().alloc();
    let input = lex("struct A;", EDITION, alloc).required("lexes");
    let call = ProcCall { kind: ProcKind::FnLike, input: &input, attr_args: None, file: Ok(CALL_FILE_SHOWN), call_path: CallPath::Written };
    // SAFETY: `mock_empty_expand` obeys `NativeExpandFn`.
    let ran = unsafe {
        runtime
            .expand_with_fn("demo 0.1.0", mock_empty_expand, core::ptr::null(), &demo_export(), &call, EDITION, pkg, Limits::STANDARD, alloc)
            .required("empty stream succeeds")
    };
    assert!(ran.produced.tokens.is_empty());
    assert!(ran.produced.diagnostics.is_empty());
    assert_eq!(ran.requests, 0);
}

#[test]
fn native_callbacks_ts_from_str_dispatch_and_reply_round_trip() {
    let runtime = Runtime::new(blaze_own::testing::heap()).required("runtime");
    let root = folder("native-ts-from-str");
    let pkg = package(&root, &[]);
    let alloc = blaze_own::testing::heap().alloc();
    let input = lex("struct A;", EDITION, alloc).required("lexes");
    let call = ProcCall { kind: ProcKind::FnLike, input: &input, attr_args: None, file: Ok(CALL_FILE_SHOWN), call_path: CallPath::Written };
    // SAFETY: `mock_ts_from_str_expand` obeys `NativeExpandFn`.
    let ran = unsafe {
        runtime
            .expand_with_fn("demo 0.1.0", mock_ts_from_str_expand, core::ptr::null(), &demo_export(), &call, EDITION, pkg, Limits::STANDARD, alloc)
            .required("TsFromStr round trip succeeds")
    };
    assert_eq!(ran.requests, 1);
    let texts: Vec<&str> = (0..ran.produced.tokens.len()).map(|i| ran.produced.tokens.text_at(i)).collect();
    assert_eq!(texts, ["pub", "const", "ANSWER", "", "u32", "", "42", ""]);
}

#[test]
fn native_callbacks_env_var_reads_and_refuses_unknown_env() {
    let runtime = Runtime::new(blaze_own::testing::heap()).required("runtime");
    let root = folder("native-env-cwd");
    let pkg = package(&root, &[("FOO", "hello_native")]);
    let alloc = blaze_own::testing::heap().alloc();
    let input = lex("struct A;", EDITION, alloc).required("lexes");
    let call = ProcCall { kind: ProcKind::FnLike, input: &input, attr_args: None, file: Ok(CALL_FILE_SHOWN), call_path: CallPath::Written };
    // SAFETY: `mock_env_and_cwd_expand` obeys `NativeExpandFn`.
    let ran = unsafe {
        runtime
            .expand_with_fn("demo 0.1.0", mock_env_and_cwd_expand, core::ptr::null(), &demo_export(), &call, EDITION, pkg, Limits::STANDARD, alloc)
            .required("env + cwd round trip succeeds")
    };
    let texts: Vec<&str> = (0..ran.produced.tokens.len()).map(|i| ran.produced.tokens.text_at(i)).collect();
    assert!(texts.contains(&"hello_native"), "{texts:?}");
    let subjects: Vec<&str> = ran.produced.reads.list().iter().map(|r| ran.produced.reads.subject(r)).collect();
    assert!(subjects.contains(&"env:FOO"), "FOO read must be tracked: {subjects:?}");
    assert!(subjects.contains(&"env:UNSET_VAR"), "UNSET_VAR absence must be tracked: {subjects:?}");

    // Unknown env var in PackageEnv must fail with `CallError::EnvUnknown`.
    let unknown_env = PackageEnv::new(
        vec![("CARGO_MANIFEST_DIR".to_owned(), PACKAGE.to_owned())],
        vec!["SECRET_HOST_VAR".to_owned()],
        Vec::new(),
    )
    .required("env");
    let strict_pkg = Arc::new(Package::new(Files::Folder(root), unknown_env).required("pkg"));
    // SAFETY: `mock_unknown_env_expand` obeys `NativeExpandFn`.
    let err = unsafe {
        runtime
            .expand_with_fn("demo 0.1.0", mock_unknown_env_expand, core::ptr::null(), &demo_export(), &call, EDITION, strict_pkg, Limits::STANDARD, alloc)
            .err()
            .required("unknown env must be refused")
    };
    assert!(matches!(err.error, CallError::EnvUnknown(_)), "{err:?}");
}

#[test]
fn native_callbacks_refuse_double_output_over_limit_malformed_and_position() {
    let runtime = Runtime::new(blaze_own::testing::heap()).required("runtime");
    let root = folder("native-refusals");
    let pkg = package(&root, &[]);
    let alloc = blaze_own::testing::heap().alloc();
    let input = lex("struct A;", EDITION, alloc).required("lexes");
    let call = ProcCall { kind: ProcKind::FnLike, input: &input, attr_args: None, file: Ok(CALL_FILE_SHOWN), call_path: CallPath::Written };

    // Double output -> Failed.
    // SAFETY: `mock_double_output_expand` obeys `NativeExpandFn`.
    let double = unsafe {
        runtime
            .expand_with_fn("demo 0.1.0", mock_double_output_expand, core::ptr::null(), &demo_export(), &call, EDITION, Arc::clone(&pkg), Limits::STANDARD, alloc)
            .err()
            .required("double output refused")
    };
    assert!(matches!(double.error, CallError::Failed(ref msg) if msg.contains("twice")), "{double:?}");

    // Oversized output -> Limit(Output).
    let tight = Limits { output: 8, ..Limits::STANDARD };
    // SAFETY: `mock_huge_output_expand` obeys `NativeExpandFn`.
    let huge = unsafe {
        runtime
            .expand_with_fn("demo 0.1.0", mock_huge_output_expand, core::ptr::null(), &demo_export(), &call, EDITION, Arc::clone(&pkg), tight, alloc)
            .err()
            .required("huge output refused")
    };
    assert!(matches!(huge.error, CallError::Limit { limit: ProcLimit::Output, .. }), "{huge:?}");

    // Malformed output -> Failed.
    // SAFETY: `mock_malformed_output_expand` obeys `NativeExpandFn`.
    let malformed = unsafe {
        runtime
            .expand_with_fn("demo 0.1.0", mock_malformed_output_expand, core::ptr::null(), &demo_export(), &call, EDITION, Arc::clone(&pkg), Limits::STANDARD, alloc)
            .err()
            .required("malformed output refused")
    };
    assert!(matches!(malformed.error, CallError::Failed(_)), "{malformed:?}");

    // Span::line -> Refused (item-relative spans, rule 71).
    // SAFETY: `mock_span_line_expand` obeys `NativeExpandFn`.
    let pos = unsafe {
        runtime
            .expand_with_fn("demo 0.1.0", mock_span_line_expand, core::ptr::null(), &demo_export(), &call, EDITION, pkg, Limits::STANDARD, alloc)
            .err()
            .required("Span::line refused")
    };
    assert!(matches!(pos.error, CallError::Refused(_)), "{pos:?}");
}

#[test]
fn native_callbacks_turn_panic_frame_and_unwind_into_diagnostics_and_refuse_nonzero_status() {
    let runtime = Runtime::new(blaze_own::testing::heap()).required("runtime");
    let root = folder("native-panics");
    let pkg = package(&root, &[]);
    let alloc = blaze_own::testing::heap().alloc();
    let input = lex("struct A;", EDITION, alloc).required("lexes");
    let call = ProcCall { kind: ProcKind::FnLike, input: &input, attr_args: None, file: Ok(CALL_FILE_SHOWN), call_path: CallPath::Written };

    // Bridge panic frame -> Produced diagnostic.
    // SAFETY: `mock_panic_frame_expand` obeys `NativeExpandFn`.
    let frame_ran = unsafe {
        runtime
            .expand_with_fn("demo 0.1.0", mock_panic_frame_expand, core::ptr::null(), &demo_export(), &call, EDITION, Arc::clone(&pkg), Limits::STANDARD, alloc)
            .required("panic frame becomes diagnostic")
    };
    assert_eq!(frame_ran.produced.diagnostics.len(), 1);

    // Direct Rust unwind -> caught and converted into Produced diagnostic (Rule 20).
    // SAFETY: `mock_unwind_expand` obeys `NativeExpandFn`.
    let unwind_ran = unsafe {
        runtime
            .expand_with_fn("demo 0.1.0", mock_unwind_expand, core::ptr::null(), &demo_export(), &call, EDITION, Arc::clone(&pkg), Limits::STANDARD, alloc)
            .required("unwind caught and turned into diagnostic")
    };
    assert_eq!(unwind_ran.produced.diagnostics.len(), 1);

    // Non-zero status codes -> typed CallError::Failed.
    for status in [1u32, 2 | (u32::from(crate::vfs::Errno::NOENT.0) << 8), 77] {
        // SAFETY: The aligned u32 stays live and immutable through the synchronous call.
        let err = unsafe {
            runtime
                .expand_with_fn(
                    "demo 0.1.0",
                    mock_status_expand,
                    core::ptr::addr_of!(status).cast(),
                    &demo_export(),
                    &call,
                    EDITION,
                    Arc::clone(&pkg),
                    Limits::STANDARD,
                    alloc,
                )
                .err()
                .required("non-zero status must fail")
        };
        assert!(matches!(err.error, CallError::Failed(_)), "status {status}: {err:?}");
    }
}

#[test]
fn native_runtime_load_refuses_missing_digest_mismatch_and_invalid_dylib() {
    let runtime = Runtime::new(blaze_own::testing::heap()).required("runtime");
    let dir = folder("native-load-errors");

    // 1. Missing file -> Io error.
    let missing_rec = ModuleRecord {
        key: "missing-key".to_owned(),
        name: "demo".to_owned(),
        version: "0.1.0".to_owned(),
        wasm_sha256: sha256_hex(b"anything"),
        macros: vec![demo_export()],
        decls: "__rustc_proc_macro_decls_blaze__".to_owned(),
        dir: dir.clone(),
        compiled: dir.join(COMPILED_DIR),
    };
    assert!(matches!(runtime.load(&missing_rec), Err(RuntimeError::Io { .. })));

    // 2. Digest mismatch -> Wasm(ModuleError::Digest).
    let write_bytes = |path: PathBuf, bytes: &[u8]| std::fs::write(path, bytes);
    let bogus = b"not a valid mach-o or elf dylib";
    write_bytes(dir.join(NATIVE_MODULE_FILE), bogus).required("write bogus dylib");
    let bad_digest_rec = ModuleRecord {
        key: "bad-digest-key".to_owned(),
        wasm_sha256: sha256_hex(b"different-bytes"),
        ..missing_rec
    };
    assert!(matches!(runtime.load(&bad_digest_rec), Err(RuntimeError::Wasm(ModuleError::Digest { .. }))));

    // 3a. Matching digest without `SAFETY_MARKER_FILE` fails closed to `ConfinedWorker` (Rule 9)
    // instead of `dlopen`ing unverified bytes in-process.
    let confined_rec = ModuleRecord {
        key: "bad-dylib-confined-key".to_owned(),
        wasm_sha256: sha256_hex(bogus),
        ..bad_digest_rec
    };
    bstd::test::assert_eq!(
        confined_rec.exec_tier().required("exec_tier"),
        crate::module::ProcMacroExecTier::ConfinedWorker
    );
    assert!(
        runtime.load(&confined_rec).is_ok(),
        "missing safety marker must fail closed to lazy ConfinedWorker instead of in-process dlopen"
    );

    // 3b. Matching digest with `verified-safe` marker takes the in-process `dlopen` tier and
    // refuses invalid dylib bytes cleanly with `RuntimeError::Compile`.
    let bad_dylib_rec = ModuleRecord {
        key: "bad-dylib-key".to_owned(),
        ..confined_rec
    };
    let marker = format!("verified-safe {}\n", sha256_hex(bogus));
    write_bytes(dir.join(crate::module::SAFETY_MARKER_FILE), marker.as_bytes()).required("write verified-safe marker");
    bstd::test::assert_eq!(
        bad_dylib_rec.exec_tier().required("exec_tier"),
        crate::module::ProcMacroExecTier::InProcVerifiedSafe
    );
    let err = runtime.load(&bad_dylib_rec).err().required("dlopen must refuse invalid dylib");
    assert!(matches!(err, RuntimeError::Compile { ref module, ref why } if module == "demo 0.1.0" && why.contains("dlopen")), "{err:?}");

    // 4. Settings affect code_id & code_key deterministically.
    let other = Runtime::with_settings(&Settings { optimize: true, ..Settings::standard() }, blaze_own::testing::heap()).required("other runtime");
    assert_ne!(runtime.code_id(), other.code_id());
    assert_ne!(runtime.code_key(&bad_dylib_rec), other.code_key(&bad_dylib_rec));
}

/// An attribute macro called as `#[m]` is served two streams, its arguments empty, exactly as
/// `#[m()]` is: tempo's 1,078 argument-less attribute calls panicked in their client when the
/// host served only the item.
#[test]
fn an_attribute_without_arguments_gets_an_empty_stream() {
    let alloc = blaze_own::testing::heap().alloc();
    let item = lex("fn f() {}", EDITION, alloc).required("the item lexes");
    let empty = blaze_expand::TokenStream::new_in(alloc);
    let served = |kind, attr_args| {
        let mut run_input = blaze_build_script::guarded::GuardedVec::new_in(alloc);
        let call = ProcCall { kind, input: &item, attr_args, file: Ok(CALL_FILE_SHOWN), call_path: CallPath::Written };
        crate::server::Server::new(EDITION, crate::server::ServerLimits::STANDARD, &call, alloc, &mut run_input).required("served");
        run_input
    };
    let bare = served(ProcKind::Attr, None);
    assert_eq!(bare, served(ProcKind::Attr, Some(&empty)), "`#[m]` is served as `#[m()]`");
    assert_ne!(bare, served(ProcKind::FnLike, None), "control: one stream, the planted bug, reads differently");
    // Arguments on a call that takes none are refused, not dropped.
    let mut run_input = blaze_build_script::guarded::GuardedVec::new_in(alloc);
    let call = ProcCall { kind: ProcKind::Derive, input: &item, attr_args: Some(&empty), file: Ok(CALL_FILE_SHOWN), call_path: CallPath::Written };
    let refused = crate::server::Server::new(EDITION, crate::server::ServerLimits::STANDARD, &call, alloc, &mut run_input).err();
    assert!(matches!(refused, Some(crate::server::ServerError::ArgumentsOnNonAttribute { kind: ProcKind::Derive })), "{refused:?}");
}

/// An answer kept by another host version is never read: the version is in the base key. The
/// control finds the same answer kept under this version.
#[test]
fn an_answer_of_a_previous_host_version_is_not_read() {
    let runtime = Runtime::new(blaze_own::testing::heap()).required("runtime");
    let root = folder("host-version");
    let pkg = package(&root, &[]);
    let alloc = blaze_own::testing::heap().alloc();
    let input = lex("struct A;", EDITION, alloc).required("the input lexes");
    let call = ProcCall { kind: ProcKind::FnLike, input: &input, attr_args: None, file: Ok(CALL_FILE_SHOWN), call_path: CallPath::Written };
    let export = demo_export();
    let digest = sha256_hex(b"demo-module");
    // SAFETY: `mock_empty_expand` obeys `NativeExpandFn`.
    let produced = unsafe {
        runtime
            .expand_with_fn("demo 0.1.0", mock_empty_expand, core::ptr::null(), &export, &call, EDITION, Arc::clone(&pkg), Limits::STANDARD, alloc)
            .required("it runs")
            .produced
    };
    let old = crate::record::base_key_under(crate::record::HOST_VERSION - 1, &digest, &export, EDITION, &call);
    let now = base_key(&digest, &export, EDITION, &call);
    assert_ne!(old, now);
    let old_store = records_at(&folder("host-version-old"));
    keep(&old_store, old, &pkg, &produced).required("kept under the old version");
    assert!(find(&old_store, &now, &pkg, EDITION, alloc).required("read").is_none(), "the old host's answer was read");
    let store = records_at(&folder("host-version-now"));
    keep(&store, now, &pkg, &produced).required("kept under this version");
    assert!(find(&store, &now, &pkg, EDITION, alloc).required("read").is_some(), "control: this version's answer is found");
}

/// `Span::file`'s read (sandbox.rs `CALL_FILE`) is the call's, not the package's.
#[test]
fn a_kept_answer_that_read_the_calls_file_is_found_only_in_that_file() {
    use blaze_expand::{ReadAnswer, ReadKind};
    use crate::sandbox::{CALL_FILE, call_file_digest};

    let runtime = Runtime::new(blaze_own::testing::heap()).required("runtime");
    let pkg = package(&folder("call-file"), &[]);
    let alloc = blaze_own::testing::heap().alloc();
    let input = lex("struct A;", EDITION, alloc).required("the input lexes");
    let call = ProcCall { kind: ProcKind::FnLike, input: &input, attr_args: None, file: Ok("crates/a/src/lib.rs"), call_path: CallPath::Written };
    let export = demo_export();
    let digest = sha256_hex(b"demo-call-file");
    let base = base_key(&digest, &export, EDITION, &call);
    let mut reads = Reads::new_in(alloc);
    reads.push(ReadKind::ProcMacro, CALL_FILE, ReadAnswer::Digest(call_file_digest("crates/a/src/lib.rs"))).required("the read fits");
    // SAFETY: `mock_empty_expand` obeys `NativeExpandFn`.
    let base_produced = unsafe {
        runtime
            .expand_with_fn("demo 0.1.0", mock_empty_expand, core::ptr::null(), &export, &call, EDITION, Arc::clone(&pkg), Limits::STANDARD, alloc)
            .required("it runs")
            .produced
    };
    let read_file = Produced { reads, ..base_produced };
    let store = records_at(&folder("call-file-store"));
    keep(&store, base, &pkg, &read_file).required("kept");

    let results = table::open(&store, table::crate_name(&pkg), blaze_own::testing::heap().shared()).required("the table opens");
    let verdicts = table::Verdicts::of(&results);
    let found = |file: Option<&str>| results.find(&store, &base, &pkg, &verdicts, file, EDITION, alloc).required("read").is_some();
    assert!(found(Some("crates/a/src/lib.rs")), "the real case: a call in the file the answer read");
    assert!(!found(Some("crates/b/src/lib.rs")), "the twin: the call moved to another file runs again");
    assert!(found(Some("crates/a/src/lib.rs")), "a's verdict again: b's was not kept as the package's");
    assert!(!found(None), "a host that answers no file finds nothing that read it");

    // Control: the answer read nothing of the call; found wherever the call is.
    // SAFETY: `mock_empty_expand` obeys `NativeExpandFn`.
    let plain = unsafe {
        runtime
            .expand_with_fn("demo 0.1.0", mock_empty_expand, core::ptr::null(), &export, &call, EDITION, Arc::clone(&pkg), Limits::STANDARD, alloc)
            .required("it runs")
            .produced
    };
    assert!(plain.reads.list().iter().all(|read| plain.reads.subject(read) != CALL_FILE), "the module asks no file");
    let plain_store = records_at(&folder("call-file-plain"));
    keep(&plain_store, base, &pkg, &plain).required("kept");
    let results = table::open(&plain_store, table::crate_name(&pkg), blaze_own::testing::heap().shared()).required("the table opens");
    let verdicts = table::Verdicts::of(&results);
    for file in [Some("crates/a/src/lib.rs"), Some("crates/b/src/lib.rs")] {
        assert!(results.find(&plain_store, &base, &pkg, &verdicts, file, EDITION, alloc).required("read").is_some(), "{file:?}");
    }
}

/// What `Span::file` answers or refuses is in the base key (record.rs `written_pieces`): the
/// same item text under a written `#[derive]` and under one a `macro_rules!` made (where
/// `call_site().file()` is refused, server.rs `FileOfMadeCall`) is two keys, as is the same
/// text written and made token by token (where a token's `file()` is answered or refused).
/// Removing the `call_path` byte from `base_key_under` fails the first assert; removing
/// `written_pieces` of the input fails the second. The control: the same call twice is one key.
#[test]
fn where_a_call_and_its_tokens_were_written_is_in_the_base_key() {
    use blaze_expand::{Ctx, CtxNode, DefSite, Mark, MarkOf, Transparency};

    let export = Exported { index: 0, kind: ProcKind::Derive, name: "Component".to_owned(), helpers: Vec::new() };
    let key = |input: &blaze_expand::TokenStream<'_>, call_path| {
        let call = ProcCall { kind: ProcKind::Derive, input, attr_args: None, file: Ok(CALL_FILE_SHOWN), call_path };
        base_key("00", &export, EDITION, &call)
    };
    // Both streams pushed alike, so their text and kinds are the same bytes and only the
    // contexts differ.
    let item = |made: bool| {
        let mut stream = blaze_expand::TokenStream::new_in(blaze_own::testing::heap().alloc());
        let ctx = if made {
            let site = DefSite { krate: crate::hook::crate_key("m"), module: None };
            let mark = Mark { of: MarkOf::This, transparency: Transparency::SemiOpaque, edition: EDITION, site, local_inner: false };
            stream.context(CtxNode { parent: Ctx::root(EDITION), mark }).required("a context")
        } else {
            Ctx::root(EDITION)
        };
        stream.ident("struct", ctx).required("a token");
        stream.ident("A", ctx).required("a token");
        stream.punct(';', blaze_expand::Spacing::Alone, ctx).required("a token");
        stream
    };
    let (written, made) = (item(false), item(true));
    assert_ne!(key(&written, CallPath::Written), key(&written, CallPath::Made), "a written and a made call of one item");
    assert_ne!(key(&written, CallPath::Written), key(&made, CallPath::Written), "the same text written and made");
    assert_eq!(key(&written, CallPath::Written), key(&written, CallPath::Written), "control: one call, one key");
}

/// `0..=1` reaches a macro as rustc gives it: `0`, then `.` `.` joint and `=` alone, then `1`.
#[test]
fn a_range_in_an_attribute_lexes_as_rustc_lexes_it() {
    let stream = lex("num_args(0..=1)", EDITION, blaze_own::testing::heap().alloc()).required("lexes");
    let shown: Vec<String> = (0..stream.len()).map(|i| format!("{:?} {:?}", stream.tokens()[i].kind, stream.text_at(i))).collect();
    let text: Vec<&str> = (0..stream.len()).map(|i| stream.text_at(i)).collect();
    assert!(text.contains(&"0") && text.contains(&"1"), "{shown:#?}");
    let dots: Vec<_> = stream.tokens().iter().filter(|t| matches!(t.kind, blaze_expand::TokenKind::Punct { char: '.', .. })).map(|t| t.kind).collect();
    assert!(
        matches!(
            dots[..],
            [blaze_expand::TokenKind::Punct { spacing: blaze_expand::Spacing::Joint, .. }, blaze_expand::TokenKind::Punct { spacing: blaze_expand::Spacing::Joint, .. }]
        ),
        "{shown:#?}"
    );
}

/// A crate with no module is one finding naming it and its version, however many calls meet it.
#[test]
fn a_missing_module_is_one_finding_per_crate() {
    let runtime = Runtime::new(blaze_own::testing::heap()).required("the runtime");
    let store_dir = folder("missing");
    let records = records_at(&store_dir);
    let key = crate::hook::crate_key("absent");
    let mut procs = hook(&runtime, &records, Limits::STANDARD, crate::hook::ComptimePatch::On);
    let missing = ModuleError::Missing { name: "gone-macros".to_owned(), version: "1.2.3".to_owned(), key: "absent".to_owned() };
    procs.add_crate(key, "gone-macros", "1.2.3", Err(missing));
    let alloc = blaze_own::testing::heap().alloc();
    let input = lex("x", EDITION, alloc).required("the input lexes");
    let call = ProcCall { kind: ProcKind::FnLike, input: &input, attr_args: None, file: Ok(CALL_FILE_SHOWN), call_path: CallPath::Written };
    let def = proc_def(key, "m0");
    for _ in 0..5 {
        let host = procs.run(&def, &call, EDITION, &package(&store_dir, &[]), alloc).err().required("refused");
        assert_eq!(host.why, blaze_expand::HostWhy::Refused);
    }
    let findings = procs.take_findings();
    assert!(
        matches!(&findings[..], [crate::hook::Finding::MissingModule { name, version, .. }] if name == "gone-macros" && version == "1.2.3"),
        "{findings:?}"
    );
}

#[test]
fn multiversion_expands_through_synthetic_exports_without_a_module() {
    let runtime = Runtime::new(blaze_own::testing::heap()).required("runtime");
    let dir = folder("multiversion-elided");
    let records = records_at(&dir);
    let mut procs = hook(&runtime, &records, Limits::STANDARD, crate::hook::ComptimePatch::On);
    let key = crate::hook::crate_key("multiversion-elided");
    assert!(procs.add_elided_crate(key, "multiversion_no_op", "1.0.0"));
    assert_eq!(procs.crates().next(), Some((key, "multiversion_no_op 1.0.0", false)));
    let exports = procs.exports(key).required("load exports").required("registered macro crate");
    assert_eq!(exports.len(), 1);
    let export = &exports[0];
    assert_eq!((export.index, export.name.as_str(), export.kind), (0, "multiversion", ProcKind::Attr));
    assert!(export.helpers.is_empty());
    let alloc = blaze_own::testing::heap().alloc();
    let at = blaze_expand::DefAt {
        site: blaze_expand::DefSite { krate: key, module: None },
        edition: EDITION,
        export: blaze_expand::Export::Exported,
        local_inner: blaze_expand::LocalInner::No,
        transparency: None,
    };
    let def = blaze_expand::MacroDefinition::proc_macro(key, export.kind, &export.name, &[], at, alloc).required("define proc macro");
    let input = lex("pub fn decode() { crate::inner::run() }", EDITION, alloc).required("lex function");
    let args = lex(r#"targets("x86_64+avx2")"#, EDITION, alloc).required("lex attribute arguments");
    let call = ProcCall {
        kind: ProcKind::Attr, input: &input, attr_args: Some(&args),
        file: Ok(CALL_FILE_SHOWN), call_path: CallPath::Written,
    };
    let out = procs.run(&def, &call, EDITION, &package(&dir, &[]), alloc).required("run proc macro");
    assert_eq!(out.tokens, input);
    let stats = procs.comptime_patch_stats();
    assert_eq!((stats.elided_crates, stats.hits, stats.declined), (1, 1, 0));

    // A local crate can use the same name, version and export with different behavior.
    let mut local = hook(&runtime, &records, Limits::STANDARD, crate::hook::ComptimePatch::On);
    local.add_crate(key, "multiversion_no_op", "1.0.0", Err(ModuleError::Missing {
        name: "multiversion_no_op".to_owned(), version: "1.0.0".to_owned(), key: "local".to_owned(),
    }));
    assert!(local.exports(key).is_err());
    assert!(local.run(&def, &call, EDITION, &package(&dir, &[]), alloc).is_err());
    assert_eq!(local.comptime_patch_stats().hits, 0);
}

#[test]
fn serde_patch_requires_elision_or_a_pinned_registry_release() {
    use crate::hook::{ComptimePatch, Finding, ProcMacros, Reached};
    use crate::module::{LockedPackages, Source};

    let runtime = Runtime::new(blaze_own::testing::heap()).required("the runtime");
    let store = folder("patch-provenance");
    let records = records_at(&store);
    let pkg = package(&store, &[]);
    let alloc = blaze_own::testing::heap().alloc();
    let lock = blaze_manifest::lock::Lock::read(
        b"version = 4\n\n[[package]]\nname = \"serde_derive\"\nversion = \"1.0.219\"\n",
        alloc,
    ).required("path package lock");
    let path = LockedPackages::of(&lock);
    let checksum = "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef";
    let registry_text = format!(
        "version = 4\n\n[[package]]\nname = \"serde_derive\"\nversion = \"1.0.219\"\n\
         source = \"registry+https://github.com/rust-lang/crates.io-index\"\nchecksum = \"{checksum}\"\n"
    );
    let registry_lock = blaze_manifest::lock::Lock::read(registry_text.as_bytes(), alloc).required("registry package lock");
    let registry = LockedPackages::of(&registry_lock);
    let name = "serde_derive";
    let version = "1.0.219";
    let input = lex("pub struct Config { pub retries: u32 }", EDITION, alloc).required("derive input");
    let call = ProcCall { kind: ProcKind::Derive, input: &input, attr_args: None, file: Ok(CALL_FILE_SHOWN), call_path: CallPath::Written };
    let check = |procs: &ProcMacros<'_>, key, eligible: bool| {
        let at = blaze_expand::DefAt {
            site: blaze_expand::DefSite { krate: key, module: None },
            edition: EDITION,
            export: blaze_expand::Export::Exported,
            local_inner: blaze_expand::LocalInner::No,
            transparency: None,
        };
        let def = blaze_expand::MacroDefinition::proc_macro(key, ProcKind::Derive, "Serialize", &["serde"], at, alloc).required("Serialize");
        if eligible {
            assert!(procs.refusal_of(&def).is_none());
            assert!(procs.run(&def, &call, EDITION, &pkg, alloc).is_ok());
        } else {
            assert!(matches!(procs.refusal_of(&def), Some(Finding::MissingModule { .. })));
            assert!(procs.run(&def, &call, EDITION, &pkg, alloc).is_err());
        }
        let stats = procs.comptime_patch_stats();
        assert_eq!(stats.hits, u64::from(eligible));
        assert_eq!(stats.declined + stats.bugs, 0);
    };
    let key = crate::hook::crate_key("local");
    let missing = || Err(ModuleError::Missing { name: name.to_owned(), version: version.to_owned(), key: "local".to_owned() });
    let mut local = hook(&runtime, &records, Limits::STANDARD, ComptimePatch::On);
    local.add_crate(key, name, version, missing());
    check(&local, key, false);
    let mut stored = hook(&runtime, &records, Limits::STANDARD, ComptimePatch::On);
    stored.add_crate_from_store(&store, key, name, version, missing());
    check(&stored, key, false);
    let mut elided = hook(&runtime, &records, Limits::STANDARD, ComptimePatch::On);
    assert!(elided.add_elided_crate(key, name, version));
    check(&elided, key, true);
    for (locked, source, eligible) in [
        (&registry, Source::Path { files_sha256: "local" }, false),
        (&registry, Source::Git { commit: "git", path: "." }, false),
        (&registry, Source::Registry { checksum: "" }, false),
        (&registry, Source::Registry { checksum: "mismatched" }, false),
        (&path, Source::Registry { checksum }, false),
        (&registry, Source::Registry { checksum }, true),
    ] {
        let mut procs = hook(&runtime, &records, Limits::STANDARD, ComptimePatch::On);
        let reached = Reached { name, version, source, features: &[], compiler: "test" };
        let reached_key = procs.add_reached(&store, locked, &reached).required("registered");
        check(&procs, reached_key, eligible);
    }
}

/// Default built-in comptime patch library: `serde_derive` expands `Serialize` and `Deserialize`
/// in-process by default even with NO compiled proc-macro module; an input its predicate
/// declines is the real macro's alone (counted as declined, never a patch attempt), and a hook
/// made with `ComptimePatch::Off` refuses the same call as a missing module.
#[test]
fn comptime_patch_expands_serde_without_module_and_counts_declined() {
    let runtime = Runtime::new(blaze_own::testing::heap()).required("the runtime");
    let store_dir = folder("comptime-patch-serde");
    let records = records_at(&store_dir);
    let key = crate::hook::crate_key("serde-derive-absent");
    let missing = || ModuleError::Missing {
        name: "serde_derive".to_owned(),
        version: "1.0.219".to_owned(),
        key: "serde-derive-absent".to_owned(),
    };
    let mut procs = hook(&runtime, &records, Limits::STANDARD, crate::hook::ComptimePatch::On);
    assert_eq!(procs.comptime_patch(), crate::hook::ComptimePatch::On);
    let alloc = blaze_own::testing::heap().alloc();
    use crate::comptime_patch::{ElisionVerdict, check_sources_elision};
    let source = "#[derive(Serialize, serde::Deserialize)] #[serde(rename_all = \"camelCase\")] pub struct Config { pub max_retries: u32, pub endpoint: String }";
    assert_eq!(
        check_sources_elision("serde_derive", &[(source, EDITION)], alloc),
        ElisionVerdict::Elided { checked_calls: 2 },
    );
    assert!(procs.add_elided_crate(key, "serde_derive", "1.0.219"));
    let exports = procs.exports(key).required("synthetic exports").required("registered crate");
    assert_eq!(exports.len(), 2);
    assert_eq!(exports[0].name, "Serialize");
    assert_eq!(exports[1].name, "Deserialize");
    for (index, export) in exports.iter().enumerate() {
        assert_eq!(usize::try_from(export.index).required("export index"), index);
        assert_eq!(export.kind, ProcKind::Derive);
        assert_eq!(export.helpers.as_slice(), ["serde"]);
    }
    assert_eq!(procs.crates().next(), Some((key, "serde_derive 1.0.219", false)));
    assert_eq!(procs.comptime_patch_stats().elided_crates, 1);
    let at = blaze_expand::DefAt {
        site: blaze_expand::DefSite { krate: key, module: None },
        edition: EDITION,
        export: blaze_expand::Export::Exported,
        local_inner: blaze_expand::LocalInner::No,
        transparency: None,
    };
    let ser_def = blaze_expand::MacroDefinition::proc_macro(
        key,
        ProcKind::Derive,
        "Serialize",
        &["serde"],
        at,
        alloc,
    )
    .required("Serialize def");
    let de_def = blaze_expand::MacroDefinition::proc_macro(
        key,
        ProcKind::Derive,
        "Deserialize",
        &["serde"],
        at,
        alloc,
    )
    .required("Deserialize def");

    assert!(procs.refusal_of(&ser_def).is_none(), "patched Serialize must not be refused");
    assert!(procs.refusal_of(&de_def).is_none(), "patched Deserialize must not be refused");

    let input = lex(
        "#[serde(rename_all = \"camelCase\")] pub struct Config { pub max_retries: u32, pub endpoint: String }",
        EDITION,
        alloc,
    )
    .required("input lexes");
    let call = ProcCall { kind: ProcKind::Derive, input: &input, attr_args: None, file: Ok(CALL_FILE_SHOWN), call_path: CallPath::Written };
    let pkg = package(&store_dir, &[]);

    let ser_out = procs.run(&ser_def, &call, EDITION, &pkg, alloc).required("Serialize expands at comptime");
    assert!(!ser_out.tokens.is_empty());
    let de_out = procs.run(&de_def, &call, EDITION, &pkg, alloc).required("Deserialize expands at comptime");
    assert!(!de_out.tokens.is_empty());
    assert_eq!(procs.comptime_patch_stats().hits, 2);
    assert_eq!(procs.comptime_patch_stats().declined, 0);

    // A call outside the proof must refuse loudly if it reaches an elided crate.
    let exotic = lex("#[serde(remote = \"External\")] pub enum Msg { A { x: u32 } }", EDITION, alloc).required("lex enum");
    let exotic_call = ProcCall { kind: ProcKind::Derive, input: &exotic, attr_args: None, file: Ok(CALL_FILE_SHOWN), call_path: CallPath::Written };
    assert!(procs.run(&ser_def, &exotic_call, EDITION, &pkg, alloc).is_err());
    assert_eq!(procs.comptime_patch_stats().declined, 1);
    assert_eq!(procs.comptime_patch_stats().bugs, 0);
    assert!(
        procs.take_findings().iter().any(|f| matches!(f, crate::hook::Finding::MissingModule { .. })),
        "the declined call went to the real macro's route"
    );

    // A hook made with the patch off: the same call is the real macro's, refused as a missing
    // module, and the patch is never asked.
    let mut off = hook(&runtime, &records, Limits::STANDARD, crate::hook::ComptimePatch::Off);
    assert!(!off.add_elided_crate(key, "serde_derive", "1.0.219"));
    assert_eq!(off.comptime_patch_stats().elided_crates, 0);
    off.add_crate(key, "serde_derive", "1.0.219", Err(missing()));
    assert!(matches!(off.refusal_of(&ser_def), Some(crate::hook::Finding::MissingModule { .. })));
    assert!(off.run(&ser_def, &call, EDITION, &pkg, alloc).is_err());
    assert_eq!(off.comptime_patch_stats().hits + off.comptime_patch_stats().declined, 0);
}

/// Output the host gave that a module could have forged: blaze-expand checks it before use.
struct Forged(fn(Alloc<'static>) -> Produced<'static>);

impl blaze_expand::ExpandCx for Forged {
    fn env(&self, _: &str) -> Result<Option<&str>, blaze_expand::HostError> {
        Ok(None)
    }
    fn cfg(&self, _: &blaze_expand::TokenStream<'_>) -> Result<bool, blaze_expand::HostError> {
        Ok(false)
    }
    fn include(&self, _: &str, _: blaze_expand::IncludeAs) -> Result<blaze_expand::Included<'_>, blaze_expand::HostError> {
        Ok(blaze_expand::Included::Missing)
    }
    fn place(&self, _: blaze_expand::PlaceOf) -> Result<blaze_expand::Place<'_>, blaze_expand::HostError> {
        Ok(blaze_expand::Place::Number(1))
    }
    fn run_proc_macro<'a>(&self, _: &blaze_expand::MacroDefinition<'_>, _: ProcCall<'_>, _: Alloc<'a>) -> Result<Produced<'a>, blaze_expand::HostError> {
        Ok((self.0)(blaze_own::testing::heap().alloc()))
    }
}

fn forged(tokens: &str, origins: &[blaze_expand::TokenOrigin], text: &[u8], diagnostics: &[blaze_expand::ProcDiagnostic], alloc: Alloc<'static>) -> Produced<'static> {
    let tokens = lex(tokens, EDITION, alloc).required("lexes");
    let mut out = with alloc = alloc { crate::record::new_produced(tokens, Reads::new_in(alloc)) };
    for &origin in origins {
        out.origins.push(origin);
    }
    for &diagnostic in diagnostics {
        out.diagnostics.push(diagnostic);
    }
    out.text.extend_from_slice(text);
    out
}

/// Every way a host's output can point outside what the call gave: each is an error of the
/// expansion, never an index out of bounds. The input is `a b` (two tokens), no attribute.
#[test]
fn forged_proc_macro_output_is_refused_by_the_expander() {
    use blaze_expand::{ProcDiagnostic as D, ProcLevel, Text, TokenOrigin as O, Transparency};
    let cases: [(&str, fn(Alloc<'static>) -> Produced<'static>); 7] = [
        ("an input index past the input", |a| forged("x", &[O::Input(2)], b"", &[], a)),
        ("attribute arguments on a function-like call", |a| forged("x", &[O::AttrArgs(0)], b"", &[], a)),
        ("the definition's tokens", |a| forged("x", &[O::Def(0)], b"", &[], a)),
        ("fewer origins than tokens", |a| forged("x y", &[O::Made(Transparency::Transparent)], b"", &[], a)),
        ("a diagnostic's text past the text", |a| {
            forged("x", &[O::Made(Transparency::Transparent)], b"ab", &[D::Panicked { message: Text { at: 1, len: 5 } }], a)
        }),
        ("a diagnostic at an input index past the input", |a| {
            forged(
                "x",
                &[O::Made(Transparency::Transparent)],
                b"e",
                &[D::Emitted { level: ProcLevel::Error, message: Text { at: 0, len: 1 }, at: Some(O::Input(99)) }],
                a,
            )
        }),
        ("an unbalanced stream", |a| {
            let mut p = forged("x", &[O::Made(Transparency::Transparent)], b"", &[], a);
            p.tokens.push(blaze_expand::TokenKind::Close(blaze_expand::Delim::Paren), ")", blaze_expand::Ctx::root(EDITION)).required("pushed");
            p.origins.push(O::Made(Transparency::Transparent));
            p
        }),
    ];
    let key = crate::hook::crate_key("forged");
    let def = proc_def(key, "m");
    let alloc = blaze_own::testing::heap().alloc();
    let input = lex("a b", EDITION, alloc).required("lexes");
    let site = blaze_expand::CallSite { edition: EDITION, panic_edition: EDITION, ctx: blaze_expand::Ctx::root(EDITION) };
    let call = blaze_expand::Call { kind: blaze_expand::CallKind::FnLike { args: &input }, site, eager: blaze_expand::Eager::plain() };
    for (what, make) in cases {
        let result = blaze_expand::expand(&def, &call, &Forged(make), alloc);
        assert!(result.is_err(), "{what}: accepted");
    }
    // The control: a well-formed output of the same shapes is taken.
    let fine = blaze_expand::expand(&def, &call, &Forged(|a| forged("x", &[O::Input(1)], b"", &[], a)), alloc);
    assert!(fine.is_ok(), "{:?}", fine.err());
}

/// The sandbox rule: a macro sees only its own package's files.
#[test]
fn a_fetched_package_s_macro_reads_its_own_manifest_and_nothing_above_it() {
    use crate::vfs::{Filetype, Open, ROOT_FD, System};
    const MANIFEST: &[u8] = b"[package]\nname = \"reth-rpc-api\"\n[dependencies]\njsonrpsee = \"0.26\"\n";
    let files: Arc<[(String, crate::sandbox::ListedBytes)]> = Arc::from(vec![
        ("Cargo.toml".to_owned(), crate::sandbox::ListedBytes::Static(MANIFEST)),
        ("src/lib.rs".to_owned(), crate::sandbox::ListedBytes::Static(&b"//"[..])),
    ]);
    let env = PackageEnv::set_only(vec![("CARGO_MANIFEST_DIR".to_owned(), PACKAGE.to_owned())]).unwrap_or_else(|e| panic!("{e}"));
    let package = Arc::new(Package::new(Files::Listed(files), env).unwrap_or_else(|e| panic!("{e}")));
    let mut sandbox = Sandbox::new(package);
    let dir = sandbox.var("CARGO_MANIFEST_DIR").ok().flatten().required("CARGO_MANIFEST_DIR is given");
    let how = Open { dirflags: 0, oflags: 0, rights_base: 0, rights_inheriting: 0, fdflags: 0 };
    let fd = sandbox.open(ROOT_FD, format!("{dir}/Cargo.toml").as_bytes(), how).required("not stopped").required("the manifest opens");
    let mut bytes = [0; 256];
    let n = sandbox.read(fd, &mut bytes).required("not stopped").required("it reads");
    assert_eq!(&bytes[..n], MANIFEST);
    let src = sandbox.open(ROOT_FD, format!("{dir}/src").as_bytes(), how).required("not stopped").required("the folder opens");
    assert_eq!(sandbox.fd_filetype(src).required("not stopped"), Ok(Filetype::Directory));
    let above = sandbox.open(ROOT_FD, format!("{dir}/../Cargo.toml").as_bytes(), how);
    let Err(stop) = above else { panic!("a path above the package was served") };
    assert!(stop.0.contains("/package/../Cargo.toml") && stop.0.contains("outside /package"), "{}", stop.0);
    assert!(matches!(&sandbox.refused, Some((ProcLimit::Paths, _))), "{:?}", sandbox.refused);
}
