//! `blaze run` and `blaze build` as processes:
//! - `blaze run` on a clean rung: its standard output is byte-equal to the rung's `expected`, its
//!   standard error carries Cargo-style persistent status lines (`Checking`/`Finished`/`Running`,
//!   plain without ANSI when piped), `-q` / `--quiet` leaves standard error empty, and its status
//!   is the program's.
//! - `blaze build --aot-experimental` on `no_core`, `std`, multi-threaded `#[thread_local]`/`thread_local!`, and
//!   multi-package workspaces (`-p`, `--bin`, `-o`, `--workers`, `--stats`): executes the emitted
//!   standalone native binary directly with `env_clear()` (no `blaze-launcher`) and verifies its
//!   stdout, exit status, and executable permissions.

mod support;

use std::os::unix::fs::PermissionsExt as _;
use std::path::Path;
use std::process::{Command, Output, Stdio};
use std::time::{Duration, Instant};

use support::fresh_home;

/// Compare names and lengths in the owner's configured store before and after running Blaze.
/// Another concurrent Blaze invocation can also change this listing.
fn real_shared_listing() -> Vec<(String, u64)> {
    let Some(root) = support::owner_blaze_home() else { return Vec::new() };
    let store = root.join(blaze_paths::home::names::STORE);
    let entries = match std::fs::read_dir(&store) {
        Ok(entries) => entries,
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => return Vec::new(),
        Err(error) => panic!("listing {}: {error}", store.display()),
    };
    let mut listed: Vec<(String, u64)> = entries
        .map(|entry| {
            let entry = entry.unwrap_or_else(|error| panic!("reading an entry in {}: {error}", store.display()));
            let meta = entry.metadata().unwrap_or_else(|error| panic!("reading metadata for {}: {error}", entry.path().display()));
            (entry.file_name().to_string_lossy().into_owned(), meta.len())
        })
        .collect();
    listed.sort();
    listed
}

/// The rungs whose program runs clean today and prints through the C library.
/// `x0-static-05-interior-mut`: six statics, one per shape of interior mutability (and a plain
/// one), written through the child's writable data area and read back.
const CLEAN: &[&str] = &["3-hello", "front2/x0-static-05-interior-mut"];

fn secs(n: u64) -> Duration {
    Duration::from_secs(n)
}

fn utf8(bytes: &[u8]) -> &str {
    core::str::from_utf8(bytes).unwrap_or("<non-utf8>")
}

fn cleanup(path: &Path) {
    let _ = std::fs::remove_dir_all(path);
}

fn ensure_parent(path: &Path) {
    if let Some(parent) = path.parent() {
        std::fs::create_dir_all(parent).unwrap_or_else(|e| panic!("mkdir {}: {e}", parent.display()));
    }
}

fn write_file(path: &Path, text: &str) {
    ensure_parent(path);
    std::fs::write(path, text).unwrap_or_else(|e| panic!("write {}: {e}", path.display()));
}

fn copy_file(from: &Path, to: &Path) {
    ensure_parent(to);
    std::fs::copy(from, to).unwrap_or_else(|e| panic!("copy {} -> {}: {e}", from.display(), to.display()));
}

fn run_with_deadline(mut cmd: Command, label: &str, deadline: Duration) -> Output {
    cmd.stdin(Stdio::null()).stdout(Stdio::piped()).stderr(Stdio::piped());
    let mut child = cmd.spawn().unwrap_or_else(|e| panic!("{label}: failed to spawn: {e}"));
    let started = Instant::now();
    while child.try_wait().unwrap_or_else(|e| panic!("{label}: try_wait failed: {e}")).is_none() {
        if started.elapsed() > deadline {
            let _ = child.kill();
            panic!("{label}: exceeded {deadline:?} deadline");
        }
        std::thread::sleep(Duration::from_millis(5));
    }
    child.wait_with_output().unwrap_or_else(|e| panic!("{label}: wait_with_output failed: {e}"))
}

fn standalone_cmd(bin: &Path, label: &str) -> Command {
    assert!(bin.is_file(), "{label}: exported binary missing at {}", bin.display());
    let mode = std::fs::metadata(bin).expect("metadata").permissions().mode();
    assert_ne!(mode & 0o111, 0, "{label}: exported binary at {} is not executable (mode {mode:#o})", bin.display());
    let mut cmd = Command::new(bin);
    cmd.env_clear();
    cmd
}

fn run_standalone(bin: &Path, label: &str) -> Output {
    run_with_deadline(standalone_cmd(bin, label), label, secs(15))
}

fn blaze_cmd(dir: &Path, home: &Path) -> Command {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_blaze"));
    cmd.current_dir(dir)
        .env("HOME", home)
        .env_remove(blaze_paths::env_vars::BLAZE_HOME)
        .env("CARGO_HOME", home.join(".cargo"));
    cmd
}

/// `export` was renamed to `build` (1:1 with Cargo: `check`, `build`, `run`, `test`):
/// `blaze export` says so, points to `blaze build`, and exits non-zero.
#[test]
fn export_is_no_command_and_names_build() {
    let base = fresh_home("export", false);
    let output = Command::new(env!("CARGO_BIN_EXE_blaze"))
        .arg("export")
        .env("HOME", base.join("home"))
        .env_remove(blaze_paths::env_vars::BLAZE_HOME)
        .env("CARGO_HOME", base.join("home/.cargo"))
        .stdin(Stdio::null())
        .output()
        .expect("blaze starts");
    cleanup(&base);
    let said = utf8(&output.stderr);
    assert!(said.contains("error: no `export` command"), "{said}");
    assert!(said.contains("`blaze build`"), "{said}");
    assert_ne!(output.status.code(), Some(0), "{said}");
}

/// Run with `HOME` at an empty temporary folder (its toolchain shelf hard-linked in): the run
/// passes, its one store lands in that folder, and the owner's configured store lists
/// the same names and lengths before and after (read only). Expected: passes; with `HOME`
/// left to the owner's, the last assertion fails ("the temporary home's shared store").
#[test]
fn a_clean_run_prints_only_its_program() {
    let ladder = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/ladder");
    let base = fresh_home("run_output", true);
    let home = base.join("home");
    let scratch = base.join("checkouts");
    let before = real_shared_listing();
    for rung in CLEAN {
        let from = ladder.join(rung);
        let dir = scratch.join(rung);
        cleanup(&dir);
        copy_file(&from.join("Cargo.toml"), &dir.join("Cargo.toml"));
        copy_file(&from.join("src/main.rs"), &dir.join("src/main.rs"));
        let expected = std::fs::read(from.join("expected")).expect("the rung's expected");
        let stdout = expected.strip_prefix(b"status 0\nstdout\n".as_slice()).expect("expected: status 0, then stdout");
        let mut cmd = blaze_cmd(&dir, &home);
        cmd.arg("run");
        let output = run_with_deadline(cmd, rung, secs(120));
        let err = utf8(&output.stderr);
        assert_eq!(output.status.code(), Some(0), "{rung}: {err}");
        assert_eq!(utf8(&output.stdout), utf8(stdout), "{rung}: standard output");
        assert!(!err.contains('\x1b'), "{rung}: piped stderr must not emit ANSI escapes: {err:?}");
        assert!(err.contains("    Checking "), "{rung}: expected Checking status line: {err:?}");
        assert!(err.contains("    Finished "), "{rung}: expected Finished status line: {err:?}");
        assert!(err.contains("     Running `"), "{rung}: expected Running status line: {err:?}");

        let mut quiet = blaze_cmd(&dir, &home);
        quiet.args(["run", "-q"]);
        let quiet_out = run_with_deadline(quiet, rung, secs(120));
        assert_eq!(quiet_out.status.code(), Some(0), "{rung} -q: {}", utf8(&quiet_out.stderr));
        assert_eq!(utf8(&quiet_out.stdout), utf8(stdout), "{rung} -q: standard output");
        assert_eq!(utf8(&quiet_out.stderr), "", "{rung} -q: a quiet run says nothing on stderr");
    }
    assert_eq!(real_shared_listing(), before, "the owner's configured store changed while the test ran (another Blaze invocation or this test writing there)");
    assert!(home.join(blaze_paths::home::STORE).is_dir(), "the temporary home's shared store: the run kept its records there");
    cleanup(&base);
}

/// Rule 4 (blaze-ladder personality.rs): a `no_core` program built `panic = "unwind"` with no
/// `#[lang = "eh_personality"]` fn runs while no record lands (`3-hello` and
/// `x0-static-05-interior-mut` above), and the one whose `main` holds a value with a `Drop`
/// across a call that may unwind (tests/run_refused/no-routine) is refused at `main`'s record,
/// naming `main` by its path, with status 125 (not run). A parent that refused at the start
/// fails the clean test above; one that placed the record fails here (the child's own
/// `EhError::NoPersonality` names no fn).
#[test]
fn a_landing_record_with_no_routine_is_refused_naming_its_fn() {
    let from = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/run_refused/no-routine");
    let base = fresh_home("run_refused", true);
    let home = base.join("home");
    let dir = base.join("checkouts/no-routine");
    cleanup(&dir);
    copy_file(&from.join("Cargo.toml"), &dir.join("Cargo.toml"));
    copy_file(&from.join("src/main.rs"), &dir.join("src/main.rs"));
    let mut cmd = blaze_cmd(&dir, &home);
    cmd.arg("run");
    let output = run_with_deadline(cmd, "no-routine", secs(120));
    let said = utf8(&output.stderr);
    assert_eq!(output.status.code(), Some(125), "{said}");
    assert!(said.contains("::main`") && said.contains("eh_personality"), "the refusal does not name `main` and the missing routine: {said}");
    assert_eq!(utf8(&output.stdout), "", "a refused program printed");
    println!("run output: no routine, a landing record refused: {said}");
    cleanup(&base);
}

#[test]
fn export_no_core_c_main_runs_standalone() {
    let ladder = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/ladder/3-hello");
    let base = fresh_home("export_no_core", true);
    let home = base.join("home");
    let dir = base.join("checkouts/3-hello");
    copy_file(&ladder.join("Cargo.toml"), &dir.join("Cargo.toml"));
    copy_file(&ladder.join("src/main.rs"), &dir.join("src/main.rs"));

    let mut cmd = blaze_cmd(&dir, &home);
    cmd.args(["build", "--aot-experimental", "-o", "out/hello-standalone"]);
    let built = run_with_deadline(cmd, "blaze build --aot-experimental 3-hello", secs(120));
    assert_eq!(built.status.code(), Some(0), "stdout: {}\nstderr: {}", utf8(&built.stdout), utf8(&built.stderr));
    assert!(utf8(&built.stdout).contains("built out/hello-standalone"), "unexpected summary: {}", utf8(&built.stdout));

    // Also test `--aot-experimental --release` and prove both run after the CAS store is removed.
    let mut cmd2 = blaze_cmd(&dir, &home);
    cmd2.args(["build", "--aot-experimental", "--release", "-o", "out/hello-standalone-flag"]);
    let built2 = run_with_deadline(cmd2, "blaze build --aot-experimental --release 3-hello", secs(120));
    assert_eq!(built2.status.code(), Some(0), "stdout: {}\nstderr: {}", utf8(&built2.stdout), utf8(&built2.stderr));

    let _ = std::fs::remove_dir_all(home.join(blaze_paths::home::STORE));
    let ran = run_standalone(&dir.join("out/hello-standalone"), "run hello-standalone");
    assert_eq!(ran.status.code(), Some(0), "stderr: {}", utf8(&ran.stderr));
    assert_eq!(utf8(&ran.stdout), "hello\n");

    let ran2 = run_standalone(&dir.join("out/hello-standalone-flag"), "run hello-standalone-flag");
    assert_eq!(ran2.status.code(), Some(0), "stderr: {}", utf8(&ran2.stderr));
    assert_eq!(utf8(&ran2.stdout), "hello\n");
    cleanup(&base);
}

#[test]
fn build_three_targets_reuses_outlines_and_matches_solo_artifacts() {
    const TARGETS: [&str; 3] = ["aarch64-unknown-linux-gnu", "x86_64-unknown-linux-gnu", "aarch64-apple-darwin"];
    const FILES: usize = 2;
    let base = fresh_home("build_three_targets", true);
    let solo = fresh_home("build_three_targets_solo", true);
    let home = base.join("home");
    let solo_home = solo.join("home");
    let dir = base.join("checkout");
    write_file(
        &dir.join("Cargo.toml"),
        "[package]\nname = \"target-identity\"\nversion = \"0.1.0\"\nedition = \"2024\"\n[profile.dev]\noverflow-checks = false\n",
    );
    write_file(
        &dir.join("src/main.rs"),
        r#"#![feature(no_core, lang_items)]
#![no_core]
#![no_main]
#[lang = "sized"] trait Sized {}
#[lang = "copy"] trait Copy {}
mod identity;
#[unsafe(no_mangle)]
pub extern "C" fn main() -> i32 { identity::code() }
"#,
    );
    write_file(
        &dir.join("src/identity.rs"),
        r#"#[cfg(target_arch = "x86_64")]
pub fn code() -> i32 { 13 }
#[cfg(all(target_arch = "aarch64", target_os = "linux"))]
pub fn code() -> i32 { 17 }
#[cfg(all(target_arch = "aarch64", target_os = "macos"))]
pub fn code() -> i32 { 19 }
"#,
    );
    let mut batched = blaze_cmd(&dir, &home);
    batched.args(["build", "--aot-experimental", "--out-dir", "multi", "--stats"]);
    for target in TARGETS {
        batched.args(["--target", target]);
    }
    let output = run_with_deadline(batched, "multi-target build", secs(240));
    let stderr = utf8(&output.stderr);
    assert_eq!(output.status.code(), Some(0), "{}\n{stderr}", utf8(&output.stdout));
    let profile = std::fs::read_to_string(dir.join(blaze_paths::checkout::PROFILE)).expect("multi-target profile");
    for (key, value) in [
        ("multi_target_count", TARGETS.len()),
        ("multi_target_source_reads", FILES),
        ("multi_target_shared_zir_hits", (TARGETS.len() - 1) * FILES),
    ] {
        let expected = format!("{key}={value}");
        assert!(stderr.split_whitespace().any(|field| field == expected), "{expected} missing from {stderr}");
        assert!(profile.split_whitespace().any(|field| field == expected), "{expected} missing from {profile}");
    }

    for target in TARGETS {
        let mut single = blaze_cmd(&dir, &solo_home);
        single.args(["build", "--aot-experimental", "--target", target, "-o", "solo/bin"]);
        let output = run_with_deadline(single, target, secs(120));
        assert_eq!(output.status.code(), Some(0), "{target}: {}\n{}", utf8(&output.stdout), utf8(&output.stderr));
        let batch_bytes = std::fs::read(dir.join("multi").join(target).join("target-identity")).expect("multi-target artifact");
        let solo_bytes = std::fs::read(dir.join("solo/bin")).expect("solo artifact");
        assert!(batch_bytes == solo_bytes, "multi-target and solo {target} artifacts differ");
    }
    cleanup(&base);
    cleanup(&solo);
}

#[test]
fn export_std_rust_binary_runs_standalone() {
    let base = fresh_home("export_std_main", true);
    let home = base.join("home");
    let dir = base.join("checkouts/hello-std");
    write_file(&dir.join("Cargo.toml"), "[package]\nname = \"hello-std\"\nversion = \"0.1.0\"\nedition = \"2024\"\n");
    write_file(
        &dir.join("src/main.rs"),
        "use std::process::ExitCode;\n\nfn main() -> ExitCode {\n    println!(\"exported std hello {}\", 20 + 22);\n    ExitCode::from(42)\n}\n",
    );

    let mut cmd = blaze_cmd(&dir, &home);
    cmd.args(["build", "--aot-experimental"]);
    let built = run_with_deadline(cmd, "blaze build --aot-experimental hello-std", secs(240));
    assert_eq!(built.status.code(), Some(0), "stdout: {}\nstderr: {}", utf8(&built.stdout), utf8(&built.stderr));

    let ran = run_standalone(&dir.join("hello-std"), "run hello-std");
    assert_eq!(ran.status.code(), Some(42), "stderr: {}", utf8(&ran.stderr));
    assert_eq!(utf8(&ran.stdout), "exported std hello 42\n");
    cleanup(&base);
}

#[test]
fn export_tls_program_runs_standalone() {
    let base = fresh_home("export_tls", true);
    let home = base.join("home");
    let dir = base.join("checkouts/tls-app");
    write_file(&dir.join("Cargo.toml"), "[package]\nname = \"tls-app\"\nversion = \"0.1.0\"\nedition = \"2024\"\n");
    write_file(
        &dir.join("src/main.rs"),
        r#"#![feature(thread_local)]

use std::cell::Cell;
use std::ffi::c_void;
use std::process::ExitCode;
use std::sync::atomic::{AtomicUsize, Ordering};

#[thread_local]
static RAW_TLS: Cell<u32> = Cell::new(10);

static DROPS: AtomicUsize = AtomicUsize::new(0);

struct DropGuard;
impl Drop for DropGuard {
    fn drop(&mut self) {
        DROPS.fetch_add(1, Ordering::SeqCst);
    }
}

thread_local! {
    static COUNT: Cell<u32> = const { Cell::new(1) };
    static GUARD: DropGuard = DropGuard;
}

#[repr(C)]
struct ChildOut {
    raw_start: u32,
    raw_end: u32,
    count_start: u32,
    count_end: u32,
}

unsafe extern "C" {
    fn pthread_create(
        thread: *mut usize,
        attr: *const c_void,
        start: extern "C" fn(*mut c_void) -> *mut c_void,
        arg: *mut c_void,
    ) -> i32;
    fn pthread_join(thread: usize, retval: *mut *mut c_void) -> i32;
}

extern "C" fn worker(arg: *mut c_void) -> *mut c_void {
    let raw_start = RAW_TLS.get();
    let count_start = COUNT.get();
    RAW_TLS.set(raw_start + 100);
    COUNT.set(count_start + 20);
    GUARD.with(|_| {});
    // SAFETY: main passes its initialized ChildOut exclusively to this worker until join.
    unsafe {
        let out = &mut *(arg as *mut ChildOut);
        out.raw_start = raw_start;
        out.raw_end = RAW_TLS.get();
        out.count_start = count_start;
        out.count_end = COUNT.get();
    }
    std::ptr::null_mut()
}

fn main() -> ExitCode {
    RAW_TLS.set(RAW_TLS.get() + 5);
    COUNT.set(COUNT.get() + 6);
    let mut child = ChildOut { raw_start: 0, raw_end: 0, count_start: 0, count_end: 0 };
    let mut tid: usize = 0;
    // SAFETY: tid is writable, null selects default attributes, and child stays
    // live and untouched by main until it joins the worker.
    let rc = unsafe {
        pthread_create(&mut tid, std::ptr::null(), worker, (&mut child as *mut ChildOut).cast::<c_void>())
    };
    assert_eq!(rc, 0);
    // SAFETY: successful creation gave us this joinable thread. We discard its return value.
    let jrc = unsafe { pthread_join(tid, std::ptr::null_mut()) };
    if jrc != 0 {
        // The worker may still hold a pointer into this frame.
        std::process::abort();
    }
    println!(
        "main=({},{}) child=({},{},{},{}) drops={}",
        RAW_TLS.get(),
        COUNT.get(),
        child.raw_start,
        child.raw_end,
        child.count_start,
        child.count_end,
        DROPS.load(Ordering::SeqCst),
    );
    ExitCode::from(7)
}
"#,
    );

    let out_bin = base.join("tls-standalone");
    let mut cmd = blaze_cmd(&dir, &home);
    cmd.args(["build", "--aot-experimental", "-o"]).arg(&out_bin);
    let built = run_with_deadline(cmd, "blaze build --aot-experimental tls-app", secs(240));
    assert_eq!(built.status.code(), Some(0), "stdout: {}\nstderr: {}", utf8(&built.stdout), utf8(&built.stderr));
    assert!(utf8(&built.stdout).contains("tls"), "expected TLS count in summary: {}", utf8(&built.stdout));

    let ran = run_standalone(&out_bin, "run tls-standalone");
    assert_eq!(ran.status.code(), Some(7), "stderr: {}", utf8(&ran.stderr));
    assert_eq!(utf8(&ran.stdout), "main=(15,7) child=(10,110,1,21) drops=1\n");
    cleanup(&base);
}

#[test]
fn export_workspace_selects_package_bin_output_and_stats() {
    let base = fresh_home("export_workspace", true);
    let home = base.join("home");
    let ws = base.join("ws");
    write_file(&ws.join("Cargo.toml"), "[workspace]\nmembers = [\"crates/alpha\", \"crates/beta\"]\nresolver = \"2\"\n");
    write_file(
        &ws.join("crates/alpha/Cargo.toml"),
        "[package]\nname = \"alpha\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\n[[bin]]\nname = \"first\"\npath = \"src/bin/first.rs\"\n\n[[bin]]\nname = \"second\"\npath = \"src/bin/second.rs\"\n",
    );
    write_file(&ws.join("crates/alpha/src/bin/first.rs"), "fn main() { println!(\"from-first\"); }\n");
    write_file(&ws.join("crates/alpha/src/bin/second.rs"), "fn main() { println!(\"from-second\"); }\n");
    write_file(&ws.join("crates/beta/Cargo.toml"), "[package]\nname = \"beta\"\nversion = \"0.1.0\"\nedition = \"2024\"\n");
    write_file(&ws.join("crates/beta/src/main.rs"), "fn main() { println!(\"from-beta\"); }\n");

    let out_bin = base.join("out-dir/second-bin");
    let mut cmd = blaze_cmd(&base, &home);
    cmd.args(["build", "--aot-experimental", "ws", "-p", "alpha", "--bin", "second", "-o"]).arg(&out_bin).args(["--workers", "2", "--stats"]);
    let built = run_with_deadline(cmd, "blaze build --aot-experimental ws -p alpha --bin second", secs(240));
    assert_eq!(built.status.code(), Some(0), "stdout: {}\nstderr: {}", utf8(&built.stdout), utf8(&built.stderr));
    assert!(utf8(&built.stderr).contains("build stats:"), "expected --stats line on stderr: {}", utf8(&built.stderr));

    let ran = run_standalone(&out_bin, "run second-bin");
    assert_eq!(ran.status.code(), Some(0), "stderr: {}", utf8(&ran.stderr));
    assert_eq!(utf8(&ran.stdout), "from-second\n");
    cleanup(&base);
}

#[test]
fn build_default_jit_runs_forwards_argv_exit_code_current_exe_and_rebuilds_on_edit() {
    let base = fresh_home("build_default_jit", true);
    let home = base.join("home");
    let dir = base.join("checkouts/jit-app");
    write_file(&dir.join("Cargo.toml"), "[package]\nname = \"jit-app\"\nversion = \"0.1.0\"\nedition = \"2024\"\n");
    write_file(
        &dir.join("src/main.rs"),
        r#"use std::process::ExitCode;

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().collect();
    let exe = std::env::current_exe().map(|p| p.display().to_string()).unwrap_or_default();
    println!("jit v1 args={:?} exe_ok={}", &args[1..], exe.ends_with("/jit-app-out"));
    ExitCode::from(42)
}
"#,
    );

    let out_bin = base.join("out/jit-app-out");
    let mut cmd = blaze_cmd(&dir, &home);
    cmd.args(["build", "-o"]).arg(&out_bin).arg("--stats");
    let built = run_with_deadline(cmd, "default blaze build cold", secs(180));
    assert_eq!(built.status.code(), Some(0), "stdout: {}\nstderr: {}", utf8(&built.stdout), utf8(&built.stderr));
    assert!(utf8(&built.stdout).contains("jit-on-call"), "expected jit-on-call summary: {}", utf8(&built.stdout));
    assert!(utf8(&built.stderr).contains("mode=jit-on-call"), "expected jit stats: {}", utf8(&built.stderr));

    // No-op rebuild hits fast path without rewriting the launcher binary.
    let mut noop = blaze_cmd(&dir, &home);
    noop.args(["build", "-o"]).arg(&out_bin);
    let noop_out = run_with_deadline(noop, "default blaze build no-op", secs(60));
    assert_eq!(noop_out.status.code(), Some(0), "stderr: {}", utf8(&noop_out.stderr));
    assert!(utf8(&noop_out.stdout).contains("unchanged"), "expected unchanged summary: {}", utf8(&noop_out.stdout));

    // Direct execution forwards argv (including `--viewer`, which blaze-launcher must not hijack),
    // sets current_exe() to the built binary, keeps stderr clean, and returns exit code 42.
    let mut run1 = Command::new(&out_bin);
    run1.args(["--viewer", "alpha", "beta"]);
    let ran1 = run_with_deadline(run1, "run jit-app-out cold JIT", secs(120));
    assert_eq!(ran1.status.code(), Some(42), "stderr: {}", utf8(&ran1.stderr));
    assert_eq!(utf8(&ran1.stdout), "jit v1 args=[\"--viewer\", \"alpha\", \"beta\"] exe_ok=true\n");
    assert_eq!(utf8(&ran1.stderr), "", "expected clean stderr from JIT-built binary");

    // Second execution with completely cleared environment (`env_clear()`) still runs from the
    // embedded store home + SDK root and warm start-list.
    let mut run2 = Command::new(&out_bin);
    run2.env_clear().args(["--open-explore", "gamma"]);
    let ran2 = run_with_deadline(run2, "run jit-app-out warm env_clear", secs(60));
    assert_eq!(ran2.status.code(), Some(42), "stderr: {}", utf8(&ran2.stderr));
    assert_eq!(utf8(&ran2.stdout), "jit v1 args=[\"--open-explore\", \"gamma\"] exe_ok=true\n");
    assert_eq!(utf8(&ran2.stderr), "", "expected clean stderr on env_clear warm run");

    // 1-line body edit: rebuild updates the embedded manifest cert and re-running prints v2.
    write_file(
        &dir.join("src/main.rs"),
        r#"use std::process::ExitCode;

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().collect();
    let exe = std::env::current_exe().map(|p| p.display().to_string()).unwrap_or_default();
    println!("jit v2 args={:?} exe_ok={}", &args[1..], exe.ends_with("/jit-app-out"));
    ExitCode::from(17)
}
"#,
    );
    let mut rebuild = blaze_cmd(&dir, &home);
    rebuild.args(["build", "-o"]).arg(&out_bin);
    let rebuilt = run_with_deadline(rebuild, "default blaze build after 1-line edit", secs(60));
    assert_eq!(rebuilt.status.code(), Some(0), "stderr: {}", utf8(&rebuilt.stderr));
    assert!(!utf8(&rebuilt.stdout).contains("unchanged"), "edited build must update manifest: {}", utf8(&rebuilt.stdout));

    let mut run3 = Command::new(&out_bin);
    run3.arg("edited");
    let ran3 = run_with_deadline(run3, "run jit-app-out after edit", secs(120));
    assert_eq!(ran3.status.code(), Some(17), "stderr: {}", utf8(&ran3.stderr));
    assert_eq!(utf8(&ran3.stdout), "jit v2 args=[\"edited\"] exe_ok=true\n");
    cleanup(&base);
}

#[test]
fn build_default_jit_refuses_compile_error_without_emitting_binary() {
    let base = fresh_home("build_default_jit_err", true);
    let home = base.join("home");
    let dir = base.join("checkouts/broken-app");
    write_file(&dir.join("Cargo.toml"), "[package]\nname = \"broken-app\"\nversion = \"0.1.0\"\nedition = \"2024\"\n");
    write_file(&dir.join("src/main.rs"), "fn main() { let x: u32 = \"not a number\"; println!(\"{x}\"); }\n");

    let out_bin = base.join("out/broken-app");
    let mut cmd = blaze_cmd(&dir, &home);
    cmd.args(["build", "-o"]).arg(&out_bin);
    let built = run_with_deadline(cmd, "default blaze build on type error", secs(120));
    assert_ne!(built.status.code(), Some(0), "compile error must fail blaze build");
    assert!(!out_bin.exists(), "compile error must not emit an executable at {}", out_bin.display());
    cleanup(&base);
}

mod bundled_jit_runs_with_no_checkout_store_or_launcher_on_path {
    use super::build_and_run_bundle;

    #[test]
    fn kind_process() {
        build_and_run_bundle();
    }
}

fn build_and_run_bundle() {
    use std::os::unix::process::CommandExt as _;

    let ladder = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/ladder/3-hello");
    let base = fresh_home("build_jit_bundle", true);
    let dir = base.join("checkout");
    copy_file(&ladder.join("Cargo.toml"), &dir.join("Cargo.toml"));
    write_file(
        &dir.join("src/main.rs"),
        r#"#![feature(no_core, lang_items)]
#![no_core]
#![no_main]

#[lang = "sized"]
trait Sized {}

#[lang = "copy"]
trait Copy {}

unsafe extern "C" {
    fn write(fd: i32, buf: *const u8, len: usize) -> isize;
}

#[unsafe(no_mangle)]
pub extern "C" fn main(argc: i32, argv: *const *const u8) -> i32 {
    // SAFETY: the harness supplies argv[0] as "guest" (five bytes), and the
    // greeting literal has six readable bytes. Neither buffer escapes write.
    unsafe {
        write(1, b"hello\n" as *const u8, 6);
        write(1, *argv, 5);
    }
    argc
}
"#,
    );

    let executable = base.join("dist/hello");
    let mut build = blaze_cmd(&dir, &base.join("home"));
    build.args(["build", "--bundle=all", "--stats", "-o"]).arg(&executable);
    let built = run_with_deadline(build, "blaze build --bundle", secs(120));
    let stderr = utf8(&built.stderr);
    assert!(built.status.code() == Some(0), "expected exit code 0, got {:?}; stderr: {stderr}", built.status.code());
    assert!(utf8(&built.stdout).contains("(JIT bundle,"), "{}", utf8(&built.stdout));
    assert!(!stderr.contains("link phases:"), "{stderr}");
    cleanup(&dir);
    cleanup(&base.join("home"));

    let isolated = base.join("empty");
    let standalone = isolated.join("hello");
    copy_file(&executable, &standalone);
    let mut run = standalone_cmd(&standalone, "standalone bundle");
    run.current_dir(&isolated)
        .env("PATH", "")
        .env(blaze_paths::env_vars::BLAZE_HOME, &isolated)
        .arg0("guest")
        .args(["--viewer", "--open-explore"]);
    let ran = run_with_deadline(run, "standalone bundle", secs(15));
    assert!(ran.status.code() == Some(3), "expected exit code 3, got {:?}; stderr: {}", ran.status.code(), utf8(&ran.stderr));
    assert!(&ran.stdout == b"hello\nguest", "expected stdout hello\\nguest, got {:?}", utf8(&ran.stdout));
    assert!(!isolated.join(blaze_paths::home::names::STORE).exists());
    cleanup(&base);
}

#[test]
fn build_and_run_hot_bundle() {
    use blaze_export::bundle::LocateError;
    use blaze_launch::{BUNDLE_HOT_IMAGE_FLAG, STUB_SLOT_MAGIC, STUB_SLOT_PATCHED, STUB_SLOT_SIZE, STUB_SLOT_UNPATCHED_HEADER};

    let ladder = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/ladder/3-hello");
    let base = fresh_home("build_jit_bundle_hot", true);
    let dir = base.join("checkout");
    let home = base.join("home");
    copy_file(&ladder.join("Cargo.toml"), &dir.join("Cargo.toml"));
    write_file(
        &dir.join("src/main.rs"),
        r#"#![feature(no_core, lang_items)]
#![no_core]
#![no_main]

#[lang = "sized"]
trait Sized {}

#[lang = "copy"]
trait Copy {}

unsafe extern "C" {
    fn write(fd: i32, buf: *const u8, len: usize) -> isize;
}

#[inline(never)]
fn cold() -> i32 {
    // SAFETY: the static byte string contains exactly five readable bytes.
    unsafe { write(1, b"cold\n" as *const u8, 5); }
    42
}

#[inline(never)]
fn second() -> i32 { cold() }

#[inline(never)]
fn first() -> i32 { second() }

#[unsafe(no_mangle)]
pub extern "C" fn main(argc: i32, _: *const *const u8) -> i32 {
    match argc {
        1 => {
            // SAFETY: the static byte string contains exactly four readable bytes.
            unsafe { write(1, b"hot\n" as *const u8, 4); }
            0
        }
        _ => first(),
    }
}
"#,
    );

    let isolated = base.join("isolated");
    let executable = isolated.join("hello");
    ensure_parent(&executable);
    let mut build = blaze_cmd(&dir, &home);
    build.args(["build", "--bundle=hot", "--stats", "-o"]).arg(&executable);
    let built = run_with_deadline(build, "blaze build --bundle=hot", secs(120));
    assert_eq!(built.status.code(), Some(0), "stderr: {}", utf8(&built.stderr));
    assert!(!utf8(&built.stderr).contains("mode=jit-exec"));

    let file = std::fs::read(&executable).expect("read bundled executable");
    let trailer = blaze_export::bundle::locate(file.len() as u64, true, |offset, out| {
        let at = usize::try_from(offset).map_err(|_| "offset does not fit usize")?;
        let src = file.get(at..).and_then(|tail| tail.get(..out.len())).ok_or("read past executable")?;
        out.copy_from_slice(src);
        Ok::<(), &str>(())
    })
    .unwrap_or_else(|error| match error {
        LocateError::Read(reason) => panic!("read BZBUNDL1 trailer: {reason}"),
        LocateError::Format(reason) => panic!("invalid BZBUNDL1 trailer: {reason:?}"),
    })
    .expect("locate BZBUNDL1 trailer");
    let payload_start = trailer.payload_offset as usize;
    let payload = &file[payload_start..payload_start + trailer.payload_len as usize];
    trailer.verify(payload).expect("verify BZBUNDL1 payload");
    let archive = blaze_launch::bundle_archive::BundleArchiveView::decode(payload).expect("decode BZBA01");
    let image = archive.boot_image();
    let view = blaze_launch_rt::bzex::BzexView::verify(image).expect("verify embedded boot graph");
    assert_ne!(view.header.flags & BUNDLE_HOT_IMAGE_FLAG, 0);
    assert_eq!(view.slot(0).symbol, view.header.entry_symbol, "entry symbol must occupy slot 0");
    assert_ne!(view.slot(0).code_off, u32::MAX, "entry slot must be placed");
    let mut cold_slots = (0..view.slot_count()).map(|i| view.slot(i)).filter(|slot| slot.code_off == u32::MAX);
    let cold_symbol = cold_slots.next().expect("cold slot").symbol;
    assert!(cold_slots.next().is_none(), "fixture has exactly one function beyond the fallback entry spine");

    let launcher = &file[..payload_start];
    assert!(launcher.windows(32).enumerate().any(|(at, header)| {
        header == STUB_SLOT_UNPATCHED_HEADER
            && launcher.get(at + 32..at + STUB_SLOT_SIZE).map_or(false, |rest| rest.iter().all(|&b| b == 0))
    }), "launcher must retain its unpatched stub slot");
    assert!(!launcher.windows(32).any(|header| {
        &header[..16] == STUB_SLOT_MAGIC && &header[16..] == STUB_SLOT_PATCHED
    }), "launcher must carry no patched stub slot");

    cleanup(&dir);
    cleanup(&home);
    let command = || {
        let mut run = standalone_cmd(&executable, "standalone hot bundle");
        run.current_dir(&isolated)
            .env("HOME", &isolated)
            .env("PATH", "")
            .env(blaze_paths::env_vars::BLAZE_HOME, &isolated)
            .env("BLAZE_VERIFY_BUNDLE", "1");
        run
    };
    let hot = run_with_deadline(command(), "standalone hot bundle / hot path", secs(15));
    assert_eq!(hot.status.code(), Some(0), "stderr: {}", utf8(&hot.stderr));
    assert_eq!(hot.stdout, b"hot\n");

    let mut call_cold = command();
    call_cold.arg("cold");
    let cold = run_with_deadline(call_cold, "standalone hot bundle / cold path", secs(15));
    assert_eq!(cold.status.code(), Some(127), "stderr: {}", utf8(&cold.stderr));
    assert!(cold.stdout.is_empty());
    let symbol_hex = blaze_hex::encode_array::<32, 64>(&cold_symbol);
    let diagnostic = format!("blaze: hot bundle called unbundled function {}; rebuild with --bundle=all", utf8(&symbol_hex));
    assert!(utf8(&cold.stderr).lines().any(|line| line == diagnostic), "stderr: {}", utf8(&cold.stderr));
    assert!(!isolated.join(blaze_paths::home::names::STORE).exists());
    cleanup(&base);
}

#[test]
fn build_default_jit_compile_all_walks_without_aot_link_and_runs_launcher() {
    let ladder = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/ladder/3-hello");
    let base = fresh_home("build_jit_compile_all", true);
    let home = base.join("home");
    let dir = base.join("checkouts/3-hello");
    copy_file(&ladder.join("Cargo.toml"), &dir.join("Cargo.toml"));
    copy_file(&ladder.join("src/main.rs"), &dir.join("src/main.rs"));

    let out_bin = base.join("out/hello-jit-compile-all");
    let mut cmd = blaze_cmd(&dir, &home);
    cmd.args(["build", "--compile-all", "--stats", "-o"]).arg(&out_bin);
    let built = run_with_deadline(cmd, "blaze build --compile-all 3-hello", secs(120));
    let stdout = utf8(&built.stdout);
    let stderr = utf8(&built.stderr);
    assert_eq!(built.status.code(), Some(0), "stdout: {stdout}\nstderr: {stderr}");
    assert!(stdout.contains("jit-on-call"), "expected JIT launcher summary without --aot-experimental: {stdout}");
    assert!(stderr.contains("mode=jit-on-call"), "expected jit-on-call stats: {stderr}");
    assert!(stderr.contains("stubs=0"), "expected zero stubs reported in stats: {stderr}");
    assert!(!stderr.contains("lto phases:"), "default --compile-all must run zero ThinLTO: {stderr}");
    assert!(!stderr.contains("link phases:"), "default --compile-all must run zero AOT linking: {stderr}");
    assert!(out_bin.is_file(), "JIT launcher missing at {}", out_bin.display());
    let mode = std::fs::metadata(&out_bin).expect("metadata").permissions().mode();
    assert_ne!(mode & 0o111, 0, "JIT launcher at {} is not executable (mode {mode:#o})", out_bin.display());
    assert!(
        !out_bin.with_file_name("hello-jit-compile-all.blaze-slots").exists(),
        "default --compile-all must not emit AOT .blaze-slots sidecar"
    );

    // Execute the emitted JIT launcher directly with a cleared environment.
    let mut run_cmd = Command::new(&out_bin);
    run_cmd.env_clear();
    let ran = run_with_deadline(run_cmd, "run hello-jit-compile-all", secs(60));
    assert_eq!(ran.status.code(), Some(0), "stderr: {}", utf8(&ran.stderr));
    assert_eq!(utf8(&ran.stdout), "hello\n");

    // `blaze build --compile-all --aot-experimental` is refused cleanly (zero overlap/aliases).
    let mut conflict = blaze_cmd(&dir, &home);
    conflict.args(["build", "--compile-all", "--aot-experimental"]);
    let conflicted = run_with_deadline(conflict, "blaze build --compile-all --aot-experimental", secs(60));
    let conflict_err = utf8(&conflicted.stderr);
    assert_ne!(
        conflicted.status.code(),
        Some(0),
        "blaze build --compile-all --aot-experimental must fail: {conflict_err}"
    );
    assert!(
        conflict_err.contains("--compile-all") && conflict_err.contains("--aot-experimental"),
        "unexpected conflict refusal: {conflict_err}"
    );

    // `blaze check --compile-all` is rejected by the option parser before `check` runs.
    let mut chk = blaze_cmd(&dir, &home);
    chk.args(["check", "--compile-all"]);
    let checked = run_with_deadline(chk, "blaze check --compile-all", secs(60));
    let chk_err = utf8(&checked.stderr);
    assert_ne!(checked.status.code(), Some(0), "blaze check --compile-all must fail: {chk_err}");
    assert!(chk_err.contains("unknown option `--compile-all`"), "unexpected refusal: {chk_err}");

    cleanup(&base);
}
