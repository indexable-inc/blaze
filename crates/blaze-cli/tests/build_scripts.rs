//! `blaze check` runs a workspace member's build script as a `Script` task and its crate reads
//! the run (decision D115; docs/plan/design/drive.md "Build scripts in the command").
//!
//! MOVE: /Volumes/Projects/blaze-int-1112-notes/staging/blaze-cli/tests/build_scripts.rs ->
//! crates/blaze-cli/tests/build_scripts.rs (after the D115 batch: drive/proc-macro/cli d115-1,
//! scope/world/cli d115-2, proc-macro/cli d115-4).
//!
//! The fixture is one member, `app`, with a `build.rs` and `src/main.rs`. Cargo's rule (The
//! Cargo Book, "Build Scripts"): a package with a `build.rs` at its root runs it before
//! building, and the script's `cargo::rustc-cfg=KEY` line "enables the given config option" for
//! the package's own crates. The Rust Reference, "Conditional compilation": an item under
//! `#[cfg(KEY)]` exists exactly when that option is set.
//!
//! The script's module is written here byte by byte (no rustc, rule 1): a WASI command whose
//! `_start` writes `cargo:rustc-cfg=from_script\n` to standard output, and its record is put in
//! the home's module store (`<home>/.blaze/build-script/modules/<dir>/{identity,module.wasm}`,
//! found by blaze-proc-macro script_unit.rs `module_of` by name, version and features). The
//! module reads no file, so the run is not a hole (scripts.rs `run`).
//!
//! Expected (`lanecheck.sh blaze-cli test '--test build_scripts'`):
//! "test blaze-cli: exit 0; 2 passed, 0 failed".
//! - `a_scripts_cfg_reaches_a_cfg_item`. Control: in blaze-world script.rs `joined`, drop
//!   `cfg.extend(outputs.cfgs())`. It then fails with "the script's cfg did not reach
//!   #[cfg(from_script)]".
//! - `a_failed_script_is_a_finding_naming_it_and_its_unit` (no module in the store). Control:
//!   none needed for the script's line: the failure words are the run's own. The UNIT line
//!   ("not checked because the build script `build.rs` of crate `app` failed: crate `app`") comes
//!   with wiring d115-5 (blaze-cli not_checked.rs). Control: without d115-5's main.rs blocks the
//!   old count line is printed and the test fails with "the unit whose script failed is not
//!   named as not checked".

mod support;

use std::fs::File;
use std::path::Path;
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

use support::fresh_home;

/// One `blaze check` of the one small member; a hang is a bug (rule 18).
const DEADLINE: Duration = Duration::from_secs(300);
const REAP: Duration = Duration::from_secs(10);

const MAIN: &str = "#[cfg(from_script)]\nfn made() {}\n\nfn main() {\n    made();\n}\n";
const BUILD: &str = "fn main() {\n    println!(\"cargo:rustc-cfg=from_script\");\n}\n";
/// The line the module writes.
const LINE: &[u8] = b"cargo:rustc-cfg=from_script\n";

fn workspace(dir: &Path) {
    let files: [(&str, &str); 5] = [
        ("Cargo.toml", "[workspace]\nmembers = [\"app\"]\nresolver = \"2\"\n"),
        ("Cargo.lock", "version = 4\n\n[[package]]\nname = \"app\"\nversion = \"0.1.0\"\n"),
        ("app/Cargo.toml", "[package]\nname = \"app\"\nversion = \"0.1.0\"\nedition = \"2021\"\n"),
        ("app/build.rs", BUILD),
        ("app/src/main.rs", MAIN),
    ];
    for (path, text) in files {
        let at = dir.join(path);
        std::fs::create_dir_all(at.parent().expect("a file's folder")).unwrap_or_else(|error| panic!("making the folder of {}: {error}", at.display()));
        std::fs::write(&at, text).unwrap_or_else(|error| panic!("writing {}: {error}", at.display()));
    }
}

/// The native module record of `app 0.1.0` with no features in `home`'s module store.
fn put_module(home: &Path, app_dir: &Path) {
    use std::os::unix::fs::PermissionsExt as _;
    let record = home.join(blaze_paths::home::BUILD_SCRIPT_MODULES).join("app-0.1.0-test");
    std::fs::create_dir_all(&record).unwrap_or_else(|error| panic!("making {}: {error}", record.display()));
    let files = blaze_proc_macro::script_unit::script_files_digest(app_dir, "build.rs").expect("script files digest");
    let host = if cfg!(target_os = "macos") {
        "aarch64-apple-darwin"
    } else {
        "aarch64-unknown-linux-gnu"
    };
    let identity = format!(
        "{}\nname app\nversion 0.1.0\nfeatures \ntarget {host}\nfiles {files}\nbuilder test\n",
        blaze_proc_macro::script_unit::NATIVE_BOOTSTRAP_HEADER,
    );
    std::fs::write(record.join("identity"), identity).expect("the module's identity");
    let bytes = format!("#!/bin/sh\nprintf '{}'\n", std::str::from_utf8(LINE).expect("utf-8")).into_bytes();
    let digest = blaze_hex::Hex(&blaze_sha256::digest(&bytes)).to_string();
    std::fs::write(record.join("bin-sha256"), format!("{digest}\n")).expect("the module's digest");
    let script_path = record.join("script.bin");
    std::fs::write(&script_path, bytes).expect("the module's bytes");
    std::fs::set_permissions(&script_path, std::fs::Permissions::from_mode(0o755)).expect("chmod script.bin");
}

/// `blaze check` in `dir` with the home `home`: whether it exited 0, and its output.
fn check(dir: &Path, home: &Path) -> (bool, String) {
    run(dir, home, "check")
}

/// `blaze <word>` in `dir` with the home `home`: whether it exited 0, and its output.
fn run(dir: &Path, home: &Path, word: &str) -> (bool, String) {
    let (_, ok, said) = run_with_args(dir, home, word, &[]);
    (ok, said)
}

/// The pid also names this command's jobserver FIFO.
fn run_with_args(dir: &Path, home: &Path, word: &str, args: &[&str]) -> (u32, bool, String) {
    let said = dir.with_extension(word);
    let file = File::create(&said).unwrap_or_else(|error| panic!("making {}: {error}", said.display()));
    let file_err = file.try_clone().expect("the output file, twice");
    let mut child = Command::new(env!("CARGO_BIN_EXE_blaze"))
        .arg(word)
        .args(args)
        .current_dir(dir)
        .env("HOME", home)
        .env("CARGO_HOME", home.join(".cargo"))
        .env("PWD", dir)
        .env_remove("SDKROOT")
        .stdin(Stdio::null())
        .stdout(Stdio::from(file))
        .stderr(Stdio::from(file_err))
        .spawn()
        .expect("blaze starts");
    let pid = child.id();
    let started = Instant::now();
    // Waiting for: `blaze check` of one member with a build script, at most DEADLINE.
    let status = loop {
        match child.try_wait() {
            Ok(Some(status)) => break status,
            Ok(None) if started.elapsed() > DEADLINE => {
                let _ = child.kill();
                let reaped = Instant::now();
                // Waiting for: the killed child's exit, at most REAP.
                while child.try_wait().ok().flatten().is_none() && reaped.elapsed() < REAP {
                    std::thread::sleep(Duration::from_millis(5));
                }
                panic!("`blaze {word}` in {} did not end within {DEADLINE:?} (rule 18)", dir.display());
            }
            Ok(None) => std::thread::sleep(Duration::from_millis(5)),
            Err(error) => {
                let _ = child.kill();
                let _ = child.wait();
                panic!("waiting for `blaze {word}` in {}: {error}", dir.display());
            }
        }
    };
    let text = std::fs::read_to_string(&said).unwrap_or_else(|error| panic!("reading {}: {error}", said.display()));
    (pid, status.success(), text)
}

/// The script's `cargo:rustc-cfg=from_script` reaches `#[cfg(from_script)] fn made`, so
/// `made()` in `main` resolves and the check passes. Prints "cfg reached".
#[test]
fn a_scripts_cfg_reaches_a_cfg_item() {
    let base = fresh_home("build_scripts_cfg", true);
    let (home, at) = (base.join("home"), base.join("ws"));
    workspace(&at);
    put_module(&home, &at.join("app"));
    let (_, said) = check(&at, &home);
    assert!(!said.contains("the build script of app"), "the script did not run:\n{said}");
    // The status is not read: while the borrow check's findings stay notes, every check ends
    // "incomplete: NOT checked: borrows" (`BORROWS_ARE_ERRORS`). The type check's own line is.
    assert!(
        said.contains("0 errors: blaze check") && !said.lines().any(|line| line.contains("`made`")),
        "the script's cfg did not reach #[cfg(from_script)]:\n{said}"
    );
    println!("cfg reached");
}

/// When `app`'s build script fails to self-compile natively, the check fails: one finding naming
/// the script and its package, and the unit that reads it named as not checked (rule 20: the rest
/// goes on). Prints "failed by name".
#[test]
fn a_failed_script_is_a_finding_naming_it_and_its_unit() {
    let base = fresh_home("build_scripts_failed", true);
    let (home, at) = (base.join("home"), base.join("ws"));
    workspace(&at);
    // Make build.rs fail to compile so MacroModule fails cleanly with a typed diagnostic.
    std::fs::write(at.join("app/build.rs"), "fn main() { let _: u32 = \"not_a_u32\"; }\n").expect("writing broken build.rs");
    let (ok, said) = check(&at, &home);
    assert!(!ok, "a check whose build script failed exited 0:\n{said}");
    assert!(said.contains("the build script of app 0.1.0"), "the failed script is not named:\n{said}");
    assert!(said.contains("native self-compilation failed"), "the script's own failure is not said:\n{said}");
    // Ruling D115 (6), one shape for every cause (blaze-cli not_checked.rs).
    assert!(
        // Since d115-6 (piece 2c) the cause is the module's lookup, named by its script.
        // Since not_checked/waited.rs, the line under the failure names what waited on it.
        said.lines().any(|line| line.contains("not checked because of it") && line.ends_with("`app`")),
        "the unit whose script failed is not named as not checked:\n{said}"
    );
    assert!(!said.contains("task(s) not run: each needs one that failed above"), "the old count line is still printed:\n{said}");
    println!("failed by name");
}

/// Each phase `engine-check` ran, from the profile it wrote in `dir` (engine_check.rs
/// `profile_text`): (stage, wave, planned, entered).
fn engine_phases(dir: &Path) -> Vec<(String, u32, u32, u32)> {
    let at = dir.join(blaze_paths::checkout::PROFILE);
    let text = std::fs::read_to_string(&at).unwrap_or_else(|error| panic!("reading {}: {error}", at.display()));
    let mut lines = text.lines().skip_while(|line| !line.starts_with("engine phases")).skip(1);
    let mut phases = Vec::new();
    while let Some(line) = lines.next().filter(|line| line.starts_with("  ")) {
        let words: Vec<&str> = line.split_whitespace().collect();
        let number = |at: usize| words[at].trim_end_matches(':').parse::<u32>().unwrap_or_else(|_| panic!("a phase row's numbers: {line}"));
        phases.push((words[0].to_owned(), number(1), number(2), number(3)));
    }
    phases
}

/// The `Scripts` stage of `engine-check` (end-state.md D157): the member's script runs as one
/// `Script` task after its module's lookup, its crate's names read the run, and `engine-check`
/// lists what `check` lists: nothing for `made()` (the script's cfg reached `#[cfg(from_script)]`).
/// Every phase entered each task it planned, once. Prints "engine scripts: <phases>". CONTROL:
/// before the stage, `engine-check` said "a crate with a build script: `engine-check` runs no
/// build script yet" here.
///
/// Since 2026-11-19 (check_command.rs: "Now `check` and `engine-check` (its old name, an alias)
/// both enter here, and the old checker is gone") the first `check` IS the engine's run, so its
/// profile holds the phases; the `engine-check` after it is the same command over the stored
/// answer, which enters no phase (t82 read its profile and saw `[]`).
#[test]
fn engine_check_runs_the_script_and_lists_what_check_lists() {
    let base = fresh_home("build_scripts_engine", true);
    let (home, at) = (base.join("home"), base.join("ws"));
    workspace(&at);
    put_module(&home, &at.join("app"));
    let (_, said) = check(&at, &home);
    // Not the status: every check ends "incomplete: NOT checked: borrows" for now.
    assert!(said.contains("0 errors: blaze check") && !said.contains("not checked because"), "check of the fixture failed:\n{said}");
    assert!(!said.contains("runs no build script"), "the engine refused the build script:\n{said}");
    assert!(!said.contains("the build script of app"), "the script did not run:\n{said}");
    assert!(!said.lines().any(|line| line.contains("`made`")), "the script's cfg did not reach #[cfg(from_script)] on the engine:\n{said}");
    assert!(!said.contains("not run: each waits"), "a task waited on a failed one:\n{said}");
    let phases = engine_phases(&at);
    for (stage, wave, planned, entered) in phases.iter() {
        assert_eq!(planned, entered, "{stage} {wave}: tasks planned and entered:\n{phases:?}");
    }
    let scripts: Vec<(u32, u32)> = phases.iter().filter(|(stage, ..)| stage == "Scripts").map(|(_, wave, planned, _)| (*wave, *planned)).collect();
    assert_eq!(scripts, [(0, 1), (1, 1)], "one module lookup, then one run: {phases:?}");
    // The old name is the one command (2026-11-19, check_command.rs): over the stored answer it
    // lists what `check` listed and enters no phase.
    let (_, again) = run(&at, &home, "engine-check");
    assert!(again.contains("0 errors: blaze check") && !again.lines().any(|line| line.contains("`made`")), "`engine-check` is `check`'s old name: the same answer over the stored one:\n{again}");
    let rerun = engine_phases(&at);
    assert!(rerun.is_empty(), "`engine-check` after `check` (one command since 2026-11-19) enters no phase: {rerun:?}");
    println!("engine scripts: {phases:?}");
}

/// With no prebuilt binary in the store, `engine-check` self-compiles `build.rs` to a native host
/// executable (`script.bin`), runs it confined, and checks `#[cfg(from_script)]` with zero errors.
/// And when `build.rs` fails to compile, the lookup's failure names the script's package and its
/// crate waits on it.
#[test]
fn engine_check_names_a_missing_script_module() {
    // 1. Positive self-compilation path from an empty module store.
    let base_ok = fresh_home("build_scripts_engine_self_compile", true);
    let (home_ok, at_ok) = (base_ok.join("home"), base_ok.join("ws"));
    workspace(&at_ok);
    let (_, said_ok) = run(&at_ok, &home_ok, "engine-check");
    assert!(
        said_ok.contains("0 errors: blaze check") && !said_ok.lines().any(|line| line.contains("`made`")),
        "self-compiled build.rs did not reach #[cfg(from_script)]:\n{said_ok}"
    );
    let published = home_ok.join(blaze_paths::home::BUILD_SCRIPT_MODULES);
    assert!(
        std::fs::read_dir(&published)
            .into_iter()
            .flatten()
            .filter_map(Result::ok)
            .any(|e| e.path().join("script.bin").is_file()),
        "expected self-compiled native build-script binary in {}",
        published.display()
    );

    // 2. Failure path: a broken build.rs fails MacroModule by name and holds `app` not checked.
    let base = fresh_home("build_scripts_engine_failed", true);
    let (home, at) = (base.join("home"), base.join("ws"));
    workspace(&at);
    std::fs::write(at.join("app/build.rs"), "fn main() { let _: u32 = \"not_a_u32\"; }\n").expect("writing broken build.rs");
    let (ok, said) = run(&at, &home, "engine-check");
    assert!(!ok, "an engine-check whose build script failed exited 0:\n{said}");
    assert!(said.contains("the build script of app 0.1.0"), "the lookup's own failure is not said:\n{said}");
    assert!(said.contains("not run: each waits on a task that failed"), "the run and its crate did not wait on the lookup:\n{said}");
    let phases = engine_phases(&at);
    for (stage, wave, planned, entered) in phases.iter() {
        assert_eq!(planned, entered, "{stage} {wave}: tasks planned and entered:\n{phases:?}");
    }
    println!("engine self-compile and failed by name");
}

/// `check` (the engine, the one command path since the old checker went, 2026-11-19) must give
/// a native child the command's FIFO and every explicit token. sha3-asm is native in check mode with a cc build dependency. Its normal macOS
/// grant includes Perl, so the fixture can inspect the FIFO inside the production sandbox.
#[cfg(all(feature = "sandbox", target_os = "macos", target_arch = "aarch64"))]
#[test]
fn a_pooled_native_script_sees_the_commands_jobserver() {
    use std::os::unix::fs::PermissionsExt;

    const PROBE: &str = r#"#!/usr/bin/perl
use strict;
use warnings;
use Fcntl qw(O_RDWR O_NONBLOCK);

if (!@ARGV) {
    system($0, 'probe') == 0 or die "jobserver probe failed: $?";
    # Plant a lost handoff before starting the same consumer again. Keep NUM_JOBS.
    delete $ENV{CARGO_MAKEFLAGS};
    exec($0, 'probe') or die "start control: $!";
}

my $flags = $ENV{CARGO_MAKEFLAGS} // 'unset';
my $tokens = '';
if ($flags =~ / --jobserver-auth=fifo:(.+)\z/) {
    sysopen(my $fifo, $1, O_RDWR | O_NONBLOCK) or die "open FIFO $1: $!";
    -p $fifo or die "jobserver is not a FIFO";
    my $n = sysread($fifo, $tokens, 16);
    defined($n) or die "read FIFO: $!";
    syswrite($fifo, $tokens) == $n or die "return FIFO tokens: $!";
}
open(my $report, '>>', "$ENV{OUT_DIR}/jobs") or die "open jobs report: $!";
print $report join('|', $ENV{NUM_JOBS} // 'unset', $ENV{MAKEFLAGS} // 'unset', $flags, $tokens), "\n";
close($report) or die "close jobs report: $!";
"#;

    for word in ["check"] {
        let base = fresh_home(&format!("native_jobs_{word}"), true);
        let home = base.join("home").canonicalize().expect("the temporary home");
        let store = home.join(blaze_paths::home::ROOT);
        let ws = base.join("ws");
        std::fs::create_dir_all(ws.join("src")).unwrap();
        std::fs::create_dir_all(ws.join("cc/src")).unwrap();
        std::fs::write(ws.join("Cargo.toml"), "\
[package]
name = \"sha3-asm\"
version = \"0.1.0\"
edition = \"2021\"
[build-dependencies]
cc = { path = \"cc\" }
[workspace]
members = [\"cc\"]
resolver = \"2\"
").unwrap();
        std::fs::write(ws.join("Cargo.lock"), "\
version = 4
[[package]]
name = \"cc\"
version = \"0.1.0\"
[[package]]
name = \"sha3-asm\"
version = \"0.1.0\"
dependencies = [\"cc\"]
").unwrap();
        std::fs::write(ws.join("cc/Cargo.toml"), "[package]\nname = \"cc\"\nversion = \"0.1.0\"\nedition = \"2021\"\n").unwrap();
        std::fs::write(ws.join("cc/src/lib.rs"), "").unwrap();
        std::fs::write(ws.join("src/lib.rs"), "").unwrap();
        std::fs::write(ws.join("build.rs"), "fn main() {}\n").unwrap();

        let module = home.join(blaze_paths::home::BUILD_SCRIPT_MODULES).join("sha3-asm-jobs");
        std::fs::create_dir_all(&module).unwrap();
        let files = blaze_proc_macro::script_unit::script_files_digest(&ws, "build.rs").expect("sha3-asm files digest");
        std::fs::write(
            module.join("identity"),
            format!("{}\nname sha3-asm\nversion 0.1.0\nfeatures \nfiles {files}\ntarget aarch64-apple-darwin\n", blaze_proc_macro::script_unit::NATIVE_MODULE_HEADER),
        )
        .unwrap();
        let program = module.join("script.bin");
        std::fs::write(&program, PROBE).unwrap();
        std::fs::set_permissions(&program, std::fs::Permissions::from_mode(0o755)).unwrap();
        let digest = blaze_hex::Hex(&blaze_sha256::digest(PROBE.as_bytes())).to_string();
        std::fs::write(module.join("bin-sha256"), digest).unwrap();

        let (pid, _, said) = run_with_args(&ws, &home, word, &["--workers", "16"]);
        let area = store.join(blaze_build_script::outputs::FILE_AREA);
        let mut files = std::fs::read_dir(&area).unwrap_or_else(|e| panic!("{word}: {}: {e}\n{said}", area.display()));
        let report = files.next().unwrap_or_else(|| panic!("{word}: native probe produced no report\n{said}")).unwrap();
        assert!(files.next().is_none(), "{word}: the probe writes one file");
        let report = std::fs::read_to_string(report.path()).expect("the child's report");
        let (live, dropped) = report.trim_end().split_once('\n').expect("the probe and its control");
        let fifo = store.join("native-work/blaze/jobs").join(pid.to_string());
        let fifo = fifo.display();
        let expected = format!("16|unset|-j --jobserver-fds=fifo:{fifo} --jobserver-auth=fifo:{fifo}|{}", "+".repeat(15));
        assert_eq!(live, expected, "{word}: the child's environment and available tokens");
        assert_ne!(dropped, expected, "{word}: the oracle accepted the dropped jobserver");
        assert_eq!(dropped, "16|unset|unset|", "{word}: the count alone gave the control no FIFO");
        std::fs::remove_dir_all(base).expect("remove the temporary checkout and home");
    }
    println!("the native path saw NUM_JOBS=16 and all 15 FIFO tokens, and the dropped jobserver was caught");
}

/// Issue #2988 + Rule-54 sibling sweep:
/// 1. Direct `[build-dependencies]` crate (`c-dep`) with a C `build.rs` receives the pinned clang
///    `CC`/`AR` toolchain and Step-A deterministic env (`LANG=C`, `LC_ALL=C`, `SOURCE_DATE_EPOCH=0`,
///    `TZ=UTC0`, `ZERO_AR_DATE=1`), compiles and archives `libmath2988.a`, and links into the
///    parent crate's `build.rs`.
/// 2. Transitive `[build-dependencies]` -> `[dependencies]` (`app` -> `mid-dep` -> `c-dep`).
/// 3. Proc-macro crate whose `[dependencies]` includes a C build-script crate (`pm-with-c` -> `c-dep`).
#[cfg(all(feature = "sandbox", target_os = "macos", target_arch = "aarch64"))]
#[test]
fn build_dep_and_proc_macro_c_scripts_receive_clang_toolchain_and_deterministic_env() {
    let base = fresh_home("issue_2988_build_dep_c_toolchain", true);
    let home = base.join("home").canonicalize().expect("canonical temp home");
    let ws = base.join("ws");

    let files: [(&str, &str); 13] = [
        (
            "Cargo.toml",
            r#"[workspace]
members = ["c-dep", "mid-dep", "pm-with-c", "app"]
resolver = "2"

[workspace.metadata.blaze.unsafe-scripts]
app = { reason = "test fixture build.rs links C archive via build-dependency", kind = "build-script" }
pm-with-c = { reason = "test fixture proc-macro links C archive via dependency", kind = "proc-macro" }
"#,
        ),
        (
            "Cargo.lock",
            r#"version = 4

[[package]]
name = "app"
version = "0.1.0"
dependencies = [
 "mid-dep",
 "pm-with-c",
]

[[package]]
name = "c-dep"
version = "0.1.0"

[[package]]
name = "mid-dep"
version = "0.1.0"
dependencies = [
 "c-dep",
]

[[package]]
name = "pm-with-c"
version = "0.1.0"
dependencies = [
 "c-dep",
]
"#,
        ),
        (
            "c-dep/Cargo.toml",
            r#"[package]
name = "c-dep"
version = "0.1.0"
edition = "2024"
"#,
        ),
        (
            "c-dep/src/math.c",
            "int blaze_issue_2988_add(int a, int b) { return a + b + 42; }\n",
        ),
        (
            "c-dep/build.rs",
            r#"use std::env;
use std::path::PathBuf;
use std::process::Command;

fn main() {
    // Verify Step-A build-script determinism env inside a dependency build script.
    for (k, want) in [
        ("LANG", "C"),
        ("LC_ALL", "C"),
        ("SOURCE_DATE_EPOCH", "0"),
        ("TZ", "UTC0"),
        ("ZERO_AR_DATE", "1"),
    ] {
        let got = env::var(k).unwrap_or_else(|_| panic!("missing deterministic env {k}"));
        assert_eq!(got, want, "unexpected {k}={got}");
    }

    let cc = env::var("CC").expect("CC must point to pinned clang shelf");
    let ar = env::var("AR").expect("AR must point to pinned llvm-ar shelf");
    let out_dir = PathBuf::from(env::var("OUT_DIR").expect("OUT_DIR"));
    let manifest_dir = PathBuf::from(env::var("CARGO_MANIFEST_DIR").expect("CARGO_MANIFEST_DIR"));
    let src = manifest_dir.join("src/math.c");
    let obj = out_dir.join("math.o");
    let lib = out_dir.join("libmath2988.a");

    let mut cc_cmd = Command::new(&cc);
    if let Ok(cflags) = env::var("CFLAGS") {
        for flag in cflags.split_whitespace() {
            cc_cmd.arg(flag);
        }
    }
    let status = cc_cmd
        .args(["-c", src.to_str().unwrap(), "-o", obj.to_str().unwrap()])
        .status()
        .expect("spawn pinned CC");
    assert!(status.success(), "pinned CC failed: {status}");

    let status = Command::new(&ar)
        .args(["rcs", lib.to_str().unwrap(), obj.to_str().unwrap()])
        .status()
        .expect("spawn pinned AR");
    assert!(status.success(), "pinned AR failed: {status}");

    println!("cargo:rustc-link-search=native={}", out_dir.display());
    println!("cargo:rustc-link-lib=static=math2988");
}
"#,
        ),
        (
            "c-dep/src/lib.rs",
            r#"unsafe extern "C" {
    fn blaze_issue_2988_add(a: i32, b: i32) -> i32;
}

pub fn add(a: i32, b: i32) -> i32 {
    unsafe { blaze_issue_2988_add(a, b) }
}
"#,
        ),
        (
            "mid-dep/Cargo.toml",
            r#"[package]
name = "mid-dep"
version = "0.1.0"
edition = "2024"

[dependencies]
c-dep = { path = "../c-dep" }
"#,
        ),
        (
            "mid-dep/src/lib.rs",
            "pub fn compute(x: i32) -> i32 { c_dep::add(x, 100) }\n",
        ),
        (
            "pm-with-c/Cargo.toml",
            r#"[package]
name = "pm-with-c"
version = "0.1.0"
edition = "2024"

[lib]
proc-macro = true

[dependencies]
c-dep = { path = "../c-dep" }
"#,
        ),
        (
            "pm-with-c/src/lib.rs",
            r#"extern crate proc_macro;
use proc_macro::TokenStream;

#[proc_macro]
pub fn c_sum(_input: TokenStream) -> TokenStream {
    let val = c_dep::add(7, 8);
    val.to_string().parse().expect("valid integer token")
}
"#,
        ),
        (
            "app/Cargo.toml",
            r#"[package]
name = "app"
version = "0.1.0"
edition = "2024"

[build-dependencies]
mid-dep = { path = "../mid-dep" }

[dependencies]
pm-with-c = { path = "../pm-with-c" }
"#,
        ),
        (
            "app/build.rs",
            r#"fn main() {
    for (k, want) in [
        ("LANG", "C"),
        ("LC_ALL", "C"),
        ("SOURCE_DATE_EPOCH", "0"),
        ("TZ", "UTC0"),
        ("ZERO_AR_DATE", "1"),
    ] {
        let got = std::env::var(k).unwrap_or_else(|_| panic!("missing deterministic env {k}"));
        assert_eq!(got, want, "unexpected {k}={got}");
    }
    let val = mid_dep::compute(5);
    println!("cargo:rustc-env=FROM_C_BUILD_DEP={val}");
}
"#,
        ),
        (
            "app/src/lib.rs",
            r#"#[test]
fn build_dep_and_proc_macro_link_c_dep_with_deterministic_env() {
    assert_eq!(env!("FROM_C_BUILD_DEP"), "147");
    assert_eq!(pm_with_c::c_sum!(), 57);
}
"#,
        ),
    ];
    for (path, text) in files {
        let at = ws.join(path);
        std::fs::create_dir_all(at.parent().expect("parent dir")).expect("create parent");
        std::fs::write(&at, text).expect("write fixture file");
    }

    let (_, ok, said) = run_with_args(&ws, &home, "test", &["-p", "app", "--lib", "--workers", "2"]);
    let _ = std::fs::remove_dir_all(&base);
    assert!(
        ok && said.contains("1 passed, 0 failed"),
        "expected build-dep + proc-macro C archive test to pass:\n{said}"
    );
}
