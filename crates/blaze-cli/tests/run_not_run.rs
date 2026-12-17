//! `blaze run` that cannot start its program exits 125 (`program::NOT_RUN`, decision D86 and
//! the ladder's L6), never a status the program itself could have ended with.
//!
//! Rust's rule: a binary crate's status is its `main`'s. The Reference ("Crates and source
//! files", the main function): "All crates which contain a `main` function are executed ...
//! the `main` function ... may return a type implementing `Termination`", and the library's
//! own `std/src/rt.rs` (`lang_start_internal` returns `main`'s `report().to_i32()`) and
//! `std/src/process.rs` (`impl Termination for ()` is `ExitCode::SUCCESS`, `for Result<T, E>`
//! an `Err` is `ExitCode::FAILURE`, 1; a panic leaving `main` is 101). So 0, 1 and 101 are
//! all statuses a program reports: a tool that also says 1 for "I could not build it" cannot
//! be told from a program that failed. 125 is no status a Rust program's start gives on its
//! own, and is what `env`, `timeout` and container runners use for the tool's own failure.
//!
//! The case: a package whose manifest names `src/main.rs` as its binary's root, and no such
//! file. Nothing can be built, so nothing runs: the status is 125, standard output (the
//! program's alone) is empty, and standard error carries blaze's `error: ` line. Before L6's
//! wiring this exits 1 (an error before the program left through bstd's exit path, or the
//! missing root's finding through `close`'s `Status::FAILED`): the status assertion fails
//! with "status Some(1)".
//!
//! Expected (filter run_not_run): "test blaze-cli: exit 0; 1 passed, 0 failed".

pub mod support;

use std::process::Command;
use std::time::Duration;

use support::{assert_exited_code, fresh_home_guard, run_with_deadline};

/// blaze's status for "the program did not run" (crates/blaze-cli/src/program.rs `NOT_RUN`).
const NOT_RUN: i32 = 125;

/// How long the refused `blaze run` may take: it stops at the manifest's missing root, before
/// any body is built; a hang is a bug (rule 18), named, never waited out.
const DEADLINE: Duration = Duration::from_secs(120);

/// A binary target whose root file is not there.
const MANIFEST: &str = "[package]\nname = \"absent-main\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\n[[bin]]\nname = \"absent-main\"\npath = \"src/main.rs\"\n";

/// `blaze run` on a package whose `src/main.rs` is missing exits [`NOT_RUN`], says why on
/// standard error, and writes nothing on standard output.
#[test]
fn run_not_run_a_missing_main_exits_125() -> std::io::Result<()> {
    let fixture = fresh_home_guard("run_not_run", true);
    let base = fixture.path();
    let home = base.join("home");
    let dir = base.join("checkout");
    std::fs::create_dir_all(&dir)?;
    std::fs::write(dir.join("Cargo.toml"), MANIFEST)?;
    let mut command = Command::new(env!("CARGO_BIN_EXE_blaze"));
    command
        .arg("run")
        .current_dir(&dir)
        .env("HOME", &home)
        .env_remove(blaze_paths::env_vars::BLAZE_HOME)
        .env("CARGO_HOME", home.join(".cargo"));
    let output = run_with_deadline(command, module_path!(), DEADLINE);
    let said = String::from_utf8_lossy(&output.stderr);
    assert_exited_code(output.status.code(), NOT_RUN, &said);
    assert!(said.lines().any(|line| line.starts_with("error: ")), "an `error: ` line names why nothing ran:\n{said}");
    assert_eq!(String::from_utf8_lossy(&output.stdout), "", "standard output is the program's alone, and nothing ran");
    Ok(())
}
