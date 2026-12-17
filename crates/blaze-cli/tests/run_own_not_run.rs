//! `blaze run` of a Rust-edition program that the run parent cannot start exits 125
//! (`program::NOT_RUN`, decisions D86 and D103, the ladder's L6), through the new path: the
//! program is never run inside blaze's process (LADDER.md L1b, `RunError::OwnProcess`), the
//! parent lays its code records out under `<HOME>/.blaze/run/records`
//! (crates/blaze-cli/src/run_parent.rs `RECORDS`, own_process.rs `run_own`), and here a FILE
//! stands where that folder's parent should be, so the records cannot be laid out: a failure of
//! the parent's own work before the program's first instruction.
//!
//! Rust's rule for why 125: a program's own status is its `main`'s (the Reference, "Crates and
//! source files"; std `rt.rs` `lang_start_internal`, `process.rs` `Termination`): 0, 1 and 101
//! are statuses a program reports, and 125 is none a Rust start gives on its own; `env`,
//! `timeout` and container runners use it for the tool's own failure.
//!
//! Before this wiring the program `fn main() {}` runs in blaze's own process and `blaze run`
//! exits 0 (or, once L1b alone is in, with `RunError::OwnProcess` through `CliError::Ran`): the
//! assertion on the records folder's words fails, naming the status and standard error.
//!
//! COST: a whole `blaze run` of a std program (RESTART-1545.md point 6: about 27 GB and 40 s of
//! CPU today); run it alone on the machine.
//!
//! Expected (`--test run_own_not_run`): "test blaze-cli: exit 0; 1 passed, 0 failed".

pub mod support;

use std::process::Command;
use std::time::Duration;

use support::{assert_exited_code, fresh_home_guard, run_with_deadline};

/// blaze's status for "the program did not run" (crates/blaze-cli/src/program.rs `NOT_RUN`).
const NOT_RUN: i32 = 125;

/// How long the refused `blaze run` may take: its check and the in-process front end's build
/// of a std hello world come first (about 40 s of CPU today); a hang is a bug (rule 18), named,
/// never waited out.
const DEADLINE: Duration = Duration::from_secs(300);

/// A Rust-edition binary: its start is `lang_start` through the C entry shim.
const MANIFEST: &str = "[package]\nname = \"own-not-run\"\nversion = \"0.1.0\"\nedition = \"2024\"\n";

/// The program: it would exit 0.
const MAIN: &str = "fn main() {}\n";

/// `blaze run` of a Rust-edition program whose records folder cannot be made exits [`NOT_RUN`],
/// names the records folder on standard error, and writes nothing on standard output.
#[test]
fn run_own_not_run_a_blocked_records_folder_exits_125() -> std::io::Result<()> {
    let fixture = fresh_home_guard("run_own_not_run", true);
    let base = fixture.path();
    let home = base.join("home");
    std::fs::create_dir_all(home.join(blaze_paths::home::ROOT))?;
    // A file where the run's folder should be: `<home>/.blaze/run/records` cannot be made.
    std::fs::write(home.join(blaze_paths::home::RUN), "not a folder")?;
    let dir = base.join("checkout");
    std::fs::create_dir_all(dir.join("src"))?;
    std::fs::write(dir.join("Cargo.toml"), MANIFEST)?;
    std::fs::write(dir.join("src/main.rs"), MAIN)?;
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
    assert!(
        // Either the run parent's own words (run_parent.rs `ParentError`: no native image handed
        // before launch) or the native image handoff's (`engine_native.rs` `NativeError::Send`:
        // on Linux where `std` links non-libc shared libraries, `send_of` opens the blocked
        // records folder first). Both exit 125 and name the records folder refusal.
        said.lines().any(|line| {
            line.starts_with("error: ") && (line.contains("the records folder `") || line.contains("the records folder:"))
        }),
        "an `error: ` line says the run parent or native image handoff failed on the blocked records folder:\n{said}"
    );
    assert_eq!(String::from_utf8_lossy(&output.stdout), "", "standard output is the program's alone, and nothing ran");
    Ok(())
}
