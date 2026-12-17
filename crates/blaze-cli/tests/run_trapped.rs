//! `blaze run` of a program that dies on a trap says WHAT and WHERE (rule 19): the function by
//! its path and the trap by its reason (blaze-cli run_fault.rs, from the child's `Up::Fault`
//! and the record's own instruction at the pc), never only ids.

pub mod support;

use std::path::Path;
use std::process::Command;
use std::time::Duration;

use support::{assert_exited_code, fresh_home_guard, run_with_deadline};

/// A trap is milliseconds after the start; a hang is a bug (rule 18), named, never waited out.
/// Cold shelf indexing in a fresh home on CI can take ~60s under parallel load (cf. run_output.rs).
const DEADLINE: Duration = Duration::from_secs(120);

/// tests/run_trapped/abort: `main` calls `give_up`, which reaches `abort_immediate` (`brk
/// #0xfe00`). The program ends by SIGTRAP (status 128 + 5 = 133); `blaze run`'s error stream
/// names `give_up` by its path, the `brk` and the reason "an abort". Before RF8 the line named
/// the function by the first bytes of its symbol alone (the coordinator's std-hello run, 21:42):
/// with the parent's line removed, the path assertion fails.
#[test]
fn a_trap_is_said_by_the_function_s_path_and_its_reason() -> std::io::Result<()> {
    let from = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/run_trapped/abort");
    let fixture = fresh_home_guard("run_trapped", true);
    let base = fixture.path();
    let home = base.join("home");
    let dir = base.join("checkouts/abort");
    std::fs::create_dir_all(dir.join("src"))?;
    std::fs::copy(from.join("Cargo.toml"), dir.join("Cargo.toml"))?;
    std::fs::copy(from.join("src/main.rs"), dir.join("src/main.rs"))?;
    let mut command = Command::new(env!("CARGO_BIN_EXE_blaze"));
    command
        .arg("run")
        .current_dir(&dir)
        .env("HOME", &home)
        .env_remove(blaze_paths::env_vars::BLAZE_HOME)
        .env("CARGO_HOME", home.join(".cargo"));
    let output = run_with_deadline(command, module_path!(), DEADLINE);
    let said = String::from_utf8_lossy(&output.stderr);
    assert_exited_code(output.status.code(), 128 + 5, &said);
    let line = said.lines().find(|line| line.contains("it struck at")).unwrap_or_else(|| panic!("no named line: {said}"));
    assert!(line.contains("killed by SIGTRAP"), "{line}");
    assert!(line.contains("in fn `") && line.contains("give_up`"), "the function is not named by its path: {line}");
    assert!(line.contains("`brk #0xfe00`") && line.contains("an abort"), "the trap's reason is not said: {line}");
    println!("run trapped: {line}");
    Ok(())
}
