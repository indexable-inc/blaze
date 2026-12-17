//! A failing test and a test killed at its own deadline must not prevent the
//! third test from passing. The command reports both failures and exits 1.

#![cfg(any(target_os = "macos", target_os = "linux"))]

pub mod support;

use std::process::{Command, Stdio};

use support::fresh_home;

const MANIFEST: &str = "[package]\nname = \"three\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\n[lib]\npath = \"src/lib.rs\"\n";

const LIB: &str = "\
pub fn add(a: u32, b: u32) -> u32 {
    a + b
}

#[cfg(test)]
mod tests {
    #[test]
    fn passes() {
        assert_eq!(super::add(1, 1), 2);
    }

    #[test]
    fn fails() {
        assert_eq!(super::add(1, 1), 3, \"one and one\");
    }

    #[test]
    fn hangs() {
        // If the deadline regresses, return eventually so the harness can report it.
        std::thread::sleep(std::time::Duration::from_secs(30));
    }
}
";

#[test]
fn a_pass_a_failure_and_a_hang() {
    let base = fresh_home("test_command", true).canonicalize().expect("canonical scratch path");
    let home = base.join("home");
    let dir = base.join("three");
    std::fs::create_dir_all(dir.join("src")).expect("the fixture's folders");
    std::fs::write(dir.join("Cargo.toml"), MANIFEST).expect("the fixture's manifest");
    std::fs::write(dir.join("src/lib.rs"), LIB).expect("the fixture's lib.rs");
    let output = Command::new(env!("CARGO_BIN_EXE_blaze"))
        .args(["test", "--", "--no-fail-fast", "--deadline", "2s"])
        .current_dir(&dir)
        .env("PWD", &dir)
        .env_remove(blaze_paths::env_vars::BLAZE_HOME)
        .env("HOME", &home)
        .env("CARGO_HOME", home.join(".cargo"))
        .stdin(Stdio::null())
        .output()
        .expect("run blaze test");
    let _ = std::fs::remove_dir_all(&base);
    let said = String::from_utf8_lossy(&output.stdout);
    let errors = String::from_utf8_lossy(&output.stderr);
    assert_eq!(output.status.code(), Some(1), "a failing suite fails the command\n{said}\n{errors}");
    assert!(said.contains("test result: FAILED. ran 3: 1 passed, 2 failed"), "{said}\n{errors}");
    assert!(said.contains("FAILED tests::fails: panicked") && said.contains("one and one"), "{said}");
    assert!(said.contains("1 killed past its deadline: tests::hangs"), "{said}");
    assert!(!said.contains("NOT RUN"), "{said}");
}
