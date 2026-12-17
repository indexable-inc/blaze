//! An attribute macro call of the project's own code that the solve REFUSED (here: its proc
//! macro crate has no compiled module in the store) is printed by `blaze check` at the call,
//! with the refusal's own words (rule 19). Before (2026-11-17), only a call whose expansion ran
//! and failed was printed (names/failed_call.rs read only `ExpandNote::Failed` notes): a refused
//! call said nothing, and what it would have written was only "no `XApiServer` in .." further
//! on (tempo: 28 such lines behind jsonrpsee's `#[rpc]`, no line naming the call).
//!
//! The shape: pm-small (body_proc_macro_call.rs) with `#[proc_macro_attribute] pub fn rpc` and
//! `app` writing `#[mac::rpc] pub trait XApi {}`. A type error in `mac` prevents the macro
//! module from compiling, so the call is refused before any macro runs.
//!
//! CONTROL: removing the attribute leaves the type error but no macro-call-failed line.
//!
//! Expected (`--test check_refused_attribute_call`): 1 passed, printing
//! "REFUSED ATTRIBUTE CALL: <the line>".
//!
//! Needs the installed toolchain under `$HOME/.blaze/toolchain` (linked into a fresh home).

pub mod support;

use std::path::Path;
use std::process::Command;
use std::time::Duration;

use support::fresh_home_guard;

/// How long one `blaze check` of the two small members may take; a hang is a bug (rule 18).
const DEADLINE: Duration = Duration::from_secs(300);
/// The finding's rule name (blaze-report words, Cli 22).
const RULE: &str = "macro-call-failed";
/// The call's words in the finding (names/failed_call.rs).
const CALL: &str = "the attribute call of `mac::rpc` failed:";

/// pm-small with an attribute macro at `dir`; `app`'s lib is `lib`.
fn workspace(dir: &Path, lib: &str) {
    let files: [(&str, &str); 6] = [
        ("Cargo.toml", "[workspace]\nmembers = [\"mac\", \"app\"]\nresolver = \"2\"\n"),
        ("Cargo.lock", "version = 4\n\n[[package]]\nname = \"app\"\nversion = \"0.1.0\"\ndependencies = [\n \"mac\",\n]\n\n[[package]]\nname = \"mac\"\nversion = \"0.1.0\"\n"),
        ("mac/Cargo.toml", "[package]\nname = \"mac\"\nversion = \"0.1.0\"\nedition = \"2021\"\n\n[lib]\nproc-macro = true\n"),
        ("mac/src/lib.rs", "use proc_macro::TokenStream;\n\n#[proc_macro_attribute]\npub fn rpc(_args: TokenStream, item: TokenStream) -> TokenStream {\n    let _: u32 = \"broken_proc_macro\";\n    item\n}\n"),
        ("app/Cargo.toml", "[package]\nname = \"app\"\nversion = \"0.1.0\"\nedition = \"2021\"\n\n[dependencies]\nmac = { path = \"../mac\" }\n"),
        ("app/src/lib.rs", lib),
    ];
    for (path, text) in files {
        let at = dir.join(path);
        std::fs::create_dir_all(at.parent().unwrap_or_else(|| panic!("no parent for {}", at.display()))).unwrap_or_else(|error| panic!("making the folder of {}: {error}", at.display()));
        std::fs::write(&at, text).unwrap_or_else(|error| panic!("writing {}: {error}", at.display()));
    }
}

/// The macro crate remains ill-typed even when the attribute is removed.
fn check(dir: &Path, home: &Path) -> String {
    let mut command = Command::new(env!("CARGO_BIN_EXE_blaze"));
    command
        .arg("check")
        .current_dir(dir)
        .env("HOME", home)
        .env_remove(blaze_paths::env_vars::BLAZE_HOME)
        .env("CARGO_HOME", home.join(".cargo"))
        .env("PWD", dir);
    let output = support::run_with_deadline(command, "check refused attribute", DEADLINE);
    let text = format!("{}\n{}", String::from_utf8_lossy(&output.stdout), String::from_utf8_lossy(&output.stderr));
    support::assert_exited_code(output.status.code(), 1, &text);
    text
}

#[test]
fn a_refused_attribute_call_is_printed_at_the_call() {
    let home_guard = fresh_home_guard("check_refused_attribute_call", true);
    let home = home_guard.path();
    let at = home.join("rpc");
    workspace(&at, "#[mac::rpc]\npub trait XApi {}\n");
    let said = check(&at, &home.join("home"));
    let lines: Vec<&str> = said.lines().filter(|line| line.contains(RULE) && line.contains(CALL)).collect();
    assert_eq!(lines.len(), 1, "one line naming the refused call and why:\n{said}");
    assert!(lines[0].contains("src/lib.rs:1:"), "the line is at the call:\n{said}");

    let control = home.join("plain");
    workspace(&control, "pub trait XApi {}\n");
    let plain = check(&control, &home.join("home"));
    assert!(!plain.contains(RULE), "control: a macro-call-failed line without a call:\n{plain}");
    println!("REFUSED ATTRIBUTE CALL: {}", lines[0]);
}
