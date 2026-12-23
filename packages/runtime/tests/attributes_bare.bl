//! `#[blaze_runtime::main]` on a `main` that takes nothing (D104: every blaze `main` goes through
//! `blaze_runtime::main`). Its own test target: each `#[blaze_runtime::main]` exports the hosted start
//! `blaze_hosted_start`, so one test crate holds one.
//!
//! Run the generated `main` in a child so the parent can check both its returned status
//! and the error written to standard error.

#![feature(macro_attr)]

use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

use blaze_runtime::entry::{Error, Exit, Status};

/// A `main` that takes nothing.
mod bare {
    use super::Error;

    #[blaze_runtime::main]
    pub fn main() -> Result<(), Error> {
        Err(Error::new("bare main ran"))
    }
}

/// Set in the child: only then does [`the_bare_main_in_a_child`] call `main`.
const CHILD: &str = "BSTD_ATTRIBUTES_BARE_CHILD";

/// How long the child may take: it runs one body that returns at once.
const CHILD_MOST: Duration = Duration::from_secs(60);

/// The test harness owns the process entry point, so forward the launcher's status here.
#[test]
fn the_bare_main_in_a_child() {
    if std::env::var_os(CHILD).is_none() {
        return;
    }
    let Exit(Status(code)) = bare::main();
    std::process::exit(i32::from(code));
}

/// The no-parameter arm: the launcher runs the written body, and its error is the run's
/// failure (status `FAILED`, the error's words on standard error). A macro that dropped the
/// body would end OK with nothing said, and fail this.
#[test]
fn a_main_with_no_parameter_runs_through_the_launcher() {
    let exe = std::env::current_exe().expect("this test binary's path");
    let mut child = Command::new(&exe)
        .args(["--exact", "the_bare_main_in_a_child", "--nocapture", "--test-threads=1"])
        .env(CHILD, "1")
        .stdout(Stdio::null())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap_or_else(|e| panic!("starting {} as the child: {e}", exe.display()));
    let start = Instant::now();
    let status = loop {
        if let Some(status) = child.try_wait().expect("the child's status") {
            break status;
        }
        if start.elapsed() > CHILD_MOST {
            let _ = child.kill();
            panic!("the bare main's child ran past {CHILD_MOST:?}: a hang");
        }
        std::thread::sleep(Duration::from_millis(10));
    };
    let mut said = String::new();
    std::io::Read::read_to_string(&mut child.stderr.take().expect("the child's stderr was piped"), &mut said).expect("the child's stderr reads");
    assert_eq!(status.code(), Some(i32::from(Status::FAILED.0)), "stderr: {said}");
    assert!(said.contains("bare main ran"), "the body's error is the run's words: {said}");
}
