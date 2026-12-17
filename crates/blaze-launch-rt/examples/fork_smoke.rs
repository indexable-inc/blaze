//! The test zygote on the host, end to end (docs/plan/design/test.md, "End state", piece 9):
//! this process is the zygote; it forks three sandboxed children, one per row, three at once.
//! Row 0 returns (a pass), row 1 aborts (a signal), row 2 sleeps 5 s against a 1 s deadline
//! (asked for its stacks by `SIGQUIT`, then killed with its group).
//!
//! Run (macOS arm64; on Linux it stops by name: no test sandbox is built there):
//!
//! ```text
//! LANECHECK_WAIT=540 bash /Volumes/Projects/blaze-int-1112-notes/mixcheck.sh blaze-launch-rt run fork_smoke
//! ```
//!
//! It prints one line per row, in the order the runs ended (row 1 and row 0 in either order,
//! within milliseconds; row 2 last, about 1.2 s in: its deadline, then the 200 ms grace for its
//! stacks), then a summary, and exits 0. `after` is counted from the fork to the deadline the
//! pool acted on, so it reads 1.0 s:
//!
//! ```text
//! row 1: signal 6
//! row 0: passed
//! row 2: timed out after 1.0 s (N return addresses)
//! fork_smoke: 3 rows as expected
//! ```
//!
//! `N` is the number of frames the child's `SIGQUIT` handler walked: above 0 shows the frame
//! walk from a handler crosses `_sigtramp` into the sleeping test (a fact to verify); 0 says it
//! did not, and the line still counts the row as expected. Any other line, or a run that stops
//! with an error, is a finding: the error names the call and the row.
//!
//! What a pass of this run proves on the host: `sandbox_init` takes the profile blaze-run's
//! `child::seatbelt` writes; `proc_pidinfo(PROC_PIDTASKINFO)` counts one thread in a plain Rust
//! `main`; `PROC_PIDLISTFDS` lists the descriptors to close; a std program loads no system
//! framework; a child's own process group is killed whole.

#![forbid(unsafe_code)]

#[cfg(not(unix))]
fn main() -> Result<(), &'static str> {
    Err("fork_smoke requires the Unix test zygote")
}

#[cfg(unix)]
use std::{os::unix::fs::DirBuilderExt, process::ExitCode, time::Duration};
#[cfg(unix)]
use blaze_launch_rt::zygote::{self, Asked, Monotonic, Suite, Waits};
#[cfg(unix)]
use blaze_own::{Alloc, cap};
#[cfg(unix)]
use blaze_run::{Nanos, TestId, child::Spec, postings::FnName, zygote::{How, Said}};

#[cfg(unix)]
struct Smoke {
    temps: [String; 3],
}

#[cfg(unix)]
impl Suite for Smoke {
    fn spec(&self, row: u32) -> Spec<'_> {
        Spec { row, temp: &self.temps[row as usize], env: &[], control: None }
    }

    fn call(&self, row: u32) {
        match row {
            0 => {}
            1 => std::process::abort(),
            _ => std::thread::sleep(Duration::from_secs(5)),
        }
    }

    fn entered(&self, _: &mut cap::Vec<FnName>) using alloc: Alloc<'_> {}

    fn control(&self, _: &str) -> Result<(), i32> {
        // No spec names a socket, so no child takes this step.
        Err(i32::from(blaze_sys::Errno::NoSys.raw()))
    }
}

#[cfg(unix)]
struct Quiet;

#[cfg(unix)]
impl Waits for Quiet {
    fn waiting(&mut self, _: &'static str, _: Option<Nanos>) {}
    fn woke(&mut self) {}
}

#[cfg(unix)]
fn main() -> ExitCode {
    // An entry that takes no grant yet (a plain `fn main`): the run's memory is one frame
    // taken from the OS here and handed down.
    let frame = match blaze_mem::Frame::with_reserve(1 << 30, blaze_mem::Tag::Other) {
        Ok(frame) => frame,
        Err(error) => {
            eprintln!("fork_smoke: reserving the entry frame: {error}");
            return ExitCode::FAILURE;
        }
    };
    let alloc = Alloc::of(&frame);
    let pid = std::process::id();
    // Canonical: `/tmp` is a link to `/private/tmp` on macOS.
    let base = if cfg!(target_os = "macos") { "/private/tmp" } else { "/tmp" };
    // Claim a private parent before cleanup can touch a path from an earlier run.
    let root = format!("{base}/blaze-fork-smoke-{pid}");
    if let Err(error) = std::fs::DirBuilder::new().mode(0o700).create(&root) {
        eprintln!("fork_smoke: creating {root}: {error}");
        return ExitCode::FAILURE;
    }
    let rows = [0u8, 1, 2];
    let suite = Smoke { temps: rows.map(|row| format!("{root}/{row}")) };
    let asked = rows.map(|row| Asked {
        row: u32::from(row),
        test: TestId([row; 32]),
        budget: Nanos(1_000_000_000),
    });
    let mut expected = 0;
    let mut sink = |finished: &blaze_run::zygote::Finished<'_>| {
        let (line, fits) = match (finished.row, finished.how) {
            (0, How::Reported(Said::Returned)) => ("passed".to_owned(), true),
            (1, How::Signal { number }) => (format!("signal {number}"), number == blaze_sys::posix::signal::SIGABRT),
            (2, How::TimedOut { after }) => (
                format!("timed out after {:.1} s ({} return addresses)",
                    Duration::from_nanos(after.0).as_secs_f64(), finished.stacks.len()),
                after.0 >= 1_000_000_000,
            ),
            (_, How::Reported(Said::Returned | Said::Panicked { .. } | Said::Refused { .. })
                | How::Signal { .. } | How::TimedOut { .. } | How::NoReport { .. }) => {
                (format!("unexpected: {:?}", finished.how), false)
            }
        };
        println!("row {}: {line}", finished.row);
        expected += usize::from(fits);
    };
    let result = zygote::run(&suite, &asked, 3, &Monotonic, &mut Quiet, alloc, &mut sink);
    let cleanup = std::fs::remove_dir_all(&root);
    if let Err(error) = &cleanup {
        eprintln!("fork_smoke: removing {root}: {error}");
    }
    if let Err(error) = result {
        eprintln!("fork_smoke: {error}");
        return ExitCode::FAILURE;
    }
    if cleanup.is_err() {
        return ExitCode::FAILURE;
    }
    match expected {
        3 => {
            println!("fork_smoke: 3 rows as expected");
            ExitCode::SUCCESS
        }
        n => {
            println!("fork_smoke: {n} of 3 rows as expected");
            ExitCode::FAILURE
        }
    }
}
