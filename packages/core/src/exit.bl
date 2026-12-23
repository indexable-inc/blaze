//! Every exit code a blaze process ends with on purpose, in one list ([`Exit`]): the CLI, the
//! daemon (`blaze serve`), the sandbox launchers and the children blaze forks before they exec.
//!
//! The enum's discriminants and both directions of conversion share the same status
//! constants. The compiler rejects duplicate discriminants. Every code is below 128,
//! where a shell's statuses for a process a signal ended begin ([`INTERRUPTED`]).
//!
//! The numbers are observed by scripts and tests: a code, once given, keeps its number.

use core::fmt;

mod status {
    pub(super) const USAGE: i32 = 1;
    pub(super) const NO_TESTS: i32 = 4;
    pub(super) const STOP_STALLED: i32 = 75;
    pub(super) const LOOP_STALLED: i32 = 76;
    pub(super) const MEMORY_CEILING: i32 = 77;
    pub(super) const UNHELD: i32 = 78;
    pub(super) const SERVED: i32 = 79;
    pub(super) const WORKERS_LOST: i32 = 80;
    pub(super) const FAILED: i32 = 101;
    pub(super) const COULD_NOT: i32 = 125;
    pub(super) const EXEC_FAILED: i32 = 127;
}

/// An exit code a blaze process ends with on purpose (the module's doc).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[repr(i32)]
pub enum Exit {
    /// The CLI refused its command line and did nothing: clap's code for a command line it
    /// refuses.
    Usage = status::USAGE,
    /// `blaze test` or `blaze bench` built what it was asked and ran no test: its selection (a
    /// name filter, `--skip`, a package with no tests) matched nothing, and no `--no-tests pass`
    /// said that is meant. The number is cargo-nextest's for the same end (`NO_TESTS_RUN`), so a
    /// script tells "nothing ran" from "a test failed" (101) by the code alone.
    NoTests = status::NO_TESTS,
    /// The daemon's stop made no progress for its bound (`serve::stop`): it ends without its
    /// image, having written what it was inside.
    StopStalled = status::STOP_STALLED,
    /// The daemon's loop did not finish a turn while nothing else moved for its stall bound
    /// (`serve::stop`): deadlocked, it reaped no child and answered no client, and ends having
    /// written what it was inside and which children it left unreaped.
    LoopStalled = status::LOOP_STALLED,
    /// The daemon's footprint passed its memory ceiling: its own watch (`serve::stop`) wrote what it held, by
    /// tag, and what each thread was inside, then ended it rather than let it take the machine
    /// down.
    MemoryCeiling = status::MEMORY_CEILING,
    /// The daemon was started to exit once nothing holds it (`BLAZE_DAEMON_EXIT_UNHELD`,
    /// `serve::unheld`), and no client or launcher connection was open for its grace: it
    /// stopped itself as `blaze stop` stops it, its image written.
    Unheld = status::UNHELD,
    /// A daemon started while another held its state found that one listening at its socket
    /// (two commands started one at once): it started none over it, and the command that
    /// started it connects to the one listening (`serve::hold`, `cli::daemon::connect`).
    Served = status::SERVED,
    /// The daemon's task watchdog (`serve::stuck`) found more threads stuck where nothing can
    /// unwind them (a lock or a signal that never comes) than its bound, a quarter of the
    /// workers and at least two: each failed its build, but the pool has lost them for good
    /// and a stuck thread holds what it held, so the daemon ends, having written what each
    /// thread was inside, and the next command starts a whole one.
    WorkersLost = status::WORKERS_LOST,
    /// A build or test failed, or the CLI met an error of its own: cargo's code for both.
    Failed = status::FAILED,
    /// A sandbox launcher could not make the sandbox, so the program it was given did not run:
    /// the code `env` ends with when it can't run what it is given.
    CouldNot = status::COULD_NOT,
    /// A child blaze forked could not exec its program (it is missing, not executable, or
    /// still open for writing): a shell's code for a command it could not run.
    ExecFailed = status::EXEC_FAILED,
}

impl Exit {
    /// Every code, in the list's order.
    pub const ALL: &'static [Exit] = &[
        Self::Usage,
        Self::NoTests,
        Self::StopStalled,
        Self::LoopStalled,
        Self::MemoryCeiling,
        Self::Unheld,
        Self::Served,
        Self::WorkersLost,
        Self::Failed,
        Self::CouldNot,
        Self::ExecFailed,
    ];

    /// Its number, the status the process ends with.
    #[must_use]
    pub const fn code(self) -> i32 {
        match self {
            Self::Usage => status::USAGE,
            Self::NoTests => status::NO_TESTS,
            Self::StopStalled => status::STOP_STALLED,
            Self::LoopStalled => status::LOOP_STALLED,
            Self::MemoryCeiling => status::MEMORY_CEILING,
            Self::Unheld => status::UNHELD,
            Self::Served => status::SERVED,
            Self::WorkersLost => status::WORKERS_LOST,
            Self::Failed => status::FAILED,
            Self::CouldNot => status::COULD_NOT,
            Self::ExecFailed => status::EXEC_FAILED,
        }
    }

    /// The code that names `code`; `None` for a code that is none of blaze's.
    #[must_use]
    pub const fn from_code(code: i32) -> Option<Exit> {
        match code {
            status::USAGE => Some(Self::Usage),
            status::NO_TESTS => Some(Self::NoTests),
            status::STOP_STALLED => Some(Self::StopStalled),
            status::LOOP_STALLED => Some(Self::LoopStalled),
            status::MEMORY_CEILING => Some(Self::MemoryCeiling),
            status::UNHELD => Some(Self::Unheld),
            status::SERVED => Some(Self::Served),
            status::WORKERS_LOST => Some(Self::WorkersLost),
            status::FAILED => Some(Self::Failed),
            status::COULD_NOT => Some(Self::CouldNot),
            status::EXEC_FAILED => Some(Self::ExecFailed),
            _ => None,
        }
    }

    /// The symbolic name of the code, for example `LOOP_STALLED`.
    #[must_use]
    pub const fn name(self) -> &'static str {
        match self {
            Self::Usage => "USAGE",
            Self::NoTests => "NO_TESTS",
            Self::StopStalled => "STOP_STALLED",
            Self::LoopStalled => "LOOP_STALLED",
            Self::MemoryCeiling => "MEMORY_CEILING",
            Self::Unheld => "UNHELD",
            Self::Served => "SERVED",
            Self::WorkersLost => "WORKERS_LOST",
            Self::Failed => "FAILED",
            Self::CouldNot => "COULD_NOT",
            Self::ExecFailed => "EXEC_FAILED",
        }
    }

    /// What a process that ended with it did, in one line.
    #[must_use]
    pub const fn describe(self) -> &'static str {
        match self {
            Self::Usage => "its command line was refused",
            Self::NoTests => "its test run ran no test",
            Self::StopStalled => "its stop made no progress for the stall bound, and it ended without its image",
            Self::LoopStalled => "its loop made no progress for the stall bound",
            Self::MemoryCeiling => "its footprint passed its memory ceiling",
            Self::Unheld => "no connection held it for its grace, and it stopped itself, its image written",
            Self::Served => "another daemon of its state listens at its socket, so it started none",
            Self::WorkersLost => "more of its threads were stuck for good than its bound, so it ended",
            Self::Failed => "a build or test failed, or blaze met an error of its own",
            Self::CouldNot => "its sandbox could not be made, so the program did not run",
            Self::ExecFailed => "it could not exec its program",
        }
    }
}

/// `76 (LOOP_STALLED: its loop made no progress for the stall bound)`.
impl fmt::Display for Exit {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{} ({}: {})", self.code(), self.name(), self.describe())
    }
}

/// The status of a process that caught an interrupt (Ctrl-C, SIGINT, 2 on every system blaze
/// runs on) and ended for it: a shell's `128 + SIGINT`, as if the signal had ended it. It is
/// no [`Exit`]: it says a signal, which every `Exit` stays below.
pub const INTERRUPTED: i32 = 128 + 2;

/// A process's exit code as said to a person: one of blaze's with its name and meaning
/// ([`Exit`]'s `Display`), any other as its number.
#[must_use]
pub fn said(code: i32) -> Said {
    Said(code)
}

/// What [`said`] returns.
#[derive(Clone, Copy, Debug)]
pub struct Said(i32);

impl fmt::Display for Said {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match Exit::from_code(self.0) {
            Some(exit) => exit.fmt(f),
            None => write!(f, "{}", self.0),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{Exit, said};

    #[test]
    fn every_exit_code_round_trips_and_stays_below_signal_deaths() {
        for &exit in Exit::ALL {
            assert_eq!(Exit::from_code(exit.code()), Some(exit), "{exit}");
            assert!(
                (1..128).contains(&exit.code()),
                "{exit} is not a code below a signal death's 128"
            );
        }
        assert_eq!(Exit::from_code(0), None);
        assert_eq!(
            said(76).to_string(),
            "76 (LOOP_STALLED: its loop made no progress for the stall bound)"
        );
        assert_eq!(said(3).to_string(), "3");
    }
}
