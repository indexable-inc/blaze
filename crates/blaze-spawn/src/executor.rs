//! The executor seam (READINESS.md 1a, S2) and the sandbox-off refusal's type (S5).
//!
//! The strategy that answers a spawn is a value (`&dyn Executor`), chosen once per command by its
//! setting (rule 78). `Off` is the strategy when no sandbox runs on this machine: it refuses every
//! spawn by name and never runs the program natively (rule 3; D92, D94).

use core::fmt;

use blaze_own::cap::String;
use blaze_own::{Alloc, DropWith};

use crate::{SpawnAnswer, SpawnRequest};

/// The bytes behind a request's `reads` and `present`, by guest path.
pub trait Files {
    fn bytes(&self, path: &str) -> Option<&[u8]>;
}

/// A strategy that answers spawn requests.
pub trait Executor {
    /// The strategy's name, for the profile and for messages.
    fn name(&self) -> &'static str;

    /// The answer to `request`, made in `alloc`, or the typed refusal naming the program.
    fn answer(
        &self,
        request: &SpawnRequest,
        files: &dyn Files,
    ) -> Result<SpawnAnswer, SpawnRefused> using alloc: Alloc<'_>;
}

/// Why no sandbox runs on this machine.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum NoSandbox {
    /// The owner's guard file is absent (D94).
    OwnerHasNotAllowed,
    /// A macOS tool needs an Apple userland this host does not have (open question Q1).
    NoAppleUserland,
    /// The program has no pinned bytes.
    ToolNotPinned,
}

impl fmt::Display for NoSandbox {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            NoSandbox::OwnerHasNotAllowed => "the owner has not allowed hvbox to run (D94)",
            NoSandbox::NoAppleUserland => "this host has no Apple userland for a macOS tool (an open question for the owner)",
            NoSandbox::ToolNotPinned => "the tool has no pinned bytes",
        })
    }
}

/// Why a spawn got no answer. Every variant names the program first.
#[blaze::linear]
#[derive(PartialEq, Eq)]
pub enum SpawnRefused {
    /// No sandbox runs here; the program is not run natively.
    NoSandbox { program: String, why: NoSandbox },
    /// The sandbox stopped the program at its deadline.
    Deadline { program: String, after_ms: u64 },
    /// The sandbox refused something the program did, named in `what`.
    Refused { program: String, what: String },
    /// The sandbox's helper ended without an answer.
    Helper { program: String, status: i32, last_line: String },
}

impl fmt::Display for SpawnRefused {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            SpawnRefused::NoSandbox { program, why } => write!(
                f,
                "{program}: runs only in the deterministic sandbox, which is off on this machine: {why} (D92, D94); not run natively (rule 3)",
                program = program.as_str()
            ),
            SpawnRefused::Deadline { program, after_ms } => {
                write!(f, "{program}: the sandbox stopped it at its deadline, after {after_ms} ms", program = program.as_str())
            }
            SpawnRefused::Refused { program, what } => write!(
                f,
                "{program}: the sandbox refused it: {what}",
                program = program.as_str(), what = what.as_str(),
            ),
            SpawnRefused::Helper { program, status, last_line } => {
                write!(
                    f,
                    "{program}: the sandbox's helper ended with status {status} and no answer: {last_line}",
                    program = program.as_str(),
                    last_line = last_line.as_str(),
                )
            }
        }
    }
}

impl fmt::Debug for SpawnRefused {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, f)
    }
}

impl core::error::Error for SpawnRefused {}

impl DropWith<Alloc<'_>> for SpawnRefused {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'_>) {
        match self {
            Self::NoSandbox { program, .. } | Self::Deadline { program, .. } => program.drop_with(alloc),
            Self::Refused { program, what } => {
                program.drop_with(alloc);
                what.drop_with(alloc);
            }
            Self::Helper { program, last_line, .. } => {
                program.drop_with(alloc);
                last_line.drop_with(alloc);
            }
        }
    }
}

/// The strategy when no sandbox runs: every spawn is refused, naming the program and why.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Off {
    pub why: NoSandbox,
}

impl Executor for Off {
    fn name(&self) -> &'static str {
        "off"
    }

    fn answer(
        &self,
        request: &SpawnRequest,
        _files: &dyn Files,
    ) -> Result<SpawnAnswer, SpawnRefused> using alloc: Alloc<'_> {
        Err(SpawnRefused::NoSandbox { program: String::from_str(&request.program.name), why: self.why })
    }
}
