//! All that a reader can learn of a session.
use crate::Sample;
wire_types! {

#[derive(Clone, Debug, PartialEq)]
pub struct Event {
    /// Counts up over the session, without gaps. A reader that lost its connection asks for all after the last it has.
    pub seq: u64,
    /// `7` for the cell whose value is `r7`.
    pub cell: u32,
    pub what: What,
}

#[derive(Clone, Debug, PartialEq)]
pub enum What {
    /// `by` names the reader that sent the cell.
    Started { by: String, source: String },
    /// The session changed the cell before it ran.
    Edited { behavior: String, edit: Edit },
    /// The session could go on with one of these edits and waits for a choice.
    Choice { behavior: String, options: Vec<Fix> },
    Problem(Problem),
    /// A piece of what the program printed. The session keeps all of it, and `at` is the place of this piece.
    Output { stream: Stream, at: u64, bytes: Vec<u8> },
    /// Something outside the session was read or changed. It stays done if the cell is undone.
    Touched(Touch),
    /// `grant` is what would allow it, as it is written after `--grant`.
    Refused { touch: Touch, grant: String },
    Value { name: String, ty: String, sample: Sample },
    /// The last event of a cell.
    Ended { how: Ending, micros: u64 },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Ending {
    Done,
    /// The cell did not compile, so nothing ran.
    Refused,
    /// The cell ended with an error, by `?`. The value says which.
    Failed { ty: String, message: String },
    Panicked { message: String, at: Option<Place> },
    Stopped { limit: Limit },
    /// The process is gone, for example by a crash. All values are as they were before the cell.
    Crashed { signal: Option<u32> },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Limit { Time, Memory, Output, Asked }

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Problem {
    pub level: Level,
    /// `E0425`, or the name of a rule. Absent for a mistake in the grammar.
    pub code: Option<String>,
    pub message: String,
    pub at: Place,
    /// Other places that the message speaks of, each with what it is.
    pub also: Vec<Note>,
    pub fixes: Vec<Fix>,
    /// The `seq` of the problem that this one follows from.
    pub because: Option<u64>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Level { Error, Warning }

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Note { pub at: Place, pub text: String }

/// The compiler has tried it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Fix {
    pub says: String,
    pub edits: Vec<Edit>,
    /// Problems that remain with it, and new ones.
    pub leaves: u32,
    pub adds: u32,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Edit { pub at: Place, pub new: String }

/// Bytes `start..end` of a cell or a file.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Place { pub source: Source, pub start: u32, pub end: u32, pub line: u32 }

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Source {
    Cell(u32),
    /// Relative to the root of the project, with `/`.
    File(String),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Stream { Out, Err }

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Touch { pub act: Act, pub target: String }

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Act { Read, Write, Create, Remove, Connect, Listen, Start, Env }
}
