//! All that a reader can learn of a session.
use crate::Sample;

#[derive(Clone, Debug, PartialEq)]
struct Event {
    /// Counts up over the session, without gaps. A reader that lost its connection asks for all after the last it has.
    seq: u64,
    /// `7` for the cell whose value is `r7`.
    cell: u32,
    what: What,
}

#[derive(Clone, Debug, PartialEq)]
enum What {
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
enum Ending {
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
enum Limit { Time, Memory, Output, Asked }

#[derive(Clone, Debug, PartialEq, Eq)]
struct Problem {
    level: Level,
    /// `E0425`, or the name of a rule. Absent for a mistake in the grammar.
    code: Option<String>,
    message: String,
    at: Place,
    /// Other places that the message speaks of, each with what it is.
    also: Vec<Note>,
    fixes: Vec<Fix>,
    /// The `seq` of the problem that this one follows from.
    because: Option<u64>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Level { Error, Warning }

#[derive(Clone, Debug, PartialEq, Eq)]
struct Note { at: Place, text: String }

/// The compiler has tried it.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Fix {
    says: String,
    edits: Vec<Edit>,
    /// Problems that remain with it, and new ones.
    leaves: u32,
    adds: u32,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct Edit { at: Place, new: String }

/// Bytes `start..end` of a cell or a file.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Place { source: Source, start: u32, end: u32, line: u32 }

#[derive(Clone, Debug, PartialEq, Eq)]
enum Source {
    Cell(u32),
    /// Relative to the root of the project, with `/`.
    File(String),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Stream { Out, Err }

#[derive(Clone, Debug, PartialEq, Eq)]
struct Touch { act: Act, target: String }

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Act { Read, Write, Create, Remove, Connect, Listen, Start, Env }
