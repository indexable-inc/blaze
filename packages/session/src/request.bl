//! What a reader asks a session to do. Each request occupies one JSON line.

wire_types! {
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Request {
    /// Run this source as one cell. Started repeats the reader's name and assigns the cell number.
    Cell { by: String, source: String },
    /// Describe the saved value again, without running the cell. Use 7 for r7.
    Sample { cell: u32, ask: crate::Ask },
    /// Undo the cell's changes inside the session. Its outside effects remain.
    Undo { cell: u32 },
    /// Ask the running cell to stop. Its last event reports how it ended.
    Stop { cell: u32 },
}
}
