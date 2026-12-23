//! The start of a value, as data.

wire_types! {
/// How much of a value to describe. A sample is never larger.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Ask {
    /// Where to start inside the value.
    pub path: Vec<Step>,
    /// Skip this many list items or bytes at `path`. Resume text at the next character boundary.
    pub skip: u64,
    /// Items of each list.
    pub items: u32,
    /// Bytes of each text or byte string. The cut is between characters.
    pub text: u32,
    /// Lists and records inside each other.
    pub depth: u32,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Step {
    Field(String),
    Item(u64),
}

}
/// Describing a value changes nothing, reads nothing from outside, and takes time by what `ask` allows and not by the size of the value.
pub trait Describe {
    /// A step that does not fit returns `Sample::InvalidStep`.
    fn describe(self, ask: Ask) -> Sample;
}

wire_types! {

#[derive(Clone, Debug, PartialEq)]
pub enum Sample {
    /// The requested path has a missing field, an out-of-range index or the wrong kind of step.
    InvalidStep,
    Unit,
    Bool(bool),
    /// As Blaze writes it. JSON numbers and `f64` would lose digits.
    Number(String),
    Text { start: String, len: u64 },
    Bytes { start: Vec<u8>, len: u64 },
    /// `len` is absent if counting would take work, as for a query that has not run.
    List { items: Vec<Sample>, len: Option<u64> },
    /// A struct, a tuple (fields `0`, `1`), or a variant of an enum.
    Record { name: String, variant: Option<String>, fields: Vec<Field>, private: u32 },
    /// A value that says nothing about its inside, such as a function.
    Opaque { ty: String },
    /// There is a value here, deeper than was asked.
    Deeper { ty: String },
}

#[derive(Clone, Debug, PartialEq)]
pub struct Field {
    pub name: String,
    pub value: Sample,
}
}
