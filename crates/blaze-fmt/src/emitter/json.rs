// Follows `src/tools/rustfmt/src/emitter/json.rs` at rust-lang/rust 12433c307 (MIT or Apache-2.0).

use core::alloc::Allocator;

use blaze_data::{Map, ToValue, Value};
use blaze_json::{BytesAs, KeyOrder, Style, WriteOptions};
use blaze_own::Alloc;

use std::io::{self, Write};
use crate::FileName;
use crate::rustfmt_diff::{DiffLine, Mismatch};

/// rustfmt's JSON (serde_json's `to_writer` over serde's derive): one line, no blanks, each
/// struct's keys in declaration order. blaze-json escapes a string as serde_json does (`\"`,
/// `\\`, `\n`, `\r`, `\t`, `\b`, `\f`, any other byte below 0x20 as `\u00xx` in lowercase hex,
/// nothing else) and writes integers in decimal, so the bytes are rustfmt's.
const JSON: WriteOptions =
    WriteOptions { style: Style::Compact, keys: KeyOrder::Insertion, bytes: BytesAs::Refuse };

/// The mismatches of a run, written as one JSON array by the footer.
#[derive(Debug)]
pub(crate) struct JsonEmitter<'a> {
    mismatched_files: Vec<MismatchedFile>,
    /// What the footer builds and writes the JSON in: the session's, handed to `Session::new`.
    alloc: Alloc<'a>,
}

#[derive(Debug, Default, PartialEq)]
struct MismatchedBlock {
    original: ChangedLines,
    expected: ChangedLines,
}

#[derive(Debug, Default, PartialEq)]
struct ChangedLines {
    begin: u32,
    end: u32,
    text: String,
}

impl ChangedLines {
    fn new(begin: u32) -> Self {
        Self { begin, end: begin, text: String::new() }
    }

    fn push(&mut self, line: &str) {
        // Even an empty line contributes a newline. The end is inclusive.
        if !self.text.is_empty() {
            self.end = self.end.saturating_add(1);
        }
        self.text.push_str(line);
        self.text.push('\n');
    }
}

#[derive(Debug, Default, PartialEq)]
struct MismatchedFile {
    name: String,
    mismatches: Vec<MismatchedBlock>,
}

/// `fields` as a map, in their order, in `alloc`.
fn map_of<A: Allocator + Clone, const N: usize>(fields: [(&str, Value<A>); N], alloc: A) -> Value<A> {
    let mut map = Map::with_capacity_in(N, alloc.clone());
    for (key, value) in fields {
        map.insert(blaze_own::String::from_str_in(key, alloc.clone()), value);
    }
    Value::Map(map)
}

impl<A: Allocator + Clone> ToValue<A> for MismatchedBlock {
    fn to_value(&self, alloc: A) -> Value<A> {
        let a = || alloc.clone();
        map_of(
            [
                ("original_begin_line", self.original.begin.to_value(a())),
                ("original_end_line", self.original.end.to_value(a())),
                ("expected_begin_line", self.expected.begin.to_value(a())),
                ("expected_end_line", self.expected.end.to_value(a())),
                ("original", self.original.text.to_value(a())),
                ("expected", self.expected.text.to_value(a())),
            ],
            a(),
        )
    }
}

impl<A: Allocator + Clone> ToValue<A> for MismatchedFile {
    fn to_value(&self, alloc: A) -> Value<A> {
        let a = || alloc.clone();
        map_of([("name", self.name.to_value(a())), ("mismatches", self.mismatches.to_value(a()))], a())
    }
}

impl<'a> JsonEmitter<'a> {
    pub(crate) fn new(alloc: Alloc<'a>) -> JsonEmitter<'a> {
        JsonEmitter {
            mismatched_files: Vec::new(),
            alloc,
        }
    }

    pub(crate) fn emit_footer(&self, output: &mut impl Write) -> Result<(), io::Error> {
        let text = blaze_json::to_string_of_in(&self.mismatched_files, JSON, self.alloc)
            .map_err(|error| io::Error::new(io::ErrorKind::InvalidData, error.to_string()))?;
        output.write_all(text.as_str().as_bytes())?;
        writeln!(output)
    }

    pub(super) fn add_misformatted_file(&mut self, filename: &FileName, diff: Vec<Mismatch>) {
        let mut mismatches = Vec::with_capacity(diff.len().min(crate::MAX_INITIAL_CAPACITY));
        for mismatch in diff {
            let mut original = ChangedLines::new(mismatch.line_number_orig);
            let mut expected = ChangedLines::new(mismatch.line_number);
            for line in mismatch.lines {
                match line {
                    DiffLine::Expected(msg) => expected.push(&msg),
                    DiffLine::Resulting(msg) => original.push(&msg),
                    DiffLine::Context(_) => continue,
                }
            }
            mismatches.push(MismatchedBlock { original, expected });
        }
        self.mismatched_files.push(MismatchedFile {
            name: format!("{filename}"),
            mismatches,
        });
    }
}
