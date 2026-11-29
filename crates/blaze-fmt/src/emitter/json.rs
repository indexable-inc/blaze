// Follows `src/tools/rustfmt/src/emitter/json.rs` at rust-lang/rust 12433c307 (MIT or Apache-2.0).

use core::alloc::Allocator;

use blaze_data::{Map, ToValue, Value};
use blaze_json::{BytesAs, KeyOrder, Style, WriteOptions};
use blaze_own::Alloc;

use super::*;
use crate::rustfmt_diff::{DiffLine, Mismatch, make_diff};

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
    original_begin_line: u32,
    original_end_line: u32,
    expected_begin_line: u32,
    expected_end_line: u32,
    original: String,
    expected: String,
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
                ("original_begin_line", self.original_begin_line.to_value(a())),
                ("original_end_line", self.original_end_line.to_value(a())),
                ("expected_begin_line", self.expected_begin_line.to_value(a())),
                ("expected_end_line", self.expected_end_line.to_value(a())),
                ("original", self.original.to_value(a())),
                ("expected", self.expected.to_value(a())),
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
        let text = match blaze_json::to_string_of_in(&self.mismatched_files, JSON, self.alloc) {
            Ok(text) => text,
            Err(error) => unreachable!("a mismatch holds no bytes and no float, so JSON says all of it: {error}"),
        };
        output.write_all(text.as_str().as_bytes())?;
        writeln!(output)
    }

    pub(crate) fn emit_formatted_file(
        &mut self,
        _output: &mut impl Write,
        FormattedFile {
            filename,
            original_text,
            formatted_text,
        }: FormattedFile<'_>,
    ) -> Result<EmitterResult, io::Error> {
        const CONTEXT_SIZE: usize = 0;
        let diff = make_diff(original_text, formatted_text, CONTEXT_SIZE);
        let has_diff = !diff.is_empty();

        if has_diff {
            self.add_misformatted_file(filename, diff)?;
        }

        Ok(EmitterResult { has_diff })
    }
}

impl JsonEmitter<'_> {
    fn add_misformatted_file(
        &mut self,
        filename: &FileName,
        diff: Vec<Mismatch>,
    ) -> Result<(), io::Error> {
        let mut mismatches = Vec::with_capacity(diff.len());
        for mismatch in diff {
            let original_begin_line = mismatch.line_number_orig;
            let expected_begin_line = mismatch.line_number;
            let mut original_end_line = original_begin_line;
            let mut expected_end_line = expected_begin_line;
            let mut original_line_counter = 0;
            let mut expected_line_counter = 0;
            let mut original = String::new();
            let mut expected = String::new();

            for line in mismatch.lines {
                match line {
                    DiffLine::Expected(msg) => {
                        expected_end_line = expected_begin_line + expected_line_counter;
                        expected_line_counter += 1;
                        expected.push_str(&msg);
                        expected.push('\n');
                    }
                    DiffLine::Resulting(msg) => {
                        original_end_line = original_begin_line + original_line_counter;
                        original_line_counter += 1;
                        original.push_str(&msg);
                        original.push('\n');
                    }
                    DiffLine::Context(_) => continue,
                }
            }

            mismatches.push(MismatchedBlock {
                original_begin_line,
                original_end_line,
                expected_begin_line,
                expected_end_line,
                original,
                expected,
            });
        }
        self.mismatched_files.push(MismatchedFile {
            name: format!("{filename}"),
            mismatches,
        });
        Ok(())
    }
}
