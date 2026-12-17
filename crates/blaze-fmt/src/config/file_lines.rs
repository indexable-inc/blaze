// Follows `src/tools/rustfmt/src/config/file_lines.rs` at rust-lang/rust 12433c307 (MIT or Apache-2.0).

//! This module contains types and functions to support formatting specific line ranges.

use crate::iter::IterExt;
use core::alloc::Allocator;
use std::alloc::Global;
use std::collections::{BTreeMap, HashMap};
use std::path::PathBuf;
use std::sync::Arc;
use core::{cmp, fmt, iter, str};

use blaze_data::{Cursor, FromValue, ShapeError};

use crate::span::SourceFile;

/// A range of lines in a file, inclusive of both ends.
pub(crate) struct LineRange {
    pub(crate) file: Arc<SourceFile>,
    pub(crate) lo: usize,
    pub(crate) hi: usize,
}

/// Defines the name of an input - either a file or stdin.
#[derive(Clone, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub enum FileName {
    Real(PathBuf),
    Stdin,
}

impl From<crate::span::FileName> for FileName {
    fn from(name: crate::span::FileName) -> FileName {
        match name {
            crate::span::FileName::Real(real) => FileName::Real(real.into_local_path().unwrap_or_default()),
            crate::span::FileName::Custom(ref f) if f == "stdin" => FileName::Stdin,
            // An unavailable source carries its diagnostic as a synthetic name.
            crate::span::FileName::Custom(name) => FileName::Real(PathBuf::from(format!("<{name}>"))),
        }
    }
}

impl fmt::Display for FileName {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            FileName::Real(p) => write!(f, "{}", p.display()),
            FileName::Stdin => write!(f, "<stdin>"),
        }
    }
}

/// A `--file-lines` span's `file`: the text `stdin`, or a path.
impl<A: Allocator + Clone> FromValue<A> for FileName {
    fn from_value(c: &Cursor<'_, '_, A>) -> Result<FileName, ShapeError<A>> {
        Ok(match c.text()? {
            "stdin" => FileName::Stdin,
            path => FileName::Real(PathBuf::from(path)),
        })
    }
}

impl LineRange {
    pub(crate) fn file_name(&self) -> FileName {
        self.file.name.clone().into()
    }
}

/// A range that is inclusive of both ends.
#[derive(Clone, Copy, Debug, Eq, PartialEq, PartialOrd, Ord)]
pub struct Range {
    lo: usize,
    hi: usize,
}

impl<'a> From<&'a LineRange> for Range {
    fn from(range: &'a LineRange) -> Range {
        Range::new(range.lo, range.hi)
    }
}

impl fmt::Display for Range {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}..{}", self.lo, self.hi)
    }
}

impl Range {
    pub fn new(lo: usize, hi: usize) -> Range {
        Range { lo, hi }
    }

    fn is_empty(self) -> bool {
        self.lo > self.hi
    }

    fn contains(self, other: Range) -> bool {
        if other.is_empty() {
            true
        } else {
            !self.is_empty() && self.lo <= other.lo && self.hi >= other.hi
        }
    }

    fn intersects(self, other: Range) -> bool {
        if self.is_empty() || other.is_empty() {
            false
        } else {
            (self.lo <= other.hi && other.hi <= self.hi)
                || (other.lo <= self.hi && self.hi <= other.hi)
        }
    }

    fn adjacent_to(self, other: Range) -> bool {
        if self.is_empty() || other.is_empty() {
            false
        } else {
            self.hi.checked_add(1) == Some(other.lo) || other.hi.checked_add(1) == Some(self.lo)
        }
    }

    /// Returns a new `Range` with lines from `self` and `other` if they were adjacent or
    /// intersect; returns `None` otherwise.
    fn merge(self, other: Range) -> Option<Range> {
        if self.adjacent_to(other) || self.intersects(other) {
            Some(Range::new(
                cmp::min(self.lo, other.lo),
                cmp::max(self.hi, other.hi),
            ))
        } else {
            None
        }
    }
}

/// A set of lines in files.
///
/// It is represented as a multimap keyed on file names, with values a collection of
/// non-overlapping ranges sorted by their start point. An inner `None` is interpreted to mean all
/// lines in all files.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct FileLines(Option<Arc<BTreeMap<FileName, Vec<Range>>>>);

impl fmt::Display for FileLines {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match &self.0 {
            None => write!(f, "None")?,
            Some(map) => {
                for (file_name, ranges) in map.iter() {
                    write!(f, "{file_name}: ")?;
                    write!(f, "{}\n", ranges.iter().format(", "))?;
                }
            }
        };
        Ok(())
    }
}

/// Normalizes the ranges so that the invariants for `FileLines` hold: ranges are non-overlapping,
/// and ordered by their start point.
fn normalize_ranges(ranges: &mut HashMap<FileName, Vec<Range>>) {
    for ranges in ranges.values_mut() {
        ranges.retain(|range| !range.is_empty());
        ranges.sort_unstable();
        ranges.dedup_by(|next, previous| {
            if let Some(merged) = previous.merge(*next) {
                *previous = merged;
                true
            } else {
                false
            }
        });
    }
}

impl FileLines {
    /// Creates a `FileLines` that contains all lines in all files.
    pub(crate) fn all() -> FileLines {
        FileLines(None)
    }

    /// Returns `true` if this `FileLines` contains all lines in all files.
    pub fn is_all(&self) -> bool {
        self.0.is_none()
    }

    pub fn from_ranges(mut ranges: HashMap<FileName, Vec<Range>>) -> FileLines {
        normalize_ranges(&mut ranges);
        // Config getters clone their values, including on every formatted line.
        FileLines(Some(Arc::new(ranges.into_iter().collect())))
    }

    /// Returns an iterator over the files contained in `self`.
    pub fn files(&self) -> Files<'_> {
        Files(self.0.as_deref().map(BTreeMap::keys))
    }

    /// Disjoint ranges have increasing end points. Only the first range ending at
    /// or after `lo` can contain the query or begin its first intersection.
    fn candidate(&self, file_name: &FileName, lo: usize) -> Option<Range> {
        let map = self.0.as_ref()?;
        let ranges = map
            .get(file_name)
            .or_else(|| map.get(&canonicalize_path_string(file_name)?))?;
        ranges.get(ranges.partition_point(|r| r.hi < lo)).copied()
    }

    /// Returns `true` if any lines in `range` are in `self`.
    pub(crate) fn intersects(&self, range: &LineRange) -> bool {
        self.is_all() || self.candidate(&range.file_name(), range.lo)
            .is_some_and(|r| r.intersects(Range::from(range)))
    }

    /// Returns `true` if `line` from `file_name` is in `self`.
    pub(crate) fn contains_line(&self, file_name: &FileName, line: usize) -> bool {
        self.contains_range(file_name, line, line)
    }

    /// Returns `true` if all the lines between `lo` and `hi` from `file_name` are in `self`.
    pub(crate) fn contains_range(&self, file_name: &FileName, lo: usize, hi: usize) -> bool {
        let query = Range::new(lo, hi);
        self.is_all() || self.candidate(file_name, if query.is_empty() { 0 } else { lo })
            .is_some_and(|r| r.contains(query))
    }
}

/// `FileLines` files iterator.
pub struct Files<'a>(Option<::std::collections::btree_map::Keys<'a, FileName, Vec<Range>>>);

impl<'a> iter::Iterator for Files<'a> {
    type Item = &'a FileName;

    fn next(&mut self) -> Option<&'a FileName> {
        self.0.as_mut().and_then(Iterator::next)
    }
}

fn canonicalize_path_string(file: &FileName) -> Option<FileName> {
    match *file {
        FileName::Real(ref path) => path.canonicalize().ok().map(FileName::Real),
        FileName::Stdin => Some(FileName::Stdin),
    }
}

/// Why `--file-lines` is refused: its text is not JSON, or not a list of `{"file", "range"}`
/// spans (the path in it named), or a file it names has no canonical path.
#[derive(Debug)]
pub enum FileLinesError {
    Json(blaze_json::FromJsonError<Global>),
    CannotCanonicalize(FileName),
}

impl fmt::Display for FileLinesError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            FileLinesError::Json(e) => write!(f, "{e}"),
            FileLinesError::CannotCanonicalize(file) => write!(f, "Can't canonicalize {file}"),
        }
    }
}

impl core::error::Error for FileLinesError {}

// This impl is needed for `Config::override_value` to work for use in tests.
impl str::FromStr for FileLines {
    type Err = FileLinesError;

    fn from_str(s: &str) -> Result<FileLines, Self::Err> {
        // The crate's allocator is still the global one (config/mod.rs reads rustfmt.toml in
        // it too); `FromStr` has no allocator to take.
        let v: Vec<JsonSpan> =
            blaze_json::from_slice_in(s.as_bytes(), blaze_json::Limits::SHIPPED, Global)
                .map_err(FileLinesError::Json)?;
        let mut m = HashMap::new();
        for js in v {
            let (s, r) = JsonSpan::into_tuple(js)?;
            m.entry(s).or_insert_with(Vec::new).push(r);
        }
        Ok(FileLines::from_ranges(m))
    }
}

/// One span of `--file-lines`: `{"file": "src/lib.rs", "range": [7, 13]}`.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Debug)]
struct JsonSpan {
    file: FileName,
    range: (usize, usize),
}

/// What `range` holds that is not two line numbers.
const TWO_LINES: &str = "a list of exactly two line numbers, the first and the last";

/// Strict, as serde's derive with a tuple was and more: a key other than `file` and `range` is
/// refused, naming it (serde's derive let one through).
impl<A: Allocator + Clone> FromValue<A> for JsonSpan {
    fn from_value(c: &Cursor<'_, '_, A>) -> Result<JsonSpan, ShapeError<A>> {
        c.fields(|f| {
            let file = f.take("file")?;
            let range = f.cursor("range")?;
            if range.list()?.len() != 2 {
                return Err(range.invalid("line range", &TWO_LINES));
            }
            let lo = range.index(0)?.get()?;
            let hi = range.index(1)?.get()?;
            if lo > hi {
                return Err(range.invalid("line range", &"first line must not exceed the last"));
            }
            Ok(JsonSpan { file, range: (lo, hi) })
        })
    }
}

impl JsonSpan {
    fn into_tuple(self) -> Result<(FileName, Range), FileLinesError> {
        let (lo, hi) = self.range;
        let canonical = canonicalize_path_string(&self.file)
            .ok_or(FileLinesError::CannotCanonicalize(self.file))?;
        Ok((canonical, Range::new(lo, hi)))
    }
}

// rustfmt's serde impls of `FileLines` (a panic and an `unreachable!`, there only so `Config`
// derived serde) are gone: `ConfigType for FileLines` refuses it in rustfmt.toml by name
// (`Refusal::CliOnly`) and has no TOML form (`NoTomlForm::CliOnly`).

#[cfg(test)]
mod tests {
    use super::{FileLines, FileName, HashMap, Range, TWO_LINES};

    #[test]
    fn spans_read_from_json_merge_per_file() {
        let source = r#"[{"file":"stdin","range":[1,3]},{"file":"stdin","range":[4,6]}]"#;
        let Ok(read) = source.parse::<FileLines>() else {
            panic!("invalid FileLines fixture");
        };
        assert_eq!(read, FileLines::from_ranges(HashMap::from([(FileName::Stdin, vec![Range::new(1, 6)])])));
    }

    /// The strict read refuses a key no field takes and a range of three numbers, each at
    /// its path.
    #[test]
    fn a_span_of_another_shape_is_refused_at_its_path() {
        let refused = |text: &str| text.parse::<FileLines>().unwrap_err().to_string();
        let extra = refused(r#"[{"file":"stdin","range":[1,2],"rnage":3}]"#);
        assert!(extra.starts_with(r#"[0]: unknown field "rnage""#), "{extra}");
        let three = refused(r#"[{"file":"stdin","range":[1,2,3]}]"#);
        assert_eq!(three, format!("[0].range: not a line range: {TWO_LINES}"));
    }
}
