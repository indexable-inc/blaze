//! Apply byte-range edits to source files and render a unified diff.
//!
//! A consumer derives a set of [`Edit`]s (a byte range in some file, and the
//! text to splice in its place) from whatever analysis it runs, then hands them
//! here to be checked for overlap, applied, and diffed. The logic is corpus-
//! agnostic on purpose: `astlog` produces edits from tree-sitter rewrite
//! templates, and in ix `scipql` from Soufflé `edit` relations over a SCIP
//! index, and both share this one apply/diff/overlap path.
//!
//! Edits are keyed by `file`, an index into the `files`/`paths` slice the caller
//! passes, so the caller owns the file numbering. Callers must sort edits before
//! [`check_overlaps`]. [`apply`] sorts each file's edits internally.

#![forbid(unsafe_code)]

use core::fmt;
use std::collections::BTreeMap;
use std::path::PathBuf;

mod myers;

/// A source file the applier reads: its path and current contents. A named
/// alias (not a bare `(PathBuf, String)`) so signatures returning these stay
/// clear and the anonymous-tuple lint is satisfied.
pub type Source = (PathBuf, String);

/// One pending replacement of the byte range `start..end` in file `file` (an
/// index into the slice passed to [`apply`]/[`check_overlaps`]).
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct Edit {
    pub file: usize,
    pub start: usize,
    pub end: usize,
    pub replacement: String,
}

/// A file with all of its edits applied.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FileRewrite {
    pub path: PathBuf,
    pub content: String,
}

/// Two edits in the same file cover overlapping byte ranges, so applying both
/// is ambiguous. Reported instead of silently producing a corrupt splice.
#[derive(Debug)]
pub struct OverlapError {
    pub path: PathBuf,
    pub first_start: usize,
    pub first_end: usize,
    pub second_start: usize,
    pub second_end: usize,
}

impl fmt::Display for OverlapError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let Self { path, first_start, first_end, second_start, second_end } = self;
        write!(
            f,
            "overlapping edits in {}: [{first_start}, {first_end}) overlaps [{second_start}, \
             {second_end})",
            path.display()
        )
    }
}

impl core::error::Error for OverlapError {}

/// Fail if any two edits in the same file overlap.
///
/// `paths` is indexed by [`Edit::file`] (only used to name the file in the
/// error). `edits` must be sorted ascending by `(file, start, end)`; the check
/// then only has to compare each edit against its immediate successor.
///
/// # Errors
///
/// Returns [`OverlapError`] for the first overlapping pair found.
pub fn check_overlaps(paths: &[PathBuf], edits: &[Edit]) -> Result<(), OverlapError> {
    for pair in edits.windows(2) {
        let [first, second] = pair else {
            continue;
        };
        // `edits` is sorted, so the pair overlaps exactly when the later edit
        // starts before the earlier one ends.
        if first.file == second.file && second.start < first.end {
            return Err(OverlapError {
                path: paths.get(first.file).cloned().unwrap_or_default(),
                first_start: first.start,
                first_end: first.end,
                second_start: second.start,
                second_end: second.end,
            });
        }
    }
    Ok(())
}

/// Apply edits, returning only the files that changed.
///
/// `files` is `(path, contents)` indexed by [`Edit::file`]. A file is omitted
/// if its edits overlap, have invalid UTF-8 byte ranges, or the result cannot
/// fit in a string. Edits of one range keep the order given: of two
/// insertions at one offset, the one given first comes first in the text.
#[must_use]
pub fn apply(files: &[Source], edits: &[Edit]) -> Vec<FileRewrite> {
    // Allocate buckets only for edited files, regardless of corpus size.
    let mut by_file: BTreeMap<usize, Vec<&Edit>> = BTreeMap::new();
    for edit in edits {
        // An edit naming a file outside `files` has no text to splice into, so
        // there is nothing to apply it to; see the `file` note on [`Edit`].
        if edit.file < files.len() {
            by_file.entry(edit.file).or_default().push(edit);
        }
    }
    by_file
        .into_iter()
        .filter_map(|(file, mut file_edits)| {
            let (path, text) = files.get(file)?;
            // Stable and by place alone: their text never decides the order.
            file_edits.sort_by_key(|edit| (edit.start, edit.end));
            // Validate the entire file before allocating its output. A reversed
            // gap signals an overlap. Check both endpoints on the original.
            let mut cursor = 0;
            let mut len = 0usize;
            for edit in &file_edits {
                let gap = text.get(cursor..edit.start)?;
                text.get(edit.start..edit.end)?;
                len = len.checked_add(gap.len())?.checked_add(edit.replacement.len())?;
                cursor = edit.end;
            }
            let rest = text.get(cursor..)?;
            let mut content = String::new();
            if content.try_reserve_exact(len.checked_add(rest.len())?).is_err() {
                return None;
            }
            cursor = 0;
            for edit in file_edits {
                content.push_str(text.get(cursor..edit.start)?);
                content.push_str(&edit.replacement);
                cursor = edit.end;
            }
            content.push_str(rest);
            Some(FileRewrite { path: path.clone(), content })
        })
        .collect()
}

/// Unified diff of every rewrite against its original file contents.
///
/// `files` is the same `(path, contents)` slice given to [`apply`]; each
/// rewrite's original is looked up by path.
#[must_use]
pub fn unified_diff(files: &[Source], rewrites: &[FileRewrite]) -> String {
    let mut out = String::new();
    // Keep the first source for each requested path without rescanning the
    // corpus for every rewrite.
    let mut originals = BTreeMap::new();
    for rewrite in rewrites {
        originals.insert(rewrite.path.as_path(), None);
    }
    for (path, text) in files {
        if let Some(entry) = originals.get_mut(path.as_path()) {
            entry.get_or_insert(text.as_str());
        }
    }
    // All files in one patch draw from the same search budget.
    let mut remaining = 64 << 20;
    for rewrite in rewrites {
        let original = originals.get(rewrite.path.as_path()).copied().flatten().unwrap_or("");
        let label = rewrite.path.display();
        let (old_label, new_label) = (format!("a/{label}"), format!("b/{label}"));
        myers::unified(&mut out, original, &rewrite.content, &old_label, &new_label, 3, &mut remaining);
    }
    out
}

#[cfg(test)]
mod tests {
    use super::{Edit, FileRewrite, Source, apply, check_overlaps, unified_diff};
    use std::path::PathBuf;

    fn file(name: &str, text: &str) -> Source {
        (PathBuf::from(name), text.to_owned())
    }

    #[test]
    fn applies_multiple_edits_in_one_file_right_to_left() {
        let files = [file("a.rs", "let x = old_name(1);\nlet y = old_name(2);\n")];
        let edits = [
            Edit { file: 0, start: 8, end: 16, replacement: "new_name".to_owned() },
            Edit { file: 0, start: 29, end: 37, replacement: "new_name".to_owned() },
        ];
        let rewrites = apply(&files, &edits);
        assert_eq!(rewrites.len(), 1);
        assert_eq!(rewrites[0].content, "let x = new_name(1);\nlet y = new_name(2);\n");
    }

    #[test]
    fn unchanged_files_are_omitted() {
        let files = [file("a.rs", "keep me\n"), file("b.rs", "edit me\n")];
        let edits = [Edit { file: 1, start: 0, end: 4, replacement: "swap".to_owned() }];
        let rewrites = apply(&files, &edits);
        assert_eq!(rewrites.len(), 1);
        assert_eq!(rewrites[0].path, PathBuf::from("b.rs"));
    }

    #[test]
    fn overlapping_edits_are_rejected() {
        let paths = [PathBuf::from("a.rs")];
        let edits = [
            Edit { file: 0, start: 0, end: 5, replacement: "x".to_owned() },
            Edit { file: 0, start: 3, end: 8, replacement: "y".to_owned() },
        ];
        let Err(error) = check_overlaps(&paths, &edits) else {
            panic!("expected overlapping edits to be rejected: {edits:?}");
        };
        assert_eq!(error.first_end, 5);
        assert_eq!(error.second_start, 3);
    }

    #[test]
    fn invalid_spans_leave_the_entire_file_out() {
        let files = [file("a.rs", "éx")];
        for (start, end) in [(1, 2), (2, 1), (2, usize::MAX)] {
            let edits = [
                Edit { file: 0, start: 0, end: 0, replacement: "prefix".to_owned() },
                Edit { file: 0, start, end, replacement: String::new() },
            ];
            assert!(apply(&files, &edits).is_empty());
        }
    }

    #[test]
    fn rejects_overlaps_but_keeps_ordered_insertions_in_other_files() {
        let files = [file("a.rs", "abc"), file("b.rs", "é")];
        let edits = [
            Edit { file: 0, start: 1, end: 3, replacement: String::new() },
            Edit { file: 1, start: 2, end: 2, replacement: "z".to_owned() },
            Edit { file: 0, start: 0, end: 2, replacement: String::new() },
            Edit { file: 1, start: 2, end: 2, replacement: "a".to_owned() },
            Edit { file: usize::MAX, start: 0, end: 0, replacement: String::new() },
        ];
        assert_eq!(
            apply(&files, &edits),
            vec![FileRewrite { path: PathBuf::from("b.rs"), content: "éza".to_owned() }]
        );
    }

    #[test]
    fn adjacent_edits_do_not_overlap() {
        let paths = [PathBuf::from("a.rs")];
        let edits = [
            Edit { file: 0, start: 0, end: 5, replacement: "x".to_owned() },
            Edit { file: 0, start: 5, end: 8, replacement: "y".to_owned() },
        ];
        assert!(check_overlaps(&paths, &edits).is_ok());
    }

    #[test]
    fn diff_has_unified_header() {
        let files = [file("a.rs", "old\n")];
        let rewrites = [FileRewrite { path: PathBuf::from("a.rs"), content: "new\n".to_owned() }];
        let diff = unified_diff(&files, &rewrites);
        assert!(diff.contains("a/a.rs"));
        assert!(diff.contains("-old"));
        assert!(diff.contains("+new"));
    }
}
