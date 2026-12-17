//! Atomic batches of UTF-8 byte-range edits. Independent of syntax and conversion policy.

use alloc::{borrow::ToOwned, string::String, vec::Vec};

/// One byte-range text replacement derived from an AST node's `TextRange`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SpanEdit {
    pub start: usize,
    pub end: usize,
    pub replacement: String,
}

/// Apply an entire batch or preserve the original if any range is invalid or overlaps.
/// Same-position insertions keep caller order and precede a replacement starting there.
pub fn apply_span_edits(src: &str, edits: Vec<SpanEdit>) -> String {
    try_apply_span_edits(src, edits).unwrap_or_else(|| src.to_owned())
}

pub(super) fn try_apply_span_edits(src: &str, mut edits: Vec<SpanEdit>) -> Option<String> {
    edits.sort_by_key(|edit| (edit.start, edit.end));
    let mut cursor = 0;
    let mut out = String::new();
    if out.try_reserve(src.len()).is_err() { return None; }
    for edit in edits {
        // Both slices must exist, including for empty edits inside a multibyte character.
        let unchanged = src.get(cursor..edit.start)?;
        src.get(edit.start..edit.end)?;
        if out.try_reserve(unchanged.len().checked_add(edit.replacement.len())?).is_err() { return None; }
        out.push_str(unchanged);
        out.push_str(&edit.replacement);
        cursor = edit.end;
    }
    let tail = src.get(cursor..)?;
    if out.try_reserve(tail.len()).is_err() { return None; }
    out.push_str(tail);
    Some(out)
}
