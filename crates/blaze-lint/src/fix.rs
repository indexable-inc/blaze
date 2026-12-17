//! Applying fixes: a pure function from an item's text and the edits chosen to the new text.
//! Edits that overlap are refused, never merged or dropped: two fixes that touch one byte are a
//! choice for a person.

use blaze_own::Alloc;
use blaze_own::cap::{String, Vec};

use crate::{Findings, Span};

/// Why a set of edits could not be applied.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FixError {
    /// Two edits touch the same bytes, or insert at the same point.
    Overlap { first: Span, second: Span },
    /// An edit's range ends past the text or starts after it ends.
    OutOfRange { range: Span },
    /// An edit's range splits a character at byte `at`.
    NotCharBoundary { at: u32 },
    /// The combined output cannot fit in a single string allocation.
    OutputTooLarge,
}

/// `text` with every edit of `edits` (an item-relative range and its replacement) made at once.
/// The order of `edits` does not matter; overlapping edits are refused.
/// Free the returned string with the same allocator.
pub fn apply(text: &str, edits: &[(Span, &str)], alloc: Alloc<'_>) -> Result<String, FixError> {
    with alloc = alloc {
        apply_edits(text, edits)
    }
}

fn apply_edits(text: &str, edits: &[(Span, &str)]) -> Result<String, FixError> using alloc: Alloc<'_> {
    for (range, _) in edits {
        if range.start > range.end || crate::index(range.end) > text.len() {
            return Err(FixError::OutOfRange { range: *range });
        }
        for end in [range.start, range.end] {
            if !text.is_char_boundary(crate::index(end)) {
                return Err(FixError::NotCharBoundary { at: end });
            }
        }
    }
    let mut order = Vec::with_capacity(edits.len());
    order.extend_from_iter(0..edits.len());
    order.sort_unstable_by_key(|at| (edits[*at].0.start, edits[*at].0.end));
    for pair in order.windows(2) {
        let (first, second) = (edits[pair[0]].0, edits[pair[1]].0);
        // Touching ends are apart, unless both are one point (two insertions there).
        let apart = first.end < second.start || (first.end == second.start && !(first.is_empty() && second.is_empty()));
        if !apart {
            order.free();
            return Err(FixError::Overlap { first, second });
        }
    }
    // The ranges are disjoint. Subtract all removed bytes first, since
    // replacement strings can share storage and their lengths can overflow.
    let retained = edits.iter().fold(text.len(), |len, (range, _)| len - crate::index(range.len()));
    let size = edits.iter().try_fold(retained, |len, (_, new)| len.checked_add(new.len()));
    let Some(size) = size.filter(|&len| isize::try_from(len).is_ok()) else {
        order.free();
        return Err(FixError::OutputTooLarge);
    };
    let mut out = String::with_capacity(size);
    let mut at = 0usize;
    for index in order.iter() {
        let (range, new) = edits[*index];
        out.push_str(&text[at..crate::index(range.start)]);
        out.push_str(new);
        at = crate::index(range.end);
    }
    order.free();
    out.push_str(&text[at..]);
    Ok(out)
}

/// `text` with the first fix of every finding of `findings` made: the result `blaze check --fix`
/// writes when every finding's first fix is chosen.
/// Free the returned string with the same allocator.
pub fn apply_all(text: &str, findings: &Findings<'_>, alloc: Alloc<'_>) -> Result<String, FixError> {
    with alloc = alloc {
        let mut edits = Vec::new();
        for finding in findings.list.iter() {
            if let Some(fix) = findings.fixes_of(finding).first() {
                for edit in findings.edits_of(fix) {
                    edits.push((edit.range, findings.text_of(edit)));
                }
            }
        }
        let result = apply_edits(text, &edits);
        edits.free();
        result
    }
}
