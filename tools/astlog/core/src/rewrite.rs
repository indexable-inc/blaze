//! Rewrites: the engine's planned text actions as byte-range edits. The apply / diff / overlap
//! mechanics live in the shared `edit-applier` crate; this module only places each action at its
//! node and adapts the tree-sitter [`Corpus`] to the applier's `(path, contents)` view.

use std::path::PathBuf;

use astlog_engine::{Planned, PlannedAction, TextKind};

use crate::corpus::{Corpus, NodeRef};
use crate::error::{Error, SourceError};
use crate::program::Action;

pub use edit_applier::{Edit, FileRewrite};

pub(crate) fn collect(
    corpus: &Corpus,
    planned: &[Planned<'_, NodeRef, Action>],
    replacement_bytes: usize,
) -> Result<Vec<Edit>, Error> {
    // The source corpus is bounded separately. Limit the additional bytes
    // retained by unique edits before copying them out of the engine's plans.
    let mut remaining = replacement_bytes;
    let mut edits = Vec::new();
    // Borrow the planned replacements. A long run of distinct insertions at
    // one offset must not rescan all preceding insertions for each new one.
    let mut seen = std::collections::BTreeSet::new();
    for plan in planned {
        match &plan.action {
            PlannedAction::Text { kind, node, text, .. } => {
                let (_, info, _) = corpus.lookup(*node).ok_or_else(|| Error::Internal {
                    what: format!(
                        "rules:{}: rewrite `{}` has invalid target or UTF-8 span at {node:?}",
                        plan.line, plan.rule
                    ),
                })?;
                let (start, end) = match kind {
                    TextKind::Replace | TextKind::Delete => (info.start, info.end),
                    TextKind::InsertBefore => (info.start, info.start),
                    TextKind::InsertAfter => (info.end, info.end),
                };
                if seen.insert((node.file, start, end, text.as_str())) {
                    remaining = remaining.checked_sub(text.len()).ok_or(Error::Limit {
                        line: plan.line,
                        resource: "rewrite replacement bytes",
                        cap: replacement_bytes,
                    })?;
                    edits.push(Edit { file: node.file, start, end, replacement: text.clone() });
                }
            }
            PlannedAction::Source { value, .. } => match **value {},
        }
    }
    // `planned` is in rewrite order (the rules file's), then binding, then action order. The
    // sort is stable and by place alone, so insertions at one offset keep that order rather
    // than their text's; the same edit from two rules is kept once, at its first place.
    edits.sort_by_key(|edit| (edit.file, edit.start, edit.end));
    let paths: Vec<PathBuf> = corpus.files.iter().map(|file| file.path.clone()).collect();
    edit_applier::check_overlaps(&paths, &edits).map_err(|error| {
        Error::from(
            SourceError::OverlappingEdits {
                path: error.path,
                first_start: error.first_start,
                first_end: error.first_end,
                second_start: error.second_start,
                second_end: error.second_end,
            },
        )
    })?;
    Ok(edits)
}

/// `(path, contents)` for every corpus file, the view `edit-applier` consumes.
fn corpus_files(corpus: &Corpus) -> Vec<edit_applier::Source> {
    corpus.files.iter().map(|file| (file.path.clone(), file.text.clone())).collect()
}

/// Apply edits, returning only the files that changed.
#[must_use]
pub(crate) fn apply(corpus: &Corpus, edits: &[Edit]) -> Vec<FileRewrite> {
    edit_applier::apply(&corpus_files(corpus), edits)
}

/// Unified diff of every pending rewrite against the loaded corpus.
#[must_use]
pub(crate) fn unified_diff(corpus: &Corpus, rewrites: &[FileRewrite]) -> String {
    edit_applier::unified_diff(&corpus_files(corpus), rewrites)
}
