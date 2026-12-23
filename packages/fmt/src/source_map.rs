// Follows `src/tools/rustfmt/src/source_map.rs` at rust-lang/rust 12433c307 (MIT or Apache-2.0).

//! This module contains utilities that work with the `SourceMap` from `libsyntax`/`syntex_syntax`.
//! This includes extension traits and methods for looking up spans and line ranges for AST nodes.

use crate::span::{BytePos, Pos, Span};

use crate::comment::FindUncommented;
use crate::config::file_lines::LineRange;
use crate::visitor::SnippetProvider;

pub(crate) trait SpanUtils {
    fn span_after(&self, original: Span, needle: &str) -> BytePos;
    fn span_after_last(&self, original: Span, needle: &str) -> BytePos;
    fn span_before(&self, original: Span, needle: &str) -> BytePos;
    fn span_before_last(&self, original: Span, needle: &str) -> BytePos;
    fn opt_span_after(&self, original: Span, needle: &str) -> Option<BytePos>;
    fn opt_span_before(&self, original: Span, needle: &str) -> Option<BytePos>;
}

pub(crate) trait LineRangeUtils {
    /// Returns the lines covered by `span`, or an empty range for invalid spans.
    fn lookup_line_range(&self, span: Span) -> LineRange;
}

fn last_delimiter(provider: &SnippetProvider, original: Span, needle: &str) -> Option<BytePos> {
    if needle.is_empty() {
        return None;
    }
    let snippet = provider.span_to_snippet(original)?;
    // Keep the lexer state across matches. Restarting inside a string can
    // mistake its closing quote for an opening quote and hide the real delimiter.
    let mut offset = 0usize;
    let mut last = None;
    for token in rustc_lexer::tokenize(snippet, rustc_lexer::FrontmatterAllowed::No) {
        let end = offset.checked_add(BytePos(token.len).to_usize())?;
        if snippet.get(offset..end) == Some(needle) {
            last = Some(original.lo().checked_add(offset)?);
        }
        offset = end;
    }
    last
}

impl SpanUtils for SnippetProvider {
    fn span_after(&self, original: Span, needle: &str) -> BytePos {
        // With no delimiter, leave the whole search interval available to
        // the caller: "after" starts at its low end and "before" ends high.
        self.opt_span_after(original, needle)
            .unwrap_or_else(|| original.lo().clamp(self.start_pos(), self.end_pos()))
    }

    fn span_after_last(&self, original: Span, needle: &str) -> BytePos {
        last_delimiter(self, original, needle)
            .and_then(|pos| pos.checked_add(needle.len()))
            .unwrap_or_else(|| original.lo().clamp(self.start_pos(), self.end_pos()))
    }

    fn span_before(&self, original: Span, needle: &str) -> BytePos {
        self.opt_span_before(original, needle)
            .unwrap_or_else(|| original.hi().clamp(self.start_pos(), self.end_pos()))
    }

    fn span_before_last(&self, original: Span, needle: &str) -> BytePos {
        last_delimiter(self, original, needle)
            .unwrap_or_else(|| original.hi().clamp(self.start_pos(), self.end_pos()))
    }

    fn opt_span_after(&self, original: Span, needle: &str) -> Option<BytePos> {
        self.opt_span_before(original, needle)
            .and_then(|bytepos| bytepos.checked_add(needle.len()))
    }

    fn opt_span_before(&self, original: Span, needle: &str) -> Option<BytePos> {
        let snippet = self.span_to_snippet(original)?;
        let offset = snippet.find_uncommented(needle)?;

        original.lo().checked_add(offset)
    }
}
