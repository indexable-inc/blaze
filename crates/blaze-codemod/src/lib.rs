//! `blaze-codemod`: pure `#![no_std]`, zero-unsafe, sans-IO, syntax-aware Rust codemod engine
//! powered by [`blaze_lex`].
//!
//! Designed for LLM agents and repo-wide mechanical refactors that must NEVER corrupt comments,
//! doc strings, string literals, or partial identifiers:
//!
//! - [`RuleKind::TokenPattern`]: token-stream pattern matching with `$x` / `$ident` (identifier,
//!   simple path, balanced delimiter group, or literal), `$lit` (single literal token), and
//!   `$...args` (zero or more balanced tokens up to the next pattern token/delimiter), binding
//!   exact original source slices into the replacement template while preserving all surrounding
//!   formatting and comments verbatim.
//! - [`RuleKind::RenamePath`]: token-exact Rust path renamer (`a::b::C` -> `x::y::Z`), immune to
//!   whitespace/comments around `::`, partial identifiers (`my_a::b::C2`), comments, and strings.
//! - [`RuleKind::StringLiteral`]: exact or prefix string literal migration (with optional `$rest`
//!   capture in `replace_expr`), skipping comments and (by default) outer/inner attributes such as
//!   `#[doc = "..."]`, `#[expect(..., reason = "...")]`, and `#[cfg(...)]`.
//! - Optional idempotent `add_use` insertion cleanly placed after leading module docs (`//!`) and
//!   inner attributes (`#![...]`), or appended to an existing top-level `use` block.

#![no_std]
#![forbid(unsafe_code)]
#![feature(register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![blaze::sans_io]
#![deny(blaze::sans_io_core)]
#![deny(blaze::std_use)]
#![deny(blaze::implicit_allocator)]
#![deny(blaze::process_static)]

use core::alloc::Allocator;
use core::fmt::{self, Write as _};

use blaze_lex::{Cpu, DocStyle, FrontmatterAllowed, LiteralKind, TokenKind, tokenize};
use blaze_own::{Alloc, AllocFailure, DropWith, Erased, LinearGuard, String, Vec, cap};

/// Maximum tokens a single `$...name` variadic capture may span (bounded progress, Rule 18).
const MAX_VARIADIC_TOKENS: usize = 4096;

/// Maximum backtracking steps attempted at a single match start (bounded progress, Rule 18).
const MAX_MATCH_STEPS: usize = 16_384;

/// Maximum segments in a simple Rust path bound by a single metavariable (`$x` / `$ident`).
const MAX_PATH_SEGMENTS: usize = 32;

/// Canonical name of the built-in `using alloc: Alloc<'_>` container migration rule.
pub const BUILTIN_MIGRATE_USING_ALLOC: &str = "migrate-using-alloc";

/// Built-in deterministic multi-pattern codemod rules shipped with `blaze-codemod`
/// (closed vocabulary, Rule 30).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BuiltinRule {
    /// Mechanically migrates legacy `<A: Allocator>`, `A*`/`B*`, `Frame*`, and `Unmanaged*`
    /// container types and `*_in(..., alloc)` calls onto the canonical zero-stored-allocator
    /// `using alloc: Alloc<'_>` container surface.
    MigrateUsingAlloc,
}

impl BuiltinRule {
    /// Every built-in codemod rule name.
    pub const ALL: &'static [Self] = &[Self::MigrateUsingAlloc];

    /// Parses a built-in rule name (e.g. `"migrate-using-alloc"`).
    #[inline]
    pub fn parse(name: &str) -> Option<Self> {
        match name.trim() {
            BUILTIN_MIGRATE_USING_ALLOC => Some(Self::MigrateUsingAlloc),
            _ => None,
        }
    }

    /// Canonical kebab-case CLI/RPC name of this built-in rule.
    #[inline]
    pub const fn name(self) -> &'static str {
        match self {
            Self::MigrateUsingAlloc => BUILTIN_MIGRATE_USING_ALLOC,
        }
    }
}

/// Resolves a built-in rule name into a [`RuleKind::Builtin`] rule.
#[inline]
pub fn builtin_rule(name: &str) -> Result<RuleKind<'static>, CodemodError> {
    BuiltinRule::parse(name)
        .map(RuleKind::Builtin)
        .ok_or(CodemodError::UnknownBuiltinRule)
}

/// Rewrite rule evaluated over a single Rust source file.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RuleKind<'a> {
    /// Syntax-aware token pattern rewrite supporting `$x`/`$ident`, `$lit`, and `$...args`.
    TokenPattern {
        pattern: &'a str,
        replace: &'a str,
    },
    /// Token-exact Rust path rename (`a::b::C` -> `x::y::Z`), whitespace/comment-safe around `::`.
    RenamePath {
        from: &'a str,
        to: &'a str,
    },
    /// String literal rewrite matching exact text or a prefix (binding `$rest` in `replace_expr`).
    StringLiteral {
        match_kind: StringMatch<'a>,
        replace_expr: &'a str,
        skip_attrs: bool,
    },
    /// Built-in deterministic AST/token migration pass (e.g. `migrate-using-alloc`).
    Builtin(BuiltinRule),
}

/// How [`RuleKind::StringLiteral`] matches decoded Rust string literal values.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StringMatch<'a> {
    /// Match string literals whose decoded value equals this exact text.
    Exact(&'a str),
    /// Match string literals whose decoded value starts with this prefix, binding the suffix to
    /// `$rest` during replacement expansion.
    Prefix(&'a str),
}

/// One matched rewrite hunk within a file.
pub struct MatchHunk<A: Allocator> {
    /// 1-based line number where the match begins.
    pub line: u32,
    /// Text replacing only the matched byte span.
    pub replacement: String<A>,
    lines: core::ops::Range<usize>,
    /// Inclusive start byte offset in the original source.
    pub byte_start: usize,
    /// Exclusive end byte offset in the original source.
    pub byte_end: usize,
}

impl<A: Allocator> fmt::Debug for MatchHunk<A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("MatchHunk")
            .field("line", &self.line)
            .field("replacement", &self.replacement.as_str())
            .field("byte_start", &self.byte_start)
            .field("byte_end", &self.byte_end)
            .finish()
    }
}

impl<A: Allocator> PartialEq for MatchHunk<A> {
    fn eq(&self, other: &Self) -> bool {
        self.line == other.line
            && self.lines == other.lines
            && self.replacement.as_str() == other.replacement.as_str()
            && self.byte_start == other.byte_start
            && self.byte_end == other.byte_end
    }
}

impl<A: Allocator> Eq for MatchHunk<A> {}

/// Source-ordered matches sharing one immutable copy of the original source.
pub struct MatchHunks<A: Allocator> {
    source: String<A>,
    entries: Vec<MatchHunk<A>, A>,
}

impl<A: Allocator> core::ops::Deref for MatchHunks<A> {
    type Target = [MatchHunk<A>];

    fn deref(&self) -> &Self::Target {
        self.entries.as_slice()
    }
}

impl<A: Allocator> MatchHunks<A> {
    /// Iterate over each match with its original lines and the three parts of its
    /// rewritten preview (prefix, replacement, suffix), excluding the line ending.
    pub fn previews(&self) -> impl Iterator<Item = (&MatchHunk<A>, &str, [&str; 3])> {
        let src = self.source.as_str();
        self.iter().map(move |hunk| {
            let original = &src[hunk.lines.clone()];
            let prefix = &src[hunk.lines.start..hunk.byte_start];
            let suffix = &src[hunk.byte_end..hunk.lines.end];
            (hunk, original, [prefix, hunk.replacement.as_str(), suffix])
        })
    }
}

/// Complete rewrite plan for a single Rust source file that had at least one match.
pub struct FilePlan<A: Allocator> {
    /// Display path of the file.
    pub path: String<A>,
    /// Non-overlapping match hunks in ascending source order.
    pub matches: MatchHunks<A>,
    /// Full rewritten file contents (including any inserted `use` line).
    pub rewritten: String<A>,
    /// Whether `add_use` inserted a new `use <path>;` line.
    pub added_use: bool,
}

impl<A: Allocator> fmt::Debug for FilePlan<A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("FilePlan")
            .field("path", &self.path.as_str())
            .field("matches", &self.matches.entries.as_slice())
            .field("rewritten", &self.rewritten.as_str())
            .field("added_use", &self.added_use)
            .finish()
    }
}

impl<A: Allocator> PartialEq for FilePlan<A> {
    fn eq(&self, other: &Self) -> bool {
        self.path.as_str() == other.path.as_str()
            && self.matches.entries.as_slice() == other.matches.entries.as_slice()
            && self.matches.source.as_str() == other.matches.source.as_str()
            && self.rewritten.as_str() == other.rewritten.as_str()
            && self.added_use == other.added_use
    }
}

impl<A: Allocator> Eq for FilePlan<A> {}

/// Typed failure returned when compiling or executing a codemod rule.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CodemodError {
    /// Pattern or string prefix/exact input was empty or had no significant tokens.
    EmptyPattern,
    /// A `$` metavariable in `TokenPattern::pattern` had a missing or invalid identifier.
    InvalidMetavar { byte_offset: usize },
    /// Two `$...name` variadic metavariables appeared immediately adjacent in a pattern.
    AdjacentVariadicMetavar { byte_offset: usize },
    /// `TokenPattern::pattern` contained unbalanced `()`, `[]`, or `{}` delimiters.
    UnbalancedPatternDelimiters,
    /// `RenamePath::from` is not a valid Rust path (`[::]ident(::ident)*`).
    InvalidPath,
    /// `RenamePath::to` is empty or whitespace-only.
    EmptyReplacementPath,
    /// `add_use` path is empty or contains no valid Rust path tokens.
    InvalidUsePath,
    /// Delimiter token index did not point to a balanced opening delimiter (`(`, `[`, `{`).
    UnbalancedDelimiters { token_index: usize },
    /// Span edit had out-of-bounds, inverted, non-UTF-8-boundary, or overlapping byte offsets.
    InvalidSpanEdit { byte_start: usize, byte_end: usize },
    /// Built-in rule name was not recognized.
    UnknownBuiltinRule,
    /// Caller's allocator refused an allocation.
    Alloc(AllocFailure),
}

impl From<AllocFailure> for CodemodError {
    fn from(err: AllocFailure) -> Self {
        Self::Alloc(err)
    }
}

impl fmt::Display for CodemodError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::EmptyPattern => f.write_str("codemod pattern is empty"),
            Self::InvalidMetavar { byte_offset } => {
                write!(f, "invalid metavariable at pattern byte offset {byte_offset}")
            }
            Self::AdjacentVariadicMetavar { byte_offset } => write!(
                f,
                "adjacent variadic metavariables at pattern byte offset {byte_offset} are ambiguous"
            ),
            Self::UnbalancedPatternDelimiters => {
                f.write_str("codemod pattern has unbalanced delimiters")
            }
            Self::InvalidPath => {
                f.write_str("`--rename-path` must be a valid Rust path (`[::]ident(::ident)*`)")
            }
            Self::EmptyReplacementPath => f.write_str("replacement path (`--to`) cannot be empty"),
            Self::InvalidUsePath => {
                f.write_str("`--add-use` must be a non-empty Rust import path")
            }
            Self::UnbalancedDelimiters { token_index } => {
                write!(f, "token index {token_index} is not a balanced opening delimiter")
            }
            Self::InvalidSpanEdit { byte_start, byte_end } => {
                write!(f, "invalid or overlapping span edit {byte_start}..{byte_end}")
            }
            Self::UnknownBuiltinRule => {
                f.write_str("unknown built-in codemod rule (supported: `migrate-using-alloc`)")
            }
            Self::Alloc(err) => write!(f, "codemod allocation failed: {err}"),
        }
    }
}

impl core::error::Error for CodemodError {}

/// Validates `rule` and optional `add_use` upfront so invalid inputs fail immediately even when
/// zero source files are scanned.
pub fn validate_rule<A: Allocator + Copy>(
    rule: &RuleKind<'_>,
    add_use: Option<&str>,
    alloc: A,
) -> Result<(), CodemodError> {
    if let Some(raw_use) = add_use {
        let normalized = normalize_use_path(raw_use)?;
        let use_toks = tokenize_significant(normalized, alloc)?;
        if use_toks.is_empty() {
            return Err(CodemodError::InvalidUsePath);
        }
    }
    match *rule {
        RuleKind::TokenPattern { pattern, .. } => {
            let _compiled = compile_pattern(pattern, alloc)?;
        }
        RuleKind::RenamePath { from, to } => {
            let _parsed = parse_path_pattern(from, to, alloc)?;
        }
        RuleKind::StringLiteral { match_kind, .. } => match match_kind {
            StringMatch::Exact(_) => {}
            StringMatch::Prefix(p) => {
                if p.is_empty() {
                    return Err(CodemodError::EmptyPattern);
                }
            }
        },
        RuleKind::Builtin(BuiltinRule::MigrateUsingAlloc) => {}
    }
    Ok(())
}

/// Convenience entry point running the built-in `migrate-using-alloc` migration pass on `src`.
pub fn apply_migrate_using_alloc_in<A: Allocator + Copy>(
    path: &str,
    src: &str,
    alloc: A,
) -> Result<Option<FilePlan<A>>, CodemodError> {
    apply_rule_to_file_in(path, src, &RuleKind::Builtin(BuiltinRule::MigrateUsingAlloc), None, alloc)
}

/// Applies `rule` (and optional idempotent `add_use` import insertion) to a single Rust source
/// file `src`, returning `Ok(None)` when zero non-noop matches occur.
pub fn apply_rule_to_file_in<A: Allocator + Copy>(
    path: &str,
    src: &str,
    rule: &RuleKind<'_>,
    add_use: Option<&str>,
    alloc: A,
) -> Result<Option<FilePlan<A>>, CodemodError> {
    let normalized_use = match add_use {
        Some(raw) => {
            let norm = normalize_use_path(raw)?;
            let use_toks = tokenize_significant(norm, alloc)?;
            if use_toks.is_empty() {
                return Err(CodemodError::InvalidUsePath);
            }
            Some(norm)
        }
        None => None,
    };

    let mut edits: Vec<SpanEdit<A>, A> = Vec::new_in(alloc);
    // Returned edits retain their caller's allocator. Matching scratch stays local to the pass.
    let output = alloc;
    let scratch = Erased::new(alloc);
    match *rule {
        RuleKind::TokenPattern { pattern, replace } => {
            let compiled = compile_pattern(pattern, alloc)?;
            let tokens = tokenize_significant(src, alloc)?;
            with alloc = scratch.handle() {
                find_token_pattern_edits(
                    src, tokens.as_slice(), compiled.as_slice(), replace, &mut edits, output,
                )
            }?;
        }
        RuleKind::RenamePath { from, to } => {
            let path_pat = parse_path_pattern(from, to, alloc)?;
            let tokens = tokenize_significant(src, alloc)?;
            find_rename_path_edits(src, tokens.as_slice(), &path_pat, to.trim(), &mut edits, alloc)?;
        }
        RuleKind::StringLiteral { match_kind, replace_expr, skip_attrs } => {
            if matches!(match_kind, StringMatch::Prefix("")) {
                return Err(CodemodError::EmptyPattern);
            }
            let tokens = tokenize_significant(src, alloc)?;
            with alloc = scratch.handle() {
                find_string_literal_edits(
                    src,
                    tokens.as_slice(),
                    match_kind,
                    replace_expr,
                    skip_attrs,
                    &mut edits,
                    output,
                )
            }?;
        }
        RuleKind::Builtin(BuiltinRule::MigrateUsingAlloc) => {
            let tokens = tokenize_significant(src, alloc)?;
            find_migrate_using_alloc_edits(src, tokens.as_slice(), 0, tokens.len(), &mut edits, alloc)?;
        }
    }

    if edits.is_empty() {
        return Ok(None);
    }

    let SpliceOutcome { mut rewritten, hunks } = splice_span_edits(src, edits.as_slice(), alloc)?;

    let mut added_use = false;
    if let Some(use_path) = normalized_use {
        if !contains_top_level_use(rewritten.as_str(), use_path, alloc)? {
            rewritten = insert_use_line(rewritten.as_str(), use_path, alloc)?;
            added_use = true;
        }
    }

    Ok(Some(FilePlan {
        path: String::try_from_str_in(path, alloc)?,
        matches: hunks,
        rewritten,
        added_use,
    }))
}

/// Renders a human- and LLM-friendly `file:line - old / + new` preview (or apply summary) into
/// `out`.
pub fn format_plan_text_into<A: Allocator>(
    plans: &[FilePlan<A>],
    apply_mode: bool,
    out: &mut impl fmt::Write,
) -> fmt::Result {
    let mut total_matches = 0usize;
    let mut total_uses = 0usize;

    for plan in plans {
        total_matches = total_matches.saturating_add(plan.matches.len());
        if plan.added_use {
            total_uses = total_uses.saturating_add(1);
        }
        for (hunk, original, rewritten) in plan.matches.previews() {
            writeln!(out, "{}:{}", plan.path.as_str(), hunk.line)?;
            write_prefixed_lines(out, "  - ", &[original])?;
            write_prefixed_lines(out, "  + ", &rewritten)?;
        }
        if plan.added_use {
            writeln!(out, "{}: (+use)", plan.path.as_str())?;
        }
    }

    if plans.is_empty() {
        if apply_mode {
            return writeln!(out, "0 matches (applied)");
        }
        return writeln!(out, "0 matches (dry-run)");
    }

    let file_word = if plans.len() == 1 { "file" } else { "files" };
    let match_word = if total_matches == 1 { "match" } else { "matches" };

    if apply_mode {
        write!(out, "applied {total_matches} {match_word} across {} {file_word}", plans.len())?;
        if total_uses > 0 {
            let use_word = if total_uses == 1 { "use" } else { "uses" };
            write!(out, ", inserted {total_uses} {use_word}")?;
        }
        writeln!(out)
    } else {
        write!(out, "dry-run: {total_matches} {match_word} across {} {file_word}", plans.len())?;
        if total_uses > 0 {
            let use_word = if total_uses == 1 { "use" } else { "uses" };
            write!(out, ", {total_uses} {use_word} to insert")?;
        }
        writeln!(out, " (pass --apply to write)")
    }
}

/// Renders deterministic RFC 8259 JSON summarizing counts, files, and match hunks into `out`.
pub fn format_plan_json_into<A: Allocator>(
    plans: &[FilePlan<A>],
    apply_mode: bool,
    out: &mut impl fmt::Write,
) -> fmt::Result {
    let mut total_matches = 0usize;
    let mut uses_added = 0usize;
    for plan in plans {
        total_matches = total_matches.saturating_add(plan.matches.len());
        if plan.added_use {
            uses_added = uses_added.saturating_add(1);
        }
    }

    let mode = if apply_mode { "apply" } else { "dry-run" };
    write!(
        out,
        "{{\"mode\":\"{mode}\",\"files_matched\":{},\"total_matches\":{total_matches},\"uses_added\":{uses_added},\"files\":[",
        plans.len()
    )?;
    for (file_idx, plan) in plans.iter().enumerate() {
        if file_idx > 0 {
            out.write_char(',')?;
        }
        out.write_str("{\"path\":")?;
        write_json_str(out, &[plan.path.as_str()])?;
        write!(
            out,
            ",\"added_use\":{},\"match_count\":{},\"hunks\":[",
            plan.added_use,
            plan.matches.len()
        )?;
        for (hunk_idx, (hunk, original, rewritten)) in plan.matches.previews().enumerate() {
            if hunk_idx > 0 {
                out.write_char(',')?;
            }
            write!(
                out,
                "{{\"line\":{},\"byte_start\":{},\"byte_end\":{},\"old_line\":",
                hunk.line, hunk.byte_start, hunk.byte_end
            )?;
            write_json_str(out, &[original])?;
            out.write_str(",\"new_line\":")?;
            write_json_str(out, &rewritten)?;
            out.write_char('}')?;
        }
        out.write_str("]}")?;
    }
    writeln!(out, "]}}")
}

// ---------------------------------------------------------------------------
// Public token-stream, delimiter-balanced arg splitter, `add_use`, & span splicer
// ---------------------------------------------------------------------------

/// One non-trivia Rust token from [`blaze_lex::tokenize`] with precomputed delimiter matching
/// and attribute membership (`#[...]` / `#![...]`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SignificantToken {
    /// Lexical kind reported by [`blaze_lex`].
    pub kind: TokenKind,
    /// Inclusive start byte offset in the original source.
    pub start: usize,
    /// Exclusive end byte offset in the original source.
    pub end: usize,
    /// Index of the matching closing delimiter token (`)`, `]`, `}`) in the token slice, or
    /// `usize::MAX` when this token is not a balanced opening delimiter.
    pub matching_close: usize,
    /// Whether this token appears inside an outer (`#[...]`) or inner (`#![...]`) attribute.
    pub in_attr: bool,
}

impl SignificantToken {
    /// Returns the original source slice covered by this token.
    #[inline]
    pub fn text<'s>(self, src: &'s str) -> &'s str {
        src.get(self.start..self.end).unwrap_or("")
    }

    /// Returns `true` when this token is an opening delimiter with a resolved matching close.
    #[inline]
    pub const fn has_matching_close(self) -> bool {
        self.matching_close != usize::MAX
    }
}

type LexTok = SignificantToken;

/// One byte-span replacement to splice into a source string via [`splice_span_edits`].
pub struct SpanEdit<A: Allocator> {
    /// Inclusive start byte offset in the original source.
    pub byte_start: usize,
    /// Exclusive end byte offset in the original source.
    pub byte_end: usize,
    /// Replacement text inserted in place of `byte_start..byte_end`.
    pub replacement: String<A>,
}

type Edit<A> = SpanEdit<A>;

/// Result of splicing non-overlapping [`SpanEdit`]s into a source string.
pub struct SpliceOutcome<A: Allocator> {
    /// Rewritten source string with every edit applied.
    pub rewritten: String<A>,
    /// Line-annotated [`MatchHunk`]s in ascending source order.
    pub hunks: MatchHunks<A>,
}

/// One argument or parameter span returned by [`split_delimited_args`] /
/// [`split_top_level_commas`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ArgSpan {
    /// Inclusive start byte offset of the argument's first significant token.
    pub byte_start: usize,
    /// Exclusive end byte offset of the argument's last significant token.
    pub byte_end: usize,
    /// Inclusive start index in the [`SignificantToken`] slice.
    pub tok_start: usize,
    /// Exclusive end index in the [`SignificantToken`] slice.
    pub tok_end: usize,
}

impl ArgSpan {
    /// Returns the trimmed argument source slice from `src`.
    #[inline]
    pub fn text<'s>(self, src: &'s str) -> &'s str {
        src.get(self.byte_start..self.byte_end).unwrap_or("")
    }
}

/// Header- and `use`-block-aware insertion site returned by [`find_use_insertion_point`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct UseInsertionPoint {
    /// Byte offset in the source where `use <path>;` should be inserted.
    pub offset: usize,
    /// Whether a leading `\n` is needed before `use <path>;`.
    pub leading_newline: bool,
    /// Whether a trailing blank line `\n` should follow `use <path>;\n`.
    pub trailing_newline: bool,
}

type UseInsertion = UseInsertionPoint;

impl<A: Allocator> SpanEdit<A> {
    fn borrowed(&self) -> (usize, usize, &str) {
        (self.byte_start, self.byte_end, self.replacement.as_str())
    }
}

/// Applies non-overlapping [`SpanEdit`]s in source order. Insertions at a shared offset
/// retain caller order and precede a replacement starting there.
///
/// Refuses out-of-bounds, inverted, non-UTF-8-boundary, or overlapping edits with
/// [`CodemodError::InvalidSpanEdit`]. Work is linear in source and replacement bytes plus
/// O(k log k) for k edits supplied out of order. Previews share the original source.
pub fn splice_span_edits<A: Allocator + Copy>(
    src: &str,
    edits: &[SpanEdit<A>],
    alloc: A,
) -> Result<SpliceOutcome<A>, CodemodError> {
    let mut entries = Vec::try_with_capacity_in(edits.len(), alloc)?;
    let mut newlines = src.match_indices('\n').peekable();
    let mut line_start = 0;
    let mut line = 1u32;
    let mut advance = |pos: usize| {
        while let Some((offset, _)) = newlines.next_if(|&(offset, _)| offset < pos) {
            line_start = offset + 1;
            line = line.saturating_add(1);
        }
        let line_end = newlines.peek().map_or(src.len(), |&(offset, _)| offset);
        (line, line_start, line_end)
    };
    let rewritten = splice_range(
        src,
        0..src.len(),
        edits,
        SpanEdit::borrowed,
        |byte_start, byte_end, replacement| {
            // Consume each newline once, retaining the first line for multi-line previews.
            let (first_line, first, _) = advance(byte_start);
            let (_, _, mut end) = advance(byte_end);
            if end > byte_end && src.as_bytes()[end - 1] == b'\r' {
                end -= 1;
            }
            let replacement = String::try_from_str_in(replacement, alloc)?;
            entries
                .try_push(MatchHunk {
                    line: first_line,
                    lines: first..end,
                    replacement,
                    byte_start,
                    byte_end,
                })
                .map_err(|r| r.why)?;
            Ok(())
        },
        alloc,
    )?;
    let source = if entries.is_empty() {
        String::new_in(alloc)
    } else {
        String::try_from_str_in(src, alloc)?
    };
    Ok(SpliceOutcome { rewritten, hunks: MatchHunks { source, entries } })
}

/// Applies borrowed edits with the same ordering and validation as [`splice_span_edits`],
/// without allocating previews or owned replacements.
pub fn splice_borrowed_edits<A: Allocator + Copy>(
    src: &str,
    edits: &[(usize, usize, &str)],
    alloc: A,
) -> Result<String<A>, CodemodError> {
    splice_range(src, 0..src.len(), edits, |edit| *edit, |_, _, _| Ok(()), alloc)
}

fn splice_range<'a, A: Allocator + Copy, E>(
    src: &str,
    range: core::ops::Range<usize>,
    edits: &'a [E],
    view: impl Fn(&'a E) -> (usize, usize, &'a str),
    mut preview: impl FnMut(usize, usize, &str) -> Result<(), CodemodError>,
    alloc: A,
) -> Result<String<A>, CodemodError> {
    if src.get(range.clone()).is_none() {
        return Err(CodemodError::InvalidSpanEdit { byte_start: range.start, byte_end: range.end });
    }
    // The rule engine emits ordered edits. Allocate a permutation only for unsorted input.
    let key = |i: usize| {
        let (start, end, _) = view(&edits[i]);
        (start, end, i)
    };
    let mut order = Vec::new_in(alloc);
    if (1..edits.len()).any(|i| key(i - 1) > key(i)) {
        order = Vec::try_with_capacity_in(edits.len(), alloc)?;
        for i in 0..edits.len() {
            order.try_push(i).map_err(|r| r.why)?;
        }
        order.as_mut_slice().sort_unstable_by_key(|&i| key(i));
    }

    let mut rewritten = String::try_with_capacity_in(range.len(), alloc)?;
    let mut cursor = range.start;
    for i in 0..edits.len() {
        let index = if order.is_empty() { i } else { order[i] };
        let (byte_start, byte_end, replacement) = view(&edits[index]);
        if byte_start < cursor || byte_end > range.end || src.get(byte_start..byte_end).is_none() {
            return Err(CodemodError::InvalidSpanEdit { byte_start, byte_end });
        }
        preview(byte_start, byte_end, replacement)?;
        rewritten.try_push_str(&src[cursor..byte_start])?;
        rewritten.try_push_str(replacement)?;
        cursor = byte_end;
    }
    rewritten.try_push_str(&src[cursor..range.end])?;
    Ok(rewritten)
}

/// Splits the interior of a balanced delimiter pair (`(...)`, `[...]`, `{...}`) at
/// `open_delim_idx` into comma-separated [`ArgSpan`]s, respecting nested delimiters and ignoring
/// trailing commas.
///
/// Fails with [`CodemodError::UnbalancedDelimiters`] if `open_delim_idx` does not point to a
/// balanced opening delimiter in `tokens`.
pub fn split_delimited_args<A: Allocator + Copy>(
    tokens: &[SignificantToken],
    open_delim_idx: usize,
    alloc: A,
) -> Result<Vec<ArgSpan, A>, CodemodError> {
    let Some(&open_tok) = tokens.get(open_delim_idx) else {
        return Err(CodemodError::UnbalancedDelimiters { token_index: open_delim_idx });
    };
    if close_for_open(open_tok.kind).is_none()
        || !open_tok.has_matching_close()
        || open_tok.matching_close >= tokens.len()
        || open_tok.matching_close <= open_delim_idx
    {
        return Err(CodemodError::UnbalancedDelimiters { token_index: open_delim_idx });
    }
    split_top_level_commas(tokens, open_delim_idx + 1, open_tok.matching_close, false, alloc)
}

/// Splits `tokens[start_idx..end_idx]` by top-level `,` tokens, skipping nested `()`, `[]`, `{}`
/// groups (and optionally `<...>` generic angle brackets when `track_angles` is `true`).
/// Trailing commas do not emit an empty trailing [`ArgSpan`].
pub fn split_top_level_commas<A: Allocator + Copy>(
    tokens: &[SignificantToken],
    start_idx: usize,
    end_idx: usize,
    track_angles: bool,
    alloc: A,
) -> Result<Vec<ArgSpan, A>, CodemodError> {
    let mut args: Vec<ArgSpan, A> = Vec::new_in(alloc);
    let clamped_end = end_idx.min(tokens.len());
    if start_idx >= clamped_end {
        return Ok(args);
    }

    let mut seg_start = start_idx;
    let mut i = start_idx;
    let mut angle_depth = 0usize;

    while i < clamped_end {
        let tok = tokens[i];
        if close_for_open(tok.kind).is_some()
            && tok.has_matching_close()
            && tok.matching_close < clamped_end
        {
            i = tok.matching_close + 1;
            continue;
        }
        if track_angles {
            if tok.kind == TokenKind::Lt {
                angle_depth = angle_depth.saturating_add(1);
                i += 1;
                continue;
            }
            if tok.kind == TokenKind::Gt && angle_depth > 0 {
                angle_depth -= 1;
                i += 1;
                continue;
            }
        }
        if tok.kind == TokenKind::Comma && angle_depth == 0 {
            if i > seg_start {
                args.try_push(ArgSpan {
                    byte_start: tokens[seg_start].start,
                    byte_end: tokens[i - 1].end,
                    tok_start: seg_start,
                    tok_end: i,
                })
                .map_err(|r| r.why)?;
            }
            seg_start = i + 1;
        }
        i += 1;
    }

    if clamped_end > seg_start {
        args.try_push(ArgSpan {
            byte_start: tokens[seg_start].start,
            byte_end: tokens[clamped_end - 1].end,
            tok_start: seg_start,
            tok_end: clamped_end,
        })
        .map_err(|r| r.why)?;
    }

    Ok(args)
}

/// Computes the header-aware insertion offset for adding a new top-level `use <path>;` line
/// after leading module docs (`//!`), inner attributes (`#![...]`), and existing top-level `use`
/// statements.
pub fn find_use_insertion_point(src: &str) -> UseInsertionPoint {
    find_use_insertion(src)
}

/// Returns `true` when `src` already contains a top-level `use` statement importing `use_path`
/// (either directly or inside a grouped `use prefix::{..., Leaf, ...};`).
pub fn has_top_level_use<A: Allocator + Copy>(
    src: &str,
    use_path: &str,
    alloc: A,
) -> Result<bool, CodemodError> {
    let normalized = normalize_use_path(use_path)?;
    let use_toks = tokenize_significant(normalized, alloc)?;
    if use_toks.is_empty() {
        return Err(CodemodError::InvalidUsePath);
    }
    contains_top_level_use(src, normalized, alloc)
}

/// Idempotently inserts `use <use_path>;` into `src` at [`find_use_insertion_point`] if not
/// already imported at the top level.
///
/// Returns `(rewritten_source, inserted_bool)`.
pub fn add_use_idempotent<A: Allocator + Copy>(
    src: &str,
    use_path: &str,
    alloc: A,
) -> Result<(String<A>, bool), CodemodError> {
    let normalized = normalize_use_path(use_path)?;
    let use_toks = tokenize_significant(normalized, alloc)?;
    if use_toks.is_empty() {
        return Err(CodemodError::InvalidUsePath);
    }
    if contains_top_level_use(src, normalized, alloc)? {
        return Ok((String::try_from_str_in(src, alloc)?, false));
    }
    let rewritten = insert_use_line(src, normalized, alloc)?;
    Ok((rewritten, true))
}

fn is_trivia(kind: TokenKind) -> bool {
    matches!(
        kind,
        TokenKind::Whitespace
            | TokenKind::LineComment { .. }
            | TokenKind::BlockComment { .. }
            | TokenKind::Frontmatter { .. }
            | TokenKind::Eof
    )
}

fn close_for_open(kind: TokenKind) -> Option<TokenKind> {
    if kind == TokenKind::OpenParen {
        Some(TokenKind::CloseParen)
    } else if kind == TokenKind::OpenBracket {
        Some(TokenKind::CloseBracket)
    } else if kind == TokenKind::OpenBrace {
        Some(TokenKind::CloseBrace)
    } else {
        None
    }
}

fn is_close_delim(kind: TokenKind) -> bool {
    matches!(
        kind,
        TokenKind::CloseParen | TokenKind::CloseBracket | TokenKind::CloseBrace
    )
}

/// Tokenizes `src` via [`blaze_lex::tokenize`], dropping trivia (whitespace, comments, EOF),
/// pairing balanced `()`/`[]`/`{}` delimiters (`matching_close`), and flagging tokens inside
/// `#[...]` / `#![...]` attributes (`in_attr`).
pub fn tokenize_significant<A: Allocator + Copy>(
    src: &str,
    alloc: A,
) -> Result<Vec<SignificantToken, A>, CodemodError> {
    let mut out: Vec<LexTok, A> = Vec::new_in(alloc);
    let mut open_stack: Vec<(usize, TokenKind), A> = Vec::new_in(alloc);
    let mut offset = 0usize;

    for tok in tokenize(src, FrontmatterAllowed::No, Cpu::BASELINE) {
        let len = usize::try_from(tok.len).expect("token length fits in usize");
        let start = offset;
        let end = offset.saturating_add(len);
        offset = end;

        if is_trivia(tok.kind) {
            continue;
        }

        let idx = out.len();
        out.try_push(LexTok {
            kind: tok.kind,
            start,
            end,
            matching_close: usize::MAX,
            in_attr: false,
        })
        .map_err(|r| r.why)?;

        if let Some(expected_close) = close_for_open(tok.kind) {
            open_stack.try_push((idx, expected_close)).map_err(|r| r.why)?;
        } else if open_stack.as_slice().last().is_some_and(|&(_, expected)| expected == tok.kind) {
            let (open_idx, _) = open_stack.pop().expect("matched open delimiter");
            out[open_idx].matching_close = idx;
        }
    }

    // Mark tokens belonging to outer (`#[...]`) and inner (`#![...]`) attributes.
    let len = out.len();
    let mut i = 0usize;
    while i < len {
        let is_pound = out.as_slice().get(i).is_some_and(|t| t.kind == TokenKind::Pound);
        if is_pound {
            let bracket_idx = if out.as_slice().get(i + 1).is_some_and(|t| t.kind == TokenKind::OpenBracket) {
                Some(i + 1)
            } else if out.as_slice().get(i + 1).is_some_and(|t| t.kind == TokenKind::Bang)
                && out.as_slice().get(i + 2).is_some_and(|t| t.kind == TokenKind::OpenBracket)
            {
                Some(i + 2)
            } else {
                None
            };

            if let Some(b_idx) = bracket_idx {
                let close = out.as_slice().get(b_idx).map_or(usize::MAX, |t| t.matching_close);
                let mark_end = if close != usize::MAX && close < len { close } else { len.saturating_sub(1) };
                for slot in out.as_mut_slice().get_mut(i..=mark_end).into_iter().flatten() {
                    slot.in_attr = true;
                }
                i = mark_end.saturating_add(1);
                continue;
            }
        }
        i += 1;
    }

    Ok(out)
}

#[inline]
fn tok_str<'s>(src: &'s str, tok: LexTok) -> &'s str {
    src.get(tok.start..tok.end).unwrap_or("")
}

#[inline]
fn is_ident_tok(kind: TokenKind) -> bool {
    matches!(kind, TokenKind::Ident | TokenKind::RawIdent)
}

#[inline]
fn is_double_colon(tokens: &[LexTok], idx: usize) -> bool {
    let (Some(a), Some(b)) = (tokens.get(idx), tokens.get(idx + 1)) else {
        return false;
    };
    a.kind == TokenKind::Colon && b.kind == TokenKind::Colon && b.start == a.end
}

// ---------------------------------------------------------------------------
// Rule 1: TokenPattern
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum SingleKind {
    Any,
    IdentOrGroup,
    Literal,
}

#[derive(Clone, Copy, Debug)]
enum PatElem<'a> {
    Literal {
        kind: TokenKind,
        text: &'a str,
        joint_with_prev: bool,
    },
    Single {
        name: &'a str,
        kind: SingleKind,
    },
    Variadic {
        name: &'a str,
    },
}

fn is_joint_punct_pair(prev: TokenKind, curr: TokenKind) -> bool {
    matches!(
        (prev, curr),
        (TokenKind::Colon, TokenKind::Colon)
            | (TokenKind::Minus, TokenKind::Gt)
            | (TokenKind::Eq, TokenKind::Gt | TokenKind::Eq)
            | (TokenKind::Bang, TokenKind::Eq)
            | (TokenKind::Lt, TokenKind::Eq | TokenKind::Lt)
            | (TokenKind::Gt, TokenKind::Eq)
            | (TokenKind::And, TokenKind::And | TokenKind::Eq)
            | (TokenKind::Or, TokenKind::Or | TokenKind::Eq)
            | (
                TokenKind::Plus
                    | TokenKind::Minus
                    | TokenKind::Star
                    | TokenKind::Slash
                    | TokenKind::Percent
                    | TokenKind::Caret,
                TokenKind::Eq
            )
            | (TokenKind::Dot, TokenKind::Dot | TokenKind::Eq)
    )
}

fn compile_pattern<'p, A: Allocator + Copy>(
    pattern: &'p str,
    alloc: A,
) -> Result<Vec<PatElem<'p>, A>, CodemodError> {
    let ptoks = tokenize_significant(pattern, alloc)?;
    if ptoks.is_empty() {
        return Err(CodemodError::EmptyPattern);
    }

    // Validate balanced delimiters in the pattern itself.
    let mut delim_stack: Vec<TokenKind, A> = Vec::new_in(alloc);
    for &t in ptoks.as_slice() {
        if let Some(expected) = close_for_open(t.kind) {
            delim_stack.try_push(expected).map_err(|r| r.why)?;
        } else if is_close_delim(t.kind)
            && delim_stack.pop() != Some(t.kind)
        {
            return Err(CodemodError::UnbalancedPatternDelimiters);
        }
    }
    if !delim_stack.is_empty() {
        return Err(CodemodError::UnbalancedPatternDelimiters);
    }

    let mut out: Vec<PatElem<'p>, A> = Vec::new_in(alloc);
    let slice = ptoks.as_slice();
    let mut i = 0usize;
    let mut prev_lit_tok: Option<LexTok> = None;

    while i < slice.len() {
        let cur = slice[i];
        if cur.kind == TokenKind::Dollar {
            // Escaped literal `$$`.
            if let Some(&next) = slice.get(i + 1)
                .filter(|t| t.kind == TokenKind::Dollar && t.start == cur.end)
            {
                out.try_push(PatElem::Literal {
                    kind: TokenKind::Dollar,
                    text: "$",
                    joint_with_prev: false,
                })
                .map_err(|r| r.why)?;
                prev_lit_tok = Some(next);
                i += 2;
                continue;
            }

            // Variadic `$...name`.
            if let Some(&ident) = slice.get(i + 4).filter(|ident| {
                ident.kind == TokenKind::Ident
                    && pattern.get(cur.end..ident.start) == Some("...")
                    && slice[i + 1..i + 4].iter().all(|t| t.kind == TokenKind::Dot)
            }) {
                if matches!(out.as_slice().last(), Some(PatElem::Variadic { .. })) {
                    return Err(CodemodError::AdjacentVariadicMetavar { byte_offset: cur.start });
                }
                let name = tok_str(pattern, ident);
                out.try_push(PatElem::Variadic { name }).map_err(|r| r.why)?;
                prev_lit_tok = None;
                i += 5;
                continue;
            }

            // Single metavar `$name`.
            if let Some(&ident) = slice.get(i + 1)
                .filter(|t| t.kind == TokenKind::Ident && t.start == cur.end)
            {
                let name = tok_str(pattern, ident);
                let kind = if name == "lit" {
                    SingleKind::Literal
                } else if name == "ident" {
                    SingleKind::IdentOrGroup
                } else {
                    SingleKind::Any
                };
                out.try_push(PatElem::Single { name, kind }).map_err(|r| r.why)?;
                prev_lit_tok = None;
                i += 2;
                continue;
            }

            return Err(CodemodError::InvalidMetavar { byte_offset: cur.start });
        }

        let joint_with_prev = prev_lit_tok.is_some_and(|prev| {
            cur.start == prev.end && is_joint_punct_pair(prev.kind, cur.kind)
        });
        out.try_push(PatElem::Literal {
            kind: cur.kind,
            text: tok_str(pattern, cur),
            joint_with_prev,
        })
        .map_err(|r| r.why)?;
        prev_lit_tok = Some(cur);
        i += 1;
    }

    Ok(out)
}

fn find_token_pattern_edits<'p, 's, A: Allocator + Copy>(
    src: &'s str,
    tokens: &[LexTok],
    pat: &[PatElem<'p>],
    replace: &str,
    edits: &mut Vec<Edit<A>, A>,
    output: A,
) -> Result<(), CodemodError> using alloc: Alloc<'_> {
    let mut bindings = LinearGuard::new(cap::Vec::new(), move |v| v.drop_with(alloc));
    let mut i = 0usize;

    while i < tokens.len() {
        // Fast reject on leading literal token.
        if matches!(pat.first(), Some(&PatElem::Literal { kind, text, .. })
            if tokens[i].kind != kind || tok_str(src, tokens[i]) != text) {
            i += 1;
            continue;
        }

        bindings.clear();
        let mut steps = 0usize;
        if let Some(end_tok) = match_pattern_at(src, tokens, pat, 0, i, &mut bindings, &mut steps)?
            .filter(|&end| end > i)
        {
            let byte_start = tokens[i].start;
            let byte_end = tokens[end_tok - 1].end;
            let replacement = expand_template(replace, bindings.as_slice(), output)?;
            if src.get(byte_start..byte_end) != Some(replacement.as_str()) {
                edits
                    .try_push(Edit { byte_start, byte_end, replacement })
                    .map_err(|r| r.why)?;
            }
            i = end_tok;
        } else {
            i += 1;
        }
    }

    Ok(())
}

fn lookup_binding<'s>(bindings: &[(&str, &'s str)], name: &str) -> Option<&'s str> {
    for &(k, v) in bindings {
        if k == name {
            return Some(v);
        }
    }
    None
}

fn collect_simple_path_ends(tokens: &[LexTok], start: usize) -> ([usize; MAX_PATH_SEGMENTS], usize) {
    let mut ends = [0usize; MAX_PATH_SEGMENTS];
    let mut count = 0usize;
    let mut pos = start;

    // Optional leading `::`.
    if is_double_colon(tokens, pos) {
        pos += 2;
    }
    if !tokens.get(pos).is_some_and(|t| is_ident_tok(t.kind)) {
        return (ends, 0);
    }
    pos += 1;
    ends[count] = pos;
    count += 1;

    while count < MAX_PATH_SEGMENTS && is_double_colon(tokens, pos) {
        if tokens.get(pos + 2).is_some_and(|t| is_ident_tok(t.kind)) {
            pos += 3;
            ends[count] = pos;
            count += 1;
        } else {
            break;
        }
    }

    (ends, count)
}

fn match_pattern_at<'p, 's>(
    src: &'s str,
    tokens: &[LexTok],
    pat: &[PatElem<'p>],
    pat_idx: usize,
    tok_idx: usize,
    bindings: &mut cap::Vec<(&'p str, &'s str)>,
    steps: &mut usize,
) -> Result<Option<usize>, CodemodError> using alloc: Alloc<'_> {
    let Some(&elem) = pat.get(pat_idx) else {
        return Ok(Some(tok_idx));
    };
    if *steps >= MAX_MATCH_STEPS {
        return Ok(None);
    }
    *steps += 1;

    match elem {
        PatElem::Literal { kind, text, joint_with_prev } => {
            let Some(&tok) = tokens.get(tok_idx) else {
                return Ok(None);
            };
            if tok.kind != kind || tok_str(src, tok) != text {
                return Ok(None);
            }
            if joint_with_prev {
                let Some(&prev) = tok_idx.checked_sub(1).and_then(|p| tokens.get(p)) else {
                    return Ok(None);
                };
                if tok.start != prev.end {
                    return Ok(None);
                }
            }
            match_pattern_at(src, tokens, pat, pat_idx + 1, tok_idx + 1, bindings, steps)
        }
        PatElem::Single { name, kind } => {
            let Some(&tok) = tokens.get(tok_idx) else {
                return Ok(None);
            };
            match kind {
                SingleKind::Literal => {
                    if !matches!(tok.kind, TokenKind::Literal { .. }) {
                        return Ok(None);
                    }
                    let slice = tok_str(src, tok);
                    try_bind_and_continue(src, tokens, pat, pat_idx, tok_idx + 1, name, slice, bindings, steps)
                }
                SingleKind::IdentOrGroup | SingleKind::Any => {
                    // Balanced delimiter group `(...)`, `[...]`, `{...}`.
                    if close_for_open(tok.kind).is_some() {
                        if tok.matching_close == usize::MAX {
                            return Ok(None);
                        }
                        let end_tok = tok.matching_close + 1;
                        let slice = src.get(tok.start..tokens[tok.matching_close].end).unwrap_or("");
                        return try_bind_and_continue(src, tokens, pat, pat_idx, end_tok, name, slice, bindings, steps);
                    }
                    // Bare literal (permitted for `$x`, excluded for `$ident`).
                    if kind == SingleKind::Any && matches!(tok.kind, TokenKind::Literal { .. }) {
                        let slice = tok_str(src, tok);
                        return try_bind_and_continue(src, tokens, pat, pat_idx, tok_idx + 1, name, slice, bindings, steps);
                    }
                    // Identifier or simple path (`[::]ident(::ident)*`), trying longest first.
                    let (ends, count) = collect_simple_path_ends(tokens, tok_idx);
                    for k in (0..count).rev() {
                        let end_tok = ends[k];
                        let slice = src.get(tok.start..tokens[end_tok - 1].end).unwrap_or("");
                        if let Some(final_end) = try_bind_and_continue(
                            src, tokens, pat, pat_idx, end_tok, name, slice, bindings, steps,
                        )? {
                            return Ok(Some(final_end));
                        }
                    }
                    Ok(None)
                }
            }
        }
        PatElem::Variadic { name } => {
            let mut cur = tok_idx;
            let mut units = 0usize;
            loop {
                let slice = if cur == tok_idx {
                    ""
                } else {
                    src.get(tokens[tok_idx].start..tokens[cur - 1].end).unwrap_or("")
                };
                if let Some(final_end) =
                    try_bind_and_continue(src, tokens, pat, pat_idx, cur, name, slice, bindings, steps)?
                {
                    return Ok(Some(final_end));
                }

                if units >= MAX_VARIADIC_TOKENS || cur >= tokens.len() {
                    break;
                }
                let t = tokens[cur];
                if is_close_delim(t.kind) {
                    // Never cross an enclosing closing delimiter.
                    break;
                }
                if close_for_open(t.kind).is_some() {
                    if t.matching_close == usize::MAX {
                        break;
                    }
                    cur = t.matching_close + 1;
                } else {
                    cur += 1;
                }
                units += 1;
            }
            Ok(None)
        }
    }
}

fn try_bind_and_continue<'p, 's>(
    src: &'s str,
    tokens: &[LexTok],
    pat: &[PatElem<'p>],
    pat_idx: usize,
    next_tok: usize,
    name: &'p str,
    slice: &'s str,
    bindings: &mut cap::Vec<(&'p str, &'s str)>,
    steps: &mut usize,
) -> Result<Option<usize>, CodemodError> using alloc: Alloc<'_> {
    if let Some(existing) = lookup_binding(bindings.as_slice(), name) {
        if existing != slice {
            return Ok(None);
        }
        return match_pattern_at(src, tokens, pat, pat_idx + 1, next_tok, bindings, steps);
    }

    let saved_len = bindings.len();
    bindings.try_push((name, slice)).map_err(|r| r.why)?;
    let res = match_pattern_at(src, tokens, pat, pat_idx + 1, next_tok, bindings, steps)?;
    if res.is_none() {
        bindings.truncate(saved_len);
    }
    Ok(res)
}

fn expand_template<A: Allocator + Copy>(
    template: &str,
    bindings: &[(&str, &str)],
    alloc: A,
) -> Result<String<A>, CodemodError> {
    let bytes = template.as_bytes();
    let mut out = String::try_with_capacity_in(template.len(), alloc)?;
    let mut i = 0usize;

    while i < bytes.len() {
        if bytes[i] == b'$' {
            if bytes.get(i + 1) == Some(&b'$') {
                out.try_push('$')?;
                i += 2;
                continue;
            }

            // Check `$...name`.
            if let Some(ident_end) = bytes.get(i + 1..i + 4)
                .filter(|prefix| *prefix == b"...")
                .and_then(|_| scan_ascii_ident(bytes, i + 4))
            {
                let name = template.get(i + 4..ident_end).unwrap_or("");
                if let Some(val) = lookup_binding(bindings, name) {
                    out.try_push_str(val)?;
                    i = ident_end;
                    continue;
                }
            }

            // Check `$name`.
            if let Some(ident_end) = scan_ascii_ident(bytes, i + 1) {
                let name = template.get(i + 1..ident_end).unwrap_or("");
                if let Some(val) = lookup_binding(bindings, name) {
                    out.try_push_str(val)?;
                    i = ident_end;
                    continue;
                }
            }
        }

        let Some(rest) = template.get(i..) else {
            break;
        };
        let Some(ch) = rest.chars().next() else {
            break;
        };
        out.try_push(ch)?;
        i += ch.len_utf8();
    }

    Ok(out)
}

fn scan_ascii_ident(bytes: &[u8], start: usize) -> Option<usize> {
    let &first = bytes.get(start)?;
    if !(first == b'_' || first.is_ascii_alphabetic()) {
        return None;
    }
    let mut end = start + 1;
    while let Some(&b) = bytes.get(end) {
        if b == b'_' || b.is_ascii_alphanumeric() {
            end += 1;
        } else {
            break;
        }
    }
    Some(end)
}

// ---------------------------------------------------------------------------
// Rule 2: RenamePath
// ---------------------------------------------------------------------------

struct PathPattern<'a, A: Allocator> {
    leading_colons: bool,
    segments: Vec<&'a str, A>,
}

fn parse_path_pattern<'a, A: Allocator + Copy>(
    from: &'a str,
    to: &str,
    alloc: A,
) -> Result<PathPattern<'a, A>, CodemodError> {
    if to.trim().is_empty() {
        return Err(CodemodError::EmptyReplacementPath);
    }
    let toks = tokenize_significant(from, alloc)?;
    let slice = toks.as_slice();
    if slice.is_empty() {
        return Err(CodemodError::InvalidPath);
    }

    let mut pos = 0usize;
    let leading_colons = if is_double_colon(slice, 0) {
        pos = 2;
        true
    } else {
        false
    };

    let mut segments: Vec<&'a str, A> = Vec::new_in(alloc);
    loop {
        let Some(&seg) = slice.get(pos) else {
            return Err(CodemodError::InvalidPath);
        };
        if !is_ident_tok(seg.kind) {
            return Err(CodemodError::InvalidPath);
        }
        segments.try_push(tok_str(from, seg)).map_err(|r| r.why)?;
        pos += 1;
        if pos == slice.len() {
            break;
        }
        if !is_double_colon(slice, pos) {
            return Err(CodemodError::InvalidPath);
        }
        pos += 2;
    }

    Ok(PathPattern { leading_colons, segments })
}

fn find_rename_path_edits<A: Allocator + Copy>(
    src: &str,
    tokens: &[LexTok],
    pat: &PathPattern<'_, A>,
    to: &str,
    edits: &mut Vec<Edit<A>, A>,
    alloc: A,
) -> Result<(), CodemodError> {
    let segs = pat.segments.as_slice();
    let Some(&first_seg) = segs.first() else {
        return Ok(());
    };

    let mut i = 0usize;
    while i < tokens.len() {
        // Never match after a field/method dot (`foo.bar`).
        let preceded_by_dot = i > 0 && tokens[i - 1].kind == TokenKind::Dot;
        if preceded_by_dot {
            i += 1;
            continue;
        }

        let mut pos = i;
        if pat.leading_colons {
            if !is_double_colon(tokens, pos) {
                i += 1;
                continue;
            }
            pos += 2;
        }

        let Some(&first_tok) = tokens.get(pos) else {
            break;
        };
        if !is_ident_tok(first_tok.kind) || tok_str(src, first_tok) != first_seg {
            i += 1;
            continue;
        }
        pos += 1;

        let mut matched = true;
        for &seg in segs.get(1..).unwrap_or(&[]) {
            if !is_double_colon(tokens, pos) {
                matched = false;
                break;
            }
            pos += 2;
            match tokens.get(pos) {
                Some(&t) if is_ident_tok(t.kind) && tok_str(src, t) == seg => {
                    pos += 1;
                }
                Some(_) | None => {
                    matched = false;
                    break;
                }
            }
        }

        if matched {
            let byte_start = tokens[i].start;
            let byte_end = tokens[pos - 1].end;
            if src.get(byte_start..byte_end) != Some(to) {
                let replacement = String::try_from_str_in(to, alloc)?;
                edits
                    .try_push(Edit { byte_start, byte_end, replacement })
                    .map_err(|r| r.why)?;
            }
            i = pos;
        } else {
            i += 1;
        }
    }

    Ok(())
}

// ---------------------------------------------------------------------------
// Rule 3: StringLiteral
// ---------------------------------------------------------------------------

fn find_string_literal_edits<A: Allocator + Copy>(
    src: &str,
    tokens: &[LexTok],
    match_kind: StringMatch<'_>,
    replace_expr: &str,
    skip_attrs: bool,
    edits: &mut Vec<Edit<A>, A>,
    output: A,
) -> Result<(), CodemodError> using alloc: Alloc<'_> {
    let mut decoded = LinearGuard::new(cap::String::new(), move |s| s.drop_with(alloc));

    for &tok in tokens {
        if skip_attrs && tok.in_attr {
            continue;
        }
        let TokenKind::Literal { kind, suffix_start } = tok.kind else {
            continue;
        };
        let raw = tok_str(src, tok);
        if usize::try_from(suffix_start).expect("literal suffix offset fits in usize") != raw.len() {
            continue;
        }
        decoded.clear();
        if !decode_rust_string_literal(raw, kind, &mut decoded)? {
            continue;
        }

        let replacement = match match_kind {
            StringMatch::Exact(expected) => {
                if decoded.as_str() != expected {
                    continue;
                }
                String::try_from_str_in(replace_expr, output)?
            }
            StringMatch::Prefix(prefix) => {
                let Some(rest) = decoded.as_str().strip_prefix(prefix) else {
                    continue;
                };
                expand_string_rest_template(replace_expr, rest, output)?
            }
        };

        if raw != replacement.as_str() {
            edits
                .try_push(Edit {
                    byte_start: tok.start,
                    byte_end: tok.end,
                    replacement,
                })
                .map_err(|r| r.why)?;
        }
    }

    Ok(())
}

fn decode_rust_string_literal(
    raw: &str,
    kind: LiteralKind,
    out: &mut cap::String,
) -> Result<bool, CodemodError> using alloc: Alloc<'_> {
    match kind {
        LiteralKind::RawStr { n_hashes: Some(n) } => {
            let hashes = usize::from(n);
            let prefix_len = 2usize.saturating_add(hashes);
            let suffix_len = 1usize.saturating_add(hashes);
            if raw.len() < prefix_len.saturating_add(suffix_len) {
                return Ok(false);
            }
            let inner = raw.get(prefix_len..raw.len() - suffix_len).unwrap_or("");
            out.try_push_str(inner)?;
            Ok(true)
        }
        LiteralKind::Str { terminated: true } => {
            if raw.len() < 2 || !raw.starts_with('"') || !raw.ends_with('"') {
                return Ok(false);
            }
            let inner = raw.get(1..raw.len() - 1).unwrap_or("");
            let mut chars = inner.chars();
            while let Some(ch) = chars.next() {
                if ch != '\\' {
                    out.try_push(ch)?;
                    continue;
                }
                let Some(esc) = chars.next() else {
                    return Ok(false);
                };
                match esc {
                    'n' => out.try_push('\n')?,
                    'r' => out.try_push('\r')?,
                    't' => out.try_push('\t')?,
                    '\\' => out.try_push('\\')?,
                    '\'' => out.try_push('\'')?,
                    '"' => out.try_push('"')?,
                    '0' => out.try_push('\0')?,
                    '\n' | '\r' => {
                        // Line continuation: skip following whitespace.
                        while let Some(next) = chars.clone().next() {
                            if matches!(next, ' ' | '\t' | '\n' | '\r') {
                                chars.next();
                            } else {
                                break;
                            }
                        }
                    }
                    'x' => {
                        let (Some(h1), Some(h2)) = (chars.next(), chars.next()) else {
                            return Ok(false);
                        };
                        let (Some(d1), Some(d2)) = (h1.to_digit(16), h2.to_digit(16)) else {
                            return Ok(false);
                        };
                        let val = (d1 << 4) | d2;
                        if val > 0x7f {
                            return Ok(false);
                        }
                        if let Some(c) = char::from_u32(val) {
                            out.try_push(c)?;
                        }
                    }
                    'u' => {
                        if chars.next() != Some('{') {
                            return Ok(false);
                        }
                        let mut code = 0u32;
                        let mut digits = 0u8;
                        let mut closed = false;
                        for c in chars.by_ref() {
                            if c == '}' {
                                closed = true;
                                break;
                            }
                            if c == '_' {
                                continue;
                            }
                            let Some(d) = c.to_digit(16) else {
                                return Ok(false);
                            };
                            digits = digits.saturating_add(1);
                            if digits > 6 {
                                return Ok(false);
                            }
                            code = (code << 4) | d;
                        }
                        if !closed || digits == 0 {
                            return Ok(false);
                        }
                        let Some(c) = char::from_u32(code) else {
                            return Ok(false);
                        };
                        out.try_push(c)?;
                    }
                    _ => return Ok(false),
                }
            }
            Ok(true)
        }
        LiteralKind::RawStr { n_hashes: None }
        | LiteralKind::Str { terminated: false }
        | LiteralKind::Int { .. }
        | LiteralKind::Float { .. }
        | LiteralKind::Char { .. }
        | LiteralKind::Byte { .. }
        | LiteralKind::ByteStr { .. }
        | LiteralKind::CStr { .. }
        | LiteralKind::RawByteStr { .. }
        | LiteralKind::RawCStr { .. } => Ok(false),
    }
}

fn expand_string_rest_template<A: Allocator + Copy>(
    template: &str,
    rest: &str,
    alloc: A,
) -> Result<String<A>, CodemodError> {
    let bytes = template.as_bytes();
    let mut out = String::try_with_capacity_in(template.len().saturating_add(rest.len()), alloc)?;
    let mut i = 0usize;
    let mut in_quotes = false;
    let mut escaped = false;

    while i < bytes.len() {
        if !escaped && bytes[i] == b'$' {
            if bytes.get(i + 1) == Some(&b'$') {
                out.try_push('$')?;
                i += 2;
                continue;
            }
            if bytes.get(i + 1..i + 5) == Some(b"rest")
                && !bytes.get(i + 5).is_some_and(|&b| b == b'_' || b.is_ascii_alphanumeric())
            {
                if in_quotes {
                    push_rust_escaped_str(&mut out, rest)?;
                } else {
                    out.try_push_str(rest)?;
                }
                i += 5;
                continue;
            }
        }

        let Some(tail) = template.get(i..) else {
            break;
        };
        let Some(ch) = tail.chars().next() else {
            break;
        };
        if in_quotes {
            if escaped {
                escaped = false;
            } else if ch == '\\' {
                escaped = true;
            } else if ch == '"' {
                in_quotes = false;
            }
        } else if ch == '"' {
            in_quotes = true;
        }
        out.try_push(ch)?;
        i += ch.len_utf8();
    }

    Ok(out)
}

fn push_rust_escaped_str<A: Allocator>(out: &mut String<A>, text: &str) -> Result<(), CodemodError> {
    for ch in text.chars() {
        match ch {
            '\\' => out.try_push_str("\\\\")?,
            '"' => out.try_push_str("\\\"")?,
            '\n' => out.try_push_str("\\n")?,
            '\r' => out.try_push_str("\\r")?,
            '\t' => out.try_push_str("\\t")?,
            '\0' => out.try_push_str("\\0")?,
            other => out.try_push(other)?,
        }
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// Auto-`use` idempotency check & clean header-aware insertion
// ---------------------------------------------------------------------------

fn normalize_use_path(raw: &str) -> Result<&str, CodemodError> {
    let trimmed = raw.trim();
    let without_kw = trimmed
        .strip_prefix("use")
        .filter(|rest| rest.starts_with(char::is_whitespace))
        .map_or(trimmed, str::trim_start);
    let cleaned = without_kw.trim_end_matches(';').trim();
    if cleaned.is_empty() {
        return Err(CodemodError::InvalidUsePath);
    }
    Ok(cleaned)
}

fn contains_top_level_use<A: Allocator + Copy>(
    src: &str,
    use_path: &str,
    alloc: A,
) -> Result<bool, CodemodError> {
    let target = tokenize_significant(use_path, alloc)?;
    let target_slice = target.as_slice();
    if target_slice.is_empty() {
        return Ok(false);
    }

    let tokens = tokenize_significant(src, alloc)?;
    let slice = tokens.as_slice();
    let mut brace_depth = 0usize;
    let mut i = 0usize;

    while i < slice.len() {
        let tok = slice[i];
        if tok.in_attr {
            i += 1;
            continue;
        }
        if tok.kind == TokenKind::OpenBrace {
            brace_depth += 1;
            i += 1;
            continue;
        }
        if tok.kind == TokenKind::CloseBrace {
            brace_depth = brace_depth.saturating_sub(1);
            i += 1;
            continue;
        }

        if brace_depth == 0
            && tok.kind == TokenKind::Ident
            && tok_str(src, tok) == "use"
            && !(i > 0 && matches!(slice[i - 1].kind, TokenKind::Colon | TokenKind::Dot))
        {
            // Find the terminating `;` of this top-level `use` statement.
            let tree_start = i + 1;
            let mut j = tree_start;
            let mut local_depth = 0usize;
            while j < slice.len() {
                if close_for_open(slice[j].kind).is_some() {
                    local_depth += 1;
                } else if is_close_delim(slice[j].kind) {
                    local_depth = local_depth.saturating_sub(1);
                } else if slice[j].kind == TokenKind::Semi && local_depth == 0 {
                    break;
                }
                j += 1;
            }
            if slice.get(tree_start..j)
                .is_some_and(|tree| use_tree_imports(src, tree, use_path, target_slice))
            {
                return Ok(true);
            }
            i = j.saturating_add(1);
            continue;
        }

        i += 1;
    }

    Ok(false)
}

fn use_tree_imports(src: &str, tree: &[LexTok], target_src: &str, target: &[LexTok]) -> bool {
    // 1. Exact `use <target>;` match.
    if tree.len() == target.len()
        && tree.iter().zip(target.iter()).all(|(&a, &b)| {
            a.kind == b.kind && tok_str(src, a) == tok_str(target_src, b)
        })
    {
        return true;
    }

    // 2. Grouped `use <prefix>::{..., <leaf>, ...};` match when target ends with `::<leaf>`.
    if target.len() >= 3
        && is_double_colon(target, target.len() - 3)
        && is_ident_tok(target[target.len() - 1].kind)
    {
        let prefix_len = target.len() - 3;
        let leaf_text = tok_str(target_src, target[target.len() - 1]);

        if tree.len() > prefix_len + 3
            && tree[..prefix_len].iter().zip(target[..prefix_len].iter()).all(|(&a, &b)| {
                a.kind == b.kind && tok_str(src, a) == tok_str(target_src, b)
            })
            && is_double_colon(tree, prefix_len)
            && tree.get(prefix_len + 2).is_some_and(|t| t.kind == TokenKind::OpenBrace)
            && tree.last().is_some_and(|t| t.kind == TokenKind::CloseBrace)
        {
            let inner = &tree[prefix_len + 3..tree.len() - 1];
            if group_contains_direct_ident(src, inner, leaf_text) {
                return true;
            }
        }
    }

    false
}

fn group_contains_direct_ident(src: &str, inner: &[LexTok], leaf_text: &str) -> bool {
    let mut depth = 0usize;
    let mut seg_start = 0usize;

    for idx in 0..=inner.len() {
        let at_split = if idx == inner.len() {
            true
        } else {
            let kind = inner[idx].kind;
            if close_for_open(kind).is_some() {
                depth += 1;
            } else if is_close_delim(kind) {
                depth = depth.saturating_sub(1);
            }
            kind == TokenKind::Comma && depth == 0
        };

        if at_split {
            if matches!(inner.get(seg_start..idx), Some([single])
                if is_ident_tok(single.kind) && tok_str(src, *single) == leaf_text)
            {
                return true;
            }
            seg_start = idx + 1;
        }
    }

    false
}

fn find_use_insertion(src: &str) -> UseInsertion {
    let bytes = src.as_bytes();
    let mut raw_tokens_offset = 0usize;
    let mut after_header = 0usize;

    // Collect raw tokens on the fly via a lightweight two-phase scan over `blaze_lex::tokenize`.
    let mut iter = tokenize(src, FrontmatterAllowed::Yes, Cpu::BASELINE);
    let mut pending: Option<(TokenKind, usize, usize)> = None;

    // Helper closure to pull the next raw token with byte offsets.
    let next_raw = |iter: &mut blaze_lex::Tokens<'_>, offset: &mut usize| -> Option<(TokenKind, usize, usize)> {
        let tok = iter.next()?;
        let start = *offset;
        let len = usize::try_from(tok.len).expect("token length fits in usize");
        let end = start.saturating_add(len);
        *offset = end;
        Some((tok.kind, start, end))
    };

    // Phase 1: walk leading frontmatter, `//!` / `/*!` module docs, and `#![...]` inner attrs.
    loop {
        let cur = match pending.take() {
            Some(t) => t,
            None => match next_raw(&mut iter, &mut raw_tokens_offset) {
                Some(t) => t,
                None => break,
            },
        };
        let (kind, _, end) = cur;
        if matches!(
            kind,
            TokenKind::Whitespace
                | TokenKind::LineComment { doc_style: None }
                | TokenKind::BlockComment { doc_style: None, .. }
        ) {
            // Plain comments only belong to the header if an inner doc or attribute follows.
            continue;
        }
        if matches!(
            kind,
            TokenKind::Frontmatter { .. }
                | TokenKind::LineComment { doc_style: Some(DocStyle::Inner) }
                | TokenKind::BlockComment { doc_style: Some(DocStyle::Inner), .. }
        ) {
            after_header = advance_past_line_end(bytes, end);
            continue;
        }
        if kind == TokenKind::Pound {
            // Check if this is an inner attribute `#![...]`.
            let mut look_off = raw_tokens_offset;
            let mut look_iter = tokenize_from(src, look_off);
            let mut bang_tok = None;
            while let Some(t) = next_raw(&mut look_iter, &mut look_off) {
                if !is_trivia(t.0) {
                    bang_tok = Some(t);
                    break;
                }
            }
            let is_inner_attr = bang_tok.is_some_and(|(k, _, _)| k == TokenKind::Bang);
            if is_inner_attr {
                let mut bracket_tok = None;
                while let Some(t) = next_raw(&mut look_iter, &mut look_off) {
                    if !is_trivia(t.0) {
                        bracket_tok = Some(t);
                        break;
                    }
                }
                if bracket_tok.is_some_and(|(k, _, _)| k == TokenKind::OpenBracket) {
                    // Consume through matching `]`.
                    let mut depth = 1usize;
                    let mut attr_end = look_off;
                    while depth > 0 {
                        let Some((k, _, e)) = next_raw(&mut look_iter, &mut look_off) else {
                            break;
                        };
                        attr_end = e;
                        if k == TokenKind::OpenBracket {
                            depth += 1;
                        } else if k == TokenKind::CloseBracket {
                            depth = depth.saturating_sub(1);
                        }
                    }
                    iter = look_iter;
                    raw_tokens_offset = look_off;
                    after_header = advance_past_line_end(bytes, attr_end);
                    continue;
                }
            }
        }
        pending = Some(cur);
        break;
    }

    // Phase 2: scan leading top-level `use ...;` (and `extern crate ...;`) statements.
    let mut after_last_use: Option<usize> = None;

    let pull_sig = |pending: &mut Option<(TokenKind, usize, usize)>,
                    iter: &mut blaze_lex::Tokens<'_>,
                    off: &mut usize|
     -> Option<(TokenKind, usize, usize)> {
        loop {
            let t = match pending.take() {
                Some(tok) => tok,
                None => next_raw(iter, off)?,
            };
            if !is_trivia(t.0) {
                return Some(t);
            }
        }
    };

    loop {
        let Some(mut cur) = pull_sig(&mut pending, &mut iter, &mut raw_tokens_offset) else {
            break;
        };

        // Skip outer attributes `#[...]` attached to this item.
        while cur.0 == TokenKind::Pound {
            let Some(next) = pull_sig(&mut pending, &mut iter, &mut raw_tokens_offset) else {
                cur = (TokenKind::Eof, src.len(), src.len());
                break;
            };
            if next.0 != TokenKind::OpenBracket {
                cur = (TokenKind::Eof, src.len(), src.len());
                break;
            }
            let mut depth = 1usize;
            while depth > 0 {
                let Some(t) = pull_sig(&mut pending, &mut iter, &mut raw_tokens_offset) else {
                    break;
                };
                if t.0 == TokenKind::OpenBracket {
                    depth += 1;
                } else if t.0 == TokenKind::CloseBracket {
                    depth = depth.saturating_sub(1);
                }
            }
            let Some(after_attr) = pull_sig(&mut pending, &mut iter, &mut raw_tokens_offset) else {
                cur = (TokenKind::Eof, src.len(), src.len());
                break;
            };
            cur = after_attr;
        }

        if cur.0 == TokenKind::Eof {
            break;
        }

        // Skip optional `pub` / `pub(...)`.
        if cur.0 == TokenKind::Ident && src.get(cur.1..cur.2) == Some("pub") {
            let Some(next) = pull_sig(&mut pending, &mut iter, &mut raw_tokens_offset) else {
                break;
            };
            if next.0 == TokenKind::OpenParen {
                let mut depth = 1usize;
                while depth > 0 {
                    let Some(t) = pull_sig(&mut pending, &mut iter, &mut raw_tokens_offset) else {
                        break;
                    };
                    if t.0 == TokenKind::OpenParen {
                        depth += 1;
                    } else if t.0 == TokenKind::CloseParen {
                        depth = depth.saturating_sub(1);
                    }
                }
                let Some(after_vis) = pull_sig(&mut pending, &mut iter, &mut raw_tokens_offset) else {
                    break;
                };
                cur = after_vis;
            } else {
                cur = next;
            }
        }

        if cur.0 == TokenKind::Ident && src.get(cur.1..cur.2) == Some("use") {
            let mut depth = 0usize;
            let mut semi_end = cur.2;
            while let Some(t) = pull_sig(&mut pending, &mut iter, &mut raw_tokens_offset) {
                semi_end = t.2;
                if close_for_open(t.0).is_some() {
                    depth += 1;
                } else if is_close_delim(t.0) {
                    depth = depth.saturating_sub(1);
                } else if t.0 == TokenKind::Semi && depth == 0 {
                    break;
                }
            }
            after_last_use = Some(advance_past_line_end(bytes, semi_end));
            continue;
        }

        if cur.0 == TokenKind::Ident && src.get(cur.1..cur.2) == Some("extern") {
            let Some(next) = pull_sig(&mut pending, &mut iter, &mut raw_tokens_offset) else {
                break;
            };
            if next.0 == TokenKind::Ident && src.get(next.1..next.2) == Some("crate") {
                while let Some(t) = pull_sig(&mut pending, &mut iter, &mut raw_tokens_offset) {
                    if t.0 == TokenKind::Semi {
                        break;
                    }
                }
                continue;
            }
        }

        break;
    }

    if let Some(pos) = after_last_use {
        let leading_newline = pos > 0 && bytes.get(pos - 1) != Some(&b'\n');
        return UseInsertion { offset: pos, leading_newline, trailing_newline: false };
    }

    if after_header > 0 {
        // If a single blank line follows the header, place `use` right after that blank line
        // with a clean blank line separating it from the code below.
        if bytes.get(after_header) == Some(&b'\n') {
            return UseInsertion {
                offset: after_header + 1,
                leading_newline: false,
                trailing_newline: after_header + 1 < bytes.len(),
            };
        }
        if bytes.get(after_header..after_header + 2) == Some(b"\r\n") {
            return UseInsertion {
                offset: after_header + 2,
                leading_newline: false,
                trailing_newline: after_header + 2 < bytes.len(),
            };
        }
        let leading_newline = bytes.get(after_header - 1) != Some(&b'\n');
        return UseInsertion {
            offset: after_header,
            leading_newline,
            trailing_newline: false,
        };
    }

    UseInsertion { offset: 0, leading_newline: false, trailing_newline: false }
}

fn tokenize_from(src: &str, byte_offset: usize) -> blaze_lex::Tokens<'_> {
    let tail = src.get(byte_offset..).unwrap_or("");
    tokenize(tail, FrontmatterAllowed::No, Cpu::BASELINE)
}

fn advance_past_line_end(bytes: &[u8], from: usize) -> usize {
    let mut pos = from;
    while let Some(&b) = bytes.get(pos) {
        pos += 1;
        if b == b'\n' {
            break;
        }
    }
    pos
}

fn insert_use_line<A: Allocator + Copy>(
    src: &str,
    use_path: &str,
    alloc: A,
) -> Result<String<A>, CodemodError> {
    let plan = find_use_insertion(src);
    let extra = use_path.len().saturating_add(10);
    let mut out = String::try_with_capacity_in(src.len().saturating_add(extra), alloc)?;

    if let Some(head) = src.get(..plan.offset) {
        out.try_push_str(head)?;
    }
    if plan.leading_newline {
        out.try_push('\n')?;
    }
    out.try_push_str("use ")?;
    out.try_push_str(use_path)?;
    out.try_push_str(";\n")?;
    if plan.trailing_newline {
        out.try_push('\n')?;
    }
    if let Some(tail) = src.get(plan.offset..) {
        out.try_push_str(tail)?;
    }
    Ok(out)
}

// ---------------------------------------------------------------------------
// Built-in `migrate-using-alloc` deterministic token/AST rewrite engine
// ---------------------------------------------------------------------------

/// Maximum recursive nesting depth for `migrate-using-alloc` generic/call rewrites (Rule 18).
const MAX_MIGRATE_DEPTH: usize = 32;

struct LegacyTypeSpec {
    legacy: &'static str,
    canonical: &'static str,
    /// When `Some(n)`, truncates non-lifetime generic arguments to at most `n` (stripping a
    /// trailing `<..., A>` allocator parameter on aliases like `HashMap<K, V, A>`).
    max_type_args: Option<usize>,
}

const LEGACY_TYPE_SPECS: &[LegacyTypeSpec] = &[
    LegacyTypeSpec { legacy: "SmallFrameVec", canonical: "SmallVec", max_type_args: None },
    LegacyTypeSpec { legacy: "SmallUnmanagedVec", canonical: "SmallVec", max_type_args: None },
    LegacyTypeSpec { legacy: "LargeFrameVec", canonical: "Vec", max_type_args: None },
    LegacyTypeSpec { legacy: "LargeUnmanagedVec", canonical: "Vec", max_type_args: None },
    LegacyTypeSpec { legacy: "SmallFrameString", canonical: "SmallString", max_type_args: Some(0) },
    LegacyTypeSpec { legacy: "SmallUnmanagedString", canonical: "SmallString", max_type_args: Some(0) },
    LegacyTypeSpec { legacy: "LargeFrameString", canonical: "String", max_type_args: Some(0) },
    LegacyTypeSpec { legacy: "LargeUnmanagedString", canonical: "String", max_type_args: Some(0) },
    LegacyTypeSpec { legacy: "ADeque", canonical: "VecDeque", max_type_args: None },
    LegacyTypeSpec { legacy: "FrameDeque", canonical: "VecDeque", max_type_args: None },
    LegacyTypeSpec { legacy: "ABTreeMap", canonical: "BTreeMap", max_type_args: None },
    LegacyTypeSpec { legacy: "ABTreeSet", canonical: "BTreeSet", max_type_args: None },
    LegacyTypeSpec { legacy: "AArc", canonical: "Arc", max_type_args: None },
    LegacyTypeSpec { legacy: "ARc", canonical: "Rc", max_type_args: None },
    LegacyTypeSpec { legacy: "AThinArc", canonical: "ThinArc", max_type_args: None },
    LegacyTypeSpec { legacy: "AThinArcSlice", canonical: "ThinArcSlice", max_type_args: None },
    LegacyTypeSpec { legacy: "AThinStr", canonical: "ThinStr", max_type_args: Some(0) },
    LegacyTypeSpec { legacy: "HashMap", canonical: "Map", max_type_args: Some(2) },
    LegacyTypeSpec { legacy: "ByHash", canonical: "Map", max_type_args: Some(2) },
    LegacyTypeSpec { legacy: "HashSet", canonical: "Set", max_type_args: Some(1) },
    LegacyTypeSpec { legacy: "ByHashSet", canonical: "Set", max_type_args: Some(1) },
    LegacyTypeSpec { legacy: "IndexMap", canonical: "OrderMap", max_type_args: Some(2) },
    LegacyTypeSpec { legacy: "IndexSet", canonical: "OrderSet", max_type_args: Some(1) },
    LegacyTypeSpec { legacy: "ABuckets", canonical: "Buckets", max_type_args: None },
    LegacyTypeSpec { legacy: "FrameBuckets", canonical: "Buckets", max_type_args: None },
    LegacyTypeSpec { legacy: "UnmanagedBuckets", canonical: "Buckets", max_type_args: None },
    LegacyTypeSpec { legacy: "FrameBucketWriter", canonical: "BucketWriter", max_type_args: None },
    LegacyTypeSpec { legacy: "UnmanagedBucketWriter", canonical: "BucketWriter", max_type_args: None },
    LegacyTypeSpec { legacy: "ALists", canonical: "Lists", max_type_args: None },
    LegacyTypeSpec { legacy: "FrameLists", canonical: "Lists", max_type_args: None },
    LegacyTypeSpec { legacy: "UnmanagedLists", canonical: "Lists", max_type_args: None },
    LegacyTypeSpec { legacy: "FrameVecIdx", canonical: "VecIdx", max_type_args: None },
    LegacyTypeSpec { legacy: "UnmanagedVecIdx", canonical: "VecIdx", max_type_args: None },
    LegacyTypeSpec { legacy: "FrameStringIdx", canonical: "StringIdx", max_type_args: None },
    LegacyTypeSpec { legacy: "UnmanagedStringIdx", canonical: "StringIdx", max_type_args: None },
    LegacyTypeSpec { legacy: "UnmanagedOpenRow", canonical: "OpenRow", max_type_args: Some(1) },
    LegacyTypeSpec { legacy: "FrameBitCol", canonical: "BitCol", max_type_args: Some(0) },
    LegacyTypeSpec { legacy: "UnmanagedBitCol", canonical: "BitCol", max_type_args: Some(0) },
    LegacyTypeSpec { legacy: "FrameSmallTagCol", canonical: "SmallTagCol", max_type_args: None },
    LegacyTypeSpec { legacy: "UnmanagedSmallTagCol", canonical: "SmallTagCol", max_type_args: None },
    LegacyTypeSpec { legacy: "FrameSortedMap", canonical: "FlatMap", max_type_args: None },
    LegacyTypeSpec { legacy: "FrameSortedSet", canonical: "FlatSet", max_type_args: None },
    LegacyTypeSpec { legacy: "SortedMap", canonical: "FlatMap", max_type_args: Some(2) },
    LegacyTypeSpec { legacy: "SortedSet", canonical: "FlatSet", max_type_args: Some(1) },
    LegacyTypeSpec { legacy: "CapVec", canonical: "Vec", max_type_args: None },
    LegacyTypeSpec { legacy: "CapString", canonical: "String", max_type_args: Some(0) },
    LegacyTypeSpec { legacy: "CapMap", canonical: "Map", max_type_args: None },
    LegacyTypeSpec { legacy: "CapSet", canonical: "Set", max_type_args: None },
    LegacyTypeSpec { legacy: "CapBox", canonical: "Box", max_type_args: None },
    LegacyTypeSpec { legacy: "CapSoa", canonical: "Soa", max_type_args: None },
    LegacyTypeSpec { legacy: "CapOrderMap", canonical: "OrderMap", max_type_args: None },
    LegacyTypeSpec { legacy: "CapOrderSet", canonical: "OrderSet", max_type_args: None },
    LegacyTypeSpec { legacy: "CapDeque", canonical: "VecDeque", max_type_args: None },
    LegacyTypeSpec { legacy: "CapBTreeMap", canonical: "BTreeMap", max_type_args: None },
    LegacyTypeSpec { legacy: "CapBTreeSet", canonical: "BTreeSet", max_type_args: None },
    LegacyTypeSpec { legacy: "CapBuckets", canonical: "Buckets", max_type_args: None },
    LegacyTypeSpec { legacy: "CapLists", canonical: "Lists", max_type_args: None },
    LegacyTypeSpec { legacy: "CapBitCol", canonical: "BitCol", max_type_args: Some(0) },
    LegacyTypeSpec { legacy: "CapSmallTagCol", canonical: "SmallTagCol", max_type_args: None },
    LegacyTypeSpec { legacy: "CapFlatMap", canonical: "FlatMap", max_type_args: None },
    LegacyTypeSpec { legacy: "CapFlatSet", canonical: "FlatSet", max_type_args: None },
];

struct CallInRewrite {
    legacy: &'static str,
    canonical: &'static str,
    min_args: usize,
}

const ASSOC_IN_REWRITES: &[CallInRewrite] = &[
    CallInRewrite { legacy: "new_in", canonical: "new", min_args: 1 },
    CallInRewrite { legacy: "try_new_in", canonical: "try_new", min_args: 1 },
    CallInRewrite { legacy: "with_capacity_in", canonical: "with_capacity", min_args: 2 },
    CallInRewrite { legacy: "try_with_capacity_in", canonical: "try_with_capacity", min_args: 2 },
    CallInRewrite { legacy: "from_str_in", canonical: "from_str", min_args: 2 },
    CallInRewrite { legacy: "try_from_str_in", canonical: "try_from_str", min_args: 2 },
    CallInRewrite { legacy: "from_slice_in", canonical: "from_slice", min_args: 2 },
    CallInRewrite { legacy: "try_from_slice_in", canonical: "try_from_slice", min_args: 2 },
    CallInRewrite { legacy: "from_elem_in", canonical: "from_elem", min_args: 3 },
    CallInRewrite { legacy: "try_from_elem_in", canonical: "try_from_elem", min_args: 3 },
    CallInRewrite { legacy: "with_hasher_in", canonical: "with_hasher", min_args: 2 },
    CallInRewrite { legacy: "with_capacity_and_hasher_in", canonical: "with_capacity_and_hasher", min_args: 3 },
];

const METHOD_IN_REWRITES: &[CallInRewrite] = &[
    CallInRewrite { legacy: "push_in", canonical: "push", min_args: 2 },
    CallInRewrite { legacy: "try_push_in", canonical: "try_push", min_args: 2 },
    CallInRewrite { legacy: "push_str_in", canonical: "push_str", min_args: 2 },
    CallInRewrite { legacy: "try_push_str_in", canonical: "try_push_str", min_args: 2 },
    CallInRewrite { legacy: "push_back_in", canonical: "push_back", min_args: 2 },
    CallInRewrite { legacy: "try_push_back_in", canonical: "try_push_back", min_args: 2 },
    CallInRewrite { legacy: "push_front_in", canonical: "push_front", min_args: 2 },
    CallInRewrite { legacy: "try_push_front_in", canonical: "try_push_front", min_args: 2 },
    CallInRewrite { legacy: "reserve_in", canonical: "reserve", min_args: 2 },
    CallInRewrite { legacy: "try_reserve_in", canonical: "try_reserve", min_args: 2 },
    CallInRewrite { legacy: "reserve_exact_in", canonical: "reserve_exact", min_args: 2 },
    CallInRewrite { legacy: "try_reserve_exact_in", canonical: "try_reserve_exact", min_args: 2 },
    CallInRewrite { legacy: "extend_from_slice_in", canonical: "extend_from_slice", min_args: 2 },
    CallInRewrite { legacy: "try_extend_from_slice_in", canonical: "try_extend_from_slice", min_args: 2 },
    CallInRewrite { legacy: "resize_in", canonical: "resize", min_args: 3 },
    CallInRewrite { legacy: "try_resize_in", canonical: "try_resize", min_args: 3 },
    CallInRewrite { legacy: "insert_in", canonical: "insert", min_args: 2 },
    CallInRewrite { legacy: "try_insert_in", canonical: "try_insert", min_args: 2 },
];

fn lookup_legacy_type(ident: &str) -> Option<&'static LegacyTypeSpec> {
    // Allocator prefixes share the same argument rules as the corresponding Cap aliases.
    let family = ident.strip_prefix("A")
        .or_else(|| ident.strip_prefix("B").filter(|&name| name != "Soa"))
        .or_else(|| ident.strip_prefix("Frame"))
        .or_else(|| ident.strip_prefix("Unmanaged"));
    let ident = match family {
        Some("Vec") => "CapVec",
        Some("String") => "CapString",
        Some("Box") => "CapBox",
        Some("Soa") => "CapSoa",
        Some("Map") => "CapMap",
        Some("Set") => "CapSet",
        Some(_) | None => ident,
    };
    LEGACY_TYPE_SPECS.iter().find(|spec| spec.legacy == ident)
}

fn lookup_call_in(table: &'static [CallInRewrite], ident: &str) -> Option<&'static CallInRewrite> {
    table.iter().find(|r| r.legacy == ident)
}

#[inline]
fn is_lifetime_arg(tokens: &[SignificantToken], arg: ArgSpan) -> bool {
    arg.tok_end == arg.tok_start + 1
        && tokens
            .get(arg.tok_start)
            .is_some_and(|t| matches!(t.kind, TokenKind::Lifetime { .. } | TokenKind::RawLifetime))
}

#[inline]
fn is_decl_keyword(word: &str) -> bool {
    matches!(word, "struct" | "enum" | "type" | "trait" | "mod" | "fn")
}

/// Finds the matching `>` for an opening `<` at `lt_idx` within `tokens[..end_idx]`.
/// Returns `None` if a statement terminator `;` or block delimiter `{`/`}` is met at angle depth 0.
fn find_matching_gt(tokens: &[SignificantToken], lt_idx: usize, end_idx: usize) -> Option<usize> {
    let clamped = end_idx.min(tokens.len());
    if tokens.get(lt_idx).is_none_or(|t| t.kind != TokenKind::Lt) {
        return None;
    }
    let mut depth = 1usize;
    let mut i = lt_idx + 1;
    while i < clamped {
        let tok = tokens[i];
        if close_for_open(tok.kind).is_some()
            && tok.has_matching_close()
            && tok.matching_close < clamped
        {
            i = tok.matching_close + 1;
            continue;
        }
        if tok.kind == TokenKind::Lt {
            depth += 1;
        } else if tok.kind == TokenKind::Gt {
            depth -= 1;
            if depth == 0 {
                return Some(i);
            }
        } else if matches!(tok.kind, TokenKind::Semi | TokenKind::OpenBrace | TokenKind::CloseBrace) {
            return None;
        }
        i += 1;
    }
    None
}

/// Rewrites `src[byte_start..byte_end]` covering `tokens[tok_start..tok_end]` by recursively
/// collecting `migrate-using-alloc` edits within that slice and splicing them locally.
fn rewrite_migrate_subrange<A: Allocator + Copy>(
    src: &str,
    tokens: &[SignificantToken],
    tok_start: usize,
    tok_end: usize,
    byte_start: usize,
    byte_end: usize,
    depth: usize,
    alloc: A,
) -> Result<String<A>, CodemodError> {
    let mut sub_edits: Vec<SpanEdit<A>, A> = Vec::new_in(alloc);
    if depth < MAX_MIGRATE_DEPTH {
        find_migrate_using_alloc_edits_depth(
            src,
            tokens,
            tok_start,
            tok_end,
            depth + 1,
            &mut sub_edits,
            alloc,
        )?;
    }
    splice_range(
        src,
        byte_start..byte_end,
        sub_edits.as_slice(),
        SpanEdit::borrowed,
        |_, _, _| Ok(()),
        alloc,
    )
}

fn find_migrate_using_alloc_edits<A: Allocator + Copy>(
    src: &str,
    tokens: &[SignificantToken],
    start_idx: usize,
    end_idx: usize,
    edits: &mut Vec<SpanEdit<A>, A>,
    alloc: A,
) -> Result<(), CodemodError> {
    find_migrate_using_alloc_edits_depth(src, tokens, start_idx, end_idx, 0, edits, alloc)
}

fn find_migrate_using_alloc_edits_depth<A: Allocator + Copy>(
    src: &str,
    tokens: &[SignificantToken],
    start_idx: usize,
    end_idx: usize,
    depth: usize,
    edits: &mut Vec<SpanEdit<A>, A>,
    alloc: A,
) -> Result<(), CodemodError> {
    let clamped_end = end_idx.min(tokens.len());
    let mut i = start_idx;
    while i < clamped_end {
        let tok = tokens[i];
        if tok.in_attr {
            i += 1;
            continue;
        }

        // Associated calls and method calls both drop their trailing allocator argument.
        let call = if i + 3 < clamped_end && is_double_colon(tokens, i) {
            Some((i + 3, "::", ASSOC_IN_REWRITES))
        } else if i + 2 < clamped_end && tok.kind == TokenKind::Dot {
            Some((i + 2, ".", METHOD_IN_REWRITES))
        } else {
            None
        };
        let rewrite = call.and_then(|(open_idx, separator, table)| {
            let name = tokens[open_idx - 1];
            let open = tokens[open_idx];
            if !is_ident_tok(name.kind)
                || open.kind != TokenKind::OpenParen
                || !open.has_matching_close()
                || open.matching_close >= clamped_end
            {
                return None;
            }
            let rule = lookup_call_in(table, name.text(src))?;
            Some((open_idx, open.matching_close, separator, rule))
        });
        if let Some((open_idx, close_idx, separator, rule)) = rewrite {
            let args = split_delimited_args(tokens, open_idx, alloc)?;
            if args.len() >= rule.min_args {
                let mut repl = String::new_in(alloc);
                repl.try_push_str(separator)?;
                repl.try_push_str(rule.canonical)?;
                repl.try_push('(')?;
                let kept_count = args.len() - 1;
                for (arg_i, arg) in args.as_slice()[..kept_count].iter().enumerate() {
                    if arg_i > 0 {
                        repl.try_push_str(", ")?;
                    }
                    let rewritten = rewrite_migrate_subrange(
                        src,
                        tokens,
                        arg.tok_start,
                        arg.tok_end,
                        arg.byte_start,
                        arg.byte_end,
                        depth,
                        alloc,
                    )?;
                    repl.try_push_str(rewritten.as_str())?;
                }
                repl.try_push(')')?;
                edits
                    .try_push(SpanEdit {
                        byte_start: tokens[i].start,
                        byte_end: tokens[close_idx].end,
                        replacement: repl,
                    })
                    .map_err(|r| r.why)?;
                i = close_idx + 1;
                continue;
            }
        }

        // Redundant import aliases such as `use blaze_own::cap::Vec as CapVec;`.
        let alias_followed_by_use_end = tokens.get(i + 3).is_none_or(|t| {
            matches!(t.kind, TokenKind::Comma | TokenKind::CloseBrace | TokenKind::Semi)
        });
        let alias_preceded_by_dot = i > start_idx && tokens[i - 1].kind == TokenKind::Dot;
        if i + 2 < clamped_end
            && !alias_preceded_by_dot
            && alias_followed_by_use_end
            && is_ident_tok(tok.kind)
            && tokens[i + 1].kind == TokenKind::Ident
            && tokens[i + 1].text(src) == "as"
            && is_ident_tok(tokens[i + 2].kind)
            && lookup_legacy_type(tokens[i + 2].text(src))
                .is_some_and(|spec| spec.canonical == tok.text(src))
        {
            edits
                .try_push(SpanEdit {
                    byte_start: tok.start,
                    byte_end: tokens[i + 2].end,
                    replacement: String::try_from_str_in(tok.text(src), alloc)?,
                })
                .map_err(|r| r.why)?;
            i += 3;
            continue;
        }

        // Container type names with a leading lifetime or trailing allocator parameter.
        if let Some(spec) = is_ident_tok(tok.kind).then(|| tok.text(src)).and_then(lookup_legacy_type)
        {
            let preceded_by_dot = i > start_idx && tokens[i - 1].kind == TokenKind::Dot;
            let preceded_by_decl = i > start_idx
                && is_ident_tok(tokens[i - 1].kind)
                && is_decl_keyword(tokens[i - 1].text(src));
            if !preceded_by_dot && !preceded_by_decl {
                // Check for turbofish `::<...>` or generic `<...>`.
                let (turbofish, lt_opt) = if i + 3 < clamped_end
                    && is_double_colon(tokens, i + 1)
                    && tokens[i + 3].kind == TokenKind::Lt
                {
                    (true, Some(i + 3))
                } else if i + 1 < clamped_end && tokens[i + 1].kind == TokenKind::Lt {
                    (false, Some(i + 1))
                } else {
                    (false, None)
                };

                if let Some((lt_idx, gt_idx)) = lt_opt.and_then(|lt| {
                    find_matching_gt(tokens, lt, clamped_end).map(|gt| (lt, gt))
                }) {
                    let gen_args =
                        split_top_level_commas(tokens, lt_idx + 1, gt_idx, true, alloc)?;
                    // Strip leading lifetime parameters (`'a`, `'_`, `'id`), preserving the
                    // single borrow lifetime on `UnmanagedOpenRow<'a, 'id, T, A>` -> `OpenRow<'a, T>`.
                    let mut first_type_idx = 0usize;
                    while first_type_idx < gen_args.len()
                        && is_lifetime_arg(tokens, gen_args[first_type_idx])
                    {
                        first_type_idx += 1;
                    }
                    let kept_lifetime = if spec.legacy == "UnmanagedOpenRow" && first_type_idx > 0 {
                        Some(gen_args[0])
                    } else {
                        None
                    };
                    let remaining = &gen_args.as_slice()[first_type_idx..];
                    let keep_len = match spec.max_type_args {
                        Some(max_n) => remaining.len().min(max_n),
                        None => remaining.len(),
                    };

                    let mut repl = String::new_in(alloc);
                    repl.try_push_str(spec.canonical)?;
                    if kept_lifetime.is_some() || keep_len > 0 {
                        if turbofish {
                            repl.try_push_str("::")?;
                        }
                        repl.try_push('<')?;
                        let mut wrote = 0usize;
                        if let Some(lf) = kept_lifetime {
                            repl.try_push_str(src.get(lf.byte_start..lf.byte_end).unwrap_or(""))?;
                            wrote += 1;
                        }
                        for arg in &remaining[..keep_len] {
                            if wrote > 0 {
                                repl.try_push_str(", ")?;
                            }
                            let rewritten = rewrite_migrate_subrange(
                                src,
                                tokens,
                                arg.tok_start,
                                arg.tok_end,
                                arg.byte_start,
                                arg.byte_end,
                                depth,
                                alloc,
                            )?;
                            repl.try_push_str(rewritten.as_str())?;
                            wrote += 1;
                        }
                        repl.try_push('>')?;
                    }
                    edits
                        .try_push(SpanEdit {
                            byte_start: tok.start,
                            byte_end: tokens[gt_idx].end,
                            replacement: repl,
                        })
                        .map_err(|r| r.why)?;
                    i = gt_idx + 1;
                    continue;
                }

                // Bare type identifier in an import, type annotation, or constructor.
                let repl = String::try_from_str_in(spec.canonical, alloc)?;
                edits
                    .try_push(SpanEdit {
                        byte_start: tok.start,
                        byte_end: tok.end,
                        replacement: repl,
                    })
                    .map_err(|r| r.why)?;
                i += 1;
                continue;
            }
        }

        i += 1;
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// Formatting & line-slicing helpers
// ---------------------------------------------------------------------------

fn write_prefixed_lines(out: &mut impl fmt::Write, prefix: &str, parts: &[&str]) -> fmt::Result {
    out.write_str(prefix)?;
    let mut chars = parts.iter().flat_map(|part| part.chars()).peekable();
    while let Some(ch) = chars.next() {
        match ch {
            '\r' if matches!(chars.peek(), Some('\n') | None) => {}
            '\n' => {
                out.write_char('\n')?;
                out.write_str(prefix)?;
            }
            other => out.write_char(other)?,
        }
    }
    out.write_char('\n')
}

fn write_json_str(out: &mut impl fmt::Write, parts: &[&str]) -> fmt::Result {
    out.write_char('"')?;
    for ch in parts.iter().flat_map(|part| part.chars()) {
        match ch {
            '"' => out.write_str("\\\"")?,
            '\\' => out.write_str("\\\\")?,
            '\n' => out.write_str("\\n")?,
            '\r' => out.write_str("\\r")?,
            '\t' => out.write_str("\\t")?,
            '\u{08}' => out.write_str("\\b")?,
            '\u{0C}' => out.write_str("\\f")?,
            c if c < '\u{20}' => write!(out, "\\u{:04x}", u32::from(c))?,
            other => out.write_char(other)?,
        }
    }
    out.write_char('"')
}

// ---------------------------------------------------------------------------
// Unit tests (100% no_std over `blaze_own::testing::heap`)
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use blaze_own::{Alloc, String, Vec};

    use super::*;

    fn heap() -> Alloc<'static> {
        blaze_own::testing::heap().alloc()
    }

    #[test]
    fn token_pattern_single_and_variadic_skips_comments_and_strings() {
        let a = heap();
        let src = r#"// Csr::new(ignored)
/* Csr::new(also_ignored) */
fn demo(alloc: Alloc) {
    let s = "Csr::new(in_string)";
    let x = Csr::new(alloc);
    let y = Csr::new(crate::my_alloc);
    let z = Csr::new((a + b));
}
"#;
        let rule = RuleKind::TokenPattern {
            pattern: "Csr::new($a)",
            replace: "Lists::new($a)",
        };
        let plan = apply_rule_to_file_in("src/demo.rs", src, &rule, None, a)
            .expect("rule succeeds")
            .expect("matches found");

        assert_eq!(plan.matches.len(), 3);
        assert!(!plan.added_use);
        assert!(plan.rewritten.as_str().contains("// Csr::new(ignored)"));
        assert!(plan.rewritten.as_str().contains("/* Csr::new(also_ignored) */"));
        assert!(plan.rewritten.as_str().contains("\"Csr::new(in_string)\""));
        assert!(plan.rewritten.as_str().contains("let x = Lists::new(alloc);"));
        assert!(plan.rewritten.as_str().contains("let y = Lists::new(crate::my_alloc);"));
        assert!(plan.rewritten.as_str().contains("let z = Lists::new((a + b));"));

        // Variadic `$...args` preserves nested delimiter groups and skips comments/strings.
        let src_var = r#"fn call() {
    // foo(1, 2)
    let _ = "foo(3, 4)";
    foo(1, baz(2, 3));
    foo(a) + other(b);
}
"#;
        let rule_var = RuleKind::TokenPattern {
            pattern: "foo($...args)",
            replace: "bar(ctx, $...args)",
        };
        let plan_var = apply_rule_to_file_in("src/call.rs", src_var, &rule_var, None, a)
            .expect("variadic rule succeeds")
            .expect("variadic matches found");

        assert_eq!(plan_var.matches.len(), 2);
        assert!(plan_var.rewritten.as_str().contains("// foo(1, 2)"));
        assert!(plan_var.rewritten.as_str().contains("\"foo(3, 4)\""));
        assert!(plan_var.rewritten.as_str().contains("bar(ctx, 1, baz(2, 3));"));
        assert!(plan_var.rewritten.as_str().contains("bar(ctx, a) + other(b);"));

        // `$lit` matches only literal tokens, not identifiers.
        let src_lit = "fn f() { take(42); take(var); }\n";
        let rule_lit = RuleKind::TokenPattern {
            pattern: "take($lit)",
            replace: "take_const($lit)",
        };
        let plan_lit = apply_rule_to_file_in("src/lit.rs", src_lit, &rule_lit, None, a)
            .expect("lit rule succeeds")
            .expect("lit match");
        assert_eq!(plan_lit.matches.len(), 1);
        assert_eq!(plan_lit.rewritten.as_str(), "fn f() { take_const(42); take(var); }\n");
    }

    #[test]
    fn rename_path_exact_skips_partial_idents_comments_and_strings() {
        let a = heap();
        let src = r#"// blaze_own::Csr in comment
use blaze_own::Csr;
fn f() {
    let _ = "blaze_own::Csr";
    let a = blaze_own::Csr::new();
    let b = blaze_own :: /* keep */ Csr::with_cap();
    let c = blaze_own::MyCsr::new();
    let d = my_blaze_own::Csr::new();
    let e = blaze_own::Csr2::new();
}
"#;
        let rule = RuleKind::RenamePath {
            from: "blaze_own::Csr",
            to: "blaze_own::Lists",
        };
        let plan = apply_rule_to_file_in("src/path.rs", src, &rule, None, a)
            .expect("rename succeeds")
            .expect("matches found");

        assert_eq!(plan.matches.len(), 3);
        let out = plan.rewritten.as_str();
        assert!(out.contains("// blaze_own::Csr in comment"));
        assert!(out.contains("use blaze_own::Lists;"));
        assert!(out.contains("\"blaze_own::Csr\""));
        assert!(out.contains("let a = blaze_own::Lists::new();"));
        assert!(out.contains("let b = blaze_own::Lists::with_cap();"));
        assert!(out.contains("let c = blaze_own::MyCsr::new();"));
        assert!(out.contains("let d = my_blaze_own::Csr::new();"));
        assert!(out.contains("let e = blaze_own::Csr2::new();"));
    }

    #[test]
    fn string_literal_exact_and_prefix_skip_attrs_and_comments() {
        let a = heap();
        let src = r##"#![doc = ".acme/v2/toolchain"]
// ".acme/v2/toolchain"
#[doc = ".acme/v2/toolchain"]
#[expect(clippy::all, reason = "touches .acme/v2/toolchain")]
#[cfg(feature = "x")]
fn paths() {
    let tc = ".acme/v2/toolchain";
    let prof = ".acme/v2/profile.txt";
    let raw = r#".acme/v2/store/index"#;
}
"##;

        let exact_rule = RuleKind::StringLiteral {
            match_kind: StringMatch::Exact(".acme/v2/toolchain"),
            replace_expr: "acme_paths::home::TOOLCHAIN",
            skip_attrs: true,
        };
        let exact_plan = apply_rule_to_file_in("src/paths.rs", src, &exact_rule, None, a)
            .expect("exact rule succeeds")
            .expect("exact match");
        assert_eq!(exact_plan.matches.len(), 1);
        let exact_out = exact_plan.rewritten.as_str();
        assert!(exact_out.contains("#![doc = \".acme/v2/toolchain\"]"));
        assert!(exact_out.contains("#[doc = \".acme/v2/toolchain\"]"));
        assert!(exact_out.contains("reason = \"touches .acme/v2/toolchain\""));
        assert!(exact_out.contains("// \".acme/v2/toolchain\""));
        assert!(exact_out.contains("let tc = acme_paths::home::TOOLCHAIN;"));

        let prefix_rule = RuleKind::StringLiteral {
            match_kind: StringMatch::Prefix(".acme/v2/"),
            replace_expr: "acme_paths::root_join(\"$rest\")",
            skip_attrs: true,
        };
        let prefix_plan = apply_rule_to_file_in("src/paths.rs", src, &prefix_rule, None, a)
            .expect("prefix rule succeeds")
            .expect("prefix matches");
        assert_eq!(prefix_plan.matches.len(), 3);
        let prefix_out = prefix_plan.rewritten.as_str();
        assert!(prefix_out.contains("#![doc = \".acme/v2/toolchain\"]"));
        assert!(prefix_out.contains("#[doc = \".acme/v2/toolchain\"]"));
        assert!(prefix_out.contains("let tc = acme_paths::root_join(\"toolchain\");"));
        assert!(prefix_out.contains("let prof = acme_paths::root_join(\"profile.txt\");"));
        assert!(prefix_out.contains("let raw = acme_paths::root_join(\"store/index\");"));
    }

    #[test]
    fn add_use_inserts_after_header_and_is_idempotent() {
        let a = heap();
        let src = "//! Module doc.\n#![no_std]\n\nfn run() {\n    let _ = Csr::new(a);\n}\n";
        let rule = RuleKind::TokenPattern {
            pattern: "Csr::new($x)",
            replace: "Lists::new($x)",
        };

        let first = apply_rule_to_file_in("src/lib.rs", src, &rule, Some("blaze_own::Lists"), a)
            .expect("first run succeeds")
            .expect("first run matches");
        assert!(first.added_use);
        assert_eq!(
            first.rewritten.as_str(),
            "//! Module doc.\n#![no_std]\n\nuse blaze_own::Lists;\n\nfn run() {\n    let _ = Lists::new(a);\n}\n"
        );

        // Already-imported file (both direct and grouped) does not duplicate `use`.
        let with_use = "#![no_std]\n\nuse blaze_own::{Alloc, Lists};\n\nfn run() { Csr::new(a); }\n";
        let second =
            apply_rule_to_file_in("src/lib.rs", with_use, &rule, Some("blaze_own::Lists"), a)
                .expect("second run succeeds")
                .expect("second run matches");
        assert!(!second.added_use);
        assert_eq!(
            second.rewritten.as_str(),
            "#![no_std]\n\nuse blaze_own::{Alloc, Lists};\n\nfn run() { Lists::new(a); }\n"
        );
    }

    #[test]
    fn determinism_zero_match_and_formatters() {
        let a = heap();
        let no_match_src = "fn clean() { let x = 1 + 2; }\n";
        let rule = RuleKind::RenamePath {
            from: "blaze_own::Csr",
            to: "blaze_own::Lists",
        };
        let none = apply_rule_to_file_in("src/clean.rs", no_match_src, &rule, Some("blaze_own::Lists"), a)
            .expect("zero match succeeds");
        assert!(none.is_none());

        let hit_src = "fn hit() { let _ = blaze_own::Csr::new(); }\n";
        let p1 = apply_rule_to_file_in("src/hit.rs", hit_src, &rule, None, a)
            .expect("run 1")
            .expect("match 1");
        let p2 = apply_rule_to_file_in("src/hit.rs", hit_src, &rule, None, a)
            .expect("run 2")
            .expect("match 2");
        assert_eq!(p1, p2);

        let mut plans = Vec::new_in(a);
        plans.push(p1);

        let mut text_out = String::new_in(a);
        format_plan_text_into(plans.as_slice(), false, &mut text_out).expect("text format");
        assert!(text_out.as_str().contains("src/hit.rs:1"));
        assert!(text_out.as_str().contains("  - fn hit() { let _ = blaze_own::Csr::new(); }"));
        assert!(text_out.as_str().contains("  + fn hit() { let _ = blaze_own::Lists::new(); }"));
        assert!(text_out.as_str().contains("dry-run: 1 match across 1 file (pass --apply to write)"));

        let mut json_out = String::new_in(a);
        format_plan_json_into(plans.as_slice(), true, &mut json_out).expect("json format");
        assert!(json_out.as_str().contains("\"mode\":\"apply\""));
        assert!(json_out.as_str().contains("\"files_matched\":1"));
        assert!(json_out.as_str().contains("\"total_matches\":1"));
        assert!(json_out.as_str().contains("\"path\":\"src/hit.rs\""));
    }

    #[test]
    fn public_token_arg_splitter_add_use_and_span_splicer_helpers() {
        let a = heap();

        // 1. `tokenize_significant` + `split_delimited_args` with nested delimiters & trailing comma.
        let call_src = "fn demo() { invoke(alpha, bar(1, 2), [3, 4], { let x = 5; x }, ); }\n";
        let toks = tokenize_significant(call_src, a).expect("tokenize");
        let open_idx = toks
            .as_slice()
            .iter()
            .enumerate()
            .find_map(|(idx, t)| {
                (t.kind == TokenKind::OpenParen && idx > 0 && toks[idx - 1].text(call_src) == "invoke")
                    .then_some(idx)
            })
            .expect("invoke open paren");
        assert!(toks[open_idx].has_matching_close());

        let args = split_delimited_args(toks.as_slice(), open_idx, a).expect("split args");
        assert_eq!(args.len(), 4);
        assert_eq!(args[0].text(call_src), "alpha");
        assert_eq!(args[1].text(call_src), "bar(1, 2)");
        assert_eq!(args[2].text(call_src), "[3, 4]");
        assert_eq!(args[3].text(call_src), "{ let x = 5; x }");

        // Empty arg list returns 0 args; non-delimiter index returns UnbalancedDelimiters.
        let empty_src = "fn empty() {}";
        let empty_toks = tokenize_significant(empty_src, a).expect("tokenize empty");
        let empty_open = empty_toks
            .as_slice()
            .iter()
            .position(|t| t.kind == TokenKind::OpenParen)
            .expect("empty open");
        assert!(split_delimited_args(empty_toks.as_slice(), empty_open, a).expect("empty args").is_empty());
        assert_eq!(
            split_delimited_args(empty_toks.as_slice(), 0, a),
            Err(CodemodError::UnbalancedDelimiters { token_index: 0 })
        );

        // `split_top_level_commas` with `track_angles = true` handles generic parameter lists.
        let gen_src = "fn poly<T: Map<u32, u64>, U>(x: T) {}";
        let gen_toks = tokenize_significant(gen_src, a).expect("tokenize gen");
        let lt_idx = gen_toks.as_slice().iter().position(|t| t.kind == TokenKind::Lt).expect("lt");
        let paren_idx = gen_toks.as_slice().iter().position(|t| t.kind == TokenKind::OpenParen).expect("paren");
        let gen_params = split_top_level_commas(gen_toks.as_slice(), lt_idx + 1, paren_idx - 1, true, a)
            .expect("generic params");
        assert_eq!(gen_params.len(), 2);
        assert_eq!(gen_params[0].text(gen_src), "T: Map<u32, u64>");
        assert_eq!(gen_params[1].text(gen_src), "U");

        // 2. `has_top_level_use` + `add_use_idempotent` + `find_use_insertion_point`.
        let mod_src = "//! Header\n#![no_std]\n\nfn main() {}\n";
        assert!(!has_top_level_use(mod_src, "blaze_own::Vec", a).expect("has_use 1"));
        let ins = find_use_insertion_point(mod_src);
        assert!(ins.offset > 0);
        let (with_use, inserted) = add_use_idempotent(mod_src, "blaze_own::Vec", a).expect("add_use 1");
        assert!(inserted);
        assert_eq!(
            with_use.as_str(),
            "//! Header\n#![no_std]\n\nuse blaze_own::Vec;\n\nfn main() {}\n"
        );
        assert!(has_top_level_use(with_use.as_str(), "blaze_own::Vec", a).expect("has_use 2"));
        let (again, inserted_again) =
            add_use_idempotent(with_use.as_str(), "blaze_own::Vec", a).expect("add_use 2");
        assert!(!inserted_again);
        assert_eq!(again.as_str(), with_use.as_str());

        // 3. `splice_span_edits` + `splice_borrowed_edits` + overlap refusal.
        let edits = [
            (args[0].byte_start, args[0].byte_end, "ctx, alpha"),
            (args[2].byte_start, args[2].byte_end, "[30, 40]"),
        ];
        let spliced = splice_borrowed_edits(call_src, &edits, a).expect("splice borrowed");
        assert_eq!(
            spliced.as_str(),
            "fn demo() { invoke(ctx, alpha, bar(1, 2), [30, 40], { let x = 5; x }, ); }\n"
        );

        let mut owned_edits = Vec::new_in(a);
        owned_edits.push(SpanEdit {
            byte_start: args[1].byte_start,
            byte_end: args[1].byte_end,
            replacement: String::try_from_str_in("baz(9)", a).expect("str"),
        });
        let outcome = splice_span_edits(call_src, owned_edits.as_slice(), a).expect("splice owned");
        assert_eq!(outcome.hunks.len(), 1);
        assert_eq!(outcome.hunks[0].line, 1);
        assert!(outcome.rewritten.as_str().contains("baz(9)"));

        // Overlapping edits are refused loudly.
        let bad = [(0, 5, "a"), (3, 7, "b")];
        assert_eq!(
            splice_borrowed_edits("0123456789", &bad, a),
            Err(CodemodError::InvalidSpanEdit { byte_start: 3, byte_end: 7 })
        );
    }

    #[test]
    fn unordered_spans_preserve_insertion_order_and_original_preview_lines() {
        let a = heap();
        let src = "aβ\r\nz!";
        let edits = [(5, 6, "Z"), (1, 3, "B"), (1, 1, "+"), (7, 7, "?"), (1, 1, "=")];
        let expected = "a+=B\r\nZ!?";
        assert_eq!(splice_borrowed_edits(src, &edits, a).expect("borrowed").as_str(), expected);
        let owned = edits.map(|(byte_start, byte_end, text)| SpanEdit {
            byte_start,
            byte_end,
            replacement: String::try_from_str_in(text, a).expect("replacement"),
        });
        let outcome = splice_span_edits(src, &owned, a).expect("owned");
        assert_eq!(outcome.rewritten.as_str(), expected);
        let mut previews = outcome.hunks.previews().map(|(hunk, old, parts)| (hunk.line, old, parts));
        assert_eq!(previews.next(), Some((1, "aβ", ["a", "+", "β"])));
        assert_eq!(previews.next(), Some((1, "aβ", ["a", "=", "β"])));
        assert_eq!(previews.next(), Some((1, "aβ", ["a", "B", ""])));
        assert_eq!(previews.next(), Some((2, "z!", ["", "Z", "!"])));
        assert_eq!(previews.next(), Some((2, "z!", ["z!", "?", ""])));
        assert_eq!(previews.next(), None);
        for (byte_start, byte_end) in [(2, 3), (1, 2), (5, 4), (7, 8)] {
            let bad = [(byte_start, byte_end, "x")];
            assert_eq!(
                splice_borrowed_edits(src, &bad, a),
                Err(CodemodError::InvalidSpanEdit { byte_start, byte_end })
            );
        }
        assert_eq!(
            splice_borrowed_edits(src, &[(1, 1, "x"), (0, 3, "a")], a),
            Err(CodemodError::InvalidSpanEdit { byte_start: 1, byte_end: 1 })
        );
    }

    #[test]
    fn migration_recognizes_exact_allocator_prefixes() {
        let a = heap();
        with alloc = a {
            for prefix in ["A", "B", "Frame", "Unmanaged"] {
                for (family, args, expected) in [
                    ("Vec", "<'_, u32>", "Vec<u32>"),
                    ("String", "<'_>", "String"),
                    ("Soa", "<'_, Columns>", "Soa<Columns>"),
                ] {
                    let mut src = LinearGuard::new(cap::String::from_str("type Items = "), move |s| s.drop_with(a));
                    src.push_str(prefix);
                    src.push_str(family);
                    src.push_str(args);
                    src.push(';');
                    let plan = apply_migrate_using_alloc_in("items.rs", src.as_str(), a)
                        .expect("rewrite source");
                    if prefix == "B" && family == "Soa" {
                        assert!(plan.is_none());
                    } else {
                        let plan = plan.expect("known allocator prefix");
                        assert_eq!(plan.matches.len(), 1);
                        let rewritten = plan.rewritten.as_str()
                            .strip_prefix("type Items = ")
                            .and_then(|text| text.strip_suffix(';'));
                        assert_eq!(rewritten, Some(expected));
                    }
                }
            }
        }
    }

    #[test]
    fn builtin_migrate_using_alloc_rewrites_types_and_calls_deterministically() {
        let a = heap();
        assert_eq!(BuiltinRule::parse("migrate-using-alloc"), Some(BuiltinRule::MigrateUsingAlloc));
        assert_eq!(BuiltinRule::MigrateUsingAlloc.name(), "migrate-using-alloc");
        assert_eq!(builtin_rule("migrate-using-alloc"), Ok(RuleKind::Builtin(BuiltinRule::MigrateUsingAlloc)));
        assert_eq!(builtin_rule("nonexistent"), Err(CodemodError::UnknownBuiltinRule));

        let src = r#"//! Keep comments untouched: CapVec<'_, u32>, FrameMap<'a, K, V>, ::new_in(alloc)
#[doc = "CapVec<'_, u8> in attr stays verbatim"]
use blaze_own::cap::{CapVec, CapString, CapBox, CapDeque, CapBTreeMap, CapBTreeSet};
use blaze_hash::{HashMap, IndexMap, ByHash, FrameMap, UnmanagedMap};

struct State {
    items: CapVec<'_, ABox<'_, CapString<'_>>>,
    bytes: LargeFrameVec<u8>,
    frame_items: SmallFrameVec<'a, u32>,
    unmanaged_items: LargeUnmanagedVec<'id, u64>,
    label: SmallFrameString<'a>,
    unmanaged_label: LargeUnmanagedString<'id>,
    boxed_b: BBox<u32>,
    frame_box: FrameBox<'a, u32>,
    queue: ADeque<'_, u32>,
    ordered_tree: ABTreeMap<'_, u32, CapString<'_>>,
    ordered_set: ABTreeSet<'_, u32>,
    by_key: HashMap<CapString<'_>, CapVec<'_, u32>, Alloc<'_>>,
    ordered: IndexMap<u32, u64, Alloc<'_>>,
    by_hash: ByHash<[u8; 32], u32, Alloc<'_>>,
    frame_map: FrameMap<'a, u32, u64, SipKey>,
    unmanaged_map: UnmanagedMap<'id, u32, u64>,
}

fn build(alloc: Alloc<'_>) {
    let mut v = CapVec::<'_, u32>::new_in(alloc);
    let mut s = CapString::with_capacity_in(32, alloc);
    let b = ABox::new_in(42u32, alloc);
    v.push_in(1, alloc);
    v.push_in(2, alloc);
    s.push_str_in("CapVec<'_, u8> inside string literal", alloc);
    let mut nested = CapVec::new_in(alloc);
    nested.push_in(CapString::from_str_in("hi", alloc), alloc);
    let _ = (v, s, b, nested);
}
"#;

        let rule = builtin_rule("migrate-using-alloc").expect("builtin rule");
        validate_rule(&rule, None, a).expect("validate builtin rule");

        let plan1 = apply_migrate_using_alloc_in("src/state.rs", src, a)
            .expect("run 1 succeeds")
            .expect("matches found");
        let plan2 = apply_rule_to_file_in("src/state.rs", src, &rule, None, a)
            .expect("run 2 succeeds")
            .expect("matches found");
        assert_eq!(plan1, plan2, "rewrite must be 100% deterministic");

        let out = plan1.rewritten.as_str();
        // Comments, attributes, and string literals are preserved verbatim.
        assert!(out.contains("//! Keep comments untouched: CapVec<'_, u32>, FrameMap<'a, K, V>, ::new_in(alloc)"));
        assert!(out.contains("#[doc = \"CapVec<'_, u8> in attr stays verbatim\"]"));
        assert!(out.contains("\"CapVec<'_, u8> inside string literal\""));

        // Imports rewritten cleanly.
        assert!(out.contains("use blaze_own::cap::{Vec, String, Box, VecDeque, BTreeMap, BTreeSet};"));
        assert!(out.contains("use blaze_hash::{Map, OrderMap, Map, Map, Map};"));

        // Nested and flat container types rewritten cleanly.
        assert!(out.contains("items: Vec<Box<String>>,"));
        assert!(out.contains("bytes: Vec<u8>,"));
        assert!(out.contains("frame_items: SmallVec<u32>,"));
        assert!(out.contains("unmanaged_items: Vec<u64>,"));
        assert!(out.contains("label: SmallString,"));
        assert!(out.contains("unmanaged_label: String,"));
        assert!(out.contains("boxed_b: Box<u32>,"));
        assert!(out.contains("frame_box: Box<u32>,"));
        assert!(out.contains("queue: VecDeque<u32>,"));
        assert!(out.contains("ordered_tree: BTreeMap<u32, String>,"));
        assert!(out.contains("ordered_set: BTreeSet<u32>,"));
        assert!(out.contains("by_key: Map<String, Vec<u32>>,"));
        assert!(out.contains("ordered: OrderMap<u32, u64>,"));
        assert!(out.contains("by_hash: Map<[u8; 32], u32>,"));
        assert!(out.contains("frame_map: Map<u32, u64, SipKey>,"));
        assert!(out.contains("unmanaged_map: Map<u32, u64>,"));

        // Constructors and `*_in` methods stripped cleanly (including nested expressions).
        assert!(out.contains("let mut v = Vec::<u32>::new();"));
        assert!(out.contains("let mut s = String::with_capacity(32);"));
        assert!(out.contains("let b = Box::new(42u32);"));
        assert!(out.contains("v.push(1);"));
        assert!(out.contains("v.push(2);"));
        assert!(out.contains("s.push_str(\"CapVec<'_, u8> inside string literal\");"));
        assert!(out.contains("let mut nested = Vec::new();"));
        assert!(out.contains("nested.push(String::from_str(\"hi\"));"));

        // Idempotence: running `migrate-using-alloc` a second time produces zero edits.
        let again = apply_migrate_using_alloc_in("src/state.rs", out, a).expect("second pass");
        assert!(again.is_none(), "second pass must be a no-op (idempotent)");
    }

    #[test]
    fn builtin_migrate_using_alloc_rewrites_container_aliases_idempotently() {
        let a = heap();
        let src = r#"use blaze_own::cap::{Vec as CapVec, String as CapString, Box as CapBox};
use blaze_hash::cap::Map as CapMap;

struct State<'a, 'id> {
    items: CapVec<u32>,
    label: CapString,
    map: CapMap<u32, u64>,
    set: CapSet<u32>,
    boxed: CapBox<CapVec<u32>>,
    frame_buckets: FrameBuckets<'a, u32, 4>,
    unmanaged_buckets: UnmanagedBuckets<'id, u32, 4>,
    frame_lists: FrameLists<'a, u32>,
    unmanaged_lists: UnmanagedLists<'id, u32>,
    frame_bits: FrameBitCol<'a>,
    unmanaged_bits: UnmanagedBitCol<'id>,
    frame_tags: FrameSmallTagCol<'a, 2>,
    unmanaged_tags: UnmanagedSmallTagCol<'id, 2>,
    frame_sorted_map: FrameSortedMap<'a, u32, u64>,
    frame_sorted_set: FrameSortedSet<'a, u32>,
    sorted_map: SortedMap<u32, u64, Alloc<'a>>,
    sorted_set: SortedSet<u32, Alloc<'a>>,
    indexed_vec: FrameVecIdx<'a, u32, u16>,
    indexed_str: UnmanagedStringIdx<'id, u16>,
    open_row: UnmanagedOpenRow<'a, 'id, u32, Alloc<'a>>,
}
"#;
        let expected = r#"use blaze_own::cap::{Vec, String, Box};
use blaze_hash::cap::Map;

struct State<'a, 'id> {
    items: Vec<u32>,
    label: String,
    map: Map<u32, u64>,
    set: Set<u32>,
    boxed: Box<Vec<u32>>,
    frame_buckets: Buckets<u32, 4>,
    unmanaged_buckets: Buckets<u32, 4>,
    frame_lists: Lists<u32>,
    unmanaged_lists: Lists<u32>,
    frame_bits: BitCol,
    unmanaged_bits: BitCol,
    frame_tags: SmallTagCol<2>,
    unmanaged_tags: SmallTagCol<2>,
    frame_sorted_map: FlatMap<u32, u64>,
    frame_sorted_set: FlatSet<u32>,
    sorted_map: FlatMap<u32, u64>,
    sorted_set: FlatSet<u32>,
    indexed_vec: VecIdx<u32, u16>,
    indexed_str: StringIdx<u16>,
    open_row: OpenRow<'a, u32>,
}
"#;

        let plan = apply_migrate_using_alloc_in("src/state.rs", src, a)
            .expect("first pass succeeds")
            .expect("matches found");
        let out = plan.rewritten.as_str();
        assert_eq!(out, expected);

        let again = apply_migrate_using_alloc_in("src/state.rs", out, a).expect("second pass");
        assert!(again.is_none(), "second pass must be a no-op (idempotent)");
    }
}
