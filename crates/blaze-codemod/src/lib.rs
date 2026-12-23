//! `blaze-codemod`: pure `#![no_std]`, zero-unsafe, sans-IO, syntax-aware Rust codemod engine
//! powered by [`blaze_lex`].
//!
//! Designed for LLM agents and repo-wide mechanical refactors that must NEVER corrupt comments,
//! doc strings, string literals, or partial identifiers:
//!
//! - [`RuleKind::TokenPattern`]: token-stream pattern matching with `$x` / `$ident` (identifier,
//!   simple path, balanced delimiter group, or literal), `$lit` (single literal token), and
//!   `$...args` (zero or more balanced tokens with a required following pattern element), binding
//!   exact original source slices into the replacement template while preserving all surrounding
//!   formatting and comments verbatim.
//! - [`RuleKind::RenamePath`]: token-exact Rust path renamer (`a::b::C` -> `x::y::Z`), immune to
//!   whitespace/comments around `::`, partial identifiers (`my_a::b::C2`), comments, and strings.
//! - [`RuleKind::StringLiteral`]: exact or prefix string literal migration (with optional `$rest`
//!   capture in `replace_expr`), skipping comments and (by default) outer/inner attributes such as
//!   `#[doc = "..."]`, `#[expect(..., reason = "...")]`, and `#[cfg(...)]`. A bare `$rest`
//!   expands to a quoted Rust string literal. Inside a string it contributes string content.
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
use blaze_own::cap::Vec;
use blaze_own::{Alloc, AllocFailure, DropWith, Erased, LinearGuard, String, cap, replace_linear};

fn scratch<'a, T>(alloc: Alloc<'a>) -> LinearGuard<Vec<T>, impl FnOnce(Vec<T>) + 'a> {
    LinearGuard::new(Vec::new(), move |v| v.drop_with(alloc))
}

/// Maximum tokens a single `$...name` variadic capture may span (bounded progress, Rule 18).
const MAX_VARIADIC_TOKENS: usize = 4096;

/// Maximum backtracking steps attempted at a single match start (bounded progress, Rule 18).
const MAX_MATCH_STEPS: usize = 16_384;

/// Maximum segments in a simple Rust path bound by a single metavariable (`$x` / `$ident`).
const MAX_PATH_SEGMENTS: usize = 32;

// Limit speculative allocation. Larger rewrites grow through fallible pushes.
const INITIAL_EDIT_LIMIT: usize = 1024;
const INITIAL_BYTE_LIMIT: usize = 64 * 1024;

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
    entries: Vec<MatchHunk<A>>,
}

impl<A: Allocator> Drop for MatchHunks<A> {
    fn drop(&mut self) {
        // Both buffers are built from the same grant. Release entries before the source.
        let owner = Erased::new(self.source.allocator());
        replace_linear(&mut self.entries, Vec::new()).drop_with(owner.handle());
    }
}

impl<A: Allocator> MatchHunks<A> {
    /// Borrow the matches in source order without copying their replacements.
    pub fn as_slice(&self) -> &[MatchHunk<A>] {
        self.entries.as_slice()
    }

    /// Iterate over each match with its original lines and the three parts of its
    /// rewritten preview (prefix, replacement, suffix), excluding the line ending.
    pub fn previews(&self) -> impl Iterator<Item = (&MatchHunk<A>, &str, [&str; 3])> {
        let src = self.source.as_str();
        self.as_slice().iter().filter_map(move |hunk| {
            let original = src.get(hunk.lines.clone())?;
            let prefix = src.get(hunk.lines.start..hunk.byte_start)?;
            let suffix = src.get(hunk.byte_end..hunk.lines.end)?;
            Some((hunk, original, [prefix, hunk.replacement.as_str(), suffix]))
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
            .field("matches", &self.matches.as_slice())
            .field("rewritten", &self.rewritten.as_str())
            .field("added_use", &self.added_use)
            .finish()
    }
}

impl<A: Allocator> PartialEq for FilePlan<A> {
    fn eq(&self, other: &Self) -> bool {
        self.path.as_str() == other.path.as_str()
            && self.matches.as_slice() == other.matches.as_slice()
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
    /// A pattern or replacement metavariable was invalid or lacked a required binding.
    InvalidMetavar { byte_offset: usize },
    /// A pattern exceeded a matcher bound before completion.
    PatternLimit { token_index: usize },
    /// The built-in migration exceeded its nesting or scan budget.
    MigrationLimit,
    /// A source or rule exceeds the lexer's 32-bit token length domain.
    InputTooLong { bytes: usize },
    /// A lexer token length could not be represented as a byte offset.
    TokenLength { byte_offset: usize, cause: core::num::TryFromIntError },
    /// Two `$...name` variadic metavariables appeared immediately adjacent in a pattern.
    AdjacentVariadicMetavar { byte_offset: usize },
    /// A pattern or replacement contained unbalanced delimiters or an open comment or literal.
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
                write!(f, "invalid pattern or replacement metavariable at byte offset {byte_offset}")
            }
            Self::PatternLimit { token_index } => {
                write!(f, "pattern matching limit reached at token {token_index}")
            }
            Self::MigrationLimit => {
                f.write_str("allocator migration exceeded its nesting or scan limit")
            }
            Self::InputTooLong { bytes } => {
                write!(f, "codemod input of {bytes} bytes exceeds the lexer limit")
            }
            Self::TokenLength { byte_offset, cause } => {
                write!(f, "invalid token length at byte offset {byte_offset}: {cause}")
            }
            Self::AdjacentVariadicMetavar { byte_offset } => write!(
                f,
                "adjacent variadic metavariables at pattern byte offset {byte_offset} are ambiguous"
            ),
            Self::UnbalancedPatternDelimiters => {
                f.write_str("codemod pattern or replacement has unbalanced delimiters, comment or literal")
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
        normalize_use_path(raw_use)?;
    }
    let owner = Erased::new(alloc);
    let alloc = owner.handle();
    match *rule {
        RuleKind::TokenPattern { pattern, replace } => {
            with alloc = alloc { with_token_pattern(pattern, replace, |_| Ok(())) }?;
        }
        RuleKind::RenamePath { from, to } => {
            with alloc = alloc { with_path_pattern(from, to, |_| Ok(())) }?;
        }
        RuleKind::StringLiteral { match_kind, replace_expr, .. } => {
            if matches!(match_kind, StringMatch::Prefix("")) {
                return Err(CodemodError::EmptyPattern);
            }
            let _validated = rule_tokens(replace_expr, true, alloc)?;
        }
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
        Some(raw) => Some(normalize_use_path(raw)?),
        None => None,
    };

    let owner = Erased::new(alloc);
    let grant = owner.handle();
    let mut edits = scratch(grant);
    let output = alloc;
    with alloc = grant {
        match *rule {
            RuleKind::TokenPattern { pattern, replace } => {
                with_token_pattern(pattern, replace, |compiled| {
                    let tokens = tokenize_source(src, grant)?;
                    with alloc = grant {
                        find_token_pattern_edits(src, tokens.as_slice(), compiled, &mut edits, output)
                    }
                })?;
            }
            RuleKind::RenamePath { from, to } => {
                with_path_pattern(from, to, |path_pat| {
                    let tokens = tokenize_source(src, grant)?;
                    let labels = argument_labels(src, tokens.as_slice(), grant)?;
                    with alloc = grant {
                        find_rename_path_edits(
                            src, tokens.as_slice(), labels.as_slice(), path_pat, to.trim(), &mut edits, output,
                        )
                    }
                })?;
            }
            RuleKind::StringLiteral { match_kind, replace_expr, skip_attrs } => {
                if matches!(match_kind, StringMatch::Prefix("")) {
                    return Err(CodemodError::EmptyPattern);
                }
                let _validated = rule_tokens(replace_expr, true, grant)?;
                let tokens = tokenize_source(src, grant)?;
                find_string_literal_edits(
                    src, tokens.as_slice(), match_kind, replace_expr, skip_attrs, &mut edits, output,
                )?;
            }
            RuleKind::Builtin(BuiltinRule::MigrateUsingAlloc) => {
                let tokens = tokenize_source(src, grant)?;
                let labels = argument_labels(src, tokens.as_slice(), grant)?;
                find_migrate_using_alloc_edits_depth(
                    src, tokens.as_slice(), labels.as_slice(), 0, tokens.len(), 0, &mut edits, output,
                )?;
            }
        }
    }

    if edits.is_empty() {
        return Ok(None);
    }

    separate_token_edges(src, edits.as_mut_slice(), alloc)?;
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
        total_matches = total_matches.saturating_add(plan.matches.as_slice().len());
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
        total_matches = total_matches.saturating_add(plan.matches.as_slice().len());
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
            plan.matches.as_slice().len()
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
    /// Whether this is a doc comment or part of an outer or inner attribute.
    pub in_attr: bool,
    /// Whether this token continues the preceding punctuation operator.
    pub joint_with_prev: bool,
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

// Private rewrite metadata indexed alongside the public token slice.
#[derive(Clone, Copy)]
struct LexTok {
    is_argument_label: bool,
}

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
    let owner = Erased::new(alloc);
    let mut hunks = MatchHunks { source: String::new_in(alloc), entries: Vec::new() };
    with alloc = owner.handle() {
        hunks.entries.try_reserve_exact(edits.len().min(INITIAL_EDIT_LIMIT))
    }?;
    let mut newlines = src.match_indices('\n').peekable();
    let mut line_start = 0;
    let mut line = 1u32;
    let mut advance = |pos: usize| {
        while let Some((offset, _)) = newlines.next_if(|&(offset, _)| offset < pos) {
            line_start = offset.saturating_add(1);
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
            if end > byte_end && src.as_bytes().get(end - 1) == Some(&b'\r') {
                end -= 1;
            }
            let replacement = String::try_from_str_in(replacement, alloc)?;
            with alloc = owner.handle() {
                hunks.entries.try_push(MatchHunk {
                    line: first_line,
                    lines: first..end,
                    replacement,
                    byte_start,
                    byte_end,
                })
            }.map_err(|r| r.why)?;
            Ok(())
        },
        alloc,
    )?;
    if !hunks.entries.is_empty() {
        hunks.source = String::try_from_str_in(src, alloc)?;
    }
    Ok(SpliceOutcome { rewritten, hunks })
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

fn checked_span(src: &str, byte_start: usize, byte_end: usize) -> Result<&str, CodemodError> {
    src.get(byte_start..byte_end).ok_or(CodemodError::InvalidSpanEdit { byte_start, byte_end })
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
        let (start, end, _) = view(edits.get(i)?);
        Some((start, end, i))
    };
    let owner = Erased::new(alloc);
    let mut order = scratch(owner.handle());
    if !(0..edits.len()).map(key).is_sorted() {
        with alloc = owner.handle() {
            order.try_reserve_exact(edits.len().min(INITIAL_EDIT_LIMIT))?;
            for i in 0..edits.len() {
                order.try_push(i).map_err(|r| r.why)?;
            }
        }
        order.as_mut_slice().sort_unstable_by_key(|&i| key(i));
    }

    let mut rewritten = String::try_with_capacity_in(range.len().min(INITIAL_BYTE_LIMIT), alloc)?;
    let mut cursor = range.start;
    for i in 0..edits.len() {
        let invalid = CodemodError::InvalidSpanEdit { byte_start: cursor, byte_end: range.end };
        let index = if order.is_empty() { i } else { *order.as_slice().get(i).ok_or(invalid)? };
        let (byte_start, byte_end, replacement) = view(edits.get(index).ok_or(invalid)?);
        if byte_start < cursor || byte_end > range.end || src.get(byte_start..byte_end).is_none() {
            return Err(CodemodError::InvalidSpanEdit { byte_start, byte_end });
        }
        preview(byte_start, byte_end, replacement)?;
        rewritten.try_push_str(checked_span(src, cursor, byte_start)?)?;
        rewritten.try_push_str(replacement)?;
        cursor = byte_end;
    }
    rewritten.try_push_str(checked_span(src, cursor, range.end)?)?;
    Ok(rewritten)
}

/// Splits the interior of a balanced delimiter pair (`(...)`, `[...]`, `{...}`) at
/// `open_delim_idx` into comma-separated [`ArgSpan`]s, respecting nested delimiters and ignoring
/// trailing commas. A named argument includes its label. Generic arguments introduced by
/// `::<` and braced effect rows stay inside the enclosing argument.
/// This token-only splitter treats `|` after an identifier as bitwise OR. Distinguishing
/// `move |a, b|` and `&mut |a, b|` from `mask | a, b | c` and `&abc | x, y | z` requires
/// source text via [`split_delimited_args_in`].
///
/// Fails with [`CodemodError::UnbalancedDelimiters`] if `open_delim_idx` does not point to a
/// balanced opening delimiter in `tokens`.
pub fn split_delimited_args<'a>(
    tokens: &[SignificantToken],
    open_delim_idx: usize,
    alloc: Alloc<'a>,
) -> Result<LinearGuard<Vec<ArgSpan>, impl FnOnce(Vec<ArgSpan>) + 'a>, CodemodError> {
    split_delimited_args_impl(None, tokens, open_delim_idx, alloc)
}

/// Like [`split_delimited_args`], using the source of `tokens` to recognize
/// `move |a, b|` and `&mut |a, b|` closures.
pub fn split_delimited_args_in<'a>(
    src: &str,
    tokens: &[SignificantToken],
    open_delim_idx: usize,
    alloc: Alloc<'a>,
) -> Result<LinearGuard<Vec<ArgSpan>, impl FnOnce(Vec<ArgSpan>) + 'a>, CodemodError> {
    split_delimited_args_impl(Some(src), tokens, open_delim_idx, alloc)
}

fn split_delimited_args_impl<'a>(
    src: Option<&str>,
    tokens: &[SignificantToken],
    open_delim_idx: usize,
    alloc: Alloc<'a>,
) -> Result<LinearGuard<Vec<ArgSpan>, impl FnOnce(Vec<ArgSpan>) + 'a>, CodemodError> {
    let Some(&open_tok) = tokens.get(open_delim_idx) else {
        return Err(CodemodError::UnbalancedDelimiters { token_index: open_delim_idx });
    };
    let close = checked_close(tokens, open_delim_idx, open_tok, tokens.len())?;
    split_commas(tokens, token_offset(open_delim_idx, 1)?, close, false, src, alloc)
}

#[inline]
fn token_offset(index: usize, count: usize) -> Result<usize, CodemodError> {
    index.checked_add(count).ok_or(CodemodError::UnbalancedDelimiters { token_index: index })
}

// Public callers can supply their own tokens, including indices into a different slice.
// A group skip must always move forward and land inside the requested range.
fn checked_close(
    tokens: &[SignificantToken],
    index: usize,
    open: SignificantToken,
    end: usize,
) -> Result<usize, CodemodError> {
    let close = open.matching_close;
    if close <= index || close >= end
        || !tokens.get(close).is_some_and(|tok| close_for_open(open.kind) == Some(tok.kind))
    {
        return Err(CodemodError::UnbalancedDelimiters { token_index: index });
    }
    Ok(close)
}

fn closes_angle(tokens: &[SignificantToken], i: usize) -> bool {
    tokens.get(i).is_some_and(|tok| tok.kind == TokenKind::Gt
        && !(tok.joint_with_prev && i.checked_sub(1).and_then(|p| tokens.get(p))
            .is_some_and(|prev| matches!(prev.kind, TokenKind::Minus | TokenKind::Eq | TokenKind::Or))))
}

fn allows_expression_after(prev: &SignificantToken) -> bool {
    (prev.kind == TokenKind::Dot && prev.joint_with_prev)
        || (prev.in_attr && (prev.kind == TokenKind::CloseBracket || is_doc_comment(prev.kind)))
        || matches!(prev.kind,
        TokenKind::Colon | TokenKind::Eq | TokenKind::Lt | TokenKind::And | TokenKind::Or
        | TokenKind::Bang | TokenKind::Plus | TokenKind::Minus | TokenKind::Star
        | TokenKind::Slash | TokenKind::Percent | TokenKind::Caret
        | TokenKind::OpenParen | TokenKind::OpenBracket | TokenKind::OpenBrace | TokenKind::Semi)
}

fn is_expr_prefix_keyword(word: &str) -> bool {
    matches!(
        word,
        "move" | "async" | "static" | "const" | "return" | "break" | "yield"
            | "match" | "if" | "while" | "in" | "become" | "box"
    )
}

fn allows_expression_before(before: &[SignificantToken], src: Option<&str>) -> bool {
    let Some((prev, prefix)) = before.split_last() else { return true };
    (prev.kind == TokenKind::Ident && src.is_some_and(|s| {
        let word = prev.text(s);
        is_expr_prefix_keyword(word)
            || (word == "mut" && prefix.last().is_some_and(|t| t.kind == TokenKind::And))
    }))
        || (matches!(prev.kind, TokenKind::Lifetime { .. } | TokenKind::RawLifetime)
            && src.is_some_and(|s| {
                prefix.last().is_some_and(|t| t.kind == TokenKind::Ident && t.text(s) == "break")
            }))
        || (prev.kind == TokenKind::Gt && prev.joint_with_prev
            && prefix.last().is_some_and(|t| matches!(t.kind, TokenKind::Eq | TokenKind::Or)))
        || allows_expression_after(prev)
}

// Find a complete parameter list before suppressing any argument separators.
fn closure_end(
    tokens: &[SignificantToken],
    start: usize,
    pipe: usize,
    end: usize,
    src: Option<&str>,
    after_closure: bool,
) -> Option<(usize, bool)> {
    let before = tokens.get(start..pipe)?;
    if (!after_closure && tokens.get(pipe)?.joint_with_prev) || !allows_expression_before(before, src) {
        return None;
    }
    let mut i = pipe.checked_add(1)?;
    while i < end {
        let tok = *tokens.get(i)?;
        if tok.kind == TokenKind::Or {
            let (body, rest) = tokens.get(i.checked_add(1)?..end)?.split_first()?;
            if matches!(body.kind, TokenKind::Comma | TokenKind::Semi) {
                return None;
            }
            let arrow = body.kind == TokenKind::Minus
                && rest.first().is_some_and(|t| t.kind == TokenKind::Gt && t.joint_with_prev);
            return Some((if arrow { i.checked_add(3)? } else { i.checked_add(1)? }, arrow));
        }
        if tok.kind == TokenKind::Semi || is_close_delim(tok.kind) {
            return None;
        }
        if close_for_open(tok.kind).is_some() {
            // Leave malformed groups to the outer scan for diagnostics.
            let Ok(close) = checked_close(tokens, i, tok, end) else { return None };
            i = close;
        }
        i = i.checked_add(1)?;
    }
    None
}

/// Splits `tokens[start_idx..end_idx]` by top-level `,` tokens, skipping nested `()`, `[]`, `{}`
/// groups, closure parameters and optionally `<...>` generics when `track_angles` is `true`.
/// Trailing commas do not emit an empty trailing [`ArgSpan`].
pub fn split_top_level_commas<'a>(
    tokens: &[SignificantToken],
    start_idx: usize,
    end_idx: usize,
    track_angles: bool,
    alloc: Alloc<'a>,
) -> Result<LinearGuard<Vec<ArgSpan>, impl FnOnce(Vec<ArgSpan>) + 'a>, CodemodError> {
    split_commas(tokens, start_idx, end_idx, track_angles, None, alloc)
}

fn split_commas<'a>(
    tokens: &[SignificantToken],
    start_idx: usize,
    end_idx: usize,
    track_angles: bool,
    src: Option<&str>,
    alloc: Alloc<'a>,
) -> Result<LinearGuard<Vec<ArgSpan>, impl FnOnce(Vec<ArgSpan>) + 'a>, CodemodError> {
    let mut args = scratch(alloc);
    if tokens.get(start_idx..end_idx).is_none() {
        return Err(CodemodError::UnbalancedDelimiters { token_index: end_idx });
    }

    let segment = |tok_start: usize, tok_end: usize| {
        let invalid = CodemodError::UnbalancedDelimiters { token_index: tok_start };
        let span = tokens.get(tok_start..tok_end).ok_or(invalid)?;
        Ok::<ArgSpan, CodemodError>(ArgSpan {
            byte_start: span.first().ok_or(invalid)?.start,
            byte_end: span.last().ok_or(invalid)?.end,
            tok_start,
            tok_end,
        })
    };
    let mut seg_start = start_idx;
    let mut i = start_idx;
    let mut angle_depth = 0usize;
    let mut angle_fuel = (start_idx..end_idx).len().saturating_mul(2);
    let mut just_closed_angle = false;
    let mut just_closed_closure = false;
    let mut return_type = false;

    while i < end_idx {
        let after_angle = core::mem::take(&mut just_closed_angle);
        let after_closure = core::mem::take(&mut just_closed_closure);
        let tok = *tokens.get(i).ok_or(CodemodError::UnbalancedDelimiters { token_index: i })?;
        if angle_depth == 0 && tok.kind == TokenKind::OpenBrace {
            return_type = false;
        }
        if close_for_open(tok.kind).is_some() {
            i = token_offset(checked_close(tokens, i, tok, end_idx)?, 1)?;
            continue;
        }
        if is_close_delim(tok.kind) {
            return Err(CodemodError::UnbalancedDelimiters { token_index: i });
        }
        // In an expression, distinguish turbofish and qualified paths from comparisons.
        if track_angles || return_type || angle_depth != 0
            || (tok.kind == TokenKind::Lt && i.checked_sub(2).is_some_and(|p| p >= start_idx && is_double_colon(tokens, p)))
        {
            if tok.kind == TokenKind::Lt {
                angle_depth = angle_depth.saturating_add(1);
                i = token_offset(i, 1)?;
                continue;
            }
            if closes_angle(tokens, i) {
                angle_depth = angle_depth.checked_sub(1)
                    .ok_or(CodemodError::UnbalancedDelimiters { token_index: i })?;
                just_closed_angle = true;
                i = token_offset(i, 1)?;
                continue;
            }
        } else if tok.kind == TokenKind::Lt
            && !tok.joint_with_prev
            && !tokens.get(token_offset(i, 1)?).is_some_and(|next| next.joint_with_prev
                && matches!(next.kind, TokenKind::Eq | TokenKind::Minus))
            && let Some(before) = tokens.get(seg_start..i)
            && (allows_expression_before(before, src)
                || before.last().is_some_and(|prev| matches!(prev.kind, TokenKind::Comma | TokenKind::Gt)))
            && let Some(gt) = find_matching_gt(tokens, i, end_idx, &mut angle_fuel)?
            && let Some(next) = gt.checked_add(1)
            && next.checked_add(1).is_some_and(|last| last < end_idx) && is_double_colon(tokens, next)
        {
            just_closed_angle = true;
            i = next;
            continue;
        }
        if angle_depth == 0 && tok.kind == TokenKind::Or && !after_angle
            && let Some((next, arrow)) = closure_end(tokens, seg_start, i, end_idx, src, after_closure)
        {
            just_closed_closure = !arrow;
            return_type = arrow;
            i = next;
            continue;
        }
        if tok.kind == TokenKind::Comma && angle_depth == 0 {
            return_type = false;
            if i > seg_start {
                with alloc = alloc { args.try_push(segment(seg_start, i)?) }.map_err(|r| r.why)?;
            }
            seg_start = token_offset(i, 1)?;
        }
        i = token_offset(i, 1)?;
    }

    if angle_depth != 0 {
        return Err(CodemodError::UnbalancedDelimiters { token_index: end_idx });
    }
    if end_idx > seg_start {
        with alloc = alloc { args.try_push(segment(seg_start, end_idx)?) }.map_err(|r| r.why)?;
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
            | TokenKind::LineComment { doc_style: None }
            | TokenKind::BlockComment { doc_style: None, .. }
            | TokenKind::Frontmatter { .. }
            | TokenKind::Eof
    )
}

fn is_doc_comment(kind: TokenKind) -> bool {
    matches!(kind, TokenKind::LineComment { doc_style: Some(_) }
        | TokenKind::BlockComment { doc_style: Some(_), .. })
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

// A file's executable header and manifest are outside Rust syntax. Rule fragments,
// on the other hand, must never lose initial punctuation to file-header detection.
fn source_body_offset(src: &str) -> usize {
    if u32::try_from(src.len()).is_err() {
        return src.len();
    }
    let text = src.strip_prefix('\u{feff}').unwrap_or(src);
    let mut offset = src.len().abs_diff(text.len());
    if let Some(rest) = text.strip_prefix("#!") {
        let first = tokenize(rest, FrontmatterAllowed::No, Cpu::BASELINE)
            .find(|tok| !is_trivia(tok.kind));
        if !first.is_some_and(|tok| tok.kind == TokenKind::OpenBracket) {
            let Some((_, body)) = text.split_once('\n') else { return src.len() };
            offset = src.len().abs_diff(body.len());
        }
    }
    let mut pos = offset;
    let Some(body) = src.get(offset..) else { return src.len() };
    for tok in tokenize(body, FrontmatterAllowed::Yes, Cpu::BASELINE) {
        let Ok(len) = usize::try_from(tok.len) else { return src.len() };
        let Some(end) = pos.checked_add(len) else { return src.len() };
        if !src.is_char_boundary(end) {
            return src.len();
        }
        pos = end;
        if matches!(tok.kind, TokenKind::Frontmatter { .. }) {
            return pos;
        }
        if tok.kind != TokenKind::Whitespace {
            break;
        }
    }
    offset
}

fn token_length(len: u32, byte_offset: usize) -> Result<usize, CodemodError> {
    usize::try_from(len).map_err(|cause| CodemodError::TokenLength { byte_offset, cause })
}

fn tokenize_source<'a>(
    src: &str,
    alloc: Alloc<'a>,
) -> Result<LinearGuard<Vec<SignificantToken>, impl FnOnce(Vec<SignificantToken>) + 'a>, CodemodError> {
    tokenize_at(src, source_body_offset(src), alloc)
}

/// Tokenizes a Rust fragment via [`blaze_lex::tokenize`], dropping whitespace, non-doc comments and EOF,
/// pairing balanced `()`/`[]`/`{}` delimiters (`matching_close`), and flagging tokens inside
/// `#[...]` / `#![...]` attributes (`in_attr`).
pub fn tokenize_significant<'a>(
    src: &str,
    alloc: Alloc<'a>,
) -> Result<LinearGuard<Vec<SignificantToken>, impl FnOnce(Vec<SignificantToken>) + 'a>, CodemodError> {
    tokenize_at(src, 0, alloc)
}

fn tokenize_at<'a>(
    src: &str,
    mut offset: usize,
    alloc: Alloc<'a>,
) -> Result<LinearGuard<Vec<SignificantToken>, impl FnOnce(Vec<SignificantToken>) + 'a>, CodemodError> {
    if u32::try_from(src.len()).is_err() {
        return Err(CodemodError::InputTooLong { bytes: src.len() });
    }
    let mut out = scratch::<SignificantToken>(alloc);
    let mut open_stack = scratch(alloc);
    let mut operator_start = offset;

    for tok in tokenize(checked_span(src, offset, src.len())?, FrontmatterAllowed::No, Cpu::BASELINE) {
        let start = offset;
        let too_long = CodemodError::InputTooLong { bytes: src.len() };
        let len = token_length(tok.len, start)?;
        let end = start.checked_add(len).ok_or(too_long)?;
        let text = checked_span(src, start, end)?;
        offset = end;

        if is_trivia(tok.kind) {
            continue;
        }

        let idx = out.len();
        // The lexer emits individual punctuation marks. Glue greedily from
        // the left, so the second '<' in '<<-' cannot also start '<-'.
        let joint_with_prev = len == 1
            && out.as_slice().last().is_some_and(|prev| prev.end == start)
            && match checked_span(src, operator_start, start)? {
                "<<" | ">>" => tok.kind == TokenKind::Eq,
                ".." => matches!(tok.kind, TokenKind::Eq | TokenKind::Dot),
                op => op.len() == 1 && is_joint_punct_pair(op, text),
            };
        if !joint_with_prev {
            operator_start = start;
        }
        with alloc = alloc {
            out.try_push(SignificantToken {
                kind: tok.kind,
                start,
                end,
                matching_close: usize::MAX,
                in_attr: is_doc_comment(tok.kind),
                joint_with_prev,
            })
        }.map_err(|r| r.why)?;

        if let Some(expected_close) = close_for_open(tok.kind) {
            with alloc = alloc { open_stack.try_push((idx, expected_close)) }.map_err(|r| r.why)?;
        } else if is_close_delim(tok.kind) {
            match open_stack.pop() {
                Some((open_idx, expected)) if expected == tok.kind => {
                    out.as_mut_slice().get_mut(open_idx)
                        .ok_or(CodemodError::UnbalancedDelimiters { token_index: open_idx })?
                        .matching_close = idx;
                }
                // No enclosing group can span a mismatched closer, e.g. `(])`.
                Some(_) | None => open_stack.clear(),
            }
        }
    }

    // Mark tokens belonging to outer (`#[...]`) and inner (`#![...]`) attributes.
    let len = out.len();
    let mut i = 0usize;
    while i < len {
        let is_pound = out.as_slice().get(i).is_some_and(|t| t.kind == TokenKind::Pound);
        if is_pound {
            let bracket = match out.as_slice().get(i..) {
                Some([_, open, ..]) if open.kind == TokenKind::OpenBracket => Some(open),
                Some([_, bang, open, ..]) if bang.kind == TokenKind::Bang
                    && open.kind == TokenKind::OpenBracket => Some(open),
                Some(_) | None => None,
            };
            if let Some(open) = bracket {
                let close = open.matching_close;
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
fn tok_str<'s>(src: &'s str, tok: SignificantToken) -> &'s str {
    src.get(tok.start..tok.end).unwrap_or("")
}

#[inline]
fn is_ident_tok(kind: TokenKind) -> bool {
    matches!(kind, TokenKind::Ident | TokenKind::RawIdent)
}

#[inline]
fn is_double_colon(tokens: &[SignificantToken], idx: usize) -> bool {
    let Some([a, b, ..]) = tokens.get(idx..) else {
        return false;
    };
    a.kind == TokenKind::Colon && b.kind == TokenKind::Colon && b.joint_with_prev
}

fn is_call_paren(src: &str, before: &[SignificantToken]) -> bool {
    let Some((&callee, prefix)) = before.split_last() else { return false };
    if is_ident_tok(callee.kind) {
        let prefix = match prefix {
            [.., dollar, name]
                if dollar.kind == TokenKind::Dollar && name.kind == TokenKind::Ident => return false,
            [.., dollar, name, colon]
                if dollar.kind == TokenKind::Dollar
                    && is_ident_tok(name.kind)
                    && colon.kind == TokenKind::Colon => return false,
            [rest @ .., SignificantToken { kind: TokenKind::Dollar, .. }] => rest,
            _ => prefix,
        };
        return !matches!(callee.text(src), "fn" | "if" | "while" | "for" | "match" | "return"
            | "break" | "yield" | "where" | "let" | "as" | "in" | "type" | "impl")
            && !prefix.last().is_some_and(|t| is_decl_keyword(t.text(src)));
    }
    // A generic call uses `f::<T>(...)`. A declaration uses `fn f<T>(...)`.
    if closes_angle(before, prefix.len()) {
        let mut depth = 1usize;
        let mut groups = 0usize;
        for (i, tok) in prefix.iter().enumerate().rev() {
            // Array lengths, function types and const blocks can contain
            // semicolons or comparisons unrelated to the enclosing generics.
            if is_close_delim(tok.kind) {
                let Some(next) = groups.checked_add(1) else { return false };
                groups = next;
            } else if close_for_open(tok.kind).is_some() {
                if groups == 0 || tok.matching_close >= prefix.len() {
                    return false;
                }
                let Some(next) = groups.checked_sub(1) else { return false };
                groups = next;
            } else if groups != 0 {
                continue;
            } else if tok.kind == TokenKind::Semi {
                return false;
            } else if closes_angle(prefix, i) {
                let Some(next) = depth.checked_add(1) else { return false };
                depth = next;
            } else if tok.kind == TokenKind::Lt {
                let Some(next) = depth.checked_sub(1) else { return false };
                depth = next;
                if depth == 0 {
                    return i >= 2 && is_double_colon(prefix, i - 2);
                }
            }
        }
    }
    is_close_delim(callee.kind) || callee.kind == TokenKind::Question
}

// Visit each list's direct tokens once. Nested calls get their own scan, so a
// comma in a record, closure parameter list or turbofish cannot start a label.
fn argument_labels<'a>(
    src: &str,
    tokens: &[SignificantToken],
    alloc: Alloc<'a>,
) -> Result<LinearGuard<Vec<LexTok>, impl FnOnce(Vec<LexTok>) + 'a>, CodemodError> {
    let mut labels = scratch::<LexTok>(alloc);
    with alloc = alloc { labels.try_resize(tokens.len(), LexTok { is_argument_label: false }) }?;
    let mut open = 0usize;
    while let Some(&paren) = tokens.get(open) {
        // Matchers and templates can look like calls before macro expansion.
        if paren.kind == TokenKind::Ident && paren.text(src) == "macro_rules"
            && let Some([_, bang, name, body, ..]) = tokens.get(open..)
            && bang.kind == TokenKind::Bang && name.kind == TokenKind::Ident
            && close_for_open(body.kind).is_some() && body.has_matching_close()
        {
            open = token_offset(body.matching_close, 1)?;
            continue;
        }
        if paren.kind != TokenKind::OpenParen || paren.in_attr || !paren.has_matching_close() {
            open = token_offset(open, 1)?;
            continue;
        }
        let mut confirmed_call = false;
        let mut i = token_offset(open, 1)?;
        let mut start = i;
        let mut angles = 0usize;
        let mut just_closed_angle = false;
        let mut just_closed_closure = false;
        let mut return_type = false;
        while i < paren.matching_close {
            let after_angle = core::mem::take(&mut just_closed_angle);
            let after_closure = core::mem::take(&mut just_closed_closure);
            let Some(&tok) = tokens.get(i) else { break };
            if angles == 0 && tok.kind == TokenKind::OpenBrace {
                return_type = false;
            }
            if tok.has_matching_close() {
                i = token_offset(tok.matching_close, 1)?;
                continue;
            }
            if tok.kind == TokenKind::Lt && (return_type || angles != 0 || i >= 2 && is_double_colon(tokens, i - 2)) {
                angles = token_offset(angles, 1)?;
            } else if angles != 0 && closes_angle(tokens, i) {
                angles = angles.checked_sub(1).ok_or(CodemodError::UnbalancedDelimiters { token_index: i })?;
                just_closed_angle = true;
            } else if angles == 0 && tok.kind == TokenKind::Or && !after_angle
                && let Some((next, arrow)) =
                    closure_end(tokens, start, i, paren.matching_close, Some(src), after_closure)
            {
                just_closed_closure = !arrow;
                return_type = arrow;
                i = next;
                continue;
            }
            if angles == 0 && tok.kind == TokenKind::Comma {
                return_type = false;
                start = token_offset(i, 1)?;
            } else if i == start && is_ident_tok(tok.kind)
                && tokens.get(token_offset(i, 1)?).is_some_and(|next| next.kind == TokenKind::Colon)
                && !is_double_colon(tokens, token_offset(i, 1)?)
            {
                if !confirmed_call {
                    let after = token_offset(paren.matching_close, 1)?;
                    if let Some(next) = tokens.get(after)
                        && ((next.kind == TokenKind::Ident && next.text(src) == "where")
                            || (next.kind == TokenKind::Minus
                                && tokens.get(token_offset(after, 1)?).is_some_and(|t| t.kind == TokenKind::Gt && t.joint_with_prev)))
                    {
                        break;
                    }
                    if !tokens.get(..open).is_some_and(|before| is_call_paren(src, before)) {
                        break;
                    }
                    confirmed_call = true;
                }
                if let Some(label) = labels.as_mut_slice().get_mut(i) {
                    label.is_argument_label = true;
                }
            }
            i = token_offset(i, 1)?;
        }
        open = token_offset(open, 1)?;
    }
    Ok(labels)
}

// ---------------------------------------------------------------------------
// Rule 1: TokenPattern
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum CaptureKind {
    Any,
    IdentOrGroup,
    Literal,
    Variadic,
}

#[derive(Clone, Copy, Debug)]
enum PatElem<'a> {
    Literal {
        kind: TokenKind,
        text: &'a str,
        joint_with_prev: bool,
    },
    Capture {
        slot: usize,
        kind: CaptureKind,
    },
}

enum TemplatePart<'a> {
    Text(&'a str),
    Binding(usize),
}

struct CompiledPattern<'a> {
    elems: &'a [PatElem<'a>],
    template: &'a [TemplatePart<'a>],
}

// The formatter glues adjacent punctuation. Use the same operator table
// for matching and for separating the output at newly created boundaries.
fn is_joint_punct_pair(left: &str, right: &str) -> bool {
    let (Some(&a), Some(&b)) = (left.as_bytes().last(), right.as_bytes().first()) else {
        return false;
    };
    matches!(
        (a, b),
        (b':', b':') | (b'-' | b'=' | b'|', b'>') | (b'<', b'-' | b'<') | (b'>', b'>')
            | (b'&', b'&') | (b'|', b'|') | (b'.', b'.')
            | (b'=' | b'!' | b'<' | b'>' | b'&' | b'|' | b'+' | b'-' | b'*' | b'/' | b'%' | b'^', b'=')
    ) || (b == b'=' && left.ends_with(".."))
}

// Both sides use lexer boundaries so Unicode names agree, and dollars in comments
// and literals never become placeholders. None denotes an escaped dollar.
fn placeholder<'a>(
    text: &'a str,
    tokens: &[SignificantToken],
    i: &mut usize,
) -> Result<Option<(&'a str, CaptureKind)>, CodemodError> {
    let dollar = *tokens.get(*i).ok_or(CodemodError::InvalidMetavar { byte_offset: text.len() })?;
    let invalid = CodemodError::InvalidMetavar { byte_offset: dollar.start };
    *i = i.checked_add(1).ok_or(invalid)?;
    let next = tokens.get(*i).filter(|t| t.start == dollar.end).ok_or(invalid)?;
    if next.kind == TokenKind::Dollar {
        *i = i.checked_add(1).ok_or(invalid)?;
        return Ok(None);
    }
    let variadic = next.kind == TokenKind::Dot;
    if variadic {
        *i = i.checked_add(3).ok_or(invalid)?;
        if !tokens.get(*i).is_some_and(|t| text.get(dollar.end..t.start) == Some("...")) {
            return Err(invalid);
        }
    }
    let ident = tokens.get(*i).filter(|t| t.kind == TokenKind::Ident).ok_or(invalid)?;
    *i = i.checked_add(1).ok_or(invalid)?;
    let name = tok_str(text, *ident);
    let kind = if variadic {
        CaptureKind::Variadic
    } else if name == "lit" {
        CaptureKind::Literal
    } else if name == "ident" {
        CaptureKind::IdentOrGroup
    } else {
        CaptureKind::Any
    };
    Ok(Some((name, kind)))
}

// The significant stream omits ordinary comments. Inspect them before splicing so an
// open comment in the template cannot consume the untouched source suffix.
fn rule_tokens<'a>(
    text: &str,
    replacement: bool,
    alloc: Alloc<'a>,
) -> Result<LinearGuard<Vec<SignificantToken>, impl FnOnce(Vec<SignificantToken>) + 'a>, CodemodError> {
    let tokens = tokenize_significant(text, alloc)?;
    let bad = CodemodError::UnbalancedPatternDelimiters;
    let mut end = 0usize;
    for tok in tokenize(text, FrontmatterAllowed::No, Cpu::BASELINE) {
        end = end.checked_add(token_length(tok.len, end)?).ok_or(bad)?;
        if replacement && end == text.len() && matches!(tok.kind, TokenKind::LineComment { .. }) {
            return Err(bad);
        }
        if matches!(tok.kind, TokenKind::BlockComment { terminated: false, .. }
            | TokenKind::Literal {
                kind: LiteralKind::Char { terminated: false }
                    | LiteralKind::Byte { terminated: false }
                    | LiteralKind::Str { terminated: false }
                    | LiteralKind::ByteStr { terminated: false }
                    | LiteralKind::CStr { terminated: false }
                    | LiteralKind::RawStr { n_hashes: None }
                    | LiteralKind::RawByteStr { n_hashes: None }
                    | LiteralKind::RawCStr { n_hashes: None },
                ..
            })
        {
            return Err(bad);
        }
    }
    let mut depth = 0usize;
    for tok in tokens.as_slice() {
        if close_for_open(tok.kind).is_some() {
            if tok.matching_close == usize::MAX {
                return Err(bad);
            }
            depth = depth.checked_add(1).ok_or(bad)?;
        } else if is_close_delim(tok.kind) {
            depth = depth.checked_sub(1).ok_or(bad)?;
        }
    }
    if depth != 0 {
        return Err(bad);
    }
    Ok(tokens)
}

fn with_token_pattern(
    pattern: &str,
    replace: &str,
    visit: impl FnOnce(CompiledPattern<'_>) -> Result<(), CodemodError>,
) -> Result<(), CodemodError> using alloc: Alloc<'_> {
    let ptoks = rule_tokens(pattern, false, alloc)?;
    if ptoks.is_empty() {
        return Err(CodemodError::EmptyPattern);
    }

    let mut elems = scratch(alloc);
    let mut captures = scratch(alloc);
    let slice = ptoks.as_slice();
    let mut i = 0usize;
    let mut prev_literal = false;

    while let Some(&cur) = slice.get(i) {
        if cur.kind == TokenKind::Dollar {
            if let Some((name, kind)) = placeholder(pattern, slice, &mut i)? {
                if kind == CaptureKind::Variadic {
                    if matches!(elems.as_slice().last(), Some(PatElem::Capture { kind: CaptureKind::Variadic, .. })) {
                        return Err(CodemodError::AdjacentVariadicMetavar { byte_offset: cur.start });
                    }
                    // A shortest-first capture with no stop token can only bind "".
                    if i == slice.len() {
                        return Err(CodemodError::InvalidMetavar { byte_offset: cur.start });
                    }
                }
                captures.try_push((name, elems.len())).map_err(|r| r.why)?;
                elems.try_push(PatElem::Capture { slot: 0, kind }).map_err(|r| r.why)?;
                prev_literal = false;
                continue;
            }
        } else {
            i = token_offset(i, 1)?;
        }
        let joint_with_prev = prev_literal && cur.joint_with_prev;
        elems.try_push(PatElem::Literal {
            kind: cur.kind,
            text: tok_str(pattern, cur),
            joint_with_prev,
        })
        .map_err(|r| r.why)?;
        prev_literal = true;
    }
    // Assign slots in first-occurrence order, resolving repeated names and all
    // template references once. Backtracking can then undo bindings by truncation.
    captures.as_mut_slice().sort_unstable();
    let names = captures.as_slice();
    let invalid = CodemodError::InvalidMetavar { byte_offset: 0 };
    for &(name, index) in names {
        let first = names.partition_point(|&(n, _)| n < name);
        if let PatElem::Capture { slot, .. } = elems.as_mut_slice().get_mut(index).ok_or(invalid)? {
            *slot = names.get(first).ok_or(invalid)?.1;
        }
    }
    let mut slots = 0usize;
    for index in 0..elems.len() {
        if let PatElem::Capture { slot: first, kind } = *elems.as_slice().get(index).ok_or(invalid)? {
            let slot = if first == index {
                let next = slots;
                slots = slots.checked_add(1).ok_or(invalid)?;
                next
            } else {
                let PatElem::Capture { slot, .. } = *elems.as_slice().get(first).ok_or(invalid)? else {
                    return Err(CodemodError::InvalidMetavar { byte_offset: 0 });
                };
                slot
            };
            *elems.as_mut_slice().get_mut(index).ok_or(invalid)? = PatElem::Capture { slot, kind };
        }
    }

    let rtoks = rule_tokens(replace, true, alloc)?;
    let mut template = scratch(alloc);
    let mut pos = 0usize;
    let mut j = 0usize;
    while let Some(&cur) = rtoks.as_slice().get(j) {
        if cur.kind != TokenKind::Dollar {
            j = token_offset(j, 1)?;
            continue;
        }
        if pos < cur.start {
            template.try_push(TemplatePart::Text(checked_span(replace, pos, cur.start)?)).map_err(|r| r.why)?;
        }
        let part = if let Some((name, _)) = placeholder(replace, rtoks.as_slice(), &mut j)? {
            let invalid = CodemodError::InvalidMetavar { byte_offset: cur.start };
            let Ok(k) = names.binary_search_by(|&(n, _)| n.cmp(name)) else {
                return Err(invalid);
            };
            let PatElem::Capture { slot, .. } = *elems.as_slice().get(names.get(k).ok_or(invalid)?.1).ok_or(invalid)? else {
                return Err(invalid);
            };
            TemplatePart::Binding(slot)
        } else {
            TemplatePart::Text("$")
        };
        template.try_push(part).map_err(|r| r.why)?;
        pos = rtoks.as_slice().get(..j).and_then(|consumed| consumed.last())
            .ok_or(CodemodError::InvalidMetavar { byte_offset: cur.start })?.end;
    }
    if pos < replace.len() {
        template.try_push(TemplatePart::Text(checked_span(replace, pos, replace.len())?)).map_err(|r| r.why)?;
    }
    // Release parser scratch before tokenizing the file. The visitor only
    // borrows the two remaining buffers, including on error or unwind.
    drop((ptoks, rtoks, captures));
    visit(CompiledPattern { elems: elems.as_slice(), template: template.as_slice() })
}

// Only alternatives consume stack space. A retry restores the exact binding
// prefix that was live before the capture. The stack never uses native recursion.
#[derive(Clone, Copy)]
struct Choice {
    pat: usize,
    start: usize,
    end: usize,
    units: usize,
    bound: usize,
}

#[derive(Clone, Copy)]
struct Binding {
    start: usize,
    end: usize,
    used: bool,
}

fn needs_separator(left: &str, right: &str) -> bool {
    let (Some(a), Some(b)) = (left.chars().next_back(), right.chars().next()) else {
        return false;
    };
    let word = |ch: char| ch == '_' || ch.is_alphanumeric()
        || (!ch.is_ascii() && !ch.is_whitespace() && ch != '\u{feff}');
    // A number may end in underscores or hex digits. A trailing decimal
    // point also depends on lookahead: '1.' ceases to be a float in '1.as'.
    let ends_in_number = |s: &str| s.rsplit(|c: char| !word(c)).next()
        .is_some_and(|tail| tail.as_bytes().first().is_some_and(u8::is_ascii_digit));
    // Identifiers, literal prefixes and suffixes also fuse across a splice.
    is_joint_punct_pair(left, right)
        || (word(a) && (word(b) || matches!(b, '"' | '\'' | '#')))
        || (matches!(a, '"' | '\'') && word(b))
        || (a == '/' && matches!(b, '/' | '*'))
        || (b == '.' && !right.starts_with("..")
            && right.strip_prefix('.').is_some_and(|tail| !tail.starts_with(|c: char| word(c) && !c.is_ascii_digit()))
            && ends_in_number(left))
        || (a == '.' && word(b) && left.strip_suffix('.').is_some_and(ends_in_number))
        || (a == '#' && (matches!(b, '"' | '#')
            || (word(b) && (left.ends_with("r#") || left.ends_with("\"#") || left.ends_with("##")))))
}

// Check boundaries in the actual output order. Adjacent edits share a boundary
// and a run of deletions can expose a slash from arbitrarily far to the left.
fn separate_token_edges<A: Allocator + Copy>(
    src: &str,
    edits: &mut [Edit<A>],
    alloc: A,
) -> Result<(), CodemodError> {
    let mut edits = edits.iter_mut().peekable();
    let mut left = "";
    let mut cursor = 0usize;
    while let Some(edit) = edits.next() {
        let invalid = CodemodError::InvalidSpanEdit {
            byte_start: edit.byte_start,
            byte_end: edit.byte_end,
        };
        let gap = src.get(cursor..edit.byte_start).ok_or(invalid)?;
        if !gap.is_empty() {
            left = gap;
        }
        if needs_separator(left, edit.replacement.as_str()) {
            let mut separated = String::try_from_str_in(" ", alloc)?;
            separated.try_push_str(edit.replacement.as_str())?;
            edit.replacement = separated;
        }
        cursor = edit.byte_end;
        if !edits.peek().is_some_and(|next| next.byte_start == cursor) {
            let right = src.get(cursor..).ok_or(invalid)?;
            let last = if edit.replacement.as_str().is_empty() { left } else { edit.replacement.as_str() };
            if needs_separator(last, right) {
                edit.replacement.try_push(' ')?;
            }
        }
        if !edit.replacement.as_str().is_empty() {
            left = edit.replacement.as_str();
        }
    }
    Ok(())
}

// Once the match is committed, walk trivia gaps and used bindings in source
// order. Attach edge comments to their capture, even if empty. Keep comments
// between fixed tokens or in discarded captures just before the replacement.
// Include the whole gap so a line comment retains its terminating newline.
fn preserve_comments<A: Allocator>(
    src: &str,
    matched: &[SignificantToken],
    bindings: &mut [Binding],
    replacement: &mut String<A>,
) -> Result<(), CodemodError> {
    let mut used = bindings.iter_mut().filter(|b| b.used);
    let mut current = used.next();
    for pair in matched.windows(2) {
        let [first, second] = pair else { return Err(CodemodError::UnbalancedPatternDelimiters) };
        let start = first.end;
        let end = second.start;
        let gap = checked_span(src, start, end)?;
        if !gap.contains('/') {
            continue;
        }
        while current.as_ref().is_some_and(|b| b.end < start) {
            current = used.next();
        }
        if let Some(binding) = current.as_mut() {
            if binding.start <= end {
                binding.start = binding.start.min(start);
                binding.end = binding.end.max(end);
                continue;
            }
        }
        replacement.try_push_str(gap)?;
    }
    Ok(())
}

fn find_token_pattern_edits<A: Allocator + Copy>(
    src: &str,
    tokens: &[SignificantToken],
    compiled: CompiledPattern<'_>,
    edits: &mut Vec<Edit<A>>,
    output: A,
) -> Result<(), CodemodError> using alloc: Alloc<'_> {
    let pat = compiled.elems;
    let mut bindings = scratch(alloc);
    let mut choices = scratch(alloc);
    // Also bound cumulative work across starts. In particular, a leading
    // variadic cannot rescan every suffix of a long nonmatching file.
    let mut fuel = src.len().saturating_mul(64).saturating_add(MAX_MATCH_STEPS);
    let mut doc_cursor = 0usize;
    let mut i = 0usize;
    while let Some(&first) = tokens.get(i) {
        if matches!(pat.first(), Some(&PatElem::Literal { kind, text, .. })
            if first.kind != kind || tok_str(src, first) != text) {
            i = token_offset(i, 1)?;
            continue;
        }
        bindings.clear();
        choices.clear();
        let Some(end_tok) = match_pattern_at(
            src, tokens, pat, i, &mut bindings, &mut choices, &mut fuel,
        )? else {
            i = token_offset(i, 1)?;
            continue;
        };
        // A balanced capture can jump over nested doc attributes. Moving even
        // a retained doc comment can change which item it documents.
        // Rejected outer matches can contain independent matches. Scan
        // monotonically so nested attempts never rescan a whole subtree.
        doc_cursor = doc_cursor.max(i);
        let invalid = CodemodError::UnbalancedDelimiters { token_index: i };
        let matched = tokens.get(i..end_tok).ok_or(invalid)?;
        while doc_cursor < end_tok && !is_doc_comment(tokens.get(doc_cursor).ok_or(invalid)?.kind) {
            doc_cursor += 1;
        }
        if doc_cursor < end_tok {
            i = token_offset(i, 1)?;
            continue;
        }
        let byte_start = first.start;
        let byte_end = matched.last().ok_or(invalid)?.end;
        for part in compiled.template {
            // Repeating an empty capture still consumes work despite producing no bytes.
            fuel = fuel.checked_sub(1).ok_or(CodemodError::PatternLimit { token_index: i })?;
            if let TemplatePart::Binding(slot) = *part {
                bindings.as_mut_slice().get_mut(slot).ok_or(CodemodError::InvalidMetavar { byte_offset: byte_start })?.used = true;
            }
        }
        let mut replacement = String::new_in(output);
        preserve_comments(src, matched, bindings.as_mut_slice(), &mut replacement)?;
        for part in compiled.template {
            let text = match *part {
                TemplatePart::Text(text) => text,
                TemplatePart::Binding(slot) => {
                    let binding = bindings.as_slice().get(slot)
                        .ok_or(CodemodError::InvalidMetavar { byte_offset: byte_start })?;
                    checked_span(src, binding.start, binding.end)?
                }
            };
            // A division next to a substituted dereference or another slash
            // must not start a block or line comment.
            if needs_separator(replacement.as_str(), text) {
                replacement.try_push(' ')?;
            }
            replacement.try_push_str(text)?;
        }
        if src.get(byte_start..byte_end) != Some(replacement.as_str()) {
            edits.try_push(Edit { byte_start, byte_end, replacement }).map_err(|r| r.why)?;
        }
        i = end_tok;
    }
    Ok(())
}

fn match_pattern_at(
    src: &str,
    tokens: &[SignificantToken],
    pat: &[PatElem<'_>],
    start: usize,
    bindings: &mut Vec<Binding>,
    choices: &mut Vec<Choice>,
    fuel: &mut usize,
) -> Result<Option<usize>, CodemodError> using alloc: Alloc<'_> {
    let limit = CodemodError::PatternLimit { token_index: start };
    let mut p = 0usize;
    let mut t = start;
    let mut retry = None;
    let mut steps = MAX_MATCH_STEPS;
    while let Some(&elem) = pat.get(p) {
        steps = steps.checked_sub(1).ok_or(limit)?;
        *fuel = fuel.checked_sub(1).ok_or(limit)?;
        match elem {
            PatElem::Literal { kind, text, joint_with_prev } => {
                if let Some(tok) = tokens.get(t).filter(|tok| tok.kind == kind) {
                    if tok.end.checked_sub(tok.start) == Some(text.len()) {
                        *fuel = fuel.checked_sub(text.len()).ok_or(limit)?;
                        // Match whole operators. A bare `=` cannot rewrite half
                        // of `==`, `!=` or `=>`, including at a capture boundary.
                        let joint_with_next = matches!(pat.get(token_offset(p, 1)?),
                            Some(PatElem::Literal { joint_with_prev: true, .. }));
                        if tok_str(src, *tok) == text
                            && joint_with_prev == tok.joint_with_prev
                            && joint_with_next == tokens.get(token_offset(t, 1)?).is_some_and(|next| next.joint_with_prev)
                        {
                            p = token_offset(p, 1)?;
                            t = token_offset(t, 1)?;
                            continue;
                        }
                    }
                }
            }
            PatElem::Capture { slot, kind } => {
                let candidate = Choice { pat: p, start: t, end: t, units: 0, bound: bindings.len() };
                if let Some(end) = capture_end(tokens, kind, retry.take().unwrap_or(candidate), choices)? {
                    let lo = tokens.get(t).map_or(src.len(), |tok| tok.start);
                    let hi = if end == t {
                        lo
                    } else {
                        tokens.get(end.checked_sub(1).ok_or(limit)?).ok_or(limit)?.end
                    };
                    let matched = if let Some(existing) = bindings.as_slice().get(slot) {
                        let previous = checked_span(src, existing.start, existing.end)?;
                        let current = checked_span(src, lo, hi)?;
                        if previous.len() == current.len() {
                            *fuel = fuel.checked_sub(current.len()).ok_or(limit)?;
                            previous == current
                        } else {
                            false
                        }
                    } else {
                        bindings.try_push(Binding { start: lo, end: hi, used: false }).map_err(|r| r.why)?;
                        true
                    };
                    if matched {
                        p = token_offset(p, 1)?;
                        t = end;
                        continue;
                    }
                }
            }
        }
        let Some(choice) = choices.pop() else {
            return Ok(None);
        };
        bindings.truncate(choice.bound);
        p = choice.pat;
        t = choice.start;
        retry = Some(choice);
    }
    Ok(Some(t))
}

fn capture_end(
    tokens: &[SignificantToken],
    kind: CaptureKind,
    choice: Choice,
    choices: &mut Vec<Choice>,
) -> Result<Option<usize>, CodemodError> using alloc: Alloc<'_> {
    let Choice { start, mut end, mut units, .. } = choice;
    let limit = CodemodError::PatternLimit { token_index: start };
    if kind == CaptureKind::Variadic {
        if units > MAX_VARIADIC_TOKENS {
            return Err(limit);
        }
        // Try empty first. The next alternative consumes exactly one balanced unit.
        if let Some(tok) = tokens.get(end).filter(|t| !is_close_delim(t.kind)) {
            let next = if close_for_open(tok.kind).is_some() {
                tok.matching_close.checked_add(1)
            } else {
                end.checked_add(1)
            };
            if let Some(next) = next {
                choices.try_push(Choice { end: next, units: units.checked_add(1).ok_or(limit)?, ..choice }).map_err(|r| r.why)?;
            }
        }
        return Ok(Some(end));
    }
    if units == 0 {
        let Some(tok) = tokens.get(start) else {
            return Ok(None);
        };
        if matches!(tok.kind, TokenKind::Literal { .. }) {
            return Ok((kind != CaptureKind::IdentOrGroup).then_some(start.checked_add(1).ok_or(limit)?));
        }
        if kind == CaptureKind::Literal {
            return Ok(None);
        }
        if close_for_open(tok.kind).is_some() {
            return Ok(tok.matching_close.checked_add(1));
        }
        if is_double_colon(tokens, end) {
            end = end.checked_add(2).ok_or(limit)?;
        }
        if !tokens.get(end).is_some_and(|t| is_ident_tok(t.kind)) {
            return Ok(None);
        }
        end = end.checked_add(1).ok_or(limit)?;
        units = 1;
        while is_double_colon(tokens, end) && tokens.get(end.checked_add(2).ok_or(limit)?).is_some_and(|t| is_ident_tok(t.kind)) {
            if units == MAX_PATH_SEGMENTS {
                return Err(limit);
            }
            end = end.checked_add(3).ok_or(limit)?;
            units = units.checked_add(1).ok_or(limit)?;
        }
    }
    if units > 1 {
        choices.try_push(Choice { end: end.checked_sub(3).ok_or(limit)?, units: units.checked_sub(1).ok_or(limit)?, ..choice }).map_err(|r| r.why)?;
    }
    Ok(Some(end))
}

// ---------------------------------------------------------------------------
// Rule 2: RenamePath
// ---------------------------------------------------------------------------

struct PathPattern<'a> {
    leading_colons: bool,
    segments: &'a [&'a str],
    replacement: &'a [SignificantToken],
}

fn with_path_pattern(
    from: &str,
    to: &str,
    visit: impl FnOnce(PathPattern<'_>) -> Result<(), CodemodError>,
) -> Result<(), CodemodError> using alloc: Alloc<'_> {
    if to.trim().is_empty() {
        return Err(CodemodError::EmptyReplacementPath);
    }
    let replacement = tokenize_significant(to.trim(), alloc)?;
    path_start(replacement.as_slice())?;
    // Replacement spelling comes from these tokens. Never drop comments or
    // let an unterminated comment swallow the source following the path.
    if to.contains('/') {
        return Err(CodemodError::InvalidPath);
    }
    let toks = tokenize_significant(from, alloc)?;
    let slice = toks.as_slice();
    let start = path_start(slice)?;
    let mut segments = scratch(alloc);
    for &seg in slice.iter().skip(start).step_by(3) {
        segments.try_push(tok_str(from, seg)).map_err(|r| r.why)?;
    }
    drop(toks);
    visit(PathPattern {
        leading_colons: start != 0,
        segments: segments.as_slice(),
        replacement: replacement.as_slice(),
    })
}

fn path_start(slice: &[SignificantToken]) -> Result<usize, CodemodError> {
    let start = if is_double_colon(slice, 0) { 2 } else { 0 };
    let mut pos = start;
    loop {
        let Some(&seg) = slice.get(pos) else {
            return Err(CodemodError::InvalidPath);
        };
        if !is_ident_tok(seg.kind) {
            return Err(CodemodError::InvalidPath);
        }
        pos = token_offset(pos, 1)?;
        if pos == slice.len() {
            break;
        }
        if !is_double_colon(slice, pos) {
            return Err(CodemodError::InvalidPath);
        }
        pos = token_offset(pos, 2)?;
    }

    Ok(start)
}

fn find_rename_path_edits<A: Allocator + Copy>(
    src: &str,
    tokens: &[SignificantToken],
    labels: &[LexTok],
    pat: PathPattern<'_>,
    to: &str,
    edits: &mut Vec<Edit<A>>,
    output: A,
) -> Result<(), CodemodError> using alloc: Alloc<'_> {
    let segs = pat.segments;
    let Some(&first_seg) = segs.first() else {
        return Ok(());
    };

    let mut i = 0usize;
    while let Some(&current) = tokens.get(i) {
        // Match a path prefix, never the tail of another path or a field.
        // A range's second dot, unlike a field dot, can precede a path.
        let prev = i.checked_sub(1).and_then(|p| tokens.get(p)).copied();
        let before = i.checked_sub(2).and_then(|p| tokens.get(p));
        let field = prev.is_some_and(|p| p.kind == TokenKind::Dot
            && !before.is_some_and(|b| b.kind == TokenKind::Dot && b.end == p.start));
        // In a macro matcher, `$name:ty` names a fragment kind, not a path.
        let fragment = prev.is_some_and(|p| p.kind == TokenKind::Colon)
            && before.is_some_and(|p| is_ident_tok(p.kind))
            && i.checked_sub(3).and_then(|p| tokens.get(p)).is_some_and(|p| p.kind == TokenKind::Dollar)
            && !is_double_colon(tokens, token_offset(i, 1)?)
            && matches!(tok_str(src, current),
                "block" | "expr" | "expr_2021" | "ident" | "item" | "lifetime" | "literal"
                | "meta" | "pat" | "pat_param" | "path" | "stmt" | "tt" | "ty" | "vis");
        if field || fragment || labels.get(i).is_some_and(|t| t.is_argument_label) || (i >= 2 && is_double_colon(tokens, i - 2))
            || prev.is_some_and(|p| p.kind == TokenKind::Dollar)
        {
            i = token_offset(i, 1)?;
            continue;
        }

        let mut pos = i;
        if pat.leading_colons {
            // A separator after a path segment or generic argument list
            // is not an absolute root. Keywords can introduce a fresh path.
            let separator = prev.is_some_and(|p| {
                i.checked_sub(1).is_some_and(|k| closes_angle(tokens, k))
                    || is_ident_tok(p.kind) && !matches!(tok_str(src, p),
                        "use" | "as" | "return" | "break" | "yield" | "if" | "while"
                        | "match" | "in" | "for" | "impl" | "dyn" | "let" | "type")
            });
            if separator || !is_double_colon(tokens, pos) {
                i = token_offset(i, 1)?;
                continue;
            }
            pos = token_offset(pos, 2)?;
        }

        let Some(&first_tok) = tokens.get(pos) else {
            break;
        };
        if !is_ident_tok(first_tok.kind) || tok_str(src, first_tok) != first_seg {
            i = token_offset(i, 1)?;
            continue;
        }
        pos = token_offset(pos, 1)?;

        let mut matched = true;
        for &seg in segs.get(1..).unwrap_or(&[]) {
            if !is_double_colon(tokens, pos) {
                matched = false;
                break;
            }
            pos = token_offset(pos, 2)?;
            match tokens.get(pos) {
                Some(&t) if is_ident_tok(t.kind) && tok_str(src, t) == seg => {
                    pos = token_offset(pos, 1)?;
                }
                Some(_) | None => {
                    matched = false;
                    break;
                }
            }
        }

        if matched {
            let matched_tokens = tokens.get(i..pos).ok_or(CodemodError::InvalidPath)?;
            let byte_start = current.start;
            let byte_end = matched_tokens.last().ok_or(CodemodError::InvalidPath)?.end;
            // Preserve every source gap (including line comments and their
            // newlines). Align segments independently of the leading root.
            let target = pat.replacement;
            let mut replacement = String::new_in(output);
            let absolute = is_double_colon(target, 0);
            // Keep `use::old` and `v:old` token boundaries when the root changes.
            if prev.is_some_and(|p| p.end == byte_start
                && ((pat.leading_colons && !absolute && is_ident_tok(p.kind))
                    || (!pat.leading_colons && absolute && p.kind == TokenKind::Colon))) {
                replacement.try_push(' ')?;
            }
            if absolute {
                replacement.try_push_str("::")?;
            }
            let target_start = if absolute { 2 } else { 0 };
            let mut dest = target.iter().skip(target_start).step_by(3).peekable();
            let source_start = if pat.leading_colons { 2 } else { 0 };
            let mut cursor = byte_start;
            for (index, &token) in matched_tokens.iter().enumerate() {
                replacement.try_push_str(checked_span(src, cursor, token.start)?)?;
                if is_ident_tok(token.kind) {
                    if let Some(&next) = dest.next() {
                        replacement.try_push_str(tok_str(to, next))?;
                    }
                } else if index >= source_start && dest.peek().is_some() {
                    replacement.try_push(':')?;
                }
                cursor = token.end;
            }
            for &extra in dest {
                replacement.try_push_str("::")?;
                replacement.try_push_str(tok_str(to, extra))?;
            }
            if src.get(byte_start..byte_end) != Some(replacement.as_str()) {
                edits
                    .try_push(Edit { byte_start, byte_end, replacement })
                    .map_err(|r| r.why)?;
            }
            i = pos;
        } else {
            i = token_offset(i, 1)?;
        }
    }

    Ok(())
}

// ---------------------------------------------------------------------------
// Rule 3: StringLiteral
// ---------------------------------------------------------------------------

fn find_string_literal_edits<A: Allocator + Copy>(
    src: &str,
    tokens: &[SignificantToken],
    match_kind: StringMatch<'_>,
    replace_expr: &str,
    skip_attrs: bool,
    edits: &mut Vec<Edit<A>>,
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
        if usize::try_from(suffix_start) != Ok(raw.len()) {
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
            let Some(inner) = raw.len().checked_sub(suffix_len).and_then(|end| raw.get(prefix_len..end)) else {
                return Ok(false);
            };
            let mut chars = inner.chars();
            while let Some(ch) = chars.next() {
                if ch == '\r' {
                    if chars.next() != Some('\n') {
                        return Ok(false);
                    }
                    out.try_push('\n')?;
                } else {
                    out.try_push(ch)?;
                }
            }
            Ok(true)
        }
        LiteralKind::Str { terminated: true } => {
            let Some(inner) = raw.strip_prefix('"').and_then(|s| s.strip_suffix('"')) else {
                return Ok(false);
            };
            let mut chars = inner.chars();
            while let Some(ch) = chars.next() {
                if ch == '\r' {
                    if chars.next() != Some('\n') {
                        return Ok(false);
                    }
                    out.try_push('\n')?;
                    continue;
                }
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
                        if esc == '\r' && chars.next() != Some('\n') {
                            return Ok(false);
                        }
                        // Line continuation: skip following whitespace.
                        while let Some(next) = chars.clone().next() {
                            if next == '\r' {
                                chars.next();
                                if chars.next() != Some('\n') {
                                    return Ok(false);
                                }
                            } else if matches!(next, ' ' | '\t' | '\n') {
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
                                if digits == 0 {
                                    return Ok(false);
                                }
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
    // Lex the template so quotes in comments, chars and byte strings cannot
    // affect interpolation. A standalone capture is itself a string literal.
    if u32::try_from(template.len()).is_err() {
        return Err(CodemodError::InputTooLong { bytes: template.len() });
    }
    let mut out = String::try_with_capacity_in(template.len().min(INITIAL_BYTE_LIMIT), alloc)?;
    let mut tokens = tokenize(template, FrontmatterAllowed::No, Cpu::BASELINE).peekable();
    let mut offset = 0usize;
    while let Some(token) = tokens.next() {
        let bad = CodemodError::InvalidMetavar { byte_offset: offset };
        let end = offset.checked_add(token_length(token.len, offset)?).ok_or(bad)?;
        let text = template.get(offset..end).ok_or(bad)?;
        offset = end;
        if token.kind == TokenKind::Dollar {
            if tokens.peek().is_some_and(|t| t.kind == TokenKind::Dollar) {
                tokens.next();
                offset = offset.checked_add(1).ok_or(bad)?;
                out.try_push('$')?;
                continue;
            }
            if tokens.peek().is_some_and(|t| t.kind == TokenKind::Ident && t.len == 4)
                && template.get(offset..).ok_or(bad)?.starts_with("rest")
            {
                tokens.next();
                offset = offset.checked_add(4).ok_or(bad)?;
                if needs_separator(out.as_str(), "\"") {
                    out.try_push(' ')?;
                }
                out.try_push('"')?;
                push_rust_escaped_str(&mut out, rest)?;
                out.try_push('"')?;
                continue;
            }
        }
        if let TokenKind::Literal { kind, suffix_start } = token.kind {
            if usize::try_from(suffix_start) == Ok(text.len()) && text.contains('$') {
                if let LiteralKind::RawStr { n_hashes: Some(n) } = kind {
                    let tail = usize::from(n).checked_add(1).ok_or(bad)?;
                    let inner = text.get(tail.checked_add(1).ok_or(bad)?..text.len().checked_sub(tail).ok_or(bad)?).ok_or(bad)?;
                    // Emit cooked syntax so even a suffix containing the raw
                    // terminator cannot close the replacement prematurely.
                    out.try_push('"')?;
                    interpolate_string(&mut out, inner, rest, true)?;
                    out.try_push('"')?;
                    continue;
                }
                if matches!(kind, LiteralKind::Str { terminated: true }) {
                    interpolate_string(&mut out, text, rest, false)?;
                    continue;
                }
            }
        }
        out.try_push_str(text)?;
    }
    Ok(out)
}

fn interpolate_string<A: Allocator>(
    out: &mut String<A>,
    mut text: &str,
    rest: &str,
    raw: bool,
) -> Result<(), CodemodError> {
    while let Some(ch) = text.chars().next() {
        if let Some(tail) = text.strip_prefix("$$") {
            out.try_push('$')?;
            text = tail;
            continue;
        }
        if let Some(tail) = text.strip_prefix("$rest") {
            // Reuse the lexer's identifier boundary, including Unicode
            // continuations, without treating all non-ASCII punctuation as text.
            if tokenize(checked_span(text, 1, text.len())?, FrontmatterAllowed::No, Cpu::BASELINE)
                .next().is_some_and(|token| token.len == 4)
            {
                push_rust_escaped_str(out, rest)?;
                text = tail;
                continue;
            }
        }
        // Resolve continuations before substitution. Otherwise the lexer
        // would discard leading spaces from the inserted value as indentation.
        if !raw && ch == '\\' {
            if let Some(tail) = text.strip_prefix("\\\n").or_else(|| text.strip_prefix("\\\r\n")) {
                text = tail.trim_start_matches(|c| matches!(c, ' ' | '\t' | '\n' | '\r'));
                continue;
            }
        }
        if raw {
            if let Some(tail) = text.strip_prefix("\r\n") {
                out.try_push_str("\\n")?;
                text = tail;
                continue;
            }
            push_rust_escaped_str(out, checked_span(text, 0, ch.len_utf8())?)?;
        } else {
            out.try_push(ch)?;
        }
        text = checked_span(text, ch.len_utf8(), text.len())?;
        if !raw && ch == '\\' {
            // Preserve escaped pairs. In particular, a lone backslash must
            // never bind to the first byte of an interpolated value.
            if let Some(escaped) = text.chars().next() {
                out.try_push(escaped)?;
                text = checked_span(text, escaped.len_utf8(), text.len())?;
            }
        }
    }
    Ok(())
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
    if u32::try_from(cleaned.len()).is_err() {
        return Err(CodemodError::InvalidUsePath);
    }
    // Validate the import grammar before splicing it verbatim. Depth is
    // sufficient because every group finishes one branch of its parent.
    #[derive(Clone, Copy, PartialEq, Eq)]
    enum Position {
        Start,
        AfterSeparator,
        Path,
        Alias,
        Complete,
    }
    let mut position = Position::Start;
    let mut depth = 0usize;
    let mut offset = 0usize;
    let mut tokens = tokenize(cleaned, FrontmatterAllowed::No, Cpu::BASELINE);
    while let Some(token) = tokens.next() {
        let start = offset;
        let len = token_length(token.len, start)?;
        offset = offset.checked_add(len).ok_or(CodemodError::InvalidUsePath)?;
        let kind = token.kind;
        if matches!(kind, TokenKind::Whitespace
            | TokenKind::BlockComment { doc_style: None, terminated: true })
        {
            continue;
        }
        let beginning = matches!(position, Position::Start | Position::AfterSeparator);
        let finished = matches!(position, Position::Path | Position::Complete);
        if kind == TokenKind::Colon && matches!(position, Position::Start | Position::Path) {
            if !tokens.next().is_some_and(|next| next.kind == TokenKind::Colon) {
                return Err(CodemodError::InvalidUsePath);
            }
            offset = offset.checked_add(1).ok_or(CodemodError::InvalidUsePath)?;
            position = Position::AfterSeparator;
        } else if kind == TokenKind::OpenBrace && beginning {
            depth = depth.checked_add(1).ok_or(CodemodError::InvalidUsePath)?;
            position = Position::Start;
        } else if kind == TokenKind::CloseBrace && (finished || position == Position::Start) {
            depth = depth.checked_sub(1).ok_or(CodemodError::InvalidUsePath)?;
            position = Position::Complete;
        } else if kind == TokenKind::Comma && depth > 0 && finished {
            position = Position::Start;
        } else if kind == TokenKind::Star && beginning {
            position = Position::Complete;
        } else if kind == TokenKind::Ident && cleaned.get(start..offset) == Some("as") && position == Position::Path {
            position = Position::Alias;
        } else if is_ident_tok(kind) && position == Position::Alias {
            position = Position::Complete;
        } else if is_ident_tok(kind) && beginning {
            position = Position::Path;
        } else {
            return Err(CodemodError::InvalidUsePath);
        }
    }
    if depth != 0 || !matches!(position, Position::Path | Position::Complete) {
        return Err(CodemodError::InvalidUsePath);
    }
    Ok(cleaned)
}

fn contains_top_level_use<A: Allocator + Copy>(
    src: &str,
    use_path: &str,
    alloc: A,
) -> Result<bool, CodemodError> {
    let owner = Erased::new(alloc);
    let alloc = owner.handle();
    let target = tokenize_significant(use_path, alloc)?;
    let target_slice = target.as_slice();
    if target_slice.is_empty() {
        return Ok(false);
    }

    let tokens = tokenize_source(src, alloc)?;
    let slice = tokens.as_slice();
    let mut i = 0usize;

    while let Some(&tok) = slice.get(i) {
        if tok.in_attr {
            i = token_offset(i, 1)?;
            continue;
        }
        // Macro arguments in `(...)` and `[...]` are no more top-level than a block.
        if close_for_open(tok.kind).is_some() {
            if !tok.has_matching_close() {
                return Err(CodemodError::UnbalancedDelimiters { token_index: i });
            }
            i = token_offset(tok.matching_close, 1)?;
            continue;
        }

        if tok.kind == TokenKind::Ident
            && tok_str(src, tok) == "use"
            && !i.checked_sub(1).and_then(|p| slice.get(p))
                .is_some_and(|p| matches!(p.kind, TokenKind::Colon | TokenKind::Dot))
        {
            // Find the terminating `;` of this top-level `use` statement.
            let tree_start = token_offset(i, 1)?;
            let mut j = tree_start;
            let mut local_depth = 0usize;
            while let Some(t) = slice.get(j) {
                if close_for_open(t.kind).is_some() {
                    local_depth = local_depth.checked_add(1).ok_or(CodemodError::InvalidUsePath)?;
                } else if is_close_delim(t.kind) {
                    local_depth = local_depth.saturating_sub(1);
                } else if t.kind == TokenKind::Semi && local_depth == 0 {
                    break;
                }
                j = token_offset(j, 1)?;
            }
            if j < slice.len()
                && use_tree_imports(src, slice.get(tree_start..j).ok_or(CodemodError::InvalidUsePath)?, use_path, target_slice, alloc)?
            {
                return Ok(true);
            }
            i = j.saturating_add(1);
            continue;
        }

        i = token_offset(i, 1)?;
    }

    Ok(false)
}

fn use_tree_imports(
    src: &str,
    tree: &[SignificantToken],
    target_src: &str,
    target: &[SignificantToken],
    alloc: Alloc<'_>,
) -> Result<bool, CodemodError> {
    let same = |a: &[SignificantToken], b: &[SignificantToken]| {
        a.len() == b.len() && a.iter().zip(b).all(|(&x, &y)| {
            x.kind == y.kind && tok_str(src, x) == tok_str(target_src, y)
        })
    };
    if same(tree, target) {
        return Ok(true);
    }
    // `a::b::{self as C}` imports `a::b as C`. A self leaf replaces
    // the group's final separator, leaving the alias to compare separately.
    let path_len = if let [path @ .., keyword, _] = target
        && tok_str(target_src, *keyword) == "as"
    {
        path.len()
    } else {
        target.len()
    };

    // Each group remembers how many target tokens its parent matched. A
    // mismatched prefix disables its entire subtree, but not later siblings.
    let mut parents = scratch(alloc);
    let mut start = 0usize;
    for (i, tok) in tree.iter().enumerate() {
        if !matches!(tok.kind, TokenKind::OpenBrace | TokenKind::CloseBrace | TokenKind::Comma) {
            continue;
        }
        let prefix = parents.as_slice().last().copied().unwrap_or(Some(0));
        let branch = tree.get(start..i).ok_or(CodemodError::InvalidUsePath)?;
        start = token_offset(i, 1)?;
        if tok.kind == TokenKind::OpenBrace {
            let matched = prefix.and_then(|pos| {
                if branch.is_empty() {
                    return Some(pos);
                }
                // Count the separator even when it is absent from the
                // target. In a::{self, b}, self names a and b names a::b.
                let len = branch.len().checked_sub(2)?;
                if !is_double_colon(branch, len) || pos > target.len() {
                    return None;
                }
                let end = pos.checked_add(len)?;
                if same(branch.get(..len)?, target.get(pos..end)?)
                    && (end == path_len || is_double_colon(target, end))
                {
                    end.checked_add(2)
                } else {
                    None
                }
            });
            with alloc = alloc { parents.try_push(matched) }.map_err(|r| r.why)?;
        } else {
            if let Some(pos) = prefix {
                if pos.checked_sub(2) == Some(path_len) {
                    if let Some((leaf, alias)) = branch.split_first() {
                        if tok_str(src, *leaf) == "self"
                            && target.get(path_len..).is_some_and(|tail| same(alias, tail))
                        {
                            return Ok(true);
                        }
                    }
                } else if target.get(pos..).is_some_and(|tail| same(branch, tail)) {
                    return Ok(true);
                }
            }
            if tok.kind == TokenKind::CloseBrace {
                let _parent = parents.pop();
            }
        }
    }
    Ok(false)
}

fn find_use_insertion(src: &str) -> UseInsertion {
    let bytes = src.as_bytes();
    let mut raw_tokens_offset = source_body_offset(src);
    let mut after_header = raw_tokens_offset;

    // Collect raw tokens on the fly via a lightweight two-phase scan over `blaze_lex::tokenize`.
    let mut iter = tokenize_from(src, raw_tokens_offset);
    let mut pending: Option<(TokenKind, usize, usize)> = None;

    // Helper closure to pull the next raw token with byte offsets.
    let next_raw = |iter: &mut blaze_lex::Tokens<'_>, offset: &mut usize| -> Option<(TokenKind, usize, usize)> {
        let tok = iter.next()?;
        let start = *offset;
        // Token lengths are bounded by the length of the source slice.
        let Ok(len) = usize::try_from(tok.len) else { return None };
        let end = start.checked_add(len)?;
        *offset = end;
        Some((tok.kind, start, end))
    };

    // Phase 1: walk `//!` / `/*!` module docs and `#![...]` inner attrs after frontmatter.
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
            TokenKind::LineComment { doc_style: Some(DocStyle::Inner) }
                | TokenKind::BlockComment { doc_style: Some(DocStyle::Inner), .. }
        ) {
            after_header = advance_past_line_end(src, end);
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
                            depth = depth.saturating_add(1);
                        } else if k == TokenKind::CloseBracket {
                            depth = depth.saturating_sub(1);
                        }
                    }
                    iter = look_iter;
                    raw_tokens_offset = look_off;
                    after_header = advance_past_line_end(src, attr_end);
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
            // Look through outer documentation only to locate the item's
            // terminator. Never insert between a doc attribute and its item.
            if !is_trivia(t.0) && !is_doc_comment(t.0) {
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
                    depth = depth.saturating_add(1);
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
                        depth = depth.saturating_add(1);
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
                    depth = depth.saturating_add(1);
                } else if is_close_delim(t.0) {
                    depth = depth.saturating_sub(1);
                } else if t.0 == TokenKind::Semi && depth == 0 {
                    break;
                }
            }
            after_last_use = Some(advance_past_line_end(src, semi_end));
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
        let leading_newline = pos > 0 && bytes.get(..pos).and_then(|line| line.last()) != Some(&b'\n');
        return UseInsertion { offset: pos, leading_newline, trailing_newline: false };
    }

    if after_header > 0 {
        // If a single blank line follows the header, place `use` right after that blank line
        // with a clean blank line separating it from the code below.
        if let Some(tail) = src.get(after_header..)
            && let Some(rest) = tail.strip_prefix('\n').or_else(|| tail.strip_prefix("\r\n"))
        {
            return UseInsertion {
                offset: src.len().abs_diff(rest.len()),
                leading_newline: false,
                trailing_newline: !rest.is_empty(),
            };
        }
        let leading_newline = bytes.get(..after_header).and_then(|line| line.last()) != Some(&b'\n')
            && src.get(..after_header) != Some("\u{feff}");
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

fn advance_past_line_end(src: &str, from: usize) -> usize {
    // Keep trailing comments with their item. Consume whole comment tokens
    // so neither a nested block nor the next item's docs can be split.
    let bytes = src.as_bytes();
    let mut pos = from;
    let mut boundary = from;
    loop {
        while matches!(bytes.get(pos), Some(b' ' | b'\t' | b'\r')) {
            pos = pos.saturating_add(1);
        }
        if bytes.get(pos) == Some(&b'\n') {
            return pos.saturating_add(1);
        }
        if bytes.get(pos) != Some(&b'/') {
            return boundary;
        }
        let Some(tok) = tokenize_from(src, pos).next() else { return boundary };
        if !matches!(tok.kind, TokenKind::LineComment { doc_style: None }
            | TokenKind::BlockComment { doc_style: None, terminated: true })
        {
            return boundary;
        }
        let Ok(len) = usize::try_from(tok.len) else { return boundary };
        let Some(end) = pos.checked_add(len) else { return boundary };
        pos = end;
        boundary = pos;
    }
}

fn insert_use_line<A: Allocator + Copy>(
    src: &str,
    use_path: &str,
    alloc: A,
) -> Result<String<A>, CodemodError> {
    let plan = find_use_insertion(src);
    let extra = use_path.len().saturating_add(10);
    let capacity = src.len().saturating_add(extra).min(INITIAL_BYTE_LIMIT);
    let mut out = String::try_with_capacity_in(capacity, alloc)?;

    // Follow the formatter's Auto convention for generated lines only.
    let newline = if src.split_once('\n').is_some_and(|(line, _)| line.ends_with('\r')) {
        "\r\n"
    } else {
        "\n"
    };
    if !src.is_char_boundary(plan.offset) {
        return Err(CodemodError::InvalidSpanEdit { byte_start: plan.offset, byte_end: plan.offset });
    }
    let (head, tail) = src.split_at(plan.offset);
    out.try_push_str(head)?;
    if plan.leading_newline {
        out.try_push_str(newline)?;
    }
    out.try_push_str("use ")?;
    out.try_push_str(use_path)?;
    out.try_push(';')?;
    out.try_push_str(newline)?;
    if plan.trailing_newline {
        out.try_push_str(newline)?;
    }
    out.try_push_str(tail)?;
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
    arg.tok_end.checked_sub(arg.tok_start) == Some(1)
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
fn find_matching_gt(
    tokens: &[SignificantToken],
    lt_idx: usize,
    end_idx: usize,
    fuel: &mut usize,
) -> Result<Option<usize>, CodemodError> {
    let clamped = end_idx.min(tokens.len());
    if !tokens.get(lt_idx).is_some_and(|t| t.kind == TokenKind::Lt) {
        return Ok(None);
    }
    let mut depth = 1usize;
    let mut i = token_offset(lt_idx, 1)?;
    while i < clamped {
        *fuel = fuel.checked_sub(1).ok_or(CodemodError::MigrationLimit)?;
        let tok = *tokens.get(i).ok_or(CodemodError::UnbalancedDelimiters { token_index: i })?;
        if close_for_open(tok.kind).is_some() {
            i = token_offset(checked_close(tokens, i, tok, end_idx)?, 1)?;
            continue;
        }
        if tok.kind == TokenKind::Lt {
            depth = depth.checked_add(1).ok_or(CodemodError::MigrationLimit)?;
        } else if closes_angle(tokens, i) {
            depth = depth.checked_sub(1).ok_or(CodemodError::MigrationLimit)?;
            if depth == 0 {
                return Ok(Some(i));
            }
        } else if matches!(tok.kind, TokenKind::Semi | TokenKind::OpenBrace | TokenKind::CloseBrace) {
            return Ok(None);
        }
        i = token_offset(i, 1)?;
    }
    Ok(None)
}

/// Rewrites `src[byte_start..byte_end]` covering `tokens[tok_start..tok_end]` by recursively
/// collecting `migrate-using-alloc` edits within that slice and splicing them locally.
fn rewrite_migrate_subrange<A: Allocator + Copy>(
    src: &str,
    tokens: &[SignificantToken],
    labels: &[LexTok],
    tok_start: usize,
    tok_end: usize,
    byte_start: usize,
    byte_end: usize,
    depth: usize,
    output: A,
) -> Result<String<A>, CodemodError> using alloc: Alloc<'_> {
    let mut sub_edits = scratch(alloc);
    if depth >= MAX_MIGRATE_DEPTH {
        return Err(CodemodError::MigrationLimit);
    }
    find_migrate_using_alloc_edits_depth(
        src,
        tokens,
        labels,
        tok_start,
        tok_end,
        depth + 1,
        &mut sub_edits,
        output,
    )?;
    splice_range(
        src,
        byte_start..byte_end,
        sub_edits.as_slice(),
        SpanEdit::borrowed,
        |_, _, _| Ok(()),
        output,
    )
}

/// Preserve comments between removed tokens, including the newline after `//`.
/// The first and last tokens bound the gaps and may themselves be retained.
fn append_migration_comments<A: Allocator>(
    src: &str,
    tokens: &[SignificantToken],
    out: &mut String<A>,
) -> Result<(), CodemodError> {
    for (index, pair) in tokens.windows(2).enumerate() {
        // Interior docs are significant tokens, not trivia. Copy them with
        // their following gap so a line doc keeps its terminating newline.
        let [first, second] = pair else { return Err(CodemodError::MigrationLimit) };
        let byte_start = if index > 0 && is_doc_comment(first.kind) {
            first.start
        } else {
            first.end
        };
        let byte_end = second.start;
        let gap = checked_span(src, byte_start, byte_end)?;
        if !gap.trim().is_empty() {
            out.try_push_str(gap)?;
        }
    }
    Ok(())
}

fn find_migrate_using_alloc_edits_depth<A: Allocator + Copy>(
    src: &str,
    tokens: &[SignificantToken],
    labels: &[LexTok],
    start_idx: usize,
    end_idx: usize,
    depth: usize,
    edits: &mut Vec<SpanEdit<A>>,
    output: A,
) -> Result<(), CodemodError> using alloc: Alloc<'_> {
    let clamped_end = end_idx.min(tokens.len());
    let mut i = start_idx;
    // Successful generic matches advance past the entire range. Bound repeated
    // failed searches on `CapVec < CapVec < ...` to linear work at each depth.
    let mut angle_fuel = clamped_end.saturating_sub(start_idx).saturating_mul(2);
    let mut in_use = false;
    while i < clamped_end {
        let invalid = CodemodError::UnbalancedDelimiters { token_index: i };
        let tok = *tokens.get(i).ok_or(invalid)?;
        if tok.in_attr {
            i = token_offset(i, 1)?;
            continue;
        }
        if tok.kind == TokenKind::Semi {
            in_use = false;
        } else if tok.kind == TokenKind::Ident && tok.text(src) == "use" {
            in_use = true;
        }

        // Associated calls and method calls both drop their trailing allocator argument.
        let next = token_offset(i, 1)?;
        let second = token_offset(i, 2)?;
        let third = token_offset(i, 3)?;
        let call = if third < clamped_end && is_double_colon(tokens, i) {
            Some((third, ASSOC_IN_REWRITES))
        } else if second < clamped_end && tok.kind == TokenKind::Dot {
            Some((second, METHOD_IN_REWRITES))
        } else {
            None
        };
        let rewrite = call.and_then(|(open_idx, table)| {
            let name = *tokens.get(open_idx.checked_sub(1)?)?;
            let open = *tokens.get(open_idx)?;
            if !is_ident_tok(name.kind)
                || open.kind != TokenKind::OpenParen
                || !open.has_matching_close()
                || open.matching_close >= clamped_end
            {
                return None;
            }
            let rule = lookup_call_in(table, name.text(src))?;
            Some((open_idx, open, rule))
        });
        if let Some((open_idx, open, rule)) = rewrite {
            let close_idx = checked_close(tokens, open_idx, open, clamped_end)?;
            let args = split_commas(tokens, token_offset(open_idx, 1)?, close_idx, false, Some(src), alloc)?;
            // Never erase an expression with possible side effects. Only the
            // final, bare allocator binding is eligible for this migration.
            if let Some(last) = args.as_slice().last().filter(|arg| {
                args.len() >= rule.min_args
                    && arg.tok_end.checked_sub(arg.tok_start) == Some(1)
                    && tokens.get(arg.tok_start).is_some_and(|t| is_ident_tok(t.kind))
            }) {
                let mut repl = String::new_in(output);
                repl.try_push_str(rule.canonical)?;
                let name = tokens.get(open_idx.checked_sub(1).ok_or(invalid)?).ok_or(invalid)?;
                let separator_idx = last.tok_start.checked_sub(1).ok_or(invalid)?;
                let kept_end = if separator_idx == open_idx { token_offset(open_idx, 1)? } else { separator_idx };
                // Keep one contiguous argument list. Internal commas in
                // closures and turbofish syntax are not argument boundaries.
                let kept = rewrite_migrate_subrange(
                    src, tokens, labels, token_offset(open_idx, 1)?, kept_end, name.end,
                    tokens.get(kept_end).ok_or(invalid)?.start, depth, output,
                )?;
                repl.try_push_str(kept.as_str())?;
                append_migration_comments(src, tokens.get(kept_end..=close_idx).ok_or(invalid)?, &mut repl)?;
                edits
                    .try_push(SpanEdit {
                        byte_start: name.start,
                        byte_end: tokens.get(close_idx).ok_or(invalid)?.start,
                        replacement: repl,
                    })
                    .map_err(|r| r.why)?;
                i = token_offset(close_idx, 1)?;
                continue;
            }
        }

        // Redundant import aliases such as `use blaze_own::cap::Vec as CapVec;`.
        let alias_followed_by_use_end = matches!(
            tokens.get(third).map(|t| t.kind),
            None | Some(TokenKind::Comma | TokenKind::CloseBrace | TokenKind::Semi)
        );
        let prev = i.checked_sub(1).filter(|&p| p >= start_idx).and_then(|p| tokens.get(p));
        let preceded_by_dot = prev.is_some_and(|p| p.kind == TokenKind::Dot);
        if second < clamped_end
            && in_use
            && !preceded_by_dot
            && alias_followed_by_use_end
            && is_ident_tok(tok.kind)
            && tokens.get(next).is_some_and(|t| t.kind == TokenKind::Ident && t.text(src) == "as")
            && tokens.get(second).is_some_and(|t| is_ident_tok(t.kind)
                && lookup_legacy_type(t.text(src)).is_some_and(|spec| spec.canonical == tok.text(src)))
        {
            let mut replacement = String::try_from_str_in(tok.text(src), output)?;
            append_migration_comments(src, tokens.get(i..=second).ok_or(invalid)?, &mut replacement)?;
            edits
                .try_push(SpanEdit {
                    byte_start: tok.start,
                    byte_end: tokens.get(second).ok_or(invalid)?.end,
                    replacement,
                })
                .map_err(|r| r.why)?;
            i = third;
            continue;
        }

        // Container type names with a leading lifetime or trailing allocator parameter.
        if let Some(spec) = is_ident_tok(tok.kind).then(|| tok.text(src)).and_then(lookup_legacy_type)
        {
            let preceded_by_decl = prev.is_some_and(|p| is_ident_tok(p.kind) && is_decl_keyword(p.text(src)));
            if !preceded_by_dot && !preceded_by_decl && !labels.get(i).is_some_and(|t| t.is_argument_label) {
                // Check for turbofish `::<...>` or generic `<...>`.
                let (turbofish, lt_opt) = if third < clamped_end
                    && is_double_colon(tokens, next)
                    && tokens.get(third).is_some_and(|t| t.kind == TokenKind::Lt)
                {
                    (true, Some(third))
                } else if next < clamped_end && tokens.get(next).is_some_and(|t| t.kind == TokenKind::Lt) {
                    (false, Some(next))
                } else {
                    (false, None)
                };

                let angles = match lt_opt {
                    Some(lt) => find_matching_gt(tokens, lt, clamped_end, &mut angle_fuel)?
                        .map(|gt| (lt, gt)),
                    None => None,
                };
                if let Some((lt_idx, gt_idx)) = angles {
                    let gen_args =
                        split_top_level_commas(tokens, token_offset(lt_idx, 1)?, gt_idx, true, alloc)?;
                    // Strip leading lifetime parameters (`'a`, `'_`, `'id`), preserving the
                    // single borrow lifetime on `UnmanagedOpenRow<'a, 'id, T, A>` -> `OpenRow<'a, T>`.
                    let mut first_type_idx = 0usize;
                    while gen_args.as_slice().get(first_type_idx).is_some_and(|&arg| is_lifetime_arg(tokens, arg))
                    {
                        first_type_idx = token_offset(first_type_idx, 1)?;
                    }
                    let kept_lifetime = if spec.legacy == "UnmanagedOpenRow" && first_type_idx > 0 {
                        gen_args.as_slice().first().copied()
                    } else {
                        None
                    };
                    let remaining = gen_args.as_slice().get(first_type_idx..).ok_or(invalid)?;
                    let keep_len = match spec.max_type_args {
                        Some(max_n) => remaining.len().min(max_n),
                        None => remaining.len(),
                    };

                    let mut repl = String::new_in(output);
                    repl.try_push_str(spec.canonical)?;
                    let mut last_kept = i;
                    if kept_lifetime.is_some() || keep_len > 0 {
                        if turbofish {
                            repl.try_push_str("::")?;
                        }
                        repl.try_push('<')?;
                        let mut wrote = false;
                        if let Some(lf) = kept_lifetime {
                            append_migration_comments(src, tokens.get(last_kept..=lf.tok_start).ok_or(invalid)?, &mut repl)?;
                            last_kept = lf.tok_end.checked_sub(1).ok_or(invalid)?;
                            repl.try_push_str(src.get(lf.byte_start..lf.byte_end).ok_or(
                                CodemodError::InvalidSpanEdit {
                                    byte_start: lf.byte_start,
                                    byte_end: lf.byte_end,
                                },
                            )?)?;
                            wrote = true;
                        }
                        for arg in remaining.iter().take(keep_len) {
                            if wrote {
                                repl.try_push_str(", ")?;
                            }
                            append_migration_comments(src, tokens.get(last_kept..=arg.tok_start).ok_or(invalid)?, &mut repl)?;
                            last_kept = arg.tok_end.checked_sub(1).ok_or(invalid)?;
                            let rewritten = rewrite_migrate_subrange(
                                src,
                                tokens,
                                labels,
                                arg.tok_start,
                                arg.tok_end,
                                arg.byte_start,
                                arg.byte_end,
                                depth,
                                output,
                            )?;
                            repl.try_push_str(rewritten.as_str())?;
                            wrote = true;
                        }
                        repl.try_push('>')?;
                    }
                    append_migration_comments(src, tokens.get(last_kept..=gt_idx).ok_or(invalid)?, &mut repl)?;
                    edits
                        .try_push(SpanEdit {
                            byte_start: tok.start,
                            byte_end: tokens.get(gt_idx).ok_or(invalid)?.end,
                            replacement: repl,
                        })
                        .map_err(|r| r.why)?;
                    i = token_offset(gt_idx, 1)?;
                    continue;
                }

                // Bare type identifier in an import, type annotation, or constructor.
                let repl = String::try_from_str_in(spec.canonical, output)?;
                edits
                    .try_push(SpanEdit {
                        byte_start: tok.start,
                        byte_end: tok.end,
                        replacement: repl,
                    })
                    .map_err(|r| r.why)?;
                i = token_offset(i, 1)?;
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
    use blaze_lex::TokenKind;
    use blaze_own::{Alloc, FixedString, String};

    use super::{
        BuiltinRule, CodemodError, RuleKind, SpanEdit, StringMatch, add_use_idempotent,
        apply_migrate_using_alloc_in, apply_rule_to_file_in, builtin_rule, expand_string_rest_template,
        find_use_insertion_point, format_plan_json_into, format_plan_text_into, has_top_level_use,
        splice_borrowed_edits, splice_span_edits, split_delimited_args, split_delimited_args_in,
        split_top_level_commas, tokenize_significant, validate_rule,
    };

    #[track_caller]
    fn ok<T, E: core::fmt::Debug>(result: Result<T, E>) -> T {
        match result {
            Ok(value) => value,
            Err(error) => panic!("unexpected error: {error:?}"),
        }
    }

    #[track_caller]
    fn some<T>(value: Option<T>) -> T {
        match value {
            Some(value) => value,
            None => panic!("expected a value"),
        }
    }

    fn heap() -> Alloc<'static> {
        blaze_own::testing::heap().alloc()
    }

    #[test]
    fn rename_only_protects_direct_call_labels() {
        let a = heap();
        let rule = RuleKind::RenamePath { from: "old", to: "new" };
        for (src, expected) in [
            ("obj.f::<[u8; 4]>(old: old)", "obj.f::<[u8; 4]>(old: new)"),
            ("foo(arg: bar(old: old))", "foo(arg: bar(old: new))"),
            ("{ f }(old: old)", "{ f }(old: new)"),
            ("(f)(old: old)", "(f)(old: new)"),
            ("f(|x| |y: T, old: T| old, tail)", "f(|x| |y: T, new: T| new, tail)"),
            (
                "f(|x: i32||y: i32, old: i32| old, tail)",
                "f(|x: i32||y: i32, new: i32| new, tail)",
            ),
            ("f(flags | |x: T, old: T| old)", "f(flags | |x: T, new: T| new)"),
            ("f(cond || |x: T, old: T| old)", "f(cond || |x: T, new: T| new)"),
            ("f(a |> |x: T, old: T| old)", "f(a |> |x: T, new: T| new)"),
            (
                "f(break 'outer |x: i32, old: i32| old)",
                "f(break 'outer |x: i32, new: i32| new)",
            ),
            (
                "f(match a { _ => |x: T, old: T| old })",
                "f(match a { _ => |x: T, new: T| new })",
            ),
            ("f(a << |x: T, old: T| old)", "f(a << |x: T, new: T| new)"),
            (
                "f(match |x: T, old: T| old { _ => 1 })",
                "f(match |x: T, new: T| new { _ => 1 })",
            ),
            (
                "f::<([u8; 4], T), { let x = 1; x < 2 }>(old: old)",
                "f::<([u8; 4], T), { let x = 1; x < 2 }>(old: new)",
            ),
            ("fn f(old: u32) -> u32 { old }", "fn f(new: u32) -> u32 { new }"),
            (
                "macro_rules! m { (fn $name:ident(old: u32)) => {} }",
                "macro_rules! m { (fn $name:ident(new: u32)) => {} }",
            ),
            (
                "macro_rules! make { ($name:ident) => { fn $name(old: i32) -> i32 { old } } }",
                "macro_rules! make { ($name:ident) => { fn $name(new: i32) -> i32 { new } } }",
            ),
            (
                "macro_rules! make { ($kw:tt) => { $kw foo(old: i32) -> i32 { old } }; }",
                "macro_rules! make { ($kw:tt) => { $kw foo(new: i32) -> i32 { new } }; }",
            ),
            (
                "macro_rules! make { ($($kw:tt)*) => { $($kw)* foo(old: i32) { drop(old); } }; }",
                "macro_rules! make { ($($kw:tt)*) => { $($kw)* foo(new: i32) { drop(new); } }; }",
            ),
            (
                "fn f<T>(x: T, old: T) where T: Trait, old: Trait {}",
                "fn f<T>(x: T, new: T) where T: Trait, new: Trait {}",
            ),
            (
                "struct S { x: T, old: T } enum E { V { x: T, old: T } }",
                "struct S { x: T, new: T } enum E { V { x: T, new: T } }",
            ),
            (
                "obj.f::<T>(callback: |x: T, old: T| old, old: foo(old: old))",
                "obj.f::<T>(callback: |x: T, new: T| new, old: foo(old: new))",
            ),
        ] {
            let plan = some(ok(apply_rule_to_file_in("labels.rs", src, &rule, None, a)));
            assert_eq!(plan.rewritten.as_str(), expected);
        }
        for from in ["offset", "len"] {
            let rule = RuleKind::RenamePath { from, to: "new" };
            assert!(ok(apply_rule_to_file_in("labels.rs", "foo(offset: x, len: y)", &rule, None, a)).is_none());
        }
    }

    #[test]
    fn split_attribute_arguments_keeps_bitwise_or_expressions_separate() {
        let a = heap();
        let src = "#[attr(1 | 2, 3 | 4)]";
        let tokens = ok(tokenize_significant(src, a));
        let args = ok(split_delimited_args(tokens.as_slice(), 3, a));
        let [first, second] = args.as_slice() else { panic!("expected two arguments in {src}") };
        assert_eq!(first.text(src), "1 | 2");
        assert_eq!(second.text(src), "3 | 4");
    }

    #[test]
    fn split_arguments_distinguishes_closure_parameters_from_bitwise_or() {
        let a = heap();
        for (src, left, right) in [
            ("foo(callback: |x: T, y: T| x, len: n)", "callback: |x: T, y: T| x", "len: n"),
            ("f(|x| |y: T, old: T| old, tail)", "|x| |y: T, old: T| old", "tail"),
            (
                "f(|x: i32||y: i32, old: i32| old, tail)",
                "|x: i32||y: i32, old: i32| old",
                "tail",
            ),
            ("f(flags | |x: T, old: T| old, tail)", "flags | |x: T, old: T| old", "tail"),
            ("f(cond || |x: T, old: T| old, tail)", "cond || |x: T, old: T| old", "tail"),
            ("f(a | <T as Trait<A, B>>::VALUE, tail)", "a | <T as Trait<A, B>>::VALUE", "tail"),
            ("foo(a | b, c | d)", "a | b", "c | d"),
            ("foo(mask | b, c | d)", "mask | b", "c | d"),
            ("f(x as Mask<u8> | b, c | d)", "x as Mask<u8> | b", "c | d"),
            ("f(x as Mask<Vec<u8>> | b, c | d)", "x as Mask<Vec<u8>> | b", "c | d"),
            ("foo(value::<T> | b, c | d)", "value::<T> | b", "c | d"),
            ("foo(value::<Vec<T>> | b, c | d)", "value::<Vec<T>> | b", "c | d"),
            ("foo(a |> |x, y| x, tail)", "a |> |x, y| x", "tail"),
            ("foo(<T as Trait<A, B>>::make(), tail)", "<T as Trait<A, B>>::make()", "tail"),
            ("f(a > <T as Trait<A, B>>::VALUE, tail)", "a > <T as Trait<A, B>>::VALUE", "tail"),
            (
                "f(<<T as A>::X as Trait<U, V>>::make(), tail)",
                "<<T as A>::X as Trait<U, V>>::make()",
                "tail",
            ),
            ("foo(a || b, c)", "a || b", "c"),
            ("f(0..|x, y| x + y, tail)", "0..|x, y| x + y", "tail"),
            ("foo(&abc | x, y | z)", "&abc | x", "y | z"),
            ("foo(|x| -> Result<A, B> { body(x) }, tail)", "|x| -> Result<A, B> { body(x) }", "tail"),
            ("foo(|x; b, c)", "|x; b", "c"),
        ] {
            let tokens = ok(tokenize_significant(src, a));
            let args = ok(split_delimited_args(tokens.as_slice(), 1, a));
            let [first, second] = args.as_slice() else { panic!("expected two arguments in {src}") };
            assert_eq!(first.text(src), left);
            assert_eq!(second.text(src), right);
        }

        let src = "f(a << b, a << b, a << b, a << b, a << b, a << b)";
        let tokens = ok(tokenize_significant(src, a));
        let args = ok(split_delimited_args(tokens.as_slice(), 1, a));
        assert_eq!(args.len(), 6);
        assert!(args.as_slice().iter().all(|arg| arg.text(src) == "a << b"));

        for (src, left, right) in [
            ("foo(move |x, y| x, n)", "move |x, y| x", "n"),
            ("foo(&mut |x, y| x, n)", "&mut |x, y| x", "n"),
            (
                "f(&mut <T as Trait<A, B>>::make(), tail)",
                "&mut <T as Trait<A, B>>::make()",
                "tail",
            ),
            ("f(gen | b, c | d)", "gen | b", "c | d"),
            (
                "f(if <T as Trait<A, B>>::FLAG { 1 } else { 0 }, tail)",
                "if <T as Trait<A, B>>::FLAG { 1 } else { 0 }",
                "tail",
            ),
        ] {
            let tokens = ok(tokenize_significant(src, a));
            let args = ok(split_delimited_args_in(src, tokens.as_slice(), 1, a));
            assert_eq!(args.len(), 2);
            assert_eq!(args.as_slice().first().map(|arg| arg.text(src)), Some(left));
            assert_eq!(args.as_slice().last().map(|arg| arg.text(src)), Some(right));
        }
    }

    #[test]
    fn named_arguments_keep_labels_and_nested_effect_rows() {
        let a = heap();
        let src = "foo(offset: make::<fn(u32) -> u32 / {Alloc, Fs | E}, T>(x, y), len: n / 2, flag: x < y,)";
        let tokens = ok(tokenize_significant(src, a));
        let args = ok(split_delimited_args(tokens.as_slice(), 1, a));
        let [offset, len, flag] = args.as_slice() else { panic!("expected three arguments") };
        assert_eq!(offset.text(src), "offset: make::<fn(u32) -> u32 / {Alloc, Fs | E}, T>(x, y)");
        assert_eq!(len.text(src), "len: n / 2");
        assert_eq!(flag.text(src), "flag: x < y");

        let src = "foo(old: old::x, len: old); foo(old::x, old: ::old)";
        let rule = RuleKind::RenamePath { from: "old", to: "new" };
        let plan = some(ok(apply_rule_to_file_in("calls.rs", src, &rule, None, a)));
        assert_eq!(plan.rewritten.as_str(), "foo(old: new::x, len: new); foo(new::x, old: ::old)");

        let src = "obj.put(CapVec: CapVec::new_in(alloc))";
        let plan = some(ok(apply_migrate_using_alloc_in("calls.rs", src, a)));
        assert_eq!(plan.rewritten.as_str(), "obj.put(CapVec: Vec::new())");
    }

    #[test]
    fn patterns_rewrite_named_arguments_and_effect_rows_as_whole_tokens() {
        let a = heap();
        for (src, pattern, replace, expected) in [
            (
                "foo(offset:x,len:2); obj.foo(offset: ::base, len: n); foo(offset::x, len: n)",
                "foo(offset: $x, len: $y)",
                "read(start:$x, count: $y)",
                "read(start:x, count: 2); obj.read(start: ::base, count: n); foo(offset::x, len: n)",
            ),
            (
                "fn read() -> T/{Alloc,Fs|E} {}",
                "fn $name() -> $ty / {Alloc, Fs | $tail}",
                "fn $name() -> $ty / {Alloc, Net | $tail}",
                "fn read() -> T / {Alloc, Net | E} {}",
            ),
            (
                "type F = fn(u32) -> u32 / Io; x /= Io; // / Io",
                "/ Io",
                "/ {Alloc, Io}",
                "type F = fn(u32) -> u32 / {Alloc, Io}; x /= Io; // / Io",
            ),
        ] {
            let rule = RuleKind::TokenPattern { pattern, replace };
            let plan = some(ok(apply_rule_to_file_in("effects.rs", src, &rule, None, a)));
            assert_eq!(plan.rewritten.as_str(), expected);
        }
    }

    #[test]
    fn comma_split_rejects_invalid_groups_and_skips_return_arrows() {
        let a = heap();
        let malformed = ok(tokenize_significant("([)])", a));
        assert!(!malformed[0].has_matching_close());
        assert!(!malformed[1].has_matching_close());

        let mut forged = ok(tokenize_significant("(())", a));
        forged[1].matching_close = 0;
        assert_eq!(
            split_delimited_args(forged.as_slice(), 0, a).map(|_| ()),
            Err(CodemodError::UnbalancedDelimiters { token_index: 1 })
        );
        forged[3].kind = TokenKind::CloseBrace;
        assert_eq!(
            split_delimited_args(forged.as_slice(), 0, a).map(|_| ()),
            Err(CodemodError::UnbalancedDelimiters { token_index: 0 })
        );

        let mut qualified = ok(tokenize_significant("<(T)>::x", a));
        some(qualified.as_mut_slice().get_mut(3)).kind = TokenKind::CloseBracket;
        assert_eq!(
            split_top_level_commas(qualified.as_slice(), 0, qualified.len(), false, a).map(|_| ()),
            Err(CodemodError::UnbalancedDelimiters { token_index: 1 })
        );

        let src = "Map<fn() -> A, B>, C";
        let tokens = ok(tokenize_significant(src, a));
        let args = ok(split_top_level_commas(tokens.as_slice(), 0, tokens.len(), true, a));
        assert_eq!(args.len(), 2);
        assert_eq!(args[0].text(src), "Map<fn() -> A, B>");
        assert_eq!(
            split_top_level_commas(tokens.as_slice(), 2, tokens.len(), true, a).map(|_| ()),
            Err(CodemodError::UnbalancedDelimiters { token_index: tokens.len() - 3 })
        );
        for end in [tokens.len() + 1, tokens.len() - 3] {
            assert_eq!(
                split_top_level_commas(tokens.as_slice(), 0, end, true, a).map(|_| ()),
                Err(CodemodError::UnbalancedDelimiters { token_index: end })
            );
        }
        let src = "x |> f(), Map<A, B>, y => z";
        let tokens = ok(tokenize_significant(src, a));
        let args = ok(split_top_level_commas(tokens.as_slice(), 0, tokens.len(), true, a));
        assert_eq!(args.len(), 3);
    }

    #[test]
    fn string_matches_exclude_script_headers_and_nested_attributes() {
        let a = heap();
        let header = concat!(
            "\u{feff}#!/bin/run \"β\"\n",
            "---\nname = \"β\"\n---\n",
            "#! /* inner */ [cfg_attr(feature = \"β\", doc = \"β\")]\n",
            "/// \"β\"\n",
            "#[cfg_attr(any(test, feature = \"β\"), doc = \"β\")]\n",
        );
        let mut src = ok(String::try_from_str_in(header, a));
        ok(src.try_push_str("const V: &str = \"β\";"));
        let rule = RuleKind::StringLiteral {
            match_kind: StringMatch::Exact("β"),
            replace_expr: "VALUE",
            skip_attrs: true,
        };
        let plan = some(ok(apply_rule_to_file_in("script.rs", src.as_str(), &rule, None, a)));
        assert_eq!(plan.matches.as_slice().len(), 1);
        assert_eq!(plan.rewritten.as_str().strip_prefix(header), Some("const V: &str = VALUE;"));
    }

    #[test]
    fn pattern_captures_respect_token_boundaries_and_repeated_bindings() {
        let a = heap();
        for (src, pattern, replace, expected) in [
            ("f(α)", "f($x)", "return$x", "return α"),
            ("f(β)as T", "f($x)", "$x", "β as T"),
            ("f(*x)", "f($...x)", "1/$...x", "1/ *x"),
            ("f(-x)", "f($...x)", "n<$...x", "n< -x"),
            ("a&f(&b)", "f($...x)", "$...x", "a& &b"),
            ("a |> f; a | b", "|", "&", "a |> f; a & b"),
            ("a |> f; a > b", ">", "<", "a |> f; a < b"),
            ("a|f(>b)", "f($...x)", "$...x", "a| >b"),
            ("f(1).0", "f($lit)", "$lit", "1 .0"),
            ("f(1_).0", "f($lit)", "$lit", "1_ .0"),
            ("f(0xff).0", "f($lit)", "$lit", "0xff .0"),
            ("f(1.)as T", "f($lit)", "$lit", "1. as T"),
            ("f(1_)", "f($lit)", "$lit.0", "1_ .0"),
            ("f(r#\"x\"#)as T", "f($lit)", "$lit", "r#\"x\"# as T"),
            ("a<-b; a-b", "-", "+", "a<-b; a+b"),
            ("a<<-b; a<<=b", "<<", ">>", "a>>-b; a<<=b"),
            ("a<<-b; a<-b", "-", "+", "a<<+b; a<-b"),
            ("\u{feff}old", "old", "new", "\u{feff}new"),
            ("f(r#type, r#type); f(x, y)", "f($π, $π)", r#"g("$π", $π)"#,
             r#"g("$π", r#type); f(x, y)"#),
            ("f!([] ; []); f!(;)", "f!($...xs ; $...xs)", "g!($...xs)", "g!([]); g!()"),
            ("f!('a, b'x'); f!('b, 'β')", "f!('a, $lit)", "g!($lit)", "g!(b'x'); f!('b, 'β')"),
        ] {
            let rule = RuleKind::TokenPattern { pattern, replace };
            let plan = some(ok(apply_rule_to_file_in("demo.rs", src, &rule, None, a)));
            assert_eq!(plan.rewritten.as_str(), expected);
        }
        for (pattern, replace) in [("f($x)", "$y"), ("f $...xs", "g")] {
            let rule = RuleKind::TokenPattern { pattern, replace };
            assert!(matches!(validate_rule(&rule, None, a), Err(CodemodError::InvalidMetavar { .. })));
        }
    }

    #[test]
    fn doc_attributes_are_not_trivia_or_variadic_filler() {
        let a = heap();
        let src = "/// outer\r\n/*! inner */ /* ordinary */ r#type";
        let tokens = ok(tokenize_significant(src, a));
        assert_eq!(tokens.len(), 3);
        assert!(tokens[0].in_attr && tokens[1].in_attr);
        assert_eq!(tokens[2].text(src), "r#type");
        let rule = RuleKind::TokenPattern { pattern: "m!($...x fn)", replace: "gone" };
        let src = "m!(/// item\nfn); m!({/** item */} fn); m!(fn)";
        let plan = some(ok(apply_rule_to_file_in("doc.rs", src, &rule, None, a)));
        assert_eq!(plan.rewritten.as_str(), "m!(/// item\nfn); m!({/** item */} fn); gone");

        let rule = RuleKind::TokenPattern { pattern: "m!($...x)", replace: "g($...x)" };
        let src = "m!(/// doc\nfn g(){m!(x);})";
        let plan = some(ok(apply_rule_to_file_in("doc.rs", src, &rule, None, a)));
        assert_eq!(plan.rewritten.as_str(), "m!(/// doc\nfn g(){g(x);})");
    }

    #[test]
    fn generated_import_keeps_bom_docs_and_crlf() {
        let a = heap();
        let src = "\u{feff}//! β\r\n\r\n/// item\r\nfn f() {}\r\n";
        let (out, inserted) = ok(add_use_idempotent(src, "a::B", a));
        assert!(inserted);
        assert_eq!(out.as_str(), "\u{feff}//! β\r\n\r\nuse a::B;\r\n\r\n/// item\r\nfn f() {}\r\n");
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
        let plan = some(ok(apply_rule_to_file_in("src/demo.rs", src, &rule, None, a)));

        assert_eq!(plan.matches.as_slice().len(), 3);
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
        let plan_var = some(ok(apply_rule_to_file_in("src/call.rs", src_var, &rule_var, None, a)));

        assert_eq!(plan_var.matches.as_slice().len(), 2);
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
        let plan_lit = some(ok(apply_rule_to_file_in("src/lit.rs", src_lit, &rule_lit, None, a)));
        assert_eq!(plan_lit.matches.as_slice().len(), 1);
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
        let plan = some(ok(apply_rule_to_file_in("src/path.rs", src, &rule, None, a)));

        assert_eq!(plan.matches.as_slice().len(), 3);
        let out = plan.rewritten.as_str();
        assert!(out.contains("// blaze_own::Csr in comment"));
        assert!(out.contains("use blaze_own::Lists;"));
        assert!(out.contains("\"blaze_own::Csr\""));
        assert!(out.contains("let a = blaze_own::Lists::new();"));
        assert!(out.contains("let b = blaze_own :: /* keep */ Lists::with_cap();"));
        assert!(out.contains("let c = blaze_own::MyCsr::new();"));
        assert!(out.contains("let d = my_blaze_own::Csr::new();"));
        assert!(out.contains("let e = blaze_own::Csr2::new();"));
    }

    #[test]
    fn rename_path_preserves_root_boundaries_and_macro_fragments() {
        let a = heap();
        for (src, from, to, expected) in [
            ("let v:old::T = old::<T>();", "old", "::new", "let v: ::new::T = ::new::<T>();"),
            ("use::old::T; use x::old::T;", "::old", "new", "use new::T; use x::old::T;"),
            ("#[::r#old::attr] x |> ::r#old /* keep */ ::f(); T::<U>::r#old();",
             "::r#old", "::new", "#[::new::attr] x |> ::new /* keep */ ::f(); T::<U>::r#old();"),
            ("m!($x:ty, $ty, ty::T);", "ty", "new", "m!($x:ty, $ty, new::T);"),
            ("f(x.old, ::old, crate::old, self::old, super::old, old);", "old", "new",
             "f(x.old, ::old, crate::old, self::old, super::old, new);"),
        ] {
            let rule = RuleKind::RenamePath { from, to };
            let plan = some(ok(apply_rule_to_file_in("path.rs", src, &rule, None, a)));
            assert_eq!(plan.rewritten.as_str(), expected);
        }
    }

    #[test]
    fn cooked_continuation_preserves_leading_spaces_in_rest() {
        let a = heap();
        for template in ["\"dir/\\\n  $rest\"", "\"dir/\\\r\n\t$rest\""] {
            let out = ok(expand_string_rest_template(template, "  β\"\\", a));
            assert_eq!(out.as_str(), "\"dir/  β\\\"\\\\\"");
        }
    }

    #[test]
    fn string_rest_is_escaped_once_even_in_raw_templates() {
        let a = heap();
        let src = r###"f(r##"dir/β"#\end"##, b"dir/x", "dir/y"suffix)"###;
        let rule = RuleKind::StringLiteral {
            match_kind: StringMatch::Prefix("dir/"),
            replace_expr: r##"g($rest, r#"$rest"#, "$rest_more")"##,
            skip_attrs: true,
        };
        let plan = some(ok(apply_rule_to_file_in("demo.rs", src, &rule, None, a)));
        assert_eq!(plan.matches.as_slice().len(), 1);
        assert_eq!(
            plan.rewritten.as_str(),
            r##"f(g("β\"#\\end", "β\"#\\end", "$rest_more"), b"dir/x", "dir/y"suffix)"##
        );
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
        let exact_plan = some(ok(apply_rule_to_file_in("src/paths.rs", src, &exact_rule, None, a)));
        assert_eq!(exact_plan.matches.as_slice().len(), 1);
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
        let prefix_plan = some(ok(apply_rule_to_file_in("src/paths.rs", src, &prefix_rule, None, a)));
        assert_eq!(prefix_plan.matches.as_slice().len(), 3);
        let prefix_out = prefix_plan.rewritten.as_str();
        assert!(prefix_out.contains("#![doc = \".acme/v2/toolchain\"]"));
        assert!(prefix_out.contains("#[doc = \".acme/v2/toolchain\"]"));
        assert!(prefix_out.contains("let tc = acme_paths::root_join(\"toolchain\");"));
        assert!(prefix_out.contains("let prof = acme_paths::root_join(\"profile.txt\");"));
        assert!(prefix_out.contains("let raw = acme_paths::root_join(\"store/index\");"));
    }

    #[test]
    fn imports_stay_after_trailing_comments_and_before_outer_docs() {
        let a = heap();
        for header in [
            "#!/bin/run\n#![cfg_attr(\n    test, no_std,\n)] // reason\n",
            "use x::Z; /* outer\n /* inner */ end */ // reason\n",
            "use x::Z; // reason\n",
        ] {
            let mut src = ok(String::try_from_str_in(header, a));
            ok(src.try_push_str("/// doc\nfn f() {}"));
            let (out, inserted) = ok(add_use_idempotent(src.as_str(), "a::B", a));
            assert!(inserted);
            assert_eq!(out.as_str().strip_prefix(header), Some("use a::B;\n/// doc\nfn f() {}"));
            assert!(!ok(add_use_idempotent(out.as_str(), "a::B", a)).1);
        }
    }

    #[test]
    fn grouped_self_aliases_are_distinct_imports() {
        let a = heap();
        let src = "use a::{b::{self as C, D}, z};";
        assert!(!ok(add_use_idempotent(src, "a::b as C", a)).1);
        for path in ["a::b", "a::b as Other", "a::z as C"] {
            assert!(!ok(has_top_level_use(src, path, a)));
        }
    }

    #[test]
    fn add_use_inserts_after_header_and_is_idempotent() {
        let a = heap();
        for malformed in ["a:b", "a b", "a::", "a::{b,,c}", "a as", "/* only */"] {
            assert_eq!(has_top_level_use("", malformed, a), Err(CodemodError::InvalidUsePath));
        }
        let grouped = "use a::{z::{C}, b::{self, C, D as Other}};";
        for path in ["a::b", "a::b::C", "a::z::C"] {
            assert!(ok(has_top_level_use(grouped, path, a)));
        }
        for path in ["a", "a::z", "a::b::D", "a::C"] {
            assert!(!ok(has_top_level_use(grouped, path, a)));
        }
        let src = "//! Module doc.\n#![no_std]\n\nfn run() {\n    let _ = Csr::new(a);\n}\n";
        let rule = RuleKind::TokenPattern {
            pattern: "Csr::new($x)",
            replace: "Lists::new($x)",
        };

        let first = some(ok(apply_rule_to_file_in("src/lib.rs", src, &rule, Some("blaze_own::Lists"), a)));
        assert!(first.added_use);
        assert_eq!(
            first.rewritten.as_str(),
            "//! Module doc.\n#![no_std]\n\nuse blaze_own::Lists;\n\nfn run() {\n    let _ = Lists::new(a);\n}\n"
        );

        // Already-imported file (both direct and grouped) does not duplicate `use`.
        let with_use = "#![no_std]\n\nuse blaze_own::{Alloc, Lists};\n\nfn run() { Csr::new(a); }\n";
        let second =
            some(ok(apply_rule_to_file_in("src/lib.rs", with_use, &rule, Some("blaze_own::Lists"), a)));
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
        let none = ok(apply_rule_to_file_in("src/clean.rs", no_match_src, &rule, Some("blaze_own::Lists"), a));
        assert!(none.is_none());

        let hit_src = "fn hit() { let _ = blaze_own::Csr::new(); }\n";
        let p1 = some(ok(apply_rule_to_file_in("src/hit.rs", hit_src, &rule, None, a)));
        let p2 = some(ok(apply_rule_to_file_in("src/hit.rs", hit_src, &rule, None, a)));
        assert_eq!(p1, p2);

        let plans = [p1];

        let mut text_out = String::new_in(a);
        ok(format_plan_text_into(&plans, false, &mut text_out));
        assert!(text_out.as_str().contains("src/hit.rs:1"));
        assert!(text_out.as_str().contains("  - fn hit() { let _ = blaze_own::Csr::new(); }"));
        assert!(text_out.as_str().contains("  + fn hit() { let _ = blaze_own::Lists::new(); }"));
        assert!(text_out.as_str().contains("dry-run: 1 match across 1 file (pass --apply to write)"));

        let mut json_out = String::new_in(a);
        ok(format_plan_json_into(&plans, true, &mut json_out));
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
        let toks = ok(tokenize_significant(call_src, a));
        let open_idx = some(toks
            .as_slice()
            .iter()
            .enumerate()
            .find_map(|(idx, t)| {
                (t.kind == TokenKind::OpenParen && idx > 0 && toks[idx - 1].text(call_src) == "invoke")
                    .then_some(idx)
            }));
        assert!(toks[open_idx].has_matching_close());

        let args = ok(split_delimited_args(toks.as_slice(), open_idx, a));
        assert_eq!(args.len(), 4);
        assert_eq!(args[0].text(call_src), "alpha");
        assert_eq!(args[1].text(call_src), "bar(1, 2)");
        assert_eq!(args[2].text(call_src), "[3, 4]");
        assert_eq!(args[3].text(call_src), "{ let x = 5; x }");

        // Empty arg list returns 0 args; non-delimiter index returns UnbalancedDelimiters.
        let empty_src = "fn empty() {}";
        let empty_toks = ok(tokenize_significant(empty_src, a));
        let empty_open = some(empty_toks
            .as_slice()
            .iter()
            .position(|t| t.kind == TokenKind::OpenParen));
        assert!(ok(split_delimited_args(empty_toks.as_slice(), empty_open, a)).is_empty());
        assert_eq!(
            split_delimited_args(empty_toks.as_slice(), 0, a).map(|_| ()),
            Err(CodemodError::UnbalancedDelimiters { token_index: 0 })
        );

        // `split_top_level_commas` with `track_angles = true` handles generic parameter lists.
        let gen_src = "fn poly<T: Map<u32, u64>, U>(x: T) {}";
        let gen_toks = ok(tokenize_significant(gen_src, a));
        let lt_idx = some(gen_toks.as_slice().iter().position(|t| t.kind == TokenKind::Lt));
        let paren_idx = some(gen_toks.as_slice().iter().position(|t| t.kind == TokenKind::OpenParen));
        let gen_params = ok(split_top_level_commas(gen_toks.as_slice(), lt_idx + 1, paren_idx - 1, true, a));
        assert_eq!(gen_params.len(), 2);
        assert_eq!(gen_params[0].text(gen_src), "T: Map<u32, u64>");
        assert_eq!(gen_params[1].text(gen_src), "U");

        // 2. `has_top_level_use` + `add_use_idempotent` + `find_use_insertion_point`.
        let mod_src = "//! Header\n#![no_std]\n\nfn main() {}\n";
        assert!(!ok(has_top_level_use(mod_src, "blaze_own::Vec", a)));
        let ins = find_use_insertion_point(mod_src);
        assert!(ins.offset > 0);
        let (with_use, inserted) = ok(add_use_idempotent(mod_src, "blaze_own::Vec", a));
        assert!(inserted);
        assert_eq!(
            with_use.as_str(),
            "//! Header\n#![no_std]\n\nuse blaze_own::Vec;\n\nfn main() {}\n"
        );
        assert!(ok(has_top_level_use(with_use.as_str(), "blaze_own::Vec", a)));
        let (again, inserted_again) =
            ok(add_use_idempotent(with_use.as_str(), "blaze_own::Vec", a));
        assert!(!inserted_again);
        assert_eq!(again.as_str(), with_use.as_str());

        // 3. `splice_span_edits` + `splice_borrowed_edits` + overlap refusal.
        let edits = [
            (args[0].byte_start, args[0].byte_end, "ctx, alpha"),
            (args[2].byte_start, args[2].byte_end, "[30, 40]"),
        ];
        let spliced = ok(splice_borrowed_edits(call_src, &edits, a));
        assert_eq!(
            spliced.as_str(),
            "fn demo() { invoke(ctx, alpha, bar(1, 2), [30, 40], { let x = 5; x }, ); }\n"
        );

        let owned_edits = [SpanEdit {
            byte_start: args[1].byte_start,
            byte_end: args[1].byte_end,
            replacement: ok(String::try_from_str_in("baz(9)", a)),
        }];
        let outcome = ok(splice_span_edits(call_src, &owned_edits, a));
        assert_eq!(outcome.hunks.as_slice().len(), 1);
        assert_eq!(outcome.hunks.as_slice().first().map(|hunk| hunk.line), Some(1));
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
        assert_eq!(ok(splice_borrowed_edits(src, &edits, a)).as_str(), expected);
        let owned = edits.map(|(byte_start, byte_end, text)| SpanEdit {
            byte_start,
            byte_end,
            replacement: ok(String::try_from_str_in(text, a)),
        });
        let outcome = ok(splice_span_edits(src, &owned, a));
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
    fn migration_preserves_docs_inside_dropped_allocator_arguments() {
        let src = "type T = HashSet<K, /** block */ /// line\r\nAlloc>;";
        let plan = some(ok(apply_migrate_using_alloc_in("items.rs", src, heap())));
        assert_eq!(plan.rewritten.as_str(), "type T = Set<K>/** block */ /// line\r\n;");
    }

    #[test]
    fn migration_recognizes_exact_allocator_prefixes() {
        let a = heap();
        for prefix in ["A", "B", "Frame", "Unmanaged"] {
            for (family, args, expected) in [
                ("Vec", "<'_, u32>", "Vec<u32>"),
                ("Box", "<'_, u32>", "Box<u32>"),
                ("String", "<'_>", "String"),
                ("Soa", "<'_, Columns>", "Soa<Columns>"),
            ] {
                let mut src = FixedString::<64>::new();
                for part in ["type Items = ", prefix, family, args, ";"] {
                    ok(core::fmt::Write::write_str(&mut src, part));
                }
                let plan = ok(apply_migrate_using_alloc_in("items.rs", src.as_str(), a));
                if prefix == "B" && family == "Soa" {
                    assert!(plan.is_none());
                } else {
                    let plan = some(plan);
                    assert_eq!(plan.matches.as_slice().len(), 1);
                    let rewritten = plan.rewritten.as_str()
                        .strip_prefix("type Items = ")
                        .and_then(|text| text.strip_suffix(';'));
                    assert_eq!(rewritten, Some(expected));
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
    items: CapVec<'_, CapBox<'_, CapString<'_>>>,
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
    let b = CapBox::new_in(42u32, alloc);
    b.drop_with(alloc);
    v.push_in(1, alloc);
    v.push_in(2, alloc);
    s.push_str_in("CapVec<'_, u8> inside string literal", alloc);
    let mut nested = CapVec::new_in(alloc);
    nested.push_in(CapString::from_str_in("hi", alloc), alloc);
    let _ = (v, s, nested);
}
"#;

        let rule = ok(builtin_rule("migrate-using-alloc"));
        ok(validate_rule(&rule, None, a));

        let plan1 = some(ok(apply_migrate_using_alloc_in("src/state.rs", src, a)));
        let plan2 = some(ok(apply_rule_to_file_in("src/state.rs", src, &rule, None, a)));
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
        assert!(out.contains("b.drop_with(alloc);"));
        assert!(out.contains("v.push(1);"));
        assert!(out.contains("v.push(2);"));
        assert!(out.contains("s.push_str(\"CapVec<'_, u8> inside string literal\");"));
        assert!(out.contains("let mut nested = Vec::new();"));
        assert!(out.contains("nested.push(String::from_str(\"hi\"));"));

        // Idempotence: running `migrate-using-alloc` a second time produces zero edits.
        let again = ok(apply_migrate_using_alloc_in("src/state.rs", out, a));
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

        let plan = some(ok(apply_migrate_using_alloc_in("src/state.rs", src, a)));
        let out = plan.rewritten.as_str();
        assert_eq!(out, expected);

        let again = ok(apply_migrate_using_alloc_in("src/state.rs", out, a));
        assert!(again.is_none(), "second pass must be a no-op (idempotent)");
    }
}
