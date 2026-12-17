//! Typed errors for human query parsing and LLM structured query decoding.
//!
//! Every error names the exact byte offset (for text queries) or dotted schema path
//! (for `blaze-tab` / `blaze-json` queries) and the rule that refused it.

use core::fmt;

use blaze_data::ShapeError;
use blaze_own::{AllocFailure, SharedAlloc, String as OwnString};

/// Typed error from [`crate::parse_query_str`], always carrying the exact byte offset.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ParseError {
    /// Input contained only whitespace.
    EmptyQuery,
    /// The parser could not allocate storage for the expression.
    AllocationFailed { offset: usize, source: AllocFailure },
    /// Expression nesting exceeded [`crate::MAX_PARSE_DEPTH`].
    TooDeep { offset: usize, max_depth: usize },
    /// A parser or expression work budget was exceeded.
    Limit { offset: usize, resource: &'static str, max: usize },
    /// A NUL byte cannot be part of a query or path.
    Nul { offset: usize },
    /// Opening `(` had no matching `)`.
    UnclosedParen { open_offset: usize },
    /// Closing `)` had no matching `(`.
    UnexpectedCloseParen { offset: usize },
    /// Empty parentheses `()` with no expression inside.
    EmptyGroup { offset: usize },
    /// Opening `"` had no closing `"`.
    UnterminatedQuote { start_offset: usize },
    /// Empty quoted phrase `""`.
    EmptyPhrase { offset: usize },
    /// Opening `/` regex had no closing `/`.
    UnterminatedRegex { start_offset: usize },
    /// Empty regex `//`.
    EmptyRegex { offset: usize },
    /// Unknown regex flag after closing `/` (only `i` is supported).
    InvalidRegexFlag { offset: usize, flag: char },
    /// Expected an expression (e.g. after `!`, `-`, `NOT`, `AND`, `OR`, `|`).
    ExpectedExpr { offset: usize },
    /// Field prefix (e.g. `fn:`) had no value.
    ExpectedFieldValue { offset: usize, field: &'static str },
    /// `NEAR/N` requires a term or phrase on both sides.
    ExpectedTermAfterNear { offset: usize },
    /// `NEAR/N` or `"..."~N` had an invalid or out-of-range slop count (`u16`).
    InvalidNearSlop { offset: usize },
    /// Fuzzy suffix `~N` had an invalid edit distance (`u8`).
    InvalidFuzzyDist { offset: usize },
    /// Boost suffix `^N` was missing, non-numeric, non-finite, or `<= 0`.
    InvalidBoost { offset: usize },
    /// Range expression (for `size:`, `mtime:`, `depth:`, `duration:`, `res:`, `width:`, `height:`, `pages:`) was malformed.
    InvalidRange { offset: usize, field: &'static str, reason: &'static str },
    /// `kind:` value was not one of the known [`crate::FileKind`] names.
    InvalidFileKind { offset: usize },
    /// Binary operator appeared without a left-hand operand.
    UnexpectedOperator { offset: usize, op: &'static str },
    /// Unexpected trailing token after a complete expression.
    UnexpectedTrailing { offset: usize },
}

impl ParseError {
    /// Byte offset inside the query string where the error occurred.
    #[inline]
    pub const fn offset(&self) -> usize {
        match *self {
            Self::EmptyQuery => 0,
            Self::AllocationFailed { offset, .. }
            | Self::TooDeep { offset, .. }
            | Self::Limit { offset, .. }
            | Self::Nul { offset }
            | Self::UnexpectedCloseParen { offset }
            | Self::EmptyGroup { offset }
            | Self::EmptyPhrase { offset }
            | Self::EmptyRegex { offset }
            | Self::InvalidRegexFlag { offset, .. }
            | Self::ExpectedExpr { offset }
            | Self::ExpectedFieldValue { offset, .. }
            | Self::ExpectedTermAfterNear { offset }
            | Self::InvalidNearSlop { offset }
            | Self::InvalidFuzzyDist { offset }
            | Self::InvalidBoost { offset }
            | Self::InvalidRange { offset, .. }
            | Self::InvalidFileKind { offset }
            | Self::UnexpectedOperator { offset, .. }
            | Self::UnexpectedTrailing { offset } => offset,
            Self::UnclosedParen { open_offset } => open_offset,
            Self::UnterminatedQuote { start_offset } | Self::UnterminatedRegex { start_offset } => {
                start_offset
            }
        }
    }
}

impl fmt::Display for ParseError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::EmptyQuery => f.write_str("query is empty"),
            Self::Limit { offset, resource, max } => {
                write!(f, "at byte {offset}: maximum {resource} exceeded (limit {max})")
            }
            Self::Nul { offset } => write!(f, "at byte {offset}: NUL in query"),
            Self::AllocationFailed { offset, source } => {
                write!(f, "at byte {offset}: failed to allocate query storage: {source}")
            }
            Self::TooDeep { offset, max_depth } => {
                write!(f, "at byte {offset}: expression nesting exceeds maximum depth {max_depth}")
            }
            Self::UnclosedParen { open_offset } => {
                write!(f, "at byte {open_offset}: unclosed '(' (expected matching ')')")
            }
            Self::UnexpectedCloseParen { offset } => {
                write!(f, "at byte {offset}: unexpected ')' without matching '('")
            }
            Self::EmptyGroup { offset } => write!(f, "at byte {offset}: empty group '()'"),
            Self::UnterminatedQuote { start_offset } => {
                write!(f, "at byte {start_offset}: unterminated quoted phrase")
            }
            Self::EmptyPhrase { offset } => write!(f, "at byte {offset}: empty quoted phrase"),
            Self::UnterminatedRegex { start_offset } => {
                write!(f, "at byte {start_offset}: unterminated regex literal '/'")
            }
            Self::EmptyRegex { offset } => write!(f, "at byte {offset}: empty regex literal '//'"),
            Self::InvalidRegexFlag { offset, flag } => {
                write!(f, "at byte {offset}: unknown regex flag '{flag}' (supported: 'i')")
            }
            Self::ExpectedExpr { offset } => write!(f, "at byte {offset}: expected an expression"),
            Self::ExpectedFieldValue { offset, field } => {
                write!(f, "at byte {offset}: expected value after field prefix '{field}:'")
            }
            Self::ExpectedTermAfterNear { offset } => {
                write!(f, "at byte {offset}: NEAR operator requires a term or phrase operand")
            }
            Self::InvalidNearSlop { offset } => {
                write!(f, "at byte {offset}: invalid proximity slop (expected 0..=65535)")
            }
            Self::InvalidFuzzyDist { offset } => {
                write!(f, "at byte {offset}: invalid fuzzy edit distance (expected 0..=255)")
            }
            Self::InvalidBoost { offset } => {
                write!(f, "at byte {offset}: invalid boost weight (expected finite number > 0)")
            }
            Self::InvalidRange { offset, field, reason } => {
                write!(f, "at byte {offset}: invalid range for '{field}:' ({reason})")
            }
            Self::InvalidFileKind { offset } => {
                write!(
                    f,
                    "at byte {offset}: unknown file kind (expected one of code, doc, pdf, video, image, audio, config, dir, file)"
                )
            }
            Self::UnexpectedOperator { offset, op } => {
                write!(f, "at byte {offset}: unexpected operator '{op}' without left operand")
            }
            Self::UnexpectedTrailing { offset } => {
                write!(f, "at byte {offset}: unexpected trailing token")
            }
        }
    }
}

impl core::error::Error for ParseError {}

/// Owned `SharedAlloc`-backed copy of a `blaze-tab` syntax error (keeps `SchemaError` `Send + Sync`).
#[derive(Debug)]
pub struct TabSyntaxError<'a> {
    pub at: usize,
    pub line: usize,
    pub col: usize,
    pub path: OwnString<SharedAlloc<'a>>,
    pub what: blaze_tab::What,
}

impl fmt::Display for TabSyntaxError<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.path.is_empty() {
            write!(f, "at byte {} ({}:{}): {}", self.at, self.line, self.col, self.what)
        } else {
            write!(
                f,
                "at byte {} ({}:{}, {}): {}",
                self.at,
                self.line,
                self.col,
                self.path.as_str(),
                self.what
            )
        }
    }
}

/// Typed error from [`crate::parse_query_tab`], [`crate::parse_query_json`], or [`crate::parse_query_value`].
#[derive(Debug)]
pub enum SchemaError<'a> {
    /// A structured value or expanded branch exceeded the query budget.
    Limit { resource: &'static str, max: usize },
    /// NUL in decoded text or a map key.
    Nul,
    /// Building the decoded expression failed.
    Allocation(AllocFailure),
    /// Input was not valid `blaze-tab`.
    Tab(TabSyntaxError<'a>),
    /// Input was not valid RFC 8259 JSON.
    Json(blaze_json::Error),
    /// Decoded `Value` violated strict schema rules (unknown key, wrong type, out of range).
    Shape(ShapeError<SharedAlloc<'a>>),
    /// An embedded expression or range string inside a schema field failed to parse.
    Expr { path: OwnString<SharedAlloc<'a>>, error: ParseError },
    /// Structured query object contained no search predicates.
    EmptyQuery,
}

impl fmt::Display for SchemaError<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Allocation(err) => write!(f, "query schema allocation failed: {err}"),
            Self::Limit { resource, max } => write!(f, "maximum {resource} exceeded (limit {max})"),
            Self::Nul => f.write_str("NUL in structured query"),
            Self::Tab(err) => write!(f, "blaze-tab syntax error: {err}"),
            Self::Json(err) => write!(f, "JSON syntax error: {err}"),
            Self::Shape(err) => write!(f, "query schema error: {err}"),
            Self::Expr { path, error } => {
                if path.is_empty() {
                    write!(f, "query expression error: {error}")
                } else {
                    write!(f, "{}: {error}", path.as_str())
                }
            }
            Self::EmptyQuery => f.write_str("structured query specifies no search predicates"),
        }
    }
}

impl core::error::Error for SchemaError<'_> {}
