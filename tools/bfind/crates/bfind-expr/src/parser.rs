//! Human + power-user recursive-descent query parser (`parse_query_str`).
//!
//! Full operator precedence (lowest to highest):
//! 1. Disjunction: `OR`, `|`
//! 2. Conjunction: explicit `AND`, or implicit whitespace juxtaposition
//! 3. Proximity: `NEAR/N`, `NEAR` (combines adjacent terms/phrases into a sloppy [`QueryExpr::Phrase`])
//! 4. Prefix negation: `!`, `-`, `NOT`
//! 5. Grouping, field prefixes, ranges, similarity, phrases, regexes, fuzzy, boosts:
//!    `(expr)`, `fn:`, `sym:`, `ext:`, `kind:`, `size:`, `mtime:`, `depth:`, `duration:`,
//!    `res:`, `width:`, `height:`, `pages:`, `similar:`, `"..."~N`, `~fuzzy`, `word~N`, `/regex/i`, `^boost`.
//!
//! Pure `#![no_std]`, `#![blaze::sans_io]`, zero `unsafe`, zero manual indexed slice loops,
//! bounded recursion depth ([`MAX_PARSE_DEPTH`]).

use crate::GuardedVec;
use blaze_own::cap::BrandedVec;
use blaze_own::{Box as OwnBox, BrandedAlloc, LinearGuard, SharedAlloc, String as OwnString};

use crate::ast::{
    DEFAULT_FUZZY_DIST, DEFAULT_NEAR_SLOP, FieldKind, FileKind, QueryExpr,
};
use crate::error::ParseError;
use crate::range::{
    RangeFilter, parse_depth_range, parse_dimension_range, parse_duration_range, parse_mtime_range,
    parse_pages_range, parse_resolution_range, parse_size_range,
};

/// Maximum expression nesting depth (rule 18: bounded progress).
pub const MAX_PARSE_DEPTH: usize = 32;
/// Maximum size of a query before decoding or allocating.
pub const MAX_QUERY_BYTES: usize = 64 * 1024;
/// Count operators, delimiters, modifiers and operands before normalization.
pub const MAX_QUERY_TOKENS: usize = 4096;
/// Maximum size of a normalized expression, including phrase words.
pub const MAX_EXPR_NODES: usize = 1024;

/// Common input contract for both query grammars.
pub fn check_query_input(input: &str) -> Result<(), ParseError> {
    if input.len() > MAX_QUERY_BYTES {
        return Err(ParseError::Limit {
            offset: input.floor_char_boundary(MAX_QUERY_BYTES),
            resource: "query bytes",
            max: MAX_QUERY_BYTES,
        });
    }
    if let Some(offset) = input.find('\0') {
        return Err(ParseError::Nul { offset });
    }
    Ok(())
}

// A quoted token can contain many separately allocated words. Include the
// phrase node itself before asking try_phrase to allocate any of them.
pub(crate) fn check_phrase(text: &str, offset: usize) -> Result<(), ParseError> {
    if text.split_ascii_whitespace().nth(MAX_EXPR_NODES - 1).is_some() {
        return Err(ParseError::Limit { offset, resource: "expression nodes", max: MAX_EXPR_NODES });
    }
    Ok(())
}

/// Parses a human or power-user query string into a normalized [`QueryExpr`].
pub fn parse_query_str<'a>(input: &str, alloc: SharedAlloc<'a>) -> Result<QueryExpr<'a>, ParseError> {
    check_query_input(input)?;
    let mut parser = Parser::new(input, alloc);
    parser.skip_ws();
    if parser.is_eof() {
        return Err(ParseError::EmptyQuery);
    }
    let expr = parser.parse_or(0)?;
    parser.skip_ws();
    if !parser.is_eof() {
        let offset = parser.offset();
        if parser.peek_char() == Some(')') {
            return Err(ParseError::UnexpectedCloseParen { offset });
        }
        return Err(ParseError::UnexpectedTrailing { offset });
    }
    expr.validate()?;
    Ok(expr)
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum RangePrefix {
    Size,
    Mtime,
    Depth,
    Duration,
    Resolution,
    Width,
    Height,
    Pages,
}

impl RangePrefix {
    fn parse(prefix: &str) -> Option<Self> {
        if prefix.eq_ignore_ascii_case("size") {
            Some(Self::Size)
        } else if prefix.eq_ignore_ascii_case("mtime") || prefix.eq_ignore_ascii_case("modified") {
            Some(Self::Mtime)
        } else if prefix.eq_ignore_ascii_case("depth") {
            Some(Self::Depth)
        } else if prefix.eq_ignore_ascii_case("duration") || prefix.eq_ignore_ascii_case("dur") {
            Some(Self::Duration)
        } else if prefix.eq_ignore_ascii_case("res") || prefix.eq_ignore_ascii_case("resolution") {
            Some(Self::Resolution)
        } else if prefix.eq_ignore_ascii_case("width") {
            Some(Self::Width)
        } else if prefix.eq_ignore_ascii_case("height") {
            Some(Self::Height)
        } else if prefix.eq_ignore_ascii_case("pages") || prefix.eq_ignore_ascii_case("page") {
            Some(Self::Pages)
        } else {
            None
        }
    }

    const fn as_str(self) -> &'static str {
        match self {
            Self::Size => "size",
            Self::Mtime => "mtime",
            Self::Depth => "depth",
            Self::Duration => "duration",
            Self::Resolution => "res",
            Self::Width => "width",
            Self::Height => "height",
            Self::Pages => "pages",
        }
    }
}

enum ColonPrefix {
    Field(FieldKind),
    Range(RangePrefix),
    Similar,
}

struct Parser<'t, 'a> {
    total_len: usize,
    tokens_left: usize,
    rest: &'t str,
    alloc: SharedAlloc<'a>,
}

impl<'t, 'a> Parser<'t, 'a> {
    fn new(input: &'t str, alloc: SharedAlloc<'a>) -> Self {
        Self { total_len: input.len(), tokens_left: MAX_QUERY_TOKENS, rest: input, alloc }
    }

    fn token(&mut self, offset: usize) -> Result<(), ParseError> {
        self.tokens_left = self.tokens_left.checked_sub(1).ok_or(ParseError::Limit {
            offset,
            resource: "tokens",
            max: MAX_QUERY_TOKENS,
        })?;
        Ok(())
    }

    #[inline]
    fn offset(&self) -> usize {
        self.total_len - self.rest.len()
    }

    #[inline]
    fn is_eof(&self) -> bool {
        self.rest.is_empty()
    }

    #[inline]
    fn peek_char(&self) -> Option<char> {
        self.rest.chars().next()
    }

    #[inline]
    fn skip_ws(&mut self) {
        self.rest = self.rest.trim_start_matches(|c: char| c.is_ascii_whitespace());
    }

    fn advance_char(&mut self) -> Option<char> {
        let mut chars = self.rest.chars();
        let ch = chars.next()?;
        self.rest = chars.as_str();
        Some(ch)
    }

    fn take_while(&mut self, mut pred: impl FnMut(char) -> bool) -> &'t str {
        let (head, tail) = self
            .rest
            .find(|ch| !pred(ch))
            .and_then(|end| self.rest.split_at_checked(end))
            .unwrap_or((self.rest, ""));
        self.rest = tail;
        head
    }

    /// Checks whether `rest` starts with exact keyword `kw` followed by a token boundary.
    fn consume_keyword(&mut self, kw: &str) -> bool {
        if let Some(after) = self.rest.strip_prefix(kw) {
            let boundary = after.chars().next().map_or(true, is_keyword_boundary);
            if boundary {
                self.rest = after;
                return true;
            }
        }
        false
    }

    /// Peeks whether `rest` starts with `OR` keyword (uppercase) or `|`.
    fn peek_is_or(&self) -> bool {
        if self.rest.starts_with('|') {
            return true;
        }
        if let Some(after) = self.rest.strip_prefix("OR") {
            return after.chars().next().map_or(true, is_keyword_boundary);
        }
        false
    }

    /// Consumes `OR` or `|`, returning true if consumed.
    fn consume_or(&mut self) -> bool {
        if let Some(after) = self.rest.strip_prefix('|') {
            self.rest = after;
            return true;
        }
        self.consume_keyword("OR")
    }

    /// Consumes explicit `AND` keyword.
    fn consume_and(&mut self) -> bool {
        self.consume_keyword("AND")
    }

    /// Attempts to consume `NEAR/N` (case-insensitive) or uppercase `NEAR`.
    fn consume_near(&mut self) -> Result<Option<u16>, ParseError> {
        let start_offset = self.offset();
        let (head, tail) = self.rest
            .find(is_keyword_boundary)
            .and_then(|end| self.rest.split_at_checked(end))
            .unwrap_or((self.rest, ""));
        if head == "NEAR" {
            self.rest = tail;
            return Ok(Some(DEFAULT_NEAR_SLOP));
        }
        if let Some((prefix, digits)) = head.split_once('/') {
            if prefix.eq_ignore_ascii_case("NEAR") {
                let slop = parse_u16_strict(digits)
                    .ok_or(ParseError::InvalidNearSlop { offset: start_offset + prefix.len() + 1 })?;
                self.rest = tail;
                return Ok(Some(slop));
            }
        }
        Ok(None)
    }

    fn check_depth(&self, depth: usize, offset: usize) -> Result<(), ParseError> {
        if depth >= MAX_PARSE_DEPTH {
            return Err(ParseError::TooDeep { offset, max_depth: MAX_PARSE_DEPTH });
        }
        Ok(())
    }

    /// Precedence 1: `and_expr (('OR' | '|') and_expr)*`
    fn parse_or(&mut self, depth: usize) -> Result<QueryExpr<'a>, ParseError> {
        let offset = self.offset();
        let first = self.parse_and(depth)?;
        let mut branches = GuardedVec::new_in(self.alloc);
        branches.try_push(first).map_err(|err| ParseError::AllocationFailed { offset, source: err.why })?;

        loop {
            self.skip_ws();
            let operator = self.offset();
            if !self.consume_or() {
                break;
            }
            self.token(operator)?;
            self.skip_ws();
            if self.is_eof() || self.peek_char() == Some(')') {
                return Err(ParseError::ExpectedExpr { offset: self.offset() });
            }
            let item_offset = self.offset();
            let rhs = self.parse_and(depth)?;
            branches.try_push(rhs).map_err(|err| ParseError::AllocationFailed { offset: item_offset, source: err.why })?;
        }

        QueryExpr::try_or(branches, self.alloc).map_err(|source| ParseError::AllocationFailed { offset, source })
    }

    /// Precedence 2: `near_expr (['AND'] near_expr)*`
    fn parse_and(&mut self, depth: usize) -> Result<QueryExpr<'a>, ParseError> {
        let offset = self.offset();
        let first = self.parse_near(depth)?;
        let mut items = GuardedVec::new_in(self.alloc);
        items.try_push(first).map_err(|err| ParseError::AllocationFailed { offset, source: err.why })?;

        loop {
            self.skip_ws();
            if self.is_eof() || self.peek_char() == Some(')') || self.peek_is_or() {
                break;
            }
            let operator = self.offset();
            if self.consume_and() {
                self.token(operator)?;
                self.skip_ws();
                if self.is_eof() || self.peek_char() == Some(')') || self.peek_is_or() {
                    return Err(ParseError::ExpectedExpr { offset: self.offset() });
                }
            }
            let item_offset = self.offset();
            let next = self.parse_near(depth)?;
            items.try_push(next).map_err(|err| ParseError::AllocationFailed { offset: item_offset, source: err.why })?;
        }

        QueryExpr::try_and(items, self.alloc).map_err(|source| ParseError::AllocationFailed { offset, source })
    }

    /// Precedence 3: `unary_expr (('NEAR/N' | 'NEAR') unary_expr)*`
    fn parse_near(&mut self, depth: usize) -> Result<QueryExpr<'a>, ParseError> {
        let mut lhs = self.parse_unary(depth)?;

        loop {
            self.skip_ws();
            let near_offset = self.offset();
            let Some(slop) = self.consume_near()? else {
                break;
            };
            self.token(near_offset)?;
            self.skip_ws();
            if self.is_eof() || self.peek_char() == Some(')') || self.peek_is_or() {
                return Err(ParseError::ExpectedTermAfterNear { offset: self.offset() });
            }
            let rhs = self.parse_unary(depth)?;
            lhs = merge_near_operands(lhs, rhs, slop, near_offset, self.alloc)?;
        }

        Ok(lhs)
    }

    /// Precedence 4: `('!' | '-' | 'NOT') unary_expr | primary_expr`
    fn parse_unary(&mut self, depth: usize) -> Result<QueryExpr<'a>, ParseError> {
        self.skip_ws();
        let offset = self.offset();
        self.token(offset)?;

        let symbol = self.rest.starts_with('!') || self.rest.starts_with('-');
        if symbol || self.consume_keyword("NOT") {
            if symbol {
                self.advance_char().ok_or(ParseError::ExpectedExpr { offset })?;
            }
            self.check_depth(depth, offset)?;
            self.skip_ws();
            if self.is_eof() || self.peek_char() == Some(')') || self.peek_is_or() {
                return Err(ParseError::ExpectedExpr { offset: self.offset() });
            }
            let inner = self.parse_unary(depth + 1)?;
            let inner = OwnBox::try_new_in(inner, self.alloc)
                .map_err(|err| ParseError::AllocationFailed { offset, source: err.why })?;
            return Ok(QueryExpr::Not(inner));
        }

        self.parse_primary(depth)
    }

    /// Precedence 5: grouping, phrases, regexes, prefix fuzzy, field/range/similar prefixes, terms.
    fn parse_primary(&mut self, depth: usize) -> Result<QueryExpr<'a>, ParseError> {
        self.skip_ws();
        let offset = self.offset();

        let Some(ch) = self.peek_char() else {
            return Err(ParseError::ExpectedExpr { offset });
        };

        match ch {
            ')' => Err(ParseError::UnexpectedCloseParen { offset }),
            '|' => Err(ParseError::UnexpectedOperator { offset, op: "|" }),
            '(' => self.parse_group(depth),
            '"' => self.parse_quoted_phrase(),
            '/' => self.parse_regex(),
            '~' => self.parse_prefix_fuzzy(),
            _ => {
                if self.consume_keyword("OR") {
                    return Err(ParseError::UnexpectedOperator { offset, op: "OR" });
                }
                if self.consume_keyword("AND") {
                    return Err(ParseError::UnexpectedOperator { offset, op: "AND" });
                }
                self.parse_word_or_prefixed(depth)
            }
        }
    }

    fn parse_group(&mut self, depth: usize) -> Result<QueryExpr<'a>, ParseError> {
        let open_offset = self.offset();
        self.check_depth(depth, open_offset)?;
        self.rest = self.rest.strip_prefix('(').ok_or(ParseError::ExpectedExpr { offset: open_offset })?;
        self.skip_ws();
        if self.peek_char() == Some(')') {
            return Err(ParseError::EmptyGroup { offset: open_offset });
        }
        if self.is_eof() {
            return Err(ParseError::UnclosedParen { open_offset });
        }
        let mut inner = self.parse_or(depth + 1)?;
        self.skip_ws();
        self.token(self.offset())?;
        self.rest = self.rest.strip_prefix(')').ok_or(ParseError::UnclosedParen { open_offset })?;

        // Optional trailing boost on a group: `(insta OR story)^2.5`.
        if let Some(boost) = self.try_parse_boost_suffix()? {
            // The parser owns this subtree. Validate products and DNF together
            // at the root, where enclosing negations determine the polarity.
            inner.scale_inner(boost);
        }

        Ok(inner)
    }

    // Borrow ordinary literals directly. Only escaped literals need scratch
    // storage, which stays inside this allocation brand on every exit.
    fn quoted_text<T>(
        &mut self,
        finish: impl FnOnce(&mut Self, &str) -> Result<T, ParseError>,
    ) -> Result<T, ParseError> {
        let start_offset = self.offset();
        let unclosed = ParseError::UnterminatedQuote { start_offset };
        self.rest = self.rest.strip_prefix('"').ok_or(unclosed)?;
        BrandedAlloc::scope(self.alloc, |cx| {
            let mut decoded = LinearGuard::new(BrandedVec::new(), |v| v.free(cx));
            let allocation_failed = |source| ParseError::AllocationFailed { offset: start_offset, source };
            loop {
                let chunk = self.take_while(|ch| ch != '"' && ch != '\\');
                let delimiter = self.advance_char().ok_or(unclosed)?;
                if delimiter == '"' && decoded.is_empty() {
                    return finish(self, chunk);
                }
                decoded.try_extend_from_slice(cx, chunk.as_bytes()).map_err(allocation_failed)?;
                if delimiter == '"' {
                    // Both chunks and escaped scalars were appended as whole UTF-8 strings.
                    let text = core::str::from_utf8(decoded.as_slice())
                        .map_err(|err| ParseError::ExpectedExpr { offset: start_offset + err.valid_up_to() })?;
                    return finish(self, text);
                }
                let escaped = self.advance_char().ok_or(unclosed)?;
                let mut bytes = [0; 4];
                decoded.try_extend_from_slice(cx, escaped.encode_utf8(&mut bytes).as_bytes())
                    .map_err(allocation_failed)?;
            }
        })
    }

    fn parse_quoted_phrase(&mut self) -> Result<QueryExpr<'a>, ParseError> {
        let start_offset = self.offset();
        self.quoted_text(|parser, text| parser.phrase_suffix(text, start_offset))
    }

    fn phrase_suffix(&mut self, text: &str, start_offset: usize) -> Result<QueryExpr<'a>, ParseError> {
        if text.trim().is_empty() {
            return Err(ParseError::EmptyPhrase { offset: start_offset });
        }

        let mut max_slop: u16 = 0;
        let mut boost: f32 = 1.0;

        // Accept `~slop` and `^boost` in either order immediately after the closing quote.
        for _ in 0..2 {
            if let Some(after_tilde) = self.rest.strip_prefix('~') {
                let slop_offset = self.offset() + 1;
                self.token(self.offset())?;
                self.rest = after_tilde;
                let digits = self.take_while(|c| c.is_ascii_digit());
                if digits.is_empty() {
                    max_slop = DEFAULT_NEAR_SLOP;
                } else {
                    max_slop = parse_u16_strict(digits)
                        .ok_or(ParseError::InvalidNearSlop { offset: slop_offset })?;
                }
            } else if let Some(b) = self.try_parse_boost_suffix()? {
                boost = b;
            } else {
                break;
            }
        }

        check_phrase(text, start_offset)?;
        QueryExpr::try_phrase(text, max_slop, boost, self.alloc)
            .map_err(|source| ParseError::AllocationFailed { offset: start_offset, source })
    }

    fn parse_regex(&mut self) -> Result<QueryExpr<'a>, ParseError> {
        let start_offset = self.offset();
        self.rest = self.rest.strip_prefix('/').ok_or(ParseError::UnterminatedRegex { start_offset })?;

        let allocation_failed = |source| ParseError::AllocationFailed { offset: start_offset, source };
        let mut pattern = OwnString::new_in(self.alloc);
        let mut escaped = false;
        loop {
            let ch = self.advance_char().ok_or(ParseError::UnterminatedRegex { start_offset })?;
            if escaped {
                if ch != '/' {
                    pattern.try_push('\\').map_err(allocation_failed)?;
                }
                pattern.try_push(ch).map_err(allocation_failed)?;
                escaped = false;
            } else if ch == '\\' {
                escaped = true;
            } else if ch == '/' {
                break;
            } else {
                pattern.try_push(ch).map_err(allocation_failed)?;
            }
        }

        if pattern.is_empty() {
            return Err(ParseError::EmptyRegex { offset: start_offset });
        }

        let mut case_insensitive = false;
        let flags_offset = self.offset();
        let flags = self.take_while(|c| c.is_ascii_alphabetic());
        for (rel_idx, flag) in flags.char_indices() {
            match flag {
                'i' => case_insensitive = true,
                other => {
                    return Err(ParseError::InvalidRegexFlag {
                        offset: flags_offset + rel_idx,
                        flag: other,
                    });
                }
            }
        }

        Ok(QueryExpr::Regex { pattern, case_insensitive })
    }

    fn parse_prefix_fuzzy(&mut self) -> Result<QueryExpr<'a>, ParseError> {
        let start_offset = self.offset();
        self.rest = self.rest.strip_prefix('~').ok_or(ParseError::ExpectedExpr { offset: start_offset })?;
        self.token(self.offset())?;
        let word = self.take_while(is_term_char);
        if word.is_empty() {
            return Err(ParseError::ExpectedExpr { offset: start_offset });
        }
        let (extra_fuzzy, boost) = self.parse_term_modifiers()?;
        let dist = extra_fuzzy.unwrap_or(DEFAULT_FUZZY_DIST);
        QueryExpr::try_term(word, dist, boost, self.alloc)
            .map_err(|source| ParseError::AllocationFailed { offset: start_offset, source })
    }

    /// Parses either a prefixed operator (`field:...`, `size:...`, `similar:...`) or a plain term.
    fn parse_word_or_prefixed(&mut self, depth: usize) -> Result<QueryExpr<'a>, ParseError> {
        // Inspect whether `rest` begins with `<alpha_ident>:` (single colon, NOT `::`).
        if let Some((prefix, after_colon)) = self.peek_single_colon_prefix() {
            if let Some(kind) = classify_colon_prefix(prefix) {
                self.rest = after_colon;
                self.token(self.offset())?;
                return match kind {
                    ColonPrefix::Field(field) => self.parse_field_expr(field, depth),
                    ColonPrefix::Range(range_kind) => self.parse_range_expr(range_kind),
                    ColonPrefix::Similar => self.parse_similar_expr(),
                };
            }
        }

        let start_offset = self.offset();
        let word = self.take_while(is_term_char);
        if word.is_empty() {
            return Err(ParseError::ExpectedExpr { offset: start_offset });
        }
        let (fuzzy_opt, boost) = self.parse_term_modifiers()?;
        QueryExpr::try_term(word, fuzzy_opt.unwrap_or(0), boost, self.alloc)
            .map_err(|source| ParseError::AllocationFailed { offset: start_offset, source })
    }

    fn peek_single_colon_prefix(&self) -> Option<(&'t str, &'t str)> {
        let colon_idx = self
            .rest
            .char_indices()
            .take_while(|&(_, ch)| ch.is_ascii_alphabetic() || ch == '_' || ch == ':')
            .find(|&(_, ch)| ch == ':')
            .map(|(idx, _)| idx)?;

        if colon_idx == 0 {
            return None;
        }
        let (prefix, rest) = self.rest.split_at_checked(colon_idx)?;
        let after = rest.strip_prefix(':')?;
        // Double colon `std::fmt` is a Rust path term, not a field prefix!
        if after.starts_with(':') {
            return None;
        }
        Some((prefix, after))
    }

    fn parse_field_expr(&mut self, field: FieldKind, depth: usize) -> Result<QueryExpr<'a>, ParseError> {
        let val_offset = self.offset();
        self.check_depth(depth, val_offset)?;

        let Some(ch) = self.peek_char() else {
            return Err(ParseError::ExpectedFieldValue { offset: val_offset, field: field.as_str() });
        };
        if ch.is_ascii_whitespace() || ch == ')' || ch == '|' {
            return Err(ParseError::ExpectedFieldValue { offset: val_offset, field: field.as_str() });
        }

        let inner = match ch {
            '(' => self.parse_group(depth + 1)?,
            '"' => self.parse_quoted_phrase()?,
            '/' => self.parse_regex()?,
            '~' => self.parse_prefix_fuzzy()?,
            _ => self.parse_field_atom_or_csv(field, val_offset)?,
        };

        let validated_inner = if field == FieldKind::Kind {
            validate_and_normalize_kind_expr(inner, val_offset, self.alloc)?
        } else {
            inner
        };

        let inner = OwnBox::try_new_in(validated_inner, self.alloc)
            .map_err(|err| ParseError::AllocationFailed { offset: val_offset, source: err.why })?;
        Ok(QueryExpr::Field { field, inner })
    }

    /// Parses a single field value or comma-separated OR list (`ext:rs,ts`, `kind:video,image`).
    fn parse_field_atom_or_csv(
        &mut self,
        field: FieldKind,
        val_offset: usize,
    ) -> Result<QueryExpr<'a>, ParseError> {
        let mut alts = GuardedVec::new_in(self.alloc);
        loop {
            let item_offset = self.offset();
            let raw_word = self.take_while(is_field_value_char);
            let cleaned = if field == FieldKind::Ext {
                raw_word.trim_start_matches('.')
            } else {
                raw_word
            };
            if cleaned.is_empty() {
                return Err(ParseError::ExpectedFieldValue {
                    offset: item_offset,
                    field: field.as_str(),
                });
            }
            let (fuzzy_opt, boost) = self.parse_term_modifiers()?;
            let allocation_failed = |source| ParseError::AllocationFailed { offset: item_offset, source };
            let term = QueryExpr::try_term(cleaned, fuzzy_opt.unwrap_or(0), boost, self.alloc)
                .map_err(allocation_failed)?;
            alts.try_push(term).map_err(|err| allocation_failed(err.why))?;

            if let Some(after_comma) = self.rest.strip_prefix(',') {
                self.token(self.offset())?;
                self.rest = after_comma;
                self.token(self.offset())?;
                if self.is_eof() || self.peek_char().is_some_and(|c| c.is_ascii_whitespace() || c == ')' || c == '|') {
                    return Err(ParseError::ExpectedFieldValue {
                        offset: self.offset(),
                        field: field.as_str(),
                    });
                }
            } else {
                break;
            }
        }
        if alts.is_empty() {
            return Err(ParseError::ExpectedFieldValue { offset: val_offset, field: field.as_str() });
        }
        QueryExpr::try_or(alts, self.alloc)
            .map_err(|source| ParseError::AllocationFailed { offset: val_offset, source })
    }

    fn parse_range_expr(&mut self, kind: RangePrefix) -> Result<QueryExpr<'a>, ParseError> {
        let val_offset = self.offset();
        let raw = self.take_while(is_range_value_char);
        if raw.is_empty() {
            return Err(ParseError::ExpectedFieldValue { offset: val_offset, field: kind.as_str() });
        }
        let filter = match kind {
            RangePrefix::Size => RangeFilter::Size(parse_size_range(raw, val_offset)?),
            RangePrefix::Mtime => RangeFilter::Mtime(parse_mtime_range(raw, val_offset)?),
            RangePrefix::Depth => RangeFilter::Depth(parse_depth_range(raw, val_offset)?),
            RangePrefix::Duration => RangeFilter::Duration(parse_duration_range(raw, val_offset)?),
            RangePrefix::Resolution => RangeFilter::Resolution(parse_resolution_range(raw, val_offset)?),
            RangePrefix::Width => RangeFilter::Width(parse_dimension_range(raw, val_offset, "width")?),
            RangePrefix::Height => RangeFilter::Height(parse_dimension_range(raw, val_offset, "height")?),
            RangePrefix::Pages => RangeFilter::Pages(parse_pages_range(raw, val_offset)?),
        };
        Ok(QueryExpr::Range(filter))
    }

    fn parse_similar_expr(&mut self) -> Result<QueryExpr<'a>, ParseError> {
        let val_offset = self.offset();
        if self.peek_char() == Some('"') {
            return self.quoted_text(|parser, text| {
                if text.trim().is_empty() {
                    return Err(ParseError::ExpectedFieldValue { offset: val_offset, field: "similar" });
                }
                let path = OwnString::try_from_str_in(text, parser.alloc)
                    .map_err(|source| ParseError::AllocationFailed { offset: val_offset, source })?;
                Ok(QueryExpr::SimilarTo { path })
            });
        }

        let raw = self.take_while(|c| !c.is_ascii_whitespace() && c != '(' && c != ')' && c != '|');
        if raw.is_empty() {
            return Err(ParseError::ExpectedFieldValue { offset: val_offset, field: "similar" });
        }
        let path = OwnString::try_from_str_in(raw, self.alloc)
            .map_err(|source| ParseError::AllocationFailed { offset: val_offset, source })?;
        Ok(QueryExpr::SimilarTo { path })
    }

    /// Parses optional trailing `~N` / `~` and `^boost` modifiers in either order.
    fn parse_term_modifiers(&mut self) -> Result<(Option<u8>, f32), ParseError> {
        let mut fuzzy: Option<u8> = None;
        let mut boost: f32 = 1.0;

        for _ in 0..2 {
            if let Some(after_tilde) = self.rest.strip_prefix('~') {
                let dist_offset = self.offset() + 1;
                self.token(self.offset())?;
                self.rest = after_tilde;
                let digits = self.take_while(|c| c.is_ascii_digit());
                let dist = if digits.is_empty() {
                    DEFAULT_FUZZY_DIST
                } else {
                    parse_u8_strict(digits)
                        .ok_or(ParseError::InvalidFuzzyDist { offset: dist_offset })?
                };
                fuzzy = Some(dist);
            } else if let Some(b) = self.try_parse_boost_suffix()? {
                boost = b;
            } else {
                break;
            }
        }

        Ok((fuzzy, boost))
    }

    fn try_parse_boost_suffix(&mut self) -> Result<Option<f32>, ParseError> {
        let Some(after_caret) = self.rest.strip_prefix('^') else {
            return Ok(None);
        };
        let boost_offset = self.offset() + 1;
        self.token(self.offset())?;
        self.rest = after_caret;
        let num_str = self.take_while(|c| !c.is_ascii_whitespace() && c != '(' && c != ')' && c != '|' && c != '~' && c != ',');
        if num_str.is_empty() {
            return Err(ParseError::InvalidBoost { offset: boost_offset });
        }
        let val = num_str
            .parse::<f32>()
            .ok()
            .filter(|v| v.is_finite() && *v > 0.0)
            .ok_or(ParseError::InvalidBoost { offset: boost_offset })?;
        Ok(Some(val))
    }
}

fn classify_colon_prefix(prefix: &str) -> Option<ColonPrefix> {
    if prefix.eq_ignore_ascii_case("similar") {
        return Some(ColonPrefix::Similar);
    }
    if let Some(range) = RangePrefix::parse(prefix) {
        return Some(ColonPrefix::Range(range));
    }
    FieldKind::parse_prefix(prefix).map(ColonPrefix::Field)
}

fn merge_near_operands<'a>(
    lhs: QueryExpr<'a>,
    rhs: QueryExpr<'a>,
    slop: u16,
    offset: usize,
    alloc: SharedAlloc<'a>,
) -> Result<QueryExpr<'a>, ParseError> {
    let allocation_failed = |source| ParseError::AllocationFailed { offset, source };
    // Reuse the accumulated phrase so a long NEAR chain doesn't copy its prefix on each step.
    let (mut words, mut raw, mut raw_lower, mut combined_slop, mut boost) = match lhs {
        QueryExpr::Phrase { words, raw, raw_lower, max_slop, boost } => {
            (words, raw, raw_lower, max_slop.max(slop), boost)
        }
        QueryExpr::Term { raw, lower, boost, .. } => {
            let mut words = GuardedVec::new_in(alloc);
            let raw_lower = lower.try_clone_in(alloc).map_err(allocation_failed)?;
            words.try_push(lower).map_err(|err| allocation_failed(err.why))?;
            (words, raw, raw_lower, slop, boost)
        }
        QueryExpr::And(_) | QueryExpr::Or(_) | QueryExpr::Not(_) | QueryExpr::Regex { .. }
        | QueryExpr::Field { .. } | QueryExpr::Range(_) | QueryExpr::SimilarTo { .. } => {
            return Err(ParseError::ExpectedTermAfterNear { offset });
        }
    };
    if !raw_lower.is_empty() {
        raw.try_push(' ').map_err(allocation_failed)?;
        raw_lower.try_push(' ').map_err(allocation_failed)?;
    }
    match rhs {
        QueryExpr::Term { raw: text, lower, boost: weight, .. } => {
            raw.try_push_str(text.as_str()).map_err(allocation_failed)?;
            raw_lower.try_push_str(lower.as_str()).map_err(allocation_failed)?;
            words.try_push(lower).map_err(|err| allocation_failed(err.why))?;
            boost *= weight;
        }
        QueryExpr::Phrase { words: more, raw: original, raw_lower: text, max_slop, boost: weight } => {
            raw.try_push_str(original.as_str()).map_err(allocation_failed)?;
            raw_lower.try_push_str(text.as_str()).map_err(allocation_failed)?;
            for word in more {
                words.try_push(word).map_err(|err| allocation_failed(err.why))?;
            }
            combined_slop = combined_slop.max(max_slop);
            boost *= weight;
        }
        QueryExpr::And(_) | QueryExpr::Or(_) | QueryExpr::Not(_) | QueryExpr::Regex { .. }
        | QueryExpr::Field { .. } | QueryExpr::Range(_) | QueryExpr::SimilarTo { .. } => {
            return Err(ParseError::ExpectedTermAfterNear { offset });
        }
    }
    if !boost.is_finite() || boost <= 0.0 {
        return Err(ParseError::InvalidBoost { offset });
    }
    Ok(QueryExpr::Phrase { words, raw, raw_lower, max_slop: combined_slop, boost })
}

fn validate_and_normalize_kind_expr<'a>(
    expr: QueryExpr<'a>,
    offset: usize,
    alloc: SharedAlloc<'a>,
) -> Result<QueryExpr<'a>, ParseError> {
    let allocation_failed = |source| ParseError::AllocationFailed { offset, source };
    match expr {
        QueryExpr::Term { lower, fuzzy_max_dist, boost, .. } => {
            let kind = FileKind::parse(lower.as_str()).ok_or(ParseError::InvalidFileKind { offset })?;
            QueryExpr::try_term(kind.as_str(), fuzzy_max_dist, boost, alloc)
                .map_err(allocation_failed)
        }
        QueryExpr::And(items) => {
            let mut out = GuardedVec::new_in(alloc);
            for item in items {
                let item = validate_and_normalize_kind_expr(item, offset, alloc)?;
                out.try_push(item).map_err(|err| allocation_failed(err.why))?;
            }
            QueryExpr::try_and(out, alloc).map_err(allocation_failed)
        }
        QueryExpr::Or(items) => {
            let mut out = GuardedVec::new_in(alloc);
            for item in items {
                let item = validate_and_normalize_kind_expr(item, offset, alloc)?;
                out.try_push(item).map_err(|err| allocation_failed(err.why))?;
            }
            QueryExpr::try_or(out, alloc).map_err(allocation_failed)
        }
        QueryExpr::Not(inner) => {
            let v = validate_and_normalize_kind_expr(OwnBox::into_inner(inner), offset, alloc)?;
            let inner = OwnBox::try_new_in(v, alloc).map_err(|err| allocation_failed(err.why))?;
            Ok(QueryExpr::Not(inner))
        }
        QueryExpr::Phrase { .. } | QueryExpr::Regex { .. } | QueryExpr::Field { .. }
        | QueryExpr::Range(_) | QueryExpr::SimilarTo { .. } => Err(ParseError::InvalidFileKind { offset }),
    }
}

#[inline]
fn is_keyword_boundary(ch: char) -> bool {
    ch.is_ascii_whitespace() || ch == '(' || ch == ')' || ch == '|' || ch == '"'
}

#[inline]
fn is_term_char(ch: char) -> bool {
    !ch.is_ascii_whitespace() && !matches!(ch, '(' | ')' | '|' | '"' | '~' | '^')
}

#[inline]
fn is_field_value_char(ch: char) -> bool {
    !ch.is_ascii_whitespace() && !matches!(ch, '(' | ')' | '|' | '"' | '~' | '^' | ',')
}

#[inline]
fn is_range_value_char(ch: char) -> bool {
    !ch.is_ascii_whitespace() && !matches!(ch, '(' | ')' | '|' | '"')
}

fn parse_u8_strict(s: &str) -> Option<u8> {
    let mut acc: u8 = 0;
    let mut saw = false;
    for ch in s.chars() {
        let d = ch.to_digit(10)?;
        saw = true;
        acc = acc.checked_mul(10)?.checked_add(u8::try_from(d).ok()?)?;
    }
    saw.then_some(acc)
}

fn parse_u16_strict(s: &str) -> Option<u16> {
    let mut acc: u16 = 0;
    let mut saw = false;
    for ch in s.chars() {
        let d = ch.to_digit(10)?;
        saw = true;
        acc = acc.checked_mul(10)?.checked_add(u16::try_from(d).ok()?)?;
    }
    saw.then_some(acc)
}
