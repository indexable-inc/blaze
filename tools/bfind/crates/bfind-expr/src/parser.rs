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

use blaze_own::{Box as OwnBox, SharedAlloc, String as OwnString, Vec as OwnVec};

use crate::ast::{
    DEFAULT_FUZZY_DIST, DEFAULT_NEAR_SLOP, FieldKind, FileKind, QueryExpr, string_from_str,
    to_ascii_lowercase_in,
};
use crate::error::ParseError;
use crate::range::{
    RangeFilter, parse_depth_range, parse_dimension_range, parse_duration_range, parse_mtime_range,
    parse_pages_range, parse_resolution_range, parse_size_range,
};

/// Maximum expression nesting depth (rule 18: bounded progress).
pub const MAX_PARSE_DEPTH: usize = 32;

/// Parses a human or power-user query string into a normalized [`QueryExpr`].
pub fn parse_query_str<'a>(input: &str, alloc: SharedAlloc<'a>) -> Result<QueryExpr<'a>, ParseError> {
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
    rest: &'t str,
    alloc: SharedAlloc<'a>,
}

impl<'t, 'a> Parser<'t, 'a> {
    fn new(input: &'t str, alloc: SharedAlloc<'a>) -> Self {
        Self { total_len: input.len(), rest: input, alloc }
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
        let ch = self.rest.chars().next()?;
        self.rest = &self.rest[ch.len_utf8()..];
        Some(ch)
    }

    fn take_while(&mut self, mut pred: impl FnMut(char) -> bool) -> &'t str {
        let split_at = self
            .rest
            .char_indices()
            .find(|&(_, ch)| !pred(ch))
            .map_or(self.rest.len(), |(idx, _)| idx);
        let (head, tail) = self.rest.split_at(split_at);
        self.rest = tail;
        head
    }

    /// Checks whether `rest` starts with exact keyword `kw` followed by a token boundary.
    fn consume_keyword(&mut self, kw: &str) -> bool {
        if let Some(after) = self.rest.strip_prefix(kw) {
            let boundary = after.chars().next().is_none_or(is_keyword_boundary);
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
            return after.chars().next().is_none_or(is_keyword_boundary);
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
        let head = self
            .rest
            .char_indices()
            .find(|&(_, ch)| is_near_stopper(ch))
            .map_or(self.rest, |(idx, _)| &self.rest[..idx]);

        if head == "NEAR" {
            self.rest = &self.rest[head.len()..];
            return Ok(Some(DEFAULT_NEAR_SLOP));
        }

        if head.len() >= 5 {
            if let Some((prefix, slop_part)) = head.split_once('/') {
                if prefix.eq_ignore_ascii_case("NEAR") {
                    if slop_part.is_empty() {
                        return Err(ParseError::InvalidNearSlop { offset: start_offset + prefix.len() + 1 });
                    }
                    let slop = parse_u16_strict(slop_part)
                        .ok_or(ParseError::InvalidNearSlop { offset: start_offset + prefix.len() + 1 })?;
                    self.rest = &self.rest[head.len()..];
                    return Ok(Some(slop));
                }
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
        let first = self.parse_and(depth)?;
        let mut branches = OwnVec::new_in(self.alloc);
        let _ = branches.try_push(first);

        loop {
            self.skip_ws();
            if !self.consume_or() {
                break;
            }
            self.skip_ws();
            if self.is_eof() || self.peek_char() == Some(')') {
                return Err(ParseError::ExpectedExpr { offset: self.offset() });
            }
            let rhs = self.parse_and(depth)?;
            let _ = branches.try_push(rhs);
        }

        Ok(QueryExpr::or(branches, self.alloc))
    }

    /// Precedence 2: `near_expr (['AND'] near_expr)*`
    fn parse_and(&mut self, depth: usize) -> Result<QueryExpr<'a>, ParseError> {
        let first = self.parse_near(depth)?;
        let mut items = OwnVec::new_in(self.alloc);
        let _ = items.try_push(first);

        loop {
            self.skip_ws();
            if self.is_eof() || self.peek_char() == Some(')') || self.peek_is_or() {
                break;
            }
            if self.consume_and() {
                self.skip_ws();
                if self.is_eof() || self.peek_char() == Some(')') || self.peek_is_or() {
                    return Err(ParseError::ExpectedExpr { offset: self.offset() });
                }
            }
            let next = self.parse_near(depth)?;
            let _ = items.try_push(next);
        }

        Ok(QueryExpr::and(items, self.alloc))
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

        if self.rest.starts_with('!') || self.rest.starts_with('-') {
            self.check_depth(depth, offset)?;
            let _ = self.advance_char();
            self.skip_ws();
            if self.is_eof() || self.peek_char() == Some(')') || self.peek_is_or() {
                return Err(ParseError::ExpectedExpr { offset: self.offset() });
            }
            let inner = self.parse_unary(depth + 1)?;
            return Ok(QueryExpr::not(inner, self.alloc));
        }

        if self.consume_keyword("NOT") {
            self.check_depth(depth, offset)?;
            self.skip_ws();
            if self.is_eof() || self.peek_char() == Some(')') || self.peek_is_or() {
                return Err(ParseError::ExpectedExpr { offset: self.offset() });
            }
            let inner = self.parse_unary(depth + 1)?;
            return Ok(QueryExpr::not(inner, self.alloc));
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
        let _ = self.advance_char(); // consume '('
        self.skip_ws();
        if self.peek_char() == Some(')') {
            return Err(ParseError::EmptyGroup { offset: open_offset });
        }
        if self.is_eof() {
            return Err(ParseError::UnclosedParen { open_offset });
        }
        let mut inner = self.parse_or(depth + 1)?;
        self.skip_ws();
        if self.peek_char() != Some(')') {
            return Err(ParseError::UnclosedParen { open_offset });
        }
        let _ = self.advance_char(); // consume ')'

        // Optional trailing boost on a group: `(insta OR story)^2.5`.
        if let Some(boost) = self.try_parse_boost_suffix()? {
            inner.scale_boost(boost);
        }

        Ok(inner)
    }

    fn parse_quoted_phrase(&mut self) -> Result<QueryExpr<'a>, ParseError> {
        let start_offset = self.offset();
        let _ = self.advance_char(); // consume opening '"'

        let mut text = OwnString::new_in(self.alloc);
        let mut escaped = false;
        let mut closed_at: Option<usize> = None;

        for (idx, ch) in self.rest.char_indices() {
            if escaped {
                let _ = text.try_push(ch);
                escaped = false;
            } else if ch == '\\' {
                escaped = true;
            } else if ch == '"' {
                closed_at = Some(idx);
                break;
            } else {
                let _ = text.try_push(ch);
            }
        }

        let Some(end_idx) = closed_at else {
            return Err(ParseError::UnterminatedQuote { start_offset });
        };
        self.rest = &self.rest[end_idx + 1..];

        if text.as_str().trim().is_empty() {
            return Err(ParseError::EmptyPhrase { offset: start_offset });
        }

        let mut max_slop: u16 = 0;
        let mut boost: f32 = 1.0;

        // Accept `~slop` and `^boost` in either order immediately after the closing quote.
        for _ in 0..2 {
            if let Some(after_tilde) = self.rest.strip_prefix('~') {
                let slop_offset = self.offset() + 1;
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

        Ok(QueryExpr::phrase(text.as_str(), max_slop, boost, self.alloc))
    }

    fn parse_regex(&mut self) -> Result<QueryExpr<'a>, ParseError> {
        let start_offset = self.offset();
        let _ = self.advance_char(); // consume opening '/'

        let mut pattern = OwnString::new_in(self.alloc);
        let mut escaped = false;
        let mut closed_at: Option<usize> = None;

        for (idx, ch) in self.rest.char_indices() {
            if escaped {
                if ch == '/' {
                    let _ = pattern.try_push('/');
                } else {
                    let _ = pattern.try_push('\\');
                    let _ = pattern.try_push(ch);
                }
                escaped = false;
            } else if ch == '\\' {
                escaped = true;
            } else if ch == '/' {
                closed_at = Some(idx);
                break;
            } else {
                let _ = pattern.try_push(ch);
            }
        }

        let Some(end_idx) = closed_at else {
            return Err(ParseError::UnterminatedRegex { start_offset });
        };
        self.rest = &self.rest[end_idx + 1..];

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
        let _ = self.advance_char(); // consume '~'
        let word = self.take_while(is_term_char);
        if word.is_empty() {
            return Err(ParseError::ExpectedExpr { offset: start_offset });
        }
        let (extra_fuzzy, boost) = self.parse_term_modifiers()?;
        let dist = extra_fuzzy.unwrap_or(DEFAULT_FUZZY_DIST);
        Ok(QueryExpr::term(word, dist, boost, self.alloc))
    }

    /// Parses either a prefixed operator (`field:...`, `size:...`, `similar:...`) or a plain term.
    fn parse_word_or_prefixed(&mut self, depth: usize) -> Result<QueryExpr<'a>, ParseError> {
        // Inspect whether `rest` begins with `<alpha_ident>:` (single colon, NOT `::`).
        if let Some((prefix, after_colon)) = self.peek_single_colon_prefix() {
            if let Some(kind) = classify_colon_prefix(prefix) {
                self.rest = after_colon;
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
        Ok(QueryExpr::term(word, fuzzy_opt.unwrap_or(0), boost, self.alloc))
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
        let prefix = &self.rest[..colon_idx];
        let after = &self.rest[colon_idx + 1..];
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

        Ok(QueryExpr::field(field, validated_inner, self.alloc))
    }

    /// Parses a single field value or comma-separated OR list (`ext:rs,ts`, `kind:video,image`).
    fn parse_field_atom_or_csv(
        &mut self,
        field: FieldKind,
        val_offset: usize,
    ) -> Result<QueryExpr<'a>, ParseError> {
        let mut alts = OwnVec::new_in(self.alloc);
        loop {
            let item_offset = self.offset();
            let raw_word = self.take_while(|c| is_field_value_char(c));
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
            let _ = alts.try_push(QueryExpr::term(cleaned, fuzzy_opt.unwrap_or(0), boost, self.alloc));

            if let Some(after_comma) = self.rest.strip_prefix(',') {
                self.rest = after_comma;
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
        Ok(QueryExpr::or(alts, self.alloc))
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
            let start_offset = self.offset();
            let _ = self.advance_char();
            let mut path = OwnString::new_in(self.alloc);
            let mut escaped = false;
            let mut closed_at: Option<usize> = None;
            for (idx, ch) in self.rest.char_indices() {
                if escaped {
                    let _ = path.try_push(ch);
                    escaped = false;
                } else if ch == '\\' {
                    escaped = true;
                } else if ch == '"' {
                    closed_at = Some(idx);
                    break;
                } else {
                    let _ = path.try_push(ch);
                }
            }
            let Some(end_idx) = closed_at else {
                return Err(ParseError::UnterminatedQuote { start_offset });
            };
            self.rest = &self.rest[end_idx + 1..];
            if path.as_str().trim().is_empty() {
                return Err(ParseError::ExpectedFieldValue { offset: val_offset, field: "similar" });
            }
            return Ok(QueryExpr::SimilarTo { path });
        }

        let raw = self.take_while(|c| !c.is_ascii_whitespace() && c != '(' && c != ')' && c != '|');
        if raw.is_empty() {
            return Err(ParseError::ExpectedFieldValue { offset: val_offset, field: "similar" });
        }
        Ok(QueryExpr::SimilarTo { path: string_from_str(raw, self.alloc) })
    }

    /// Parses optional trailing `~N` / `~` and `^boost` modifiers in either order.
    fn parse_term_modifiers(&mut self) -> Result<(Option<u8>, f32), ParseError> {
        let mut fuzzy: Option<u8> = None;
        let mut boost: f32 = 1.0;

        for _ in 0..2 {
            if let Some(after_tilde) = self.rest.strip_prefix('~') {
                let dist_offset = self.offset() + 1;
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
    let mut words = OwnVec::new_in(alloc);
    let mut raw_lower = OwnString::new_in(alloc);
    let mut combined_slop = slop;
    let mut boost = 1.0f32;

    append_near_operand(lhs, &mut words, &mut raw_lower, &mut combined_slop, &mut boost, offset)?;
    append_near_operand(rhs, &mut words, &mut raw_lower, &mut combined_slop, &mut boost, offset)?;

    Ok(QueryExpr::Phrase { words, raw_lower, max_slop: combined_slop, boost })
}

fn append_near_operand<'a>(
    expr: QueryExpr<'a>,
    words: &mut OwnVec<OwnString<SharedAlloc<'a>>, SharedAlloc<'a>>,
    raw_lower: &mut OwnString<SharedAlloc<'a>>,
    combined_slop: &mut u16,
    boost: &mut f32,
    offset: usize,
) -> Result<(), ParseError> {
    match expr {
        QueryExpr::Term { lower, boost: tb, .. } => {
            if !raw_lower.is_empty() {
                let _ = raw_lower.try_push(' ');
            }
            let _ = raw_lower.try_push_str(lower.as_str());
            let _ = words.try_push(lower);
            *boost *= tb;
            Ok(())
        }
        QueryExpr::Phrase {
            words: pwords,
            raw_lower: prl,
            max_slop,
            boost: pb,
        } => {
            if !raw_lower.is_empty() {
                let _ = raw_lower.try_push(' ');
            }
            let _ = raw_lower.try_push_str(prl.as_str());
            for w in pwords {
                let _ = words.try_push(w);
            }
            if max_slop > *combined_slop {
                *combined_slop = max_slop;
            }
            *boost *= pb;
            Ok(())
        }
        _ => Err(ParseError::ExpectedTermAfterNear { offset }),
    }
}

fn validate_and_normalize_kind_expr<'a>(
    expr: QueryExpr<'a>,
    offset: usize,
    alloc: SharedAlloc<'a>,
) -> Result<QueryExpr<'a>, ParseError> {
    match expr {
        QueryExpr::Term { lower, fuzzy_max_dist, boost, .. } => {
            let kind = FileKind::parse(lower.as_str()).ok_or(ParseError::InvalidFileKind { offset })?;
            Ok(QueryExpr::term(kind.as_str(), fuzzy_max_dist, boost, alloc))
        }
        QueryExpr::And(items) => {
            let mut out = OwnVec::new_in(alloc);
            for item in items {
                let _ = out.try_push(validate_and_normalize_kind_expr(item, offset, alloc)?);
            }
            Ok(QueryExpr::and(out, alloc))
        }
        QueryExpr::Or(items) => {
            let mut out = OwnVec::new_in(alloc);
            for item in items {
                let _ = out.try_push(validate_and_normalize_kind_expr(item, offset, alloc)?);
            }
            Ok(QueryExpr::or(out, alloc))
        }
        QueryExpr::Not(inner) => {
            let v = validate_and_normalize_kind_expr(OwnBox::into_inner(inner), offset, alloc)?;
            Ok(QueryExpr::not(v, alloc))
        }
        _ => Err(ParseError::InvalidFileKind { offset }),
    }
}

#[inline]
fn is_keyword_boundary(ch: char) -> bool {
    ch.is_ascii_whitespace() || ch == '(' || ch == ')' || ch == '|' || ch == '"'
}

#[inline]
fn is_near_stopper(ch: char) -> bool {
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

/// Normalizes an extension string (strips optional leading `.` and lowercases).
pub(crate) fn normalize_ext<'a>(raw: &str, alloc: SharedAlloc<'a>) -> OwnString<SharedAlloc<'a>> {
    to_ascii_lowercase_in(raw.trim().trim_start_matches('.'), alloc)
}
