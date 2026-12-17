//! `rustc_lexer::tokenize`, token for token: the same kinds, lengths and error kinds on every
//! input (rule 4), from a port of its `Cursor` that steps by byte offsets and takes its runs by
//! mask.
//!
//! Identifier, whitespace and digit runs use the shared byte scanner, as do line comments,
//! strings, raw strings and block comments searching for the only bytes that can end them
//! (`\n`; `"` and `\`; `"`; `/` and `*`). What stays a character at a time, exactly as
//! rustc_lexer has it: numeric bases and exponents, lifetimes against characters, prefixes, and
//! every non-ASCII character, which calls the same `blaze_unicode` tables rustc_lexer does.

use core::simd::Simd;
use core::simd::cmp::{SimdPartialEq, SimdPartialOrd};

use blaze_int::Int;
use blaze_memchr::simd::{self, scalar_oracle};
use blaze_memchr::{memchr, memmem, memrchr};

use crate::Cpu;
use crate::cpu::Path;

/// The first-byte table `advance_token` dispatches through, and the `char` match it replaced
/// (the tests' reference).
pub(crate) mod first;

/// A token: its kind and its length in bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Token {
    pub kind: TokenKind,
    pub len: u32,
}

/// rustc_lexer's `TokenKind`, variant for variant.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TokenKind {
    LineComment { doc_style: Option<DocStyle> },
    BlockComment { doc_style: Option<DocStyle>, terminated: bool },
    Whitespace,
    Frontmatter { has_invalid_preceding_whitespace: bool, invalid_infostring: bool },
    Ident,
    InvalidIdent,
    RawIdent,
    ForcedKeywordIdent,
    UnknownPrefix,
    UnknownPrefixLifetime,
    RawLifetime,
    GuardedStrPrefix,
    Literal { kind: LiteralKind, suffix_start: u32 },
    Lifetime { starts_with_number: bool },
    Semi,
    Comma,
    Dot,
    OpenParen,
    CloseParen,
    OpenBrace,
    CloseBrace,
    OpenBracket,
    CloseBracket,
    At,
    Pound,
    Tilde,
    Question,
    Colon,
    Dollar,
    Eq,
    Bang,
    Lt,
    Gt,
    Minus,
    And,
    Or,
    Plus,
    Star,
    Slash,
    Caret,
    Percent,
    Unknown,
    Eof,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DocStyle {
    Outer,
    Inner,
}

/// rustc_lexer's `LiteralKind`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum LiteralKind {
    Int { base: Base, empty_int: bool },
    Float { base: Base, empty_exponent: bool },
    Char { terminated: bool },
    Byte { terminated: bool },
    Str { terminated: bool },
    ByteStr { terminated: bool },
    CStr { terminated: bool },
    RawStr { n_hashes: Option<u8> },
    RawByteStr { n_hashes: Option<u8> },
    RawCStr { n_hashes: Option<u8> },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Base {
    Binary = 2,
    Octal = 8,
    Decimal = 10,
    Hexadecimal = 16,
}

/// Whether a frontmatter may open the text: yes for a whole file (after its shebang), no for a
/// slice of one.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FrontmatterAllowed {
    Yes,
    No,
}

/// The tokens of `input`, as `rustc_lexer::tokenize(input, frontmatter)` gives them.
/// A token longer than u32::MAX bytes is emitted as UTF-8-aligned Unknown
/// fragments. Its contents are never reinterpreted as fresh tokens.
pub fn tokenize(input: &str, frontmatter: FrontmatterAllowed, cpu: Cpu) -> Tokens<'_> {
    Tokens { cursor: Cursor::new(input, 0, frontmatter == FrontmatterAllowed::Yes, cpu, Plant::Clean) }
}

/// The iterator [`tokenize`] returns.
pub struct Tokens<'a> {
    cursor: Cursor<'a>,
}

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<Tokens<'static>>() == 40);

impl Iterator for Tokens<'_> {
    type Item = Token;

    #[inline]
    fn next(&mut self) -> Option<Token> {
        // While draining an oversized token, start marks the unreported
        // suffix and pos stays at the end of the entire token.
        let start = self.cursor.start;
        if start == self.cursor.pos {
            let token = self.cursor.advance_token();
            if token.kind == TokenKind::Eof {
                return None;
            }
            if self.cursor.pos - start <= u32::MAX.widen_to::<usize>() {
                return Some(token);
            }
        }
        let mut end = start.saturating_add(u32::MAX.widen_to::<usize>()).min(self.cursor.pos);
        // A split can cross at most three UTF-8 continuation bytes.
        while end > start && !self.cursor.text.is_char_boundary(end) {
            end -= 1;
        }
        let len = u32::try_from(end - start).unwrap_or(u32::MAX);
        self.cursor.start = end;
        Some(Token { kind: TokenKind::Unknown, len })
    }
}

/// A bug planted on purpose, for the controls of the tests (rule 53); `Clean` everywhere else.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Plant {
    Clean,
    /// A `\` that is the last byte of a 64-byte block does not escape the `"` after it.
    #[cfg_attr(not(test), expect(dead_code, reason = "planted only by the tests' controls"))]
    EscapedQuoteAtBlockEnd,
    /// A `'` followed by an identifier always opens a character literal.
    #[cfg_attr(not(test), expect(dead_code, reason = "planted only by the tests' controls"))]
    LifetimeAsChar,
}

#[cfg(test)]
pub(crate) fn tokenize_planted(input: &str, frontmatter: FrontmatterAllowed, cpu: Cpu, plant: Plant) -> Tokens<'_> {
    Tokens { cursor: Cursor::new(input, 0, frontmatter == FrontmatterAllowed::Yes, cpu, plant) }
}

const EOF_CHAR: char = '\0';

/// Pattern_White_Space, rustc_lexer's `is_whitespace`.
pub(crate) fn is_whitespace(c: char) -> bool {
    matches!(
        c,
        '\u{000A}'
            | '\u{000B}'
            | '\u{000C}'
            | '\u{000D}'
            | '\u{0085}'
            | '\u{2028}'
            | '\u{2029}'
            | '\u{200E}'
            | '\u{200F}'
            | '\u{0009}'
            | '\u{0020}'
    )
}

fn is_horizontal_whitespace(c: char) -> bool {
    matches!(c, '\u{0009}' | '\u{0020}')
}

/// `_` or XID_Start; ASCII answered without the table (its XID_Start is the letters).
pub(crate) fn is_id_start(c: char) -> bool {
    if c.is_ascii() { c == '_' || c.is_ascii_alphabetic() } else { blaze_unicode::is_xid_start(c) }
}

/// XID_Continue; ASCII answered without the table (its XID_Continue is `0-9 A-Z a-z _`).
pub(crate) fn is_id_continue(c: char) -> bool {
    if c.is_ascii() { c == '_' || c.is_ascii_alphanumeric() } else { blaze_unicode::is_xid_continue(c) }
}

fn is_emoji(c: char) -> bool {
    !c.is_ascii() && blaze_unicode::is_emoji(c)
}

#[inline]
pub(crate) fn find_byte(cpu: Cpu, bytes: &[u8], byte: u8) -> Option<usize> {
    if cpu.path == Path::Scalar {
        scalar_oracle::find_byte(bytes, byte)
    } else {
        simd::find_byte(bytes, byte)
    }
}

#[inline]
pub(crate) fn scan_ascii_ident_continue(cpu: Cpu, bytes: &[u8]) -> usize {
    if cpu.path == Path::Scalar {
        scalar_oracle::scan_ascii_ident_continue(bytes)
    } else {
        simd::scan_ascii_ident_continue(bytes)
    }
}

/// The end of a double-quoted string whose opening quote ends at `from`: the offset after its
/// closing quote, or `None` when the text ends first. rustc_lexer's rule: a `\` followed by `\`
/// or `"` takes that byte with it.
pub(crate) fn quoted_end(cpu: Cpu, bytes: &[u8], from: usize, plant: Plant) -> Option<usize> {
    let mut at = from;
    loop {
        let rest = bytes.get(at..)?;
        let found = if cpu.path == Path::Scalar {
            scalar_oracle::find_string_or_escape(rest, b'"')
        } else {
            simd::find_string_or_escape(rest, b'"')
        };
        // The scanner returns rest.len() when there is no quote or escape, so this returns None.
        let &byte = rest.get(found)?;
        at += found + 1;
        if byte == b'"' {
            return Some(at);
        }
        if plant == Plant::EscapedQuoteAtBlockEnd && at % 64 == 0 {
            continue;
        }
        if matches!(bytes.get(at), Some(b'\\' | b'"')) {
            at += 1;
        }
    }
}

/// The end of a block comment whose `/*` ends at `from`, and whether it closed: nested `/*`
/// and `*/` counted as rustc_lexer counts them, a character at a time, which only `/` and `*`
/// can change (no other character's bytes hold either).
pub(crate) fn block_comment_end(cpu: Cpu, bytes: &[u8], from: usize) -> (usize, bool) {
    let mut depth = 1usize;
    let mut at = from;
    loop {
        let found = bytes.get(at..).and_then(|rest| {
            if cpu.path == Path::Scalar {
                scalar_oracle::find_byte2(rest, b'/', b'*')
            } else {
                simd::find_byte2(rest, b'/', b'*')
            }
        });
        let Some(found) = found else {
            return (bytes.len(), false);
        };
        let found = at + found;
        at = found + 1;
        match (bytes.get(found), bytes.get(at)) {
            (Some(b'/'), Some(b'*')) => {
                at += 1;
                depth += 1;
            }
            (Some(b'*'), Some(b'/')) => {
                at += 1;
                depth -= 1;
                if depth == 0 {
                    return (at, true);
                }
            }
            (Some(_) | None, Some(_) | None) => {}
        }
    }
}

/// rustc_lexer's `Cursor`, by byte offset into the whole text.
pub(crate) struct Cursor<'a> {
    text: &'a str,
    pos: usize,
    /// Where the token being lexed starts.
    start: usize,
    frontmatter: bool,
    cpu: Cpu,
    plant: Plant,
}

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<Cursor<'static>>() == 40);

impl<'a> Cursor<'a> {
    pub(crate) fn new(text: &'a str, pos: usize, frontmatter: bool, cpu: Cpu, plant: Plant) -> Self {
        Cursor { text, pos, start: pos, frontmatter, cpu, plant }
    }

    pub(crate) fn pos(&self) -> usize {
        self.pos
    }

    #[inline(always)]
    fn char_at(&self, at: usize) -> Option<char> {
        let &byte = self.text.as_bytes().get(at)?;
        if byte < 0x80 {
            return Some(char::from(byte));
        }
        // `at` is a character boundary: every step of the cursor is a whole character.
        self.text.get(at..)?.chars().next()
    }

    /// The `n`th character from the cursor (0 is the next), `'\0'` past the end.
    #[inline(always)]
    fn peek(&self, n: usize) -> char {
        let mut at = self.pos;
        for _ in 0..n {
            match self.char_at(at) {
                Some(c) => at += c.len_utf8(),
                None => return EOF_CHAR,
            }
        }
        self.char_at(at).unwrap_or(EOF_CHAR)
    }

    #[inline(always)]
    fn first(&self) -> char {
        self.peek(0)
    }

    #[inline(always)]
    fn second(&self) -> char {
        self.peek(1)
    }

    #[inline(always)]
    fn is_eof(&self) -> bool {
        self.pos >= self.text.len()
    }

    #[inline(always)]
    fn pos_within_token(&self) -> u32 {
        // Tokens::next discards the kind and suffix of oversized tokens.
        // Structural scans always use the full-width cursor position.
        u32::try_from(self.pos - self.start).unwrap_or(u32::MAX)
    }

    #[inline(always)]
    fn bump(&mut self) -> Option<char> {
        let c = self.char_at(self.pos)?;
        self.pos += c.len_utf8();
        Some(c)
    }

    #[inline(always)]
    fn eat_while(&mut self, mut predicate: impl FnMut(char) -> bool) {
        while let Some(c) = self.char_at(self.pos) {
            if !predicate(c) {
                break;
            }
            self.pos += c.len_utf8();
        }
    }

    #[inline(always)]
    fn remaining(&self) -> &'a [u8] {
        self.text.as_bytes().get(self.pos..).unwrap_or_default()
    }

    fn eat_until(&mut self, byte: u8) {
        let found = find_byte(self.cpu, self.remaining(), byte);
        self.pos = found.map_or(self.text.len(), |index| self.pos + index);
    }

    fn starts_with(&self, prefix: &[u8]) -> bool {
        self.remaining().starts_with(prefix)
    }

    /// `eat_while(is_id_continue)`: ASCII by mask, then a character at a time past each
    /// non-ASCII one that continues an identifier.
    #[inline(always)]
    fn eat_id_continue(&mut self) {
        loop {
            self.pos += scan_ascii_ident_continue(self.cpu, self.remaining());
            match self.text.as_bytes().get(self.pos) {
                Some(&byte) if byte >= 0x80 => {
                    let c = self.first();
                    if !is_id_continue(c) {
                        return;
                    }
                    self.pos += c.len_utf8();
                }
                Some(_) | None => return,
            }
        }
    }

    /// Parses a token from the input string (rustc_lexer's `advance_token`): by its first byte
    /// through `first::FIRST`, a table load and a jump; only a byte of `0x80` and above decodes
    /// a `char` (`first.rs` says which of the Reference's rules that path keeps). The `char`
    /// match this replaced is `advance_token_reference`, which the tests compare it against.
    #[inline]
    pub(crate) fn advance_token(&mut self) -> Token {
        let Some(&byte) = self.text.as_bytes().get(self.pos) else {
            return Token { kind: TokenKind::Eof, len: 0 };
        };
        let fronted = if self.frontmatter { self.frontmatter_start() } else { None };
        let kind = match fronted {
            Some(kind) => kind,
            None => self.by_first_byte(byte),
        };
        if self.frontmatter && kind != TokenKind::Whitespace {
            self.frontmatter = false;
        }
        let token = Token { kind, len: self.pos_within_token() };
        self.start = self.pos;
        token
    }

    /// The token at the cursor, lexed, and the cursor past it.
    pub(crate) fn next_end(&mut self) -> usize {
        self.advance_token();
        self.pos
    }

    /// Given that one `-` was eaten, eat the rest of the frontmatter.
    fn frontmatter(&mut self, has_invalid_preceding_whitespace: bool) -> TokenKind {
        let dashes_from = self.pos;
        self.eat_while(|c| c == '-');
        // One `-` is eaten by the caller; a dash is one byte.
        let length_opening = self.pos - dashes_from + 1;
        self.eat_while(|ch| ch != '\n' && is_horizontal_whitespace(ch));
        if is_id_start(self.first()) {
            self.bump();
            self.eat_while(|c| is_id_continue(c) || c == '-' || c == '.');
        }
        self.eat_while(|ch| ch != '\n' && is_horizontal_whitespace(ch));
        let invalid_infostring = self.first() != '\n';

        let rest = self.remaining();
        if let Some(closing) = find_fence(rest, length_opening) {
            self.pos += closing + 1 + length_opening;
            self.eat_until(b'\n');
        } else {
            let potential = memmem::find(rest, b"\n---")
                .map(|x| x + 1)
                .or_else(|| memmem::find(rest, b"\nuse "))
                .or_else(|| memmem::find(rest, b"\n//!"))
                .or_else(|| memmem::find(rest, b"\n#!["))
                .or_else(|| dashes_alone(rest));
            match potential {
                Some(potential) => {
                    self.pos += potential;
                    self.eat_until(b'\n');
                }
                None => self.pos = self.text.len(),
            }
        }
        TokenKind::Frontmatter { has_invalid_preceding_whitespace, invalid_infostring }
    }

    /// After the first `/`, with a second `/` at the cursor. Lookahead by byte: `!` and `/` are
    /// ASCII, and no byte of a multi-byte character equals either.
    fn line_comment(&mut self) -> TokenKind {
        self.pos += 1;
        let doc_style = match (self.text.as_bytes().get(self.pos), self.text.as_bytes().get(self.pos + 1)) {
            (Some(b'!'), _) => Some(DocStyle::Inner),
            (Some(b'/'), next) if next != Some(&b'/') => Some(DocStyle::Outer),
            (Some(_) | None, Some(_) | None) => None,
        };
        self.eat_until(b'\n');
        TokenKind::LineComment { doc_style }
    }

    /// After the `/`, with a `*` at the cursor. Lookahead by byte, as in `line_comment`.
    fn block_comment(&mut self) -> TokenKind {
        self.pos += 1;
        let doc_style = match (self.text.as_bytes().get(self.pos), self.text.as_bytes().get(self.pos + 1)) {
            (Some(b'!'), _) => Some(DocStyle::Inner),
            (Some(b'*'), next) if !matches!(next, Some(b'*' | b'/')) => Some(DocStyle::Outer),
            (Some(_) | None, Some(_) | None) => None,
        };
        let (end, terminated) = block_comment_end(self.cpu, self.text.as_bytes(), self.pos);
        self.pos = end;
        TokenKind::BlockComment { doc_style, terminated }
    }

    fn whitespace(&mut self) -> TokenKind {
        loop {
            let rest = self.remaining();
            self.pos += if self.cpu.path == Path::Scalar {
                scalar_oracle::skip_ascii_whitespace(rest)
            } else {
                simd::skip_ascii_whitespace(rest)
            };
            match self.text.as_bytes().get(self.pos) {
                Some(&byte) if byte >= 0x80 => {
                    let c = self.first();
                    if !is_whitespace(c) {
                        break;
                    }
                    self.pos += c.len_utf8();
                }
                Some(_) | None => break,
            }
        }
        TokenKind::Whitespace
    }

    fn ident_or_unknown_prefix(&mut self) -> TokenKind {
        self.eat_id_continue();
        // By byte: the three prefix quotes are ASCII, and only a non-ASCII character can be an
        // emoji, so only a byte of `0x80` and above decodes.
        match self.text.as_bytes().get(self.pos) {
            Some(b'#' | b'"' | b'\'') => TokenKind::UnknownPrefix,
            Some(&byte) if byte >= 0x80 && is_emoji(self.first()) => self.invalid_ident(),
            Some(_) | None => TokenKind::Ident,
        }
    }

    fn invalid_ident(&mut self) -> TokenKind {
        const ZERO_WIDTH_JOINER: char = '\u{200d}';
        self.eat_while(|c| is_id_continue(c) || is_emoji(c) || c == ZERO_WIDTH_JOINER);
        TokenKind::InvalidIdent
    }

    fn c_or_byte_string(&mut self, prefix: Prefix) -> TokenKind {
        match (self.text.as_bytes().get(self.pos), prefix) {
            (Some(b'\''), Prefix::Byte) => {
                self.pos += 1;
                let first = self.first();
                let terminated = self.single_quoted_string(first);
                let suffix_start = self.pos_within_token();
                if terminated {
                    self.eat_identifier();
                }
                TokenKind::Literal { kind: LiteralKind::Byte { terminated }, suffix_start }
            }
            (Some(b'"'), Prefix::Byte | Prefix::C) => {
                self.pos += 1;
                let terminated = self.double_quoted_string();
                let suffix_start = self.pos_within_token();
                if terminated {
                    self.eat_identifier();
                }
                let kind = match prefix {
                    Prefix::Byte => LiteralKind::ByteStr { terminated },
                    Prefix::C => LiteralKind::CStr { terminated },
                };
                TokenKind::Literal { kind, suffix_start }
            }
            (Some(b'r'), Prefix::Byte | Prefix::C) if matches!(self.text.as_bytes().get(self.pos + 1), Some(b'"' | b'#')) => {
                self.pos += 1;
                let n_hashes = self.raw_double_quoted_string();
                let suffix_start = self.pos_within_token();
                if n_hashes.is_some() {
                    self.eat_identifier();
                }
                let kind = match prefix {
                    Prefix::Byte => LiteralKind::RawByteStr { n_hashes },
                    Prefix::C => LiteralKind::RawCStr { n_hashes },
                };
                TokenKind::Literal { kind, suffix_start }
            }
            (_, Prefix::Byte | Prefix::C) => self.ident_or_unknown_prefix(),
        }
    }

    fn number(&mut self, first_digit: char) -> LiteralKind {
        let mut base = Base::Decimal;
        if first_digit == '0' {
            match self.first() {
                'b' => {
                    base = Base::Binary;
                    self.bump();
                    if !self.eat_required_digits() {
                        return LiteralKind::Int { base, empty_int: true };
                    }
                }
                'o' => {
                    base = Base::Octal;
                    self.bump();
                    if !self.eat_required_digits() {
                        return LiteralKind::Int { base, empty_int: true };
                    }
                }
                'x' => {
                    base = Base::Hexadecimal;
                    self.bump();
                    if !self.eat_hexadecimal_digits() {
                        return LiteralKind::Int { base, empty_int: true };
                    }
                }
                '0'..='9' | '_' => {
                    self.eat_decimal_digits();
                }
                '.' | 'e' | 'E' => {}
                _ => return LiteralKind::Int { base, empty_int: false },
            }
        } else {
            self.eat_decimal_digits();
        }

        match self.first() {
            '.' => {
                let next = self.second();
                if next == '.' || is_id_start(next) {
                    return LiteralKind::Int { base, empty_int: false };
                }
                self.pos += 1;
                let mut empty_exponent = false;
                if self.first().is_ascii_digit() {
                    self.eat_decimal_digits();
                    if matches!(self.first(), 'e' | 'E') {
                        self.bump();
                        empty_exponent = !self.eat_float_exponent();
                    }
                }
                LiteralKind::Float { base, empty_exponent }
            }
            'e' | 'E' => {
                self.bump();
                let empty_exponent = !self.eat_float_exponent();
                LiteralKind::Float { base, empty_exponent }
            }
            _ => LiteralKind::Int { base, empty_int: false },
        }
    }

    fn lifetime_or_char(&mut self) -> TokenKind {
        let first = self.first();
        let starts_with_number = first.is_ascii_digit();
        let can_be_a_lifetime = self.text.as_bytes().get(self.pos + first.len_utf8()) != Some(&b'\'')
            && (is_id_start(first) || starts_with_number)
            && self.plant != Plant::LifetimeAsChar;

        if !can_be_a_lifetime {
            let terminated = self.single_quoted_string(first);
            let suffix_start = self.pos_within_token();
            if terminated {
                self.eat_identifier();
            }
            return TokenKind::Literal { kind: LiteralKind::Char { terminated }, suffix_start };
        }

        if first == 'r' && self.text.as_bytes().get(self.pos + 1) == Some(&b'#') {
            let name = self.char_at(self.pos + 2).unwrap_or(EOF_CHAR);
            if is_id_start(name) {
                self.pos += 2 + name.len_utf8();
                self.eat_id_continue();
                return TokenKind::RawLifetime;
            }
        }

        self.pos += first.len_utf8();
        self.eat_id_continue();

        match self.text.as_bytes().get(self.pos) {
            Some(b'\'') => {
                self.pos += 1;
                TokenKind::Literal { kind: LiteralKind::Char { terminated: true }, suffix_start: self.pos_within_token() }
            }
            Some(b'#') if !starts_with_number => TokenKind::UnknownPrefixLifetime,
            Some(_) | None => TokenKind::Lifetime { starts_with_number },
        }
    }

    fn single_quoted_string(&mut self, first: char) -> bool {
        if first != '\\' && self.text.as_bytes().get(self.pos + first.len_utf8()) == Some(&b'\'') {
            self.pos += first.len_utf8() + 1;
            return true;
        }
        loop {
            match self.first() {
                '\'' => {
                    self.bump();
                    return true;
                }
                '/' => break,
                '\n' if self.second() != '\'' => break,
                EOF_CHAR if self.is_eof() => break,
                '\\' => {
                    self.bump();
                    self.bump();
                }
                _ => {
                    self.bump();
                }
            }
        }
        false
    }

    fn double_quoted_string(&mut self) -> bool {
        match quoted_end(self.cpu, self.text.as_bytes(), self.pos, self.plant) {
            Some(end) => {
                self.pos = end;
                true
            }
            None => {
                self.pos = self.text.len();
                false
            }
        }
    }

    /// rustc_lexer's `raw_double_quoted_string`, its error kept only as `None`, which is all
    /// a token says of it.
    fn raw_double_quoted_string(&mut self) -> Option<u8> {
        if self.cpu.path == crate::cpu::Path::Scalar {
            return self.raw_double_quoted_string_scalar();
        }
        let n_start_hashes = match self.text.as_bytes().get(self.pos) {
            Some(&b'#') => match self.text.as_bytes().get(self.pos + 1) {
                Some(&b'#') => {
                    let n = simd::count_leading_byte(self.text.as_bytes().get(self.pos..)?, b'#', usize::MAX);
                    self.pos += n;
                    n
                }
                Some(_) | None => {
                    self.pos += 1;
                    1
                }
            },
            Some(_) | None => 0,
        };
        if self.text.as_bytes().get(self.pos) != Some(&b'"') {
            self.bump();
            return None;
        }
        self.pos += 1;
        if n_start_hashes == 0 {
            self.eat_until(b'"');
            if self.is_eof() {
                return None;
            }
            self.pos += 1;
            return Some(0);
        }
        if n_start_hashes == 1 {
            loop {
                self.eat_until(b'"');
                if self.is_eof() {
                    return None;
                }
                self.pos += 1;
                if self.text.as_bytes().get(self.pos) == Some(&b'#') {
                    self.pos += 1;
                    return Some(1);
                }
            }
        }
        loop {
            self.eat_until(b'"');
            if self.is_eof() {
                return None;
            }
            self.pos += 1;
            let matched = simd::count_leading_byte(self.text.as_bytes().get(self.pos..)?, b'#', n_start_hashes);
            self.pos += matched;
            if matched == n_start_hashes {
                return u8::try_from(n_start_hashes).ok();
            }
        }
    }

    fn raw_double_quoted_string_scalar(&mut self) -> Option<u8> {
        // Oversized tokens are split only after scanning the full delimiter.
        let mut n_start_hashes = 0usize;
        while self.first() == '#' {
            n_start_hashes += 1;
            self.bump();
        }
        if self.bump() != Some('"') {
            return None;
        }
        loop {
            self.eat_until(b'"');
            if self.is_eof() {
                return None;
            }
            self.bump();
            let mut n_end_hashes = 0;
            while self.first() == '#' && n_end_hashes < n_start_hashes {
                n_end_hashes += 1;
                self.bump();
            }
            if n_end_hashes == n_start_hashes {
                return u8::try_from(n_start_hashes).ok();
            }
        }
    }

    fn eat_decimal_digits(&mut self) {
        let rest = self.remaining();
        self.pos += if self.cpu.path == Path::Scalar {
            scalar_oracle::scan_ascii_digits_or_underscore(rest)
        } else {
            simd::scan_ascii_digits_or_underscore(rest)
        };
    }

    /// After a base prefix or exponent marker, underscores alone mean an empty run.
    /// Skip them first so any progress in the remaining run proves it contains a digit.
    fn eat_required_digits(&mut self) -> bool {
        if self.text.as_bytes().get(self.pos) == Some(&b'_') {
            self.pos += 1;
            let rest = self.remaining();
            self.pos += if self.cpu.path == Path::Scalar {
                scalar_oracle::count_leading_byte(rest, b'_', rest.len())
            } else {
                simd::count_leading_byte(rest, b'_', rest.len())
            };
        }
        let start = self.pos;
        self.eat_decimal_digits();
        self.pos != start
    }

    fn eat_hexadecimal_digits(&mut self) -> bool {
        if self.cpu.path == Path::Scalar {
            return self.eat_hexadecimal_digits_scalar(false);
        }
        let mut has_digits = false;
        let zero = Simd::<u8, 16>::splat(b'0');
        let nine = Simd::<u8, 16>::splat(9);
        let lower = Simd::<u8, 16>::splat(0x20);
        let a_byte = Simd::<u8, 16>::splat(b'a');
        let five = Simd::<u8, 16>::splat(5);
        let under = Simd::<u8, 16>::splat(b'_');
        while let Some(chunk) = crate::vector::block_at::<16>(self.text.as_bytes(), self.pos) {
            let v = Simd::<u8, 16>::from_array(*chunk);
            let is_digit = (v - zero).simd_le(nine);
            let is_af = ((v | lower) - a_byte).simd_le(five);
            let is_hex = is_digit | is_af;
            let is_valid = is_hex | v.simd_eq(under);
            if is_valid.all() {
                has_digits |= is_hex.any();
                self.pos += 16;
            } else {
                let n = is_valid.to_bitmask().trailing_ones().widen_to::<usize>();
                if n > 0 {
                    let prefix = (1u64 << n) - 1;
                    has_digits |= (is_hex.to_bitmask() & prefix) != 0;
                    self.pos += n;
                }
                return has_digits;
            }
        }
        self.eat_hexadecimal_digits_scalar(has_digits)
    }

    fn eat_hexadecimal_digits_scalar(&mut self, has_digits: bool) -> bool {
        let mut flags = 0u8;
        while let Some(&byte) = self.text.as_bytes().get(self.pos) {
            let Some(&class) = HEX_BYTE.get(usize::from(byte)) else { break };
            if class == 0 {
                break;
            }
            flags |= class;
            self.pos += 1;
        }
        has_digits || (flags & 2) != 0
    }

    fn eat_float_exponent(&mut self) -> bool {
        if matches!(self.text.as_bytes().get(self.pos), Some(b'-' | b'+')) {
            self.pos += 1;
        }
        self.eat_required_digits()
    }

    /// An identifier (a literal's suffix, a raw identifier's name), `_` included.
    pub(crate) fn eat_identifier(&mut self) {
        let first = self.first();
        if !is_id_start(first) {
            return;
        }
        self.pos += first.len_utf8();
        self.eat_id_continue();
    }
}

/// Class of a byte inside a hexadecimal literal: `0` = stop, `1` = `_`, `2` = hex digit.
const HEX_BYTE: [u8; 256] = {
    let mut table = [0u8; 256];
    let mut rest = table.as_mut_slice();
    let mut byte = 0u8;
    while let Some((slot, tail)) = rest.split_first_mut() {
        *slot = if byte == b'_' { 1 } else if byte.is_ascii_hexdigit() { 2 } else { 0 };
        rest = tail;
        byte = byte.wrapping_add(1);
    }
    table
};

#[derive(Clone, Copy)]
enum Prefix {
    Byte,
    C,
}

/// The first `\n` followed by `length` dashes in `rest`: `str::find` of that pattern, which can
/// start only at a newline.
fn find_fence(rest: &[u8], length: usize) -> Option<usize> {
    let mut from = 0;
    while let Some(found) = memchr(b'\n', rest.get(from..)?) {
        let newline = from + found;
        let dashes = rest.get(newline + 1..)?;
        if dashes.get(..length).is_some_and(|run| run.iter().all(|&b| b == b'-')) {
            return Some(newline);
        }
        from = newline + 1;
    }
    None
}

/// rustc_lexer's last recovery: the first `---` whose line, from the start of what is left
/// after the previous `---` tried, holds only horizontal whitespace before it.
fn dashes_alone(rest: &[u8]) -> Option<usize> {
    let mut base = 0;
    let mut left = rest;
    while let Some(closing) = memmem::find(left, b"---") {
        let line_start = memrchr(b'\n', left.get(..closing)?).map_or(0, |i| i + 1);
        if left.get(line_start..closing)?.iter().all(|&b| b == b' ' || b == b'\t') {
            return Some(closing + base);
        }
        left = left.get(closing + 3..)?;
        base += closing + 3;
    }
    None
}
