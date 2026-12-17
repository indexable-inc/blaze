//! There are many AstNodes, but only a few tokens, so we hand-write them here.

use core::{num::ParseIntError, ops::Range};
use std::borrow::Cow;

use parser::SyntaxKind;
use parser::unescape::{
    EscapeError, unescape_byte, unescape_byte_str, unescape_char,
    unescape_str,
};

pub(crate) use crate::c_string::c_string_value;
use crate::{
    SyntaxToken, TextRange, TextSize,
    ast::{self, AstToken, AttrKind},
};

pub(crate) fn comment_contents(text: &str) -> &str {
    let shape = CommentShape::from_text(text);
    let Some(text) = text.get(2..) else { return text };
    match shape {
        CommentShape::Block => text.strip_suffix("*/").unwrap_or(text),
        CommentShape::Line => text,
    }
}

pub(crate) fn marked_comment_contents(
    text: &str,
    prefix_len: usize,
    followed_by_lf: impl FnOnce() -> bool,
) -> &str {
    let shape = CommentShape::from_text(text);
    let Some(text) = text.get(prefix_len..) else { return text };
    match shape {
        // The closing marker may be absent during recovery.
        CommentShape::Block => text.strip_suffix("*/").unwrap_or(text),
        // The token ends before LF, so a CRLF break leaves its CR in it.
        CommentShape::Line => parser::line_break::line_comment_text(text, followed_by_lf()),
    }
}

impl ast::Comment {
    pub fn shape(&self) -> CommentShape {
        CommentShape::from_text(self.text())
    }

    /// Returns the text without the `//` or `/*...*/` markers.
    pub fn text_without_markers(&self) -> &str {
        comment_contents(self.text())
    }
}

#[derive(Debug, PartialEq, Eq, Clone, Copy)]
pub struct CommentKind {
    pub shape: CommentShape,
    pub doc: Option<AttrKind>,
}

impl CommentKind {
    pub fn prefix(&self) -> &'static str {
        match (self.shape, self.doc) {
            (CommentShape::Line, None) => "//",
            (CommentShape::Line, Some(AttrKind::Inner)) => "//!",
            (CommentShape::Line, Some(AttrKind::Outer)) => "///",
            (CommentShape::Block, None) => "/*",
            (CommentShape::Block, Some(AttrKind::Inner)) => "/*!",
            (CommentShape::Block, Some(AttrKind::Outer)) => "/**",
        }
    }
}

#[derive(Debug, PartialEq, Eq, Clone, Copy)]
pub enum CommentShape {
    Line,
    Block,
}

impl CommentShape {
    #[inline]
    pub fn from_text(text: &str) -> CommentShape {
        if text.starts_with("/*") { CommentShape::Block } else { CommentShape::Line }
    }

    pub fn is_line(self) -> bool {
        self == CommentShape::Line
    }

    pub fn is_block(self) -> bool {
        self == CommentShape::Block
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct AnyComment {
    syntax: SyntaxToken,
}

impl AstToken for AnyComment {
    fn can_cast(kind: SyntaxKind) -> bool
    where
        Self: Sized,
    {
        matches!(
            kind,
            SyntaxKind::COMMENT | SyntaxKind::INNER_DOC_COMMENT | SyntaxKind::OUTER_DOC_COMMENT
        )
    }

    fn cast(syntax: SyntaxToken) -> Option<Self>
    where
        Self: Sized,
    {
        if Self::can_cast(syntax.kind()) { Some(Self { syntax }) } else { None }
    }

    fn syntax(&self) -> &SyntaxToken {
        &self.syntax
    }
}

impl AnyComment {
    pub fn shape(&self) -> CommentShape {
        CommentShape::from_text(self.text_with_markers())
    }

    pub fn doc_kind(&self) -> Option<AttrKind> {
        if self.syntax.kind() == SyntaxKind::INNER_DOC_COMMENT {
            Some(AttrKind::Inner)
        } else if self.syntax.kind() == SyntaxKind::OUTER_DOC_COMMENT {
            Some(AttrKind::Outer)
        } else {
            None
        }
    }

    pub fn kind(&self) -> CommentKind {
        CommentKind { shape: self.shape(), doc: self.doc_kind() }
    }

    pub fn prefix(&self) -> &'static str {
        self.kind().prefix()
    }

    pub fn is_inner(&self) -> bool {
        self.doc_kind() == Some(AttrKind::Inner)
    }

    pub fn is_outer(&self) -> bool {
        self.doc_kind() == Some(AttrKind::Outer)
    }

    /// Returns the text with the `/*...*/` or `//...` or `/**...*/` or `/*!...*/` or `///...` or `//!...` markers.
    pub fn text_with_markers(&self) -> &str {
        self.syntax.text()
    }

    /// Returns the textual content of a doc comment node as a single string with prefix and suffix removed.
    pub fn text(&self) -> &str {
        let prefix_len = if self.doc_kind().is_some() { 3 } else { 2 };
        marked_comment_contents(self.text_with_markers(), prefix_len, || {
            self.syntax.next_token().map_or(false, |it| it.text().starts_with('\n'))
        })
    }
}

impl ast::Whitespace {
    pub fn spans_multiple_lines(&self) -> bool {
        self.text().split_once('\n').map_or(false, |(_, rest)| rest.contains('\n'))
    }
}

#[derive(Debug)]
pub struct QuoteOffsets {
    pub quotes: (TextRange, TextRange),
    pub contents: TextRange,
}

impl QuoteOffsets {
    pub(crate) fn new(literal: &str) -> Option<QuoteOffsets> {
        let left = literal.find('"')?;
        let right = literal.rfind('"')?;
        if left == right {
            return None;
        }
        // A quote in an unfinished raw string is content unless all hashes match.
        let prefix = literal.get(..left)?;
        let hashes = prefix.trim_start_matches(['b', 'c', 'r']);
        if hashes.len() > usize::from(u8::MAX) || !literal.get(right + 1..)?.starts_with(hashes) {
            return None;
        }
        if !prefix.contains('r') {
            let body = literal.get(left + 1..right)?;
            let slashes = body.as_bytes().iter().rev().take_while(|&&b| b == b'\\').count();
            if slashes % 2 != 0 {
                return None;
            }
        }
        // A literal suffix belongs to the token, but is outside the closing delimiter.
        let close_end = TextSize::try_from(right + 1 + hashes.len()).ok()?;
        let left = TextSize::try_from(left + 1).ok()?;
        let right = TextSize::try_from(right).ok()?;
        Some(QuoteOffsets {
            quotes: (
                TextRange::new(TextSize::from(0), left),
                TextRange::new(right, close_end),
            ),
            contents: TextRange::new(left, right),
        })
    }

    pub(crate) fn shifted(self, start: TextSize) -> Option<QuoteOffsets> {
        Some(QuoteOffsets {
            quotes: (self.quotes.0.checked_add(start)?, self.quotes.1.checked_add(start)?),
            contents: self.contents.checked_add(start)?,
        })
    }
}

macro_rules! string_ranges {
    ($text:ty) => {
        fn text_range_between_quotes(&self) -> Option<TextRange> {
            self.quote_offsets().map(|it| it.contents)
        }
        fn text_without_quotes(&self) -> $text {
            let text = self.text();
            let Some(offsets) = self.text_range_between_quotes() else { return text };
            offsets.checked_sub(self.syntax().text_range().start())
                .and_then(|range| range.checked_slice(text))
                .unwrap_or(text)
        }
        fn open_quote_text_range(&self) -> Option<TextRange> {
            self.quote_offsets().map(|it| it.quotes.0)
        }
        fn close_quote_text_range(&self) -> Option<TextRange> {
            self.quote_offsets().map(|it| it.quotes.1)
        }
        fn escaped_char_ranges(&self, mut cb: impl FnMut(TextRange, Result<char, EscapeError>)) {
            let Some(text_range_no_quotes) = self.text_range_between_quotes() else { return };

            let start = self.syntax().text_range().start();
            let Some(relative) = text_range_no_quotes.checked_sub(start) else { return };
            let Some(text) = relative.checked_slice(self.text()) else { return };

            let mut emit = |range: Range<usize>, unescaped_char| {
                let (Ok(s), Ok(e)) = (TextSize::try_from(range.start), TextSize::try_from(range.end))
                else { return };
                let Some(range) = TextRange::checked_new(s, e) else { return };
                if let Some(escaped) = range.checked_add(relative.start()) {
                    cb(escaped, unescaped_char);
                }
            };
            if !self.is_raw() {
                self.unescape(text, emit);
            } else if self.raw_prefix() == "br" {
                parser::unescape::check_raw_byte_str(text, |r, v| emit(r, v.map(char::from)));
            } else if self.raw_prefix() == "cr" {
                parser::unescape::check_raw_c_str(text, |r, v| emit(r, v.map(|c| c.get())));
            } else {
                parser::unescape::check_raw_str(text, emit);
            }
        }
        fn map_range_up(&self, range: TextRange) -> Option<TextRange> {
            let contents_range = self.text_range_between_quotes()?;
            if TextRange::up_to(contents_range.len()).contains_range(range) {
                range.checked_add(contents_range.start())
            } else {
                None
            }
        }
        fn map_offset_down(&self, offset: TextSize) -> Option<TextSize> {
            let contents_range = self.text_range_between_quotes()?;
            if !contents_range.contains_inclusive(offset) {
                return None;
            }
            offset.checked_sub(contents_range.start())
        }
    };
}
pub(crate) use string_ranges;

pub trait IsString: AstToken {
    fn raw_prefix(&self) -> &'static str;
    fn unescape(&self, s: &str, callback: impl FnMut(Range<usize>, Result<char, EscapeError>));
    fn is_raw(&self) -> bool {
        self.text().starts_with(self.raw_prefix())
    }
    fn quote_offsets(&self) -> Option<QuoteOffsets> {
        let offsets = QuoteOffsets::new(self.text())?;
        offsets.shifted(self.syntax().text_range().start())
    }
    string_ranges!(&str);
}

impl IsString for ast::String {
    fn raw_prefix(&self) -> &'static str {
        "r"
    }
    fn unescape(&self, s: &str, cb: impl FnMut(Range<usize>, Result<char, EscapeError>)) {
        unescape_str(s, cb)
    }
}

// Handles borrow their text from &self, views borrow it from the tree.
macro_rules! decoded_value {
    ($decode:ident, $value:ty $(, $borrow:tt)?) => {
        pub fn value($($borrow)? self) -> Result<$value, EscapeError> {
            let text = self.text();
            let range = self.text_range_between_quotes().ok_or(EscapeError::LoneSlash)?;
            let contents = range.checked_sub(self.syntax.text_range().start())
                .and_then(|relative| relative.checked_slice(text))
                .ok_or(EscapeError::LoneSlash)?;
            $decode(contents, self.is_raw())
        }
    };
}
pub(crate) use decoded_value;

impl ast::String {
    decoded_value!(string_value, Cow<'_, str>, &);
}

pub(crate) fn string_value(text: &str, raw: bool) -> Result<Cow<'_, str>, EscapeError> {
    let mut buf = String::new();
    let mut prev_end = 0;
    let mut has_error = None;
    let emit = |char_range: Range<usize>, unescaped_char: Result<char, EscapeError>| match (unescaped_char, buf.capacity() == 0) {
        (Ok(c), false) => buf.push(c),
        (Ok(c), true) if char_range.len() == c.len_utf8() && char_range.start == prev_end => {
            prev_end = char_range.end
        }
        (Ok(c), true) => {
            let Some(prefix) = text.get(..prev_end) else {
                has_error = Some(EscapeError::LoneSlash);
                return;
            };
            buf.reserve_exact(text.len());
            buf.push_str(prefix);
            buf.push(c);
        }
        (Err(e), _) if e.is_fatal() => has_error = Some(e),
        // A warning about a line continuation, which gives no character.
        (Err(_), _) => {}
    };
    if raw {
        parser::unescape::check_raw_str(text, emit);
    } else {
        unescape_str(text, emit);
    }

    match (has_error, buf.capacity() == 0) {
        (Some(e), _) => Err(e),
        (None, true) => text.get(..prev_end).map(Cow::Borrowed).ok_or(EscapeError::LoneSlash),
        (None, false) => Ok(Cow::Owned(buf)),
    }
}

impl IsString for ast::ByteString {
    fn raw_prefix(&self) -> &'static str {
        "br"
    }
    fn unescape(&self, s: &str, mut callback: impl FnMut(Range<usize>, Result<char, EscapeError>)) {
        unescape_byte_str(s, |range, res| callback(range, res.map(char::from)))
    }
}

impl ast::ByteString {
    decoded_value!(byte_string_value, Cow<'_, [u8]>, &);
}

pub(crate) fn byte_string_value(text: &str, raw: bool) -> Result<Cow<'_, [u8]>, EscapeError> {
    let mut buf: Vec<u8> = Vec::new();
    let mut prev_end = 0;
    let mut has_error = None;
    let emit = |char_range: Range<usize>, unescaped_byte: Result<u8, EscapeError>| {
        match (unescaped_byte, buf.capacity() == 0) {
            (Ok(b), false) => buf.push(b),
            (Ok(_), true) if char_range.len() == 1 && char_range.start == prev_end => {
                prev_end = char_range.end
            }
            (Ok(b), true) => {
                let Some(prefix) = text.as_bytes().get(..prev_end) else {
                    has_error = Some(EscapeError::LoneSlash);
                    return;
                };
                buf.reserve_exact(text.len());
                buf.extend_from_slice(prefix);
                buf.push(b);
            }
            (Err(e), _) if e.is_fatal() => has_error = Some(e),
            // A warning about a line continuation, which gives no character.
            (Err(_), _) => {}
        }
    };
    if raw {
        parser::unescape::check_raw_byte_str(text, emit);
    } else {
        unescape_byte_str(text, emit);
    }

    match (has_error, buf.capacity() == 0) {
        (Some(e), _) => Err(e),
        (None, true) => text.as_bytes().get(..prev_end).map(Cow::Borrowed).ok_or(EscapeError::LoneSlash),
        (None, false) => Ok(Cow::Owned(buf)),
    }
}

impl IsString for ast::CString {
    fn raw_prefix(&self) -> &'static str {
        "cr"
    }
    fn unescape(&self, s: &str, callback: impl FnMut(Range<usize>, Result<char, EscapeError>)) {
        crate::c_string::unescape_c_chars(s, callback)
    }
}

impl ast::CString {
    decoded_value!(c_string_value, Cow<'_, [u8]>, &);
}

pub(crate) fn split_integer(text: &str) -> (&str, &str, &str) {
    let (number, suffix) = split_number(text);
    // A nonzero prefix length requires two matching ASCII bytes.
    let (prefix, digits) = number.split_at(Radix::from_text(number).prefix_len());
    (prefix, digits, suffix)
}

/// Use the same suffix boundary as macro expansion, including Unicode identifiers
/// after hex digits or an exponent. A synthetic non-number has no numeric suffix.
pub(crate) fn split_number(text: &str) -> (&str, &str) {
    use rustc_lexer::{FrontmatterAllowed, LiteralKind, Token, TokenKind};
    let Some(Token {
        kind: TokenKind::Literal {
            kind: LiteralKind::Int { .. } | LiteralKind::Float { .. },
            suffix_start,
        },
        len,
    }) = rustc_lexer::tokenize(text, FrontmatterAllowed::No).next() else {
        return (text, "");
    };
    if u32::try_from(text.len()) != Ok(len) {
        return (text, "");
    }
    let Ok(at) = usize::try_from(suffix_start) else { return (text, "") };
    if text.is_char_boundary(at) { text.split_at(at) } else { (text, "") }
}

impl ast::IntNumber {
    pub fn radix(&self) -> Radix {
        Radix::from_text(self.text())
    }

    pub fn split_into_parts(&self) -> (&str, &str, &str) {
        split_integer(self.text())
    }

    pub fn value(&self) -> Result<u128, ParseIntError> {
        let (_, text, _) = self.split_into_parts();
        u128::from_str_radix(&text.replace('_', ""), self.radix().base())
    }

    pub fn suffix(&self) -> Option<&str> {
        let (_, _, suffix) = self.split_into_parts();
        if suffix.is_empty() { None } else { Some(suffix) }
    }

    pub fn value_string(&self) -> String {
        let (_, text, _) = self.split_into_parts();
        text.replace('_', "")
    }
}

impl ast::FloatNumber {
    pub fn split_into_parts(&self) -> (&str, &str) {
        split_number(self.text())
    }

    pub fn suffix(&self) -> Option<&str> {
        let (_, suffix) = self.split_into_parts();
        if suffix.is_empty() { None } else { Some(suffix) }
    }

    pub fn value_string(&self) -> String {
        let (text, _) = self.split_into_parts();
        text.replace('_', "")
    }
}

#[derive(Debug, PartialEq, Eq, Copy, Clone)]
pub enum Radix {
    Binary = 2,
    Octal = 8,
    Decimal = 10,
    Hexadecimal = 16,
}

impl Radix {
    pub const ALL: &'static [Radix] =
        &[Radix::Binary, Radix::Octal, Radix::Decimal, Radix::Hexadecimal];

    pub(crate) const fn base(self) -> u32 {
        match self {
            Self::Binary => 2,
            Self::Octal => 8,
            Self::Decimal => 10,
            Self::Hexadecimal => 16,
        }
    }

    pub(crate) fn from_text(text: &str) -> Radix {
        match text.get(..2).unwrap_or_default() {
            "0b" => Radix::Binary,
            "0o" => Radix::Octal,
            "0x" => Radix::Hexadecimal,
            _ => Radix::Decimal,
        }
    }

    const fn prefix_len(self) -> usize {
        match self {
            Self::Decimal => 0,
            Self::Binary | Self::Octal | Self::Hexadecimal => 2,
        }
    }
}

pub(crate) fn character_contents<'a>(text: &'a str, prefix: &str) -> Result<&'a str, EscapeError> {
    let text = text.strip_prefix(prefix).ok_or(EscapeError::ZeroChars)?;
    let (contents, _) = text.rsplit_once('\'').ok_or(EscapeError::ZeroChars)?;
    Ok(contents)
}

impl ast::Char {
    pub fn value(&self) -> Result<char, EscapeError> {
        unescape_char(character_contents(self.text(), "'")?)
    }
}

impl ast::Byte {
    pub fn value(&self) -> Result<u8, EscapeError> {
        unescape_byte(character_contents(self.text(), "b'")?)
    }
}

pub enum AnyString {
    ByteString(ast::ByteString),
    CString(ast::CString),
    String(ast::String),
}

pub(crate) fn from_utf8(s: Cow<'_, [u8]>) -> Result<Cow<'_, str>, EscapeError> {
    match s {
        Cow::Borrowed(s) => str::from_utf8(s)
            .map_err(|_| EscapeError::NonAsciiCharInByte)
            .map(Cow::Borrowed),
        Cow::Owned(s) => String::from_utf8(s)
            .map_err(|_| EscapeError::NonAsciiCharInByte)
            .map(Cow::Owned),
    }
}

impl AnyString {
    pub fn value(&self) -> Result<Cow<'_, str>, EscapeError> {
        match self {
            AnyString::String(s) => s.value(),
            AnyString::ByteString(s) => s.value().and_then(from_utf8),
            AnyString::CString(s) => s.value().and_then(from_utf8),
        }
    }
}

impl ast::AstToken for AnyString {
    fn can_cast(kind: crate::SyntaxKind) -> bool {
        ast::String::can_cast(kind)
            || ast::ByteString::can_cast(kind)
            || ast::CString::can_cast(kind)
    }

    fn cast(syntax: crate::SyntaxToken) -> Option<Self> {
        ast::String::cast(syntax.clone())
            .map(Self::String)
            .or_else(|| ast::ByteString::cast(syntax.clone()).map(Self::ByteString))
            .or_else(|| ast::CString::cast(syntax).map(Self::CString))
    }

    fn syntax(&self) -> &crate::SyntaxToken {
        match self {
            Self::ByteString(it) => it.syntax(),
            Self::CString(it) => it.syntax(),
            Self::String(it) => it.syntax(),
        }
    }
}

macro_rules! any_string_methods {
    () => {
        fn raw_prefix(&self) -> &'static str {
            match self {
                AnyString::ByteString(s) => s.raw_prefix(),
                AnyString::CString(s) => s.raw_prefix(),
                AnyString::String(s) => s.raw_prefix(),
            }
        }

        fn unescape(&self, s: &str, callback: impl FnMut(Range<usize>, Result<char, EscapeError>)) {
            match self {
                AnyString::ByteString(it) => it.unescape(s, callback),
                AnyString::CString(it) => it.unescape(s, callback),
                AnyString::String(it) => it.unescape(s, callback),
            }
        }
    };
}
pub(crate) use any_string_methods;

impl IsString for AnyString {
    any_string_methods!();
}

#[cfg(test)]
mod tests {
    use rustc_apfloat::ieee::Quad as f128;

    use crate::{
        AstNode, Edition, SourceFile, SyntaxToken,
        ast::{self, FloatNumber, IntNumber},
    };

    /// The literal token `text` is, parsed as the value of a `let`.
    fn literal(text: &str) -> SyntaxToken {
        assert_eq!(text.trim(), text);
        let parse = SourceFile::parse(&format!("fn f() {{ let _ = {text}; }}"), Edition::CURRENT);
        let lit = parse.tree().syntax().descendants().find_map(ast::Literal::cast).unwrap();
        lit.syntax().first_child_or_token().unwrap().into_token().unwrap()
    }

    fn check_float_suffix<'a>(lit: &str, expected: impl Into<Option<&'a str>>) {
        assert_eq!(FloatNumber { syntax: literal(lit) }.suffix(), expected.into());
    }

    fn check_int_suffix<'a>(lit: &str, expected: impl Into<Option<&'a str>>) {
        assert_eq!(IntNumber { syntax: literal(lit) }.suffix(), expected.into());
    }

    // FIXME(#17451) Use `expected: f128` once `f128` is stabilised.
    fn check_float_value(lit: &str, expected: &str) {
        let expected = Some(expected.parse::<f128>().unwrap());
        assert_eq!(
            FloatNumber { syntax: literal(lit) }.value_string().parse::<f128>().ok(),
            expected
        );
        assert_eq!(
            IntNumber { syntax: literal(lit) }.value_string().parse::<f128>().ok(),
            expected
        );
    }

    fn check_int_value(lit: &str, expected: impl Into<Option<u128>>) {
        assert_eq!(IntNumber { syntax: literal(lit) }.value().ok(), expected.into());
    }

    #[test]
    fn unicode_suffix_starts_at_the_lexer_boundary() {
        let integer = IntNumber { syntax: literal("0xff_λx") };
        assert_eq!(integer.split_into_parts(), ("0x", "ff_", "λx"));
        assert_eq!(integer.value(), Ok(255));
        let float = FloatNumber { syntax: literal("1.25e-2µs") };
        assert_eq!(float.split_into_parts(), ("1.25e-2", "µs"));
        check_int_suffix("123東京", "東京");
    }

    #[test]
    fn closing_delimiter_excludes_literal_suffix() {
        for (text, close) in [("\"é\"λ", "\""), ("cr##\"猫\"##λ", "\"##")] {
            let offsets = super::QuoteOffsets::new(text).unwrap();
            assert_eq!(&text[offsets.quotes.1], close);
            assert_eq!(&text[usize::from(offsets.quotes.1.end())..], "λ");
        }
    }

    #[test]
    fn test_float_number_suffix() {
        check_float_suffix("123.0", None);
        check_float_suffix("123f32", "f32");
        check_float_suffix("123.0e", None);
        check_float_suffix("123.0e4", None);
        check_float_suffix("123.0ef16", "f16");
        check_float_suffix("123.0E4f32", "f32");
        check_float_suffix("1_2_3.0_f128", "f128");
    }

    #[test]
    fn test_int_number_suffix() {
        check_int_suffix("123", None);
        check_int_suffix("123i32", "i32");
        check_int_suffix("1_0_1_l_o_l", "l_o_l");
        check_int_suffix("0b11", None);
        check_int_suffix("0o11", None);
        check_int_suffix("0xff", None);
        check_int_suffix("0b11u32", "u32");
        check_int_suffix("0o11u32", "u32");
        check_int_suffix("0xffu32", "u32");
    }

    fn check_string_value<'a>(lit: &str, expected: impl Into<Option<&'a str>>) {
        assert_eq!(
            ast::String { syntax: literal(&format!("\"{lit}\"")) }
                .value()
                .as_deref()
                .ok(),
            expected.into()
        );
    }

    #[test]
    fn test_string_escape() {
        check_string_value(r"foobar", "foobar");
        check_string_value(r"\foobar", None);
        check_string_value(r"\nfoobar", "\nfoobar");
        check_string_value(r"C:\\Windows\\System32\\", "C:\\Windows\\System32\\");
        check_string_value(r"\x61bcde", "abcde");
        check_string_value(
            r"a\
bcde", "abcde",
        );
    }

    fn check_byte_string_value<'a, const N: usize>(
        lit: &str,
        expected: impl Into<Option<&'a [u8; N]>>,
    ) {
        assert_eq!(
            ast::ByteString { syntax: literal(&format!("b\"{lit}\"")) }
                .value()
                .as_deref()
                .ok(),
            expected.into().map(|value| &value[..])
        );
    }

    #[test]
    fn test_byte_string_escape() {
        check_byte_string_value(r"foobar", b"foobar");
        check_byte_string_value(r"\foobar", None::<&[u8; 0]>);
        check_byte_string_value(r"\nfoobar", b"\nfoobar");
        check_byte_string_value(r"C:\\Windows\\System32\\", b"C:\\Windows\\System32\\");
        check_byte_string_value(r"\x61bcde", b"abcde");
        check_byte_string_value(
            r"a\
bcde", b"abcde",
        );
        check_byte_string_value(
            r"\
    ", b"",
        );
    }

    #[test]
    fn test_value_underscores() {
        check_float_value("1.3_4665449586950493453___6_f128", "1.346654495869504934536");
        check_float_value("1.234567891011121_f64", "1.234567891011121");
        check_float_value("1__0.__0__f32", "10.0");
        check_float_value("3._0_f16", "3.0");
        check_int_value("0b__1_0_", 2);
        check_int_value("1_1_1_1_1_1", 111111);
    }
}
