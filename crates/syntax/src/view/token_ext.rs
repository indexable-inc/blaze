//! The hand-written accessors of token views, `ast/token_ext.rs` on views: comments, strings
//! and numbers. Text is lent from the tree; a literal's value is built only when unescaping
//! changes it.

use core::{num::ParseIntError, ops::Range};
use std::borrow::Cow;

use parser::unescape::{
    EscapeError, unescape_byte, unescape_byte_str, unescape_c_str, unescape_char,
    unescape_str,
};
use crate::util::always;

use crate::{
    SyntaxKind, TextRange, TextSize,
    view::{self as ast, AstToken, Token},
};

pub use crate::ast::{CommentKind, CommentShape, QuoteOffsets, Radix};

use crate::ast::{
    AttrKind,
    token_ext::{
        any_string_methods, byte_string_value, c_string_value, character_contents, comment_contents,
        decoded_value, from_utf8, marked_comment_contents, split_float, split_integer, string_ranges,
        string_value,
    },
};

impl<'t> ast::Comment<'t> {
    pub fn shape(self) -> CommentShape {
        CommentShape::from_text(self.text())
    }

    /// Returns the text without the `//` or `/*...*/` markers.
    pub fn text_without_markers(self) -> &'t str {
        comment_contents(self.text())
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct AnyComment<'t> {
    syntax: Token<'t>,
}

impl<'t> AstToken<'t> for AnyComment<'t> {
    fn can_cast(kind: SyntaxKind) -> bool {
        matches!(
            kind,
            SyntaxKind::COMMENT | SyntaxKind::INNER_DOC_COMMENT | SyntaxKind::OUTER_DOC_COMMENT
        )
    }

    fn cast(syntax: Token<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) { Some(Self { syntax }) } else { None }
    }

    fn syntax(&self) -> Token<'t> {
        self.syntax
    }
}

impl<'t> AnyComment<'t> {
    pub fn shape(self) -> CommentShape {
        CommentShape::from_text(self.text_with_markers())
    }

    /// The kind of doc comment this is; `None` for a plain `COMMENT`, the only other kind a cast
    /// lets in.
    #[inline]
    pub fn doc_kind(self) -> Option<AttrKind> {
        match self.syntax.kind() {
            SyntaxKind::COMMENT => None,
            SyntaxKind::INNER_DOC_COMMENT => Some(AttrKind::Inner),
            SyntaxKind::OUTER_DOC_COMMENT => Some(AttrKind::Outer),
            kind => panic!("{kind:?} at {:?} is not a comment", self.syntax.text_range()),
        }
    }

    pub fn kind(self) -> CommentKind {
        CommentKind { shape: self.shape(), doc: self.doc_kind() }
    }

    pub fn prefix(self) -> &'static str {
        self.kind().prefix()
    }

    pub fn is_inner(self) -> bool {
        self.doc_kind() == Some(AttrKind::Inner)
    }

    pub fn is_outer(self) -> bool {
        self.doc_kind() == Some(AttrKind::Outer)
    }

    /// Returns the text with the `/*...*/` or `//...` or `/**...*/` or `/*!...*/` or `///...` or `//!...` markers.
    #[inline]
    pub fn text_with_markers(self) -> &'t str {
        self.syntax.text()
    }

    /// Returns the textual content of a doc comment node as a single string with prefix and suffix removed.
    pub fn text(self) -> &'t str {
        let prefix_len = if self.doc_kind().is_some() { 3 } else { 2 };
        marked_comment_contents(self.text_with_markers(), prefix_len, || {
            self.syntax.next_token().is_some_and(|it| it.text().starts_with('\n'))
        })
    }
}

impl<'t> ast::Whitespace<'t> {
    pub fn spans_multiple_lines(self) -> bool {
        let text = self.text();
        text.find('\n').is_some_and(|idx| text[idx + 1..].contains('\n'))
    }
}

pub trait IsString<'t>: AstToken<'t> {
    fn raw_prefix(&self) -> &'static str;
    fn unescape(&self, s: &str, callback: impl FnMut(Range<usize>, Result<char, EscapeError>));
    fn is_raw(&self) -> bool {
        self.text().starts_with(self.raw_prefix())
    }
    fn quote_offsets(&self) -> Option<QuoteOffsets> {
        let offsets = QuoteOffsets::new(self.text(), |i| TextSize::try_from(i).ok())?;
        Some(offsets.shifted(self.syntax().text_range().start()))
    }
    string_ranges!(&'t str);
}

impl<'t> IsString<'t> for ast::String<'t> {
    fn raw_prefix(&self) -> &'static str {
        "r"
    }
    fn unescape(&self, s: &str, cb: impl FnMut(Range<usize>, Result<char, EscapeError>)) {
        unescape_str(s, cb)
    }
}

impl<'t> ast::String<'t> {
    decoded_value!(string_value, Cow<'t, str>);
}

impl<'t> IsString<'t> for ast::ByteString<'t> {
    fn raw_prefix(&self) -> &'static str {
        "br"
    }
    fn unescape(&self, s: &str, mut callback: impl FnMut(Range<usize>, Result<char, EscapeError>)) {
        unescape_byte_str(s, |range, res| callback(range, res.map(char::from)))
    }
}

impl<'t> ast::ByteString<'t> {
    decoded_value!(byte_string_value, Cow<'t, [u8]>);
}

impl<'t> IsString<'t> for ast::CString<'t> {
    fn raw_prefix(&self) -> &'static str {
        "cr"
    }
    // NOTE: This method should only be used for highlighting ranges. The unescaped
    // char/byte is not used. For simplicity, we return an arbitrary placeholder char.
    fn unescape(&self, s: &str, mut callback: impl FnMut(Range<usize>, Result<char, EscapeError>)) {
        unescape_c_str(s, |range, _res| callback(range, Ok('_')))
    }
}

impl<'t> ast::CString<'t> {
    decoded_value!(c_string_value, Cow<'t, [u8]>);
}

impl<'t> ast::IntNumber<'t> {
    pub fn radix(self) -> Radix {
        Radix::from_text(self.text())
    }

    pub fn split_into_parts(self) -> (&'t str, &'t str, &'t str) {
        split_integer(self.text())
    }

    /// The value of the digits, `_`s skipped: `u128::from_str_radix` of them with the `_`s
    /// removed, the same value and the same error, without building the string.
    pub fn value(self) -> Result<u128, ParseIntError> {
        let (_, text, _) = self.split_into_parts();
        digits_value(text, self.radix() as u32)
    }

    pub fn suffix(self) -> Option<&'t str> {
        let (_, _, suffix) = self.split_into_parts();
        if suffix.is_empty() { None } else { Some(suffix) }
    }

    pub fn value_string(self) -> std::string::String {
        let (_, text, _) = self.split_into_parts();
        // alloc: the digits without `_`, a new string by its meaning, as the handle builds it.
        text.replace('_', "")
    }
}

/// `u128::from_str_radix(&text.replace('_', ""), radix)`, read in place: an optional leading
/// `+`, then digits of `radix`, the first bad digit or overflow failing as `from_str_radix`
/// fails on it.
pub(super) fn digits_value(text: &str, radix: u32) -> Result<u128, ParseIntError> {
    let mut digits = text.bytes().filter(|&b| b != b'_').peekable();
    let signed = digits.next_if_eq(&b'+').is_some();
    if digits.peek().is_none() {
        return Err(if signed { invalid_digit() } else { empty() });
    }
    let mut value: u128 = 0;
    for byte in digits {
        let digit = char::from(byte).to_digit(radix).ok_or_else(invalid_digit)?;
        value = value
            .checked_mul(u128::from(radix))
            .and_then(|it| it.checked_add(u128::from(digit)))
            .ok_or_else(pos_overflow)?;
    }
    Ok(value)
}

#[cold]
fn empty() -> ParseIntError {
    "".parse::<u128>().expect_err("an empty string is no number")
}

#[cold]
fn invalid_digit() -> ParseIntError {
    "z".parse::<u128>().expect_err("`z` is no decimal digit")
}

#[cold]
fn pos_overflow() -> ParseIntError {
    "340282366920938463463374607431768211456".parse::<u128>().expect_err("2^128 overflows u128")
}

impl<'t> ast::FloatNumber<'t> {
    pub fn split_into_parts(self) -> (&'t str, &'t str) {
        split_float(self.text())
    }

    pub fn suffix(self) -> Option<&'t str> {
        let (_, suffix) = self.split_into_parts();
        if suffix.is_empty() { None } else { Some(suffix) }
    }

    pub fn value_string(self) -> std::string::String {
        let (text, _) = self.split_into_parts();
        // alloc: the digits without `_`, a new string by its meaning, as the handle builds it.
        text.replace('_', "")
    }
}

impl<'t> ast::Char<'t> {
    pub fn value(self) -> Result<char, EscapeError> {
        unescape_char(character_contents(self.text(), "'")?)
    }
}

impl<'t> ast::Byte<'t> {
    pub fn value(self) -> Result<u8, EscapeError> {
        unescape_byte(character_contents(self.text(), "b'")?)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum AnyString<'t> {
    ByteString(ast::ByteString<'t>),
    CString(ast::CString<'t>),
    String(ast::String<'t>),
}

impl<'t> AnyString<'t> {
    pub fn value(self) -> Result<Cow<'t, str>, EscapeError> {
        match self {
            AnyString::String(s) => s.value(),
            AnyString::ByteString(s) => s.value().and_then(from_utf8),
            AnyString::CString(s) => s.value().and_then(from_utf8),
        }
    }
}

impl<'t> AstToken<'t> for AnyString<'t> {
    fn can_cast(kind: SyntaxKind) -> bool {
        ast::String::can_cast(kind)
            || ast::ByteString::can_cast(kind)
            || ast::CString::can_cast(kind)
    }

    fn cast(syntax: Token<'t>) -> Option<Self> {
        ast::String::cast(syntax)
            .map(Self::String)
            .or_else(|| ast::ByteString::cast(syntax).map(Self::ByteString))
            .or_else(|| ast::CString::cast(syntax).map(Self::CString))
    }

    fn syntax(&self) -> Token<'t> {
        match self {
            Self::ByteString(it) => it.syntax,
            Self::CString(it) => it.syntax,
            Self::String(it) => it.syntax,
        }
    }
}

impl<'t> IsString<'t> for AnyString<'t> {
    any_string_methods!();
}
