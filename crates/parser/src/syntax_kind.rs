//! Defines [`SyntaxKind`] -- a fieldless enum of all possible syntactic
//! constructs of the Rust language.

#[rustfmt::skip]
mod generated;
pub(crate) mod keywords;
#[expect(unsafe_code, reason = "checked conversion to the contiguous repr(u16) SyntaxKind")]
mod raw;

use crate::Edition;

#[allow(unreachable_pub)]
pub use self::generated::SyntaxKind;

impl From<SyntaxKind> for u16 {
    #[inline]
    fn from(k: SyntaxKind) -> u16 {
        k as u16
    }
}

impl SyntaxKind {
    /// The fixed text of a punctuation or keyword kind. A kind without one (a node, a literal,
    /// an identifier, trivia) panics: ask [`SyntaxKind::fixed_text`] where that can happen.
    pub const fn text(self) -> &'static str {
        match self.fixed_text() {
            Some(text) => text,
            None => panic!("no text for these `SyntaxKind`s"),
        }
    }

    #[inline]
    pub fn is_trivia(self) -> bool {
        matches!(self, SyntaxKind::WHITESPACE | SyntaxKind::COMMENT)
    }

    /// Returns true if this is an identifier or a keyword.
    #[inline]
    pub fn is_any_identifier(self) -> bool {
        // Assuming no edition removed keywords...
        self == SyntaxKind::IDENT || self.is_keyword(Edition::LATEST)
    }

    #[inline]
    pub fn is_l_delimiter(self) -> bool {
        matches!(self, SyntaxKind::L_CURLY | Self::L_PAREN | Self::L_BRACK)
    }

    #[inline]
    pub fn is_r_delimiter(self) -> bool {
        matches!(self, SyntaxKind::R_CURLY | Self::R_PAREN | Self::R_BRACK)
    }

    #[inline]
    pub fn is_delimiter(self) -> bool {
        self.is_l_delimiter() || self.is_r_delimiter()
    }

    /// [`SyntaxKind::from_contextual_keyword`] of the identifier `text[start..start + len]`,
    /// read with one 16-byte load where `text` has 16 bytes at `start`.
    #[inline]
    pub fn from_contextual_keyword_in(
        text: &[u8],
        start: usize,
        len: usize,
        edition: Edition,
    ) -> Option<SyntaxKind> {
        keywords::contextual_in(text, start, len, edition)
    }

    /// The text of every identifier [`SyntaxKind::from_keyword`] or
    /// [`SyntaxKind::from_contextual_keyword`] gives a kind for in some edition: for tables
    /// that recognize keywords by something other than their text.
    pub fn keyword_texts() -> impl Iterator<Item = &'static str> {
        keywords::texts()
    }
}
