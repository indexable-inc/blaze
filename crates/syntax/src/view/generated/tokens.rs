//! Typed token views and their corresponding syntax kinds.

use crate::{
    SyntaxKind::{
        self, BYTE, BYTE_STRING, CHAR, COMMENT, C_STRING, FLOAT_NUMBER, IDENT, INT_NUMBER, STRING,
        WHITESPACE,
    },
    view::{AstToken, Token},
};

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct Byte<'t> {
    pub(crate) syntax: Token<'t>,
}

impl<'t> core::fmt::Display for Byte<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax, f)
    }
}

impl<'t> AstToken<'t> for Byte<'t> {
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == BYTE
    }

    fn cast(syntax: Token<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) { Some(Self { syntax }) } else { None }
    }

    fn syntax(&self) -> Token<'t> {
        self.syntax
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct ByteString<'t> {
    pub(crate) syntax: Token<'t>,
}

impl<'t> core::fmt::Display for ByteString<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax, f)
    }
}

impl<'t> AstToken<'t> for ByteString<'t> {
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == BYTE_STRING
    }

    fn cast(syntax: Token<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) { Some(Self { syntax }) } else { None }
    }

    fn syntax(&self) -> Token<'t> {
        self.syntax
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct CString<'t> {
    pub(crate) syntax: Token<'t>,
}

impl<'t> core::fmt::Display for CString<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax, f)
    }
}

impl<'t> AstToken<'t> for CString<'t> {
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == C_STRING
    }

    fn cast(syntax: Token<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) { Some(Self { syntax }) } else { None }
    }

    fn syntax(&self) -> Token<'t> {
        self.syntax
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct Char<'t> {
    pub(crate) syntax: Token<'t>,
}

impl<'t> core::fmt::Display for Char<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax, f)
    }
}

impl<'t> AstToken<'t> for Char<'t> {
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == CHAR
    }

    fn cast(syntax: Token<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) { Some(Self { syntax }) } else { None }
    }

    fn syntax(&self) -> Token<'t> {
        self.syntax
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct Comment<'t> {
    pub(crate) syntax: Token<'t>,
}

impl<'t> core::fmt::Display for Comment<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax, f)
    }
}

impl<'t> AstToken<'t> for Comment<'t> {
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == COMMENT
    }

    fn cast(syntax: Token<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) { Some(Self { syntax }) } else { None }
    }

    fn syntax(&self) -> Token<'t> {
        self.syntax
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct FloatNumber<'t> {
    pub(crate) syntax: Token<'t>,
}

impl<'t> core::fmt::Display for FloatNumber<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax, f)
    }
}

impl<'t> AstToken<'t> for FloatNumber<'t> {
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == FLOAT_NUMBER
    }

    fn cast(syntax: Token<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) { Some(Self { syntax }) } else { None }
    }

    fn syntax(&self) -> Token<'t> {
        self.syntax
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct Ident<'t> {
    pub(crate) syntax: Token<'t>,
}

impl<'t> core::fmt::Display for Ident<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax, f)
    }
}

impl<'t> AstToken<'t> for Ident<'t> {
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == IDENT
    }

    fn cast(syntax: Token<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) { Some(Self { syntax }) } else { None }
    }

    fn syntax(&self) -> Token<'t> {
        self.syntax
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct IntNumber<'t> {
    pub(crate) syntax: Token<'t>,
}

impl<'t> core::fmt::Display for IntNumber<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax, f)
    }
}

impl<'t> AstToken<'t> for IntNumber<'t> {
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == INT_NUMBER
    }

    fn cast(syntax: Token<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) { Some(Self { syntax }) } else { None }
    }

    fn syntax(&self) -> Token<'t> {
        self.syntax
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct String<'t> {
    pub(crate) syntax: Token<'t>,
}

impl<'t> core::fmt::Display for String<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax, f)
    }
}

impl<'t> AstToken<'t> for String<'t> {
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == STRING
    }

    fn cast(syntax: Token<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) { Some(Self { syntax }) } else { None }
    }

    fn syntax(&self) -> Token<'t> {
        self.syntax
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct Whitespace<'t> {
    pub(crate) syntax: Token<'t>,
}

impl<'t> core::fmt::Display for Whitespace<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax, f)
    }
}

impl<'t> AstToken<'t> for Whitespace<'t> {
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == WHITESPACE
    }

    fn cast(syntax: Token<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) { Some(Self { syntax }) } else { None }
    }

    fn syntax(&self) -> Token<'t> {
        self.syntax
    }
}
