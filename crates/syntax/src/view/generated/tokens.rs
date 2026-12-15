//! Typed token views and their corresponding syntax kinds.

use crate::{
    node_schema::syntax_tokens,
    SyntaxKind::{self, *},
    view::{AstToken, Token},
};
use core::fmt;

macro_rules! view_token {
    ($name:ident, $kind:ident) => {
        #[derive(Clone, Copy, PartialEq, Eq, Hash)]
        pub struct $name<'t> {
            pub(crate) syntax: Token<'t>,
        }
        impl fmt::Display for $name<'_> {
            fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                fmt::Display::fmt(&self.syntax, f)
            }
        }
        impl<'t> AstToken<'t> for $name<'t> {
            fn can_cast(kind: SyntaxKind) -> bool { kind == $kind }
            fn cast(syntax: Token<'t>) -> Option<Self> {
                if Self::can_cast(syntax.kind()) { Some(Self { syntax }) } else { None }
            }
            fn syntax(&self) -> Token<'t> { self.syntax }
        }
        impl fmt::Debug for $name<'_> {
            fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                f.debug_struct(stringify!($name)).field("syntax", &self.syntax).finish()
            }
        }
    };
}

syntax_tokens!(view_token);
