//! Typed tokens and their corresponding syntax kinds.

use crate::{
    node_schema::syntax_tokens,
    SyntaxKind::{self, *},
    SyntaxToken,
    ast::AstToken,
};
use core::{fmt, hash};

macro_rules! ast_token {
    ($name:ident, $kind:ident) => {
        pub struct $name {
            pub(crate) syntax: SyntaxToken,
        }
        impl core::fmt::Display for $name {
            fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
                core::fmt::Display::fmt(&self.syntax, f)
            }
        }
        impl AstToken for $name {
            fn can_cast(kind: SyntaxKind) -> bool { kind == $kind }
            fn cast(syntax: SyntaxToken) -> Option<Self> {
                if Self::can_cast(syntax.kind()) { Some(Self { syntax }) } else { None }
            }
            fn syntax(&self) -> &SyntaxToken { &self.syntax }
        }
        impl fmt::Debug for $name {
            fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                f.debug_struct(stringify!($name)).field("syntax", &self.syntax).finish()
            }
        }
        impl Clone for $name {
            fn clone(&self) -> Self { Self { syntax: self.syntax.clone() } }
        }
        impl hash::Hash for $name {
            fn hash<H: hash::Hasher>(&self, state: &mut H) { self.syntax.hash(state); }
        }
        impl Eq for $name {}
        impl PartialEq for $name {
            fn eq(&self, other: &Self) -> bool { self.syntax == other.syntax }
        }
    };
}

syntax_tokens!(ast_token);
