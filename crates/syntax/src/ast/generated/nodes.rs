//! Owned nodes for the shared syntax grammar.

#![allow(non_snake_case)]
#![allow(clippy::needless_pass_by_value, reason = "an `AnyHas*` wrapper takes any node of its trait by value")]
use crate::{
    node_schema::syntax_nodes,
    SyntaxKind::{self, *},
    SyntaxNode, SyntaxToken, T,
    ast::{self, AstChildren, AstNode, support},
};
use core::{fmt, hash};

macro_rules! ast_display {
    ($name:ident) => {
        impl fmt::Display for $name {
            fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                fmt::Display::fmt(self.syntax(), f)
            }
        }
    };
}

macro_rules! ast_wrapper {
    ($name:ident, [$($marker:ident),*]) => {
        pub struct $name {
            pub(crate) syntax: SyntaxNode,
        }
        $(impl ast::$marker for $name {})*
        impl hash::Hash for $name {
            fn hash<H: hash::Hasher>(&self, state: &mut H) { self.syntax.hash(state); }
        }
        impl Eq for $name {}
        impl PartialEq for $name {
            fn eq(&self, other: &Self) -> bool { self.syntax == other.syntax }
        }
        impl Clone for $name {
            fn clone(&self) -> Self { Self { syntax: self.syntax.clone() } }
        }
        impl fmt::Debug for $name {
            fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                f.debug_struct(stringify!($name)).field("syntax", &self.syntax).finish()
            }
        }
    };
}

macro_rules! ast_node {
    ($name:ident $kind:ident $markers:tt
        $(child $one:ident: $child:ident;)*
        $(children $many:ident: $item:ident;)*
        $(token $token:ident: $pattern:tt;)*
    ) => {
        ast_wrapper!($name, $markers);
        ast_display!($name);
        impl AstNode for $name {
            #[inline]
            fn kind() -> SyntaxKind where Self: Sized { $kind }
            #[inline]
            fn can_cast(kind: SyntaxKind) -> bool { kind == $kind }
            #[inline]
            fn cast(syntax: SyntaxNode) -> Option<Self> {
                if Self::can_cast(syntax.kind()) { Some(Self { syntax }) } else { None }
            }
            #[inline]
            fn syntax(&self) -> &SyntaxNode { &self.syntax }
        }
        impl $name {
            $(
                #[inline]
                pub fn $one(&self) -> Option<$child> { support::child(&self.syntax) }
            )*
            $(
                #[inline]
                pub fn $many(&self) -> AstChildren<$item> { support::children(&self.syntax) }
            )*
            $(
                #[inline]
                pub fn $token(&self) -> Option<SyntaxToken> { support::token(&self.syntax, T!$pattern) }
            )*
        }
    };
}

macro_rules! ast_enum {
    ($name:ident [$($marker:ident),*] $($variant:ident),+) => {
        #[derive(Debug, Clone, PartialEq, Eq, Hash)]
        pub enum $name {
            $($variant($variant),)+
        }
        $(impl ast::$marker for $name {})*
        ast_display!($name);
        $(
            impl From<$variant> for $name {
                #[inline]
                fn from(node: $variant) -> $name { $name::$variant(node) }
            }
        )+
    };
}

macro_rules! ast_choice {
    ($name:ident $markers:tt $($variant:ident: $kind:ident,)+) => {
        ast_enum!($name $markers $($variant),+);
        impl AstNode for $name {
            #[inline]
            fn can_cast(kind: SyntaxKind) -> bool { matches!(kind, $($kind)|+) }
            #[inline]
            fn cast(syntax: SyntaxNode) -> Option<Self> {
                let res = match syntax.kind() {
                    $($kind => $name::$variant($variant { syntax }),)+
                    _ => return None,
                };
                Some(res)
            }
            #[inline]
            fn syntax(&self) -> &SyntaxNode {
                match self {
                    $($name::$variant(it) => &it.syntax,)+
                }
            }
        }
    };
}

macro_rules! ast_any {
    ($name:ident $marker:ident $($variant:ident: $kind:ident,)+) => {
        ast_wrapper!($name, [$marker]);
        impl $name {
            #[inline]
            pub fn new<T: ast::$marker>(node: T) -> $name {
                $name { syntax: node.syntax().clone() }
            }
        }
        impl AstNode for $name {
            #[inline]
            fn can_cast(kind: SyntaxKind) -> bool { matches!(kind, $($kind)|+) }
            #[inline]
            fn cast(syntax: SyntaxNode) -> Option<Self> {
                Self::can_cast(syntax.kind()).then_some($name { syntax })
            }
            #[inline]
            fn syntax(&self) -> &SyntaxNode { &self.syntax }
        }
        $(
            impl From<$variant> for $name {
                #[inline]
                fn from(node: $variant) -> $name { $name { syntax: node.syntax } }
            }
        )+
    };
}

syntax_nodes!(ast_node, ast_choice, ast_any);
ast_enum!(Stmt [] ExprStmt, Item, LetStmt);

impl UnionType {
    /// The members, as written (`#![blaze::error_unions]`).
    #[inline]
    pub fn types(&self) -> AstChildren<Type> { support::children(&self.syntax) }
}

impl RecordType {
    /// The fields, as written (`#![blaze::records]`).
    #[inline]
    pub fn record_field_list(&self) -> Option<RecordFieldList> { support::child(&self.syntax) }
}
